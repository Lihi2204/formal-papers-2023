module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v1),
   https://arxiv.org/abs/2302.10726v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.Properties

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Bases

/-!
# Quadratic Growth and Symmetrization Envelopes under Local Norms

This module establishes the quadratic growth inequalities, midpoint convexity defect, samplewise
excess-risk symmetrization envelope, and offset Rademacher envelope bounds and measurability for
Puchkin and Zhivotovskiy (2023), *Exploring Local Norms in Exp-concave Statistical Learning*
(`arXiv:2302.10726v1`, COLT 2023), proved in full generality under `HasLocalNormCondition` using
standard Lean axioms:

* `empiricalRisk_erm_add_seminorm_le` and `populationRisk_minimizer_add_seminorm_le`: quadratic
  growth of the empirical risk around any empirical risk minimizer and of the population risk
  around any population risk minimizer with respect to `expectedMatrix P H`.
* `midpointDefect` and `excessRiskSymEnvelope`: single-observation midpoint convexity defect and
  samplewise upper envelope of the excess population risk over $\mathcal{W}$, together with
  almost sure excess-risk domination `ae_excessRisk_le_excessRiskSymEnvelope` (requiring no
  measurability of an empirical risk minimizer selector) and almost sure measurability and
  boundedness via countable dense subsets.
* `offsetRademacherSup_bounds` and `aestronglyMeasurable_offsetRademacherSup`: deterministic
  boundedness and almost-everywhere strong measurability of the offset Rademacher supremum
  process `offsetRademacherSup`.

## Main declarations

* `Papers.arxiv_2302_10726.empiricalRisk_erm_add_seminorm_le`: empirical quadratic growth
  around an empirical risk minimizer.
* `Papers.arxiv_2302_10726.populationRisk_minimizer_add_seminorm_le`: population quadratic
  growth around a population risk minimizer.
* `Papers.arxiv_2302_10726.excessRiskSymEnvelope`,
  `Papers.arxiv_2302_10726.ae_excessRisk_le_excessRiskSymEnvelope`: samplewise midpoint-defect
  symmetrization envelope dominating excess population risk for every sample ERM.
* `Papers.arxiv_2302_10726.offsetRademacherSup_bounds`,
  `Papers.arxiv_2302_10726.aestronglyMeasurable_offsetRademacherSup`: bounds and measurability
  for the offset Rademacher supremum.

## Source correspondence

* `main.tex`:
  -  (lines 702–706): `empiricalRisk_erm_add_seminorm_le`.
  -  (lines 715–720):
    `integral_psdSeminormSq_eq_expectedMatrix_of_hasLocalNormCondition`,
    `populationRisk_minimizer_add_seminorm_le`.
  -  (lines 682–745):
    `midpointDefect`, `excessRiskSymEnvelope`, `ae_excessRisk_le_excessRiskSymEnvelope`,
    `ae_excessRiskSymEnvelope_bounds`, `aestronglyMeasurable_excessRiskSymEnvelope`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Quadratic Growth Around Empirical and Population Risk Minimizers -/

section QuadraticGrowth

variable {d n : ℕ} {𝒵 : Type*}

/-- Empirical quadratic growth around any empirical risk minimizer `wHat` on a convex set `W`:
`empiricalRisk f S wHat + (σ / 4) * psdSeminormSq H (w - wHat) ≤ empiricalRisk f S w` for all
`w ∈ W`. -/
theorem empiricalRisk_erm_add_seminorm_le {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    {wHat : EuclideanSpace ℝ (Fin d)} (herm : IsERM f W S wHat)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    empiricalRisk f S wHat + σ / 4 * psdSeminormSq H (w - wHat) ≤ empiricalRisk f S w := by
  have hmul := mul_le_mul_of_nonneg_left (psdSeminorm_sub_erm_sq_le hW hσ hsc herm hw)
    (div_nonneg hσ.le (by norm_num : (0 : ℝ) ≤ 4))
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hrhs : σ / 4 * (4 / σ * (empiricalRisk f S w - empiricalRisk f S wHat)) =
      empiricalRisk f S w - empiricalRisk f S wHat := by field_simp
  linarith [hmul.trans_eq hrhs]

/-- Under `HasLocalNormCondition`, integrating `psdSeminormSq (H S) u` over `P^⊗n` equals
`psdSeminormSq (expectedMatrix P H) u`. -/
theorem integral_psdSeminormSq_eq_expectedMatrix_of_hasLocalNormCondition [MeasurableSpace 𝒵]
    {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) (u : EuclideanSpace ℝ (Fin d)) :
    (∫ S, psdSeminormSq (H S) u ∂(Measure.pi fun _ : Fin n ↦ P)) =
      psdSeminormSq (expectedMatrix P H) u :=
  integral_psdSeminormSq_eq_expectedMatrix
    (hasLocalNormCondition_iff.mp h).2.2.2.2.2.2.2.2.2.1 u

/-- Population quadratic growth around any population risk minimizer `wStar` under
`HasLocalNormCondition`: for every `w ∈ W`,
`populationRisk P f wStar + (σ / 4) * psdSeminormSq (expectedMatrix P H) (w - wStar) ≤
populationRisk P f w`. -/
theorem populationRisk_minimizer_add_seminorm_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsPopMinimizer P f W wStar) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    ProbabilityTheory.populationRisk P f wStar +
        σ / 4 * psdSeminormSq (expectedMatrix P H) (w - wStar) ≤
      ProbabilityTheory.populationRisk P f w := by
  obtain ⟨_, _, _, hW_conv, _, _, _, _, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have hsc := strongConvexWithSeminorm_populationRisk_of_hasLocalNormCondition h
  rw [isPopMinimizer_iff] at hmin
  have hm : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW_conv hw hmin.1 (by norm_num) (by norm_num) (by norm_num)
  have hopt := hmin.2 _ hm
  linarith [(strongConvexWithSeminorm_iff.mp hsc) w hw wStar hmin.1 (1 / 2)
    (by norm_num) (by norm_num)]

end QuadraticGrowth

/-! ### 2. Single-Observation Midpoint Defect and Excess Risk Envelope -/

section Envelope

variable {d n : ℕ} {𝒵 : Type*}

/-- Single-observation midpoint Jensen defect between `w` and `wStar` for loss `f`:
$\psi_w(z) = \frac{1}{2} f(w, z) + \frac{1}{2} f(w^*, z) - f\big(\frac{1}{2} w +
\frac{1}{2} w^*, z\big)$. -/
noncomputable def midpointDefect (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) (z : 𝒵) : ℝ :=
  (1 / 2 : ℝ) * f w z + (1 / 2 : ℝ) * f wStar z -
    f ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) z

/-- Definitional expansion of `midpointDefect`. -/
theorem midpointDefect_def (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    midpointDefect f wStar w = fun z ↦ (1 / 2 : ℝ) * f w z + (1 / 2 : ℝ) * f wStar z -
      f ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) z := by rfl

/-- Pointwise evaluation of `midpointDefect`. -/
@[simp]
theorem midpointDefect_apply (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    midpointDefect f wStar w z = (1 / 2 : ℝ) * f w z + (1 / 2 : ℝ) * f wStar z -
      f ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) z := by rfl

/-- At `w = wStar`, `midpointDefect` vanishes identically. -/
theorem midpointDefect_self (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    midpointDefect f wStar wStar z = 0 := by
  have hmid : (1 / 2 : ℝ) • wStar + (1 - 1 / 2 : ℝ) • wStar = wStar := by
    rw [← add_smul]; norm_num
  rw [midpointDefect_apply, hmid]; ring

/-- Samplewise upper envelope of the excess population risk over `W` incorporating both population
and empirical midpoint defects:
`2 * sSup ((fun w ↦ (F(w) - F(wStar)) - (F_hat(w) - F_hat(wStar)) - ∫ ψ_w dP - P_n ψ_w) '' W)`. -/
noncomputable def excessRiskSymEnvelope [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (S : Fin n → 𝒵) : ℝ :=
  2 * sSup ((fun w ↦
    (ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar) -
      (empiricalRisk f S w - empiricalRisk f S wStar) - (∫ z, midpointDefect f wStar w z ∂P) -
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) '' W)

/-- Definitional expansion of `excessRiskSymEnvelope`. -/
theorem excessRiskSymEnvelope_def [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (S : Fin n → 𝒵) :
    excessRiskSymEnvelope P f W wStar S = 2 * sSup ((fun w ↦
      (ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar) -
        (empiricalRisk f S w - empiricalRisk f S wStar) - (∫ z, midpointDefect f wStar w z ∂P) -
        ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) '' W) := by rfl

private noncomputable def symObj [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (wStar : EuclideanSpace ℝ (Fin d))
    (S : Fin n → 𝒵) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar) -
    (empiricalRisk f S w - empiricalRisk f S wStar) - (∫ z, midpointDefect f wStar w z ∂P) -
    ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)

private theorem excessRiskSymEnvelope_eq_symObj [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (S : Fin n → 𝒵) :
    excessRiskSymEnvelope P f W wStar S = 2 * sSup (symObj P f wStar S '' W) := rfl

private theorem symObj_self [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) (S : Fin n → 𝒵) :
    symObj P f wStar S wStar = 0 := by
  have hzero : midpointDefect f wStar wStar = (0 : 𝒵 → ℝ) := funext (midpointDefect_self f wStar)
  dsimp only [symObj]; rw [hzero]; simp

/-- If `|g (S i)| ≤ B` for every coordinate `i : Fin n`, then
`|empiricalExpectation S g| ≤ B`. -/
theorem abs_empiricalExpectation_le_of_forall {n : ℕ} [Nonempty (Fin n)] {S : Fin n → 𝒵}
    {g : 𝒵 → ℝ} {B : ℝ} (hg : ∀ i : Fin n, |g (S i)| ≤ B) :
    |ProbabilityTheory.empiricalExpectation S g| ≤ B :=
  abs_le.mpr
    ⟨(ProbabilityTheory.empiricalExpectation_const S (-B)).symm.trans_le
      (ProbabilityTheory.empiricalExpectation_mono fun i ↦ (abs_le.mp (hg i)).1),
     (ProbabilityTheory.empiricalExpectation_mono fun i ↦ (abs_le.mp (hg i)).2).trans_eq
      (ProbabilityTheory.empiricalExpectation_const S B)⟩

private theorem empiricalExpectation_midpointDefect {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} (wStar w : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w) =
      (1 / 2 : ℝ) * empiricalRisk f S w + (1 / 2 : ℝ) * empiricalRisk f S wStar -
        empiricalRisk f S ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) := by
  rw [midpointDefect_def, ProbabilityTheory.empiricalExpectation_sub,
    ProbabilityTheory.empiricalExpectation_add, ProbabilityTheory.empiricalExpectation_const_mul,
    ProbabilityTheory.empiricalExpectation_const_mul, ← congr_fun (empiricalRisk_def f S) w,
    ← congr_fun (empiricalRisk_def f S) wStar,
    ← congr_fun (empiricalRisk_def f S) ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar)]

private theorem integral_midpointDefect [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hf_int : ∀ w ∈ W, Integrable (fun z ↦ f w z) P)
    {wStar w : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hw : w ∈ W) :
    (∫ z, midpointDefect f wStar w z ∂P) =
      (1 / 2 : ℝ) * ProbabilityTheory.populationRisk P f w +
        (1 / 2 : ℝ) * ProbabilityTheory.populationRisk P f wStar -
        ProbabilityTheory.populationRisk P f ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) := by
  have hm : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW hw hwStar (by norm_num) (by norm_num) (by norm_num)
  have h1 : Integrable (fun z ↦ (1 / 2 : ℝ) * f w z) P := (hf_int w hw).const_mul _
  have h2 : Integrable (fun z ↦ (1 / 2 : ℝ) * f wStar z) P := (hf_int wStar hwStar).const_mul _
  have h12 : Integrable (fun z ↦ (1 / 2 : ℝ) * f w z + (1 / 2 : ℝ) * f wStar z) P := h1.add h2
  have h3 : Integrable (fun z ↦ f ((1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar) z) P := hf_int _ hm
  simp only [midpointDefect_apply, ProbabilityTheory.populationRisk_apply]
  rw [integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- Integrability of `midpointDefect f wStar w` under `P` when `f u` is `P`-integrable on the
convex set `W`. -/
theorem integrable_midpointDefect [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hf_int : ∀ w ∈ W, Integrable (fun z ↦ f w z) P)
    {wStar w : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hw : w ∈ W) :
    Integrable (midpointDefect f wStar w) P := by
  have hm : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW hw hwStar (by norm_num) (by norm_num) (by norm_num)
  rw [midpointDefect_def]
  exact (((hf_int w hw).const_mul (1 / 2)).add ((hf_int wStar hwStar).const_mul (1 / 2))).sub
    (hf_int _ hm)

/-- Measurability of `midpointDefect f wStar w` when `f u` is measurable on the convex set `W`. -/
theorem measurable_midpointDefect [MeasurableSpace 𝒵]
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hf_meas : ∀ w ∈ W, Measurable (fun z ↦ f w z))
    {wStar w : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hw : w ∈ W) :
    Measurable (midpointDefect f wStar w) := by
  have hm : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW hw hwStar (by norm_num) (by norm_num) (by norm_num)
  rw [midpointDefect_def]
  exact ((measurable_const.mul (hf_meas w hw)).add
    (measurable_const.mul (hf_meas wStar hwStar))).sub (hf_meas _ hm)

/-- Lower bound on the empirical midpoint defect via `StrongConvexWithSeminorm` of the empirical
risk: `(σ / 8) * psdSeminormSq H (w - wStar) ≤ empiricalExpectation S (midpointDefect f wStar w)`.
-/
theorem seminorm_le_empiricalExpectation_midpointDefect
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    {wStar w : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hw : w ∈ W) :
    σ / 8 * psdSeminormSq H (w - wStar) ≤
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w) := by
  rw [empiricalExpectation_midpointDefect]
  linarith [(strongConvexWithSeminorm_iff.mp hsc) w hw wStar hwStar (1 / 2)
    (by norm_num) (by norm_num)]

private theorem abs_midpoint_combo_le {a c m B : ℝ} (ha : |a - c| ≤ B) (hm : |m - c| ≤ B) :
    |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * c - m| ≤ (3 / 2 : ℝ) * B := by
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * c - m = (1 / 2 : ℝ) * (a - c) - (m - c) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- Uniform pointwise bound on `|midpointDefect f wStar w z|` from bounded increments
`|f u z - f wStar z| ≤ B` over convex `W`. -/
theorem abs_midpointDefect_le {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {wStar w : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) (hw : w ∈ W) {z : 𝒵} {B : ℝ}
    (hb : ∀ u ∈ W, |f u z - f wStar z| ≤ B) :
    |midpointDefect f wStar w z| ≤ (3 / 2 : ℝ) * B :=
  abs_midpoint_combo_le (hb w hw) (hb _ (hW hw hwStar (by norm_num) (by norm_num) (by norm_num)))

/-- Uniform population risk increment bound `|populationRisk P f w - populationRisk P f wStar| ≤
4 * L ^ 2 / σ` for any `wStar, w ∈ W` under `HasLocalNormCondition`. -/
theorem abs_populationRisk_sub_le_four_mul_sq_div [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar w : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) (hw : w ∈ W) :
    |ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar| ≤
      4 * L ^ 2 / σ := by
  obtain ⟨hP, _, _, _, _, _, _, hf_int, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  rw [ProbabilityTheory.populationRisk_apply, ProbabilityTheory.populationRisk_apply,
    ← integral_sub (hf_int w hw) (hf_int wStar hwStar)]
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    ((ae_abs_sub_le_four_mul_sq_div h hwStar hw).mono fun z hz ↦ (Real.norm_eq_abs _).trans_le hz)

private theorem abs_symObj_le_twenty_mul_sq_div [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W)
    {S : Fin n → 𝒵} (hbS : ∀ u ∈ W, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    |symObj P f wStar S w| ≤ 20 * L ^ 2 / σ := by
  obtain ⟨hP, hn, _, hW_conv, _, _, _, hf_int, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm : (1 / 2 : ℝ) • w + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW_conv hw hwStar (by norm_num) (by norm_num) (by norm_num)
  have hpop := abs_populationRisk_sub_le_four_mul_sq_div h hwStar hw
  have hint : |∫ z, midpointDefect f wStar w z ∂P| ≤ 6 * L ^ 2 / σ := by
    rw [integral_midpointDefect hW_conv hf_int hwStar hw]
    exact (abs_midpoint_combo_le hpop (abs_populationRisk_sub_le_four_mul_sq_div h hwStar hm)
      ).trans_eq (by ring)
  have hemp : |empiricalRisk f S w - empiricalRisk f S wStar| ≤ 4 * L ^ 2 / σ := by
    rw [congr_fun (empiricalRisk_def f S) w, congr_fun (empiricalRisk_def f S) wStar,
      ← ProbabilityTheory.empiricalExpectation_sub]
    exact abs_empiricalExpectation_le_of_forall (hbS w hw)
  have hmidS : |ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)| ≤
      6 * L ^ 2 / σ :=
    abs_empiricalExpectation_le_of_forall fun i ↦
      (abs_midpointDefect_le hW_conv hwStar hw (fun u hu ↦ hbS u hu i)).trans_eq (by ring)
  let A := ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar
  let B := empiricalRisk f S w - empiricalRisk f S wStar
  let C := ∫ z, midpointDefect f wStar w z ∂P
  let D := ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)
  change |A - B - C - D| ≤ 20 * L ^ 2 / σ
  linarith [abs_sub A B, abs_sub (A - B) C, abs_sub (A - B - C) D,
    show 4 * L ^ 2 / σ + 4 * L ^ 2 / σ + 6 * L ^ 2 / σ + 6 * L ^ 2 / σ = 20 * L ^ 2 / σ by ring]

/-- Continuity on `W` of the empirical midpoint defect `w ↦ empiricalExpectation S
(midpointDefect f wStar w)` under an empirical $L_2$-Lipschitz bound. -/
theorem continuousOn_empiricalMidpointDefect {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : Convex ℝ W) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v)) :
    ContinuousOn (fun w ↦
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) W :=
  have hc := continuousOn_empiricalRisk_of_empiricalExpectation_sq_le hH hL hlip
  ContinuousOn.congr
    (((continuousOn_const.mul hc).add continuousOn_const).sub
      (hc.comp ((continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const).continuousOn
        fun w hw ↦ hW hw hwStar (by norm_num) (by norm_num) (by norm_num)))
    (fun w _ ↦ empiricalExpectation_midpointDefect wStar w)

private theorem continuousOn_symObj [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W)
    {S : Fin n → 𝒵} (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq (H S) (u - v)) :
    ContinuousOn (symObj P f wStar S) W := by
  obtain ⟨_, _, _, hW_conv, _, hL, _, hf_int, _, _, hH_psd, _⟩ := hasLocalNormCondition_iff.mp h
  have hcp := continuousOn_populationRisk_of_hasLocalNormCondition h
  have hce := continuousOn_empiricalRisk_of_empiricalExpectation_sq_le (hH_psd S) hL.le hlip
  have hci : ContinuousOn (fun w ↦ ∫ z, midpointDefect f wStar w z ∂P) W :=
    ContinuousOn.congr
      (((continuousOn_const.mul hcp).add continuousOn_const).sub
        (hcp.comp ((continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const).continuousOn
          fun w hw ↦ hW_conv hw hwStar (by norm_num) (by norm_num) (by norm_num)))
      (fun w hw ↦ integral_midpointDefect hW_conv hf_int hwStar hw)
  exact (((hcp.sub continuousOn_const).sub (hce.sub continuousOn_const)).sub hci).sub
    (continuousOn_empiricalMidpointDefect hW_conv (hH_psd S) hL.le hwStar hlip)

/-- Restriction of a bounded-above continuous-on-`W` real function's supremum `sSup (g '' W)` to
any dense subset `W₀ ⊆ W`. -/
theorem csSup_eq_of_dense_subset {X : Type*} [TopologicalSpace X] {W W₀ : Set X}
    (hW₀_sub : W₀ ⊆ W) (hW₀_dense : ∀ w ∈ W, w ∈ closure W₀) (hW_ne : W.Nonempty)
    {g : X → ℝ} (hg_cont : ContinuousOn g W) (hbdd : BddAbove (g '' W)) :
    sSup (g '' W) = sSup (g '' W₀) := by
  have hW₀_ne : W₀.Nonempty :=
    let ⟨w, hw⟩ := hW_ne; closure_nonempty_iff.mp ⟨w, hW₀_dense w hw⟩
  refine le_antisymm (csSup_le (hW_ne.image g) ?_)
    (csSup_le_csSup hbdd (hW₀_ne.image g) (image_mono hW₀_sub))
  rintro _ ⟨w, hw, rfl⟩
  have : (𝓝[W₀] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hW₀_dense w hw)
  exact le_of_tendsto ((hg_cont w hw).mono hW₀_sub).tendsto
    (eventually_nhdsWithin_of_forall fun x hx ↦
      le_csSup (hbdd.mono (image_mono hW₀_sub)) ⟨x, hx, rfl⟩)

/-- Almost surely under $S \sim P^{\otimes n}$, for every empirical risk minimizer `wHat` of `S`
on `W`, the excess population risk `populationRisk P f wHat - populationRisk P f wStar` is bounded
above by `excessRiskSymEnvelope P f W wStar S` (requiring no measurability of `S ↦ wHat`). -/
theorem ae_excessRisk_le_excessRiskSymEnvelope [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsPopMinimizer P f W wStar) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat - ProbabilityTheory.populationRisk P f wStar ≤
          excessRiskSymEnvelope P f W wStar S := by
  obtain ⟨hP, _, _, hW_conv, hσ, _, _, hf_int, _, _, hH_psd, hae⟩ :=
    hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  rw [isPopMinimizer_iff] at hmin
  filter_upwards [hae, ae_forall_mem_abs_sub_le_four_mul_sq_div h hmin.1] with S hS hbS wHat herm
  rw [isERM_iff] at herm
  have hm : (1 / 2 : ℝ) • wHat + (1 - 1 / 2 : ℝ) • wStar ∈ W :=
    hW_conv herm.1 hmin.1 (by norm_num) (by norm_num) (by norm_num)
  have herm_mid : empiricalRisk f S wHat - empiricalRisk f S wStar ≤
      -2 * ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar wHat) := by
    rw [empiricalExpectation_midpointDefect]; linarith [herm.2 _ hm]
  have hpop_mid : ProbabilityTheory.populationRisk P f wStar -
      ProbabilityTheory.populationRisk P f wHat ≤ -2 * ∫ z, midpointDefect f wStar wHat z ∂P := by
    rw [integral_midpointDefect hW_conv hf_int hmin.1 herm.1]; linarith [hmin.2 _ hm]
  have hmid_nn : 0 ≤ ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar wHat) :=
    (mul_nonneg (by positivity) (psdSeminormSq_nonneg (hH_psd S) (wHat - wStar))).trans
      (seminorm_le_empiricalExpectation_midpointDefect hS.1 hmin.1 herm.1)
  have hstep1 : ProbabilityTheory.populationRisk P f wHat -
      ProbabilityTheory.populationRisk P f wStar ≤ 2 * symObj P f wStar S wHat := by
    dsimp only [symObj]; linarith [herm_mid, hpop_mid, hmid_nn]
  have hbdd : BddAbove (symObj P f wStar S '' W) :=
    ⟨20 * L ^ 2 / σ, fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_symObj_le_twenty_mul_sq_div h hmin.1 hbS hu)⟩
  rw [excessRiskSymEnvelope_eq_symObj]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨wHat, herm.1, rfl⟩) zero_le_two)

/-- Almost sure nonnegativity and `40 * L ^ 2 / σ` upper bound for `excessRiskSymEnvelope` under
`HasLocalNormCondition`. -/
theorem ae_excessRiskSymEnvelope_bounds [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      0 ≤ excessRiskSymEnvelope P f W wStar S ∧
        excessRiskSymEnvelope P f W wStar S ≤ 40 * L ^ 2 / σ := by
  filter_upwards [ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar] with S hbS
  have hbdd : BddAbove (symObj P f wStar S '' W) :=
    ⟨20 * L ^ 2 / σ, fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_symObj_le_twenty_mul_sq_div h hwStar hbS hu)⟩
  rw [excessRiskSymEnvelope_eq_symObj]
  refine ⟨mul_nonneg zero_le_two
    ((symObj_self P f wStar S).symm.trans_le (le_csSup hbdd ⟨wStar, hwStar, rfl⟩)), ?_⟩
  have hle : sSup (symObj P f wStar S '' W) ≤ 20 * L ^ 2 / σ :=
    csSup_le ⟨0, wStar, hwStar, symObj_self P f wStar S⟩ fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_symObj_le_twenty_mul_sq_div h hwStar hbS hu)
  exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq (by ring)

/-- Almost-everywhere strong measurability of `excessRiskSymEnvelope P f W wStar` under
`HasLocalNormCondition`. -/
theorem aestronglyMeasurable_excessRiskSymEnvelope [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) :
    AEStronglyMeasurable (excessRiskSymEnvelope P f W wStar) (Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨_, _, hW_ne, hW_conv, _, _, hf_meas, _, _, _, _, hae⟩ := hasLocalNormCondition_iff.mp h
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hmeas_w : ∀ w ∈ W₀, Measurable (fun S : Fin n → 𝒵 ↦ symObj P f wStar S w) :=
    fun w hw₀ ↦ by
      have hw : w ∈ W := hW₀_sub hw₀
      exact ((measurable_const.sub
        ((ProbabilityTheory.measurable_empiricalExpectation (hf_meas w hw)).sub
          (ProbabilityTheory.measurable_empiricalExpectation (hf_meas wStar hwStar)))).sub
        measurable_const).sub
        (ProbabilityTheory.measurable_empiricalExpectation
          (measurable_midpointDefect hW_conv hf_meas hwStar hw))
  refine ((Measurable.sSup hW₀_count hmeas_w).const_mul (2 : ℝ)).aestronglyMeasurable.congr ?_
  filter_upwards [hae, ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar] with S hS hbS
  have hbdd : BddAbove (symObj P f wStar S '' W) :=
    ⟨20 * L ^ 2 / σ, fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (abs_symObj_le_twenty_mul_sq_div h hwStar hbS hu)⟩
  rw [excessRiskSymEnvelope_eq_symObj, csSup_eq_of_dense_subset hW₀_sub (fun u hu ↦ hW₀_dense hu)
    hW_ne (continuousOn_symObj h hwStar hS.2) hbdd]

end Envelope

/-! ### 3. Offset Rademacher Envelope Bounds and Measurability -/

section RademacherEnvelope

variable {d n : ℕ} {𝒵 : Type*}

/-- Uniform bound on `|rademacherMultiplierAvg S ε g|` when `|ε i| ≤ 1` and `|g (S i)| ≤ B`
for `1 ≤ n`. -/
theorem abs_rademacherMultiplierAvg_le_of_sign {n : ℕ} (hn : 1 ≤ n)
    {S : Fin n → 𝒵} {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1)
    {g : 𝒵 → ℝ} {B : ℝ} (hg : ∀ i, |g (S i)| ≤ B) :
    |rademacherMultiplierAvg S ε g| ≤ B := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rademacherMultiplierAvg_apply, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc
    (n : ℝ)⁻¹ * |∑ i : Fin n, ε i * g (S i)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |ε i * g (S i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hε i) (hg i) (abs_nonneg _) zero_le_one).trans_eq (one_mul B))
          (inv_nonneg.mpr hn_pos.le)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hn_pos.ne']

/-- Boundedness-above, nonnegativity, and `4 * L ^ 2 / σ` upper bound for
`offsetRademacherSup f W H wStar σ S ε` under bounded loss increments and `|ε i| ≤ 1`. -/
theorem offsetRademacherSup_bounds {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ} (hσ : 0 < σ)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {S : Fin n → 𝒵} (hbS : ∀ u ∈ W, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ)
    {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    BddAbove ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        σ / 8 * psdSeminormSq H (w - wStar)) '' W) ∧
      0 ≤ offsetRademacherSup f W H wStar σ S ε ∧
      offsetRademacherSup f W H wStar σ S ε ≤ 4 * L ^ 2 / σ := by
  have hupper : ∀ w ∈ W, rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
      σ / 8 * psdSeminormSq H (w - wStar) ≤ 4 * L ^ 2 / σ := fun w hw ↦ by
    have hrad := (le_abs_self _).trans
      (abs_rademacherMultiplierAvg_le_of_sign hn hε (g := fun z ↦ f w z - f wStar z) (hbS w hw))
    linarith [mul_nonneg (show (0 : ℝ) ≤ σ / 8 by positivity)
      (psdSeminormSq_nonneg hH (w - wStar))]
  have hbdd : BddAbove ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
      σ / 8 * psdSeminormSq H (w - wStar)) '' W) :=
    ⟨4 * L ^ 2 / σ, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hupper w hw⟩
  have hzero : rademacherMultiplierAvg S ε (fun z ↦ f wStar z - f wStar z) -
      σ / 8 * psdSeminormSq H (wStar - wStar) = 0 := by simp
  rw [offsetRademacherSup_def]
  exact ⟨hbdd, hzero.symm.trans_le (le_csSup hbdd ⟨wStar, hwStar, rfl⟩),
    csSup_le ⟨0, wStar, hwStar, hzero⟩ fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hupper w hw⟩

/-- Sample measurability of `S ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)`. -/
theorem measurable_rademacherMultiplierAvg_diff [MeasurableSpace 𝒵]
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {wStar w : EuclideanSpace ℝ (Fin d)}
    (hfw : Measurable (fun z ↦ f w z)) (hfs : Measurable (fun z ↦ f wStar z)) (ε : Fin n → ℝ) :
    Measurable (fun S : Fin n → 𝒵 ↦
      rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) := by
  simp only [rademacherMultiplierAvg_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((hfw.sub hfs).comp (measurable_pi_apply i)))

private theorem continuousOn_fin_sum {X : Type*} [TopologicalSpace X] {s : Set X} {m : ℕ}
    {g : Fin m → X → ℝ} (hg : ∀ i : Fin m, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin m, g i x) s := by
  classical
  have hgen : ∀ t : Finset (Fin m), (∀ i ∈ t, ContinuousOn (g i) s) →
      ContinuousOn (fun x ↦ ∑ i ∈ t, g i x) s := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a u ha ih =>
      simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a u)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  exact hgen Finset.univ fun i _ ↦ hg i

/-- Continuity on `W` of `w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)` under
an empirical $L_2$-Lipschitz condition. -/
theorem continuousOn_rademacherMultiplierAvg_diff {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {S : Fin n → 𝒵}
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (wStar : EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ) :
    ContinuousOn (fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) W := by
  simp only [rademacherMultiplierAvg_apply]
  exact continuousOn_const.mul (continuousOn_fin_sum fun i ↦
    continuousOn_const.mul
      ((continuousOn_loss_of_empiricalExpectation_sq_le hH hL hlip i).sub continuousOn_const))

/-- Almost-everywhere strong measurability of `S ↦ offsetRademacherSup f W (H S) wStar σ S ε`
under `HasLocalNormCondition` when `|ε i| ≤ 1`. -/
theorem aestronglyMeasurable_offsetRademacherSup [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W)
    {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    AEStronglyMeasurable (fun S ↦ offsetRademacherSup f W (H S) wStar σ S ε)
      (Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨_, hn, hW_ne, _, hσ, hL, hf_meas, _, hH_meas, _, hH_psd, hae⟩ :=
    hasLocalNormCondition_iff.mp h
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hm_w : ∀ w ∈ W₀, Measurable (fun S : Fin n → 𝒵 ↦
      rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        σ / 8 * psdSeminormSq (H S) (w - wStar)) := fun w hw₀ ↦ by
    have hm_q : Measurable (fun S : Fin n → 𝒵 ↦ psdSeminormSq (H S) (w - wStar)) := by
      simp only [psdSeminormSq_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_const.mul (((measurable_pi_apply j).comp
            ((measurable_pi_apply i).comp hH_meas)))).mul measurable_const
    exact (measurable_rademacherMultiplierAvg_diff (hf_meas w (hW₀_sub hw₀))
      (hf_meas wStar hwStar) ε).sub (measurable_const.mul hm_q)
  refine (Measurable.sSup hW₀_count hm_w).aestronglyMeasurable.congr ?_
  filter_upwards [hae, ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar] with S hS hbS
  have hcont_q : ContinuousOn (fun w ↦ σ / 8 * psdSeminormSq (H S) (w - wStar)) W :=
    (continuous_const.mul ((continuous_psdSeminormSq (hH_psd S)).comp
      (continuous_id.sub continuous_const))).continuousOn
  rw [offsetRademacherSup_def]
  exact (csSup_eq_of_dense_subset (g := fun w ↦
      rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        σ / 8 * psdSeminormSq (H S) (w - wStar))
    hW₀_sub (fun u hu ↦ hW₀_dense hu) hW_ne
    ((continuousOn_rademacherMultiplierAvg_diff (hH_psd S) hL.le hS.2 wStar ε).sub hcont_q)
    (offsetRademacherSup_bounds hn (hH_psd S) hσ hwStar hbS hε).1).symm

/-- Integrability of `ω ↦ Φ (g ω)` on a finite measure space when `Φ : ℝ → ℝ` is continuous and
monotone and `g` takes values in `Icc a b` almost everywhere. -/
theorem integrable_comp_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_mono : Monotone Φ)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) {a b : ℝ}
    (hg_bdd : ∀ᵐ ω ∂μ, g ω ∈ Icc a b) :
    Integrable (fun ω ↦ Φ (g ω)) μ := by
  let M : ℝ := max |Φ a| |Φ b|
  refine Integrable.of_bound (hΦ_cont.comp_aestronglyMeasurable hg_meas) M ?_
  filter_upwards [hg_bdd] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans (hΦ_mono hω.1),
    (hΦ_mono hω.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩

end RademacherEnvelope

end Papers.arxiv_2302_10726

end
