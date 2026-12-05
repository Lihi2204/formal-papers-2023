module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02662.NutationArcsine

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Limiting Probability of Heads, Section 4–5 Analysis, and Benchmark Witnesses

Formalization of Section 4 (`\label{sec::probability}`, Theorem `\label{thm::probability heads}`
and Corollary `\label{col::probability straight}`) and Section 5 (`\label{sec::simulation}`,
American half-dollar parameters and the $\beta = \theta_0 = \pi/4$ fairness comparison) of Shilun
Li, *"Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density"*
(`arXiv:2310.02662v1`), under standard Lean axioms.

## Main declarations

- `clampUnit`, `uniformTwoPi_cos_eq_null`, `uniformTwoPi_cos_gt`,
  `heads_region_prod_measure_eq`, `literal_eq36_prefactor_false`: exact precession-slice measure,
  product-measure Fubini evaluation with the true $\frac{1}{\pi}$ prefactor (matching proof line
  538), and compiled-source counterexample to the $\frac{1}{\pi^2}$ prefactor in Eqs. (42) and (47).
- `limitingProbHeadsUniform`, `limitingProbHeadsNonUniform`, `tendsto_prob_heads_isUniform`,
  `tendsto_prob_heads_nonUniform`, `limitingProbHeadsNonUniform_eq_half_of_nutationC1_neg`,
  `tendsto_prob_heads_fair_half`, `paper_fair_integral_zero`: exact limiting probability of heads
  for uniform coins (Eq. (43), Diaconis–Holmes–Montgomery Theorem 2), non-resonant non-uniform
  coins, and the fair region $c_1 < 0$ (Eqs. (44)–(45), yielding $1/2$).
- `tendsto_prob_heads_straight_up_isUniform`, `keller_flip_prob_half`,
  `prob_heads_pi_div_four_uniform_eq_one`, `prob_heads_pi_div_four_nonUniform_lt_one`,
  `americanHalfDollar`, `americanHalfDollar_witness`: straight-up tosses ($\beta = \theta_0$),
  Keller flip ($\theta_0 = \pi/2$), strict fairness comparison at $\beta = \theta_0 = \pi/4$
  ($p_{\mathrm{nonunif}} < 1 = p_{\mathrm{unif}}$), and joint intended-domain non-vacuity on the
  American half-dollar $(I_x, I_y, I_z) = (6.68, 7.35, 13.24)$.

## Source correspondence

- Section 4 (`\label{sec::probability}`):
  - Theorem `\label{thm::probability heads}`, Eqs. (42)–(45): `heads_region_prod_measure_eq`,
    `literal_eq36_prefactor_false`, `tendsto_prob_heads_isUniform`,
    `tendsto_prob_heads_nonUniform`, `tendsto_prob_heads_fair_half`, `paper_fair_integral_zero`.
  - Corollary `\label{col::probability straight}`, Eqs. (47)–(48):
    `tendsto_prob_heads_straight_up_isUniform`, `keller_flip_prob_half`.
- Section 5 (`\label{sec::simulation}`):
  - American half-dollar parameters and $\beta = \theta_0 = \pi/4$ fairness comparison:
    `prob_heads_pi_div_four_uniform_eq_one`, `prob_heads_pi_div_four_nonUniform_lt_one`,
    `americanHalfDollar`, `americanHalfDollar_witness`.

## Formalization notes

- **Theorem 4.4 Eq. (42) and Corollary 4.4.1 Eq. (47) (`main.tex` lines 514, 565)**: the displayed
  formulas carry a $\frac{1}{\pi^2}$ prefactor in front of the $\arcsin$ integral, whereas the
  derivation on proof line 538 correctly obtains $\frac{1}{\pi}$ (`heads_region_prod_measure_eq`,
  `literal_eq36_prefactor_false`). Moreover, for $\beta, y \in (0, \pi)$ outside the acute quadrant,
  $\cot\beta\cot y$ can be less than $-1$, requiring two-sided clamping `clampUnit` to $[-1, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Real SchwartzMap Topology

/-! ### 2. Precession Slice Measure, Fubini Evaluation, and Eq. (36) Counterexample -/

section PrecessionSliceAndFubini

/-- Two-sided clamping $u \mapsto \max(-1, \min(1, u)) \in [-1, 1]$ guarding `Real.arcsin` on
$\mathbb{R}$. -/
def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

theorem clampUnit_def (u : ℝ) : clampUnit u = max (-1) (min 1 u) := rfl

theorem clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (-1) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampUnit_neg (u : ℝ) : clampUnit (-u) = -clampUnit u := by
  rw [clampUnit_def, clampUnit_def]
  rcases lt_trichotomy u (-1) with hlt | rfl | hgt
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num),
      min_eq_right (by linarith), max_eq_left hlt.le]
    norm_num
  · norm_num
  · rcases le_or_gt u 1 with hle | hgt1
    · rw [min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right hle, max_eq_right hgt.le]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left hgt1.le, max_eq_right (by norm_num)]

theorem clampUnit_eq_min_of_neg_one_le {u : ℝ} (hu : -1 ≤ u) : clampUnit u = min 1 u := by
  rw [clampUnit_def, max_eq_right (le_min (by norm_num) hu)]

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma arcsin_clampUnit (u : ℝ) : Real.arcsin (clampUnit u) = Real.arcsin u := by
  rw [clampUnit_def]
  rcases le_or_gt u (-1) with hle | hgt
  · rw [min_eq_right (by linarith), max_eq_left hle, Real.arcsin_of_le_neg_one hle,
      Real.arcsin_neg_one]
  · rcases le_or_gt u 1 with hle1 | hgt1
    · rw [min_eq_right hle1, max_eq_right hgt.le]
    · rw [min_eq_left hgt1.le, max_eq_right (by norm_num), Real.arcsin_of_one_le hgt1.le,
        Real.arcsin_one]

/-- Every level set $\{x \mid \cos x = w\}$ has measure $0$ under `uniformMeasure 0 (2 * π)`. -/
theorem uniformTwoPi_cos_eq_null (w : ℝ) :
    uniformMeasure 0 (2 * Real.pi) {x : ℝ | Real.cos x = w} = 0 := by
  rw [uniformMeasure_apply]
  let S₁ : Set ℝ := {x ∈ Set.Icc 0 Real.pi | Real.cos x = w}
  let S₂ : Set ℝ := (fun u ↦ 2 * Real.pi - u) '' S₁
  have hS₁_sub : S₁.Subsingleton := fun x hx y hy ↦
    Real.strictAntiOn_cos.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have hcount : (S₁ ∪ S₂).Countable := hS₁_sub.countable.union (hS₁_sub.countable.image _)
  have hsub : {x : ℝ | Real.cos x = w} ∩ Set.Ioc 0 (2 * Real.pi) ⊆ S₁ ∪ S₂ := by
    rintro x ⟨hcos, hx1, hx2⟩
    rcases le_or_gt x Real.pi with hle | hgt
    · exact Or.inl ⟨⟨hx1.le, hle⟩, hcos⟩
    · refine Or.inr ⟨2 * Real.pi - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
      have h2pi : Real.cos (2 * Real.pi - x) = Real.cos x := by
        rw [show 2 * Real.pi - x = -x + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [h2pi, hcos]
  rw [measure_mono_null hsub (hcount.measure_zero volume), mul_zero]

/-- Exact measure of $\{x \mid w < \cos x\}$ under `uniformMeasure 0 (2 * π)`. -/
theorem uniformTwoPi_cos_gt (w : ℝ) :
    uniformMeasure 0 (2 * Real.pi) {x : ℝ | w < Real.cos x} =
      ENNReal.ofReal (Real.arccos w / Real.pi) := by
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  rcases le_or_gt w (-1) with hw_low | hw_gt
  · rw [Real.arccos_of_le_neg_one hw_low, div_self Real.pi_ne_zero, ENNReal.ofReal_one]
    have hcompl : ({x : ℝ | w < Real.cos x})ᶜ ⊆ {x : ℝ | Real.cos x = -1} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx ⊢
      linarith [Real.neg_one_le_cos x]
    have hnull_c : uniformMeasure 0 (2 * Real.pi) ({x : ℝ | w < Real.cos x})ᶜ = 0 :=
      measure_mono_null hcompl (uniformTwoPi_cos_eq_null (-1))
    have hm : MeasurableSet {x : ℝ | w < Real.cos x} :=
      isOpen_lt continuous_const Real.continuous_cos |>.measurableSet
    have huniv := prob_compl_eq_one_sub hm (μ := uniformMeasure 0 (2 * Real.pi))
    rw [hnull_c] at huniv
    have hle1 : uniformMeasure 0 (2 * Real.pi) {x : ℝ | w < Real.cos x} ≤ 1 := prob_le_one
    exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp huniv.symm)
  · rcases le_or_gt 1 w with hw_high | hw_lt1
    · rw [Real.arccos_of_one_le hw_high, zero_div, ENNReal.ofReal_zero]
      have hempty : {x : ℝ | w < Real.cos x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (Real.cos_le_one x).trans hw_high
      rw [hempty, measure_empty]
    · set a := Real.arccos w
      have ha_pos : 0 < a := Real.arccos_pos.mpr hw_lt1
      have ha_lt_pi : a < Real.pi := Real.arccos_lt_pi.mpr hw_gt
      have hcos_a : Real.cos a = w := Real.cos_arccos hw_gt.le hw_lt1.le
      have hinter : {x : ℝ | w < Real.cos x} ∩ Set.Ioc 0 (2 * Real.pi) =
          Set.Ioo 0 a ∪ Set.Ioc (2 * Real.pi - a) (2 * Real.pi) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_union, Set.mem_Ioo]
        constructor
        · rintro ⟨hwx, hx0, hx2pi⟩
          rcases lt_or_ge x a with hxa | hax
          · exact Or.inl ⟨hx0, hxa⟩
          · refine Or.inr ⟨?_, hx2pi⟩
            by_contra hle
            push Not at hle
            rcases le_or_gt x Real.pi with hxpi | hxpi
            · have hc_le := Real.strictAntiOn_cos.antitoneOn
                ⟨ha_pos.le, ha_lt_pi.le⟩ ⟨ha_pos.le.trans hax, hxpi⟩ hax
              rw [hcos_a] at hc_le
              linarith
            · have h2x_mem : 2 * Real.pi - x ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
              have hc_le := Real.strictAntiOn_cos.antitoneOn
                ⟨ha_pos.le, ha_lt_pi.le⟩ h2x_mem (by linarith)
              have h2pi_cos : Real.cos (2 * Real.pi - x) = Real.cos x := by
                rw [show 2 * Real.pi - x = -x + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                  Real.cos_add_int_mul_two_pi, Real.cos_neg]
              rw [hcos_a, h2pi_cos] at hc_le
              linarith
        · rintro (⟨hx0, hxa⟩ | ⟨hxa, hx2pi⟩)
          · refine ⟨?_, hx0, by linarith⟩
            have hc_gt := Real.strictAntiOn_cos ⟨hx0.le, (hxa.trans ha_lt_pi).le⟩
              ⟨ha_pos.le, ha_lt_pi.le⟩ hxa
            rwa [hcos_a] at hc_gt
          · refine ⟨?_, by linarith, hx2pi⟩
            have hc_gt := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
              ⟨ha_pos.le, ha_lt_pi.le⟩ (by linarith : 2 * Real.pi - x < a)
            have h2pi_cos : Real.cos (2 * Real.pi - x) = Real.cos x := by
              rw [show 2 * Real.pi - x = -x + ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_add_int_mul_two_pi, Real.cos_neg]
            rwa [hcos_a, h2pi_cos] at hc_gt
      have hdisj : Disjoint (Set.Ioo 0 a) (Set.Ioc (2 * Real.pi - a) (2 * Real.pi)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      rw [uniformMeasure_apply, hinter, measure_union hdisj measurableSet_Ioc,
        Real.volume_Ioo, Real.volume_Ioc, sub_zero,
        show 2 * Real.pi - (2 * Real.pi - a) = a by ring, sub_zero,
        ← ENNReal.ofReal_add ha_pos.le ha_pos.le,
        ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
      congr 1
      field_simp [Real.pi_ne_zero]; ring

theorem arccos_neg_div_pi_eq (u : ℝ) :
    Real.arccos (-u) / Real.pi = 1 / 2 + Real.arcsin (clampUnit u) / Real.pi := by
  rw [arcsin_clampUnit, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg, sub_neg_eq_add]
  field_simp [Real.pi_ne_zero]

/-- **Product-measure Fubini evaluation of the heads region** (proving proof line 538 of Theorem
`\label{thm::probability heads}` with the $\frac{1}{\pi}$ prefactor): for any $\beta \in (0, \pi)$
and any probability measure $\mu_\theta$ concentrated on $(0, \pi)$,
$(\mathcal{U}[0, 2\pi) \otimes \mu_\theta)\{(x, y) \mid -\cos\beta\cos y < \sin\beta\sin y\cos x\}
= \frac{1}{2} + \frac{1}{\pi}\int \arcsin(\mathrm{clampUnit}(\cot\beta\cot y))\,d\mu_\theta(y)$. -/
theorem heads_region_prod_measure_eq {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi)
    (μ_θ : Measure ℝ) [IsProbabilityMeasure μ_θ]
    (hsupp : ∀ᵐ y ∂μ_θ, y ∈ Set.Ioo 0 Real.pi) :
    ((uniformMeasure 0 (2 * Real.pi)).prod μ_θ).real
      {p : ℝ × ℝ | -(Real.cos β * Real.cos p.2) < Real.sin β * Real.sin p.2 * Real.cos p.1} =
      1 / 2 + Real.pi⁻¹ *
        ∫ y, Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))
          ∂μ_θ := by
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  let S : Set (ℝ × ℝ) :=
    {p | -(Real.cos β * Real.cos p.2) < Real.sin β * Real.sin p.2 * Real.cos p.1}
  have hS_meas : MeasurableSet S := by
    refine isOpen_lt ?_ ?_ |>.measurableSet <;> fun_prop
  let φ_fn : ℝ → ℝ := fun y ↦
    1 / 2 + Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) /
      Real.pi
  have hφ_nn : ∀ y, 0 ≤ φ_fn y := fun y ↦ by
    dsimp only [φ_fn]
    have hbds := Real.arcsin_mem_Icc
      (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))
    have hdiv : -(1 / 2) ≤
        Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) /
          Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [hbds.1]
    linarith
  have hφ_le2 : ∀ y, φ_fn y ≤ 2 := fun y ↦ by
    dsimp only [φ_fn]
    have hbds := Real.arcsin_mem_Icc
      (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))
    have hdiv :
        Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) /
          Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [hbds.2]
    linarith
  have hφ_int : Integrable φ_fn μ_θ := by
    have hmeas_q : Measurable (fun y : ℝ ↦
        (Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)) := by fun_prop
    have hm : AEStronglyMeasurable φ_fn μ_θ :=
      (measurable_const.add
        ((Real.continuous_arcsin.comp continuous_clampUnit).measurable.comp hmeas_q
          |>.div_const Real.pi)).aestronglyMeasurable
    exact Integrable.of_bound hm 2 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hφ_nn y)]; exact hφ_le2 y)
  have hslice_ae : (fun y ↦ uniformMeasure 0 (2 * Real.pi) ((fun x ↦ (x, y)) ⁻¹' S)) =ᵐ[μ_θ]
      fun y ↦ ENNReal.ofReal (φ_fn y) := by
    filter_upwards [hsupp] with y hy
    have hsin_pos : 0 < Real.sin β * Real.sin y :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
        (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    have hpre : (fun x ↦ (x, y)) ⁻¹' S =
        {x : ℝ | -((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)) < Real.cos x} := by
      ext x
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [div_mul_div_comm, ← neg_div, div_lt_iff₀' hsin_pos]
    rw [hpre, uniformTwoPi_cos_gt, arccos_neg_div_pi_eq]
  rw [measureReal_def, Measure.prod_apply_symm hS_meas, lintegral_congr_ae hslice_ae,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ_nn) hφ_int.aestronglyMeasurable]
  have hint_arcsin : Integrable (fun y ↦
      Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))) μ_θ := by
    have hmeas_q : Measurable (fun y : ℝ ↦
        (Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)) := by fun_prop
    exact Integrable.of_bound
      ((Real.continuous_arcsin.comp continuous_clampUnit).measurable.comp hmeas_q
        |>.aestronglyMeasurable)
      (Real.pi / 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact Real.arcsin_mem_Icc _)
  dsimp only [φ_fn]
  rw [integral_add (integrable_const _) (hint_arcsin.div_const Real.pi),
    integral_const, probReal_univ, one_smul, integral_div]
  simp only [div_eq_inv_mul]

/-- **Compiled-source counterexample to the $\frac{1}{\pi^2}$ prefactor in Eq. (42) and Corollary
4.4.1 Eq. (47) (`main.tex` lines 514, 565)**: for $\beta = \pi/4$ and any probability measure
$\mu_\theta$ concentrated on $(0, \pi/4]$, the true product-measure heads probability equals $1$
(matching proof line 538), whereas Eq. (42) with $\frac{1}{\pi^2}$ gives
$\frac{1}{2} + \frac{1}{2\pi} < 1$. -/
theorem literal_eq36_prefactor_false (μ_θ : Measure ℝ) [IsProbabilityMeasure μ_θ]
    (hsupp : ∀ᵐ y ∂μ_θ, y ∈ Set.Ioc 0 (Real.pi / 4)) :
    let β := Real.pi / 4
    let p_true := ((uniformMeasure 0 (2 * Real.pi)).prod μ_θ).real
      {p : ℝ × ℝ | -(Real.cos β * Real.cos p.2) < Real.sin β * Real.sin p.2 * Real.cos p.1}
    let p_eq36 := 1 / 2 + (Real.pi ^ 2)⁻¹ *
      ∫ y, Real.arcsin (min 1 ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) ∂μ_θ
    p_true = 1 ∧ p_eq36 = 1 / 2 + (2 * Real.pi)⁻¹ ∧ p_eq36 < p_true := by
  intro β p_true p_eq36
  have hβ : β ∈ Set.Ioo 0 Real.pi :=
    ⟨by dsimp [β]; positivity, by dsimp [β]; linarith [Real.pi_pos]⟩
  have hcot_β : Real.cos β / Real.sin β = 1 := by
    dsimp only [β]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  have hsupp_Ioo : ∀ᵐ y ∂μ_θ, y ∈ Set.Ioo 0 Real.pi := by
    filter_upwards [hsupp] with y hy
    exact ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  have hcot_ge1 : ∀ y ∈ Set.Ioc 0 (Real.pi / 4), 1 ≤ Real.cos y / Real.sin y := fun y hy ↦ by
    have hsin_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    rw [one_le_div hsin_pos]
    have hsin_le : Real.sin y ≤ Real.sin (Real.pi / 4) := by
      rcases hy.2.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [hy.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hlt).le
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos y :=
      Real.strictAntiOn_cos.antitoneOn ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hy.2
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four] at hsin_le
    exact hsin_le.trans hcos_ge
  have hae_clamp : (fun y ↦ Real.arcsin (clampUnit
      ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))) =ᵐ[μ_θ] fun _ ↦ Real.pi / 2 := by
    filter_upwards [hsupp] with y hy
    rw [hcot_β, one_mul, clampUnit_def, min_eq_left (hcot_ge1 y hy),
      max_eq_right (by norm_num), Real.arcsin_one]
  have hae_min : (fun y ↦ Real.arcsin (min 1
      ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))) =ᵐ[μ_θ] fun _ ↦ Real.pi / 2 := by
    filter_upwards [hsupp] with y hy
    rw [hcot_β, one_mul, min_eq_left (hcot_ge1 y hy), Real.arcsin_one]
  have hp_true : p_true = 1 := by
    dsimp only [p_true]
    rw [heads_region_prod_measure_eq hβ μ_θ hsupp_Ioo, integral_congr_ae hae_clamp,
      integral_const, probReal_univ, one_smul]
    field_simp [Real.pi_ne_zero]; ring
  have hp_eq36 : p_eq36 = 1 / 2 + (2 * Real.pi)⁻¹ := by
    dsimp only [p_eq36]
    rw [integral_congr_ae hae_min, integral_const, probReal_univ, one_smul]
    field_simp [Real.pi_ne_zero]
  refine ⟨hp_true, hp_eq36, ?_⟩
  rw [hp_true, hp_eq36]
  have hpi_gt : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hinv_lt : (2 * Real.pi)⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  linarith

end PrecessionSliceAndFubini

/-! ### 3. Dynamical Limiting Probability of Heads (Theorem 4.4 & Fair Region) -/

section DynamicalHeadsProbability

/-- Limiting probability of heads for a uniform coin (Eq. (43), Diaconis–Holmes–Montgomery
Theorem 2). -/
noncomputable def limitingProbHeadsUniform (β θ₀ : ℝ) : ℝ :=
  1 / 2 + Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos θ₀ / Real.sin θ₀))) /
    Real.pi

/-- True limiting probability of heads for a non-uniform coin along its periodic nutation orbit
$\theta_1(\tau)$. -/
noncomputable def limitingProbHeadsNonUniform (c : CoinInertia) (β φ₀ θ₀ : ℝ) : ℝ :=
  1 / 2 + (Real.pi * coinPeriod c φ₀ θ₀)⁻¹ *
    ∫ τ in (0 : ℝ)..coinPeriod c φ₀ θ₀,
      Real.arcsin (clampUnit ((Real.cos β / Real.sin β) *
        (Real.cos (coinTheta c 1 φ₀ θ₀ τ) / Real.sin (coinTheta c 1 φ₀ θ₀ τ))))

theorem limitingProbHeadsUniform_def (β θ₀ : ℝ) :
    limitingProbHeadsUniform β θ₀ =
      1 / 2 + Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos θ₀ / Real.sin θ₀))) /
        Real.pi := rfl

theorem limitingProbHeadsNonUniform_def (c : CoinInertia) (β φ₀ θ₀ : ℝ) :
    limitingProbHeadsNonUniform c β φ₀ θ₀ =
      1 / 2 + (Real.pi * coinPeriod c φ₀ θ₀)⁻¹ *
        ∫ τ in (0 : ℝ)..coinPeriod c φ₀ θ₀,
          Real.arcsin (clampUnit ((Real.cos β / Real.sin β) *
            (Real.cos (coinTheta c 1 φ₀ θ₀ τ) / Real.sin (coinTheta c 1 φ₀ θ₀ τ)))) := rfl

/-- **Theorem `\label{thm::probability heads}` for uniform coins (Eq. (43),
Diaconis–Holmes–Montgomery)**: for any uniform coin $I_x = I_y < I_z$, any initial normal tilt
$\beta \in (0, \pi)$, any $\theta_0 \in (0, \pi)$, and any angular-momentum magnitude $L$ with
`charFun (P.map L) → 0`, $\lim_{t\to\infty} \mathbb{P}(n_z^r(t) > 0) =
\frac{1}{2} + \frac{1}{\pi}\arcsin(\mathrm{clampUnit}(\cot\beta\cot\theta_0))$. -/
theorem tendsto_prob_heads_isUniform {c : CoinInertia} (hc : c.IsUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi)
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α β
      (coinPhi c (L ω) φ₀ θ₀ t) (coinTheta c (L ω) φ₀ θ₀ t) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) 2})
      atTop (𝓝 (limitingProbHeadsUniform β θ₀)) := by
  have hdist := uniform_coin_psi_tendstoInDistribution hc hL hchar φ₀ hθ₀ ψ₀
  have : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hsin_pos : 0 < Real.sin β * Real.sin θ₀ :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
      (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
  set u := (Real.cos β / Real.sin β) * (Real.cos θ₀ / Real.sin θ₀)
  let E : Set ℝ := {x | -u < Real.cos x}
  have hbdry : uniformMeasure 0 (2 * Real.pi) (frontier E) = 0 :=
    measure_mono_null (frontier_lt_subset_eq continuous_const Real.continuous_cos |>.trans
      fun x hx ↦ hx.symm) (uniformTwoPi_cos_eq_null (-u))
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hdist.tendsto (E := E) (by simpa [Measure.map_id] using hbdry)
  have hlim_real := (ENNReal.tendsto_toReal (by simp [Measure.map_id])).comp hport
  have hrhs : ((⟨(uniformMeasure 0 (2 * Real.pi)).map id, inferInstance⟩ :
      ProbabilityMeasure ℝ) : Measure ℝ).real E = limitingProbHeadsUniform β θ₀ := by
    change ((uniformMeasure 0 (2 * Real.pi)).map id E).toReal = _
    rw [Measure.map_id, uniformTwoPi_cos_gt, arccos_neg_div_pi_eq,
      ENNReal.toReal_ofReal (by
        have hb := Real.arcsin_mem_Icc (clampUnit u)
        have hd : -(1 / 2) ≤ Real.arcsin (clampUnit u) / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]; linarith [hb.1]
        linarith)]
    rfl
  change Tendsto _ atTop _
  rw [← hrhs]
  refine hlim_real.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  change (P.map (fun ω ↦ Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t)) E).toReal =
    P.real _
  have hE_meas : MeasurableSet E :=
    isOpen_lt continuous_const Real.continuous_cos |>.measurableSet
  rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable t) hE_meas, measureReal_def]
  congr 2
  ext ω
  simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, heads_up_iff,
    coinTheta_of_isUniform hc (L ω) φ₀ hθ₀ t]
  have hcos_mod : Real.cos (Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t)) =
      Real.cos (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) := by
    have hsp : coinPsi c (L ω) φ₀ θ₀ ψ₀ t =
        Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) +
          ⌊coinPsi c (L ω) φ₀ θ₀ ψ₀ t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Real.modPos_def, Int.fract]
      field_simp [Real.two_pi_pos.ne']; ring
    conv_rhs => rw [hsp]
    rw [Real.cos_add_int_mul_two_pi]
  rw [hcos_mod]
  dsimp only [u]
  rw [div_mul_div_comm, ← neg_div, div_lt_iff₀' hsin_pos]

/-- **Repaired Theorem `\label{thm::probability heads}` for non-uniform coins**: for any
non-uniform coin $I_x < I_y < I_z$, any $\beta \in (0, \pi)$, any non-resonant initial state
$(\varphi_0, \theta_0)$ with $\theta_0 \in (0, \pi)$, $c_1 \neq 0$, $0 < c_2$, and
$\Delta_\psi / (2\pi) \notin \mathbb{Q}$, and any $L$ with `charFun (P.map L) → 0`,
$\lim_{t\to\infty} \mathbb{P}(n_z^r(t) > 0) = \mathrm{limitingProbHeadsNonUniform}(c, \beta,
\varphi_0, \theta_0)$. -/
theorem tendsto_prob_heads_nonUniform {c : CoinInertia} (hc : c.IsNonUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi)
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ ≠ 0) (hc2 : 0 < nutationC2 c φ₀ θ₀)
    (hirr : Irrational (coinPsi c 1 φ₀ θ₀ 0 (coinPeriod c φ₀ θ₀) / (2 * Real.pi)))
    (ψ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α β
      (coinPhi c (L ω) φ₀ θ₀ t) (coinTheta c (L ω) φ₀ θ₀ t) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) 2})
      atTop (𝓝 (limitingProbHeadsNonUniform c β φ₀ θ₀)) := by
  have hdist := tendstoInDistribution_coinPsi_and_timeMod_of_irrational hc hL hchar φ₀ hθ₀ hc1 hc2
    hirr ψ₀
  set T₁ := coinPeriod c φ₀ θ₀
  have hT_pos := coinPeriod_pos hc φ₀ hθ₀ hc1 hc2
  obtain ⟨hsol1, hθ_mem, _⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0
  have hθ_cont : Continuous (coinTheta c 1 φ₀ θ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hsol1.2.2 s).continuousAt
  have hθ_per : Function.Periodic (coinTheta c 1 φ₀ θ₀) T₁ :=
    (coinTheta_and_trigPhi_periodic hc φ₀ hθ₀ hc1 hc2).1
  let θ_resc : ℝ → ℝ := fun v₁ ↦ coinTheta c 1 φ₀ θ₀ ((T₁ / (2 * Real.pi)) * v₁)
  have hθ_resc_cont : Continuous θ_resc :=
    hθ_cont.comp (continuous_const.mul continuous_id)
  let g : (Fin 2 → ℝ) → ℝ := fun v ↦
    Real.sin β * Real.sin (θ_resc (v 1)) * Real.cos (v 0) +
      Real.cos β * Real.cos (θ_resc (v 1))
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact ((continuous_const.mul (Real.continuous_sin.comp
      (hθ_resc_cont.comp (continuous_apply 1)))).mul
      (Real.continuous_cos.comp (continuous_apply 0))).add
      (continuous_const.mul (Real.continuous_cos.comp (hθ_resc_cont.comp (continuous_apply 1))))
  let E : Set (Fin 2 → ℝ) := {v | 0 < g v}
  have hE_meas : MeasurableSet E := isOpen_lt continuous_const hg_cont |>.measurableSet
  let μ₁ := uniformMeasure 0 (2 * Real.pi)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hmp := measurePreserving_finTwoArrow μ₁
  let Z : ℝ × ℝ → ℝ := fun p ↦
    Real.sin β * Real.sin (θ_resc p.2) * Real.cos p.1 + Real.cos β * Real.cos (θ_resc p.2)
  have hZ_cont : Continuous Z := by
    dsimp only [Z]
    exact ((continuous_const.mul (Real.continuous_sin.comp
      (hθ_resc_cont.comp continuous_snd))).mul
      (Real.continuous_cos.comp continuous_fst)).add
      (continuous_const.mul (Real.continuous_cos.comp (hθ_resc_cont.comp continuous_snd)))
  have hbdry : (uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos :
      Measure (Fin 2 → ℝ)) (frontier E) = 0 := by
    have hsub : frontier E ⊆ MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | Z p = 0} := by
      refine (frontier_lt_subset_eq continuous_const hg_cont).trans fun v hv ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.finTwoArrow_apply, Z, g]
        at hv ⊢
      exact hv.symm
    have hZ0_meas : MeasurableSet {p : ℝ × ℝ | Z p = 0} :=
      isClosed_eq hZ_cont continuous_const |>.measurableSet
    have hprod_null : (μ₁.prod μ₁) {p : ℝ × ℝ | Z p = 0} = 0 := by
      rw [Measure.prod_apply_symm hZ0_meas]
      have hslice0 : ∀ y : ℝ, μ₁ {a : ℝ | Z (a, y) = 0} = 0 := fun y ↦ by
        have hsin_pos : 0 < Real.sin β * Real.sin (θ_resc y) :=
          mul_pos (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
            (Real.sin_pos_of_pos_of_lt_pi (hθ_mem _).1 (hθ_mem _).2)
        have hpre : {a : ℝ | Z (a, y) = 0} =
            {x : ℝ | Real.cos x = -(Real.cos β * Real.cos (θ_resc y)) /
              (Real.sin β * Real.sin (θ_resc y))} := by
          ext x
          simp only [Set.mem_ofPred_eq, Z]
          constructor <;> intro h
          · rw [eq_div_iff hsin_pos.ne']; linarith
          · have hm := (eq_div_iff hsin_pos.ne').mp h; linarith
        rw [hpre]
        exact uniformTwoPi_cos_eq_null _
      simp [hslice0]
    rw [coe_uniformBoxProbabilityMeasure]
    refine measure_mono_null hsub ?_
    change (Measure.pi fun _ : Fin 2 ↦ μ₁) (MeasurableEquiv.finTwoArrow ⁻¹' {p | Z p = 0}) = 0
    rw [hmp.measure_preimage hZ0_meas.nullMeasurableSet, hprod_null]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hdist.tendsto (E := E) (by simpa [Measure.map_id] using hbdry)
  have hlim_real := (ENNReal.tendsto_toReal (by simp [Measure.map_id])).comp hport
  have hrhs : (((⟨(uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos :
      Measure (Fin 2 → ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (Fin 2 → ℝ)) :
      Measure (Fin 2 → ℝ))).real E = limitingProbHeadsNonUniform c β φ₀ θ₀ := by
    change ((uniformBoxProbabilityMeasure (Fin 2) Real.two_pi_pos :
      Measure (Fin 2 → ℝ)).map id E).toReal = _
    rw [Measure.map_id, coe_uniformBoxProbabilityMeasure]
    let E_prod : Set (ℝ × ℝ) :=
      {p | -(Real.cos β * Real.cos p.2) < Real.sin β * Real.sin p.2 * Real.cos p.1}
    have hE_prod_meas : MeasurableSet E_prod := by
      refine isOpen_lt ?_ ?_ |>.measurableSet <;> fun_prop
    have hmap_θ : Measurable θ_resc := hθ_resc_cont.measurable
    have : IsProbabilityMeasure (μ₁.map θ_resc) :=
      ⟨by rw [Measure.map_apply hmap_θ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hsupp_θ : ∀ᵐ y ∂(μ₁.map θ_resc), y ∈ Set.Ioo 0 Real.pi :=
      (ae_map_iff hmap_θ.aemeasurable measurableSet_Ioo).mpr (ae_of_all _ fun _ ↦ hθ_mem _)
    have hpre_eq : E = MeasurableEquiv.finTwoArrow ⁻¹'
        ((Prod.map id θ_resc) ⁻¹' E_prod) := by
      ext v
      simp only [E, E_prod, g, Set.mem_preimage, Set.mem_ofPred_eq,
        MeasurableEquiv.finTwoArrow_apply, Prod.map_apply, id_eq]
      constructor <;> intro h <;> linarith
    have hprod_map : (μ₁.prod μ₁).map (Prod.map id θ_resc) = μ₁.prod (μ₁.map θ_resc) := by
      rw [← Measure.map_prod_map μ₁ μ₁ measurable_id hmap_θ, Measure.map_id]
    have hmeas_E : (Measure.pi fun _ : Fin 2 ↦ μ₁) E =
        (μ₁.prod (μ₁.map θ_resc)) E_prod := by
      rw [hpre_eq, hmp.measure_preimage
        ((measurable_id.prodMap hmap_θ hE_prod_meas).nullMeasurableSet),
        ← Measure.map_apply (measurable_id.prodMap hmap_θ) hE_prod_meas, hprod_map]
    rw [hmeas_E, ← measureReal_def, heads_region_prod_measure_eq hβ (μ₁.map θ_resc) hsupp_θ]
    have hmeas_ig : Measurable (fun y : ℝ ↦ Real.arcsin
        (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)))) := by
      have hq : Measurable (fun y : ℝ ↦
          (Real.cos β / Real.sin β) * (Real.cos y / Real.sin y)) := by fun_prop
      exact (Real.continuous_arcsin.comp continuous_clampUnit).measurable.comp hq
    rw [integral_map hmap_θ.aemeasurable hmeas_ig.aestronglyMeasurable,
      integral_uniformMeasure Real.two_pi_pos.le, sub_zero, smul_eq_mul]
    let h_tau : ℝ → ℝ := fun τ ↦ Real.arcsin (clampUnit ((Real.cos β / Real.sin β) *
      (Real.cos (coinTheta c 1 φ₀ θ₀ τ) / Real.sin (coinTheta c 1 φ₀ θ₀ τ))))
    have hsub := intervalIntegral.integral_comp_mul_left h_tau
      (div_pos hT_pos Real.two_pi_pos).ne' (a := 0) (b := 2 * Real.pi)
    rw [mul_zero, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hsub
    dsimp only [θ_resc]
    change 1 / 2 + Real.pi⁻¹ * ((2 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..2 * Real.pi, h_tau (T₁ / (2 * Real.pi) * x)) = _
    rw [hsub, limitingProbHeadsNonUniform_def]
    simp only [smul_eq_mul]
    dsimp only [h_tau]
    field_simp [Real.pi_ne_zero, hT_pos.ne']
  change Tendsto _ atTop _
  rw [← hrhs]
  refine hlim_real.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  change (P.map _ E).toReal = P.real _
  rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable t) hE_meas, measureReal_def]
  congr 2
  ext ω
  simp only [E, g, Set.mem_preimage, Set.mem_ofPred_eq, heads_up_iff,
    Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
  have hcos_mod : Real.cos (Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t)) =
      Real.cos (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) := by
    have hsp : coinPsi c (L ω) φ₀ θ₀ ψ₀ t =
        Real.modPos (2 * Real.pi) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) +
          ⌊coinPsi c (L ω) φ₀ θ₀ ψ₀ t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Real.modPos_def, Int.fract]
      field_simp [Real.two_pi_pos.ne']; ring
    conv_rhs => rw [hsp]
    rw [Real.cos_add_int_mul_two_pi]
  have hθ_mod : θ_resc (Real.modPos (2 * Real.pi) (2 * Real.pi / T₁ * (t * L ω))) =
      coinTheta c (L ω) φ₀ θ₀ t := by
    dsimp only [θ_resc]
    have harg : T₁ / (2 * Real.pi) *
        Real.modPos (2 * Real.pi) (2 * Real.pi / T₁ * (t * L ω)) =
        t * L ω - (⌊2 * Real.pi / T₁ * (t * L ω) / (2 * Real.pi)⌋ : ℝ) * T₁ := by
      rw [Real.modPos_def, Int.fract]
      field_simp [Real.two_pi_pos.ne', hT_pos.ne']
      rw [mul_sub, mul_div_cancel₀ _ hT_pos.ne']
    rw [harg, hθ_per.sub_int_mul_eq, mul_comm t (L ω),
      ← coinTheta_eq_one_mul (Or.inr hc) (L ω) φ₀ hθ₀ t]
  rw [hcos_mod, hθ_mod]
  constructor <;> intro h <;> linarith

/-- Major-axis stationary spin when $\theta_0 = \pi / 2$ and $\sin\varphi_0 = 0$:
$\theta_t = \pi/2$ and $\psi_t = \psi_0 + \|\bm{L}\| I_x^{-1} t$. -/
theorem coinAngles_of_sin_phi_zero_pi_div_two {c : CoinInertia}
    (hc : c.IsUniform ∨ c.IsNonUniform) (normL φ₀ : ℝ)
    (hsφ : Real.sin φ₀ = 0) (ψ₀ t : ℝ) :
    coinPhi c normL φ₀ (Real.pi / 2) t = φ₀ ∧
      coinTheta c normL φ₀ (Real.pi / 2) t = Real.pi / 2 ∧
      coinPsi c normL φ₀ (Real.pi / 2) ψ₀ t = ψ₀ + normL * c.Ix⁻¹ * t := by
  have hcφ_sq : Real.cos φ₀ ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq φ₀; rw [hsφ] at h; linarith
  have hsol : IsEulerAngleSolution c normL (fun _ ↦ φ₀) (fun _ ↦ Real.pi / 2)
      (fun s ↦ ψ₀ + normL * c.Ix⁻¹ * s) := by
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · refine (((hasDerivAt_id s).const_mul (normL * c.Ix⁻¹)).const_add ψ₀).congr_deriv ?_
      rw [hcφ_sq, hsφ, zero_pow two_ne_zero, zero_div, add_zero, one_div]; ring
    · refine (hasDerivAt_const s φ₀).congr_deriv ?_
      rw [Real.cos_pi_div_two]; ring
    · refine (hasDerivAt_const s (Real.pi / 2)).congr_deriv ?_
      rw [Real.sin_two_mul, hsφ]; ring
  have hθ_pi : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
  have heq := eq_coinAngles_of_isEulerAngleSolution hc hθ_pi hsol (ψ₀ := ψ₀) ⟨rfl, rfl, by simp⟩ t
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

/-- **Fair-region cancellation (`limitingProbHeadsNonUniform = 1 / 2` for all $c_1 < 0$)**:
in the fair region $c_1(\varphi_0, \theta_0) < 0$, `limitingProbHeadsNonUniform c β φ₀ θ₀ = 1 / 2`
unconditionally (both on non-stationary orbits $0 < c_2$ via $\theta_1(\tau + T_1/2) =
\pi - \theta_1(\tau)$ and at the stationary major-axis spin $c_2 = 0$). -/
theorem limitingProbHeadsNonUniform_eq_half_of_nutationC1_neg {c : CoinInertia}
    (hc : c.IsNonUniform) (β φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ < 0) :
    limitingProbHeadsNonUniform c β φ₀ θ₀ = 1 / 2 := by
  have hc2_nn : 0 ≤ nutationC2 c φ₀ θ₀ := by
    rw [nutationC2_def]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg
      (div_nonneg hc.inv_ix_sub_inv_iy_pos.le hc.inv_ix_sub_inv_iz_pos.le) (sq_nonneg _))
      (sq_nonneg _))
  rcases hc2_nn.eq_or_lt with hc2_zero | hc2_pos
  · have hcos0 : Real.cos θ₀ = 0 := by
      rw [nutationC2_def] at hc2_zero
      have hterm_nn : 0 ≤ (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) *
          Real.sin φ₀ ^ 2 * Real.sin θ₀ ^ 2 :=
        mul_nonneg (mul_nonneg
          (div_nonneg hc.inv_ix_sub_inv_iy_pos.le hc.inv_ix_sub_inv_iz_pos.le) (sq_nonneg _))
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (Real.cos θ₀)])
    have hθ_eq : θ₀ = Real.pi / 2 :=
      Real.strictAntiOn_cos.injOn ⟨hθ₀.1.le, hθ₀.2.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos0.trans Real.cos_pi_div_two.symm)
    have hsφ0 : Real.sin φ₀ = 0 := by
      have hdiv_pos : 0 < (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) :=
        div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_ix_sub_inv_iz_pos
      have hsθ_pos : 0 < Real.sin θ₀ ^ 2 :=
        sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
      rw [nutationC2_def, hcos0, zero_pow two_ne_zero, zero_add] at hc2_zero
      have hmul0 := (mul_eq_zero.mp hc2_zero.symm).resolve_right hsθ_pos.ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hdiv_pos.ne')
    subst hθ_eq
    rw [limitingProbHeadsNonUniform_def]
    have hzero_ig : ∀ τ, Real.arcsin (clampUnit ((Real.cos β / Real.sin β) *
        (Real.cos (coinTheta c 1 φ₀ (Real.pi / 2) τ) /
          Real.sin (coinTheta c 1 φ₀ (Real.pi / 2) τ)))) = 0 := fun τ ↦ by
      rw [(coinAngles_of_sin_phi_zero_pi_div_two (Or.inr hc) 1 φ₀ hsφ0 0 τ).2.1,
        Real.cos_pi_div_two, zero_div, mul_zero, clampUnit_def]
      norm_num
    simp [hzero_ig]
  · obtain ⟨hsol1, hθ_mem, _⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ₀ 0
    have hθ_cont : Continuous (coinTheta c 1 φ₀ θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hsol1.2.2 s).continuousAt
    have hhalf := fun τ ↦
      (coinAngMomUnit_halfPeriod_of_nutationC1_neg hc φ₀ hθ₀ hc1 hc2_pos τ).2.2.2.1
    set T₁ := coinPeriod c φ₀ θ₀
    let f : ℝ → ℝ := fun τ ↦ Real.arcsin (clampUnit ((Real.cos β / Real.sin β) *
      (Real.cos (coinTheta c 1 φ₀ θ₀ τ) / Real.sin (coinTheta c 1 φ₀ θ₀ τ))))
    have hf_cont : Continuous f := by
      refine Real.continuous_arcsin.comp (continuous_clampUnit.comp
        (continuous_const.mul ((Real.continuous_cos.comp hθ_cont).div
          (Real.continuous_sin.comp hθ_cont) fun s ↦
            (Real.sin_pos_of_pos_of_lt_pi (hθ_mem s).1 (hθ_mem s).2).ne')))
    have hf_anti : ∀ τ, f (τ + T₁ / 2) = -f τ := fun τ ↦ by
      dsimp only [f]
      rw [hhalf τ, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, mul_neg,
        clampUnit_neg, Real.arcsin_neg]
    have hsplit : (∫ τ in (0 : ℝ)..T₁, f τ) =
        (∫ τ in (0 : ℝ)..T₁ / 2, f τ) + ∫ τ in T₁ / 2..T₁, f τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
    have hsecond : (∫ τ in T₁ / 2..T₁, f τ) = -(∫ τ in (0 : ℝ)..T₁ / 2, f τ) := by
      have hcomp := intervalIntegral.integral_comp_add_right f (T₁ / 2) (a := 0) (b := T₁ / 2)
      rw [zero_add, add_halves] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun τ _ ↦ hf_anti τ
    rw [limitingProbHeadsNonUniform_def]
    change 1 / 2 + (Real.pi * T₁)⁻¹ * ∫ τ in (0 : ℝ)..T₁, f τ = 1 / 2
    rw [hsplit, hsecond, add_neg_cancel, mul_zero, add_zero]

/-- **Dynamical fair-region theorem (Theorem 4.4 in `fairRegion c`)**: for any non-uniform coin,
any $\beta \in (0, \pi)$, any non-resonant fair-region state $(\varphi_0, \theta_0)$ with
$c_1 < 0$, $0 < c_2$, and $\Delta_\psi / (2\pi) \notin \mathbb{Q}$, and any $L$ with
`charFun (P.map L) → 0`, $\lim_{t\to\infty} \mathbb{P}(n_z^r(t) > 0) = 1 / 2$. -/
theorem tendsto_prob_heads_fair_half {c : CoinInertia} (hc : c.IsNonUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi)
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hc1 : nutationC1 c φ₀ θ₀ < 0) (hc2 : 0 < nutationC2 c φ₀ θ₀)
    (hirr : Irrational (coinPsi c 1 φ₀ θ₀ 0 (coinPeriod c φ₀ θ₀) / (2 * Real.pi)))
    (ψ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α β
      (coinPhi c (L ω) φ₀ θ₀ t) (coinTheta c (L ω) φ₀ θ₀ t) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) 2})
      atTop (𝓝 (1 / 2)) := by
  rw [← limitingProbHeadsNonUniform_eq_half_of_nutationC1_neg hc β φ₀ hθ₀ hc1]
  exact tendsto_prob_heads_nonUniform hc hL hchar α hβ φ₀ hθ₀ hc1.ne hc2 hirr ψ₀

/-- **Paper Eqs. (44)–(45) symmetric-PDF integral cancellation**: in the fair region $c_1 < 0$,
reflection $y \mapsto \pi - y$ cancels the integral of
$\arcsin(\mathrm{clampUnit}(\cot\beta\cot y))\,f_\theta(y)$ over $[\theta_m, \theta_M]$
identically. -/
theorem paper_fair_integral_zero {c : CoinInertia} (β φ₀ θ₀ : ℝ)
    (hc1 : nutationC1 c φ₀ θ₀ < 0) :
    (∫ y in thetaMin c φ₀ θ₀..thetaMax c φ₀ θ₀,
      Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) *
        paperThetaPDF c φ₀ θ₀ y) = 0 := by
  have hsum : thetaMin c φ₀ θ₀ + thetaMax c φ₀ θ₀ = Real.pi := by
    rw [thetaMin_def, thetaMax_def]; simp [hc1]
  let F : ℝ → ℝ := fun y ↦
    Real.arcsin (clampUnit ((Real.cos β / Real.sin β) * (Real.cos y / Real.sin y))) *
      paperThetaPDF c φ₀ θ₀ y
  have hcomp := intervalIntegral.integral_comp_sub_left F Real.pi
    (a := thetaMin c φ₀ θ₀) (b := thetaMax c φ₀ θ₀)
  have hbounds : Real.pi - thetaMax c φ₀ θ₀ = thetaMin c φ₀ θ₀ ∧
      Real.pi - thetaMin c φ₀ θ₀ = thetaMax c φ₀ θ₀ := ⟨by linarith, by linarith⟩
  rw [hbounds.1, hbounds.2] at hcomp
  have hneg : (∫ y in thetaMin c φ₀ θ₀..thetaMax c φ₀ θ₀, F (Real.pi - y)) =
      -(∫ y in thetaMin c φ₀ θ₀..thetaMax c φ₀ θ₀, F y) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [F]
    rw [paperThetaPDF_symm_of_nutationC1_neg φ₀ θ₀ hc1 y, Real.cos_pi_sub, Real.sin_pi_sub,
      neg_div, mul_neg, clampUnit_neg, Real.arcsin_neg, neg_mul]
  linarith

end DynamicalHeadsProbability

/-! ### 4. Straight-Up Tosses, Keller Flip, $\beta = \theta_0 = \pi/4$, and Half-Dollar Witness -/

section StraightUpAndHalfDollar

/-- **Corollary `\label{col::probability straight}` for uniform coins (Eq. (48))**: for a coin
starting heads-up ($\beta = \theta_0 \in (0, \pi)$), a uniform coin has limiting heads probability
$\frac{1}{2} + \frac{1}{\pi}\arcsin(\min(1, \cot^2\theta_0))$. -/
theorem tendsto_prob_heads_straight_up_isUniform {c : CoinInertia} (hc : c.IsUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (α φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (ψ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α θ₀
      (coinPhi c (L ω) φ₀ θ₀ t) (coinTheta c (L ω) φ₀ θ₀ t) (coinPsi c (L ω) φ₀ θ₀ ψ₀ t) 2})
      atTop (𝓝 (1 / 2 + Real.arcsin (min 1 ((Real.cos θ₀ / Real.sin θ₀) ^ 2)) / Real.pi)) := by
  have h := tendsto_prob_heads_isUniform hc hL hchar α hθ₀ φ₀ hθ₀ ψ₀
  rw [limitingProbHeadsUniform_def, ← sq,
    clampUnit_eq_min_of_neg_one_le ((by norm_num : (-1 : ℝ) ≤ 0).trans (sq_nonneg _))] at h
  exact h

/-- **Keller flip ($\theta_0 = \pi / 2$)**: when the angular momentum lies in the plane of the coin
($\theta_0 = \pi / 2$), both uniform coins and stationary major-axis non-uniform flips
($\sin\varphi_0 = 0$) converge unconditionally to fair heads probability $1 / 2$. -/
theorem keller_flip_prob_half {c : CoinInertia} (hc : c.IsUniform ∨ c.IsNonUniform)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : AEMeasurable L P)
    (hchar : Tendsto (charFun (P.map L)) (cocompact ℝ) (𝓝 0))
    (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 Real.pi) (φ₀ : ℝ)
    (hstat : c.IsUniform ∨ Real.sin φ₀ = 0) (ψ₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α β
      (coinPhi c (L ω) φ₀ (Real.pi / 2) t) (coinTheta c (L ω) φ₀ (Real.pi / 2) t)
      (coinPsi c (L ω) φ₀ (Real.pi / 2) ψ₀ t) 2})
      atTop (𝓝 (1 / 2)) := by
  rcases hstat with hunif | hsφ0
  · have h := tendsto_prob_heads_isUniform hunif hL hchar α hβ φ₀
      ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩ ψ₀
    rw [limitingProbHeadsUniform_def, Real.cos_pi_div_two, zero_div, mul_zero,
      clampUnit_def] at h
    simpa using h
  · have hp := hc.elim CoinInertia.IsUniform.isPhysical CoinInertia.IsNonUniform.isPhysical
    let c_unif : CoinInertia := ⟨c.Ix, c.Ix, c.Iz⟩
    have hc_unif : c_unif.IsUniform := by
      rw [CoinInertia.isUniform_iff]
      dsimp only [c_unif]
      refine ⟨hp.1, rfl, ?_⟩
      rcases hc with hu | hnu
      · exact hu.2.1 ▸ hu.2.2
      · exact hnu.2.1.trans hnu.2.2
    have h := tendsto_prob_heads_isUniform hc_unif hL hchar α hβ φ₀
      ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩ ψ₀
    rw [limitingProbHeadsUniform_def, Real.cos_pi_div_two, zero_div, mul_zero,
      clampUnit_def] at h
    have hlim : Tendsto (fun t : ℝ ↦ P.real {ω | 0 < normalVecRef α β
        (coinPhi c_unif (L ω) φ₀ (Real.pi / 2) t) (coinTheta c_unif (L ω) φ₀ (Real.pi / 2) t)
        (coinPsi c_unif (L ω) φ₀ (Real.pi / 2) ψ₀ t) 2}) atTop (𝓝 (1 / 2)) := by
      simpa using h
    refine hlim.congr fun t ↦ ?_
    congr 2; ext ω
    have h1 := coinAngles_of_sin_phi_zero_pi_div_two hc (L ω) φ₀ hsφ0 ψ₀ t
    have h2 := coinAngles_of_sin_phi_zero_pi_div_two (Or.inl hc_unif) (L ω) φ₀ hsφ0 ψ₀ t
    rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

/-- **Section 5 fairness comparison (part 1, uniform coin at $\beta = \theta_0 = \pi/4$)**:
a uniform coin tossed from heads-up with $\beta = \theta_0 = \pi/4$ never turns over and has
limiting heads probability $1$. -/
theorem prob_heads_pi_div_four_uniform_eq_one :
    limitingProbHeadsUniform (Real.pi / 4) (Real.pi / 4) = 1 := by
  rw [limitingProbHeadsUniform_def, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity), one_mul, clampUnit_def]
  norm_num [Real.arcsin_one]
  field_simp [Real.pi_ne_zero]; ring

/-- **Section 5 fairness comparison (part 2, non-uniform coin at $\beta = \theta_0 = \pi/4$)**:
for **every** non-uniform coin $I_x < I_y < I_z$ and every $\varphi_0$ with $\cos\varphi_0 \neq 0$
and $c_1(\varphi_0, \pi/4) \neq 0$, nutation drives $\theta_M(\varphi_0, \pi/4) > \pi/4$, making
the limiting heads probability strictly less than $1$ (`< 1`, and equal to $1/2$ whenever
$c_1(\varphi_0, \pi/4) < 0$). -/
theorem prob_heads_pi_div_four_nonUniform_lt_one {c : CoinInertia} (hc : c.IsNonUniform)
    {φ₀ : ℝ} (hcosφ : Real.cos φ₀ ≠ 0) (hc1_ne : nutationC1 c φ₀ (Real.pi / 4) ≠ 0) :
    limitingProbHeadsNonUniform c (Real.pi / 4) φ₀ (Real.pi / 4) < 1 := by
  have hθ_pi : Real.pi / 4 ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rcases hc1_ne.lt_or_gt with hc1_neg | hc1_pos
  · rw [limitingProbHeadsNonUniform_eq_half_of_nutationC1_neg hc (Real.pi / 4) φ₀ hθ_pi hc1_neg]
    norm_num
  · have hc2_pos : 0 < nutationC2 c φ₀ (Real.pi / 4) :=
      hc1_pos.trans_le ((nutationC1_le_nutationC2 hc φ₀ (Real.pi / 4)).1.trans
        (nutationC1_le_nutationC2 hc φ₀ (Real.pi / 4)).2.1)
    have hT_pos := coinPeriod_pos hc φ₀ hθ_pi hc1_ne hc2_pos
    have hc1_lt_half : nutationC1 c φ₀ (Real.pi / 4) < 1 / 2 := by
      rw [nutationC1_def]
      have hsc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
        constructor <;> [rw [Real.cos_pi_div_four]; rw [Real.sin_pi_div_four]] <;>
          rw [div_pow, Real.sq_sqrt (by norm_num)] <;> norm_num
      rw [hsc.1, hsc.2]
      have hpos_term : 0 < (c.Ix⁻¹ - c.Iy⁻¹) / (c.Iy⁻¹ - c.Iz⁻¹) *
          Real.cos φ₀ ^ 2 * (1 / 2) :=
        mul_pos (mul_pos (div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_iy_sub_inv_iz_pos)
          (sq_pos_of_ne_zero hcosφ)) (by norm_num)
      linarith
    have hθM_mem : thetaMax c φ₀ (Real.pi / 4) ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) := by
      rw [thetaMax_def]
      have hnn : ¬ nutationC1 c φ₀ (Real.pi / 4) < 0 := not_lt.mpr hc1_pos.le
      have hle_pi2 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      simp only [hnn, ↓reduceIte, hle_pi2]
      refine ⟨?_, Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hc1_pos)⟩
      have hcos_lt : Real.sqrt (nutationC1 c φ₀ (Real.pi / 4)) < Real.cos (Real.pi / 4) := by
        have hsq : Real.cos (Real.pi / 4) = Real.sqrt (1 / 2) := by
          rw [Real.cos_pi_div_four, one_div, Real.sqrt_inv, ← one_div]
          field_simp
          rw [Real.sq_sqrt (by norm_num)]
        rw [hsq]
        exact Real.sqrt_lt_sqrt hc1_pos.le hc1_lt_half
      have hnn_sqrt : -1 ≤ Real.sqrt (nutationC1 c φ₀ (Real.pi / 4)) :=
        (by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
      have harc := Real.arccos_lt_arccos hnn_sqrt hcos_lt (Real.cos_le_one _)
      rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
    obtain ⟨_, ⟨t_M, ht_M⟩⟩ := coinTheta_attains_extrema hc one_pos φ₀ hθ_pi hc1_ne
    obtain ⟨hsol1, hθ_mem, _⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ_pi 0
    have hθ_cont : Continuous (coinTheta c 1 φ₀ (Real.pi / 4)) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hsol1.2.2 s).continuousAt
    have hθ_per := (coinTheta_and_trigPhi_periodic hc φ₀ hθ_pi hc1_ne hc2_pos).1
    let f : ℝ → ℝ := fun τ ↦ Real.arcsin (clampUnit
      ((Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) *
        (Real.cos (coinTheta c 1 φ₀ (Real.pi / 4) τ) /
          Real.sin (coinTheta c 1 φ₀ (Real.pi / 4) τ))))
    have hf_cont : Continuous f :=
      Real.continuous_arcsin.comp (continuous_clampUnit.comp
        (continuous_const.mul ((Real.continuous_cos.comp hθ_cont).div
          (Real.continuous_sin.comp hθ_cont) fun s ↦
            (Real.sin_pos_of_pos_of_lt_pi (hθ_mem s).1 (hθ_mem s).2).ne')))
    have hf_per : Function.Periodic f (coinPeriod c φ₀ (Real.pi / 4)) := fun τ ↦ by
      dsimp only [f]; rw [hθ_per τ]
    have hf_lt_at : f t_M < Real.pi / 2 := by
      dsimp only [f]
      rw [ht_M, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), one_mul]
      set y := thetaMax c φ₀ (Real.pi / 4)
      have hsin_gt : Real.cos y < Real.sin y := by
        have hcos_lt : Real.cos y < Real.cos (Real.pi / 4) :=
          Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [hθM_mem.1, Real.pi_pos], by linarith [hθM_mem.2, Real.pi_pos]⟩
            hθM_mem.1
        have hsin_gt' : Real.sin (Real.pi / 4) < Real.sin y :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθM_mem.2.le hθM_mem.1
        rw [Real.cos_pi_div_four] at hcos_lt
        rw [Real.sin_pi_div_four] at hsin_gt'
        linarith
      have hsin_pos : 0 < Real.sin y :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθM_mem.1, Real.pi_pos])
          (by linarith [hθM_mem.2, Real.pi_pos])
      have hcot_lt1 : Real.cos y / Real.sin y < 1 := (div_lt_one hsin_pos).mpr hsin_gt
      have hcot_pos : 0 < Real.cos y / Real.sin y :=
        div_pos (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hθM_mem.1, Real.pi_pos], hθM_mem.2⟩) hsin_pos
      have hcl_lt1 : clampUnit (Real.cos y / Real.sin y) < 1 := by
        rw [clampUnit_def, min_eq_right hcot_lt1.le, max_eq_right (by linarith)]
        exact hcot_lt1
      exact Real.arcsin_lt_pi_div_two.mpr hcl_lt1
    have hgap_pos : 0 < Real.pi / 2 - f t_M := sub_pos.mpr hf_lt_at
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (((continuous_const (y := Real.pi / 2)).sub hf_cont).continuousAt (x := t_M))
      ((Real.pi / 2 - f t_M) / 2) (half_pos hgap_pos)
    let s₀ : ℝ := t_M + min (δ / 2) (coinPeriod c φ₀ (Real.pi / 4) / 2)
    have hs₀_mem : s₀ ∈ Set.Ioo t_M (t_M + coinPeriod c φ₀ (Real.pi / 4)) := by
      dsimp only [s₀]
      refine ⟨by linarith [lt_min (half_pos hδ_pos) (half_pos hT_pos)], ?_⟩
      linarith [min_le_right (δ / 2) (coinPeriod c φ₀ (Real.pi / 4) / 2)]
    have hs₀_pos : 0 < Real.pi / 2 - f s₀ := by
      have hdist_lt : dist s₀ t_M < δ := by
        dsimp only [s₀]
        rw [Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (lt_min (half_pos hδ_pos) (half_pos hT_pos))]
        linarith [min_le_left (δ / 2) (coinPeriod c φ₀ (Real.pi / 4) / 2)]
      have hd := hδ hdist_lt
      rw [Real.dist_eq] at hd
      dsimp only [Pi.sub_apply] at hd
      linarith [(abs_lt.mp hd).1]
    have hint_gap_pos : 0 < ∫ τ in t_M..(t_M + coinPeriod c φ₀ (Real.pi / 4)),
        (Real.pi / 2 - f τ) :=
      intervalIntegral.integral_pos (by linarith)
        (continuous_const.sub hf_cont).continuousOn
        (fun τ _ ↦ sub_nonneg.mpr (Real.arcsin_le_pi_div_two _))
        ⟨s₀, ⟨hs₀_mem.1.le, hs₀_mem.2.le⟩, hs₀_pos⟩
    have hshift : (∫ τ in (0 : ℝ)..coinPeriod c φ₀ (Real.pi / 4), f τ) =
        ∫ τ in t_M..(t_M + coinPeriod c φ₀ (Real.pi / 4)), f τ := by
      simpa [zero_add] using (hf_per.intervalIntegral_add_eq t_M 0).symm
    have hlt_int : (∫ τ in (0 : ℝ)..coinPeriod c φ₀ (Real.pi / 4), f τ) <
        (Real.pi / 2) * coinPeriod c φ₀ (Real.pi / 4) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul, mul_comm] at hint_gap_pos
      linarith [hshift]
    rw [limitingProbHeadsNonUniform_def]
    change 1 / 2 + (Real.pi * coinPeriod c φ₀ (Real.pi / 4))⁻¹ *
      (∫ τ in (0 : ℝ)..coinPeriod c φ₀ (Real.pi / 4), f τ) < 1
    have hmul_lt := mul_lt_mul_of_pos_left hlt_int
      (inv_pos.mpr (mul_pos Real.pi_pos hT_pos))
    have hrhs_half : (Real.pi * coinPeriod c φ₀ (Real.pi / 4))⁻¹ *
        (Real.pi / 2 * coinPeriod c φ₀ (Real.pi / 4)) = 1 / 2 := by
      field_simp [Real.pi_ne_zero, hT_pos.ne']
    linarith

/-- **Joint intended-domain non-vacuity witness on `americanHalfDollar` (`⟨6.68, 7.35, 13.24⟩`)**:
simultaneously verifies on the paper's Section 5 benchmark coin and `schwartzGaussianPDF`:
1. `americanHalfDollar` is a physical non-uniform coin with positive fair-region volume in
   $(0, 2\pi) \times (0, \pi)$;
2. At $(\varphi_0, \theta_0) = (0, \pi/4)$ (Figure 4 of Section 5), the trajectory lies in the
   acute regime ($0 < c_1$) and satisfies
   `limitingProbHeadsNonUniform americanHalfDollar (π/4) 0 (π/4) < 1` while
   `limitingProbHeadsUniform (π/4) (π/4) = 1`;
3. There exists an acute initial angle $\theta_0 \in (0, \pi/2)$ at which all hypotheses of
   `tendsto_prob_heads_nonUniform` hold unconditionally under `schwartzGaussianPDF`. -/
theorem americanHalfDollar_witness :
    let c := americanHalfDollar
    let μG := volume.withDensity fun x ↦ ENNReal.ofReal (schwartzGaussianPDF x)
    have : IsProbabilityMeasure μG :=
      isProbabilityMeasure_withDensity_schwartz schwartzGaussianPDF
        schwartzGaussianPDF_nonneg integral_schwartzGaussianPDF_eq_one
    c.IsNonUniform ∧
      0 < (volume : Measure (ℝ × ℝ))
        (fairRegion c ∩ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi) ∧
      0 < nutationC1 c 0 (Real.pi / 4) ∧
      limitingProbHeadsNonUniform c (Real.pi / 4) 0 (Real.pi / 4) <
        limitingProbHeadsUniform (Real.pi / 4) (Real.pi / 4) ∧
      ∃ θ₀ ∈ Set.Ioo 0 (Real.pi / 2),
        Tendsto (fun t : ℝ ↦ μG.real {x | 0 < normalVecRef 0 (Real.pi / 4)
          (coinPhi c x 0 θ₀ t) (coinTheta c x 0 θ₀ t) (coinPsi c x 0 θ₀ 0 t) 2})
          atTop (𝓝 (limitingProbHeadsNonUniform c (Real.pi / 4) 0 θ₀)) := by
  intro c μG hμG
  have hc : c.IsNonUniform := isNonUniform_americanHalfDollar
  have hc1_pos : 0 < nutationC1 c 0 (Real.pi / 4) := by
    dsimp only [c]
    rw [americanHalfDollar_def, nutationC1_def, Real.cos_zero,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hlt_one : limitingProbHeadsNonUniform c (Real.pi / 4) 0 (Real.pi / 4) <
      limitingProbHeadsUniform (Real.pi / 4) (Real.pi / 4) := by
    rw [prob_heads_pi_div_four_uniform_eq_one]
    exact prob_heads_pi_div_four_nonUniform_lt_one hc (by rw [Real.cos_zero]; exact one_ne_zero)
      hc1_pos.ne'
  obtain ⟨θ₀, hθ₀, hc1_0, hc2_0, hirr⟩ := exists_theta0_irrational_freqRatio hc
  have hchar : Tendsto (charFun (μG.map id)) (cocompact ℝ) (𝓝 0) := by
    rw [Measure.map_id]
    exact tendsto_charFun_withDensity_schwartz_cocompact schwartzGaussianPDF
      schwartzGaussianPDF_nonneg
  refine ⟨hc, fairRegion_volume_pos hc, hc1_pos, hlt_one, θ₀, hθ₀, ?_⟩
  exact tendsto_prob_heads_nonUniform hc measurable_id.aemeasurable hchar 0
    ⟨by positivity, by linarith [Real.pi_pos]⟩ 0
    ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩ hc1_0.ne' hc2_0 hirr 0

end StraightUpAndHalfDollar

end Papers.arxiv_2310_02662
