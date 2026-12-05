module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Michał Gaczkowski,
   Przemysław Górka, "Maximal operator in H\"older spaces", arXiv:2303.16713 (v1),
   https://arxiv.org/abs/2303.16713. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.VariableExponent
public import PaperLib.Analysis.MetricMeasure.AnnularDecay

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundedness of the Maximal Operator on Variable-Exponent Hölder Spaces

This module formalizes Section 3 of Bies–Gaczkowski–Górka (`arXiv:2303.16713v1`), establishing
that on a metric measure space $(X, d, \mu)$ whose Borel measure is positive on nonempty open
sets, finite on bounded sets, and satisfies Buckley's $\delta$-annular decay property for
$\delta \in (0, 1]$, the centered Hardy–Littlewood maximal operator maps the variable-exponent
bounded Hölder space $C_b^{0,\alpha(\cdot)}(X, \mathbb{R})$ (`TauCeti.VariableHolderSpace α ℝ`)
boundedly into itself for every exponent function $\alpha \colon X \to [0, \delta]$, with no
regularity assumptions on $\alpha$ and allowing $\alpha$ to attain the endpoint values $0$ and $1$.

## Main declarations

* `Papers.arxiv_2303_16713.realMaximalFunction_sub_le_of_dist_le_one`: quantitative symmetrized
  small-scale pointwise difference bound for `MeasureTheory.realMaximalFunction μ f`.
* `Papers.arxiv_2303_16713.varHolderSeminorm_realMaximalFunction_le_of_hasAnnularDecayWith`,
  `Papers.arxiv_2303_16713.memVarHolder_realMaximalFunction_of_hasAnnularDecayWith`,
  `Papers.arxiv_2303_16713.memVarHolder_realMaximalFunction`: global variable-exponent Hölder
  seminorm and membership estimates for `MeasureTheory.realMaximalFunction μ f`.
* `Papers.arxiv_2303_16713.maximalVariableHolder`,
  `Papers.arxiv_2303_16713.norm_maximalVariableHolder_le`,
  `Papers.arxiv_2303_16713.exists_pos_norm_maximalVariableHolder_le`: bundled variable-exponent
  maximal operator on `TauCeti.VariableHolderSpace α ℝ` and its norm boundedness.
* `Papers.arxiv_2303_16713.maximalHolder`, `Papers.arxiv_2303_16713.norm_maximalHolder_le`,
  `Papers.arxiv_2303_16713.exists_pos_norm_maximalHolder_le`: constant-exponent specialization
  on `TauCeti.HolderSpace s X ℝ`.
* `Papers.arxiv_2303_16713.exists_discontinuous_exponent_touching_zero_one_maximalVariableHolder`:
  intended-domain non-vacuity witness on $(\mathbb{R}, \mathrm{volume})$ with a discontinuous
  exponent touching both $0$ and $1$.

## Source correspondence

Corresponds to `HLMaximalFunctionJFA.tex` (`arXiv:2303.16713v1`,
Section 3, lines 152–410):
* `\label{eq:basic}` (lines 179–181):
  `Papers.arxiv_2303_16713.realMaximalFunction_sub_le_of_dist_le_one`.
* `\label{sn1}` (lines 169–171):
  `Papers.arxiv_2303_16713.varHolderSeminorm_realMaximalFunction_le_of_hasAnnularDecayWith`,
  `Papers.arxiv_2303_16713.memVarHolder_realMaximalFunction_of_hasAnnularDecayWith`,
  `Papers.arxiv_2303_16713.memVarHolder_realMaximalFunction`.
* `\label{t1}` (Theorem 3.1, lines 154–160):
  `Papers.arxiv_2303_16713.maximalVariableHolder`,
  `Papers.arxiv_2303_16713.norm_maximalVariableHolder_le_of_hasAnnularDecayWith`,
  `Papers.arxiv_2303_16713.norm_maximalVariableHolder_le`,
  `Papers.arxiv_2303_16713.exists_pos_norm_maximalVariableHolder_le`,
  `Papers.arxiv_2303_16713.maximalHolder`,
  `Papers.arxiv_2303_16713.exists_pos_norm_maximalHolder_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_16713

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Quantitative Difference and Seminorm Estimates (`\label{eq:basic}`, `\label{sn1}`) -/

section QuantitativeHelpers

private lemma abs_sub_le_dist_rpow_of_norm_le_one {X : Type*} [MetricSpace X] {α : X → ℝ}
    {g : TauCeti.VariableHolderSpace α ℝ} (hg : ‖g‖ ≤ 1) (u v : X) :
    |g u - g v| ≤ dist u v ^ α u := by
  by_cases huv : u = v
  · subst huv
    simpa using Real.rpow_nonneg le_rfl (α u)
  · exact (Real.dist_eq (g u) (g v)).symm.trans_le <|
      (g.dist_apply_le_norm_mul_rpow huv).trans <|
        (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg dist_nonneg _)).trans_eq (one_mul _)

private lemma annular_rpow_factor_le {δ K a r γ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK0 : 0 ≤ K) (ha : 0 < a) (har : a < r) (hγδ : γ ≤ δ) (hc : 0 ≤ c) :
    K * (2 * a / (r + 2 * a)) ^ δ * (c * (3 * r) ^ γ) ≤ 3 * c * K * 2 ^ δ * a ^ γ := by
  have hr : 0 < r := ha.trans har
  have hr2a : 0 < r + 2 * a := by linarith
  have h3γ : (3 : ℝ) ^ γ ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγδ.trans hδ1)).trans_eq (Real.rpow_one 3)
  have hra_pow : (r / a) ^ γ ≤ (r / a) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_div ha).mpr har.le) hγδ
  have h3r : (3 * r) ^ γ ≤ 3 * (r / a) ^ δ * a ^ γ := by
    calc (3 * r) ^ γ
        = (3 : ℝ) ^ γ * (r / a * a) ^ γ := by
          rw [Real.mul_rpow (by norm_num) hr.le, div_mul_cancel₀ r ha.ne']
      _ = (3 : ℝ) ^ γ * (r / a) ^ γ * a ^ γ := by
          rw [Real.mul_rpow (div_nonneg hr.le ha.le) ha.le, mul_assoc]
      _ ≤ 3 * (r / a) ^ δ * a ^ γ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h3γ hra_pow (Real.rpow_nonneg (div_nonneg hr.le ha.le) _) (by norm_num))
            (Real.rpow_nonneg ha.le _)
  have hprod_le : (2 * a / (r + 2 * a)) ^ δ * (r / a) ^ δ ≤ 2 ^ δ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hfrac : 2 * a / (r + 2 * a) * (r / a) ≤ 2 := by
      rw [show 2 * a / (r + 2 * a) * (r / a) = 2 * r / (r + 2 * a) by field_simp [ha.ne']]
      exact (div_le_iff₀ hr2a).mpr (by linarith)
    exact Real.rpow_le_rpow (by positivity) hfrac hδ0.le
  calc K * (2 * a / (r + 2 * a)) ^ δ * (c * (3 * r) ^ γ)
      ≤ K * (2 * a / (r + 2 * a)) ^ δ * (c * (3 * (r / a) ^ δ * a ^ γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3r hc)
          (mul_nonneg hK0 (Real.rpow_nonneg (by positivity) _))
    _ = 3 * c * K * ((2 * a / (r + 2 * a)) ^ δ * (r / a) ^ δ) * a ^ γ := by ring
    _ ≤ 3 * c * K * 2 ^ δ * a ^ γ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_le (by positivity))
          (Real.rpow_nonneg ha.le _)

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]

private lemma setAverage_abs_ball_sub_le_of_osc (g : X →ᵇ ℝ) {x y : X} {r w M : ℝ} (hr : 0 < r)
    (hx : ∀ z ∈ ball x r, |g z - w| ≤ M) (hy : ∀ z ∈ ball y r, |g z - w| ≤ M) :
    (⨍ z in ball x r, |g z| ∂μ) - (⨍ z in ball y r, |g z| ∂μ) ≤ 2 * M := by
  have hint_x : IntegrableOn (fun z ↦ |g z|) (ball x r) μ := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_boundedContinuous_ball g x r
  have hint_y : IntegrableOn (fun z ↦ |g z|) (ball y r) μ := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_boundedContinuous_ball g y r
  have hup : (⨍ z in ball x r, |g z| ∂μ) ≤ |w| + M := by
    have hc_int : IntegrableOn (fun _ ↦ |w| + M) (ball x r) μ :=
      integrableOn_const measure_ball_ne_top_of_bounded
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ (measureReal_ball_pos μ x hr)]
    refine (setIntegral_mono_on hint_x hc_int measurableSet_ball fun z hz ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    linarith [(abs_sub_abs_le_abs_sub (g z) w).trans (hx z hz)]
  have hlow : |w| - M ≤ ⨍ z in ball y r, |g z| ∂μ := by
    have hc_int : IntegrableOn (fun _ ↦ |w| - M) (ball y r) μ :=
      integrableOn_const measure_ball_ne_top_of_bounded
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (measureReal_ball_pos μ y hr)]
    refine (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      (|w| - M) * μ.real (ball y r) = ∫ _ in ball y r, (|w| - M) ∂μ).trans_le
      (setIntegral_mono_on hc_int hint_y measurableSet_ball fun z hz ↦ ?_)
    have hzw : |w - g z| ≤ M := by rw [abs_sub_comm]; exact hy z hz
    linarith [(abs_sub_abs_le_abs_sub w (g z)).trans hzw]
  linarith

private lemma setAverage_abs_ball_eq_add_const (g h : X →ᵇ ℝ) {u : X} {ρ C : ℝ} (hρ : 0 < ρ)
    (heq : ∀ z ∈ ball u ρ, |g z| = |h z| + C) :
    (⨍ z in ball u ρ, |g z| ∂μ) = (⨍ z in ball u ρ, |h z| ∂μ) + C := by
  have hint_h : IntegrableOn (fun z ↦ |h z|) (ball u ρ) μ := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_boundedContinuous_ball h u ρ
  have hm : 0 < μ.real (ball u ρ) := measureReal_ball_pos μ u hρ
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div,
    setIntegral_congr_fun measurableSet_ball heq,
    integral_add hint_h (integrableOn_const measure_ball_ne_top_of_bounded),
    setIntegral_const, smul_eq_mul, add_div, mul_div_cancel_left₀ C hm.ne']

private lemma setAverage_abs_ball_sub_le_of_bound {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : HasAnnularDecayWith μ δ K) (h : X →ᵇ ℝ) {x y : X} {r γ c : ℝ}
    (ha_pos : 0 < dist x y) (har : dist x y < r) (hγδ : γ ≤ δ) (hc : 0 ≤ c)
    (hbdd : ∀ z ∈ ball x (r + 2 * dist x y), |h z| ≤ c * (3 * r) ^ γ) :
    (⨍ z in ball x r, |h z| ∂μ) - (⨍ z in ball y (r + dist x y), |h z| ∂μ) ≤
      3 * c * K * 2 ^ δ * dist x y ^ γ := by
  set a := dist x y
  have hr : 0 < r := ha_pos.trans har
  have h2a : 0 < 2 * a := mul_pos two_pos ha_pos
  have hra : 0 < r + a := add_pos hr ha_pos
  have hr2a : 0 < r + 2 * a := add_pos hr h2a
  set W : ℝ := c * (3 * r) ^ γ
  have hW0 : 0 ≤ W := mul_nonneg hc (Real.rpow_nonneg (by positivity) γ)
  have hsub₁ : ball x r ⊆ ball y (r + a) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z x y]
  have hsub₂ : ball y (r + a) ⊆ ball x (r + 2 * a) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x, dist_comm x y]
  set m₁ := μ.real (ball x r); set m₂ := μ.real (ball y (r + a))
  set m₃ := μ.real (ball x (r + 2 * a))
  have hm₁ : 0 < m₁ := measureReal_ball_pos μ x hr
  have hm₂ : 0 < m₂ := measureReal_ball_pos μ y hra
  have hm₃ : 0 < m₃ := measureReal_ball_pos μ x hr2a
  have hm₁₂ : m₁ ≤ m₂ := measureReal_mono hsub₁ measure_ball_ne_top_of_bounded
  have hm₂₃ : m₂ ≤ m₃ := measureReal_mono hsub₂ measure_ball_ne_top_of_bounded
  have hint₁ : IntegrableOn (fun z ↦ |h z|) (ball x r) μ := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_boundedContinuous_ball h x r
  have hint₂ : IntegrableOn (fun z ↦ |h z|) (ball y (r + a)) μ := by
    simpa only [Real.norm_eq_abs] using integrableOn_norm_boundedContinuous_ball h y (r + a)
  set I₁ := ∫ z in ball x r, |h z| ∂μ; set I₂ := ∫ z in ball y (r + a), |h z| ∂μ
  have hI₁₂ : I₁ ≤ I₂ :=
    setIntegral_mono_set hint₂ (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ hz ↦ hsub₁ hz)
  have hI₁_le : I₁ ≤ W * m₁ :=
    (setIntegral_mono_on hint₁ (integrableOn_const measure_ball_ne_top_of_bounded)
      measurableSet_ball fun z hz ↦ hbdd z (hsub₁.trans hsub₂ hz)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have havg_diff : (⨍ z in ball x r, |h z| ∂μ) - (⨍ z in ball y (r + a), |h z| ∂μ) ≤
      ((m₂ - m₁) / m₂) * W := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, inv_mul_eq_div, inv_mul_eq_div]
    have h₁ : I₁ / m₁ - I₂ / m₂ ≤ I₁ / m₁ - I₁ / m₂ :=
      sub_le_sub_left (div_le_div_of_nonneg_right hI₁₂ hm₂.le) _
    have h₂ : I₁ / m₁ - I₁ / m₂ = I₁ * (m₂ - m₁) / (m₁ * m₂) := by field_simp [hm₁.ne', hm₂.ne']
    have h₃ : I₁ * (m₂ - m₁) / (m₁ * m₂) ≤ (W * m₁) * (m₂ - m₁) / (m₁ * m₂) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI₁_le (sub_nonneg.mpr hm₁₂))
        (mul_pos hm₁ hm₂).le
    have h₄ : (W * m₁) * (m₂ - m₁) / (m₁ * m₂) = ((m₂ - m₁) / m₂) * W := by
      field_simp [hm₁.ne', hm₂.ne']
    linarith
  have hratio₂₃ : (m₂ - m₁) / m₂ ≤ (m₃ - m₁) / m₃ := by
    rw [sub_div, sub_div, div_self hm₂.ne', div_self hm₃.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_left hm₁.le hm₂ hm₂₃) 1
  have hdiff_bound : (m₃ - m₁) / m₃ ≤ K * (2 * a / (r + 2 * a)) ^ δ :=
    (div_le_iff₀ hm₃).mpr ((le_measureReal_sdiff measure_ball_ne_top_of_bounded).trans
      (hK.measureReal_ball_add_diff_le x hr h2a))
  exact havg_diff.trans <| (mul_le_mul_of_nonneg_right (hratio₂₃.trans hdiff_bound) hW0).trans <|
    annular_rpow_factor_le hδ0 hδ1 hK.nonneg ha_pos har hγδ hc

private lemma setAverage_abs_ball_sub_le_of_osc_outer {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : HasAnnularDecayWith μ δ K) (g : X →ᵇ ℝ) {x y : X} {r γ c : ℝ}
    (ha_pos : 0 < dist x y) (har : dist x y < r) (hγδ : γ ≤ δ) (hc : 0 ≤ c)
    (hosc : ∀ z₁ ∈ ball x (r + 2 * dist x y), ∀ z₂ ∈ ball x (r + 2 * dist x y),
      g z₁ - g z₂ ≤ c * (3 * r) ^ γ) :
    (⨍ z in ball x r, |g z| ∂μ) - (⨍ z in ball y (r + dist x y), |g z| ∂μ) ≤
      3 * c * K * 2 ^ δ * dist x y ^ γ := by
  set a := dist x y
  have hr : 0 < r := ha_pos.trans har
  have hra : 0 < r + a := add_pos hr ha_pos
  have hr2a : 0 < r + 2 * a := by linarith
  set B := ball x (r + 2 * a)
  have hsub₁ : ball x r ⊆ B := ball_subset_ball (by linarith)
  have hsub₂ : ball y (r + a) ⊆ B := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x, dist_comm x y]
  have hne : (g '' B).Nonempty := ⟨g x, x, mem_ball_self hr2a, rfl⟩
  have hbddA : BddAbove (g '' B) := ⟨‖g‖, by
    rintro v ⟨z, -, rfl⟩
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm z)⟩
  have hbddB : BddBelow (g '' B) := ⟨-‖g‖, by
    rintro v ⟨z, -, rfl⟩
    exact neg_le.mp ((neg_le_abs _).trans (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm z))⟩
  set M_sup := sSup (g '' B)
  set m_inf := sInf (g '' B)
  set W := c * (3 * r) ^ γ
  have hWM : M_sup - m_inf ≤ W := by
    have hM_sub : M_sup - W ≤ m_inf := le_csInf hne (by
      rintro v ⟨z₂, hz₂, rfl⟩
      have hle : M_sup ≤ g z₂ + W := csSup_le hne (by
        rintro u ⟨z₁, hz₁, rfl⟩; linarith [hosc z₁ hz₁ z₂ hz₂])
      linarith)
    linarith
  rcases le_or_gt 0 m_inf with hm0 | hm0
  · let h : X →ᵇ ℝ := g - BoundedContinuousFunction.const X m_inf
    have heq : ∀ z ∈ B, |g z| = |h z| + m_inf := fun z hz ↦ by
      have hmz : m_inf ≤ g z := csInf_le hbddB ⟨z, hz, rfl⟩
      change |g z| = |g z - m_inf| + m_inf
      rw [abs_of_nonneg (hm0.trans hmz), abs_of_nonneg (sub_nonneg.mpr hmz), sub_add_cancel]
    have hbdd_h : ∀ z ∈ B, |h z| ≤ W := fun z hz ↦ by
      have hmz : m_inf ≤ g z := csInf_le hbddB ⟨z, hz, rfl⟩
      have hzM : g z ≤ M_sup := le_csSup hbddA ⟨z, hz, rfl⟩
      change |g z - m_inf| ≤ W
      rw [abs_of_nonneg (sub_nonneg.mpr hmz)]; linarith
    rw [setAverage_abs_ball_eq_add_const g h hr (fun z hz ↦ heq z (hsub₁ hz)),
      setAverage_abs_ball_eq_add_const g h hra (fun z hz ↦ heq z (hsub₂ hz)),
      add_sub_add_right_eq_sub]
    exact setAverage_abs_ball_sub_le_of_bound hδ0 hδ1 hK h ha_pos har hγδ hc hbdd_h
  · rcases le_or_gt M_sup 0 with hM0 | hM0
    · let h : X →ᵇ ℝ := BoundedContinuousFunction.const X M_sup - g
      have heq : ∀ z ∈ B, |g z| = |h z| + (-M_sup) := fun z hz ↦ by
        have hzM : g z ≤ M_sup := le_csSup hbddA ⟨z, hz, rfl⟩
        change |g z| = |M_sup - g z| + (-M_sup)
        rw [abs_of_nonpos (hzM.trans hM0), abs_of_nonneg (sub_nonneg.mpr hzM)]; ring
      have hbdd_h : ∀ z ∈ B, |h z| ≤ W := fun z hz ↦ by
        have hmz : m_inf ≤ g z := csInf_le hbddB ⟨z, hz, rfl⟩
        have hzM : g z ≤ M_sup := le_csSup hbddA ⟨z, hz, rfl⟩
        change |M_sup - g z| ≤ W
        rw [abs_of_nonneg (sub_nonneg.mpr hzM)]; linarith
      rw [setAverage_abs_ball_eq_add_const g h hr (fun z hz ↦ heq z (hsub₁ hz)),
        setAverage_abs_ball_eq_add_const g h hra (fun z hz ↦ heq z (hsub₂ hz)),
        add_sub_add_right_eq_sub]
      exact setAverage_abs_ball_sub_le_of_bound hδ0 hδ1 hK h ha_pos har hγδ hc hbdd_h
    · refine setAverage_abs_ball_sub_le_of_bound hδ0 hδ1 hK g ha_pos har hγδ hc fun z hz ↦ ?_
      have hmz : m_inf ≤ g z := csInf_le hbddB ⟨z, hz, rfl⟩
      have hzM : g z ≤ M_sup := le_csSup hbddA ⟨z, hz, rfl⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end QuantitativeHelpers

section QuantitativeEstimates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]

private lemma realMaximalFunction_sub_le_of_osc_norm_le_one {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} {g : TauCeti.VariableHolderSpace α ℝ}
    {x y : X} (hxy : x ≠ y) {γ c : ℝ} (hγδ : γ ≤ δ) (hc : 0 ≤ c) (hc4 : c ≤ 4)
    (hsmall : ∀ {r : ℝ}, 0 < r → r ≤ dist x y → ∃ w : ℝ,
      (∀ z ∈ ball x r, |g z - w| ≤ 2 * dist x y ^ γ) ∧
      (∀ z ∈ ball y r, |g z - w| ≤ 2 * dist x y ^ γ))
    (hlarge : ∀ {r : ℝ}, dist x y < r →
      ∀ z₁ ∈ ball x (r + 2 * dist x y), ∀ z₂ ∈ ball x (r + 2 * dist x y),
        g z₁ - g z₂ ≤ c * (3 * r) ^ γ) :
    realMaximalFunction μ (g : X → ℝ) x - max 7 (1 + 12 * K * 2 ^ δ) * dist x y ^ γ ≤
      realMaximalFunction μ (g : X → ℝ) y := by
  set a := dist x y
  have ha_pos : 0 < a := dist_pos.2 hxy
  have haγ_pos : 0 < a ^ γ := Real.rpow_pos_of_pos ha_pos γ
  obtain ⟨r, hr, hmax_x⟩ := exists_pos_realMaximalFunction_le_setAverage_add (μ := μ)
    g.toBoundedContinuousFunction x haγ_pos
  have hmax_x' : realMaximalFunction μ (g : X → ℝ) x ≤
      (⨍ z in ball x r, |g z| ∂μ) + a ^ γ := by
    simpa only [TauCeti.VariableHolderSpace.coe_toBoundedContinuousFunction,
      TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using hmax_x
  rcases le_or_gt r a with hra | har
  · obtain ⟨w, hwx, hwy⟩ := hsmall hr hra
    have hdiff := setAverage_abs_ball_sub_le_of_osc (μ := μ) g.toBoundedContinuousFunction hr
      (fun z hz ↦ by simpa using hwx z hz) (fun z hz ↦ by simpa using hwy z hz)
    simp only [TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply] at hdiff
    have hle_y : (⨍ z in ball y r, |g z| ∂μ) ≤ realMaximalFunction μ (g : X → ℝ) y := by
      simpa only [TauCeti.VariableHolderSpace.coe_toBoundedContinuousFunction,
        TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using
        setAverage_norm_ball_le_realMaximalFunction (μ := μ) g.toBoundedContinuousFunction y hr
    have hC7 : 5 * a ^ γ ≤ max 7 (1 + 12 * K * 2 ^ δ) * a ^ γ :=
      mul_le_mul_of_nonneg_right ((by norm_num : (5 : ℝ) ≤ 7).trans (le_max_left _ _)) haγ_pos.le
    linarith
  · have hdiff := setAverage_abs_ball_sub_le_of_osc_outer (μ := μ) hδ0 hδ1 hK
      g.toBoundedContinuousFunction ha_pos har hγδ hc
      (fun z₁ hz₁ z₂ hz₂ ↦ by simpa using hlarge har z₁ hz₁ z₂ hz₂)
    simp only [TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply] at hdiff
    have hle_y : (⨍ z in ball y (r + a), |g z| ∂μ) ≤ realMaximalFunction μ (g : X → ℝ) y := by
      simpa only [TauCeti.VariableHolderSpace.coe_toBoundedContinuousFunction,
        TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] using
        setAverage_norm_ball_le_realMaximalFunction (μ := μ) g.toBoundedContinuousFunction y
          (add_pos hr ha_pos)
    have hprod : 3 * c * K * 2 ^ δ ≤ 12 * K * 2 ^ δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : 3 * c ≤ 12) hK.nonneg)
        (Real.rpow_nonneg zero_le_two δ)
    have h3c : 1 + 3 * c * K * 2 ^ δ ≤ max 7 (1 + 12 * K * 2 ^ δ) := by
      linarith [le_max_right (7 : ℝ) (1 + 12 * K * 2 ^ δ)]
    have hC_step : a ^ γ + 3 * c * K * 2 ^ δ * a ^ γ ≤ max 7 (1 + 12 * K * 2 ^ δ) * a ^ γ :=
      (by ring : a ^ γ + 3 * c * K * 2 ^ δ * a ^ γ = (1 + 3 * c * K * 2 ^ δ) * a ^ γ).trans_le
        (mul_le_mul_of_nonneg_right h3c haγ_pos.le)
    linarith

private lemma realMaximalFunction_sub_le_of_dist_le_one_of_norm_le_one {δ K : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hαδ : ∀ x, α x ≤ δ) {g : TauCeti.VariableHolderSpace α ℝ} (hg : ‖g‖ ≤ 1)
    {x y : X} (hxy : x ≠ y) (ha1 : dist x y ≤ 1) :
    realMaximalFunction μ (g : X → ℝ) x -
        max 7 (1 + 12 * K * 2 ^ δ) * min (dist x y ^ α x) (dist x y ^ α y) ≤
      realMaximalFunction μ (g : X → ℝ) y := by
  set a := dist x y
  have ha_pos : 0 < a := dist_pos.2 hxy
  rcases le_total (α y) (α x) with hαyx | hαxy
  · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hαyx)]
    have hαx1 : α x ≤ 1 := (hαδ x).trans hδ1
    refine realMaximalFunction_sub_le_of_osc_norm_le_one hδ0 hδ1 hK hxy (hαδ x)
      zero_le_two (by norm_num) (fun {r} hr hra ↦ ⟨g x, fun z hz ↦ ?_, fun z hz ↦ ?_⟩)
      fun {r} har z₁ hz₁ z₂ hz₂ ↦ ?_
    · rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
      exact (abs_sub_le_dist_rpow_of_norm_le_one hg x z).trans <|
        (Real.rpow_le_rpow dist_nonneg (hz.le.trans hra) (hα0 x)).trans
          (by linarith [Real.rpow_nonneg ha_pos.le (α x)])
    · rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
      have hdxz : dist x z ≤ a + r := by linarith [dist_triangle x y z]
      exact (abs_sub_le_dist_rpow_of_norm_le_one hg x z).trans <|
        (Real.rpow_le_rpow dist_nonneg hdxz (hα0 x)).trans <|
          (Real.rpow_add_le_add_rpow ha_pos.le hr.le (hα0 x) hαx1).trans
            (by linarith [Real.rpow_le_rpow hr.le hra (hα0 x)])
    · have hb : ∀ z ∈ ball x (r + 2 * a), |g z - g x| ≤ (3 * r) ^ α x := fun z hz ↦ by
        rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
        exact (abs_sub_le_dist_rpow_of_norm_le_one hg x z).trans
          (Real.rpow_le_rpow dist_nonneg (by linarith) (hα0 x))
      linarith [le_abs_self (g z₁ - g x), le_abs_self (g x - g z₂),
        abs_sub_comm (g z₂) (g x), hb z₁ hz₁, hb z₂ hz₂]
  · rw [min_eq_right (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hαxy)]
    have hαy1 : α y ≤ 1 := (hαδ y).trans hδ1
    refine realMaximalFunction_sub_le_of_osc_norm_le_one hδ0 hδ1 hK hxy (hαδ y)
      (by norm_num) le_rfl (fun {r} hr hra ↦ ⟨g y, fun z hz ↦ ?_, fun z hz ↦ ?_⟩)
      fun {r} har z₁ hz₁ z₂ hz₂ ↦ ?_
    · rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
      have hdyz : dist y z ≤ a + r := by linarith [dist_triangle y x z, dist_comm y x]
      exact (abs_sub_le_dist_rpow_of_norm_le_one hg y z).trans <|
        (Real.rpow_le_rpow dist_nonneg hdyz (hα0 y)).trans <|
          (Real.rpow_add_le_add_rpow ha_pos.le hr.le (hα0 y) hαy1).trans
            (by linarith [Real.rpow_le_rpow hr.le hra (hα0 y)])
    · rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
      exact (abs_sub_le_dist_rpow_of_norm_le_one hg y z).trans <|
        (Real.rpow_le_rpow dist_nonneg (hz.le.trans hra) (hα0 y)).trans
          (by linarith [Real.rpow_nonneg ha_pos.le (α y)])
    · have hb : ∀ z ∈ ball x (r + 2 * a), |g z - g y| ≤ 2 * (3 * r) ^ α y := fun z hz ↦ by
        rw [mem_ball, dist_comm] at hz; rw [abs_sub_comm]
        have hdyz : dist y z ≤ a + (r + 2 * a) :=
          (dist_triangle y x z).trans (by rw [dist_comm y x]; linarith)
        have h3r_a : a ^ α y ≤ (3 * r) ^ α y :=
          Real.rpow_le_rpow ha_pos.le (by linarith) (hα0 y)
        have h3r_ra : (r + 2 * a) ^ α y ≤ (3 * r) ^ α y :=
          Real.rpow_le_rpow (by linarith) (by linarith) (hα0 y)
        exact (abs_sub_le_dist_rpow_of_norm_le_one hg y z).trans <|
          (Real.rpow_le_rpow dist_nonneg hdyz (hα0 y)).trans <|
            (Real.rpow_add_le_add_rpow ha_pos.le (by linarith) (hα0 y) hαy1).trans
              (by linarith)
      linarith [le_abs_self (g z₁ - g y), le_abs_self (g y - g z₂),
        abs_sub_comm (g z₂) (g y), hb z₁ hz₁, hb z₂ hz₂]

/-- Quantitative symmetrized small-scale difference inequality for `realMaximalFunction μ f`:
for any `x ≠ y` with `dist x y ≤ 1`, `realMaximalFunction μ f x - max 7 (1 + 12 * K * 2 ^ δ) *
‖f‖ * min (dist x y ^ α x) (dist x y ^ α y) ≤ realMaximalFunction μ f y`. -/
theorem realMaximalFunction_sub_le_of_dist_le_one {δ K : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x) (hαδ : ∀ x, α x ≤ δ)
    (f : TauCeti.VariableHolderSpace α ℝ) {x y : X} (hxy : x ≠ y) (ha1 : dist x y ≤ 1) :
    realMaximalFunction μ (f : X → ℝ) x -
        max 7 (1 + 12 * K * 2 ^ δ) * ‖f‖ * min (dist x y ^ α x) (dist x y ^ α y) ≤
      realMaximalFunction μ (f : X → ℝ) y := by
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
  · have hzero : f = 0 := norm_eq_zero.mp hf0.symm
    subst hzero
    have hcoe : (((0 : TauCeti.VariableHolderSpace α ℝ) : X → ℝ)) = 0 := funext fun _ ↦ rfl
    simp [hcoe]
  · let g : TauCeti.VariableHolderSpace α ℝ := ‖f‖⁻¹ • f
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
    have hf_eq : f.toBoundedContinuousFunction = ‖f‖ • g.toBoundedContinuousFunction := by
      rw [TauCeti.VariableHolderSpace.toBoundedContinuousFunction_smul,
        smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
    have hscale : ∀ z, realMaximalFunction μ (f : X → ℝ) z =
        ‖f‖ * realMaximalFunction μ (g : X → ℝ) z := fun z ↦ by
      rw [← f.coe_toBoundedContinuousFunction, hf_eq, realMaximalFunction_smul,
        abs_of_pos hf_pos, g.coe_toBoundedContinuousFunction]
    have hbase := realMaximalFunction_sub_le_of_dist_le_one_of_norm_le_one (μ := μ)
      hδ0 hδ1 hK hα0 hαδ hg_norm hxy ha1
    have hmul := mul_le_mul_of_nonneg_left hbase hf_pos.le
    rw [hscale x, hscale y]
    linarith

private lemma dist_realMaximalFunction_le_of_hasAnnularDecayWith {δ K : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hαδ : ∀ x, α x ≤ δ) (f : TauCeti.VariableHolderSpace α ℝ) {x y : X} (hxy : x ≠ y) :
    dist (realMaximalFunction μ (f : X → ℝ) x) (realMaximalFunction μ (f : X → ℝ) y) ≤
      max 7 (1 + 12 * K * 2 ^ δ) * ‖f‖ * dist x y ^ α x := by
  set C₁ := max 7 (1 + 12 * K * 2 ^ δ)
  have h7 : (7 : ℝ) ≤ C₁ := le_max_left _ _
  have hC₁f : 0 ≤ C₁ * ‖f‖ := mul_nonneg (by linarith) (norm_nonneg f)
  rw [Real.dist_eq]
  rcases le_or_gt (dist x y) 1 with ha1 | ha1
  · have h₁ := realMaximalFunction_sub_le_of_dist_le_one (μ := μ) hδ0 hδ1 hK hα0 hαδ f hxy ha1
    have h₂ := realMaximalFunction_sub_le_of_dist_le_one (μ := μ) hδ0 hδ1 hK hα0 hαδ f hxy.symm
      (dist_comm y x ▸ ha1)
    rw [dist_comm y x] at h₂
    have hmin₁ : C₁ * ‖f‖ * min (dist x y ^ α x) (dist x y ^ α y) ≤ C₁ * ‖f‖ * dist x y ^ α x :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁f
    have hmin₂ : C₁ * ‖f‖ * min (dist x y ^ α y) (dist x y ^ α x) ≤ C₁ * ‖f‖ * dist x y ^ α x :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁f
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hmax_le : ∀ z, realMaximalFunction μ (f : X → ℝ) z ≤ ‖f‖ := fun z ↦ by
      rw [← f.coe_toBoundedContinuousFunction]
      exact (realMaximalFunction_le_norm μ f.toBoundedContinuousFunction z).trans
        f.norm_toBoundedContinuousFunction_le
    have hosc : |realMaximalFunction μ (f : X → ℝ) x - realMaximalFunction μ (f : X → ℝ) y| ≤
        2 * ‖f‖ := by
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;>
        linarith [hmax_le x, hmax_le y, realMaximalFunction_nonneg μ (f : X → ℝ) x,
          realMaximalFunction_nonneg μ (f : X → ℝ) y, norm_nonneg f]
    have hrpow : 1 ≤ dist x y ^ α x := Real.one_le_rpow ha1.le (hα0 x)
    calc |realMaximalFunction μ (f : X → ℝ) x - realMaximalFunction μ (f : X → ℝ) y|
        ≤ 2 * ‖f‖ := hosc
      _ ≤ (2 * ‖f‖) * dist x y ^ α x :=
          le_mul_of_one_le_right (mul_nonneg zero_le_two (norm_nonneg f)) hrpow
      _ ≤ C₁ * ‖f‖ * dist x y ^ α x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
            (Real.rpow_nonneg dist_nonneg _)

/-- Quantitative variable-exponent Hölder seminorm estimate for `realMaximalFunction μ f` under
`HasAnnularDecayWith μ δ K` (`0 < δ ≤ 1` and `0 ≤ α x ≤ δ`). -/
theorem varHolderSeminorm_realMaximalFunction_le_of_hasAnnularDecayWith {δ K : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hαδ : ∀ x, α x ≤ δ) (f : TauCeti.VariableHolderSpace α ℝ) :
    TauCeti.varHolderSeminorm α (realMaximalFunction μ (f : X → ℝ)) ≤
      max 7 (1 + 12 * K * 2 ^ δ) * ‖f‖ :=
  TauCeti.varHolderSeminorm_le_of_forall
    (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 7).trans (le_max_left _ _)) (norm_nonneg f))
    fun _ _ hxy ↦ dist_realMaximalFunction_le_of_hasAnnularDecayWith hδ0 hδ1 hK hα0 hαδ f hxy

/-- Membership of `realMaximalFunction μ f` in `TauCeti.MemVarHolder α` under quantitative
`HasAnnularDecayWith μ δ K` (`0 < δ ≤ 1` and `0 ≤ α x ≤ δ`). -/
theorem memVarHolder_realMaximalFunction_of_hasAnnularDecayWith {δ K : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hK : HasAnnularDecayWith μ δ K) {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hαδ : ∀ x, α x ≤ δ) (f : TauCeti.VariableHolderSpace α ℝ) :
    TauCeti.MemVarHolder α (realMaximalFunction μ (f : X → ℝ)) :=
  TauCeti.memVarHolder_def _ _ |>.mpr
    ⟨max 7 (1 + 12 * K * 2 ^ δ) * ‖f‖,
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 7).trans (le_max_left _ _)) (norm_nonneg f),
      fun _ _ hxy ↦ dist_realMaximalFunction_le_of_hasAnnularDecayWith hδ0 hδ1 hK hα0 hαδ f hxy⟩

/-- Membership of `realMaximalFunction μ f` in `TauCeti.MemVarHolder α` under typeclass
`[HasAnnularDecay μ δ]` (`0 < δ ≤ 1` and `0 ≤ α x ≤ δ`). -/
theorem memVarHolder_realMaximalFunction {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    [HasAnnularDecay μ δ] {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x) (hαδ : ∀ x, α x ≤ δ)
    (f : TauCeti.VariableHolderSpace α ℝ) :
    TauCeti.MemVarHolder α (realMaximalFunction μ (f : X → ℝ)) :=
  memVarHolder_realMaximalFunction_of_hasAnnularDecayWith hδ0 hδ1
    (hasAnnularDecayWith_annularDecayConst μ δ) hα0 hαδ f

end QuantitativeEstimates

/-! ### 2. Bundled Variable-Exponent Maximal Operator (`\label{t1}`) -/

section MaximalVariableHolder

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The bundled continuous maximal function `maximalBCF μ hδ0 f.toBoundedContinuousFunction` of
`f : TauCeti.VariableHolderSpace α ℝ` belongs to `TauCeti.MemVarHolder α`. -/
theorem memVarHolder_maximalBCF (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ] {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x)
    (hαδ : ∀ x, α x ≤ δ) (f : TauCeti.VariableHolderSpace α ℝ) :
    TauCeti.MemVarHolder α ((maximalBCF μ hδ0 f.toBoundedContinuousFunction : X →ᵇ ℝ) : X → ℝ) := by
  have hcoe : ((maximalBCF μ hδ0 f.toBoundedContinuousFunction : X →ᵇ ℝ) : X → ℝ) =
      realMaximalFunction μ (f : X → ℝ) := by
    ext x; simp
  rw [hcoe]
  exact memVarHolder_realMaximalFunction hδ0 hδ1 hα0 hαδ f

/-- Bundled centered Hardy–Littlewood maximal operator on `TauCeti.VariableHolderSpace α ℝ`:
under open positivity, finiteness on bounded sets, and `HasAnnularDecay μ δ` for `0 < δ ≤ 1`,
maps `f : TauCeti.VariableHolderSpace α ℝ` into `TauCeti.VariableHolderSpace α ℝ` whenever
`0 ≤ α x ≤ δ` for all `x : X`. -/
noncomputable def maximalVariableHolder (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnBounded μ] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
    {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x) (hαδ : ∀ x, α x ≤ δ)
    (f : TauCeti.VariableHolderSpace α ℝ) : TauCeti.VariableHolderSpace α ℝ :=
  TauCeti.VariableHolderSpace.ofBoundedContinuousFunction
    (maximalBCF μ hδ0 f.toBoundedContinuousFunction)
    (memVarHolder_maximalBCF μ hδ0 hδ1 hα0 hαδ f)

section API

variable (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
  {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
  {α : X → ℝ} (hα0 : ∀ x, 0 ≤ α x) (hαδ : ∀ x, α x ≤ δ)

/-- Explicit constructor formula for `maximalVariableHolder`. -/
theorem maximalVariableHolder_def (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f =
      TauCeti.VariableHolderSpace.ofBoundedContinuousFunction
        (maximalBCF μ hδ0 f.toBoundedContinuousFunction)
        (memVarHolder_maximalBCF μ hδ0 hδ1 hα0 hαδ f) := by
  rfl

@[simp, grind =] theorem maximalVariableHolder_apply (f : TauCeti.VariableHolderSpace α ℝ) (x : X) :
    maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f x = realMaximalFunction μ (f : X → ℝ) x := by
  rw [maximalVariableHolder_def, TauCeti.VariableHolderSpace.ofBoundedContinuousFunction_apply,
    maximalBCF_apply, TauCeti.VariableHolderSpace.coe_toBoundedContinuousFunction]

@[simp, grind =] theorem toBoundedContinuousFunction_maximalVariableHolder
    (f : TauCeti.VariableHolderSpace α ℝ) :
    (maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f).toBoundedContinuousFunction =
      maximalBCF μ hδ0 f.toBoundedContinuousFunction := by
  rw [maximalVariableHolder_def,
    TauCeti.VariableHolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]

@[simp, grind =] theorem maximalVariableHolder_zero :
    maximalVariableHolder μ hδ0 hδ1 hα0 hαδ 0 = 0 :=
  TauCeti.VariableHolderSpace.toBoundedContinuousFunction_injective (by simp)

/-- Scalar homogeneity `maximalVariableHolder ... (c • f) = |c| • maximalVariableHolder ... f`
for `c : ℝ`. -/
theorem maximalVariableHolder_smul (c : ℝ) (f : TauCeti.VariableHolderSpace α ℝ) :
    maximalVariableHolder μ hδ0 hδ1 hα0 hαδ (c • f) =
      |c| • maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f :=
  TauCeti.VariableHolderSpace.toBoundedContinuousFunction_injective <| by simp [maximalBCF_smul]

/-- Quantitative norm estimate for `maximalVariableHolder` in terms of an explicit annular decay
constant `K` satisfying `HasAnnularDecayWith μ δ K`. -/
theorem norm_maximalVariableHolder_le_of_hasAnnularDecayWith {K : ℝ}
    (hK : HasAnnularDecayWith μ δ K) (f : TauCeti.VariableHolderSpace α ℝ) :
    ‖maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f‖ ≤
      (1 + max 7 (1 + 12 * K * 2 ^ δ)) * ‖f‖ := by
  have hcoe : ((maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f :
      TauCeti.VariableHolderSpace α ℝ) : X → ℝ) = realMaximalFunction μ (f : X → ℝ) :=
    funext (maximalVariableHolder_apply μ hδ0 hδ1 hα0 hαδ f)
  rw [TauCeti.VariableHolderSpace.norm_def, toBoundedContinuousFunction_maximalVariableHolder,
    hcoe, add_mul, one_mul]
  exact add_le_add
    ((norm_maximalBCF_le μ hδ0 f.toBoundedContinuousFunction).trans
      f.norm_toBoundedContinuousFunction_le)
    (varHolderSeminorm_realMaximalFunction_le_of_hasAnnularDecayWith hδ0 hδ1 hK hα0 hαδ f)

/-- Quantitative norm estimate for `maximalVariableHolder` using `annularDecayConst μ δ`. -/
theorem norm_maximalVariableHolder_le (f : TauCeti.VariableHolderSpace α ℝ) :
    ‖maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f‖ ≤
      (1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ)) * ‖f‖ :=
  norm_maximalVariableHolder_le_of_hasAnnularDecayWith μ hδ0 hδ1 hα0 hαδ
    (hasAnnularDecayWith_annularDecayConst μ δ) f

/-- Boundedness of the centered Hardy–Littlewood maximal operator on variable-exponent bounded
Hölder spaces: if `0 < δ ≤ 1`, `(X, d, μ)` satisfies `HasAnnularDecay μ δ`, and `α : X → [0, δ]`,
there exists `C₁ > 0` such that `‖maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f‖ ≤ C₁ * ‖f‖` for
every `f : TauCeti.VariableHolderSpace α ℝ`. -/
theorem exists_pos_norm_maximalVariableHolder_le :
    ∃ C₁ > 0, ∀ f : TauCeti.VariableHolderSpace α ℝ,
      ‖maximalVariableHolder μ hδ0 hδ1 hα0 hαδ f‖ ≤ C₁ * ‖f‖ :=
  ⟨1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ),
    by linarith [le_max_left (7 : ℝ) (1 + 12 * annularDecayConst μ δ * 2 ^ δ)],
    norm_maximalVariableHolder_le μ hδ0 hδ1 hα0 hαδ⟩

end API

end MaximalVariableHolder

/-! ### 3. Constant-Exponent Specialization (`maximalHolder`) -/

section MaximalHolder

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Bundled centered Hardy–Littlewood maximal operator on the constant-exponent bounded Hölder
space `TauCeti.HolderSpace s X ℝ` for `(s : ℝ) ≤ δ` (`0 < δ ≤ 1`), transported from
`maximalVariableHolder` along `TauCeti.VariableHolderSpace.constLIE s`. -/
noncomputable def maximalHolder (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ] {s : ℝ≥0} (hsδ : (s : ℝ) ≤ δ)
    (f : TauCeti.HolderSpace s X ℝ) : TauCeti.HolderSpace s X ℝ :=
  TauCeti.VariableHolderSpace.constLIE s
    (maximalVariableHolder μ hδ0 hδ1 (fun _ ↦ s.coe_nonneg) (fun _ ↦ hsδ)
      ((TauCeti.VariableHolderSpace.constLIE s).symm f))

section API

variable (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnBounded μ]
  {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) [HasAnnularDecay μ δ]
  {s : ℝ≥0} (hsδ : (s : ℝ) ≤ δ)

/-- Explicit definition of `maximalHolder` via `TauCeti.VariableHolderSpace.constLIE`. -/
theorem maximalHolder_def (f : TauCeti.HolderSpace s X ℝ) :
    maximalHolder μ hδ0 hδ1 hsδ f =
      TauCeti.VariableHolderSpace.constLIE s
        (maximalVariableHolder μ hδ0 hδ1 (fun _ ↦ s.coe_nonneg) (fun _ ↦ hsδ)
          ((TauCeti.VariableHolderSpace.constLIE s).symm f)) := by
  rfl

@[simp, grind =] theorem maximalHolder_apply (f : TauCeti.HolderSpace s X ℝ) (x : X) :
    maximalHolder μ hδ0 hδ1 hsδ f x = realMaximalFunction μ (f : X → ℝ) x := by
  rw [maximalHolder_def, TauCeti.VariableHolderSpace.constLIE_apply, maximalVariableHolder_apply,
    funext (TauCeti.VariableHolderSpace.constLIE_symm_apply s f)]

@[simp, grind =] theorem toBoundedContinuousFunction_maximalHolder (f : TauCeti.HolderSpace s X ℝ) :
    (maximalHolder μ hδ0 hδ1 hsδ f).toBoundedContinuousFunction =
      maximalBCF μ hδ0 f.toBoundedContinuousFunction := by
  rw [maximalHolder_def, TauCeti.VariableHolderSpace.toBoundedContinuousFunction_constLIE,
    toBoundedContinuousFunction_maximalVariableHolder,
    TauCeti.VariableHolderSpace.toBoundedContinuousFunction_constLIE_symm]

@[simp, grind =] theorem maximalHolder_zero :
    maximalHolder μ hδ0 hδ1 hsδ (0 : TauCeti.HolderSpace s X ℝ) = 0 := by
  simp [maximalHolder_def]

/-- Scalar homogeneity `maximalHolder μ hδ0 hδ1 hsδ (c • f) = |c| • maximalHolder μ hδ0 hδ1 hsδ f`
for `c : ℝ`. -/
theorem maximalHolder_smul (c : ℝ) (f : TauCeti.HolderSpace s X ℝ) :
    maximalHolder μ hδ0 hδ1 hsδ (c • f) = |c| • maximalHolder μ hδ0 hδ1 hsδ f := by
  rw [maximalHolder_def, maximalHolder_def, map_smul, maximalVariableHolder_smul, map_smul]

/-- Quantitative norm estimate for `maximalHolder` using `annularDecayConst μ δ`. -/
theorem norm_maximalHolder_le (f : TauCeti.HolderSpace s X ℝ) :
    ‖maximalHolder μ hδ0 hδ1 hsδ f‖ ≤
      (1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ)) * ‖f‖ := by
  rw [maximalHolder_def, LinearIsometryEquiv.norm_map]
  exact (norm_maximalVariableHolder_le μ hδ0 hδ1 (fun _ ↦ s.coe_nonneg) (fun _ ↦ hsδ) _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

/-- Boundedness of the centered Hardy–Littlewood maximal operator on constant-exponent bounded
Hölder spaces `TauCeti.HolderSpace s X ℝ` when `0 < δ ≤ 1` and `(s : ℝ) ≤ δ`. -/
theorem exists_pos_norm_maximalHolder_le :
    ∃ C₁ > 0, ∀ f : TauCeti.HolderSpace s X ℝ,
      ‖maximalHolder μ hδ0 hδ1 hsδ f‖ ≤ C₁ * ‖f‖ :=
  ⟨1 + max 7 (1 + 12 * annularDecayConst μ δ * 2 ^ δ),
    by linarith [le_max_left (7 : ℝ) (1 + 12 * annularDecayConst μ δ * 2 ^ δ)],
    norm_maximalHolder_le μ hδ0 hδ1 hsδ⟩

end API

end MaximalHolder

/-! ### 4. Intended-Domain Non-Vacuity Witness on `(ℝ, volume)` -/

/-- Non-vacuity witness on `(ℝ, volume)` (`δ = 1`): the discontinuous variable exponent
`α x = if x = 0 then 0 else if x = 1 then 1 else 1 / 2` fails continuity (hence fails log-Hölder
continuity), attains both endpoint values `α 0 = 0` and `α 1 = 1`, satisfies `0 ≤ α x ≤ 1`
everywhere, and admits a non-constant `f : TauCeti.VariableHolderSpace α ℝ` with strictly positive
maximal function at `Real.pi / 2`. -/
theorem exists_discontinuous_exponent_touching_zero_one_maximalVariableHolder :
    let α : ℝ → ℝ := fun x ↦ if x = 0 then 0 else if x = 1 then 1 else 1 / 2
    ¬ Continuous α ∧ α 0 = 0 ∧ α 1 = 1 ∧ (∀ x, 0 ≤ α x ∧ α x ≤ 1) ∧
      ∃ (hα0 : ∀ x, 0 ≤ α x) (hα1 : ∀ x, α x ≤ 1) (f : TauCeti.VariableHolderSpace α ℝ),
        f 0 ≠ f (Real.pi / 2) ∧
          0 < maximalVariableHolder (volume : Measure ℝ) one_pos le_rfl hα0 hα1 f
            (Real.pi / 2) := by
  intro α
  have hdiscont : ¬ Continuous α := fun hcont ↦ by
    obtain ⟨r, hr, hball⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (1 / 4) (by norm_num)
    set x : ℝ := min (r / 2) (1 / 2)
    have hx_pos : 0 < x := lt_min (half_pos hr) (by norm_num)
    have hx_lt1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hx_dist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hclose := hball hx_dist
    have hαx : α x = 1 / 2 := by simp [α, hx_pos.ne', hx_lt1.ne]
    have hα0_eq : α 0 = 0 := by simp [α]
    rw [hαx, hα0_eq, Real.dist_eq] at hclose
    norm_num at hclose
  have hα0 : ∀ x, 0 ≤ α x := fun x ↦ by dsimp [α]; split_ifs <;> norm_num
  have hα1 : ∀ x, α x ≤ 1 := fun x ↦ by dsimp [α]; split_ifs <;> norm_num
  refine ⟨hdiscont, by norm_num [α], by norm_num [α], fun x ↦ ⟨hα0 x, hα1 x⟩, hα0, hα1, ?_⟩
  let sinBCF : ℝ →ᵇ ℝ := .ofNormedAddCommGroup Real.sin Real.continuous_sin 1
    fun x ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one x)
  have hsin_mem : MemHolder 1 (sinBCF : ℝ → ℝ) := Real.lipschitzWith_sin.holderWith.memHolder
  let f₁ : TauCeti.HolderSpace 1 ℝ ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction sinBCF hsin_mem
  have hα1' : ∀ x, α x ≤ (fun _ : ℝ ↦ ((1 : ℝ≥0) : ℝ)) x := fun x ↦ by
    simpa only [NNReal.coe_one] using hα1 x
  let f : TauCeti.VariableHolderSpace α ℝ :=
    TauCeti.VariableHolderSpace.ofExponentLeCLM hα0 hα1'
      ((TauCeti.VariableHolderSpace.constLIE 1).symm f₁)
  have hf_apply : ∀ x, f x = Real.sin x := fun x ↦ by
    dsimp only [f, f₁]
    rw [TauCeti.VariableHolderSpace.ofExponentLeCLM_apply,
      TauCeti.VariableHolderSpace.constLIE_symm_apply,
      TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]
    rfl
  refine ⟨f, by rw [hf_apply, hf_apply]; simp, ?_⟩
  rw [maximalVariableHolder_apply]
  have hdom : ‖f.toBoundedContinuousFunction (Real.pi / 2)‖ ≤
      realMaximalFunction (volume : Measure ℝ) (f : ℝ → ℝ) (Real.pi / 2) := by
    simpa only [TauCeti.VariableHolderSpace.coe_toBoundedContinuousFunction] using
      norm_apply_le_realMaximalFunction (μ := (volume : Measure ℝ)) f.toBoundedContinuousFunction
        (Real.pi / 2)
  have hval : ‖f.toBoundedContinuousFunction (Real.pi / 2)‖ = 1 := by
    rw [TauCeti.VariableHolderSpace.toBoundedContinuousFunction_apply, hf_apply]
    simp
  linarith

end Papers.arxiv_2303_16713
