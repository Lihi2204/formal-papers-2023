module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2306_10795.Defs
public import Papers.arxiv_2306_10795.Potentials

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2306_10795.CircleLemma
import Papers.arxiv_2306_10795.RootCriteria

/-!
# Circle Paley–Zygmund Clustering, Upper Limit, and Theorem 1.2

Formalization of the lower arc-measure bound on `uniformCircleMeasure 1`, the Paley–Zygmund
inequality (`\eqref{e10}`), the small-ball root clustering estimate (`\eqref{e91}`–`\eqref{e12}`),
the upper limit (`\eqref{e17}`, `\eqref{e13}`), Theorem 1.2, and
the active `[Nontrivial]` witness from Subhajit Ghosh, *On the Number of components of random
polynomial lemniscates* (`main.tex`, Sections 1 and 4).

## Main declarations

- **Circle arc lower bound and Paley–Zygmund inequality**:
  `Papers.arxiv_2306_10795.le_uniformCircleMeasure_one_real_ball`,
  `Papers.arxiv_2306_10795.paley_zygmund_ge`,
  `Papers.arxiv_2306_10795.measureReal_card_filter_ball_ge`.
- **Circle upper limit**:
  `Papers.arxiv_2306_10795.circle_expectation_div_le_half_add`,
  `Papers.arxiv_2306_10795.circle_expectation_limsup_le_half`.
- **Theorem 1.2 and witness**:
  `Papers.arxiv_2306_10795.tendsto_circle_expected_components_div`,
  `Papers.arxiv_2306_10795.exists_circle_expected_components_witness`.

## Source correspondence

- `\eqref{e10}` (`main.tex`, lines 813–815) — `Papers.arxiv_2306_10795.paley_zygmund_ge`.
- `\eqref{e91}`–`\eqref{e12}` (`main.tex`, lines 816–835) —
  `Papers.arxiv_2306_10795.le_uniformCircleMeasure_one_real_ball`,
  `Papers.arxiv_2306_10795.measureReal_card_filter_ball_ge`.
- `\eqref{e17}`, `\eqref{e13}`, and upper limit (`main.tex`, lines 808–811, 918–928) —
  `Papers.arxiv_2306_10795.circle_expectation_div_le_half_add`,
  `Papers.arxiv_2306_10795.circle_expectation_limsup_le_half`.
- Theorem 1.2 (`\label{uniform on circle}`, `main.tex`, lines 254–259) —
  `Papers.arxiv_2306_10795.tendsto_circle_expected_components_div`,
  `Papers.arxiv_2306_10795.exists_circle_expected_components_witness`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Arc lower bound on `uniformCircleMeasure 1` and Paley–Zygmund inequality -/

private lemma norm_circleExp_sub_one_le (θ : ℝ) : ‖(Circle.exp θ : ℂ) - 1‖ ≤ |θ| := by
  have hre : ((Circle.exp θ : ℂ) - 1).re = Real.cos θ - 1 := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp θ : ℂ) - 1).im = Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hcos, hsin, ← sq, ← sq]
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hnorm_eq : ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin_le
  linarith [hnorm_eq, hsin_le]

/-- Arc-measure lower bound for `uniformCircleMeasure 1` on the ball centered at `1 - δ` of radius
`2 * δ` (`main.tex`, lines 830–831): for `0 < δ ≤ 2`,
`(1 / Real.pi) * δ ≤ (uniformCircleMeasure 1).real (Metric.ball ((1 - δ : ℝ) : ℂ) (2 * δ))`. -/
theorem le_uniformCircleMeasure_one_real_ball {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    (1 / Real.pi) * δ ≤
      (uniformCircleMeasure 1).real (Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)) := by
  rw [Measure.real, uniformCircleMeasure_one_apply (-Real.pi) Metric.isOpen_ball.measurableSet,
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hsub : Set.Ioo (-δ) δ ⊆
      {θ ∈ Set.Ioc (-Real.pi) Real.pi |
        (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} := fun θ hθ ↦ by
    have hδ_pi : δ ≤ Real.pi := hδ2.trans Real.two_le_pi
    refine ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖(Circle.exp θ : ℂ) - (((1 - δ : ℝ) : ℂ))‖ ≤
        ‖(Circle.exp θ : ℂ) - 1‖ + ‖(1 : ℂ) - (((1 - δ : ℝ) : ℂ))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ 1 _
    have h2 : ‖(1 : ℂ) - (((1 - δ : ℝ) : ℂ))‖ = δ := by
      rw [show (1 : ℂ) - (((1 - δ : ℝ) : ℂ)) = (δ : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hδ0.le]
    have h3 : ‖(Circle.exp θ : ℂ) - 1‖ < δ :=
      (norm_circleExp_sub_one_le θ).trans_lt (abs_lt.mpr hθ)
    linarith
  have hvol : ENNReal.ofReal (2 * δ) ≤
      volume {θ ∈ Set.Ioc (-Real.pi) Real.pi |
        (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} := by
    calc ENNReal.ofReal (2 * δ) = volume (Set.Ioo (-δ) δ) := by
          rw [Real.volume_Ioo, show δ - -δ = 2 * δ by ring]
      _ ≤ volume {θ ∈ Set.Ioc (-Real.pi) Real.pi |
            (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} :=
          measure_mono hsub
  have hprod : ENNReal.ofReal ((1 / Real.pi) * δ) ≤
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        volume {θ ∈ Set.Ioc (-Real.pi) Real.pi |
          (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} := by
    calc ENNReal.ofReal ((1 / Real.pi) * δ)
        = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_inv_of_pos two_pi_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)
  have hsub_ioc : {θ ∈ Set.Ioc (-Real.pi) Real.pi |
        (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} ⊆
      Set.Ioc (-Real.pi) Real.pi := fun _ h ↦ h.1
  have hne : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      volume {θ ∈ Set.Ioc (-Real.pi) Real.pi |
        (Circle.exp θ : ℂ) ∈ Metric.ball (((1 - δ : ℝ) : ℂ)) (2 * δ)} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')
      ((measure_mono hsub_ioc).trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hne hprod)

/-- Paley–Zygmund inequality (`\eqref{e10}`, `main.tex` lines 813–815): for any nonnegative
`f ∈ L²(μ)` with `0 < ∫ f^2 ∂μ` and `0 ≤ a ≤ ∫ f ∂μ`,
`(1 - a / ∫ f ∂μ)^2 * ((∫ f ∂μ)^2 / ∫ f^2 ∂μ) ≤ μ.real {ω | a ≤ f ω}`. -/
theorem paley_zygmund_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ) (hf2_pos : 0 < ∫ ω, f ω ^ 2 ∂μ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha_le : a ≤ ∫ ω, f ω ∂μ) :
    (1 - a / ∫ ω, f ω ∂μ) ^ 2 * ((∫ ω, f ω ∂μ) ^ 2 / ∫ ω, f ω ^ 2 ∂μ) ≤
      μ.real {ω | a ≤ f ω} := by
  let E : Set Ω := {ω | a ≤ f ω}
  have hE_null : NullMeasurableSet E μ :=
    hf_int.aemeasurable.nullMeasurable (isClosed_Ici.preimage continuous_id).measurableSet
  have hE_ind_int : Integrable (E.indicator f) μ := hf_int.indicator₀ hE_null
  have hEc_ind_int : Integrable (Eᶜ.indicator f) μ := hf_int.indicator₀ hE_null.compl
  have hsplit_fun : ∀ ω, f ω = E.indicator f ω + Eᶜ.indicator f ω := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [E, hω]
  have hsplit_int : ∫ ω, f ω ∂μ = (∫ ω, E.indicator f ω ∂μ) + ∫ ω, Eᶜ.indicator f ω ∂μ := by
    calc ∫ ω, f ω ∂μ = ∫ ω, (E.indicator f ω + Eᶜ.indicator f ω) ∂μ := by
          simp_rw [← hsplit_fun]
      _ = (∫ ω, E.indicator f ω ∂μ) + ∫ ω, Eᶜ.indicator f ω ∂μ :=
          integral_add hE_ind_int hEc_ind_int
  have hEc_le_a : ∫ ω, Eᶜ.indicator f ω ∂μ ≤ a := by
    have hle : ∫ ω, Eᶜ.indicator f ω ∂μ ≤ ∫ _, a ∂μ := by
      refine integral_mono hEc_ind_int (integrable_const a) fun ω ↦ ?_
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        exact hω.le
      · rw [Set.indicator_of_notMem hω]; exact ha0
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hm_ge : ∫ ω, f ω ∂μ - a ≤ ∫ ω, E.indicator f ω ∂μ := by linarith
  have hm_sub_nn : 0 ≤ ∫ ω, f ω ∂μ - a := sub_nonneg.mpr ha_le
  have hE_nn : 0 ≤ ∫ ω, E.indicator f ω ∂μ :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _
  by_cases hm0 : ∫ ω, f ω ∂μ = 0
  · have ha_eq0 : a = 0 := le_antisymm (ha_le.trans_eq hm0) ha0
    simp [hm0, ha_eq0, measureReal_nonneg]
  have hm_pos : 0 < ∫ ω, f ω ∂μ := lt_of_le_of_ne (ha0.trans ha_le) (Ne.symm hm0)
  have hcs : (∫ ω, E.indicator f ω ∂μ) ^ 2 ≤ μ.real E * ∫ ω, f ω ^ 2 ∂μ := by
    have h1 : Integrable (fun ω ↦ (E.indicator f ω) ^ 2) μ := by
      refine hf2_int.mono' (hE_ind_int.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall ?_)
      intro ω; by_cases hω : ω ∈ E
      · simp [Set.indicator_of_mem hω, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [Set.indicator_of_notMem hω, sq_nonneg]
    have h1_le : ∫ ω, (E.indicator f ω) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ :=
      integral_mono h1 hf2_int fun ω ↦ by
        by_cases hω : ω ∈ E
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω, sq_nonneg]
    let g : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hg_int : Integrable (fun ω ↦ g ω ^ 2) μ := by
      have hsq : (fun ω ↦ g ω ^ 2) = g := by
        ext ω; by_cases hω : ω ∈ E <;> simp [g, hω]
      rw [hsq]; exact (integrable_const (1 : ℝ)).indicator₀ hE_null
    have hfg_int : Integrable (fun ω ↦ E.indicator f ω * g ω) μ := by
      have heq : (fun ω ↦ E.indicator f ω * g ω) = E.indicator f := by
        ext ω; by_cases hω : ω ∈ E <;> simp [g, hω]
      rw [heq]; exact hE_ind_int
    have hquad : ∀ t : ℝ, 0 ≤ (∫ ω, (E.indicator f ω) ^ 2 ∂μ) -
        2 * t * (∫ ω, E.indicator f ω ∂μ) + t ^ 2 * μ.real E := fun t ↦ by
      have hnn : 0 ≤ ∫ ω, (E.indicator f ω - t * g ω) ^ 2 ∂μ :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have heval : ∫ ω, (E.indicator f ω - t * g ω) ^ 2 ∂μ =
          (∫ ω, (E.indicator f ω) ^ 2 ∂μ) - 2 * t * (∫ ω, E.indicator f ω ∂μ) +
            t ^ 2 * μ.real E := by
        have hexp : (fun ω ↦ (E.indicator f ω - t * g ω) ^ 2) =
            fun ω ↦ ((E.indicator f ω) ^ 2 - (2 * t) * (E.indicator f ω * g ω)) +
              (t ^ 2) * (g ω ^ 2) := by
          ext ω; ring
        have hfg_eq : ∫ ω, E.indicator f ω * g ω ∂μ = ∫ ω, E.indicator f ω ∂μ := by
          congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [g, hω]
        have hg2_eq : ∫ ω, g ω ^ 2 ∂μ = μ.real E := by
          have hsq : (fun ω ↦ g ω ^ 2) = g := by
            ext ω; by_cases hω : ω ∈ E <;> simp [g, hω]
          rw [hsq, integral_indicator₀ hE_null, setIntegral_const, smul_eq_mul, mul_one]
        calc ∫ ω, (E.indicator f ω - t * g ω) ^ 2 ∂μ
            = ∫ ω, ((E.indicator f ω) ^ 2 - (2 * t) * (E.indicator f ω * g ω)) +
                (t ^ 2) * (g ω ^ 2) ∂μ := by simp_rw [hexp]
          _ = ∫ ω, ((E.indicator f ω) ^ 2 - (2 * t) * (E.indicator f ω * g ω)) ∂μ +
                ∫ ω, (t ^ 2) * (g ω ^ 2) ∂μ :=
              integral_add (h1.sub (hfg_int.const_mul (2 * t))) (hg_int.const_mul (t ^ 2))
          _ = (∫ ω, (E.indicator f ω) ^ 2 ∂μ - ∫ ω, (2 * t) * (E.indicator f ω * g ω) ∂μ) +
                ∫ ω, (t ^ 2) * (g ω ^ 2) ∂μ := by
              rw [integral_sub h1 (hfg_int.const_mul (2 * t))]
          _ = (∫ ω, (E.indicator f ω) ^ 2 ∂μ) - 2 * t * (∫ ω, E.indicator f ω ∂μ) +
                t ^ 2 * μ.real E := by
              rw [integral_const_mul, integral_const_mul, hfg_eq, hg2_eq]
      linarith
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := E)) with hp0 | hp_pos
    · have h0 : ∫ ω, E.indicator f ω ∂μ = 0 := by
        by_contra hne
        have hlt := hquad ((∫ ω, (E.indicator f ω) ^ 2 ∂μ + 1) / (2 * ∫ ω, E.indicator f ω ∂μ))
        rw [← hp0, mul_zero, add_zero] at hlt
        have h2 : 2 * ((∫ ω, (E.indicator f ω) ^ 2 ∂μ + 1) / (2 * ∫ ω, E.indicator f ω ∂μ)) *
            ∫ ω, E.indicator f ω ∂μ = ∫ ω, (E.indicator f ω) ^ 2 ∂μ + 1 := by
          field_simp [hne]
        linarith
      rw [h0, ← hp0]; norm_num
    · have hspec := hquad ((∫ ω, E.indicator f ω ∂μ) / μ.real E)
      have hsimp : 2 * ((∫ ω, E.indicator f ω ∂μ) / μ.real E) * (∫ ω, E.indicator f ω ∂μ) -
          ((∫ ω, E.indicator f ω ∂μ) / μ.real E) ^ 2 * μ.real E =
          (∫ ω, E.indicator f ω ∂μ) ^ 2 / μ.real E := by
        field_simp [hp_pos.ne']; ring
      have hdiv_le : (∫ ω, E.indicator f ω ∂μ) ^ 2 / μ.real E ≤ ∫ ω, (E.indicator f ω) ^ 2 ∂μ := by
        linarith
      rw [mul_comm (μ.real E)]
      exact (div_le_iff₀ hp_pos).mp (hdiv_le.trans h1_le)
  have hsq_le : (∫ ω, f ω ∂μ - a) ^ 2 ≤ μ.real E * ∫ ω, f ω ^ 2 ∂μ :=
    (pow_le_pow_left₀ hm_sub_nn hm_ge 2).trans hcs
  have hratio : (1 - a / ∫ ω, f ω ∂μ) ^ 2 * ((∫ ω, f ω ∂μ) ^ 2 / ∫ ω, f ω ^ 2 ∂μ) =
      (∫ ω, f ω ∂μ - a) ^ 2 / ∫ ω, f ω ^ 2 ∂μ := by
    field_simp [hm_pos.ne', hf2_pos.ne']
  rw [hratio, div_le_iff₀ hf2_pos]
  exact hsq_le

/-! ### 2. Small-ball root clustering on `S^1` (`\eqref{e91}`–`\eqref{e12}`) -/

private lemma le_measureReal_mem_sphere_and_prod_circle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    {n : ℕ} (hn : 1 ≤ n) (hX : ∀ j < n, AEMeasurable (X j) P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) {S : Set (ℂ × (Finset.Ico 1 n → ℂ))}
    (hS : MeasurableSet S) {c : ℝ}
    (hle : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      c ≤ P.real {ω | (z, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S}) :
    c ≤ P.real {ω | X 0 ω ∈ Metric.sphere (0 : ℂ) 1 ∧
      (X 0 ω, fun j : Finset.Ico 1 n ↦ X j.1 ω) ∈ S} := by
  rw [measureReal_mem_and_prod_eq_setIntegral hind hn hX Metric.isClosed_sphere.measurableSet hS]
  let Y : Ω → (Finset.Ico 1 n → ℂ) := fun ω j ↦ X j.1 ω
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX j.1 (Finset.mem_Ico.mp j.2).2
  have hf_meas : Measurable fun z : ℂ ↦ P.real {ω | (z, Y ω) ∈ S} := by
    have hfib : ∀ z : ℂ, P.real {ω | (z, Y ω) ∈ S} = ((P.map Y) (Prod.mk z ⁻¹' S)).toReal :=
      fun z ↦ by
        change (P (Y ⁻¹' (Prod.mk z ⁻¹' S))).toReal = _
        rw [Measure.map_apply_of_aemeasurable hY_aem (hS.preimage measurable_prodMk_left)]
    rw [funext hfib]; exact (measurable_measure_prodMk_left hS).ennreal_toReal
  have hf_int : IntegrableOn (fun z : ℂ ↦ P.real {ω | (z, Y ω) ∈ S})
      (Metric.sphere (0 : ℂ) 1) (P.map (X 0)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hm := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hf_int
    Metric.isClosed_sphere.measurableSet hle
  have hsph1 : (P.map (X 0)).real (Metric.sphere (0 : ℂ) 1) = 1 := by
    have h0 : (uniformCircleMeasure 1).real (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
      rw [Measure.real, show (uniformCircleMeasure 1) (Metric.sphere (0 : ℂ) 1)ᶜ = 0 from
        ae_iff.mp (ae_mem_sphere_uniformCircleMeasure zero_le_one), ENNReal.toReal_zero]
    have hsum := congrArg ENNReal.toReal
      (show (uniformCircleMeasure 1) (Metric.sphere (0 : ℂ) 1) +
          (uniformCircleMeasure 1) (Metric.sphere (0 : ℂ) 1)ᶜ = 1 by
        rw [measure_add_measure_compl Metric.isClosed_sphere.measurableSet, measure_univ])
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hsum
    rw [hmap, Measure.real]; rw [Measure.real] at h0; linarith
  rwa [setIntegral_const, smul_eq_mul, hsph1, one_mul] at hm

private lemma le_rpow_of_inv_rpow_le_c {c x p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (hx : c ^ p⁻¹ ≤ x) :
    c ≤ x ^ p := by
  calc c = (c ^ p⁻¹) ^ p := by rw [← Real.rpow_mul hc, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    _ ≤ x ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hc _) hx hp.le

/-- Paley–Zygmund clustering estimate (`\eqref{e91}`, `\eqref{e92}`, `\eqref{e9}`, `\eqref{e12}`,
`main.tex` lines 812–835): for `ε ∈ (0, 1 / 4)`, there exist `C > 0` and `N₀ ≥ 2` such that for
all `n ≥ N₀`, with probability at least `1 - C / n^{ε/2}`, at least `n^{ε/2}` roots among
`X 1, ..., X (n - 1)` lie inside `Metric.ball ((r : ℂ) * X 0 ω) r_tilde`. -/
theorem measureReal_card_filter_ball_ge {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = uniformCircleMeasure 1 →
        ∀ n ≥ N₀,
          let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε)); let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
          1 - C / (n : ℝ) ^ (ε / 2) ≤
            P.real {ω | (n : ℝ) ^ (ε / 2) ≤
              ((@Finset.filter _ (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)
                (Classical.decPred _) (Finset.Ico 1 n)).card : ℝ)} := by
  classical
  have hε0 : 0 < ε := hε.1
  have hε4 : ε < 1 / 4 := hε.2
  have h1mε : 0 < 1 - ε := by linarith
  let C : ℝ := 4 * Real.pi + 4 * Real.pi + 2 * Real.pi
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((4 * Real.pi) ^ ((ε / 2)⁻¹) + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((1 : ℝ) ^ ((1 - ε)⁻¹) + 1)
  refine ⟨C, by positivity, max (max N₁ N₂) 2, le_max_right _ _,
    fun {Ω _ P _ X} hind hident hmap n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only
  let δ : ℝ := (n : ℝ) ^ (-(1 - ε))
  let r : ℝ := 1 - δ
  let r_tilde : ℝ := 2 * δ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hδ_le_one : δ ≤ 1 := by
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) :=
      le_rpow_of_inv_rpow_le_c zero_le_one h1mε
        ((le_add_of_nonneg_right zero_le_one).trans (hN₂.trans (by exact_mod_cast hnN₂)))
    dsimp [δ]; rw [Real.rpow_neg hn_pos.le]; exact inv_le_one_of_one_le₀ hpow1
  have hδ_le_two : δ ≤ 2 := hδ_le_one.trans (by norm_num)
  let J := Finset.Ico 1 n
  let Y : Ω → (J → ℂ) := fun ω j ↦ X j.1 ω
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hY_aem : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun j ↦ hX_aem j.1
  let μ₁ : Measure ℂ := uniformCircleMeasure 1
  let μ_pi : Measure (J → ℂ) := Measure.pi (fun _ : J ↦ μ₁)
  have hY_map : P.map Y = μ_pi := by
    rw [(hind.precomp Subtype.val_injective).map_fun_eq_pi_map (fun j : J ↦ hX_aem j.1)]
    congr 1; funext j; exact (hident j.1).map_eq.trans hmap
  let S : Set (ℂ × (J → ℂ)) :=
    {p | (n : ℝ) ^ (ε / 2) ≤
      ((Finset.univ.filter (fun j : J ↦ p.2 j ∈ Metric.ball ((r : ℂ) * p.1) r_tilde)).card : ℝ)}
  have hS_meas : MeasurableSet S := by
    let f : (ℂ × (J → ℂ)) → ℝ := fun p ↦
      ∑ j : J, if p.2 j ∈ Metric.ball ((r : ℂ) * p.1) r_tilde then (1 : ℝ) else 0
    have hf_meas : Measurable f := by
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
      have hopen : IsOpen {p : ℂ × (J → ℂ) | p.2 j ∈ Metric.ball ((r : ℂ) * p.1) r_tilde} :=
        isOpen_lt (by fun_prop : Continuous fun p : ℂ × (J → ℂ) ↦
          dist (p.2 j) ((r : ℂ) * p.1)) continuous_const
      exact hopen.measurableSet
    have hS_eq : S = f ⁻¹' Set.Ici ((n : ℝ) ^ (ε / 2)) := by
      ext p
      simp only [S, f, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hS_eq]; exact hf_meas measurableSet_Ici
  have hpre : {ω | X 0 ω ∈ Metric.sphere (0 : ℂ) 1 ∧ (X 0 ω, Y ω) ∈ S} ⊆
      {ω | (n : ℝ) ^ (ε / 2) ≤ ((J.filter (fun j ↦
        X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card : ℝ)} := fun ω hω ↦ by
    have hmem : (n : ℝ) ^ (ε / 2) ≤ ((Finset.univ.filter
        (fun j : J ↦ Y ω j ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card : ℝ) := hω.2
    have hcard : (Finset.univ.filter
        (fun j : J ↦ Y ω j ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card =
        (J.filter (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card :=
      Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨j.2, hj.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ by
        rw [Finset.mem_filter] at hb
        exact ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩)
    change (n : ℝ) ^ (ε / 2) ≤ ((J.filter (fun j ↦
      X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card : ℝ)
    rwa [← hcard]
  refine (le_measureReal_mem_sphere_and_prod_circle hind hn1 (fun j _ ↦ hX_aem j) hmap hS_meas
      fun z hz ↦ ?_).trans (measureReal_mono hpre)
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let u : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩
  let B : Set ℂ := Metric.ball ((r : ℂ) * z) r_tilde
  let B₀ : Set ℂ := Metric.ball (r : ℂ) r_tilde
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hrot_pre : (fun x : ℂ ↦ (u : ℂ) * x) ⁻¹' B = B₀ := by
    ext x; simp only [Set.mem_preimage, B, B₀, Metric.mem_ball, dist_eq_norm, u]
    rw [show (z : ℂ) * x - (r : ℂ) * z = z * (x - (r : ℂ)) by ring, norm_mul, hz_norm, one_mul]
  have hθ_eq : μ₁.real B = μ₁.real B₀ := by
    rw [Measure.real, Measure.real]; congr 1
    dsimp only [μ₁]
    conv_lhs => rw [← map_rotation_uniformCircleMeasure 1 u]
    rw [Measure.map_apply (measurable_const_mul _) hB_meas, hrot_pre]
  let θ : ℝ := μ₁.real B
  have hθ_lb : (1 / Real.pi) * δ ≤ θ := by
    rw [show θ = μ₁.real B₀ from hθ_eq]
    exact le_uniformCircleMeasure_one_real_ball hδ_pos hδ_le_two
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lb
  let indB : ℂ → ℝ := fun x ↦ if x ∈ B then (1 : ℝ) else 0
  let sumF : (J → ℂ) → ℝ := fun y ↦ ∑ j : J, indB (y j)
  have hindB_meas : Measurable indB := by
    change Measurable fun x ↦ if x ∈ B then (1 : ℝ) else 0
    exact measurable_const.ite hB_meas measurable_const
  have hindB_int : Integrable indB μ₁ := by
    refine Integrable.of_bound hindB_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro x; by_cases hx : x ∈ B <;> simp [indB, hx]
  have hindB_val : ∫ x, indB x ∂μ₁ = θ := by
    have heq : indB = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ B <;> simp [indB, hx]
    rw [heq, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hindB_sq : ∀ x, indB x ^ 2 = indB x := fun x ↦ by
    by_cases hx : x ∈ B <;> simp [indB, hx]
  have hsum_nn : ∀ y, 0 ≤ sumF y := fun y ↦
    Finset.sum_nonneg fun j _ ↦ by by_cases h : y j ∈ B <;> simp [indB, h]
  have hindB_coord_int : ∀ j : J, Integrable (fun y : J → ℂ ↦ indB (y j)) μ_pi := fun j ↦
    Integrable.of_bound (hindB_meas.comp (measurable_pi_apply j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by by_cases h : y j ∈ B <;> simp [indB, h])
  have hsum_int : Integrable sumF μ_pi :=
    integrable_finsetSum _ fun j _ ↦ hindB_coord_int j
  have hsum_eval : ∫ y, sumF y ∂μ_pi = ((n : ℝ) - 1) * θ := by
    rw [integral_finsetSum _ fun j _ ↦ hindB_coord_int j]
    have hcoord : ∀ j : J, ∫ y : J → ℂ, indB (y j) ∂μ_pi = θ := fun j ↦ by
      have hmap_j : μ_pi.map (fun y : J → ℂ ↦ y j) = μ₁ :=
        (MeasureTheory.measurePreserving_eval (fun _ : J ↦ μ₁) j).map_eq
      rw [← hindB_val, ← hmap_j, integral_map (measurable_pi_apply j).aemeasurable
        hindB_meas.aestronglyMeasurable]
    simp_rw [hcoord]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hsum_sq_int : Integrable (fun y ↦ sumF y ^ 2) μ_pi := by
    refine Integrable.of_bound ((Finset.measurable_sum _ fun j _ ↦
        hindB_meas.comp (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable
      ((n : ℝ) ^ 2) (Filter.Eventually.of_forall fun y ↦ ?_)
    have hle : sumF y ≤ (n : ℝ) := by
      calc sumF y ≤ ∑ _j : J, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by by_cases h : y j ∈ B <;> simp [indB, h]
        _ = ((n - 1 : ℕ) : ℝ) := by simp [J]
        _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hsum_nn y) hle 2
  have hpair_eq : ∀ i j : J,
      ∫ y : J → ℂ, indB (y i) * indB (y j) ∂μ_pi = if i = j then θ else θ ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp_rw [← sq, hindB_sq]
      have hmap_i : μ_pi.map (fun y : J → ℂ ↦ y i) = μ₁ :=
        (MeasureTheory.measurePreserving_eval (fun _ : J ↦ μ₁) i).map_eq
      simp only [ite_true]
      rw [← hindB_val, ← hmap_i, integral_map (measurable_pi_apply i).aemeasurable
        hindB_meas.aestronglyMeasurable]
    · simp only [hij, ite_false]
      let φ : J → ℂ → ℝ := fun m x ↦
        if m = i then indB x else if m = j then indB x else 1
      have hprod_eq : ∀ y : J → ℂ, indB (y i) * indB (y j) = ∏ m : J, φ m (y m) := fun y ↦ by
        have hsplit : (Finset.univ : Finset J) = insert i (insert j (Finset.univ \ {i, j})) := by
          ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_singleton, true_iff]; tauto
        change indB (y i) * indB (y j) = Finset.prod Finset.univ (fun m : J ↦ φ m (y m))
        rw [hsplit, Finset.prod_insert (by simp [hij]), Finset.prod_insert (by simp)]
        have h1 : φ i (y i) = indB (y i) := by simp [φ]
        have h2 : φ j (y j) = indB (y j) := by simp [φ, Ne.symm hij]
        have h3 : ∏ m ∈ Finset.univ \ {i, j}, φ m (y m) = 1 :=
          Finset.prod_eq_one fun m hm ↦ by
            have hmi : m ≠ i := fun h ↦ by simp [h] at hm
            have hmj : m ≠ j := fun h ↦ by simp [h] at hm
            simp [φ, hmi, hmj]
        rw [h1, h2, h3, mul_one]
      simp_rw [hprod_eq]
      rw [integral_fintype_prod_eq_prod _]
      have hm_val : ∀ m : J, ∫ x, φ m x ∂μ₁ = if m = i ∨ m = j then θ else 1 := fun m ↦ by
        dsimp only [φ]
        by_cases hmi : m = i
        · simp only [hmi, ite_true, true_or, hindB_val]
        · by_cases hmj : m = j
          · simp only [hmj, Ne.symm hij, ite_false, ite_true, or_true, hindB_val]
          · simp only [hmi, hmj, ite_false, or_self, integral_const, probReal_univ, one_smul]
      simp_rw [hm_val]
      have hsplit : (Finset.univ : Finset J) = insert i (insert j (Finset.univ \ {i, j})) := by
        ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_singleton, true_iff]; tauto
      change Finset.prod Finset.univ (fun m : J ↦ if m = i ∨ m = j then θ else 1) = θ ^ 2
      rw [hsplit, Finset.prod_insert (by simp [hij]), Finset.prod_insert (by simp)]
      have h1 : (if i = i ∨ i = j then θ else 1) = θ := by simp
      have h2 : (if j = i ∨ j = j then θ else 1) = θ := by simp
      have h3 : ∏ m ∈ Finset.univ \ {i, j}, (if m = i ∨ m = j then θ else 1) = 1 :=
        Finset.prod_eq_one fun m hm ↦ by
          have hmi : m ≠ i := fun h ↦ by simp [h] at hm
          have hmj : m ≠ j := fun h ↦ by simp [h] at hm
          simp [hmi, hmj]
      rw [h1, h2, h3, mul_one, sq]
  have hsum_sq_eval :
      ∫ y, sumF y ^ 2 ∂μ_pi = ((n : ℝ) - 1) * θ + ((n : ℝ) - 1) * ((n : ℝ) - 2) * θ ^ 2 := by
    have hsq_exp : ∀ y : J → ℂ, sumF y ^ 2 = ∑ i : J, ∑ j : J, indB (y i) * indB (y j) :=
      fun y ↦ by dsimp only [sumF]; rw [sq, Finset.sum_mul_sum]
    have hij_int : ∀ i j : J, Integrable (fun y : J → ℂ ↦ indB (y i) * indB (y j)) μ_pi :=
      fun i j ↦ Integrable.of_bound
        ((hindB_meas.comp (measurable_pi_apply i)).mul
          (hindB_meas.comp (measurable_pi_apply j))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by by_cases h : y i ∈ B <;> simp [indB, h])
            (by by_cases h : y j ∈ B <;> simp [indB, h]))]
          by_cases hi : y i ∈ B <;> by_cases hj : y j ∈ B <;> simp [indB, hi, hj])
    simp_rw [hsq_exp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
    have hinner : ∀ i : J,
        ∫ y : J → ℂ, (∑ j : J, indB (y i) * indB (y j)) ∂μ_pi = θ + ((n : ℝ) - 2) * θ ^ 2 :=
      fun i ↦ by
        rw [integral_finsetSum _ fun j _ ↦ hij_int i j]
        simp_rw [hpair_eq i]
        have heq : ∑ j : J, (if i = j then θ else θ ^ 2) =
            θ + ∑ _j ∈ Finset.univ.erase i, θ ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then θ else θ ^ 2)
            (Finset.mem_univ i)]
          simp only [ite_true]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [Ne.symm (Finset.mem_erase.mp hj).1]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_coe, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub hn1, Nat.cast_one]
        ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hn1, Nat.cast_one]
    ring
  have hsum_sq_pos : 0 < ∫ y, sumF y ^ 2 ∂μ_pi := by
    rw [hsum_sq_eval]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hn1_pos hθ_pos)
      (mul_nonneg (mul_nonneg hn1_pos.le hn2_nn) (sq_nonneg θ))
  have hmean_ge_1 : (n : ℝ) ^ ε / (2 * Real.pi) ≤ ((n : ℝ) - 1) * θ := by
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    calc (n : ℝ) ^ ε / (2 * Real.pi)
        = ((n : ℝ) / 2) * ((1 / Real.pi) * δ) := by
          dsimp [δ]
          have hn_split : (n : ℝ) ^ ε = (n : ℝ) * (n : ℝ) ^ (-(1 - ε)) := by
            calc (n : ℝ) ^ ε = (n : ℝ) ^ ((1 : ℝ) + (-(1 - ε))) := by congr 1; ring
              _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - ε)) := Real.rpow_add hn_pos _ _
              _ = (n : ℝ) * (n : ℝ) ^ (-(1 - ε)) := by rw [Real.rpow_one]
          rw [hn_split]
          ring
      _ ≤ ((n : ℝ) - 1) * θ := mul_le_mul hn_half hθ_lb (by positivity) (by linarith)
  have h4pi_le : 4 * Real.pi ≤ (n : ℝ) ^ (ε / 2) :=
    le_rpow_of_inv_rpow_le_c (by positivity) (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (hN₁.trans (by exact_mod_cast hnN₁)))
  have hmean_ge : 2 * (n : ℝ) ^ (ε / 2) ≤ ((n : ℝ) - 1) * θ := by
    have hsplit : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : (n : ℝ) ^ (ε / 2) * (2 * (2 * Real.pi)) ≤ (n : ℝ) ^ ε := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hn_pos.le _)
    have h2 : 2 * (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε / (2 * Real.pi) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact h2.trans hmean_ge_1
  have ha_le : (n : ℝ) ^ (ε / 2) ≤ ∫ y, sumF y ∂μ_pi := by
    rw [hsum_eval]; linarith [Real.rpow_pos_of_pos hn_pos (ε / 2)]
  have hpz := paley_zygmund_ge hsum_nn hsum_int hsum_sq_int hsum_sq_pos
    (Real.rpow_nonneg hn_pos.le _) ha_le
  have hvar_ratio : 1 - (4 * Real.pi) / (n : ℝ) ^ ε ≤
      (∫ y, sumF y ∂μ_pi) ^ 2 / ∫ y, sumF y ^ 2 ∂μ_pi := by
    rw [hsum_eval, hsum_sq_eval]
    let m : ℝ := ((n : ℝ) - 1) * θ
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hmean_ge_1
    have hub_den : ((n : ℝ) - 1) * θ + ((n : ℝ) - 1) * ((n : ℝ) - 2) * θ ^ 2 ≤ m + m ^ 2 := by
      dsimp only [m]
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hle : ((n : ℝ) - 1) * ((n : ℝ) - 2) * θ ^ 2 ≤ (((n : ℝ) - 1) * θ) ^ 2 := by
        rw [mul_pow]
        have : ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ ((n : ℝ) - 1) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hn1_pos.le
        exact mul_le_mul_of_nonneg_right this (sq_nonneg θ)
      linarith
    have hstep1 : m ^ 2 / (m + m ^ 2) ≤
        (((n : ℝ) - 1) * θ) ^ 2 /
          (((n : ℝ) - 1) * θ + ((n : ℝ) - 1) * ((n : ℝ) - 2) * θ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg m)
        (by rw [← hsum_sq_eval]; exact hsum_sq_pos) hub_den
    have hstep2 : 1 - 1 / m ≤ m ^ 2 / (m + m ^ 2) := by
      have hden : 0 < m + m ^ 2 := by positivity
      have hmul_le : (1 - 1 / m) * (m + m ^ 2) ≤ m ^ 2 := by
        have hid : (1 - 1 / m) * (m + m ^ 2) = m ^ 2 - 1 := by
          field_simp [hm_pos.ne']; ring
        linarith
      exact (le_div_iff₀ hden).mpr hmul_le
    have hstep3 : 1 - 2 * Real.pi / (n : ℝ) ^ ε ≤ 1 - 1 / m := by
      have hdiv : 1 / m ≤ 2 * Real.pi / (n : ℝ) ^ ε := by
        rw [div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hn_pos ε), one_mul]
        calc (n : ℝ) ^ ε = (n : ℝ) ^ ε / (2 * Real.pi) * (2 * Real.pi) := by
              field_simp [Real.pi_pos.ne']
          _ ≤ m * (2 * Real.pi) := mul_le_mul_of_nonneg_right hmean_ge_1 (by positivity)
          _ = 2 * Real.pi * m := by ring
      linarith
    have h2pi_4pi : 2 * Real.pi / (n : ℝ) ^ ε ≤ 4 * Real.pi / (n : ℝ) ^ ε :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
    exact (by linarith : 1 - 4 * Real.pi / (n : ℝ) ^ ε ≤ 1 - 2 * Real.pi / (n : ℝ) ^ ε).trans
      (hstep3.trans (hstep2.trans hstep1))
  have hmean_term : 1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2) ≤
      (1 - (n : ℝ) ^ (ε / 2) / ∫ y, sumF y ∂μ_pi) ^ 2 := by
    have hmean_pos : 0 < ∫ y, sumF y ∂μ_pi := by
      rw [hsum_eval]
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      exact mul_pos hn1_pos hθ_pos
    have hdiv : (n : ℝ) ^ (ε / 2) / ∫ y, sumF y ∂μ_pi ≤ (2 * Real.pi) / (n : ℝ) ^ (ε / 2) := by
      rw [div_le_div_iff₀ hmean_pos (Real.rpow_pos_of_pos hn_pos _), hsum_eval]
      calc (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ = ((n : ℝ) ^ ε / (2 * Real.pi)) * (2 * Real.pi) := by
            field_simp [Real.pi_pos.ne']
        _ ≤ (((n : ℝ) - 1) * θ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hmean_ge_1 (by positivity)
        _ = 2 * Real.pi * (((n : ℝ) - 1) * θ) := by ring
    have hsq1 : (1 - (2 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 ≤
        (1 - (n : ℝ) ^ (ε / 2) / ∫ y, sumF y ∂μ_pi) ^ 2 :=
      pow_le_pow_left₀ (by
        have : 2 * Real.pi / (n : ℝ) ^ (ε / 2) ≤ 1 := (div_le_one (by positivity)).mpr
          (by linarith [Real.pi_pos])
        linarith) (by linarith) 2
    have hbern : 1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2) ≤
        (1 - (2 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 := by
      have hid : (1 - (2 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 =
          1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2) + ((2 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 := by
        ring
      have hsq_nn : 0 ≤ ((2 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 := sq_nonneg _
      linarith
    exact hbern.trans hsq1
  have h4pi_eps : (4 * Real.pi) / (n : ℝ) ^ ε ≤ (4 * Real.pi) / (n : ℝ) ^ (ε / 2) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith))
  have h1_nn : 0 ≤ 1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2) := by
    have hle1 : (4 * Real.pi) / (n : ℝ) ^ (ε / 2) ≤ 1 := (div_le_one (by positivity)).mpr h4pi_le
    linarith
  have hprod : (1 - C / (n : ℝ) ^ (ε / 2)) ≤
      (1 - (n : ℝ) ^ (ε / 2) / ∫ y, sumF y ∂μ_pi) ^ 2 *
        ((∫ y, sumF y ∂μ_pi) ^ 2 / ∫ y, sumF y ^ 2 ∂μ_pi) := by
    have hvar2 : 1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2) ≤
        (∫ y, sumF y ∂μ_pi) ^ 2 / ∫ y, sumF y ^ 2 ∂μ_pi :=
      (sub_le_sub_left h4pi_eps 1).trans hvar_ratio
    have hmul : (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) *
        (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) ≤
        (1 - (n : ℝ) ^ (ε / 2) / ∫ y, sumF y ∂μ_pi) ^ 2 *
          ((∫ y, sumF y ∂μ_pi) ^ 2 / ∫ y, sumF y ^ 2 ∂μ_pi) :=
      mul_le_mul hmean_term hvar2 h1_nn (sq_nonneg _)
    have hexp : 1 - (8 * Real.pi) / (n : ℝ) ^ (ε / 2) ≤
        (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) * (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) := by
      have hid : (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) *
          (1 - (4 * Real.pi) / (n : ℝ) ^ (ε / 2)) =
          1 - (8 * Real.pi) / (n : ℝ) ^ (ε / 2) + ((4 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 := by
        ring
      have hsq_nn : 0 ≤ ((4 * Real.pi) / (n : ℝ) ^ (ε / 2)) ^ 2 := sq_nonneg _
      linarith
    have hC_ge : 8 * Real.pi / (n : ℝ) ^ (ε / 2) ≤ C / (n : ℝ) ^ (ε / 2) :=
      div_le_div_of_nonneg_right (by dsimp [C]; linarith [Real.pi_pos]) (by positivity)
    exact (sub_le_sub_left hC_ge 1).trans (hexp.trans hmul)
  have hpre_map : P.real {ω | (z, Y ω) ∈ S} = μ_pi.real {y | (n : ℝ) ^ (ε / 2) ≤ sumF y} := by
    have hS_z : MeasurableSet {y : J → ℂ | (z, y) ∈ S} := hS_meas.preimage measurable_prodMk_left
    have heq : {y : J → ℂ | (z, y) ∈ S} = {y | (n : ℝ) ^ (ε / 2) ≤ sumF y} := by
      ext y
      simp only [S, sumF, indB, Set.mem_ofPred_eq, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rfl
    rw [← heq]
    change (P (Y ⁻¹' {y | (z, y) ∈ S})).toReal = (μ_pi {y | (z, y) ∈ S}).toReal
    rw [← Measure.map_apply_of_aemeasurable hY_aem hS_z, hY_map]
  rw [hpre_map]
  exact hprod.trans hpz

/-! ### 3. Circle upper limit and Theorem 1.2 -/

private lemma card_filter_connectedComponentIn_ge_of_ball {n : ℕ} (hn : 1 ≤ n) {z : ℕ → ℂ}
    {r r_tilde : ℝ} (hz0 : ‖z 0‖ = 1) (hsep : |1 - r| < r_tilde)
    (hball : Metric.ball ((r : ℂ) * z 0) r_tilde ⊆ (monicFromRoots n z).lemniscate 1)
    {M : ℕ} (hmany : M ≤ (@Finset.filter _ (fun j ↦ z j ∈ Metric.ball ((r : ℂ) * z 0) r_tilde)
      (Classical.decPred _) (Finset.Ico 1 n)).card + 1) :
    M ≤ (@Finset.filter _ (fun j ↦
      z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z 0))
      (Classical.decPred _) (Finset.range n)).card := by
  classical
  have hz0_ball : z 0 ∈ Metric.ball ((r : ℂ) * z 0) r_tilde := by
    rw [Metric.mem_ball, dist_eq_norm,
      show z 0 - (r : ℂ) * z 0 = (((1 - r : ℝ) : ℂ)) * z 0 by push_cast; ring,
      norm_mul, hz0, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hsep
  have hsub_comp : Metric.ball ((r : ℂ) * z 0) r_tilde ⊆
      connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z 0) :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn hz0_ball hball
  let S₁ := (Finset.Ico 1 n).filter (fun j ↦ z j ∈ Metric.ball ((r : ℂ) * z 0) r_tilde)
  have hdisj : 0 ∉ S₁ := fun h ↦ by simp [S₁] at h
  have hsub_fin : insert 0 S₁ ⊆ (Finset.range n).filter (fun j ↦
      z j ∈ connectedComponentIn ((monicFromRoots n z).lemniscate 1) (z 0)) := fun j hj ↦ by
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hj with rfl | hj1
    · exact ⟨Finset.mem_range.mpr hn, hsub_comp hz0_ball⟩
    · rw [Finset.mem_filter, Finset.mem_Ico] at hj1
      exact ⟨Finset.mem_range.mpr hj1.1.2, hsub_comp hj1.2⟩
  calc M ≤ S₁.card + 1 := by convert hmany
    _ = (insert 0 S₁).card := (Finset.card_insert_of_notMem hdisj).symm
    _ ≤ _ := by convert Finset.card_le_card hsub_fin

/-- Quantitative upper bound on `𝔼[C(Λ_n)] / n` for i.i.d. uniform roots on `S^1`
(`\eqref{e17}`, `\eqref{e13}`, `main.tex` lines 808–811, 918–928): for every `ε ∈ (0, 1 / 4)`,
`∃ C > 0, ∃ N₀, ∀ n ≥ N₀, 𝔼[C(Λ_n)] / n ≤ 1 / 2 + C / n^{ε / 2}`. -/
theorem circle_expectation_div_le_half_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀,
      (∫ ω, (Nat.card (ConnectedComponents
        ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ) ≤
        1 / 2 + C / (n : ℝ) ^ (ε / 2) := by
  classical
  obtain ⟨C₁, hC₁_pos, hball_ge⟩ := measureReal_ball_subset_lemniscate_ge hε
  obtain ⟨C₂, hC₂_pos, N₂, _, hcard_ge⟩ := measureReal_card_filter_ball_ge hε
  let C : ℝ := C₁ + C₂ + 2
  refine ⟨C, by positivity, max N₂ 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hnN₂ : N₂ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let t : ℝ := (n : ℝ) ^ (ε / 2)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  let M : ℕ := Nat.ceil t
  have hMt : t ≤ (M : ℝ) := Nat.le_ceil t
  let S_comp : Set (Fin n → ℂ) := {z |
    M ≤ (Finset.univ.filter (fun j : Fin n ↦
      z j ∈ connectedComponentIn
        ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
        (z ⟨0, hn1⟩))).card}
  have hS_comp_meas : MeasurableSet S_comp := by
    let F : (Fin n → ℂ) → ℝ := fun z ↦
      ∑ j : Fin n, if connectedComponentIn
          ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
          (z j) =
        connectedComponentIn
          ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
          (z ⟨0, hn1⟩) then (1 : ℝ) else 0
    have hF_meas : Measurable F := Finset.measurable_sum _ fun j _ ↦
      measurable_const.ite (measurableSet_connectedComponentIn_eq_monicFromRoots n j ⟨0, hn1⟩)
        measurable_const
    have heq_set : S_comp = F ⁻¹' Set.Ici (M : ℝ) := by
      ext z
      simp only [S_comp, F, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
      have hroot_mem : ∀ j : Fin n,
          z j ∈ (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1 :=
        fun j ↦ by
          rw [Polynomial.mem_lemniscate]
          have hr : (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).IsRoot
              (z j) :=
            (isRoot_monicFromRoots_iff n _ (z j)).mpr ⟨j.1, Finset.mem_range.mpr j.2, by simp [j.2]⟩
          rw [hr.eq_zero, norm_zero]; exact one_pos
      have hmem_iff : ∀ j : Fin n,
          z j ∈ connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z ⟨0, hn1⟩) ↔
          connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z j) =
          connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z ⟨0, hn1⟩) :=
        fun j ↦ ⟨fun hj ↦ (connectedComponentIn_eq hj).symm,
          fun heq ↦ heq ▸ mem_connectedComponentIn (hroot_mem j)⟩
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ z j ∈ connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z ⟨0, hn1⟩))).card =
          (Finset.univ.filter (fun j : Fin n ↦ connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z j) = connectedComponentIn
            ((monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).lemniscate 1)
            (z ⟨0, hn1⟩))).card := by
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmem_iff j
      rw [hcard, Finset.card_filter]
      rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq_set]; exact hF_meas measurableSet_Ici
  let E : ℕ → Set Ω := fun i ↦ if hi : i < n then
    {ω | M ≤ ((Finset.range n).filter (fun j ↦
      X j ω ∈ connectedComponentIn ((randomRootPoly X n ω).lemniscate 1) (X i ω))).card}
    else ∅
  have hE_pre : ∀ {i : ℕ} (hi : i < n),
      E i = {ω | (fun k : Fin n ↦ X ((Equiv.swap ⟨0, hn1⟩ ⟨i, hi⟩) k).1 ω) ∈ S_comp} := by
    intro i hi
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn1⟩ ⟨i, hi⟩
    ext ω
    simp only [E, hi, ↓reduceDIte, Set.mem_ofPred_eq, S_comp]
    have hpoly_eq : monicFromRoots n (fun k ↦ if hk : k < n then X (σ ⟨k, hk⟩).1 ω else 0) =
        randomRootPoly X n ω := by
      rw [randomRootPoly_def, monicFromRoots_def, monicFromRoots_def,
        ← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
      calc (∏ k : Fin n, (Polynomial.X -
              Polynomial.C (if hk : k.1 < n then X (σ ⟨k.1, hk⟩).1 ω else 0)))
          = ∏ k : Fin n, (Polynomial.X - Polynomial.C (X (σ k).1 ω)) :=
            Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
        _ = ∏ k : Fin n, (Polynomial.X - Polynomial.C (X k.1 ω)) :=
            Equiv.prod_comp σ (fun k : Fin n ↦ Polynomial.X - Polynomial.C (X k.1 ω))
    have hcard_eq : ((Finset.range n).filter (fun j ↦
          X j ω ∈ connectedComponentIn ((randomRootPoly X n ω).lemniscate 1) (X i ω))).card =
        (Finset.univ.filter (fun j : Fin n ↦
          X (σ j).1 ω ∈
            connectedComponentIn
              ((monicFromRoots n (fun k ↦ if hk : k < n then X (σ ⟨k, hk⟩).1 ω else 0)).lemniscate
                1)
              (X (σ ⟨0, hn1⟩).1 ω))).card := by
      rw [hpoly_eq, show (σ ⟨0, hn1⟩).1 = i by simp [σ]]
      refine Finset.card_bij (fun j _ ↦ by
          by_cases hj : j < n
          · exact σ.symm ⟨j, hj⟩
          · exact ⟨0, hn1⟩)
        (fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          have hj_lt : j < n := Finset.mem_range.mp hj.1
          simp only [hj_lt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [σ] using hj.2)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have hj₁_lt : j₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
          have hj₂_lt : j₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
          simp only [hj₁_lt, hj₂_lt, ↓reduceDIte] at h
          exact congrArg Fin.val (σ.symm.injective h))
        (fun b hb ↦ by
          rw [Finset.mem_filter] at hb
          refine ⟨(σ b).1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (σ b).2, hb.2⟩, ?_⟩
          simp [(σ b).2])
    rw [hcard_eq]
  have hE_meas : ∀ i < n, NullMeasurableSet (E i) P := fun i hi ↦ by
    rw [hE_pre hi]
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn1⟩ ⟨i, hi⟩
    exact (aemeasurable_pi_iff.mpr fun k : Fin n ↦ hX_aem (σ k).1).nullMeasurableSet_preimage
      hS_comp_meas
  have hE_eq : ∀ i < n, P.real (E i) = P.real (E 0) := fun i hi ↦ by
    rw [hE_pre hi, hE_pre hn1]
    have h0 : Equiv.swap (⟨0, hn1⟩ : Fin n) ⟨0, hn1⟩ = 1 := Equiv.swap_self _
    have h1 := measureReal_pi_comp_perm_eq hind (fun j _ ↦ hident j)
      (Equiv.swap ⟨0, hn1⟩ ⟨i, hi⟩) hS_comp_meas
    simpa [h0] using h1
  let R : Ω → ℝ := fun ω ↦
    (∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·), compCountWithRoots n (fun j ↦ X j ω) k : ℝ)
  have hR_int : Integrable R P :=
    integrable_sum_compCountWithRoots_filter_ge_randomRootPoly (fun j _ ↦ hX_aem j) M
  have hE_ub : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        (n : ℝ) - (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card + R ω := fun ω ↦ by
    have hdet := natCard_lemniscate_le_sub_largeRootCount_add_sum_ge n (fun j ↦ X j ω) M
    let D : Finset ℕ := @Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _) (Finset.range n)
    have hD_eq : D.card =
        (@Finset.filter _ (fun i ↦ M ≤ (@Finset.filter _ (fun j ↦
          X j ω ∈ connectedComponentIn ((monicFromRoots n (fun k ↦ X k ω)).lemniscate 1)
            (X i ω)) (Classical.decPred _) (Finset.range n)).card)
          (Classical.decPred _) (Finset.range n)).card := by
      congr 1; ext i; simp only [D, Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun hi ↦ ?_
      simp only [E, hi, ↓reduceDIte, Set.mem_ofPred_eq]
      have hcard : ∀ (s₁ s₂ : Finset ℕ), (∀ j, j ∈ s₁ ↔ j ∈ s₂) → (M ≤ s₁.card ↔ M ≤ s₂.card) :=
        fun s₁ s₂ h ↦ by rw [Finset.ext h]
      exact hcard _ _ fun j ↦ by rw [@Finset.mem_filter, @Finset.mem_filter, randomRootPoly_def]
    have hD_le : D.card ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_range n)
    have hdet' : Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) ≤
        n - D.card + ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
          compCountWithRoots n (fun j ↦ X j ω) k := by
      rwa [randomRootPoly_def, hD_eq]
    have hdet_r : (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        ((n - D.card + ∑ k ∈ (Finset.Icc 1 n).filter (M ≤ ·),
          compCountWithRoots n (fun j ↦ X j ω) k : ℕ) : ℝ) := by
      exact_mod_cast hdet'
    rwa [Nat.cast_add, Nat.cast_sub hD_le, Nat.cast_sum] at hdet_r
  have hexp_le := integral_natCard_connectedComponents_le_sub_mul_add (fun j _ ↦ hX_aem j)
    hE_meas hE_eq hR_int hE_ub
  have hR_le : ∫ ω, R ω ∂P ≤ (n : ℝ) / t := by
    have hpt : ∀ ω, R ω ≤ (n : ℝ) / t := fun ω ↦
      sum_compCountWithRoots_filter_ge_cast_le_div n (fun j ↦ X j ω) ht_pos hMt
    have h := integral_mono hR_int (integrable_const ((n : ℝ) / t)) hpt
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  let r : ℝ := 1 - (n : ℝ) ^ (-(1 - ε))
  let r_tilde : ℝ := 2 * (n : ℝ) ^ (-(1 - ε))
  let A_ball : Set Ω :=
    {ω | Metric.ball ((r : ℂ) * X 0 ω) r_tilde ⊆ (randomRootPoly X n ω).lemniscate 1}
  let A_cnt : Set Ω :=
    {ω | t ≤ ((@Finset.filter _ (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)
      (Classical.decPred _) (Finset.Ico 1 n)).card : ℝ)}
  let A_sph : Set Ω := {ω | X 0 ω ∈ Metric.sphere (0 : ℂ) 1}
  have hA_sph : P.real A_sphᶜ = 0 := by
    have hnull : P A_sphᶜ = 0 := by
      change P (X 0 ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ) = 0
      rw [← Measure.map_apply_of_aemeasurable (hX_aem 0)
        Metric.isClosed_sphere.measurableSet.compl, hmap]
      exact ae_iff.mp (ae_mem_sphere_uniformCircleMeasure zero_le_one)
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  have hsub_E0 : A_ball ∩ A_cnt ∩ A_sph ⊆ E 0 := fun ω ⟨⟨hball, hcnt⟩, hsph⟩ ↦ by
    have hE0_def : E 0 = {ω | M ≤ ((Finset.range n).filter (fun j ↦
        X j ω ∈ connectedComponentIn ((randomRootPoly X n ω).lemniscate 1) (X 0 ω))).card} :=
      dite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 < n) h
    rw [hE0_def, Set.mem_ofPred_eq]
    have hnorm0 : ‖X 0 ω‖ = 1 := mem_sphere_zero_iff_norm.mp hsph
    have hsep : |1 - r| < r_tilde := by
      have hδ_pos : 0 < (n : ℝ) ^ (-(1 - ε)) := Real.rpow_pos_of_pos hn_pos _
      rw [show 1 - r = (n : ℝ) ^ (-(1 - ε)) by dsimp [r]; ring, abs_of_pos hδ_pos]
      dsimp [r_tilde]; linarith
    have hmany : M ≤ (@Finset.filter _ (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)
        (Classical.decPred _) (Finset.Ico 1 n)).card + 1 := by
      have hcnt' : t ≤ ((@Finset.filter _ (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)
          (Classical.decPred _) (Finset.Ico 1 n)).card : ℝ) := hcnt
      exact Nat.ceil_le.mpr (hcnt'.trans (by norm_cast; omega))
    have hball' : Metric.ball ((r : ℂ) * X 0 ω) r_tilde ⊆
        (monicFromRoots n (fun j ↦ X j ω)).lemniscate 1 := by
      simpa only [A_ball, Set.mem_ofPred_eq, randomRootPoly_def] using hball
    rw [randomRootPoly_def]
    exact card_filter_connectedComponentIn_ge_of_ball hn1 hnorm0 hsep hball' hmany
  have hAcnt_c_meas : NullMeasurableSet A_cntᶜ P := by
    let S_cnt : Set (Fin n → ℂ) := {z |
      t ≤ ((Finset.Ico 1 n).filter (fun j ↦
        (if hj : j < n then z ⟨j, hj⟩ else 0) ∈
          Metric.ball ((r : ℂ) * z ⟨0, hn1⟩) r_tilde)).card}
    have hS_cnt_meas : MeasurableSet S_cnt := by
      let g : (Fin n → ℂ) → ℝ := fun z ↦
        ∑ j ∈ Finset.Ico 1 n, if (if hj : j < n then z ⟨j, hj⟩ else 0) ∈
          Metric.ball ((r : ℂ) * z ⟨0, hn1⟩) r_tilde then (1 : ℝ) else 0
      have hg_meas : Measurable g := by
        refine Finset.measurable_sum _ fun j hj_mem ↦ Measurable.ite ?_ measurable_const
          measurable_const
        have hj : j < n := (Finset.mem_Ico.mp hj_mem).2
        simp only [hj, ↓reduceDIte]
        have hopen : IsOpen {z : Fin n → ℂ |
            z ⟨j, hj⟩ ∈ Metric.ball ((r : ℂ) * z ⟨0, hn1⟩) r_tilde} :=
          isOpen_lt (by fun_prop : Continuous fun z : Fin n → ℂ ↦
            dist (z ⟨j, hj⟩) ((r : ℂ) * z ⟨0, hn1⟩)) continuous_const
        exact hopen.measurableSet
      have hS_eq : S_cnt = g ⁻¹' Set.Ici t := by
        ext z
        simp only [S_cnt, g, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, Finset.card_filter,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hS_eq]; exact hg_meas measurableSet_Ici
    have hpre_cnt : A_cnt = (fun ω (k : Fin n) ↦ X k.1 ω) ⁻¹' S_cnt := by
      ext ω
      simp only [A_cnt, S_cnt, Set.mem_ofPred_eq, Set.mem_preimage]
      have heq : (@Finset.filter _ (fun j ↦ X j ω ∈ Metric.ball ((r : ℂ) * X 0 ω) r_tilde)
            (Classical.decPred _) (Finset.Ico 1 n)).card =
          ((Finset.Ico 1 n).filter (fun j ↦
            (if hj : j < n then X j ω else 0) ∈
              Metric.ball ((r : ℂ) * X 0 ω) r_tilde)).card := by
        congr 1
        refine Finset.filter_congr fun j hj ↦ ?_
        have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
        simp [hj_lt]
      rw [heq]
    rw [hpre_cnt]
    exact ((aemeasurable_pi_iff.mpr fun k : Fin n ↦ hX_aem k.1).nullMeasurableSet_preimage
      hS_cnt_meas).compl
  have hAcnt_c_le : P.real A_cntᶜ ≤ C₂ / t := by
    have hge := hcard_ge hind hident hmap n hnN₂
    have hcompl : P.real A_cnt = 1 - P.real A_cntᶜ := by
      have hsum := congrArg ENNReal.toReal
        (show P A_cnt + P A_cntᶜ = 1 by
          rw [measure_add_measure_compl₀ (by simpa [compl_compl] using hAcnt_c_meas.compl),
            measure_univ])
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at hsum
      rw [Measure.real, Measure.real]; linarith
    have hge' : 1 - C₂ / t ≤ P.real A_cnt := by
      simpa only [A_cnt, t, r, r_tilde] using hge
    linarith
  have hAball_sub : A_ball ⊆ E 0 ∪ A_cntᶜ ∪ A_sphᶜ := fun ω hω ↦ by
    by_cases h1 : ω ∈ A_cnt
    · by_cases h2 : ω ∈ A_sph
      · exact Or.inl (Or.inl (hsub_E0 ⟨⟨hω, h1⟩, h2⟩))
      · exact Or.inr h2
    · exact Or.inl (Or.inr h1)
  have hE0_ge : P.real A_ball - P.real A_cntᶜ - P.real A_sphᶜ ≤ P.real (E 0) := by
    have hm := measureReal_mono (μ := P) hAball_sub
    have hu := hm.trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
    linarith
  have hball_lb : 1 / 2 - C₁ / (n : ℝ) ^ ε ≤ P.real A_ball := hball_ge hind hident hmap n hn1
  have hC₁_eps : C₁ / (n : ℝ) ^ ε ≤ C₁ / t := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact div_le_div_of_nonneg_left hC₁_pos.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith [hε.1]))
  have hE0_final : 1 / 2 - (C₁ + C₂) / t ≤ P.real (E 0) := by
    rw [show (C₁ + C₂) / t = C₁ / t + C₂ / t by exact add_div _ _ _]
    linarith
  have hmain_num :
      ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
        (n : ℝ) * (1 / 2 + C / t) := by
    calc ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P
        ≤ (n : ℝ) * (1 - P.real (E 0)) + ∫ ω, R ω ∂P := hexp_le
      _ ≤ (n : ℝ) * (1 / 2 + (C₁ + C₂) / t) + (n : ℝ) / t := by
          gcongr; linarith
      _ ≤ (n : ℝ) * (1 / 2 + C / t) := by
          have h1 : (n : ℝ) * (1 / 2 + (C₁ + C₂) / t) + (n : ℝ) / t =
              (n : ℝ) * (1 / 2 + (C₁ + C₂ + 1) / t) := by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hn_pos.le
          exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) ht_pos.le
  exact (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm (n : ℝ)] using hmain_num)

/-- Upper limit in Theorem 1.2:
`limsup (𝔼[C(Λ_n)] / n) ≤ 1 / 2` for i.i.d. uniform roots on `S^1`. -/
theorem circle_expectation_limsup_le_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) :
    Filter.limsup (fun n : ℕ ↦
      (∫ ω, (Nat.card (ConnectedComponents
        ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ)) Filter.atTop ≤ 1 / 2 := by
  obtain ⟨C, _, N₀, _, hN₀⟩ :=
    circle_expectation_div_le_half_add hind hident hmap (ε := 1 / 8) (by norm_num)
  let u : ℕ → ℝ := fun n ↦
    (∫ ω, (Nat.card (ConnectedComponents
      ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
    dsimp [u]
    exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 / 2 + C / (n : ℝ) ^ ((1 / 8 : ℝ) / 2))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu_nn
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ 1 / 2 + δ := by
    filter_upwards [htend.eventually (Iio_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 / 2 + δ)),
      Filter.eventually_ge_atTop N₀] with n hn_lt hn_ge
    exact (hN₀ n hn_ge).trans hn_lt.le
  exact Filter.limsup_le_of_le hcob hev

/-- Theorem 1.2 (`\label{uniform on circle}`, `main.tex` lines 254–259): for i.i.d. random
variables `X` distributed according to `uniformCircleMeasure 1`,
`𝔼[C((randomRootPoly X n).lemniscate 1)] / n → 1 / 2` as `n → ∞`. -/
theorem tendsto_circle_expected_components_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℂ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = uniformCircleMeasure 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∫ ω, (Nat.card (ConnectedComponents
          ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  let u : ℕ → ℝ := fun n ↦
    (∫ ω, (Nat.card (ConnectedComponents
      ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu_le : ∀ n : ℕ, u n ≤ 1 := fun n ↦ by
    dsimp [u]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hX : ∀ j < n, AEMeasurable (X j) P := fun j _ ↦ (hident j).aemeasurable_fst
    have hint_le : ∫ ω, (Nat.card (ConnectedComponents
        ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤ (n : ℝ) := by
      refine (integral_mono (integrable_natCard_connectedComponents_randomRootPoly hX)
        (integrable_const (n : ℝ)) fun ω ↦ ?_).trans_eq (by simp)
      rw [randomRootPoly_def]
      exact_mod_cast natCard_connectedComponents_lemniscate_one_monicFromRoots_le n (fun i ↦ X i ω)
    exact (div_le_one (by positivity)).mpr hint_le
  exact tendsto_of_le_liminf_of_limsup_le
    (circle_expectation_liminf_ge_half hind hident hmap)
    (circle_expectation_limsup_le_half hind hident hmap)
    (Filter.isBoundedUnder_of ⟨1, hu_le⟩)
    (Filter.isBoundedUnder_of ⟨0, hu_nn⟩)

/-- Active `[Nontrivial]` non-vacuity witness on the canonical infinite-product
`uniformCircleMeasure 1` probability space
`(ℕ → ℂ, Measure.infinitePi (fun _ : ℕ ↦ uniformCircleMeasure 1))`,
jointly instantiating all i.i.d. hypotheses and `Tendsto` to `1 / 2` in Theorem 1.2. -/
theorem exists_circle_expected_components_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        P.map (X 0) = uniformCircleMeasure 1 ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P) / (n : ℝ))
          Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ uniformCircleMeasure 1)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℂ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ j : ℕ, P.map (X j) = uniformCircleMeasure 1 :=
    Measure.infinitePi_map_eval _
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hmap j, hmap 0]⟩
  exact ⟨inferInstance, P, X, hprob, hind, hident, hmap 0,
    tendsto_circle_expected_components_div hind hident (hmap 0)⟩

end

end Papers.arxiv_2306_10795

