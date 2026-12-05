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

public import Papers.arxiv_2306_10795.Potentials

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Distributions.Beta.Quantile

/-!
# Layer-Cake Logarithmic and Inverse-Distance Moment Bounds

Formalizes the layer-cake logarithmic moment bounds (Lemma 2.3), inverse-distance moment bounds
(Lemma 2.4), variance lower bounds, and errata counterexamples for `TauCeti.Probability.circularLaw`
and `Papers.arxiv_2306_10795.uniformCircleMeasure`.

## Main declarations

* Layer-cake logarithmic bounds:
  `Papers.arxiv_2306_10795.integrable_and_integral_abs_log_norm_sub_rpow_le_of_smallBall`,
  `Papers.arxiv_2306_10795.exists_le_integral_abs_log_norm_sub_rpow_of_smallBall`,
  `Papers.arxiv_2306_10795.exists_bounds_integral_abs_log_norm_sub_rpow_circularLaw`,
  `Papers.arxiv_2306_10795.circularLaw_variance_log_lower_bound`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_one_variance_log_lower_bound`,
  `Papers.arxiv_2306_10795.lintegral_abs_log_norm_sub_neg_one_circularLaw`,
  `Papers.arxiv_2306_10795.not_integrable_abs_log_norm_sub_neg_one_circularLaw`.
* Inverse-distance moments & witnesses:
  `Papers.arxiv_2306_10795.integrable_norm_sub_neg_rpow_circularLaw`,
  `Papers.arxiv_2306_10795.integral_norm_sub_neg_rpow_circularLaw_le`,
  `Papers.arxiv_2306_10795.unbounded_integral_norm_sub_neg_neg_two_circularLaw`,
  `Papers.arxiv_2306_10795.formula_at_neg_two_lt_integral_zero`,
  `Papers.arxiv_2306_10795.uniformCircleMeasure_nontrivial_witness`,
  `Papers.arxiv_2306_10795.smallBall_moment_hypotheses_witness`.

## Source correspondence

* Lemma 2.3 (`main.tex:328-351`), Lemma 2.4 (`main.tex:352-367`).

## Formalization Notes

* Lemma 2.3 (`main.tex:333`) omits `p > 0`: for `p = -1`, `|log ‖0 - x‖| ^ (-1)` has infinite
  Lebesgue integral (`⊤`).
* Lemma 2.4 (`main.tex:353`) omits `0 ≤ p`: for `p = -2 < 2`, `∫ ‖z - x‖ ^ 2 ∂circularLaw` is
  unbounded and equals `1 / 2` at `z = 0`, exceeding the formula's value `0`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2306_10795

open TauCeti.Probability

/-! ### Section 6: Layer-Cake Logarithmic Moment Bounds and the `p = -1` Counterexample -/

private lemma setLIntegral_exp_neg_mul_rpow {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-ε * t)) * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (ε ^ (-p) * Real.Gamma p) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-t))
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hε measurableSet_Ioi
    (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ)) (fun s ↦ by simp [hε]) (fun _ ht ↦ ht.le) (p - 1)
  have hfun : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-ε * t)) * ENNReal.ofReal (t ^ (p - 1))) =
      fun s ↦ g (ε * s) * ENNReal.ofReal (s ^ (p - 1)) := by ext t; simp [g, neg_mul]
  rw [hfun, hsub, sub_add_cancel]
  have hgam : ∫⁻ t in Ioi (0 : ℝ), g t * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (Real.Gamma p) := by
    have hgam' : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * t ^ (p - 1)) =
        ENNReal.ofReal (Real.Gamma p) := by
      rw [Real.Gamma_eq_integral hp]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ Real.exp (-t) * t ^ (p - 1) :=
        ae_restrict_mem measurableSet_Ioi |>.mono fun _ ht ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
      exact (ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hp) hnn).symm
    rw [← hgam']; exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [g]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hgam, ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]

private lemma integrable_and_integral_abs_log_norm_sub_rpow_le_radius
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) 1)
    {S : Set ℂ} {R p ε M₂ : ℝ} (hS : S ⊆ closedBall (0 : ℂ) R)
    (hp : 0 < p) (hε : 0 < ε) (hM₂ : 0 ≤ M₂)
    (hupper : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) 2, μ.real (ball z r) ≤ M₂ * r ^ ε) {z : ℂ} (hz : z ∈ S) :
    Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p) μ ∧
      ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂μ ≤
        (max 1 (Real.log (R + 1))) ^ p + p * M₂ * ε ^ (-p) * Real.Gamma p := by
  let t₀ : ℝ := max 1 (Real.log (R + 1))
  have ht₀_ge : 1 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge
  let f : ℂ → ℝ := fun x ↦ |Real.log ‖z - x‖|
  have hf_nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  have hf_meas : Measurable f := continuous_abs.measurable.comp (Real.measurable_log.comp
    (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)
  have hzR : ‖z‖ ≤ R := by simpa using hS hz
  have hmeas_int_le : ∀ t ∈ Ioi t₀,
      μ {x : ℂ | t < f x} ≤ ENNReal.ofReal M₂ * ENNReal.ofReal (Real.exp (-ε * t)) := by
    intro t ht
    have ht1 : 1 < t := lt_of_le_of_lt ht₀_ge ht
    have hsub_ae : ∀ᵐ x ∂μ, x ∈ {x : ℂ | t < f x} → x ∈ ball z (Real.exp (-t)) := by
      filter_upwards [hsupp] with x hx hfx
      rw [mem_ball, dist_comm, dist_eq_norm]
      have hx1 : ‖x‖ ≤ 1 := by simpa using hx
      have hzx0 : z - x ≠ 0 := fun h0 ↦ by simp [f, h0] at hfx; linarith
      have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr hzx0
      have hlog_le : Real.log ‖z - x‖ ≤ t₀ :=
        (Real.log_le_log hzx_pos ((norm_sub_le z x).trans (add_le_add hzR hx1))).trans
          (le_max_right _ _)
      have hlog_neg : Real.log ‖z - x‖ < 0 := by_contra fun hnn ↦ by
        push Not at hnn
        have hpos_log : t < Real.log ‖z - x‖ := by simpa [f, abs_of_nonneg hnn] using hfx
        linarith [show t₀ < t from ht]
      have hneg_log : t < -Real.log ‖z - x‖ := by simpa [f, abs_of_neg hlog_neg] using hfx
      rw [← Real.exp_log hzx_pos]; exact Real.exp_lt_exp.mpr (by linarith)
    calc μ {x : ℂ | t < f x} ≤ μ (ball z (Real.exp (-t))) := measure_mono_ae hsub_ae
      _ = ENNReal.ofReal (μ.real (ball z (Real.exp (-t)))) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ENNReal.ofReal (M₂ * (Real.exp (-t)) ^ ε) := ENNReal.ofReal_le_ofReal <|
          hupper z hz _ ⟨Real.exp_pos _, (Real.exp_lt_one_iff.mpr (by linarith)).le.trans
            (by norm_num)⟩
      _ = ENNReal.ofReal M₂ * ENNReal.ofReal (Real.exp (-ε * t)) := by
          rw [← Real.exp_mul, show (-t) * ε = -ε * t by ring, ENNReal.ofReal_mul hM₂]
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (t₀ ^ p / p) := by
    calc ∫⁻ t in Ioc (0 : ℝ) t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Ioc (0 : ℝ) t₀, 1 * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact (measure_mono (subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal (t₀ ^ p / p) := by
          simp_rw [one_mul]; rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm,
            TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) ht₀_pos.le, sub_add_cancel]
  have hpart2 : ∫⁻ t in Ioi t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (M₂ * (ε ^ (-p) * Real.Gamma p)) := by
    calc ∫⁻ t in Ioi t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Ioi t₀, ENNReal.ofReal M₂ *
            (ENNReal.ofReal (Real.exp (-ε * t)) * ENNReal.ofReal (t ^ (p - 1))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [← mul_assoc]; gcongr; exact hmeas_int_le t ht
      _ ≤ ENNReal.ofReal M₂ * ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-ε * t)) * ENNReal.ofReal (t ^ (p - 1)) := by
          rw [lintegral_const_mul _ (by fun_prop)]
          exact mul_le_mul' le_rfl (lintegral_mono_set (Ioi_subset_Ioi ht₀_pos.le))
      _ = ENNReal.ofReal (M₂ * (ε ^ (-p) * Real.Gamma p)) := by
          rw [setLIntegral_exp_neg_mul_rpow hp hε, ← ENNReal.ofReal_mul hM₂]
  have hgam_nn : 0 ≤ Real.Gamma p := (Real.Gamma_pos_of_pos hp).le
  have htotal : ∫⁻ x : ℂ, ENNReal.ofReal (f x ^ p) ∂μ ≤
      ENNReal.ofReal (t₀ ^ p + p * M₂ * ε ^ (-p) * Real.Gamma p) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf_nn hf_meas.aemeasurable hp,
      (Ioc_union_Ioi_eq_Ioi ht₀_pos.le).symm,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    calc ENNReal.ofReal p *
          ((∫⁻ t in Ioc (0 : ℝ) t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1))) +
            ∫⁻ t in Ioi t₀, μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ENNReal.ofReal p *
            (ENNReal.ofReal (t₀ ^ p / p) + ENNReal.ofReal (M₂ * (ε ^ (-p) * Real.Gamma p))) := by
          gcongr
      _ = ENNReal.ofReal (t₀ ^ p + p * M₂ * ε ^ (-p) * Real.Gamma p) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hp.le]
          congr 1; field_simp [hp.ne']
  have hint : Integrable (fun x : ℂ ↦ f x ^ p) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf_meas.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).1
      (htotal.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact htotal

/-- **Layer-cake logarithmic moment upper bound** on `closedBall 0 1`:
for any probability measure `μ` almost everywhere supported on `closedBall 0 1` satisfying
`μ.real (ball z r) ≤ M₂ * r ^ ε` for `z ∈ S ⊆ closedBall 0 1` and `r ∈ (0, 2]`, and for any
`p > 0`, `|Real.log ‖z - x‖| ^ p` is `μ`-integrable with uniform upper bound
`1 + p * M₂ * ε ^ (-p) * Real.Gamma p` on `S`. -/
theorem integrable_and_integral_abs_log_norm_sub_rpow_le_of_smallBall
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) 1)
    {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) 1) {p ε M₂ : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hM₂ : 0 < M₂) (hupper : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) 2, μ.real (ball z r) ≤ M₂ * r ^ ε) :
    ∀ z ∈ S, Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p) μ ∧
      ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂μ ≤ 1 + p * M₂ * ε ^ (-p) * Real.Gamma p := by
  intro z hz; have hlog2 : Real.log (1 + 1 : ℝ) ≤ 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (Real.add_one_lt_exp one_ne_zero) |>.le
  simpa [max_eq_left hlog2, Real.one_rpow] using
    integrable_and_integral_abs_log_norm_sub_rpow_le_radius hsupp hS hp hε hM₂.le hupper hz

/-- Existential form of the layer-cake logarithmic moment upper bound on `S ⊆ closedBall 0 1`. -/
theorem exists_integral_abs_log_norm_sub_rpow_le_of_smallBall
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) 1)
    {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) 1) {p ε M₂ : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hM₂ : 0 < M₂) (hupper : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) 2, μ.real (ball z r) ≤ M₂ * r ^ ε) :
    ∃ C₂ > 0, ∀ z ∈ S, Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p) μ ∧
      ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂μ ≤ C₂ :=
  ⟨1 + p * M₂ * ε ^ (-p) * Real.Gamma p,
    by have := Real.Gamma_pos_of_pos hp; positivity,
    integrable_and_integral_abs_log_norm_sub_rpow_le_of_smallBall hsupp hS hp hε hM₂ hupper⟩

/-- **Layer-cake logarithmic moment lower bound**:
adding a lower small-ball condition `M₁ * r ^ ε ≤ μ.real (ball z r)` on `S` yields a positive
uniform lower bound `0 < C₁ ≤ ∫ x, |Real.log ‖z - x‖| ^ p ∂μ` on `S`. -/
theorem exists_le_integral_abs_log_norm_sub_rpow_of_smallBall
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) 1)
    {S : Set ℂ} (hS : S ⊆ closedBall (0 : ℂ) 1) {p ε M₁ M₂ : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hupper : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) 2, μ.real (ball z r) ≤ M₂ * r ^ ε)
    (hlower : ∀ z ∈ S, ∀ r ∈ Ioc (0 : ℝ) 2, M₁ * r ^ ε ≤ μ.real (ball z r)) :
    ∃ C₁ > 0, ∀ z ∈ S, C₁ ≤ ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂μ := by
  have hgam : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  refine ⟨p * M₁ * ε ^ (-p) * Real.Gamma p, by positivity, fun z hz ↦ ?_⟩
  have hsing : μ {z} = 0 := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    have htend : Filter.Tendsto (fun n : ℕ ↦ M₂ * ((n : ℝ) + 1)⁻¹ ^ ε) Filter.atTop (𝓝 0) := by
      simpa [Real.zero_rpow hε.ne'] using tendsto_const_nhds.mul (h0.rpow_const (Or.inr hε.le))
    have hle0 : μ.real {z} ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend <|
      Filter.Eventually.of_forall fun n : ℕ ↦
        (measureReal_mono (singleton_subset_iff.2 (mem_ball_self (by positivity)))).trans <|
          hupper z hz _ ⟨by positivity, (inv_le_one_of_one_le₀ (by linarith)).trans (by norm_num)⟩
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hle0 measureReal_nonneg)
  let f : ℂ → ℝ := fun x ↦ |Real.log ‖z - x‖|
  have hf_nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  have hf_meas : Measurable f := continuous_abs.measurable.comp (Real.measurable_log.comp
    (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)
  have hint := (integrable_and_integral_abs_log_norm_sub_rpow_le_of_smallBall
    hsupp hS hp hε hM₂ hupper z hz).1
  have htail : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal M₁ * ENNReal.ofReal (Real.exp (-ε * t)) ≤ μ {x : ℂ | t < f x} := by
    intro t ht
    have hsub : ball z (Real.exp (-t)) \ {z} ⊆ {x : ℂ | t < f x} := by
      intro x ⟨hx, hxz⟩
      have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxz))
      have hlog_lt : Real.log ‖z - x‖ < -t :=
        (Real.log_lt_iff_lt_exp hzx_pos).2 (by simpa [mem_ball, dist_comm, dist_eq_norm] using hx)
      rw [mem_ofPred_eq, show f x = -Real.log ‖z - x‖ from
        abs_of_neg (hlog_lt.trans (by linarith [show 0 < t from ht]))]; linarith
    calc ENNReal.ofReal M₁ * ENNReal.ofReal (Real.exp (-ε * t))
        = ENNReal.ofReal (M₁ * (Real.exp (-t)) ^ ε) := by
          rw [← Real.exp_mul, show (-t) * ε = -ε * t by ring, ENNReal.ofReal_mul hM₁.le]
      _ ≤ ENNReal.ofReal (μ.real (ball z (Real.exp (-t)))) := ENNReal.ofReal_le_ofReal <|
          hlower z hz _ ⟨Real.exp_pos _,
            (Real.exp_lt_one_iff.2 (by linarith [show 0 < t from ht])).le.trans (by norm_num)⟩
      _ = μ (ball z (Real.exp (-t)) \ {z}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _), measure_sdiff_null hsing]
      _ ≤ μ {x : ℂ | t < f x} := measure_mono hsub
  have hlint_ge : ENNReal.ofReal (p * M₁ * ε ^ (-p) * Real.Gamma p) ≤
      ∫⁻ x : ℂ, ENNReal.ofReal (f x ^ p) ∂μ := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf_nn hf_meas.aemeasurable hp]
    calc ENNReal.ofReal (p * M₁ * ε ^ (-p) * Real.Gamma p)
        = ENNReal.ofReal p * (ENNReal.ofReal M₁ * ENNReal.ofReal (ε ^ (-p) * Real.Gamma p)) := by
          rw [← ENNReal.ofReal_mul hM₁.le, ← ENNReal.ofReal_mul hp.le]; congr 1; ring
      _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal M₁ * ENNReal.ofReal (Real.exp (-ε * t))) *
              ENNReal.ofReal (t ^ (p - 1)) := by
          rw [← setLIntegral_exp_neg_mul_rpow hp hε, ← lintegral_const_mul _ (by fun_prop)]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
      _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            μ {x : ℂ | t < f x} * ENNReal.ofReal (t ^ (p - 1)) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht ↦
            mul_le_mul' (htail t ht) le_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hlint_ge
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _)).1 hlint_ge

private lemma integrable_sq_log_norm_sub_const {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (z : ℂ) (m : ℝ) (h2 : Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ (2 : ℝ)) μ) :
    Integrable (fun x : ℂ ↦ (Real.log ‖z - x‖ - m) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun x : ℂ ↦ (Real.log ‖z - x‖ - m) ^ 2) μ :=
    (((Real.measurable_log.comp (continuous_norm.comp
      (continuous_const.sub continuous_id)).measurable).sub_const m).pow_const
        2).aestronglyMeasurable
  refine ((h2.const_mul 2).add (integrable_const (2 * m ^ 2))).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_two, sq_abs]
  nlinarith [sq_nonneg (Real.log ‖z - x‖ + m), sq_abs (Real.log ‖z - x‖)]

/-- For every `p > 0` and every `z : ℂ`, `|Real.log ‖z - x‖| ^ p` is integrable against
`circularLaw`. -/
theorem integrable_abs_log_norm_sub_rpow_circularLaw {p : ℝ} (hp : 0 < p) (z : ℂ) :
    Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p) circularLaw :=
  (integrable_and_integral_abs_log_norm_sub_rpow_le_radius
    (ae_mem_ball_circularLaw.mono fun _ hx ↦ ball_subset_closedBall hx)
    (R := ‖z‖) (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 le_rfl))
    hp two_pos zero_le_one
    (fun w _ r hr ↦ by simpa [Real.rpow_two] using circularLaw_real_ball_le w hr.1.le)
    (mem_singleton z)).1

/-- Uniform positive upper and lower `L^p` logarithmic moment bounds for `circularLaw` on
`closedBall 0 1`, for every `p > 0`. -/
theorem exists_bounds_integral_abs_log_norm_sub_rpow_circularLaw {p : ℝ} (hp : 0 < p) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ z ∈ closedBall (0 : ℂ) 1,
      C₁ ≤ ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂circularLaw ∧
        ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂circularLaw ≤ C₂ := by
  have hsupp : ∀ᵐ x ∂circularLaw, x ∈ closedBall (0 : ℂ) 1 :=
    ae_mem_ball_circularLaw.mono fun _ hx ↦ ball_subset_closedBall hx
  obtain ⟨C₁, hC₁, hlow⟩ := exists_le_integral_abs_log_norm_sub_rpow_of_smallBall
    hsupp Subset.rfl hp two_pos (by norm_num : (0 : ℝ) < 1 / 4) one_pos
    (fun z _ r hr ↦ by simpa [Real.rpow_two] using circularLaw_real_ball_le z hr.1.le)
    (fun z hz r hr ↦ by simpa [Real.rpow_two] using le_circularLaw_real_ball hz hr.1.le hr.2)
  obtain ⟨C₂, hC₂, hupp⟩ := exists_integral_abs_log_norm_sub_rpow_le_of_smallBall
    hsupp Subset.rfl hp two_pos one_pos
    (fun z _ r hr ↦ by simpa [Real.rpow_two] using circularLaw_real_ball_le z hr.1.le)
  exact ⟨C₁, hC₁, C₂, hC₂, fun z hz ↦ ⟨hlow z hz, (hupp z hz).2⟩⟩

/-- For every `z : ℂ`, the centered squared logarithm
`(Real.log ‖z - x‖ - ∫ y, Real.log ‖z - y‖ ∂circularLaw) ^ 2` is integrable against
`circularLaw`. -/
theorem integrable_sq_log_norm_sub_mean_circularLaw (z : ℂ) :
    Integrable (fun x : ℂ ↦
      (Real.log ‖z - x‖ - ∫ y : ℂ, Real.log ‖z - y‖ ∂circularLaw) ^ 2) circularLaw :=
  integrable_sq_log_norm_sub_const z _ (integrable_abs_log_norm_sub_rpow_circularLaw two_pos z)

/-- Uniform positive variance lower bound for `Real.log ‖z - ·‖` under `circularLaw` on
`closedBall 0 1`, with explicit positive constant `(1 / 16 : ℝ) * Real.exp (-2)`. -/
theorem circularLaw_variance_log_lower_bound {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (1 / 16 : ℝ) * Real.exp (-2) ≤
      ∫ x : ℂ, (Real.log ‖z - x‖ - ∫ y : ℂ, Real.log ‖z - y‖ ∂circularLaw) ^ 2 ∂circularLaw := by
  let m : ℝ := ∫ y : ℂ, Real.log ‖z - y‖ ∂circularLaw
  have hm_ge : -1 / 2 ≤ m := by
    rw [show m = -(1 - ‖z‖ ^ 2) / 2 from integral_log_norm_sub_circularLaw_of_mem_closedBall hz]
    nlinarith [sq_nonneg ‖z‖]
  let r : ℝ := Real.exp (-1)
  have hsing : circularLaw {z} = 0 := by
    rw [circularLaw_def]
    exact uniformBallMeasure_absolutelyContinuous (E := ℂ) (c := 0) (r := 1) one_ne_zero
      (measure_singleton z)
  have hpt : ∀ᵐ x ∂(circularLaw.restrict (ball z r)),
      (1 / 4 : ℝ) ≤ (Real.log ‖z - x‖ - m) ^ 2 := by
    have hne : ∀ᵐ x ∂(circularLaw.restrict (ball z r)), x ≠ z := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_ball]
      have hsing' : circularLaw {a | ¬a ≠ z} = 0 := by simpa using hsing
      exact measure_mono_null (fun x hx ↦ hx.1) hsing'
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with x hx hxz
    have hlog := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxz)))).2
      (by simpa [mem_ball, dist_comm, dist_eq_norm] using hx)
    nlinarith
  have hint := integrable_sq_log_norm_sub_mean_circularLaw z
  have hset_le : (1 / 4 : ℝ) * circularLaw.real (ball z r) ≤
      ∫ x in ball z r, (Real.log ‖z - x‖ - m) ^ 2 ∂circularLaw := by
    rw [← show ∫ _ in ball z r, (1 / 4 : ℝ) ∂circularLaw = (1 / 4 : ℝ) * circularLaw.real (ball z r)
      by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact integral_mono_ae (integrableOn_const (C := 1 / 4) (hs := measure_ne_top _ _))
      hint.integrableOn hpt
  have hball_lb : (1 / 4 : ℝ) * r ^ 2 ≤ circularLaw.real (ball z r) :=
    le_circularLaw_real_ball hz (Real.exp_pos _).le
      ((Real.exp_lt_one_iff.2 (by norm_num)).le.trans (by norm_num))
  have hexp_sq : r ^ 2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
  calc (1 / 16 : ℝ) * Real.exp (-2) = (1 / 4 : ℝ) * ((1 / 4 : ℝ) * r ^ 2) := by rw [hexp_sq]; ring
    _ ≤ (1 / 4 : ℝ) * circularLaw.real (ball z r) := by gcongr
    _ ≤ ∫ x in ball z r, (Real.log ‖z - x‖ - m) ^ 2 ∂circularLaw := hset_le
    _ ≤ ∫ x : ℂ, (Real.log ‖z - x‖ - m) ^ 2 ∂circularLaw :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- For every `p > 0` and every `z : ℂ`, `|Real.log ‖z - x‖| ^ p` is integrable against
`uniformCircleMeasure 1`. -/
theorem integrable_abs_log_norm_sub_rpow_uniformCircleMeasure {p : ℝ} (hp : 0 < p) (z : ℂ) :
    Integrable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p) (uniformCircleMeasure 1) :=
  (integrable_and_integral_abs_log_norm_sub_rpow_le_radius
    (ae_mem_closedBall_uniformCircleMeasure (by simp))
    (R := ‖z‖) (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 le_rfl))
    hp one_pos zero_le_one
    (fun w _ r hr ↦ by simpa using uniformCircleMeasure_one_real_ball_le w hr.1.le)
    (mem_singleton z)).1

/-- Uniform `L^p` logarithmic moment upper bound for `uniformCircleMeasure 1` on
`closedBall 0 R` for any `R : ℝ` and `p > 0`. -/
theorem exists_integral_abs_log_norm_sub_rpow_le_radius_uniformCircleMeasure
    {R p : ℝ} (hp : 0 < p) :
    ∃ C₂ > 0, ∀ z ∈ closedBall (0 : ℂ) R,
      ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂uniformCircleMeasure 1 ≤ C₂ := by
  have hgam := Real.Gamma_pos_of_pos hp
  have ht0 : 0 < max 1 (Real.log (R + 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨(max 1 (Real.log (R + 1))) ^ p + p * 1 * (1 : ℝ) ^ (-p) * Real.Gamma p,
    by positivity, fun z hz ↦ (integrable_and_integral_abs_log_norm_sub_rpow_le_radius
      (ae_mem_closedBall_uniformCircleMeasure (by simp)) Subset.rfl hp one_pos zero_le_one
      (fun w _ r hr ↦ by simpa using uniformCircleMeasure_one_real_ball_le w hr.1.le) hz).2⟩

/-- Uniform `L^p` logarithmic moment upper bound for `uniformCircleMeasure 1` on
`closedBall 0 1`, for every `p > 0`. -/
theorem exists_integral_abs_log_norm_sub_rpow_le_uniformCircleMeasure {p : ℝ} (hp : 0 < p) :
    ∃ C₂ > 0, ∀ z ∈ closedBall (0 : ℂ) 1,
      ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂uniformCircleMeasure 1 ≤ C₂ := by
  have hgam := Real.Gamma_pos_of_pos hp
  exact ⟨1 + p * 1 * (1 : ℝ) ^ (-p) * Real.Gamma p, by positivity, fun z hz ↦
    (integrable_and_integral_abs_log_norm_sub_rpow_le_of_smallBall
      (ae_mem_closedBall_uniformCircleMeasure (by simp)) Subset.rfl hp one_pos one_pos
      (fun w _ r hr ↦ by simpa using uniformCircleMeasure_one_real_ball_le w hr.1.le) z hz).2⟩

/-- For every `z : ℂ`, the centered squared logarithm
`(Real.log ‖z - x‖ - ∫ y, Real.log ‖z - y‖ ∂uniformCircleMeasure 1) ^ 2` is integrable against
`uniformCircleMeasure 1`. -/
theorem integrable_sq_log_norm_sub_mean_uniformCircleMeasure (z : ℂ) :
    Integrable (fun x : ℂ ↦
      (Real.log ‖z - x‖ - ∫ y : ℂ, Real.log ‖z - y‖ ∂uniformCircleMeasure 1) ^ 2)
      (uniformCircleMeasure 1) :=
  integrable_sq_log_norm_sub_const z _
    (integrable_abs_log_norm_sub_rpow_uniformCircleMeasure two_pos z)

private lemma uniformCircleMeasure_one_real_re_nonpos_ge_half :
    (1 / 2 : ℝ) ≤ (uniformCircleMeasure 1).real {x : ℂ | x.re ≤ 0} := by
  have hS_meas : MeasurableSet {x : ℂ | x.re ≤ 0} :=
    measurableSet_le Complex.continuous_re.measurable measurable_const
  rw [measureReal_def, uniformCircleMeasure_one_apply 0 hS_meas, zero_add]
  have hsub : Ioc (Real.pi / 2) (3 * Real.pi / 2) ⊆
      {θ ∈ Ioc 0 (2 * Real.pi) | (Circle.exp θ : ℂ) ∈ {x : ℂ | x.re ≤ 0}} := by
    intro θ hθ
    refine ⟨⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩, ?_⟩
    change ((Circle.exp θ : ℂ)).re ≤ 0; rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  have hmul_le : ENNReal.ofReal (1 / 2 : ℝ) ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      volume {θ ∈ Ioc 0 (2 * Real.pi) | (Circle.exp θ : ℂ) ∈ {x : ℂ | x.re ≤ 0}} := by
    calc ENNReal.ofReal (1 / 2 : ℝ)
        = (ENNReal.ofReal (2 * Real.pi))⁻¹ * volume (Ioc (Real.pi / 2) (3 * Real.pi / 2)) := by
          rw [Real.volume_Ioc, show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring,
            ← ENNReal.ofReal_inv_of_pos two_pi_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne']
      _ ≤ _ := by gcongr
  have hfin : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      volume {θ ∈ Ioc 0 (2 * Real.pi) | (Circle.exp θ : ℂ) ∈ {x : ℂ | x.re ≤ 0}} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 two_pi_pos).ne')
      ((measure_mono (Set.sep_subset _ _)).trans_lt measure_Ioc_lt_top).ne
  exact (ENNReal.toReal_ofReal (by norm_num)).symm.trans_le (ENNReal.toReal_mono hfin hmul_le)

private lemma semicircle_lower_bound_norm_sub {r : ℝ} (hr0 : 1 / 2 ≤ r) {x : ℂ}
    (hx_sphere : x ∈ sphere (0 : ℂ) 1) (hx_re : x.re ≤ 0) :
    (1 / 2 : ℝ) * Real.log (5 / 4) ≤ Real.log ‖(r : ℂ) - x‖ := by
  have hx_sq : x.re ^ 2 + x.im ^ 2 = 1 := by
    have hns : Complex.normSq x = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx_sphere, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have hnorm_sq : (5 / 4 : ℝ) ≤ ‖(r : ℂ) - x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : ((r : ℂ) - x).re = r - x.re := by simp
    have him : ((r : ℂ) - x).im = -x.im := by simp
    rw [hre, him, ← sq, ← sq]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im, show (0 : ℝ) < r from by linarith]
  calc (1 / 2 : ℝ) * Real.log (5 / 4) ≤ (1 / 2 : ℝ) * Real.log (‖(r : ℂ) - x‖ ^ 2) := by gcongr
    _ = Real.log ‖(r : ℂ) - x‖ := by rw [Real.log_pow]; ring

private lemma setIntegral_re_nonpos_uniformCircleMeasure_one_ge {f : ℂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hint : Integrable f (uniformCircleMeasure 1)) (hnn : ∀ x, 0 ≤ f x)
    (hpt : ∀ᵐ x ∂((uniformCircleMeasure 1).restrict {x : ℂ | x.re ≤ 0}), c ≤ f x) :
    (1 / 2 : ℝ) * c ≤ ∫ x : ℂ, f x ∂uniformCircleMeasure 1 := by
  have hset_le : c * (uniformCircleMeasure 1).real {x : ℂ | x.re ≤ 0} ≤
      ∫ x in {x : ℂ | x.re ≤ 0}, f x ∂uniformCircleMeasure 1 := by
    rw [← show ∫ _ in {x : ℂ | x.re ≤ 0}, c ∂uniformCircleMeasure 1 =
        c * (uniformCircleMeasure 1).real {x : ℂ | x.re ≤ 0}
      by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact integral_mono_ae (integrableOn_const (hs := measure_ne_top _ _)) hint.integrableOn hpt
  calc (1 / 2 : ℝ) * c = c * (1 / 2 : ℝ) := by ring
    _ ≤ c * (uniformCircleMeasure 1).real {x : ℂ | x.re ≤ 0} :=
        mul_le_mul_of_nonneg_left uniformCircleMeasure_one_real_re_nonpos_ge_half hc
    _ ≤ ∫ x in {x : ℂ | x.re ≤ 0}, f x ∂uniformCircleMeasure 1 := hset_le
    _ ≤ ∫ x : ℂ, f x ∂uniformCircleMeasure 1 :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)

/-- Uniform positive variance lower bound for `Real.log ‖z - ·‖` under `uniformCircleMeasure 1`
on the annulus `1 / 2 ≤ ‖z‖ ≤ 1`, with explicit constant `(1 / 8 : ℝ) * Real.log (5 / 4) ^ 2`. -/
theorem uniformCircleMeasure_one_variance_log_lower_bound {z : ℂ} (hz0 : 1 / 2 ≤ ‖z‖)
    (hz1 : ‖z‖ ≤ 1) :
    (1 / 8 : ℝ) * Real.log (5 / 4) ^ 2 ≤
      ∫ x : ℂ, (Real.log ‖z - x‖ - ∫ y : ℂ, Real.log ‖z - y‖ ∂uniformCircleMeasure 1) ^ 2
        ∂uniformCircleMeasure 1 := by
  have hm0 : ∫ y : ℂ, Real.log ‖z - y‖ ∂uniformCircleMeasure 1 = 0 := by
    rw [integral_log_norm_sub_uniformCircleMeasure_one,
      max_eq_left (Real.log_nonpos (norm_nonneg z) hz1)]
  simp_rw [hm0, sub_zero]
  have haesm : AEStronglyMeasurable (fun x : ℂ ↦ (Real.log ‖z - x‖) ^ 2)
      (uniformCircleMeasure 1) := ((Real.measurable_log.comp (continuous_norm.comp
    (continuous_const.sub continuous_id)).measurable).pow_const 2).aestronglyMeasurable
  rw [integral_radial_sub_uniformCircleMeasure_one (fun t ↦ (Real.log t) ^ 2)
    (norm_ne_zero_iff.1 (by linarith)) haesm]
  have hS_meas : MeasurableSet {x : ℂ | x.re ≤ 0} :=
    measurableSet_le Complex.continuous_re.measurable measurable_const
  have hpt : ∀ᵐ x ∂((uniformCircleMeasure 1).restrict {x : ℂ | x.re ≤ 0}),
      (1 / 4 : ℝ) * Real.log (5 / 4) ^ 2 ≤ (Real.log ‖(‖z‖ : ℂ) - x‖) ^ 2 := by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (ae_mem_sphere_uniformCircleMeasure zero_le_one)] with x hx_re hx_sph
    have hlog_pos : 0 ≤ (1 / 2 : ℝ) * Real.log (5 / 4) := by
      have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num); linarith
    have hsq := pow_le_pow_left₀ hlog_pos (semicircle_lower_bound_norm_sub hz0 hx_sph hx_re) 2
    have h4 : ((1 / 2 : ℝ) * Real.log (5 / 4)) ^ 2 = (1 / 4 : ℝ) * Real.log (5 / 4) ^ 2 := by ring
    linarith
  have hint : Integrable (fun x : ℂ ↦ (Real.log ‖(‖z‖ : ℂ) - x‖) ^ 2) (uniformCircleMeasure 1) := by
    simpa [Real.rpow_two, sq_abs] using
      integrable_abs_log_norm_sub_rpow_uniformCircleMeasure two_pos (‖z‖ : ℂ)
  linarith [setIntegral_re_nonpos_uniformCircleMeasure_one_ge (by positivity) hint
    (fun _ ↦ sq_nonneg _) hpt]

/-- Uniform positive `L^p` logarithmic moment lower bound for `uniformCircleMeasure 1` on
`1 / 2 ≤ ‖z‖ ≤ 1`, for every `p > 0`. -/
theorem exists_integral_abs_log_norm_sub_rpow_ge_uniformCircleMeasure {p : ℝ} (hp : 0 < p) :
    ∃ C₁ > 0, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      C₁ ≤ ∫ x : ℂ, |Real.log ‖z - x‖| ^ p ∂uniformCircleMeasure 1 := by
  have hc_pos : 0 < (1 / 2 : ℝ) * Real.log (5 / 4) := by
    have : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num); linarith
  refine ⟨(1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (5 / 4)) ^ p, by positivity, fun z hz0 _ ↦ ?_⟩
  have haesm : AEStronglyMeasurable (fun x : ℂ ↦ |Real.log ‖z - x‖| ^ p)
      (uniformCircleMeasure 1) :=
    ((continuous_abs.measurable.comp (Real.measurable_log.comp (continuous_norm.comp
      (continuous_const.sub continuous_id)).measurable)).pow_const p).aestronglyMeasurable
  rw [integral_radial_sub_uniformCircleMeasure_one (fun t ↦ |Real.log t| ^ p)
    (norm_ne_zero_iff.1 (by linarith)) haesm]
  have hS_meas : MeasurableSet {x : ℂ | x.re ≤ 0} :=
    measurableSet_le Complex.continuous_re.measurable measurable_const
  have hpt : ∀ᵐ x ∂((uniformCircleMeasure 1).restrict {x : ℂ | x.re ≤ 0}),
      ((1 / 2 : ℝ) * Real.log (5 / 4)) ^ p ≤ |Real.log ‖(‖z‖ : ℂ) - x‖| ^ p := by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (ae_mem_sphere_uniformCircleMeasure zero_le_one)] with x hx_re hx_sph
    exact Real.rpow_le_rpow hc_pos.le
      ((semicircle_lower_bound_norm_sub hz0 hx_sph hx_re).trans (le_abs_self _)) hp.le
  exact setIntegral_re_nonpos_uniformCircleMeasure_one_ge (by positivity)
    (integrable_abs_log_norm_sub_rpow_uniformCircleMeasure hp (‖z‖ : ℂ))
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpt

/-- Two-sided small-ball bounds satisfied by `circularLaw` on `ball 0 1` for all `0 ≤ r ≤ 2`. -/
theorem circularLaw_smallBall_two_bounds :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ {r : ℝ}, 0 ≤ r → r ≤ 2 →
      (1 / 4 : ℝ) * r ^ 2 ≤ circularLaw.real (ball z r) ∧ circularLaw.real (ball z r) ≤ r ^ 2 :=
  fun z hz _ hr0 hr2 ↦
    ⟨le_circularLaw_real_ball (ball_subset_closedBall hz) hr0 hr2, circularLaw_real_ball_le z hr0⟩

/-- **Erratum counterexample for `p = -1`**:
although `circularLaw` satisfies the two-sided small-ball hypothesis on `ball 0 1`, the extended
integral of `|Real.log ‖0 - x‖| ^ (-1 : ℝ)` is `⊤`. -/
theorem lintegral_abs_log_norm_sub_neg_one_circularLaw :
    ∫⁻ x : ℂ, ENNReal.ofReal (|Real.log ‖(0 : ℂ) - x‖| ^ (-1 : ℝ)) ∂circularLaw = ⊤ := by
  have hsq : circularLaw.map (fun x : ℂ ↦ ‖x‖ ^ 2) = betaMeasure 1 1 := by
    have h := map_sq_norm_sub_div_uniformBallMeasure (E := ℂ) 0 zero_lt_one
    rw [← circularLaw_def, Complex.finrank_real_complex] at h; norm_num at h; simpa using h
  have hfun : (fun x : ℂ ↦ ENNReal.ofReal (|Real.log ‖(0 : ℂ) - x‖| ^ (-1 : ℝ))) =
      fun x : ℂ ↦ ENNReal.ofReal (2 * |Real.log (‖x‖ ^ 2)| ^ (-1 : ℝ)) := by
    ext x; simp only [zero_sub, norm_neg, Real.rpow_neg_one, Real.log_pow, Nat.cast_ofNat, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]; congr 1; field_simp
  have hmeas_g : Measurable (fun u : ℝ ↦ ENNReal.ofReal (2 * |Real.log u| ^ (-1 : ℝ))) := by
    fun_prop
  rw [hfun, show ∫⁻ x : ℂ, ENNReal.ofReal (2 * |Real.log (‖x‖ ^ 2)| ^ (-1 : ℝ)) ∂circularLaw =
      ∫⁻ u : ℝ, ENNReal.ofReal (2 * |Real.log u| ^ (-1 : ℝ)) ∂betaMeasure 1 1 by
    rw [← hsq, lintegral_map hmeas_g (by fun_prop)], betaMeasure_eq_withDensity_ofReal 1 1,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas_g]
  have hge_Ioo : ∫⁻ u in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-1 : ℝ)) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (betaPDFReal 1 1 u) *
        ENNReal.ofReal (2 * |Real.log u| ^ (-1 : ℝ)) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_)
      (setLIntegral_le_lintegral _ _)
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    rw [betaPDFReal_one_one_eq_one hu01, ENNReal.ofReal_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog_neg : Real.log u < 0 := Real.log_neg hu01.1 hu.2
    have hle_inv : -Real.log u ≤ 2 * (1 - u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hu01.1); rw [Real.log_inv] at h1
      have h2 : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu01.1.ne']
      have h3 : (1 - u) / u ≤ 2 * (1 - u) := by rw [div_le_iff₀ hu01.1]; nlinarith [hu.1, hu.2]
      linarith
    have hinv_ge := (inv_le_inv₀ (by linarith [hu.2]) (neg_pos.mpr hlog_neg)).2 hle_inv
    rw [Real.rpow_neg_one, Real.rpow_neg_one, abs_of_neg hlog_neg]
    have hne : 1 - u ≠ 0 := by linarith [hu.2]
    calc (1 - u)⁻¹ = 2 * (2 * (1 - u))⁻¹ := by field_simp [hne]
      _ ≤ 2 * (-Real.log u)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
  have hdiv : ∫⁻ u in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-1 : ℝ)) = ⊤ := by
    let e := Homeomorph.subLeft (1 : ℝ)
    have hpre : e ⁻¹' Ioo (1 / 2 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
      ext v; simp only [mem_preimage, mem_Ioo, e, Homeomorph.coe_subLeft, sub_eq_add_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have htrans : (volume.restrict (Ioo (0 : ℝ) (1 / 2))).map (fun v : ℝ ↦ 1 - v) =
        volume.restrict (Ioo (1 / 2 : ℝ) 1) := by
      have hfun_e : (e : ℝ → ℝ) = fun v ↦ 1 - v := rfl
      rw [← hfun_e, ← hpre, ← e.measurableEmbedding.restrict_map, hfun_e,
        (volume.measurePreserving_sub_left 1).map_eq]
    rw [show ∫⁻ u in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-1 : ℝ)) =
        ∫⁻ v in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (v ^ (-1 : ℝ)) by
      rw [← htrans, lintegral_map (by fun_prop) (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by simp]
    by_contra hne
    have hint_on : IntegrableOn (fun v : ℝ ↦ v ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_restrict_mem measurableSet_Ioo |>.mono fun v hv ↦ Real.rpow_nonneg hv.1.le _)).1 hne
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at hint_on; norm_num at hint_on
  exact eq_top_iff.2 (hdiv ▸ hge_Ioo)

/-- **Erratum counterexample for `p = -1`**:
`|Real.log ‖(0 : ℂ) - x‖| ^ (-1 : ℝ)` is not integrable against `circularLaw`. -/
theorem not_integrable_abs_log_norm_sub_neg_one_circularLaw :
    ¬ Integrable (fun x : ℂ ↦ |Real.log ‖(0 : ℂ) - x‖| ^ (-1 : ℝ)) circularLaw := by
  intro hint; have hlt :
      ∫⁻ x : ℂ, ENNReal.ofReal (|Real.log ‖(0 : ℂ) - x‖| ^ (-1 : ℝ)) ∂circularLaw < ⊤ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
      hint.lintegral_lt_top
  rw [lintegral_abs_log_norm_sub_neg_one_circularLaw] at hlt; exact lt_irrefl ⊤ hlt

/-! ### Section 7: Repaired Inverse-Distance Moment Bounds and the `p = -2` Counterexample -/

private lemma lintegral_norm_sub_neg_rpow_circularLaw_le {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (z : ℂ) :
    ∫⁻ x : ℂ, ENNReal.ofReal (‖z - x‖ ^ (-p)) ∂circularLaw ≤
      ENNReal.ofReal (2 + p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p)) := by
  let f : ℂ → ℝ := fun x ↦ ‖z - x‖ ^ (-p)
  have hf_nn : 0 ≤ᵐ[circularLaw] f :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ∫⁻ t in Ioc (0 : ℝ) 2, circularLaw {x : ℂ | t < f x} ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ t in Ioc (0 : ℝ) 2, circularLaw {x : ℂ | t < f x}
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 2, (1 : ℝ≥0∞) := by
          gcongr; exact (measure_mono (subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal 2 := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul]
  have htail : ∀ t ∈ Ioi (2 : ℝ),
      circularLaw {x : ℂ | t < f x} ≤ ENNReal.ofReal (t ^ (-2 / p)) := by
    intro t ht; have ht0 : 0 < t := lt_trans (by norm_num) ht
    have hsub : {x : ℂ | t < f x} ⊆ ball z (t ^ (-1 / p)) := by
      intro x hx
      have hzx0 : z - x ≠ 0 := fun h0 ↦ by simp [f, h0, neg_ne_zero.2 hp.ne'] at hx; linarith
      have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        ((lt_inv_comm₀ ht0 (Real.rpow_pos_of_pos (norm_pos_iff.2 hzx0) p)).1
          (by simpa [f, Real.rpow_neg (norm_nonneg _)] using hx)) (inv_pos.2 hp)
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one,
        Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at hrp
      simpa [mem_ball, dist_comm, dist_eq_norm, neg_div] using hrp
    calc circularLaw {x : ℂ | t < f x} ≤ circularLaw (ball z (t ^ (-1 / p))) := measure_mono hsub
      _ = ENNReal.ofReal (circularLaw.real (ball z (t ^ (-1 / p)))) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((t ^ (-1 / p)) ^ 2) :=
          ENNReal.ofReal_le_ofReal (circularLaw_real_ball_le z (Real.rpow_nonneg ht0.le _))
      _ = ENNReal.ofReal (t ^ (-2 / p)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 2; ring
  have hs_lt : -2 / p < -1 := (div_lt_iff₀ hp).2 (by linarith)
  have h2p_pos : 0 < 2 - p := by linarith
  have h2 : ∫⁻ t in Ioi (2 : ℝ), circularLaw {x : ℂ | t < f x} ≤
      ENNReal.ofReal (p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p)) := by
    calc ∫⁻ t in Ioi (2 : ℝ), circularLaw {x : ℂ | t < f x}
        ≤ ∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (t ^ (-2 / p)) :=
          setLIntegral_mono' measurableSet_Ioi htail
      _ = ENNReal.ofReal (-(2 : ℝ) ^ (-2 / p + 1) / (-2 / p + 1)) :=
          TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs_lt two_pos
      _ = ENNReal.ofReal (p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p)) := by
          congr 1; have hexp : -2 / p + 1 = (p - 2) / p := by field_simp [hp.ne']; ring
          have hp2' : (p - 2 : ℝ) ≠ 0 := by linarith
          rw [hexp]; field_simp [hp.ne', h2p_pos.ne', hp2']; ring
  rw [lintegral_eq_lintegral_meas_lt circularLaw hf_nn (by fun_prop : Measurable f).aemeasurable,
    (Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p))).symm

/-- Repaired inverse-distance integrability for `circularLaw`: for `0 ≤ p < 2` and every `z : ℂ`,
`x ↦ ‖z - x‖ ^ (-p)` is integrable against `circularLaw`. -/
theorem integrable_norm_sub_neg_rpow_circularLaw {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 2) (z : ℂ) :
    Integrable (fun x : ℂ ↦ ‖z - x‖ ^ (-p)) circularLaw := by
  rcases hp0.eq_or_lt with rfl | hp
  · simp
  have hf_meas : Measurable (fun x : ℂ ↦ ‖z - x‖ ^ (-p)) := by fun_prop
  exact (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).1
    ((lintegral_norm_sub_neg_rpow_circularLaw_le hp hp2 z).trans_lt ENNReal.ofReal_lt_top).ne

/-- Repaired inverse-distance moment bound for `circularLaw`: for `0 ≤ p < 2` and `z : ℂ`,
`∫ x, ‖z - x‖ ^ (-p) ∂circularLaw ≤ if p = 0 then 1 else 2 + p / (2 - p) * 2 ^ ((p - 2) / p)`. -/
theorem integral_norm_sub_neg_rpow_circularLaw_le {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 2) (z : ℂ) :
    ∫ x : ℂ, ‖z - x‖ ^ (-p) ∂circularLaw ≤
      if p = 0 then 1 else 2 + p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p) := by
  rcases hp0.eq_or_lt with rfl | hp
  · simp
  rw [ite_eq_right hp.ne']; have h2p_pos : 0 < 2 - p := by linarith
  have hofReal : ENNReal.ofReal (∫ x : ℂ, ‖z - x‖ ^ (-p) ∂circularLaw) ≤
      ENNReal.ofReal (2 + p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sub_neg_rpow_circularLaw hp0 hp2 z)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_norm_sub_neg_rpow_circularLaw_le hp hp2 z
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hofReal

/-- Existential form of the repaired inverse-distance moment bound on `circularLaw` for
`0 ≤ p < 2`. -/
theorem exists_integral_norm_sub_neg_rpow_circularLaw_le {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 2) :
    ∃ C > 0, ∀ z : ℂ, Integrable (fun x : ℂ ↦ ‖z - x‖ ^ (-p)) circularLaw ∧
      ∫ x : ℂ, ‖z - x‖ ^ (-p) ∂circularLaw ≤ C := by
  by_cases hpz : p = 0
  · subst hpz; exact ⟨1, zero_lt_one, fun z ↦
      ⟨integrable_norm_sub_neg_rpow_circularLaw le_rfl (by norm_num) z, by simp⟩⟩
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
    have h2p_pos : 0 < 2 - p := by linarith
    exact ⟨2 + p / (2 - p) * (2 : ℝ) ^ ((p - 2) / p), by positivity, fun z ↦
      ⟨integrable_norm_sub_neg_rpow_circularLaw hp0 hp2 z,
        by simpa [hpz] using integral_norm_sub_neg_rpow_circularLaw_le hp0 hp2 z⟩⟩

private lemma integrable_of_continuous_circularLaw {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f) : Integrable f circularLaw := by
  rw [circularLaw_eq_smul_restrict]
  exact ((hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top

private lemma integral_norm_sub_sq_circularLaw (z : ℂ) :
    ∫ x : ℂ, ‖z - x‖ ^ (-(-2 : ℝ)) ∂circularLaw = ‖z‖ ^ 2 + 1 / 2 := by
  have hfun : (fun x : ℂ ↦ ‖z - x‖ ^ (-(-2 : ℝ))) =
      fun x : ℂ ↦ ‖z‖ ^ 2 - 2 * (z * conj x).re + ‖x‖ ^ 2 := by
    ext x; rw [neg_neg, Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; ring
  have hint_id := integrable_of_continuous_circularLaw continuous_id
  have hint_re :=
    integrable_of_continuous_circularLaw (by fun_prop : Continuous fun x ↦ 2 * (z * conj x).re)
  have hint_sq :=
    integrable_of_continuous_circularLaw (by fun_prop : Continuous fun x : ℂ ↦ ‖x‖ ^ 2)
  have hint_sub : Integrable (fun x : ℂ ↦ ‖z‖ ^ 2 - 2 * (z * conj x).re) circularLaw :=
    (integrable_const _).sub hint_re
  rw [hfun, integral_add hint_sub hint_sq, integral_sub (integrable_const _) hint_re,
    integral_const, probReal_univ, one_smul]
  have hmean_zero : ∫ x : ℂ, 2 * (z * conj x).re ∂circularLaw = 0 := by
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ z).comp Complex.conjCLE.toContinuousLinearMap)
    have hL : ∫ x : ℂ, (z * conj x).re ∂circularLaw =
        (z * conj (∫ x : ℂ, x ∂circularLaw)).re := by simpa [L] using L.integral_comp_comm hint_id
    have hid0 : ∫ x : ℂ, x ∂circularLaw = 0 := by
      simpa using integral_pow_circularLaw (k := 1) one_ne_zero
    rw [integral_const_mul, hL, hid0, map_zero, mul_zero, Complex.zero_re, mul_zero]
  have hsq_val : ∫ x : ℂ, ‖x‖ ^ 2 ∂circularLaw = 1 / 2 := by
    rw [integral_norm_pow_circularLaw 2]; norm_num
  rw [hmean_zero, sub_zero, hsq_val]

/-- Erratum counterexample (`p = -2 < 2`): `∫ ‖z - x‖ ^ 2 ∂circularLaw` is unbounded. -/
theorem unbounded_integral_norm_sub_neg_neg_two_circularLaw :
    (-2 : ℝ) < 2 ∧ ∀ C : ℝ, ∃ z : ℂ, C < ∫ x : ℂ, ‖z - x‖ ^ (-(-2 : ℝ)) ∂circularLaw := by
  refine ⟨by norm_num, fun C ↦ ?_⟩; let R : ℝ := max 0 C + 1; refine ⟨(R : ℂ), ?_⟩
  rw [integral_norm_sub_sq_circularLaw, show ‖(R : ℂ)‖ = R by
    simp [abs_of_nonneg (by linarith [le_max_left 0 C] : 0 ≤ R)]]
  have hR : 1 ≤ R := by dsimp [R]; linarith [le_max_left 0 C]
  have hRC : C < R := by dsimp [R]; linarith [le_max_right 0 C]
  nlinarith

/-- At `z = 0`, the `p = -2` moment on `circularLaw` equals `1 / 2`. -/
theorem integral_zero_norm_sub_neg_neg_two_circularLaw :
    ∫ x : ℂ, ‖(0 : ℂ) - x‖ ^ (-(-2 : ℝ)) ∂circularLaw = (1 / 2 : ℝ) := by
  rw [integral_norm_sub_sq_circularLaw]; simp

/-- At `z = 0`, the formula at `p = -2` evaluates to `0 < 1 / 2`. -/
theorem formula_at_neg_two_lt_integral_zero :
    (2 : ℝ) + (-2 : ℝ) / (2 - (-2 : ℝ)) * (2 : ℝ) ^ (((-2 : ℝ) - 2) / (-2 : ℝ)) = 0 ∧
      (0 : ℝ) < ∫ x : ℂ, ‖(0 : ℂ) - x‖ ^ (-(-2 : ℝ)) ∂circularLaw := by
  rw [integral_zero_norm_sub_neg_neg_two_circularLaw]; norm_num

/-! ### Section 8: Non-Vacuity Witnesses -/

/-- Non-vacuity witness showing `uniformCircleMeasure 1` is distinct from the Dirac mass
`uniformCircleMeasure 0` and gives positive mass to `ball 1 1`. -/
theorem uniformCircleMeasure_nontrivial_witness :
    uniformCircleMeasure 1 ≠ uniformCircleMeasure 0 ∧
      0 < (uniformCircleMeasure 1).real (ball (1 : ℂ) 1) := by
  have hlt : 0 < (uniformCircleMeasure 1).real (ball (1 : ℂ) 1) := by
    rw [measureReal_def, uniformCircleMeasure_one_apply (-Real.pi) measurableSet_ball,
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
    have hsub : Ioo (-(Real.pi / 4)) (Real.pi / 4) ⊆
        {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (1 : ℂ) 1} := by
      intro θ hθ; refine ⟨⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩, ?_⟩
      change dist (Circle.exp θ : ℂ) 1 < 1; rw [dist_eq_norm]
      have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Circle.coe_exp, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
          Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      have hcos_gt : Real.cos (Real.pi / 4) < Real.cos θ := by
        rcases le_or_gt 0 θ with hθ0 | hθ0
        · exact Real.strictAntiOn_cos ⟨hθ0, by linarith [hθ.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
        · rw [← Real.cos_neg θ]
          exact Real.strictAntiOn_cos ⟨neg_nonneg.2 hθ0.le, by linarith [hθ.1, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.1])
      have hcos_val : 1 / 2 < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]; have : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hvol_pos :
        0 < volume {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (1 : ℂ) 1} :=
      lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp; linarith [Real.pi_pos]) (measure_mono hsub)
    have hfin : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        volume {θ ∈ Ioc (-Real.pi) Real.pi | (Circle.exp θ : ℂ) ∈ ball (1 : ℂ) 1} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 two_pi_pos).ne')
        ((measure_mono (Set.sep_subset _ _)).trans_lt measure_Ioc_lt_top).ne
    exact ENNReal.toReal_pos
      (mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hvol_pos.ne') hfin
  refine ⟨fun h ↦ ?_, hlt⟩
  have h0 : (uniformCircleMeasure 0).real (ball (1 : ℂ) 1) = 0 := by
    simp [uniformCircleMeasure_zero, measureReal_def]
  rw [h, h0] at hlt; exact lt_irrefl 0 hlt

/-- Non-vacuity witness showing the hypotheses of the two-sided layer-cake logarithmic moment
theorem are non-vacuously realized by `circularLaw` on `closedBall 0 1`. -/
theorem smallBall_moment_hypotheses_witness :
    ∃ (μ : Measure ℂ) (_ : IsProbabilityMeasure μ) (ε M₁ M₂ : ℝ),
      0 < ε ∧ 0 < M₁ ∧ 0 < M₂ ∧ (∀ᵐ x ∂μ, x ∈ closedBall (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ r ∈ Ioc (0 : ℝ) 2,
          M₁ * r ^ ε ≤ μ.real (ball z r) ∧ μ.real (ball z r) ≤ M₂ * r ^ ε) :=
  ⟨circularLaw, isProbabilityMeasure_circularLaw, 2, 1 / 4, 1, two_pos, by norm_num, one_pos,
    ae_mem_ball_circularLaw.mono fun _ hx ↦ ball_subset_closedBall hx, fun z hz r hr ↦
    ⟨by simpa [Real.rpow_two] using le_circularLaw_real_ball hz hr.1.le hr.2,
      by simpa [Real.rpow_two] using circularLaw_real_ball_le z hr.1.le⟩⟩

end Papers.arxiv_2306_10795
