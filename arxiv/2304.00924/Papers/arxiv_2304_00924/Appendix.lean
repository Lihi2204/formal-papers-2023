module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import TauCeti.Probability.Distributions.Semicircle.LocationScale

/-!
# Asymptotic Ratio Lemmas for Measures Supported on `[-2, R]`

This file establishes the weighted-moment ratio limit lemma for probability measures supported in
`[-2, R]` (`R ≥ 2`) with `R` in the topological support, together with its specialization to the
radius-two semicircle law `semicircleReal 0 1` and its Lebesgue interval integral against
`√(4 - x ^ 2)`.

## Main declarations

* `ProbabilityTheory.eventually_pos_integral_add_pow_of_support`: eventual strict positivity of
  `∫ x, (x + σ) ^ L ∂μ` for `σ > 0`, `μ.support ⊆ [-2, R]`, `R ∈ μ.support`, and `R ≥ 2`.
* `ProbabilityTheory.eventually_ne_zero_integral_add_pow_of_support`: eventual non-vanishing of
  `∫ x, (x + σ) ^ L ∂μ` under the same hypotheses.
* `ProbabilityTheory.tendsto_integral_div_integral_of_support_subset`: convergence of
  `(∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ)` to `F R` for `F` continuous on
  `[-2, R]`.
* `ProbabilityTheory.lemma_A_1_exact_support`: the literal statement with `μ.support = [-2, R]`.
* `ProbabilityTheory.integral_semicircleReal_zero_one_eq_intervalIntegral`: conversion between the
  `semicircleReal 0 1` expectation and the interval integral on `[-2, 2]`.
* `ProbabilityTheory.integral_add_pow_semicircleReal_pos`,
  `ProbabilityTheory.intervalIntegral_semicircle_add_pow_pos`,
  `ProbabilityTheory.eventually_ne_zero_intervalIntegral_semicircle_add_pow`: strict positivity for
  all `L` and eventual non-vanishing of the semicircular denominator.
* `ProbabilityTheory.tendsto_integral_div_integral_semicircleReal`: ratio convergence for
  `semicircleReal 0 1`.
* `ProbabilityTheory.tendsto_semicircle_ratio`: ratio convergence for the interval integral against
  `√(4 - x ^ 2)` on `[-2, 2]`.

## Source correspondence (`arXiv:2304.00924v3`)

* Appendix A, Lemma A.1 (`\label{L-lim-F-mu}`, `\label{Lim-F-mu}`):
  `eventually_pos_integral_add_pow_of_support`,
  `eventually_ne_zero_integral_add_pow_of_support`,
  `tendsto_integral_div_integral_of_support_subset`,
  `lemma_A_1_exact_support`.
* Section 3, Lemma 3.2 (`\label{L-lim-F}`, `\label{Lim-F}`):
  `integral_semicircleReal_zero_one_eq_intervalIntegral`,
  `integral_add_pow_semicircleReal_pos`,
  `intervalIntegral_semicircle_add_pow_pos`,
  `eventually_ne_zero_intervalIntegral_semicircle_add_pow`,
  `tendsto_integral_div_integral_semicircleReal`,
  `tendsto_semicircle_ratio`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2304_00924

private lemma ae_mem_Icc_of_support_subset {μ : Measure ℝ} {R : ℝ}
    (hsupp : μ.support ⊆ Set.Icc (-2) R) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (-2) R :=
  (ae_iff.mpr (Measure.measure_compl_support (μ := μ))).mono fun _ hx ↦ hsupp hx

private lemma integrable_of_continuousOn_support_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ.support ⊆ Set.Icc (-2) R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-2) R)) :
    Integrable g μ := by
  have hae := ae_mem_Icc_of_support_subset hsupp
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hg.integrableOn_Icc

private lemma measureReal_Icc_pos_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {R a : ℝ}
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support) (ha : a < R) :
    0 < μ.real (Set.Icc a R) := by
  have hnull : μ (Set.Icc (-2) R)ᶜ = 0 := ae_iff.mp (ae_mem_Icc_of_support_subset hsupp)
  have hU : 0 < μ (Set.Ioo a (R + 1)) :=
    (Measure.mem_support_iff_forall R).mp hR_mem _ (isOpen_Ioo.mem_nhds ⟨ha, lt_add_one R⟩)
  have hsub : Set.Ioo a (R + 1) ⊆ Set.Icc a R ∪ (Set.Icc (-2) R)ᶜ := by
    intro x hx
    by_cases hxR : x ≤ R
    · exact Or.inl ⟨hx.1.le, hxR⟩
    · exact Or.inr fun h ↦ hxR h.2
  have hpos : 0 < μ (Set.Icc a R) := by
    by_contra! h0
    have hle : μ (Set.Ioo a (R + 1)) ≤ 0 := by
      calc
        μ (Set.Ioo a (R + 1)) ≤ μ (Set.Icc a R ∪ (Set.Icc (-2) R)ᶜ) := measure_mono hsub
        _ ≤ μ (Set.Icc a R) + μ (Set.Icc (-2) R)ᶜ := measure_union_le _ _
        _ = 0 := by simp [le_bot_iff.mp h0, hnull]
    exact (lt_of_lt_of_le hU hle).false
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)

private lemma integral_eq_setIntegral_add_setIntegral {μ : Measure ℝ}
    {R a : ℝ} (ha_lo : -2 ≤ a) (ha_hi : a ≤ R) (hsupp : μ.support ⊆ Set.Icc (-2) R)
    {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = (∫ x in Set.Icc (-2) a, g x ∂μ) + (∫ x in Set.Ioc a R, g x ∂μ) := by
  have hae := ae_mem_Icc_of_support_subset hsupp
  have hdisj : Disjoint (Set.Icc (-2) a) (Set.Ioc a R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (lt_irrefl _ (h2.1.trans_le h1.2))
  calc
    ∫ x, g x ∂μ = ∫ x in Set.Icc (-2) R, g x ∂μ := by
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
    _ = ∫ x in Set.Icc (-2) a ∪ Set.Ioc a R, g x ∂μ := by
      rw [Set.Icc_union_Ioc_eq_Icc ha_lo ha_hi]
    _ = (∫ x in Set.Icc (-2) a, g x ∂μ) + (∫ x in Set.Ioc a R, g x ∂μ) :=
      setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn

private lemma eventually_lower_bound_integral_add_pow
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ a : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support)
    (ha_pos : 0 < a) (ha_lt : a < R) (hM₀ : max (2 - σ) σ < a + σ) :
    ∀ᶠ L : ℕ in atTop,
      (μ.real (Set.Icc a R) / 2) * (a + σ) ^ L ≤ ∫ x, (x + σ) ^ L ∂μ ∧
      ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ ≤ 2 * ∫ x, (x + σ) ^ L ∂μ := by
  set M₀ : ℝ := max (2 - σ) σ
  set c : ℝ := μ.real (Set.Icc a R)
  have hc_pos : 0 < c := measureReal_Icc_pos_of_lt hsupp hR_mem ha_lt
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hσ (le_max_right _ _)
  have haσ_pos : 0 < a + σ := add_pos ha_pos hσ
  have hratio_nonneg : 0 ≤ M₀ / (a + σ) := div_nonneg hM₀_pos.le haσ_pos.le
  have hratio_lt : M₀ / (a + σ) < 1 := (div_lt_one haσ_pos).mpr hM₀
  have htend : Tendsto (fun L : ℕ ↦ (M₀ / (a + σ)) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  filter_upwards [htend.eventually (gt_mem_nhds (by positivity : 0 < c / 2))] with L hL
  have hpow_le : M₀ ^ L ≤ (c / 2) * (a + σ) ^ L := by
    have hdiv : M₀ ^ L / (a + σ) ^ L ≤ c / 2 := by
      rw [← div_pow]
      exact hL.le
    exact (div_le_iff₀ (pow_pos haσ_pos L)).mp hdiv
  have hint : Integrable (fun x ↦ (x + σ) ^ L) μ :=
    integrable_of_continuousOn_support_subset hsupp
      (((continuous_id.add continuous_const).pow L).continuousOn)
  have hsplit : ∫ x, (x + σ) ^ L ∂μ =
      (∫ x in Set.Icc (-2) 0, (x + σ) ^ L ∂μ) + (∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ) :=
    integral_eq_setIntegral_add_setIntegral (by norm_num) (by linarith) hsupp hint
  have hleft_abs : |∫ x in Set.Icc (-2) 0, (x + σ) ^ L ∂μ| ≤ M₀ ^ L := by
    calc
      |∫ x in Set.Icc (-2) 0, (x + σ) ^ L ∂μ|
          = ‖∫ x in Set.Icc (-2) 0, (x + σ) ^ L ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Set.Icc (-2) 0, ‖(x + σ) ^ L‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Icc (-2) 0, M₀ ^ L ∂μ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx ↦ ?_
        · exact hint.norm.integrableOn
        · exact integrableOn_const (hs := measure_ne_top μ _)
        · rw [Real.norm_eq_abs, abs_pow]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ L
          rw [abs_le]
          constructor
          · linarith [hx.1, le_max_left (2 - σ) σ]
          · linarith [hx.2, le_max_right (2 - σ) σ]
      _ = μ.real (Set.Icc (-2) 0) * M₀ ^ L := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * M₀ ^ L := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM₀_pos.le L)
        exact (measureReal_mono (Set.subset_univ (Set.Icc (-2 : ℝ) 0))).trans_eq probReal_univ
      _ = M₀ ^ L := one_mul _
  have hleft_ge : -M₀ ^ L ≤ ∫ x in Set.Icc (-2) 0, (x + σ) ^ L ∂μ := (abs_le.mp hleft_abs).1
  have hright_ge : c * (a + σ) ^ L ≤ ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := by
    calc
      c * (a + σ) ^ L = ∫ _ in Set.Icc a R, (a + σ) ^ L ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in Set.Icc a R, (x + σ) ^ L ∂μ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx ↦ ?_
        · exact integrableOn_const (hs := measure_ne_top μ _)
        · exact hint.integrableOn
        · exact pow_le_pow_left₀ haσ_pos.le (by linarith [hx.1]) L
      _ ≤ ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := by
        refine setIntegral_mono_set hint.integrableOn ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact pow_nonneg (by linarith [hx.1, hσ]) L
        · exact Filter.Eventually.of_forall fun x hx ↦ ⟨lt_of_lt_of_le ha_pos hx.1, hx.2⟩
  have hM₀_half : M₀ ^ L ≤ (1 / 2 : ℝ) * ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := by linarith
  constructor
  · linarith
  · linarith

/-- For a probability measure `μ` supported in `[-2, R]` (`2 ≤ R`) with `R ∈ μ.support` and
`σ > 0`, the moment integral `∫ x, (x + σ) ^ L ∂μ` is strictly positive for all sufficiently large
`L`. -/
theorem eventually_pos_integral_add_pow_of_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support) :
    ∀ᶠ L : ℕ in atTop, 0 < ∫ x, (x + σ) ^ L ∂μ := by
  set M₀ : ℝ := max (2 - σ) σ
  have hM₀_lt : M₀ < R + σ := max_lt (by linarith) (by linarith)
  set a : ℝ := (M₀ + (R + σ)) / 2 - σ
  have ha_pos : 0 < a := by
    have hσ_le : σ ≤ M₀ := le_max_right _ _
    dsimp only [a]
    linarith
  have ha_lt : a < R := by
    dsimp only [a]
    linarith
  have hM₀_a : M₀ < a + σ := by
    dsimp only [a]
    linarith
  have hc_pos : 0 < μ.real (Set.Icc a R) := measureReal_Icc_pos_of_lt hsupp hR_mem ha_lt
  filter_upwards [eventually_lower_bound_integral_add_pow μ hR hσ hsupp hR_mem ha_pos ha_lt
    hM₀_a] with L hL
  have hpos_term : 0 < (μ.real (Set.Icc a R) / 2) * (a + σ) ^ L := by
    have haσ_pos : 0 < a + σ := add_pos ha_pos hσ
    positivity
  exact lt_of_lt_of_le hpos_term hL.1

/-- For a probability measure `μ` supported in `[-2, R]` (`2 ≤ R`) with `R ∈ μ.support` and
`σ > 0`, the moment integral `∫ x, (x + σ) ^ L ∂μ` is nonzero for all sufficiently large `L`. -/
theorem eventually_ne_zero_integral_add_pow_of_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support) :
    ∀ᶠ L : ℕ in atTop, ∫ x, (x + σ) ^ L ∂μ ≠ 0 :=
  (eventually_pos_integral_add_pow_of_support μ hR hσ hsupp hR_mem).mono fun _ h ↦ h.ne'

private theorem tendsto_integral_div_integral_of_support_subset_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-2) R)) (hFR : F R = 0) :
    Tendsto (fun L : ℕ ↦ (∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcontAt : ContinuousWithinAt F (Set.Icc (-2) R) R := hF R ⟨by linarith, le_rfl⟩
  obtain ⟨δ₀, hδ₀, hF_small⟩ := Metric.continuousWithinAt_iff.mp hcontAt (ε / 4) (by positivity)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg (F R)) (hB R ⟨by linarith, le_rfl⟩)
  set M₀ : ℝ := max (2 - σ) σ
  have hM₀_lt : M₀ < R + σ := max_lt (by linarith) (by linarith)
  set δ : ℝ := min (min δ₀ 1) ((R + σ - M₀) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀ one_pos) (by linarith)
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_gap : δ ≤ (R + σ - M₀) / 2 := min_le_right _ _
  set a : ℝ := R - δ / 2
  have ha_pos : 0 < a := by
    dsimp only [a]
    linarith
  have ha_lt : a < R := by
    dsimp only [a]
    linarith
  have hM₀_a : M₀ < a + σ := by
    dsimp only [a]
    linarith
  set M₁ : ℝ := max M₀ (R + σ - δ)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hσ (le_max_right _ _)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  have hM₁_lt : M₁ < a + σ := max_lt hM₀_a (by dsimp only [a]; linarith)
  set c : ℝ := μ.real (Set.Icc a R)
  have hc_pos : 0 < c := measureReal_Icc_pos_of_lt hsupp hR_mem ha_lt
  have haσ_pos : 0 < a + σ := add_pos ha_pos hσ
  have hpow_tend : Tendsto (fun L : ℕ ↦ (M₁ / (a + σ)) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM₁_pos.le haσ_pos.le)
      ((div_lt_one haσ_pos).mpr hM₁_lt)
  have hconst_tend :
      Tendsto (fun L : ℕ ↦ (2 * B / c) * (M₁ / (a + σ)) ^ L) atTop (𝓝 0) := by
    simpa using hpow_tend.const_mul (2 * B / c)
  have h_ev : ∀ᶠ L : ℕ in atTop,
      ((c / 2) * (a + σ) ^ L ≤ ∫ x, (x + σ) ^ L ∂μ ∧
        ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ ≤ 2 * ∫ x, (x + σ) ^ L ∂μ) ∧
        (2 * B / c) * (M₁ / (a + σ)) ^ L < ε / 2 :=
    (eventually_lower_bound_integral_add_pow μ hR hσ hsupp hR_mem ha_pos ha_lt hM₀_a).and
      (hconst_tend.eventually (gt_mem_nhds (by positivity)))
  rw [eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  refine ⟨N, fun L hLN ↦ ?_⟩
  obtain ⟨⟨hden_lb, hden_half⟩, htail_lt⟩ := hN L hLN
  have hden_pos : 0 < ∫ x, (x + σ) ^ L ∂μ :=
    lt_of_lt_of_le (by positivity) hden_lb
  have hnum_int : Integrable (fun x ↦ F x * (x + σ) ^ L) μ :=
    integrable_of_continuousOn_support_subset hsupp
      (hF.mul (((continuous_id.add continuous_const).pow L).continuousOn))
  have hpow_int : Integrable (fun x ↦ (x + σ) ^ L) μ :=
    integrable_of_continuousOn_support_subset hsupp
      (((continuous_id.add continuous_const).pow L).continuousOn)
  have hsplit : ∫ x, F x * (x + σ) ^ L ∂μ =
      (∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ) +
        (∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ) :=
    integral_eq_setIntegral_add_setIntegral (by linarith) (by linarith) hsupp hnum_int
  have hpieceA : |∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ| ≤ B * M₁ ^ L := by
    calc
      |∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ|
          = ‖∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Set.Icc (-2) (R - δ), ‖F x * (x + σ) ^ L‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Icc (-2) (R - δ), B * M₁ ^ L ∂μ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx ↦ ?_
        · exact hnum_int.norm.integrableOn
        · exact integrableOn_const (hs := measure_ne_top μ _)
        · rw [norm_mul, norm_pow, Real.norm_eq_abs]
          have hFx : ‖F x‖ ≤ B := hB x ⟨hx.1, hx.2.trans (by linarith)⟩
          have hpowx : |x + σ| ^ L ≤ M₁ ^ L := by
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ L
            rw [abs_le]
            constructor
            · linarith [hx.1, le_max_left (2 - σ) σ, le_max_left M₀ (R + σ - δ)]
            · linarith [hx.2, le_max_right M₀ (R + σ - δ)]
          exact mul_le_mul hFx hpowx (by positivity) hB_nonneg
      _ = μ.real (Set.Icc (-2) (R - δ)) * (B * M₁ ^ L) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (B * M₁ ^ L) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB_nonneg (pow_nonneg hM₁_pos.le L))
        exact (measureReal_mono (Set.subset_univ (Set.Icc (-2 : ℝ) (R - δ)))).trans_eq probReal_univ
      _ = B * M₁ ^ L := one_mul _
  have hpieceB : |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ| ≤
      (ε / 4) * ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := by
    calc
      |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ|
          = ‖∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Set.Ioc (R - δ) R, ‖F x * (x + σ) ^ L‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioc (R - δ) R, (ε / 4) * (x + σ) ^ L ∂μ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun x hx ↦ ?_
        · exact hnum_int.norm.integrableOn
        · exact (hpow_int.const_mul (ε / 4)).integrableOn
        · have hx_mem : x ∈ Set.Icc (-2) R := ⟨by linarith [hx.1], hx.2⟩
          have hx_dist : dist x R < δ₀ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
            linarith [hx.1]
          have hFx_lt : |F x| < ε / 4 := by
            simpa [hFR, Real.dist_eq] using hF_small hx_mem hx_dist
          have hxσ_nonneg : 0 ≤ (x + σ) ^ L := pow_nonneg (by linarith [hx.1]) L
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxσ_nonneg]
          exact mul_le_mul_of_nonneg_right hFx_lt.le hxσ_nonneg
      _ = (ε / 4) * ∫ x in Set.Ioc (R - δ) R, (x + σ) ^ L ∂μ := integral_const_mul _ _
      _ ≤ (ε / 4) * ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_set hpow_int.integrableOn ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact pow_nonneg (by linarith [hx.1, hσ]) L
        · exact Filter.Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hpieceA_div : |∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ| /
      (∫ x, (x + σ) ^ L ∂μ) < ε / 2 := by
    calc
      |∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ| / (∫ x, (x + σ) ^ L ∂μ)
          ≤ (B * M₁ ^ L) / ((c / 2) * (a + σ) ^ L) :=
        div_le_div₀ (mul_nonneg hB_nonneg (pow_nonneg hM₁_pos.le L)) hpieceA (by positivity) hden_lb
      _ = (2 * B / c) * (M₁ / (a + σ)) ^ L := by
        rw [div_pow]
        field_simp
      _ < ε / 2 := htail_lt
  have hpieceB_div : |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ| /
      (∫ x, (x + σ) ^ L ∂μ) ≤ ε / 2 := by
    rw [div_le_iff₀ hden_pos]
    calc
      |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ|
          ≤ (ε / 4) * ∫ x in Set.Ioc 0 R, (x + σ) ^ L ∂μ := hpieceB
      _ ≤ (ε / 4) * (2 * ∫ x, (x + σ) ^ L ∂μ) := by
        exact mul_le_mul_of_nonneg_left hden_half (by positivity)
      _ = (ε / 2) * ∫ x, (x + σ) ^ L ∂μ := by ring
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, hsplit]
  calc
    |(∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ) +
        (∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ)| / (∫ x, (x + σ) ^ L ∂μ)
        ≤ (|∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ| +
            |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ|) / (∫ x, (x + σ) ^ L ∂μ) :=
      div_le_div_of_nonneg_right (abs_add_le _ _) hden_pos.le
    _ = |∫ x in Set.Icc (-2) (R - δ), F x * (x + σ) ^ L ∂μ| / (∫ x, (x + σ) ^ L ∂μ) +
          |∫ x in Set.Ioc (R - δ) R, F x * (x + σ) ^ L ∂μ| / (∫ x, (x + σ) ^ L ∂μ) :=
      add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpieceA_div hpieceB_div
    _ = ε := add_halves ε

/-- For a probability measure `μ` supported in `[-2, R]` (`2 ≤ R`) with `R ∈ μ.support`,
`σ > 0`, and a function `F` continuous on `[-2, R]`, the normalized weighted moment integrals
`(∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ)` converge to `F R` as `L → ∞`. -/
theorem tendsto_integral_div_integral_of_support_subset
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support ⊆ Set.Icc (-2) R) (hR_mem : R ∈ μ.support) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-2) R)) :
    Tendsto (fun L : ℕ ↦ (∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ))
      atTop (𝓝 (F R)) := by
  let G : ℝ → ℝ := fun x ↦ F x - F R
  have hG : ContinuousOn G (Set.Icc (-2) R) := hF.sub continuousOn_const
  have hG0 : Tendsto (fun L : ℕ ↦ (∫ x, G x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ))
      atTop (𝓝 0) :=
    tendsto_integral_div_integral_of_support_subset_zero μ hR hσ hsupp hR_mem hG (sub_self (F R))
  have hG_add : Tendsto (fun L : ℕ ↦
      (∫ x, G x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ) + F R) atTop (𝓝 (F R)) := by
    simpa using hG0.add_const (F R)
  refine hG_add.congr' ?_
  filter_upwards [eventually_ne_zero_integral_add_pow_of_support μ hR hσ hsupp hR_mem] with L hden
  have hF_int : Integrable (fun x ↦ F x * (x + σ) ^ L) μ :=
    integrable_of_continuousOn_support_subset hsupp
      (hF.mul (((continuous_id.add continuous_const).pow L).continuousOn))
  have hpow_int : Integrable (fun x ↦ (x + σ) ^ L) μ :=
    integrable_of_continuousOn_support_subset hsupp
      (((continuous_id.add continuous_const).pow L).continuousOn)
  have hG_int : ∫ x, G x * (x + σ) ^ L ∂μ =
      (∫ x, F x * (x + σ) ^ L ∂μ) - F R * ∫ x, (x + σ) ^ L ∂μ := by
    have hfun : (fun x ↦ G x * (x + σ) ^ L) =
        (fun x ↦ F x * (x + σ) ^ L - F R * (x + σ) ^ L) := by
      ext x
      simp [G, sub_mul]
    rw [hfun, integral_sub hF_int (hpow_int.const_mul (F R)), integral_const_mul]
  rw [hG_int, sub_div, mul_div_cancel_right₀ _ hden]
  ring

/-- For a probability measure `μ` with exact support `[-2, R]` (`2 ≤ R`), `σ > 0`, and `F`
continuous on `[-2, R]`, the denominator `∫ x, (x + σ) ^ L ∂μ` is eventually nonzero and the ratio
`(∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ)` converges to `F R` as `L → ∞`. -/
theorem lemma_A_1_exact_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R σ : ℝ} (hR : 2 ≤ R) (hσ : 0 < σ)
    (hsupp : μ.support = Set.Icc (-2) R) {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (-2) R)) :
    (∀ᶠ L : ℕ in atTop, ∫ x, (x + σ) ^ L ∂μ ≠ 0) ∧
      Tendsto (fun L : ℕ ↦ (∫ x, F x * (x + σ) ^ L ∂μ) / (∫ x, (x + σ) ^ L ∂μ))
        atTop (𝓝 (F R)) := by
  have hR_mem : R ∈ μ.support := by
    rw [hsupp]
    exact ⟨by linarith, le_rfl⟩
  exact ⟨eventually_ne_zero_integral_add_pow_of_support μ hR hσ hsupp.subset hR_mem,
    tendsto_integral_div_integral_of_support_subset μ hR hσ hsupp.subset hR_mem hF⟩

/-- Integration against the standard radius-two semicircle law `semicircleReal 0 1` expressed as
an interval integral against `√(4 - x ^ 2)` on `[-2, 2]`. -/
theorem integral_semicircleReal_zero_one_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(semicircleReal 0 1) =
      (2 * Real.pi)⁻¹ • ∫ x in (-2 : ℝ)..2, √(4 - x ^ 2) • f x := by
  rw [semicircleReal_eq_withDensity 0 zero_lt_one,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ ↦ by simp),
    intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_smul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-2) 2)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    have hnonneg : 0 ≤ (2 * Real.pi * ((1 : NNReal) : ℝ))⁻¹ *
        √(4 * ((1 : NNReal) : ℝ) - (x - 0) ^ 2) := by positivity
    rw [ENNReal.toReal_ofReal hnonneg]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_smul]
  · intro x hx
    have hx' : 4 - x ^ 2 ≤ 0 := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx <;> nlinarith
    simp [Real.sqrt_eq_zero_of_nonpos hx']

private lemma integral_semicircleReal_zero_one_eq_mul_sqrt (g : ℝ → ℝ) :
    ∫ x, g x ∂(semicircleReal 0 1) =
      (2 * Real.pi)⁻¹ * ∫ x in (-2 : ℝ)..2, g x * √(4 - x ^ 2) := by
  rw [integral_semicircleReal_zero_one_eq_intervalIntegral, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- For `σ > 0` and every `L : ℕ`, the weighted moment integral
`∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)` is strictly positive. -/
theorem integral_add_pow_semicircleReal_pos {σ : ℝ} (hσ : 0 < σ) (L : ℕ) :
    0 < ∫ x, (x + σ) ^ L ∂(semicircleReal 0 1) := by
  have hsupp : (semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by
    simp [support_semicircleReal]
  have hi : Integrable (fun x : ℝ ↦ (x + σ) ^ L) (semicircleReal 0 1) :=
    integrable_of_continuousOn_support_subset hsupp
      (((continuous_id.add continuous_const).pow L).continuousOn)
  have hneg : ∫ x, (-x + σ) ^ L ∂(semicircleReal 0 1) =
      ∫ x, (x + σ) ^ L ∂(semicircleReal 0 1) := by
    have hmap : (semicircleReal 0 1).map (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) =
        semicircleReal 0 1 := by
      rw [map_affine_semicircleReal]
      norm_num
    calc
      ∫ x, (-x + σ) ^ L ∂(semicircleReal 0 1)
          = ∫ x, (-x + σ) ^ L ∂((semicircleReal 0 1).map (fun x : ℝ ↦ 0 + (-1 : ℝ) * x)) := by
        rw [hmap]
      _ = ∫ x, (-(0 + (-1 : ℝ) * x) + σ) ^ L ∂(semicircleReal 0 1) :=
        integral_map (by fun_prop) (by fun_prop)
      _ = ∫ x, (x + σ) ^ L ∂(semicircleReal 0 1) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        ring
  have hsum_nonneg : ∀ x : ℝ, 2 * σ ^ L ≤ (x + σ) ^ L + (-x + σ) ^ L := by
    intro x
    rw [add_pow, add_pow, ← Finset.sum_add_distrib]
    have h0 : 2 * σ ^ L = ∑ k ∈ Finset.range (L + 1),
        if k = 0 then (2 * σ ^ L) else 0 := by simp
    rw [h0]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      linarith
    · simp only [hk0, ↓reduceIte]
      have hterm : x ^ k * σ ^ (L - k) * ↑(L.choose k) +
          (-x) ^ k * σ ^ (L - k) * ↑(L.choose k) =
          (x ^ k + (-x) ^ k) * σ ^ (L - k) * ↑(L.choose k) := by ring
      rw [hterm]
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg hσ.le _)) (Nat.cast_nonneg _)
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · rw [hk_even.neg_pow]
        linarith [hk_even.pow_nonneg x]
      · rw [hk_odd.neg_pow, add_neg_cancel]
  have hi_neg : Integrable (fun x : ℝ ↦ (-x + σ) ^ L) (semicircleReal 0 1) :=
    integrable_of_continuousOn_support_subset hsupp
      (((continuous_neg.add continuous_const).pow L).continuousOn)
  have hle : 2 * σ ^ L ≤ 2 * ∫ x, (x + σ) ^ L ∂(semicircleReal 0 1) := by
    calc
      2 * σ ^ L = ∫ _ : ℝ, (2 * σ ^ L) ∂(semicircleReal 0 1) := by simp
      _ ≤ ∫ x : ℝ, ((x + σ) ^ L + (-x + σ) ^ L) ∂(semicircleReal 0 1) :=
        integral_mono (integrable_const _) (hi.add hi_neg) hsum_nonneg
      _ = (∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)) +
            ∫ x, (-x + σ) ^ L ∂(semicircleReal 0 1) := integral_add hi hi_neg
      _ = 2 * ∫ x, (x + σ) ^ L ∂(semicircleReal 0 1) := by rw [hneg, two_mul]
  linarith [pow_pos hσ L]

/-- For `σ > 0` and every `L : ℕ`, the semicircular interval integral
`∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2)` is strictly positive. -/
theorem intervalIntegral_semicircle_add_pow_pos {σ : ℝ} (hσ : 0 < σ) (L : ℕ) :
    0 < ∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2) := by
  have hpos := integral_add_pow_semicircleReal_pos hσ L
  rw [integral_semicircleReal_zero_one_eq_mul_sqrt] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- For `σ > 0`, the semicircular interval integral
`∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2)` is eventually nonzero as `L → ∞`. -/
theorem eventually_ne_zero_intervalIntegral_semicircle_add_pow {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ L : ℕ in atTop, ∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2) ≠ 0 :=
  Eventually.of_forall fun L ↦ (intervalIntegral_semicircle_add_pow_pos hσ L).ne'

/-- For `σ > 0` and `F` continuous on `[-2, 2]`, the normalized weighted integrals against
`semicircleReal 0 1` converge to `F 2` as `L → ∞`. -/
theorem tendsto_integral_div_integral_semicircleReal {σ : ℝ} (hσ : 0 < σ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-2) 2)) :
    Tendsto (fun L : ℕ ↦
        (∫ x, F x * (x + σ) ^ L ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)))
      atTop (𝓝 (F 2)) := by
  have hsupp : (semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by
    simp [support_semicircleReal]
  have h2_mem : (2 : ℝ) ∈ (semicircleReal 0 1).support := by
    simp [support_semicircleReal]
  exact tendsto_integral_div_integral_of_support_subset (semicircleReal 0 1) le_rfl hσ
    hsupp h2_mem hF

/-- For `σ > 0` and `F` continuous on `[-2, 2]`, the ratio of semicircular interval integrals
`(∫ x in (-2 : ℝ)..2, F x * (x + σ) ^ L * √(4 - x ^ 2)) /`
`(∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2))` converges to `F 2` as `L → ∞`. -/
theorem tendsto_semicircle_ratio {σ : ℝ} (hσ : 0 < σ) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (-2) 2)) :
    Tendsto (fun L : ℕ ↦
        (∫ x in (-2 : ℝ)..2, F x * (x + σ) ^ L * √(4 - x ^ 2)) /
          (∫ x in (-2 : ℝ)..2, (x + σ) ^ L * √(4 - x ^ 2)))
      atTop (𝓝 (F 2)) := by
  have htend := tendsto_integral_div_integral_semicircleReal hσ hF
  refine htend.congr fun L ↦ ?_
  rw [integral_semicircleReal_zero_one_eq_mul_sqrt (fun x ↦ F x * (x + σ) ^ L),
    integral_semicircleReal_zero_one_eq_mul_sqrt (fun x ↦ (x + σ) ^ L),
    mul_div_mul_left _ _ (inv_ne_zero (by positivity))]

end Papers.arxiv_2304_00924

end
