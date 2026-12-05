module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.DilationHellinger

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Products of Absolutely Continuous Invariant Measures for Weighted Shifts (`gauss2`)

Formalizes Section 5.4 Theorem `gauss2` (parts (1i), (1ii), (2), and (3)), Remarks 2 and 3, and
genuine $\ell_p(\mathbb{N}, \mathbb{R})$ counterexamples demonstrating the necessity of factorwise
non-singularity when the marginal density vanishes near $0$ in Grivaux, Matheron, and Menet
(*arXiv:2312.13920v1*) under standard Lean axioms.

## Main declarations

- `exists_pos_tendsto_and_ae_eq_of_not_mutuallySingular`,
  `summable_sq_one_sub_of_not_mutuallySingular`,
  `not_mutuallySingular_imp_tendsto_ae_eq_and_summable_sq`,
  `not_mutuallySingular_imp_tendsto_and_summable_sq_of_ac`: Theorem `gauss2` (1i) and (1ii).
- `not_mutuallySingular_map_apply_iff_dilationSelfHellinger_pos`,
  `not_mutuallySingular_iff_summable_sq_of_memW12Real`,
  `not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero`,
  `not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero_of_ae_pos`: Theorem `gauss2`
  (2).
- `exists_continuousOn_compl_zero_ae_eq_sqrt_iff`,
  `not_exists_continuousOn_compl_zero_ae_eq_of_jump`,
  `not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero`,
  `not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero_of_ae_pos_Ioo`: Theorem
  `gauss2` (3).
- `uniformIntervalDensity`, `not_mutuallySingular_iff_summable_abs_of_uniformInterval`,
  `not_mutuallySingular_iff_summable_abs_of_uniformInterval_of_zero_mem`,
  `not_mutuallySingular_iff_summable_sq_of_hasWeakLineDerivOn`: Remarks 2 and 3.
- `exists_counterexample_gauss2_part3_and_remark2`, `exists_counterexample_gauss2_part2`:
  counterexamples on $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) showing that the
  factorwise non-singularity condition is necessary for the converse directions of parts (2),
  (3), and Remark 2 when $p$ vanishes near $0$.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 5.4 Theorem `gauss2` (lines 877–895, 1020–1119) and Remarks 2–3
(lines 1128–1141).
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2312_13920

/-! ### 1. Theorem `gauss2`: Products of Absolutely Continuous Invariant Measures -/

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (h1 : ∫ t, p t ∂μ = 1) : Integrable p μ := by
  by_contra h; exact one_ne_zero (h1.symm.trans (integral_undef h))

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (hp_one : ∫ t, p t ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun t ↦ ENNReal.ofReal (p t))) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hp_one)
      (Eventually.of_forall hp_nn), hp_one, ENNReal.ofReal_one]⟩

private lemma integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (μ.withDensity (fun t ↦ ENNReal.ofReal (p t)))] :
    Integrable p μ ∧ ∫ t, p t ∂μ = 1 := by
  have hlint : ∫⁻ t, ENNReal.ofReal (p t) ∂μ = 1 := by
    simpa [withDensity_apply _ .univ] using
      (measure_univ : μ.withDensity (fun t ↦ ENNReal.ofReal (p t)) univ = 1)
  refine ⟨⟨hp_meas.aestronglyMeasurable, ?_⟩, ?_⟩
  · refine (lintegral_congr fun t ↦ ?_).trans_lt (hlint ▸ ENNReal.one_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (hp_nn t)]
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn)
      hp_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

private lemma memLp_two_sqrt_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} (hp_nn : ∀ t, 0 ≤ p t) (hp_int : Integrable p μ) :
    MemLp (fun t ↦ √(p t)) 2 μ :=
  (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hp_int.aestronglyMeasurable)).mpr
    (hp_int.congr (Eventually.of_forall fun t ↦ (Real.sq_sqrt (hp_nn t)).symm))

private lemma integral_comp_mul_left_rclike {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (h : 𝕜 → ℝ) :
    (∫ t : 𝕜, h (c * t)) = (‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹ * ∫ s : 𝕜, h s := by
  let e : 𝕜 ≃ᵐ 𝕜 := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv
  have heq : (∫ t : 𝕜, h (c * t)) = ∫ s : 𝕜, h s ∂((volume : Measure 𝕜).map e) :=
    (MeasureTheory.integral_map_equiv e h).symm
  rw [heq, show (⇑e : 𝕜 → 𝕜) = (c • ·) from rfl, map_smul_volume_rclike hc, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

private lemma isProb_map_coord0 {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} [IsProbabilityMeasure m] :
    IsProbabilityMeasure (m.map (fun x ↦ x 0)) :=
  ⟨(Measure.map_apply (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ 𝕜) p 0).continuous.measurable
    .univ).trans (by simp)⟩

private lemma abs_one_sub_le_abs_log_and_le {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 2) :
    (1 / 2) * |1 - r| ≤ |Real.log r| ∧ |Real.log r| ≤ 2 * |1 - r| := by
  have hr : 0 < r := by linarith
  have hlog_ub : Real.log r ≤ r - 1 := by
    have h := Real.add_one_le_exp (Real.log r); rw [Real.exp_log hr] at h; linarith
  have hlog_lb : 1 - r⁻¹ ≤ Real.log r := by
    have h := Real.add_one_le_exp (-Real.log r); rw [Real.exp_neg, Real.exp_log hr] at h; linarith
  rcases le_or_gt 1 r with hge1 | hlt1
  · have hinv_eq : 1 - r⁻¹ = (r - 1) / r := by field_simp [hr.ne']
    have hdiv_ge := div_le_div_of_nonneg_left (sub_nonneg.mpr hge1) hr hr2.le
    rw [abs_of_nonpos (by linarith : 1 - r ≤ 0), neg_sub, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · have hinv_neg : r⁻¹ - 1 = (1 - r) / r := by field_simp [hr.ne']
    have hdiv_le := div_le_div_of_nonneg_left (sub_pos.mpr hlt1).le (by norm_num) hr1.le
    rw [abs_of_pos (sub_pos.mpr hlt1), abs_of_neg (by linarith : Real.log r < 0)]
    exact ⟨by linarith, by linarith⟩

private lemma weightProd_pos_of_pos {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (n : ℕ) :
    0 < weightProd w n := Finset.prod_pos fun k _ ↦ hw k

private lemma integrable_and_one_of_map_eq_withDensity {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {m : Measure (lp (fun _ : ℕ ↦ ℝ) p)} [IsProbabilityMeasure m]
    {p_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hm0 : m.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) ∧
      Integrable p_dens volume ∧ ∫ t, p_dens t = 1 := by
  have hprob : IsProbabilityMeasure
      ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) :=
    hm0 ▸ isProb_map_coord0
  exact ⟨hprob, integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
    (μ := (volume : Measure ℝ)) hp_meas hp_nn⟩

/-- **Theorem `gauss2` (1i)** (`arXiv:2312.13920v1`, line 883): non-orthogonality of $m_{\pmb u}$
and $m_{\pmb v}$ implies $(u_0 \cdots u_{n-1}) / (v_0 \cdots v_{n-1}) \to a \in (0, \infty)$ and
$q(t) = a p(a t)$ almost everywhere. -/
theorem exists_pos_tendsto_and_ae_eq_of_not_mutuallySingular
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    (hnot : ¬ (m_u ⟂ₘ m_v)) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n ↦ weightProd u n / weightProd v n) atTop (𝓝 a) ∧
      (q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, hp_one⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨_, hq_int, hq_one⟩ := integrable_and_one_of_map_eq_withDensity hq_meas hq_nn hmv0
  have hsim := areSimilarCLM_of_not_mutuallySingular_ac hp_top hu hv hmu_inv hmv_inv
    (hmu0 ▸ withDensity_absolutelyContinuous volume _)
    (hmv0 ▸ withDensity_absolutelyContinuous volume _) hnot
  obtain ⟨r, R, hr_pos, hbounds⟩ := (areSimilarCLM_weightedShift_iff hu hv).mp hsim
  let lam : ℕ → ℝ := fun n ↦ weightProd u n / weightProd v n
  have hlam_Icc : ∀ n, lam n ∈ Icc r R := fun n ↦ by
    have hb := hbounds n
    rwa [Real.norm_of_nonneg (div_pos (weightProd_pos_of_pos hu_pos n)
      (weightProd_pos_of_pos hv_pos n)).le] at hb
  have hnot_prod := mt (mutuallySingular_lp_iff_shiftInvariantProduct hp_top hu hv hmu_prod hmu_inv
    hmv_prod hmv_inv hmu0 hmv0).mpr hnot
  rw [shiftInvariantProduct_def, shiftInvariantProduct_def,
    not_mutuallySingular_infinitePi_iff_hellingerProd_pos, hellingerProd_pos_iff_summable]
    at hnot_prod
  let f : ℝ → ℝ := fun t ↦ √(p_dens t); let g : ℝ → ℝ := fun t ↦ √(q_dens t)
  have htend_psi : Tendsto (fun n ↦ dilationHellinger f g (lam n)) atTop (𝓝 1) := by
    have hsum := hnot_prod.2.congr fun n ↦ by
      rw [hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger hu.ne_zero hv.ne_zero
        hp_meas hp_nn hp_int hq_meas hq_nn hq_int n]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum.tendsto_atTop_zero
  have hcont_psi := continuousOn_dilationHellinger (memLp_two_sqrt_of_integrable hp_nn hp_int)
    (memLp_two_sqrt_of_integrable hq_nn hq_int)
  have hcluster_eq_one : ∀ {c : ℝ} {ψ : ℕ → ℕ}, 0 < c → StrictMono ψ →
      Tendsto (lam ∘ ψ) atTop (𝓝 c) → dilationHellinger f g c = 1 := fun hc hψ_mono hψ_tend ↦
    tendsto_nhds_unique
      ((hcont_psi.continuousAt (isOpen_compl_singleton.mem_nhds hc.ne')).tendsto.comp hψ_tend)
      (htend_psi.comp hψ_mono.tendsto_atTop)
  obtain ⟨a, ha_Icc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hlam_Icc
  have ha_pos : 0 < a := hr_pos.trans_le ha_Icc.1
  have hpsi_a : dilationHellinger f g a = 1 := hcluster_eq_one ha_pos hφ_mono hφ_tend
  refine ⟨a, ha_pos, ?_, ((dilationHellinger_eq_one_iff_ae_eq hp_meas hp_nn hp_one hq_meas hq_nn
    hq_one ha_pos.ne').mp hpsi_a).mono fun _ ht ↦ by
      simpa [Module.finrank_self, Real.norm_of_nonneg ha_pos.le] using ht⟩
  by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  choose nxt hnxt_ge hnxt_dist using hfreq
  let idx : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0) (fun _ m ↦ nxt (m + 1)) k
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ hnxt_ge (idx k + 1)
  have hidx_dist : ∀ k, ε ≤ dist (lam (idx k)) a := by
    rintro (_ | k)
    · exact hnxt_dist 0
    · exact hnxt_dist (idx k + 1)
  obtain ⟨b, hb_Icc, θ, hθ_mono, hθ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ hlam_Icc (idx k))
  have hba := eq_of_dilationHellinger_eq_one_real hp_meas hp_nn hp_one hq_meas hq_nn hq_one
    (hr_pos.trans_le hb_Icc.1) ha_pos
    (hcluster_eq_one (hr_pos.trans_le hb_Icc.1) (hidx_mono.comp hθ_mono) hθ_tend) hpsi_a
  have hle_zero : ε ≤ dist b a :=
    ge_of_tendsto (hθ_tend.dist tendsto_const_nhds) (Eventually.of_forall fun j ↦ hidx_dist (θ j))
  rw [hba, dist_self] at hle_zero; linarith

private lemma summable_sq_of_tendsto_and_summable_dilationSelfHellinger
    {p_dens : ℝ → ℝ} (hp_nn : ∀ t, 0 ≤ p_dens t) (hp_one : ∫ t, p_dens t = 1)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_tend : Tendsto r atTop (𝓝 1))
    (hsum : Summable (fun n : ℕ ↦ 1 - dilationSelfHellinger (fun t ↦ √(p_dens t)) (r n))) :
    Summable (fun n : ℕ ↦ (1 - r n) ^ 2) := by
  set f : ℝ → ℝ := fun t ↦ √(p_dens t)
  have hf : MemLp f 2 volume :=
    memLp_two_sqrt_of_integrable hp_nn (integrable_of_integral_eq_one hp_one)
  have hsum_sq : (∫ x, expHalfPos f x ^ 2) + (∫ x, expHalfNeg f x ^ 2) = 1 :=
    (integral_expHalfPos_sq_add_integral_expHalfNeg_sq hf).trans
      ((integral_congr_ae (Eventually.of_forall fun t ↦ Real.sq_sqrt (hp_nn t))).trans hp_one)
  have hnot_both_zero : ¬ expHalfPos f =ᵐ[volume] 0 ∨ ¬ expHalfNeg f =ᵐ[volume] 0 := by
    by_contra hboth; push Not at hboth
    have hz1 : ∫ x, expHalfPos f x ^ 2 = 0 :=
      integral_eq_zero_of_ae (hboth.1.mono fun x hx ↦ by
        change expHalfPos f x ^ 2 = 0; rw [hx, Pi.zero_apply, zero_pow two_ne_zero])
    have hz2 : ∫ x, expHalfNeg f x ^ 2 = 0 :=
      integral_eq_zero_of_ae (hboth.2.mono fun x hx ↦ by
        change expHalfNeg f x ^ 2 = 0; rw [hx, Pi.zero_apply, zero_pow two_ne_zero])
    linarith
  obtain ⟨c, hc_pos, hev_α⟩ : ∃ c > 0, ∀ᶠ α in 𝓝 0,
      c * α ^ 2 ≤ 1 - (autocorr (expHalfPos f) α + autocorr (expHalfNeg f) α) := by
    rcases hnot_both_zero with hne | hne
    · obtain ⟨c, hc, hev⟩ :=
        exists_pos_eventually_mul_sq_le_sq_norm_sub_autocorr (memLp_expHalfPos hf) hne
      exact ⟨c, hc, hev.mono fun α hα ↦ by
        linarith [autocorr_le_sq_norm (memLp_expHalfNeg hf) α, hsum_sq]⟩
    · obtain ⟨c, hc, hev⟩ :=
        exists_pos_eventually_mul_sq_le_sq_norm_sub_autocorr (memLp_expHalfNeg hf) hne
      exact ⟨c, hc, hev.mono fun α hα ↦ by
        linarith [autocorr_le_sq_norm (memLp_expHalfPos hf) α, hsum_sq]⟩
  have hlog_tend : Tendsto (fun n ↦ Real.log (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hr_tend
  have hev_n : ∀ᶠ n in atTop,
      (c / 4) * (1 - r n) ^ 2 ≤ 1 - dilationSelfHellinger f (r n) := by
    filter_upwards [hr_tend.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), hlog_tend.eventually hev_α] with n hnI hαn
    have hsq := mul_self_le_mul_self (by positivity)
      (abs_one_sub_le_abs_log_and_le hnI.1 hnI.2).1
    rw [dilationSelfHellinger_eq_autocorr_add_autocorr hf (hr_pos n)]
    nlinarith [sq_abs (1 - r n), sq_abs (Real.log (r n))]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_n
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (((summable_nat_add_iff N).mpr hsum).mul_left (4 / c))
  calc (1 - r (k + N)) ^ 2 = (4 / c) * ((c / 4) * (1 - r (k + N)) ^ 2) := by
        field_simp [hc_pos.ne']
    _ ≤ (4 / c) * (1 - dilationSelfHellinger f (r (k + N))) :=
        mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)) (by positivity)

/-- **Theorem `gauss2` (1ii)** (`arXiv:2312.13920v1`, line 884): non-orthogonality with
$q(t) = a p(a t)$ a.e. ($a > 0$) implies
$\sum_{n = 1}^\infty (1 - a^{-1} (u_0 \cdots u_n) / (v_0 \cdots v_n))^2 < \infty$. -/
theorem summable_sq_one_sub_of_not_mutuallySingular
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t))
    (hnot : ¬ (m_u ⟂ₘ m_v)) :
    Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, hp_one⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨_, hq_int, _⟩ := integrable_and_one_of_map_eq_withDensity hq_meas hq_nn hmv0
  obtain ⟨a', ha'_pos, hlam_tend, hq_ae'⟩ :=
    exists_pos_tendsto_and_ae_eq_of_not_mutuallySingular hp_top hu hv hu_pos hv_pos
      hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 hnot
  obtain rfl : a' = a :=
    eq_of_ae_eq_mul_comp_mul_real hp_meas hp_nn hp_one ha'_pos ha (hq_ae'.symm.trans hq_ae)
  have hr_tend : Tendsto (fun n : ℕ ↦ a'⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1)))
      atTop (𝓝 1) := by
    simpa [inv_mul_cancel₀ ha'_pos.ne'] using
      ((tendsto_add_atTop_iff_nat 1).mpr hlam_tend).const_mul a'⁻¹
  have hnot_prod := mt (mutuallySingular_lp_iff_shiftInvariantProduct hp_top hu hv hmu_prod hmu_inv
    hmv_prod hmv_inv hmu0 hmv0).mpr hnot
  rw [shiftInvariantProduct_def, shiftInvariantProduct_def,
    not_mutuallySingular_infinitePi_iff_hellingerProd_pos, hellingerProd_pos_iff_summable_succ]
    at hnot_prod
  refine summable_sq_of_tendsto_and_summable_dilationSelfHellinger hp_nn hp_one
    (fun n ↦ mul_pos (inv_pos.mpr ha'_pos)
      (div_pos (weightProd_pos_of_pos hu_pos _) (weightProd_pos_of_pos hv_pos _)))
    hr_tend (hnot_prod.2.congr fun n ↦ ?_)
  rw [hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger hu.ne_zero hv.ne_zero
      hp_meas hp_nn hp_int hq_meas hq_nn hq_int (n + 1),
    dilationHellinger_eq_dilationSelfHellinger_of_ae_eq ha'_pos
      (div_pos (weightProd_pos_of_pos hu_pos _) (weightProd_pos_of_pos hv_pos _)) hq_ae']

/-- **Theorem `gauss2` (1)** combined (`arXiv:2312.13920v1`, lines 879–885). -/
theorem not_mutuallySingular_imp_tendsto_ae_eq_and_summable_sq
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    (hnot : ¬ (m_u ⟂ₘ m_v)) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n ↦ weightProd u n / weightProd v n) atTop (𝓝 a) ∧
      (q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) ∧
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  obtain ⟨a, ha, htend, hae⟩ := exists_pos_tendsto_and_ae_eq_of_not_mutuallySingular hp_top hu hv
    hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 hnot
  exact ⟨a, ha, htend, hae, summable_sq_one_sub_of_not_mutuallySingular hp_top hu hv hu_pos hv_pos
    hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hae hnot⟩

/-- `≪ volume` form of **Theorem `gauss2` (1)** (`arXiv:2312.13920v1`, lines 877–885, used directly
in Corollary `bien`, lines 899–905). -/
theorem not_mutuallySingular_imp_tendsto_and_summable_sq_of_ac
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    (hmu_ac : m_u.map (fun x ↦ x 0) ≪ (volume : Measure ℝ))
    (hmv_ac : m_v.map (fun x ↦ x 0) ≪ (volume : Measure ℝ)) (hnot : ¬ (m_u ⟂ₘ m_v)) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun n ↦ weightProd u n / weightProd v n) atTop (𝓝 a) ∧
      m_v.map (fun x ↦ x 0) = (m_u.map (fun x ↦ x 0)).map (fun t ↦ a⁻¹ * t) ∧
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  have _ : IsProbabilityMeasure (m_u.map (fun x ↦ x 0)) := isProb_map_coord0
  have _ : IsProbabilityMeasure (m_v.map (fun x ↦ x 0)) := isProb_map_coord0
  obtain ⟨p_dens, hp_meas, hp_nn, _, hp_one, hmu0⟩ :=
    exists_nonneg_measurable_withDensity_of_ac (m_u.map (fun x ↦ x 0)) hmu_ac
  obtain ⟨q_dens, hq_meas, hq_nn, _, hq_one, hmv0⟩ :=
    exists_nonneg_measurable_withDensity_of_ac (m_v.map (fun x ↦ x 0)) hmv_ac
  obtain ⟨a, ha, htend, hae, hsum⟩ := not_mutuallySingular_imp_tendsto_ae_eq_and_summable_sq hp_top
    hu hv hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 hnot
  have hpsi_a := (dilationHellinger_eq_one_iff_ae_eq hp_meas hp_nn hp_one hq_meas hq_nn hq_one
    ha.ne').mpr (hae.mono fun _ ht ↦ by
      simpa [Module.finrank_self, Real.norm_of_nonneg ha.le] using ht)
  have hmap := ((dilationHellinger_eq_one_iff_map_eq hp_meas hp_nn hp_one hq_meas hq_nn hq_one
    ha.ne').mp hpsi_a).symm
  exact ⟨a, ha, htend, by rwa [← hmu0, ← hmv0] at hmap, hsum⟩

private lemma eventually_sq_norm_sub_autocorr_le_mul_sq {h : ℝ → ℝ} (hh : MemW12Real h) :
    ∃ C > 0, ∀ᶠ α in 𝓝 0, (∫ x, h x ^ 2) - autocorr h α ≤ C * α ^ 2 := by
  by_cases hne : h =ᵐ[volume] 0
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun α ↦ ?_⟩
    have hz : ∫ x, h x ^ 2 = 0 :=
      integral_eq_zero_of_ae (hne.mono fun x hx ↦ by
        change h x ^ 2 = 0; rw [hx, Pi.zero_apply, zero_pow two_ne_zero])
    rw [autocorr_congr_ae hne, hz]
    simp [autocorr_def, sq_nonneg]
  · obtain ⟨c, hc_pos, heq⟩ := exists_pos_isEquivalent_sq_norm_sub_autocorr hh hne
    refine ⟨2 * c, by positivity, (Asymptotics.isLittleO_iff.mp heq zero_lt_one).mono fun α hα ↦ ?_⟩
    simp only [Pi.sub_apply] at hα
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc_pos.le (sq_nonneg α)), abs_le] at hα
    linarith [hα.2]

private lemma not_mutuallySingular_iff_dilationSelfHellinger_kakutani
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) :
    (∀ n, 0 ≤ 1 - dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
    (¬ (m_u ⟂ₘ m_v) ↔
      (∀ n, 0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
          (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n ↦ 1 - dilationSelfHellinger (fun t ↦ √(p_dens t))
          (a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))))) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨_, hq_int, _⟩ := integrable_and_one_of_map_eq_withDensity hq_meas hq_nn hmv0
  have haff : ∀ n,
      hellingerAffinity
          (shiftInvariantFactor u
            ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))) n)
          (shiftInvariantFactor v
            ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))) n) =
        dilationSelfHellinger (fun t ↦ √(p_dens t)) (a⁻¹ * (weightProd u n / weightProd v n)) :=
    fun n ↦ by
      rw [hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger hu.ne_zero hv.ne_zero
          hp_meas hp_nn hp_int hq_meas hq_nn hq_int n,
        dilationHellinger_eq_dilationSelfHellinger_of_ae_eq ha
          (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n)) hq_ae]
  refine ⟨fun n ↦ by rw [← haff n]; exact sub_nonneg.mpr (hellingerAffinity_le_one _ _), ?_⟩
  rw [mutuallySingular_lp_iff_shiftInvariantProduct hp_top hu hv hmu_prod hmu_inv hmv_prod
      hmv_inv hmu0 hmv0,
    shiftInvariantProduct_def, shiftInvariantProduct_def,
    not_mutuallySingular_infinitePi_iff_hellingerProd_pos, hellingerProd_pos_iff_summable_succ]
  simp_rw [haff]

/-- Factorwise non-singularity equivalence: under $q(t) = a p(a t)$ a.e. ($a > 0$), the $n$-th
coordinate marginals of $m_{\pmb u}$ and $m_{\pmb v}$ are non-singular iff
`0 < dilationSelfHellinger (fun t ↦ √(p_dens t)) (a⁻¹ * (weightProd u n / weightProd v n))`. -/
theorem not_mutuallySingular_map_apply_iff_dilationSelfHellinger_pos
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) (n : ℕ) :
    ¬ (m_u.map (fun x ↦ x n) ⟂ₘ m_v.map (fun x ↦ x n)) ↔
      0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n)) := by
  have := hmu_inv.isProbabilityMeasure; have := hmv_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨_, hq_int, _⟩ := integrable_and_one_of_map_eq_withDensity hq_meas hq_nn hmv0
  rw [map_apply_eq_shiftInvariantFactor hp_top hu hmu_prod hmu_inv n,
    map_apply_eq_shiftInvariantFactor hp_top hv hmv_prod hmv_inv n, hmu0, hmv0,
    ← hellingerAffinity_eq_zero_iff]
  let μ_p := (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))
  let μ_q := (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t))
  have hnn := hellingerAffinity_nonneg (shiftInvariantFactor u μ_p n)
    (shiftInvariantFactor v μ_q n)
  rw [hellingerAffinity_shiftInvariantFactor_eq_dilationHellinger hu.ne_zero hv.ne_zero
      hp_meas hp_nn hp_int hq_meas hq_nn hq_int n,
    dilationHellinger_eq_dilationSelfHellinger_of_ae_eq ha
      (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n)) hq_ae] at hnn ⊢
  exact ⟨fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne), fun hpos ↦ hpos.ne'⟩

/-- Shared $W^{1,2}(\mathbb{R})$ quadratic-summability engine for Theorem `gauss2` (2) and
Remark 3. -/
theorem not_mutuallySingular_iff_summable_sq_of_memW12Real
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t))
    (hw_pos : MemW12Real (expHalfPos (fun t ↦ √(p_dens t))))
    (hw_neg : MemW12Real (expHalfNeg (fun t ↦ √(p_dens t)))) :
    ¬ (m_u ⟂ₘ m_v) ↔
      (∀ n : ℕ, 0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, hp_one⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨hnn_theta, hkak⟩ := not_mutuallySingular_iff_dilationSelfHellinger_kakutani hp_top hu hv
    hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hq_ae
  set f : ℝ → ℝ := fun t ↦ √(p_dens t)
  have hf : MemLp f 2 volume := memLp_two_sqrt_of_integrable hp_nn hp_int
  let r : ℕ → ℝ := fun n ↦ a⁻¹ * (weightProd u n / weightProd v n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos (inv_pos.mpr ha)
    (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n))
  refine ⟨fun hnot ↦ ⟨(hkak.mp hnot).1,
    summable_sq_one_sub_of_not_mutuallySingular hp_top hu hv hu_pos hv_pos hmu_prod hmu_inv
      hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hq_ae hnot⟩,
    fun ⟨hpos_all, hsum_sq⟩ ↦ hkak.mpr ⟨hpos_all, ?_⟩⟩
  have habs_zero : Tendsto (fun n ↦ ‖1 - r (n + 1)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsum_sq.tendsto_atTop_zero
  have hr_tend : Tendsto (fun n ↦ r (n + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr habs_zero)
  have htot_sq : (∫ x, expHalfPos f x ^ 2) + (∫ x, expHalfNeg f x ^ 2) = 1 :=
    (integral_expHalfPos_sq_add_integral_expHalfNeg_sq hf).trans
      ((integral_congr_ae (Eventually.of_forall fun t ↦ Real.sq_sqrt (hp_nn t))).trans hp_one)
  obtain ⟨C₁, hC₁_pos, hev₁⟩ := eventually_sq_norm_sub_autocorr_le_mul_sq hw_pos
  obtain ⟨C₂, hC₂_pos, hev₂⟩ := eventually_sq_norm_sub_autocorr_le_mul_sq hw_neg
  have hlog_tend : Tendsto (fun n ↦ Real.log (r (n + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hr_tend
  have hev_ub : ∀ᶠ n in atTop,
      1 - dilationSelfHellinger f (r (n + 1)) ≤ (4 * (C₁ + C₂)) * (1 - r (n + 1)) ^ 2 := by
    filter_upwards [hr_tend.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2)),
      hlog_tend.eventually (hev₁.and hev₂)] with n hnI ⟨hα₁, hα₂⟩
    have hsq := mul_self_le_mul_self (abs_nonneg _)
      (abs_one_sub_le_abs_log_and_le hnI.1 hnI.2).2
    rw [dilationSelfHellinger_eq_autocorr_add_autocorr hf (hr_pos (n + 1))]
    nlinarith [sq_abs (1 - r (n + 1)), sq_abs (Real.log (r (n + 1))), htot_sq]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_ub
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun k ↦ hnn_theta (k + N + 1))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (((summable_nat_add_iff N).mpr hsum_sq).mul_left (4 * (C₁ + C₂)))

/-- **Theorem `gauss2` (2), sharp characterization** (`arXiv:2312.13920v1`, line 887). -/
theorem not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {S : Finset ℝ} (hcont : ContinuousOn (fun t ↦ √(p_dens t)) ({0} : Set ℝ)ᶜ)
    (hC1 : ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume)
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) :
    ¬ (m_u ⟂ₘ m_v) ↔
      (∀ n : ℕ, 0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  have hf := memLp_two_sqrt_of_integrable hp_nn hp_int
  exact not_mutuallySingular_iff_summable_sq_of_memW12Real hp_top hu hv hu_pos hv_pos hmu_prod
    hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hq_ae
    (memW12Real_expHalfPos_of_continuousOn_compl_zero hf hcont hC1 htd)
    (memW12Real_expHalfNeg_of_continuousOn_compl_zero hf hcont hC1 htd)

/-- **Theorem `gauss2` (2)** for densities positive almost everywhere on $\mathbb{R}$. -/
theorem not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero_of_ae_pos
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {S : Finset ℝ} (hcont : ContinuousOn (fun t ↦ √(p_dens t)) ({0} : Set ℝ)ᶜ)
    (hC1 : ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume)
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t))
    (hp_pos : ∀ᵐ t ∂volume, 0 < p_dens t) :
    ¬ (m_u ⟂ₘ m_v) ↔
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  rw [not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero hp_top hu hv hu_pos hv_pos
    hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 hcont hC1 htd ha hq_ae]
  exact and_iff_right fun n ↦ dilationSelfHellinger_pos_of_ae_pos hp_nn hp_int hp_pos
    (mul_pos (inv_pos.mpr ha)
      (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n)))

/-- Equivalence of essential continuity on $\mathbb{R} \setminus \{0\}$ between `p_dens ≥ 0` and
`fun t ↦ √(p_dens t)`. -/
theorem exists_continuousOn_compl_zero_ae_eq_sqrt_iff {p_dens : ℝ → ℝ}
    (hp_nn : ∀ t, 0 ≤ p_dens t) :
    (∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] p_dens) ↔
      (∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] fun t ↦ √(p_dens t)) :=
  ⟨fun ⟨w, hw_cont, hw_ae⟩ ↦ ⟨fun t ↦ √(w t), Real.continuous_sqrt.comp_continuousOn hw_cont,
      hw_ae.mono fun _ ht ↦ congrArg Real.sqrt ht⟩,
    fun ⟨w, hw_cont, hw_ae⟩ ↦ ⟨fun t ↦ w t ^ 2, hw_cont.pow 2,
      hw_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht, Real.sq_sqrt (hp_nn t)]⟩⟩

/-- Sufficient condition for a non-removable discontinuity on $\mathbb{R} \setminus \{0\}$: distinct
finite left and right limits at some $x_0 \neq 0$. -/
theorem not_exists_continuousOn_compl_zero_ae_eq_of_jump {p_dens : ℝ → ℝ} {x₀ l r : ℝ}
    (hx₀ : x₀ ≠ 0) (hl : Tendsto p_dens (𝓝[<] x₀) (𝓝 l))
    (hr : Tendsto p_dens (𝓝[>] x₀) (𝓝 r)) (hlr : l ≠ r) :
    ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] p_dens := by
  rintro ⟨w, hw_cont, hw_ae⟩
  have hw_at := hw_cont.continuousAt (isOpen_compl_singleton.mem_nhds hx₀)
  have hzero_ae : volume {t : ℝ | w t ≠ p_dens t} = 0 := ae_iff.mp hw_ae
  have hlim : ∀ {c : ℝ} {s : Set ℝ}, Tendsto p_dens (𝓝[s] x₀) (𝓝 c) →
      (∀ t ∈ 𝓝[s] x₀, ∃ a b, a < b ∧ Ioo a b ⊆ t) → w x₀ = c := fun {c s} hc hIoo ↦ by
    by_contra hne
    have hev := ((hw_at.tendsto.mono_left nhdsWithin_le_nhds).sub hc).eventually
      (Metric.ball_mem_nhds (w x₀ - c) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))))
    obtain ⟨a, b, hab, hsub0⟩ := hIoo _ hev
    have hsub_ne : Ioo a b ⊆ {t : ℝ | w t ≠ p_dens t} := fun t ht heq ↦ by
      have hm : dist (w t - p_dens t) (w x₀ - c) < |w x₀ - c| / 2 := hsub0 ht
      rw [Real.dist_eq, heq, sub_self, zero_sub, abs_neg] at hm
      linarith [abs_nonneg (w x₀ - c)]
    have hnull : volume (Ioo a b) = 0 := measure_mono_null hsub_ne hzero_ae
    rw [Real.volume_Ioo] at hnull; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull
  have hwl : w x₀ = l := hlim hl fun _ ht ↦
    let ⟨b, hb, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht; ⟨b, x₀, hb, h⟩
  have hwr : w x₀ = r := hlim hr fun _ ht ↦
    let ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht; ⟨x₀, b, hb, h⟩
  exact hlr (hwl.symm.trans hwr)

/-- **Theorem `gauss2` (3), sharp characterization** (`arXiv:2312.13920v1`, lines 890–893). -/
theorem not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {S : Finset ℝ} (hC1 : ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume)
    (hdisc : ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] p_dens)
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) :
    ¬ (m_u ⟂ₘ m_v) ↔
      (∀ n : ℕ, 0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n : ℕ ↦ |1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, hp_one⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  obtain ⟨hnn_theta, hkak⟩ := not_mutuallySingular_iff_dilationSelfHellinger_kakutani hp_top hu hv
    hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hq_ae
  set f : ℝ → ℝ := fun t ↦ √(p_dens t)
  have hf : MemLp f 2 volume := memLp_two_sqrt_of_integrable hp_nn hp_int
  have hdisc_f := mt (exists_continuousOn_compl_zero_ae_eq_sqrt_iff hp_nn).mpr hdisc
  obtain ⟨S₁, hC1₁, hd₁⟩ := exists_contDiffOn_compl_finset_expHalfPos hf hC1 htd
  obtain ⟨S₂, hC1₂, hd₂⟩ := exists_contDiffOn_compl_finset_expHalfNeg hf hC1 htd
  obtain ⟨l₁, r₁, hl₁, hr₁⟩ := exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset hC1₁ hd₁
  obtain ⟨l₂, r₂, hl₂, hr₂⟩ := exists_tendsto_nhdsLT_and_nhdsGT_of_contDiffOn_compl_finset hC1₂ hd₂
  have hdw₁ := hasDerivWithinAt_autocorr_Ici_zero (memLp_expHalfPos hf) hC1₁ hd₁ hl₁ hr₁
  have hdw₂ := hasDerivWithinAt_autocorr_Ici_zero (memLp_expHalfNeg hf) hC1₂ hd₂ hl₂ hr₂
  set d₁ : ℝ := -(1 / 2) * ∑ u ∈ S₁, (r₁ u - l₁ u) ^ 2
  set d₂ : ℝ := -(1 / 2) * ∑ u ∈ S₂, (r₂ u - l₂ u) ^ 2
  have hd₁_le : d₁ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd₂_le : d₂ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD_pos : 0 < -(d₁ + d₂) := by
    rcases not_exists_continuous_ae_eq_expHalfPos_or_expHalfNeg hdisc_f with hnc₁ | hnc₂
    · have hlt := (derivWithin_autocorr_zero_of_not_exists_continuous_ae_eq
        (memLp_expHalfPos hf) hC1₁ hd₁ hnc₁).2.2.1
      rw [hdw₁.derivWithin (uniqueDiffWithinAt_Ici 0)] at hlt; linarith
    · have hlt := (derivWithin_autocorr_zero_of_not_exists_continuous_ae_eq
        (memLp_expHalfNeg hf) hC1₂ hd₂ hnc₂).2.2.1
      rw [hdw₂.derivWithin (uniqueDiffWithinAt_Ici 0)] at hlt; linarith
  set D : ℝ := -(d₁ + d₂)
  set φ : ℝ → ℝ := fun α ↦ 1 - (autocorr (expHalfPos f) α + autocorr (expHalfNeg f) α)
  have htot_sq : (∫ x, expHalfPos f x ^ 2) + (∫ x, expHalfNeg f x ^ 2) = 1 :=
    (integral_expHalfPos_sq_add_integral_expHalfNeg_sq hf).trans
      ((integral_congr_ae (Eventually.of_forall fun t ↦ Real.sq_sqrt (hp_nn t))).trans hp_one)
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [autocorr_zero, autocorr_zero, htot_sq, sub_self]
  have hφ_abs : ∀ α, φ |α| = φ α := fun α ↦ by
    rcases le_or_gt 0 α with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0]; simp [φ]
  have hφ_deriv : HasDerivWithinAt φ D (Ici 0) 0 :=
    ((hasDerivWithinAt_const 0 (Ici (0 : ℝ)) (1 : ℝ)).sub (hdw₁.add hdw₂)).congr_deriv
      (by dsimp [D]; ring)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    Asymptotics.isLittleO_iff.mp hφ_deriv.hasFDerivWithinAt.isLittleO (half_pos hD_pos)
  let r : ℕ → ℝ := fun n ↦ a⁻¹ * (weightProd u n / weightProd v n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos (inv_pos.mpr ha)
    (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n))
  have hlin_of_tend : Tendsto (fun n ↦ r (n + 1)) atTop (𝓝 1) →
      ∀ᶠ n in atTop,
        (D / 4) * |1 - r (n + 1)| ≤ 1 - dilationSelfHellinger f (r (n + 1)) ∧
          1 - dilationSelfHellinger f (r (n + 1)) ≤ (3 * D) * |1 - r (n + 1)| := fun hrt ↦ by
    have hlog_t : Tendsto (fun n ↦ Real.log (r (n + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hrt
    filter_upwards [hrt.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2)),
      hlog_t.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with n hnI hlog_b
    have hm := hball (y := |Real.log (r (n + 1))|)
      (by simpa [Real.dist_eq, abs_abs] using hlog_b) (abs_nonneg _)
    simp only [hφ0, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_abs, hφ_abs] at hm
    rw [abs_le] at hm
    obtain ⟨hlog_lb, hlog_ub⟩ := abs_one_sub_le_abs_log_and_le hnI.1 hnI.2
    rw [dilationSelfHellinger_eq_autocorr_add_autocorr hf (hr_pos (n + 1))]
    dsimp [φ] at hm; exact ⟨by nlinarith, by nlinarith⟩
  constructor
  · intro hnot
    obtain ⟨hpos_all, hsum_theta⟩ := hkak.mp hnot
    refine ⟨hpos_all, ?_⟩
    obtain ⟨a', ha'_pos, hlam_tend, hq_ae'⟩ := exists_pos_tendsto_and_ae_eq_of_not_mutuallySingular
      hp_top hu hv hu_pos hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn
      hmu0 hmv0 hnot
    obtain rfl : a' = a :=
      eq_of_ae_eq_mul_comp_mul_real hp_meas hp_nn hp_one ha'_pos ha (hq_ae'.symm.trans hq_ae)
    have hrt : Tendsto (fun n ↦ r (n + 1)) atTop (𝓝 1) := by
      simpa [r, inv_mul_cancel₀ ha'_pos.ne'] using
        ((tendsto_add_atTop_iff_nat 1).mpr hlam_tend).const_mul a'⁻¹
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlin_of_tend hrt)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum_theta).mul_left (4 / D))
    calc |1 - r (k + N + 1)| = (4 / D) * ((D / 4) * |1 - r (k + N + 1)|) := by
          field_simp [hD_pos.ne']
      _ ≤ (4 / D) * (1 - dilationSelfHellinger f (r (k + N + 1))) :=
          mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)).1 (by positivity)
  · rintro ⟨hpos_all, hsum_abs⟩
    refine hkak.mpr ⟨hpos_all, ?_⟩
    have hrt : Tendsto (fun n ↦ r (n + 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n ↦ ‖1 - r (n + 1)‖) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using hsum_abs.tendsto_atTop_zero
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_zero_iff_norm_tendsto_zero.mpr hsub)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlin_of_tend hrt)
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun k ↦ hnn_theta (k + N + 1))
      (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2)
      (((summable_nat_add_iff N).mpr hsum_abs).mul_left (3 * D))

/-- **Theorem `gauss2` (3)** for densities positive on $(0, \delta)$ or $(-\delta, 0)$. -/
theorem not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero_of_ae_pos_Ioo
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {S : Finset ℝ} (hC1 : ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ)
    (htd : MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume)
    (hdisc : ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] p_dens)
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t))
    {δ : ℝ} (hδ : 0 < δ)
    (hp_pos : (∀ᵐ t ∂volume.restrict (Ioo 0 δ), 0 < p_dens t) ∨
      (∀ᵐ t ∂volume.restrict (Ioo (-δ) 0), 0 < p_dens t)) :
    ¬ (m_u ⟂ₘ m_v) ↔
      Summable (fun n : ℕ ↦ |1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  rw [not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero hp_top hu hv hu_pos
    hv_pos hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 hC1 htd hdisc
    ha hq_ae]
  exact and_iff_right fun n ↦ dilationSelfHellinger_pos_of_ae_pos_Ioo hp_nn hp_int hδ hp_pos
    (mul_pos (inv_pos.mpr ha)
      (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n)))

/-! ### 2. Remarks 2 and 3: Uniform Interval Marginals and Distributional Derivatives -/

/-- The uniform probability density $(\beta_0 - \alpha_0)^{-1} \mathbf{1}_{[\alpha_0, \beta_0]}$
on a bounded interval $[\alpha_0, \beta_0] \subset \mathbb{R}$. -/
@[expose] def uniformIntervalDensity (α₀ β₀ : ℝ) (t : ℝ) : ℝ :=
  (β₀ - α₀)⁻¹ * (Icc α₀ β₀).indicator 1 t

/-- Unfolding formula for `uniformIntervalDensity`. -/
theorem uniformIntervalDensity_def (α₀ β₀ t : ℝ) :
    uniformIntervalDensity α₀ β₀ t = (β₀ - α₀)⁻¹ * (Icc α₀ β₀).indicator 1 t := rfl

private lemma measurable_uniformIntervalDensity (α₀ β₀ : ℝ) :
    Measurable (uniformIntervalDensity α₀ β₀) :=
  measurable_const.mul (measurable_const.indicator measurableSet_Icc)

private lemma nonneg_uniformIntervalDensity {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (t : ℝ) :
    0 ≤ uniformIntervalDensity α₀ β₀ t :=
  mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hαβ).le)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) t)

private lemma integral_uniformIntervalDensity {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) :
    ∫ t : ℝ, uniformIntervalDensity α₀ β₀ t = 1 := by
  unfold uniformIntervalDensity
  rw [MeasureTheory.integral_const_mul, integral_indicator measurableSet_Icc]
  simp_rw [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_pos.mpr hαβ).le, inv_mul_cancel₀ (sub_pos.mpr hαβ).ne']

private lemma uniformIntervalDensity_regularity {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) :
    ContDiffOn ℝ 1 (fun t ↦ √(uniformIntervalDensity α₀ β₀ t)) (({α₀, β₀} : Finset ℝ) : Set ℝ)ᶜ ∧
    MemLp (fun t ↦ t * deriv (fun s ↦ √(uniformIntervalDensity α₀ β₀ s)) t) 2 volume ∧
    ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧ w =ᵐ[volume] uniformIntervalDensity α₀ β₀ := by
  set S : Finset ℝ := {α₀, β₀}
  set f : ℝ → ℝ := fun t ↦ √(uniformIntervalDensity α₀ β₀ t)
  have hloc : ∀ t ∈ (S : Set ℝ)ᶜ, ∃ c : ℝ, f =ᶠ[𝓝 t] fun _ ↦ c := fun t ht ↦ by
    have htα : t ≠ α₀ := fun h ↦ ht (by simp [S, h])
    have htβ : t ≠ β₀ := fun h ↦ ht (by simp [S, h])
    by_cases hmem : t ∈ Ioo α₀ β₀
    · exact ⟨√((β₀ - α₀)⁻¹), Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun s hs ↦ by
        simp [f, uniformIntervalDensity, Ioo_subset_Icc_self hs]⟩
    · have hout : t ∈ (Icc α₀ β₀)ᶜ := fun h ↦ hmem ⟨h.1.lt_of_ne htα.symm, h.2.lt_of_ne htβ⟩
      exact ⟨0, Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds hout) fun s hs ↦ by
        simp [f, uniformIntervalDensity, indicator_of_notMem hs]⟩
  have hC1 : ContDiffOn ℝ 1 f (S : Set ℝ)ᶜ := fun t ht ↦ by
    obtain ⟨c, hc⟩ := hloc t ht
    exact ((contDiffAt_const (c := c)).congr_of_eventuallyEq hc).contDiffWithinAt
  have htd : MemLp (fun t ↦ t * deriv f t) 2 volume := by
    refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_
    filter_upwards [compl_mem_ae_iff.mpr (S.finite_toSet.measure_zero volume)] with t ht
    obtain ⟨c, hc⟩ := hloc t ht
    rw [Pi.zero_apply, hc.deriv_eq, deriv_const, mul_zero]
  have hdisc : ¬ ∃ w : ℝ → ℝ, ContinuousOn w ({0} : Set ℝ)ᶜ ∧
      w =ᵐ[volume] uniformIntervalDensity α₀ β₀ := by
    have hinv_ne : (β₀ - α₀)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hαβ).ne'
    by_cases hβ0 : β₀ ≠ 0
    · refine not_exists_continuousOn_compl_zero_ae_eq_of_jump hβ0 (l := (β₀ - α₀)⁻¹) (r := 0)
        ?_ ?_ hinv_ne
      · refine tendsto_const_nhds.congr' <| Eventually.mono (Ioo_mem_nhdsLT hαβ) fun s hs ↦ ?_
        simp [uniformIntervalDensity, Ioo_subset_Icc_self hs]
      · refine tendsto_const_nhds.congr' <|
          Eventually.mono self_mem_nhdsWithin fun s (hs : β₀ < s) ↦ ?_
        simp [uniformIntervalDensity, indicator_of_notMem (fun h : s ∈ Icc α₀ β₀ ↦ hs.not_ge h.2)]
    · push Not at hβ0
      have hα0 : α₀ ≠ 0 := by linarith
      refine not_exists_continuousOn_compl_zero_ae_eq_of_jump hα0 (l := 0) (r := (β₀ - α₀)⁻¹)
        ?_ ?_ hinv_ne.symm
      · refine tendsto_const_nhds.congr' <|
          Eventually.mono self_mem_nhdsWithin fun s (hs : s < α₀) ↦ ?_
        simp [uniformIntervalDensity, indicator_of_notMem (fun h : s ∈ Icc α₀ β₀ ↦ hs.not_ge h.1)]
      · refine tendsto_const_nhds.congr' <| Eventually.mono (Ioo_mem_nhdsGT hαβ) fun s hs ↦ ?_
        simp [uniformIntervalDensity, Ioo_subset_Icc_self hs]
  exact ⟨hC1, htd, hdisc⟩

/-- **Remark 2 (sharp characterization)** (`arXiv:2312.13920v1`, lines 1128–1129): for uniform
distributions on $[\alpha_0, \beta_0]$ and $a^{-1} [\alpha_0, \beta_0]$ ($\alpha_0 < \beta_0$,
$a > 0$), non-orthogonality is equivalent to factorwise positivity together with
$\sum_{n = 1}^\infty |1 - a^{-1} (u_0 \cdots u_n) / (v_0 \cdots v_n)| < \infty$. -/
theorem not_mutuallySingular_iff_summable_abs_of_uniformInterval
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {α₀ β₀ a : ℝ} (hαβ : α₀ < β₀) (ha : 0 < a)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (uniformIntervalDensity α₀ β₀ t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (uniformIntervalDensity (a⁻¹ * α₀) (a⁻¹ * β₀) t))) :
    ¬ (m_u ⟂ₘ m_v) ↔
      (∀ n : ℕ, 0 < dilationSelfHellinger (fun t ↦ √(uniformIntervalDensity α₀ β₀ t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n : ℕ ↦ |1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) := by
  have hαβ' : a⁻¹ * α₀ < a⁻¹ * β₀ := mul_lt_mul_of_pos_left hαβ (inv_pos.mpr ha)
  obtain ⟨hC1, htd, hdisc⟩ := uniformIntervalDensity_regularity hαβ
  have hq_ae : uniformIntervalDensity (a⁻¹ * α₀) (a⁻¹ * β₀) =ᵐ[volume]
      fun t ↦ a * uniformIntervalDensity α₀ β₀ (a * t) := Eventually.of_forall fun t ↦ by
    have hmem : t ∈ Icc (a⁻¹ * α₀) (a⁻¹ * β₀) ↔ a * t ∈ Icc α₀ β₀ := by
      simp only [mem_Icc, inv_mul_le_iff₀ ha, le_inv_mul_iff₀ ha]
    have hfac : (a⁻¹ * β₀ - a⁻¹ * α₀)⁻¹ = a * (β₀ - α₀)⁻¹ := by
      rw [← mul_sub, mul_inv, inv_inv]
    by_cases ht : t ∈ Icc (a⁻¹ * α₀) (a⁻¹ * β₀)
    · simp [uniformIntervalDensity, ht, hmem.mp ht, hfac]
    · simp [uniformIntervalDensity, ht, mt hmem.mpr ht]
  exact not_mutuallySingular_iff_summable_abs_of_not_continuousOn_compl_zero hp_top hu hv hu_pos
    hv_pos hmu_prod hmu_inv hmv_prod hmv_inv (measurable_uniformIntervalDensity α₀ β₀)
    (nonneg_uniformIntervalDensity hαβ) (measurable_uniformIntervalDensity _ _)
    (nonneg_uniformIntervalDensity hαβ') hmu0 hmv0 hC1 htd hdisc ha hq_ae

/-- **Remark 2 (unconditional when $0 \in [\alpha_0, \beta_0]$)** (`arXiv:2312.13920v1`, lines
1128–1129): if $0 \in [\alpha_0, \beta_0]$ with $\alpha_0 < \beta_0$, factorwise positivity holds
automatically and $m_{\pmb u} \not\perp m_{\pmb v}$ is equivalent solely to
$\sum_{n = 1}^\infty |1 - a^{-1} (u_0 \cdots u_n) / (v_0 \cdots v_n)| < \infty$. -/
theorem not_mutuallySingular_iff_summable_abs_of_uniformInterval_of_zero_mem
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {α₀ β₀ a : ℝ} (hαβ : α₀ < β₀) (h0 : (0 : ℝ) ∈ Icc α₀ β₀) (ha : 0 < a)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (uniformIntervalDensity α₀ β₀ t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (uniformIntervalDensity (a⁻¹ * α₀) (a⁻¹ * β₀) t))) :
    ¬ (m_u ⟂ₘ m_v) ↔
      Summable (fun n : ℕ ↦ |1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) := by
  have hp_int := integrable_of_integral_eq_one (integral_uniformIntervalDensity hαβ)
  rw [not_mutuallySingular_iff_summable_abs_of_uniformInterval hp_top hu hv hu_pos hv_pos hmu_prod
    hmu_inv hmv_prod hmv_inv hαβ ha hmu0 hmv0]
  refine and_iff_right fun n ↦ ?_
  have hr : 0 < a⁻¹ * (weightProd u n / weightProd v n) := mul_pos (inv_pos.mpr ha)
    (div_pos (weightProd_pos_of_pos hu_pos n) (weightProd_pos_of_pos hv_pos n))
  by_cases hβ : 0 < β₀
  · refine dilationSelfHellinger_pos_of_ae_pos_Ioo (nonneg_uniformIntervalDensity hαβ) hp_int hβ
      (Or.inl ?_) hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmem : t ∈ Icc α₀ β₀ := ⟨h0.1.trans ht.1.le, ht.2.le⟩
    simp [uniformIntervalDensity, hmem, inv_pos.mpr (sub_pos.mpr hαβ)]
  · have hα_neg : 0 < -α₀ := by linarith [h0.2]
    refine dilationSelfHellinger_pos_of_ae_pos_Ioo (nonneg_uniformIntervalDensity hαβ) hp_int
      hα_neg (Or.inr ?_) hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmem : t ∈ Icc α₀ β₀ := ⟨by linarith [ht.1], ht.2.le.trans h0.2⟩
    simp [uniformIntervalDensity, hmem, inv_pos.mpr (sub_pos.mpr hαβ)]

/-- **Remark 3 (distributional-derivative version of Theorem `gauss2` (2))**
(`arXiv:2312.13920v1`, lines 1131–1141): if $f = \sqrt{\mathtt{p}}$ admits weak derivatives
`f'_pos` on $(0, \infty)$ and `f'_neg` on $(-\infty, 0)$ with $t f'_{\mathrm{pos}}(t) \in
L^2((0, \infty))$ and $t f'_{\mathrm{neg}}(t) \in L^2((-\infty, 0))$, then
$m_{\pmb u} \not\perp m_{\pmb v}$ iff factorwise positivity holds and
$\sum_{n = 1}^\infty (1 - a^{-1} (u_0 \cdots u_n) / (v_0 \cdots v_n))^2 < \infty$. -/
theorem not_mutuallySingular_iff_summable_sq_of_hasWeakLineDerivOn
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → ℝ}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (hu_pos : ∀ n, 0 < u n) (hv_pos : ∀ n, 0 < v n)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)}
    (hmu_prod : IsProductMeasureOnLp m_u)
    (hmu_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u)
    (hmv_prod : IsProductMeasureOnLp m_v)
    (hmv_inv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v)
    {p_dens q_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hq_meas : Measurable q_dens) (hq_nn : ∀ t, 0 ≤ q_dens t)
    (hmu0 : m_u.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)))
    (hmv0 : m_v.map (fun x ↦ x 0) =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)))
    {f'_pos f'_neg : ℝ → ℝ}
    (hw_pos : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩
      (fun t ↦ √(p_dens t)) f'_pos 1)
    (hw_neg : TauCeti.HasWeakLineDerivOn volume ⟨Iio 0, isOpen_Iio⟩
      (fun t ↦ √(p_dens t)) f'_neg 1)
    (htf'_pos : MemLp (fun t ↦ t * f'_pos t) 2 (volume.restrict (Ioi 0)))
    (htf'_neg : MemLp (fun t ↦ t * f'_neg t) 2 (volume.restrict (Iio 0)))
    {a : ℝ} (ha : 0 < a) (hq_ae : q_dens =ᵐ[volume] fun t ↦ a * p_dens (a * t)) :
    ¬ (m_u ⟂ₘ m_v) ↔
      (∀ n : ℕ, 0 < dilationSelfHellinger (fun t ↦ √(p_dens t))
        (a⁻¹ * (weightProd u n / weightProd v n))) ∧
      Summable (fun n : ℕ ↦ (1 - a⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) := by
  have := hmu_inv.isProbabilityMeasure
  obtain ⟨_, hp_int, _⟩ := integrable_and_one_of_map_eq_withDensity hp_meas hp_nn hmu0
  have hf := memLp_two_sqrt_of_integrable hp_nn hp_int
  let Ωpos : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  let Ωneg : TopologicalSpace.Opens ℝ := ⟨Iio 0, isOpen_Iio⟩
  have hs_pos : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hs_neg : MeasurableSet (Iio (0 : ℝ)) := measurableSet_Iio
  have hmem_pos : MemW12Real (expHalfPos (fun t ↦ √(p_dens t))) := by
    have hae_pos : f'_pos =ᵐ[(volume : Measure ℝ).restrict (Ωpos : Set ℝ)]
        (Ioi (0 : ℝ)).indicator f'_pos :=
      (indicator_ae_eq_restrict (μ := (volume : Measure ℝ)) hs_pos.nullMeasurableSet).symm
    have hwd := hw_pos.congr_ae_deriv (w := (Ioi (0 : ℝ)).indicator f'_pos) hae_pos
    have hlp : MemLp (fun t ↦ t * (Ioi (0 : ℝ)).indicator f'_pos t) 2 volume :=
      ((memLp_indicator_iff_restrict hs_pos.nullMeasurableSet).mpr htf'_pos).ae_eq
        (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht])
    exact memW12Real_expHalfPos_of_hasWeakLineDerivOn hf hwd hlp
  have hmem_neg : MemW12Real (expHalfNeg (fun t ↦ √(p_dens t))) := by
    have hae_neg : f'_neg =ᵐ[(volume : Measure ℝ).restrict (Ωneg : Set ℝ)]
        (Iio (0 : ℝ)).indicator f'_neg :=
      (indicator_ae_eq_restrict (μ := (volume : Measure ℝ)) hs_neg.nullMeasurableSet).symm
    have hwd := hw_neg.congr_ae_deriv (w := (Iio (0 : ℝ)).indicator f'_neg) hae_neg
    have hlp : MemLp (fun t ↦ t * (Iio (0 : ℝ)).indicator f'_neg t) 2 volume :=
      ((memLp_indicator_iff_restrict hs_neg.nullMeasurableSet).mpr htf'_neg).ae_eq
        (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Iio (0 : ℝ) <;> simp [ht])
    exact memW12Real_expHalfNeg_of_hasWeakLineDerivOn hf hwd hlp
  exact not_mutuallySingular_iff_summable_sq_of_memW12Real hp_top hu hv hu_pos hv_pos hmu_prod
    hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0 ha hq_ae hmem_pos hmem_neg

/-! ### 3. Counterexamples on $\ell_p(\mathbb{N}, \mathbb{R})$ to Unguarded Converses -/

private lemma isWeightSeq_step2 (c : ℝ) (hc : 0 < c) :
    IsWeightSeq (fun n : ℕ ↦ if n = 0 then c else 2) :=
  ⟨fun n ↦ by dsimp only; split_ifs <;> positivity,
    max c 2, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs <;> [simp [abs_of_pos hc]; simp]⟩

private lemma weightProd_step2 (c : ℝ) (n : ℕ) :
    weightProd (fun k : ℕ ↦ if k = 0 then c else 2) (n + 1) = c * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [weightProd_succ, weightProd_zero]
  | succ n ih => rw [weightProd_succ, ih]; simp [pow_succ]; ring

private lemma exists_lp_invariant_product_of_compact_support {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {w : ℕ → ℝ} (hw : IsWeightSeq w) {c : ℝ} (hc : 0 < c)
    (hw_eq : w = fun n ↦ if n = 0 then c else 2)
    {p_dens : ℝ → ℝ} (hp_meas : Measurable p_dens) (hp_nn : ∀ t, 0 ≤ p_dens t)
    (hp_one : ∫ t, p_dens t = 1) {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ t, M < |t| → p_dens t = 0) :
    let μ₀ := (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t))
    let m := (shiftInvariantProduct w μ₀).comap
      (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))
    IsProductMeasureOnLp m ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m ∧
      m.map (fun x ↦ x 0) = μ₀ := by
  intro μ₀ m
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_withDensity_ofReal hp_nn hp_one
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hsum_w : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) := by
    rw [← summable_nat_add_iff 1]
    have hlt : (2 : ℝ) ^ (-p.toReal) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom := (summable_geometric_of_lt_one (by positivity) hlt).mul_left (c ^ (-p.toReal))
    refine hgeom.congr fun n ↦ ?_
    have hwp : ‖weightProd w (n + 1)‖ = c * (2 : ℝ) ^ n := by
      rw [hw_eq, weightProd_step2, Real.norm_of_nonneg (by positivity)]
    rw [hwp, Real.mul_rpow hc.le (by positivity), one_div, mul_inv, ← Real.rpow_neg hc.le,
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-p.toReal)) n, ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have hmom : ∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂μ₀ < ∞ := by
    let S_le : Set ℝ := {t : ℝ | ‖t‖ₑ ^ p.toReal ≤ ENNReal.ofReal (M ^ p.toReal)}
    have hS_meas : MeasurableSet S_le :=
      measurableSet_le (measurable_id.eNorm.pow_const _) measurable_const
    have hle : ∀ᵐ t ∂μ₀, t ∈ S_le := by
      refine mem_ae_iff.mpr ?_
      change (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)) S_leᶜ = 0
      rw [withDensity_apply _ hS_meas.compl]
      refine (setLIntegral_eq_zero_iff hS_meas.compl hp_meas.ennreal_ofReal).mpr
        (Eventually.of_forall fun t ht ↦ ?_)
      have hgt : M < |t| := by
        by_contra hle; push Not at hle; apply ht
        change ‖t‖ₑ ^ p.toReal ≤ ENNReal.ofReal (M ^ p.toReal)
        rw [← ENNReal.ofReal_rpow_of_nonneg hM hp_pos.le, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hp_pos.le
      simp [hsupp t hgt]
    calc ∫⁻ t : ℝ, ‖t‖ₑ ^ p.toReal ∂μ₀
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (M ^ p.toReal) ∂μ₀ := lintegral_mono_ae hle
      _ = ENNReal.ofReal (M ^ p.toReal) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hlp1 : shiftInvariantProduct w μ₀ (lpSet ℝ p) = 1 :=
    shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top hp_top hw.ne_zero hsum_w hmom
  have hprod : IsProductMeasureOnLp m := ⟨shiftInvariantFactor w μ₀, inferInstance, hlp1, rfl⟩
  have hinv : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m :=
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hw hlp1 rfl).mpr
      ⟨inferInstance, measurePreserving_weightedShiftSeq_shiftInvariantProduct hw.ne_zero μ₀⟩
  have hcompl : shiftInvariantProduct w μ₀ (lpSet ℝ p)ᶜ = 0 := by
    rw [measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _), measure_univ, hlp1,
      tsub_self]
  have hmap0 : m.map (fun x ↦ x 0) = μ₀ := by
    have hemb := measurableEmbedding_lpCoe (𝕜 := ℝ) hp_top
    change m.map ((fun y : ℕ → ℝ ↦ y 0) ∘ (fun x : lp (fun _ : ℕ ↦ ℝ) p ↦ (x : ℕ → ℝ))) = μ₀
    rw [← Measure.map_map (measurable_pi_apply 0) hemb.measurable, hemb.map_comap, range_lpCoe,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl), shiftInvariantProduct_def,
      Measure.infinitePi_map_eval, shiftInvariantFactor_zero]
  exact ⟨hprod, hinv, hmap0⟩

/-- Genuine $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) counterexample showing that the
unguarded converse of Theorem `gauss2` (3) and Remark 2 fails without factorwise non-singularity
(for `u = (6, 2, 2, …)`, `v = (2, 2, 2, …)`, `a = 3`, uniform marginals on `[1, 2]` and
`[1/3, 2/3]`). -/
theorem exists_counterexample_gauss2_part3_and_remark2
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (u v : ℕ → ℝ) (hu : IsWeightSeq u) (hv : IsWeightSeq v)
      (m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)),
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
      IsProductMeasureOnLp m_u ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
      IsProductMeasureOnLp m_v ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
      m_u.map (fun x ↦ x 0) = (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (uniformIntervalDensity 1 2 t)) ∧
      m_v.map (fun x ↦ x 0) = (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (uniformIntervalDensity ((3 : ℝ)⁻¹ * 1) ((3 : ℝ)⁻¹ * 2) t)) ∧
      Summable (fun n : ℕ ↦ |1 - (3 : ℝ)⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) ∧
      m_u ⟂ₘ m_v := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 6 else 2
  let v : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 2
  have hu : IsWeightSeq u := isWeightSeq_step2 6 (by norm_num)
  have hv : IsWeightSeq v := isWeightSeq_step2 2 (by norm_num)
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; split_ifs <;> norm_num
  have hv_pos : ∀ n, 0 < v n := fun n ↦ by dsimp [v]; split_ifs <;> norm_num
  have h12 : (1 : ℝ) < 2 := by norm_num
  have h12' : (3 : ℝ)⁻¹ * 1 < (3 : ℝ)⁻¹ * 2 := by norm_num
  obtain ⟨hmu_prod, hmu_inv, hmu0⟩ := exists_lp_invariant_product_of_compact_support (p := p)
    hp_top hu (by norm_num) rfl (measurable_uniformIntervalDensity 1 2)
    (nonneg_uniformIntervalDensity h12) (integral_uniformIntervalDensity h12)
    (M := 2) (by norm_num) fun t ht ↦ by
      have hnot_mem : t ∉ Icc (1 : ℝ) 2 := fun h ↦ by
        have habs : |t| ≤ 2 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
        linarith
      rw [uniformIntervalDensity_def, indicator_of_notMem hnot_mem, mul_zero]
  obtain ⟨hmv_prod, hmv_inv, hmv0⟩ := exists_lp_invariant_product_of_compact_support (p := p)
    hp_top hv (by norm_num) rfl (measurable_uniformIntervalDensity ((3 : ℝ)⁻¹ * 1) ((3 : ℝ)⁻¹ * 2))
    (nonneg_uniformIntervalDensity h12') (integral_uniformIntervalDensity h12')
    (M := 1) (by norm_num) fun t ht ↦ by
      have hnot_mem : t ∉ Icc ((3 : ℝ)⁻¹ * 1) ((3 : ℝ)⁻¹ * 2) := fun h ↦ by
        have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
        linarith
      rw [uniformIntervalDensity_def, indicator_of_notMem hnot_mem, mul_zero]
  refine ⟨u, v, hu, hv, _, _, hu_pos, hv_pos, hmu_prod, hmu_inv, hmv_prod, hmv_inv, hmu0, hmv0,
    ?_, ?_⟩
  · have hzero :
        (fun n : ℕ ↦ |1 - (3 : ℝ)⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))|) = 0 := by
      ext n; simp only [Pi.zero_apply, u, v, weightProd_step2]
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2]; norm_num
    rw [hzero]; exact summable_zero
  · by_contra hnot
    have hpos0 := ((not_mutuallySingular_iff_summable_abs_of_uniformInterval hp_top hu hv hu_pos
      hv_pos hmu_prod hmu_inv hmv_prod hmv_inv h12 (by norm_num : (0 : ℝ) < 3) hmu0 hmv0).mp
      hnot).1 0
    have hzero : dilationSelfHellinger (fun t ↦ √(uniformIntervalDensity 1 2 t))
        ((3 : ℝ)⁻¹ * (weightProd u 0 / weightProd v 0)) = 0 := by
      rw [dilationSelfHellinger_def, weightProd_zero, weightProd_zero, div_one, mul_one]
      have hint0 : (∫ t : ℝ, √(uniformIntervalDensity 1 2 t) *
          √(uniformIntervalDensity 1 2 ((3 : ℝ)⁻¹ * t))) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by
          change √(uniformIntervalDensity 1 2 t) *
            √(uniformIntervalDensity 1 2 ((3 : ℝ)⁻¹ * t)) = 0
          by_cases ht : t ∈ Icc (1 : ℝ) 2
          · have hnot' : (3 : ℝ)⁻¹ * t ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [ht.2, h.1]
            simp [uniformIntervalDensity, indicator_of_notMem hnot']
          · simp [uniformIntervalDensity, indicator_of_notMem ht])
      rw [hint0, mul_zero]
    linarith

/-- Genuine $\ell_p(\mathbb{N}, \mathbb{R})$ ($1 \le p < \infty$) counterexample showing that the
unguarded converse of Theorem `gauss2` (2) fails without factorwise non-singularity (for
`p_dens t = (3/2) * (max 0 (1 - |t - 2|))^2`, `q_dens t = 4 * p_dens (4 * t)`, `u = (8, 2, 2, …)`,
`v = (2, 2, 2, …)`, `a = 4`). -/
theorem exists_counterexample_gauss2_part2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (u v : ℕ → ℝ) (hu : IsWeightSeq u) (hv : IsWeightSeq v)
      (m_u m_v : Measure (lp (fun _ : ℕ ↦ ℝ) p)) (p_dens q_dens : ℝ → ℝ) (S : Finset ℝ),
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧
      IsProductMeasureOnLp m_u ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) u hu)) m_u ∧
      IsProductMeasureOnLp m_v ∧
      IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) v hv)) m_v ∧
      Measurable p_dens ∧ (∀ t, 0 ≤ p_dens t) ∧ Measurable q_dens ∧ (∀ t, 0 ≤ q_dens t) ∧
      m_u.map (fun x ↦ x 0) =
        (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (p_dens t)) ∧
      m_v.map (fun x ↦ x 0) =
        (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (q_dens t)) ∧
      ContinuousOn (fun t ↦ √(p_dens t)) ({0} : Set ℝ)ᶜ ∧
      ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ ∧
      MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume ∧
      (q_dens =ᵐ[volume] fun t ↦ (4 : ℝ) * p_dens (4 * t)) ∧
      Summable (fun n : ℕ ↦ (1 - (4 : ℝ)⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) ∧
      m_u ⟂ₘ m_v := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 8 else 2
  let v : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 2
  have hu : IsWeightSeq u := isWeightSeq_step2 8 (by norm_num)
  have hv : IsWeightSeq v := isWeightSeq_step2 2 (by norm_num)
  let tri : ℝ → ℝ := fun t ↦ max 0 (1 - |t - 2|)
  let p_dens : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * tri t ^ 2
  let q_dens : ℝ → ℝ := fun t ↦ 4 * p_dens (4 * t)
  have htri_cont : Continuous tri :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hp_meas : Measurable p_dens := (continuous_const.mul (htri_cont.pow 2)).measurable
  have hq_meas : Measurable q_dens :=
    (continuous_const.mul ((continuous_const.mul (htri_cont.pow 2)).comp
      (continuous_const.mul continuous_id))).measurable
  have hp_nn : ∀ t, 0 ≤ p_dens t := fun _ ↦ by positivity
  have hq_nn : ∀ t, 0 ≤ q_dens t := fun _ ↦ by positivity
  have hp_supp : ∀ t, t ∉ Icc (1 : ℝ) 3 → p_dens t = 0 := fun t ht ↦ by
    have hle : 1 - |t - 2| ≤ 0 := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    simp [p_dens, tri, max_eq_left hle]
  have hp_one : ∫ t : ℝ, p_dens t = 1 := by
    have hIcc : ∫ t : ℝ, p_dens t = ∫ t in (1 : ℝ)..3, p_dens t := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
        setIntegral_congr_set (Ioc_ae_eq_Icc' Real.volume_singleton),
        ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Icc (1 : ℝ) 3
        · simp [ht]
        · simp [ht, hp_supp t ht])
    have hp_cont : Continuous p_dens := continuous_const.mul (htri_cont.pow 2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (1 : ℝ)) (b := 2) (c := 3)
      (hp_cont.intervalIntegrable _ _) (hp_cont.intervalIntegrable _ _)
    have h1 : ∫ t in (1 : ℝ)..2, p_dens t = 1 / 2 := by
      have hcongr : EqOn p_dens (fun t ↦ (3 / 2 : ℝ) * (t - 1) ^ 2) (uIcc 1 2) := fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        have habs : |t - 2| = 2 - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
        have htri_eq : tri t = t - 1 := by
          dsimp [tri]; rw [habs]; rw [max_eq_right (by linarith [ht.1])]; ring
        simp [p_dens, htri_eq]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) 1]
      norm_num
    have h2 : ∫ t in (2 : ℝ)..3, p_dens t = 1 / 2 := by
      have hcongr : EqOn p_dens (fun t ↦ (3 / 2 : ℝ) * (3 - t) ^ 2) (uIcc 2 3) := fun t ht ↦ by
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
        have habs : |t - 2| = t - 2 := abs_of_nonneg (by linarith [ht.1])
        have htri_eq : tri t = 3 - t := by
          dsimp [tri]; rw [habs]; rw [max_eq_right (by linarith [ht.2])]; ring
        simp [p_dens, htri_eq]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have hsub : ∫ t in (2 : ℝ)..3, (3 - t) ^ 2 = ∫ t in (2 : ℝ)..3, (t - 3) ^ 2 :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hsub, intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) 3]
      norm_num
    linarith [hIcc, hsplit]
  have hq_one : ∫ t : ℝ, q_dens t = 1 := by
    rw [show q_dens = fun t ↦ 4 * p_dens (4 * t) from rfl, MeasureTheory.integral_const_mul,
      integral_comp_mul_left_rclike (c := (4 : ℝ)) (by norm_num) p_dens, Module.finrank_self,
      pow_one, Real.norm_of_nonneg (by norm_num), hp_one]
    norm_num
  obtain ⟨hmu_prod, hmu_inv, hmu0⟩ := exists_lp_invariant_product_of_compact_support (p := p)
    hp_top hu (by norm_num) rfl hp_meas hp_nn hp_one (M := 3) (by norm_num) fun t ht ↦
      hp_supp t fun h ↦ by
        have habs : |t| ≤ 3 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
        linarith
  obtain ⟨hmv_prod, hmv_inv, hmv0⟩ := exists_lp_invariant_product_of_compact_support (p := p)
    hp_top hv (by norm_num) rfl hq_meas hq_nn hq_one (M := 1) (by norm_num) fun t ht ↦ by
      simp only [q_dens]
      rw [hp_supp (4 * t) (fun h ↦ by
        have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
        linarith), mul_zero]
  have hsqrt_eq : (fun t ↦ √(p_dens t)) = fun t ↦ √(3 / 2 : ℝ) * tri t := by
    ext t; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_max_left _ _)]
  set S : Finset ℝ := {1, 2, 3}
  have hloc : ∀ t ∈ (S : Set ℝ)ᶜ,
      (∃ a b : ℝ, (fun s ↦ √(p_dens s)) =ᶠ[𝓝 t] fun s ↦ a * s + b) ∧
        |deriv (fun s ↦ √(p_dens s)) t| ≤ √(3 / 2 : ℝ) ∧
        (t ∉ Icc (1 : ℝ) 3 → deriv (fun s ↦ √(p_dens s)) t = 0) := fun t ht ↦ by
    have ht1 : t ≠ 1 := fun h ↦ ht (by simp [S, h])
    have ht2 : t ≠ 2 := fun h ↦ ht (by simp [S, h])
    have ht3 : t ≠ 3 := fun h ↦ ht (by simp [S, h])
    by_cases h12 : t ∈ Ioo (1 : ℝ) 2
    · have hev : (fun s ↦ √(p_dens s)) =ᶠ[𝓝 t] fun s ↦ √(3 / 2 : ℝ) * s + (-√(3 / 2 : ℝ)) :=
        Eventually.mono (isOpen_Ioo.mem_nhds h12) fun s hs ↦ by
          rw [hsqrt_eq]; dsimp [tri]
          rw [abs_of_neg (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]; ring
      have hd : deriv (fun s ↦ √(p_dens s)) t = √(3 / 2 : ℝ) := by
        have hd_lin : HasDerivAt (fun s : ℝ ↦ √(3 / 2 : ℝ) * s + (-√(3 / 2 : ℝ)))
            (√(3 / 2 : ℝ) * 1 + 0) t :=
          ((hasDerivAt_id' t).const_mul (√(3 / 2 : ℝ))).add (hasDerivAt_const t _)
        rw [hev.deriv_eq, hd_lin.deriv]; ring
      refine ⟨⟨_, _, hev⟩, by rw [hd, abs_of_nonneg (Real.sqrt_nonneg _)], fun h ↦
        (h ⟨h12.1.le, by linarith [h12.2]⟩).elim⟩
    · by_cases h23 : t ∈ Ioo (2 : ℝ) 3
      · have hev : (fun s ↦ √(p_dens s)) =ᶠ[𝓝 t]
            fun s ↦ (-√(3 / 2 : ℝ)) * s + 3 * √(3 / 2 : ℝ) :=
          Eventually.mono (isOpen_Ioo.mem_nhds h23) fun s hs ↦ by
            rw [hsqrt_eq]; dsimp [tri]
            rw [abs_of_pos (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]; ring
        have hd : deriv (fun s ↦ √(p_dens s)) t = -√(3 / 2 : ℝ) := by
          have hd_lin : HasDerivAt (fun s : ℝ ↦ (-√(3 / 2 : ℝ)) * s + 3 * √(3 / 2 : ℝ))
              ((-√(3 / 2 : ℝ)) * 1 + 0) t :=
            ((hasDerivAt_id' t).const_mul (-√(3 / 2 : ℝ))).add (hasDerivAt_const t _)
          rw [hev.deriv_eq, hd_lin.deriv]; ring
        refine ⟨⟨_, _, hev⟩, by rw [hd, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)], fun h ↦
          (h ⟨by linarith [h23.1], h23.2.le⟩).elim⟩
      · have hout : t ∈ (Icc (1 : ℝ) 3)ᶜ := fun h ↦ by
          rcases lt_or_gt_of_ne ht2 with hlt | hgt
          · exact h12 ⟨h.1.lt_of_ne ht1.symm, hlt⟩
          · exact h23 ⟨hgt, h.2.lt_of_ne ht3⟩
        have hev : (fun s ↦ √(p_dens s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          Eventually.mono (isClosed_Icc.isOpen_compl.mem_nhds hout) fun s hs ↦ by
            simp [hp_supp s hs]
        have hd : deriv (fun s ↦ √(p_dens s)) t = 0 := by
          rw [hev.deriv_eq, deriv_const]
        exact ⟨⟨0, 0, hev.trans (Eventually.of_forall fun _ ↦ by ring)⟩,
          by rw [hd, abs_zero]; exact Real.sqrt_nonneg _, fun _ ↦ hd⟩
  have hC1 : ContDiffOn ℝ 1 (fun t ↦ √(p_dens t)) (S : Set ℝ)ᶜ := fun t ht ↦ by
    obtain ⟨⟨a, b, hev⟩, _, _⟩ := hloc t ht
    exact (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have htd : MemLp (fun t ↦ t * deriv (fun s ↦ √(p_dens s)) t) 2 volume := by
    have _ : IsFiniteMeasure (volume.restrict (Icc (1 : ℝ) 3)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hbound_lp : MemLp ((Icc (1 : ℝ) 3).indicator fun _ : ℝ ↦ 3 * √(3 / 2 : ℝ)) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
        (memLp_const (3 * √(3 / 2 : ℝ)))
    refine hbound_lp.mono ?_ ?_
    · exact ((continuous_id.measurable.mul (measurable_deriv _)).aestronglyMeasurable)
    · filter_upwards [compl_mem_ae_iff.mpr (S.finite_toSet.measure_zero volume)] with t ht
      obtain ⟨_, hbd, h0⟩ := hloc t ht
      by_cases hm : t ∈ Icc (1 : ℝ) 3
      · rw [indicator_of_mem hm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * √(3 / 2 : ℝ)),
          abs_of_nonneg (by linarith [hm.1])]
        exact mul_le_mul hm.2 hbd (abs_nonneg _) (by norm_num)
      · rw [indicator_of_notMem hm, h0 hm, mul_zero, norm_zero]
  refine ⟨u, v, hu, hv, _, _, p_dens, q_dens, S,
    fun n ↦ by dsimp [u]; split_ifs <;> norm_num,
    fun n ↦ by dsimp [v]; split_ifs <;> norm_num,
    hmu_prod, hmu_inv, hmv_prod, hmv_inv, hp_meas, hp_nn, hq_meas, hq_nn, hmu0, hmv0,
    by rw [hsqrt_eq]; exact (continuous_const.mul htri_cont).continuousOn,
    hC1, htd, EventuallyEq.rfl, ?_, ?_⟩
  · have hzero :
        (fun n : ℕ ↦ (1 - (4 : ℝ)⁻¹ * (weightProd u (n + 1) / weightProd v (n + 1))) ^ 2) = 0 := by
      ext n; simp only [Pi.zero_apply, u, v, weightProd_step2]
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2]; norm_num
    rw [hzero]; exact summable_zero
  · by_contra hnot
    have hpos0 := ((not_mutuallySingular_iff_summable_sq_of_continuousOn_compl_zero hp_top hu hv
      (fun n ↦ by dsimp [u]; split_ifs <;> norm_num)
      (fun n ↦ by dsimp [v]; split_ifs <;> norm_num)
      hmu_prod hmu_inv hmv_prod hmv_inv hp_meas hp_nn hq_meas hq_nn hmu0 hmv0
      (by rw [hsqrt_eq]; exact (continuous_const.mul htri_cont).continuousOn) hC1 htd
      (by norm_num : (0 : ℝ) < 4) EventuallyEq.rfl).mp hnot).1 0
    have hzero : dilationSelfHellinger (fun t ↦ √(p_dens t))
        ((4 : ℝ)⁻¹ * (weightProd u 0 / weightProd v 0)) = 0 := by
      rw [dilationSelfHellinger_def, weightProd_zero, weightProd_zero, div_one, mul_one]
      have hint0 : (∫ t : ℝ, √(p_dens t) * √(p_dens ((4 : ℝ)⁻¹ * t))) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by
          change √(p_dens t) * √(p_dens ((4 : ℝ)⁻¹ * t)) = 0
          by_cases ht : t ∈ Icc (1 : ℝ) 3
          · rw [hp_supp ((4 : ℝ)⁻¹ * t) (fun h ↦ by linarith [ht.2, h.1]), Real.sqrt_zero,
              mul_zero]
          · rw [hp_supp t ht, Real.sqrt_zero, zero_mul])
      rw [hint0, mul_zero]
    linarith

end Papers.arxiv_2312_13920
