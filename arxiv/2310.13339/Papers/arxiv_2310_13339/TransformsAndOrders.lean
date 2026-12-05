module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Quantile

/-!
# TTT / Excess Wealth Transforms, Properties of `Φ_r`, Erratum, and NBUE Characterizations

Proves core properties and integral/quantile representations of the TTT, excess wealth, and scaled
TTT transforms (Section 1 and Appendix), an explicit counterexample to the Section 1 display typo
(L208), all seven properties of `Φ_r` (`phiFunctional`, Section 2, line 231, citing Proposition 1
of Lando et al.) for all `1 ≤ r ≤ ∞` including `r = ⊤` along with the dominance equivalences, and
the NBUE characterizations in terms of the scaled TTT transform and mean residual life (Sections 1
and 4).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal Topology

/-! ### Private helpers -/

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  convert h0 using 2
  ext x
  simp

private lemma Ioo_union_Ico_eq_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Set.Ioo (0 : ℝ) p ∪ Set.Ico p 1 = Set.Ioo (0 : ℝ) 1 := by
  ext y
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hp.2⟩) (fun h2 ↦ ⟨hp.1.trans_le h2.1, h2.2⟩),
    fun ⟨h1, h2⟩ ↦ (lt_or_ge y p).elim (fun hlt ↦ Or.inl ⟨h1, hlt⟩) (fun hge ↦ Or.inr ⟨hge, h2⟩)⟩

private lemma Ioo_disjoint_Ico (p : ℝ) : Disjoint (Set.Ioo (0 : ℝ) p) (Set.Ico p 1) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1

private lemma quantile_nonneg_of_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ μ.quantile p :=
  Set.ordConnected_Ici.quantile_mem (ae_nonneg_of_Iio_zero h0) hp0 hp1

private lemma rmst_le_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (τ : ℝ) :
    rmst μ τ ≤ ∫ x : ℝ, x ∂μ := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint, rmst_def]
  exact setIntegral_mono_set (integrableOn_survivalFun_Ioi_zero hint)
    (Eventually.of_forall fun t ↦ survivalFun_nonneg μ t)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)

private lemma continuous_rmst (μ : Measure ℝ) : Continuous (rmst μ) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {τ} hτ ↦ ?_⟩
  rw [Real.dist_eq] at hτ ⊢
  have hdiff : ∀ {a b : ℝ}, a ≤ b → rmst μ b - rmst μ a ≤ b - a := fun {a b} hab ↦ by
    rcases le_or_gt b 0 with hb0 | hb0
    · rw [rmst_of_nonpos hb0, rmst_of_nonpos (hab.trans hb0), sub_zero]
      exact sub_nonneg.mpr hab
    · rcases le_or_gt a 0 with ha0 | ha0
      · rw [rmst_of_nonpos ha0, sub_zero]
        exact (rmst_le hb0.le).trans (by linarith)
      · rw [rmst_def, rmst_def, ← Set.Ioc_union_Ioc_eq_Ioc ha0.le hab,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (integrableOn_survivalFun_Ioc μ 0 a) (integrableOn_survivalFun_Ioc μ a b),
          add_sub_cancel_left]
        refine (setIntegral_mono_on (integrableOn_survivalFun_Ioc μ a b)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun t _ ↦ survivalFun_le_one μ t).trans_eq ?_
        simp [Real.volume_real_Ioc_of_le hab]
  rcases le_total τ τ₀ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_rmst μ hle)), neg_sub]
    exact (hdiff hle).trans_lt (by linarith [abs_lt.mp hτ])
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_rmst μ hle))]
    exact (hdiff hle).trans_lt (by linarith [abs_lt.mp hτ])

private noncomputable def posPartExt (δ : C(I, ℝ)) (x : ℝ) : ℝ :=
  max 0 (δ (Set.projIcc 0 1 zero_le_one x))

private lemma continuous_posPartExt (δ : C(I, ℝ)) : Continuous (posPartExt δ) :=
  continuous_const.max (δ.continuous.comp continuous_projIcc)

private lemma posPartExt_nonneg (δ : C(I, ℝ)) (x : ℝ) : 0 ≤ posPartExt δ x :=
  le_max_left _ _

private lemma posPartExt_le_norm (δ : C(I, ℝ)) (x : ℝ) : posPartExt δ x ≤ ‖δ‖ :=
  max_le (norm_nonneg δ) (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm δ _))

private lemma eLpNorm_posPartExt_ne_top (r : ℝ≥0∞) (δ : C(I, ℝ)) :
    eLpNorm (posPartExt δ) r unitUniformMeasure ≠ ⊤ := by
  have hbound : ∀ᵐ x ∂unitUniformMeasure, ‖posPartExt δ x‖ ≤ ‖δ‖ :=
    ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (posPartExt_nonneg δ x)]
      exact posPartExt_le_norm δ x
  have hle := eLpNorm_le_of_ae_bound (p := r) (continuous_posPartExt δ).aestronglyMeasurable hbound
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hle
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-! ### Core TTT and excess wealth identities -/

/-- The TTT transform of a law supported on `[0, ∞)` is everywhere nonnegative. -/
theorem tttTransform_nonneg {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) (p : ℝ) :
    0 ≤ tttTransform μ p := by
  rw [tttTransform_def]
  split_ifs
  · exact le_rfl
  · exact integral_nonneg_of_ae (ae_nonneg_of_Iio_zero h0)
  · exact rmst_nonneg μ _

/-- The TTT transform of an integrable law on `[0, ∞)` is bounded above by the mean. -/
theorem tttTransform_le_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (p : ℝ) :
    tttTransform μ p ≤ ∫ x : ℝ, x ∂μ := by
  rw [tttTransform_def]
  split_ifs
  · exact integral_nonneg_of_ae (ae_nonneg_of_Iio_zero h0)
  · exact le_rfl
  · exact rmst_le_integral h0 hint _

/-- The TTT transform of an integrable probability law on `[0, ∞)` is monotone on `ℝ`. -/
theorem monotone_tttTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    Monotone (tttTransform μ) := by
  intro p q hpq
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [tttTransform_of_nonpos μ hp0]
    exact tttTransform_nonneg h0 q
  · rcases le_or_gt 1 q with hq1 | hq1
    · rw [tttTransform_of_one_le μ hq1]
      exact tttTransform_le_integral h0 hint p
    · have hp1 : p < 1 := hpq.trans_lt hq1
      have hq0 : 0 < q := hp0.trans_le hpq
      rw [tttTransform_of_mem_Ioo μ hp0 hp1, tttTransform_of_mem_Ioo μ hq0 hq1]
      exact monotone_rmst μ (Measure.monotoneOn_quantile μ ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ hpq)

/-- The TTT transform is monotone nondecreasing on `[0, 1]`. -/
theorem tttTransform_monoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    MonotoneOn (tttTransform μ) (Set.Icc 0 1) :=
  (monotone_tttTransform h0 hint).monotoneOn _

/-- Excess wealth is everywhere nonnegative for an integrable probability law on `[0, ∞)`. -/
theorem excessWealth_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (p : ℝ) :
    0 ≤ excessWealth μ p := by
  rw [excessWealth_def, sub_nonneg]
  exact tttTransform_le_integral h0 hint p

/-- Excess wealth is antitone on `[0, 1]`. -/
theorem excessWealth_antitoneOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    AntitoneOn (excessWealth μ) (Set.Icc 0 1) := fun _ hp _ hq hpq ↦ by
  rw [excessWealth_def, excessWealth_def]
  exact sub_le_sub_left (tttTransform_monoOn h0 hint hp hq hpq) _

/-- Truncated-expectation identity `T_μ(p) = ∫ min(x, μ⁻¹(p)) dμ` for `p ∈ (0, 1)`. -/
theorem tttTransform_eq_integral_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    tttTransform μ p = ∫ x : ℝ, min x (μ.quantile p) ∂μ := by
  rw [tttTransform_of_mem_Ioo μ hp.1 hp.2]
  exact rmst_eq_integral_min h0 (quantile_nonneg_of_Iio_zero h0 hp.1 hp.2)

/-- Truncated-expectation identity at `p = 0`: `T_μ(0) = ∫ min(x, μ⁻¹(0)) dμ = 0`. -/
theorem tttTransform_zero_eq_integral_min {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    tttTransform μ 0 = ∫ x : ℝ, min x (μ.quantile 0) ∂μ := by
  rw [tttTransform_zero, Measure.quantile_of_nonpos μ le_rfl]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero h0] with x hx
  exact min_eq_right hx

/-- Truncated-expectation identity at `p = 1` when `cdf μ` reaches `1` at `μ.quantile 1`. -/
theorem tttTransform_one_eq_integral_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : cdf μ (μ.quantile 1) = 1) :
    tttTransform μ 1 = ∫ x : ℝ, min x (μ.quantile 1) ∂μ := by
  rw [tttTransform_one]
  refine integral_congr_ae ?_
  have hnull : μ (Set.Ioi (μ.quantile 1)) = 0 := by
    have hreal : (μ (Set.Ioi (μ.quantile 1))).toReal = 0 := by
      rw [← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf, h1, sub_self]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top μ _)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  exact (min_eq_left (not_lt.mp (by simpa using hx))).symm

/-- Quantile-integral representation (Appendix L440):
`T_μ(p) = (∫_{0}^{p} μ⁻¹(y) dy) + (1 - p) μ⁻¹(p)` for `p ∈ (0, 1)`. -/
theorem tttTransform_eq_quantile_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (_hint : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    tttTransform μ p =
      (∫ y in Set.Ioo (0 : ℝ) p, μ.quantile y) + (1 - p) * μ.quantile p := by
  rw [tttTransform_eq_integral_min h0 hp]
  have hmeas : Measurable (fun x : ℝ ↦ min x (μ.quantile p)) := by fun_prop
  have hqmap : ∫ x : ℝ, min x (μ.quantile p) ∂μ =
      ∫ y in Set.Ioo (0 : ℝ) 1, min (μ.quantile y) (μ.quantile p) := by
    rw [← integral_map (Measure.measurable_quantile μ).aemeasurable hmeas.aestronglyMeasurable,
      Measure.map_quantile_volume_Ioo μ]
  rw [hqmap]
  have hint_min : IntegrableOn (fun y ↦ min (μ.quantile y) (μ.quantile p))
      (Set.Ioo (0 : ℝ) 1) := by
    change Integrable ((fun x : ℝ ↦ min x (μ.quantile p)) ∘ μ.quantile)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [← integrable_map_measure hmeas.aestronglyMeasurable
      (Measure.measurable_quantile μ).aemeasurable, Measure.map_quantile_volume_Ioo μ]
    exact integrable_min_const_of_measure_Iio_eq_zero h0 (μ.quantile p)
  rw [← Ioo_union_Ico_eq_Ioo hp, setIntegral_union (Ioo_disjoint_Ico p) measurableSet_Ico
    (hint_min.mono_set (Set.Ioo_subset_Ioo_right hp.2.le))
    (hint_min.mono_set (Set.Ico_subset_Ioo_left hp.1))]
  have heq1 : ∫ y in Set.Ioo (0 : ℝ) p, min (μ.quantile y) (μ.quantile p) =
      ∫ y in Set.Ioo (0 : ℝ) p, μ.quantile y :=
    setIntegral_congr_fun measurableSet_Ioo fun y hy ↦
      min_eq_left (Measure.monotoneOn_quantile μ ⟨hy.1, hy.2.trans hp.2⟩ hp hy.2.le)
  have heq2 : ∫ y in Set.Ico p 1, min (μ.quantile y) (μ.quantile p) =
      (1 - p) * μ.quantile p := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hcongr : ∫ y in Set.Ioo p 1, min (μ.quantile y) (μ.quantile p) =
        ∫ _ in Set.Ioo p 1, μ.quantile p :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦
        min_eq_right (Measure.monotoneOn_quantile μ hp ⟨hp.1.trans hy.1, hy.2⟩ hy.1.le)
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp.2.le]
  rw [heq1, heq2]

/-- Quantile-integral representation of excess wealth:
`W_μ(p) = (∫_{p}^{1} μ⁻¹(y) dy) - (1 - p) μ⁻¹(p)` for `p ∈ (0, 1)`. -/
theorem excessWealth_eq_quantile_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    excessWealth μ p =
      (∫ y in Set.Ioo p 1, μ.quantile y) - (1 - p) * μ.quantile p := by
  rw [excessWealth_def, ← Measure.setIntegral_quantile_eq_integral μ,
    tttTransform_eq_quantile_integral h0 hint hp]
  have hint_q : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hint
  rw [← Ioo_union_Ico_eq_Ioo hp, setIntegral_union (Ioo_disjoint_Ico p) measurableSet_Ico
      (hint_q.mono_set (Set.Ioo_subset_Ioo_right hp.2.le))
      (hint_q.mono_set (Set.Ico_subset_Ioo_left hp.1)),
    setIntegral_congr_set Ioo_ae_eq_Ico.symm]
  ring

/-- Excess wealth as expected exceedance above the `p`-quantile:
`W_μ(p) = ∫ max(x - μ⁻¹(p), 0) dμ` for `p ∈ (0, 1)`. -/
theorem excessWealth_eq_integral_tsub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    excessWealth μ p = ∫ x : ℝ, max (x - μ.quantile p) 0 ∂μ := by
  have hint_min : Integrable (fun x : ℝ ↦ min x (μ.quantile p)) μ :=
    integrable_min_const_of_measure_Iio_eq_zero h0 (μ.quantile p)
  have hint_max : Integrable (fun x : ℝ ↦ max (x - μ.quantile p) 0) μ :=
    (hint.sub (integrable_const _)).sup (integrable_zero _ _ _)
  have hdecomp : (fun x : ℝ ↦ x) =
      fun x ↦ min x (μ.quantile p) + max (x - μ.quantile p) 0 := by
    ext x
    rcases le_total x (μ.quantile p) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [excessWealth_def, tttTransform_eq_integral_min h0 hp]
  conv_lhs =>
    rw [show (∫ x : ℝ, x ∂μ) = ∫ x : ℝ, min x (μ.quantile p) + max (x - μ.quantile p) 0 ∂μ from
      congrArg (integral μ) hdecomp, integral_add hint_min hint_max]
  ring

/-- Tail-survival integral representation of excess wealth at `p = 0`. -/
theorem excessWealth_zero_eq_integral_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    excessWealth μ 0 = ∫ t in Set.Ioi (0 : ℝ), survivalFun μ t := by
  rw [excessWealth_zero, integral_survivalFun_Ioi_zero_eq_integral h0 hint]

/-- Tail-survival integral representation of excess wealth:
`W_μ(p) = ∫_{(μ⁻¹(p), ∞)} S_μ(t) dt` for `p ∈ (0, 1)`. -/
theorem excessWealth_eq_integral_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    excessWealth μ p = ∫ t in Set.Ioi (μ.quantile p), survivalFun μ t := by
  have hq : 0 ≤ μ.quantile p := quantile_nonneg_of_Iio_zero h0 hp.1 hp.2
  rw [excessWealth_def, tttTransform_of_mem_Ioo μ hp.1 hp.2,
    ← integral_survivalFun_Ioi_zero_eq_integral h0 hint, rmst_def,
    ← Set.Ioc_union_Ioi_eq_Ioi hq,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_survivalFun_Ioc μ 0 (μ.quantile p))
      (integrableOn_survivalFun_Ioi hint (μ.quantile p))]
  ring

/-- Closed-form TTT transform of `Exp(r)`: `T_{Exp(r)}(p) = p / r` for `p ∈ [0, 1]`. -/
theorem tttTransform_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    tttTransform (expMeasure r) p = p / r := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [tttTransform_zero, zero_div]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [tttTransform_one, TauCeti.Probability.integral_id_expMeasure hr, one_div]
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
      have hq_nonneg : 0 ≤ -Real.log (1 - p) / r :=
        div_nonneg (neg_nonneg.mpr (Real.log_nonpos h1p_pos.le (sub_le_self 1 hp0.le))) hr.le
      rw [tttTransform_of_mem_Ioo _ hp0 hp1,
        TauCeti.Probability.quantile_expMeasure hr ⟨hp0, hp1⟩, rmst_expMeasure hr hq_nonneg,
        show -r * (-Real.log (1 - p) / r) = Real.log (1 - p) by field_simp [hr.ne'],
        Real.exp_log h1p_pos]
      ring

/-- TTT transform of the unit exponential `Exp(1)`: `T_{Exp(1)}(p) = p` for `p ∈ [0, 1]`. -/
theorem tttTransform_expMeasure_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    tttTransform (expMeasure 1) p = p := by
  rw [tttTransform_expMeasure one_pos hp, div_one]

/-- Closed-form excess wealth of `Exp(r)`: `W_{Exp(r)}(p) = (1 - p) / r` for `p ∈ [0, 1]`. -/
theorem excessWealth_expMeasure {r p : ℝ} (hr : 0 < r) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    excessWealth (expMeasure r) p = (1 - p) / r := by
  rw [excessWealth_def, tttTransform_expMeasure hr hp,
    TauCeti.Probability.integral_id_expMeasure hr, ← one_div]
  ring

/-- Scaling equivariance of the TTT transform under division by `c > 0`. -/
theorem tttTransform_map_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    tttTransform (μ.map fun x ↦ x / c) p = tttTransform μ p / c := by
  let ν : Measure ℝ := μ.map fun x ↦ x / c
  have hmeas_div : Measurable (fun x : ℝ ↦ x / c) := measurable_id.div_const c
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas_div MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas_div measurableSet_Iio]
    have hpre : ((fun x : ℝ ↦ x / c) ⁻¹' Set.Iio 0) = Set.Iio 0 := by
      ext x
      exact div_neg_iff.trans (by simp [hc, hc.not_gt])
    rw [hpre, h0]
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [tttTransform_zero, tttTransform_zero, zero_div]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [tttTransform_one, tttTransform_one]
      change ∫ y : ℝ, id y ∂μ.map (fun x ↦ x / c) = (∫ x : ℝ, x ∂μ) / c
      rw [integral_map hmeas_div.aemeasurable measurable_id.aestronglyMeasurable]
      simp only [id_eq, integral_div]
    · have hcdf : ∀ y : ℝ, cdf ν y = cdf μ (c * y) := fun y ↦ by
        rw [Measure.cdf_map μ _ hmeas_div.aemeasurable, cdf_eq_real]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hc, mul_comm]
      have hq : ν.quantile p = μ.quantile p / c := by
        have hiff : ∀ y : ℝ, ν.quantile p ≤ y ↔ μ.quantile p / c ≤ y := fun y ↦ by
          rw [Measure.quantile_le_iff ν hp0 hp1, hcdf y, div_le_iff₀' hc,
            Measure.quantile_le_iff μ hp0 hp1]
        exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)
      rw [tttTransform_eq_integral_min hν0 ⟨hp0, hp1⟩, tttTransform_eq_integral_min h0 ⟨hp0, hp1⟩,
        hq, integral_map hmeas_div.aemeasurable (by fun_prop)]
      have hmin : (fun x : ℝ ↦ min (x / c) (μ.quantile p / c)) =
          fun x : ℝ ↦ (min x (μ.quantile p)) / c := by
        ext x
        exact min_div_div_right hc.le x (μ.quantile p)
      rw [hmin, integral_div, div_eq_mul_inv, mul_comm]

/-- Continuity of `T_μ` on `[0, 1]` under strict monotonicity of `cdf μ` on the interior
support and strict positivity of `cdf μ` on `(0, ∞)`. -/
theorem continuousOn_tttTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) :
    ContinuousOn (tttTransform μ) (Set.Icc 0 1) := by
  have hIoo_cont : ContinuousOn (fun q ↦ rmst μ (μ.quantile q)) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_rmst μ).comp_continuousOn (Measure.continuousOn_quantile μ hmono)
  have hIoo_eq : Set.EqOn (tttTransform μ) (fun q ↦ rmst μ (μ.quantile q)) (Set.Ioo (0 : ℝ) 1) :=
    fun q hq ↦ tttTransform_of_mem_Ioo μ hq.1 hq.2
  have hlim0 : Tendsto (tttTransform μ) (𝓝[>] 0) (𝓝 0) := by
    have hq0 : Tendsto μ.quantile (𝓝[>] 0) (𝓝 0) :=
      EReal.tendsto_coe.mp
        (Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos μ (ae_nonneg_of_Iio_zero h0) hpos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq0
      (Eventually.of_forall fun q ↦ tttTransform_nonneg h0 q) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    rw [tttTransform_of_mem_Ioo μ hq.1 hq.2]
    exact rmst_le (quantile_nonneg_of_Iio_zero h0 hq.1 hq.2)
  have hlim1 : Tendsto (tttTransform μ) (𝓝[<] 1) (𝓝 (∫ x : ℝ, x ∂μ)) := by
    have hint_q : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
      (Measure.integrableOn_quantile_iff μ).mpr hint
    have htail : Tendsto (fun q : ℝ ↦ ∫ y in Set.Ioo q 1, μ.quantile y) (𝓝[<] 1) (𝓝 0) := by
      have heq : ∀ᶠ q in 𝓝[<] (1 : ℝ), ∫ y in Set.Ioo q 1, μ.quantile y =
          ∫ y in Set.Ioo (0 : ℝ) 1, (Set.Ioi q).indicator μ.quantile y := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
        have hset : Set.Ioo q 1 = Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi q := by
          ext y
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hq.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
        rw [setIntegral_indicator measurableSet_Ioi, hset]
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖μ.quantile y‖)
        (Eventually.of_forall fun q ↦
          ((Measure.measurable_quantile μ).indicator measurableSet_Ioi).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _)
        hint_q.norm (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
          tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsLT hy.2) fun _ hq ↦
            (Set.indicator_of_notMem (not_lt.mpr hq.1.le) _).symm))
    have hew : Tendsto (excessWealth μ) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
        (Eventually.of_forall fun q ↦ excessWealth_nonneg h0 hint q) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
      rw [excessWealth_eq_quantile_integral h0 hint hq]
      have hprod : 0 ≤ (1 - q) * μ.quantile q :=
        mul_nonneg (sub_nonneg.mpr hq.2.le) (quantile_nonneg_of_Iio_zero h0 hq.1 hq.2)
      linarith
    have hsub := tendsto_const_nhds (x := ∫ x : ℝ, x ∂μ) |>.sub hew
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q _
    rw [excessWealth_def]
    ring
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · have h0' : ContinuousWithinAt (tttTransform μ) (Set.Ioi 0) 0 := by
      rwa [ContinuousWithinAt, tttTransform_zero]
    exact (continuousWithinAt_Ioi_iff_Ici.mp h0').mono Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · have h1' : ContinuousWithinAt (tttTransform μ) (Set.Iio 1) 1 := by
        rwa [ContinuousWithinAt, tttTransform_one]
      exact (continuousWithinAt_Iio_iff_Iic.mp h1').mono Set.Icc_subset_Iic_self
    · exact ((hIoo_cont.congr hIoo_eq).continuousAt (Ioo_mem_nhds hp0 hp1)).continuousWithinAt

/-- The TTT transform bundled as an element of `C(I, ℝ)`. -/
noncomputable def tttContinuousMap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) : C(I, ℝ) :=
  ⟨fun p : I ↦ tttTransform μ p,
    (continuousOn_tttTransform h0 hint hmono hpos).comp_continuous continuous_subtype_val
      fun p ↦ p.2⟩

@[simp]
theorem tttContinuousMap_apply {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (p : I) :
    tttContinuousMap h0 hint hmono hpos p = tttTransform μ p := by
  rfl

/-- Continuity of the excess wealth transform `W_μ` on `[0, 1]`. -/
theorem continuousOn_excessWealth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) :
    ContinuousOn (excessWealth μ) (Set.Icc 0 1) := by
  rw [show excessWealth μ = fun p ↦ (∫ x : ℝ, x ∂μ) - tttTransform μ p from
    funext (excessWealth_def μ)]
  exact continuousOn_const.sub (continuousOn_tttTransform h0 hint hmono hpos)

/-- The excess wealth transform bundled as an element of `C(I, ℝ)`. -/
noncomputable def excessWealthContinuousMap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) : C(I, ℝ) :=
  ⟨fun p : I ↦ excessWealth μ p,
    (continuousOn_excessWealth h0 hint hmono hpos).comp_continuous continuous_subtype_val
      fun p ↦ p.2⟩

@[simp]
theorem excessWealthContinuousMap_apply {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (p : I) :
    excessWealthContinuousMap h0 hint hmono hpos p = excessWealth μ p := by
  rfl

/-- Continuity of the scaled TTT transform `S_μ` on `[0, 1]` when `0 < ∫ x, x ∂μ`. -/
theorem continuousOn_scaledTttTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (_hm : 0 < ∫ x : ℝ, x ∂μ) :
    ContinuousOn (scaledTttTransform μ) (Set.Icc 0 1) := by
  rw [show scaledTttTransform μ = fun p ↦ tttTransform μ p / ∫ x : ℝ, x ∂μ from
    funext (scaledTttTransform_def μ)]
  exact (continuousOn_tttTransform h0 hint hmono hpos).div_const _

/-- The scaled TTT transform bundled as an element of `C(I, ℝ)`. -/
noncomputable def scaledTttContinuousMap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (hm : 0 < ∫ x : ℝ, x ∂μ) : C(I, ℝ) :=
  ⟨fun p : I ↦ scaledTttTransform μ p,
    (continuousOn_scaledTttTransform h0 hint hmono hpos hm).comp_continuous
      continuous_subtype_val fun p ↦ p.2⟩

@[simp]
theorem scaledTttContinuousMap_apply {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1))
    (hpos : ∀ x > 0, 0 < cdf μ x) (hm : 0 < ∫ x : ℝ, x ∂μ) (p : I) :
    scaledTttContinuousMap h0 hint hmono hpos hm p = scaledTttTransform μ p := by
  rfl

/-! ### Section 1 Erratum Disproof (L208) -/

/-- Counterexample to the Section 1 (line 208) display formula
`W_H(p) = E[max(Z, H⁻¹(p))]`: for `Exp(1)` at `p = 1/2`,
`W(1/2) = 1/2`, whereas `E[max(Z, log 2)] ≥ log 2 > 1/2`. -/
theorem erratum_L208_excessWealth_ne_integral_max :
    excessWealth (expMeasure 1) (1 / 2) ≠
      ∫ x : ℝ, max x ((expMeasure 1).quantile (1 / 2)) ∂expMeasure 1 := by
  have hW : excessWealth (expMeasure 1) (1 / 2) = 1 / 2 := by
    rw [excessWealth_expMeasure one_pos (by norm_num)]; norm_num
  have hq : (expMeasure 1).quantile (1 / 2) = Real.log 2 := by
    rw [TauCeti.Probability.quantile_expMeasure one_pos (by norm_num)]
    norm_num; rw [one_div, Real.log_inv, neg_neg]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hint_id : Integrable id (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
      (ae_of_all _ fun x ↦ pow_one x)
  have hle : Real.log 2 ≤ ∫ x : ℝ, max x (Real.log 2) ∂expMeasure 1 := by
    calc Real.log 2 = ∫ _ : ℝ, Real.log 2 ∂expMeasure 1 := by simp
      _ ≤ ∫ x : ℝ, max x (Real.log 2) ∂expMeasure 1 :=
        integral_mono (integrable_const _) (hint_id.sup (integrable_const _))
          fun x ↦ le_max_right x _
  rw [hW, hq]
  exact ne_of_lt ((by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le hle)

/-! ### Properties of Φ_r (Section 2, line 231, citing Proposition 1 of Lando et al.) -/

/-- `Φ_r(δ) ≥ 0` for all `r : ℝ≥0∞` and `δ : C(I, ℝ)`. -/
theorem phiFunctional_nonneg (r : ℝ≥0∞) (δ : C(I, ℝ)) : 0 ≤ phiFunctional r δ := by
  rw [phiFunctional_def]; exact ENNReal.toReal_nonneg

/-- `Φ_r(δ) = 0` whenever `δ ≤ 0` everywhere on `[0, 1]`. -/
theorem phiFunctional_zero_of_nonpos (r : ℝ≥0∞) {δ : C(I, ℝ)} (h : ∀ p : I, δ p ≤ 0) :
    phiFunctional r δ = 0 := by
  have hzero : posPartExt δ = 0 := funext fun x ↦ max_eq_left (h (Set.projIcc 0 1 zero_le_one x))
  rw [phiFunctional_def]; change (eLpNorm (posPartExt δ) r unitUniformMeasure).toReal = 0
  rw [hzero, eLpNorm_zero, ENNReal.toReal_zero]

/-- Property (1) of Φ_r (Section 2, line 231, citing Proposition 1 of Lando et al.):
if `δ(p) = 0` for all `p ∈ [0, 1]`, then `Φ_r(δ) = 0`. -/
theorem phiFunctional_zero_of_eq_zero (r : ℝ≥0∞) {δ : C(I, ℝ)} (h : ∀ p : I, δ p = 0) :
    phiFunctional r δ = 0 :=
  phiFunctional_zero_of_nonpos r fun p ↦ (h p).le

/-- Property (2) of Φ_r: if `δ₁ ≤ 0` on `[0, 1]`, then `Φ_r(δ₂) ≤ Φ_r(δ₂ - δ₁)` for `1 ≤ r`. -/
theorem phiFunctional_le_sub_of_nonpos {r : ℝ≥0∞} (_hr : 1 ≤ r) {δ₁ : C(I, ℝ)}
    (h₁ : ∀ p : I, δ₁ p ≤ 0) (δ₂ : C(I, ℝ)) :
    phiFunctional r δ₂ ≤ phiFunctional r (δ₂ - δ₁) := by
  rw [phiFunctional_def, phiFunctional_def]
  change (eLpNorm (posPartExt δ₂) r unitUniformMeasure).toReal ≤
    (eLpNorm (posPartExt (δ₂ - δ₁)) r unitUniformMeasure).toReal
  refine ENNReal.toReal_mono (eLpNorm_posPartExt_ne_top r _) ?_
  refine eLpNorm_mono_real (continuous_posPartExt δ₂).aestronglyMeasurable fun x ↦ ?_
  rw [Real.norm_of_nonneg (posPartExt_nonneg δ₂ x)]
  change max 0 (δ₂ (Set.projIcc 0 1 zero_le_one x)) ≤
    max 0 ((δ₂ - δ₁) (Set.projIcc 0 1 zero_le_one x))
  exact max_le_max_left 0 (by simp [h₁ (Set.projIcc 0 1 zero_le_one x)])

/-- Property (3) of Φ_r: if `0 < δ(p)` for some `p ∈ [0, 1]`, then `0 < Φ_r(δ)` for `1 ≤ r ≤ ∞`. -/
theorem phiFunctional_pos_of_exists_pos {r : ℝ≥0∞} (hr : 1 ≤ r) {δ : C(I, ℝ)}
    (h : ∃ p : I, 0 < δ p) : 0 < phiFunctional r δ := by
  obtain ⟨p₀, hp₀⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hnot_ae : ¬ posPartExt δ =ᵐ[unitUniformMeasure] 0 := by
    intro hae
    have hpos_val : 0 < posPartExt δ (p₀ : ℝ) := by
      rw [posPartExt, Set.projIcc_val]
      exact lt_max_of_lt_right hp₀
    let U : Set ℝ := {x : ℝ | 0 < posPartExt δ x}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_posPartExt δ)
    have hcl : (p₀ : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one' ℝ)]
      exact p₀.2
    obtain ⟨x₀, hx₀_U, hx₀_Ioo⟩ := mem_closure_iff.mp hcl U hU_open hpos_val
    have hopen_pos : 0 < volume (U ∩ Set.Ioo (0 : ℝ) 1) :=
      (hU_open.inter isOpen_Ioo).measure_pos volume ⟨x₀, hx₀_U, hx₀_Ioo⟩
    have hvol_eq :
        volume (U ∩ Set.Ioo (0 : ℝ) 1) = unitUniformMeasure (U ∩ Set.Ioo (0 : ℝ) 1) := by
      rw [unitUniformMeasure_eq_Ioo,
        Measure.restrict_apply (hU_open.inter isOpen_Ioo).measurableSet,
        Set.inter_assoc, Set.inter_self]
    have hsub : U ∩ Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | posPartExt δ x ≠ 0} :=
      fun _ hx ↦ hx.1.ne'
    have hzero_set : unitUniformMeasure {x : ℝ | posPartExt δ x ≠ 0} = 0 := ae_iff.mp hae
    rw [hvol_eq] at hopen_pos
    exact hopen_pos.not_ge ((measure_mono hsub).trans_eq hzero_set)
  have hne0 : eLpNorm (posPartExt δ) r unitUniformMeasure ≠ 0 := by
    rwa [ne_eq, eLpNorm_eq_zero_iff hr0]
  rw [phiFunctional_def]
  change 0 < (eLpNorm (posPartExt δ) r unitUniformMeasure).toReal
  exact ENNReal.toReal_pos hne0 (eLpNorm_posPartExt_ne_top r δ)

/-- Property (4) of Φ_r: `|Φ_r(δ₁) - Φ_r(δ₂)| ≤ ‖δ₁ - δ₂‖_∞` for all `1 ≤ r ≤ ∞`. -/
theorem abs_phiFunctional_sub_le {r : ℝ≥0∞} (hr : 1 ≤ r) (δ₁ δ₂ : C(I, ℝ)) :
    |phiFunctional r δ₁ - phiFunctional r δ₂| ≤ ‖δ₁ - δ₂‖ := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hle : ∀ a b : C(I, ℝ), phiFunctional r a ≤ phiFunctional r b + ‖a - b‖ := fun a b ↦ by
    have hpt : ∀ x : ℝ, ‖posPartExt a x‖ ≤ posPartExt b x + ‖a - b‖ := fun x ↦ by
      rw [Real.norm_of_nonneg (posPartExt_nonneg a x)]
      change max 0 (a (Set.projIcc 0 1 zero_le_one x)) ≤
        max 0 (b (Set.projIcc 0 1 zero_le_one x)) + ‖a - b‖
      refine max_le (add_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      have hdiff : (a - b) (Set.projIcc 0 1 zero_le_one x) ≤ ‖a - b‖ :=
        (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (a - b) _)
      rw [ContinuousMap.sub_apply] at hdiff
      linarith [le_max_right (0 : ℝ) (b (Set.projIcc 0 1 zero_le_one x))]
    have htri : eLpNorm (posPartExt b + fun _ ↦ ‖a - b‖) r unitUniformMeasure ≤
        eLpNorm (posPartExt b) r unitUniformMeasure +
          eLpNorm (fun _ : ℝ ↦ ‖a - b‖) r unitUniformMeasure :=
      eLpNorm_add_le hr
    have hconst : eLpNorm (fun _ : ℝ ↦ ‖a - b‖) r unitUniformMeasure = ENNReal.ofReal ‖a - b‖ := by
      rw [eLpNorm_const ‖a - b‖ hr0 (IsProbabilityMeasure.ne_zero unitUniformMeasure),
        measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (norm_nonneg _)]
    have hnorm_le : eLpNorm (posPartExt a) r unitUniformMeasure ≤
        eLpNorm (posPartExt b) r unitUniformMeasure + ENNReal.ofReal ‖a - b‖ :=
      (eLpNorm_mono_real (continuous_posPartExt a).aestronglyMeasurable hpt).trans
        (htri.trans_eq (by rw [hconst]))
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨eLpNorm_posPartExt_ne_top r b, ENNReal.ofReal_ne_top⟩) hnorm_le
    rw [ENNReal.toReal_add (eLpNorm_posPartExt_ne_top r b) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (norm_nonneg _)] at htoReal
    rw [phiFunctional_def, phiFunctional_def]
    exact htoReal
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [hle δ₁ δ₂]
  · linarith [hle δ₂ δ₁, norm_sub_rev δ₁ δ₂]

/-- `Φ_r` is `1`-Lipschitz on `C(I, ℝ)` for `1 ≤ r ≤ ∞`. -/
theorem lipschitzWith_phiFunctional {r : ℝ≥0∞} (hr : 1 ≤ r) :
    LipschitzWith 1 (phiFunctional r) := by
  refine LipschitzWith.of_dist_le_mul fun δ₁ δ₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact abs_phiFunctional_sub_le hr δ₁ δ₂

/-- Continuity of `Φ_r` on `C(I, ℝ)` for `1 ≤ r ≤ ∞`. -/
theorem continuous_phiFunctional {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Continuous (phiFunctional r) :=
  (lipschitzWith_phiFunctional hr).continuous

/-- Property (5) of Φ_r: positive homogeneity `c * Φ_r(δ) = Φ_r(c • δ)` for `0 ≤ c` and
all `r`. -/
theorem phiFunctional_smul (r : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) (δ : C(I, ℝ)) :
    c * phiFunctional r δ = phiFunctional r (c • δ) := by
  have hfun : posPartExt (c • δ) = c • posPartExt δ := by
    ext x
    change max 0 (c * δ (Set.projIcc 0 1 zero_le_one x)) =
      c * max 0 (δ (Set.projIcc 0 1 zero_le_one x))
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [phiFunctional_def, phiFunctional_def]
  change c * (eLpNorm (posPartExt δ) r unitUniformMeasure).toReal =
    (eLpNorm (posPartExt (c • δ)) r unitUniformMeasure).toReal
  rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hc, ENNReal.toReal_ofReal hc]

/-- Property (6) of Φ_r: convexity of `Φ_r` on `C(I, ℝ)` for `1 ≤ r ≤ ∞`. -/
theorem phiFunctional_convex {r : ℝ≥0∞} (hr : 1 ≤ r) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (δ₁ δ₂ : C(I, ℝ)) :
    phiFunctional r (β • δ₂ + (1 - β) • δ₁) ≤
      β * phiFunctional r δ₂ + (1 - β) * phiFunctional r δ₁ := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hpt : ∀ x : ℝ, ‖posPartExt (β • δ₂ + (1 - β) • δ₁) x‖ ≤
      posPartExt (β • δ₂) x + posPartExt ((1 - β) • δ₁) x := fun x ↦ by
    rw [Real.norm_of_nonneg (posPartExt_nonneg _ x)]
    change max 0 (β * δ₂ (Set.projIcc 0 1 zero_le_one x) +
        (1 - β) * δ₁ (Set.projIcc 0 1 zero_le_one x)) ≤
      max 0 (β * δ₂ (Set.projIcc 0 1 zero_le_one x)) +
        max 0 ((1 - β) * δ₁ (Set.projIcc 0 1 zero_le_one x))
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hnorm : eLpNorm (posPartExt (β • δ₂ + (1 - β) • δ₁)) r unitUniformMeasure ≤
      eLpNorm (posPartExt (β • δ₂)) r unitUniformMeasure +
        eLpNorm (posPartExt ((1 - β) • δ₁)) r unitUniformMeasure :=
    (eLpNorm_mono_real (continuous_posPartExt _).aestronglyMeasurable hpt).trans
      (eLpNorm_add_le (f := posPartExt (β • δ₂)) (g := posPartExt ((1 - β) • δ₁)) hr)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨eLpNorm_posPartExt_ne_top r _, eLpNorm_posPartExt_ne_top r _⟩) hnorm
  rw [ENNReal.toReal_add (eLpNorm_posPartExt_ne_top r _) (eLpNorm_posPartExt_ne_top r _)]
    at htoReal
  rw [phiFunctional_smul r hβ₀ δ₂, phiFunctional_smul r h1β δ₁, phiFunctional_def,
    phiFunctional_def, phiFunctional_def]
  exact htoReal

/-- Property (7) of Φ_r: monotonicity in the exponent `1 ≤ r ≤ s ≤ ∞`. -/
theorem phiFunctional_mono_exponent {r s : ℝ≥0∞} (_hr : 1 ≤ r) (hrs : r ≤ s) (δ : C(I, ℝ)) :
    phiFunctional r δ ≤ phiFunctional s δ := by
  rw [phiFunctional_def, phiFunctional_def]
  exact ENNReal.toReal_mono (eLpNorm_posPartExt_ne_top s δ)
    (eLpNorm_le_eLpNorm_of_exponent_le hrs)

private lemma not_forall_ge_iff_phiFunctional_pos {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = g p - f p) :
    ¬ (∀ p ∈ Set.Icc (0 : ℝ) 1, g p ≤ f p) ↔ 0 < phiFunctional r δ := by
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨p, hp, hlt⟩ := hnot
    exact phiFunctional_pos_of_exists_pos hr ⟨⟨p, hp⟩, by rw [hδ ⟨p, hp⟩]; linarith⟩
  · intro hpos hdom
    exact hpos.ne'
      (phiFunctional_zero_of_nonpos r fun p ↦ by rw [hδ p]; linarith [hdom p p.2])

private lemma forall_ge_iff_phiFunctional_eq_zero {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f g : ℝ → ℝ} {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = g p - f p) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, g p ≤ f p) ↔ phiFunctional r δ = 0 := by
  have hiff := not_congr (not_forall_ge_iff_phiFunctional_pos hr hδ)
  rw [not_not] at hiff
  exact hiff.trans
    ⟨fun h ↦ le_antisymm (not_lt.mp h) (phiFunctional_nonneg r δ), fun h ↦ h.not_gt⟩

/-- Equivalence (L255): `¬ TttOrderDom μ ν ↔ 0 < Φ_r(T_ν - T_μ)` for `1 ≤ r ≤ ∞`. -/
theorem not_tttOrderDom_iff_phiFunctional_pos {μ ν : Measure ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = tttTransform ν p - tttTransform μ p) :
    ¬ TttOrderDom μ ν ↔ 0 < phiFunctional r δ := by
  rw [tttOrderDom_iff]; exact not_forall_ge_iff_phiFunctional_pos hr hδ

/-- Equivalence `TttOrderDom μ ν ↔ Φ_r(T_ν - T_μ) = 0` for `1 ≤ r ≤ ∞`. -/
theorem tttOrderDom_iff_phiFunctional_eq_zero {μ ν : Measure ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = tttTransform ν p - tttTransform μ p) :
    TttOrderDom μ ν ↔ phiFunctional r δ = 0 := by
  rw [tttOrderDom_iff]; exact forall_ge_iff_phiFunctional_eq_zero hr hδ

/-- Equivalence (L351): `¬ ExcessWealthDom μ ν ↔ 0 < Φ_r(W_ν - W_μ)` for `1 ≤ r ≤ ∞`. -/
theorem not_excessWealthDom_iff_phiFunctional_pos {μ ν : Measure ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = excessWealth ν p - excessWealth μ p) :
    ¬ ExcessWealthDom μ ν ↔ 0 < phiFunctional r δ := by
  rw [excessWealthDom_iff]; exact not_forall_ge_iff_phiFunctional_pos hr hδ

/-- Equivalence `ExcessWealthDom μ ν ↔ Φ_r(W_ν - W_μ) = 0` for `1 ≤ r ≤ ∞`. -/
theorem excessWealthDom_iff_phiFunctional_eq_zero {μ ν : Measure ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {δ : C(I, ℝ)} (hδ : ∀ p : I, δ p = excessWealth ν p - excessWealth μ p) :
    ExcessWealthDom μ ν ↔ phiFunctional r δ = 0 := by
  rw [excessWealthDom_iff]; exact forall_ge_iff_phiFunctional_eq_zero hr hδ

/-! ### NBUE Characterizations (Section 1 L224, Section 4 L327–331) -/

/-- NBUE characterization via the scaled TTT transform (L327):
`IsNBUE μ ↔ ∀ p ∈ [0, 1], p ≤ S_μ(p)`. -/
theorem isNBUE_iff_scaledTttTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (_hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNBUE μ ↔ ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ scaledTttTransform μ p := by
  rw [isNBUE_iff, tttOrderDom_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [tttTransform_expMeasure_one hp, tttTransform_map_div h0 hm hp, scaledTttTransform_def]

/-- Equivalence between `∀ p ∈ [0, 1], p ≤ S_μ(p)` and the mean residual life inequality
`∀ t ≥ 0, S_μ(t) > 0 → m_μ(t) ≤ μ_F` (L327–331). -/
theorem scaledTttTransform_ge_id_iff_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, p ≤ scaledTttTransform μ p) ↔
      ∀ t ≥ 0, 0 < survivalFun μ t → meanResidualLife μ t ≤ ∫ x : ℝ, x ∂μ := by
  set m : ℝ := ∫ x : ℝ, x ∂μ
  have hiff_ew : ∀ p : ℝ, p ≤ scaledTttTransform μ p ↔ excessWealth μ p ≤ (1 - p) * m := fun p ↦ by
    rw [scaledTttTransform_def, le_div_iff₀ hm, excessWealth_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · intro h t ht ht_pos
    rw [meanResidualLife_def, div_le_iff₀ ht_pos]
    set p : ℝ := cdf μ t
    have hp0 : 0 ≤ p := cdf_nonneg μ t
    have hp1 : p < 1 := survivalFun_pos_iff_cdf_lt_one.mp ht_pos
    have h1p : 1 - p = survivalFun μ t := (survivalFun_def μ t).symm
    rcases eq_or_lt_of_le hp0 with hp_eq0 | hp_pos
    · have hS1 : survivalFun μ t = 1 := by rw [← h1p, ← hp_eq0, sub_zero]
      rw [hS1, mul_one, show m = ∫ x : ℝ, x ∂μ from rfl,
        ← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
      exact setIntegral_mono_set (integrableOn_survivalFun_Ioi_zero hint)
        (Eventually.of_forall fun u ↦ survivalFun_nonneg μ u)
        (Eventually.of_forall (Set.Ioi_subset_Ioi ht))
    · have hew := (hiff_ew p).mp (h p ⟨hp0, hp1.le⟩)
      rw [h1p, excessWealth_eq_integral_survivalFun h0 hint ⟨hp_pos, hp1⟩,
        mul_comm (survivalFun μ t) m] at hew
      have hq_le : μ.quantile p ≤ t := (Measure.quantile_le_iff μ hp_pos hp1).mpr le_rfl
      refine (setIntegral_mono_set (integrableOn_survivalFun_Ioi hint (μ.quantile p))
        (Eventually.of_forall fun u ↦ survivalFun_nonneg μ u)
        (Eventually.of_forall (Set.Ioi_subset_Ioi hq_le))).trans hew
  · intro h p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · rw [scaledTttTransform_zero]
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · rw [scaledTttTransform_def, tttTransform_one, div_self hm.ne']
      · rw [hiff_ew p, excessWealth_eq_integral_survivalFun h0 hint ⟨hp0, hp1⟩]
        set q : ℝ := μ.quantile p
        have hq0 : 0 ≤ q := quantile_nonneg_of_Iio_zero h0 hp0 hp1
        rcases (survivalFun_nonneg μ q).eq_or_lt with hSq0 | hSq_pos
        · have hzero : ∫ u in Set.Ioi q, survivalFun μ u = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
              le_antisymm ((antitone_survivalFun μ (Set.mem_Ioi.mp hu).le).trans hSq0.symm.le)
                (survivalFun_nonneg μ u)
          rw [hzero]
          exact mul_nonneg (sub_nonneg.mpr hp1.le) hm.le
        · have hmrl := h q hq0 hSq_pos
          rw [← survivalFun_mul_meanResidualLife_eq hSq_pos]
          have hSle : survivalFun μ q ≤ 1 - p := by
            rw [survivalFun_def]
            exact sub_le_sub_left (Measure.le_cdf_quantile μ hp1) 1
          exact (mul_le_mul_of_nonneg_left hmrl hSq_pos.le).trans
            (mul_le_mul_of_nonneg_right hSle hm.le)

/-- Mean residual life characterization of `IsNBUE` (Section 4):
`IsNBUE μ ↔ ∀ t ≥ 0, S_μ(t) > 0 → m_μ(t) ≤ μ_F`. -/
theorem isNBUE_iff_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNBUE μ ↔ ∀ t ≥ 0, 0 < survivalFun μ t → meanResidualLife μ t ≤ ∫ x : ℝ, x ∂μ :=
  (isNBUE_iff_scaledTttTransform h0 hint hm).trans
    (scaledTttTransform_ge_id_iff_meanResidualLife h0 hint hm)

/-- Equivalence (L331): `¬ IsNBUE μ ↔ 0 < Φ_r(id - S_μ)` for `1 ≤ r ≤ ∞`. -/
theorem not_isNBUE_iff_phiFunctional_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {δ : C(I, ℝ)}
    (hδ : ∀ p : I, δ p = (p : ℝ) - scaledTttTransform μ p) :
    ¬ IsNBUE μ ↔ 0 < phiFunctional r δ := by
  rw [isNBUE_iff_scaledTttTransform h0 hint hm]; exact not_forall_ge_iff_phiFunctional_pos hr hδ

/-- Equivalence `IsNBUE μ ↔ Φ_r(id - S_μ) = 0` for `1 ≤ r ≤ ∞`. -/
theorem isNBUE_iff_phiFunctional_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ)
    {r : ℝ≥0∞} (hr : 1 ≤ r) {δ : C(I, ℝ)}
    (hδ : ∀ p : I, δ p = (p : ℝ) - scaledTttTransform μ p) :
    IsNBUE μ ↔ phiFunctional r δ = 0 := by
  rw [isNBUE_iff_scaledTttTransform h0 hint hm]; exact forall_ge_iff_phiFunctional_eq_zero hr hδ

/-! ### Stochastic order, NBU/NWU, NWUE, and scale-invariance bridges (L217, L391) -/

/-- The usual stochastic order `ν ≤_{st} μ` implies the TTT order `μ ≥_{ttt} ν` (Section 1,
line 217). -/
theorem tttOrderDom_of_stochOrderLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    (hμint : Integrable id μ) (hνint : Integrable id ν) (hst : StochOrderLe ν μ) :
    TttOrderDom μ ν := by
  have hqt : ∀ u : ℝ, 0 < u → u < 1 → ν.quantile u ≤ μ.quantile u :=
    stochOrderLe_iff_quantile_le.mp hst
  rw [tttOrderDom_iff]
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [tttTransform_one, tttTransform_one, ← Measure.setIntegral_quantile_eq_integral ν,
        ← Measure.setIntegral_quantile_eq_integral μ]
      exact setIntegral_mono_on ((Measure.integrableOn_quantile_iff ν).mpr hνint)
        ((Measure.integrableOn_quantile_iff μ).mpr hμint) measurableSet_Ioo
        fun y hy ↦ hqt y hy.1 hy.2
    · rw [tttTransform_eq_quantile_integral hν0 hνint ⟨hp0, hp1⟩,
        tttTransform_eq_quantile_integral hμ0 hμint ⟨hp0, hp1⟩]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hqt p hp0 hp1) (sub_nonneg.mpr hp1.le))
      exact setIntegral_mono_on
        (((Measure.integrableOn_quantile_iff ν).mpr hνint).mono_set
          (Set.Ioo_subset_Ioo_right hp1.le))
        (((Measure.integrableOn_quantile_iff μ).mpr hμint).mono_set
          (Set.Ioo_subset_Ioo_right hp1.le))
        measurableSet_Ioo fun y hy ↦ hqt y hy.1 (hy.2.trans hp1)

/-- Every NBU probability law on `[0, ∞)` with finite positive mean is NBUE (Section 1, L224). -/
theorem isNBUE_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNBUE μ :=
  (isNBUE_iff_meanResidualLife h0 hint hm).mpr fun _ ht _ht_pos ↦
    meanResidualLife_le_integral_of_isNBU h0 hint ht

/-- NWUE characterization via the scaled TTT transform (L391):
`IsNWUE μ ↔ ∀ p ∈ [0, 1], S_μ(p) ≤ p`. -/
theorem isNWUE_iff_scaledTttTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (_hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNWUE μ ↔ ∀ p ∈ Set.Icc (0 : ℝ) 1, scaledTttTransform μ p ≤ p := by
  rw [isNWUE_iff, tttOrderDom_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [tttTransform_expMeasure_one hp, tttTransform_map_div h0 hm hp, scaledTttTransform_def]

/-- Equivalence between `∀ p ∈ [0, 1], S_μ(p) ≤ p` and the mean residual life inequality
`∀ t ≥ 0, S_μ(t) > 0 → μ_F ≤ m_μ(t)` (L391). -/
theorem scaledTttTransform_le_id_iff_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, scaledTttTransform μ p ≤ p) ↔
      ∀ t ≥ 0, 0 < survivalFun μ t → ∫ x : ℝ, x ∂μ ≤ meanResidualLife μ t := by
  set m : ℝ := ∫ x : ℝ, x ∂μ
  constructor
  · intro h t ht ht_pos
    rw [meanResidualLife_def, le_div_iff₀ ht_pos]
    set p₀ : ℝ := cdf μ t
    have hp₀_lt1 : p₀ < 1 := survivalFun_pos_iff_cdf_lt_one.mp ht_pos
    have hsplit : m = rmst μ t + ∫ u in Set.Ioi t, survivalFun μ u := by
      rw [show m = ∫ u in Set.Ioi 0, survivalFun μ u from
          (integral_survivalFun_Ioi_zero_eq_integral h0 hint).symm,
        ← Set.Ioc_union_Ioi_eq_Ioi ht,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_survivalFun_Ioc μ 0 t) (integrableOn_survivalFun_Ioi hint t),
        rmst_def]
    have hbound : ∀ p ∈ Set.Ioo p₀ 1, (1 - p) * m ≤ ∫ u in Set.Ioi t, survivalFun μ u := by
      intro p hp
      have hp0 : 0 < p := (cdf_nonneg μ t).trans_lt hp.1
      have hp1 : p < 1 := hp.2
      have hqt : t < μ.quantile p := by
        by_contra hle
        exact hp.1.not_ge ((Measure.quantile_le_iff μ hp0 hp1).mp (not_lt.mp hle))
      have hrmst : rmst μ t ≤ tttTransform μ p := by
        rw [tttTransform_of_mem_Ioo μ hp0 hp1]
        exact monotone_rmst μ hqt.le
      have hTp : tttTransform μ p ≤ p * m :=
        (div_le_iff₀ hm).mp (by simpa [scaledTttTransform_def] using h p ⟨hp0.le, hp1.le⟩)
      linarith
    have htend : Tendsto (fun p : ℝ ↦ (1 - p) * m) (𝓝[>] p₀) (𝓝 ((1 - p₀) * m)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
    have hlim := le_of_tendsto htend
      (mem_of_superset (Ioo_mem_nhdsGT hp₀_lt1) fun _ hx ↦ hbound _ hx)
    have hS : survivalFun μ t = 1 - p₀ := survivalFun_def μ t
    simpa only [← hS, mul_comm m _] using hlim
  · intro h p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · rw [scaledTttTransform_zero]
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · rw [scaledTttTransform_def, tttTransform_one, div_self hm.ne']
      · rw [scaledTttTransform_def, div_le_iff₀ hm]
        have hew : (1 - p) * m ≤ excessWealth μ p := by
          rw [excessWealth_eq_integral_survivalFun h0 hint ⟨hp0, hp1⟩]
          set q : ℝ := μ.quantile p
          rcases (quantile_nonneg_of_Iio_zero h0 hp0 hp1).eq_or_lt with hq0 | hq_pos
          · rw [show q = 0 from hq0.symm, integral_survivalFun_Ioi_zero_eq_integral h0 hint]
            exact mul_le_of_le_one_left hm.le (by linarith)
          · have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) q,
                (1 - p) * m ≤ (q - t) + ∫ u in Set.Ioi q, survivalFun μ u := by
              intro t ht
              have hcdf_lt : cdf μ t < p := by
                by_contra hle
                exact ht.2.not_ge ((Measure.quantile_le_iff μ hp0 hp1).mpr (not_lt.mp hle))
              have hS_ge : 1 - p ≤ survivalFun μ t := by
                rw [survivalFun_def]; exact sub_le_sub_left hcdf_lt.le 1
              have hSt_pos : 0 < survivalFun μ t := (sub_pos.mpr hp1).trans_le hS_ge
              have hmrl : survivalFun μ t * m ≤ ∫ u in Set.Ioi t, survivalFun μ u := by
                have := h t ht.1.le hSt_pos
                rwa [meanResidualLife_def, le_div_iff₀ hSt_pos, mul_comm m _] at this
              have hsplit_t : ∫ u in Set.Ioi t, survivalFun μ u =
                  (∫ u in Set.Ioc t q, survivalFun μ u) + ∫ u in Set.Ioi q, survivalFun μ u := by
                rw [← Set.Ioc_union_Ioi_eq_Ioi ht.2.le,
                  setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
                    (integrableOn_survivalFun_Ioc μ t q) (integrableOn_survivalFun_Ioi hint q)]
              have hIoc_le : ∫ u in Set.Ioc t q, survivalFun μ u ≤ q - t := by
                refine (setIntegral_mono_on (integrableOn_survivalFun_Ioc μ t q)
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun u _ ↦ survivalFun_le_one μ u).trans_eq ?_
                simp [Real.volume_real_Ioc_of_le ht.2.le]
              exact (mul_le_mul_of_nonneg_right hS_ge hm.le).trans
                (hmrl.trans (hsplit_t ▸ add_le_add hIoc_le le_rfl))
            have htend : Tendsto (fun t : ℝ ↦ (q - t) + ∫ u in Set.Ioi q, survivalFun μ u)
                (𝓝[<] q) (𝓝 (0 + ∫ u in Set.Ioi q, survivalFun μ u)) := by
              have hc : Continuous (fun t : ℝ ↦ (q - t) + ∫ u in Set.Ioi q, survivalFun μ u) := by
                fun_prop
              simpa [sub_self] using (hc.tendsto q).mono_left nhdsWithin_le_nhds
            simpa only [zero_add] using ge_of_tendsto htend
              (mem_of_superset (Ioo_mem_nhdsLT hq_pos) fun _ hx ↦ hbound _ hx)
        rw [excessWealth_def] at hew
        linarith

/-- Mean residual life characterization of `IsNWUE` (Section 6.2, line 391):
`IsNWUE μ ↔ ∀ t ≥ 0, S_μ(t) > 0 → μ_F ≤ m_μ(t)`. -/
theorem isNWUE_iff_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNWUE μ ↔ ∀ t ≥ 0, 0 < survivalFun μ t → ∫ x : ℝ, x ∂μ ≤ meanResidualLife μ t :=
  (isNWUE_iff_scaledTttTransform h0 hint hm).trans
    (scaledTttTransform_le_id_iff_meanResidualLife h0 hint hm)

/-- Every NWU probability law on `[0, ∞)` with finite positive mean is NWUE. -/
theorem isNWUE_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ) :
    IsNWUE μ :=
  (isNWUE_iff_meanResidualLife h0 hint hm).mpr fun _ ht ht_pos ↦
    integral_le_meanResidualLife_of_isNWU h0 hint ht ht_pos

/-- Positive scaling equivariance of `tttTransform`: `T_{cX}(p) = c * T_X(p)` for `0 < c`. -/
theorem tttTransform_map_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    tttTransform (μ.map fun x ↦ c * x) p = c * tttTransform μ p := by
  have hfun : (fun x : ℝ ↦ c * x) = fun x ↦ x / c⁻¹ := by ext x; rw [div_inv_eq_mul, mul_comm]
  rw [hfun, tttTransform_map_div h0 (inv_pos.mpr hc) hp, div_inv_eq_mul, mul_comm]

/-- Positive scaling equivariance of `scaledTttTransform`: `S_{cX}(p) = S_X(p)` for `0 < c`. -/
theorem scaledTttTransform_map_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {c : ℝ} (hc : 0 < c) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    scaledTttTransform (μ.map fun x ↦ c * x) p = scaledTttTransform μ p := by
  rw [scaledTttTransform_def, scaledTttTransform_def, tttTransform_map_mul h0 hc hp]
  have hmean : ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ c * x) = c * ∫ x : ℝ, x ∂μ := by
    change ∫ y : ℝ, id y ∂(μ.map fun x : ℝ ↦ c * x) = c * ∫ x : ℝ, x ∂μ
    rw [integral_map (measurable_const_mul c).aemeasurable aestronglyMeasurable_id]
    simpa only [id_eq] using integral_const_mul c (fun x : ℝ ↦ x)
  rw [hmean, mul_div_mul_left _ _ hc.ne']

/-- Scale invariance of `IsNBUE` under `x ↦ c * x` for `c > 0` (Section 6.2, line 391). -/
theorem isNBUE_map_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ)
    {c : ℝ} (hc : 0 < c) :
    IsNBUE (μ.map fun x ↦ c * x) ↔ IsNBUE μ := by
  let ν : Measure ℝ := μ.map fun x ↦ c * x
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    have hpre : ((fun x : ℝ ↦ c * x) ⁻¹' Set.Iio 0) = Set.Iio 0 := by
      ext x; exact mul_neg_iff.trans (by simp [hc, hc.not_gt])
    rw [hpre, h0]
  have hνint : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr
      (by simpa [Function.comp_def] using hint.const_mul c)
  have hνm : 0 < ∫ y : ℝ, y ∂ν := by
    have hmean : ∫ y : ℝ, y ∂ν = c * ∫ x : ℝ, x ∂μ := by
      change ∫ y : ℝ, id y ∂(μ.map fun x : ℝ ↦ c * x) = c * ∫ x : ℝ, x ∂μ
      rw [integral_map hmeas.aemeasurable aestronglyMeasurable_id]
      simpa only [id_eq] using integral_const_mul c (fun x : ℝ ↦ x)
    rw [hmean]; positivity
  rw [isNBUE_iff_scaledTttTransform hν0 hνint hνm, isNBUE_iff_scaledTttTransform h0 hint hm]
  exact forall₂_congr fun p hp ↦ by rw [scaledTttTransform_map_mul h0 hc hp]

/-- Scale invariance of `IsNWUE` under `x ↦ c * x` for `c > 0` (Section 6.2, line 391). -/
theorem isNWUE_map_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hm : 0 < ∫ x : ℝ, x ∂μ)
    {c : ℝ} (hc : 0 < c) :
    IsNWUE (μ.map fun x ↦ c * x) ↔ IsNWUE μ := by
  let ν : Measure ℝ := μ.map fun x ↦ c * x
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    have hpre : ((fun x : ℝ ↦ c * x) ⁻¹' Set.Iio 0) = Set.Iio 0 := by
      ext x; exact mul_neg_iff.trans (by simp [hc, hc.not_gt])
    rw [hpre, h0]
  have hνint : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr
      (by simpa [Function.comp_def] using hint.const_mul c)
  have hνm : 0 < ∫ y : ℝ, y ∂ν := by
    have hmean : ∫ y : ℝ, y ∂ν = c * ∫ x : ℝ, x ∂μ := by
      change ∫ y : ℝ, id y ∂(μ.map fun x : ℝ ↦ c * x) = c * ∫ x : ℝ, x ∂μ
      rw [integral_map hmeas.aemeasurable aestronglyMeasurable_id]
      simpa only [id_eq] using integral_const_mul c (fun x : ℝ ↦ x)
    rw [hmean]; positivity
  rw [isNWUE_iff_scaledTttTransform hν0 hνint hνm, isNWUE_iff_scaledTttTransform h0 hint hm]
  exact forall₂_congr fun p hp ↦ by rw [scaledTttTransform_map_mul h0 hc hp]

end Papers.arxiv_2310_13339
