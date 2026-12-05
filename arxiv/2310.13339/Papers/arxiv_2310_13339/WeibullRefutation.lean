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
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Weibull Counterexample Refuting Theorem 1, Corollary 1, and Corollary 2 under `SatisfiesAss1Real`

We prove that `weibullMeasure 2 1` satisfies `SatisfiesAss1Real`, yet Theorem 1, Corollary 1, and
Corollary 2 fail under independent sampling from `weibullMeasure 2 1`: none of the normalized
empirical processes `Δ_{n,n}^{ttt}`, `s_n^F`, `t_n^F`, or `Δ_{n,n}^{ew}` converges in
distribution in `C([0, 1], ℝ)` to any limit random element `Z`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval ENNReal Topology

/-! ### `weibullMeasure 2 1` satisfies `SatisfiesAss1Real` -/

private lemma cdf_weibull_two_one (x : ℝ) :
    cdf (weibullMeasure 2 1) x = if x ≤ 0 then 0 else 1 - Real.exp (-x ^ 2) := by
  rw [cdf_weibullMeasure_eq (by norm_num) (by norm_num)]; simp only [div_one, Real.rpow_two]

private lemma weibullPDFReal_two_one_eq (x : ℝ) :
    (if 0 ≤ x then weibullPDFReal 2 1 x else 0) =
      2 * max 0 x * Real.exp (-(max 0 x) ^ 2) := by
  by_cases hx : 0 < x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h,
      weibullPDFReal_of_pos (by norm_num) (by norm_num) hx, max_eq_right hx.le]
    norm_num [Real.rpow_two]
  · have hxle : x ≤ 0 := not_lt.mp hx
    rw [max_eq_left hxle]; split_ifs <;> simp [weibullPDFReal_of_nonpos hxle]

private lemma hasDerivAt_cdf_weibull_two_one (x : ℝ) :
    HasDerivAt (cdf (weibullMeasure 2 1)) (if 0 ≤ x then weibullPDFReal 2 1 x else 0) x := by
  rw [show (cdf (weibullMeasure 2 1) : ℝ → ℝ) =
      fun y ↦ if y ≤ 0 then 0 else 1 - Real.exp (-y ^ 2) from funext cdf_weibull_two_one,
    weibullPDFReal_two_one_eq]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y (hy : y < 0) ↦ by simp [hy.le])
  · rw [max_self, mul_zero, zero_mul, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Metric.eventually_nhds_iff.mpr ⟨c, hc, fun y hy ↦ ?_⟩
    simp only [sub_zero, smul_zero, le_refl, ↓reduceIte, Real.norm_eq_abs]
    rw [Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ↓reduceIte, abs_zero]; exact mul_nonneg hc.le (abs_nonneg y)
    · have h1 : 0 ≤ 1 - Real.exp (-y ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y)))
      simp only [hy0, ↓reduceIte, abs_of_nonneg h1]
      exact ((by linarith [Real.add_one_le_exp (-y ^ 2)] :
        1 - Real.exp (-y ^ 2) ≤ y ^ 2).trans_eq (sq_abs y).symm).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg y))
  · rw [max_eq_right hx.le]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y ^ 2)) (2 * x * Real.exp (-x ^ 2)) x := by
      simpa using ((hasDerivAt_pow 2 x).neg.exp.const_sub 1).congr_deriv (by dsimp; ring)
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ by simp [not_le.mpr hy])

/-- `weibullMeasure 2 1` satisfies `SatisfiesAss1Real` with density `weibullPDFReal 2 1`. -/
theorem satisfiesAss1Real_weibull_two_one :
    SatisfiesAss1Real (weibullMeasure 2 1) (weibullPDFReal 2 1) where
  isProb := isProbabilityMeasure_weibullMeasure (by norm_num) (by norm_num)
  support_nonneg := measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero 2 1)
  cdf_zero := by simp [cdf_weibull_two_one]
  eq_withDensity := by
    rw [weibullMeasure_def]; congr 1; funext x; rw [weibullPDF_eq_ofReal]
    split_ifs with hx <;> [rfl; rw [weibullPDFReal_of_nonpos (not_le.mp hx).le]]
  contDiff_cdf := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cdf_weibull_two_one x).differentiableAt, ?_⟩
    rw [show deriv (cdf (weibullMeasure 2 1)) =
        fun x ↦ 2 * max 0 x * Real.exp (-(max 0 x) ^ 2) from
      funext fun x ↦ by rw [(hasDerivAt_cdf_weibull_two_one x).deriv, weibullPDFReal_two_one_eq]]
    fun_prop
  hasDerivAt_cdf := hasDerivAt_cdf_weibull_two_one
  pos_density := fun _ hx ↦ (weibullPDFReal_pos_iff (by norm_num) (by norm_num)).mpr hx
  finite_moment_two_add := by
    refine ⟨1, one_pos, (integrable_pow_weibullMeasure 2 1 3).congr ?_⟩
    filter_upwards [ae_pos_weibullMeasure 2 1] with x hx
    norm_num [abs_of_pos hx, Real.rpow_natCast]

/-! ### Continuity and quantile bounds for `tttTransform (weibullMeasure 2 1)` -/

private lemma strictMonoOn_cdf_weibull_two_one :
    StrictMonoOn (cdf (weibullMeasure 2 1)) (cdf (weibullMeasure 2 1) ⁻¹' Set.Ioo 0 1) := by
  intro a ha b _ hab
  have ha_pos : 0 < a := by
    by_contra ha0; exact ha.1.ne' (by simp [cdf_weibull_two_one, not_lt.mp ha0])
  simp only [cdf_weibull_two_one, ha_pos.not_ge, (ha_pos.trans hab).not_ge, ↓reduceIte]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg (sq_lt_sq' (by linarith) hab))]

private lemma quantile_weibull_two_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (weibullMeasure 2 1).quantile p = Real.sqrt (-Real.log (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hneg : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg h1p (sub_lt_self 1 hp0))
  refine Measure.quantile_eq_of_cdf_eq (weibullMeasure 2 1) strictMonoOn_cdf_weibull_two_one ?_
    ⟨hp0, hp1⟩
  simp [cdf_weibull_two_one, (Real.sqrt_pos.mpr hneg).not_ge, Real.sq_sqrt hneg.le,
    Real.exp_log h1p]

private lemma tttTransform_weibull_two_one_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ tttTransform (weibullMeasure 2 1) p ∧
      tttTransform (weibullMeasure 2 1) p ≤ Real.sqrt (-Real.log (1 - p)) := by
  rw [tttTransform_of_mem_Ioo _ hp0 hp1, quantile_weibull_two_one hp0 hp1]
  exact ⟨rmst_nonneg _ _, rmst_le (Real.sqrt_nonneg _)⟩

private lemma sqrt_mul_tttTransform_weibull_two_one_one_div_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (n : ℝ) * tttTransform (weibullMeasure 2 1) (1 / (n : ℝ)) ≤ Real.sqrt 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hp1 : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 1 < n))
  have hlog : -Real.log (1 - 1 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
    rw [← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hp1))
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
    have hid : (1 - 1 / (n : ℝ))⁻¹ - 1 = 1 / ((n : ℝ) - 1) := by
      field_simp [hn_pos.ne', hn1.ne']; ring
    have h2 : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hn1 hn_pos]; linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]
    linarith
  refine (mul_le_mul_of_nonneg_left ((tttTransform_weibull_two_one_bounds hp0 hp1).2.trans
    (Real.sqrt_le_sqrt hlog)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']

private lemma lipschitzWith_rmst (μ : Measure ℝ) : LipschitzWith 1 (rmst μ) := by
  refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ ↦ ?_
  wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
  · rw [dist_comm, dist_comm τ₁]; exact this τ₂ τ₁ (le_of_not_ge hle)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm τ₁,
    abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (monotone_rmst μ hle))]
  rcases le_or_gt τ₂ 0 with hτ₂ | hτ₂
  · rw [rmst_of_nonpos hτ₂, rmst_of_nonpos (hle.trans hτ₂), sub_zero]; linarith
  · rcases le_or_gt τ₁ 0 with hτ₁ | hτ₁
    · rw [rmst_of_nonpos hτ₁, sub_zero]; exact (rmst_le hτ₂.le).trans (by linarith)
    · have hdiff : rmst μ τ₂ - rmst μ τ₁ = ∫ t in Set.Ioc τ₁ τ₂, survivalFun μ t := by
        rw [rmst_def, rmst_def, ← Set.Ioc_union_Ioc_eq_Ioc hτ₁.le hle,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (integrableOn_survivalFun_Ioc μ 0 τ₁) (integrableOn_survivalFun_Ioc μ τ₁ τ₂)]
        ring
      rw [hdiff]
      exact ((setIntegral_mono_on (integrableOn_survivalFun_Ioc μ τ₁ τ₂)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun t _ ↦ survivalFun_le_one μ t).trans_eq (by simp [Real.volume_real_Ioc_of_le hle]))

/-- `tttTransform (weibullMeasure 2 1)` is continuous on `unitInterval`. -/
theorem continuous_tttTransform_weibull_two_one :
    Continuous (fun p : I ↦ tttTransform (weibullMeasure 2 1) p) := by
  refine continuousOn_iff_continuous_domRestrict.mp fun p (hmem : p ∈ Set.Icc (0 : ℝ) 1) ↦ ?_
  rcases eq_or_lt_of_le hmem.1 with rfl | hp0
  · rw [ContinuousWithinAt, tttTransform_zero]
    have hcont : ContinuousAt (fun q : ℝ ↦ Real.sqrt (-Real.log (1 - q))) 0 :=
      ContinuousAt.sqrt (((continuous_const.sub continuous_id).continuousAt).log (by norm_num)).neg
    have hlim0 : Tendsto (fun q : ℝ ↦ Real.sqrt (-Real.log (1 - q))) (𝓝[I] 0) (𝓝 0) := by
      convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := I)); norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with q (hq : q < 1)
      by_cases hq0 : q ≤ 0
      · simp [tttTransform_of_nonpos _ hq0]
      · exact (tttTransform_weibull_two_one_bounds (not_le.mp hq0) hq).1
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with
        q hqIcc (hq1 : q < 1)
      rcases eq_or_lt_of_le hqIcc.1 with rfl | hq0 <;>
        [simp; exact (tttTransform_weibull_two_one_bounds hq0 hq1).2]
  · rcases eq_or_lt_of_le hmem.2 with rfl | hp1
    · rw [ContinuousWithinAt, tttTransform_one]
      let _ : IsProbabilityMeasure (weibullMeasure 2 1) := satisfiesAss1Real_weibull_two_one.isProb
      have hrmst := tendsto_rmst_atTop
        (measure_mono_null Set.Iio_subset_Iic_self (weibullMeasure_Iic_zero 2 1))
        ((integrable_pow_weibullMeasure 2 1 1).congr (ae_of_all _ fun x ↦ pow_one x))
      have hc1 : ContinuousAt (fun q : ℝ ↦ 1 - q) 1 := by fun_prop
      have h1 : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [sub_self] using hc1.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ (hq : _ < 1) ↦ sub_pos.mpr hq⟩
      have h2 := Filter.tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp h1)
      have h_sqrt := Real.tendsto_sqrt_atTop.comp h2
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hrmst ε hε
      filter_upwards [nhdsWithin_le_nhds ((eventually_nhdsWithin_iff.mp
        (h_sqrt.eventually_ge_atTop M)).and (Ioi_mem_nhds one_pos)), self_mem_nhdsWithin] with
        q ⟨hq_ev, hq0⟩ hqIcc
      rcases eq_or_lt_of_le hqIcc.2 with rfl | hq1
      · simpa [tttTransform_one] using hε
      · rw [tttTransform_of_mem_Ioo _ hq0 hq1, quantile_weibull_two_one hq0 hq1]
        exact hM _ (hq_ev hq1)
    · have hcont : ContinuousAt
          (fun q : ℝ ↦ rmst (weibullMeasure 2 1) (Real.sqrt (-Real.log (1 - q)))) p :=
        (lipschitzWith_rmst (weibullMeasure 2 1)).continuous.continuousAt.comp
          (ContinuousAt.sqrt (((continuous_const.sub continuous_id).continuousAt.log
            (by dsimp; linarith)).neg))
      have hev : tttTransform (weibullMeasure 2 1) =ᶠ[𝓝 p]
          fun q : ℝ ↦ rmst (weibullMeasure 2 1) (Real.sqrt (-Real.log (1 - q))) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩) fun q hq ↦ by
          rw [tttTransform_of_mem_Ioo _ hq.1 hq.2, quantile_weibull_two_one hq.1 hq.2]
      exact (hcont.congr hev.symm).continuousWithinAt

/-- Continuous TTT transform `T_F ∈ C([0, 1], ℝ)` for `F = weibullMeasure 2 1`. -/
noncomputable def weibullTwoOneTttMap : C(I, ℝ) :=
  ⟨fun p : I ↦ tttTransform (weibullMeasure 2 1) p, continuous_tttTransform_weibull_two_one⟩

theorem weibullTwoOneTttMap_def : weibullTwoOneTttMap =
    ⟨fun p : I ↦ tttTransform (weibullMeasure 2 1) p, continuous_tttTransform_weibull_two_one⟩ :=
  by rfl

@[simp] theorem weibullTwoOneTttMap_apply (p : I) :
    weibullTwoOneTttMap p = tttTransform (weibullMeasure 2 1) p := by rfl

/-- Continuity of `scaledTttTransform (weibullMeasure 2 1)` on `unitInterval`. -/
theorem continuous_scaledTttTransform_weibull_two_one :
    Continuous (fun p : I ↦ scaledTttTransform (weibullMeasure 2 1) p) := by
  simpa only [scaledTttTransform_def] using continuous_tttTransform_weibull_two_one.div_const _

/-- Continuous scaled TTT transform `S_F ∈ C([0, 1], ℝ)` for `F = weibullMeasure 2 1`. -/
noncomputable def weibullTwoOneScaledTttMap : C(I, ℝ) :=
  ⟨fun p : I ↦ scaledTttTransform (weibullMeasure 2 1) p,
    continuous_scaledTttTransform_weibull_two_one⟩

theorem weibullTwoOneScaledTttMap_def : weibullTwoOneScaledTttMap =
    ⟨fun p : I ↦ scaledTttTransform (weibullMeasure 2 1) p,
      continuous_scaledTttTransform_weibull_two_one⟩ := by rfl

@[simp] theorem weibullTwoOneScaledTttMap_apply (p : I) :
    weibullTwoOneScaledTttMap p = scaledTttTransform (weibullMeasure 2 1) p := by rfl

private lemma integral_id_weibull_two_one_bounds :
    (3 : ℝ) / 4 < ∫ x : ℝ, x ∂weibullMeasure 2 1 ∧ ∫ x : ℝ, x ∂weibullMeasure 2 1 < 1 := by
  have heq : ∫ x : ℝ, x ∂weibullMeasure 2 1 = Real.sqrt Real.pi / 2 := by
    rw [integral_id_weibullMeasure (by norm_num) (by norm_num), one_mul,
      show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hlo : (3 : ℝ) / 2 < Real.sqrt Real.pi :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hhi : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  rw [heq]; exact ⟨by linarith, by linarith⟩

/-! ### Uniform closed-set Portmanteau contradiction on `C(I, ℝ)` -/

private def oscillationSet (k : ℕ) : Set C(I, ℝ) :=
  {γ : C(I, ℝ) | ∃ t : I, (t : ℝ) ≤ 1 / (k : ℝ) ∧ 2 ≤ |γ t - γ 0|}

private lemma isClosed_oscillationSet (k : ℕ) : IsClosed (oscillationSet k) := by
  let S : Set (C(I, ℝ) × I) := ((fun p : C(I, ℝ) × I ↦ (p.2 : ℝ)) ⁻¹' Set.Iic (1 / (k : ℝ))) ∩
    ((fun p : C(I, ℝ) × I ↦ |p.1 p.2 - p.1 0|) ⁻¹' Set.Ici 2)
  rw [show oscillationSet k = Prod.fst '' S from by ext γ; simp [oscillationSet, S]]
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_Ici.preimage
        (continuous_eval.sub ((continuous_eval_const (0 : I)).comp continuous_fst)).abs))

private lemma antitone_oscillationSet : Antitone (fun k : ℕ ↦ oscillationSet (k + 1)) :=
  fun _ _ hk _ ⟨t, ht, hγ⟩ ↦ ⟨t, ht.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hk)), hγ⟩

private lemma iInter_oscillationSet_eq_empty : (⋂ k : ℕ, oscillationSet (k + 1)) = ∅ := by
  ext γ; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  obtain ⟨δ, hδ, hγδ⟩ := Metric.continuousAt_iff.mp γ.continuous.continuousAt 2 (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun ⟨t, ht, h2⟩ ↦ ?_⟩
  have hdist : dist t 0 < δ := by
    change |(t : ℝ) - 0| < δ; rw [sub_zero, abs_of_nonneg t.2.1]
    exact ht.trans_lt (by simpa using hk)
  linarith [show |γ t - γ 0| < 2 by simpa [Real.dist_eq] using hγδ hdist]

private lemma one_div_mem_Icc {n : ℕ} (hn : 1 ≤ n) : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨one_div_nonneg.mpr (Nat.cast_nonneg n),
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn)⟩

private lemma not_tendstoInDistribution_of_oscillation_lowerBound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Xn : ∀ n, Ω n → C(I, ℝ)} {Z : Ω' → C(I, ℝ)} {c₀ : ℝ} (hc₀ : 0 < c₀) (N₀ : ℕ)
    (hlb : ∀ n : ℕ, N₀ ≤ n → ∀ hn : 1 ≤ n, ENNReal.ofReal c₀ ≤
      μ n {ω | 2 ≤ |Xn n ω ⟨1 / (n : ℝ), one_div_mem_Icc hn⟩ - Xn n ω 0|}) :
    ¬ TendstoInDistribution Xn atTop Z μ μ' := by
  intro hT
  let ν : Measure C(I, ℝ) := μ'.map Z
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable_limit).mpr inferInstance
  have htend : Tendsto (fun k ↦ ν (oscillationSet (k + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, iInter_oscillationSet_eq_empty] using tendsto_measure_iInter_atTop
      (fun k ↦ (isClosed_oscillationSet (k + 1)).measurableSet.nullMeasurableSet)
      antitone_oscillationSet ⟨0, measure_ne_top ν _⟩
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc₀))).exists
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT.tendsto
    (isClosed_oscillationSet (k + 1))
  have hfreq : ∃ᶠ n in atTop, ENNReal.ofReal c₀ ≤ (μ n).map (Xn n) (oscillationSet (k + 1)) := by
    refine (eventually_atTop.mpr ⟨max N₀ (k + 1), fun n hn ↦ ?_⟩).frequently
    have hn1 : 1 ≤ n := by omega
    rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n)
      (isClosed_oscillationSet (k + 1)).measurableSet]
    exact (hlb n ((le_max_left _ _).trans hn) hn1).trans (measure_mono fun ω hω ↦
      ⟨⟨1 / (n : ℝ), one_div_mem_Icc hn1⟩,
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (le_max_right N₀ _).trans hn),
        hω⟩)
  exact ((Filter.le_limsup_of_frequently_le hfreq).trans hlim).not_gt hk

/-! ### Empirical TTT evaluations and Weibull product-space bounds -/

/-- Infinite i.i.d. product law `(weibullMeasure 2 1)^ℕ` on `ℕ → ℝ`. -/
noncomputable def weibullTwoOneSeqLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ weibullMeasure 2 1

theorem weibullTwoOneSeqLaw_def :
    weibullTwoOneSeqLaw = Measure.infinitePi fun _ : ℕ ↦ weibullMeasure 2 1 := by rfl

local instance instIsProbabilityMeasureWeibullTwoOneSeqLaw :
    IsProbabilityMeasure weibullTwoOneSeqLaw := by
  rw [weibullTwoOneSeqLaw_def]
  let _ : IsProbabilityMeasure (weibullMeasure 2 1) := satisfiesAss1Real_weibull_two_one.isProb
  infer_instance

private lemma empTttTransform_zero {n : ℕ} (x : Fin n → ℝ) : empTttTransform x 0 = 0 := by
  rw [empTttTransform_apply, empTttReal_def]
  simp only [show ((0 : I) : ℝ) ≤ 0 from le_rfl, ↓reduceIte, ite_self]

private lemma empTttTransform_one_of_pos {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    empTttTransform x 1 = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [empTttTransform_apply, empTttReal_def]
  simp only [show n ≠ 0 by omega, show ((1 : I) : ℝ) = 1 from rfl,
    show ¬ (1 : ℝ) ≤ 0 by norm_num, le_rfl, ↓reduceIte, empTttGrid_self hn]

private lemma empTttTransform_one_div {n : ℕ} [NeZero n] (hn : 1 ≤ n) (x : Fin n → ℝ)
    (p : I) (hp : (p : ℝ) = 1 / (n : ℝ)) :
    empTttTransform x p = Finset.univ.inf' Finset.univ_nonempty x := by
  let m := Finset.univ.inf' Finset.univ_nonempty x
  have htot : empTttGrid x 1 = m := by
    rw [empTttGrid_of_le le_rfl hn, totalTimeOnTest_of_mem le_rfl hn,
      show (∑ i : Fin 1, TauCeti.orderStatistic ⟨i.1, by omega⟩ x) =
        TauCeti.orderStatistic 0 x by simp,
      show (⟨1 - 1, by omega⟩ : Fin n) = 0 by ext; simp, TauCeti.orderStatistic_zero,
      show m + ((n - 1 : ℕ) : ℝ) * m = (n : ℝ) * m by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [empTttTransform_apply, empTttReal_def, hp]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.one_ne_zero, Nat.cast_one, div_one, show ¬ (1 : ℝ) ≤ 0 by norm_num,
      le_rfl, ↓reduceIte, htot, m]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp1 : ¬ (1 ≤ 1 / (n : ℝ)) := not_le.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hn2))
    simp only [show n ≠ 0 by omega, not_le.mpr (one_div_pos.mpr hn_pos), hp1, ↓reduceIte,
      mul_one_div_cancel hn_pos.ne', Nat.floor_one, Nat.cast_one, sub_self, sub_zero,
      zero_mul, one_mul, add_zero, htot, m]

private lemma weibullTwoOneSeqLaw_pi_Ioi {n : ℕ} {c : ℝ} (hc : 0 < c) :
    weibullTwoOneSeqLaw ((Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi c) =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * c ^ 2)) := by
  let _ : IsProbabilityMeasure (weibullMeasure 2 1) := satisfiesAss1Real_weibull_two_one.isProb
  rw [weibullTwoOneSeqLaw_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Ioi),
    Finset.prod_const, Finset.card_range]
  have h1 : weibullMeasure 2 1 (Set.Ioi c) = ENNReal.ofReal (Real.exp (-c ^ 2)) := by
    have hm := measureReal_Ioi_weibullMeasure (k := 2) (lam := 1) (by norm_num) (by norm_num) hc
    simp only [div_one, Real.rpow_two] at hm; rw [← hm, ofReal_measureReal]
  rw [h1, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring

private lemma weibullTwoOneSeqLaw_min_ge_ten {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    ENNReal.ofReal (Real.exp (-100)) ≤
      weibullTwoOneSeqLaw ((Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (10 / Real.sqrt (n : ℝ))) ∧
      (∀ ω ∈ (Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (10 / Real.sqrt (n : ℝ)),
        10 ≤ Real.sqrt (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ω i) ∧
          0 < (∑ i : Fin n, ω i) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_pos : 0 < 10 / Real.sqrt (n : ℝ) := div_pos (by norm_num) hsqrt_pos
  refine ⟨?_, fun ω hω ↦ ?_⟩
  · rw [weibullTwoOneSeqLaw_pi_Ioi hc_pos]; apply le_of_eq; congr 2
    rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; norm_num
  · have h_all : ∀ i : Fin n, 10 / Real.sqrt (n : ℝ) < ω i := fun i ↦
      hω i.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
    have hinf := Finset.le_inf' Finset.univ_nonempty (fun i : Fin n ↦ ω i) fun i _ ↦ (h_all i).le
    exact ⟨(mul_div_cancel₀ (10 : ℝ) hsqrt_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hinf hsqrt_pos.le),
      div_pos (Finset.sum_pos (fun i _ ↦ hc_pos.trans (h_all i)) Finset.univ_nonempty) hn_pos⟩

private lemma weibullTwoOneSeqLaw_min_le_one {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    weibullTwoOneSeqLaw ((Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (1 / Real.sqrt (n : ℝ)))ᶜ =
      ENNReal.ofReal (1 - Real.exp (-1)) ∧
      (∀ ω ∈ ((Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (1 / Real.sqrt (n : ℝ)))ᶜ,
        Real.sqrt (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ω i) ≤ 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine ⟨?_, fun ω hω ↦ ?_⟩
  · rw [prob_compl_eq_one_sub (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
        measurableSet_Ioi), weibullTwoOneSeqLaw_pi_Ioi (div_pos one_pos hsqrt_pos)]
    have hpow : -(n : ℝ) * (1 / Real.sqrt (n : ℝ)) ^ 2 = -1 := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · simp only [Set.mem_compl_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, not_forall,
      Set.mem_Ioi, not_lt] at hω
    obtain ⟨k, hk, hωk⟩ := hω
    have hinf := (Finset.inf'_le (fun i : Fin n ↦ ω i) (Finset.mem_univ ⟨k, hk⟩)).trans hωk
    exact (mul_le_mul_of_nonneg_left hinf hsqrt_pos.le).trans_eq (mul_div_cancel₀ _ hsqrt_pos.ne')

private lemma weibullTwoOneSeqLaw_sampleMean_gt_two_le {n : ℕ} (hn : 1 ≤ n) :
    weibullTwoOneSeqLaw {ω : ℕ → ℝ | 2 < (∑ i : Fin n, ω i) / (n : ℝ)} ≤
      ENNReal.ofReal (1 / (n : ℝ)) := by
  let _ : IsProbabilityMeasure (weibullMeasure 2 1) := satisfiesAss1Real_weibull_two_one.isProb
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let Xbar : (ℕ → ℝ) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_pi_apply i
  have hmp : ∀ i, MeasurePreserving (Z i) weibullTwoOneSeqLaw (weibullMeasure 2 1) := fun i ↦ by
    rw [weibullTwoOneSeqLaw_def]; exact measurePreserving_eval_infinitePi _ i
  have hZ_int1 : ∀ i, Integrable (Z i) weibullTwoOneSeqLaw := fun i ↦
    ((hmp i).integrable_comp aestronglyMeasurable_id).mpr
      ((integrable_pow_weibullMeasure 2 1 1).congr (ae_of_all _ fun x ↦ pow_one x))
  have hZ_memLp : ∀ i, MemLp (Z i) 2 weibullTwoOneSeqLaw := fun i ↦
    (memLp_two_iff_integrable_sq (hZ_meas i).aestronglyMeasurable).mpr
      (((hmp i).integrable_comp (continuous_pow 2).aestronglyMeasurable).mpr
        (integrable_pow_weibullMeasure 2 1 2))
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂weibullTwoOneSeqLaw = ∫ x : ℝ, x ∂weibullMeasure 2 1 := fun i ↦ by
    change ∫ ω, id (Z i ω) ∂_ = _
    rw [← integral_map (hZ_meas i).aemeasurable aestronglyMeasurable_id, (hmp i).map_eq]; rfl
  have hZ_var : ∀ i, variance (Z i) weibullTwoOneSeqLaw ≤ 1 := fun i ↦ by
    rw [show Z i = fun ω ↦ id (Z i ω) from rfl,
      (hmp i).variance_fun_comp measurable_id.aemeasurable,
      variance_id_weibullMeasure (by norm_num) (by norm_num), one_pow, one_mul,
      show (1 : ℝ) + 2 / 2 = 2 by ring, Real.Gamma_two]
    linarith [sq_nonneg (Real.Gamma (1 + 1 / (2 : ℝ)))]
  have h_indep : iIndepFun Z weibullTwoOneSeqLaw := by
    rw [weibullTwoOneSeqLaw_def]
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hXbar_memLp : MemLp Xbar 2 weibullTwoOneSeqLaw := by
    rw [show Xbar = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Z i) ω from
      funext fun ω ↦ by simp [Xbar, Finset.sum_apply]]
    exact (memLp_finsetSum' (Finset.range n) fun i _ ↦ hZ_memLp i).const_mul (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hXbar_mean : ∫ ω, Xbar ω ∂weibullTwoOneSeqLaw = ∫ x : ℝ, x ∂weibullMeasure 2 1 := by
    simp only [Xbar, integral_const_mul, integral_finsetSum (Finset.range n) fun i _ ↦ hZ_int1 i,
      hZ_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hXbar_var : variance Xbar weibullTwoOneSeqLaw ≤ 1 / (n : ℝ) := by
    have hsum_var : variance (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) weibullTwoOneSeqLaw ≤
        (n : ℝ) := by
      rw [variance_fun_sum' fun i _ ↦ hZ_memLp i]
      calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cov[Z i, Z j; weibullTwoOneSeqLaw]
          = ∑ i ∈ Finset.range n, variance (Z i) weibullTwoOneSeqLaw :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.sum_eq_single i (fun j _ hji ↦
                  (h_indep.indepFun hji.symm).covariance_eq_zero (hZ_memLp i) (hZ_memLp j))
                (fun hni ↦ absurd hi hni), covariance_self (hZ_meas i).aemeasurable]
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZ_var i
        _ = (n : ℝ) := by simp
    exact ((variance_const_mul _ _ _).trans_le
      (mul_le_mul_of_nonneg_left hsum_var (sq_nonneg _))).trans_eq (by field_simp [hn_pos.ne'])
  have hsub : {ω : ℕ → ℝ | 2 < (∑ i : Fin n, ω i) / (n : ℝ)} ⊆
      {ω : ℕ → ℝ | 1 ≤ |Xbar ω - ∫ ω', Xbar ω' ∂weibullTwoOneSeqLaw|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_eq_inv_mul, Fin.sum_univ_eq_sum_range] at hω
    have := hXbar_mean ▸ integral_id_weibull_two_one_bounds.2
    exact (by linarith : 1 ≤ Xbar ω - ∫ ω', Xbar ω' ∂weibullTwoOneSeqLaw).trans (le_abs_self _)
  exact (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hXbar_memLp one_pos).trans
    (by rw [one_pow, div_one]; exact ENNReal.ofReal_le_ofReal hXbar_var))

/-! ### Public refutation theorems for Theorem 1, Corollary 1, and Corollary 2 -/

private lemma empDelta_weibull_oscillation_lowerBound {n : ℕ} (hn2 : 2 ≤ n) :
    ENNReal.ofReal (Real.exp (-100) * (1 - Real.exp (-1))) ≤
      (weibullTwoOneSeqLaw.prod weibullTwoOneSeqLaw)
        {ω : (ℕ → ℝ) × (ℕ → ℝ) | 2 ≤ |(Real.sqrt (resampleRate n n) •
            empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i))
            ⟨1 / (n : ℝ), one_div_mem_Icc (by omega : 1 ≤ n)⟩ -
          (Real.sqrt (resampleRate n n) •
            empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i)) 0|} := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let S₁ : Set (ℕ → ℝ) := (Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (10 / Real.sqrt (n : ℝ))
  let S₂ : Set (ℕ → ℝ) := ((Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (1 / Real.sqrt (n : ℝ)))ᶜ
  have hS₁ := weibullTwoOneSeqLaw_min_ge_ten hn1; have hS₂ := weibullTwoOneSeqLaw_min_le_one hn1
  have hrate : Real.sqrt (resampleRate n n) = Real.sqrt (n : ℝ) / Real.sqrt 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [resampleRate_def, show ((n : ℝ) * (n : ℝ)) / ((n : ℝ) + (n : ℝ)) = (n : ℝ) / 2 by
      field_simp [hn_pos.ne']; ring, Real.sqrt_div (Nat.cast_nonneg n)]
  have hprod : ENNReal.ofReal (Real.exp (-100) * (1 - Real.exp (-1))) ≤
      (weibullTwoOneSeqLaw.prod weibullTwoOneSeqLaw) (S₁ ×ˢ S₂) := by
    rw [Measure.prod_prod, ENNReal.ofReal_mul (Real.exp_pos _).le, ← hS₂.1]; gcongr; exact hS₁.1
  refine hprod.trans (measure_mono ?_)
  rintro ⟨ω₁, ω₂⟩ ⟨hω₁, hω₂⟩
  let m₁ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ω₁ i)
  let m₂ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ω₂ i)
  have h1 : 10 ≤ Real.sqrt (n : ℝ) * m₁ := (hS₁.2 ω₁ hω₁).1
  have h2 : Real.sqrt (n : ℝ) * m₂ ≤ 1 := hS₂.2 ω₂ hω₂
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, empDelta_apply,
    empTttTransform_zero, sub_self, mul_zero, sub_zero]
  rw [empTttTransform_one_div hn1 _ _ rfl, empTttTransform_one_div hn1 _ _ rfl,
    hrate, div_mul_eq_mul_div, mul_sub]
  have h9 : 9 / Real.sqrt 2 ≤
      |(Real.sqrt (n : ℝ) * m₂ - Real.sqrt (n : ℝ) * m₁) / Real.sqrt 2| := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), abs_sub_comm]
    exact div_le_div_of_nonneg_right
      ((by linarith : 9 ≤ Real.sqrt (n : ℝ) * m₁ - Real.sqrt (n : ℝ) * m₂).trans
        (le_abs_self _)) (Real.sqrt_nonneg 2)
  have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)).trans h9

/-- **Refutation of Theorem 1 under `SatisfiesAss1Real`**: for `F = G = weibullMeasure 2 1` under
independent sampling with `n = m`, the normalized empirical TTT difference process `Δ_{n,n}^{ttt}`
does not converge in distribution in `C([0, 1], ℝ)` to any limit random element `Z`. -/
theorem thm_1_refuted_ass1Real {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) ↦
          Real.sqrt (resampleRate n n) •
            empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i))
        atTop Z (fun _ ↦ weibullTwoOneSeqLaw.prod weibullTwoOneSeqLaw) P' := by
  have hc₀ : 0 < Real.exp (-100) * (1 - Real.exp (-1)) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  exact not_tendstoInDistribution_of_oscillation_lowerBound hc₀ 2 fun _ hn2 _ ↦
    empDelta_weibull_oscillation_lowerBound hn2

/-- **Refutation of Corollary 2 under `SatisfiesAss1Real`**: for `F = G = weibullMeasure 2 1` under
independent sampling with `n = m`, the normalized empirical excess wealth difference process
`Δ_{n,n}^{ew}` does not converge in distribution in `C([0, 1], ℝ)` to any limit `Z`. -/
theorem cor_2_refuted_ass1Real {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) ↦
          Real.sqrt (resampleRate n n) •
            empEwDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i))
        atTop Z (fun _ ↦ weibullTwoOneSeqLaw.prod weibullTwoOneSeqLaw) P' := by
  have hc₀ : 0 < Real.exp (-100) * (1 - Real.exp (-1)) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine not_tendstoInDistribution_of_oscillation_lowerBound hc₀ 2 fun n hn2 _ ↦ ?_
  have heq : ∀ (ω : (ℕ → ℝ) × (ℕ → ℝ)) (p : I),
      |(Real.sqrt (resampleRate n n) •
          empEwDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i)) p -
        (Real.sqrt (resampleRate n n) •
          empEwDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i)) 0| =
      |(Real.sqrt (resampleRate n n) •
          empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i)) p -
        (Real.sqrt (resampleRate n n) •
          empDelta (fun i : Fin n ↦ ω.1 i) (fun i : Fin n ↦ ω.2 i)) 0| := fun ω p ↦ by
    let F := empTttTransform (fun i : Fin n ↦ ω.1 i)
    let G := empTttTransform (fun i : Fin n ↦ ω.2 i)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, empEwDelta_apply, empExcessWealth_apply,
      empDelta_apply, empTttTransform_zero, sub_zero]
    rw [show Real.sqrt (resampleRate n n) * ((G 1 - G p) - (F 1 - F p)) -
          Real.sqrt (resampleRate n n) * (G 1 - F 1) =
        -(Real.sqrt (resampleRate n n) * (G p - F p) - Real.sqrt (resampleRate n n) * 0) by ring,
      abs_neg]
  simpa only [heq] using empDelta_weibull_oscillation_lowerBound hn2

/-- **Refutation of Corollary 1 under `SatisfiesAss1Real`** (for `s_n^F = √n (S_{F_n} - S_F)`):
for `F = weibullMeasure 2 1`, `s_n^F` does not converge in distribution in `C([0, 1], ℝ)` to any
limit random element `Z`. -/
theorem cor_1_refuted_ass1Real {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦
          Real.sqrt (n : ℝ) • (empScaledTtt (fun i : Fin n ↦ ω i) - weibullTwoOneScaledTttMap))
        atTop Z (fun _ ↦ weibullTwoOneSeqLaw) P' := by
  have hc₀ : 0 < Real.exp (-100) / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hc₀)).exists_forall_of_atTop
  refine not_tendstoInDistribution_of_oscillation_lowerBound hc₀ (max N₀ 2) fun n hn hn1 ↦ ?_
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have : NeZero n := ⟨by omega⟩
  let A : Set (ℕ → ℝ) := (Finset.range n : Set ℕ).pi fun _ ↦ Set.Ioi (10 / Real.sqrt (n : ℝ))
  let B : Set (ℕ → ℝ) := {ω : ℕ → ℝ | (∑ i : Fin n, ω i) / (n : ℝ) ≤ 2}
  have hA := weibullTwoOneSeqLaw_min_ge_ten hn1
  have hBc_le : weibullTwoOneSeqLaw Bᶜ ≤ ENNReal.ofReal (Real.exp (-100) / 2) := by
    rw [show Bᶜ = {ω : ℕ → ℝ | 2 < (∑ i : Fin n, ω i) / (n : ℝ)} from by ext ω; simp [B]]
    exact (weibullTwoOneSeqLaw_sampleMean_gt_two_le hn1).trans
      (ENNReal.ofReal_le_ofReal (hN₀ n ((le_max_left _ _).trans hn)).le)
  have hAB_prob : ENNReal.ofReal (Real.exp (-100) / 2) ≤ weibullTwoOneSeqLaw (A ∩ B) := by
    have hcov : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦
      if hB : ω ∈ B then Or.inl ⟨hω, hB⟩ else Or.inr hB
    have hsum : ENNReal.ofReal (Real.exp (-100) / 2) + ENNReal.ofReal (Real.exp (-100) / 2) ≤
        weibullTwoOneSeqLaw (A ∩ B) + ENNReal.ofReal (Real.exp (-100) / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (hA.1.trans (measure_mono hcov)).trans
        ((measure_union_le _ _).trans (add_le_add_right hBc_le _))
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum
  refine hAB_prob.trans (measure_mono ?_)
  rintro ω ⟨hωA, hωB⟩
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ ω i)
  let xbar := (∑ i : Fin n, ω i) / (n : ℝ)
  have hmin : 10 ≤ Real.sqrt (n : ℝ) * m := (hA.2 ω hωA).1
  have hmean_pos : 0 < xbar := (hA.2 ω hωA).2
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    empScaledTtt_apply, empTttTransform_zero, mul_zero, weibullTwoOneScaledTttMap_apply,
    Set.Icc.coe_zero, scaledTttTransform_def, tttTransform_zero, zero_div, sub_self, sub_zero,
    empTttTransform_one_of_pos hn1]
  rw [empTttTransform_one_div hn1 _ _ rfl]
  have hinv_ge : (1 : ℝ) / 2 ≤ xbar⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hmean_pos hωB
  have hmin_nn : 0 ≤ m :=
    le_of_mul_le_mul_left (by linarith) (Real.sqrt_pos.mpr (by exact_mod_cast hn1))
  have hterm1 : 5 ≤ Real.sqrt (n : ℝ) * (xbar⁻¹ * m) :=
    (by linarith : (5 : ℝ) ≤ Real.sqrt (n : ℝ) * ((1 / 2) * m)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_ge hmin_nn) (by positivity))
  have hterm2 : Real.sqrt (n : ℝ) *
      (tttTransform (weibullMeasure 2 1) (1 / (n : ℝ)) / ∫ x : ℝ, x ∂weibullMeasure 2 1) ≤ 2 := by
    have h_sqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hT := sqrt_mul_tttTransform_weibull_two_one_one_div_le hn2
    have hμ := integral_id_weibull_two_one_bounds.1
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  rw [mul_sub]; exact (by norm_num : (2 : ℝ) ≤ 3).trans
    ((by linarith : (3 : ℝ) ≤ _).trans (le_abs_self _))

/-- Unscaled variant of Corollary 1's refutation: for `F = weibullMeasure 2 1`, the process
`t_n^F = √n (T_{F_n} - T_F)` also fails to converge in distribution in `C([0, 1], ℝ)` to any limit
random element `Z`. -/
theorem cor_1_unscaled_refuted_ass1Real {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Z : Ω' → C(I, ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ) ↦
          Real.sqrt (n : ℝ) • (empTttTransform (fun i : Fin n ↦ ω i) - weibullTwoOneTttMap))
        atTop Z (fun _ ↦ weibullTwoOneSeqLaw) P' := by
  refine not_tendstoInDistribution_of_oscillation_lowerBound (Real.exp_pos (-100)) 2
    fun n hn2 hn1 ↦ ?_
  have : NeZero n := ⟨by omega⟩
  have hA := weibullTwoOneSeqLaw_min_ge_ten hn1
  refine hA.1.trans (measure_mono fun ω hωA ↦ ?_)
  have hmin := (hA.2 ω hωA).1; have hT := sqrt_mul_tttTransform_weibull_two_one_one_div_le hn2
  have h_sqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    empTttTransform_zero, weibullTwoOneTttMap_apply, Set.Icc.coe_zero, tttTransform_zero,
    sub_self, mul_zero, sub_zero]
  rw [empTttTransform_one_div hn1 _ _ rfl, mul_sub]
  exact (by norm_num : (2 : ℝ) ≤ 8).trans ((by linarith : (8 : ℝ) ≤ _).trans (le_abs_self _))

end Papers.arxiv_2310_13339
