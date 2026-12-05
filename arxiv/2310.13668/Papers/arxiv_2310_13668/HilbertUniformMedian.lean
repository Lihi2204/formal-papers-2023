module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.MedianReduction
public import Papers.arxiv_2310_13668.MedianUniqueCriteria
public import Papers.arxiv_2310_13668.RealLineMedian
public import Papers.arxiv_2310_13668.MedianGeodesic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hilbert-Space Uniform-Segment Median Example

Formalization of the Hilbert-space uniform-segment median variance inequality example
(`sec_varineq_hadamard_median.tex`, lines 1016–1040) of Christof Schötz, *Variance Inequalities
for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Hilbert-space uniform-segment example (`sec_varineq_hadamard_median.tex:1016-1040`) -/

section HilbertUniformExample

/-- Symmetry of the centered uniform distribution on `[-1/2, 1/2]`. -/
lemma uniformMeasure_neg_symm_eq_self :
    (TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)).map Neg.neg =
      TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  nth_rw 2 [← restrict_Ico_eq_restrict_Ioc]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have hpre : Neg.neg ⁻¹' s ∩ Ioc (-1 / 2 : ℝ) (1 / 2) =
      ((-1 : ℝ) * ·) ⁻¹' (s ∩ Ico (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico, neg_mul, one_mul]
    exact ⟨fun ⟨hxs, h1, h2⟩ ↦ ⟨hxs, by linarith, by linarith⟩,
      fun ⟨hxs, h1, h2⟩ ↦ ⟨hxs, by linarith, by linarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left (by norm_num), abs_inv, abs_neg, abs_one, inv_one,
    ENNReal.ofReal_one, one_mul]

/-- When `Q` is separable, the pushforward support `(P.map Y).support` in the Hilbert
uniform-segment example is the closed geodesic segment `{t • v | t ∈ [-1/2, 1/2]}`, which is
geodesically convex, so uniqueness follows directly from `cor:convexUnique`. -/
theorem hilbert_uniformSegment_support_eq {Ω Q : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable U)
    (hU_law : P.map U = TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2))
    {v : Q} (hv : ‖v‖ = 1) :
    let Y : Ω → Q := fun ω ↦ U ω • v
    (P.map Y).support = (fun t : ℝ ↦ t • v) '' Icc (-1 / 2) (1 / 2) ∧
      IsGeodesicallyConvexSet (P.map Y).support ∧
      ((frechetMedians P Y 0).Subsingleton ∧ ∃! m : Q, m ∈ frechetMedians P Y 0) := by
  intro Y
  have hY : Measurable Y := hU.smul_const v
  let γ : ℝ → Q := fun t ↦ t • v
  have hγ : IsUnitSpeedGeodesicOn γ (Icc (-1 / 2) (1 / 2)) := by
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨convex_Icc _ _, fun s _ t _ ↦ ?_⟩
    rw [dist_eq_norm, show γ s - γ t = (s - t) • v from (sub_smul s t v).symm, norm_smul,
      Real.norm_eq_abs, hv, mul_one]
  have hseg_cl : IsClosed (γ '' Icc (-1 / 2) (1 / 2)) :=
    isClosed_image_of_isUnitSpeedGeodesicOn isClosed_Icc hγ
  have hae_img : ∀ᵐ y ∂(P.map Y), y ∈ γ '' Icc (-1 / 2) (1 / 2) := by
    have hae_U : ∀ᵐ ω ∂P, U ω ∈ Ioc (-1 / 2 : ℝ) (1 / 2) :=
      ae_of_ae_map hU.aemeasurable (hU_law ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
    exact (ae_map_iff hY.aemeasurable hseg_cl.measurableSet).2
      (hae_U.mono fun ω hω ↦ ⟨U ω, Ioc_subset_Icc_self hω, rfl⟩)
  have hsub1 : (P.map Y).support ⊆ γ '' Icc (-1 / 2) (1 / 2) :=
    Measure.support_subset_of_isClosed hseg_cl hae_img
  have hsub2 : γ '' Icc (-1 / 2) (1 / 2) ⊆ (P.map Y).support := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro Uopen hUopen
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hUopen
    have ht_lt : max (-1 / 2 : ℝ) (t - ε / 2) < min (1 / 2) (t + ε / 2) := by
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    let a := max (-1 / 2 : ℝ) (t - ε / 2)
    let b := min (1 / 2) (t + ε / 2)
    have hsub_ball : γ '' Ioo a b ⊆ Metric.ball (γ t) ε := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, show γ u - γ t = (u - t) • v from (sub_smul u t v).symm,
        norm_smul, Real.norm_eq_abs, hv, mul_one, abs_lt]
      have ha : t - ε / 2 ≤ u := (le_max_right (-1 / 2 : ℝ) (t - ε / 2)).trans hu.1.le
      have hb : u ≤ t + ε / 2 := hu.2.le.trans (min_le_right (1 / 2) (t + ε / 2))
      exact ⟨by linarith, by linarith⟩
    have hpre_Ioo : Ioo a b ⊆ (fun u ↦ u • v) ⁻¹' Metric.ball (γ t) ε := fun u hu ↦
      hsub_ball ⟨u, hu, rfl⟩
    have hγ_meas : Measurable γ := (continuous_id.smul continuous_const).measurable
    have hmap_eq : P.map Y = (P.map U).map γ := by
      dsimp only [Y, γ]
      exact (Measure.map_map hγ_meas hU).symm
    have hsub_ioc : Ioo a b ⊆ Ioc (-1 / 2 : ℝ) (1 / 2) := fun u hu ↦
      ⟨(le_max_left (-1 / 2 : ℝ) (t - ε / 2)).trans_lt hu.1,
        hu.2.le.trans (min_le_left (1 / 2) (t + ε / 2))⟩
    have hpos_Ioo : 0 < TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2) (Ioo a b) := by
      rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_self_of_subset_left hsub_ioc,
        Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.2 (sub_pos.2 ht_lt)).ne'
    have hle_ball :
        TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2) (Ioo a b) ≤
          P.map Y (Metric.ball (γ t) ε) := by
      rw [hmap_eq]
      rw [Measure.map_apply hγ_meas Metric.isOpen_ball.measurableSet, hU_law]
      exact measure_mono hpre_Ioo
    exact (hpos_Ioo.trans_le hle_ball).trans_le (measure_mono hball)
  have hsupp_eq : (P.map Y).support = γ '' Icc (-1 / 2) (1 / 2) := Subset.antisymm hsub1 hsub2
  have hsupp_conv : IsGeodesicallyConvexSet (P.map Y).support := by
    rw [hsupp_eq]; exact isGeodesicallyConvexSet_image_of_isUnitSpeedGeodesicOn hγ
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) 0)) P := by
    have heq : (fun ω ↦ tauDeriv id (dist (Y ω) 0)) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rcases (dist_nonneg (x := Y ω) (y := 0)).eq_or_lt with h0 | hpos
      · rw [← h0, tauDeriv_zero]
        exact (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)).limUnder_eq
      · rw [tauDeriv_of_pos hpos]; simp
    rw [heq]; exact integrable_const 1
  have huniq :=
    unique_transformedFrechetMean_of_convex_support hY isClassS0Plus_id hint_id hsupp_conv
  have hmed_eq : frechetMedians P Y 0 = transformedFrechetMeans id P Y 0 :=
    Set.ext fun _ ↦ mem_frechetMedians_iff.trans mem_transformedFrechetMeans_iff.symm
  rw [hmed_eq]
  exact ⟨hsupp_eq, hsupp_conv, huniq.1, by
    simpa only [mem_transformedFrechetMeans_iff] using huniq.2⟩

private lemma uniformMeasure_half_eval_prob_and_integral {r : ℝ} (hr : 0 ≤ r) :
    let μ := TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)
    μ.real (Icc 0 r) = min (1 / 2) r ∧
      ∫ x, (Icc 0 r).indicator id x ∂μ = (1 / 2) * min (1 / 2) r ^ 2 := by
  intro μ
  set c := min (1 / 2 : ℝ) r
  have hc0 : 0 ≤ c := le_min (by norm_num) hr
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hinter : Icc 0 r ∩ Ioc (-1 / 2 : ℝ) (1 / 2) = Icc 0 c := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioc, c, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, ⟨by linarith, h2⟩⟩
  have hinter_oc : Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Icc 0 r = Icc 0 c := by
    rw [inter_comm]; exact hinter
  have hprob : μ.real (Icc 0 r) = c := by
    rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Icc,
      sub_zero, show (1 / 2 : ℝ) - -1 / 2 = 1 by norm_num]
    simp [ENNReal.toReal_ofReal hc0]
  have hint_eq : ∫ x, (Icc 0 r).indicator id x ∂μ = (1 / 2) * c ^ 2 := by
    dsimp [μ]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure,
      show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one, inv_one,
      ENNReal.toReal_one, one_smul, setIntegral_indicator measurableSet_Icc, hinter_oc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc0]
    simp only [id_eq]
    rw [integral_id]
    ring
  exact ⟨hprob, hint_eq⟩

/-- Hilbert-space uniform-segment example (`sec_varineq_hadamard_median.tex:1016-1040`):
for $Y = U v$ with $U \sim \mathrm{Unif}[-1/2, 1/2]$ and $\|v\| = 1$, $0$ is the unique Fréchet
median of $Y$, and for every $q \in \mathcal{Q}$ with $p := \langle q, v \rangle v$,
$s := |\langle q, v \rangle| = \|p\|$, $h := \sqrt{\|q\|^2 - \langle q, v \rangle^2} = \|q - p\|$,
and $r := s + h$, we have $\|q\| \le r \le \sqrt{2}\|q\|$ and the quadratic-linear lower bound
$\mathbb{E}[\|Y - q\| - \|Y\|] \ge \min(1/2, r)(r - \frac{1}{2}\min(1/2, r)) \ge
\frac{1}{2} r \min(1/2, r)$. -/
theorem hilbert_uniformSegment_median_example {Ω Q : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU : Measurable U)
    (hU_law : P.map U = TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2))
    {v : Q} (hv : ‖v‖ = 1) :
    let Y : Ω → Q := fun ω ↦ U ω • v
    frechetMedians P Y 0 = {0} ∧
      ∀ q : Q,
        let p : Q := ⟪q, v⟫_ℝ • v
        let s : ℝ := |⟪q, v⟫_ℝ|
        let h : ℝ := Real.sqrt (‖q‖ ^ 2 - ⟪q, v⟫_ℝ ^ 2)
        let r : ℝ := s + h
        s = ‖p‖ ∧ h = ‖q - p‖ ∧ ‖q‖ ≤ r ∧ r ≤ Real.sqrt 2 * ‖q‖ ∧
          r * P.real {ω | U ω ∈ Icc 0 r} -
              ∫ ω, {ω | U ω ∈ Icc 0 r}.indicator U ω ∂P =
            min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) ∧
          (1 / 2 : ℝ) * r * min (1 / 2) r ≤ min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) ∧
          min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) ≤ varFunctional id P Y 0 q := by
  intro Y
  have hY : Measurable Y := hU.smul_const v
  let γ₀ : ℝ → Q := fun t ↦ t • v
  have hγ₀ : IsUnitSpeedGeodesicOn γ₀ (Icc (-1 / 2) (1 / 2)) := by
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨convex_Icc _ _, fun s _ t _ ↦ ?_⟩
    rw [dist_eq_norm, show γ₀ s - γ₀ t = (s - t) • v from (sub_smul s t v).symm, norm_smul,
      Real.norm_eq_abs, hv, mul_one]
  have hseg_cl : IsClosed (γ₀ '' Icc (-1 / 2) (1 / 2)) :=
    isClosed_image_of_isUnitSpeedGeodesicOn isClosed_Icc hγ₀
  have hseg_conv : IsGeodesicallyConvexSet (γ₀ '' Icc (-1 / 2) (1 / 2)) :=
    isGeodesicallyConvexSet_image_of_isUnitSpeedGeodesicOn hγ₀
  have hae_U : ∀ᵐ ω ∂P, U ω ∈ Ioc (-1 / 2 : ℝ) (1 / 2) :=
    ae_of_ae_map hU.aemeasurable (hU_law ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hae_Y : ∀ᵐ ω ∂P, Y ω ∈ γ₀ '' Icc (-1 / 2) (1 / 2) :=
    hae_U.mono fun ω hω ↦ ⟨U ω, Ioc_subset_Icc_self hω, rfl⟩
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) 0)) P := by
    have heq : (fun ω ↦ tauDeriv id (dist (Y ω) 0)) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rcases (dist_nonneg (x := Y ω) (y := 0)).eq_or_lt with h0 | hpos
      · rw [← h0, tauDeriv_zero]
        exact (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)).limUnder_eq
      · rw [tauDeriv_of_pos hpos]; simp
    rw [heq]; exact integrable_const 1
  have hmed_eq : frechetMedians P Y 0 = transformedFrechetMeans id P Y 0 :=
    Set.ext fun _ ↦ mem_frechetMedians_iff.trans mem_transformedFrechetMeans_iff.symm
  have hM_ne : (frechetMedians P Y 0).Nonempty := by
    rw [hmed_eq]; exact nonempty_transformedFrechetMeans hY isClassS0Plus_id hint_id
  have hM_sub : frechetMedians P Y 0 ⊆ γ₀ '' Icc (-1 / 2) (1 / 2) := by
    rw [hmed_eq]
    exact transformedFrechetMeans_subset_of_ae_mem hY isClassS0Plus_id hint_id
      hseg_cl hseg_conv hae_Y
  have h_med_mem : ∀ m ∈ frechetMedians P Y 0, m = 0 := by
    intro m hm
    obtain ⟨t₀, ht₀, rfl⟩ := hM_sub hm
    have ht₀_med : IsTransformedFrechetMean id P U 0 t₀ := by
      have hint_U (t : ℝ) : Integrable (fun ω ↦ id (dist (U ω) t) - id (dist (U ω) 0)) P :=
        integrable_dist_sub hU t 0
      rw [isTransformedFrechetMean_iff_zero_le hint_U]
      intro t
      have hint_Y (z : Q) : Integrable (fun ω ↦ id (dist (Y ω) z) - id (dist (Y ω) 0)) P :=
        integrable_dist_sub hY z 0
      have hY_ge := (isTransformedFrechetMean_iff_zero_le hint_Y).1
        (mem_frechetMedians_iff.1 hm) (t • v)
      have heq_v : varFunctional id P U t₀ t = varFunctional id P Y (t₀ • v) (t • v) := by
        simp only [varFunctional_def, id_eq, dist_eq_norm, Y,
          show ∀ ω, U ω • v - t • v = (U ω - t) • v from fun ω ↦ (sub_smul _ _ _).symm,
          show ∀ ω, U ω • v - t₀ • v = (U ω - t₀) • v from fun ω ↦ (sub_smul _ _ _).symm,
          norm_smul, Real.norm_eq_abs, hv, mul_one]
      linarith
    obtain ⟨hge_half, hle_half⟩ := (isTransformedFrechetMean_id_real_iff hU t₀).1 ht₀_med
    have hge_eval : P.real {ω | t₀ ≤ U ω} = 1 / 2 - t₀ := by
      have hm_set : MeasurableSet (Ici t₀) := measurableSet_Ici
      rw [show {ω | t₀ ≤ U ω} = U ⁻¹' Ici t₀ from rfl, Measure.real_def,
        ← Measure.map_apply hU hm_set, hU_law,
        TauCeti.Probability.uniformMeasure_Ici (by norm_num) ht₀.1,
        ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 ht₀.2) (by norm_num))]
      ring
    have hle_eval : P.real {ω | U ω ≤ t₀} = t₀ + 1 / 2 := by
      have hm_set : MeasurableSet (Iic t₀) := measurableSet_Iic
      have hinter : Iic t₀ ∩ Ioc (-1 / 2 : ℝ) (1 / 2) = Ioc (-1 / 2 : ℝ) t₀ := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1, hx2.trans ht₀.2⟩⟩
      rw [show {ω | U ω ≤ t₀} = U ⁻¹' Iic t₀ from rfl, Measure.real_def,
        ← Measure.map_apply hU hm_set, hU_law, TauCeti.Probability.uniformMeasure_apply, hinter,
        Real.volume_Ioc, show (1 / 2 : ℝ) - -1 / 2 = 1 by norm_num]
      simp [ENNReal.toReal_ofReal (by linarith [ht₀.1] : 0 ≤ t₀ - (-1 / 2 : ℝ))]
      ring
    have ht₀_zero : t₀ = 0 := by linarith
    dsimp [γ₀]; rw [ht₀_zero, zero_smul]
  have hM_eq : frechetMedians P Y 0 = {0} := by
    obtain ⟨m, hm⟩ := hM_ne
    have hm0 : m = 0 := h_med_mem m hm
    ext q
    refine ⟨fun hq ↦ mem_singleton_iff.2 (h_med_mem q hq), fun hq ↦ ?_⟩
    have hqm : q = m := (mem_singleton_iff.1 hq).trans hm0.symm
    rw [hqm]
    exact hm
  refine ⟨hM_eq, fun q ↦ ?_⟩
  intro p s h r
  have hcs : |⟪q, v⟫_ℝ| ≤ ‖q‖ := by
    simpa [hv, mul_one] using abs_real_inner_le_norm q v
  have hinner_sq_le : ⟪q, v⟫_ℝ ^ 2 ≤ ‖q‖ ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le hcs) (le_of_abs_le hcs)
    simpa using this
  have hs_norm : s = ‖p‖ := by
    dsimp [s, p]
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
  have hqp_sq : ‖q - p‖ ^ 2 = ‖q‖ ^ 2 - ⟪q, v⟫_ℝ ^ 2 := by
    dsimp [p]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
      sq_abs]
    ring
  have hh_norm : h = ‖q - p‖ := by
    dsimp [h]
    rw [← hqp_sq, Real.sqrt_sq (norm_nonneg (q - p))]
  have hs_nn : 0 ≤ s := abs_nonneg _
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hsh_sq : s ^ 2 + h ^ 2 = ‖q‖ ^ 2 := by
    dsimp [s, h]
    rw [sq_abs, Real.sq_sqrt (sub_nonneg.2 hinner_sq_le)]
    ring
  have hq_le_r : ‖q‖ ≤ r := by
    have hr_sq : ‖q‖ ^ 2 ≤ r ^ 2 := by
      dsimp [r]; nlinarith [mul_nonneg hs_nn hh_nn]
    exact le_of_sq_le_sq hr_sq (add_nonneg hs_nn hh_nn)
  have hr_le_sqrt2 : r ≤ Real.sqrt 2 * ‖q‖ := by
    have hr_sq : r ^ 2 ≤ (Real.sqrt 2 * ‖q‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [r]
      nlinarith [sq_nonneg (s - h)]
    exact le_of_sq_le_sq hr_sq (by positivity)
  have hU_calc : r * P.real {ω | U ω ∈ Icc 0 r} -
      ∫ ω, {ω | U ω ∈ Icc 0 r}.indicator U ω ∂P =
      min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) := by
    obtain ⟨hp_u, hi_u⟩ := uniformMeasure_half_eval_prob_and_integral (add_nonneg hs_nn hh_nn)
    have hp_eq : P.real {ω | U ω ∈ Icc 0 r} =
        (TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)).real (Icc 0 r) := by
      rw [show {ω | U ω ∈ Icc 0 r} = U ⁻¹' Icc 0 r from rfl, Measure.real_def,
        ← Measure.map_apply hU measurableSet_Icc, hU_law, ← Measure.real_def]
    have hi_eq : ∫ ω, {ω | U ω ∈ Icc 0 r}.indicator U ω ∂P =
        ∫ x, (Icc 0 r).indicator id x ∂TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2) := by
      have heq_fn : {ω | U ω ∈ Icc 0 r}.indicator U =
          fun ω ↦ (Icc 0 r).indicator id (U ω) := by
        ext ω
        by_cases hω : U ω ∈ Icc 0 r
        · rw [indicator_of_mem (show ω ∈ {ω | U ω ∈ Icc 0 r} from hω),
            indicator_of_mem hω, id_eq]
        · rw [indicator_of_notMem (show ω ∉ {ω | U ω ∈ Icc 0 r} from hω),
            indicator_of_notMem hω]
      rw [heq_fn, ← integral_map hU.aemeasurable
        (measurable_id.indicator measurableSet_Icc).stronglyMeasurable.aestronglyMeasurable,
        hU_law]
    rw [hp_eq, hi_eq, hp_u, hi_u]
    ring
  have hmin_le : (1 / 2 : ℝ) * r * min (1 / 2) r ≤
      min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) := by
    have hc0 : 0 ≤ min (1 / 2) r := le_min (by norm_num) (add_nonneg hs_nn hh_nn)
    have hcr : min (1 / 2) r ≤ r := min_le_right _ _
    nlinarith
  have hvar_lb : min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) ≤ varFunctional id P Y 0 q := by
    let sg : ℝ := if 0 ≤ ⟪q, v⟫_ℝ then 1 else -1
    have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    let w : Q := sg • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
      dsimp [sg]; split_ifs <;> norm_num
    let U' : Ω → ℝ := fun ω ↦ sg * U ω
    have hU' : Measurable U' := measurable_const.mul hU
    have hU'_law : P.map U' = TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2) := by
      by_cases hq_nn : 0 ≤ ⟪q, v⟫_ℝ
      · have hsg1 : sg = 1 := by simp [sg, hq_nn]
        have heq : U' = U := funext fun ω ↦ by simp [U', hsg1]
        rw [heq, hU_law]
      · have hsgm : sg = -1 := by simp [sg, hq_nn]
        have heq : U' = fun ω ↦ -U ω := funext fun ω ↦ by simp [U', hsgm]
        rw [heq, show (fun ω ↦ -U ω) = Neg.neg ∘ U from rfl,
          ← Measure.map_map measurable_neg hU, hU_law, uniformMeasure_neg_symm_eq_self]
    have hY_eq : Y = fun ω ↦ U' ω • w := funext fun ω ↦ by
      dsimp [Y, U', w]
      rw [smul_smul, show sg * U ω * sg = (sg ^ 2) * U ω by ring, hsg_sq, one_mul]
    have hqw : ⟪q, w⟫_ℝ = s := by
      dsimp [w, s, sg]
      rw [real_inner_smul_right]
      split_ifs with hq_nn
      · rw [one_mul, abs_of_nonneg hq_nn]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hq_nn)]
    have hp_eq_sw : p = s • w := by
      dsimp [p, w, s, sg]
      rw [smul_smul]
      split_ifs with hq_nn
      · rw [abs_of_nonneg hq_nn, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hq_nn), mul_neg, mul_one, neg_neg]
    let γ : ℝ → Q := fun t ↦ t • w
    have hγ : IsUnitSpeedGeodesicOn γ univ := by
      rw [isUnitSpeedGeodesicOn_iff]
      refine ⟨convex_univ, fun a _ b _ ↦ ?_⟩
      rw [dist_eq_norm, show γ a - γ b = (a - b) • w from (sub_smul _ _ _).symm, norm_smul,
        Real.norm_eq_abs, hw_norm, mul_one]
    have hsupp : (P.map Y).real (γ '' univ) = 1 := by
      have hmeas_img : MeasurableSet (γ '' univ) :=
        (isClosed_image_of_isUnitSpeedGeodesicOn isClosed_univ hγ).measurableSet
      rw [Measure.real_def, Measure.map_apply hY hmeas_img]
      have huniv : Y ⁻¹' (γ '' univ) = univ := by
        ext ω
        simp only [mem_preimage, mem_image, mem_univ, true_and, iff_true]
        exact ⟨U' ω, by rw [hY_eq]⟩
      rw [huniv, measure_univ, ENNReal.toReal_one]
    have hm0 : IsTransformedFrechetMean id P Y 0 0 :=
      mem_frechetMedians_iff.1 (hM_eq.symm ▸ mem_singleton 0)
    have hp_min : ∀ z ∈ γ '' univ, dist q p ≤ dist q z := by
      rintro _ ⟨t, -, rfl⟩
      have hsq : dist q p ^ 2 ≤ dist q (t • w) ^ 2 := by
        have hqs : ⟪q, s • w⟫_ℝ = s * s := by rw [real_inner_smul_right, hqw]
        have hqt : ⟪q, t • w⟫_ℝ = t * s := by rw [real_inner_smul_right, hqw]
        have hsw : ‖s • w‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
        have htw : ‖t • w‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
        rw [hp_eq_sw, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hqs, hqt,
          hsw, htw]
        have hs_sq : |s| ^ 2 = s ^ 2 := sq_abs s
        have ht_sq : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [sq_nonneg (t - s), hs_sq, ht_sq]
      exact le_of_sq_le_sq hsq dist_nonneg
    let γInv : Q → ℝ := fun y ↦ ⟪y, w⟫_ℝ
    have hinv_meas : Measurable γInv := (continuous_id.inner continuous_const).measurable
    have hinv : ∀ t ∈ univ, γInv (γ t) = t := fun t _ ↦ by
      dsimp [γInv, γ]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    have hbound := median_geodesic_bound_of_normalized hY isClosed_univ (mem_univ 0) hγ hsupp
      (by simp [γ]) hm0 ⟨s, mem_univ s, hp_eq_sw.symm⟩ hp_min (mem_univ s) hs_nn hp_eq_sw.symm
      hinv_meas hinv
    have hX_eq : ∀ ω, γInv (Y ω) = U' ω := fun ω ↦ by
      rw [hY_eq]
      exact hinv (U' ω) (mem_univ _)
    have ha0_eq : P.real {ω | Y ω = 0} = 0 := by
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
      have hset : {ω | Y ω = 0} = U' ⁻¹' {0} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, hY_eq, smul_eq_zero]
        exact ⟨fun h ↦ h.resolve_right hw_ne, fun h ↦ Or.inl h⟩
      rw [hset, Measure.real_def, ← Measure.map_apply hU' (measurableSet_singleton 0), hU'_law,
        TauCeti.Probability.uniformMeasure_apply]
      have hvol : volume ({(0 : ℝ)} ∩ Ioc (-1 / 2 : ℝ) (1 / 2)) = 0 :=
        measure_mono_null inter_subset_left Real.volume_singleton
      rw [hvol, mul_zero, ENNReal.toReal_zero]
    have ha_symm : P.real {ω | U' ω < 0} = P.real {ω | 0 < U' ω} := by
      have hset1 : {ω | U' ω < 0} = U' ⁻¹' Iio 0 := rfl
      have hset2 : {ω | 0 < U' ω} = U' ⁻¹' Ioi 0 := rfl
      rw [hset1, hset2, Measure.real_def, Measure.real_def,
        ← Measure.map_apply hU' measurableSet_Iio, ← Measure.map_apply hU' measurableSet_Ioi,
        hU'_law]
      have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
      rw [← uniformMeasure_neg_symm_eq_self,
        Measure.map_apply measurable_neg measurableSet_Iio, hpre, uniformMeasure_neg_symm_eq_self]
    have hdp0 : dist p 0 = s := by
      rw [dist_zero_right, ← hs_norm]
    have hdqp : dist q p = h := by
      rw [dist_eq_norm, ← hh_norm]
    have hdr : dist q p + dist p 0 = r := by
      rw [hdqp, hdp0]; dsimp [r]; ring
    have hint_eq :
        ∫ ω, {ω | U' ω ∈ Ioc 0 (dist q p + dist p 0)}.indicator
            (fun ω' ↦ dist q p + dist p 0 - dist (Y ω') 0) ω ∂P =
          min (1 / 2) r * (r - (1 / 2) * min (1 / 2) r) := by
      rw [hdr]
      have hpt_eq :
          {ω | U' ω ∈ Ioc 0 r}.indicator (fun ω' ↦ r - dist (Y ω') 0) =
            fun ω ↦ (Ioc 0 r).indicator (fun x ↦ r - x) (U' ω) := by
        ext ω
        by_cases hω : U' ω ∈ Ioc 0 r
        · have hy_dist : dist (Y ω) 0 = U' ω := by
            rw [hY_eq, dist_zero_right, norm_smul, Real.norm_eq_abs, hw_norm, mul_one,
              abs_of_pos hω.1]
          rw [indicator_of_mem (show ω ∈ {ω | U' ω ∈ Ioc 0 r} from hω), indicator_of_mem hω,
            hy_dist]
        · rw [indicator_of_notMem (show ω ∉ {ω | U' ω ∈ Ioc 0 r} from hω), indicator_of_notMem hω]
      have hmap_int :
          ∫ ω, (Ioc 0 r).indicator (fun x ↦ r - x) (U' ω) ∂P =
            ∫ x, (Ioc 0 r).indicator (fun x ↦ r - x) x ∂
              TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2) := by
        have hm_f : StronglyMeasurable ((Ioc 0 r).indicator (fun x ↦ r - x)) :=
          ((measurable_const.sub measurable_id).indicator measurableSet_Ioc).stronglyMeasurable
        rw [← integral_map hU'.aemeasurable hm_f.aestronglyMeasurable, hU'_law]
      have hae_oc_cc :
          (Ioc 0 r).indicator (fun x : ℝ ↦ r - x) =ᵐ[
              TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)]
            (Icc 0 r).indicator (fun x : ℝ ↦ r - x) := by
        have hnull : TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2) {0} = 0 := by
          rw [TauCeti.Probability.uniformMeasure_apply]
          have hvol : volume ({(0 : ℝ)} ∩ Ioc (-1 / 2 : ℝ) (1 / 2)) = 0 :=
            measure_mono_null inter_subset_left Real.volume_singleton
          rw [hvol, mul_zero]
        have hcomp : ({0} : Set ℝ)ᶜ ∈
            ae (TauCeti.Probability.uniformMeasure (-1 / 2 : ℝ) (1 / 2)) :=
          compl_mem_ae_iff.2 hnull
        filter_upwards [hcomp] with x hx
        by_cases h1 : x ∈ Ioc 0 r
        · simp [h1, Ioc_subset_Icc_self h1]
        · have h2 : x ∉ Icc 0 r := fun hcc ↦ h1 ⟨lt_of_le_of_ne hcc.1 (Ne.symm hx), hcc.2⟩
          simp [h1, h2]
      rw [hpt_eq, hmap_int, integral_congr_ae hae_oc_cc]
      set c := min (1 / 2 : ℝ) r
      have hc0 : 0 ≤ c := le_min (by norm_num) (add_nonneg hs_nn hh_nn)
      have hinter_oc : Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Icc 0 r = Icc 0 c := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Icc, c, le_min_iff]
        exact ⟨fun ⟨⟨_, h2⟩, h3, h4⟩ ↦ ⟨h3, h2, h4⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, h2⟩, h1, h3⟩⟩
      rw [TauCeti.Probability.uniformMeasure_eq_smul, integral_smul_measure,
        show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one, inv_one,
        ENNReal.toReal_one, one_smul, ← integral_indicator measurableSet_Ioc]
      have heq_ind : (Ioc (-1 / 2 : ℝ) (1 / 2)).indicator ((Icc 0 r).indicator (fun x ↦ r - x)) =
          (Icc 0 c).indicator (fun x ↦ r - x) := by
        ext x
        simp only [indicator_apply, ← hinter_oc, mem_inter_iff]
        by_cases h1 : x ∈ Ioc (-1 / 2 : ℝ) (1 / 2) <;> by_cases h2 : x ∈ Icc 0 r <;>
          simp only [h1, h2, ↓reduceIte, and_self, and_true, and_false]
      rw [heq_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hc0]
      have hid : Continuous (fun x : ℝ ↦ x) := continuous_id
      change (∫ x in (0 : ℝ)..c, (fun _ ↦ r) x - (fun x : ℝ ↦ x) x) = _
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 c)
          (hid.intervalIntegrable 0 c),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    dsimp only at hbound
    simp_rw [hX_eq] at hbound
    rw [ha0_eq, ha_symm, hint_eq] at hbound
    linarith
  exact ⟨hs_norm, hh_norm, hq_le_r, hr_le_sqrt2, hU_calc, hmin_le, hvar_lb⟩

end HilbertUniformExample

end

end Papers.arxiv_2310_13668
