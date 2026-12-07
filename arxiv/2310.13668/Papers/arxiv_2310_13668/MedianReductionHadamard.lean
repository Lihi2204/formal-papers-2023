module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.MedianReduction
import Papers.arxiv_2310_13668.TransformationExamples
import Papers.arxiv_2310_13668.TransformationAsymptotics
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Papers.arxiv_2310_13668.StrongConvexity
import Papers.arxiv_2310_13668.GConvexSecondDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Affine-Tail Median Reduction in Hadamard Spaces and General-Metric Counterexample

Formalization of the Huber flat-threshold computation, the general-metric counterexample to
Remark (i) on `thm:affinereduction` (`thm_affinereduction_general_metric_counterexample`), and
the Hadamard-space equivalence (`affineReduction_hadamard`) from Section 6.1 of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v4`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

section AffineReduction

/-- Derivative of the Huber loss `huberLoss δ`: `HasDerivAt (huberLoss δ) (min x δ) x`. -/
lemma hasDerivAt_huberLoss {δ : ℝ} (x : ℝ) :
    HasDerivAt (huberLoss δ) (min x δ) x := by
  have hd_left : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
    have h1 := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
    exact (h1.congr_deriv (by simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [sq])
  have hd_right : HasDerivAt (fun y : ℝ ↦ δ * (y - (1 / 2 : ℝ) * δ)) δ x :=
    (((hasDerivAt_id x).sub_const ((1 / 2 : ℝ) * δ)).const_mul δ).congr_deriv (by ring)
  rcases lt_trichotomy x δ with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact hd_left.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ huberLoss_le (mem_Iio.1 hy).le)
  · subst heq; rw [min_self]
    have hL : HasDerivWithinAt (huberLoss x) x (Iic x) x :=
      hd_left.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ huberLoss_le hy) (huberLoss_le le_rfl)
    have hR : HasDerivWithinAt (huberLoss x) x (Ici x) x := by
      refine hd_right.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [huberLoss_le le_rfl]; ring)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hxy
      · rw [huberLoss_le le_rfl]; ring
      · exact huberLoss_gt hxy
    have hU := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU
  · rw [min_eq_right hgt.le]
    exact hd_right.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ huberLoss_gt hy)

/-- For `δ > 0`, the flat threshold of the Huber loss `huberLoss δ` is `ENNReal.ofReal δ`. -/
theorem tauFlatThreshold_huberLoss {δ : ℝ} (hδ : 0 < δ) :
    tauFlatThreshold (huberLoss δ) = ENNReal.ofReal δ := by
  have hle : tauFlatThreshold (huberLoss δ) ≤ ENNReal.ofReal δ := by
    rw [tauFlatThreshold_def]
    refine sInf_le ⟨δ, hδ, rfl, ?_⟩
    have hev : tauDeriv (huberLoss δ) =ᶠ[𝓝[>] δ] fun _ ↦ δ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [tauDeriv_of_pos (hδ.trans hx), (hasDerivAt_huberLoss x (δ := δ)).deriv,
        min_eq_right (le_of_lt hx)]
    have hval : tauDeriv (huberLoss δ) δ = δ := by
      rw [tauDeriv_of_pos hδ, (hasDerivAt_huberLoss δ (δ := δ)).deriv, min_self]
    have hdr : HasDerivWithinAt (tauDeriv (huberLoss δ)) 0 (Ioi δ) δ :=
      (hasDerivWithinAt_const δ (Ioi δ) δ).congr_of_eventuallyEq hev hval
    rw [tauRightSecondDeriv_def]
    exact (hasRightDerivAt_iff.2 hdr).rightDeriv_eq
  have hge : ENNReal.ofReal δ ≤ tauFlatThreshold (huberLoss δ) := by
    rw [tauFlatThreshold_def]
    refine le_sInf ?_
    rintro _ ⟨x, hx_pos, rfl, hx0⟩
    by_contra! hlt
    have hx_lt : x < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).1 hlt
    have hev : tauDeriv (huberLoss δ) =ᶠ[𝓝[>] x] fun u ↦ u := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx_lt)] with u hxu huδ
      rw [tauDeriv_of_pos (hx_pos.trans hxu), (hasDerivAt_huberLoss u (δ := δ)).deriv,
        min_eq_left (le_of_lt huδ)]
    have hx_val : tauDeriv (huberLoss δ) x = x := by
      rw [tauDeriv_of_pos hx_pos, (hasDerivAt_huberLoss x (δ := δ)).deriv,
        min_eq_left hx_lt.le]
    have hdr : HasDerivWithinAt (tauDeriv (huberLoss δ)) 1 (Ioi x) x :=
      (hasDerivWithinAt_id x (Ioi x)).congr_of_eventuallyEq hev hx_val
    rw [tauRightSecondDeriv_def] at hx0
    have h1 := (hasRightDerivAt_iff.2 hdr).rightDeriv_eq
    linarith
  exact le_antisymm hle hge

/-- Counterexample to Remark (i) after `thm:affinereduction` (`sec_varineq_hadamard_median.tex:36`):
on the 3-point Euclidean subspace $\{ (0, 0), (-12/13, 5/13), (12/13, 5/13) \} \subset \mathbb{R}^2$
with $P = \frac{1}{2}\delta_{y_1} + \frac{1}{2}\delta_{y_2}$ and $\tau = \tau_{\mathsf{h}, 1}$,
$m = (0, 0) \in B_0 \cap \mathrm{argmin}\, v_\tau$ while
$B_0 \cap \mathrm{argmin}\, v_1 = \emptyset \neq \{m\} = \mathrm{argmin}\, v_\tau$. -/
theorem thm_affinereduction_general_metric_counterexample :
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(12 / 13 : ℝ), 5 / 13]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12 / 13, 5 / 13]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | p = p₀ ∨ p = p₁ ∨ p = p₂}
    let m : S := ⟨p₀, Or.inl rfl⟩
    let y₁ : S := ⟨p₁, Or.inr (Or.inl rfl)⟩
    let y₂ : S := ⟨p₂, Or.inr (Or.inr rfl)⟩
    let P : Measure S := (1 / 2 : ℝ≥0∞) • Measure.dirac y₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac y₂
    let τ : ℝ → ℝ := huberLoss 1
    IsProbabilityMeasure P ∧
      IsClassS0Plus τ ∧
      tauFlatThreshold τ < ⊤ ∧
      m ∈ transformedFrechetMeans τ P id m ∧
      P.real {ω : S | ENNReal.ofReal (dist ω m) < tauFlatThreshold τ} = 0 ∧
      transformedFrechetMeans τ P id m ≠
        {q : S | P.real {ω : S | ENNReal.ofReal (dist ω q) < tauFlatThreshold τ} = 0} ∩
          frechetMedians P id m := by
  intro p₀ p₁ p₂ S m y₁ y₂ P τ
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]
  have hτ : IsClassS0Plus τ := huberLoss_mem_isClassS0Plus zero_lt_one
  have hd_m1 : dist m y₁ = 1 := by
    change dist p₀ p₁ = 1
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    norm_num [p₁, Fin.sum_univ_two]
  have hd_m2 : dist m y₂ = 1 := by
    change dist p₀ p₂ = 1
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    norm_num [p₂, Fin.sum_univ_two]
  have hd_12 : dist y₁ y₂ = 24 / 13 := by
    change dist p₁ p₂ = 24 / 13
    rw [EuclideanSpace.dist_eq]
    norm_num [p₁, p₂, Fin.sum_univ_two, Real.dist_eq]
    rw [show (576 : ℝ) = 24 ^ 2 by norm_num, show (169 : ℝ) = 13 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  have hy_ne : y₁ ≠ y₂ := fun h ↦ by
    have : dist y₁ y₂ = 0 := by rw [h, dist_self]
    rw [hd_12] at this; norm_num at this
  have hthr_eq : tauFlatThreshold τ = ENNReal.ofReal 1 := tauFlatThreshold_huberLoss zero_lt_one
  have hthr_lt_top : tauFlatThreshold τ < ⊤ := by rw [hthr_eq]; exact ENNReal.ofReal_lt_top
  have hP_eval {A : Set S} (hA : MeasurableSet A) : P A =
      (1 / 2 : ℝ≥0∞) * A.indicator 1 y₁ + (1 / 2 : ℝ≥0∞) * A.indicator 1 y₂ := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  have hint_P (f : S → ℝ) :
      Integrable f P ∧ ∫ ω, f ω ∂P = (f y₁ + f y₂) / 2 := by
    have hcompl : P ({y₁, y₂} : Set S)ᶜ = 0 := by
      have hm_c : MeasurableSet (({y₁, y₂} : Set S)ᶜ) :=
        ((measurableSet_singleton y₁).union (measurableSet_singleton y₂)).compl
      rw [hP_eval hm_c]
      simp
    have hae : f =ᵐ[P] ({y₁} : Set S).indicator (fun _ ↦ f y₁) +
        ({y₂} : Set S).indicator (fun _ ↦ f y₂) := by
      filter_upwards [compl_mem_ae_iff.2 hcompl] with ω hω
      simp only [compl_compl, mem_insert_iff, mem_singleton_iff] at hω
      rcases hω with rfl | rfl
      · simp [hy_ne]
      · simp [hy_ne.symm]
    have h1 : Integrable (({y₁} : Set S).indicator (fun _ ↦ f y₁)) P :=
      (integrable_const _).indicator (measurableSet_singleton y₁)
    have h2 : Integrable (({y₂} : Set S).indicator (fun _ ↦ f y₂)) P :=
      (integrable_const _).indicator (measurableSet_singleton y₂)
    refine ⟨(h1.add h2).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    change ∫ ω, ({y₁} : Set S).indicator (fun _ ↦ f y₁) ω +
        ({y₂} : Set S).indicator (fun _ ↦ f y₂) ω ∂P = (f y₁ + f y₂) / 2
    rw [integral_add h1 h2, integral_indicator (measurableSet_singleton y₁),
      integral_indicator (measurableSet_singleton y₂), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def,
      hP_eval (measurableSet_singleton y₁), hP_eval (measurableSet_singleton y₂)]
    simp only [indicator_of_mem (mem_singleton _), Pi.one_apply,
      indicator_of_notMem (by simp [hy_ne] : y₁ ∉ ({y₂} : Set S)),
      indicator_of_notMem (by simp [hy_ne.symm] : y₂ ∉ ({y₁} : Set S)),
      mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  have hm_b0 : P.real {ω : S | ENNReal.ofReal (dist ω m) < tauFlatThreshold τ} = 0 := by
    have hS_eq : {ω : S | ENNReal.ofReal (dist ω m) < tauFlatThreshold τ} =
        {ω : S | dist ω m < 1} := by
      ext ω; simp [hthr_eq]
    have hS_meas : MeasurableSet {ω : S | dist ω m < 1} :=
      (continuous_id.dist continuous_const).measurable measurableSet_Iio
    rw [hS_eq, Measure.real_def, hP_eval hS_meas]
    have h1 : y₁ ∉ {ω : S | dist ω m < 1} := fun h ↦ by
      rw [mem_ofPred_eq, dist_comm, hd_m1] at h; exact lt_irrefl 1 h
    have h2 : y₂ ∉ {ω : S | dist ω m < 1} := fun h ↦ by
      rw [mem_ofPred_eq, dist_comm, hd_m2] at h; exact lt_irrefl 1 h
    simp [indicator_of_notMem h1, indicator_of_notMem h2]
  have hm_mean : m ∈ transformedFrechetMeans τ P id m := by
    rw [mem_transformedFrechetMeans_iff, isTransformedFrechetMean_iff]
    refine ⟨fun q ↦ (hint_P _).1, fun q ↦ ?_⟩
    rw [varFunctional_def, varFunctional_def, (hint_P _).2, (hint_P _).2]
    simp only [id_eq]
    rcases q.2 with hq | hq | hq
    · have hqm : q = m := Subtype.ext hq
      rw [hqm, dist_comm y₁ m, dist_comm y₂ m, hd_m1, hd_m2]
    · have hq1 : q = y₁ := Subtype.ext hq
      rw [hq1, dist_self, dist_comm y₁ m, dist_comm y₂ m, dist_comm y₂ y₁,
        hd_m1, hd_m2, hd_12]
      dsimp [τ]
      rw [huberLoss_le (by norm_num : (0 : ℝ) ≤ 1), huberLoss_le (by norm_num : (1 : ℝ) ≤ 1),
        huberLoss_gt (by norm_num : (1 : ℝ) < 24 / 13)]
      norm_num
    · have hq2 : q = y₂ := Subtype.ext hq
      rw [hq2, dist_self, dist_comm y₁ m, dist_comm y₂ m, hd_m1, hd_m2, hd_12]
      dsimp [τ]
      rw [huberLoss_le (by norm_num : (0 : ℝ) ≤ 1), huberLoss_le (by norm_num : (1 : ℝ) ≤ 1),
        huberLoss_gt (by norm_num : (1 : ℝ) < 24 / 13)]
      norm_num
  have hm_nmed : m ∉ frechetMedians P id m := by
    intro hm_med
    have hle := (isTransformedFrechetMean_iff.1 (mem_frechetMedians_iff.1 hm_med)).2 y₁
    rw [varFunctional_def, varFunctional_def, (hint_P _).2, (hint_P _).2] at hle
    simp only [id_eq, dist_comm y₁ m, dist_comm y₂ m, dist_comm y₂ y₁,
      hd_m1, hd_m2, hd_12, dist_self] at hle
    norm_num at hle
  have heq_ne : transformedFrechetMeans τ P id m ≠
      {q : S | P.real {ω : S | ENNReal.ofReal (dist ω q) < tauFlatThreshold τ} = 0} ∩
        frechetMedians P id m := by
    intro heq
    have hm_in : m ∈ {q : S | P.real {ω : S | ENNReal.ofReal (dist ω q) < tauFlatThreshold τ} = 0} ∩
        frechetMedians P id m := by
      rw [← heq]; exact hm_mean
    exact hm_nmed hm_in.2
  exact ⟨hP, hτ, hthr_lt_top, hm_mean, hm_b0, heq_ne⟩

/-- In any $\mathrm{CAT}(0)$ Hadamard space, if `m ∈ transformedFrechetMeans τ P Y o ∩ B₀`,
then automatically `m ∈ frechetMedians P Y o`. -/
theorem mem_frechetMedians_of_mem_transformedFrechetMeans_hadamard {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ}
    (hτ : IsClassS0Plus τ) (hx₀_fin : tauFlatThreshold τ < ⊤) {o m : Q}
    (hm_τ : IsTransformedFrechetMean τ P Y o m)
    (hm_b0 : P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0) :
    IsTransformedFrechetMean id P Y o m := by
  set x₀ := (tauFlatThreshold τ).toReal
  set b := tauDeriv τ x₀
  obtain ⟨hb_pos, hd_le, hderiv_ge, -, htau_ge⟩ := tauFlatThreshold_lt_top_affine hτ hx₀_fin
  have hx₀_ofReal : ENNReal.ofReal x₀ = tauFlatThreshold τ :=
    ENNReal.ofReal_toReal hx₀_fin.ne
  have hint_τ (q : Q) := integrable_tau_dist_sub_of_flat (P := P) hY hτ hx₀_fin o q
  have hint_id (q : Q) := integrable_dist_sub (P := P) hY q o
  rw [isTransformedFrechetMean_iff_zero_le hint_id]
  intro q
  by_cases hqm : q = m
  · subst hqm; simp [varFunctional_def]
  have hm_null : P {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).1 hm_b0
  have hm_ae : ∀ᵐ ω ∂P, x₀ ≤ dist (Y ω) m := by
    filter_upwards [compl_mem_ae_iff.2 hm_null] with ω hω
    by_contra! hlt
    exact hω (by
      rw [mem_ofPred_eq, ← hx₀_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hlt)).2 hlt)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := tauFlatThreshold τ)) with hx₀_eq | hx₀_pos
  · have hlin : ∀ x ≥ 0, τ x = b * x := fun x hx ↦ by
      have hge := htau_ge x (by linarith)
      have hz := htau_ge 0 (by linarith)
      rw [hτ.map_zero] at hz
      linarith
    have heq_v : varFunctional τ P Y m q = b * varFunctional id P Y m q := by
      rw [varFunctional_def, varFunctional_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      simp only [id_eq, hlin (dist (Y ω) q) dist_nonneg, hlin (dist (Y ω) m) dist_nonneg]
      ring
    have hv_nn : 0 ≤ varFunctional τ P Y m q :=
      (isTransformedFrechetMean_iff_zero_le hint_τ).1 hm_τ q
    rw [heq_v] at hv_nn
    exact nonneg_of_mul_nonneg_right hv_nn hb_pos
  · set L : ℝ := dist m q
    have hL_pos : 0 < L := dist_pos.2 (Ne.symm hqm)
    set γ : ℝ → Q := catZeroUnitGeodesic m q
    have hγ_geod : IsUnitSpeedGeodesicOn γ (Icc 0 L) :=
      isUnitSpeedGeodesicOn_catZeroUnitGeodesic m q
    have hconv_I : Convex ℝ (Icc 0 L) := convex_Icc 0 L
    have h0_rt : (0 : ℝ) ∈ rightTrim (Icc 0 L) :=
      mem_rightTrim_iff.2 ⟨left_mem_Icc.2 hL_pos.le, L, right_mem_Icc.2 hL_pos.le, hL_pos⟩
    let tseq : ℕ → ℝ := fun n ↦ L / (n + 1 : ℝ)
    have ht_pos (n : ℕ) : 0 < tseq n := by dsimp [tseq]; positivity
    have ht_le (n : ℕ) : tseq n ≤ L := div_le_self hL_pos.le (by linarith : (1 : ℝ) ≤ n + 1)
    have ht_lim : Tendsto tseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
        Eventually.of_forall ht_pos⟩
    let Fτ : ℕ → Ω → ℝ := fun n ω ↦ (τ (dist (Y ω) (γ (tseq n))) - τ (dist (Y ω) m)) / tseq n
    let Fid : ℕ → Ω → ℝ := fun n ω ↦ (dist (Y ω) (γ (tseq n)) - dist (Y ω) m) / tseq n
    let Rτ : Ω → ℝ := fun ω ↦ rightDeriv (τ ∘ fun t ↦ dist (Y ω) (γ t)) 0
    let Rid : Ω → ℝ := fun ω ↦ rightDeriv (fun t ↦ dist (Y ω) (γ t)) 0
    have hRτ_lim (ω : Ω) : Tendsto (fun n ↦ Fτ n ω) atTop (𝓝 (Rτ ω)) := by
      have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
      have hdr := hasRightDerivAt_comp_tau hτ.toIsClassS hconv_I hgc h0_rt
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hasRightDerivAt_iff.1 hdr)
      rw [sdiff_singleton_eq_self self_notMem_Ioi, ← hdr.rightDeriv_eq] at hsl
      refine (hsl.comp ht_lim).congr fun n ↦ ?_
      change slope (τ ∘ fun t ↦ dist (Y ω) (γ t)) 0 (tseq n) = Fτ n ω
      rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero]
      simp [Fτ, γ, catZeroUnitGeodesic_zero]
    have hRid_lim (ω : Ω) : Tendsto (fun n ↦ Fid n ω) atTop (𝓝 (Rid ω)) := by
      have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
      have hdr := hasRightDerivAt_of_isGConvexOn hconv_I hgc h0_rt
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 (hasRightDerivAt_iff.1 hdr.1)
      rw [sdiff_singleton_eq_self self_notMem_Ioi, ← hdr.1.rightDeriv_eq] at hsl
      refine (hsl.comp ht_lim).congr fun n ↦ ?_
      change slope (fun t ↦ dist (Y ω) (γ t)) 0 (tseq n) = Fid n ω
      rw [slope_def_field, sub_zero]
      simp [Fid, γ, catZeroUnitGeodesic_zero]
    have hmeas_τd (z : Q) : Measurable (fun ω ↦ τ (dist (Y ω) z)) := by
      have hcont : Continuous (fun x : ℝ ↦ τ (max x 0)) :=
        (continuousOn_of_isClassS hτ.toIsClassS).comp_continuous
          (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
      have heq : (fun ω ↦ τ (dist (Y ω) z)) = fun ω ↦ τ (max (dist (Y ω) z) 0) := by
        ext ω; rw [max_eq_left dist_nonneg]
      rw [heq]
      exact hcont.measurable.comp ((continuous_id.dist continuous_const).measurable.comp hY)
    have hFτ_meas (n : ℕ) : AEStronglyMeasurable (Fτ n) P :=
      (((hmeas_τd (γ (tseq n))).sub (hmeas_τd m)).div_const (tseq n)).aestronglyMeasurable
    have hFid_meas (n : ℕ) : AEStronglyMeasurable (Fid n) P :=
      ((((continuous_id.dist continuous_const).measurable.comp hY).sub
        ((continuous_id.dist continuous_const).measurable.comp hY)).div_const
          (tseq n)).aestronglyMeasurable
    have hFτ_bd (n : ℕ) (ω : Ω) : ‖Fτ n ω‖ ≤ b := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
      have hcc := abs_sub_le_mul_tauDeriv_midpoint hτ.toIsClassS
        (x := dist (Y ω) (γ (tseq n))) (y := dist (Y ω) m) dist_nonneg dist_nonneg
      have hdist_γ : dist (γ (tseq n)) m = tseq n := by
        have hd := (isUnitSpeedGeodesicOn_iff.1 hγ_geod).2 (tseq n)
          ⟨(ht_pos n).le, ht_le n⟩ 0 (left_mem_Icc.2 hL_pos.le)
        simpa [γ, catZeroUnitGeodesic_zero, abs_of_pos (ht_pos n)] using hd
      have htri : |dist (Y ω) (γ (tseq n)) - dist (Y ω) m| ≤ tseq n := by
        have h1 := abs_dist_sub_le (γ (tseq n)) m (Y ω)
        rw [dist_comm (γ (tseq n)) (Y ω), dist_comm m (Y ω), hdist_γ] at h1
        exact h1
      have hmid_nn : 0 ≤ (dist (Y ω) (γ (tseq n)) + dist (Y ω) m) / 2 :=
        div_nonneg (add_nonneg dist_nonneg dist_nonneg) zero_le_two
      have hdm := hd_le _ hmid_nn
      have hdn := tauDeriv_nonneg hτ.toIsClassS _ (mem_Ici.2 hmid_nn)
      calc |τ (dist (Y ω) (γ (tseq n))) - τ (dist (Y ω) m)|
          ≤ |dist (Y ω) (γ (tseq n)) - dist (Y ω) m| *
              tauDeriv τ ((dist (Y ω) (γ (tseq n)) + dist (Y ω) m) / 2) := hcc
        _ ≤ tseq n * b := mul_le_mul htri hdm hdn (ht_pos n).le
        _ = b * tseq n := mul_comm _ _
    have hFid_bd (n : ℕ) (ω : Ω) : ‖Fid n ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n), one_mul]
      have hdist_γ : dist (γ (tseq n)) m = tseq n := by
        have hd := (isUnitSpeedGeodesicOn_iff.1 hγ_geod).2 (tseq n)
          ⟨(ht_pos n).le, ht_le n⟩ 0 (left_mem_Icc.2 hL_pos.le)
        simpa [γ, catZeroUnitGeodesic_zero, abs_of_pos (ht_pos n)] using hd
      have h1 := abs_dist_sub_le (γ (tseq n)) m (Y ω)
      rw [dist_comm (γ (tseq n)) (Y ω), dist_comm m (Y ω), hdist_γ] at h1
      exact h1
    have htend_τ : Tendsto (fun n ↦ ∫ ω, Fτ n ω ∂P) atTop (𝓝 (∫ ω, Rτ ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ b) hFτ_meas
        (integrable_const b) (fun n ↦ ae_of_all P (hFτ_bd n)) (ae_of_all P hRτ_lim)
    have hFτ_nn (n : ℕ) : 0 ≤ ∫ ω, Fτ n ω ∂P := by
      have h0_le := (isTransformedFrechetMean_iff_zero_le hint_τ).1 hm_τ (γ (tseq n))
      have hcon : (∫ ω, Fτ n ω ∂P) = varFunctional τ P Y m (γ (tseq n)) / tseq n := by
        simp only [Fτ, varFunctional_def, div_eq_inv_mul, integral_const_mul]
      rw [hcon]
      exact div_nonneg h0_le (ht_pos n).le
    have hRτ_nn : 0 ≤ ∫ ω, Rτ ω ∂P :=
      ge_of_tendsto htend_τ (Eventually.of_forall hFτ_nn)
    have hae_chain : ∀ᵐ ω ∂P, Rτ ω = b * Rid ω := by
      filter_upwards [hm_ae] with ω hω
      have hdm_pos : 0 < dist (Y ω) m := lt_of_lt_of_le hx₀_pos hω
      have hd_τ : HasDerivAt τ b (dist (Y ω) m) := by
        have hd := hasDerivAt_of_isClassS hτ.toIsClassS hdm_pos
        rwa [hderiv_ge _ hω] at hd
      have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
      have hdr := hasRightDerivAt_of_isGConvexOn hconv_I hgc h0_rt
      have h0_val : dist (Y ω) (γ 0) = dist (Y ω) m := by simp [γ, catZeroUnitGeodesic_zero]
      have hdr' : HasDerivWithinAt (fun t ↦ dist (Y ω) (γ t)) (Rid ω) (Ioi 0) 0 :=
        hasRightDerivAt_iff.1 hdr.1
      have hd_τ' : HasDerivAt τ b (dist (Y ω) (γ 0)) := by rwa [h0_val]
      have hcomp := hd_τ'.comp_hasDerivWithinAt (0 : ℝ) hdr'
      exact (hasRightDerivAt_iff.2 hcomp).rightDeriv_eq
    have hRid_meas : AEStronglyMeasurable Rid P :=
      aestronglyMeasurable_of_tendsto_ae atTop hFid_meas (ae_of_all P hRid_lim)
    have hRid_int : Integrable Rid P :=
      Integrable.mono' (integrable_const 1) hRid_meas (ae_of_all P fun ω ↦
        le_of_tendsto (hRid_lim ω).norm (Eventually.of_forall fun n ↦ hFid_bd n ω))
    have hRid_nn : 0 ≤ ∫ ω, Rid ω ∂P := by
      have heq : ∫ ω, Rτ ω ∂P = b * ∫ ω, Rid ω ∂P := by
        rw [integral_congr_ae hae_chain, integral_const_mul]
      rw [heq] at hRτ_nn
      exact nonneg_of_mul_nonneg_right hRτ_nn hb_pos
    have hpt_conv : ∀ ω, L * Rid ω ≤ dist (Y ω) q - dist (Y ω) m := fun ω ↦ by
      have hgc := isGConvexOn_dist_geodesic hγ_geod (Y ω)
      have hconv := convexOn_of_isGConvexOn hconv_I hgc
      have hsec_mono : ∀ n : ℕ, Fid n ω ≤ (dist (Y ω) q - dist (Y ω) m) / L := fun n ↦ by
        rcases eq_or_lt_of_le (ht_le n) with heq | hlt
        · have hL_eq : γ L = q := by dsimp [γ, L]; exact catZeroUnitGeodesic_dist m q
          dsimp [Fid]
          rw [heq, hL_eq]
        · have hsec := hconv.secant_mono (left_mem_Icc.2 hL_pos.le)
            ⟨(ht_pos n).le, hlt.le⟩ (right_mem_Icc.2 hL_pos.le) (ht_pos n).ne'
            hL_pos.ne' hlt.le
          simpa [Fid, γ, catZeroUnitGeodesic_zero, catZeroUnitGeodesic_dist, L] using hsec
      have hle_div : Rid ω ≤ (dist (Y ω) q - dist (Y ω) m) / L :=
        le_of_tendsto (hRid_lim ω) (Eventually.of_forall hsec_mono)
      rw [mul_comm]
      exact (le_div_iff₀ hL_pos).1 hle_div
    have hint_m_id : Integrable (fun ω ↦ dist (Y ω) q - dist (Y ω) m) P :=
      integrable_dist_sub hY q m
    have hm_int := integral_mono (hRid_int.const_mul L) hint_m_id hpt_conv
    rw [integral_const_mul] at hm_int
    rw [varFunctional_def]
    exact (mul_nonneg hL_pos.le hRid_nn).trans hm_int

/-- Theorem `thm:affinereduction` in Hadamard spaces (`sec_varineq_hadamard_median.tex:12-32`):
without any auxiliary nonemptiness assumption on `B₀ ∩ frechetMedians`, if `m ∈ B₀` is a
$\tau$-Fréchet mean, then eq. (20) (`transformedFrechetMeans τ P Y o = B₀ ∩ frechetMedians P Y o`)
and eq. (29) hold unconditionally. -/
theorem affineReduction_hadamard {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) (hx₀_fin : tauFlatThreshold τ < ⊤) {o m : Q}
    (hm_τ : IsTransformedFrechetMean τ P Y o m)
    (hm_b0 : P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0) :
    transformedFrechetMeans τ P Y o =
      {q : Q | P.real {ω | ENNReal.ofReal (dist (Y ω) q) < tauFlatThreshold τ} = 0} ∩
        frechetMedians P Y o ∧
      ∀ p ∈ transformedFrechetMeans τ P Y o, ∀ q : Q,
        tauDeriv τ (tauFlatThreshold τ).toReal * varFunctional id P Y p q ≤
          varFunctional τ P Y p q := by
  have hm_med := mem_frechetMedians_of_mem_transformedFrechetMeans_hadamard hY hτ hx₀_fin hm_τ hm_b0
  exact affineReduction_of_nonempty hY hτ hx₀_fin o
    ⟨m, hm_b0, mem_frechetMedians_iff.2 hm_med⟩

/-- Remark (ii) after `thm:affinereduction` (`sec_varineq_hadamard_median.tex:37`): if the Fréchet
median is unique (`(frechetMedians P Y o).Subsingleton`) and satisfies a variance inequality
`f (dist q m) ≤ varFunctional id P Y m q` in a CAT(0) space, then `m` is the unique
$\tau$-Fréchet mean and satisfies the scaled variance inequality
`tauDeriv τ (tauFlatThreshold τ).toReal * f (dist q m) ≤ varFunctional τ P Y m q` with positive
factor `tauDeriv τ (tauFlatThreshold τ).toReal`. -/
theorem affineReduction_unique_and_varineq {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y) {τ : ℝ → ℝ}
    (hτ : IsClassS0Plus τ) (hx₀_fin : tauFlatThreshold τ < ⊤) {o m : Q}
    (hm_τ : IsTransformedFrechetMean τ P Y o m)
    (hm_b0 : P.real {ω | ENNReal.ofReal (dist (Y ω) m) < tauFlatThreshold τ} = 0)
    (huniq_med : (frechetMedians P Y o).Subsingleton) {f : ℝ → ℝ}
    (hvi_med : ∀ q : Q, f (dist q m) ≤ varFunctional id P Y m q) :
    (transformedFrechetMeans τ P Y o).Subsingleton ∧
      (∃! q : Q, IsTransformedFrechetMean τ P Y o q) ∧
      0 < tauDeriv τ (tauFlatThreshold τ).toReal ∧
      ∀ q : Q, tauDeriv τ (tauFlatThreshold τ).toReal * f (dist q m) ≤
        varFunctional τ P Y m q := by
  obtain ⟨hb_pos, -, -, -, -⟩ := tauFlatThreshold_lt_top_affine hτ hx₀_fin
  obtain ⟨heq_sets, hvi_τ⟩ := affineReduction_hadamard hY hτ hx₀_fin hm_τ hm_b0
  have hsub : (transformedFrechetMeans τ P Y o).Subsingleton := by
    rw [heq_sets]
    exact huniq_med.anti inter_subset_right
  have hm_mem : m ∈ transformedFrechetMeans τ P Y o := mem_transformedFrechetMeans_iff.2 hm_τ
  refine ⟨hsub, ⟨m, hm_τ, fun q hq ↦ hsub (mem_transformedFrechetMeans_iff.2 hq) hm_mem⟩,
    hb_pos, fun q ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (hvi_med q) hb_pos.le).trans (hvi_τ m hm_mem q)

end AffineReduction

end

end Papers.arxiv_2310_13668
