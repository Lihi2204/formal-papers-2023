module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_04023.MainResults

/-!
# Concrete Intended-Domain Witnesses

Constructs concrete weight-dependent random connection models on $\mathbb{R}^d \times (0, 1)$
and verifies the hypotheses and conclusions of Theorem 1 (`arXiv:2311.04023v2`) non-vacuously.

## Main declarations

- `Papers.arxiv_2311_04023.trivialZeroClassicalWDRCM`: empty connection graph model with
  $\widehat{\lambda}_c = \infty$.
- `Papers.arxiv_2311_04023.gilbertClassicalWDRCM`: finite-range Gilbert random connection
  model $\varphi(s, t, r) = \mathbf{1}_{r < R}$, satisfying $\neg H(\lambda)$ and
  $\widehat{\lambda}_c > 0$.
- `Papers.arxiv_2311_04023.markWeightedClassicalWDRCM`: finite-range mark-modulated random
  connection model $\varphi(s, t, r) = \max(0, \min(1, s t)) \mathbf{1}_{r < R}$, satisfying
  $\neg H(\lambda)$ and $\widehat{\lambda}_c > 0$.

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Sections 2–3, `arXiv:2311.04023v2`):
  - Non-vacuous classical WDRCM instances of Theorem 1: `trivialZeroClassicalWDRCM`,
    `gilbertClassicalWDRCM`, `markWeightedClassicalWDRCM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Helpers for bounded compactly-supported spatial kernels and null-uniform events -/

/-- Any bounded Borel function on `(0, 1)^2 × ℝ^d` supported on `(0, 1)^2 × B(0, R)` is
integrable against the product of uniform mark measures and spatial Lebesgue measure. -/
private lemma integrable_bounded_ball_support (d : ℕ) (R : ℝ)
    {g : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ q, ‖g q‖ ≤ 1)
    (hg_supp : ∀ q, ‖q.2‖ ≥ R → g q = 0) :
    Integrable g
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) |>.prod
        ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))).prod volume) := by
  let μ_mark : Measure (ℝ × ℝ) :=
    ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1))
  let μ : Measure ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) := μ_mark.prod volume
  let S : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin d)) := univ ×ˢ Metric.ball 0 R
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_ball
  have hS_lt_top : μ S < ∞ := by
    have hmark_univ : μ_mark univ = 1 := by
      rw [Measure.prod_apply MeasurableSet.univ]
      simp
    rw [Measure.prod_prod, hmark_univ, one_mul]
    exact measure_ball_lt_top
  have h_eq : g = S.indicator g := by
    ext q
    by_cases hq : ‖q.2‖ < R
    · have hmem : q ∈ S := ⟨mem_univ _, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩
      simp [hmem]
    · have hnot : q ∉ S := fun h ↦ hq (by simpa [S, Metric.mem_ball, dist_zero_right] using h.2)
      simp [hnot, hg_supp q (not_lt.mp hq)]
  change Integrable g μ
  rw [h_eq]
  have h_intOn : IntegrableOn g S μ :=
    (integrableOn_const (hs := hS_lt_top.ne)).mono'
      hg_meas.aestronglyMeasurable (ae_of_all _ hg_bound)
  exact h_intOn.integrable_indicator hS_meas

/-- The event that at least one edge-uniform coordinate `ω.2 e` is strictly negative has
$\mathbb{P}_\lambda$-measure zero. -/
private lemma wdrcmMeasure_exists_neg_uniform_eq_zero (d : ℕ) (lam : ℝ≥0) :
    wdrcmMeasure d lam {ω : WDRCMSample d | ∃ e : Sym2 (ℕ × ℕ), ω.2 e < 0} = 0 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have heq : {ω : WDRCMSample d | ∃ e : Sym2 (ℕ × ℕ), ω.2 e < 0} =
      ⋃ e : Sym2 (ℕ × ℕ), {ω : WDRCMSample d | ω.2 e < 0} := by
    ext ω; simp
  rw [heq]
  refine measure_iUnion_null fun e ↦ ?_
  have hprod : {ω : WDRCMSample d | ω.2 e < 0} =
      (univ : Set (MarkedConfig d)) ×ˢ {U : EdgeUniforms | U e < 0} := by
    ext ω; simp
  rw [wdrcmMeasure_def, hprod, Measure.prod_prod]
  have hzero : edgeUniformMeasure {U : EdgeUniforms | U e < 0} = 0 := by
    rw [edgeUniformMeasure_def]
    have hpre : {U : EdgeUniforms | U e < 0} = (fun U : EdgeUniforms ↦ U e) ⁻¹' Iio 0 := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio,
      (measurePreserving_eval_infinitePi (fun _ : Sym2 (ℕ × ℕ) ↦ μ₀) e).map_eq]
    dsimp only [μ₀]
    rw [Measure.restrict_apply measurableSet_Iio]
    have hdisj : Iio (0 : ℝ) ∩ Ioo 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      linarith
    rw [hdisj, measure_empty]
  rw [hzero, mul_zero]

/-! ### 2. Trivial zero-connection classical WDRCM ($\widehat{\lambda}_c = \infty$) -/

/-- Classical WDRCM with identically zero connection profile $\varphi(s, t, r) = 0$. -/
def trivialZeroClassicalWDRCM (d : ℕ) : ClassicalWDRCM d where
  phi _ _ _ := 0
  measurable_phi := measurable_const
  phi_nonneg _ _ _ := le_rfl
  phi_le_one _ _ _ := zero_le_one
  phi_symm _ _ _ := rfl
  phi_antitone _ _ _ _ _ _ _ _ _ := le_rfl
  integrable_phi := integrable_zero _ _ _

/-- In `trivialZeroClassicalWDRCM d`, the annulus-crossing event $C(r)$ has zero probability for
all $\lambda > 0$ and $r > 0$, so $\widehat{\lambda}_c = \infty$. -/
theorem trivialZeroClassicalWDRCM_criticalAnnulusIntensity_eq_top (d : ℕ) :
    criticalAnnulusIntensity (trivialZeroClassicalWDRCM d).toGeneralizedWDRCM = ⊤ := by
  let M := (trivialZeroClassicalWDRCM d).toGeneralizedWDRCM
  rw [criticalAnnulusIntensity_def, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨lam, hlam_lt, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  let lam' : ℝ≥0 := lam + 1
  have hlam'_pos : 0 < lam' := by positivity
  have hc_lt : c < (lam' : ℝ≥0∞) := by
    refine lt_of_lt_of_le hlam_lt ?_
    exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)
  have hten : Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam' r) atTop (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩)
    have hsub : annulusCrossingEvent M r ⊆
        {ω : WDRCMSample d | ∃ e : Sym2 (ℕ × ℕ), ω.2 e < 0} := by
      intro ω hω
      rw [annulusCrossingEvent_def, pathEvent_def] at hω
      rcases hω with ⟨x, y, hxB, hyB, ⟨w⟩⟩
      rw [Metric.mem_ball, dist_zero_right] at hxB
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hyB
      have hxy : x ≠ y := fun h ↦ by subst h; linarith
      cases w with
      | nil => exact absurd rfl hxy
      | @cons _ v _ hadj _ =>
        rw [connectionGraph_adj_iff] at hadj
        have hp0 : M.p x.1 v.1 (ω.1.eraseSet {x.1, v.1}) = 0 := by
          dsimp only [M]
          rw [ClassicalWDRCM.toGeneralizedWDRCM_p]
          rfl
        rw [hp0] at hadj
        exact ⟨s(indexOfPt ω.1 x.1, indexOfPt ω.1 v.1), hadj.2⟩
    have hzero : wdrcmMeasure d lam' (annulusCrossingEvent M r) = 0 :=
      measure_mono_null hsub (wdrcmMeasure_exists_neg_uniform_eq_zero d lam')
    rw [annulusCrossingProbReal_def, Measure.real, hzero, ENNReal.toReal_zero]
  exact lt_of_lt_of_le hc_lt (le_sSup ⟨lam', hlam'_pos, rfl, hten⟩)

/-! ### 3. Finite-range Gilbert classical WDRCM ($\neg H(\lambda)$ and $\widehat{\lambda}_c > 0$) -/

/-- Finite-range Gilbert random connection model on $\mathbb{R}^d$ with range $R > 0$:
$\varphi(s, t, r) = \mathbf{1}_{r < R}$. -/
def gilbertClassicalWDRCM (d : ℕ) (R : ℝ) (_hR : 0 < R) : ClassicalWDRCM d where
  phi _ _ r := Set.indicator (Iio R) (fun _ ↦ (1 : ℝ)) r
  measurable_phi :=
    measurable_const.indicator (measurableSet_Iio.preimage (measurable_snd.comp measurable_snd))
  phi_nonneg _ _ _ := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  phi_le_one _ _ r := by
    by_cases hr : r < R <;> simp [hr]
  phi_symm _ _ _ := rfl
  phi_antitone _ _ _ _ r₁ _ r₂ _ h12 := by
    by_cases h2 : r₂ < R
    · have h1 : r₁ < R := lt_of_le_of_lt h12 h2
      simp [h1, h2]
    · by_cases h1 : r₁ < R <;> simp [h1, h2]
  integrable_phi := by
    have heq : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        Set.indicator (Iio R) (fun _ ↦ (1 : ℝ)) ‖q.2‖) =
        ((fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖) ⁻¹' Iio R).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext q; simp [Set.indicator]
    rw [heq]
    refine integrable_bounded_ball_support d R
      (measurable_const.indicator
        (measurableSet_Iio.preimage (measurable_norm.comp measurable_snd)))
      (fun q ↦ ?_) (fun q hq ↦ ?_)
    · by_cases h : ‖q.2‖ < R <;> simp [h]
    · simp [not_lt.mpr hq]

/-- In `gilbertClassicalWDRCM d R hR`, edges of length $\ge R$ occur with probability zero, so
$H(\lambda)$ fails for every $\lambda > 0$. -/
theorem gilbertClassicalWDRCM_not_hasLongEdges (d : ℕ) {R : ℝ} (hR : 0 < R)
    {lam : ℝ≥0} (_hlam : 0 < lam) :
    ¬ HasLongEdges (gilbertClassicalWDRCM d R hR).toGeneralizedWDRCM lam := by
  let M := (gilbertClassicalWDRCM d R hR).toGeneralizedWDRCM
  rw [hasLongEdges_iff, hasLongEdgesAt_iff]
  have hten : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam r 1) atTop (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩)
    have hsub : longEdgeEvent M r 1 ⊆
        {ω : WDRCMSample d | ∃ e : Sym2 (ℕ × ℕ), ω.2 e < 0} := by
      intro ω hω
      rw [longEdgeEvent_def] at hω
      rcases hω with ⟨x, y, hadj, _, hdist⟩
      rw [connectionGraph_adj_iff] at hadj
      have hp : M.p x.1 y.1 (ω.1.eraseSet {x.1, y.1}) =
          Set.indicator (Iio R) (fun _ ↦ (1 : ℝ)) (dist x.1.1 y.1.1) := by
        dsimp only [M]
        rw [ClassicalWDRCM.toGeneralizedWDRCM_p]
        rfl
      rw [hp] at hadj
      have hnotR : ¬ dist x.1.1 y.1.1 < R := by
        rw [dist_comm]
        linarith
      rw [indicator_of_notMem hnotR] at hadj
      exact ⟨s(indexOfPt ω.1 x.1, indexOfPt ω.1 y.1), hadj.2⟩
    have hzero : wdrcmMeasure d lam (longEdgeEvent M r 1) = 0 :=
      measure_mono_null hsub (wdrcmMeasure_exists_neg_uniform_eq_zero d lam)
    rw [longEdgeProbReal_def, Measure.real, hzero, ENNReal.toReal_zero]
  rw [hten.limsup_eq]
  exact lt_irrefl 0

/-- Application of Theorem 1(1) / Theorem 1(2)(b) to `gilbertClassicalWDRCM`: the critical
annulus-crossing intensity is strictly positive ($\widehat{\lambda}_c > 0$). -/
theorem gilbertClassicalWDRCM_criticalAnnulusIntensity_pos (d : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < criticalAnnulusIntensity (gilbertClassicalWDRCM d R hR).toGeneralizedWDRCM :=
  ((gilbertClassicalWDRCM d R hR).criticalAnnulusIntensity_pos_iff zero_lt_one).mpr
    (gilbertClassicalWDRCM_not_hasLongEdges d hR zero_lt_one)

/-! ### 4. Mark-dependent finite-range classical WDRCM ($\widehat{\lambda}_c > 0$) -/

/-- Weight-dependent finite-range random connection model on $\mathbb{R}^d$ with profile
$\varphi(s, t, r) = \max(0, \min(1, s t)) \mathbf{1}_{r < R}$. -/
def markWeightedClassicalWDRCM (d : ℕ) (R : ℝ) (_hR : 0 < R) : ClassicalWDRCM d where
  phi s t r := Set.indicator (Iio R) (fun _ ↦ max 0 (min 1 (s * t))) r
  measurable_phi := by
    have hm_w : Measurable fun q : ℝ × ℝ × ℝ ↦ max (0 : ℝ) (min 1 (q.1 * q.2.1)) :=
      measurable_const.max (measurable_const.min
        (measurable_fst.mul (measurable_fst.comp measurable_snd)))
    exact hm_w.indicator (measurableSet_Iio.preimage (measurable_snd.comp measurable_snd))
  phi_nonneg _ _ _ := indicator_nonneg (fun _ _ ↦ le_max_left 0 _) _
  phi_le_one s t r := by
    by_cases hr : r < R
    · rw [indicator_of_mem hr, max_le_iff]
      exact ⟨zero_le_one, min_le_left 1 (s * t)⟩
    · rw [indicator_of_notMem hr]
      exact zero_le_one
  phi_symm s t r := by
    show Set.indicator (Iio R) (fun _ ↦ max 0 (min 1 (s * t))) r =
      Set.indicator (Iio R) (fun _ ↦ max 0 (min 1 (t * s))) r
    rw [mul_comm s t]
  phi_antitone _ _ _ _ r₁ _ r₂ _ h12 := by
    by_cases h2 : r₂ < R
    · have h1 : r₁ < R := lt_of_le_of_lt h12 h2
      simp [h1, h2]
    · by_cases h1 : r₁ < R <;> simp [h1, h2]
  integrable_phi := by
    let w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      max (0 : ℝ) (min 1 (q.1.1 * q.1.2))
    have hm_w : Measurable w :=
      measurable_const.max (measurable_const.min
        ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)))
    have heq : (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        Set.indicator (Iio R) (fun _ ↦ max 0 (min 1 (q.1.1 * q.1.2))) ‖q.2‖) =
        ((fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖) ⁻¹' Iio R).indicator w := by
      ext q; simp [Set.indicator, w]
    rw [heq]
    refine integrable_bounded_ball_support d R
      (hm_w.indicator (measurableSet_Iio.preimage (measurable_norm.comp measurable_snd)))
      (fun q ↦ ?_) (fun q hq ↦ ?_)
    · by_cases h : ‖q.2‖ < R
      · have hmem : q ∈ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖) ⁻¹' Iio R := h
        rw [indicator_of_mem hmem, Real.norm_eq_abs,
          abs_of_nonneg (le_max_left (0 : ℝ) _), max_le_iff]
        exact ⟨zero_le_one, min_le_left 1 _⟩
      · have hnot : q ∉ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖) ⁻¹' Iio R := h
        rw [indicator_of_notMem hnot, norm_zero]
        exact zero_le_one
    · have hnot : q ∉ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖) ⁻¹' Iio R :=
        not_lt.mpr hq
      rw [indicator_of_notMem hnot]

/-- In `markWeightedClassicalWDRCM d R hR`, $H(\lambda)$ fails for every $\lambda > 0$. -/
theorem markWeightedClassicalWDRCM_not_hasLongEdges (d : ℕ) {R : ℝ} (hR : 0 < R)
    {lam : ℝ≥0} (_hlam : 0 < lam) :
    ¬ HasLongEdges (markWeightedClassicalWDRCM d R hR).toGeneralizedWDRCM lam := by
  let M := (markWeightedClassicalWDRCM d R hR).toGeneralizedWDRCM
  rw [hasLongEdges_iff, hasLongEdgesAt_iff]
  have hten : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam r 1) atTop (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩)
    have hsub : longEdgeEvent M r 1 ⊆
        {ω : WDRCMSample d | ∃ e : Sym2 (ℕ × ℕ), ω.2 e < 0} := by
      intro ω hω
      rw [longEdgeEvent_def] at hω
      rcases hω with ⟨x, y, hadj, _, hdist⟩
      rw [connectionGraph_adj_iff] at hadj
      have hp : M.p x.1 y.1 (ω.1.eraseSet {x.1, y.1}) =
          Set.indicator (Iio R) (fun _ ↦ max 0 (min 1 (x.1.2 * y.1.2))) (dist x.1.1 y.1.1) := by
        dsimp only [M]
        rw [ClassicalWDRCM.toGeneralizedWDRCM_p]
        rfl
      rw [hp] at hadj
      have hnotR : ¬ dist x.1.1 y.1.1 < R := by
        rw [dist_comm]
        linarith
      rw [indicator_of_notMem hnotR] at hadj
      exact ⟨s(indexOfPt ω.1 x.1, indexOfPt ω.1 y.1), hadj.2⟩
    have hzero : wdrcmMeasure d lam (longEdgeEvent M r 1) = 0 :=
      measure_mono_null hsub (wdrcmMeasure_exists_neg_uniform_eq_zero d lam)
    rw [longEdgeProbReal_def, Measure.real, hzero, ENNReal.toReal_zero]
  rw [hten.limsup_eq]
  exact lt_irrefl 0

/-- Application of Theorem 1(2)(b) (`theorem_1_part2b`) to `markWeightedClassicalWDRCM`:
$\widehat{\lambda}_c > 0$. -/
theorem markWeightedClassicalWDRCM_criticalAnnulusIntensity_pos (d : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < criticalAnnulusIntensity (markWeightedClassicalWDRCM d R hR).toGeneralizedWDRCM :=
  theorem_1_part2b (markWeightedClassicalWDRCM d R hR).toGeneralizedWDRCM
    (markWeightedClassicalWDRCM d R hR).isMonotone
    ((markWeightedClassicalWDRCM d R hR).isMixing zero_lt_one)
    zero_lt_one (markWeightedClassicalWDRCM_not_hasLongEdges d hR zero_lt_one)

end Papers.arxiv_2311_04023
