module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.LargeDeviations

/-!
# Sublevel Compactness & Closed-Set Large Deviations (`Section 5`, Part II)

Formalization of the Appendix sublevel compactness (`\label{alem1}`) and closed-set large
deviation upper bound (`\label{athm1}` under `\eqref{D.1}`) of Łukasz Stettner, *Long run
stochastic control problems with general discounting* (`arXiv:2306.14224`, Section 5 lines
811–883).

## Main declarations

- `Papers.«arxiv-2306.14224».dvSublevel`: the un-totalized Donsker–Varadhan rate sublevel set
  $\{\zeta \in \mathcal{P}(E) : \forall f \in F,\, \int_E \ln\frac{f}{Kf}\,d\zeta \le q\}$.
- `Papers.«arxiv-2306.14224».alem1_compact` & `alem1_of_satisfiesD1`: compactness of rate
  sublevel sets when $E$ is compact or complete separable metric (`\label{alem1}`).
- `Papers.«arxiv-2306.14224».athm1_closed`: Donsker–Varadhan large deviation upper bound
  (`\label{athm1}`) for closed sets $C \subset \mathcal{P}(E)$ under `\eqref{D.1}`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 0. Density Calculus under `(D.1)` -/

section DensityHelpers

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [OpensMeasurableSpace E] in
private lemma SatisfiesD1.measurable_p_right {K : Kernel E E} {η : ProbabilityMeasure E}
    {p : E → E → ℝ} {M : ℝ} (hD1 : SatisfiesD1 K η p M) (x : E) :
    Measurable (p x) :=
  hD1.measurable_p.comp (measurable_const.prodMk measurable_id)

omit [OpensMeasurableSpace E] in
private lemma SatisfiesD1.integrable_p_right {K : Kernel E E} {η : ProbabilityMeasure E}
    {p : E → E → ℝ} {M : ℝ} (hD1 : SatisfiesD1 K η p M) (x : E) :
    Integrable (p x) (η : Measure E) :=
  Integrable.of_bound (hD1.measurable_p_right x).aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg ((inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound x y))]
      exact hD1.upper_bound x y)

omit [OpensMeasurableSpace E] in
private lemma SatisfiesD1.M_ge_one [Nonempty E] {K : Kernel E E} [IsMarkovKernel K]
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ} (hD1 : SatisfiesD1 K η p M) :
    1 ≤ M := by
  let x₀ : E := Classical.arbitrary E
  have h2 : (K x₀ Set.univ).toReal = 1 := by simp
  rw [hD1.kernel_eq x₀ MeasurableSet.univ] at h2
  have h3 : ∫ y in Set.univ, p x₀ y ∂(η : Measure E) ≤
      ∫ _y in Set.univ, M ∂(η : Measure E) :=
    setIntegral_mono_on (hD1.integrable_p_right x₀).integrableOn
      (integrableOn_const (hs := measure_ne_top _ _))
      MeasurableSet.univ fun y _ ↦ hD1.upper_bound x₀ y
  rw [setIntegral_const, smul_eq_mul, probReal_univ, one_mul] at h3
  linarith

omit [OpensMeasurableSpace E] in
private lemma SatisfiesD1.kernel_eq_withDensity {K : Kernel E E} [IsMarkovKernel K]
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ} (hD1 : SatisfiesD1 K η p M) (x : E) :
    K x = (η : Measure E).withDensity (fun y ↦ ENNReal.ofReal (p x y)) := by
  refine Measure.ext fun B hB ↦ ?_
  rw [withDensity_apply _ hB]
  have hnonneg : 0 ≤ᵐ[(η : Measure E).restrict B] p x :=
    ae_of_all _ fun y ↦ (inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound x y)
  rw [← ofReal_integral_eq_lintegral_ofReal (hD1.integrable_p_right x).integrableOn hnonneg,
    ← hD1.kernel_eq x hB, ENNReal.ofReal_toReal (measure_ne_top (K x) B)]

omit [OpensMeasurableSpace E] in
private lemma SatisfiesD1.integral_eq {K : Kernel E E} [IsMarkovKernel K]
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ} (hD1 : SatisfiesD1 K η p M)
    (x : E) (g : E →ᵇ ℝ) :
    ∫ y, g y ∂K x = ∫ y, p x y * g y ∂(η : Measure E) := by
  have hnn : (fun y ↦ ENNReal.ofReal (p x y)) = fun y ↦ (Real.toNNReal (p x y) : ℝ≥0∞) := by
    ext y
    have hp_nn : 0 ≤ p x y := (inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound x y)
    rw [ENNReal.ofReal_eq_coe_nnreal hp_nn]
    congr 1
    exact (Real.toNNReal_of_nonneg hp_nn).symm
  rw [hD1.kernel_eq_withDensity x, hnn,
    integral_withDensity_eq_integral_smul ((hD1.measurable_p_right x).real_toNNReal)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change (p x y).toNNReal • g y = p x y * g y
  rw [NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ ((inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound x y))]

end DensityHelpers

/-! ### 1. Rate Sublevel Compactness (`Lemma A.1`) -/

section SublevelCompactness

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Un-totalized sublevel set $\{\zeta \in \mathcal{P}(E) : \forall f \in F,\,
\int_E \ln\frac{f(x)}{Kf(x)}\,\zeta(dx) \le q\}$, avoiding `ciSup` default values when
$I(\zeta) = +\infty$. -/
def dvSublevel (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x)) (q : ℝ) :
    Set (ProbabilityMeasure E) :=
  {ζ : ProbabilityMeasure E | ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f},
    ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ζ : Measure E) ≤ q}

lemma isClosed_dvSublevel (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x)) (q : ℝ) :
    IsClosed (dvSublevel K hFeller q) := by
  have heq : dvSublevel K hFeller q =
      ⋂ f : {f : E →ᵇ ℝ // IsDVTestFun f},
        {ζ : ProbabilityMeasure E |
          ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ζ : Measure E) ≤ q} := by
    ext ζ; simp [dvSublevel]
  rw [heq]
  exact isClosed_iInter fun f ↦
    isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (dvLogRatio K hFeller f.1 f.2)) continuous_const

lemma mem_dvSublevel_iff_dvRateFunctional_le (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {ν : ProbabilityMeasure E}
    (hBdd : BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
      ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E))) (q : ℝ) :
    ν ∈ dvSublevel K hFeller q ↔ dvRateFunctional K hFeller ν ≤ q := by
  have : Nonempty {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨⟨1, isDVTestFun_const_one⟩⟩
  exact (ciSup_le_iff hBdd).symm

/-- **Lemma A.1 (Compact state space)** (`Ge.tex`, `\label{alem1}`, line 812): When $E$ is
compact, every sublevel set $C_q$ of $I$ is compact in $\mathcal{P}(E)$. -/
theorem alem1_compact [CompactSpace E] [T2Space E] [BorelSpace E]
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x)) (q : ℝ) :
    IsCompact (dvSublevel K hFeller q) := by
  rw [← (isClosed_dvSublevel K hFeller q).closure_eq]
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  exact ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩

private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a s).sup' hs fun i ↦ f i x) =
          fun x ↦ max (f a x) (s.sup' hne fun i ↦ f i x) := by
        ext x; exact Finset.sup'_insert hne _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end SublevelCompactness

section TightnessAndCompactness

private noncomputable def bumpCutoff {E : Type*} [MetricSpace E]
    (s : Finset E) (hs : s.Nonempty) (r R : ℝ) : E →ᵇ ℝ where
  toFun x := 1 + R * (1 - 2 * min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)))
  continuous_toFun := by
    refine continuous_const.add (continuous_const.mul (continuous_const.sub
      (continuous_const.mul (continuous_const.min ?_))))
    exact continuous_finset_sup'_real s hs _ fun y _ ↦ continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))
  map_bounded' := by
    refine ⟨2 * (1 + |R| * 2), fun x₁ x₂ ↦ ?_⟩
    have hb : ∀ x : E,
        |1 + R * (1 - 2 * min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)))| ≤
          1 + |R| * 2 := by
      intro x
      have hsup_nonneg : 0 ≤ s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y) := by
        obtain ⟨y₀, hy₀⟩ := hs
        exact (le_max_left _ _).trans
          (Finset.le_sup' (fun y ↦ max 0 (1 - r⁻¹ * dist x y)) hy₀)
      have hmin_ge : 0 ≤ min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)) :=
        le_min (by norm_num) hsup_nonneg
      have hmin_le : min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)) ≤ 1 / 2 :=
        min_le_left _ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos zero_lt_one, abs_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg R))
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [Real.dist_eq]
    linarith [abs_sub
      (1 + R * (1 - 2 * min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x₁ y))))
      (1 + R * (1 - 2 * min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x₂ y)))),
      hb x₁, hb x₂]

private lemma bumpCutoff_ge_one {E : Type*} [MetricSpace E]
    (s : Finset E) (hs : s.Nonempty) (r : ℝ) {R : ℝ} (hR : 0 ≤ R) (x : E) :
    1 ≤ bumpCutoff s hs r R x := by
  dsimp only [bumpCutoff, BoundedContinuousFunction.coe_mk]
  have hmin_le : min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)) ≤ 1 / 2 :=
    min_le_left _ _
  nlinarith

private lemma bumpCutoff_le {E : Type*} [MetricSpace E]
    (s : Finset E) (hs : s.Nonempty) (r : ℝ) {R : ℝ} (hR : 0 ≤ R) (x : E) :
    bumpCutoff s hs r R x ≤ 1 + R := by
  dsimp only [bumpCutoff, BoundedContinuousFunction.coe_mk]
  have hsup_nonneg : 0 ≤ s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y) := by
    obtain ⟨y₀, hy₀⟩ := hs
    exact (le_max_left _ _).trans
      (Finset.le_sup' (fun y ↦ max 0 (1 - r⁻¹ * dist x y)) hy₀)
  have hmin_ge : 0 ≤ min (1 / 2) (s.sup' hs fun y ↦ max 0 (1 - r⁻¹ * dist x y)) :=
    le_min (by norm_num) hsup_nonneg
  nlinarith

private lemma bumpCutoff_eq_one_of_mem_ball {E : Type*} [MetricSpace E]
    (s : Finset E) (hs : s.Nonempty) {r : ℝ} (hr : 0 < r) (R : ℝ)
    {x : E} (hx : ∃ y ∈ s, dist x y < r / 2) :
    bumpCutoff s hs r R x = 1 := by
  dsimp only [bumpCutoff, BoundedContinuousFunction.coe_mk]
  obtain ⟨y, hys, hdist⟩ := hx
  have hge_half : 1 / 2 ≤ s.sup' hs fun z ↦ max 0 (1 - r⁻¹ * dist x z) := by
    refine le_trans ?_ (Finset.le_sup' (fun z ↦ max 0 (1 - r⁻¹ * dist x z)) hys)
    refine le_max_of_le_right ?_
    have hmul : r⁻¹ * dist x y ≤ 1 / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hr]
      linarith
    linarith
  rw [min_eq_left hge_half]
  ring

private lemma bumpCutoff_eq_one_add_of_not_mem_closedBall {E : Type*} [MetricSpace E]
    (s : Finset E) (hs : s.Nonempty) {r : ℝ} (hr : 0 < r) (R : ℝ)
    {x : E} (hx : x ∉ ⋃ y ∈ s, Metric.closedBall y r) :
    bumpCutoff s hs r R x = 1 + R := by
  dsimp only [bumpCutoff, BoundedContinuousFunction.coe_mk]
  have hsup_le : (s.sup' hs fun z ↦ max 0 (1 - r⁻¹ * dist x z)) ≤ 0 := by
    refine Finset.sup'_le hs _ fun y hys ↦ ?_
    refine max_le le_rfl ?_
    have hnot : ¬ dist x y ≤ r := by
      intro hle
      exact hx (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hys, hle⟩⟩)
    push Not at hnot
    have hgt : 1 < r⁻¹ * dist x y := by
      rw [inv_mul_eq_div, one_lt_div hr]
      exact hnot
    linarith
  rw [min_eq_right (hsup_le.trans (by norm_num))]
  have hsup_ge : 0 ≤ s.sup' hs fun z ↦ max 0 (1 - r⁻¹ * dist x z) := by
    obtain ⟨y₀, hy₀⟩ := hs
    exact (le_max_left _ _).trans
      (Finset.le_sup' (fun z ↦ max 0 (1 - r⁻¹ * dist x z)) hy₀)
  have hsup_eq : (s.sup' hs fun z ↦ max 0 (1 - r⁻¹ * dist x z)) = 0 :=
    le_antisymm hsup_le hsup_ge
  rw [hsup_eq]
  ring

/-- Quantitative tightness bound for a single radius `r` and threshold `R`: given a compact set
`Km` with `η(Kmᶜ) ≤ R⁻¹` covered by `(r/2)`-balls centered at `s`, every `ζ ∈ dvSublevel K q`
assigns mass at most `(max 0 q + log(2M)) / log R` outside `⋃ y ∈ s, closedBall y r`. -/
private lemma dvSublevel_measure_compl_closedBall_le {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ}
    (hD1 : SatisfiesD1 K η p M) (q : ℝ)
    {Km : Set E} (hKm_comp : IsCompact Km) {r R : ℝ} (hr : 0 < r) (hR : 1 < R)
    (hKm_mass : (η : Measure E) Kmᶜ ≤ ENNReal.ofReal R⁻¹)
    {s : Finset E} (hs : s.Nonempty)
    (hs_cov : Km ⊆ ⋃ y ∈ s, Metric.ball y (r / 2))
    {ζ : ProbabilityMeasure E} (hζ : ζ ∈ dvSublevel K hFeller q) :
    (ζ : Measure E).real (⋃ y ∈ s, Metric.closedBall y r)ᶜ ≤
      (max 0 q + Real.log (2 * M)) / Real.log R := by
  have h2M_pos : 0 < 2 * M := by linarith [hD1.M_pos]
  let B : Set E := ⋃ y ∈ s, Metric.closedBall y r
  let f : E →ᵇ ℝ := bumpCutoff s hs r (R - 1)
  have hf_ge_one : ∀ x : E, 1 ≤ f x := bumpCutoff_ge_one s hs r (by linarith)
  have hf_le_R : ∀ x : E, f x ≤ R := fun x ↦
    (bumpCutoff_le s hs r (by linarith) x).trans_eq (add_sub_cancel 1 R)
  have hf_div : IsDVTestFun f := ⟨1, zero_lt_one, hf_ge_one⟩
  have hint_f_η : ∫ y, f y ∂(η : Measure E) ≤ 2 := by
    have hsplit := integral_add_compl (μ := (η : Measure E)) hKm_comp.measurableSet (f.integrable _)
    have hon_Km : ∫ y in Km, f y ∂(η : Measure E) ≤ 1 := by
      calc
        ∫ y in Km, f y ∂(η : Measure E) ≤ ∫ _y in Km, (1 : ℝ) ∂(η : Measure E) :=
          setIntegral_mono_on (f.integrable _).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _)) hKm_comp.measurableSet fun y hy ↦ by
              have hm := hs_cov hy
              simp only [Set.mem_iUnion, Metric.mem_ball] at hm
              obtain ⟨z, hzs, hdist⟩ := hm
              exact (@bumpCutoff_eq_one_of_mem_ball E _ s hs r hr (R - 1) y ⟨z, hzs, hdist⟩).le
        _ = (η : Measure E).real Km := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ 1 := (measureReal_mono (Set.subset_univ Km)).trans_eq (by simp)
    have hon_Kmc : ∫ y in Kmᶜ, f y ∂(η : Measure E) ≤ 1 := by
      have hη_Kmc : (η : Measure E).real Kmᶜ ≤ R⁻¹ := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKm_mass
        rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))] at h1
      calc
        ∫ y in Kmᶜ, f y ∂(η : Measure E) ≤ ∫ _y in Kmᶜ, R ∂(η : Measure E) :=
          setIntegral_mono_on (f.integrable _).integrableOn
            (integrableOn_const (hs := measure_ne_top _ _))
            hKm_comp.measurableSet.compl fun y _ ↦ hf_le_R y
        _ = (η : Measure E).real Kmᶜ * R := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right hη_Kmc (by linarith)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have hKf_le : ∀ x : E, ∫ y, f y ∂K x ≤ 2 * M := by
    intro x
    rw [SatisfiesD1.integral_eq hD1 x f]
    calc
      ∫ y, p x y * f y ∂(η : Measure E) ≤ ∫ y, M * f y ∂(η : Measure E) := by
        refine integral_mono
          ((f.integrable _).bdd_mul (hD1.measurable_p_right x).aestronglyMeasurable
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg ((inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound x y))]
              exact hD1.upper_bound x y))
          ((f.integrable _).const_mul M) fun y ↦ ?_
        exact mul_le_mul_of_nonneg_right (hD1.upper_bound x y) (zero_le_one.trans (hf_ge_one y))
      _ = M * ∫ y, f y ∂(η : Measure E) := integral_const_mul M _
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left hint_f_η hD1.M_pos.le
      _ = 2 * M := mul_comm M 2
  have hlog_ge_all : ∀ y : E, -Real.log (2 * M) ≤ dvLogRatio K hFeller f hf_div y := by
    intro y
    have hKf_pos : 0 < ∫ z, f z ∂K y := hf_div.integral_pos K y
    have hdiv_ge : (2 * M)⁻¹ ≤ f y / ∫ z, f z ∂K y := by
      rw [inv_eq_one_div, div_le_div_iff₀ h2M_pos hKf_pos]
      nlinarith [hf_ge_one y, hKf_le y]
    calc
      -Real.log (2 * M) = Real.log (2 * M)⁻¹ := (Real.log_inv (2 * M)).symm
      _ ≤ Real.log (f y / ∫ z, f z ∂K y) := Real.log_le_log (inv_pos.mpr h2M_pos) hdiv_ge
  have hlog_ge_Bc : ∀ y ∈ Bᶜ, Real.log R - Real.log (2 * M) ≤ dvLogRatio K hFeller f hf_div y := by
    intro y hy
    have hfy : f y = R := by
      have h1 := bumpCutoff_eq_one_add_of_not_mem_closedBall s hs hr (R - 1) hy
      dsimp only [f]
      linarith
    have hKf_pos : 0 < ∫ z, f z ∂K y := hf_div.integral_pos K y
    have hdiv_ge : R / (2 * M) ≤ f y / ∫ z, f z ∂K y := by
      rw [hfy]
      exact div_le_div_of_nonneg_left (by positivity) hKf_pos (hKf_le y)
    calc
      Real.log R - Real.log (2 * M) = Real.log (R / (2 * M)) :=
        (Real.log_div (by positivity) h2M_pos.ne').symm
      _ ≤ Real.log (f y / ∫ z, f z ∂K y) := Real.log_le_log (by positivity) hdiv_ge
  have hB_meas : MeasurableSet B :=
    MeasurableSet.biUnion s.countable_toSet fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
  have hsplit := integral_add_compl (μ := (ζ : Measure E)) hB_meas
    ((dvLogRatio K hFeller f hf_div).integrable _)
  have hint_B : (ζ : Measure E).real B * (-Real.log (2 * M)) ≤
      ∫ y in B, dvLogRatio K hFeller f hf_div y ∂(ζ : Measure E) := by
    calc
      (ζ : Measure E).real B * (-Real.log (2 * M))
        = ∫ _y in B, (-Real.log (2 * M)) ∂(ζ : Measure E) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in B, dvLogRatio K hFeller f hf_div y ∂(ζ : Measure E) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            ((dvLogRatio K hFeller f hf_div).integrable _).integrableOn hB_meas
            fun y _ ↦ hlog_ge_all y
  have hint_Bc : (ζ : Measure E).real Bᶜ * (Real.log R - Real.log (2 * M)) ≤
      ∫ y in Bᶜ, dvLogRatio K hFeller f hf_div y ∂(ζ : Measure E) := by
    calc
      (ζ : Measure E).real Bᶜ * (Real.log R - Real.log (2 * M))
        = ∫ _y in Bᶜ, (Real.log R - Real.log (2 * M)) ∂(ζ : Measure E) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Bᶜ, dvLogRatio K hFeller f hf_div y ∂(ζ : Measure E) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            ((dvLogRatio K hFeller f hf_div).integrable _).integrableOn hB_meas.compl
            hlog_ge_Bc
  have hprob_sum : (ζ : Measure E).real B + (ζ : Measure E).real Bᶜ = 1 := by
    have h1 := (measureReal_union (μ := (ζ : Measure E)) disjoint_compl_right
      hB_meas.compl (measure_ne_top _ _)).symm
    rwa [Set.union_compl_self, probReal_univ] at h1
  have hζ_le : ∫ y, dvLogRatio K hFeller f hf_div y ∂(ζ : Measure E) ≤ q := hζ ⟨f, hf_div⟩
  have hprod_le : (ζ : Measure E).real Bᶜ * Real.log R ≤ max 0 q + Real.log (2 * M) := by
    have hq_le : q ≤ max 0 q := le_max_right 0 q
    have hexp : (ζ : Measure E).real Bᶜ * (Real.log R - Real.log (2 * M)) =
        (ζ : Measure E).real Bᶜ * Real.log R - (ζ : Measure E).real Bᶜ * Real.log (2 * M) := by
      ring
    have hsum_log : (ζ : Measure E).real B * (-Real.log (2 * M)) -
        (ζ : Measure E).real Bᶜ * Real.log (2 * M) = -Real.log (2 * M) := by
      calc
        (ζ : Measure E).real B * (-Real.log (2 * M)) -
            (ζ : Measure E).real Bᶜ * Real.log (2 * M)
          = -((ζ : Measure E).real B + (ζ : Measure E).real Bᶜ) * Real.log (2 * M) := by ring
        _ = -1 * Real.log (2 * M) := by rw [hprob_sum]
        _ = -Real.log (2 * M) := by ring
    linarith
  exact (le_div_iff₀ (Real.log_pos hR)).mpr hprod_le

/-- **Lemma A.1 (Complete separable space under `(D.1)`)** (`Ge.tex`, `\label{alem1}`, lines
811–816): When $E$ is complete separable metric and `(D.1)` holds, every sublevel set
$\{\zeta \in \mathcal{P}(E) : \forall f \in F, \int \ln(f / Kf)\,d\zeta \le q\}$ is compact in
$\mathcal{P}(E)$. -/
theorem alem1_of_satisfiesD1 {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ}
    (hD1 : SatisfiesD1 K η p M) (q : ℝ) :
    IsCompact (dvSublevel K hFeller q) := by
  have : Nonempty E := η.nonempty
  rw [← (isClosed_dvSublevel K hFeller q).closure_eq]
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
    have hη_tight : IsTightMeasureSet {(η : Measure E)} := isTightMeasureSet_singleton
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hη_tight
    let C₀ : ℝ := max 0 q + Real.log (2 * M)
    have h2M_pos : 0 < 2 * M := by linarith [hD1.M_pos]
    have hM_ge_one : 1 ≤ M := SatisfiesD1.M_ge_one hD1
    have hC₀_nonneg : 0 ≤ C₀ :=
      add_nonneg (le_max_left 0 q) (Real.log_nonneg (by linarith))
    have hcover_seq : ∀ m : ℕ,
        ∃ (s : Finset E) (hs : s.Nonempty),
          ∀ ζ ∈ dvSublevel K hFeller q,
            (ζ : Measure E).real (⋃ y ∈ s, Metric.closedBall y (1 / ((m : ℝ) + 1)))ᶜ ≤
              ε.toReal / 2 ^ (m + 1) := by
      intro m
      let R : ℝ := Real.exp (2 ^ (m + 1) * (C₀ + 1) / ε.toReal)
      have hR_gt_one : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
      obtain ⟨Km, hKm_comp, hKm_mass⟩ :=
        hη_tight (ENNReal.ofReal R⁻¹) (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity)))
      have hKm_ne : Km.Nonempty := by
        rcases Km.eq_empty_or_nonempty with rfl | hne
        · have h1 := hKm_mass (η : Measure E) rfl
          simp only [Set.compl_empty, measure_univ] at h1
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))] at h2
          have hR_le : R ≤ 1 := by
            rw [inv_eq_one_div, one_le_div (by positivity)] at h2
            exact h2
          linarith
        · exact hne
      let r : ℝ := 1 / ((m : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      obtain ⟨s, hs_cov⟩ := hKm_comp.elim_finite_subcover
        (fun y : E ↦ Metric.ball y (r / 2)) (fun _ ↦ Metric.isOpen_ball)
        (Set.subset_def.mpr fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
      have hs_ne : s.Nonempty := by
        rcases s.eq_empty_or_nonempty with rfl | hne
        · obtain ⟨x₀, hx₀⟩ := hKm_ne
          have hm := hs_cov hx₀
          simp at hm
        · exact hne
      refine ⟨s, hs_ne, fun ζ hζ ↦ ?_⟩
      have h1 := dvSublevel_measure_compl_closedBall_le K hFeller hD1 q hKm_comp hr_pos hR_gt_one
        (hKm_mass (η : Measure E) rfl) hs_ne hs_cov hζ
      have hlogR : Real.log R = 2 ^ (m + 1) * (C₀ + 1) / ε.toReal := Real.log_exp _
      rw [hlogR] at h1
      have h2 : C₀ / (2 ^ (m + 1) * (C₀ + 1) / ε.toReal) ≤ ε.toReal / 2 ^ (m + 1) := by
        rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)]
      exact h1.trans h2
    let s_of : ℕ → Finset E := fun m ↦ (hcover_seq m).choose
    let B_of : ℕ → Set E := fun m ↦ ⋃ y ∈ s_of m, Metric.closedBall y (1 / ((m : ℝ) + 1))
    let K' : Set E := ⋂ m : ℕ, B_of m
    have hK'_closed : IsClosed K' :=
      isClosed_iInter fun m ↦
        isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
    have hK'_tb : TotallyBounded K' := by
      rw [Metric.totallyBounded_iff]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
      have hm_lt : 1 / ((m : ℝ) + 1) < δ := by
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hm_pos]
        have h1 : 1 < δ * ((m : ℝ) + 1) := by
          have hm1 : δ⁻¹ < (m : ℝ) + 1 := by linarith
          have hmul := mul_lt_mul_of_pos_left hm1 hδ
          rwa [mul_inv_cancel₀ hδ.ne'] at hmul
        nlinarith
      refine ⟨s_of m, (s_of m).finite_toSet, fun x hx ↦ ?_⟩
      have hxm : x ∈ B_of m := Set.mem_iInter.mp hx m
      simp only [B_of, Set.mem_iUnion, Metric.mem_closedBall] at hxm
      obtain ⟨y, hys, hdist⟩ := hxm
      exact Set.mem_iUnion₂.mpr ⟨y, hys, Metric.mem_ball.mpr (lt_of_le_of_lt hdist hm_lt)⟩
    refine ⟨K', isCompact_iff_totallyBounded_isComplete.mpr ⟨hK'_tb, hK'_closed.isComplete⟩, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    have hcompl : K'ᶜ = ⋃ m : ℕ, (B_of m)ᶜ := Set.compl_iInter _
    rw [hcompl]
    have hterm : ∀ m : ℕ,
        (ζ : Measure E) (B_of m)ᶜ ≤ ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := by
      intro m
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal ((hcover_seq m).choose_spec.choose_spec ζ hζ)
    have hsumm_real : Summable fun m : ℕ ↦ ε.toReal / 2 ^ (m + 1) := by
      refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (ε.toReal / 2)).congr fun m ↦ ?_
      rw [pow_succ', one_div, inv_pow]; ring
    calc
      (ζ : Measure E) (⋃ m : ℕ, (B_of m)ᶜ) ≤ ∑' m : ℕ, (ζ : Measure E) (B_of m)ᶜ :=
        measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal / 2 ^ (m + 1)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 ^ (m + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsumm_real).symm
      _ = ENNReal.ofReal ε.toReal := by
        congr 1
        have hgeom : (∑' m : ℕ, ε.toReal / 2 ^ (m + 1)) =
            (ε.toReal / 2) * ∑' m : ℕ, ((1 / 2 : ℝ) ^ m) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          rw [pow_succ', one_div, inv_pow]
          ring
        rw [hgeom, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      _ = ε := ENNReal.ofReal_toReal hε_top.ne

end TightnessAndCompactness

/-! ### 2. Closed-Set Large Deviation Upper Bound under `(D.1)` (`Theorem A.1`) -/

section ClosedUpperBound

private lemma exists_strict_lower_bound_on_compact {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {A : Set (ProbabilityMeasure E)} (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    {κ : ℝ} (hκ : Disjoint A (dvSublevel K hFeller κ)) :
    ∃ κ' : ℝ, κ < κ' ∧
      ∀ ν ∈ A, ∃ f : {f : E →ᵇ ℝ // IsDVTestFun f},
        κ' < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ν : Measure E) := by
  have hcov : A ⊆ ⋃ f : {f : E →ᵇ ℝ // IsDVTestFun f},
      {ζ : ProbabilityMeasure E |
        κ < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)} := by
    intro ζ hζA
    have hnot : ζ ∉ dvSublevel K hFeller κ := Set.disjoint_left.mp hκ hζA
    simp only [dvSublevel, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨f, hf_gt⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨f, hf_gt⟩
  have hopen : ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f},
      IsOpen {ζ : ProbabilityMeasure E |
        κ < ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E)} := fun f ↦
    isOpen_lt continuous_const
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (dvLogRatio K hFeller f.1 f.2))
  obtain ⟨s, hs_cov⟩ := hA_comp.elim_finite_subcover _ hopen hcov
  have hs_ne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at hs_cov
      exact absurd hs_cov hA_ne.ne_empty
    · exact hne
  let Φ : ProbabilityMeasure E → ℝ := fun ζ ↦
    ∑ f ∈ s, max 0 (∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ : Measure E) - κ)
  have hΦ_cont : Continuous Φ := by
    classical
    dsimp only [Φ]
    clear hs_cov hs_ne Φ
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert f s hf ih =>
      simp only [Finset.sum_insert hf]
      exact (continuous_const.max ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (dvLogRatio K hFeller f.1 f.2)).sub continuous_const)).add ih
  obtain ⟨ζ₀, hζ₀A, hζ₀_min⟩ := hA_comp.exists_isMinOn hA_ne hΦ_cont.continuousOn
  have hΦ_pos : 0 < Φ ζ₀ := by
    have hmem := hs_cov hζ₀A
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨f₀, hf₀s, hf₀_gt⟩ := hmem
    have hterm_pos :
        0 < max 0 (∫ y, dvLogRatio K hFeller f₀.1 f₀.2 y ∂(ζ₀ : Measure E) - κ) :=
      lt_max_of_lt_right (sub_pos.mpr hf₀_gt)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
        max 0 (∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ζ₀ : Measure E) - κ))
        (fun _ _ ↦ le_max_left _ _) hf₀s)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  let δ : ℝ := Φ ζ₀ / (2 * (s.card : ℝ))
  have hδ_pos : 0 < δ := div_pos hΦ_pos (by positivity)
  refine ⟨κ + δ / 2, by linarith, fun ν hνA ↦ ?_⟩
  have hcov' : ∃ f ∈ s, κ + δ ≤ ∫ y, dvLogRatio K hFeller f.1 f.2 y ∂(ν : Measure E) := by
    by_contra hall
    push Not at hall
    have hsum_lt : Φ ν < Φ ζ₀ := by
      calc
        Φ ν ≤ ∑ _f ∈ s, δ := Finset.sum_le_sum fun f hfs ↦
          max_le hδ_pos.le (by linarith [hall f hfs])
        _ = (s.card : ℝ) * δ := by simp
        _ = Φ ζ₀ / 2 := by dsimp only [δ]; field_simp [hcard_pos.ne']
        _ < Φ ζ₀ := half_lt_self hΦ_pos
    exact not_lt_of_ge (hζ₀_min hνA) hsum_lt
  obtain ⟨f, _, hf_ge⟩ := hcov'
  exact ⟨f, by linarith⟩

/-- **Theorem A.1 (Closed set under `(D.1)`)** (`Ge.tex`, `\label{athm1}`, lines 821–824 &
881): For a closed set $C \subset \mathcal{P}(E)$ on a complete separable metric space under
`(D.1)` and any $\kappa < \inf_{\nu \in C} I(\nu)$ (expressed via disjointness of $C$ from the
sublevel set `dvSublevel K hFeller κ`), for each initial state $x \in E$ and all sufficiently
large $n$, $Q_{k,x}^n(C) \le \exp(-\kappa \sum_{i=k}^{n+k-1} \phi(i))$. -/
theorem athm1_closed {E U : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E]
    [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace (E × U)] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u)
    (K : Kernel E E) [IsMarkovKernel K]
    (hK_eq : ∀ x : E, K x = P (x, u x))
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ}
    (hD1 : SatisfiesD1 K η p M)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)
    (k : ℕ) {C : Set (ProbabilityMeasure E)} (hC : IsClosed C) (hC_meas : MeasurableSet C)
    {κ : ℝ} (hκ : Disjoint C (dvSublevel K hFeller κ))
    (x : E) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {n : ℕ} (hn : 1 ≤ n), N ≤ n →
      ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E)) C).toReal ≤
        Real.exp (-discountPartialSum φ k n * κ) := by
  by_cases hκ_neg : κ < 0
  · refine ⟨1, le_rfl, fun {n} hn _ ↦ ?_⟩
    have h1 : ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
        Measure (ProbabilityMeasure E)) C).toReal ≤ 1 := by
      calc
        ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
            Measure (ProbabilityMeasure E)) C).toReal
          ≤ ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
              Measure (ProbabilityMeasure E)) Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ C))
        _ = 1 := by simp
    have h2 : 0 ≤ -discountPartialSum φ k n * κ := by
      nlinarith [hφ.partialSum_pos k hn]
    exact h1.trans (Real.one_le_exp h2)
  · push Not at hκ_neg
    have : Nonempty E := ⟨x⟩
    have h2M_pos : 0 < 2 * M := by linarith [hD1.M_pos]
    have hM_ge_one : 1 ≤ M := SatisfiesD1.M_ge_one hD1
    let q : ℝ := κ + 1
    have hη_tight : IsTightMeasureSet {(η : Measure E)} := isTightMeasureSet_singleton
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hη_tight
    -- Enlarge each compact set `Km` with `{x}` so every test function `f_N` satisfies `f_N x = 1`.
    have hseq : ∀ m : ℕ,
        ∃ (Km : Set E) (s : Finset E) (hs : s.Nonempty),
          IsCompact Km ∧ x ∈ Km ∧
          (η : Measure E) Kmᶜ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)) ∧
          Km ⊆ ⋃ y ∈ s, Metric.ball y ((1 / ((m : ℝ) + 1)) / 2) := by
      intro m
      obtain ⟨Km₀, hKm₀_comp, hKm₀_mass⟩ :=
        hη_tight (ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)))
          (ENNReal.ofReal_pos.mpr (by positivity))
      let Km : Set E := Km₀ ∪ {x}
      have hKm_comp : IsCompact Km := hKm₀_comp.union isCompact_singleton
      have hxKm : x ∈ Km := Or.inr rfl
      have hKm_mass : (η : Measure E) Kmᶜ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)) :=
        (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
          (hKm₀_mass (η : Measure E) rfl)
      let r : ℝ := 1 / ((m : ℝ) + 1)
      have hr_pos : 0 < r := by positivity
      obtain ⟨s, hs_cov⟩ := hKm_comp.elim_finite_subcover
        (fun y : E ↦ Metric.ball y (r / 2)) (fun _ ↦ Metric.isOpen_ball)
        (Set.subset_def.mpr fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
      have hs_ne : s.Nonempty := by
        rcases s.eq_empty_or_nonempty with rfl | hne
        · have hm := hs_cov hxKm
          simp at hm
        · exact hne
      exact ⟨Km, s, hs_ne, hKm_comp, hxKm, hKm_mass, hs_cov⟩
    let Km_of : ℕ → Set E := fun m ↦ (hseq m).choose
    let s_of : ℕ → Finset E := fun m ↦ (hseq m).choose_spec.choose
    let hs_of : ∀ m, (s_of m).Nonempty := fun m ↦ (hseq m).choose_spec.choose_spec.choose
    let hKm_comp_of : ∀ m, IsCompact (Km_of m) :=
      fun m ↦ (hseq m).choose_spec.choose_spec.choose_spec.1
    let hxKm_of : ∀ m, x ∈ Km_of m :=
      fun m ↦ (hseq m).choose_spec.choose_spec.choose_spec.2.1
    let hKm_mass_of : ∀ m, (η : Measure E) (Km_of m)ᶜ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)) :=
      fun m ↦ (hseq m).choose_spec.choose_spec.choose_spec.2.2.1
    let hs_cov_of : ∀ m, Km_of m ⊆ ⋃ y ∈ s_of m, Metric.ball y ((1 / ((m : ℝ) + 1)) / 2) :=
      fun m ↦ (hseq m).choose_spec.choose_spec.choose_spec.2.2.2
    let B_of : ℕ → Set E := fun m ↦ ⋃ y ∈ s_of m, Metric.closedBall y (1 / ((m : ℝ) + 1))
    let g_of : ℕ → E →ᵇ ℝ := fun m ↦
      bumpCutoff (s_of m) (hs_of m) (1 / ((m : ℝ) + 1)) 1 - 1
    have hg_nonneg : ∀ m y, 0 ≤ g_of m y := fun m y ↦ by
      dsimp only [g_of]
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply]
      linarith [bumpCutoff_ge_one (s_of m) (hs_of m) (1 / ((m : ℝ) + 1)) zero_le_one y]
    have hg_le_one : ∀ m y, g_of m y ≤ 1 := fun m y ↦ by
      dsimp only [g_of]
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply]
      linarith [bumpCutoff_le (s_of m) (hs_of m) (1 / ((m : ℝ) + 1)) zero_le_one y]
    have hg_zero_Km : ∀ m, ∀ y ∈ Km_of m, g_of m y = 0 := fun m y hy ↦ by
      dsimp only [g_of]
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply]
      have hm := hs_cov_of m hy
      simp only [Set.mem_iUnion, Metric.mem_ball] at hm
      obtain ⟨z, hzs, hdist⟩ := hm
      rw [@bumpCutoff_eq_one_of_mem_ball E _ (s_of m) (hs_of m) (1 / ((m : ℝ) + 1))
        (by positivity) 1 y ⟨z, hzs, hdist⟩]
      ring
    have hg_one_Bc : ∀ m, ∀ y ∈ (B_of m)ᶜ, g_of m y = 1 := fun m y hy ↦ by
      dsimp only [g_of]
      rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply]
      rw [bumpCutoff_eq_one_add_of_not_mem_closedBall (s_of m) (hs_of m)
        (r := 1 / ((m : ℝ) + 1)) (by positivity) 1 hy]
      ring
    let f_N : ℕ → E →ᵇ ℝ := fun N ↦ 1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m • g_of m
    have hfN_eval : ∀ N y, f_N N y = 1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * g_of m y := by
      intro N y
      dsimp only [f_N]
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_one, Pi.one_apply,
        FunLike.coe_sum, Finset.sum_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hfN_ge_one : ∀ N y, 1 ≤ f_N N y := fun N y ↦ by
      rw [hfN_eval]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * g_of m y :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hg_nonneg m y)
      linarith
    have hfN_at_x : ∀ N, f_N N x = 1 := fun N ↦ by
      rw [hfN_eval]
      have hsum_z : (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * g_of m x) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [hg_zero_Km m x (hxKm_of m), mul_zero]
      linarith
    have hfN_mono : ∀ N y, f_N N y ≤ f_N (N + 1) y := fun N y ↦ by
      rw [hfN_eval, hfN_eval, Finset.sum_range_succ]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N) (hg_nonneg N y)]
    have hfN_div : ∀ N, IsDVTestFun (f_N N) := fun N ↦ ⟨1, zero_lt_one, hfN_ge_one N⟩
    have hfN_bdd : ∀ N, IsDVBoundedTestFun (2 ^ N) (f_N N) := by
      intro N
      refine ⟨hfN_div N, fun y₁ y₂ ↦ ?_⟩
      have h1 : f_N N y₁ ≤ (2 : ℝ) ^ N := by
        rw [hfN_eval]
        calc
          1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * g_of m y₁
            ≤ 1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * 1 := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
              exact mul_le_mul_of_nonneg_left (hg_le_one m y₁) (by positivity)
          _ = 1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m := by simp
          _ = (2 : ℝ) ^ N := by
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.sum_range_succ]
                linarith [pow_succ' (2 : ℝ) N]
      calc
        f_N N y₁ ≤ (2 : ℝ) ^ N := h1
        _ = (2 : ℝ) ^ N * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ N * f_N N y₂ :=
          mul_le_mul_of_nonneg_left (hfN_ge_one N y₂) (by positivity)
    have hint_fN_η : ∀ N, ∫ y, f_N N y ∂(η : Measure E) ≤ 2 := by
      intro N
      have hgm_int : ∀ m, ∫ y, g_of m y ∂(η : Measure E) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
        intro m
        have hsplit := integral_add_compl (μ := (η : Measure E)) (hKm_comp_of m).measurableSet
          ((g_of m).integrable _)
        have hon_Km : ∫ y in Km_of m, g_of m y ∂(η : Measure E) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero (hg_zero_Km m)
        have hon_Kmc : ∫ y in (Km_of m)ᶜ, g_of m y ∂(η : Measure E) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
          have hmass : (η : Measure E).real (Km_of m)ᶜ ≤ (1 / 4 : ℝ) ^ (m + 1) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKm_mass_of m)
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          calc
            ∫ y in (Km_of m)ᶜ, g_of m y ∂(η : Measure E)
              ≤ ∫ _y in (Km_of m)ᶜ, (1 : ℝ) ∂(η : Measure E) :=
                setIntegral_mono_on ((g_of m).integrable _).integrableOn
                  (integrableOn_const (hs := measure_ne_top _ _))
                  (hKm_comp_of m).measurableSet.compl fun y _ ↦ hg_le_one m y
            _ = (η : Measure E).real (Km_of m)ᶜ := by simp
            _ ≤ (1 / 4 : ℝ) ^ (m + 1) := hmass
        linarith
      have hsum_eq :
          ∫ y, f_N N y ∂(η : Measure E) =
            1 + ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * ∫ y, g_of m y ∂(η : Measure E) := by
        induction N with
        | zero =>
          have heq0 : (f_N 0 : E → ℝ) = fun _ ↦ 1 := by ext y; simp [hfN_eval]
          rw [heq0, integral_const, probReal_univ, one_smul, Finset.range_zero,
            Finset.sum_empty, add_zero]
        | succ N ih =>
          have heqS : (f_N (N + 1) : E → ℝ) =
              fun y ↦ f_N N y + (2 : ℝ) ^ N * g_of N y := by
            ext y; rw [hfN_eval, hfN_eval, Finset.sum_range_succ]; ring
          rw [heqS, integral_add ((f_N N).integrable _) (((g_of N).integrable _).const_mul _),
            ih, integral_const_mul, Finset.sum_range_succ, add_assoc]
      rw [hsum_eq]
      have hgeom_sum : ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := by
        calc
          ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1)
            ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              have hpow : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              calc
                (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1)
                  = ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) * (1 / 4) := by rw [pow_succ]; ring
                _ = (1 / 2 : ℝ) ^ m * (1 / 4) := by rw [hpow]
                _ ≤ (1 / 2 : ℝ) ^ m * (1 / 2) :=
                  mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
                _ = (1 / 2 : ℝ) ^ (m + 1) := (pow_succ (1 / 2 : ℝ) m).symm
          _ ≤ 1 := by
              clear hsum_eq
              have heq_tail : ∀ K : ℕ,
                  1 - ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ K := by
                intro K
                induction K with
                | zero => simp
                | succ k ihk =>
                  rw [Finset.sum_range_succ]
                  have hp : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) :=
                    pow_succ (1 / 2 : ℝ) k
                  linarith
              have hN := heq_tail N
              have hpN : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2) :=
                pow_succ (1 / 2 : ℝ) N
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
              linarith
      have hterm_le :
          ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * ∫ y, g_of m y ∂(η : Measure E) ≤
            ∑ m ∈ Finset.range N, (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ (m + 1) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hgm_int m) (by positivity)
      linarith
    have hKfN_le : ∀ N y, ∫ z, f_N N z ∂K y ≤ 2 * M := by
      intro N y
      rw [SatisfiesD1.integral_eq hD1 y (f_N N)]
      calc
        ∫ z, p y z * f_N N z ∂(η : Measure E) ≤ ∫ z, M * f_N N z ∂(η : Measure E) := by
          refine integral_mono
            (((f_N N).integrable _).bdd_mul (hD1.measurable_p_right y).aestronglyMeasurable
              (ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg ((inv_pos.mpr hD1.M_pos).le.trans (hD1.lower_bound y z))]
                exact hD1.upper_bound y z))
            (((f_N N).integrable _).const_mul M) fun z ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (hD1.upper_bound y z) (zero_le_one.trans (hfN_ge_one N z))
        _ = M * ∫ z, f_N N z ∂(η : Measure E) := integral_const_mul M _
        _ ≤ M * 2 := mul_le_mul_of_nonneg_left (hint_fN_η N) hD1.M_pos.le
        _ = 2 * M := mul_comm M 2
    -- Lower bound `h_N(y) = log(f_N y) - log(2M) ≤ dvLogRatio K f_N y`
    let h_N : ℕ → E →ᵇ ℝ := fun N ↦
      { toFun := fun y ↦ Real.log (f_N N y) - Real.log (2 * M)
        continuous_toFun :=
          ((f_N N).continuous.log fun y ↦ (zero_lt_one.trans_le (hfN_ge_one N y)).ne').sub
            continuous_const
        map_bounded' := ⟨2 * (Real.log (2 ^ N) + |Real.log (2 * M)|), fun y₁ y₂ ↦ by
          have hb : ∀ y : E, |Real.log (f_N N y) - Real.log (2 * M)| ≤
              Real.log (2 ^ N) + |Real.log (2 * M)| := fun y ↦ by
            refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
            rw [abs_of_nonneg (Real.log_nonneg (hfN_ge_one N y))]
            exact Real.log_le_log (zero_lt_one.trans_le (hfN_ge_one N y))
              ((hfN_bdd N).2 y x |>.trans_eq (by rw [hfN_at_x, mul_one]))
          rw [Real.dist_eq]
          linarith [abs_sub (Real.log (f_N N y₁) - Real.log (2 * M))
            (Real.log (f_N N y₂) - Real.log (2 * M)), hb y₁, hb y₂]⟩ }
    have hhN_mono : ∀ N y, h_N N y ≤ h_N (N + 1) y := fun N y ↦ by
      dsimp only [h_N, BoundedContinuousFunction.coe_mk]
      linarith [Real.log_le_log (zero_lt_one.trans_le (hfN_ge_one N y)) (hfN_mono N y)]
    have hhN_le_dv : ∀ N y, h_N N y ≤ dvLogRatio K hFeller (f_N N) (hfN_div N) y := by
      intro N y
      rw [dvLogRatio_apply]
      dsimp only [h_N, BoundedContinuousFunction.coe_mk]
      have hKf_pos : 0 < ∫ z, f_N N z ∂K y := (hfN_div N).integral_pos K y
      calc
        Real.log (f_N N y) - Real.log (2 * M) = Real.log (f_N N y / (2 * M)) :=
          (Real.log_div (zero_lt_one.trans_le (hfN_ge_one N y)).ne' h2M_pos.ne').symm
        _ ≤ Real.log (f_N N y / ∫ z, f_N N z ∂K y) :=
          Real.log_le_log (div_pos (zero_lt_one.trans_le (hfN_ge_one N y)) h2M_pos)
            (div_le_div_of_nonneg_left (zero_le_one.trans (hfN_ge_one N y)) hKf_pos (hKfN_le N y))
    let T : Set (ProbabilityMeasure E) :=
      {ζ : ProbabilityMeasure E | ∀ N : ℕ, ∫ y, h_N N y ∂(ζ : Measure E) ≤ q + 1}
    have hT_closed : IsClosed T := by
      have heq : T = ⋂ N : ℕ,
          {ζ : ProbabilityMeasure E | ∫ y, h_N N y ∂(ζ : Measure E) ≤ q + 1} := by
        ext ζ; simp [T]
      rw [heq]
      exact isClosed_iInter fun N ↦
        isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (h_N N))
          continuous_const
    have hT_comp : IsCompact T := by
      rw [← hT_closed.closure_eq]
      refine isCompact_closure_of_isTightMeasureSet ?_
      rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      rcases eq_top_or_lt_top ε with rfl | hε_top
      · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        let C₁ : ℝ := q + 1 + Real.log (2 * M)
        have hC₁_pos : 0 < C₁ := by
          have : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
          dsimp only [C₁]; linarith
        have hm_pick : ∀ j : ℕ, ∃ m : ℕ, j + 1 ≤ m ∧
            C₁ / ((m : ℝ) * Real.log 2) ≤ ε.toReal / 2 ^ (j + 1) := by
          intro j
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C₁ * 2 ^ (j + 1) / (ε.toReal * Real.log 2))
          refine ⟨max (j + 1) m₀, le_max_left _ _, ?_⟩
          have hm_ge1 : (1 : ℝ) ≤ (max (j + 1) m₀ : ℕ) := by
            exact_mod_cast (by omega : 1 ≤ max (j + 1) m₀)
          have hm_gt : C₁ * 2 ^ (j + 1) / (ε.toReal * Real.log 2) < (max (j + 1) m₀ : ℕ) :=
            hm₀.trans_le (by exact_mod_cast Nat.le_max_right _ _)
          have hm_pos : (0 : ℝ) < (max (j + 1) m₀ : ℕ) := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hm_gt
          nlinarith
        let m_of : ℕ → ℕ := fun j ↦ (hm_pick j).choose
        let K' : Set E := ⋂ j : ℕ, B_of (m_of j)
        have hK'_closed : IsClosed K' :=
          isClosed_iInter fun j ↦
            isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
        have hK'_tb : TotallyBounded K' := by
          rw [Metric.totallyBounded_iff]
          intro δ hδ
          obtain ⟨j, hj⟩ := exists_nat_gt δ⁻¹
          have hj_lt : 1 / ((m_of j : ℝ) + 1) < δ := by
            have hj_le_m : (j : ℝ) ≤ (m_of j : ℝ) := by
              have hle1 : j ≤ m_of j := Nat.le_of_succ_le (hm_pick j).choose_spec.1
              exact_mod_cast hle1
            have hm_pos : (0 : ℝ) < (m_of j : ℝ) + 1 := by positivity
            rw [div_lt_iff₀ hm_pos]
            have h1 : 1 < δ * ((j : ℝ) + 1) := by
              have hj1 : δ⁻¹ < (j : ℝ) + 1 := by linarith
              have hmul := mul_lt_mul_of_pos_left hj1 hδ
              rwa [mul_inv_cancel₀ hδ.ne'] at hmul
            nlinarith
          refine ⟨s_of (m_of j), (s_of (m_of j)).finite_toSet, fun z hz ↦ ?_⟩
          have hzj : z ∈ B_of (m_of j) := Set.mem_iInter.mp hz j
          simp only [B_of, Set.mem_iUnion, Metric.mem_closedBall] at hzj
          obtain ⟨y, hys, hdist⟩ := hzj
          exact Set.mem_iUnion₂.mpr ⟨y, hys, Metric.mem_ball.mpr (lt_of_le_of_lt hdist hj_lt)⟩
        refine ⟨K', isCompact_iff_totallyBounded_isComplete.mpr ⟨hK'_tb, hK'_closed.isComplete⟩, ?_⟩
        rintro _ ⟨ζ, hζT, rfl⟩
        have hcompl : K'ᶜ = ⋃ j : ℕ, (B_of (m_of j))ᶜ := Set.compl_iInter _
        rw [hcompl]
        have hterm : ∀ j : ℕ,
            (ζ : Measure E) (B_of (m_of j))ᶜ ≤ ENNReal.ofReal (ε.toReal / 2 ^ (j + 1)) := by
          intro j
          let m := m_of j
          have hm_ge_one : 1 ≤ m :=
            le_trans (Nat.le_add_left 1 j) (hm_pick j).choose_spec.1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_one
          have hBm_meas : MeasurableSet (B_of m) :=
            MeasurableSet.biUnion (s_of m).countable_toSet
              fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
          have hsplit := integral_add_compl (μ := (ζ : Measure E)) hBm_meas
            ((h_N (m + 1)).integrable _)
          have hon_Bm : (ζ : Measure E).real (B_of m) * (-Real.log (2 * M)) ≤
              ∫ y in B_of m, h_N (m + 1) y ∂(ζ : Measure E) := by
            calc
              (ζ : Measure E).real (B_of m) * (-Real.log (2 * M))
                = ∫ _y in B_of m, (-Real.log (2 * M)) ∂(ζ : Measure E) := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ y in B_of m, h_N (m + 1) y ∂(ζ : Measure E) :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                    ((h_N (m + 1)).integrable _).integrableOn hBm_meas fun y _ ↦ by
                      dsimp only [h_N, BoundedContinuousFunction.coe_mk]
                      linarith [Real.log_nonneg (hfN_ge_one (m + 1) y)]
          have hon_Bmc :
              (ζ : Measure E).real (B_of m)ᶜ * ((m : ℝ) * Real.log 2 - Real.log (2 * M)) ≤
              ∫ y in (B_of m)ᶜ, h_N (m + 1) y ∂(ζ : Measure E) := by
            calc
              (ζ : Measure E).real (B_of m)ᶜ * ((m : ℝ) * Real.log 2 - Real.log (2 * M))
                = ∫ _y in (B_of m)ᶜ, ((m : ℝ) * Real.log 2 - Real.log (2 * M))
                    ∂(ζ : Measure E) := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ y in (B_of m)ᶜ, h_N (m + 1) y ∂(ζ : Measure E) :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                    ((h_N (m + 1)).integrable _).integrableOn hBm_meas.compl fun y hy ↦ by
                      dsimp only [h_N, BoundedContinuousFunction.coe_mk]
                      have hf_ge_pow : (2 : ℝ) ^ m ≤ f_N (m + 1) y := by
                        rw [hfN_eval]
                        have hmem : m ∈ Finset.range (m + 1) :=
                          Finset.mem_range.mpr (Nat.lt_succ_self m)
                        have hsingle : (2 : ℝ) ^ m * g_of m y ≤
                            ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i * g_of i y :=
                          Finset.single_le_sum
                            (fun i _ ↦ mul_nonneg (by positivity) (hg_nonneg i y)) hmem
                        rw [hg_one_Bc m y hy, mul_one] at hsingle
                        linarith
                      have hlog_ge : (m : ℝ) * Real.log 2 ≤ Real.log (f_N (m + 1) y) := by
                        rw [← Real.log_pow]
                        exact Real.log_le_log (by positivity) hf_ge_pow
                      linarith
          have hprob_sum : (ζ : Measure E).real (B_of m) + (ζ : Measure E).real (B_of m)ᶜ = 1 := by
            have h1 := (measureReal_union (μ := (ζ : Measure E))
              disjoint_compl_right hBm_meas.compl (measure_ne_top _ _)).symm
            rwa [Set.union_compl_self, probReal_univ] at h1
          have hζ_le := hζT (m + 1)
          have hreal_le : (ζ : Measure E).real (B_of m)ᶜ ≤ ε.toReal / 2 ^ (j + 1) := by
            have hprod : (ζ : Measure E).real (B_of m)ᶜ * ((m : ℝ) * Real.log 2) ≤ C₁ := by
              dsimp only [C₁]; nlinarith [hsplit, hon_Bm, hon_Bmc, hprob_sum, hζ_le]
            exact ((le_div_iff₀ (mul_pos hm_pos hlog2_pos)).mpr hprod).trans
              (hm_pick j).choose_spec.2
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hreal_le
        have hsumm_real : Summable fun j : ℕ ↦ ε.toReal / 2 ^ (j + 1) := by
          refine ((summable_geometric_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε.toReal / 2)).congr fun j ↦ ?_
          rw [pow_succ', one_div, inv_pow]; ring
        calc
          (ζ : Measure E) (⋃ j : ℕ, (B_of (m_of j))ᶜ)
            ≤ ∑' j : ℕ, (ζ : Measure E) (B_of (m_of j))ᶜ := measure_iUnion_le _
          _ ≤ ∑' j : ℕ, ENNReal.ofReal (ε.toReal / 2 ^ (j + 1)) := tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' j : ℕ, ε.toReal / 2 ^ (j + 1)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm_real).symm
          _ = ENNReal.ofReal ε.toReal := by
            congr 1
            have hgeom : (∑' j : ℕ, ε.toReal / 2 ^ (j + 1)) =
                (ε.toReal / 2) * ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) := by
              rw [← tsum_mul_left]
              refine tsum_congr fun j ↦ ?_
              rw [pow_succ', one_div, inv_pow]; ring
            rw [hgeom, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
          _ = ε := ENNReal.ofReal_toReal hε_top.ne
    -- Split `C` into compact `C ∩ T` and tail `C \ T`
    have hCT_comp : IsCompact (C ∩ T) := hT_comp.inter_left hC
    -- For `C ∩ T`, extract a finite open subcover of test functions with strict gap `κ' > κ`
    have hCT_bound : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ {n : ℕ} (hn : 1 ≤ n), N₁ ≤ n →
        ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
          Measure (ProbabilityMeasure E)) (C ∩ T)).toReal ≤
          (1 / 2) * Real.exp (-discountPartialSum φ k n * κ) := by
      rcases (C ∩ T).eq_empty_or_nonempty with hCT_emp | hCT_ne
      · refine ⟨1, le_rfl, fun hn _ ↦ ?_⟩
        rw [hCT_emp, measure_empty, ENNReal.toReal_zero]
        positivity
      · obtain ⟨κ', hκ_lt', hκ'_lt⟩ := exists_strict_lower_bound_on_compact K hFeller
          hCT_comp hCT_ne (hκ.mono_left Set.inter_subset_left)
        have hT_meas : MeasurableSet T := by
          dsimp only [T]
          rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun N ↦
            measurableSet_le (measurable_integral_boundedContinuousFunction (h_N N))
              (measurable_const (a := q + 1))
        obtain ⟨N₁₀, hN₁₀_ge, hN₁₀⟩ := athm1_compact u hu K hK_eq hFeller hφ k
          hCT_comp (hC_meas.inter hT_meas) hκ'_lt
        have hδ' : 0 < κ' - κ := sub_pos.mpr hκ_lt'
        have htend := (hφ.tendsto_partialSum_atTop k).atTop_mul_const hδ'
        obtain ⟨N₁₁, hN₁₁⟩ := Filter.eventually_atTop.mp (htend (Filter.mem_atTop (Real.log 2)))
        refine ⟨max N₁₀ N₁₁, le_trans hN₁₀_ge (le_max_left _ _), fun {n} hn hNn ↦ ?_⟩
        have hlog2 : Real.log 2 ≤ discountPartialSum φ k n * (κ' - κ) :=
          hN₁₁ n ((le_max_right N₁₀ N₁₁).trans hNn)
        have hexp_half : Real.exp (-discountPartialSum φ k n * κ') ≤
            (1 / 2) * Real.exp (-discountPartialSum φ k n * κ) := by
          have h1 : (2 : ℝ) ≤ Real.exp (discountPartialSum φ k n * (κ' - κ)) := by
            calc
              (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (discountPartialSum φ k n * (κ' - κ)) := Real.exp_le_exp.mpr hlog2
          have hmul := mul_le_mul_of_nonneg_right h1
            (Real.exp_pos (-discountPartialSum φ k n * κ')).le
          have heq_rhs : Real.exp (discountPartialSum φ k n * (κ' - κ)) *
              Real.exp (-discountPartialSum φ k n * κ') =
              Real.exp (-discountPartialSum φ k n * κ) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        exact (hN₁₀ hn ((le_max_left N₁₀ N₁₁).trans hNn) x).trans hexp_half
    -- For the tail `C \ T`, pass `N → ∞` in the supermartingale bound with `f_N N x = 1`
    let μ := trajMeasure P x (AdmissibleStrategy.ofStationary u hu)
    let S_emp := fun {n : ℕ} (hn : 1 ≤ n) ↦ discountedEmpiricalMeasure (E := E) (U := U) hφ k hn
    have htail_N : ∀ (N : ℕ) {n : ℕ} (hn : 1 ≤ n),
        ∫ ω, Real.exp (∑ j ∈ Finset.range n,
          φ (k + j) * dvLogRatio K hFeller (f_N N) (hfN_div N) (ω j).1) ∂μ ≤ 1 := by
      intro N n hn
      let g := f_N N
      let Kf : E →ᵇ ℝ :=
        { toFun := fun y ↦ ∫ z, g z ∂K y
          continuous_toFun := hFeller g
          map_bounded' := ⟨2 * (2 ^ N), fun y₁ y₂ ↦ by
            have hb : ∀ y : E, |∫ z, g z ∂K y| ≤ (2 : ℝ) ^ N := fun y ↦ by
              have h1 : 1 ≤ ∫ z, g z ∂K y := by
                calc
                  (1 : ℝ) = ∫ _z, (1 : ℝ) ∂K y := by simp
                  _ ≤ ∫ z, g z ∂K y :=
                    integral_mono (integrable_const 1) (g.integrable _) (hfN_ge_one N)
              have h2 : ∫ z, g z ∂K y ≤ (2 : ℝ) ^ N := by
                calc
                  ∫ z, g z ∂K y ≤ ∫ _z, (2 : ℝ) ^ N ∂K y :=
                    integral_mono (g.integrable _) (integrable_const _) fun z ↦
                      ((hfN_bdd N).2 z x).trans_eq (by rw [hfN_at_x, mul_one])
                  _ = (2 : ℝ) ^ N := by simp
              rw [abs_of_nonneg (zero_le_one.trans h1)]
              exact h2
            rw [Real.dist_eq]
            linarith [abs_sub (∫ z, g z ∂K y₁) (∫ z, g z ∂K y₂), hb y₁, hb y₂]⟩ }
      have hKf_low : ∀ y : E, 1 ≤ Kf y := fun y ↦ by
        calc
          (1 : ℝ) = ∫ _z, (1 : ℝ) ∂K y := by simp
          _ ≤ ∫ z, g z ∂K y := integral_mono (integrable_const 1) (g.integrable _) (hfN_ge_one N)
      have hKf_high : ∀ y : E, Kf y ≤ (2 : ℝ) ^ N := fun y ↦ by
        calc
          ∫ z, g z ∂K y ≤ ∫ _z, (2 : ℝ) ^ N ∂K y :=
            integral_mono (g.integrable _) (integrable_const _) fun z ↦
              ((hfN_bdd N).2 z x).trans_eq (by rw [hfN_at_x, mul_one])
          _ = (2 : ℝ) ^ N := by simp
      let w : E → ℝ := fun y ↦ Real.log (g y)
      have hw_meas : Measurable w := g.continuous.measurable.log
      have hw_nonneg : ∀ y : E, 0 ≤ w y := fun y ↦ Real.log_nonneg (hfN_ge_one N y)
      have hw_bd : ∀ y : E, w y ≤ Real.log ((2 : ℝ) ^ N) := fun y ↦
        Real.log_le_log (zero_lt_one.trans_le (hfN_ge_one N y))
          (((hfN_bdd N).2 y x).trans_eq (by rw [hfN_at_x, mul_one]))
      let c0 : (E × U) →ᵇ ℝ :=
        { toFun := fun q ↦ Real.log (g q.1 / Kf q.1)
          continuous_toFun :=
            (g.continuous.comp continuous_fst |>.div (Kf.continuous.comp continuous_fst)
              fun q ↦ (zero_lt_one.trans_le (hKf_low q.1)).ne').log
              fun q ↦ (div_pos (zero_lt_one.trans_le (hfN_ge_one N q.1))
                (zero_lt_one.trans_le (hKf_low q.1))).ne'
          map_bounded' := ⟨2 * Real.log ((2 : ℝ) ^ N), fun q₁ q₂ ↦ by
            have hb : ∀ q : E × U, |Real.log (g q.1 / Kf q.1)| ≤ Real.log ((2 : ℝ) ^ N) := by
              intro q
              rw [abs_le]
              constructor
              · have hrat : ((2 : ℝ) ^ N)⁻¹ ≤ g q.1 / Kf q.1 := by
                  rw [inv_eq_one_div]
                  exact div_le_div₀ (zero_le_one.trans (hfN_ge_one N q.1)) (hfN_ge_one N q.1)
                    (zero_lt_one.trans_le (hKf_low q.1)) (hKf_high q.1)
                have h1 := Real.log_le_log (inv_pos.mpr (by positivity)) hrat
                rwa [Real.log_inv] at h1
              · have hrat : g q.1 / Kf q.1 ≤ (2 : ℝ) ^ N := by
                  calc
                    g q.1 / Kf q.1 ≤ (2 : ℝ) ^ N / 1 :=
                      div_le_div₀ (by positivity)
                        (((hfN_bdd N).2 q.1 x).trans_eq (by rw [hfN_at_x, mul_one]))
                        zero_lt_one (hKf_low q.1)
                    _ = (2 : ℝ) ^ N := div_one _
                exact Real.log_le_log
                  (div_pos (zero_lt_one.trans_le (hfN_ge_one N q.1))
                    (zero_lt_one.trans_le (hKf_low q.1)))
                  hrat
            rw [Real.dist_eq]
            linarith [abs_sub (Real.log (g q₁.1 / Kf q₁.1)) (Real.log (g q₂.1 / Kf q₂.1)),
              hb q₁, hb q₂]⟩ }
      have hstep : ∀ j : ℕ, ∀ y : E,
          Real.exp (1 * φ (k + j) * (c0 (y, u y) - 0)) *
            (∫ z, Real.exp (w z) ∂P (y, u y)) ^ φ (k + j) ≤
          Real.exp (φ (k + j) * w y) := by
        intro j y
        have hexp_w : (fun z : E ↦ Real.exp (w z)) = (g : E → ℝ) := by
          ext z; exact Real.exp_log (zero_lt_one.trans_le (hfN_ge_one N z))
        have hint_w : ∫ z, Real.exp (w z) ∂P (y, u y) = Kf y := by
          rw [hexp_w, ← hK_eq y]; rfl
        rw [hint_w, sub_zero, one_mul]
        have hc0_eq : c0 (y, u y) = w y - Real.log (Kf y) :=
          Real.log_div (zero_lt_one.trans_le (hfN_ge_one N y)).ne'
            (zero_lt_one.trans_le (hKf_low y)).ne'
        rw [hc0_eq, mul_sub, Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
        have hpow_eq : Real.exp (φ (k + j) * Real.log (Kf y)) = (Kf y) ^ φ (k + j) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (hKf_low y))]
        rw [hpow_eq]
      have hsuper :
          ∫ ω, Real.exp ((∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0)) +
            φ (k + n) * w (ω n).1) ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) ≤
          Real.exp (φ k * w x) :=
        integral_exp_discounted_supermartingale_ofStationary (P := P)
          (Cw := Real.log ((2 : ℝ) ^ N)) hφ c0 1 0
          hw_meas hw_nonneg hw_bd u hu k hstep n x
      have hle_lhs :
          ∫ ω, Real.exp (∑ j ∈ Finset.range n,
            φ (k + j) * dvLogRatio K hFeller (f_N N) (hfN_div N) (ω j).1) ∂μ ≤
          ∫ ω, Real.exp ((∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0)) +
            φ (k + n) * w (ω n).1) ∂μ := by
        refine integral_mono
          (Integrable.of_bound
            (Real.continuous_exp.measurable.comp
              (Finset.measurable_sum (Finset.range n) fun j _ ↦
                ((dvLogRatio K hFeller (f_N N) (hfN_div N)).continuous.measurable.comp
                  (measurable_fst.comp (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
            (Real.exp (∑ _j ∈ Finset.range n, ‖dvLogRatio K hFeller (f_N N) (hfN_div N)‖))
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              refine Real.exp_le_exp.mpr ((le_abs_self _).trans
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
              rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
              exact (mul_le_mul (hφ.le_one _)
                ((dvLogRatio K hFeller (f_N N) (hfN_div N)).norm_coe_le_norm _)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
          (Integrable.of_bound
            (Real.continuous_exp.measurable.comp
              ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                ((c0.continuous.measurable.comp (measurable_pi_apply j)).sub
                  measurable_const).const_mul _).add
                ((hw_meas.const_mul _).comp
                  (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
            (Real.exp ((∑ _j ∈ Finset.range n, ‖c0‖) + Real.log ((2 : ℝ) ^ N)))
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_add_le _ _).trans
                (add_le_add ?_ ?_)))
              · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                simp only [one_mul, sub_zero, abs_mul, abs_of_nonneg (hφ.nonneg _)]
                exact (mul_le_mul (hφ.le_one _) (c0.norm_coe_le_norm _)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              · rw [abs_of_nonneg (mul_nonneg (hφ.nonneg _) (hw_nonneg _))]
                calc
                  φ (k + n) * w (ω n).1 ≤ 1 * Real.log ((2 : ℝ) ^ N) :=
                    mul_le_mul (hφ.le_one _) (hw_bd _) (hw_nonneg _) zero_le_one
                  _ = Real.log ((2 : ℝ) ^ N) := one_mul _))
          fun ω ↦ Real.exp_le_exp.mpr ?_
        have hsum_eq :
            (∑ j ∈ Finset.range n,
              φ (k + j) * dvLogRatio K hFeller (f_N N) (hfN_div N) (ω j).1) =
              ∑ j ∈ Finset.range n, 1 * φ (k + j) * (c0 (ω j) - 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dvLogRatio_apply]
          simp [c0, g, Kf]
        rw [hsum_eq]
        exact le_add_of_nonneg_right (mul_nonneg (hφ.nonneg _) (hw_nonneg _))
      have hwx_zero : w x = 0 := by
        dsimp only [w, g]
        rw [hfN_at_x, Real.log_one]
      have hexp_wx : Real.exp (φ k * w x) = 1 := by rw [hwx_zero, mul_zero, Real.exp_zero]
      exact hle_lhs.trans (hsuper.trans_eq hexp_wx)
    have hT_meas : MeasurableSet T := by
      dsimp only [T]
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun N ↦
        measurableSet_le (measurable_integral_boundedContinuousFunction (h_N N))
          (measurable_const (a := q + 1))
    have htail_bound : ∀ {n : ℕ} (hn : 1 ≤ n),
        ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
          Measure (ProbabilityMeasure E)) (C \ T)).toReal ≤
          Real.exp (-discountPartialSum φ k n * (q + 1)) := by
      intro n hn
      have hsum_pos := hφ.partialSum_pos k hn
      let G_N : ℕ → (ℕ → E × U) → ℝ≥0∞ := fun N ω ↦
        ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N (ω j).1)))
      have hGN_meas : ∀ N, Measurable (G_N N) := fun N ↦
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum (Finset.range n) fun j _ ↦
            (((f_N N).continuous.measurable.log).comp
              (measurable_fst.comp (measurable_pi_apply j))).const_mul _))
      have hGN_mono : Monotone G_N := fun N₁ N₂ hN ω ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_))
        refine mul_le_mul_of_nonneg_left
          (Real.log_le_log (zero_lt_one.trans_le (hfN_ge_one N₁ _)) ?_) (hφ.nonneg _)
        induction hN with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hfN_mono _ _)
      have hGN_lint : ∀ N,
          ∫⁻ ω, G_N N ω ∂μ ≤
            ENNReal.ofReal (Real.exp (discountPartialSum φ k n * Real.log (2 * M))) := by
        intro N
        have hint_gn : Integrable (fun ω : ℕ → E × U ↦
            Real.exp (∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N (ω j).1))) μ :=
          Integrable.of_bound
            (Real.continuous_exp.measurable.comp
              (Finset.measurable_sum (Finset.range n) fun j _ ↦
                (((f_N N).continuous.measurable.log).comp
                  (measurable_fst.comp (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
            (Real.exp (∑ _j ∈ Finset.range n, Real.log ((2 : ℝ) ^ N)))
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              refine Real.exp_le_exp.mpr ((le_abs_self _).trans
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
              have hlog_nn : 0 ≤ Real.log (f_N N (ω j).1) := Real.log_nonneg (hfN_ge_one N _)
              rw [abs_mul, abs_of_nonneg (hφ.nonneg _), abs_of_nonneg hlog_nn]
              exact (mul_le_mul (hφ.le_one _)
                (Real.log_le_log (zero_lt_one.trans_le (hfN_ge_one N _))
                  (((hfN_bdd N).2 (ω j).1 x).trans_eq (by rw [hfN_at_x, mul_one])))
                hlog_nn zero_le_one).trans_eq (one_mul _))
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_eq_shift :
            (fun ω : ℕ → E × U ↦
              Real.exp (∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N (ω j).1))) =
              fun ω ↦ Real.exp (discountPartialSum φ k n * Real.log (2 * M)) *
                Real.exp (∑ j ∈ Finset.range n, φ (k + j) * h_N N (ω j).1) := by
          ext ω
          rw [← Real.exp_add]
          congr 1
          dsimp only [h_N, BoundedContinuousFunction.coe_mk]
          have hsum_split :
              (∑ j ∈ Finset.range n, φ (k + j) * (Real.log (f_N N (ω j).1) - Real.log (2 * M))) =
                (∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N (ω j).1)) -
                  discountPartialSum φ k n * Real.log (2 * M) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              sum_range_discount_eq]
          linarith
        rw [h_eq_shift, integral_const_mul]
        have h_le_dv :
            ∫ ω, Real.exp (∑ j ∈ Finset.range n, φ (k + j) * h_N N (ω j).1) ∂μ ≤
              ∫ ω, Real.exp (∑ j ∈ Finset.range n,
                φ (k + j) * dvLogRatio K hFeller (f_N N) (hfN_div N) (ω j).1) ∂μ := by
          refine integral_mono
            (Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n) fun j _ ↦
                  ((h_N N).continuous.measurable.comp
                    (measurable_fst.comp
                      (measurable_pi_apply j))).const_mul _)).aestronglyMeasurable
              (Real.exp (∑ _j ∈ Finset.range n, ‖h_N N‖))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr ((le_abs_self _).trans
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
                rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                exact (mul_le_mul (hφ.le_one _) ((h_N N).norm_coe_le_norm _)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
            (Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n) fun j _ ↦
                  (((dvLogRatio K hFeller (f_N N) (hfN_div N)).continuous.measurable.comp
                    (measurable_fst.comp
                      (measurable_pi_apply j))).const_mul _))).aestronglyMeasurable
              (Real.exp (∑ _j ∈ Finset.range n, ‖dvLogRatio K hFeller (f_N N) (hfN_div N)‖))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr ((le_abs_self _).trans
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
                rw [abs_mul, abs_of_nonneg (hφ.nonneg _)]
                exact (mul_le_mul (hφ.le_one _)
                  ((dvLogRatio K hFeller (f_N N) (hfN_div N)).norm_coe_le_norm _)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
            fun ω ↦ Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hhN_le_dv N _) (hφ.nonneg _))
        calc
          Real.exp (discountPartialSum φ k n * Real.log (2 * M)) *
              ∫ ω, Real.exp (∑ j ∈ Finset.range n, φ (k + j) * h_N N (ω j).1) ∂μ
            ≤ Real.exp (discountPartialSum φ k n * Real.log (2 * M)) * 1 :=
              mul_le_mul_of_nonneg_left (h_le_dv.trans (htail_N N hn)) (Real.exp_pos _).le
          _ = Real.exp (discountPartialSum φ k n * Real.log (2 * M)) := mul_one _
      let G_sup : (ℕ → E × U) → ℝ≥0∞ := fun ω ↦ ⨆ N : ℕ, G_N N ω
      have hGsup_lint :
          ∫⁻ ω, G_sup ω ∂μ ≤
            ENNReal.ofReal (Real.exp (discountPartialSum φ k n * Real.log (2 * M))) := by
        dsimp only [G_sup]
        rw [lintegral_iSup hGN_meas hGN_mono]
        exact iSup_le hGN_lint
      let L₀ : ℝ := discountPartialSum φ k n * (q + 1 + Real.log (2 * M))
      have hsub : S_emp hn ⁻¹' (C \ T) ⊆
          {ω : ℕ → E × U | ENNReal.ofReal (Real.exp L₀) ≤ G_sup ω} := by
        intro ω hω
        have hnotT : S_emp hn ω ∉ T := hω.2
        simp only [T, Set.mem_ofPred_eq, not_forall, not_le] at hnotT
        obtain ⟨N₀, hN₀_gt⟩ := hnotT
        rw [integral_discountedEmpiricalMeasure hφ k hn ω] at hN₀_gt
        have hmul := mul_lt_mul_of_pos_left hN₀_gt hsum_pos
        have hne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
        have heq : discountPartialSum φ k n *
            ((discountPartialSum φ k n)⁻¹ *
              ∑ j ∈ Finset.range n, φ (k + j) * h_N N₀ (ω j).1) =
            ∑ j ∈ Finset.range n, φ (k + j) * h_N N₀ (ω j).1 := by field_simp [hne]
        rw [heq] at hmul
        have hsum_split :
            (∑ j ∈ Finset.range n, φ (k + j) * h_N N₀ (ω j).1) =
              (∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N₀ (ω j).1)) -
                discountPartialSum φ k n * Real.log (2 * M) := by
          dsimp only [h_N, BoundedContinuousFunction.coe_mk]
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            sum_range_discount_eq]
        have hL₀_le : L₀ ≤ ∑ j ∈ Finset.range n, φ (k + j) * Real.log (f_N N₀ (ω j).1) := by
          dsimp only [L₀]; linarith
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hL₀_le)).trans
          (le_iSup (fun N ↦ G_N N ω) N₀)
      have hmarkov := mul_meas_ge_le_lintegral (μ := μ) (Measurable.iSup hGN_meas)
        (ENNReal.ofReal (Real.exp L₀))
      have hmeas_le :
          ENNReal.ofReal (Real.exp L₀) * μ (S_emp hn ⁻¹' (C \ T)) ≤
            ENNReal.ofReal (Real.exp (discountPartialSum φ k n * Real.log (2 * M))) :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
          (hmarkov.trans hGsup_lint)
      have hQ_eq :
          ((discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
            Measure (ProbabilityMeasure E)) (C \ T)).toReal =
            (μ (S_emp hn ⁻¹' (C \ T))).toReal := by
        rw [discountedEmpiricalLaw_def, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (measurable_discountedEmpiricalMeasure hφ k hn)
            (hC_meas.diff hT_meas)]
        rfl
      rw [hQ_eq]
      have hreal_prod :
          Real.exp L₀ * (μ (S_emp hn ⁻¹' (C \ T))).toReal ≤
            Real.exp (discountPartialSum φ k n * Real.log (2 * M)) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
        exact h1
      have hmul_inv := mul_le_mul_of_nonneg_left hreal_prod (Real.exp_pos (-L₀)).le
      have hcancel : Real.exp (-L₀) * Real.exp L₀ = 1 := by rw [← Real.exp_add]; simp
      have hlhs : Real.exp (-L₀) * (Real.exp L₀ * (μ (S_emp hn ⁻¹' (C \ T))).toReal) =
          (μ (S_emp hn ⁻¹' (C \ T))).toReal := by rw [← mul_assoc, hcancel, one_mul]
      have hrhs : Real.exp (-L₀) * Real.exp (discountPartialSum φ k n * Real.log (2 * M)) =
          Real.exp (-discountPartialSum φ k n * (q + 1)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [L₀]
        ring
      linarith
    obtain ⟨N₁, hN₁_ge, hN₁_bd⟩ := hCT_bound
    have htend2 := (hφ.tendsto_partialSum_atTop k).atTop_mul_const (by linarith : 0 < (q + 1) - κ)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend2 (Filter.mem_atTop (Real.log 2)))
    refine ⟨max N₁ N₂, le_trans hN₁_ge (le_max_left _ _), fun {n} hn hNn ↦ ?_⟩
    let Q := (discountedEmpiricalLaw P hφ k hn x (AdmissibleStrategy.ofStationary u hu) :
      Measure (ProbabilityMeasure E))
    have hC_sub : C ⊆ (C ∩ T) ∪ (C \ T) := fun ζ hζ ↦ by
      by_cases hζT : ζ ∈ T
      · exact Or.inl ⟨hζ, hζT⟩
      · exact Or.inr ⟨hζ, hζT⟩
    have hQ_union : (Q C).toReal ≤ (Q (C ∩ T)).toReal + (Q (C \ T)).toReal := by
      have h1 : Q C ≤ Q (C ∩ T) + Q (C \ T) := (measure_mono hC_sub).trans (measure_union_le _ _)
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    have hlog2 : Real.log 2 ≤ discountPartialSum φ k n * ((q + 1) - κ) :=
      hN₂ n ((le_max_right N₁ N₂).trans hNn)
    have hexp_tail_half : Real.exp (-discountPartialSum φ k n * (q + 1)) ≤
        (1 / 2) * Real.exp (-discountPartialSum φ k n * κ) := by
      have h1 : (2 : ℝ) ≤ Real.exp (discountPartialSum φ k n * ((q + 1) - κ)) := by
        calc
          (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (discountPartialSum φ k n * ((q + 1) - κ)) := Real.exp_le_exp.mpr hlog2
      have hmul := mul_le_mul_of_nonneg_right h1
        (Real.exp_pos (-discountPartialSum φ k n * (q + 1))).le
      have heq_rhs : Real.exp (discountPartialSum φ k n * ((q + 1) - κ)) *
          Real.exp (-discountPartialSum φ k n * (q + 1)) =
          Real.exp (-discountPartialSum φ k n * κ) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    linarith [hQ_union, hN₁_bd hn ((le_max_left N₁ N₂).trans hNn),
      (htail_bound hn).trans hexp_tail_half]

end ClosedUpperBound

end Papers.arxiv_2306_14224
