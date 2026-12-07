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
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.MedianReduction
import Papers.arxiv_2310_13668.RealLineMedian

/-!
# Variance Inequality for Fréchet Medians Under Geodesic Concentration

Formalization of Theorem `thm:median:geodesic` (Section 6.4, `sec_varineq_hadamard_median.tex`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Geodesic concentration variance inequality (`thm:median:geodesic`) -/

private lemma integrable_indicator_real_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) (c : ℝ) :
    Integrable (S.indicator fun _ ↦ c) P :=
  (integrable_const c).indicator hS

private lemma integral_indicator_real_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) (c : ℝ) :
    ∫ ω, S.indicator (fun _ ↦ c) ω ∂P = c * P.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integrable_indicator_Ioc_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable ({ω | X ω ∈ Ioc 0 t}.indicator (fun ω ↦ t - X ω)) P := by
  refine Integrable.of_bound
    ((measurable_const.sub hX).indicator (hX measurableSet_Ioc)).aestronglyMeasurable
    t (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : X ω ∈ Ioc 0 t
  · rw [indicator_of_mem (show ω ∈ {ω | X ω ∈ Ioc 0 t} from hω), abs_of_nonneg (sub_nonneg.2 hω.2)]
    linarith [hω.1]
  · rw [indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ioc 0 t} from hω), abs_zero]
    exact ht

private lemma integrable_real_abs_sub_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ |X ω - t| - |X ω|) P := by
  simpa only [Real.dist_eq, sub_zero] using integrable_dist_sub hX t 0

section HadamardGeodesicMedian

/-- Closedness of the image of a closed interval under a unit-speed geodesic in a metric
space. -/
lemma isClosed_image_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hI_cl : IsClosed I) (hγ : IsUnitSpeedGeodesicOn γ I) :
    IsClosed (γ '' I) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  choose s hsI hsu using hu
  have hu_cauchy : CauchySeq u := hlim.cauchySeq
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, ← (isUnitSpeedGeodesicOn_iff.1 hγ).2 (s m) (hsI m) (s n) (hsI n),
      hsu m, hsu n]
    exact hN m hm n hn
  obtain ⟨t₀, ht₀_lim⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  have ht₀_mem : t₀ ∈ I := hI_cl.mem_of_tendsto ht₀_lim (Eventually.of_forall hsI)
  have hcont : ContinuousWithinAt γ I t₀ := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb ↦ ?_).continuousOn t₀ ht₀_mem
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact ((isUnitSpeedGeodesicOn_iff.1 hγ).2 a ha b hb).le
  have hlim' : Tendsto (fun n ↦ γ (s n)) atTop (𝓝 (γ t₀)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht₀_lim, Eventually.of_forall hsI⟩)
  have hlim'' : Tendsto u atTop (𝓝 (γ t₀)) := hlim'.congr fun n ↦ hsu n
  exact ⟨t₀, ht₀_mem, tendsto_nhds_unique hlim'' hlim⟩

/-- Geodesic convexity of the image of any convex interval under a unit-speed geodesic in a
CAT(0) metric space. -/
lemma isGeodesicallyConvexSet_image_of_isUnitSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) :
    IsGeodesicallyConvexSet (γ '' I) := by
  rw [isGeodesicallyConvexSet_iff_isGeodesicallyConvex, Metric.isGeodesicallyConvex_iff]
  rintro η _ _ hη ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩ t ht
  let σ : ℝ → Q := fun r ↦ γ ((1 - r) * s + r * u)
  have hσ : TauCeti.IsGeodesicSegment σ (γ s) (γ u) := by
    refine ⟨by simp [σ], by simp [σ], fun a ha b hb ↦ ?_⟩
    have haI : (1 - a) * s + a * u ∈ I :=
      (isUnitSpeedGeodesicOn_iff.1 hγ).1 hs hu (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)
    have hbI : (1 - b) * s + b * u ∈ I :=
      (isUnitSpeedGeodesicOn_iff.1 hγ).1 hs hu (sub_nonneg.2 hb.2) hb.1 (sub_add_cancel 1 b)
    rw [show σ a = γ ((1 - a) * s + a * u) from rfl,
      show σ b = γ ((1 - b) * s + b * u) from rfl,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ haI _ hbI,
      (isUnitSpeedGeodesicOn_iff.1 hγ).2 s hs u hu]
    rw [show (1 - a) * s + a * u - ((1 - b) * s + b * u) = (a - b) * -(s - u) by ring,
      abs_mul, abs_neg]
  rw [hη.eqOn hσ ht]
  exact ⟨(1 - t) * s + t * u,
    (isUnitSpeedGeodesicOn_iff.1 hγ).1 hs hu (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), rfl⟩

/-- Reparametrization of a closed unit-speed geodesic `(γ₀, I₀)` to place `m` at `0` and `p` at
some `s ≥ 0` in `I`, together with an explicit continuous left-inverse `γInv : Q → ℝ`. -/
private lemma exists_unitSpeed_reparam_and_coord {Q : Type*} [MetricSpace Q]
    {γ₀ : ℝ → Q} {I₀ : Set ℝ} (hI₀_cl : IsClosed I₀) (hγ₀ : IsUnitSpeedGeodesicOn γ₀ I₀)
    {m p : Q} (hm : m ∈ γ₀ '' I₀) (hp : p ∈ γ₀ '' I₀) :
    ∃ (γ : ℝ → Q) (I : Set ℝ) (γInv : Q → ℝ),
      IsUnitSpeedGeodesicOn γ I ∧ IsClosed I ∧ γ '' I = γ₀ '' I₀ ∧
      (0 : ℝ) ∈ I ∧ γ 0 = m ∧ (∃ s ∈ I, 0 ≤ s ∧ γ s = p) ∧
      Continuous γInv ∧ ∀ t ∈ I, γInv (γ t) = t := by
  classical
  obtain ⟨tm, htm, rfl⟩ := hm
  obtain ⟨tp, htp, rfl⟩ := hp
  obtain ⟨γ, I, s, hγ, hI_cl, himg, h0, hγ0, hs, hs0, hγs⟩ :
      ∃ (γ : ℝ → Q) (I : Set ℝ) (s : ℝ),
        IsUnitSpeedGeodesicOn γ I ∧ IsClosed I ∧ γ '' I = γ₀ '' I₀ ∧
        (0 : ℝ) ∈ I ∧ γ 0 = γ₀ tm ∧ s ∈ I ∧ 0 ≤ s ∧ γ s = γ₀ tp := by
    by_cases hmp : tm ≤ tp
    · let φ : ℝ → ℝ := fun t ↦ tm + t
      let γ : ℝ → Q := fun t ↦ γ₀ (φ t)
      let I : Set ℝ := φ ⁻¹' I₀
      have hI_conv : Convex ℝ I := fun x hx y hy a b ha hb hab ↦ by
        change φ (a • x + b • y) ∈ I₀
        rw [show φ (a • x + b • y) = a • φ x + b • φ y by
          dsimp [φ]
          calc tm + (a * x + b * y) = (a + b) * tm + (a * x + b * y) := by rw [hab, one_mul]
            _ = a * (tm + x) + b * (tm + y) := by ring]
        exact (isUnitSpeedGeodesicOn_iff.1 hγ₀).1 hx hy ha hb hab
      have hγ : IsUnitSpeedGeodesicOn γ I := by
        rw [isUnitSpeedGeodesicOn_iff]
        refine ⟨hI_conv, fun u hu v hv ↦ ?_⟩
        simpa [γ, φ, add_sub_add_left_eq_sub] using (isUnitSpeedGeodesicOn_iff.1 hγ₀).2 _ hu _ hv
      have hI_cl : IsClosed I := hI₀_cl.preimage (continuous_const.add continuous_id)
      have himg : γ '' I = γ₀ '' I₀ := by
        ext y; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨φ t, ht, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u - tm, by simpa [I, φ] using hu, by simp [γ, φ]⟩
      refine ⟨γ, I, tp - tm, hγ, hI_cl, himg, by simpa [I, φ] using htm, by simp [γ, φ],
        by simpa [I, φ] using htp, sub_nonneg.2 hmp, by simp [γ, φ]⟩
    · have hpm : tp ≤ tm := le_of_not_ge hmp
      let φ : ℝ → ℝ := fun t ↦ tm - t
      let γ : ℝ → Q := fun t ↦ γ₀ (φ t)
      let I : Set ℝ := φ ⁻¹' I₀
      have hI_conv : Convex ℝ I := fun x hx y hy a b ha hb hab ↦ by
        change φ (a • x + b • y) ∈ I₀
        rw [show φ (a • x + b • y) = a • φ x + b • φ y by
          dsimp [φ]
          calc tm - (a * x + b * y) = (a + b) * tm - (a * x + b * y) := by rw [hab, one_mul]
            _ = a * (tm - x) + b * (tm - y) := by ring]
        exact (isUnitSpeedGeodesicOn_iff.1 hγ₀).1 hx hy ha hb hab
      have hγ : IsUnitSpeedGeodesicOn γ I := by
        rw [isUnitSpeedGeodesicOn_iff]
        refine ⟨hI_conv, fun u hu v hv ↦ ?_⟩
        rw [show γ u = γ₀ (tm - u) from rfl, show γ v = γ₀ (tm - v) from rfl,
          (isUnitSpeedGeodesicOn_iff.1 hγ₀).2 _ hu _ hv,
          show (tm - u) - (tm - v) = -(u - v) by ring, abs_neg]
      have hI_cl : IsClosed I := hI₀_cl.preimage (continuous_const.sub continuous_id)
      have himg : γ '' I = γ₀ '' I₀ := by
        ext y; constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨φ t, ht, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨tm - u, by simpa [I, φ] using hu, by simp [γ, φ]⟩
      refine ⟨γ, I, tm - tp, hγ, hI_cl, himg, by simpa [I, φ] using htm, by simp [γ, φ],
        by simpa [I, φ] using htp, sub_nonneg.2 hpm, by simp [γ, φ]⟩
  by_cases hnt : ∃ t₁ ∈ I, t₁ ≠ 0
  · obtain ⟨t₁, ht₁, ht₁_ne⟩ := hnt
    let γInv : Q → ℝ := fun y ↦ (dist y (γ 0) ^ 2 - dist y (γ t₁) ^ 2 + t₁ ^ 2) / (2 * t₁)
    have hcont : Continuous γInv := by
      dsimp [γInv]
      exact ((((continuous_id.dist continuous_const).pow 2).sub
        ((continuous_id.dist continuous_const).pow 2)).add continuous_const).div_const _
    have hinv : ∀ t ∈ I, γInv (γ t) = t := fun t ht ↦ by
      dsimp [γInv]
      have hd0 : dist (γ t) (γ 0) = |t| := by
        simpa [sub_zero] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht 0 h0
      have hd1 : dist (γ t) (γ t₁) = |t - t₁| := (isUnitSpeedGeodesicOn_iff.1 hγ).2 t ht t₁ ht₁
      rw [hd0, hd1, sq_abs, sq_abs]
      field_simp [ht₁_ne]
      ring
    exact ⟨γ, I, γInv, hγ, hI_cl, himg, h0, hγ0, ⟨s, hs, hs0, hγs⟩, hcont, hinv⟩
  · push Not at hnt
    refine ⟨γ, I, fun _ ↦ 0, hγ, hI_cl, himg, h0, hγ0, ⟨s, hs, hs0, hγs⟩, continuous_const,
      fun t ht ↦ (hnt t ht).symm⟩

private lemma real_coord_isTransformedFrechetMean_zero {Ω Q : Type*} [MeasurableSpace Ω]
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Q} (hY : Measurable Y) {γ : ℝ → Q} {I : Set ℝ} (hI_cl : IsClosed I)
    (h0 : (0 : ℝ) ∈ I) (hγ : IsUnitSpeedGeodesicOn γ I) {o m : Q} (hγ0 : γ 0 = m)
    (hm : IsTransformedFrechetMean id P Y o m) (hae : ∀ᵐ ω ∂P, Y ω ∈ γ '' I)
    {γInv : Q → ℝ} (hinv_meas : Measurable γInv) (hinv : ∀ t ∈ I, γInv (γ t) = t) :
    IsTransformedFrechetMean id P (fun ω ↦ γInv (Y ω)) 0 0 := by
  let X : Ω → ℝ := fun ω ↦ γInv (Y ω)
  have hX : Measurable X := hinv_meas.comp hY
  have hae_X : ∀ᵐ ω ∂P, X ω ∈ I ∧ γ (X ω) = Y ω := ae_iff.2 (by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    rintro ⟨t, ht, hyt⟩
    exact hω ⟨by simpa [X, ← hyt, hinv t ht] using ht, by simp [X, ← hyt, hinv t ht]⟩)
  have hint_Y (z : Q) : Integrable (fun ω ↦ id (dist (Y ω) z) - id (dist (Y ω) o)) P :=
    integrable_dist_sub hY z o
  have hm_ge (z : Q) : 0 ≤ varFunctional id P Y m z :=
    (isTransformedFrechetMean_iff_zero_le hint_Y).1 hm z
  rw [isTransformedFrechetMean_iff]
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · simpa only [id_eq, Real.dist_eq, sub_zero] using integrable_real_abs_sub_abs hX q
  · rw [show varFunctional id P X 0 0 = 0 by simp [varFunctional_def]]
    by_cases hqI : q ∈ I
    · have hae_eq : (fun ω ↦ id (dist (X ω) q) - id (dist (X ω) 0)) =ᵐ[P]
          fun ω ↦ id (dist (Y ω) (γ q)) - id (dist (Y ω) m) := by
        filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
        simp only [id_eq, Real.dist_eq, sub_zero]
        rw [← hγX, ← hγ0, (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω q hqI,
          (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0, sub_zero]
      rw [varFunctional_def, integral_congr_ae hae_eq]
      simpa only [varFunctional_def] using hm_ge (γ q)
    · rcases lt_trichotomy q 0 with hq | rfl | hq
      · have hI_bdd : BddBelow I := ⟨q, fun u hu ↦ by
          by_contra! huq
          exact hqI ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out hu h0 ⟨huq.le, hq.le⟩)⟩
        set a₀ := sInf I
        have ha₀_mem : a₀ ∈ I := hI_cl.csInf_mem ⟨0, h0⟩ hI_bdd
        have hqa₀ : q < a₀ := lt_of_le_of_ne (le_csInf ⟨0, h0⟩ fun u hu ↦ by
          by_contra! huq
          exact hqI ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out hu h0 ⟨huq.le, hq.le⟩))
          fun heq ↦ hqI (heq ▸ ha₀_mem)
        have hae_eq : (fun ω ↦ id (dist (X ω) q) - id (dist (X ω) 0)) =ᵐ[P]
            fun ω ↦ (a₀ - q) + (dist (Y ω) (γ a₀) - dist (Y ω) m) := by
          filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
          have hau : a₀ ≤ X ω := csInf_le hI_bdd hXω
          simp only [id_eq, Real.dist_eq, sub_zero]
          rw [← hγX, ← hγ0, (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω a₀ ha₀_mem,
            (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0, sub_zero,
            abs_of_pos (sub_pos.2 (hqa₀.trans_le hau)),
            abs_of_nonneg (sub_nonneg.2 hau)]
          ring
        rw [varFunctional_def, integral_congr_ae hae_eq,
          integral_add (integrable_const _) (integrable_dist_sub hY (γ a₀) m)]
        have hc : ∫ _ : Ω, (a₀ - q) ∂P = a₀ - q := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [hc]
        exact add_nonneg (sub_pos.2 hqa₀).le (by
          simpa only [varFunctional_def, id_eq] using hm_ge (γ a₀))
      · exact absurd h0 hqI
      · have hI_bdd : BddAbove I := ⟨q, fun u hu ↦ by
          by_contra! hqu
          exact hqI ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out h0 hu ⟨hq.le, hqu.le⟩)⟩
        set b₀ := sSup I
        have hb₀_mem : b₀ ∈ I := hI_cl.csSup_mem ⟨0, h0⟩ hI_bdd
        have hb₀q : b₀ < q := lt_of_le_of_ne (csSup_le ⟨0, h0⟩ fun u hu ↦ by
          by_contra! hqu
          exact hqI ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out h0 hu ⟨hq.le, hqu.le⟩))
          fun heq ↦ hqI (heq.symm ▸ hb₀_mem)
        have hae_eq : (fun ω ↦ id (dist (X ω) q) - id (dist (X ω) 0)) =ᵐ[P]
            fun ω ↦ (q - b₀) + (dist (Y ω) (γ b₀) - dist (Y ω) m) := by
          filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
          have hub : X ω ≤ b₀ := le_csSup hI_bdd hXω
          simp only [id_eq, Real.dist_eq, sub_zero]
          rw [← hγX, ← hγ0, (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω b₀ hb₀_mem,
            (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0, sub_zero,
            abs_of_neg (sub_neg.2 (hub.trans_lt hb₀q)),
            abs_of_nonpos (sub_nonpos.2 hub)]
          ring
        rw [varFunctional_def, integral_congr_ae hae_eq,
          integral_add (integrable_const _) (integrable_dist_sub hY (γ b₀) m)]
        have hc : ∫ _ : Ω, (q - b₀) ∂P = q - b₀ := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [hc]
        exact add_nonneg (sub_pos.2 hb₀q).le (by
          simpa only [varFunctional_def, id_eq] using hm_ge (γ b₀))

private lemma sqrt_sq_add_sq_sub_ge_max {a h : ℝ} :
    max 0 (h - a) ≤ Real.sqrt (a ^ 2 + h ^ 2) - a := by
  refine max_le ?_ ?_
  · rw [sub_nonneg]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg h))
  · rw [sub_le_sub_iff_right]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg a))

private lemma median_geodesic_pointwise_comb {s h x : ℝ} (hh : 0 ≤ h) :
    ({x' : ℝ | x' ∈ Ioc 0 (s + h)}.indicator (fun u ↦ h + s - |u|) x) ≤
      (if x ≠ 0 then max 0 (h - |x - s|) else 0) +
        ({x' : ℝ | x' ∈ Ioc 0 s}.indicator (fun u ↦ 2 * (s - u)) x) := by
  by_cases hle0 : x ≤ 0
  · have h1 : x ∉ {x' : ℝ | x' ∈ Ioc 0 (s + h)} := fun h' ↦ not_le.2 h'.1 hle0
    have h2 : x ∉ {x' : ℝ | x' ∈ Ioc 0 s} := fun h' ↦ not_le.2 h'.1 hle0
    rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · have hx_pos : 0 < x := lt_of_not_ge hle0
    have hne : x ≠ 0 := hx_pos.ne'
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rcases le_or_gt x s with hxs | hsx
    · have hi1 : x ∈ {x' : ℝ | x' ∈ Ioc 0 (s + h)} :=
        ⟨hx_pos, hxs.trans (le_add_of_nonneg_right hh)⟩
      have hi2 : x ∈ {x' : ℝ | x' ∈ Ioc 0 s} := ⟨hx_pos, hxs⟩
      rw [indicator_of_mem hi1, indicator_of_mem hi2, abs_of_pos hx_pos,
        abs_of_nonpos (sub_nonpos.2 hxs), neg_sub]
      linarith [le_max_right (0 : ℝ) (h - (s - x))]
    · have hi2 : x ∉ {x' : ℝ | x' ∈ Ioc 0 s} := fun h' ↦ not_le.2 hsx h'.2
      rw [indicator_of_notMem hi2, add_zero]
      rcases le_or_gt x (s + h) with hxsh | hshx
      · have hi1 : x ∈ {x' : ℝ | x' ∈ Ioc 0 (s + h)} := ⟨hx_pos, hxsh⟩
        rw [indicator_of_mem hi1, abs_of_pos hx_pos, abs_of_pos (sub_pos.2 hsx)]
        linarith [le_max_right (0 : ℝ) (h - (x - s))]
      · have hi1 : x ∉ {x' : ℝ | x' ∈ Ioc 0 (s + h)} := fun h' ↦ not_le.2 hshx h'.2
        rw [indicator_of_notMem hi1]
        exact le_max_left (0 : ℝ) (h - |x - s|)

/-- Normalized form of `thm:median:geodesic`: when a Hadamard-valued random variable $Y$ is
concentrated on a closed unit-speed geodesic $(\gamma, I)$ with $0 \in I$, $\gamma(0) = m \in M$,
$p = \gamma(s)$ ($s \in I, s \ge 0$) the nearest-point projection of $q$ onto $\gamma(I)$, and
$\gamma_{\mathrm{inv}} : Q \to \mathbb{R}$ is any measurable inverse on $\gamma(I)$, the
variance functional satisfies eq. (934). -/
theorem median_geodesic_bound_of_normalized {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q]
    [CompleteSpace Q] [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {γ : ℝ → Q} {I : Set ℝ} (hI_cl : IsClosed I) (h0 : (0 : ℝ) ∈ I)
    (hγ : IsUnitSpeedGeodesicOn γ I) (hsupp : (P.map Y).real (γ '' I) = 1)
    {o m q p : Q} (hγ0 : γ 0 = m) (hm : IsTransformedFrechetMean id P Y o m)
    (hp_mem : p ∈ γ '' I) (hp_min : ∀ z ∈ γ '' I, dist q p ≤ dist q z)
    {s : ℝ} (hsI : s ∈ I) (hs0 : 0 ≤ s) (hγs : γ s = p)
    {γInv : Q → ℝ} (hinv_meas : Measurable γInv) (hinv : ∀ t ∈ I, γInv (γ t) = t) :
    let X := fun ω ↦ γInv (Y ω)
    let am := P.real {ω | X ω < 0}
    let a₀ := P.real {ω | Y ω = m}
    let ap := P.real {ω | 0 < X ω}
    dist q m * a₀ + dist p m * (am - ap) +
        ∫ ω, {ω | X ω ∈ Ioc 0 (dist q p + dist p m)}.indicator
          (fun ω' ↦ dist q p + dist p m - dist (Y ω') m) ω ∂P ≤
      varFunctional id P Y m q := by
  intro X am a₀ ap
  have hImg_cl : IsClosed (γ '' I) := isClosed_image_of_isUnitSpeedGeodesicOn hI_cl hγ
  have hImg_ne : (γ '' I).Nonempty := ⟨m, 0, h0, hγ0⟩
  have hImg_gc : Metric.IsGeodesicallyConvex (γ '' I) :=
    isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1
      (isGeodesicallyConvexSet_image_of_isUnitSpeedGeodesicOn hγ)
  have hp_eq : p = Metric.catZeroProj hImg_ne hImg_cl.isComplete hImg_gc q :=
    Metric.eq_catZeroProj_of_dist_le hImg_ne hImg_cl.isComplete hImg_gc hp_mem hp_min
  have hae_Y : ∀ᵐ ω ∂P, Y ω ∈ γ '' I := by
    have hmeas_img : MeasurableSet (γ '' I) := hImg_cl.measurableSet
    have hcompl : P (Y ⁻¹' (γ '' I))ᶜ = 0 := by
      have hcr : P.real (Y ⁻¹' (γ '' I))ᶜ = 0 := by
        rw [measureReal_compl (hY hmeas_img), probReal_univ]
        rw [Measure.real_def, Measure.map_apply hY hmeas_img] at hsupp
        rw [Measure.real_def, hsupp, sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).1 hcr
    exact ae_iff.2 hcompl
  have hX : Measurable X := hinv_meas.comp hY
  have hae_X : ∀ᵐ ω ∂P, X ω ∈ I ∧ γ (X ω) = Y ω := ae_iff.2 (by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_Y)
    rintro ⟨t, ht, hyt⟩
    exact hω ⟨by simpa [X, ← hyt, hinv t ht] using ht, by simp [X, ← hyt, hinv t ht]⟩)
  have hX_med : IsTransformedFrechetMean id P X 0 0 :=
    real_coord_isTransformedFrechetMean_zero hY hI_cl h0 hγ hγ0 hm hae_Y hinv_meas hinv
  have hs_dist : dist p m = s := by
    rw [← hγs, ← hγ0, (isUnitSpeedGeodesicOn_iff.1 hγ).2 s hsI 0 h0, sub_zero, abs_of_nonneg hs0]
  have ha₀_eq : P.real {ω | X ω = 0} = a₀ := by
    refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_X)
      rintro ⟨-, hγX⟩
      exact hω.2 (show Y ω = m by rw [← hγX, show X ω = 0 from hω.1, hγ0])
    · refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_X)
      rintro ⟨-, hγX⟩
      exact hω.2 (by
        have hY_eq : Y ω = γ 0 := hω.1.trans hγ0.symm
        dsimp [X]; rw [hY_eq, hinv 0 h0])
  let S_eq : Set Ω := {ω | Y ω = m}
  let S_ne : Set Ω := {ω | Y ω ≠ m}
  have hS_eq : MeasurableSet S_eq := hY (measurableSet_singleton m)
  have hS_ne : MeasurableSet S_ne := hS_eq.compl
  have hi_eq : Integrable (S_eq.indicator fun _ ↦ dist q m) P :=
    integrable_indicator_real_const hS_eq (dist q m)
  have hi_qp : Integrable (S_ne.indicator fun ω ↦ dist (Y ω) q - dist (Y ω) p) P :=
    (integrable_dist_sub hY q p).indicator hS_ne
  have hi_pm : Integrable (S_ne.indicator fun ω ↦ dist (Y ω) p - dist (Y ω) m) P :=
    (integrable_dist_sub hY p m).indicator hS_ne
  have hsplit_pt : ∀ ω, id (dist (Y ω) q) - id (dist (Y ω) m) =
      S_eq.indicator (fun _ ↦ dist q m) ω +
        S_ne.indicator (fun ω' ↦ dist (Y ω') q - dist (Y ω') p) ω +
        S_ne.indicator (fun ω' ↦ dist (Y ω') p - dist (Y ω') m) ω := fun ω ↦ by
    simp only [id_eq]
    by_cases hω : Y ω = m
    · have hn : ω ∉ S_ne := not_not.2 hω
      simp only [indicator_of_mem (show ω ∈ S_eq from hω), indicator_of_notMem hn,
        add_zero, hω, dist_self, sub_zero, dist_comm m q]
    · have hn : ω ∉ S_eq := hω
      simp only [indicator_of_mem (show ω ∈ S_ne from hω), indicator_of_notMem hn, zero_add]
      ring
  have hsplit_var : varFunctional id P Y m q =
      dist q m * a₀ +
        ∫ ω, S_ne.indicator (fun ω' ↦ dist (Y ω') q - dist (Y ω') p) ω ∂P +
        ∫ ω, S_ne.indicator (fun ω' ↦ dist (Y ω') p - dist (Y ω') m) ω ∂P := by
    have hi_12 : Integrable (fun ω ↦ S_eq.indicator (fun _ ↦ dist q m) ω +
        S_ne.indicator (fun ω' ↦ dist (Y ω') q - dist (Y ω') p) ω) P := hi_eq.add hi_qp
    have heq_fn : (fun ω ↦ id (dist (Y ω) q) - id (dist (Y ω) m)) =
        fun ω ↦ (S_eq.indicator (fun _ ↦ dist q m) ω +
          S_ne.indicator (fun ω' ↦ dist (Y ω') q - dist (Y ω') p) ω) +
          S_ne.indicator (fun ω' ↦ dist (Y ω') p - dist (Y ω') m) ω := funext hsplit_pt
    rw [varFunctional_def, heq_fn, integral_add hi_12 hi_pm,
      integral_add hi_eq hi_qp, integral_indicator_real_const hS_eq (dist q m)]
  have hterm3 : ∫ ω, S_ne.indicator (fun ω' ↦ dist (Y ω') p - dist (Y ω') m) ω ∂P =
      dist p m * (am - ap) +
        2 * ∫ ω, {ω | X ω ∈ Ioc 0 s}.indicator (fun ω' ↦ s - X ω') ω ∂P := by
    have hae_pm : S_ne.indicator (fun ω' ↦ dist (Y ω') p - dist (Y ω') m) =ᵐ[P]
        fun ω ↦ (|X ω - s| - |X ω|) - {ω | X ω = 0}.indicator (fun _ ↦ |s|) ω := by
      filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
      have hd1 : dist (Y ω) p = |X ω - s| := by
        rw [← hγX, ← hγs]; exact (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω s hsI
      have hd2 : dist (Y ω) m = |X ω| := by
        rw [← hγX, ← hγ0]
        simpa [sub_zero] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0
      by_cases hx0 : X ω = 0
      · have hym : Y ω = m := by rw [← hγX, hx0, hγ0]
        simp [S_ne, hym, hx0]
      · have hym : Y ω ≠ m := fun h ↦ hx0 (by simp [X, h, ← hγ0, hinv 0 h0])
        simp [S_ne, hym, hx0, hd1, hd2]
    have hX0_meas : MeasurableSet {ω | X ω = 0} := hX (measurableSet_singleton 0)
    have hi_x₀ : Integrable ({ω | X ω = 0}.indicator fun _ ↦ |s|) P :=
      integrable_indicator_real_const hX0_meas |s|
    rw [integral_congr_ae hae_pm, integral_sub (integrable_real_abs_sub_abs hX s) hi_x₀,
      integral_indicator_real_const hX0_meas |s|, ha₀_eq]
    have hreal_id := real_median_varFunctional_identity (P := P) hX s
    simp only [hs0, ↓reduceIte] at hreal_id
    have hvar_eq : ∫ ω, (|X ω - s| - |X ω|) ∂P = varFunctional id P X 0 s := by
      simp [varFunctional_def, Real.dist_eq]
    rw [hvar_eq, hs_dist]
    dsimp only [am, ap]
    rw [← ha₀_eq]
    linarith [hreal_id]
  let L2 : Ω → ℝ := fun ω ↦ if X ω ≠ 0 then max 0 (dist q p - |X ω - s|) else 0
  have hL2_meas : Measurable L2 := by
    have hne : MeasurableSet {ω | X ω ≠ 0} := (hX (measurableSet_singleton 0)).compl
    have hf : Measurable (fun ω ↦ max 0 (dist q p - |X ω - s|)) :=
      measurable_const.max (measurable_const.sub (continuous_abs.measurable.comp
        (hX.sub measurable_const)))
    simpa only [L2, mem_ofPred_eq, ne_eq] using hf.ite hne measurable_const
  have hi_L2 : Integrable L2 P := by
    refine Integrable.of_bound hL2_meas.aestronglyMeasurable (dist q p) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp [L2]
    by_cases h : X ω = 0
    · simp only [h, not_true_eq_false, ↓reduceIte, abs_zero]
      exact dist_nonneg
    · simp only [h, not_false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
      exact max_le dist_nonneg (sub_le_self (dist q p) (abs_nonneg _))
  have hterm2 :
      ∫ ω, L2 ω ∂P ≤ ∫ ω, S_ne.indicator (fun ω' ↦ dist (Y ω') q - dist (Y ω') p) ω ∂P := by
    refine integral_mono_ae hi_L2 hi_qp ?_
    filter_upwards [hae_Y, hae_X] with ω hyI ⟨hXω, hγX⟩
    have hcat := Metric.dist_catZeroProj_sq_add_dist_sq_le hImg_ne hImg_cl.isComplete hImg_gc q hyI
    rw [← hp_eq, dist_comm q (Y ω), dist_comm p (Y ω)] at hcat
    have hsqrt : Real.sqrt (dist (Y ω) p ^ 2 + dist q p ^ 2) ≤ dist (Y ω) q :=
      Real.sqrt_le_iff.2 ⟨dist_nonneg, (add_comm _ _).le.trans hcat⟩
    have hmax :=
      sqrt_sq_add_sq_sub_ge_max.trans (sub_le_sub_right hsqrt _)
    have hd_yp : dist (Y ω) p = |X ω - s| := by
      rw [← hγX, ← hγs]; exact (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω s hsI
    by_cases hx0 : X ω = 0
    · have hym : Y ω = m := by rw [← hγX, hx0, hγ0]
      simp [L2, S_ne, hx0, hym]
    · have hym : Y ω ≠ m := fun h ↦ hx0 (by simp [X, h, ← hγ0, hinv 0 h0])
      simpa [L2, S_ne, hx0, hym, hd_yp] using hmax
  let R_rhs : Ω → ℝ := fun ω ↦
    {ω | X ω ∈ Ioc 0 (dist q p + dist p m)}.indicator
      (fun ω' ↦ dist q p + dist p m - dist (Y ω') m) ω
  have hR_meas : MeasurableSet {ω | X ω ∈ Ioc 0 (dist q p + dist p m)} :=
    hX measurableSet_Ioc
  have hi_R_rhs : Integrable R_rhs P := by
    refine Integrable.of_bound
      ((measurable_const.sub ((continuous_id.dist continuous_const).measurable.comp hY)).indicator
        hR_meas).aestronglyMeasurable
      (dist q p + dist p m + 1) ?_
    filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
    have hd_ym : dist (Y ω) m = |X ω| := by
      rw [← hγX, ← hγ0]
      simpa [sub_zero] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0
    rw [Real.norm_eq_abs]
    dsimp [R_rhs]
    by_cases hω : X ω ∈ Ioc 0 (dist q p + dist p m)
    · rw [indicator_of_mem (show ω ∈ {ω | X ω ∈ Ioc 0 (dist q p + dist p m)} from hω), hd_ym,
        abs_of_pos hω.1, abs_le]
      exact ⟨by linarith [hω.2, dist_nonneg (x := q) (y := p), dist_nonneg (x := p) (y := m)],
        by linarith [hω.1]⟩
    · rw [indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ioc 0 (dist q p + dist p m)} from hω),
        abs_zero]
      positivity
  have hcomb_ae : ∀ᵐ ω ∂P, R_rhs ω ≤
      L2 ω + 2 * {ω | X ω ∈ Ioc 0 s}.indicator (fun ω' ↦ s - X ω') ω := by
    filter_upwards [hae_X] with ω ⟨hXω, hγX⟩
    have hd_ym : dist (Y ω) m = |X ω| := by
      rw [← hγX, ← hγ0]
      simpa [sub_zero] using (isUnitSpeedGeodesicOn_iff.1 hγ).2 _ hXω 0 h0
    have hpt := median_geodesic_pointwise_comb (s := s) (x := X ω) (dist_nonneg (x := q) (y := p))
    dsimp [R_rhs, L2]
    rw [hs_dist]
    simp only [indicator_apply, mem_ofPred_eq] at hpt ⊢
    have hadd : Ioc (0 : ℝ) (dist q p + s) = Ioc 0 (s + dist q p) := by rw [add_comm]
    rw [hd_ym]
    simp only [hadd]
    simp only [ne_eq] at hpt
    by_cases h1 : X ω ∈ Ioc 0 (s + dist q p) <;> by_cases h2 : X ω ∈ Ioc 0 s <;>
      simp only [h1, h2, ↓reduceIte] at hpt ⊢ <;> linarith
  have hi_s : Integrable (fun ω ↦ {ω | X ω ∈ Ioc 0 s}.indicator (fun ω' ↦ s - X ω') ω) P :=
    integrable_indicator_Ioc_sub hX hs0
  have hcomb_int := integral_mono_ae hi_R_rhs (hi_L2.add (hi_s.const_mul 2)) hcomb_ae
  change ∫ ω, R_rhs ω ∂P ≤
    ∫ ω, L2 ω + 2 * {ω | X ω ∈ Ioc 0 s}.indicator (fun ω' ↦ s - X ω') ω ∂P at hcomb_int
  rw [integral_add hi_L2 (hi_s.const_mul 2), integral_const_mul] at hcomb_int
  linarith

/-- Theorem `thm:median:geodesic` (`sec_varineq_hadamard_median.tex:920-937`): if $Y$ is
concentrated on a closed unit-speed geodesic $(\gamma_0, I_0)$ in a Hadamard space, $m \in M$ is
a Fréchet median, and $q \in \mathcal{Q}$, then the nearest-point projection $p$ of $q$ onto
$\gamma_0(I_0)$ exists uniquely and there exist an orientation-preserving/reversing unit-speed
reparametrization $(\gamma, I)$ with $\gamma(0) = m$, $\gamma^{-1}(p) \ge 0$ and a continuous
inverse coordinate $\gamma_{\mathrm{inv}}$ satisfying the geodesic median variance inequality. -/
theorem median_geodesic_bound {Ω Q : Type*} [MeasurableSpace Ω] [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Q} (hY : Measurable Y)
    {γ₀ : ℝ → Q} {I₀ : Set ℝ} (hI₀_ne : I₀.Nonempty) (hI₀_cl : IsClosed I₀)
    (hγ₀ : IsUnitSpeedGeodesicOn γ₀ I₀) (hsupp : (P.map Y).real (γ₀ '' I₀) = 1)
    {o m : Q} (hm : m ∈ frechetMedians P Y o) (q : Q) :
    m ∈ γ₀ '' I₀ ∧
      (∃! p : Q, p ∈ γ₀ '' I₀ ∧ ∀ z ∈ γ₀ '' I₀, dist q p ≤ dist q z) ∧
      ∃ (p : Q) (γ : ℝ → Q) (I : Set ℝ) (γInv : Q → ℝ),
        (p ∈ γ₀ '' I₀ ∧ ∀ z ∈ γ₀ '' I₀, dist q p ≤ dist q z) ∧
        IsUnitSpeedGeodesicOn γ I ∧ IsClosed I ∧ γ '' I = γ₀ '' I₀ ∧
        (0 : ℝ) ∈ I ∧ γ 0 = m ∧ (∃ s ∈ I, 0 ≤ s ∧ γ s = p) ∧
        Continuous γInv ∧ (∀ t ∈ I, γInv (γ t) = t) ∧
        let X := fun ω ↦ γInv (Y ω)
        let am := P.real {ω | X ω < 0}
        let a₀ := P.real {ω | Y ω = m}
        let ap := P.real {ω | 0 < X ω}
        dist q m * a₀ + dist p m * (am - ap) +
            ∫ ω, {ω | X ω ∈ Ioc 0 (dist q p + dist p m)}.indicator
              (fun ω' ↦ dist q p + dist p m - dist (Y ω') m) ω ∂P ≤
          varFunctional id P Y m q := by
  have hImg_cl : IsClosed (γ₀ '' I₀) := isClosed_image_of_isUnitSpeedGeodesicOn hI₀_cl hγ₀
  have hImg_conv : IsGeodesicallyConvexSet (γ₀ '' I₀) :=
    isGeodesicallyConvexSet_image_of_isUnitSpeedGeodesicOn hγ₀
  have hImg_gc : Metric.IsGeodesicallyConvex (γ₀ '' I₀) :=
    isGeodesicallyConvexSet_iff_isGeodesicallyConvex.1 hImg_conv
  obtain ⟨t₀, ht₀⟩ := hI₀_ne
  have hImg_ne : (γ₀ '' I₀).Nonempty := ⟨γ₀ t₀, t₀, ht₀, rfl⟩
  have hae_Y : ∀ᵐ ω ∂P, Y ω ∈ γ₀ '' I₀ := by
    have hmeas_img : MeasurableSet (γ₀ '' I₀) := hImg_cl.measurableSet
    have hcompl : P (Y ⁻¹' (γ₀ '' I₀))ᶜ = 0 := by
      have hcr : P.real (Y ⁻¹' (γ₀ '' I₀))ᶜ = 0 := by
        rw [measureReal_compl (hY hmeas_img), probReal_univ]
        rw [Measure.real_def, Measure.map_apply hY hmeas_img] at hsupp
        rw [Measure.real_def, hsupp, sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).1 hcr
    exact ae_iff.2 hcompl
  have hint_id : Integrable (fun ω ↦ tauDeriv id (dist (Y ω) o)) P := by
    have heq : (fun ω ↦ tauDeriv id (dist (Y ω) o)) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rcases (dist_nonneg (x := Y ω) (y := o)).eq_or_lt with h0 | hpos
      · rw [← h0, tauDeriv_zero]
        exact (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp)).limUnder_eq
      · rw [tauDeriv_of_pos hpos]; simp
    rw [heq]; exact integrable_const 1
  have hm_img : m ∈ γ₀ '' I₀ :=
    transformedFrechetMeans_subset_of_ae_mem hY isClassS0Plus_id hint_id hImg_cl hImg_conv hae_Y
      ((mem_frechetMedians_iff.trans mem_transformedFrechetMeans_iff.symm).1 hm)
  have hproj : ∃! p : Q, p ∈ γ₀ '' I₀ ∧ ∀ z ∈ γ₀ '' I₀, dist q p ≤ dist q z :=
    Metric.existsUnique_catZeroProj hImg_ne hImg_cl.isComplete hImg_gc q
  let p := Metric.catZeroProj hImg_ne hImg_cl.isComplete hImg_gc q
  have hp_mem : p ∈ γ₀ '' I₀ := Metric.catZeroProj_mem hImg_ne hImg_cl.isComplete hImg_gc q
  have hp_min : ∀ z ∈ γ₀ '' I₀, dist q p ≤ dist q z := fun z hz ↦
    Metric.dist_catZeroProj_le hImg_ne hImg_cl.isComplete hImg_gc q hz
  obtain ⟨γ, I, γInv, hγ, hI_cl, himg, h0, hγ0, ⟨s, hs, hs0, hγs⟩, hcont, hinv⟩ :=
    exists_unitSpeed_reparam_and_coord hI₀_cl hγ₀ hm_img hp_mem
  have hp_mem' : p ∈ γ '' I := himg ▸ hp_mem
  have hp_min' : ∀ z ∈ γ '' I, dist q p ≤ dist q z := fun z hz ↦ hp_min z (himg ▸ hz)
  have hsupp' : (P.map Y).real (γ '' I) = 1 := by rwa [himg]
  refine ⟨hm_img, hproj, p, γ, I, γInv, ⟨hp_mem, hp_min⟩, hγ, hI_cl, himg, h0, hγ0,
    ⟨s, hs, hs0, hγs⟩, hcont, hinv, ?_⟩
  exact median_geodesic_bound_of_normalized hY hI_cl h0 hγ hsupp' hγ0
    (mem_frechetMedians_iff.1 hm) hp_mem' hp_min' hs hs0 hγs hcont.measurable hinv

end HadamardGeodesicMedian

end

end Papers.arxiv_2310_13668
