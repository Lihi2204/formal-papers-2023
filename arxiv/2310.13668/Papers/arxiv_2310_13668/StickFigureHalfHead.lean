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
public import Papers.arxiv_2310_13668.StickFigureDistances
public import Papers.arxiv_2310_13668.StickFigureExamples
public import Papers.arxiv_2310_13668.MedianLeftRight
import Papers.arxiv_2310_13668.GeneralMetric
import Papers.arxiv_2310_13668.MedianUnique

/-!
# Half-Head / Half-Legs Stick-Figure Median Theorem (`fig:stickfig` (e), (g))

Measurability and injectivity helpers on the head and legs of `StickPoint`, together with
`fig_stickfig_half_head_half_legs`, covering Figure `fig:stickfig` (e) and (g)
(`sec_varineq_hadamard_median.tex:446-506`) of Christof Schötz, *Variance Inequalities for
Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureHalfHead

lemma measurableSet_stickHead :
    MeasurableSet {p : StickPoint | p.val ∈ stickHeadSet} := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have heq := fig_stickfig_a.1
  rw [← heq]
  exact (isClosed_geodesicLeftSet_Icc h02 isUnitSpeedGeodesicOn_stickTorsoGeo).measurableSet

lemma measurableSet_stickLegs :
    MeasurableSet {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have heq := fig_stickfig_a.2.1
  rw [← heq]
  exact (isClosed_geodesicRightSet_Icc h02 isUnitSpeedGeodesicOn_stickTorsoGeo).measurableSet

lemma stickLeftLeg_mem_legs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    (stickLeftLeg s).val ∈ stickLeftLegSet ∪ stickRightLegSet := by
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hs' : s ≤ Real.sqrt 10 / 2 := hs.2.trans_eq stickLegLen_def
  refine Or.inl ⟨s / Real.sqrt 10, ⟨div_nonneg hs.1 hsq10.le, (div_le_iff₀ hsq10).2 (by linarith)⟩,
    ?_, ?_⟩
  · rw [stickLeftLeg_val hs, mkStickE2_apply_0]
  · rw [stickLeftLeg_val hs, mkStickE2_apply_1]

lemma stickRightLeg_mem_legs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    (stickRightLeg s).val ∈ stickLeftLegSet ∪ stickRightLegSet := by
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hs' : s ≤ Real.sqrt 10 / 2 := hs.2.trans_eq stickLegLen_def
  refine Or.inr ⟨s / Real.sqrt 10, ⟨div_nonneg hs.1 hsq10.le, (div_le_iff₀ hsq10).2 (by linarith)⟩,
    ?_, ?_⟩
  · rw [stickRightLeg_val hs, mkStickE2_apply_0]
  · rw [stickRightLeg_val hs, mkStickE2_apply_1]

lemma stickLeftLeg_injOn : InjOn stickLeftLeg (Icc (0 : ℝ) stickLegLen) := by
  intro s₁ h1 s₂ h2 h
  have h0 := congrArg (fun p : StickPoint ↦ p.val 0) h
  rw [stickLeftLeg_val h1, stickLeftLeg_val h2, mkStickE2_apply_0, mkStickE2_apply_0] at h0
  have hsq10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdiv : s₁ / Real.sqrt 10 = s₂ / Real.sqrt 10 := by linarith
  exact (div_left_inj₀ hsq10).1 hdiv

lemma stickRightLeg_injOn : InjOn stickRightLeg (Icc (0 : ℝ) stickLegLen) := by
  intro s₁ h1 s₂ h2 h
  have h0 := congrArg (fun p : StickPoint ↦ p.val 0) h
  rw [stickRightLeg_val h1, stickRightLeg_val h2, mkStickE2_apply_0, mkStickE2_apply_0] at h0
  have hsq10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  exact (div_left_inj₀ hsq10).1 h0

lemma stickLeftLeg_eq_stickRightLeg_iff {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) stickLegLen)
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    stickLeftLeg s₁ = stickRightLeg s₂ ↔ s₁ = 0 ∧ s₂ = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun p : StickPoint ↦ p.val 0) h
    rw [stickLeftLeg_val h1, stickRightLeg_val h2, mkStickE2_apply_0, mkStickE2_apply_0] at h0
    have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hsum : s₁ / Real.sqrt 10 + s₂ / Real.sqrt 10 = 0 := by linarith
    have hd1 : 0 ≤ s₁ / Real.sqrt 10 := div_nonneg h1.1 hsq10.le
    have hd2 : 0 ≤ s₂ / Real.sqrt 10 := div_nonneg h2.1 hsq10.le
    have hz1 : s₁ / Real.sqrt 10 = 0 := by linarith
    have hz2 : s₂ / Real.sqrt 10 = 0 := by linarith
    exact ⟨(div_eq_zero_iff.1 hz1).resolve_right hsq10.ne',
      (div_eq_zero_iff.1 hz2).resolve_right hsq10.ne'⟩
  · rintro ⟨rfl, rfl⟩
    apply StickPoint.ext
    rw [stickLeftLeg_val ⟨le_rfl, stickLegLen_pos.le⟩,
      stickRightLeg_val ⟨le_rfl, stickLegLen_pos.le⟩]
    simp

private lemma isClosed_stickLeftLeg_image :
    IsClosed (stickLeftLeg '' Icc (0 : ℝ) stickLegLen) := by
  have hcont : ContinuousOn stickLeftLeg (Icc (0 : ℝ) stickLegLen) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s₁ h1 s₂ h2 ↦ ?_).continuousOn
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [dist_leftLeg_leftLeg h1 h2]
  exact (isCompact_Icc.image_of_continuousOn hcont).isClosed

private lemma isClosed_stickRightLeg_image :
    IsClosed (stickRightLeg '' Icc (0 : ℝ) stickLegLen) :=
  (isCompact_Icc.image continuous_stickRightLeg).isClosed

lemma measurableSet_stickLeftLeg_Ioc :
    MeasurableSet (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen) := by
  have heq : stickLeftLeg '' Ioc (0 : ℝ) stickLegLen =
      (stickLeftLeg '' Icc (0 : ℝ) stickLegLen) \ {stickHip} := by
    ext p
    simp only [mem_image, Set.mem_sdiff, mem_singleton_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hsl⟩, rfl⟩
      refine ⟨⟨s, ⟨hs0.le, hsl⟩, rfl⟩, ?_⟩
      intro h
      rw [← stickTorsoGeo_two] at h
      have hd := congrArg (dist stickNeck) h
      rw [dist_comm stickNeck (stickLeftLeg s), ← stickTorsoGeo_zero,
        dist_comm (stickLeftLeg s) (stickTorsoGeo 0),
        dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hs0.le, hsl⟩,
        dist_comm (stickTorsoGeo 0) (stickTorsoGeo 2),
        (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
          2 ⟨by norm_num, le_rfl⟩ 0 ⟨le_rfl, by norm_num⟩] at hd
      norm_num at hd; linarith
    · rintro ⟨⟨s, ⟨hs0, hsl⟩, rfl⟩, hp⟩
      rcases hs0.eq_or_lt with rfl | hpos
      · exfalso; apply hp; apply StickPoint.ext
        rw [stickLeftLeg_val ⟨le_rfl, stickLegLen_pos.le⟩, stickHip_val]; simp
      · exact ⟨s, ⟨hpos, hsl⟩, rfl⟩
  rw [heq]
  exact isClosed_stickLeftLeg_image.measurableSet.diff (measurableSet_singleton stickHip)

lemma measurableSet_stickRightLeg_Ioc :
    MeasurableSet (stickRightLeg '' Ioc (0 : ℝ) stickLegLen) := by
  have heq : stickRightLeg '' Ioc (0 : ℝ) stickLegLen =
      (stickRightLeg '' Icc (0 : ℝ) stickLegLen) \ {stickHip} := by
    ext p
    simp only [mem_image, Set.mem_sdiff, mem_singleton_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hsl⟩, rfl⟩
      refine ⟨⟨s, ⟨hs0.le, hsl⟩, rfl⟩, ?_⟩
      intro h
      rw [← stickTorsoGeo_two] at h
      have hd := congrArg (dist stickNeck) h
      rw [dist_comm stickNeck (stickRightLeg s), ← stickTorsoGeo_zero,
        dist_comm (stickRightLeg s) (stickTorsoGeo 0),
        dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hs0.le, hsl⟩,
        dist_comm (stickTorsoGeo 0) (stickTorsoGeo 2),
        (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
          2 ⟨by norm_num, le_rfl⟩ 0 ⟨le_rfl, by norm_num⟩] at hd
      norm_num at hd; linarith
    · rintro ⟨⟨s, ⟨hs0, hsl⟩, rfl⟩, hp⟩
      rcases hs0.eq_or_lt with rfl | hpos
      · exfalso; apply hp; apply StickPoint.ext
        rw [stickRightLeg_val ⟨le_rfl, stickLegLen_pos.le⟩, stickHip_val]; simp
      · exact ⟨s, ⟨hpos, hsl⟩, rfl⟩
  rw [heq]
  exact isClosed_stickRightLeg_image.measurableSet.diff (measurableSet_singleton stickHip)

private lemma stickLegs_mem_cases {q : StickPoint}
    (hqL : q.val ∈ stickLeftLegSet ∪ stickRightLegSet) :
    (∃ s ∈ Icc (0 : ℝ) stickLegLen, q = stickLeftLeg s) ∨
      (∃ s ∈ Icc (0 : ℝ) stickLegLen, q = stickRightLeg s) := by
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  rcases hqL with ⟨u, hu, hu0, hu1⟩ | ⟨u, hu, hu0, hu1⟩
  · have hs : Real.sqrt 10 * u ∈ Icc (0 : ℝ) stickLegLen := by
      refine ⟨mul_nonneg hsq10.le hu.1, ?_⟩
      rw [stickLegLen_def]; have := hu.2; nlinarith
    refine Or.inl ⟨Real.sqrt 10 * u, hs, StickPoint.ext ?_⟩
    rw [stickLeftLeg_val hs, mul_div_cancel_left₀ _ hsq10.ne']
    exact stickE2_eq_of_coords hu0 hu1
  · have hs : Real.sqrt 10 * u ∈ Icc (0 : ℝ) stickLegLen := by
      refine ⟨mul_nonneg hsq10.le hu.1, ?_⟩
      rw [stickLegLen_def]; have := hu.2; nlinarith
    refine Or.inr ⟨Real.sqrt 10 * u, hs, StickPoint.ext ?_⟩
    rw [stickRightLeg_val hs, mul_div_cancel_left₀ _ hsq10.ne']
    exact stickE2_eq_of_coords hu0 hu1

private lemma leg_indicator_varFunctional_ge {P : Measure StickPoint} [IsProbabilityMeasure P]
    {H A B : Set StickPoint}
    (hHead : P.real H = 1 / 2)
    (hSum : P.real A + P.real B + P.real ({stickHip} : Set StickPoint) = 1 / 2)
    (hHm : MeasurableSet H) (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {s : ℝ} {q : StickPoint}
    (hdiff : ∀ᵐ p ∂P,
      (H.indicator (fun _ ↦ (2 + s)) p + B.indicator (fun _ ↦ s - 2) p +
        ({stickHip} : Set StickPoint).indicator (fun _ ↦ s - 2) p +
        A.indicator (fun _ ↦ -(2 + s)) p) ≤
        dist p q - dist p stickNeck) :
    s * (1 - 2 * P.real A) ≤ varFunctional id P id stickNeck q := by
  let f1 : StickPoint → ℝ := H.indicator (fun _ ↦ (2 + s))
  let f2 : StickPoint → ℝ := B.indicator (fun _ ↦ s - 2)
  let f3 : StickPoint → ℝ := ({stickHip} : Set StickPoint).indicator (fun _ ↦ s - 2)
  let f4 : StickPoint → ℝ := A.indicator (fun _ ↦ -(2 + s))
  let g : StickPoint → ℝ := fun p ↦ f1 p + f2 p + f3 p + f4 p
  have i1 : Integrable f1 P := (integrable_const _).indicator hHm
  have i2 : Integrable f2 P := (integrable_const _).indicator hBm
  have i3 : Integrable f3 P := (integrable_const _).indicator (measurableSet_singleton stickHip)
  have i4 : Integrable f4 P := (integrable_const _).indicator hAm
  have hg_int : Integrable g P := ((i1.add i2).add i3).add i4
  have h123 : Integrable (fun p ↦ f1 p + f2 p + f3 p) P := (i1.add i2).add i3
  have h12 : Integrable (fun p ↦ f1 p + f2 p) P := i1.add i2
  have h_int_eq : ∫ p, g p ∂P =
      (2 + s) * (1 / 2) + (s - 2) * P.real B +
        (s - 2) * P.real ({stickHip} : Set StickPoint) + (-(2 + s)) * P.real A := by
    calc ∫ p, g p ∂P
        = ∫ p, (f1 p + f2 p + f3 p) ∂P + ∫ p, f4 p ∂P := integral_add h123 i4
      _ = (∫ p, (f1 p + f2 p) ∂P + ∫ p, f3 p ∂P) + ∫ p, f4 p ∂P := by rw [integral_add h12 i3]
      _ = (∫ p, f1 p ∂P + ∫ p, f2 p ∂P + ∫ p, f3 p ∂P) + ∫ p, f4 p ∂P := by
          rw [integral_add i1 i2]
      _ = (2 + s) * (1 / 2) + (s - 2) * P.real B +
          (s - 2) * P.real ({stickHip} : Set StickPoint) + (-(2 + s)) * P.real A := by
          dsimp [f1, f2, f3, f4]
          rw [integral_indicator hHm, integral_indicator hBm,
            integral_indicator (measurableSet_singleton stickHip), integral_indicator hAm,
            setIntegral_const, setIntegral_const, setIntegral_const, setIntegral_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hHead]
          ring
  have h_alg : s * (1 - 2 * P.real A) = ∫ p, g p ∂P := by
    rw [h_int_eq, show P.real B = 1 / 2 - P.real A - P.real ({stickHip} : Set StickPoint) by
      linarith]
    ring
  have hmono := integral_mono_ae hg_int (integrable_dist_sub_stick P q stickNeck) hdiff
  rw [varFunctional_def]; simp only [id_eq]
  exact h_alg.le.trans hmono

/-- General half-head / half-legs theorem covering `fig:stickfig` (e) and (g):
whenever `P` places probability `1/2` on the closed head disk and `1/2` on the legs, the full
torso geodesic segment `stickTorsoGeo '' Icc 0 2` is contained in `frechetMedians P id o`.
Moreover, if each open leg carries strictly less than `1/2` mass and no point `q ∈ head \ {neck}`
places `1/2` mass on the Euclidean geodesic segment `[q, neck]`, then equality holds:
`frechetMedians P id o = stickTorsoGeo '' Icc 0 2`. -/
theorem fig_stickfig_half_head_half_legs {P : Measure StickPoint} [IsProbabilityMeasure P]
    (o : StickPoint) (hHead : P.real {p : StickPoint | p.val ∈ stickHeadSet} = 1 / 2)
    (hLegs : P.real {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} = 1 / 2) :
    stickTorsoGeo '' Icc (0 : ℝ) 2 ⊆ frechetMedians P id o ∧
      ((P.real (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen) < 1 / 2 ∧
        P.real (stickRightLeg '' Ioc (0 : ℝ) stickLegLen) < 1 / 2 ∧
        ∀ q : StickPoint, q.val ∈ stickHeadSet → q ≠ stickNeck →
          P.real {p : StickPoint | p.val ∈ stickHeadSet ∧
            dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val} < 1 / 2) →
        frechetMedians P id o = stickTorsoGeo '' Icc (0 : ℝ) 2) := by
  set H : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet}
  set L : Set StickPoint := {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet}
  set LL : Set StickPoint := stickLeftLeg '' Ioc (0 : ℝ) stickLegLen
  set RR : Set StickPoint := stickRightLeg '' Ioc (0 : ℝ) stickLegLen
  have hHL_disj : Disjoint H L := by
    have ha := fig_stickfig_a
    have hdisj := disjoint_left_right_Icc (by norm_num : (0 : ℝ) < 2)
      isUnitSpeedGeodesicOn_stickTorsoGeo
    rw [ha.1, ha.2.1] at hdisj
    exact hdisj
  have hL_split : L = (LL ∪ RR) ∪ ({stickHip} : Set StickPoint) := by
    ext p
    have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    constructor
    · rintro (⟨u, hu, hu0, hu1⟩ | ⟨u, hu, hu0, hu1⟩)
      · rcases hu.1.eq_or_lt with rfl | hpos
        · refine Or.inr (mem_singleton_iff.2 (StickPoint.ext ?_))
          rw [stickHip_val]; exact stickE2_eq_of_coords (by simpa using hu0) (by simpa using hu1)
        · have hs : Real.sqrt 10 * u ∈ Ioc (0 : ℝ) stickLegLen := by
            refine ⟨mul_pos hsq10 hpos, ?_⟩
            rw [stickLegLen_def]; have := hu.2; nlinarith
          refine Or.inl (Or.inl ⟨Real.sqrt 10 * u, hs, StickPoint.ext ?_⟩)
          rw [stickLeftLeg_val ⟨hs.1.le, hs.2⟩, mul_div_cancel_left₀ _ hsq10.ne']
          exact (stickE2_eq_of_coords hu0 hu1).symm
      · rcases hu.1.eq_or_lt with rfl | hpos
        · refine Or.inr (mem_singleton_iff.2 (StickPoint.ext ?_))
          rw [stickHip_val]; exact stickE2_eq_of_coords (by simpa using hu0) (by simpa using hu1)
        · have hs : Real.sqrt 10 * u ∈ Ioc (0 : ℝ) stickLegLen := by
            refine ⟨mul_pos hsq10 hpos, ?_⟩
            rw [stickLegLen_def]; have := hu.2; nlinarith
          refine Or.inl (Or.inr ⟨Real.sqrt 10 * u, hs, StickPoint.ext ?_⟩)
          rw [stickRightLeg_val ⟨hs.1.le, hs.2⟩, mul_div_cancel_left₀ _ hsq10.ne']
          exact (stickE2_eq_of_coords hu0 hu1).symm
    · rintro ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hp)
      · exact stickLeftLeg_mem_legs ⟨hs.1.le, hs.2⟩
      · exact stickRightLeg_mem_legs ⟨hs.1.le, hs.2⟩
      · rw [mem_singleton_iff] at hp; subst hp
        exact Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, by simp [stickHip_val], by simp [stickHip_val]⟩
  have hLL_RR_disj : Disjoint LL RR := by
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, h1, rfl⟩ ⟨s₂, h2, heq⟩
    have hz := (stickLeftLeg_eq_stickRightLeg_iff ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩).1 heq.symm
    linarith [h1.1]
  have hHip_not_LL : stickHip ∉ LL := by
    rintro ⟨s, hs, heq⟩
    have hd := congrArg (dist stickNeck) heq
    rw [dist_comm stickNeck (stickLeftLeg s), ← stickTorsoGeo_zero,
      dist_comm (stickLeftLeg s) (stickTorsoGeo 0),
      dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩, ← stickTorsoGeo_two,
      dist_comm (stickTorsoGeo 0) (stickTorsoGeo 2),
      (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        2 ⟨by norm_num, le_rfl⟩ 0 ⟨le_rfl, by norm_num⟩] at hd
    norm_num at hd; linarith [hs.1]
  have hHip_not_RR : stickHip ∉ RR := by
    rintro ⟨s, hs, heq⟩
    have hd := congrArg (dist stickNeck) heq
    rw [dist_comm stickNeck (stickRightLeg s), ← stickTorsoGeo_zero,
      dist_comm (stickRightLeg s) (stickTorsoGeo 0),
      dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩, ← stickTorsoGeo_two,
      dist_comm (stickTorsoGeo 0) (stickTorsoGeo 2),
      (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        2 ⟨by norm_num, le_rfl⟩ 0 ⟨le_rfl, by norm_num⟩] at hd
    norm_num at hd; linarith [hs.1]
  have hHL_ae : ∀ᵐ p ∂P, p ∈ H ∪ L := by
    have hsum : P.real (H ∪ L) = 1 := by
      rw [measureReal_union hHL_disj measurableSet_stickLegs, hHead, hLegs]
      norm_num
    have hcomp : P (H ∪ L)ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top P _),
        measureReal_compl (measurableSet_stickHead.union measurableSet_stickLegs), probReal_univ,
        hsum, sub_self]
    rw [ae_iff]; exact hcomp
  have hvar_torso_zero : ∀ t ∈ Icc (0 : ℝ) 2,
      varFunctional id P id stickNeck (stickTorsoGeo t) = 0 := fun t ht ↦ by
    rw [varFunctional_def]; simp only [id_eq]
    have hae : (fun q ↦ dist q (stickTorsoGeo t) - dist q stickNeck) =ᵐ[P]
        (fun q ↦ H.indicator (fun _ ↦ t) q + L.indicator (fun _ ↦ -t) q) :=
      hHL_ae.mono fun q hq ↦ by
        rcases hq with hqH | hqL
        · have hnotL : q ∉ L := fun h ↦ hHL_disj.le_bot ⟨hqH, h⟩
          simp only [indicator_of_mem hqH, indicator_of_notMem hnotL, add_zero]
          rw [dist_head_torsoGeo hqH ht, dist_head_head hqH stickNeck_mem_head, add_sub_cancel_left]
        · have hnotH : q ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hqL⟩
          simp only [indicator_of_notMem hnotH, indicator_of_mem hqL, zero_add]
          rcases stickLegs_mem_cases hqL with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · rw [dist_comm (stickLeftLeg _) (stickTorsoGeo t), dist_torsoGeo_leftLeg ht hs,
              dist_comm (stickLeftLeg _) stickNeck, ← stickTorsoGeo_zero,
              dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ hs]
            ring
          · rw [dist_comm (stickRightLeg _) (stickTorsoGeo t), dist_torsoGeo_rightLeg ht hs,
              dist_comm (stickRightLeg _) stickNeck, ← stickTorsoGeo_zero,
              dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ hs]
            ring
    rw [integral_congr_ae hae, integral_add
      ((integrable_const t).indicator measurableSet_stickHead)
      ((integrable_const (-t)).indicator measurableSet_stickLegs),
      integral_indicator measurableSet_stickHead, integral_indicator measurableSet_stickLegs,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hHead, hLegs]
    ring
  have h_arm_val : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
      varFunctional id P id stickNeck (stickLeftArm s) = s ∧
        varFunctional id P id stickNeck (stickRightArm s) = s := fun s hs ↦ by
    have haeL : (fun q ↦ dist q (stickLeftArm s) - dist q stickNeck) =ᵐ[P]
        fun q ↦ H.indicator (fun _ ↦ (1 / 2 : ℝ) + s) q +
          L.indicator (fun _ ↦ (-1 / 2 : ℝ) + s) q := hHL_ae.mono fun q hq ↦ by
      dsimp only
      rcases hq with hqH | hqL
      · have hnotL : q ∉ L := fun h ↦ hHL_disj.le_bot ⟨hqH, h⟩
        simp only [indicator_of_mem hqH, indicator_of_notMem hnotL, add_zero]
        rw [dist_head_leftArm hqH ⟨hs.1.le, hs.2⟩, dist_head_head hqH stickNeck_mem_head]; ring
      · have hnotH : q ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hqL⟩
        simp only [indicator_of_notMem hnotH, indicator_of_mem hqL, zero_add]
        rcases stickLegs_mem_cases hqL with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [dist_comm (stickLeftLeg _) (stickLeftArm s),
            dist_leftArm_leftLeg ⟨hs.1.le, hs.2⟩ hu, dist_comm (stickLeftLeg _) stickNeck,
            ← stickTorsoGeo_zero, dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ hu]; ring
        · rw [dist_comm (stickRightLeg _) (stickLeftArm s),
            dist_leftArm_rightLeg ⟨hs.1.le, hs.2⟩ hu, dist_comm (stickRightLeg _) stickNeck,
            ← stickTorsoGeo_zero, dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ hu]; ring
    have haeR : (fun q ↦ dist q (stickRightArm s) - dist q stickNeck) =ᵐ[P]
        fun q ↦ H.indicator (fun _ ↦ (1 / 2 : ℝ) + s) q +
          L.indicator (fun _ ↦ (-1 / 2 : ℝ) + s) q := hHL_ae.mono fun q hq ↦ by
      dsimp only
      rcases hq with hqH | hqL
      · have hnotL : q ∉ L := fun h ↦ hHL_disj.le_bot ⟨hqH, h⟩
        simp only [indicator_of_mem hqH, indicator_of_notMem hnotL, add_zero]
        rw [dist_head_rightArm hqH ⟨hs.1.le, hs.2⟩, dist_head_head hqH stickNeck_mem_head]; ring
      · have hnotH : q ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hqL⟩
        simp only [indicator_of_notMem hnotH, indicator_of_mem hqL, zero_add]
        rcases stickLegs_mem_cases hqL with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [dist_comm (stickLeftLeg _) (stickRightArm s),
            dist_rightArm_leftLeg ⟨hs.1.le, hs.2⟩ hu, dist_comm (stickLeftLeg _) stickNeck,
            ← stickTorsoGeo_zero, dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ hu]; ring
        · rw [dist_comm (stickRightLeg _) (stickRightArm s),
            dist_rightArm_rightLeg ⟨hs.1.le, hs.2⟩ hu, dist_comm (stickRightLeg _) stickNeck,
            ← stickTorsoGeo_zero, dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ hu]; ring
    have hind_val :
        ∫ q, (H.indicator (fun _ ↦ (1 / 2 : ℝ) + s) q +
          L.indicator (fun _ ↦ (-1 / 2 : ℝ) + s) q) ∂P = s := by
      rw [integral_add
        ((integrable_const ((1 / 2 : ℝ) + s)).indicator measurableSet_stickHead)
        ((integrable_const ((-1 / 2 : ℝ) + s)).indicator measurableSet_stickLegs),
        integral_indicator measurableSet_stickHead, integral_indicator measurableSet_stickLegs,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hHead, hLegs]
      ring
    constructor
    · rw [varFunctional_def]; simp only [id_eq]; rw [integral_congr_ae haeL, hind_val]
    · rw [varFunctional_def]; simp only [id_eq]; rw [integral_congr_ae haeR, hind_val]
  have h_head_eq : ∀ q : StickPoint, q.val ∈ stickHeadSet →
      varFunctional id P id stickNeck q =
        ∫ p in H, (dist p.val q.val + dist q.val stickNeck.val - dist p.val stickNeck.val) ∂P :=
    fun q hqH ↦ by
      let f1 : StickPoint → ℝ :=
        fun p ↦ H.indicator (fun p ↦ dist p.val q.val - dist p.val stickNeck.val) p
      let f2 : StickPoint → ℝ := L.indicator (fun _ ↦ dist q.val stickNeck.val)
      have hae : (fun p ↦ dist p q - dist p stickNeck) =ᵐ[P] fun p ↦ f1 p + f2 p :=
        hHL_ae.mono fun p hp ↦ by
          dsimp only
          rcases hp with hpH | hpL
          · have hnotL : p ∉ L := fun h ↦ hHL_disj.le_bot ⟨hpH, h⟩
            simp only [f1, f2, indicator_of_mem hpH, indicator_of_notMem hnotL, add_zero]
            rw [dist_head_head hpH hqH, dist_head_head hpH stickNeck_mem_head]
          · have hnotH : p ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hpL⟩
            simp only [f1, f2, indicator_of_notMem hnotH, indicator_of_mem hpL, zero_add]
            rcases stickLegs_mem_cases hpL with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
            · rw [dist_comm (stickLeftLeg _) q, dist_head_leftLeg hqH hu,
                dist_comm (stickLeftLeg _) stickNeck, ← stickTorsoGeo_zero,
                dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ hu]; ring
            · rw [dist_comm (stickRightLeg _) q, dist_head_rightLeg hqH hu,
                dist_comm (stickRightLeg _) stickNeck, ← stickTorsoGeo_zero,
                dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ hu]; ring
      have hf1_int : Integrable f1 P := by
        have hind_int :
            Integrable (H.indicator (fun p : StickPoint ↦ dist p q - dist p stickNeck)) P :=
          (integrable_dist_sub_stick P q stickNeck).indicator measurableSet_stickHead
        refine hind_int.congr (ae_of_all P fun p ↦ ?_)
        by_cases hpH : p ∈ H
        · simp only [f1, indicator_of_mem hpH]
          rw [dist_head_head hpH hqH, dist_head_head hpH stickNeck_mem_head]
        · simp only [f1, indicator_of_notMem hpH]
      have hf2_int : Integrable f2 P := (integrable_const _).indicator measurableSet_stickLegs
      have hf1' : Integrable (fun p : StickPoint ↦ dist p.val q.val - dist p.val stickNeck.val)
          (P.restrict H) := (integrable_indicator_iff measurableSet_stickHead).1 hf1_int
      have hconst_L : ∫ p, f2 p ∂P = ∫ _ in H, dist q.val stickNeck.val ∂P := by
        rw [integral_indicator measurableSet_stickLegs, setIntegral_const, setIntegral_const,
          smul_eq_mul, smul_eq_mul, hLegs, hHead]
      rw [varFunctional_def]; simp only [id_eq]
      rw [integral_congr_ae hae, integral_add hf1_int hf2_int,
        show ∫ p, f1 p ∂P = ∫ p in H, (dist p.val q.val - dist p.val stickNeck.val) ∂P from
          integral_indicator measurableSet_stickHead,
        hconst_L, ← integral_add hf1' (integrable_const _)]
      refine setIntegral_congr_fun measurableSet_stickHead fun p _ ↦ ?_
      ring
  have h_leg_eq : ∀ s ∈ Ioc (0 : ℝ) stickLegLen,
      varFunctional id P id stickNeck (stickLeftLeg s) ≥
        s * (1 - 2 * P.real (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen)) ∧
      varFunctional id P id stickNeck (stickRightLeg s) ≥
        s * (1 - 2 * P.real (stickRightLeg '' Ioc (0 : ℝ) stickLegLen)) ∧
      (P.real (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen) < 1 / 2 →
        0 < varFunctional id P id stickNeck (stickLeftLeg s)) ∧
      (P.real (stickRightLeg '' Ioc (0 : ℝ) stickLegLen) < 1 / 2 →
        0 < varFunctional id P id stickNeck (stickRightLeg s)) := fun s hs ↦ by
    have hL_diff_ge : ∀ p ∈ H ∪ L,
        (H.indicator (fun _ ↦ (2 + s)) p + RR.indicator (fun _ ↦ s - 2) p +
          ({stickHip} : Set StickPoint).indicator (fun _ ↦ s - 2) p +
          LL.indicator (fun _ ↦ -(2 + s)) p) ≤
          dist p (stickLeftLeg s) - dist p stickNeck := fun p hp ↦ by
      rcases hp with hpH | hpL
      · have h1 : p ∉ L := fun h ↦ hHL_disj.le_bot ⟨hpH, h⟩
        have h2 : p ∉ RR := fun h ↦ h1 (hL_split ▸ Or.inl (Or.inr h))
        have h3 : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ h1 (hL_split ▸ Or.inr h)
        have h4 : p ∉ LL := fun h ↦ h1 (hL_split ▸ Or.inl (Or.inl h))
        simp only [indicator_of_mem hpH, indicator_of_notMem h2, indicator_of_notMem h3,
          indicator_of_notMem h4, add_zero]
        rw [dist_head_leftLeg hpH ⟨hs.1.le, hs.2⟩, dist_head_head hpH stickNeck_mem_head]
        linarith
      · have hnotH : p ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hpL⟩
        rw [hL_split] at hpL
        rcases hpL with (hpLL | hpRR) | hpHip
        · have hnotRR : p ∉ RR := fun h ↦ hLL_RR_disj.le_bot ⟨hpLL, h⟩
          have hnotHip : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ by
            rw [mem_singleton_iff] at h; exact hHip_not_LL (h ▸ hpLL)
          simp only [indicator_of_notMem hnotH, indicator_of_notMem hnotRR,
            indicator_of_notMem hnotHip, indicator_of_mem hpLL, zero_add, add_zero]
          obtain ⟨u, hu, rfl⟩ := hpLL
          rw [dist_leftLeg_leftLeg ⟨hu.1.le, hu.2⟩ ⟨hs.1.le, hs.2⟩,
            dist_comm (stickLeftLeg u) stickNeck, ← stickTorsoGeo_zero,
            dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩]
          linarith [le_abs_self (u - s)]
        · have hnotLL : p ∉ LL := fun h ↦ hLL_RR_disj.le_bot ⟨h, hpRR⟩
          have hnotHip : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ by
            rw [mem_singleton_iff] at h; exact hHip_not_RR (h ▸ hpRR)
          simp only [indicator_of_notMem hnotH, indicator_of_mem hpRR, indicator_of_notMem hnotHip,
            indicator_of_notMem hnotLL, zero_add, add_zero]
          obtain ⟨u, hu, rfl⟩ := hpRR
          rw [dist_comm (stickRightLeg u) (stickLeftLeg s),
            dist_leftLeg_rightLeg ⟨hs.1.le, hs.2⟩ ⟨hu.1.le, hu.2⟩,
            dist_comm (stickRightLeg u) stickNeck, ← stickTorsoGeo_zero,
            dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩]
          linarith
        · have hnotLL : p ∉ LL := fun h ↦ hHip_not_LL (mem_singleton_iff.1 hpHip ▸ h)
          have hnotRR : p ∉ RR := fun h ↦ hHip_not_RR (mem_singleton_iff.1 hpHip ▸ h)
          simp only [indicator_of_notMem hnotH, indicator_of_notMem hnotRR,
            indicator_of_mem hpHip, indicator_of_notMem hnotLL, zero_add, add_zero]
          rw [mem_singleton_iff] at hpHip; subst hpHip
          rw [← stickTorsoGeo_two, dist_torsoGeo_leftLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
            dist_comm (stickTorsoGeo 2) stickNeck, ← stickTorsoGeo_zero,
            (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
              0 ⟨le_rfl, by norm_num⟩ 2 ⟨by norm_num, le_rfl⟩]
          norm_num
    have hR_diff_ge : ∀ p ∈ H ∪ L,
        (H.indicator (fun _ ↦ (2 + s)) p + LL.indicator (fun _ ↦ s - 2) p +
          ({stickHip} : Set StickPoint).indicator (fun _ ↦ s - 2) p +
          RR.indicator (fun _ ↦ -(2 + s)) p) ≤
          dist p (stickRightLeg s) - dist p stickNeck := fun p hp ↦ by
      rcases hp with hpH | hpL
      · have h1 : p ∉ L := fun h ↦ hHL_disj.le_bot ⟨hpH, h⟩
        have h2 : p ∉ LL := fun h ↦ h1 (hL_split ▸ Or.inl (Or.inl h))
        have h3 : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ h1 (hL_split ▸ Or.inr h)
        have h4 : p ∉ RR := fun h ↦ h1 (hL_split ▸ Or.inl (Or.inr h))
        simp only [indicator_of_mem hpH, indicator_of_notMem h2, indicator_of_notMem h3,
          indicator_of_notMem h4, add_zero]
        rw [dist_head_rightLeg hpH ⟨hs.1.le, hs.2⟩, dist_head_head hpH stickNeck_mem_head]
        linarith
      · have hnotH : p ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hpL⟩
        rw [hL_split] at hpL
        rcases hpL with (hpLL | hpRR) | hpHip
        · have hnotRR : p ∉ RR := fun h ↦ hLL_RR_disj.le_bot ⟨hpLL, h⟩
          have hnotHip : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ by
            rw [mem_singleton_iff] at h; exact hHip_not_LL (h ▸ hpLL)
          simp only [indicator_of_notMem hnotH, indicator_of_mem hpLL, indicator_of_notMem hnotHip,
            indicator_of_notMem hnotRR, zero_add, add_zero]
          obtain ⟨u, hu, rfl⟩ := hpLL
          rw [dist_leftLeg_rightLeg ⟨hu.1.le, hu.2⟩ ⟨hs.1.le, hs.2⟩,
            dist_comm (stickLeftLeg u) stickNeck, ← stickTorsoGeo_zero,
            dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩]
          linarith
        · have hnotLL : p ∉ LL := fun h ↦ hLL_RR_disj.le_bot ⟨h, hpRR⟩
          have hnotHip : p ∉ ({stickHip} : Set StickPoint) := fun h ↦ by
            rw [mem_singleton_iff] at h; exact hHip_not_RR (h ▸ hpRR)
          simp only [indicator_of_notMem hnotH, indicator_of_notMem hnotLL,
            indicator_of_notMem hnotHip, indicator_of_mem hpRR, zero_add, add_zero]
          obtain ⟨u, hu, rfl⟩ := hpRR
          rw [dist_rightLeg_rightLeg ⟨hu.1.le, hu.2⟩ ⟨hs.1.le, hs.2⟩,
            dist_comm (stickRightLeg u) stickNeck, ← stickTorsoGeo_zero,
            dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hu.1.le, hu.2⟩]
          linarith [le_abs_self (u - s)]
        · have hnotLL : p ∉ LL := fun h ↦ hHip_not_LL (mem_singleton_iff.1 hpHip ▸ h)
          have hnotRR : p ∉ RR := fun h ↦ hHip_not_RR (mem_singleton_iff.1 hpHip ▸ h)
          simp only [indicator_of_notMem hnotH, indicator_of_notMem hnotLL,
            indicator_of_mem hpHip, indicator_of_notMem hnotRR, zero_add, add_zero]
          rw [mem_singleton_iff] at hpHip; subst hpHip
          rw [← stickTorsoGeo_two, dist_torsoGeo_rightLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
            dist_comm (stickTorsoGeo 2) stickNeck, ← stickTorsoGeo_zero,
            (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
              0 ⟨le_rfl, by norm_num⟩ 2 ⟨by norm_num, le_rfl⟩]
          norm_num
    have hL_meas_sum : P.real LL + P.real RR + P.real ({stickHip} : Set StickPoint) = 1 / 2 := by
      have h12 : Disjoint (LL ∪ RR) ({stickHip} : Set StickPoint) := by
        rw [Set.disjoint_right]
        rintro p hp (hpLL | hpRR)
        · rw [mem_singleton_iff] at hp; exact hHip_not_LL (hp ▸ hpLL)
        · rw [mem_singleton_iff] at hp; exact hHip_not_RR (hp ▸ hpRR)
      have hsum : P.real L = P.real LL + P.real RR + P.real ({stickHip} : Set StickPoint) := by
        rw [hL_split, measureReal_union h12 (measurableSet_singleton stickHip),
          measureReal_union hLL_RR_disj measurableSet_stickRightLeg_Ioc]
      linarith
    have hint_L_bound :
        s * (1 - 2 * P.real LL) ≤ varFunctional id P id stickNeck (stickLeftLeg s) :=
      leg_indicator_varFunctional_ge hHead hL_meas_sum measurableSet_stickHead
        measurableSet_stickLeftLeg_Ioc measurableSet_stickRightLeg_Ioc
        (hHL_ae.mono hL_diff_ge)
    have hint_R_bound :
        s * (1 - 2 * P.real RR) ≤ varFunctional id P id stickNeck (stickRightLeg s) :=
      leg_indicator_varFunctional_ge hHead (by linarith) measurableSet_stickHead
        measurableSet_stickRightLeg_Ioc measurableSet_stickLeftLeg_Ioc
        (hHL_ae.mono hR_diff_ge)
    refine ⟨hint_L_bound, hint_R_bound, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · exact lt_of_lt_of_le (mul_pos hs.1 (by linarith)) hint_L_bound
    · exact lt_of_lt_of_le (mul_pos hs.1 (by linarith)) hint_R_bound
  have h_ge_neck : ∀ q : StickPoint, 0 ≤ varFunctional id P id stickNeck q := fun q ↦ by
    rcases stickPoint_cases q with
      hqH | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [h_head_eq q hqH]
      refine setIntegral_nonneg measurableSet_stickHead fun p _ ↦ ?_
      have htri := dist_triangle p.val q.val stickNeck.val
      linarith
    · rw [hvar_torso_zero t ht]
    · rw [(h_arm_val s hs).1]; exact hs.1.le
    · rw [(h_arm_val s hs).2]; exact hs.1.le
    · have hLL_le : P.real (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen) ≤ 1 / 2 := by
        rw [← hLegs]; exact measureReal_mono (fun p hp ↦ hL_split ▸ Or.inl (Or.inl hp))
          (measure_ne_top P _)
      have h1 := (h_leg_eq s hs).1
      have h2 : 0 ≤ s * (1 - 2 * P.real (stickLeftLeg '' Ioc (0 : ℝ) stickLegLen)) :=
        mul_nonneg hs.1.le (by linarith)
      linarith
    · have hRR_le : P.real (stickRightLeg '' Ioc (0 : ℝ) stickLegLen) ≤ 1 / 2 := by
        rw [← hLegs]; exact measureReal_mono (fun p hp ↦ hL_split ▸ Or.inl (Or.inr hp))
          (measure_ne_top P _)
      have h1 := (h_leg_eq s hs).2.1
      have h2 : 0 ≤ s * (1 - 2 * P.real (stickRightLeg '' Ioc (0 : ℝ) stickLegLen)) :=
        mul_nonneg hs.1.le (by linarith)
      linarith
  have h_sub : stickTorsoGeo '' Icc (0 : ℝ) 2 ⊆ frechetMedians P id o := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_frechetMedians_stick_of_ref o, mem_frechetMedians_stick_iff]
    intro q
    have hsub := varFunctional_sub_eq (integrable_dist_sub_stick P q stickNeck)
      (integrable_dist_sub_stick P (stickTorsoGeo t) stickNeck)
    change varFunctional id P id (stickTorsoGeo t) q =
      varFunctional id P id stickNeck q - varFunctional id P id stickNeck (stickTorsoGeo t) at hsub
    rw [hvar_torso_zero t ht, sub_zero] at hsub
    rw [hsub]
    exact h_ge_neck q
  refine ⟨h_sub, ?_⟩
  rintro ⟨hLL_lt, hRR_lt, hhead_strict⟩
  refine Subset.antisymm (fun q hq ↦ ?_) h_sub
  rw [mem_frechetMedians_stick_of_ref o, mem_frechetMedians_stick_iff] at hq
  have hq0 : varFunctional id P id stickNeck q = 0 := by
    have h1 := hq stickNeck
    have hneg : varFunctional id P id q stickNeck = -varFunctional id P id stickNeck q := by
      simp only [varFunctional_def, id_eq]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all P fun p ↦ by ring)
    linarith [h_ge_neck q]
  rcases stickPoint_cases q with
    hqH | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · by_cases hqn : q = stickNeck
    · subst hqn; exact ⟨0, ⟨le_rfl, by norm_num⟩, stickTorsoGeo_zero⟩
    · exfalso
      set S_q : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet ∧
        dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val}
      have hS_meas : MeasurableSet S_q := by
        have hS_eq : S_q = H ∩ {p : StickPoint |
            dist p q + dist q stickNeck = dist p stickNeck} := by
          ext p
          simp only [S_q, H, mem_inter_iff, mem_ofPred_eq]
          refine ⟨fun ⟨hpH, hd⟩ ↦ ⟨hpH, ?_⟩, fun ⟨hpH, hd⟩ ↦ ⟨hpH, ?_⟩⟩
          · rw [dist_head_head hpH hqH, dist_head_head hqH stickNeck_mem_head,
              dist_head_head hpH stickNeck_mem_head]
            exact hd
          · rwa [dist_head_head hpH hqH, dist_head_head hqH stickNeck_mem_head,
              dist_head_head hpH stickNeck_mem_head] at hd
        rw [hS_eq]
        exact measurableSet_stickHead.inter
          ((isClosed_eq ((continuous_id.dist continuous_const).add continuous_const)
            (continuous_id.dist continuous_const)).measurableSet)
      have h_pos_set : 0 < P.real (H \ S_q) := by
        have hH_diff_eq : P.real (H \ S_q) = P.real H - P.real S_q :=
          measureReal_sdiff (fun _ h ↦ h.1) hS_meas (measure_ne_top P _)
        have := hhead_strict q hqH hqn
        linarith
      let g : StickPoint → ℝ :=
        fun p ↦ dist p.val q.val + dist q.val stickNeck.val - dist p.val stickNeck.val
      have hintH : IntegrableOn g H P := by
        have hsub_int : Integrable (fun p : StickPoint ↦ dist p q - dist p stickNeck) P :=
          integrable_dist_sub_stick P q stickNeck
        have hadd_int : Integrable
            (fun p : StickPoint ↦ dist p q - dist p stickNeck + dist q stickNeck) P :=
          hsub_int.add (integrable_const _)
        have h_ind : Integrable (H.indicator g) P := by
          refine (hadd_int.indicator measurableSet_stickHead).congr (ae_of_all P fun p ↦ ?_)
          by_cases hpH : p ∈ H
          · rw [indicator_of_mem hpH, indicator_of_mem hpH]
            dsimp only [g]
            rw [dist_head_head hpH hqH, dist_head_head hpH stickNeck_mem_head,
              dist_head_head hqH stickNeck_mem_head]
            ring
          · rw [indicator_of_notMem hpH, indicator_of_notMem hpH]
        exact (integrable_indicator_iff measurableSet_stickHead).1 h_ind
      have h_int_split :
          ∫ p in H, g p ∂P = ∫ p in H \ S_q, g p ∂P + ∫ p in S_q, g p ∂P := by
        have hdisj : Disjoint (H \ S_q) S_q := disjoint_sdiff_self_left
        have hun : (H \ S_q) ∪ S_q = H := sdiff_union_of_subset fun _ h ↦ h.1
        have hs' := setIntegral_union hdisj hS_meas (hintH.mono_set sdiff_subset)
          (hintH.mono_set fun _ h ↦ h.1)
        rw [hun] at hs'
        exact hs'
      have hS_zero : ∫ p in S_q, g p ∂P = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
        have hd := hp.2; dsimp [g]; linarith
      have hg_pos : ∀ p ∈ H \ S_q, 0 < g p := fun p hp ↦ by
        have htri := dist_triangle p.val q.val stickNeck.val
        have hne : dist p.val q.val + dist q.val stickNeck.val ≠ dist p.val stickNeck.val :=
          fun h ↦ hp.2 ⟨hp.1, h⟩
        exact sub_pos.2 (lt_of_le_of_ne htri hne.symm)
      have h_int_pos : 0 < ∫ p in H \ S_q, g p ∂P := by
        have hint_diff : IntegrableOn g (H \ S_q) P := hintH.mono_set sdiff_subset
        have hD_meas : MeasurableSet (H \ S_q) := measurableSet_stickHead.diff hS_meas
        have hpos_p : 0 < P (H \ S_q) := by
          by_contra hle
          have h0 : P (H \ S_q) = 0 := le_antisymm (not_lt.1 hle) bot_le
          rw [Measure.real_def, h0, ENNReal.toReal_zero] at h_pos_set
          exact lt_irrefl _ h_pos_set
        have h_supp_pos : 0 < P (Function.support g ∩ (H \ S_q)) := by
          have hsub_supp : H \ S_q ⊆ Function.support g ∩ (H \ S_q) := fun p hp ↦
            ⟨Function.mem_support.2 (hg_pos p hp).ne', hp⟩
          exact hpos_p.trans_le (measure_mono hsub_supp)
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem hD_meas fun p hp ↦ (hg_pos p hp).le) hint_diff).2 ?_
        exact h_supp_pos
      have hvar_pos : 0 < varFunctional id P id stickNeck q := by
        rw [h_head_eq q hqH]
        change 0 < ∫ p in H, g p ∂P
        rw [h_int_split, hS_zero, add_zero]
        exact h_int_pos
      linarith
  · exact ⟨t, ht, rfl⟩
  · exfalso; rw [(h_arm_val s hs).1] at hq0; linarith [hs.1]
  · exfalso; rw [(h_arm_val s hs).2] at hq0; linarith [hs.1]
  · exfalso; exact hq0.not_gt ((h_leg_eq s hs).2.2.1 hLL_lt)
  · exfalso; exact hq0.not_gt ((h_leg_eq s hs).2.2.2 hRR_lt)

end StickFigureHalfHead

end

end Papers.arxiv_2310_13668
