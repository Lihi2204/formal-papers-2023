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
public import Papers.arxiv_2310_13668.StickFigureDistances
public import Papers.arxiv_2310_13668.MedianLeftRight
public import Papers.arxiv_2310_13668.MedianUniqueCore
import Papers.arxiv_2310_13668.GeneralMetric
import Papers.arxiv_2310_13668.MedianUnique

/-!
# Stick-Figure Hadamard Space Worked Examples (`fig:stickfig` (a)–(d), (f))

Formalization of Figure `fig:stickfig` (a)–(d) and (f) (`sec_varineq_hadamard_median.tex:362-506`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4`:

* `(a)` Identification of $L(\gamma_{\mathrm{torso}}) = \text{head}$,
  $R(\gamma_{\mathrm{torso}}) = \text{legs}$, and exclusion of the arms.
* `(b)` Dirac point mass at `stickBodyCenter` with unique median `{stickBodyCenter}`.
* `(c)` Two equal point masses at `stickNeck` and `stickBodyCenter` with median segment
  `stickTorsoGeo '' [0, 1]`.
* `(d)` Two equal point masses at `stickHeadCenter` and `stickHip` with median segment
  `{p : StickPoint | p.val 0 = 0 ∧ p.val 1 ∈ [-5/2, 0]}`.
* `(f)` Four-point discrete distribution (`1/3, 1/3, 2/9, 1/9`) with unique median
  `{stickArmJoint}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureExamples

lemma integrable_dist_sub_stick (P : Measure StickPoint) [IsProbabilityMeasure P]
    (p o : StickPoint) : Integrable (fun q ↦ id (dist q p) - id (dist q o)) P :=
  integrable_dist_sub measurable_id p o

lemma mem_frechetMedians_stick_iff {P : Measure StickPoint} [IsProbabilityMeasure P]
    (o m : StickPoint) :
    m ∈ frechetMedians P id o ↔ ∀ q : StickPoint, 0 ≤ varFunctional id P id m q := by
  have hint : ∀ q : StickPoint, Integrable (fun ω ↦ id (dist (id ω) q) - id (dist (id ω) o)) P :=
    fun q ↦ integrable_dist_sub_stick P q o
  rw [mem_frechetMedians_iff, isTransformedFrechetMean_iff_zero_le hint]

lemma mem_frechetMedians_stick_of_ref {P : Measure StickPoint} [IsProbabilityMeasure P]
    (o m : StickPoint) :
    m ∈ frechetMedians P id o ↔ m ∈ frechetMedians P id stickNeck := by
  have h1 := mem_frechetMedians_stick_iff (P := P) o m
  have h2 := mem_frechetMedians_stick_iff (P := P) stickNeck m
  exact h1.trans h2.symm

lemma varFunctional_id_stick_eq_dirac (p₀ m q : StickPoint) :
    varFunctional id (Measure.dirac p₀) id m q = dist p₀ q - dist p₀ m := by
  rw [varFunctional_def]
  simp only [id_eq, integral_dirac]

lemma integrable_dirac_dist_sub (p₀ m q : StickPoint) :
    Integrable (fun p : StickPoint ↦ dist p q - dist p m) (Measure.dirac p₀) := by
  have hlt : ‖dist p₀ q - dist p₀ m‖ₑ < ⊤ := by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top
  exact integrable_dirac hlt

lemma stickNeck_mem_head : stickNeck.val ∈ stickHeadSet := by
  rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right, stickNeck_val]
  have hsq : ‖mkStickE2 0 (-1 / 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [mkStickE2_norm_sq]; norm_num
  nlinarith [norm_nonneg (mkStickE2 0 (-1 / 2))]

lemma stickHeadCenter_mem_head : stickHeadCenter.val ∈ stickHeadSet := by
  rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right, stickHeadCenter_val]
  have hsq : ‖mkStickE2 0 0‖ ^ 2 = 0 := by rw [mkStickE2_norm_sq]; norm_num
  nlinarith [norm_nonneg (mkStickE2 0 0)]

private lemma stickHeadCenter_ne_stickHip : stickHeadCenter ≠ stickHip := by
  intro h
  have := congrArg (fun p : StickPoint ↦ p.val 1) h
  rw [stickHeadCenter_val, stickHip_val, mkStickE2_apply_1, mkStickE2_apply_1] at this
  norm_num at this

private lemma dist_headCenter_neck : dist stickHeadCenter.val stickNeck.val = (1 / 2 : ℝ) := by
  rw [stickHeadCenter_val, stickNeck_val]
  have hsq : dist (mkStickE2 0 0) (mkStickE2 0 (-1 / 2)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [mkStickE2_dist_sq]; norm_num
  nlinarith [dist_nonneg (x := mkStickE2 0 0) (y := mkStickE2 0 (-1 / 2))]

private lemma dist_headCenter_hip : dist stickHeadCenter stickHip = (5 / 2 : ℝ) := by
  have hhip : stickHip = stickTorsoGeo 2 := stickTorsoGeo_two.symm
  rw [hhip, dist_head_torsoGeo stickHeadCenter_mem_head ⟨by norm_num, le_rfl⟩, dist_headCenter_neck]
  norm_num

/-! ### Part (a): Left set, right set, and arms along `stickTorsoGeo` -/

/-- `fig:stickfig` (a): For the torso geodesic `stickTorsoGeo` on `[0, 2]`, the left set is
the closed head disk, the right set is the union of the two legs, and the open arms
(`0 < s ≤ 1/2`) belong to neither `geodesicLeftSet`, `geodesicRightSet`, nor the torso
`stickTorsoGeo '' Icc 0 2`. -/
theorem fig_stickfig_a :
    geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) = {p : StickPoint | p.val ∈ stickHeadSet} ∧
      geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) =
        {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2),
        stickLeftArm s ∉ geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
          stickLeftArm s ∉ geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
          stickLeftArm s ∉ stickTorsoGeo '' Icc (0 : ℝ) 2) ∧
      (∀ s ∈ Ioc (0 : ℝ) (1 / 2),
        stickRightArm s ∉ geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
          stickRightArm s ∉ geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
          stickRightArm s ∉ stickTorsoGeo '' Icc (0 : ℝ) 2) := by
  have hgeo := isUnitSpeedGeodesicOn_stickTorsoGeo
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hL : geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) =
      {p : StickPoint | p.val ∈ stickHeadSet} := by
    ext p
    rw [mem_geodesicLeftSet_Icc_iff h02 hgeo, mem_ofPred_eq, stickTorsoGeo_zero, stickTorsoGeo_two]
    constructor
    · intro hd
      rcases stickPoint_cases p with
        hp | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact hp
      · have h0 : dist (stickTorsoGeo t) (stickTorsoGeo 0) = t := by
          rw [(isUnitSpeedGeodesicOn_iff.1 hgeo).2 t ht 0 ⟨le_rfl, by norm_num⟩,
            sub_zero, abs_of_nonneg ht.1]
        have h2 : dist (stickTorsoGeo t) (stickTorsoGeo 2) = 2 - t := by
          rw [(isUnitSpeedGeodesicOn_iff.1 hgeo).2 t ht 2 ⟨by norm_num, le_rfl⟩,
            abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub]
        rw [← stickTorsoGeo_two, ← stickTorsoGeo_zero, h2, h0] at hd
        have ht0 : t = 0 := by linarith
        subst ht0; rw [stickTorsoGeo_zero]; exact stickNeck_mem_head
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_leftArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_leftArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_rightArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_rightArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_leftLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_rightLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
    · intro hp
      rw [← stickTorsoGeo_zero, ← stickTorsoGeo_two,
        dist_head_torsoGeo hp ⟨le_rfl, by norm_num⟩,
        dist_head_torsoGeo hp ⟨by norm_num, le_rfl⟩]
      ring
  have hR : geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) =
      {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} := by
    ext p
    rw [mem_geodesicRightSet_Icc_iff h02 hgeo, mem_ofPred_eq, stickTorsoGeo_zero, stickTorsoGeo_two]
    constructor
    · intro hd
      rcases stickPoint_cases p with
        hp | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [← stickTorsoGeo_zero, ← stickTorsoGeo_two,
          dist_head_torsoGeo hp ⟨le_rfl, by norm_num⟩,
          dist_head_torsoGeo hp ⟨by norm_num, le_rfl⟩] at hd
        linarith
      · have h0 : dist (stickTorsoGeo t) (stickTorsoGeo 0) = t := by
          rw [(isUnitSpeedGeodesicOn_iff.1 hgeo).2 t ht 0 ⟨le_rfl, by norm_num⟩,
            sub_zero, abs_of_nonneg ht.1]
        have h2 : dist (stickTorsoGeo t) (stickTorsoGeo 2) = 2 - t := by
          rw [(isUnitSpeedGeodesicOn_iff.1 hgeo).2 t ht 2 ⟨by norm_num, le_rfl⟩,
            abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub]
        rw [← stickTorsoGeo_two, ← stickTorsoGeo_zero, h2, h0] at hd
        have ht2 : t = 2 := by linarith
        subst ht2; rw [stickTorsoGeo_two]
        refine Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, ?_, ?_⟩ <;>
          simp [stickHip_val]
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_leftArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_leftArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
      · rw [dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_rightArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
          dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_rightArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩] at hd
        norm_num at hd
      · refine Or.inl ⟨s / Real.sqrt 10, ?_, ?_, ?_⟩
        · have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
          have hs' : s ≤ Real.sqrt 10 / 2 := hs.2.trans_eq stickLegLen_def
          exact ⟨div_nonneg hs.1.le hsq10.le, (div_le_iff₀ hsq10).2 (by linarith)⟩
        · rw [stickLeftLeg_val ⟨hs.1.le, hs.2⟩, mkStickE2_apply_0]
        · rw [stickLeftLeg_val ⟨hs.1.le, hs.2⟩, mkStickE2_apply_1]
      · refine Or.inr ⟨s / Real.sqrt 10, ?_, ?_, ?_⟩
        · have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
          have hs' : s ≤ Real.sqrt 10 / 2 := hs.2.trans_eq stickLegLen_def
          exact ⟨div_nonneg hs.1.le hsq10.le, (div_le_iff₀ hsq10).2 (by linarith)⟩
        · rw [stickRightLeg_val ⟨hs.1.le, hs.2⟩, mkStickE2_apply_0]
        · rw [stickRightLeg_val ⟨hs.1.le, hs.2⟩, mkStickE2_apply_1]
    · intro hleg
      have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
      rcases hleg with ⟨u, hu, hu0, hu1⟩ | ⟨u, hu, hu0, hu1⟩
      · have hs : Real.sqrt 10 * u ∈ Icc (0 : ℝ) stickLegLen := by
          refine ⟨mul_nonneg hsq10.le hu.1, ?_⟩
          rw [stickLegLen_def]; have := hu.2; nlinarith
        have hp_eq : p = stickLeftLeg (Real.sqrt 10 * u) := by
          apply StickPoint.ext
          rw [stickLeftLeg_val hs, mul_div_cancel_left₀ _ hsq10.ne']
          exact stickE2_eq_of_coords hu0 hu1
        rw [hp_eq, dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ hs,
          dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_leftLeg ⟨by norm_num, le_rfl⟩ hs]
        ring
      · have hs : Real.sqrt 10 * u ∈ Icc (0 : ℝ) stickLegLen := by
          refine ⟨mul_nonneg hsq10.le hu.1, ?_⟩
          rw [stickLegLen_def]; have := hu.2; nlinarith
        have hp_eq : p = stickRightLeg (Real.sqrt 10 * u) := by
          apply StickPoint.ext
          rw [stickRightLeg_val hs, mul_div_cancel_left₀ _ hsq10.ne']
          exact stickE2_eq_of_coords hu0 hu1
        rw [hp_eq, dist_comm _ stickNeck, ← stickTorsoGeo_zero,
          dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ hs,
          dist_comm _ stickHip, ← stickTorsoGeo_two,
          dist_torsoGeo_rightLeg ⟨by norm_num, le_rfl⟩ hs]
        ring
  have hLA : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
      stickLeftArm s ∉ geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
        stickLeftArm s ∉ geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
        stickLeftArm s ∉ stickTorsoGeo '' Icc (0 : ℝ) 2 := fun s hs ↦ by
    have hval := stickLeftArm_val ⟨hs.1.le, hs.2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hL, mem_ofPred_eq]
      exact not_mem_stickHeadSet_of_gt
        (by rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg s])
    · rw [hR, mem_ofPred_eq]
      rintro (⟨t, ht, _, ht1⟩ | ⟨t, ht, _, ht1⟩) <;>
        · rw [hval, mkStickE2_apply_1] at ht1
          linarith [ht.1]
    · rintro ⟨t, ht, ht_eq⟩
      have h0 := congrArg (fun p : StickPoint ↦ p.val 0) ht_eq
      rw [stickTorsoGeo_val t ht, hval, mkStickE2_apply_0, mkStickE2_apply_0] at h0
      linarith [hs.1]
  have hRA : ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
      stickRightArm s ∉ geodesicLeftSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
        stickRightArm s ∉ geodesicRightSet stickTorsoGeo (Icc (0 : ℝ) 2) ∧
        stickRightArm s ∉ stickTorsoGeo '' Icc (0 : ℝ) 2 := fun s hs ↦ by
    have hval := stickRightArm_val ⟨hs.1.le, hs.2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hL, mem_ofPred_eq]
      exact not_mem_stickHeadSet_of_gt
        (by rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg s])
    · rw [hR, mem_ofPred_eq]
      rintro (⟨t, ht, _, ht1⟩ | ⟨t, ht, _, ht1⟩) <;>
        · rw [hval, mkStickE2_apply_1] at ht1
          linarith [ht.1]
    · rintro ⟨t, ht, ht_eq⟩
      have h0 := congrArg (fun p : StickPoint ↦ p.val 0) ht_eq
      rw [stickTorsoGeo_val t ht, hval, mkStickE2_apply_0, mkStickE2_apply_0] at h0
      linarith [hs.1]
  exact ⟨hL, hR, hLA, hRA⟩

/-! ### Parts (b), (c), (d), and (f): Discrete Fréchet median examples -/

/-- `fig:stickfig` (b): Dirac mass at `stickBodyCenter` has unique Fréchet median
`{stickBodyCenter}`. -/
theorem fig_stickfig_b (o : StickPoint) :
    frechetMedians (Measure.dirac stickBodyCenter) id o = {stickBodyCenter} := by
  ext q
  rw [mem_frechetMedians_stick_iff, mem_singleton_iff]
  constructor
  · intro hq
    have h0 := hq stickBodyCenter
    rw [varFunctional_id_stick_eq_dirac, dist_self, zero_sub, neg_nonneg] at h0
    exact (dist_eq_zero.1 (le_antisymm h0 dist_nonneg)).symm
  · rintro rfl p
    rw [varFunctional_id_stick_eq_dirac, dist_self, sub_zero]
    exact dist_nonneg

/-- `fig:stickfig` (c): Equal point masses `1/2` at `stickNeck` and `stickBodyCenter` have Fréchet
median set equal to the upper/mid torso segment `stickTorsoGeo '' Icc 0 1`. -/
theorem fig_stickfig_c (o : StickPoint) :
    let P : Measure StickPoint :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac stickNeck +
        (1 / 2 : ℝ≥0∞) • Measure.dirac stickBodyCenter
    IsProbabilityMeasure P ∧
      frechetMedians P id o = stickTorsoGeo '' Icc (0 : ℝ) 1 := by
  intro P
  have hP : IsProbabilityMeasure P := ⟨by
    simp [P, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  have hvar (m q : StickPoint) :
      varFunctional id P id m q =
        (1 / 2 : ℝ) * (dist stickNeck q - dist stickNeck m) +
          (1 / 2 : ℝ) * (dist stickBodyCenter q - dist stickBodyCenter m) := by
    rw [varFunctional_def]
    simp only [P, id_eq]
    rw [integral_add_measure
      ((integrable_dirac_dist_sub _ m q).smul_measure (by simp))
      ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    simp [smul_eq_mul]
  have hd_nb : dist stickNeck stickBodyCenter = 1 := by
    rw [← stickTorsoGeo_zero, ← stickTorsoGeo_one,
      (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        0 ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩]
    norm_num
  have hM : frechetMedians P id o = stickTorsoGeo '' Icc (0 : ℝ) 1 := by
    ext q
    rw [mem_frechetMedians_stick_iff]
    constructor
    · intro hq
      have hle := hq stickNeck
      rw [hvar, dist_self, zero_sub, dist_comm stickBodyCenter stickNeck, hd_nb] at hle
      have htri : dist stickNeck stickBodyCenter ≤ dist stickNeck q + dist q stickBodyCenter :=
        dist_triangle _ _ _
      have heq : dist stickNeck stickBodyCenter = dist stickNeck q + dist q stickBodyCenter := by
        rw [dist_comm stickBodyCenter q] at hle
        linarith [hd_nb]
      obtain ⟨hmem, hq_eq⟩ := mem_catZeroUnitGeodesic_of_dist_eq_add heq
      rw [hd_nb] at hmem
      have hun := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (by norm_num : (0 : ℝ) ≤ 2)
        isUnitSpeedGeodesicOn_stickTorsoGeo stickTorsoGeo_zero
        ⟨by norm_num, by norm_num⟩ stickTorsoGeo_one).2
      refine ⟨dist stickNeck q, hmem, (hun (hd_nb ▸ hmem)).trans hq_eq.symm⟩
    · rintro ⟨t, ht, rfl⟩ p
      have h_eq : dist stickNeck (stickTorsoGeo t) + dist stickBodyCenter (stickTorsoGeo t) =
          1 := by
        rw [← stickTorsoGeo_zero, ← stickTorsoGeo_one,
          (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
            0 ⟨le_rfl, by norm_num⟩ t ⟨ht.1, ht.2.trans (by norm_num)⟩,
          (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
            1 ⟨by norm_num, by norm_num⟩ t ⟨ht.1, ht.2.trans (by norm_num)⟩,
          zero_sub, abs_neg, abs_of_nonneg ht.1,
          abs_of_nonneg (sub_nonneg.2 ht.2)]
        ring
      have htri : 1 ≤ dist stickNeck p + dist stickBodyCenter p := by
        calc (1 : ℝ) = dist stickNeck stickBodyCenter := hd_nb.symm
          _ ≤ dist stickNeck p + dist p stickBodyCenter := dist_triangle _ _ _
          _ = dist stickNeck p + dist stickBodyCenter p := by rw [dist_comm p stickBodyCenter]
      rw [hvar]
      linarith
  exact ⟨hP, hM⟩

/-- `fig:stickfig` (d): Equal point masses `1/2` at `stickHeadCenter` and `stickHip` have
Fréchet median set equal to `{p : StickPoint | p.val 0 = 0 ∧ p.val 1 ∈ Icc (-5 / 2) 0}`, the
geodesic segment from `(0, 0)` through the neck `(0, -1/2)` down to the hip `(0, -5/2)`. -/
theorem fig_stickfig_d (o : StickPoint) :
    let P : Measure StickPoint :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac stickHeadCenter +
        (1 / 2 : ℝ≥0∞) • Measure.dirac stickHip
    IsProbabilityMeasure P ∧
      frechetMedians P id o =
        {p : StickPoint | p.val 0 = 0 ∧ p.val 1 ∈ Icc (-5 / 2 : ℝ) 0} := by
  intro P
  have hP : IsProbabilityMeasure P := ⟨by
    simp [P, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  have hvar (m q : StickPoint) :
      varFunctional id P id m q =
        (1 / 2 : ℝ) * (dist stickHeadCenter q - dist stickHeadCenter m) +
          (1 / 2 : ℝ) * (dist stickHip q - dist stickHip m) := by
    rw [varFunctional_def]
    simp only [P, id_eq]
    rw [integral_add_measure
      ((integrable_dirac_dist_sub _ m q).smul_measure (by simp))
      ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    simp [smul_eq_mul]
  let γd : ℝ → StickPoint := fun t ↦
    if ht : t ≤ 1 / 2 then
      headToStick (mkStickE2 0 (-t))
    else
      stickTorsoGeo (t - 1 / 2)
  have hγd_val : ∀ t ∈ Icc (0 : ℝ) (5 / 2), (γd t).val = mkStickE2 0 (-t) := fun t ht ↦ by
    dsimp [γd]
    split_ifs with h
    · have hm : mkStickE2 0 (-t) ∈ stickHeadSet := by
        rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖mkStickE2 0 (-t)‖ ^ 2 = t ^ 2 := by rw [mkStickE2_norm_sq]; ring
        have hle : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [ht.1, h]
        nlinarith [norm_nonneg (mkStickE2 0 (-t))]
      rw [headToStick_val_of_mem hm]
    · have h2 := stickTorsoGeo_val (t - 1 / 2) ⟨by linarith, by linarith [ht.2]⟩
      rw [h2]; congr 1; ring
  have hγd_zero : γd 0 = stickHeadCenter := by
    apply StickPoint.ext; rw [hγd_val 0 ⟨le_rfl, by norm_num⟩, stickHeadCenter_val]; simp
  have hγd_end : γd (5 / 2) = stickHip := by
    apply StickPoint.ext; rw [hγd_val (5 / 2) ⟨by norm_num, le_rfl⟩, stickHip_val]
    congr 1; norm_num
  have hγd_geo : IsUnitSpeedGeodesicOn γd (Icc (0 : ℝ) (5 / 2)) := by
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨convex_Icc 0 (5 / 2), fun s hs t ht ↦ ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
    rcases le_or_gt t (1 / 2) with ht1 | ht1 <;> rcases le_or_gt s (1 / 2) with hs1 | hs1
    · have hm_s : mkStickE2 0 (-s) ∈ stickHeadSet := by
        rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
        have : ‖mkStickE2 0 (-s)‖ ^ 2 = s ^ 2 := by rw [mkStickE2_norm_sq]; ring
        nlinarith [norm_nonneg (mkStickE2 0 (-s)), hs.1]
      have hm_t : mkStickE2 0 (-t) ∈ stickHeadSet := by
        rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
        have : ‖mkStickE2 0 (-t)‖ ^ 2 = t ^ 2 := by rw [mkStickE2_norm_sq]; ring
        nlinarith [norm_nonneg (mkStickE2 0 (-t)), ht.1]
      have hs_eq : γd s = headToStick (mkStickE2 0 (-s)) := dite_eq_left hs1
      have ht_eq : γd t = headToStick (mkStickE2 0 (-t)) := dite_eq_left ht1
      rw [hs_eq, ht_eq, dist_head_head (headToStick_mem_of_mem hm_s) (headToStick_mem_of_mem hm_t),
        headToStick_val_of_mem hm_s, headToStick_val_of_mem hm_t]
      have hsq : dist (mkStickE2 0 (-s)) (mkStickE2 0 (-t)) ^ 2 = (t - s) ^ 2 := by
        rw [mkStickE2_dist_sq]; ring
      nlinarith [dist_nonneg (x := mkStickE2 0 (-s)) (y := mkStickE2 0 (-t)), sub_nonneg.2 hst]
    · linarith
    · have hm_s : mkStickE2 0 (-s) ∈ stickHeadSet := by
        rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
        have : ‖mkStickE2 0 (-s)‖ ^ 2 = s ^ 2 := by rw [mkStickE2_norm_sq]; ring
        nlinarith [norm_nonneg (mkStickE2 0 (-s)), hs.1]
      have hs_eq : γd s = headToStick (mkStickE2 0 (-s)) := dite_eq_left hs1
      have ht_eq : γd t = stickTorsoGeo (t - 1 / 2) := dite_eq_right (not_le.2 ht1)
      rw [hs_eq, ht_eq,
        dist_head_torsoGeo (headToStick_mem_of_mem hm_s) ⟨by linarith, by linarith [ht.2]⟩,
        headToStick_val_of_mem hm_s, stickNeck_val]
      have hsq : dist (mkStickE2 0 (-s)) (mkStickE2 0 (-1 / 2)) ^ 2 = (1 / 2 - s) ^ 2 := by
        rw [mkStickE2_dist_sq]; ring
      have hd : dist (mkStickE2 0 (-s)) (mkStickE2 0 (-1 / 2)) = 1 / 2 - s := by
        nlinarith [dist_nonneg (x := mkStickE2 0 (-s)) (y := mkStickE2 0 (-1 / 2))]
      rw [hd]; ring
    · have hs_eq : γd s = stickTorsoGeo (s - 1 / 2) := dite_eq_right (not_le.2 hs1)
      have ht_eq : γd t = stickTorsoGeo (t - 1 / 2) := dite_eq_right (not_le.2 ht1)
      rw [hs_eq, ht_eq, (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩,
        show (s - 1 / 2) - (t - 1 / 2) = -(t - s) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.2 hst)]
  have hM : frechetMedians P id o =
      {p : StickPoint | p.val 0 = 0 ∧ p.val 1 ∈ Icc (-5 / 2 : ℝ) 0} := by
    ext q
    rw [mem_frechetMedians_stick_iff]
    constructor
    · intro hq
      have hle := hq stickHeadCenter
      rw [hvar, dist_self, zero_sub, dist_comm stickHip stickHeadCenter,
        dist_headCenter_hip] at hle
      have htri : dist stickHeadCenter stickHip ≤
          dist stickHeadCenter q + dist q stickHip := dist_triangle _ _ _
      have heq : dist stickHeadCenter stickHip =
          dist stickHeadCenter q + dist q stickHip := by
        rw [dist_comm stickHip q] at hle
        rw [dist_headCenter_hip] at htri ⊢; linarith
      obtain ⟨hmem, hq_eq⟩ := mem_catZeroUnitGeodesic_of_dist_eq_add heq
      rw [dist_headCenter_hip] at hmem
      have hun := (unitSpeedGeodesic_eqOn_catZeroUnitGeodesic (by norm_num : (0 : ℝ) ≤ 5 / 2)
        hγd_geo hγd_zero (right_mem_Icc.2 (by norm_num)) hγd_end).2
      have hq_γ : q = γd (dist stickHeadCenter q) :=
        hq_eq.trans (hun (dist_headCenter_hip ▸ hmem)).symm
      rw [hq_γ, mem_ofPred_eq, hγd_val _ hmem, mkStickE2_apply_0, mkStickE2_apply_1]
      exact ⟨rfl, by linarith [hmem.1, hmem.2], by linarith [hmem.1]⟩
    · rintro ⟨hq0, hq1⟩ p
      have ht : -q.val 1 ∈ Icc (0 : ℝ) (5 / 2) := ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
      have hq_γ : q = γd (-q.val 1) := by
        apply StickPoint.ext
        rw [hγd_val _ ht]; exact stickE2_eq_of_coords hq0 (by ring)
      have h_eq : dist stickHeadCenter q + dist stickHip q = 5 / 2 := by
        rw [hq_γ, ← hγd_zero, ← hγd_end, dist_comm (γd (5 / 2)) (γd (-q.val 1)),
          (isUnitSpeedGeodesicOn_iff.1 hγd_geo).2 0 ⟨le_rfl, by norm_num⟩ (-q.val 1) ht,
          (isUnitSpeedGeodesicOn_iff.1 hγd_geo).2 (-q.val 1) ht (5 / 2) ⟨by norm_num, le_rfl⟩,
          zero_sub, abs_neg, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.2 ht.2), neg_sub]
        ring
      have htri : 5 / 2 ≤ dist stickHeadCenter p + dist stickHip p := by
        calc (5 / 2 : ℝ) = dist stickHeadCenter stickHip := dist_headCenter_hip.symm
          _ ≤ dist stickHeadCenter p + dist p stickHip := dist_triangle _ _ _
          _ = dist stickHeadCenter p + dist stickHip p := by rw [dist_comm p stickHip]
      rw [hvar]
      linarith
  exact ⟨hP, hM⟩

/-- `fig:stickfig` (f): Point masses `(1/3, 1/3, 2/9, 1/9)` at `stickNeck`, `stickHip`,
`stickLeftArmOuter`, and `stickRightArmOuter` have unique Fréchet median `{stickArmJoint}`. -/
theorem fig_stickfig_f (o : StickPoint) :
    let P : Measure StickPoint :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac stickNeck +
        (1 / 3 : ℝ≥0∞) • Measure.dirac stickHip +
        (2 / 9 : ℝ≥0∞) • Measure.dirac stickLeftArmOuter +
        (1 / 9 : ℝ≥0∞) • Measure.dirac stickRightArmOuter
    IsProbabilityMeasure P ∧
      frechetMedians P id o = {stickArmJoint} := by
  intro P
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply,
      mul_one]
    have hsum : (1 / 3 : ℝ≥0∞) + 1 / 3 + 2 / 9 + 1 / 9 = 1 := by
      have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      have h29 : (2 / 9 : ℝ≥0∞) = ENNReal.ofReal (2 / 9) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h19 : (1 / 9 : ℝ≥0∞) = ENNReal.ofReal (1 / 9) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      rw [h13, h29, h19, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    simpa [add_assoc] using hsum⟩
  have hvar (m q : StickPoint) :
      varFunctional id P id m q =
        (1 / 3 : ℝ) * (dist stickNeck q - dist stickNeck m) +
          (1 / 3 : ℝ) * (dist stickHip q - dist stickHip m) +
          (2 / 9 : ℝ) * (dist stickLeftArmOuter q - dist stickLeftArmOuter m) +
          (1 / 9 : ℝ) * (dist stickRightArmOuter q - dist stickRightArmOuter m) := by
    rw [varFunctional_def]
    simp only [P, id_eq]
    rw [integral_add_measure
      (((integrable_dirac_dist_sub _ m q).smul_measure (by simp)).add_measure
        ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)) |>.add_measure
        ((integrable_dirac_dist_sub _ m q).smul_measure
          (ENNReal.div_ne_top (by simp) (by simp))))
      ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)),
      integral_add_measure
        (((integrable_dirac_dist_sub _ m q).smul_measure (by simp)).add_measure
          ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)))
        ((integrable_dirac_dist_sub _ m q).smul_measure
          (ENNReal.div_ne_top (by simp) (by simp))),
      integral_add_measure
        ((integrable_dirac_dist_sub _ m q).smul_measure (by simp))
        ((integrable_dirac_dist_sub _ m q).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hd_neck_arm : dist stickNeck stickArmJoint = 1 / 2 := by
    rw [← stickTorsoGeo_zero, ← stickTorsoGeo_half,
      (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        0 ⟨le_rfl, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hd_hip_arm : dist stickHip stickArmJoint = 3 / 2 := by
    rw [← stickTorsoGeo_two, ← stickTorsoGeo_half,
      (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
        2 ⟨by norm_num, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hd_la_arm : dist stickLeftArmOuter stickArmJoint = 1 / 2 := by
    rw [← stickLeftArm_half, ← stickTorsoGeo_half, dist_comm,
      dist_torsoGeo_leftArm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩]
    norm_num
  have hd_ra_arm : dist stickRightArmOuter stickArmJoint = 1 / 2 := by
    rw [← stickRightArm_half, ← stickTorsoGeo_half, dist_comm,
      dist_torsoGeo_rightArm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩]
    norm_num
  have hval_pos : ∀ q : StickPoint, q ≠ stickArmJoint →
      0 < varFunctional id P id stickArmJoint q := fun q hq ↦ by
    rw [hvar, hd_neck_arm, hd_hip_arm, hd_la_arm, hd_ra_arm]
    rcases stickPoint_cases q with
      hq_head | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hn : dist stickNeck q = dist stickNeck.val q.val :=
        dist_head_head stickNeck_mem_head hq_head
      have h_hip : dist stickHip q = dist q.val stickNeck.val + 2 := by
        rw [dist_comm, ← stickTorsoGeo_two, dist_head_torsoGeo hq_head ⟨by norm_num, le_rfl⟩]
      have h_la : dist stickLeftArmOuter q = dist q.val stickNeck.val + 1 := by
        rw [dist_comm, ← stickLeftArm_half, dist_head_leftArm hq_head ⟨by norm_num, le_rfl⟩]
        ring
      have h_ra : dist stickRightArmOuter q = dist q.val stickNeck.val + 1 := by
        rw [dist_comm, ← stickRightArm_half, dist_head_rightArm hq_head ⟨by norm_num, le_rfl⟩]
        ring
      rw [hn, h_hip, h_la, h_ra, dist_comm q.val stickNeck.val]
      have hnn : 0 ≤ dist stickNeck.val q.val := dist_nonneg
      linarith
    · have hne : t ≠ 1 / 2 := fun h ↦ hq (by rw [h, stickTorsoGeo_half])
      have h_n : dist stickNeck (stickTorsoGeo t) = t := by
        rw [← stickTorsoGeo_zero,
          (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
            0 ⟨le_rfl, by norm_num⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      have h_h : dist stickHip (stickTorsoGeo t) = 2 - t := by
        rw [← stickTorsoGeo_two,
          (isUnitSpeedGeodesicOn_iff.1 isUnitSpeedGeodesicOn_stickTorsoGeo).2
            2 ⟨by norm_num, le_rfl⟩ t ht, abs_of_nonneg (sub_nonneg.2 ht.2)]
      have h_la : dist stickLeftArmOuter (stickTorsoGeo t) = |t - 1 / 2| + 1 / 2 := by
        rw [dist_comm, ← stickLeftArm_half, dist_torsoGeo_leftArm ht ⟨by norm_num, le_rfl⟩]
      have h_ra : dist stickRightArmOuter (stickTorsoGeo t) = |t - 1 / 2| + 1 / 2 := by
        rw [dist_comm, ← stickRightArm_half, dist_torsoGeo_rightArm ht ⟨by norm_num, le_rfl⟩]
      rw [h_n, h_h, h_la, h_ra]
      have habs : 0 < |t - 1 / 2| := abs_pos.2 (sub_ne_zero.2 hne)
      linarith
    · rw [dist_comm stickNeck (stickLeftArm s), ← stickTorsoGeo_zero,
        dist_comm (stickLeftArm s) (stickTorsoGeo 0),
        dist_torsoGeo_leftArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩,
        dist_comm stickHip (stickLeftArm s), ← stickTorsoGeo_two,
        dist_comm (stickLeftArm s) (stickTorsoGeo 2),
        dist_torsoGeo_leftArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickLeftArm_half, dist_leftArm_leftArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickRightArm_half, dist_comm (stickRightArm (1 / 2)) (stickLeftArm s),
        dist_leftArm_rightArm ⟨hs.1.le, hs.2⟩ ⟨by norm_num, le_rfl⟩,
        abs_of_nonneg (sub_nonneg.2 hs.2)]
      have h1 : |0 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have h2 : |2 - (1 / 2 : ℝ)| = 3 / 2 := by norm_num
      rw [h1, h2]
      linarith [hs.1]
    · rw [dist_comm stickNeck (stickRightArm s), ← stickTorsoGeo_zero,
        dist_comm (stickRightArm s) (stickTorsoGeo 0),
        dist_torsoGeo_rightArm ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩,
        dist_comm stickHip (stickRightArm s), ← stickTorsoGeo_two,
        dist_comm (stickRightArm s) (stickTorsoGeo 2),
        dist_torsoGeo_rightArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickLeftArm_half, dist_leftArm_rightArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickRightArm_half, dist_rightArm_rightArm ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        abs_of_nonneg (sub_nonneg.2 hs.2)]
      have h1 : |0 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have h2 : |2 - (1 / 2 : ℝ)| = 3 / 2 := by norm_num
      rw [h1, h2]
      linarith [hs.1]
    · rw [dist_comm stickNeck (stickLeftLeg s), ← stickTorsoGeo_zero,
        dist_comm (stickLeftLeg s) (stickTorsoGeo 0),
        dist_torsoGeo_leftLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩,
        dist_comm stickHip (stickLeftLeg s), ← stickTorsoGeo_two,
        dist_comm (stickLeftLeg s) (stickTorsoGeo 2),
        dist_torsoGeo_leftLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickLeftArm_half, dist_leftArm_leftLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickRightArm_half, dist_rightArm_leftLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩]
      linarith [hs.1]
    · rw [dist_comm stickNeck (stickRightLeg s), ← stickTorsoGeo_zero,
        dist_comm (stickRightLeg s) (stickTorsoGeo 0),
        dist_torsoGeo_rightLeg ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩,
        dist_comm stickHip (stickRightLeg s), ← stickTorsoGeo_two,
        dist_comm (stickRightLeg s) (stickTorsoGeo 2),
        dist_torsoGeo_rightLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickLeftArm_half, dist_leftArm_rightLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩,
        ← stickRightArm_half, dist_rightArm_rightLeg ⟨by norm_num, le_rfl⟩ ⟨hs.1.le, hs.2⟩]
      linarith [hs.1]
  have hM : frechetMedians P id o = {stickArmJoint} := by
    ext q
    rw [mem_frechetMedians_stick_iff, mem_singleton_iff]
    constructor
    · intro hq
      by_contra hne
      have hpos := hval_pos q hne
      have hle := hq stickArmJoint
      have hneg : varFunctional id P id q stickArmJoint =
          -varFunctional id P id stickArmJoint q := by
        simp only [varFunctional_def, id_eq]
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all P fun p ↦ by ring)
      linarith
    · rintro rfl p
      by_cases hp : p = stickArmJoint
      · subst hp; simp [varFunctional_def]
      · exact (hval_pos p hp).le
  exact ⟨hP, hM⟩

end StickFigureExamples

end

end Papers.arxiv_2310_13668
