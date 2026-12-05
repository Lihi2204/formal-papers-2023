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

public import Papers.arxiv_2310_13668.StickFigureBijection

/-!
# Landmarks, Region Parametrizations, and Distances on `StickPoint`

Formalization of the landmarks, region parametrizations, geodesic property of the torso segment,
and exact intrinsic distance formulas on the stick-figure Hadamard space `StickPoint` from
Figure `fig:stickfig` (`sec_varineq_hadamard_median.tex:362-506`) of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureDistances

/-- Head center `(0, 0)` in `StickPoint`. -/
def stickHeadCenter : StickPoint :=
  gluedToStick (gHead ⟨mkStickE2 0 0, by
    rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖mkStickE2 0 0‖ ^ 2 = 0 := by rw [mkStickE2_norm_sq]; norm_num
    nlinarith [norm_nonneg (mkStickE2 0 0)]⟩)

/-- Neck attachment point `(0, -1/2)` in `StickPoint`. -/
def stickNeck : StickPoint := gluedToStick (gHead neckH)

/-- Arm junction `(0, -1)` in `StickPoint`. -/
def stickArmJoint : StickPoint := gluedToStick gArmJoint

/-- Torso midpoint `(0, -3/2)` in `StickPoint`. -/
def stickBodyCenter : StickPoint :=
  gluedToStick (gLowerTorso ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Hip attachment point `(0, -5/2)` in `StickPoint`. -/
def stickHip : StickPoint := gluedToStick gHip

/-- Outer tip `(-1/2, -1)` of the left arm in `StickPoint`. -/
def stickLeftArmOuter : StickPoint :=
  gluedToStick (gLeftArm (segEnd (1 / 2) (by norm_num)))

/-- Outer tip `(1/2, -1)` of the right arm in `StickPoint`. -/
def stickRightArmOuter : StickPoint :=
  gluedToStick (gRightArm (segEnd (1 / 2) (by norm_num)))

/-- Bottom `(-1/2, -4)` of the left leg in `StickPoint`. -/
def stickLeftLegBottom : StickPoint :=
  gluedToStick (gLeftLeg (segEnd stickLegLen stickLegLen_pos.le))

/-- Bottom `(1/2, -4)` of the right leg in `StickPoint`. -/
def stickRightLegBottom : StickPoint :=
  gluedToStick (gRightLeg (segEnd stickLegLen stickLegLen_pos.le))

lemma stickHeadCenter_val : stickHeadCenter.val = mkStickE2 0 0 :=
  congrArg StickPoint.val (gluedToStick_gHead _)

lemma stickNeck_val : stickNeck.val = mkStickE2 0 (-1 / 2) :=
  (congrArg StickPoint.val (gluedToStick_gHead _)).trans neckH_val

lemma stickArmJoint_val : stickArmJoint.val = mkStickE2 0 (-1) := by
  dsimp [stickArmJoint]; rw [gArmJoint_def, gluedToStick_gUpperTorso, segEnd_val]; norm_num

lemma stickBodyCenter_val : stickBodyCenter.val = mkStickE2 0 (-3 / 2) := by
  dsimp [stickBodyCenter]; rw [gluedToStick_gLowerTorso]; norm_num

lemma stickHip_val : stickHip.val = mkStickE2 0 (-5 / 2) := by
  dsimp [stickHip]; rw [gHip_def, gluedToStick_gLowerTorso, segEnd_val]; norm_num

lemma stickLeftArmOuter_val : stickLeftArmOuter.val = mkStickE2 (-1 / 2) (-1) := by
  dsimp [stickLeftArmOuter]; rw [gluedToStick_gLeftArm, segEnd_val]; norm_num

lemma stickRightArmOuter_val : stickRightArmOuter.val = mkStickE2 (1 / 2) (-1) := by
  dsimp [stickRightArmOuter]; rw [gluedToStick_gRightArm, segEnd_val]

lemma stickLeftLegBottom_val : stickLeftLegBottom.val = mkStickE2 (-1 / 2) (-4) := by
  dsimp [stickLeftLegBottom]; rw [gluedToStick_gLeftLeg, segEnd_val]
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hdiv : stickLegLen / Real.sqrt 10 = 1 / 2 := by
    rw [stickLegLen_def, div_div, mul_comm 2, ← div_div, div_self hsq10.ne']
  rw [hdiv]; norm_num

lemma stickRightLegBottom_val : stickRightLegBottom.val = mkStickE2 (1 / 2) (-4) := by
  dsimp [stickRightLegBottom]; rw [gluedToStick_gRightLeg, segEnd_val]
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hdiv : stickLegLen / Real.sqrt 10 = 1 / 2 := by
    rw [stickLegLen_def, div_div, mul_comm 2, ← div_div, div_self hsq10.ne']
  rw [hdiv]; norm_num

/-- Embed any point `p ∈ stickHeadSet` into `StickPoint` (mapping outside points to
`stickHeadCenter`). -/
def headToStick (p : StickE2) : StickPoint := by
  classical
  exact if hp : p ∈ stickHeadSet then gluedToStick (gHead ⟨p, hp⟩) else stickHeadCenter

/-- Torso geodesic $\gamma_{\mathrm{torso}}(t) = (0, -1/2 - t)$ for $t \in [0, 2]$. -/
def stickTorsoGeo (t : ℝ) : StickPoint :=
  if ht : t ≤ 1 / 2 then
    gluedToStick (gUpperTorso ⟨max 0 t, le_max_left _ _, max_le (by norm_num) ht⟩)
  else
    gluedToStick (gLowerTorso ⟨min (3 / 2) (t - 1 / 2),
      le_min (by norm_num) (by linarith), min_le_left _ _⟩)

/-- Left arm point at distance `s` (clamped to `[0, 1/2]`) from `stickArmJoint`. -/
def stickLeftArm (s : ℝ) : StickPoint :=
  gluedToStick (gLeftArm ⟨max 0 (min (1 / 2) s), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩)

/-- Right arm point at distance `s` (clamped to `[0, 1/2]`) from `stickArmJoint`. -/
def stickRightArm (s : ℝ) : StickPoint :=
  gluedToStick (gRightArm ⟨max 0 (min (1 / 2) s), le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩)

/-- Left leg point at arc-length distance `s` (clamped to `[0, stickLegLen]`) from `stickHip`. -/
def stickLeftLeg (s : ℝ) : StickPoint :=
  gluedToStick (gLeftLeg ⟨max 0 (min stickLegLen s), le_max_left _ _,
    max_le stickLegLen_pos.le (min_le_left _ _)⟩)

/-- Right leg point at arc-length distance `s` (clamped to `[0, stickLegLen]`) from `stickHip`. -/
def stickRightLeg (s : ℝ) : StickPoint :=
  gluedToStick (gRightLeg ⟨max 0 (min stickLegLen s), le_max_left _ _,
    max_le stickLegLen_pos.le (min_le_left _ _)⟩)

lemma headToStick_of_mem {p : StickE2} (hp : p ∈ stickHeadSet) :
    headToStick p = gluedToStick (gHead ⟨p, hp⟩) := by
  classical
  unfold headToStick; exact dite_eq_left hp

lemma headToStick_val_of_mem {p : StickE2} (hp : p ∈ stickHeadSet) :
    (headToStick p).val = p := by
  rw [headToStick_of_mem hp, gluedToStick_gHead]

lemma headToStick_mem_of_mem {p : StickE2} (hp : p ∈ stickHeadSet) :
    (headToStick p).val ∈ stickHeadSet := by
  rw [headToStick_val_of_mem hp]; exact hp

lemma measurable_headToStick : Measurable headToStick := by
  classical
  let φ : HeadDisk → StickPoint := fun x ↦ gluedToStick (gHead x)
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_stickPoint_eq, stickToGlued_rightInv, stickToGlued_rightInv, gHead_def, gHead_def,
      dist_ptGlueInl_inl]
  have hφ_meas : Measurable φ := hφ_iso.continuous.measurable
  have hcl : IsClosed stickHeadSet := by
    rw [stickHeadSet_def]; exact Metric.isClosed_closedBall
  have hEmb : MeasurableEmbedding (Subtype.val : HeadDisk → StickE2) :=
    MeasurableEmbedding.subtype_coe hcl.measurableSet
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : headToStick ⁻¹' U =
      (Subtype.val '' (φ ⁻¹' U)) ∪ (if stickHeadCenter ∈ U then stickHeadSetᶜ else ∅) := by
    ext p
    by_cases hp : p ∈ stickHeadSet
    · have hc : p ∉ (if stickHeadCenter ∈ U then stickHeadSetᶜ else ∅) := by
        split_ifs <;> simp [hp]
      simp only [mem_preimage, mem_union, mem_image, Subtype.exists, hc, or_false]
      refine ⟨fun h ↦ ⟨p, hp, ?_, rfl⟩, ?_⟩
      · simpa only [headToStick_of_mem hp, φ] using h
      · rintro ⟨q, hq, hqU, rfl⟩; simpa only [headToStick_of_mem hp, φ] using hqU
    · have hl : p ∉ (Subtype.val '' (φ ⁻¹' U)) := by
        rintro ⟨⟨q, hq⟩, _, rfl⟩; exact hp hq
      simp only [mem_preimage, mem_union, hl, false_or]
      unfold headToStick
      rw [dite_eq_right hp]
      split_ifs with hU' <;> simp [hU', hp]
  rw [hpre]
  exact (hEmb.measurableSet_image.2 (hφ_meas hU.measurableSet)).union
    (by by_cases hU' : stickHeadCenter ∈ U <;> simp [hU', hcl.measurableSet])

lemma stickTorsoGeo_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    stickTorsoGeo t = gluedToStick (gUpperTorso ⟨t, ht0, ht1⟩) := by
  unfold stickTorsoGeo
  rw [dite_eq_left ht1]
  exact congrArg (fun u ↦ gluedToStick (gUpperTorso u)) (Subtype.ext (max_eq_right ht0))

lemma stickTorsoGeo_of_gt_half {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t ≤ 2) :
    stickTorsoGeo t = gluedToStick (gLowerTorso ⟨t - 1 / 2, by linarith, by linarith⟩) := by
  unfold stickTorsoGeo
  rw [dite_eq_right (not_le.2 ht1)]
  exact congrArg (fun u ↦ gluedToStick (gLowerTorso u)) (Subtype.ext (min_eq_right (by linarith)))

lemma stickLeftArm_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    stickLeftArm s = gluedToStick (gLeftArm ⟨s, hs⟩) := by
  unfold stickLeftArm
  refine congrArg (fun u ↦ gluedToStick (gLeftArm u)) (Subtype.ext ?_)
  dsimp; rw [min_eq_right hs.2, max_eq_right hs.1]

lemma stickRightArm_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    stickRightArm s = gluedToStick (gRightArm ⟨s, hs⟩) := by
  unfold stickRightArm
  refine congrArg (fun u ↦ gluedToStick (gRightArm u)) (Subtype.ext ?_)
  dsimp; rw [min_eq_right hs.2, max_eq_right hs.1]

lemma stickLeftLeg_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    stickLeftLeg s = gluedToStick (gLeftLeg ⟨s, hs⟩) := by
  unfold stickLeftLeg
  refine congrArg (fun u ↦ gluedToStick (gLeftLeg u)) (Subtype.ext ?_)
  dsimp; rw [min_eq_right hs.2, max_eq_right hs.1]

lemma stickRightLeg_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    stickRightLeg s = gluedToStick (gRightLeg ⟨s, hs⟩) := by
  unfold stickRightLeg
  refine congrArg (fun u ↦ gluedToStick (gRightLeg u)) (Subtype.ext ?_)
  dsimp; rw [min_eq_right hs.2, max_eq_right hs.1]

lemma stickTorsoGeo_zero : stickTorsoGeo 0 = stickNeck := by
  apply StickPoint.ext
  rw [stickTorsoGeo_of_le_half le_rfl (by norm_num), gluedToStick_gUpperTorso, stickNeck_val]
  norm_num

lemma stickTorsoGeo_half : stickTorsoGeo (1 / 2) = stickArmJoint := by
  rw [stickTorsoGeo_of_le_half (by norm_num) le_rfl]
  rfl

lemma stickTorsoGeo_one : stickTorsoGeo 1 = stickBodyCenter := by
  rw [stickTorsoGeo_of_gt_half (by norm_num) (by norm_num)]
  dsimp [stickBodyCenter]
  refine congrArg (fun u ↦ gluedToStick (gLowerTorso u)) (Subtype.ext ?_)
  norm_num

lemma stickTorsoGeo_two : stickTorsoGeo 2 = stickHip := by
  rw [stickTorsoGeo_of_gt_half (by norm_num) le_rfl]
  dsimp [stickHip]; rw [gHip_def]
  refine congrArg (fun u ↦ gluedToStick (gLowerTorso u)) (Subtype.ext ?_)
  rw [segEnd_val]; norm_num

lemma stickTorsoGeo_val (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    (stickTorsoGeo t).val = mkStickE2 0 (-1 / 2 - t) := by
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, gluedToStick_gUpperTorso]
  · rw [stickTorsoGeo_of_gt_half h ht.2, gluedToStick_gLowerTorso]
    congr 1; ring

lemma stickLeftArm_val {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    (stickLeftArm s).val = mkStickE2 (-s) (-1) := by
  rw [stickLeftArm_of_mem hs, gluedToStick_gLeftArm]

lemma stickRightArm_val {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    (stickRightArm s).val = mkStickE2 s (-1) := by
  rw [stickRightArm_of_mem hs, gluedToStick_gRightArm]

lemma stickLeftLeg_val {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    (stickLeftLeg s).val =
      mkStickE2 (-(s / Real.sqrt 10)) (-5 / 2 - 3 * (s / Real.sqrt 10)) := by
  rw [stickLeftLeg_of_mem hs, gluedToStick_gLeftLeg]

lemma stickRightLeg_val {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    (stickRightLeg s).val =
      mkStickE2 (s / Real.sqrt 10) (-5 / 2 - 3 * (s / Real.sqrt 10)) := by
  rw [stickRightLeg_of_mem hs, gluedToStick_gRightLeg]

lemma stickLeftArm_half : stickLeftArm (1 / 2) = stickLeftArmOuter := by
  rw [stickLeftArm_of_mem ⟨by norm_num, le_rfl⟩]; rfl

lemma stickRightArm_half : stickRightArm (1 / 2) = stickRightArmOuter := by
  rw [stickRightArm_of_mem ⟨by norm_num, le_rfl⟩]; rfl

lemma stickLeftLeg_len : stickLeftLeg stickLegLen = stickLeftLegBottom := by
  rw [stickLeftLeg_of_mem ⟨stickLegLen_pos.le, le_rfl⟩]; rfl

lemma stickRightLeg_len : stickRightLeg stickLegLen = stickRightLegBottom := by
  rw [stickRightLeg_of_mem ⟨stickLegLen_pos.le, le_rfl⟩]; rfl

lemma continuous_stickRightLeg : Continuous stickRightLeg := by
  refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun s₁ s₂ ↦ ?_)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold stickRightLeg
  rw [dist_stickPoint_eq, stickToGlued_rightInv, stickToGlued_rightInv, gRightLeg_def,
    gRightLeg_def, dist_ptGlueInr_inr, dist_ptGlueInr_inr, dist_ptGlueInr_inr,
    dist_ptGlueInr_inr, dist_ptGlueInr_inr]
  change |max 0 (min stickLegLen s₁) - max 0 (min stickLegLen s₂)| ≤ |s₁ - s₂|
  have h1 : |max 0 (min stickLegLen s₁) - max 0 (min stickLegLen s₂)| ≤
      |min stickLegLen s₁ - min stickLegLen s₂| := by
    rcases le_total 0 (min stickLegLen s₁) with ha | ha <;>
      rcases le_total 0 (min stickLegLen s₂) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  have h2 : |min stickLegLen s₁ - min stickLegLen s₂| ≤ |s₁ - s₂| := by
    rcases le_total stickLegLen s₁ with ha | ha <;>
      rcases le_total stickLegLen s₂ with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb]
  exact h1.trans h2

lemma measurable_stickRightLeg : Measurable stickRightLeg :=
  continuous_stickRightLeg.measurable

/-- Exhaustive partition of `StickPoint` into head, torso, open arms, and open legs. -/
theorem stickPoint_cases (q : StickPoint) :
    q.val ∈ stickHeadSet ∨
      (∃ t ∈ Icc (0 : ℝ) 2, q = stickTorsoGeo t) ∨
      (∃ s ∈ Ioc (0 : ℝ) (1 / 2), q = stickLeftArm s) ∨
      (∃ s ∈ Ioc (0 : ℝ) (1 / 2), q = stickRightArm s) ∨
      (∃ s ∈ Ioc (0 : ℝ) stickLegLen, q = stickLeftLeg s) ∨
      (∃ s ∈ Ioc (0 : ℝ) stickLegLen, q = stickRightLeg s) := by
  rcases mem_stickFigureSet_cases q.2 with
    h1 | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨t, ht, h0, h1⟩ | ⟨t, ht, h0, h1⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨-1 / 2 - q.val 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩)
    apply StickPoint.ext
    rw [stickTorsoGeo_val _ ⟨by linarith [h1.2], by linarith [h1.1]⟩]
    exact stickE2_eq_of_coords h0 (by ring)
  · refine Or.inr (Or.inl ⟨-1 / 2 - q.val 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩)
    apply StickPoint.ext
    rw [stickTorsoGeo_val _ ⟨by linarith [h1.2], by linarith [h1.1]⟩]
    exact stickE2_eq_of_coords h0 (by ring)
  · refine Or.inr (Or.inr (Or.inl ⟨-q.val 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, ?_⟩))
    apply StickPoint.ext
    rw [stickLeftArm_val ⟨by linarith [h0.2], by linarith [h0.1]⟩]
    exact stickE2_eq_of_coords (by ring) h1
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q.val 0, ⟨h0.1, h0.2⟩, ?_⟩)))
    apply StickPoint.ext
    rw [stickRightArm_val ⟨h0.1.le, h0.2⟩]
    exact stickE2_eq_of_coords rfl h1
  · have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hs : Real.sqrt 10 * t ∈ Ioc (0 : ℝ) stickLegLen := by
      refine ⟨mul_pos hsq10 ht.1, ?_⟩
      rw [stickLegLen_def]; have := ht.2; nlinarith
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Real.sqrt 10 * t, hs, ?_⟩))))
    apply StickPoint.ext
    rw [stickLeftLeg_val ⟨hs.1.le, hs.2⟩, mul_div_cancel_left₀ _ hsq10.ne']
    exact stickE2_eq_of_coords h0 h1
  · have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hs : Real.sqrt 10 * t ∈ Ioc (0 : ℝ) stickLegLen := by
      refine ⟨mul_pos hsq10 ht.1, ?_⟩
      rw [stickLegLen_def]; have := ht.2; nlinarith
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Real.sqrt 10 * t, hs, ?_⟩))))
    apply StickPoint.ext
    rw [stickRightLeg_val ⟨hs.1.le, hs.2⟩, mul_div_cancel_left₀ _ hsq10.ne']
    exact stickE2_eq_of_coords h0 h1

private lemma armBase_left_dist {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (ptGlueInl ⟨s, hs⟩ : StickArms) armBase = s := by
  change dist (ptGlueInl ⟨s, hs⟩ : StickArms) (ptGlueInl seg0Half) = s
  rw [dist_ptGlueInl_inl]
  change |s - seg0Half.1| = s
  rw [show seg0Half.1 = 0 from rfl, sub_zero, abs_of_nonneg hs.1]

private lemma armBase_right_dist {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist armBase (ptGlueInr ⟨s, hs⟩ : StickArms) = s := by
  change dist (ptGlueInl seg0Half : StickArms) (ptGlueInr ⟨s, hs⟩) = s
  rw [dist_ptGlueInl_inr]
  change |seg0Half.1 - seg0Half.1| + |seg0Half.1 - s| = s
  rw [sub_self, abs_zero, zero_add, show seg0Half.1 = 0 from rfl, zero_sub, abs_neg,
    abs_of_nonneg hs.1]

private lemma hipBase_left_dist {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist hipBase (ptGlueInl ⟨s, hs⟩ : StickLegs) = s := by
  change dist (ptGlueInl seg0Leg : StickLegs) (ptGlueInl ⟨s, hs⟩) = s
  rw [dist_ptGlueInl_inl]
  change |seg0Leg.1 - s| = s
  rw [show seg0Leg.1 = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg hs.1]

private lemma hipBase_right_dist {s : ℝ} (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist hipBase (ptGlueInr ⟨s, hs⟩ : StickLegs) = s := by
  change dist (ptGlueInl seg0Leg : StickLegs) (ptGlueInr ⟨s, hs⟩) = s
  rw [dist_ptGlueInl_inr]
  change |seg0Leg.1 - seg0Leg.1| + |seg0Leg.1 - s| = s
  rw [sub_self, abs_zero, zero_add, show seg0Leg.1 = 0 from rfl, zero_sub, abs_neg,
    abs_of_nonneg hs.1]

private lemma dist_seg0_end_threeHalf :
    dist seg0ThreeHalf segEndThreeHalf = (3 / 2 : ℝ) := by
  change |seg0ThreeHalf.1 - segEndThreeHalf.1| = 3 / 2
  rw [show seg0ThreeHalf.1 = 0 from rfl, show segEndThreeHalf.1 = 3 / 2 from rfl,
    zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]

lemma isUnitSpeedGeodesicOn_stickTorsoGeo :
    IsUnitSpeedGeodesicOn stickTorsoGeo (Icc (0 : ℝ) 2) := by
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨convex_Icc 0 2, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub, dist_stickPoint_eq]
  rcases le_or_gt t (1 / 2) with ht1 | ht1 <;> rcases le_or_gt s (1 / 2) with hs1 | hs1
  · rw [stickTorsoGeo_of_le_half hs.1 hs1, stickTorsoGeo_of_le_half ht.1 ht1,
      stickToGlued_rightInv, stickToGlued_rightInv]
    simp only [gUpperTorso_def, dist_ptGlueInr_inr, dist_ptGlueInl_inl]
    change |s - t| = t - s
    rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  · linarith
  · rw [stickTorsoGeo_of_le_half hs.1 hs1, stickTorsoGeo_of_gt_half ht1 ht.2,
      stickToGlued_rightInv, stickToGlued_rightInv]
    simp only [gUpperTorso_def, gLowerTorso_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, dist_ptGlueInl_inl, dist_self, zero_add]
    change |s - segEndHalf.1| + |seg0ThreeHalf.1 - (t - 1 / 2)| = t - s
    rw [show segEndHalf.1 = 1 / 2 from rfl, show seg0ThreeHalf.1 = 0 from rfl,
      abs_of_nonpos (sub_nonpos.2 hs1), neg_sub, zero_sub, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2)]
    ring
  · rw [stickTorsoGeo_of_gt_half hs1 hs.2, stickTorsoGeo_of_gt_half ht1 ht.2,
      stickToGlued_rightInv, stickToGlued_rightInv]
    simp only [gLowerTorso_def, dist_ptGlueInr_inr, dist_ptGlueInl_inl]
    change |(s - 1 / 2) - (t - 1 / 2)| = t - s
    rw [show (s - 1 / 2) - (t - 1 / 2) = -(t - s) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.2 hst)]

lemma dist_head_head {x y : StickPoint} (hx : x.val ∈ stickHeadSet)
    (hy : y.val ∈ stickHeadSet) : dist x y = dist x.val y.val := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx, stickToGlued_of_mem_head hy,
    gHead_def, gHead_def, dist_ptGlueInl_inl]
  rfl

lemma dist_head_torsoGeo {x : StickPoint} (hx : x.val ∈ stickHeadSet) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    dist x (stickTorsoGeo t) = dist x.val stickNeck.val + t := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, stickToGlued_rightInv]
    simp only [gHead_def, gUpperTorso_def, dist_ptGlueInl_inr, dist_ptGlueInl_inl]
    change dist x.val neckH.1 + |seg0Half.1 - t| = dist x.val stickNeck.val + t
    rw [show seg0Half.1 = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg ht.1, neckH_val,
      stickNeck_val]
  · rw [stickTorsoGeo_of_gt_half h ht.2, stickToGlued_rightInv]
    simp only [gHead_def, gLowerTorso_def, dist_ptGlueInl_inr, dist_ptGlueInl_inl,
      dist_self, zero_add]
    change dist x.val neckH.1 + (|seg0Half.1 - segEndHalf.1| + |seg0ThreeHalf.1 - (t - 1 / 2)|) =
      dist x.val stickNeck.val + t
    rw [show seg0Half.1 = 0 from rfl, show segEndHalf.1 = 1 / 2 from rfl,
      show seg0ThreeHalf.1 = 0 from rfl, zero_sub, zero_sub, abs_neg, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2),
      neckH_val, stickNeck_val]
    ring

lemma dist_head_leftArm {x : StickPoint} (hx : x.val ∈ stickHeadSet) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist x (stickLeftArm s) = dist x.val stickNeck.val + (1 / 2 + s) := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx, stickLeftArm_of_mem hs,
    stickToGlued_rightInv]
  simp only [gHead_def, gLeftArm_def, dist_ptGlueInl_inr, dist_ptGlueInl_inl]
  rw [dist_comm armBase, armBase_left_dist hs]
  change dist x.val neckH.1 + (|seg0Half.1 - segEndHalf.1| + s) =
    dist x.val stickNeck.val + (1 / 2 + s)
  rw [show seg0Half.1 = 0 from rfl, show segEndHalf.1 = 1 / 2 from rfl, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), neckH_val, stickNeck_val]

lemma dist_head_rightArm {x : StickPoint} (hx : x.val ∈ stickHeadSet) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist x (stickRightArm s) = dist x.val stickNeck.val + (1 / 2 + s) := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx, stickRightArm_of_mem hs,
    stickToGlued_rightInv]
  simp only [gHead_def, gRightArm_def, dist_ptGlueInl_inr, dist_ptGlueInl_inl]
  rw [armBase_right_dist hs]
  change dist x.val neckH.1 + (|seg0Half.1 - segEndHalf.1| + s) =
    dist x.val stickNeck.val + (1 / 2 + s)
  rw [show seg0Half.1 = 0 from rfl, show segEndHalf.1 = 1 / 2 from rfl, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), neckH_val, stickNeck_val]

lemma dist_head_leftLeg {x : StickPoint} (hx : x.val ∈ stickHeadSet) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist x (stickLeftLeg s) = dist x.val stickNeck.val + (2 + s) := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx, stickLeftLeg_of_mem hs,
    stickToGlued_rightInv]
  simp only [gHead_def, gLeftLeg_def, dist_ptGlueInl_inr, dist_self, zero_add]
  rw [dist_seg0_end_threeHalf, hipBase_left_dist hs]
  change dist x.val neckH.1 + (|seg0Half.1 - segEndHalf.1| + (3 / 2 + s)) =
    dist x.val stickNeck.val + (2 + s)
  rw [show seg0Half.1 = 0 from rfl, show segEndHalf.1 = 1 / 2 from rfl, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), neckH_val, stickNeck_val]
  ring

lemma dist_head_rightLeg {x : StickPoint} (hx : x.val ∈ stickHeadSet) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist x (stickRightLeg s) = dist x.val stickNeck.val + (2 + s) := by
  rw [dist_stickPoint_eq, stickToGlued_of_mem_head hx, stickRightLeg_of_mem hs,
    stickToGlued_rightInv]
  simp only [gHead_def, gRightLeg_def, dist_ptGlueInl_inr, dist_self, zero_add]
  rw [dist_seg0_end_threeHalf, hipBase_right_dist hs]
  change dist x.val neckH.1 + (|seg0Half.1 - segEndHalf.1| + (3 / 2 + s)) =
    dist x.val stickNeck.val + (2 + s)
  rw [show seg0Half.1 = 0 from rfl, show segEndHalf.1 = 1 / 2 from rfl, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), neckH_val, stickNeck_val]
  ring

lemma dist_torsoGeo_leftArm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (stickTorsoGeo t) (stickLeftArm s) = |t - 1 / 2| + s := by
  rw [dist_stickPoint_eq, stickLeftArm_of_mem hs, stickToGlued_rightInv]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, stickToGlued_rightInv]
    simp only [gUpperTorso_def, gLeftArm_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, dist_ptGlueInl_inl]
    rw [dist_comm armBase, armBase_left_dist hs]
    change |t - segEndHalf.1| + s = |t - 1 / 2| + s
    rw [show segEndHalf.1 = 1 / 2 from rfl]
  · rw [stickTorsoGeo_of_gt_half h ht.2, stickToGlued_rightInv]
    simp only [gLowerTorso_def, gLeftArm_def, dist_ptGlueInr_inr,
      dist_ptGlueInr_inl, dist_ptGlueInl_inl, dist_comm armBase]
    rw [armBase_left_dist hs]
    change |t - 1 / 2 - seg0ThreeHalf.1| + s = |t - 1 / 2| + s
    rw [show seg0ThreeHalf.1 = 0 from rfl, sub_zero]

lemma dist_torsoGeo_rightArm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (stickTorsoGeo t) (stickRightArm s) = |t - 1 / 2| + s := by
  rw [dist_stickPoint_eq, stickRightArm_of_mem hs, stickToGlued_rightInv]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, stickToGlued_rightInv]
    simp only [gUpperTorso_def, gRightArm_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, dist_ptGlueInl_inl]
    change |t - segEndHalf.1| + dist armBase (ptGlueInr ⟨s, hs⟩) = |t - 1 / 2| + s
    rw [armBase_right_dist hs, show segEndHalf.1 = 1 / 2 from rfl]
  · rw [stickTorsoGeo_of_gt_half h ht.2, stickToGlued_rightInv]
    simp only [gLowerTorso_def, gRightArm_def, dist_ptGlueInr_inr,
      dist_ptGlueInr_inl, dist_ptGlueInl_inl]
    rw [armBase_right_dist hs]
    change |t - 1 / 2 - seg0ThreeHalf.1| + s = |t - 1 / 2| + s
    rw [show seg0ThreeHalf.1 = 0 from rfl, sub_zero]

lemma dist_torsoGeo_leftLeg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickTorsoGeo t) (stickLeftLeg s) = (2 - t) + s := by
  rw [dist_stickPoint_eq, stickLeftLeg_of_mem hs, stickToGlued_rightInv]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, stickToGlued_rightInv]
    simp only [gUpperTorso_def, gLeftLeg_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, dist_self, zero_add, dist_seg0_end_threeHalf,
      hipBase_left_dist hs]
    change |t - segEndHalf.1| + (3 / 2 + s) = 2 - t + s
    rw [show segEndHalf.1 = 1 / 2 from rfl, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    ring
  · rw [stickTorsoGeo_of_gt_half h ht.2, stickToGlued_rightInv]
    simp only [gLowerTorso_def, gLeftLeg_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, hipBase_left_dist hs]
    change |t - 1 / 2 - segEndThreeHalf.1| + s = 2 - t + s
    rw [show segEndThreeHalf.1 = 3 / 2 from rfl, show t - 1 / 2 - 3 / 2 = -(2 - t) by ring,
      abs_neg, abs_of_nonneg (sub_nonneg.2 ht.2)]

lemma dist_torsoGeo_rightLeg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickTorsoGeo t) (stickRightLeg s) = (2 - t) + s := by
  rw [dist_stickPoint_eq, stickRightLeg_of_mem hs, stickToGlued_rightInv]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [stickTorsoGeo_of_le_half ht.1 h, stickToGlued_rightInv]
    simp only [gUpperTorso_def, gRightLeg_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, dist_self, zero_add, dist_seg0_end_threeHalf,
      hipBase_right_dist hs]
    change |t - segEndHalf.1| + (3 / 2 + s) = 2 - t + s
    rw [show segEndHalf.1 = 1 / 2 from rfl, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    ring
  · rw [stickTorsoGeo_of_gt_half h ht.2, stickToGlued_rightInv]
    simp only [gLowerTorso_def, gRightLeg_def, dist_ptGlueInr_inr,
      dist_ptGlueInl_inr, hipBase_right_dist hs]
    change |t - 1 / 2 - segEndThreeHalf.1| + s = 2 - t + s
    rw [show segEndThreeHalf.1 = 3 / 2 from rfl, show t - 1 / 2 - 3 / 2 = -(2 - t) by ring,
      abs_neg, abs_of_nonneg (sub_nonneg.2 ht.2)]

lemma dist_leftArm_leftArm {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (stickLeftArm s₁) (stickLeftArm s₂) = |s₁ - s₂| := by
  rw [dist_stickPoint_eq, stickLeftArm_of_mem h1, stickLeftArm_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftArm_def, dist_ptGlueInr_inr, dist_ptGlueInl_inl]
  rfl

lemma dist_rightArm_rightArm {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (stickRightArm s₁) (stickRightArm s₂) = |s₁ - s₂| := by
  rw [dist_stickPoint_eq, stickRightArm_of_mem h1, stickRightArm_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gRightArm_def, dist_ptGlueInr_inr, dist_ptGlueInl_inl]
  rfl

lemma dist_leftArm_rightArm {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) (1 / 2)) :
    dist (stickLeftArm s₁) (stickRightArm s₂) = s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickLeftArm_of_mem h1, stickRightArm_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftArm_def, gRightArm_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr, dist_ptGlueInl_inl]
  change |s₁ - seg0Half.1| + |seg0Half.1 - s₂| = s₁ + s₂
  rw [show seg0Half.1 = 0 from rfl, sub_zero, zero_sub, abs_neg, abs_of_nonneg h1.1,
    abs_of_nonneg h2.1]

lemma dist_leftArm_leftLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickLeftArm s₁) (stickLeftLeg s₂) = 3 / 2 + s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickLeftArm_of_mem h1, stickLeftLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftArm_def, gLeftLeg_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr, armBase_left_dist h1, dist_seg0_end_threeHalf,
    hipBase_left_dist h2]
  ring

lemma dist_leftArm_rightLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickLeftArm s₁) (stickRightLeg s₂) = 3 / 2 + s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickLeftArm_of_mem h1, stickRightLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftArm_def, gRightLeg_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr, armBase_left_dist h1, dist_seg0_end_threeHalf,
    hipBase_right_dist h2]
  ring

lemma dist_rightArm_leftLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickRightArm s₁) (stickLeftLeg s₂) = 3 / 2 + s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickRightArm_of_mem h1, stickLeftLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gRightArm_def, gLeftLeg_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr, dist_comm _ armBase, armBase_right_dist h1,
    dist_seg0_end_threeHalf, hipBase_left_dist h2]
  ring

lemma dist_rightArm_rightLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) (1 / 2))
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickRightArm s₁) (stickRightLeg s₂) = 3 / 2 + s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickRightArm_of_mem h1, stickRightLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gRightArm_def, gRightLeg_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr, dist_comm _ armBase, armBase_right_dist h1,
    dist_seg0_end_threeHalf, hipBase_right_dist h2]
  ring

lemma dist_leftLeg_leftLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) stickLegLen)
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickLeftLeg s₁) (stickLeftLeg s₂) = |s₁ - s₂| := by
  rw [dist_stickPoint_eq, stickLeftLeg_of_mem h1, stickLeftLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftLeg_def, dist_ptGlueInr_inr, dist_ptGlueInl_inl]
  rfl

lemma dist_rightLeg_rightLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) stickLegLen)
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickRightLeg s₁) (stickRightLeg s₂) = |s₁ - s₂| := by
  rw [dist_stickPoint_eq, stickRightLeg_of_mem h1, stickRightLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gRightLeg_def, dist_ptGlueInr_inr]
  rfl

lemma dist_leftLeg_rightLeg {s₁ s₂ : ℝ} (h1 : s₁ ∈ Icc (0 : ℝ) stickLegLen)
    (h2 : s₂ ∈ Icc (0 : ℝ) stickLegLen) :
    dist (stickLeftLeg s₁) (stickRightLeg s₂) = s₁ + s₂ := by
  rw [dist_stickPoint_eq, stickLeftLeg_of_mem h1, stickRightLeg_of_mem h2,
    stickToGlued_rightInv, stickToGlued_rightInv]
  simp only [gLeftLeg_def, gRightLeg_def, dist_ptGlueInr_inr,
    dist_ptGlueInl_inr]
  change |s₁ - seg0Leg.1| + |seg0Leg.1 - s₂| = s₁ + s₂
  rw [show seg0Leg.1 = 0 from rfl, sub_zero, zero_sub, abs_neg, abs_of_nonneg h1.1,
    abs_of_nonneg h2.1]

end StickFigureDistances

end

end Papers.arxiv_2310_13668
