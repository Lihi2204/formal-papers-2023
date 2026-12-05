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
public import Papers.arxiv_2310_13668.StickFigureHalfHead
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.ConditionalProbability

/-!
# Continuous & Mixed Stick-Figure Median Examples (`fig:stickfig` (e), (g))

Formalization of Figure `fig:stickfig` (e) and (g) (`sec_varineq_hadamard_median.tex:446-506`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v1`:

* `(e)` Uniform half-disk on the upper closed head disk (weight `1/2`) plus point masses `1/3`
  and `1/6` at the two leg bottoms has median set `stickTorsoGeo '' Icc 0 2`.
* `(g)` Mixed head distribution (weight `1/6` on rectangle `[-0.35, -0.05] × [0, 0.3]`, `1/6`
  Dirac at `(0.25, 0.1)`, `1/6` uniform on horizontal segment `[-0.3, 0.3] × {-0.3}`) plus mixed
  leg distribution (weight `1/4` uniform along the right leg and `1/4` Dirac at the left leg
  bottom) has median set `stickTorsoGeo '' Icc 0 2`.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureContinuousExamples

private lemma exists_mem_open_dist_add_ne (a b : StickE2) (hab : a ≠ b) {U : Set StickE2}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, dist z a + dist a b ≠ dist z b := by
  by_contra! h
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have hzero (z : StickE2) (hz : z ∈ U) :
      (z 0 - a 0) * (a 1 - b 1) = (z 1 - a 1) * (a 0 - b 0) := by
    have hz' := h z hz
    simp only [dist_eq_norm] at hz'
    have hsq1 : ‖z - b‖ ^ 2 = ‖z - a‖ ^ 2 + ‖a - b‖ ^ 2 + 2 * (‖z - a‖ * ‖a - b‖) := by
      rw [← hz']; ring
    have hsq2 : ‖z - b‖ ^ 2 = ‖z - a‖ ^ 2 + ‖a - b‖ ^ 2 + 2 * inner ℝ (z - a) (a - b) := by
      rw [show z - b = (z - a) + (a - b) by abel, norm_add_sq_real]; ring
    have hin : inner ℝ (z - a) (a - b) = ‖z - a‖ * ‖a - b‖ := by linarith
    have hcs : ‖z - a‖ ^ 2 * ‖a - b‖ ^ 2 = (inner ℝ (z - a) (a - b)) ^ 2 := by rw [hin]; ring
    simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, star_trivial, dotProduct, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hcs
    have hlhs : ((z 0 - a 0) * (a 1 - b 1) - (z 1 - a 1) * (a 0 - b 0)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hlhs)
  have h0 := hzero z₀ hz₀
  let z₁ : StickE2 := mkStickE2 (z₀ 0 + r / 2) (z₀ 1)
  let z₂ : StickE2 := mkStickE2 (z₀ 0) (z₀ 1 + r / 2)
  have hz₁ : z₁ ∈ U := by
    apply hball; rw [Metric.mem_ball]
    have hsq : dist z₁ z₀ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp only [z₁, Fin.sum_univ_two, Real.dist_eq, mkStickE2_apply_0, mkStickE2_apply_1,
        sq_abs]
      nlinarith
    nlinarith [dist_nonneg (x := z₁) (y := z₀)]
  have hz₂ : z₂ ∈ U := by
    apply hball; rw [Metric.mem_ball]
    have hsq : dist z₂ z₀ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp only [z₂, Fin.sum_univ_two, Real.dist_eq, mkStickE2_apply_0, mkStickE2_apply_1,
        sq_abs]
      nlinarith
    nlinarith [dist_nonneg (x := z₂) (y := z₀)]
  have h1 := hzero z₁ hz₁
  have h2 := hzero z₂ hz₂
  simp only [z₁, z₂, mkStickE2_apply_0, mkStickE2_apply_1] at h1 h2
  have hr2 : (r / 2 : ℝ) ≠ 0 := (half_pos hr).ne'
  have ha1 : a 1 - b 1 = 0 :=
    (mul_eq_zero.1 (by linarith : r / 2 * (a 1 - b 1) = 0)).resolve_left hr2
  have ha0 : a 0 - b 0 = 0 :=
    (mul_eq_zero.1 (by linarith : r / 2 * (a 0 - b 0) = 0)).resolve_left hr2
  exact hab (by ext i; fin_cases i <;> [exact sub_eq_zero.1 ha0; exact sub_eq_zero.1 ha1])

private lemma measurableSet_head_seg (q : StickPoint) (hqH : q.val ∈ stickHeadSet) :
    MeasurableSet {p : StickPoint | p.val ∈ stickHeadSet ∧
      dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val} := by
  have heq : {p : StickPoint | p.val ∈ stickHeadSet ∧
      dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val} =
      {p : StickPoint | p.val ∈ stickHeadSet} ∩
        {p : StickPoint | dist p q + dist q stickNeck = dist p stickNeck} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hpH, hd⟩ ↦ ⟨hpH, ?_⟩, fun ⟨hpH, hd⟩ ↦ ⟨hpH, ?_⟩⟩
    · rw [dist_head_head hpH hqH, dist_head_head hqH stickNeck_mem_head,
        dist_head_head hpH stickNeck_mem_head]
      exact hd
    · rwa [dist_head_head hpH hqH, dist_head_head hqH stickNeck_mem_head,
        dist_head_head hpH stickNeck_mem_head] at hd
  rw [heq]
  exact measurableSet_stickHead.inter
    ((isClosed_eq ((continuous_id.dist continuous_const).add continuous_const)
      (continuous_id.dist continuous_const)).measurableSet)

private lemma cond_volume_head_eq_one {S : Set StickE2} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ stickHeadSet) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤) :
    (cond volume S).map headToStick {p : StickPoint | p.val ∈ stickHeadSet} = 1 := by
  rw [Measure.map_apply measurable_headToStick measurableSet_stickHead,
    ProbabilityTheory.cond_apply hSm volume]
  have hinter : S ∩ (headToStick ⁻¹' {p : StickPoint | p.val ∈ stickHeadSet}) = S := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_left_iff_imp]
    intro hx
    exact headToStick_mem_of_mem (hS_sub hx)
  rw [hinter, ENNReal.inv_mul_cancel hS_pos.ne' hS_lt.ne]

private lemma cond_volume_head_legs_zero {S : Set StickE2} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ stickHeadSet) :
    (cond volume S).map headToStick {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} =
      0 := by
  rw [Measure.map_apply measurable_headToStick measurableSet_stickLegs,
    ProbabilityTheory.cond_apply hSm volume]
  have hinter : S ∩ (headToStick ⁻¹'
      {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet}) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hx hleg
    have h1 : headToStick x ∈ {p : StickPoint | p.val ∈ stickHeadSet} :=
      headToStick_mem_of_mem (hS_sub hx)
    have hdisj := disjoint_left_right_Icc (by norm_num : (0 : ℝ) < 2)
      isUnitSpeedGeodesicOn_stickTorsoGeo
    rw [fig_stickfig_a.1, fig_stickfig_a.2.1] at hdisj
    exact hdisj.le_bot ⟨h1, hleg⟩
  rw [hinter, measure_empty, mul_zero]

private lemma cond_volume_head_sq_lt_one {S U : Set StickE2} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ stickHeadSet) (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤)
    (hUS : U ⊆ S) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {q : StickPoint} (hqH : q.val ∈ stickHeadSet) (hq_ne : q ≠ stickNeck) :
    let S_q : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet ∧
      dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val}
    (cond volume S).map headToStick S_q < 1 := by
  intro S_q
  have hS_q_meas : MeasurableSet S_q := measurableSet_head_seg q hqH
  have hqn_val : q.val ≠ stickNeck.val := fun h ↦ hq_ne (StickPoint.ext h)
  obtain ⟨z, hzU, hz_ne⟩ := exists_mem_open_dist_add_ne q.val stickNeck.val hqn_val hU_open hU_ne
  let seg : Set StickE2 :=
    {p : StickE2 | dist p q.val + dist q.val stickNeck.val = dist p stickNeck.val}
  have hseg_cl : IsClosed seg :=
    isClosed_eq ((continuous_id.dist continuous_const).add continuous_const)
      (continuous_id.dist continuous_const)
  have hU_diff_open : IsOpen (U \ seg) := hU_open.sdiff hseg_cl
  have hU_diff_ne : (U \ seg).Nonempty := ⟨z, hzU, hz_ne⟩
  have hU_diff_pos : 0 < volume (U \ seg) := hU_diff_open.measure_pos volume hU_diff_ne
  have hinter_sub : S ∩ (headToStick ⁻¹' S_q) ⊆ S \ (U \ seg) := by
    intro x ⟨hxS, hxSq⟩
    refine ⟨hxS, fun hxU ↦ hxU.2 ?_⟩
    have hx_eq : (headToStick x).val = x := headToStick_val_of_mem (hS_sub hxS)
    have h2 := hxSq.2
    rw [hx_eq] at h2
    exact h2
  have hdiff_sub : U \ seg ⊆ S := fun _ hx ↦ hUS hx.1
  have hdiff_meas : MeasurableSet (U \ seg) := hU_diff_open.measurableSet
  have hvol_diff : volume (S \ (U \ seg)) < volume S := by
    have hun : (S \ (U \ seg)) ∪ (U \ seg) = S := sdiff_union_of_subset hdiff_sub
    have hdisj : Disjoint (S \ (U \ seg)) (U \ seg) := disjoint_sdiff_self_left
    have hsum : volume (S \ (U \ seg)) + volume (U \ seg) = volume S := by
      rw [← measure_union hdisj hdiff_meas, hun]
    have h1_lt : volume (S \ (U \ seg)) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt hS_lt).ne
    have h2_lt : volume (U \ seg) ≠ ⊤ :=
      ((measure_mono hdiff_sub).trans_lt hS_lt).ne
    have hsum' := ENNReal.toReal_add h1_lt h2_lt
    have hpos' : 0 < (volume (U \ seg)).toReal := ENNReal.toReal_pos hU_diff_pos.ne' h2_lt
    have hlt_real : (volume (S \ (U \ seg))).toReal < (volume S).toReal := by
      rw [← hsum, hsum']; linarith
    exact (ENNReal.toReal_lt_toReal h1_lt hS_lt.ne).1 hlt_real
  have hmap_le : (cond volume S).map headToStick S_q ≤ (volume S)⁻¹ * volume (S \ (U \ seg)) := by
    rw [Measure.map_apply measurable_headToStick hS_q_meas, ProbabilityTheory.cond_apply hSm volume]
    exact mul_le_mul_right (measure_mono hinter_sub) _
  have hmul_lt : (volume S)⁻¹ * volume (S \ (U \ seg)) < 1 := by
    have hinv_ne0 : (volume S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hS_lt.ne
    have hinv_netop : (volume S)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hS_pos.ne'
    calc (volume S)⁻¹ * volume (S \ (U \ seg))
        < (volume S)⁻¹ * volume S := ENNReal.mul_lt_mul_right hinv_ne0 hinv_netop hvol_diff
      _ = 1 := ENNReal.inv_mul_cancel hS_pos.ne' hS_lt.ne
  exact hmap_le.trans_lt hmul_lt

private lemma cond_volume_head_leg_zero {S : Set StickE2} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ stickHeadSet) {A : Set StickPoint}
    (hA_sub : A ⊆ {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet}) :
    (cond volume S).map headToStick A = 0 := by
  have hle : (cond volume S).map headToStick A ≤
      (cond volume S).map headToStick
        {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet} :=
    measure_mono hA_sub
  rw [cond_volume_head_legs_zero hSm hS_sub] at hle
  exact le_antisymm hle bot_le

private lemma mkStickE2_mem_stickHeadSet {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1 / 4) :
    mkStickE2 x y ∈ stickHeadSet := by
  rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖mkStickE2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := mkStickE2_norm_sq x y
  have h1 : ‖mkStickE2 x y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
  nlinarith [norm_nonneg (mkStickE2 x y)]

/-- `fig:stickfig` (e): Equal mass `1/2` distributed uniformly on the upper closed half-disk
`{p ∈ head | p 1 ≥ 0}` together with point masses `1/3` and `1/6` at the two leg bottoms
`stickLeftLegBottom` and `stickRightLegBottom` has Fréchet median set equal to the torso geodesic
segment `stickTorsoGeo '' Icc 0 2`. -/
theorem fig_stickfig_e (o : StickPoint) :
    let upperHalfDisk : Set StickE2 := stickHeadSet ∩ {p : StickE2 | 0 ≤ p 1}
    let P : Measure StickPoint :=
      (1 / 2 : ℝ≥0∞) • (cond volume upperHalfDisk).map headToStick +
        (1 / 3 : ℝ≥0∞) • Measure.dirac stickLeftLegBottom +
        (1 / 6 : ℝ≥0∞) • Measure.dirac stickRightLegBottom
    IsProbabilityMeasure P ∧
      frechetMedians P id o = stickTorsoGeo '' Icc (0 : ℝ) 2 := by
  intro upperHalfDisk P
  set H : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet}
  set L : Set StickPoint := {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet}
  set LL : Set StickPoint := stickLeftLeg '' Ioc (0 : ℝ) stickLegLen
  set RR : Set StickPoint := stickRightLeg '' Ioc (0 : ℝ) stickLegLen
  have hS_meas : MeasurableSet upperHalfDisk :=
    (Metric.isClosed_closedBall.measurableSet).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurableSet
  have hS_sub : upperHalfDisk ⊆ stickHeadSet := inter_subset_left
  let U : Set StickE2 := Metric.ball (0 : StickE2) (1 / 2) ∩ {p : StickE2 | 0 < p 1}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hz₀U : mkStickE2 0 (1 / 4) ∈ U := by
    refine ⟨?_, by simp⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖mkStickE2 0 (1 / 4)‖ ^ 2 = 1 / 16 := by rw [mkStickE2_norm_sq]; norm_num
    nlinarith [norm_nonneg (mkStickE2 0 (1 / 4))]
  have hUS : U ⊆ upperHalfDisk := fun p hp ↦
    ⟨Metric.ball_subset_closedBall hp.1, (show 0 < p 1 from hp.2).le⟩
  have hU_ne : U.Nonempty := ⟨mkStickE2 0 (1 / 4), hz₀U⟩
  have hS_pos : 0 < volume upperHalfDisk :=
    (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hUS)
  have hS_lt : volume upperHalfDisk < ⊤ :=
    (measure_mono hS_sub).trans_lt (Metric.isBounded_closedBall.measure_lt_top)
  have hcond_prob : IsProbabilityMeasure (cond volume upperHalfDisk) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_lt.ne
  have hmap_prob : IsProbabilityMeasure ((cond volume upperHalfDisk).map headToStick) := by
    infer_instance
  have hP_eval : ∀ A : Set StickPoint,
      P A = (1 / 2 : ℝ≥0∞) * (cond volume upperHalfDisk).map headToStick A +
        (1 / 3 : ℝ≥0∞) * Measure.dirac stickLeftLegBottom A +
        (1 / 6 : ℝ≥0∞) * Measure.dirac stickRightLegBottom A := fun A ↦ by
    simp only [P, add_apply, smul_apply, smul_eq_mul]
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h16 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval univ, measure_univ, measure_univ, measure_univ, mul_one, mul_one, mul_one,
      h12, h13, h16, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hLB_mem_LL : stickLeftLegBottom ∈ LL :=
    ⟨stickLegLen, ⟨stickLegLen_pos, le_rfl⟩, stickLeftLeg_len⟩
  have hRB_mem_RR : stickRightLegBottom ∈ RR :=
    ⟨stickLegLen, ⟨stickLegLen_pos, le_rfl⟩, stickRightLeg_len⟩
  have hLB_not_RR : stickLeftLegBottom ∉ RR := by
    rintro ⟨s, hs, heq⟩
    rw [← stickLeftLeg_len] at heq
    have hz := (stickLeftLeg_eq_stickRightLeg_iff ⟨stickLegLen_pos.le, le_rfl⟩
      ⟨hs.1.le, hs.2⟩).1 heq.symm
    linarith [stickLegLen_pos]
  have hRB_not_LL : stickRightLegBottom ∉ LL := by
    rintro ⟨s, hs, heq⟩
    rw [← stickRightLeg_len] at heq
    have hz := (stickLeftLeg_eq_stickRightLeg_iff ⟨hs.1.le, hs.2⟩
      ⟨stickLegLen_pos.le, le_rfl⟩).1 heq
    linarith [stickLegLen_pos]
  have hLB_not_H : stickLeftLegBottom ∉ H := by
    intro h
    have h0 : stickLeftLegBottom.val ∈ stickHeadSet := h
    rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right, stickLeftLegBottom_val] at h0
    have hsq : ‖mkStickE2 (-1 / 2) (-4)‖ ^ 2 = 65 / 4 := by rw [mkStickE2_norm_sq]; norm_num
    nlinarith [norm_nonneg (mkStickE2 (-1 / 2) (-4))]
  have hRB_not_H : stickRightLegBottom ∉ H := by
    intro h
    have h0 : stickRightLegBottom.val ∈ stickHeadSet := h
    rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right, stickRightLegBottom_val] at h0
    have hsq : ‖mkStickE2 (1 / 2) (-4)‖ ^ 2 = 65 / 4 := by rw [mkStickE2_norm_sq]; norm_num
    nlinarith [norm_nonneg (mkStickE2 (1 / 2) (-4))]
  have hLB_mem_L : stickLeftLegBottom ∈ L := by
    rw [← stickLeftLeg_len]; exact stickLeftLeg_mem_legs ⟨stickLegLen_pos.le, le_rfl⟩
  have hRB_mem_L : stickRightLegBottom ∈ L := by
    rw [← stickRightLeg_len]; exact stickRightLeg_mem_legs ⟨stickLegLen_pos.le, le_rfl⟩
  have hLL_sub_L : LL ⊆ L := by
    rintro _ ⟨s, hs, rfl⟩; exact stickLeftLeg_mem_legs ⟨hs.1.le, hs.2⟩
  have hRR_sub_L : RR ⊆ L := by
    rintro _ ⟨s, hs, rfl⟩; exact stickRightLeg_mem_legs ⟨hs.1.le, hs.2⟩
  have hHead : P.real H = 1 / 2 := by
    rw [Measure.real_def, hP_eval H,
      cond_volume_head_eq_one hS_meas hS_sub hS_pos hS_lt,
      Measure.dirac_apply' _ measurableSet_stickHead,
      Measure.dirac_apply' _ measurableSet_stickHead,
      indicator_of_notMem hLB_not_H, indicator_of_notMem hRB_not_H,
      mul_one, mul_zero, mul_zero, add_zero, add_zero, h12]
    norm_num
  have hLegs : P.real L = 1 / 2 := by
    rw [Measure.real_def, hP_eval L,
      cond_volume_head_legs_zero hS_meas hS_sub,
      Measure.dirac_apply' _ measurableSet_stickLegs,
      Measure.dirac_apply' _ measurableSet_stickLegs,
      indicator_of_mem hLB_mem_L, indicator_of_mem hRB_mem_L]
    change ((1 / 2 : ℝ≥0∞) * 0 + (1 / 3 : ℝ≥0∞) * 1 + (1 / 6 : ℝ≥0∞) * 1).toReal = 1 / 2
    rw [mul_zero, zero_add, mul_one, mul_one,
      h13, h16, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hLL : P.real LL < 1 / 2 := by
    rw [Measure.real_def, hP_eval LL,
      cond_volume_head_leg_zero hS_meas hS_sub hLL_sub_L,
      Measure.dirac_apply' _ measurableSet_stickLeftLeg_Ioc,
      Measure.dirac_apply' _ measurableSet_stickLeftLeg_Ioc,
      indicator_of_mem hLB_mem_LL, indicator_of_notMem hRB_not_LL]
    change ((1 / 2 : ℝ≥0∞) * 0 + (1 / 3 : ℝ≥0∞) * 1 + (1 / 6 : ℝ≥0∞) * 0).toReal < 1 / 2
    rw [mul_zero, zero_add, mul_one, mul_zero, add_zero,
      h13, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hRR : P.real RR < 1 / 2 := by
    rw [Measure.real_def, hP_eval RR,
      cond_volume_head_leg_zero hS_meas hS_sub hRR_sub_L,
      Measure.dirac_apply' _ measurableSet_stickRightLeg_Ioc,
      Measure.dirac_apply' _ measurableSet_stickRightLeg_Ioc,
      indicator_of_notMem hLB_not_RR, indicator_of_mem hRB_mem_RR]
    change ((1 / 2 : ℝ≥0∞) * 0 + (1 / 3 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 1).toReal < 1 / 2
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_one,
      h16, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hhead : ∀ q : StickPoint, q.val ∈ stickHeadSet → q ≠ stickNeck →
      P.real {p : StickPoint | p.val ∈ stickHeadSet ∧
        dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val} < 1 / 2 := by
    intro q hqH hq_ne
    set S_q : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet ∧
      dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val}
    have hS_q_meas : MeasurableSet S_q := measurableSet_head_seg q hqH
    have hS_q_sub : S_q ⊆ H := fun _ hp ↦ hp.1
    have hLB_not_Sq : stickLeftLegBottom ∉ S_q := fun h ↦ hLB_not_H (hS_q_sub h)
    have hRB_not_Sq : stickRightLegBottom ∉ S_q := fun h ↦ hRB_not_H (hS_q_sub h)
    have hlt_one := cond_volume_head_sq_lt_one hS_meas hS_sub hS_pos hS_lt hUS hU_open hU_ne
      hqH hq_ne
    have hm_lt : ((cond volume upperHalfDisk).map headToStick S_q).toReal < 1 := by
      have h1_lt : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      simpa using (ENNReal.toReal_strict_mono h1_lt) hlt_one
    rw [Measure.real_def, hP_eval S_q,
      Measure.dirac_apply' _ hS_q_meas, Measure.dirac_apply' _ hS_q_meas,
      indicator_of_notMem hLB_not_Sq, indicator_of_notMem hRB_not_Sq,
      mul_zero, mul_zero, add_zero, add_zero, ENNReal.toReal_mul, h12,
      ENNReal.toReal_ofReal (by norm_num)]
    linarith
  exact ⟨hP_prob, (fig_stickfig_half_head_half_legs o hHead hLegs).2 ⟨hLL, hRR, hhead⟩⟩

/-- `fig:stickfig` (g): Mixed distribution on `StickPoint` placing total mass `1/2` on the head
(`1/6` uniform on `[-0.35, -0.05] × [0, 0.3]`, `1/6` Dirac at `(0.25, 0.1)`, `1/6` uniform on
`[-0.3, 0.3] × {-0.3}`) and total mass `1/2` on the legs (`1/4` uniform along the right leg and
`1/4` Dirac at the left leg bottom) has Fréchet median set equal to `stickTorsoGeo '' Icc 0 2`. -/
theorem fig_stickfig_g (o : StickPoint) :
    let rectHead : Set StickE2 :=
      {p : StickE2 | p 0 ∈ Icc (-0.35 : ℝ) (-0.05) ∧ p 1 ∈ Icc (0 : ℝ) 0.3}
    let segHead : Set ℝ := Icc (-0.3 : ℝ) 0.3
    let segMap : ℝ → StickPoint := fun x ↦ headToStick (mkStickE2 x (-0.3))
    let ptHead : StickPoint := headToStick (mkStickE2 0.25 0.1)
    let P : Measure StickPoint :=
      (1 / 6 : ℝ≥0∞) • (cond volume rectHead).map headToStick +
        (1 / 6 : ℝ≥0∞) • Measure.dirac ptHead +
        (1 / 6 : ℝ≥0∞) • (cond volume segHead).map segMap +
        (1 / 4 : ℝ≥0∞) • (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg +
        (1 / 4 : ℝ≥0∞) • Measure.dirac stickLeftLegBottom
    IsProbabilityMeasure P ∧
      frechetMedians P id o = stickTorsoGeo '' Icc (0 : ℝ) 2 := by
  intro rectHead segHead segMap ptHead P
  set H : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet}
  set L : Set StickPoint := {p : StickPoint | p.val ∈ stickLeftLegSet ∪ stickRightLegSet}
  set LL : Set StickPoint := stickLeftLeg '' Ioc (0 : ℝ) stickLegLen
  set RR : Set StickPoint := stickRightLeg '' Ioc (0 : ℝ) stickLegLen
  have hrect_sub : rectHead ⊆ stickHeadSet := fun p hp ↦ by
    have hp0 : p 0 ^ 2 ≤ 0.35 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
    have hp1 : p 1 ^ 2 ≤ 0.3 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
    have hsq : ‖p‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg p]
  have hrect_meas : MeasurableSet rectHead := by
    have heq : rectHead = (fun p : StickE2 ↦ p 0) ⁻¹' Icc (-0.35 : ℝ) (-0.05) ∩
        (fun p : StickE2 ↦ p 1) ⁻¹' Icc (0 : ℝ) 0.3 := rfl
    rw [heq]
    exact (measurableSet_Icc.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  let U : Set StickE2 :=
    {p : StickE2 | p 0 ∈ Ioo (-0.35 : ℝ) (-0.05) ∧ p 1 ∈ Ioo (0 : ℝ) 0.3}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hU_ne : U.Nonempty := ⟨mkStickE2 (-0.2) 0.15, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩
  have hU_sub : U ⊆ rectHead := fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hrect_pos : 0 < volume rectHead :=
    (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hU_sub)
  have hrect_lt : volume rectHead < ⊤ :=
    (measure_mono hrect_sub).trans_lt Metric.isBounded_closedBall.measure_lt_top
  have hcond_rect_prob : IsProbabilityMeasure (cond volume rectHead) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hrect_pos.ne' hrect_lt.ne
  have hrect_map_prob : IsProbabilityMeasure ((cond volume rectHead).map headToStick) := by
    infer_instance
  have hseg_pos : 0 < volume segHead := by
    rw [Real.volume_Icc]; norm_num
  have hseg_lt : volume segHead < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hcond_seg_prob : IsProbabilityMeasure (cond volume segHead) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hseg_pos.ne' hseg_lt.ne
  have hsegMap_meas : Measurable segMap := by
    have hcont_mk : Continuous fun x : ℝ ↦ mkStickE2 x (-0.3) := by
      refine continuous_iff_continuousAt.2 fun x ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
      have hsq : dist (mkStickE2 y (-0.3)) (mkStickE2 x (-0.3)) ^ 2 = (y - x) ^ 2 := by
        rw [mkStickE2_dist_sq]; ring
      rw [Real.dist_eq] at hy
      have hsq' : dist (mkStickE2 y (-0.3)) (mkStickE2 x (-0.3)) ^ 2 < ε ^ 2 := by
        have hy' : |y - x| ^ 2 < ε ^ 2 := (sq_lt_sq₀ (abs_nonneg _) hε.le).2 hy
        rw [sq_abs] at hy'
        linarith
      nlinarith [dist_nonneg (x := mkStickE2 y (-0.3)) (y := mkStickE2 x (-0.3))]
    exact measurable_headToStick.comp hcont_mk.measurable
  have hseg_map_prob : IsProbabilityMeasure ((cond volume segHead).map segMap) := by
    infer_instance
  have hleg_pos : 0 < volume (Ioc (0 : ℝ) stickLegLen) := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]
    exact stickLegLen_pos
  have hleg_lt : volume (Ioc (0 : ℝ) stickLegLen) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hcond_leg_prob : IsProbabilityMeasure (cond volume (Ioc (0 : ℝ) stickLegLen)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hleg_pos.ne' hleg_lt.ne
  have hleg_map_prob : IsProbabilityMeasure ((cond volume (Ioc (0 : ℝ) stickLegLen)).map
      stickRightLeg) := by
    infer_instance
  have hP_eval : ∀ A : Set StickPoint,
      P A = (1 / 6 : ℝ≥0∞) * (cond volume rectHead).map headToStick A +
        (1 / 6 : ℝ≥0∞) * Measure.dirac ptHead A +
        (1 / 6 : ℝ≥0∞) * (cond volume segHead).map segMap A +
        (1 / 4 : ℝ≥0∞) * (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg A +
        (1 / 4 : ℝ≥0∞) * Measure.dirac stickLeftLegBottom A := fun A ↦ by
    simp only [P, add_apply, smul_apply, smul_eq_mul]
  have h16 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h16_three : (1 / 6 : ℝ≥0∞) + 1 / 6 + 1 / 6 = 1 / 2 := by
    rw [h16, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [show (1 / 6 : ℝ) + 1 / 6 + 1 / 6 = 1 / 2 by norm_num, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h14_two : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
    rw [h14, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval univ, measure_univ, measure_univ, measure_univ, measure_univ, measure_univ]
    simp only [mul_one]
    rw [h16_three,
      show (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = (1 / 2 : ℝ≥0∞) + (1 / 4 + 1 / 4) by ac_rfl,
      h14_two, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hptHead_mem : ptHead ∈ H :=
    headToStick_mem_of_mem (mkStickE2_mem_stickHeadSet (by norm_num))
  have hseg_sub : ∀ x ∈ segHead, mkStickE2 x (-0.3) ∈ stickHeadSet := fun x hx ↦
    mkStickE2_mem_stickHeadSet (by nlinarith [hx.1, hx.2])
  have hsegMap_mem : ∀ x ∈ segHead, segMap x ∈ H := fun x hx ↦
    headToStick_mem_of_mem (hseg_sub x hx)
  have hseg_H_eq : (cond volume segHead).map segMap H = 1 := by
    rw [Measure.map_apply hsegMap_meas measurableSet_stickHead,
      ProbabilityTheory.cond_apply measurableSet_Icc volume]
    have hinter : segHead ∩ (segMap ⁻¹' H) = segHead := by
      ext x
      simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
      exact hsegMap_mem x
    rw [hinter, ENNReal.inv_mul_cancel hseg_pos.ne' hseg_lt.ne]
  have hHL_disj : Disjoint H L := by
    have hdisj := disjoint_left_right_Icc (by norm_num : (0 : ℝ) < 2)
      isUnitSpeedGeodesicOn_stickTorsoGeo
    rwa [fig_stickfig_a.1, fig_stickfig_a.2.1] at hdisj
  have hptHead_not_L : ptHead ∉ L := fun h ↦ hHL_disj.le_bot ⟨hptHead_mem, h⟩
  have hseg_L_zero : (cond volume segHead).map segMap L = 0 := by
    rw [Measure.map_apply hsegMap_meas measurableSet_stickLegs,
      ProbabilityTheory.cond_apply measurableSet_Icc volume]
    have hinter : segHead ∩ (segMap ⁻¹' L) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hx hxL
      exact hHL_disj.le_bot ⟨hsegMap_mem x hx, hxL⟩
    rw [hinter, measure_empty, mul_zero]
  have hleg_L_eq : (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg L = 1 := by
    rw [Measure.map_apply measurable_stickRightLeg measurableSet_stickLegs,
      ProbabilityTheory.cond_apply measurableSet_Ioc volume]
    have hinter : Ioc (0 : ℝ) stickLegLen ∩ (stickRightLeg ⁻¹' L) = Ioc (0 : ℝ) stickLegLen := by
      ext s
      simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
      intro hs
      exact stickRightLeg_mem_legs ⟨hs.1.le, hs.2⟩
    rw [hinter, ENNReal.inv_mul_cancel hleg_pos.ne' hleg_lt.ne]
  have hleg_H_zero : (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg H = 0 := by
    rw [Measure.map_apply measurable_stickRightLeg measurableSet_stickHead,
      ProbabilityTheory.cond_apply measurableSet_Ioc volume]
    have hinter : Ioc (0 : ℝ) stickLegLen ∩ (stickRightLeg ⁻¹' H) = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hs hsH
      exact hHL_disj.le_bot ⟨hsH, stickRightLeg_mem_legs ⟨hs.1.le, hs.2⟩⟩
    rw [hinter, measure_empty, mul_zero]
  have hLB_mem_LL : stickLeftLegBottom ∈ LL :=
    ⟨stickLegLen, ⟨stickLegLen_pos, le_rfl⟩, stickLeftLeg_len⟩
  have hLB_not_RR : stickLeftLegBottom ∉ RR := by
    rintro ⟨s, hs, heq⟩
    rw [← stickLeftLeg_len] at heq
    have hz := (stickLeftLeg_eq_stickRightLeg_iff ⟨stickLegLen_pos.le, le_rfl⟩
      ⟨hs.1.le, hs.2⟩).1 heq.symm
    linarith [stickLegLen_pos]
  have hLB_mem_L : stickLeftLegBottom ∈ L := by
    rw [← stickLeftLeg_len]; exact stickLeftLeg_mem_legs ⟨stickLegLen_pos.le, le_rfl⟩
  have hLB_not_H : stickLeftLegBottom ∉ H := fun h ↦ hHL_disj.le_bot ⟨h, hLB_mem_L⟩
  have hRR_sub_L : RR ⊆ L := by
    rintro _ ⟨s, hs, rfl⟩; exact stickRightLeg_mem_legs ⟨hs.1.le, hs.2⟩
  have hLL_sub_L : LL ⊆ L := by
    rintro _ ⟨s, hs, rfl⟩; exact stickLeftLeg_mem_legs ⟨hs.1.le, hs.2⟩
  have hleg_LL_zero : (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg LL = 0 := by
    rw [Measure.map_apply measurable_stickRightLeg measurableSet_stickLeftLeg_Ioc,
      ProbabilityTheory.cond_apply measurableSet_Ioc volume]
    have hinter : Ioc (0 : ℝ) stickLegLen ∩ (stickRightLeg ⁻¹' LL) = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      rintro hs ⟨s', hs', heq⟩
      have hz := (stickLeftLeg_eq_stickRightLeg_iff ⟨hs'.1.le, hs'.2⟩
        ⟨hs.1.le, hs.2⟩).1 heq
      linarith [hs.1]
    rw [hinter, measure_empty, mul_zero]
  have hleg_RR_eq : (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg RR = 1 := by
    rw [Measure.map_apply measurable_stickRightLeg measurableSet_stickRightLeg_Ioc,
      ProbabilityTheory.cond_apply measurableSet_Ioc volume]
    have hinter : Ioc (0 : ℝ) stickLegLen ∩ (stickRightLeg ⁻¹' RR) = Ioc (0 : ℝ) stickLegLen := by
      ext s
      simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
      intro hs
      exact ⟨s, hs, rfl⟩
    rw [hinter, ENNReal.inv_mul_cancel hleg_pos.ne' hleg_lt.ne]
  have hseg_LL_zero : (cond volume segHead).map segMap LL = 0 := by
    rw [Measure.map_apply hsegMap_meas measurableSet_stickLeftLeg_Ioc,
      ProbabilityTheory.cond_apply measurableSet_Icc volume]
    have hinter : segHead ∩ (segMap ⁻¹' LL) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hx hxLL
      exact hHL_disj.le_bot ⟨hsegMap_mem x hx, hLL_sub_L hxLL⟩
    rw [hinter, measure_empty, mul_zero]
  have hseg_RR_zero : (cond volume segHead).map segMap RR = 0 := by
    rw [Measure.map_apply hsegMap_meas measurableSet_stickRightLeg_Ioc,
      ProbabilityTheory.cond_apply measurableSet_Icc volume]
    have hinter : segHead ∩ (segMap ⁻¹' RR) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hx hxRR
      exact hHL_disj.le_bot ⟨hsegMap_mem x hx, hRR_sub_L hxRR⟩
    rw [hinter, measure_empty, mul_zero]
  have hHead : P.real H = 1 / 2 := by
    rw [Measure.real_def, hP_eval H,
      cond_volume_head_eq_one hrect_meas hrect_sub hrect_pos hrect_lt, hseg_H_eq, hleg_H_zero,
      Measure.dirac_apply' _ measurableSet_stickHead,
      Measure.dirac_apply' _ measurableSet_stickHead,
      indicator_of_mem hptHead_mem, indicator_of_notMem hLB_not_H]
    change ((1 / 6 : ℝ≥0∞) * 1 + (1 / 6 : ℝ≥0∞) * 1 + (1 / 6 : ℝ≥0∞) * 1 +
      (1 / 4 : ℝ≥0∞) * 0 + (1 / 4 : ℝ≥0∞) * 0).toReal = 1 / 2
    simp only [mul_one, mul_zero, add_zero]
    rw [h16_three]
    norm_num
  have hLegs : P.real L = 1 / 2 := by
    rw [Measure.real_def, hP_eval L,
      cond_volume_head_legs_zero hrect_meas hrect_sub, hseg_L_zero, hleg_L_eq,
      Measure.dirac_apply' _ measurableSet_stickLegs,
      Measure.dirac_apply' _ measurableSet_stickLegs,
      indicator_of_notMem hptHead_not_L, indicator_of_mem hLB_mem_L]
    change ((1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 +
      (1 / 4 : ℝ≥0∞) * 1 + (1 / 4 : ℝ≥0∞) * 1).toReal = 1 / 2
    simp only [mul_zero, mul_one, zero_add]
    rw [h14_two]
    norm_num
  have hLL : P.real LL < 1 / 2 := by
    have hpt_not_LL : ptHead ∉ LL := fun h ↦ hHL_disj.le_bot ⟨hptHead_mem, hLL_sub_L h⟩
    rw [Measure.real_def, hP_eval LL,
      cond_volume_head_leg_zero hrect_meas hrect_sub hLL_sub_L,
      hseg_LL_zero, hleg_LL_zero,
      Measure.dirac_apply' _ measurableSet_stickLeftLeg_Ioc,
      Measure.dirac_apply' _ measurableSet_stickLeftLeg_Ioc,
      indicator_of_notMem hpt_not_LL, indicator_of_mem hLB_mem_LL]
    change ((1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 +
      (1 / 4 : ℝ≥0∞) * 0 + (1 / 4 : ℝ≥0∞) * 1).toReal < 1 / 2
    simp only [mul_zero, mul_one, zero_add, h14,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hRR : P.real RR < 1 / 2 := by
    have hpt_not_RR : ptHead ∉ RR := fun h ↦ hHL_disj.le_bot ⟨hptHead_mem, hRR_sub_L h⟩
    rw [Measure.real_def, hP_eval RR,
      cond_volume_head_leg_zero hrect_meas hrect_sub hRR_sub_L,
      hseg_RR_zero, hleg_RR_eq,
      Measure.dirac_apply' _ measurableSet_stickRightLeg_Ioc,
      Measure.dirac_apply' _ measurableSet_stickRightLeg_Ioc,
      indicator_of_notMem hpt_not_RR, indicator_of_notMem hLB_not_RR]
    change ((1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 + (1 / 6 : ℝ≥0∞) * 0 +
      (1 / 4 : ℝ≥0∞) * 1 + (1 / 4 : ℝ≥0∞) * 0).toReal < 1 / 2
    simp only [mul_zero, mul_one, zero_add, add_zero, h14,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hhead : ∀ q : StickPoint, q.val ∈ stickHeadSet → q ≠ stickNeck →
      P.real {p : StickPoint | p.val ∈ stickHeadSet ∧
        dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val} < 1 / 2 := by
    intro q hqH hq_ne
    set S_q : Set StickPoint := {p : StickPoint | p.val ∈ stickHeadSet ∧
      dist p.val q.val + dist q.val stickNeck.val = dist p.val stickNeck.val}
    have hS_q_meas : MeasurableSet S_q := measurableSet_head_seg q hqH
    have hS_q_sub : S_q ⊆ H := fun _ hp ↦ hp.1
    have hlt_one := cond_volume_head_sq_lt_one hrect_meas hrect_sub hrect_pos hrect_lt
      hU_sub hU_open hU_ne hqH hq_ne
    have h_m1_lt : ((cond volume rectHead).map headToStick S_q).toReal < 1 := by
      have h1_lt : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      simpa using (ENNReal.toReal_strict_mono h1_lt) hlt_one
    have hm3_le : ((cond volume segHead).map segMap S_q).toReal ≤ 1 := by
      have h1 : (cond volume segHead).map segMap S_q ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq measure_univ
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hm4_eq : ((cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg S_q) = 0 := by
      have h1 : (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg S_q ≤
          (cond volume (Ioc (0 : ℝ) stickLegLen)).map stickRightLeg H := measure_mono hS_q_sub
      rw [hleg_H_zero] at h1
      exact le_antisymm h1 bot_le
    have hLB_not_Sq : stickLeftLegBottom ∉ S_q := fun h ↦ hLB_not_H (hS_q_sub h)
    rw [Measure.real_def, hP_eval S_q, hm4_eq, mul_zero, add_zero,
      Measure.dirac_apply' _ hS_q_meas, Measure.dirac_apply' _ hS_q_meas,
      indicator_of_notMem hLB_not_Sq, mul_zero, add_zero]
    have hn1 : (1 / 6 : ℝ≥0∞) * (cond volume rectHead).map headToStick S_q ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) ((lt_of_le_of_lt (measure_mono (subset_univ _)) (by simp)).ne)
    have hn2 : (1 / 6 : ℝ≥0∞) * (S_q.indicator 1 ptHead) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (by by_cases hp : ptHead ∈ S_q <;> simp [hp])
    have hn3 : (1 / 6 : ℝ≥0∞) * (cond volume segHead).map segMap S_q ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) ((lt_of_le_of_lt (measure_mono (subset_univ _)) (by simp)).ne)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hn1, hn2⟩) hn3,
      ENNReal.toReal_add hn1 hn2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      h16, ENNReal.toReal_ofReal (by norm_num)]
    have hm2_le' : ((S_q.indicator (1 : StickPoint → ℝ≥0∞) ptHead)).toReal ≤ 1 := by
      by_cases hp : ptHead ∈ S_q <;> simp [hp]
    linarith
  exact ⟨hP_prob, (fig_stickfig_half_head_half_legs o hHead hLegs).2 ⟨hLL, hRR, hhead⟩⟩

end StickFigureContinuousExamples

end

end Papers.arxiv_2310_13668
