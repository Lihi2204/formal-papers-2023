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

public import Papers.arxiv_2310_13668.StickFigureSpace

/-!
# Stick-Figure Gluing Bijection and Hadamard Metric Instance

Formalization of the bijection `stickToGlued` / `gluedToStick` between `StickPoint` and
`GluedStick`, the induced intrinsic path metric, `CompleteSpace`, `IsHadamardCN`,
`TauCeti.IsCATZeroSpace`, and Borel measurable space instances on `StickPoint` from Figure
`fig:stickfig` (`sec_varineq_hadamard_median.tex:362-506`) of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

section StickFigureBijection

lemma not_mem_stickHeadSet_of_gt {p : StickE2}
    (h : (1 / 2 : ℝ) ^ 2 < p 0 ^ 2 + p 1 ^ 2) : p ∉ stickHeadSet := by
  rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right, not_le]
  have hsq : (1 / 2 : ℝ) ^ 2 < ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    exact h
  nlinarith [norm_nonneg p]

lemma mem_stickFigureSet_cases {p : StickE2} (hp : p ∈ stickFigureSet) :
    p ∈ stickHeadSet ∨
      (p 0 = 0 ∧ p 1 ∈ Ico (-1 : ℝ) (-1 / 2)) ∨
      (p 0 = 0 ∧ p 1 ∈ Ico (-5 / 2 : ℝ) (-1)) ∨
      (p 1 = -1 ∧ p 0 ∈ Ico (-1 / 2 : ℝ) 0) ∨
      (p 1 = -1 ∧ p 0 ∈ Ioc (0 : ℝ) (1 / 2)) ∨
      (∃ t ∈ Ioc (0 : ℝ) (1 / 2), p 0 = -t ∧ p 1 = -5 / 2 - 3 * t) ∨
      (∃ t ∈ Ioc (0 : ℝ) (1 / 2), p 0 = t ∧ p 1 = -5 / 2 - 3 * t) := by
  rcases hp with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · rcases h with ⟨h0, h1⟩
    rcases eq_or_lt_of_le h1.2 with heq | hlt
    · left
      rw [stickHeadSet_def, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, heq]; norm_num
      nlinarith [norm_nonneg p]
    · rcases lt_or_ge (p 1) (-1) with hlt1 | hge1
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h1.1, hlt1⟩))
      · exact Or.inr (Or.inl ⟨h0, hge1, hlt⟩)
  · rcases h with ⟨h1, h0⟩
    rcases lt_or_eq_of_le h0.2 with hlt0 | heq0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h0.1, hlt0⟩)))
    · exact Or.inr (Or.inl ⟨heq0, by rw [h1]; exact ⟨le_rfl, by norm_num⟩⟩)
  · rcases h with ⟨h1, h0⟩
    rcases eq_or_lt_of_le h0.1 with heq0 | hgt0
    · exact Or.inr (Or.inl ⟨heq0.symm, by rw [h1]; exact ⟨le_rfl, by norm_num⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hgt0, h0.2⟩))))
  · rcases h with ⟨t, ht, h0, h1⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, ⟨by linarith, by rw [h1]; norm_num⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ⟨ht_pos, ht.2⟩, h0, h1⟩)))))
  · rcases h with ⟨t, ht, h0, h1⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, ⟨by linarith, by rw [h1]; norm_num⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ⟨ht_pos, ht.2⟩, h0, h1⟩)))))

/-- Map from `StickPoint` to the glued Hadamard space `GluedStick`. -/
def stickToGlued (x : StickPoint) : GluedStick := by
  classical
  exact if h1 : x.val ∈ stickHeadSet then gHead ⟨x.val, h1⟩
  else if h2 : x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2) then
    gUpperTorso ⟨-1 / 2 - x.val 1, by linarith [h2.2.2], by linarith [h2.2.1]⟩
  else if h3 : x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1) then
    gLowerTorso ⟨-1 - x.val 1, by linarith [h3.2.2], by linarith [h3.2.1]⟩
  else if h4 : x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0 then
    gLeftArm ⟨-x.val 0, by linarith [h4.2.2], by linarith [h4.2.1]⟩
  else if h5 : x.val 1 = -1 ∧ x.val 0 ∈ Ioc (0 : ℝ) (1 / 2) then
    gRightArm ⟨x.val 0, by linarith [h5.2.1], h5.2.2⟩
  else if h6 : x.val 0 < 0 then
    gLeftLeg ⟨min stickLegLen (Real.sqrt 10 * (-x.val 0)),
      le_min stickLegLen_pos.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith)), min_le_left _ _⟩
  else
    gRightLeg ⟨min stickLegLen (Real.sqrt 10 * x.val 0),
      le_min stickLegLen_pos.le (mul_nonneg (Real.sqrt_nonneg _) (not_lt.1 h6)), min_le_left _ _⟩

lemma stickToGlued_of_mem_head {x : StickPoint} (h1 : x.val ∈ stickHeadSet) :
    stickToGlued x = gHead ⟨x.val, h1⟩ := by
  classical
  unfold stickToGlued; exact dite_eq_left h1

private lemma stickToGlued_of_upperTorso {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (h2 : x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)) :
    stickToGlued x =
      gUpperTorso ⟨-1 / 2 - x.val 1, by linarith [h2.2.2], by linarith [h2.2.1]⟩ := by
  classical
  unfold stickToGlued; rw [dite_eq_right nh1, dite_eq_left h2]

private lemma stickToGlued_of_lowerTorso {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)))
    (h3 : x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1)) :
    stickToGlued x = gLowerTorso ⟨-1 - x.val 1, by linarith [h3.2.2], by linarith [h3.2.1]⟩ := by
  classical
  unfold stickToGlued; rw [dite_eq_right nh1, dite_eq_right nh2, dite_eq_left h3]

private lemma stickToGlued_of_leftArm {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)))
    (nh3 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1)))
    (h4 : x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0) :
    stickToGlued x = gLeftArm ⟨-x.val 0, by linarith [h4.2.2], by linarith [h4.2.1]⟩ := by
  classical
  unfold stickToGlued
  rw [dite_eq_right nh1, dite_eq_right nh2, dite_eq_right nh3, dite_eq_left h4]

private lemma stickToGlued_of_rightArm {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)))
    (nh3 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1)))
    (nh4 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0))
    (h5 : x.val 1 = -1 ∧ x.val 0 ∈ Ioc (0 : ℝ) (1 / 2)) :
    stickToGlued x = gRightArm ⟨x.val 0, by linarith [h5.2.1], h5.2.2⟩ := by
  classical
  unfold stickToGlued
  rw [dite_eq_right nh1, dite_eq_right nh2, dite_eq_right nh3, dite_eq_right nh4, dite_eq_left h5]

private lemma stickToGlued_of_leftLeg {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)))
    (nh3 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1)))
    (nh4 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0))
    (nh5 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ioc (0 : ℝ) (1 / 2)))
    (h6 : x.val 0 < 0) :
    stickToGlued x = gLeftLeg ⟨min stickLegLen (Real.sqrt 10 * (-x.val 0)),
      le_min stickLegLen_pos.le (mul_nonneg (Real.sqrt_nonneg _) (by linarith)),
      min_le_left _ _⟩ := by
  classical
  unfold stickToGlued
  rw [dite_eq_right nh1, dite_eq_right nh2, dite_eq_right nh3, dite_eq_right nh4,
    dite_eq_right nh5, dite_eq_left h6]

private lemma stickToGlued_of_rightLeg {x : StickPoint} (nh1 : x.val ∉ stickHeadSet)
    (nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)))
    (nh3 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-5 / 2 : ℝ) (-1)))
    (nh4 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0))
    (nh5 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ioc (0 : ℝ) (1 / 2)))
    (nh6 : ¬ x.val 0 < 0) :
    stickToGlued x = gRightLeg ⟨min stickLegLen (Real.sqrt 10 * x.val 0),
      le_min stickLegLen_pos.le (mul_nonneg (Real.sqrt_nonneg _) (not_lt.1 nh6)),
      min_le_left _ _⟩ := by
  classical
  unfold stickToGlued
  rw [dite_eq_right nh1, dite_eq_right nh2, dite_eq_right nh3, dite_eq_right nh4,
    dite_eq_right nh5, dite_eq_right nh6]

lemma gluedToStick_leftInv (x : StickPoint) : gluedToStick (stickToGlued x) = x := by
  rcases mem_stickFigureSet_cases x.2 with
    h1 | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨t, ht, h0, h1⟩ | ⟨t, ht, h0, h1⟩
  · apply StickPoint.ext; rw [stickToGlued_of_mem_head h1, gluedToStick_gHead]
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h0]; nlinarith [h1.2])
    apply StickPoint.ext
    rw [stickToGlued_of_upperTorso nh1 ⟨h0, h1⟩, gluedToStick_gUpperTorso]
    exact (stickE2_eq_of_coords h0 (by ring)).symm
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h0]; nlinarith [h1.2])
    have nh2 : ¬ (x.val 0 = 0 ∧ x.val 1 ∈ Ico (-1 : ℝ) (-1 / 2)) :=
      fun h ↦ not_lt.2 h.2.1 h1.2
    apply StickPoint.ext
    rw [stickToGlued_of_lowerTorso nh1 nh2 ⟨h0, h1⟩, gluedToStick_gLowerTorso]
    exact (stickE2_eq_of_coords h0 (by ring)).symm
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h1]; nlinarith [sq_nonneg (x.val 0)])
    have nh0 : x.val 0 ≠ 0 := h0.2.ne
    apply StickPoint.ext
    rw [stickToGlued_of_leftArm nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) ⟨h1, h0⟩,
      gluedToStick_gLeftArm]
    exact (stickE2_eq_of_coords (by ring) h1).symm
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h1]; nlinarith [sq_nonneg (x.val 0)])
    have nh0 : x.val 0 ≠ 0 := h0.1.ne'
    have nh4 : ¬ (x.val 1 = -1 ∧ x.val 0 ∈ Ico (-1 / 2 : ℝ) 0) :=
      fun h ↦ h0.1.not_ge h.2.2.le
    apply StickPoint.ext
    rw [stickToGlued_of_rightArm nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) nh4 ⟨h1, h0⟩,
      gluedToStick_gRightArm]
    exact (stickE2_eq_of_coords rfl h1).symm
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h0, h1]; nlinarith [ht.1])
    have nh0 : x.val 0 ≠ 0 := by linarith [ht.1]
    have nhy : x.val 1 ≠ -1 := by linarith [ht.1]
    have hxlt : x.val 0 < 0 := by linarith [ht.1]
    have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hmin : min stickLegLen (Real.sqrt 10 * (-x.val 0)) = Real.sqrt 10 * (-x.val 0) := by
      apply min_eq_right; rw [stickLegLen_def]; have : -x.val 0 ≤ 1 / 2 := by linarith [ht.2]
      nlinarith
    apply StickPoint.ext
    rw [stickToGlued_of_leftLeg nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) (fun h ↦ nhy h.1)
      (fun h ↦ nhy h.1) hxlt, gluedToStick_gLeftLeg]
    dsimp; rw [hmin, mul_div_cancel_left₀ _ hsq10.ne']
    exact (stickE2_eq_of_coords (by linarith) (by linarith)).symm
  · have nh1 : x.val ∉ stickHeadSet :=
      not_mem_stickHeadSet_of_gt (by rw [h0, h1]; nlinarith [ht.1])
    have nh0 : x.val 0 ≠ 0 := by linarith [ht.1]
    have nhy : x.val 1 ≠ -1 := by linarith [ht.1]
    have hxlt : ¬ x.val 0 < 0 := not_lt.2 (by linarith [ht.1])
    have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hmin : min stickLegLen (Real.sqrt 10 * x.val 0) = Real.sqrt 10 * x.val 0 := by
      apply min_eq_right; rw [stickLegLen_def]; have : x.val 0 ≤ 1 / 2 := by linarith [ht.2]
      nlinarith
    apply StickPoint.ext
    rw [stickToGlued_of_rightLeg nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) (fun h ↦ nhy h.1)
      (fun h ↦ nhy h.1) hxlt, gluedToStick_gRightLeg]
    dsimp; rw [hmin, mul_div_cancel_left₀ _ hsq10.ne']
    exact (stickE2_eq_of_coords (by linarith) (by linarith)).symm

lemma stickToGlued_injective : Function.Injective stickToGlued := fun a b h ↦ by
  have := congrArg gluedToStick h
  rwa [gluedToStick_leftInv, gluedToStick_leftInv] at this

private lemma stickToGlued_gUpperTorso {s : Seg (1 / 2)} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gUpperTorso s)) = gUpperTorso s := by
  have hval := gluedToStick_gUpperTorso s
  have nh1 : (gluedToStick (gUpperTorso s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith)
  have h2 : (gluedToStick (gUpperTorso s)).val 0 = 0 ∧
      (gluedToStick (gUpperTorso s)).val 1 ∈ Ico (-1 : ℝ) (-1 / 2) := by
    rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]
    exact ⟨rfl, by linarith [s.2.2], by linarith⟩
  rw [stickToGlued_of_upperTorso nh1 h2]
  refine congrArg gUpperTorso (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_1]; ring

private lemma stickToGlued_gLowerTorso {s : Seg (3 / 2)} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gLowerTorso s)) = gLowerTorso s := by
  have hval := gluedToStick_gLowerTorso s
  have nh1 : (gluedToStick (gLowerTorso s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith)
  have nh2 : ¬ ((gluedToStick (gLowerTorso s)).val 0 = 0 ∧
      (gluedToStick (gLowerTorso s)).val 1 ∈ Ico (-1 : ℝ) (-1 / 2)) := by
    rw [hval, mkStickE2_apply_1]; intro h; linarith [h.2.1]
  have h3 : (gluedToStick (gLowerTorso s)).val 0 = 0 ∧
      (gluedToStick (gLowerTorso s)).val 1 ∈ Ico (-5 / 2 : ℝ) (-1) := by
    rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]
    exact ⟨rfl, by linarith [s.2.2], by linarith⟩
  rw [stickToGlued_of_lowerTorso nh1 nh2 h3]
  refine congrArg gLowerTorso (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_1]; ring

private lemma stickToGlued_gLeftArm {s : Seg (1 / 2)} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gLeftArm s)) = gLeftArm s := by
  have hval := gluedToStick_gLeftArm s
  have nh1 : (gluedToStick (gLeftArm s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by
      rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg s.1])
  have nh0 : (gluedToStick (gLeftArm s)).val 0 ≠ 0 := by
    rw [hval, mkStickE2_apply_0]; linarith
  have h4 : (gluedToStick (gLeftArm s)).val 1 = -1 ∧
      (gluedToStick (gLeftArm s)).val 0 ∈ Ico (-1 / 2 : ℝ) 0 := by
    rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]
    exact ⟨rfl, by linarith [s.2.2], by linarith⟩
  rw [stickToGlued_of_leftArm nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) h4]
  refine congrArg gLeftArm (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_0, neg_neg]

private lemma stickToGlued_gRightArm {s : Seg (1 / 2)} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gRightArm s)) = gRightArm s := by
  have hval := gluedToStick_gRightArm s
  have nh1 : (gluedToStick (gRightArm s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by
      rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg s.1])
  have nh0 : (gluedToStick (gRightArm s)).val 0 ≠ 0 := by
    rw [hval, mkStickE2_apply_0]; exact hs.ne'
  have nh4 : ¬ ((gluedToStick (gRightArm s)).val 1 = -1 ∧
      (gluedToStick (gRightArm s)).val 0 ∈ Ico (-1 / 2 : ℝ) 0) := by
    rw [hval, mkStickE2_apply_0]; intro h; linarith [h.2.2]
  have h5 : (gluedToStick (gRightArm s)).val 1 = -1 ∧
      (gluedToStick (gRightArm s)).val 0 ∈ Ioc (0 : ℝ) (1 / 2) := by
    rw [hval, mkStickE2_apply_0, mkStickE2_apply_1]
    exact ⟨rfl, hs, s.2.2⟩
  rw [stickToGlued_of_rightArm nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) nh4 h5]
  refine congrArg gRightArm (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_0]

private lemma stickToGlued_gLeftLeg {s : Seg stickLegLen} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gLeftLeg s)) = gLeftLeg s := by
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hval := gluedToStick_gLeftLeg s
  have hd : 0 ≤ s.1 / Real.sqrt 10 := div_nonneg s.2.1 hsq10.le
  have nh1 : (gluedToStick (gLeftLeg s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by
      rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg (s.1 / Real.sqrt 10)])
  have nh0 : (gluedToStick (gLeftLeg s)).val 0 ≠ 0 := by
    rw [hval, mkStickE2_apply_0]; exact neg_ne_zero.2 (div_pos hs hsq10).ne'
  have nhy : (gluedToStick (gLeftLeg s)).val 1 ≠ -1 := by
    rw [hval, mkStickE2_apply_1]; linarith
  have hxlt : (gluedToStick (gLeftLeg s)).val 0 < 0 := by
    rw [hval, mkStickE2_apply_0]; exact neg_lt_zero.2 (div_pos hs hsq10)
  rw [stickToGlued_of_leftLeg nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) (fun h ↦ nhy h.1)
    (fun h ↦ nhy h.1) hxlt]
  refine congrArg gLeftLeg (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_0, neg_neg, mul_div_cancel₀ _ hsq10.ne', min_eq_right s.2.2]

private lemma stickToGlued_gRightLeg {s : Seg stickLegLen} (hs : 0 < s.1) :
    stickToGlued (gluedToStick (gRightLeg s)) = gRightLeg s := by
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hval := gluedToStick_gRightLeg s
  have hd : 0 ≤ s.1 / Real.sqrt 10 := div_nonneg s.2.1 hsq10.le
  have nh1 : (gluedToStick (gRightLeg s)).val ∉ stickHeadSet := by
    rw [hval]
    exact not_mem_stickHeadSet_of_gt (by
      rw [mkStickE2_apply_0, mkStickE2_apply_1]; nlinarith [sq_nonneg (s.1 / Real.sqrt 10)])
  have nh0 : (gluedToStick (gRightLeg s)).val 0 ≠ 0 := by
    rw [hval, mkStickE2_apply_0]; exact (div_pos hs hsq10).ne'
  have nhy : (gluedToStick (gRightLeg s)).val 1 ≠ -1 := by
    rw [hval, mkStickE2_apply_1]; linarith
  have nhx : ¬ (gluedToStick (gRightLeg s)).val 0 < 0 := by
    rw [hval, mkStickE2_apply_0]; exact not_lt.2 hd
  rw [stickToGlued_of_rightLeg nh1 (fun h ↦ nh0 h.1) (fun h ↦ nh0 h.1) (fun h ↦ nhy h.1)
    (fun h ↦ nhy h.1) nhx]
  refine congrArg gRightLeg (Subtype.ext ?_)
  dsimp; rw [hval, mkStickE2_apply_0, mul_div_cancel₀ _ hsq10.ne', min_eq_right s.2.2]

private lemma onePointGlue_cases {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    {p₁ : X₁} {p₂ : X₂} (z : OnePointGlue p₁ p₂) :
    (∃ x : X₁, z = ptGlueInl x) ∨ (∃ y : X₂, y ≠ p₂ ∧ z = ptGlueInr y) := by
  classical
  induction z using PaperLib.Metric.MetricGlue.ind with
  | hl x => exact Or.inl ⟨x, rfl⟩
  | hr y =>
    by_cases hy : y = p₂
    · subst hy; exact Or.inl ⟨p₁, ptGlueInr_base⟩
    · exact Or.inr ⟨y, hy, rfl⟩

private lemma gluedStick_cases (z : GluedStick) :
    (∃ p : HeadDisk, z = gHead p) ∨
      (∃ s : Seg (1 / 2), 0 < s.1 ∧ z = gUpperTorso s) ∨
      (∃ s : Seg (3 / 2), 0 < s.1 ∧ z = gLowerTorso s) ∨
      (∃ s : Seg (1 / 2), 0 < s.1 ∧ z = gLeftArm s) ∨
      (∃ s : Seg (1 / 2), 0 < s.1 ∧ z = gRightArm s) ∨
      (∃ s : Seg stickLegLen, 0 < s.1 ∧ z = gLeftLeg s) ∨
      (∃ s : Seg stickLegLen, 0 < s.1 ∧ z = gRightLeg s) := by
  rcases onePointGlue_cases z with ⟨p, rfl⟩ | ⟨zt, hzt, rfl⟩
  · exact Or.inl ⟨p, rfl⟩
  · rcases onePointGlue_cases zt with ⟨s, rfl⟩ | ⟨zb, hzb, rfl⟩
    · have hs : 0 < s.1 := by
        by_contra! hle
        have hs0 : s = seg0Half := Subtype.ext (le_antisymm hle s.2.1)
        exact hzt (by subst hs0; rfl)
      exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · rcases onePointGlue_cases zb with ⟨za, rfl⟩ | ⟨zl, hzl, rfl⟩
      · rcases onePointGlue_cases za with ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
        · have hs : 0 < s.1 := by
            by_contra! hle
            have hs0 : s = seg0Half := Subtype.ext (le_antisymm hle s.2.1)
            exact hzb (by subst hs0; rfl)
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
        · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h ↦ hs (Subtype.ext h.symm))
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hspos, rfl⟩))))
      · rcases onePointGlue_cases zl with ⟨s, rfl⟩ | ⟨zleg, hzleg, rfl⟩
        · have hs : 0 < s.1 := by
            by_contra! hle
            have hs0 : s = seg0ThreeHalf := Subtype.ext (le_antisymm hle s.2.1)
            exact hzl (by subst hs0; rfl)
          exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
        · rcases onePointGlue_cases zleg with ⟨s, rfl⟩ | ⟨s, hs, rfl⟩
          · have hs : 0 < s.1 := by
              by_contra! hle
              have hs0 : s = seg0Leg := Subtype.ext (le_antisymm hle s.2.1)
              exact hzleg (by subst hs0; rfl)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩)))))
          · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (fun h ↦ hs (Subtype.ext h.symm))
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hspos, rfl⟩)))))

private lemma stickToGlued_gHead (p : HeadDisk) :
    stickToGlued (gluedToStick (gHead p)) = gHead p := by
  have hval : (gluedToStick (gHead p)).val = p.1 := congrArg StickPoint.val (gluedToStick_gHead p)
  have hp : (gluedToStick (gHead p)).val ∈ stickHeadSet := by rw [hval]; exact p.2
  rw [stickToGlued_of_mem_head hp]
  exact congrArg gHead (Subtype.ext hval)

lemma stickToGlued_rightInv (z : GluedStick) : stickToGlued (gluedToStick z) = z := by
  rcases gluedStick_cases z with
    ⟨p, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ |
      ⟨s, hs, rfl⟩
  · exact stickToGlued_gHead p
  · exact stickToGlued_gUpperTorso hs
  · exact stickToGlued_gLowerTorso hs
  · exact stickToGlued_gLeftArm hs
  · exact stickToGlued_gRightArm hs
  · exact stickToGlued_gLeftLeg hs
  · exact stickToGlued_gRightLeg hs

/-- Intrinsic path metric on `StickPoint`. -/
instance instMetricSpaceStickPoint : MetricSpace StickPoint where
  dist x y := dist (stickToGlued x) (stickToGlued y)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero h := stickToGlued_injective (eq_of_dist_eq_zero h)

lemma dist_stickPoint_eq (x y : StickPoint) :
    dist x y = dist (stickToGlued x) (stickToGlued y) := rfl

/-- Completeness of `StickPoint` with the intrinsic path metric. -/
instance instCompleteSpaceStickPoint : CompleteSpace StickPoint := by
  let _ : CompleteSpace GluedStick := completeSpace_gluedStick
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ stickToGlued (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨gluedToStick z, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_stickPoint_eq, stickToGlued_rightInv]
  exact hN n hn

/-- `StickPoint` satisfies the Hadamard CN condition `IsHadamardCN`. -/
theorem isHadamardCN_stickPoint : IsHadamardCN StickPoint := by
  refine (isHadamardCN_iff).2 ⟨inferInstance, fun y₀ y₁ ↦ ?_⟩
  obtain ⟨m, hm⟩ :=
    (isHadamardCN_iff.1 isHadamardCN_gluedStick).2 (stickToGlued y₀) (stickToGlued y₁)
  refine ⟨gluedToStick m, fun q ↦ ?_⟩
  simpa only [dist_stickPoint_eq, stickToGlued_rightInv] using hm (stickToGlued q)

/-- Canonical `TauCeti.IsCATZeroSpace` instance on `StickPoint`. -/
instance instIsCATZeroStickPoint : TauCeti.IsCATZeroSpace StickPoint :=
  (isHadamardCN_iff_nonempty_isCATZeroSpace.1 isHadamardCN_stickPoint).2.some

/-- Borel `MeasurableSpace` instance on `StickPoint`. -/
instance instMeasurableSpaceStickPoint : MeasurableSpace StickPoint := borel StickPoint

/-- `BorelSpace` instance on `StickPoint`. -/
instance instBorelSpaceStickPoint : BorelSpace StickPoint := ⟨rfl⟩

end StickFigureBijection

end

end Papers.arxiv_2310_13668
