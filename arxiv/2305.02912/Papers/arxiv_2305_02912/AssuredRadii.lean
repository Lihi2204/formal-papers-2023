module
/- Source paper attribution (adapted work):
   Authors: Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Title: "On the Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional
   Space", arXiv:2305.02912 (v1), https://arxiv.org/abs/2305.02912v1.
   Copyright © 2023 Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
   from the source preprint; nothing herein implies author or licensor endorsement. -/

public import Papers.arxiv_2305_02912.AxialSphere
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Radii of Assured Decrease and Increase for the Axial Sphere Configuration

Formalization of Section 3.2 of Coletti, Kalczynski, and Drezner (`arXiv:2305.02912v1`):
assured decrease (`D ≥ 5`) and increase (`1 ≤ D ≤ 3`) radii, local and global ball extrema at
`0`, linear/quadratic approximations, `D → ∞` limits, Table 2 bounds, and the `D = 1` witness.
-/

namespace Papers.arxiv_2305_02912

public section

open Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

private lemma sqrt_eq_of_sq (x y : ℝ) (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y :=
  h ▸ Real.sqrt_sq hy

/-! ### Radii of Assured Decrease (`D ≥ 5`), Approximations, Limits, and Table 2 -/

section AssuredDecrease

/-- Cubic polynomial `-8 D x^3 - 6 D x^2 + ((13 D + 4) / 2) x + (4 - D) / 8` in `x = r ^ 2`. -/
noncomputable def decreaseCubicPoly (D : ℕ) (x : ℝ) : ℝ :=
  -8 * (D : ℝ) * x ^ 3 - 6 * (D : ℝ) * x ^ 2 + ((13 * (D : ℝ) + 4) / 2) * x + (4 - (D : ℝ)) / 8
/-- Definitional expansion of `decreaseCubicPoly`. -/
theorem decreaseCubicPoly_def (D : ℕ) (x : ℝ) : decreaseCubicPoly D x = -8 * (D : ℝ) * x ^ 3 -
    6 * (D : ℝ) * x ^ 2 + ((13 * (D : ℝ) + 4) / 2) * x + (4 - (D : ℝ)) / 8 := by rfl
/-- At `x = 1 / 4`, `decreaseCubicPoly D (1 / 4) = D + 1`. -/
theorem decreaseCubicPoly_quarter (D : ℕ) : decreaseCubicPoly D (1 / 4) = (D : ℝ) + 1 := by
  rw [decreaseCubicPoly_def]; ring
/-- On `[0, 1 / 4]`, `decreaseCubicPoly D` is strictly increasing for every `D : ℕ`. -/
theorem strictMonoOn_decreaseCubicPoly_Icc (D : ℕ) :
    StrictMonoOn (decreaseCubicPoly D) (Set.Icc 0 (1 / 4)) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hfac : decreaseCubicPoly D y - decreaseCubicPoly D x = (y - x) * (-8 * (D : ℝ) *
      (x ^ 2 + x * y + y ^ 2) - 6 * (D : ℝ) * (x + y) + (13 * (D : ℝ) + 4) / 2) := by
    rw [decreaseCubicPoly_def, decreaseCubicPoly_def]; ring
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hq : x ^ 2 + x * y + y ^ 2 ≤ 3 / 16 := by nlinarith
  linarith [mul_pos (sub_pos.mpr hxy) (by nlinarith : 0 < -8 * (D : ℝ) *
    (x ^ 2 + x * y + y ^ 2) - 6 * (D : ℝ) * (x + y) + (13 * (D : ℝ) + 4) / 2)]
/-- Smallest positive root `x̄` of `decreaseCubicPoly D`. -/
noncomputable def assuredDecreaseRootSq (D : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ decreaseCubicPoly D x = 0}
/-- Definitional expansion of `assuredDecreaseRootSq`. -/
theorem assuredDecreaseRootSq_def (D : ℕ) :
    assuredDecreaseRootSq D = sInf {x : ℝ | 0 < x ∧ decreaseCubicPoly D x = 0} := by rfl
/-- Radius `r_max = √x̄` of assured radial decrease of `axialInverseSquareEffect D` (`D ≥ 5`). -/
noncomputable def assuredDecreaseRadius (D : ℕ) : ℝ := Real.sqrt (assuredDecreaseRootSq D)
/-- Definitional expansion of `assuredDecreaseRadius`. -/
theorem assuredDecreaseRadius_def (D : ℕ) :
    assuredDecreaseRadius D = Real.sqrt (assuredDecreaseRootSq D) := by rfl
/-- Linear lower-bound approximation `√((D - 4) / (52 D + 16))` to `assuredDecreaseRadius D`. -/
noncomputable def linearDecreaseRadius (D : ℕ) : ℝ :=
  Real.sqrt (((D : ℝ) - 4) / (52 * (D : ℝ) + 16))
/-- Definitional expansion of `linearDecreaseRadius`. -/
theorem linearDecreaseRadius_def (D : ℕ) :
    linearDecreaseRadius D = Real.sqrt (((D : ℝ) - 4) / (52 * (D : ℝ) + 16)) := by rfl
/-- Quadratic lower-bound approximation `√((13 D + 4 - √(157 D^2 + 152 D + 16)) / (24 D))`. -/
noncomputable def quadraticDecreaseRadius (D : ℕ) : ℝ :=
  Real.sqrt ((13 * (D : ℝ) + 4 - Real.sqrt (157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16)) /
    (24 * (D : ℝ)))
/-- Definitional expansion of `quadraticDecreaseRadius`. -/
theorem quadraticDecreaseRadius_def (D : ℕ) : quadraticDecreaseRadius D = Real.sqrt
    ((13 * (D : ℝ) + 4 - Real.sqrt (157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16)) /
      (24 * (D : ℝ))) := by rfl

variable {D : ℕ}

/-- At `x = 0`, `decreaseCubicPoly D 0 = (4 - D) / 8 < 0` for `5 ≤ D`. -/
theorem decreaseCubicPoly_zero_lt_zero (hD : 5 ≤ D) : decreaseCubicPoly D 0 < 0 := by
  rw [decreaseCubicPoly_def]; linarith [(Nat.ofNat_le_cast.mpr hD : (5 : ℝ) ≤ (D : ℝ))]
/-- For any positive dimension `0 < D`, `decreaseCubicPoly D` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_decreaseCubicPoly (hD : 0 < D) :
    StrictConcaveOn ℝ (Set.Ici 0) (decreaseCubicPoly D) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy; simp only [smul_eq_mul]; have hb' : b = 1 - a := by linarith
  have hdiff : decreaseCubicPoly D (a * x + b * y) - (a * decreaseCubicPoly D x +
      b * decreaseCubicPoly D y) = (D : ℝ) * a * b * (x - y) ^ 2 *
        (8 * ((1 + a) * x + (1 + b) * y) + 6) := by
    rw [decreaseCubicPoly_def, decreaseCubicPoly_def, decreaseCubicPoly_def]; subst hb'; ring
  linarith [mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hD) ha) hb)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
    (by positivity : 0 < 8 * ((1 + a) * x + (1 + b) * y) + 6)]
/-- For `5 ≤ D`, `assuredDecreaseRootSq D` is the least positive root of `decreaseCubicPoly D`. -/
theorem isLeast_assuredDecreaseRootSq (hD : 5 ≤ D) :
    0 < assuredDecreaseRootSq D ∧ assuredDecreaseRootSq D < 1 / 4 ∧
      IsLeast {x : ℝ | 0 < x ∧ decreaseCubicPoly D x = 0} (assuredDecreaseRootSq D) := by
  have hcont : Continuous (decreaseCubicPoly D) := by
    rw [funext (decreaseCubicPoly_def D)]; fun_prop
  have h0 := decreaseCubicPoly_zero_lt_zero hD
  have hq : 0 < decreaseCubicPoly D (1 / 4) := by rw [decreaseCubicPoly_quarter]; positivity
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hcont.continuousOn ⟨h0.le, hq.le⟩
  have hx₀_pos : 0 < x₀ := hx₀_mem.1.lt_of_ne' fun h ↦ by linarith [h ▸ hx₀_root]
  have hx₀_lt : x₀ < 1 / 4 := hx₀_mem.2.lt_of_ne fun h ↦ by linarith [h ▸ hx₀_root]
  have hleast : IsLeast {x : ℝ | 0 < x ∧ decreaseCubicPoly D x = 0} x₀ :=
    ⟨⟨hx₀_pos, hx₀_root⟩, fun y ⟨hy_pos, _⟩ ↦ by
      by_contra! hlt
      linarith [strictMonoOn_decreaseCubicPoly_Icc D ⟨hy_pos.le, (hlt.trans hx₀_lt).le⟩
        hx₀_mem hlt]⟩
  have heq : assuredDecreaseRootSq D = x₀ := by
    rw [assuredDecreaseRootSq_def]
    exact le_antisymm (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ hleast.1) (le_csInf ⟨x₀, hleast.1⟩ hleast.2)
  exact heq ▸ ⟨hx₀_pos, hx₀_lt, hleast⟩
private lemma assuredDecreaseRadius_sq (hD : 5 ≤ D) :
    assuredDecreaseRadius D ^ 2 = assuredDecreaseRootSq D :=
  assuredDecreaseRadius_def D ▸ Real.sq_sqrt (isLeast_assuredDecreaseRootSq hD).1.le
/-- For `5 ≤ D`, `assuredDecreaseRadius D` satisfies `0 < assuredDecreaseRadius D < 1 / 2`. -/
theorem assuredDecreaseRadius_pos_and_lt_half (hD : 5 ≤ D) :
    0 < assuredDecreaseRadius D ∧ assuredDecreaseRadius D < 1 / 2 := by
  obtain ⟨hpos, hlt, _⟩ := isLeast_assuredDecreaseRootSq hD
  rw [assuredDecreaseRadius_def, ← sqrt_eq_of_sq (1 / 4) (1 / 2) (by norm_num) (by norm_num)]
  exact ⟨Real.sqrt_pos.mpr hpos, Real.sqrt_lt_sqrt hpos.le hlt⟩
/-- For `5 ≤ D`, `assuredDecreaseRadius D ^ 2` is a root of `decreaseCubicPoly D`. -/
theorem decreaseCubicPoly_assuredDecreaseRadius_sq (hD : 5 ≤ D) :
    decreaseCubicPoly D (assuredDecreaseRadius D ^ 2) = 0 :=
  assuredDecreaseRadius_sq hD ▸ (isLeast_assuredDecreaseRootSq hD).2.2.1.2
/-- Unique root characterization of `assuredDecreaseRootSq D` in `[0, 1 / 4]` (`5 ≤ D`). -/
theorem decreaseCubicPoly_eq_zero_iff_of_mem_Icc (hD : 5 ≤ D) {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 4)) :
    decreaseCubicPoly D x = 0 ↔ x = assuredDecreaseRootSq D := by
  obtain ⟨hpos, hlt, hleast⟩ := isLeast_assuredDecreaseRootSq hD
  exact ⟨fun hx0 ↦ (strictMonoOn_decreaseCubicPoly_Icc D).injOn hx ⟨hpos.le, hlt.le⟩
    (hx0.trans hleast.1.2.symm), fun h ↦ h ▸ hleast.1.2⟩
/-- For `5 ≤ D` and `0 ≤ x < assuredDecreaseRadius D ^ 2`, `decreaseCubicPoly D x < 0`. -/
theorem decreaseCubicPoly_neg_of_lt_assuredDecreaseRadius_sq (hD : 5 ≤ D) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < assuredDecreaseRadius D ^ 2) : decreaseCubicPoly D x < 0 := by
  rw [assuredDecreaseRadius_sq hD] at hx
  obtain ⟨hpos, hlt, hleast⟩ := isLeast_assuredDecreaseRootSq hD
  simpa only [hleast.1.2] using
    strictMonoOn_decreaseCubicPoly_Icc D ⟨hx0, (hx.trans hlt).le⟩ ⟨hpos.le, hlt.le⟩ hx
/-- For `5 ≤ D` and `assuredDecreaseRadius D ^ 2 < x ≤ 1 / 4`, `0 < decreaseCubicPoly D x`. -/
theorem decreaseCubicPoly_pos_of_assuredDecreaseRadius_sq_lt (hD : 5 ≤ D) {x : ℝ}
    (hx : assuredDecreaseRadius D ^ 2 < x) (hx1 : x ≤ 1 / 4) : 0 < decreaseCubicPoly D x := by
  rw [assuredDecreaseRadius_sq hD] at hx
  obtain ⟨hpos, hlt, hleast⟩ := isLeast_assuredDecreaseRootSq hD
  simpa only [hleast.1.2] using
    strictMonoOn_decreaseCubicPoly_Icc D ⟨hpos.le, hlt.le⟩ ⟨(hpos.trans hx).le, hx1⟩ hx

/-- Strict decrease `axialInverseSquareEffect D x < axialInverseSquareEffect D 0` for nonzero `x`
in `Metric.closedBall 0 r` when `5 ≤ D` and `r ≤ assuredDecreaseRadius D`. -/
theorem axialInverseSquareEffect_lt_zero_of_mem_closedBall (hD : 5 ≤ D) {r : ℝ}
    (hr : r ≤ assuredDecreaseRadius D) {x : EuclideanSpace ℝ (Fin D)}
    (hx_mem : x ∈ Metric.closedBall 0 r) (hx0 : x ≠ 0) :
    axialInverseSquareEffect D x < axialInverseSquareEffect D 0 := by
  let s : ℝ := ‖x‖; have hs_pos : 0 < s := norm_pos_iff.mpr hx0
  have hs_le : s ≤ assuredDecreaseRadius D :=
    (by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx_mem : s ≤ r).trans hr
  have hs_lt_half : s < 1 / 2 := hs_le.trans_lt (assuredDecreaseRadius_pos_and_lt_half hD).2
  have hlt_ub := axialInverseSquareEffect_lt_upperBound (by omega : 2 ≤ D) rfl hs_pos hs_lt_half.ne
  have hpoly_le : decreaseCubicPoly D (s ^ 2) ≤ 0 := by
    rcases (pow_le_pow_left₀ hs_pos.le hs_le 2).eq_or_lt with heq | hlt
    · rw [heq, decreaseCubicPoly_assuredDecreaseRadius_sq hD]
    · exact (decreaseCubicPoly_neg_of_lt_assuredDecreaseRadius_sq hD (sq_nonneg s) hlt).le
  have hquot_le : (s ^ 2 * decreaseCubicPoly D (s ^ 2)) / ((1 / 4 + s ^ 2) ^ 4 - s ^ 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hpoly_le)
      (quartic_denom_pos hs_pos.le hs_lt_half.ne).le
  have hdiff := upperBound_sub_eight_mul D hs_pos.le hs_lt_half.ne
  rw [show -8 * (D : ℝ) * s ^ 8 - 6 * (D : ℝ) * s ^ 6 + ((13 * (D : ℝ) + 4) / 2) * s ^ 4 +
      ((4 - (D : ℝ)) / 8) * s ^ 2 = s ^ 2 * decreaseCubicPoly D (s ^ 2) by
      rw [decreaseCubicPoly_def]; ring] at hdiff
  rw [axialInverseSquareEffect_zero]; linarith
/-- Guaranteed global interior maximum at `0` on `closure (Metric.ball 0 r)` (`5 ≤ D`, `0 < r`). -/
theorem isMaxOn_axialInverseSquareEffect_closure_ball (hD : 5 ≤ D) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ assuredDecreaseRadius D) :
    Disjoint (closure (Metric.ball 0 r)) (Set.range (axialSphereSource D)) ∧
      IsMaxOn (axialInverseSquareEffect D) (closure (Metric.ball 0 r)) 0 := by
  rw [closure_ball 0 hr0.ne']
  exact ⟨disjoint_closedBall_axialSphereSource
    (hr.trans_lt (assuredDecreaseRadius_pos_and_lt_half hD).2), fun x hx ↦
    if hx0 : x = 0 then hx0 ▸ le_rfl
      else (axialInverseSquareEffect_lt_zero_of_mem_closedBall hD hr hx hx0).le⟩
/-- Uniqueness of the global interior maximizer `0` on `closure (Metric.ball 0 r)` (`5 ≤ D`). -/
theorem eq_zero_of_isMaxOn_axialInverseSquareEffect_closure_ball (hD : 5 ≤ D) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ assuredDecreaseRadius D) {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ closure (Metric.ball 0 r))
    (hmax : IsMaxOn (axialInverseSquareEffect D) (closure (Metric.ball 0 r)) x) : x = 0 := by
  rw [closure_ball 0 hr0.ne'] at hx hmax; by_contra hx0
  have hge : axialInverseSquareEffect D 0 ≤ axialInverseSquareEffect D x :=
    hmax (Metric.mem_closedBall_self hr0.le)
  exact absurd (axialInverseSquareEffect_lt_zero_of_mem_closedBall hD hr hx hx0) hge.not_gt
/-- Unconditional global interior maximum at `r = assuredDecreaseRadius D` for `5 ≤ D`. -/
theorem isMaxOn_axialInverseSquareEffect_assuredDecreaseRadius (hD : 5 ≤ D) :
    Disjoint (closure (Metric.ball 0 (assuredDecreaseRadius D))) (Set.range (axialSphereSource D)) ∧
      IsMaxOn (axialInverseSquareEffect D) (closure (Metric.ball 0 (assuredDecreaseRadius D))) 0 ∧
      ∀ x ∈ closure (Metric.ball 0 (assuredDecreaseRadius D)),
        IsMaxOn (axialInverseSquareEffect D) (closure (Metric.ball 0 (assuredDecreaseRadius D))) x →
          x = 0 := by
  have hr0 := (assuredDecreaseRadius_pos_and_lt_half hD).1
  obtain ⟨hdisj, hmax⟩ := isMaxOn_axialInverseSquareEffect_closure_ball hD hr0 le_rfl
  exact ⟨hdisj, hmax, fun x hx hmx ↦
    eq_zero_of_isMaxOn_axialInverseSquareEffect_closure_ball hD hr0 le_rfl hx hmx⟩
/-- For `5 ≤ D`, `axialInverseSquareEffect D` attains a local maximum at `0`. -/
theorem isLocalMax_axialInverseSquareEffect_zero (hD : 5 ≤ D) :
    IsLocalMax (axialInverseSquareEffect D) 0 := by
  filter_upwards [Metric.closedBall_mem_nhds 0 (assuredDecreaseRadius_pos_and_lt_half hD).1]
    with x h
  exact if hx0 : x = 0 then hx0 ▸ le_rfl
    else (axialInverseSquareEffect_lt_zero_of_mem_closedBall hD le_rfl h hx0).le
/-- For `5 ≤ D`, `axialInverseSquareEffect D` has a strict local maximum at `0`. -/
theorem strictLocalMax_axialInverseSquareEffect_zero (hD : 5 ≤ D) :
    ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin D)),
      axialInverseSquareEffect D x < axialInverseSquareEffect D 0 := by
  filter_upwards [nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds 0 (assuredDecreaseRadius_pos_and_lt_half hD).1),
    self_mem_nhdsWithin] with x hx hx0
  exact axialInverseSquareEffect_lt_zero_of_mem_closedBall hD le_rfl hx hx0

private noncomputable def decreaseQuadTrunc (D : ℕ) (x : ℝ) : ℝ :=
  -6 * (D : ℝ) * x ^ 2 + ((13 * (D : ℝ) + 4) / 2) * x + (4 - (D : ℝ)) / 8
private noncomputable def quadRadicand (D : ℕ) : ℝ :=
  (13 * (D : ℝ) + 4 - Real.sqrt (157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16)) / (24 * (D : ℝ))
private lemma strictMonoOn_decreaseQuadTrunc_Icc (D : ℕ) :
    StrictMonoOn (decreaseQuadTrunc D) (Set.Icc 0 (1 / 4)) := by
  rintro x ⟨_, hx1⟩ y ⟨_, hy1⟩ hxy
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hfac : decreaseQuadTrunc D y - decreaseQuadTrunc D x =
      (y - x) * (-6 * (D : ℝ) * (x + y) + (13 * (D : ℝ) + 4) / 2) := by
    simp only [decreaseQuadTrunc]; ring
  linarith [mul_pos (sub_pos.mpr hxy)
    (by nlinarith : 0 < -6 * (D : ℝ) * (x + y) + (13 * (D : ℝ) + 4) / 2)]
private lemma quadRadicand_bounds (hD : 5 ≤ D) :
    0 < quadRadicand D ∧ quadRadicand D < 1 / 4 ∧ decreaseQuadTrunc D (quadRadicand D) = 0 := by
  have hd : (5 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
  have hdisc_nn : 0 ≤ 157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16 := by positivity
  set S : ℝ := Real.sqrt (157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16)
  have hsq : S ^ 2 = 157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16 := Real.sq_sqrt hdisc_nn
  have hlt_top : S < 13 * (D : ℝ) + 4 :=
    Real.sqrt_sq (by positivity : 0 ≤ 13 * (D : ℝ) + 4) ▸ Real.sqrt_lt_sqrt hdisc_nn (by nlinarith)
  have hgt_bot : 7 * (D : ℝ) + 4 < S :=
    Real.sqrt_sq (by positivity : 0 ≤ 7 * (D : ℝ) + 4) ▸
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hden_pos : 0 < 24 * (D : ℝ) := by positivity
  change 0 < (13 * (D : ℝ) + 4 - S) / (24 * (D : ℝ)) ∧
    (13 * (D : ℝ) + 4 - S) / (24 * (D : ℝ)) < 1 / 4 ∧ _
  refine ⟨div_pos (sub_pos.mpr hlt_top) hden_pos, (div_lt_iff₀ hden_pos).mpr (by linarith), ?_⟩
  have hmul : 24 * (D : ℝ) * quadRadicand D = 13 * (D : ℝ) + 4 - S := mul_div_cancel₀ _ hden_pos.ne'
  have hS_eq : S = 13 * (D : ℝ) + 4 - 24 * (D : ℝ) * quadRadicand D := by linarith
  have hid : -96 * (D : ℝ) * decreaseQuadTrunc D (quadRadicand D) =
      (13 * (D : ℝ) + 4 - 24 * (D : ℝ) * quadRadicand D) ^ 2 -
        (157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16) := by simp only [decreaseQuadTrunc]; ring
  rw [← hS_eq, hsq, sub_self] at hid; exact (mul_eq_zero.mp hid).resolve_left (by linarith)

/-- For `5 ≤ D`, `0 < linearDecreaseRadius D`. -/
theorem linearDecreaseRadius_pos (hD : 5 ≤ D) : 0 < linearDecreaseRadius D := by
  rw [linearDecreaseRadius_def]; have hd : (5 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
/-- Strict lower-bound ordering `linearDecreaseRadius D < quadraticDecreaseRadius D` (`5 ≤ D`). -/
theorem linearDecreaseRadius_lt_quadraticDecreaseRadius (hD : 5 ≤ D) :
    linearDecreaseRadius D < quadraticDecreaseRadius D := by
  have hd : (5 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
  let xl : ℝ := ((D : ℝ) - 4) / (52 * (D : ℝ) + 16)
  have hxl_pos : 0 < xl := div_pos (by linarith) (by positivity)
  have hxl_lt : xl < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨hxq_pos, hxq_lt, hxq_root⟩ := quadRadicand_bounds hD
  have hval_lt : decreaseQuadTrunc D xl < decreaseQuadTrunc D (quadRadicand D) := by
    rw [hxq_root]; have hne : 52 * (D : ℝ) + 16 ≠ 0 := by positivity
    have hlin_zero : ((13 * (D : ℝ) + 4) / 2) * xl + (4 - (D : ℝ)) / 8 = 0 := by
      dsimp [xl]; apply mul_right_cancel₀ hne
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hne, zero_mul]; ring
    simp only [decreaseQuadTrunc]; nlinarith [sq_pos_of_pos hxl_pos]
  rw [linearDecreaseRadius_def, quadraticDecreaseRadius_def]
  exact Real.sqrt_lt_sqrt hxl_pos.le (((strictMonoOn_decreaseQuadTrunc_Icc D).lt_iff_lt
    ⟨hxl_pos.le, hxl_lt.le⟩ ⟨hxq_pos.le, hxq_lt.le⟩).mp hval_lt)
/-- Strict lower-bound ordering `quadraticDecreaseRadius D < assuredDecreaseRadius D` (`5 ≤ D`). -/
theorem quadraticDecreaseRadius_lt_assuredDecreaseRadius (hD : 5 ≤ D) :
    quadraticDecreaseRadius D < assuredDecreaseRadius D := by
  have hd : (5 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
  obtain ⟨hxq_pos, hxq_lt, hxq_root⟩ := quadRadicand_bounds hD
  obtain ⟨h0_pos, h0_lt, hleast⟩ := isLeast_assuredDecreaseRootSq hD
  have hcub_lt : decreaseCubicPoly D (quadRadicand D) <
      decreaseCubicPoly D (assuredDecreaseRootSq D) := by
    rw [hleast.1.2, show decreaseCubicPoly D (quadRadicand D) =
      -8 * (D : ℝ) * quadRadicand D ^ 3 + decreaseQuadTrunc D (quadRadicand D) by
      rw [decreaseCubicPoly_def]; simp only [decreaseQuadTrunc]; ring, hxq_root, add_zero]
    nlinarith [pow_pos hxq_pos 3]
  rw [quadraticDecreaseRadius_def, assuredDecreaseRadius_def]
  exact Real.sqrt_lt_sqrt hxq_pos.le (((strictMonoOn_decreaseCubicPoly_Icc D).lt_iff_lt
    ⟨hxq_pos.le, hxq_lt.le⟩ ⟨h0_pos.le, h0_lt.le⟩).mp hcub_lt)
/-- Strict lower-bound ordering `linearDecreaseRadius D < assuredDecreaseRadius D` (`5 ≤ D`). -/
theorem linearDecreaseRadius_lt_assuredDecreaseRadius (hD : 5 ≤ D) :
    linearDecreaseRadius D < assuredDecreaseRadius D :=
  (linearDecreaseRadius_lt_quadraticDecreaseRadius hD).trans
    (quadraticDecreaseRadius_lt_assuredDecreaseRadius hD)

private lemma tendsto_inv_nat : Tendsto (fun D : ℕ ↦ (D : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
/-- As `D → ∞`, `linearDecreaseRadius D` converges to `√(1 / 52)`. -/
theorem tendsto_linearDecreaseRadius_atTop :
    Tendsto linearDecreaseRadius atTop (𝓝 (Real.sqrt (1 / 52))) := by
  have hfun : (fun D : ℕ ↦ ((D : ℝ) - 4) / (52 * (D : ℝ) + 16)) =ᶠ[atTop]
      fun D : ℕ ↦ (1 - 4 * (D : ℝ)⁻¹) / (52 + 16 * (D : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hd_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  have hnum : Tendsto (fun D : ℕ ↦ 1 - 4 * (D : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_nat.const_mul 4)
  have hden : Tendsto (fun D : ℕ ↦ 52 + 16 * (D : ℝ)⁻¹) atTop (𝓝 52) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_nat.const_mul 16)
  rw [funext linearDecreaseRadius_def]; exact Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hnum.div hden (by norm_num)).congr' hfun.symm)
/-- Four-decimal-place enclosure `0.13865 < √(1 / 52) < 0.13875` (`√(1 / 52) ≈ 0.1387`). -/
theorem sqrt_one_div_fiftyTwo_enclosure :
    13865 / 100000 < Real.sqrt (1 / 52) ∧ Real.sqrt (1 / 52) < 13875 / 100000 :=
  ⟨Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13865 / 100000) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13875 / 100000) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
/-- As `D → ∞`, `quadraticDecreaseRadius D` converges to `√((13 - √157) / 24)`. -/
theorem tendsto_quadraticDecreaseRadius_atTop :
    Tendsto quadraticDecreaseRadius atTop (𝓝 (Real.sqrt ((13 - Real.sqrt 157) / 24))) := by
  have hfun : quadRadicand =ᶠ[atTop] fun D : ℕ ↦
      (13 + 4 * (D : ℝ)⁻¹ - Real.sqrt (157 + 152 * (D : ℝ)⁻¹ + 16 * ((D : ℝ)⁻¹) ^ 2)) / 24 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hd_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD; have hd_ne : (D : ℝ) ≠ 0 := hd_pos.ne'
    have hrad : 157 * (D : ℝ) ^ 2 + 152 * (D : ℝ) + 16 =
        (D : ℝ) ^ 2 * (157 + 152 * (D : ℝ)⁻¹ + 16 * ((D : ℝ)⁻¹) ^ 2) := by field_simp
    simp only [quadRadicand, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le]; field_simp
  have hinner : Tendsto
      (fun D : ℕ ↦ 157 + 152 * (D : ℝ)⁻¹ + 16 * ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 157) := by
    simpa using (tendsto_const_nhds.add (tendsto_inv_nat.const_mul 152)).add
      ((tendsto_inv_nat.pow 2).const_mul 16)
  have hlin : Tendsto (fun D : ℕ ↦ 13 + 4 * (D : ℝ)⁻¹) atTop (𝓝 13) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_nat.const_mul 4)
  rw [show quadraticDecreaseRadius = fun D ↦ Real.sqrt (quadRadicand D) from
    funext quadraticDecreaseRadius_def]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp
    (((hlin.sub (Real.continuous_sqrt.continuousAt.tendsto.comp hinner)).div_const 24).congr'
      hfun.symm)
/-- Radical identity `√((13 - √157) / 24) = 1 / √(26 + √628)` for the `D → ∞` limit. -/
theorem quadraticDecreaseRadius_limit_eq :
    Real.sqrt ((13 - Real.sqrt 157) / 24) = 1 / Real.sqrt (26 + Real.sqrt 628) := by
  have h628 : Real.sqrt 628 = 2 * Real.sqrt 157 := by
    rw [show (628 : ℝ) = 2 ^ 2 * 157 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hprod : ((13 - Real.sqrt 157) / 24) * (26 + Real.sqrt 628) = 1 := by
    rw [h628]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 157)]
  rw [(eq_div_iff (by positivity : 0 < 26 + Real.sqrt 628).ne').mpr hprod,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma abs_assuredDecreaseRadius_sub_lt_of_poly {c ε : ℝ} (hD : 5 ≤ D) (hε : 0 ≤ ε)
    (hlo0 : 0 ≤ c - ε) (hhi : c + ε ≤ 1 / 2) (hplo : decreaseCubicPoly D ((c - ε) ^ 2) < 0)
    (hphi : 0 < decreaseCubicPoly D ((c + ε) ^ 2)) : |assuredDecreaseRadius D - c| < ε := by
  obtain ⟨hr_pos, hr_lt⟩ := assuredDecreaseRadius_pos_and_lt_half hD
  have hr_mem : assuredDecreaseRadius D ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨sq_nonneg _, by nlinarith⟩
  have h1 := ((strictMonoOn_decreaseCubicPoly_Icc D).lt_iff_lt ⟨sq_nonneg _, by nlinarith⟩
    hr_mem).mp (decreaseCubicPoly_assuredDecreaseRadius_sq hD ▸ hplo)
  have h2 := ((strictMonoOn_decreaseCubicPoly_Icc D).lt_iff_lt hr_mem
    ⟨sq_nonneg _, by nlinarith⟩).mp (decreaseCubicPoly_assuredDecreaseRadius_sq hD ▸ hphi)
  rw [abs_sub_lt_iff]; exact ⟨by nlinarith, by nlinarith⟩
/-- Four-decimal-place enclosures `|assuredDecreaseRadius D - r_tab| < 5 × 10⁻⁵` for all eleven
dimensions `D ∈ {5, 6, 7, 8, 9, 10, 15, 20, 50, 100, 1000000}` in Table 2. -/
theorem assuredDecreaseRadius_table_enclosures :
    |assuredDecreaseRadius 5 - 603 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 6 - 783 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 7 - 892 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 8 - 966 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 9 - 1021 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 10 - 1063 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 15 - 1183 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 20 - 1240 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 50 - 1337 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 100 - 1369 / 10000| < 5 / 100000 ∧
      |assuredDecreaseRadius 1000000 - 1400 / 10000| < 5 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact abs_assuredDecreaseRadius_sub_lt_of_poly (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [decreaseCubicPoly_def]) (by norm_num [decreaseCubicPoly_def])
private lemma quadraticDecreaseRadius_enclosure_of_poly {a b : ℝ} (hD : 5 ≤ D) (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1 / 2) (hpa : decreaseQuadTrunc D (a ^ 2) < 0)
    (hpb : 0 < decreaseQuadTrunc D (b ^ 2)) :
    a < quadraticDecreaseRadius D ∧ quadraticDecreaseRadius D < b := by
  obtain ⟨hxq_pos, hxq_lt, hxq_root⟩ := quadRadicand_bounds hD
  have hr_pos : 0 < quadraticDecreaseRadius D :=
    quadraticDecreaseRadius_def D ▸ Real.sqrt_pos.mpr hxq_pos
  have hr_sq : quadraticDecreaseRadius D ^ 2 = quadRadicand D :=
    quadraticDecreaseRadius_def D ▸ Real.sq_sqrt hxq_pos.le
  have hr_mem : quadraticDecreaseRadius D ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 4) :=
    hr_sq ▸ ⟨hxq_pos.le, hxq_lt.le⟩
  have h1 := ((strictMonoOn_decreaseQuadTrunc_Icc D).lt_iff_lt ⟨sq_nonneg _, by nlinarith⟩
    hr_mem).mp ((hr_sq ▸ hxq_root).symm ▸ hpa)
  have h2 := ((strictMonoOn_decreaseQuadTrunc_Icc D).lt_iff_lt hr_mem
    ⟨sq_nonneg _, by nlinarith⟩).mp ((hr_sq ▸ hxq_root).symm ▸ hpb)
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hr_pos.le h1, lt_of_pow_lt_pow_left₀ 2 (by linarith) h2⟩
private lemma abs_quadraticDecreaseRadius_sub_lt_of_poly {c ε : ℝ} (hD : 5 ≤ D) (hε : 0 ≤ ε)
    (hlo0 : 0 ≤ c - ε) (hhi : c + ε ≤ 1 / 2) (hplo : decreaseQuadTrunc D ((c - ε) ^ 2) < 0)
    (hphi : 0 < decreaseQuadTrunc D ((c + ε) ^ 2)) : |quadraticDecreaseRadius D - c| < ε := by
  obtain ⟨h1, h2⟩ := quadraticDecreaseRadius_enclosure_of_poly hD hlo0 (by linarith) hhi hplo hphi
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
/-- Four-decimal-place enclosures `|quadraticDecreaseRadius D - r_tab| < 5 × 10⁻⁵` for
`D ∈ {5, 6, 7, 8, 9, 10, 15, 20, 50}` in Table 2. -/
theorem quadraticDecreaseRadius_table_enclosures_nine :
    |quadraticDecreaseRadius 5 - 603 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 6 - 783 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 7 - 892 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 8 - 966 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 9 - 1021 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 10 - 1063 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 15 - 1183 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 20 - 1240 / 10000| < 5 / 100000 ∧
      |quadraticDecreaseRadius 50 - 1337 / 10000| < 5 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact abs_quadraticDecreaseRadius_sub_lt_of_poly (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [decreaseQuadTrunc]) (by norm_num [decreaseQuadTrunc])
/-- Exact four-decimal rounding enclosure `0.1368 < quadraticDecreaseRadius 100 < 0.13685`. -/
theorem quadraticDecreaseRadius_100_enclosure :
    1368 / 10000 < quadraticDecreaseRadius 100 ∧ quadraticDecreaseRadius 100 < 13685 / 100000 :=
  quadraticDecreaseRadius_enclosure_of_poly (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [decreaseQuadTrunc]) (by norm_num [decreaseQuadTrunc])

end AssuredDecrease

/-! ### Radii of Assured Increase (`1 ≤ D ≤ 3`), `D = 1` Witness, and Local/Global Minima -/

section AssuredIncrease

/-- Quadratic polynomial `-8 D x^2 - 4 D x + (4 - D) / 2` in `x = r ^ 2` for `1 ≤ D ≤ 3`. -/
noncomputable def increaseQuadPoly (D : ℕ) (x : ℝ) : ℝ :=
  -8 * (D : ℝ) * x ^ 2 - 4 * (D : ℝ) * x + (4 - (D : ℝ)) / 2
/-- Definitional expansion of `increaseQuadPoly`. -/
theorem increaseQuadPoly_def (D : ℕ) (x : ℝ) :
    increaseQuadPoly D x = -8 * (D : ℝ) * x ^ 2 - 4 * (D : ℝ) * x + (4 - (D : ℝ)) / 2 := by rfl
/-- Closed-form radius `r_max = √(1 / √(4 D) - 1 / 4)` of assured radial increase (`1 ≤ D ≤ 3`). -/
noncomputable def assuredIncreaseRadius (D : ℕ) : ℝ :=
  Real.sqrt (1 / Real.sqrt (4 * (D : ℝ)) - 1 / 4)
/-- Definitional expansion of `assuredIncreaseRadius`. -/
theorem assuredIncreaseRadius_def (D : ℕ) :
    assuredIncreaseRadius D = Real.sqrt (1 / Real.sqrt (4 * (D : ℝ)) - 1 / 4) := by rfl

variable {D : ℕ}

private lemma assuredIncreaseRadicand_pos (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    0 < 1 / Real.sqrt (4 * (D : ℝ)) - 1 / 4 := by
  have hd1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
  have hd3 : (D : ℝ) ≤ 3 := Nat.cast_le_ofNat.mpr hD3
  have hsqrt_lt : Real.sqrt (4 * (D : ℝ)) < 4 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq
      (sqrt_eq_of_sq 16 4 (by norm_num) (by norm_num))
  linarith [one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt]
/-- For `1 ≤ D ≤ 3`, `0 < assuredIncreaseRadius D`. -/
theorem assuredIncreaseRadius_pos (hD1 : 1 ≤ D) (hD3 : D ≤ 3) : 0 < assuredIncreaseRadius D :=
  assuredIncreaseRadius_def D ▸ Real.sqrt_pos.mpr (assuredIncreaseRadicand_pos hD1 hD3)
private lemma assuredIncreaseRadius_sq (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    assuredIncreaseRadius D ^ 2 = 1 / Real.sqrt (4 * (D : ℝ)) - 1 / 4 :=
  assuredIncreaseRadius_def D ▸ Real.sq_sqrt (assuredIncreaseRadicand_pos hD1 hD3).le
/-- For `1 ≤ D ≤ 3`, `assuredIncreaseRadius D ^ 2` is the positive root of `increaseQuadPoly D`. -/
theorem increaseQuadPoly_assuredIncreaseRadius_sq (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    increaseQuadPoly D (assuredIncreaseRadius D ^ 2) = 0 := by
  have hd1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
  set S : ℝ := Real.sqrt (4 * (D : ℝ))
  have hS_sq : S ^ 2 = 4 * (D : ℝ) := Real.sq_sqrt (by positivity)
  let r2 : ℝ := assuredIncreaseRadius D ^ 2
  have hr2 : S * (r2 + 1 / 4) = 1 := by
    have heq : r2 + 1 / 4 = 1 / S := by dsimp [r2]; linarith [assuredIncreaseRadius_sq hD1 hD3]
    rw [heq, mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne']
  have hprod : 4 * (D : ℝ) * (r2 + 1 / 4) ^ 2 = 1 := by
    calc 4 * (D : ℝ) * (r2 + 1 / 4) ^ 2 = (S * (r2 + 1 / 4)) ^ 2 := by rw [← hS_sq]; ring
      _ = 1 := by rw [hr2]; ring
  rw [show increaseQuadPoly D r2 = -2 * (4 * (D : ℝ) * (r2 + 1 / 4) ^ 2 - 1) by
    rw [increaseQuadPoly_def]; ring, hprod]; ring
/-- For `1 ≤ D ≤ 3` and `0 ≤ x < assuredIncreaseRadius D ^ 2`, `0 < increaseQuadPoly D x`. -/
theorem increaseQuadPoly_pos_of_lt_assuredIncreaseRadius_sq (hD1 : 1 ≤ D) (hD3 : D ≤ 3) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < assuredIncreaseRadius D ^ 2) : 0 < increaseQuadPoly D x := by
  have hroot := increaseQuadPoly_assuredIncreaseRadius_sq hD1 hD3
  have hd1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
  have hdiff : increaseQuadPoly D x - increaseQuadPoly D (assuredIncreaseRadius D ^ 2) =
      (assuredIncreaseRadius D ^ 2 - x) *
        (8 * (D : ℝ) * (x + assuredIncreaseRadius D ^ 2) + 4 * (D : ℝ)) := by
    rw [increaseQuadPoly_def, increaseQuadPoly_def]; ring
  linarith [mul_pos (sub_pos.mpr hx)
    (by positivity : 0 < 8 * (D : ℝ) * (x + assuredIncreaseRadius D ^ 2) + 4 * (D : ℝ))]
/-- For `2 ≤ D ≤ 3`, `assuredIncreaseRadius D < 1 / 2`. -/
theorem assuredIncreaseRadius_lt_half (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    assuredIncreaseRadius D < 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD2
  have hsqrt_gt : 2 < Real.sqrt (4 * (D : ℝ)) :=
    sqrt_eq_of_sq 4 2 (by norm_num) (by norm_num) ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hlt : 1 / Real.sqrt (4 * (D : ℝ)) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt
  rw [assuredIncreaseRadius_def, ← sqrt_eq_of_sq (1 / 4) (1 / 2) (by norm_num) (by norm_num)]
  exact Real.sqrt_lt_sqrt (assuredIncreaseRadicand_pos (by omega) hD3).le (by linarith)
private lemma assuredIncreaseRadius_enclosure_of_poly {a b : ℝ} (hD1 : 1 ≤ D) (hD3 : D ≤ 3)
    (hb0 : 0 ≤ b) (hpa : 0 < increaseQuadPoly D (a ^ 2)) (hpb : increaseQuadPoly D (b ^ 2) < 0) :
    a < assuredIncreaseRadius D ∧ assuredIncreaseRadius D < b := by
  have hr_pos := assuredIncreaseRadius_pos hD1 hD3
  have hd1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
  have hroot := increaseQuadPoly_assuredIncreaseRadius_sq hD1 hD3; rw [increaseQuadPoly_def] at *
  exact ⟨by by_contra! hle; nlinarith [pow_le_pow_left₀ hr_pos.le hle 2,
      sq_nonneg (assuredIncreaseRadius D)],
    by by_contra! hge; nlinarith [pow_le_pow_left₀ hb0 hge 2,
      sq_nonneg (assuredIncreaseRadius D)]⟩
/-- Four-decimal-place enclosure `0.32175 < assuredIncreaseRadius 2 < 0.32185` (`≈ 0.3218`). -/
theorem assuredIncreaseRadius_two_enclosure :
    32175 / 100000 < assuredIncreaseRadius 2 ∧ assuredIncreaseRadius 2 < 32185 / 100000 :=
  assuredIncreaseRadius_enclosure_of_poly (by decide) (by decide) (by norm_num)
    (by norm_num [increaseQuadPoly_def]) (by norm_num [increaseQuadPoly_def])
/-- Four-decimal-place enclosure `0.19665 < assuredIncreaseRadius 3 < 0.19675` (`≈ 0.1967`). -/
theorem assuredIncreaseRadius_three_enclosure :
    19665 / 100000 < assuredIncreaseRadius 3 ∧ assuredIncreaseRadius 3 < 19675 / 100000 :=
  assuredIncreaseRadius_enclosure_of_poly (by decide) (by decide) (by norm_num)
    (by norm_num [increaseQuadPoly_def]) (by norm_num [increaseQuadPoly_def])
/-- At `D = 1`, `assuredIncreaseRadius 1 = 1 / 2` rather than being strictly less than `1 / 2`. -/
@[simp] theorem assuredIncreaseRadius_one : assuredIncreaseRadius 1 = 1 / 2 := by
  rw [assuredIncreaseRadius_def, show (4 : ℝ) * (1 : ℕ) = 4 by norm_num,
    sqrt_eq_of_sq 4 2 (by norm_num) (by norm_num), show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num,
    sqrt_eq_of_sq (1 / 4) (1 / 2) (by norm_num) (by norm_num)]
/-- At `D = 1`, `Metric.closedBall 0 (assuredIncreaseRadius 1)` meets the sources `±1 / 2`. -/
theorem not_disjoint_closedBall_assuredIncreaseRadius_one :
    ¬ Disjoint (Metric.closedBall 0 (assuredIncreaseRadius 1))
      (Set.range (axialSphereSource 1)) := by
  intro hdisj; refine Set.disjoint_left.mp hdisj ?_ (Set.mem_range_self (Sum.inl 0))
  rw [Metric.mem_closedBall, dist_zero_right, norm_axialSphereSource, assuredIncreaseRadius_one]

/-- Strict increase `axialInverseSquareEffect D 0 < axialInverseSquareEffect D x` for nonzero `x`
in `Metric.closedBall 0 r` when `1 ≤ D ≤ 3`, `r < 1 / 2`, and `r ≤ assuredIncreaseRadius D`. -/
theorem axialInverseSquareEffect_gt_zero_of_mem_closedBall (hD1 : 1 ≤ D) (hD3 : D ≤ 3) {r : ℝ}
    (hr_half : r < 1 / 2) (hr : r ≤ assuredIncreaseRadius D) {x : EuclideanSpace ℝ (Fin D)}
    (hx_mem : x ∈ Metric.closedBall 0 r) (hx0 : x ≠ 0) :
    axialInverseSquareEffect D 0 < axialInverseSquareEffect D x := by
  let s : ℝ := ‖x‖; have hs_pos : 0 < s := norm_pos_iff.mpr hx0
  have hs_le_r : s ≤ r := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx_mem
  have hs_lt_half : s < 1 / 2 := hs_le_r.trans_lt hr_half
  have hgt_lb := axialInverseSquareEffect_gt_lowerBound rfl hs_pos hs_lt_half.ne
  have hpoly_nn : 0 ≤ increaseQuadPoly D (s ^ 2) := by
    rcases (pow_le_pow_left₀ hs_pos.le (hs_le_r.trans hr) 2).eq_or_lt with heq | hlt
    · rw [heq, increaseQuadPoly_assuredIncreaseRadius_sq hD1 hD3]
    · exact (increaseQuadPoly_pos_of_lt_assuredIncreaseRadius_sq hD1 hD3 (sq_nonneg s) hlt).le
  have hquot_nn : 0 ≤ (s ^ 2 * increaseQuadPoly D (s ^ 2)) / (1 / 4 + s ^ 2) ^ 3 :=
    div_nonneg (mul_nonneg (sq_nonneg s) hpoly_nn) (by positivity)
  have hdiff := lowerBound_sub_eight_mul D s
  rw [show -8 * (D : ℝ) * s ^ 6 - 4 * (D : ℝ) * s ^ 4 + ((4 - (D : ℝ)) / 2) * s ^ 2 =
      s ^ 2 * increaseQuadPoly D (s ^ 2) by rw [increaseQuadPoly_def]; ring] at hdiff
  rw [axialInverseSquareEffect_zero]; linarith
/-- Guaranteed global interior minimum at `0` on `closure (Metric.ball 0 r)` (`1 ≤ D ≤ 3`). -/
theorem isMinOn_axialInverseSquareEffect_closure_ball (hD1 : 1 ≤ D) (hD3 : D ≤ 3) {r : ℝ}
    (hr0 : 0 < r) (hr_half : r < 1 / 2) (hr : r ≤ assuredIncreaseRadius D) :
    Disjoint (closure (Metric.ball 0 r)) (Set.range (axialSphereSource D)) ∧
      IsMinOn (axialInverseSquareEffect D) (closure (Metric.ball 0 r)) 0 := by
  rw [closure_ball 0 hr0.ne']
  exact ⟨disjoint_closedBall_axialSphereSource hr_half, fun x hx ↦
    if hx0 : x = 0 then hx0 ▸ le_rfl
      else (axialInverseSquareEffect_gt_zero_of_mem_closedBall hD1 hD3 hr_half hr hx hx0).le⟩
/-- Uniqueness of the global interior minimizer `0` on `closure (Metric.ball 0 r)` (`1 ≤ D ≤ 3`). -/
theorem eq_zero_of_isMinOn_axialInverseSquareEffect_closure_ball (hD1 : 1 ≤ D) (hD3 : D ≤ 3)
    {r : ℝ} (hr0 : 0 < r) (hr_half : r < 1 / 2) (hr : r ≤ assuredIncreaseRadius D)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ closure (Metric.ball 0 r))
    (hmin : IsMinOn (axialInverseSquareEffect D) (closure (Metric.ball 0 r)) x) : x = 0 := by
  rw [closure_ball 0 hr0.ne'] at hx hmin; by_contra hx0
  exact absurd (axialInverseSquareEffect_gt_zero_of_mem_closedBall hD1 hD3 hr_half hr hx hx0)
    (hmin (Metric.mem_closedBall_self hr0.le) :
      axialInverseSquareEffect D x ≤ axialInverseSquareEffect D 0).not_gt
/-- Unconditional global interior minimum at `r = assuredIncreaseRadius D` for `2 ≤ D ≤ 3`. -/
theorem isMinOn_axialInverseSquareEffect_assuredIncreaseRadius (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    Disjoint (closure (Metric.ball 0 (assuredIncreaseRadius D))) (Set.range (axialSphereSource D)) ∧
      IsMinOn (axialInverseSquareEffect D) (closure (Metric.ball 0 (assuredIncreaseRadius D))) 0 ∧
      ∀ x ∈ closure (Metric.ball 0 (assuredIncreaseRadius D)),
        IsMinOn (axialInverseSquareEffect D) (closure (Metric.ball 0 (assuredIncreaseRadius D))) x →
          x = 0 := by
  have hr0 := assuredIncreaseRadius_pos (by omega : 1 ≤ D) hD3
  obtain ⟨hdisj, hmin⟩ := isMinOn_axialInverseSquareEffect_closure_ball (by omega) hD3 hr0
    (assuredIncreaseRadius_lt_half hD2 hD3) le_rfl
  exact ⟨hdisj, hmin, fun x hx hmx ↦ eq_zero_of_isMinOn_axialInverseSquareEffect_closure_ball
    (by omega) hD3 hr0 (assuredIncreaseRadius_lt_half hD2 hD3) le_rfl hx hmx⟩
/-- For `1 ≤ D ≤ 3`, `axialInverseSquareEffect D` attains a local minimum at `0`. -/
theorem isLocalMin_axialInverseSquareEffect_zero (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    IsLocalMin (axialInverseSquareEffect D) 0 := by
  filter_upwards [Metric.closedBall_mem_nhds 0
    (lt_min (assuredIncreaseRadius_pos hD1 hD3) (by norm_num : (0 : ℝ) < 1 / 4))] with x hx
  exact if hx0 : x = 0 then hx0 ▸ le_rfl else (axialInverseSquareEffect_gt_zero_of_mem_closedBall
    hD1 hD3 ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _) hx hx0).le
/-- For `1 ≤ D ≤ 3`, `axialInverseSquareEffect D` has a strict local minimum at `0`. -/
theorem strictLocalMin_axialInverseSquareEffect_zero (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin D)),
      axialInverseSquareEffect D 0 < axialInverseSquareEffect D x := by
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0
      (lt_min (assuredIncreaseRadius_pos hD1 hD3) (by norm_num : (0 : ℝ) < 1 / 4))),
    self_mem_nhdsWithin] with x hx hx0
  exact axialInverseSquareEffect_gt_zero_of_mem_closedBall hD1 hD3
    ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _) hx hx0

end AssuredIncrease

end
end Papers.arxiv_2305_02912
