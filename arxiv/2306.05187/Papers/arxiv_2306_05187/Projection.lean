module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Bai, Yujie Wang, Xiaogang Xiong,
   Mikhail Svinin, "Safe Adaptive Multi-Agent Coverage Control", arXiv:2306.05187,
   https://arxiv.org/abs/2306.05187. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Smooth Projection Operator for Adaptive Parameter Estimation

This module formalizes the convex level function `projLevel` (`l(x)`), its gradient
`projLevelGrad` (`∇l(x)`), denominator positivity `projDenom_pos`, and the smooth projection
operator `projOp` (`Proj(x, y, l)`) used in the adaptive parameter update laws, together with
the fundamental projection inequality `lemma1_proj_ineq` for nominal parameters and the
forward-invariance bound `lemma2_proj_invariant` on trajectories governed by projected dynamics
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_05187

open scoped RealInnerProductSpace

section LevelFunction

/-- Convex projection level function
`l(x) = (‖x‖ ^ 2 - xbar ^ 2) / (2 * η * xbar + η ^ 2)` parameterized by a nominal norm bound
`xbar` and a projection boundary margin `η`. -/
@[expose] noncomputable def projLevel {E : Type*} [NormedAddCommGroup E]
    (xbar η : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ 2 - xbar ^ 2) / (2 * η * xbar + η ^ 2)

/-- Gradient `∇l(x) = (2 / (2 * η * xbar + η ^ 2)) • x` of the convex projection level function
`projLevel xbar η`. -/
@[expose] noncomputable def projLevelGrad {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (xbar η : ℝ) (x : E) : E :=
  (2 / (2 * η * xbar + η ^ 2)) • x

/-- Function-level unfolding equation for `projLevel`. -/
theorem projLevel_def {E : Type*} [NormedAddCommGroup E] (xbar η : ℝ) :
    projLevel (E := E) xbar η = fun x ↦ (‖x‖ ^ 2 - xbar ^ 2) / (2 * η * xbar + η ^ 2) :=
  rfl

/-- Evaluation of `projLevel` at a vector `x`. -/
@[simp, grind =]
theorem projLevel_apply {E : Type*} [NormedAddCommGroup E] (xbar η : ℝ) (x : E) :
    projLevel xbar η x = (‖x‖ ^ 2 - xbar ^ 2) / (2 * η * xbar + η ^ 2) :=
  rfl

/-- Function-level unfolding equation for `projLevelGrad`. -/
theorem projLevelGrad_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (xbar η : ℝ) :
    projLevelGrad (E := E) xbar η = fun x ↦ (2 / (2 * η * xbar + η ^ 2)) • x :=
  rfl

/-- Evaluation of `projLevelGrad` at a vector `x`. -/
@[simp, grind =]
theorem projLevelGrad_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (xbar η : ℝ) (x : E) :
    projLevelGrad xbar η x = (2 / (2 * η * xbar + η ^ 2)) • x :=
  rfl

/-- Positivity of the normalization denominator `2 * η * xbar + η ^ 2` when `0 ≤ xbar` and
`0 < η`. -/
theorem projDenom_pos {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η) :
    0 < 2 * η * xbar + η ^ 2 := by
  positivity

/-- Sublevel characterization `projLevel xbar η x ≤ 0 ↔ ‖x‖ ≤ xbar` for `0 ≤ xbar` and `0 < η`. -/
theorem projLevel_le_zero_iff_norm_le {E : Type*} [NormedAddCommGroup E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η) (x : E) :
    projLevel xbar η x ≤ 0 ↔ ‖x‖ ≤ xbar := by
  rw [projLevel_apply, div_le_iff₀ (projDenom_pos hxbar hη), zero_mul, sub_nonpos,
    sq_le_sq₀ (norm_nonneg x) hxbar]

/-- Strict positivity characterization `0 < projLevel xbar η x ↔ xbar < ‖x‖` for `0 ≤ xbar` and
`0 < η`. -/
theorem projLevel_pos_iff_norm_gt {E : Type*} [NormedAddCommGroup E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η) (x : E) :
    0 < projLevel xbar η x ↔ xbar < ‖x‖ := by
  rw [← not_le, projLevel_le_zero_iff_norm_le hxbar hη, not_le]

/-- Outer-boundary characterization `projLevel xbar η x ≤ 1 ↔ ‖x‖ ≤ xbar + η` for `0 ≤ xbar` and
`0 < η`. -/
theorem projLevel_le_one_iff_norm_le {E : Type*} [NormedAddCommGroup E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η) (x : E) :
    projLevel xbar η x ≤ 1 ↔ ‖x‖ ≤ xbar + η := by
  have hden : 0 < 2 * η * xbar + η ^ 2 := projDenom_pos hxbar hη
  rw [projLevel_apply, div_le_one hden, sub_le_iff_le_add]
  have hid : 2 * η * xbar + η ^ 2 + xbar ^ 2 = (xbar + η) ^ 2 := by ring
  rw [hid, sq_le_sq₀ (norm_nonneg x) (by linarith)]

/-- Fréchet differentiability of `projLevel xbar η` with gradient `projLevelGrad xbar η x`. -/
theorem hasFDerivAt_projLevel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (xbar η : ℝ) (x : E) :
    HasFDerivAt (projLevel xbar η) (innerSL ℝ (projLevelGrad xbar η x)) x := by
  set c : ℝ := 2 * η * xbar + η ^ 2
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have hmul : HasFDerivAt (fun y : E ↦ c⁻¹ * (‖y‖ ^ 2 - xbar ^ 2))
      (c⁻¹ • (2 • innerSL ℝ x)) x :=
    (hnorm.sub_const (xbar ^ 2)).const_mul c⁻¹
  have hfun : (fun y : E ↦ c⁻¹ * (‖y‖ ^ 2 - xbar ^ 2)) = projLevel xbar η := by
    ext y
    rw [projLevel_apply]
    ring
  have hlin : c⁻¹ • (2 • innerSL ℝ x) = innerSL ℝ (projLevelGrad xbar η x) := by
    ext v
    simp only [projLevelGrad_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, c]
    ring
  rwa [hfun, hlin] at hmul

/-- Chain rule for `projLevel xbar η` composed with a differentiable curve `x : ℝ → E`. -/
theorem hasDerivAt_projLevel_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (xbar η : ℝ) {x : ℝ → E} {dx : E} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ projLevel xbar η (x s)) (⟪projLevelGrad xbar η (x t), dx⟫) t := by
  have hcomp := (hasFDerivAt_projLevel xbar η (x t)).comp_hasDerivAt t hx
  rwa [innerSL_apply_apply] at hcomp

end LevelFunction

section ProjectionOperator

/-- Smooth projection operator `Proj(x, y, l)` associated with the convex level function
`projLevel xbar η`. When both `projLevel xbar η x > 0` and `⟪y, projLevelGrad xbar η x⟫ > 0`,
it subtracts the radial normal component scaled by `projLevel xbar η x`; otherwise it leaves `y`
unchanged. -/
@[expose] noncomputable def projOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (xbar η : ℝ) (x y : E) : E :=
  if 0 < projLevel xbar η x ∧ 0 < ⟪y, projLevelGrad xbar η x⟫ then
    y - projLevel xbar η x •
      ((⟪y, projLevelGrad xbar η x⟫ / ‖projLevelGrad xbar η x‖ ^ 2) • projLevelGrad xbar η x)
  else y

/-- Function-level unfolding equation for `projOp`. -/
theorem projOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (xbar η : ℝ) :
    projOp (E := E) xbar η = fun x y ↦
      if 0 < projLevel xbar η x ∧ 0 < ⟪y, projLevelGrad xbar η x⟫ then
        y - projLevel xbar η x •
          ((⟪y, projLevelGrad xbar η x⟫ / ‖projLevelGrad xbar η x‖ ^ 2) •
            projLevelGrad xbar η x)
      else y :=
  rfl

/-- Active branch of `projOp` when both `projLevel xbar η x` and
`⟪y, projLevelGrad xbar η x⟫` are strictly positive. -/
theorem projOp_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xbar η : ℝ} {x y : E}
    (hl : 0 < projLevel xbar η x) (hy : 0 < ⟪y, projLevelGrad xbar η x⟫) :
    projOp xbar η x y =
      y - projLevel xbar η x •
        ((⟪y, projLevelGrad xbar η x⟫ / ‖projLevelGrad xbar η x‖ ^ 2) •
          projLevelGrad xbar η x) :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨hl, hy⟩)

/-- Inactive branch of `projOp` when `projLevel xbar η x ≤ 0` or
`⟪y, projLevelGrad xbar η x⟫ ≤ 0`. -/
theorem projOp_of_not_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xbar η : ℝ} {x y : E}
    (h : ¬(0 < projLevel xbar η x ∧ 0 < ⟪y, projLevelGrad xbar η x⟫)) :
    projOp xbar η x y = y :=
  ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

/-- Simplified radial formula for `projOp` on its active branch, canceling the positive scaling
factor `2 / (2 * η * xbar + η ^ 2)` in `projLevelGrad`. -/
theorem projOp_eq_sub_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η) {x y : E}
    (hl : 0 < projLevel xbar η x) (hy : 0 < ⟪y, projLevelGrad xbar η x⟫) :
    projOp xbar η x y = y - projLevel xbar η x • ((⟪y, x⟫ / ‖x‖ ^ 2) • x) := by
  rw [projOp_of_pos hl hy]
  have hden : 0 < 2 * η * xbar + η ^ 2 := projDenom_pos hxbar hη
  set c : ℝ := 2 / (2 * η * xbar + η ^ 2)
  have hc : c ≠ 0 := by positivity
  have hx_gt : xbar < ‖x‖ := (projLevel_pos_iff_norm_gt hxbar hη x).mp hl
  have hx_ne : ‖x‖ ≠ 0 := by linarith
  have hgrad : projLevelGrad xbar η x = c • x := projLevelGrad_apply xbar η x
  rw [hgrad, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul, smul_smul, smul_smul]
  have hscal :
      projLevel xbar η x * (c * ⟪y, x⟫ / (c ^ 2 * ‖x‖ ^ 2)) * c =
        projLevel xbar η x * (⟪y, x⟫ / ‖x‖ ^ 2) := by
    field_simp
  rw [hscal]

/-- Fundamental projection inequality for adaptive estimation: for any nominal parameter `xStar`
satisfying `projLevel xbar η xStar ≤ 0`, the projected update `projOp xbar η x y` satisfies
`⟪x - xStar, projOp xbar η x y - y⟫ ≤ 0`. -/
theorem lemma1_proj_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η)
    {xStar x y : E} (hxStar : projLevel xbar η xStar ≤ 0) :
    ⟪x - xStar, projOp xbar η x y - y⟫ ≤ 0 := by
  by_cases h : 0 < projLevel xbar η x ∧ 0 < ⟪y, projLevelGrad xbar η x⟫
  · rcases h with ⟨hl, hy⟩
    rw [projOp_eq_sub_radial hxbar hη hl hy, sub_sub_cancel_left, inner_neg_right, neg_nonpos,
      real_inner_smul_right, real_inner_smul_right]
    have hxStar_norm : ‖xStar‖ ≤ xbar := (projLevel_le_zero_iff_norm_le hxbar hη xStar).mp hxStar
    have hx_norm : xbar < ‖x‖ := (projLevel_pos_iff_norm_gt hxbar hη x).mp hl
    have hx_pos : 0 < ‖x‖ := by linarith
    have hden : 0 < 2 / (2 * η * xbar + η ^ 2) := by
      have := projDenom_pos hxbar hη
      positivity
    have hyx : 0 < ⟪y, x⟫ := by
      rw [projLevelGrad_apply, real_inner_smul_right] at hy
      exact pos_of_mul_pos_right hy hden.le
    have hinner_diff : 0 ≤ ⟪x - xStar, x⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : ⟪xStar, x⟫ ≤ ‖xStar‖ * ‖x‖ := real_inner_le_norm xStar x
      nlinarith
    have h1 : 0 ≤ projLevel xbar η x := hl.le
    have h2 : 0 ≤ ⟪y, x⟫ / ‖x‖ ^ 2 := by positivity
    exact mul_nonneg h1 (mul_nonneg h2 hinner_diff)
  · rw [projOp_of_not_pos h, sub_self, inner_zero_right]

/-- Boundary outward-drift nonpositivity: whenever `1 ≤ projLevel xbar η z`, the directional
derivative `⟪projLevelGrad xbar η z, projOp xbar η z w⟫` is nonpositive. -/
theorem inner_projLevelGrad_projOp_le_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η)
    {z w : E} (hz : 1 ≤ projLevel xbar η z) :
    ⟪projLevelGrad xbar η z, projOp xbar η z w⟫ ≤ 0 := by
  have hl : 0 < projLevel xbar η z := by linarith
  by_cases hw : 0 < ⟪w, projLevelGrad xbar η z⟫
  · rw [projOp_of_pos hl hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm w]
    have hz_gt : xbar < ‖z‖ := (projLevel_pos_iff_norm_gt hxbar hη z).mp hl
    have hz_ne : ‖z‖ ≠ 0 := by linarith
    have hden : 0 < 2 / (2 * η * xbar + η ^ 2) := by
      have := projDenom_pos hxbar hη
      positivity
    have hg_ne : ‖projLevelGrad xbar η z‖ ≠ 0 := by
      rw [projLevelGrad_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hden]
      exact mul_ne_zero hden.ne' hz_ne
    have halg : ⟪w, projLevelGrad xbar η z⟫ -
        projLevel xbar η z * ((⟪w, projLevelGrad xbar η z⟫ /
          ‖projLevelGrad xbar η z‖ ^ 2) * ‖projLevelGrad xbar η z‖ ^ 2) =
        (1 - projLevel xbar η z) * ⟪w, projLevelGrad xbar η z⟫ := by
      have hsq : ‖projLevelGrad xbar η z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hg_ne
      field_simp
    rw [halg]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  · rw [projOp_of_not_pos (fun h ↦ hw h.2), real_inner_comm]
    exact not_lt.mp hw

/-- Forward invariance of the outer projection sublevel set: if `x(t)` satisfies
`HasDerivAt x (projOp xbar η (x t) (y t)) t` for all `t ≥ 0` and `projLevel xbar η (x 0) ≤ 1`,
then `projLevel xbar η (x t) ≤ 1` and `‖x t‖ ≤ xbar + η` for all `t ≥ 0`. -/
theorem lemma2_proj_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xbar η : ℝ} (hxbar : 0 ≤ xbar) (hη : 0 < η)
    {x y : ℝ → E}
    (hx : ∀ t ≥ 0, HasDerivAt x (projOp xbar η (x t) (y t)) t)
    (h0 : projLevel xbar η (x 0) ≤ 1) :
    ∀ t ≥ 0, projLevel xbar η (x t) ≤ 1 ∧ ‖x t‖ ≤ xbar + η := by
  intro t₁ ht₁
  suffices hlev : projLevel xbar η (x t₁) ≤ 1 from
    ⟨hlev, (projLevel_le_one_iff_norm_le hxbar hη (x t₁)).mp hlev⟩
  let φ : ℝ → ℝ := fun s ↦ projLevel xbar η (x s)
  have hφ_deriv : ∀ s ≥ 0,
      HasDerivAt φ (⟪projLevelGrad xbar η (x s), projOp xbar η (x s) (y s)⟫) s :=
    fun s hs ↦ hasDerivAt_projLevel_comp xbar η (hx s hs)
  have hφ_diff : ∀ s ≥ 0, DifferentiableAt ℝ φ s :=
    fun s hs ↦ (hφ_deriv s hs).differentiableAt
  have hφ_contOn : ContinuousOn φ (Set.Icc 0 t₁) :=
    fun s hs ↦ (hφ_diff s hs.1).continuousAt.continuousWithinAt
  by_contra! hgt
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | φ s ≤ 1}
  have hS_closed : IsClosed S :=
    hφ_contOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht₁⟩, h0⟩⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t₁ := lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ by
    have : φ t₁ ≤ 1 := heq ▸ hs₀_mem.2
    linarith)
  have hanti : AntitoneOn φ (Set.Icc s₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ t₁)
      (hφ_contOn.mono (Set.Icc_subset_Icc_left hs₀_mem.1.1)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hφ_diff s (by linarith [hs₀_mem.1.1, hs.1])).differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_nonneg : 0 ≤ s := by linarith [hs₀_mem.1.1, hs.1]
      have hs_ge_one : 1 ≤ φ s := by
        by_contra! hlt
        have hs_in : s ∈ S := ⟨⟨hs_nonneg, hs.2.le⟩, hlt.le⟩
        have hs_le : s ≤ s₀ := le_csSup hS_bdd hs_in
        linarith [hs.1]
      rw [(hφ_deriv s hs_nonneg).deriv]
      exact inner_projLevelGrad_projOp_le_zero hxbar hη hs_ge_one
  have hle : φ t₁ ≤ φ s₀ := hanti
    (Set.left_mem_Icc.mpr hs₀_mem.1.2)
    (Set.right_mem_Icc.mpr hs₀_mem.1.2)
    hs₀_mem.1.2
  linarith [hs₀_mem.2]

end ProjectionOperator

end Papers.arxiv_2306_05187

end
