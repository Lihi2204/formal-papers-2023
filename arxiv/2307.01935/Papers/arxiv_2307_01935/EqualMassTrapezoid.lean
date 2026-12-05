module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01935.EqualMassBifurcation
public import Papers.arxiv_2307_01935.TwoDumbbellsSymmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
/-!
# Pairwise Equal-Mass Two-Dumbbell Problem: Trapezoid `L²`, Bifurcation Radius, and Stability
Chapter 5, Section 5.3.3 of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a Planar
Newtonian Gravitational System* (`arXiv:2307.01935v1`, lines 1675–1981), under standard Lean
axioms: `trapezoid_angMomSq_properties`, `trapezoidCurvaturePoly_deriv_two_and_sign`,
`coordHessian_trapezoid_entries`, `exists_equalMass_trapezoid_bifurcation_radius`,
`trapezoid_energetic_instability`, `trapezoid_half_linear_instability`, and
`equalMass_trapezoid_linearly_stable_witness`. -/
@[expose] public section
namespace Papers.arxiv_2307_01935
open Filter Matrix Polynomial Set
open scoped Topology BigOperators ContDiff

/-! ### 1. Calculus Helpers & Trapezoid `L²(r)` Derivatives, Asymptotics & Curvature -/
private lemma trap_cd2_ev_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x : E} (h : ContDiffAt ℝ 2 φ x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
  (h.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
private lemma trap_hasDerivAt_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {c c' : ℝ → E} {c'' : E} (hF : ContDiffAt ℝ 2 F (c 0))
    (hc_cont : ContinuousAt c 0) (hc : ∀ᶠ t in 𝓝 0, HasDerivAt c (c' t) t)
    (hc' : HasDerivAt c' c'' 0) : HasDerivAt (deriv (fun t ↦ F (c t)))
      (fderiv ℝ (fderiv ℝ F) (c 0) (c' 0) (c' 0) + fderiv ℝ F (c 0) c'') 0 := by
  refine ((((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hc.self_of_nhds).clm_apply
      hc').congr_of_eventuallyEq ?_
  filter_upwards [hc, hc_cont.eventually (trap_cd2_ev_diff hF)] with t hct hFt
  exact (hFt.hasFDerivAt.comp_hasDerivAt t hct).deriv
private lemma hasDerivAt_inv_sqrt_cube {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hpos : 0 < Real.sqrt (f x)) :
    HasDerivAt (fun t ↦ 1 / (Real.sqrt (f t)) ^ 3) (-3 * f' / (2 * (Real.sqrt (f x)) ^ 5)) x := by
  have hfx : f x ≠ 0 := fun h0 ↦ by rw [h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  refine ((((Real.hasDerivAt_sqrt hfx).comp x hf).pow 3).inv
    (pow_ne_zero 3 hpos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div]) |>.congr_deriv
        (by simp only [Pi.pow_apply, Function.comp_apply]; field_simp [hpos.ne']; ring)
/-- Exact radial derivative formula for `trapezoidAngMomSq` (Section 5.3.3, line 1745). -/
theorem TwoDumbbells.hasDerivAt_trapezoidAngMomSq (S : TwoDumbbells) {r : ℝ}
    (hds : 0 < trapezoidDistSame S.ℓ₁ r) :
    HasDerivAt S.trapezoidAngMomSq
      (-(3 / 2) * r * (r ^ 2 + S.moiSum) ^ 2 *
          (1 / (trapezoidDistSame S.ℓ₁ r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) +
        2 * r * (r ^ 2 + S.moiSum) *
          (1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)) r := by
  have hd1 := hasDerivAt_inv_sqrt_cube (((hasDerivAt_pow 2 r).add_const
    ((2 * S.ℓ₁ - 1) ^ 2 / 4)).congr_deriv (by ring) : HasDerivAt _ (2 * r) r) hds
  have hd2 := hasDerivAt_inv_sqrt_cube (((hasDerivAt_pow 2 r).add_const (1 / 4 : ℝ)).congr_deriv
    (by ring) : HasDerivAt _ (2 * r) r) (trapezoidDistOpp_pos r)
  have hdI : HasDerivAt (fun x ↦ (x ^ 2 + S.moiSum) ^ 2 / 2)
      (2 * r * (r ^ 2 + S.moiSum)) r :=
    ((((hasDerivAt_pow 2 r).add_const S.moiSum).pow 2).div_const 2).congr_deriv (by norm_num; ring)
  exact (hdI.fun_mul (hd1.fun_add hd2)).congr_deriv (by
    simp only [trapezoidDistSame_def, trapezoidDistOpp_def] at hds ⊢; ring)
/-- Derivative, `r = 0` slope, `r → ∞`, and `r → 0⁺` asymptotics of `L²(r)` (lines 1743–1745). -/
theorem TwoDumbbells.IsPairwiseEqualMass.trapezoid_angMomSq_properties {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) :
    (∀ r > 0, deriv (fun r' ↦ S.angMomSq2DB r' (Real.pi / 2) (Real.pi / 2)) r =
      -(3 / 2) * r * (r ^ 2 + S.moiSum) ^ 2 *
          (1 / (trapezoidDistSame S.ℓ₁ r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) +
        2 * r * (r ^ 2 + S.moiSum) *
          (1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)) ∧
    (S.ℓ₁ ≠ 1 / 2 → 0 < S.trapezoidAngMomSq 0 ∧ deriv S.trapezoidAngMomSq 0 = 0) ∧
    Tendsto (fun r ↦ S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2)) atTop atTop ∧
    (S.ℓ₁ = 1 / 2 →
      Tendsto (fun r ↦ S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2)) (𝓝[>] 0) atTop) := by
  refine ⟨fun r hr ↦ ?_, fun hne ↦ ?_, ?_, fun hhalf ↦ ?_⟩
  · have hev : (fun r' ↦ S.angMomSq2DB r' (Real.pi / 2) (Real.pi / 2)) =ᶠ[𝓝 r]
        S.trapezoidAngMomSq := by
      filter_upwards [eventually_gt_nhds hr] with _ h; exact hS.angMomSq2DB_trapezoid_eq h.ne'
    rw [hev.deriv_eq, (S.hasDerivAt_trapezoidAngMomSq (trapezoidDistSame_pos_of_pos hr)).deriv]
  · have hds0 := trapezoidDistSame_pos_of_ne_half hne 0
    exact ⟨by rw [TwoDumbbells.trapezoidAngMomSq_def]; positivity [S.rotInertia_pos 0, hds0,
      trapezoidDistOpp_pos 0], by rw [(S.hasDerivAt_trapezoidAngMomSq hds0).deriv]; ring⟩
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 16))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [hS.angMomSq2DB_trapezoid_eq (by linarith), TwoDumbbells.trapezoidAngMomSq_def]
    have hinv := one_div_le_one_div_of_le (pow_pos (trapezoidDistOpp_pos r) 3) (pow_le_pow_left₀
      (trapezoidDistOpp_pos r).le (by rw [trapezoidDistOpp_def, Real.sqrt_le_iff]
                                      exact ⟨by positivity, by nlinarith⟩ :
        trapezoidDistOpp r ≤ 2 * r) 3)
    have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg r)
      (by linarith [S.moiSum_pos] : r ^ 2 ≤ r ^ 2 + S.moiSum) 2) zero_le_two)
      hinv (by positivity) (by positivity)
    have hadd : 1 / (trapezoidDistOpp r) ^ 3 ≤
        1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 + 1 / (trapezoidDistOpp r) ^ 3 :=
      le_add_of_nonneg_left (one_div_nonneg.mpr
        (pow_nonneg (trapezoidDistSame_pos_of_pos (by linarith : 0 < r)).le 3))
    have h2 := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ (r ^ 2 + S.moiSum) ^ 2 / 2)
    linarith [show id r * (1 / 16) = (r ^ 2) ^ 2 / 2 * (1 / (2 * r) ^ 3) by
      dsimp; field_simp; ring]
  · refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (tendsto_inv_nhdsGT_zero.atTop_mul_const
      (by positivity [S.moiSum_pos] : 0 < S.moiSum ^ 2 / 2))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have hds_r : trapezoidDistSame S.ℓ₁ r = r := by
      rw [trapezoidDistSame_def, hhalf]; norm_num; exact Real.sqrt_sq hr0.le
    rw [hS.angMomSq2DB_trapezoid_eq hr0.ne', TwoDumbbells.trapezoidAngMomSq_def, hds_r]
    have hr3 : r ^ 3 ≤ r := by nlinarith [hr0, hr1, sq_nonneg r]
    have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ S.moiSum_pos.le
      (le_add_of_nonneg_left (sq_nonneg r)) 2) zero_le_two)
      (inv_eq_one_div r ▸ one_div_le_one_div_of_le (pow_pos hr0 3) hr3)
      (by positivity) (by positivity)
    have hadd : 1 / r ^ 3 ≤ 1 / r ^ 3 + 1 / (trapezoidDistOpp r) ^ 3 :=
      le_add_of_nonneg_right (one_div_nonneg.mpr (pow_nonneg (trapezoidDistOpp_pos r).le 3))
    have h2 := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ (r ^ 2 + S.moiSum) ^ 2 / 2)
    linarith [show r⁻¹ * (S.moiSum ^ 2 / 2) = S.moiSum ^ 2 / 2 * r⁻¹ by ring]
/-- Degree-7 curvature sign polynomial at `r = 0` (Section 5.3.3, lines 1750–1753). -/
def trapezoidCurvaturePoly (ℓ M : ℝ) : ℝ :=
  -3 * ℓ ^ 7 * (1 + M) ^ 2 - 3 * ℓ ^ 6 * (9 + 14 * M + 5 * M ^ 2) -
    2 * ℓ ^ 5 * (51 + 58 * M + 15 * M ^ 2) - 10 * ℓ ^ 4 * (21 + 16 * M + 3 * M ^ 2) -
    5 * ℓ ^ 3 * (51 + 22 * M + 3 * M ^ 2) - 2 * ℓ ^ 2 * (93 + 8 * M + 3 * M ^ 2) +
    28 * ℓ * (M - 3) + 8 * (M - 3)
/-- Exact `r = 0` second derivative of `trapezoidAngMomSq` and sign dichotomy (lines 1750–1755). -/
theorem trapezoidCurvaturePoly_deriv_two_and_sign {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M) :
    let S := TwoDumbbells.equalMass (M / (1 + M)) (ℓ / (2 * (1 + ℓ)))
      (by positivity) (div_lt_one (by positivity) |>.mpr (by linarith))
      (by positivity) (div_lt_one (by positivity) |>.mpr (by linarith))
    deriv (deriv S.trapezoidAngMomSq) 0 =
        S.moiSum / (M * (1 + ℓ) ^ 2) * trapezoidCurvaturePoly ℓ M ∧
      (M < 3 → deriv (deriv S.trapezoidAngMomSq) 0 < 0) ∧
      (3 < M → ∃ δ > 0, ∀ ℓ' ∈ Ioo 0 δ, 0 < trapezoidCurvaturePoly ℓ' M) := by
  intro S; have h1l : (1 + ℓ) ≠ 0 := by positivity
  have h1M : (1 + M) ≠ 0 := by positivity
  have hne : S.ℓ₁ ≠ 1 / 2 := fun h ↦ by
    simp only [S, TwoDumbbells.equalMass_ℓ₁] at h; linarith [(div_eq_iff (by positivity)).mp h]
  let K : ℝ → ℝ := fun r ↦ -(3 / 2) * (r ^ 2 + S.moiSum) ^ 2 *
      (1 / (trapezoidDistSame S.ℓ₁ r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) +
    2 * (r ^ 2 + S.moiSum) * (1 / (trapezoidDistSame S.ℓ₁ r) ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)
  have hds0 := trapezoidDistSame_pos_of_ne_half hne 0; have hdo0 := trapezoidDistOpp_pos 0
  have hds0_v : trapezoidDistSame S.ℓ₁ 0 = 1 / (2 * (1 + ℓ)) := by
    simp only [trapezoidDistSame_def, S, TwoDumbbells.equalMass_ℓ₁]
    rw [show (0 : ℝ) ^ 2 + (2 * (ℓ / (2 * (1 + ℓ))) - 1) ^ 2 / 4 = (1 / (2 * (1 + ℓ))) ^ 2 by
      field_simp [h1l]; ring, Real.sqrt_sq (by positivity)]
  have hK_diff : DifferentiableAt ℝ K 0 := by
    have h0sq : (0 : ℝ) ^ 2 + (2 * S.ℓ₁ - 1) ^ 2 / 4 ≠ 0 := by
      have hpos := (sq_pos_of_pos hds0).ne'
      rwa [trapezoidDistSame_def, Real.sq_sqrt (by positivity)] at hpos
    have hs1 : DifferentiableAt ℝ (trapezoidDistSame S.ℓ₁) 0 := by
      rw [show trapezoidDistSame S.ℓ₁ = fun r ↦ Real.sqrt (r ^ 2 + (2 * S.ℓ₁ - 1) ^ 2 / 4) from
        funext (trapezoidDistSame_def S.ℓ₁)]
      exact ((Real.contDiffAt_sqrt h0sq).differentiableAt one_ne_zero).comp 0 (by fun_prop)
    have hs2 : DifferentiableAt ℝ trapezoidDistOpp 0 := by
      rw [show trapezoidDistOpp = fun r ↦ Real.sqrt (r ^ 2 + 1 / 4) from
        funext trapezoidDistOpp_def]
      exact ((Real.contDiffAt_sqrt (by norm_num : (0 : ℝ) ^ 2 + 1 / 4 ≠ 0)).differentiableAt
        one_ne_zero).comp 0 (by fun_prop)
    have hp : DifferentiableAt ℝ (fun r ↦ r ^ 2 + S.moiSum) 0 := by fun_prop
    exact (((hp.pow 2).const_mul _).mul (((differentiableAt_const 1).div (hs1.pow 5)
      (pow_ne_zero 5 hds0.ne')).add ((differentiableAt_const 1).div (hs2.pow 5)
      (pow_ne_zero 5 hdo0.ne')))).add ((hp.const_mul 2).mul (((differentiableAt_const 1).div
        (hs1.pow 3) (pow_ne_zero 3 hds0.ne')).add ((differentiableAt_const 1).div (hs2.pow 3)
        (pow_ne_zero 3 hdo0.ne'))))
  have hid : deriv (deriv S.trapezoidAngMomSq) 0 =
      S.moiSum / (M * (1 + ℓ) ^ 2) * trapezoidCurvaturePoly ℓ M := by
    rw [show deriv S.trapezoidAngMomSq = fun r ↦ r * K r from funext fun r ↦ by
        rw [(S.hasDerivAt_trapezoidAngMomSq (trapezoidDistSame_pos_of_ne_half hne r)).deriv]; ring,
      ((hasDerivAt_id' 0).fun_mul hK_diff.hasDerivAt).deriv]
    have hBs : S.moiSum = (1 + M) * (M * ℓ ^ 2 + (2 + ℓ) ^ 2) / (16 * M * (1 + ℓ) ^ 2) := by
      rw [S.moiSum_def, S.moi₁_def, S.moi₂_def]; simp only [S, TwoDumbbells.equalMass_x₁₁,
        TwoDumbbells.equalMass_x₁₂, TwoDumbbells.equalMass_x₂₁, TwoDumbbells.equalMass_x₂₂,
        TwoDumbbells.equalMass_M₁, TwoDumbbells.equalMass_M₂, TwoDumbbells.equalMass_ℓ₁,
        TwoDumbbells.equalMass_ℓ₂]; field_simp [hM.ne', h1M, h1l]; ring
    simp only [one_mul, zero_mul, add_zero, K, hds0_v, hBs, trapezoidCurvaturePoly,
      show trapezoidDistOpp 0 = 1 / 2 by rw [trapezoidDistOpp_def, show (0 : ℝ) ^ 2 + 1 / 4 =
        (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; field_simp [hM.ne', h1l]; ring
  refine ⟨hid, fun hM3 ↦ ?_, fun hM3 ↦ ?_⟩
  · rw [hid]; refine mul_neg_of_pos_of_neg (div_pos S.moiSum_pos (by positivity)) ?_
    unfold trapezoidCurvaturePoly; nlinarith [mul_neg_of_pos_of_neg hℓ (by linarith : M - 3 < 0),
      show 0 < ℓ ^ 7 * (1 + M) ^ 2 by positivity,
      show 0 < ℓ ^ 6 * (9 + 14 * M + 5 * M ^ 2) by positivity,
      show 0 < ℓ ^ 5 * (51 + 58 * M + 15 * M ^ 2) by positivity,
      show 0 < ℓ ^ 4 * (21 + 16 * M + 3 * M ^ 2) by positivity,
      show 0 < ℓ ^ 3 * (51 + 22 * M + 3 * M ^ 2) by positivity,
      show 0 < ℓ ^ 2 * (93 + 8 * M + 3 * M ^ 2) by positivity]
  · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((by unfold trapezoidCurvaturePoly; fun_prop :
        Continuous fun ℓ' ↦ trapezoidCurvaturePoly ℓ' M).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simp [trapezoidCurvaturePoly]; linarith :
        (0 : ℝ) < trapezoidCurvaturePoly 0 M)))
    exact ⟨δ, hδ, fun ℓ' hℓ' ↦ hb (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hℓ'.1]; exact hℓ'.2))⟩

/-! ### 2. Trapezoid Hessian Entries & `ℬ_{TP}(r₂)` Bifurcation Radius -/
private lemma amended2DB_eq (S : TwoDumbbells) (L : ℝ) :
    S.cyclicLagrangian2DB.amendedPotential L = fun q ↦ S.amendedPotential2DB L (q 0) (q 1) (q 2) :=
  funext fun q ↦ S.cyclicLagrangian2DB_amendedPotential L q
private lemma hasDerivAt_trapInvCube (S : TwoDumbbells) {r : ℝ} (hr : 0 < r)
    (hS : S.IsPairwiseEqualMass) (u v : Fin 2) :
    HasDerivAt (fun s ↦ 1 / (S.dist2DB u v r s (Real.pi / 2)) ^ 3)
        (-3 * (2 * S.rodOffset₁ u * r) / (2 * (S.dist2DB u v r (Real.pi / 2) (Real.pi / 2)) ^ 5))
        (Real.pi / 2) ∧
      HasDerivAt (fun s ↦ 1 / (S.dist2DB u v r (Real.pi / 2) s) ^ 3)
        (-3 * (-2 * S.rodOffset₂ v * r) / (2 * (S.dist2DB u v r (Real.pi / 2) (Real.pi / 2)) ^ 5))
        (Real.pi / 2) := by
  have hp := (hS.trapezoid_mem_collisionFreeSet2DB hr).2 u v
  have hcm1 : HasDerivAt (fun s ↦ Real.cos (s - Real.pi / 2)) 0 (Real.pi / 2) := by
    simpa [sub_self, Real.sin_zero] using
      ((hasDerivAt_id' (Real.pi / 2)).sub_const (Real.pi / 2)).cos
  have hcm2 : HasDerivAt (fun s ↦ Real.cos (Real.pi / 2 - s)) 0 (Real.pi / 2) := by
    simpa [sub_self, Real.sin_zero] using
      ((hasDerivAt_const (Real.pi / 2) (Real.pi / 2)).fun_sub (hasDerivAt_id' (Real.pi / 2))).cos
  refine ⟨hasDerivAt_inv_sqrt_cube (((((((hasDerivAt_const (Real.pi / 2) (r ^ 2)).fun_sub
    ((Real.hasDerivAt_cos _).const_mul (2 * S.rodOffset₁ u * r))).add_const _).fun_sub
    (hcm1.const_mul (2 * S.rodOffset₁ u * S.rodOffset₂ v))).add_const _).add_const _).congr_deriv
      (by simp [Real.sin_pi_div_two])) hp,
    hasDerivAt_inv_sqrt_cube (((((((hasDerivAt_const (Real.pi / 2) (r ^ 2)).sub_const _).fun_add
      ((Real.hasDerivAt_cos _).const_mul (2 * S.rodOffset₂ v * r))).fun_sub
      (hcm2.const_mul (2 * S.rodOffset₁ u * S.rodOffset₂ v))).add_const _).add_const _).congr_deriv
      (by simp [Real.sin_pi_div_two])) hp⟩
private lemma deriv_trap_ang_comb {c a₁ b₁ d₀' d₁' d₂' d₃' : ℝ} {A B f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (hA : HasDerivAt A a₁ (Real.pi / 2)) (hB : HasDerivAt B b₁ (Real.pi / 2))
    (hf₀ : HasDerivAt f₀ d₀' (Real.pi / 2)) (hf₁ : HasDerivAt f₁ d₁' (Real.pi / 2))
    (hf₂ : HasDerivAt f₂ d₂' (Real.pi / 2)) (hf₃ : HasDerivAt f₃ d₃' (Real.pi / 2)) :
    deriv (fun s ↦ c * ((A s - B s) * (f₀ s - f₁ s) + (A s + B s) * (f₂ s - f₃ s))) (Real.pi / 2) =
      c * ((a₁ - b₁) * (f₀ (Real.pi / 2) - f₁ (Real.pi / 2)) +
          (A (Real.pi / 2) - B (Real.pi / 2)) * (d₀' - d₁') +
        ((a₁ + b₁) * (f₂ (Real.pi / 2) - f₃ (Real.pi / 2)) +
          (A (Real.pi / 2) + B (Real.pi / 2)) * (d₂' - d₃'))) :=
  ((((hA.fun_sub hB).fun_mul (hf₀.fun_sub hf₁)).fun_add
    ((hA.fun_add hB).fun_mul (hf₂.fun_sub hf₃))).const_mul c).deriv
/-- `coordHessian` entries at the equal-mass trapezoid `(r, π / 2, π / 2)` (lines 1784–1793). -/
theorem TwoDumbbells.IsPairwiseEqualMass.coordHessian_trapezoid_entries {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, Real.pi / 2]
    let ds := trapezoidDistSame S.ℓ₁ r; let d_opp := trapezoidDistOpp r
    H.IsSymm ∧ H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 0 = 0 ∧ H 2 0 = 0 ∧
      H 1 1 = (S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) -
        (3 / 8) * S.ℓ₁ ^ 2 * r ^ 2 * (1 / ds ^ 5 + 1 / d_opp ^ 5) ∧
      H 2 2 = (S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) -
        (3 / 8) * S.ℓ₂ ^ 2 * r ^ 2 * (1 / ds ^ 5 + 1 / d_opp ^ 5) ∧
      H 1 2 = -(S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) +
        (3 / 8) * S.ℓ₁ * S.ℓ₂ * r ^ 2 * (1 / ds ^ 5 - 1 / d_opp ^ 5) := by
  intro H ds d_opp; set q₀ : Fin 3 → ℝ := ![r, Real.pi / 2, Real.pi / 2]
  have hmem := hS.trapezoid_mem_collisionFreeSet2DB hr
  have hVcd : ContDiffAt ℝ 2 (S.cyclicLagrangian2DB.amendedPotential L) q₀ := by
    rw [amended2DB_eq]; exact ((S.contDiffOn_amendedPotential2DB L).contDiffAt
      (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).of_le (by simp)
  have hSymm : H.IsSymm := coordHessian_isSymm hVcd
  have h0_off (j : Fin 3) (hfn : ∀ s : ℝ, 0 < s → deriv (fun u ↦
      S.cyclicLagrangian2DB.amendedPotential L (Function.update (Function.update q₀ 0 s) j u))
      (Function.update q₀ 0 s j) = 0) : H 0 j = 0 := by
    have hev : (fun s ↦ deriv (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L
        (Function.update (Function.update q₀ 0 s) j u)) (Function.update q₀ 0 s j)) =ᶠ[𝓝 r]
        fun _ ↦ 0 := by filter_upwards [eventually_gt_nhds hr] with s hs; exact hfn s hs
    rw [show H 0 j = _ from coordHessian_eq_iterated_partial hVcd 0 j,
      show q₀ 0 = r by simp [q₀], hev.deriv_eq, deriv_const]
  have h01 : H 0 1 = 0 := h0_off 1 fun s hs ↦ by simpa [amended2DB_eq, q₀] using
    (hS.trapezoid_angular_eq_zero L s (hS.trapezoid_mem_collisionFreeSet2DB hs).2).1
  have h02 : H 0 2 = 0 := h0_off 2 fun s hs ↦ by simpa [amended2DB_eq, q₀] using
    (hS.trapezoid_angular_eq_zero L s (hS.trapezoid_mem_collisionFreeSet2DB hs).2).2
  obtain ⟨hd00, hd01, hd10, hd11⟩ := hS.dist2DB_trapezoid r
  have hds_pos := trapezoidDistSame_pos_of_pos (ℓ₁ := S.ℓ₁) hr
  have hdo_pos := trapezoidDistOpp_pos r
  have hnh1 : ∀ᶠ s in 𝓝 (Real.pi / 2), ∀ u v : Fin 2, 0 < S.dist2DB u v r s (Real.pi / 2) :=
    ((by fun_prop : ContinuousAt (fun s : ℝ ↦ (![r, s, Real.pi / 2] : Fin 3 → ℝ))
      (Real.pi / 2)).eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).mono fun _ h ↦ h.2
  have hnh2 : ∀ᶠ s in 𝓝 (Real.pi / 2), ∀ u v : Fin 2, 0 < S.dist2DB u v r (Real.pi / 2) s :=
    ((by fun_prop : ContinuousAt (fun s : ℝ ↦ (![r, Real.pi / 2, s] : Fin 3 → ℝ))
      (Real.pi / 2)).eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).mono fun _ h ↦ h.2
  have hsin1 : HasDerivAt (fun s ↦ Real.sin (s - Real.pi / 2)) 1 (Real.pi / 2) := by
    simpa [sub_self, Real.cos_zero] using
      ((hasDerivAt_id' (Real.pi / 2)).sub_const (Real.pi / 2)).sin
  have hsin2 : HasDerivAt (fun s ↦ Real.sin (Real.pi / 2 - s)) (-1) (Real.pi / 2) := by
    simpa [sub_self, Real.cos_zero] using
      ((hasDerivAt_const (Real.pi / 2) (Real.pi / 2)).fun_sub (hasDerivAt_id' (Real.pi / 2))).sin
  have hsin_pi2 : HasDerivAt Real.sin 0 (Real.pi / 2) := Real.cos_pi_div_two ▸ Real.hasDerivAt_sin _
  have hd_θ₁ (u v) := (hasDerivAt_trapInvCube S hr hS u v).1
  have hd_θ₂ (u v) := (hasDerivAt_trapInvCube S hr hS u v).2
  have h11 : H 1 1 = (S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) -
      (3 / 8) * S.ℓ₁ ^ 2 * r ^ 2 * (1 / ds ^ 5 + 1 / d_opp ^ 5) := by
    have hev : deriv (fun s ↦ S.amendedPotential2DB L r s (Real.pi / 2)) =ᶠ[𝓝 (Real.pi / 2)]
        fun s ↦ (S.ℓ₁ / 16) * ((S.ℓ₂ * Real.sin (s - Real.pi / 2) - 2 * r * Real.sin s) *
          (1 / S.dist2DB 0 0 r s (Real.pi / 2) ^ 3 - 1 / S.dist2DB 1 0 r s (Real.pi / 2) ^ 3) +
          (S.ℓ₂ * Real.sin (s - Real.pi / 2) + 2 * r * Real.sin s) *
          (1 / S.dist2DB 1 1 r s (Real.pi / 2) ^ 3 - 1 / S.dist2DB 0 1 r s (Real.pi / 2) ^ 3)) := by
      filter_upwards [hnh1] with s hs2
      rw [(S.hasDerivAt_amendedPotential2DB_θ₁ L hs2).deriv, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]; ring
    rw [show H 1 1 = _ from coordHessian_diag_eq_deriv_deriv hVcd 1,
      show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L (Function.update q₀ 1 u)) =
        fun s ↦ S.amendedPotential2DB L r s (Real.pi / 2) by ext s; rw [amended2DB_eq]; simp [q₀],
      show q₀ 1 = Real.pi / 2 by simp [q₀], hev.deriv_eq,
      deriv_trap_ang_comb (hsin1.const_mul S.ℓ₂) (hsin_pi2.const_mul (2 * r))
        (hd_θ₁ 0 0) (hd_θ₁ 1 0) (hd_θ₁ 1 1) (hd_θ₁ 0 1)]
    simp only [hd00, hd01, hd10, hd11, TwoDumbbells.rodOffset₁_zero, TwoDumbbells.rodOffset₁_one,
      hS.1, hS.x₁₂_eq, sub_self, Real.sin_zero, Real.sin_pi_div_two,
      show trapezoidDistSame S.ℓ₁ r = ds from rfl, show trapezoidDistOpp r = d_opp from rfl]
    field_simp [hds_pos.ne', hdo_pos.ne']; ring
  have h22 : H 2 2 = (S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) -
      (3 / 8) * S.ℓ₂ ^ 2 * r ^ 2 * (1 / ds ^ 5 + 1 / d_opp ^ 5) := by
    have hev : deriv (fun s ↦ S.amendedPotential2DB L r (Real.pi / 2) s) =ᶠ[𝓝 (Real.pi / 2)]
        fun s ↦ (S.ℓ₂ / 16) * ((S.ℓ₁ * Real.sin (Real.pi / 2 - s) - 2 * r * Real.sin s) *
          (1 / S.dist2DB 0 1 r (Real.pi / 2) s ^ 3 - 1 / S.dist2DB 0 0 r (Real.pi / 2) s ^ 3) +
          (S.ℓ₁ * Real.sin (Real.pi / 2 - s) + 2 * r * Real.sin s) *
          (1 / S.dist2DB 1 0 r (Real.pi / 2) s ^ 3 - 1 / S.dist2DB 1 1 r (Real.pi / 2) s ^ 3)) := by
      filter_upwards [hnh2] with s hs2
      rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L hs2).deriv, hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]; ring
    rw [show H 2 2 = _ from coordHessian_diag_eq_deriv_deriv hVcd 2,
      show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L (Function.update q₀ 2 u)) =
        fun s ↦ S.amendedPotential2DB L r (Real.pi / 2) s by ext s; rw [amended2DB_eq]; simp [q₀],
      show q₀ 2 = Real.pi / 2 by simp [q₀], hev.deriv_eq,
      deriv_trap_ang_comb (hsin2.const_mul S.ℓ₁) (hsin_pi2.const_mul (2 * r))
        (hd_θ₂ 0 1) (hd_θ₂ 0 0) (hd_θ₂ 1 0) (hd_θ₂ 1 1)]
    simp only [hd00, hd01, hd10, hd11, TwoDumbbells.rodOffset₂_zero, TwoDumbbells.rodOffset₂_one,
      hS.2, hS.x₂₂_eq, sub_self, Real.sin_zero, Real.sin_pi_div_two,
      show trapezoidDistSame S.ℓ₁ r = ds from rfl, show trapezoidDistOpp r = d_opp from rfl]
    field_simp [hds_pos.ne', hdo_pos.ne']; ring
  have h12 : H 1 2 = -(S.ℓ₁ * S.ℓ₂ / 8) * (1 / ds ^ 3 - 1 / d_opp ^ 3) +
      (3 / 8) * S.ℓ₁ * S.ℓ₂ * r ^ 2 * (1 / ds ^ 5 - 1 / d_opp ^ 5) := by
    have hev : (fun s ↦ deriv (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L
        (Function.update (Function.update q₀ 1 s) 2 u)) (Function.update q₀ 1 s 2)) =ᶠ[
        𝓝 (Real.pi / 2)]
        fun s ↦ (S.ℓ₂ / 16) * ((S.ℓ₁ * Real.sin (s - Real.pi / 2) - 2 * r) *
          (1 / S.dist2DB 0 1 r s (Real.pi / 2) ^ 3 - 1 / S.dist2DB 0 0 r s (Real.pi / 2) ^ 3) +
          (S.ℓ₁ * Real.sin (s - Real.pi / 2) + 2 * r) *
          (1 / S.dist2DB 1 0 r s (Real.pi / 2) ^ 3 - 1 / S.dist2DB 1 1 r s (Real.pi / 2) ^ 3)) := by
      filter_upwards [hnh1] with s hs2
      rw [show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential L (Function.update
          (Function.update q₀ 1 s) 2 u)) = fun u ↦ S.amendedPotential2DB L r s u by
        ext u; rw [amended2DB_eq]; simp [q₀], show Function.update q₀ 1 s 2 = Real.pi / 2 by
        simp [q₀], (S.hasDerivAt_amendedPotential2DB_θ₂ L hs2).deriv, Real.sin_pi_div_two,
        hS.1, hS.2, hS.x₁₂_eq, hS.x₂₂_eq]; ring
    rw [show H 1 2 = _ from coordHessian_eq_iterated_partial hVcd 1 2,
      show q₀ 1 = Real.pi / 2 by simp [q₀], hev.deriv_eq,
      deriv_trap_ang_comb (hsin1.const_mul S.ℓ₁) (hasDerivAt_const (Real.pi / 2) (2 * r))
        (hd_θ₁ 0 1) (hd_θ₁ 0 0) (hd_θ₁ 1 0) (hd_θ₁ 1 1)]
    simp only [hd00, hd01, hd10, hd11, TwoDumbbells.rodOffset₁_zero, TwoDumbbells.rodOffset₁_one,
      hS.1, hS.x₁₂_eq, sub_self, Real.sin_zero,
      show trapezoidDistSame S.ℓ₁ r = ds from rfl, show trapezoidDistOpp r = d_opp from rfl]
    field_simp [hds_pos.ne', hdo_pos.ne']; ring
  exact ⟨hSymm, h01, h02, (hSymm.apply 1 0).symm.trans h01, (hSymm.apply 2 0).symm.trans h02,
    h11, h22, h12⟩
private lemma inv35_sqrt {x l u a₃ b₃ a₅ b₅ : ℝ} (hl0 : 0 < l := by norm_num)
    (hl : l ^ 2 < x := by norm_num) (hu : x < u ^ 2 := by norm_num) (hlu : l < u := by norm_num)
    (ha₃ : a₃ < 1 / u ^ 3 := by norm_num) (hb₃ : 1 / l ^ 3 < b₃ := by norm_num)
    (ha₅ : a₅ < 1 / u ^ 5 := by norm_num) (hb₅ : 1 / l ^ 5 < b₅ := by norm_num) :
    (a₃ < 1 / Real.sqrt x ^ 3 ∧ 1 / Real.sqrt x ^ 3 < b₃) ∧
      (a₅ < 1 / Real.sqrt x ^ 5 ∧ 1 / Real.sqrt x ^ 5 < b₅) :=
  have hs : l < Real.sqrt x ∧ Real.sqrt x < u :=
    ⟨(Real.lt_sqrt hl0.le).mpr hl, (Real.sqrt_lt' (hl0.trans hlu)).mpr hu⟩
  ⟨⟨ha₃.trans (one_div_lt_one_div_of_lt (pow_pos (hl0.trans hs.1) 3)
      (pow_lt_pow_left₀ hs.2 (hl0.trans hs.1).le (by norm_num))),
    (one_div_lt_one_div_of_lt (pow_pos hl0 3) (pow_lt_pow_left₀ hs.1 hl0.le
      (by norm_num))).trans hb₃⟩,
   ⟨ha₅.trans (one_div_lt_one_div_of_lt (pow_pos (hl0.trans hs.1) 5)
      (pow_lt_pow_left₀ hs.2 (hl0.trans hs.1).le (by norm_num))),
    (one_div_lt_one_div_of_lt (pow_pos hl0 5) (pow_lt_pow_left₀ hs.1 hl0.le
      (by norm_num))).trans hb₅⟩⟩
/-- `(1, 1)` trapezoid Hessian entry at `ℓ₁ = 3 / 4` (`r > 0`). -/
noncomputable def trapH11 (r : ℝ) : ℝ :=
  (3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
    (27 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5)
theorem trapH11_def (r : ℝ) : trapH11 r =
    (3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
      (27 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) :=
  rfl
/-- `(2, 2)` trapezoid Hessian entry at `ℓ₁ = 3 / 4` (`r > 0`). -/
noncomputable def trapH22 (r : ℝ) : ℝ :=
  (3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
    (3 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5)
theorem trapH22_def (r : ℝ) : trapH22 r =
    (3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
      (3 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) :=
  rfl
/-- `(1, 2)` trapezoid Hessian entry at `ℓ₁ = 3 / 4` (`r > 0`). -/
noncomputable def trapH12 (r : ℝ) : ℝ :=
  -(3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) +
    (9 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 - 1 / (trapezoidDistOpp r) ^ 5)
theorem trapH12_def (r : ℝ) : trapH12 r =
    -(3 / 128) * (1 / (trapezoidDistSame (3 / 4) r) ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) +
      (9 / 128) * r ^ 2 * (1 / (trapezoidDistSame (3 / 4) r) ^ 5 - 1 / (trapezoidDistOpp r) ^ 5) :=
  rfl
private lemma trapDet_narrow_lo_hi :
    trapH11 (36 / 100) * trapH22 (36 / 100) - (trapH12 (36 / 100)) ^ 2 < 0 ∧
      0 < trapH11 (3601 / 10000) * trapH22 (3601 / 10000) - (trapH12 (3601 / 10000)) ^ 2 := by
  obtain ⟨ids3, ids5⟩ := inv35_sqrt (x := (36 / 100 : ℝ) ^ 2 + (2 * (3 / 4) - 1) ^ 2 / 4)
    (l := 109573 / 250000) (u := 438293 / 1000000) (a₃ := 1187699 / 100000)
    (b₃ := 296927 / 25000) (a₅ := 154567 / 2500) (b₅ := 154569 / 2500)
  obtain ⟨ido3, ido5⟩ := inv35_sqrt (x := (36 / 100 : ℝ) ^ 2 + 1 / 4)
    (l := 154029 / 250000) (u := 616117 / 1000000) (a₃ := 427573 / 100000)
    (b₃ := 53447 / 12500) (a₅ := 112637 / 10000) (b₅ := 112639 / 10000)
  obtain ⟨jds3, jds5⟩ := inv35_sqrt (x := (3601 / 10000 : ℝ) ^ 2 + (2 * (3 / 4) - 1) ^ 2 / 4)
    (l := 219187 / 500000) (u := 3507 / 8000) (a₃ := 148379 / 12500)
    (b₃ := 1187041 / 100000) (a₅ := 61769 / 1000) (b₅ := 308849 / 5000)
  obtain ⟨jdo3, jdo5⟩ := inv35_sqrt (x := (3601 / 10000 : ℝ) ^ 2 + 1 / 4)
    (l := 24647 / 40000) (u := 38511 / 62500) (a₃ := 8549 / 2000)
    (b₃ := 427453 / 100000) (a₅ := 112583 / 10000) (b₅ := 22517 / 2000)
  have hr1 : (36 / 100 : ℝ) ^ 2 = 81 / 625 := by norm_num
  have hr2 : (3601 / 10000 : ℝ) ^ 2 = 12967201 / 100000000 := by norm_num
  have ha11 : (-182 / 100 : ℝ) < trapH11 (36 / 100) ∧ trapH11 (36 / 100) < 0 := by
    rw [trapH11_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr1]
    exact ⟨by linarith only [ids3.1, ido3.2, ids5.2, ido5.2],
      by linarith only [ids3.2, ido3.1, ids5.1, ido5.1]⟩
  have ha22 : (-4387 / 100000 : ℝ) < trapH22 (36 / 100) ∧ trapH22 (36 / 100) < 0 := by
    rw [trapH22_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr1]
    exact ⟨by linarith only [ids3.1, ido3.2, ids5.2, ido5.2],
      by linarith only [ids3.2, ido3.1, ids5.1, ido5.1]⟩
  have ha12_lo : (28259 / 100000 : ℝ) < trapH12 (36 / 100) := by
    rw [trapH12_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr1]
    linarith only [ids3.2, ido3.1, ids5.1, ido5.2]
  have hb11_hi : trapH11 (3601 / 10000) < -18194 / 10000 := by
    rw [trapH11_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr2]
    linarith only [jds3.2, jdo3.1, jds5.1, jdo5.1]
  have hb22_hi : trapH22 (3601 / 10000) < -4391 / 100000 := by
    rw [trapH22_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr2]
    linarith only [jds3.2, jdo3.1, jds5.1, jdo5.1]
  have hb12 : (0 : ℝ) < trapH12 (3601 / 10000) ∧ trapH12 (3601 / 10000) < 28252 / 100000 := by
    rw [trapH12_def, trapezoidDistSame_def, trapezoidDistOpp_def, hr2]
    exact ⟨by linarith only [jds3.2, jdo3.1, jds5.1, jdo5.2],
      by linarith only [jds3.1, jdo3.2, jds5.2, jdo5.1]⟩
  exact ⟨by nlinarith [ha11.1, ha11.2, ha22.1, ha22.2, ha12_lo],
    by nlinarith [hb11_hi, hb22_hi, hb12.1, hb12.2]⟩
/-- Existence of a root `rStar ∈ (0.36, 0.3601)` of `trapH11 * trapH22 - trapH12^2 = 0`. -/
theorem exists_trap_bifRadius_det_zero :
    ∃ rStar ∈ Ioo (36 / 100 : ℝ) (3601 / 10000 : ℝ),
      trapH11 rStar * trapH22 rStar - (trapH12 rStar) ^ 2 = 0 := by
  let det_fn : ℝ → ℝ := fun r ↦ trapH11 r * trapH22 r - (trapH12 r) ^ 2
  have hcont_det : ContinuousOn det_fn (Icc (36 / 100) (3601 / 10000)) := by
    refine Continuous.continuousOn ?_; dsimp only [det_fn]; unfold trapH11 trapH22 trapH12
    have c1 : Continuous (fun r : ℝ ↦ trapezoidDistSame (3 / 4) r) := by
      rw [show (fun r : ℝ ↦ trapezoidDistSame (3 / 4) r) =
        fun r ↦ Real.sqrt (r ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4) from
          funext (trapezoidDistSame_def (3 / 4))]; fun_prop
    have c2 : Continuous trapezoidDistOpp := by
      rw [show trapezoidDistOpp = fun r ↦ Real.sqrt (r ^ 2 + 1 / 4) from
        funext trapezoidDistOpp_def]; fun_prop
    have _ : Continuous (fun r : ℝ ↦ 1 / (trapezoidDistSame (3 / 4) r) ^ 3) :=
      continuous_const.div (c1.pow 3) fun r ↦
        pow_ne_zero 3 (trapezoidDistSame_pos_of_ne_half (by norm_num) r).ne'
    have _ : Continuous (fun r : ℝ ↦ 1 / (trapezoidDistSame (3 / 4) r) ^ 5) :=
      continuous_const.div (c1.pow 5) fun r ↦
        pow_ne_zero 5 (trapezoidDistSame_pos_of_ne_half (by norm_num) r).ne'
    have _ : Continuous (fun r ↦ 1 / (trapezoidDistOpp r) ^ 3) :=
      continuous_const.div (c2.pow 3) fun r ↦ pow_ne_zero 3 (trapezoidDistOpp_pos r).ne'
    have _ : Continuous (fun r ↦ 1 / (trapezoidDistOpp r) ^ 5) :=
      continuous_const.div (c2.pow 5) fun r ↦ pow_ne_zero 5 (trapezoidDistOpp_pos r).ne'; fun_prop
  obtain ⟨rStar, hrStar_Icc, hrStar_det⟩ := intermediate_value_Icc (by norm_num) hcont_det
    ⟨trapDet_narrow_lo_hi.1.le, trapDet_narrow_lo_hi.2.le⟩
  exact ⟨rStar, ⟨lt_of_le_of_ne hrStar_Icc.1 fun h ↦ by subst h; linarith [trapDet_narrow_lo_hi.1],
    lt_of_le_of_ne hrStar_Icc.2 fun h ↦ by subst h; linarith [trapDet_narrow_lo_hi.2]⟩, hrStar_det⟩
/-- **Existence of the `ℬ_{TP}(r₂)` Bifurcation Radius** at `ℓ₁ = 3 / 4` (lines 1675–1683). -/
theorem exists_equalMass_trapezoid_bifurcation_radius {M₁ : ℝ} (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1)
    (L : ℝ) :
    let S := TwoDumbbells.equalMass M₁ (3 / 4) hM₁ hM₁_lt (by norm_num) (by norm_num)
    ∃ rStar ∈ Ioo (36 / 100 : ℝ) (3601 / 10000 : ℝ),
      (![rStar, Real.pi / 2, Real.pi / 2] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB ∧
      deriv (fun θ₁' ↦ S.amendedPotential2DB L rStar θ₁' (Real.pi / 2)) (Real.pi / 2) = 0 ∧
      deriv (fun θ₂' ↦ S.amendedPotential2DB L rStar (Real.pi / 2) θ₂') (Real.pi / 2) = 0 ∧
      let Hs := (coordHessian (S.cyclicLagrangian2DB.amendedPotential L)
        ![rStar, Real.pi / 2, Real.pi / 2]).submatrix Fin.succ Fin.succ
      Hs.IsSymm ∧ Hs.det = 0 ∧ Hs.trace < 0 := by
  intro S; have hS := TwoDumbbells.isPairwiseEqualMass_equalMass hM₁ hM₁_lt
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hℓ₁ : S.ℓ₁ = 3 / 4 := rfl; have hℓ₂ : S.ℓ₂ = 1 / 4 := by simp [S]; norm_num
  obtain ⟨rStar, hrStar_Ioo, hrStar_det⟩ := exists_trap_bifRadius_det_zero
  have hr_pos : 0 < rStar := by linarith [hrStar_Ioo.1]
  have hmem := hS.trapezoid_mem_collisionFreeSet2DB hr_pos
  obtain ⟨hSymm, _, _, _, _, h11, h22, h12⟩ := hS.coordHessian_trapezoid_entries L hr_pos
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L)
    ![rStar, Real.pi / 2, Real.pi / 2]
  have h11' : H 1 1 = trapH11 rStar := by rw [show H 1 1 = _ from h11, hℓ₁, hℓ₂, trapH11]; ring
  have h22' : H 2 2 = trapH22 rStar := by rw [show H 2 2 = _ from h22, hℓ₁, hℓ₂, trapH22]; ring
  have h12' : H 1 2 = trapH12 rStar := by rw [show H 1 2 = _ from h12, hℓ₁, hℓ₂, trapH12]; ring
  have h21 : H 2 1 = H 1 2 := (hSymm.apply 2 1).symm
  obtain ⟨ids3, ids5⟩ := inv35_sqrt (x := rStar ^ 2 + (2 * (3 / 4 : ℝ) - 1) ^ 2 / 4)
    (l := 437 / 1000) (u := 440 / 1000) (hl := by nlinarith [hrStar_Ioo.1])
    (hu := by nlinarith [hrStar_Ioo.2]) (a₃ := 11) (b₃ := 12) (a₅ := 60) (b₅ := 64)
  have hds5 : 60 < 1 / (trapezoidDistSame (3 / 4) rStar) ^ 5 := by
    rw [trapezoidDistSame_def]; exact ids5.1
  have hds3 : 1 / (trapezoidDistSame (3 / 4) rStar) ^ 3 < 12 := by
    rw [trapezoidDistSame_def]; exact ids3.2
  have hprod : (36 / 100 : ℝ) ^ 2 * 60 ≤
      rStar ^ 2 * (1 / (trapezoidDistSame (3 / 4) rStar) ^ 5) :=
    mul_le_mul (by nlinarith [hrStar_Ioo.1]) hds5.le (by positivity) (by positivity)
  have hr2o : 0 ≤ rStar ^ 2 * (1 / (trapezoidDistOpp rStar) ^ 5) :=
    mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr (pow_nonneg (trapezoidDistOpp_pos rStar).le 5))
  refine ⟨rStar, hrStar_Ioo, hmem, (hS.trapezoid_angular_eq_zero L rStar hmem.2).1,
    (hS.trapezoid_angular_eq_zero L rStar hmem.2).2,
    funext fun i ↦ funext fun j ↦ hSymm.apply i.succ j.succ, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]; change H 1 1 * H 2 2 - H 1 2 * H 2 1 = 0
    rw [h21, h11', h22', h12']; simpa [sq] using hrStar_det
  · rw [Matrix.trace_fin_two]; simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]; change H 1 1 + H 2 2 < 0; rw [h11', h22']; unfold trapH11 trapH22
    linarith [hds3, hprod, hr2o, show 0 ≤ 1 / (trapezoidDistOpp rStar) ^ 3 from
      one_div_nonneg.mpr (pow_nonneg (trapezoidDistOpp_pos rStar).le 3)]

/-! ### 3. Energetic Instability, `ℓ₁ = 1/2` Linear Instability & `ℓ₁ ≠ 1/2` Stability -/
private lemma not_isLocalMin_of_deriv_two_neg {φ : ℝ → ℝ} {c : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t) (hd0 : deriv φ 0 = 0)
    (hdd : HasDerivAt (deriv φ) c 0) (hc : c < 0) : ¬ IsLocalMin φ 0 := by
  intro hloc; have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv φ t < 0 := by
    filter_upwards [self_mem_nhdsWithin, hdd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hc)]
      with t (ht_pos : 0 < t) ht
    simp only [hd0, sub_zero, smul_eq_mul] at ht
    simpa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne'] using mul_lt_mul_of_pos_left ht ht_pos
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp (hloc.and hdiff)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
  let t₁ := min (δ₁ / 2) (δ₂ / 2); have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hb₁ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ t₁) : s ∈ Metric.ball (0 : ℝ) δ₁ := Metric.mem_ball.mpr
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
        linarith [min_le_left (δ₁ / 2) (δ₂ / 2), half_lt_self hδ₁])
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ ht₁_pos
    (fun _ hs ↦ (hsub₁ (hb₁ hs.1 hs.2)).2.continuousAt.continuousWithinAt)
    (fun _ hs ↦ (hsub₁ (hb₁ hs.1.le hs.2.le)).2.differentiableWithinAt)
  have hneg_ξ : deriv φ ξ < 0 := hsub₂ ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
    linarith [hξ.2, min_le_right (δ₁ / 2) (δ₂ / 2), half_lt_self hδ₂]), hξ.1⟩
  rw [hslope] at hneg_ξ; have hlt := mul_neg_of_neg_of_pos hneg_ξ ht₁_pos
  rw [sub_zero, div_mul_cancel₀ _ ht₁_pos.ne'] at hlt; linarith [(hsub₁ (hb₁ ht₁_pos.le le_rfl)).1]
/-- **Unconditional Energetic Instability of Equal-Mass Trapezoid RE** (lines 1784–1887). -/
theorem TwoDumbbells.IsPairwiseEqualMass.trapezoid_energetic_instability {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun t ↦ S.amendedPotential2DB L r (Real.pi / 2 + t) (Real.pi / 2 + t))) 0 =
        -(3 * r ^ 2 / 8) *
          ((2 * S.ℓ₁ - 1) ^ 2 / (trapezoidDistSame S.ℓ₁ r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) ∧
      deriv (deriv (fun t ↦ S.amendedPotential2DB L r (Real.pi / 2 + t) (Real.pi / 2 + t))) 0 < 0 ∧
      ![0, 1, 1] ⬝ᵥ
          (coordHessian (S.cyclicLagrangian2DB.amendedPotential L)
            ![r, Real.pi / 2, Real.pi / 2] *ᵥ ![0, 1, 1]) < 0 ∧
      ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L) S.collisionFreeSet2DB
          ![r, Real.pi / 2, Real.pi / 2] ∧
      ¬ Optimization.IsStrictLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L)
          S.collisionFreeSet2DB ![r, Real.pi / 2, Real.pi / 2] := by
  set q₀ : Fin 3 → ℝ := ![r, Real.pi / 2, Real.pi / 2]; let v : Fin 3 → ℝ := ![0, 1, 1]
  let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) q₀
  have hmem := hS.trapezoid_mem_collisionFreeSet2DB hr
  have hVcd : ContDiffAt ℝ 2 (S.cyclicLagrangian2DB.amendedPotential L) q₀ := by
    rw [amended2DB_eq]; exact ((S.contDiffOn_amendedPotential2DB L).contDiffAt
      (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).of_le (by simp)
  obtain ⟨hSymm, _, _, _, _, h11, h22, h12⟩ := hS.coordHessian_trapezoid_entries L hr
  have h21 : H 2 1 = H 1 2 := (hSymm.apply 2 1).symm
  have hquad : v ⬝ᵥ (H *ᵥ v) = -(3 * r ^ 2 / 8) *
      ((2 * S.ℓ₁ - 1) ^ 2 / (trapezoidDistSame S.ℓ₁ r) ^ 5 + 1 / (trapezoidDistOpp r) ^ 5) := by
    rw [show v ⬝ᵥ (H *ᵥ v) = H 1 1 + H 1 2 + H 2 1 + H 2 2 by
        simp [v, dotProduct, mulVec, Fin.sum_univ_three]; ring,
      h21, show H 1 1 = _ from h11, show H 2 2 = _ from h22, show H 1 2 = _ from h12]
    linear_combination -(3 * r ^ 2 / 8) * (1 / (trapezoidDistSame S.ℓ₁ r) ^ 5) *
        ((S.ℓ₁ - S.ℓ₂ + 2 * S.ℓ₁ - 1) * (by linarith [S.hℓ_sum] : S.ℓ₁ - S.ℓ₂ = 2 * S.ℓ₁ - 1)) -
      (3 * r ^ 2 / 8) * (1 / (trapezoidDistOpp r) ^ 5) * ((S.ℓ₁ + S.ℓ₂ + 1) * S.hℓ_sum)
  let φ : ℝ → ℝ := fun t ↦ S.amendedPotential2DB L r (Real.pi / 2 + t) (Real.pi / 2 + t)
  have hφ_eq : φ = fun t ↦ S.cyclicLagrangian2DB.amendedPotential L (q₀ + t • v) := by
    ext t; rw [S.cyclicLagrangian2DB_amendedPotential]; simp [φ, q₀, v]
  have hline_cont : Continuous (fun s : ℝ ↦ q₀ + s • v) := by fun_prop
  have hq0 : q₀ + (0 : ℝ) • v = q₀ := by simp
  have hline_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ q₀ + s • v) v t :=
    ((hasDerivAt_const t q₀).fun_add ((hasDerivAt_id' t).smul_const v)).congr_deriv (by simp)
  have hddφ : HasDerivAt (deriv φ) (v ⬝ᵥ (H *ᵥ v)) 0 := by
    rw [hφ_eq]; exact (trap_hasDerivAt_deriv_comp (hq0.symm ▸ hVcd) hline_cont.continuousAt
      (Eventually.of_forall hline_deriv) (hasDerivAt_const 0 v)).congr_deriv
      (by rw [hq0, map_zero, add_zero, fderiv_fderiv_pi_eq_dotProduct_mulVec])
  have hneg : v ⬝ᵥ (H *ᵥ v) < 0 := by
    rw [hquad]; exact mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hr])
      (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _)
        (pow_nonneg (trapezoidDistSame_pos_of_pos hr).le 5))
        (one_div_pos.mpr (pow_pos (trapezoidDistOpp_pos r) 5)))
  have hnot_min : ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L)
      S.collisionFreeSet2DB q₀ := fun hmin ↦ by
    refine not_isLocalMin_of_deriv_two_neg ?_ (deriv_zero_of_even fun t ↦ by
      simpa [φ, sub_eq_add_neg] using hS.amendedPotential2DB_symmetric_even (by simp) L r t t)
      hddφ hneg ?_
    · rw [hφ_eq]; filter_upwards [hline_cont.continuousAt.eventually (hq0 ▸ trap_cd2_ev_diff hVcd)]
        with t hVt
      exact (hVt.hasFDerivAt.comp_hasDerivAt t (hline_deriv t)).differentiableAt
    · rw [IsLocalMin, IsMinFilter]; filter_upwards [hline_cont.continuousAt.eventually
        (hq0 ▸ hmin.isLocalMin (S.isOpen_collisionFreeSet2DB.mem_nhds hmem))] with t ht
      simpa [hφ_eq, hq0] using ht
  exact ⟨hddφ.deriv.trans hquad, hddφ.deriv ▸ hneg, hneg, hnot_min,
    fun hs ↦ hnot_min hs.isLocalMinOn⟩
/-- **Unconditional Linear Instability of `ℓ₁ = 1 / 2` Trapezoid RE**
(`\label{fig:EqMassLinearization_RM1_Trap}`, line 1948). -/
theorem TwoDumbbells.IsPairwiseEqualMass.trapezoid_half_linear_instability {S : TwoDumbbells}
    (hS : S.IsPairwiseEqualMass) (hℓ : S.ℓ₁ = 1 / 2) {r L : ℝ} (hr : 0 < r)
    (hre : L ^ 2 = S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2)) :
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, Real.pi / 2]
    charPolyC2_2DB S.moi₁ S.moi₂ r L H =
        -1 / (2 * r ^ 3) - 3 * r ^ 2 / (2 * (trapezoidDistOpp r) ^ 5) ∧
      charPolyC2_2DB S.moi₁ S.moi₂ r L H < 0 ∧
      ¬ (∀ z : ℂ, Polynomial.aeval z (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly = 0 →
          z.re = 0 ∧ z ≠ 0) := by
  intro H; have hℓ₂ : S.ℓ₂ = 1 / 2 := by linarith [S.hℓ_sum, hℓ]
  have hmem := hS.trapezoid_mem_collisionFreeSet2DB hr
  obtain ⟨hSymm, _, _, _, _, h11, h22, h12⟩ := hS.coordHessian_trapezoid_entries L hr
  have hB₁ := S.moi₁_pos.ne'; have hB₂ := S.moi₂_pos.ne'
  have hI : r ^ 2 + S.moi₁ + S.moi₂ ≠ 0 := by linarith [S.rotInertia_pos r, S.moiSum_def]
  have h00 := S.coordHessian_amendedPotential2DB_00_at_re L hr hmem.2 hre
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h00
  have hBsum_inv : 1 / S.moi₁ + 1 / S.moi₂ = 16 := by
    rw [hS.moi₁_eq, hS.moi₂_eq, hℓ, hℓ₂]; field_simp [S.hM₁.ne', S.hM₂.ne']; linarith [S.hM_sum]
  have hc2 : charPolyC2_2DB S.moi₁ S.moi₂ r L H =
      -1 / (2 * r ^ 3) - 3 * r ^ 2 / (2 * (trapezoidDistOpp r) ^ 5) := by
    have hds : trapezoidDistSame S.ℓ₁ r = r := by
      rw [trapezoidDistSame_def, hℓ]; norm_num; exact Real.sqrt_sq hr.le
    have hdo5 : (trapezoidDistOpp r) ^ 5 = (trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4) := by
      rw [← show trapezoidDistOpp r ^ 2 = r ^ 2 + 1 / 4 from by
        rw [trapezoidDistOpp_def, Real.sq_sqrt (by positivity)]]; ring
    rw [charPolyC2_2DB_def, hre.trans (hS.angMomSq2DB_trapezoid_eq hr.ne'),
      TwoDumbbells.trapezoidAngMomSq_def, show H 0 0 = _ from h00,
      (hS.trapezoid_angMomSq_properties).1 r hr, show H 1 1 = _ from h11,
      show H 2 2 = _ from h22, show H 1 2 = _ from h12, hds, hℓ, hℓ₂, hdo5,
      show r ^ 2 + S.moi₁ + S.moi₂ = r ^ 2 + S.moiSum by rw [S.moiSum_def]; ring]
    have hang : (r ^ 2 + S.moi₁) / (S.moi₁ * r ^ 2) * ((1 / 2 * (1 / 2) / 8) * (1 / r ^ 3 -
          1 / (trapezoidDistOpp r) ^ 3) - (3 / 8) * (1 / 2 : ℝ) ^ 2 * r ^ 2 * (1 / r ^ 5 +
          1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) +
        (r ^ 2 + S.moi₂) / (S.moi₂ * r ^ 2) * ((1 / 2 * (1 / 2) / 8) * (1 / r ^ 3 -
          1 / (trapezoidDistOpp r) ^ 3) - (3 / 8) * (1 / 2 : ℝ) ^ 2 * r ^ 2 * (1 / r ^ 5 +
          1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) =
        (2 / r ^ 2 + 16) * ((1 / 32 : ℝ) * (1 / r ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
          (3 / 32) * r ^ 2 * (1 / r ^ 5 + 1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) := by
      have hBm : (r ^ 2 + S.moi₁) / (S.moi₁ * r ^ 2) + (r ^ 2 + S.moi₂) / (S.moi₂ * r ^ 2) =
          2 / r ^ 2 + (1 / S.moi₁ + 1 / S.moi₂) := by field_simp [hB₁, hB₂, hr.ne']; ring
      rw [hBsum_inv] at hBm
      linear_combination ((1 / 32 : ℝ) * (1 / r ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
        (3 / 32) * r ^ 2 * (1 / r ^ 5 + 1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) * hBm
    linear_combination hang + (by
      rw [← S.moiSum_def]; field_simp [hr.ne', (trapezoidDistOpp_pos r).ne',
        (S.rotInertia_pos r).ne', (by positivity : r ^ 2 + 1 / 4 ≠ 0)]; ring :
      4 * ((r ^ 2 + S.moiSum) ^ 2 / 2 * (1 / r ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)) *
          (S.moi₁ + S.moi₂) / (r ^ 2 + S.moiSum) ^ 3 +
        (2 / r ^ 2 + 16) * ((1 / 32 : ℝ) * (1 / r ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) -
          (3 / 32) * r ^ 2 * (1 / r ^ 5 + 1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) +
        2 / r ^ 2 * (-(1 / 2 * (1 / 2) / 8) * (1 / r ^ 3 - 1 / (trapezoidDistOpp r) ^ 3) +
          3 / 8 * (1 / 2) * (1 / 2) * r ^ 2 * (1 / r ^ 5 -
            1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) +
        r / (r ^ 2 + S.moiSum) ^ 2 * (-(3 / 2) * r * (r ^ 2 + S.moiSum) ^ 2 * (1 / r ^ 5 +
          1 / ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4))) + 2 * r * (r ^ 2 + S.moiSum) *
          (1 / r ^ 3 + 1 / (trapezoidDistOpp r) ^ 3)) -
        (-1 / (2 * r ^ 3) - 3 * r ^ 2 / (2 * ((trapezoidDistOpp r) ^ 3 * (r ^ 2 + 1 / 4)))) = 0)
  have hc2_neg : charPolyC2_2DB S.moi₁ S.moi₂ r L H < 0 := by
    rw [hc2, neg_div]; linarith [show 0 < 1 / (2 * r ^ 3) by positivity,
      div_pos (by positivity : 0 < 3 * r ^ 2)
        (mul_pos two_pos (pow_pos (trapezoidDistOpp_pos r) 5))]
  refine ⟨hc2, hc2_neg, fun hall ↦ ?_⟩
  have hcp := linearizedMatrix2DB_charpoly (L := L) hSymm hB₁ hB₂ hr.ne' hI
  linarith [((sextic_purelyImaginary_roots_iff (charPolyC2_2DB S.moi₁ S.moi₂ r L H)
    (charPolyC1_2DB S.moi₁ S.moi₂ r L H) (charPolyC0_2DB S.moi₁ S.moi₂ r H)).mp fun z hz ↦
      hall z (by rw [hcp]; simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
        hz)).2.1]
private lemma mul_Ioo {a₁ a₂ b₁ b₂ x y : ℝ} (hx : a₁ < x ∧ x < a₂) (hy : b₁ < y ∧ y < b₂)
    (ha : 0 < a₁ := by norm_num) (hb : 0 < b₁ := by norm_num) : a₁ * b₁ < x * y ∧ x * y < a₂ * b₂ :=
  ⟨by nlinarith [ha, hb, hx.1, hy.1], by nlinarith [ha, hb, hx.1, hx.2, hy.1, hy.2]⟩
private lemma lin_Ioo (x : ℝ) {a b : ℝ} (h1 : a < x) (h2 : x < b) : a < x ∧ x < b := ⟨h1, h2⟩
private lemma witness_numeric_bounds
    {invDs3 invDo3 invDs5 invDo5 H00 H11 H22 H12 linH det2_r2 c₂ c₁ c₀ : ℝ}
    (i_ds3 : (6338 / 100 : ℝ) < invDs3 ∧ invDs3 < 6340 / 100)
    (i_do3 : (7980 / 1000 : ℝ) < invDo3 ∧ invDo3 < 7982 / 1000)
    (i_ds5 : (10077 / 10 : ℝ) < invDs5 ∧ invDs5 < 1008)
    (i_do5 : (3187 / 100 : ℝ) < invDo5 ∧ invDo5 < 3188 / 100)
    (hH00 : H00 = -(3 / 5000 : ℝ) * (invDs5 + invDo5) + (8 / 3129 : ℝ) * (invDs3 + invDo3))
    (hH11 : H11 = (3 / 128 : ℝ) * (invDs3 - invDo3) - (27 / 320000 : ℝ) * (invDs5 + invDo5))
    (hH22 : H22 = (3 / 128 : ℝ) * (invDs3 - invDo3) - (3 / 320000 : ℝ) * (invDs5 + invDo5))
    (hH12 : H12 = -(3 / 128 : ℝ) * (invDs3 - invDo3) + (9 / 320000 : ℝ) * (invDs5 - invDo5))
    (hlin : linH = (32 / 9 : ℝ) * H11 + 32 * H22 - (3 / 8 : ℝ) * ((1 / 4 : ℝ) * invDs5 + invDo5))
    (hdet2 : det2_r2 = -((9 / 1024 : ℝ) * ((invDs3 - invDo3) * ((1 / 4 : ℝ) * invDs5 + invDo5))) +
      (81 / 10240000 : ℝ) * (invDs5 * invDo5))
    (hc2 : c₂ = (6250 / 3129 : ℝ) * (invDs3 + invDo3) + linH + H00)
    (hc1 : c₁ = (20480000 / 28161 : ℝ) * ((invDs3 + invDo3) *
        ((81 / 1024 : ℝ) * H22 + (1 / 1024 : ℝ) * H11 - (9 / 512 : ℝ) * H12)) +
      (66752 / 1875 : ℝ) * det2_r2 + H00 * linH)
    (hc0 : c₀ = (66752 / 1875 : ℝ) * (H00 * det2_r2)) :
    0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ := by
  have bH00 := lin_Ioo H00 (a := -4415 / 10000) (by linarith only [hH00, i_ds3.1, i_do3.1,
    i_ds5.2, i_do5.2])
    (b := -4412 / 10000) (by linarith only [hH00, i_ds3.2, i_do3.2, i_ds5.1, i_do5.1])
  have bH11 := lin_Ioo H11 (a := 12106 / 10000) (by linarith only [hH11, i_ds3.1, i_do3.2,
    i_ds5.2, i_do5.2])
    (b := 12112 / 10000) (by linarith only [hH11, i_ds3.2, i_do3.1, i_ds5.1, i_do5.1])
  have bH22 := lin_Ioo H22 (a := 12886 / 10000) (by linarith only [hH22, i_ds3.1, i_do3.2,
    i_ds5.2, i_do5.2])
    (b := 12892 / 10000) (by linarith only [hH22, i_ds3.2, i_do3.1, i_ds5.1, i_do5.1])
  have bH12 := lin_Ioo H12 (a := -12715 / 10000) (by linarith only [hH12, i_ds3.2, i_do3.1,
    i_ds5.1, i_do5.2])
    (b := -12709 / 10000) (by linarith only [hH12, i_ds3.1, i_do3.2, i_ds5.2, i_do5.1])
  have blinH := lin_Ioo linH (a := -6093 / 100) (by linarith only [hlin, bH11.1, bH22.1, i_ds5.2,
    i_do5.2]) (b := -6085 / 100) (by linarith only [hlin, bH11.2, bH22.2, i_ds5.1, i_do5.1])
  have bC := mul_Ioo i_ds5 i_do5; have bAB := mul_Ioo
    (lin_Ioo (invDs3 - invDo3) (a := 5539 / 100) (by linarith only [i_ds3.1, i_do3.2])
      (b := 5543 / 100) (by linarith only [i_ds3.2, i_do3.1]))
    (lin_Ioo ((1 / 4 : ℝ) * invDs5 + invDo5) (a := 28379 / 100)
      (by linarith only [i_ds5.1, i_do5.1])
    (b := 28389 / 100) (by linarith only [i_ds5.2, i_do5.2]))
  have bdet2 := lin_Ioo det2_r2 (a := -13806 / 100) (by linarith only [hdet2, bAB.2, bC.1])
    (b := -13790 / 100) (by linarith only [hdet2, bAB.1, bC.2])
  have bc2' := lin_Ioo c₂ (a := 8116 / 100) (by linarith only [hc2, i_ds3.1, i_do3.1, blinH.1,
    bH00.1]) (b := 8130 / 100) (by linarith only [hc2, i_ds3.2, i_do3.2, blinH.2, bH00.2])
  have bnH00 := lin_Ioo (-H00) (a := 4412 / 10000) (by linarith only [bH00.2]) (b := 4415 / 10000)
    (by linarith only [bH00.1])
  have bP1 := mul_Ioo
    (lin_Ioo (invDs3 + invDo3) (a := 7135 / 100) (by linarith only [i_ds3.1, i_do3.1])
      (b := 7139 / 100) (by linarith only [i_ds3.2, i_do3.2]))
    (lin_Ioo ((81 / 1024 : ℝ) * H22 + (1 / 1024 : ℝ) * H11 - (9 / 512 : ℝ) * H12)
      (a := 12545 / 100000) (by linarith only [bH22.1, bH11.1, bH12.2])
      (b := 12552 / 100000) (by linarith only [bH22.2, bH11.2, bH12.1]))
  have bP2 := mul_Ioo bnH00 (lin_Ioo (-linH) (a := 6085 / 100) (by linarith only [blinH.2])
    (b := 6093 / 100) (by linarith only [blinH.1]))
  have bc1' := lin_Ioo c₁ (a := 1621) (by linarith only [hc1, bP1.1, bP2.1, bdet2.1]) (b := 1635)
    (by linarith only [hc1, bP1.2, bP2.2, bdet2.2])
  have bm := mul_Ioo bnH00 (lin_Ioo (-det2_r2) (a := 13790 / 100) (by linarith only [bdet2.2])
    (b := 13806 / 100) (by linarith only [bdet2.1]))
  have bc0' := lin_Ioo c₀ (a := 2166) (by linarith only [hc0, bm.1]) (b := 2171)
    (by linarith only [hc0, bm.2])
  refine ⟨?_, by linarith only [bc2'.1], by linarith only [bc1'.1], by linarith only [bc0'.1]⟩
  rw [cubicDiscr_monic_eq]; have h12 := mul_Ioo bc1' bc2'
  have h12sq : ((1621 : ℝ) * (8116 / 100)) ^ 2 < (c₁ * c₂) ^ 2 :=
    sq_lt_sq' (by linarith only [h12.1]) h12.1
  have hc12_sq : c₁ ^ 2 * c₂ ^ 2 = (c₁ * c₂) ^ 2 := by ring
  have hc0_sq : c₀ ^ 2 < (2171 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [bc0'.1]) bc0'.2
  have hc1_3 : c₁ ^ 3 < (1635 : ℝ) ^ 3 := pow_lt_pow_left₀ bc1'.2 (by linarith only [bc1'.1])
    (by norm_num : (3 : ℕ) ≠ 0)
  have hc2_3 : (8116 / 100 : ℝ) ^ 3 < c₂ ^ 3 ∧ c₂ ^ 3 < (8130 / 100 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ bc2'.1 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0),
     pow_lt_pow_left₀ bc2'.2 (by linarith only [bc2'.1]) (by norm_num : (3 : ℕ) ≠ 0)⟩
  have h012 := (mul_Ioo (mul_Ioo bc0' bc1') bc2').1; have h023 := (mul_Ioo bc0' hc2_3).2
  linarith only [hc0_sq, hc1_3, h012, h12sq, hc12_sq, h023]
/-- **Linearly Stable Equal-Mass Trapezoid RE Witness** (`ℓ₁ = 3/4, M₁ = 1/2, r = 1/50`). -/
theorem equalMass_trapezoid_linearly_stable_witness :
    let S := TwoDumbbells.equalMass (1 / 2) (3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let r : ℝ := 1 / 50; let L := Real.sqrt (S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2))
    let H := coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, Real.pi / 2, Real.pi / 2]
    let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H
    let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H; let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ r H
    0 < L ∧
      S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L
        ![r, Real.pi / 2, Real.pi / 2] (L / (r ^ 2 + S.moiSum)) ∧
      ¬ IsLocalMinOn (S.cyclicLagrangian2DB.amendedPotential L) S.collisionFreeSet2DB
        ![r, Real.pi / 2, Real.pi / 2] ∧
      0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ ∧
      (∀ z : ℂ, Polynomial.aeval z (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly = 0 →
        z.re = 0 ∧ z ≠ 0) ∧
      ∃ w₁ w₂ w₃ : ℝ, w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 0 ∧
        ∀ z : ℂ, Polynomial.aeval z (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly =
          (z ^ 2 - (w₁ : ℂ)) * (z ^ 2 - (w₂ : ℂ)) * (z ^ 2 - (w₃ : ℂ)) := by
  intro S r L H c₂ c₁ c₀
  have hS := TwoDumbbells.isPairwiseEqualMass_equalMass (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  have hr : 0 < r := by norm_num [r]
  have hB₁ : S.moi₁ = 9 / 32 := by rw [S.moi₁_def]; simp [S]; norm_num
  have hB₂ : S.moi₂ = 1 / 32 := by rw [S.moi₂_def]; simp [S]; norm_num
  have hBs : S.moiSum = 5 / 16 := by rw [S.moiSum_def, hB₁, hB₂]; norm_num
  have hℓ₁ : S.ℓ₁ = 3 / 4 := rfl; have hℓ₂ : S.ℓ₂ = 1 / 4 := by simp [S]; norm_num
  set ds := trapezoidDistSame S.ℓ₁ r; set d_opp := trapezoidDistOpp r; set invDs3 := 1 / ds ^ 3
  set invDo3 := 1 / d_opp ^ 3; set invDs5 := 1 / ds ^ 5; set invDo5 := 1 / d_opp ^ 5
  obtain ⟨i_ds3, i_ds5⟩ := inv35_sqrt (x := (1 / 50 : ℝ) ^ 2 + (2 * (3 / 4) - 1) ^ 2 / 4)
    (l := 25079 / 100000) (u := 627 / 2500) (a₃ := 6338 / 100) (b₃ := 6340 / 100)
    (a₅ := 10077 / 10) (b₅ := 1008)
  obtain ⟨i_do3, i_do5⟩ := inv35_sqrt (x := (1 / 50 : ℝ) ^ 2 + 1 / 4) (l := 50039 / 100000)
    (u := 1251 / 2500) (a₃ := 7980 / 1000) (b₃ := 7982 / 1000) (a₅ := 3187 / 100)
    (b₅ := 3188 / 100); have hg_eq := hS.angMomSq2DB_trapezoid_eq hr.ne'
  have hg_pos : 0 < S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2) := by
    rw [hg_eq, TwoDumbbells.trapezoidAngMomSq_def]; positivity [S.rotInertia_pos r,
      trapezoidDistSame_pos_of_pos (ℓ₁ := S.ℓ₁) hr, trapezoidDistOpp_pos r]
  have hL2 : L ^ 2 = S.angMomSq2DB r (Real.pi / 2) (Real.pi / 2) := Real.sq_sqrt hg_pos.le
  have hmem := hS.trapezoid_mem_collisionFreeSet2DB hr
  have hre : S.cyclicLagrangian2DB.IsRelativeEquilibrium S.collisionFreeSet2DB L
      ![r, Real.pi / 2, Real.pi / 2] (L / (r ^ 2 + S.moiSum)) :=
    (S.isRelativeEquilibrium_iff_angMomSq L hmem).mpr ⟨rfl, hL2,
      (hS.trapezoid_angular_eq_zero L r hmem.2).1,
      (hS.trapezoid_angular_eq_zero L r hmem.2).2⟩
  have hnot_min := (hS.trapezoid_energetic_instability L hr).2.2.2.1
  obtain ⟨hSymm, h01, h02, h10, h20, h11, h22, h12⟩ := hS.coordHessian_trapezoid_entries L hr
  have h21 : H 2 1 = H 1 2 := (hSymm.apply 2 1).symm
  have h11' : H 1 1 = (3 / 128 : ℝ) * (invDs3 - invDo3) -
      (27 / 320000 : ℝ) * (invDs5 + invDo5) := by
    dsimp only [invDs3, invDo3, invDs5, invDo5, ds, d_opp]; rw [show H 1 1 = _ from h11, hℓ₁, hℓ₂]
    norm_num [r]
  have h22' : H 2 2 = (3 / 128 : ℝ) * (invDs3 - invDo3) - (3 / 320000 : ℝ) * (invDs5 + invDo5) := by
    dsimp only [invDs3, invDo3, invDs5, invDo5, ds, d_opp]; rw [show H 2 2 = _ from h22, hℓ₁, hℓ₂]
    norm_num [r]
  have h12' : H 1 2 = -(3 / 128 : ℝ) * (invDs3 - invDo3) +
      (9 / 320000 : ℝ) * (invDs5 - invDo5) := by
    dsimp only [invDs3, invDo3, invDs5, invDo5, ds, d_opp]; rw [show H 1 2 = _ from h12, hℓ₁, hℓ₂]
    norm_num [r]
  have h00_eq : H 0 0 = -(3 / 5000 : ℝ) * (invDs5 + invDo5) +
      (8 / 3129 : ℝ) * (invDs3 + invDo3) := by
    have h00 := S.coordHessian_amendedPotential2DB_00_at_re L hr hmem.2 hL2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h00; dsimp only [invDs3, invDo3, invDs5, invDo5, ds, d_opp]
    rw [show H 0 0 = _ from h00, (hS.trapezoid_angMomSq_properties).1 r hr, hBs, hℓ₁]
    norm_num [r]; ring
  set linH := (32 / 9 : ℝ) * H 1 1 + 32 * H 2 2 - (3 / 8 : ℝ) * ((1 / 4 : ℝ) * invDs5 + invDo5)
  have hlin'' : (r ^ 2 + 9 / 32) / (9 / 32 * r ^ 2) * H 1 1 +
      (r ^ 2 + 1 / 32) / (1 / 32 * r ^ 2) * H 2 2 + 2 / r ^ 2 * H 1 2 = linH := by
    dsimp only [linH]; rw [h11', h22', h12']; norm_num [r]; ring
  set det2_r2 := -((9 / 1024 : ℝ) * ((invDs3 - invDo3) * ((1 / 4 : ℝ) * invDs5 + invDo5))) +
    (81 / 10240000 : ℝ) * (invDs5 * invDo5)
  have hdet2_mul : H 1 1 * H 2 2 - H 1 2 ^ 2 = det2_r2 * r ^ 2 := (div_eq_iff
    (pow_ne_zero 2 hr.ne')).mp (by dsimp only [det2_r2]; rw [h11', h22', h12']; norm_num [r]; ring)
  have hL2_val : L ^ 2 = ((1 / 50 : ℝ) ^ 2 + 5 / 16) ^ 2 / 2 * (invDs3 + invDo3) := by
    rw [hL2, hg_eq, TwoDumbbells.trapezoidAngMomSq_def, hBs]
  have hI_val : r ^ 2 + S.moi₁ + S.moi₂ = r ^ 2 + 5 / 16 := by linarith [hB₁, hB₂]
  have hc2_eq : c₂ = (6250 / 3129 : ℝ) * (invDs3 + invDo3) + linH + H 0 0 := by
    dsimp only [c₂]; rw [charPolyC2_2DB_def, hL2_val, hI_val, hB₁, hB₂]
    linear_combination hlin'' + (by norm_num [r]; ring :
      4 * (((1 / 50) ^ 2 + 5 / 16) ^ 2 / 2 * (invDs3 + invDo3)) * (9 / 32 + 1 / 32) /
        (r ^ 2 + 5 / 16) ^ 3 - (6250 / 3129 : ℝ) * (invDs3 + invDo3) = 0)
  have hc1_eq : c₁ = (20480000 / 28161 : ℝ) * ((invDs3 + invDo3) *
        ((81 / 1024 : ℝ) * H 2 2 + (1 / 1024 : ℝ) * H 1 1 - (9 / 512 : ℝ) * H 1 2)) +
      (66752 / 1875 : ℝ) * det2_r2 + H 0 0 * linH := by
    dsimp only [c₁]; rw [charPolyC1_2DB_def, show H 0 1 = 0 from h01, show H 0 2 = 0 from h02,
      hL2_val, hI_val, hdet2_mul, hB₁, hB₂]
    linear_combination H 0 0 * hlin'' + (by norm_num [r]; ring :
      4 * (((1 / 50) ^ 2 + 5 / 16) ^ 2 / 2 * (invDs3 + invDo3)) /
          (9 / 32 * (1 / 32) * (r ^ 2 + 5 / 16) ^ 3) *
          ((9 / 32) ^ 2 * H 2 2 + (1 / 32) ^ 2 * H 1 1 - 2 * (9 / 32) * (1 / 32) * H 1 2) +
        (r ^ 2 + 5 / 16) / (9 / 32 * (1 / 32) * r ^ 2) * (det2_r2 * r ^ 2) -
        ((20480000 / 28161 : ℝ) * ((invDs3 + invDo3) *
          ((81 / 1024 : ℝ) * H 2 2 + (1 / 1024 : ℝ) * H 1 1 - (9 / 512 : ℝ) * H 1 2)) +
          (66752 / 1875 : ℝ) * det2_r2) = 0)
  have hc0_eq : c₀ = (66752 / 1875 : ℝ) * (H 0 0 * det2_r2) := by
    have hHdet : H.det = H 0 0 * (H 1 1 * H 2 2 - (H 1 2) ^ 2) := by
      rw [Matrix.det_fin_three, show H 0 1 = 0 from h01, show H 0 2 = 0 from h02,
        show H 1 0 = 0 from h10, show H 2 0 = 0 from h20, h21]; ring
    dsimp only [c₀]; rw [charPolyC0_2DB_def, hHdet, hI_val, hB₁, hB₂, hdet2_mul]; norm_num [r]; ring
  obtain ⟨hdiscr, hc2_pos, hc1_pos, hc0_pos⟩ := witness_numeric_bounds i_ds3 i_do3 i_ds5 i_do5
    h00_eq h11' h22' h12' rfl rfl hc2_eq hc1_eq hc0_eq
  have hcp : (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly =
      X ^ 6 + C c₂ * X ^ 4 + C c₁ * X ^ 2 + C c₀ := linearizedMatrix2DB_charpoly (L := L) hSymm
    (by linarith [hB₁]) (by linarith [hB₂]) hr.ne' (by linarith [hB₁, hB₂, sq_nonneg r])
  obtain ⟨w₁, w₂, w₃, hw12, hw23, hw30, hfac⟩ :=
    (sextic_distinct_purelyImaginary_roots_iff c₂ c₁ c₀).mp ⟨hdiscr, hc2_pos, hc1_pos, hc0_pos⟩
  have hroots :=
    (sextic_purelyImaginary_roots_iff c₂ c₁ c₀).mpr ⟨hdiscr.le, hc2_pos, hc1_pos, hc0_pos⟩
  exact ⟨Real.sqrt_pos.mpr hg_pos, hre, hnot_min, hdiscr, hc2_pos, hc1_pos, hc0_pos,
    fun z hz ↦ hroots z (by
      rw [hcp] at hz; simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz),
    w₁, w₂, w₃, hw12, hw23, hw30, fun z ↦ by
      rw [hcp, ← hfac z]; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]⟩
end Papers.arxiv_2307_01935
