/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.EllipticIntegralReduction
public import Papers.arxiv_2305_18621.RicciFlatThroughR0
public import Papers.arxiv_2305_18621.RicciFlatTrajectories
public import Papers.arxiv_2305_18621.ScalarFlatWitnesses

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Non-Vacuity Geodesic Witnesses for Ricci-Flat Constant-`θ` Trajectories

This module constructs genuine, non-degenerate geodesic trajectories on `ricciFlatSpace 1`
(satisfying `TauCeti.Manifold.IsGeodesicCurveOn` over open intervals) inhabiting every hypothesis of
both Section 4 closed-form trajectory theorems of `arXiv:2305.18621v1`:

1. `exists_ricciFlat_geodesic_const_theta_witness`: a non-equatorial (`θ = π / 3`) geodesic on
   `ricciFlatSpace 1` with `r₁ = 1`, `φ₀ = 3`, `ε = 1`, and strict turning point
   `r̄₀ = ricciFlatTurningRadius 1 1 3 (π / 3) > 1`, exercising the nontrivial `legendrePi` branch
   of Theorem 4.1 (`ricciFlat_geodesic_const_theta`).
2. `exists_ricciFlat_geodesic_const_theta_through_r0_witness`: an equatorial geodesic on
   `ricciFlatSpace 1` with nonconstant `φ` (`φ₀ = 1`, `r₁ = 1`, `ε = 1`) passing through `1` at
   `t₁ = 0`, inhabiting Theorem 4.2 (`ricciFlat_geodesic_const_theta_through_r0`).

## Source correspondence

* Non-vacuity witnesses for Theorem 4.1 (`\ref{thm6}`) and Theorem 4.2 (`main.tex:725-752`) of
  `arXiv:2305.18621v1`.

## Formalization Notes

* Uses repaired reciprocal modulus `k² = sin (π / 3 - η / 3) / sin (η / 3 + π / 3) ∈ (0, 1)` in
  Theorem 4.1 and repaired bound `r₁ > B^(1/4) |φ₀| / 2` in Theorem 4.2.
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

private lemma ricciFlatRadius_one : ricciFlatRadius 1 = 1 := by
  rw [ricciFlatRadius_def, one_rpow]

private def rfWitnessEta : ℝ := ricciFlatEta 1 1 3 (π / 3)

private def rfWitnessRBar0 : ℝ := ricciFlatTurningRadius 1 1 3 (π / 3)

private def rfWitnessU2 : ℝ := ricciFlatRootU2 1 1 3 (π / 3)

private def rfWitnessU3 : ℝ := ricciFlatRootU3 1 1 3 (π / 3)

private def rfWitnessU4 : ℝ := ricciFlatRootU4 1 1 3 (π / 3)

private def rfWitnessK : ℝ :=
  √(sin (π / 3 - rfWitnessEta / 3) / sin (rfWitnessEta / 3 + π / 3))

private lemma rfWitness_hφ : 2 * |(1 : ℝ)| / ricciFlatRadius 1 ≤ |(3 : ℝ)| := by
  rw [ricciFlatRadius_one]
  norm_num

private lemma rfWitness_rbar_gt_one : ricciFlatRadius 1 < rfWitnessRBar0 := by
  have hge : ricciFlatRadius 1 ≤ rfWitnessRBar0 :=
    ricciFlatTurningRadius_ge zero_lt_one one_ne_zero rfWitness_hφ
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hθ : (π / 3 : ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hiff :=
    (ricciFlatTurningRadius_eq_iff zero_lt_one one_ne_zero hθ rfWitness_hφ).mp heq.symm
  rw [ricciFlatRadius_one] at hiff
  norm_num at hiff

private lemma rfWitnessRBar0_sq : rfWitnessRBar0 ^ 2 = rfWitnessU2 :=
  ricciFlatTurningRadius_sq zero_le_one one_ne_zero

private lemma rfWitness_roots_order :
    rfWitnessEta ∈ Ioo 0 π ∧ rfWitnessU4 < 0 ∧ 0 < rfWitnessU3 ∧ rfWitnessU3 < 1 ∧
      1 < rfWitnessU2 := by
  have hθ : (π / 3 : ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  rcases ricciFlat_roots_strictMono zero_lt_one zero_lt_one hθ rfWitness_hφ
      rfWitness_rbar_gt_one with
    ⟨hη, hu4, hu3, _, hu2⟩
  have hu3_lt : rfWitnessU3 < √1 :=
    ricciFlat_off_equatorial_rootU3_lt_sqrt zero_lt_one zero_lt_one hθ (by linarith [pi_pos])
      rfWitness_hφ rfWitness_rbar_gt_one
  rw [sqrt_one] at hu2 hu3_lt
  exact ⟨hη, hu4, hu3, hu3_lt, hu2⟩

private lemma rfWitnessRBar0_gt_one : 1 < rfWitnessRBar0 := by
  have h := rfWitness_rbar_gt_one
  rwa [ricciFlatRadius_one] at h

private lemma rfWitness_mod_sq :
    rfWitnessK ^ 2 = (rfWitnessU3 - rfWitnessU4) / (rfWitnessU2 - rfWitnessU4) := by
  have hη := rfWitness_roots_order.1
  have hk_pos : 0 < sin (π / 3 - rfWitnessEta / 3) / sin (rfWitnessEta / 3 + π / 3) :=
    sin_pi_div_three_sub_div_sin_add_pos hη.1 hη.2
  unfold rfWitnessK
  rw [sq_sqrt hk_pos.le]
  unfold rfWitnessU3 rfWitnessU4 rfWitnessU2 rfWitnessEta
  rw [ricciFlatRootU3_def, ricciFlatRootU4_def, ricciFlatRootU2_def]
  let η := ricciFlatEta 1 1 3 (π / 3)
  let S := √((1 : ℝ) ^ 2 * 3 ^ 4 + 48 * 1 * 1 ^ 4)
  have h1 : (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3)) -
      (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3)) =
      (S / 6) * (√3 * sin (π / 3 - η / 3)) := by
    have hid := cos_div_three_sub_cos_sub_two_pi_div_three η
    rw [← hid]
    ring
  have h2 : (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3)) -
      (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3)) =
      (S / 6) * (√3 * sin (η / 3 + π / 3)) := by
    have hid := cos_div_three_sub_cos_add_two_pi_div_three η
    rw [← hid]
    ring
  change _ = ((1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3 - 2 * π / 3)) -
      (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3))) /
      ((1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3 + 2 * π / 3)) -
      (1 / (12 * (1 : ℝ) ^ 2)) * ((1 : ℝ) * 3 ^ 2 - 2 * S * cos (η / 3)))
  rw [h1, h2]
  have hS_pos : 0 < S := by unfold S; positivity
  have hcoeff_ne : (S / 6) * √3 ≠ 0 := by positivity
  have heq1 : (S / 6) * (√3 * sin (π / 3 - η / 3)) = ((S / 6) * √3) * sin (π / 3 - η / 3) := by
    ring
  have heq2 : (S / 6) * (√3 * sin (η / 3 + π / 3)) = ((S / 6) * √3) * sin (η / 3 + π / 3) := by
    ring
  rw [heq1, heq2, mul_div_mul_left _ _ hcoeff_ne]

private lemma rfWitness_mod_lt_one : rfWitnessK ^ 2 < 1 := by
  rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
  rw [rfWitness_mod_sq, div_lt_one (sub_pos.mpr (hu4.trans (hu3.trans (hu3_lt.trans hu2))))]
  linarith

private def rfWitnessTime (r : ℝ) : ℝ :=
  (1 / 2) * ellipticCubicPrim2 rfWitnessU2 rfWitnessU3 rfWitnessU4 rfWitnessK (r ^ 2)

private def rfWitnessVel (r : ℝ) : ℝ :=
  √((r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4)) / r ^ 3

private lemma rfWitnessTime_rBar0 : rfWitnessTime rfWitnessRBar0 = 0 := by
  unfold rfWitnessTime
  rw [rfWitnessRBar0_sq, ellipticCubicPrim2_self, mul_zero]

private lemma continuousOn_rfWitnessTime : ContinuousOn rfWitnessTime (Ici rfWitnessRBar0) := by
  rcases rfWitness_roots_order with ⟨_, _, hu3, hu3_lt, hu2⟩
  unfold rfWitnessTime
  refine continuousOn_const.mul ?_
  refine (continuousOn_ellipticCubicPrim2 (hu3_lt.trans hu2) rfWitnessU4
    rfWitness_mod_lt_one).comp (continuous_id.pow 2).continuousOn fun r hr ↦ ?_
  rw [mem_Ici, ← rfWitnessRBar0_sq]
  exact pow_le_pow_left₀ (by linarith [rfWitnessRBar0_gt_one]) (mem_Ici.mp hr) 2

private lemma rfWitness_poly_eq (r : ℝ) :
    (r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4) =
      r ^ 6 - 9 / 4 * r ^ 4 - r ^ 2 + 27 / 16 := by
  have hP := ricciFlatCubic_eq_prod_roots zero_lt_one one_ne_zero rfWitness_hφ (r ^ 2)
    (θ := π / 3)
  change (r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4) = _ at hP
  rw [hP, sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]
  norm_num
  ring

private lemma rfWitnessVel_pos {r : ℝ} (hr : rfWitnessRBar0 < r) : 0 < rfWitnessVel r := by
  rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
  have hr1 : 1 < r := rfWitnessRBar0_gt_one.trans hr
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hu2_lt : rfWitnessU2 < r ^ 2 := by
    rw [← rfWitnessRBar0_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hr)
  have hprod : 0 < (r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4) :=
    mul_pos (mul_pos (sub_pos.mpr hu2_lt) (sub_pos.mpr ((hu3_lt.trans hu2).trans hu2_lt)))
      (sub_pos.mpr (hu4.trans (sq_pos_of_pos hr_pos)))
  unfold rfWitnessVel
  exact div_pos (sqrt_pos.mpr hprod) (pow_pos hr_pos 3)

private lemma rfWitnessVel_sq {r : ℝ} (hr : rfWitnessRBar0 < r) :
    rfWitnessVel r ^ 2 = 1 - 9 / (4 * r ^ 2) - 1 / r ^ 4 + 27 / (16 * r ^ 6) := by
  rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
  have hr1 : 1 < r := rfWitnessRBar0_gt_one.trans hr
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hu2_lt : rfWitnessU2 < r ^ 2 := by
    rw [← rfWitnessRBar0_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hr)
  have hprod : 0 ≤ (r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4) :=
    (mul_pos (mul_pos (sub_pos.mpr hu2_lt) (sub_pos.mpr ((hu3_lt.trans hu2).trans hu2_lt)))
      (sub_pos.mpr (hu4.trans (sq_pos_of_pos hr_pos)))).le
  unfold rfWitnessVel
  rw [div_pow, sq_sqrt hprod, rfWitness_poly_eq]
  field_simp [hr_pos.ne']

private lemma hasDerivAt_rfWitnessTime {r : ℝ} (hr : rfWitnessRBar0 < r) :
    HasDerivAt rfWitnessTime (1 / rfWitnessVel r) r := by
  rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
  have hr_pos : 0 < r := (zero_lt_one.trans rfWitnessRBar0_gt_one).trans hr
  have hu2_lt : rfWitnessU2 < r ^ 2 := by
    rw [← rfWitnessRBar0_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hr)
  have hr2_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
    (hasDerivAt_ellipticCubicPrim2 hu2_lt (hu3_lt.trans hu2) (hu4.trans hu3) rfWitness_mod_sq)
    hr2_deriv
  refine (hp.const_mul (1 / 2)).congr_deriv ?_
  have hv_pos := rfWitnessVel_pos hr
  have hsqrt_eq : √((r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4)) =
      r ^ 3 * rfWitnessVel r := by
    unfold rfWitnessVel
    field_simp [hr_pos.ne']
  rw [hsqrt_eq]
  field_simp [hr_pos.ne', hv_pos.ne']

private lemma strictMonoOn_rfWitnessTime : StrictMonoOn rfWitnessTime (Ici rfWitnessRBar0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici rfWitnessRBar0) continuousOn_rfWitnessTime
    fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_rfWitnessTime hr).deriv]
  exact one_div_pos.mpr (rfWitnessVel_pos hr)

private lemma contDiffOn_succ_of_hasDerivAt_Ioo''' {u u' : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hu' : ContDiffOn ℝ k u' (Ioo a b)) :
    ContDiffOn ℝ (k + 1 : ℕ) u (Ioo a b) := by
  intro t ht
  have hmem := isOpen_Ioo.mem_nhds ht
  have hAt : ContDiffAt ℝ (k + 1) u t := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u' τ),
      ⟨Ioo a b, hmem, fun τ hτ ↦ (hderiv τ hτ).hasFDerivAt⟩, ?_⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp t
      (hu'.contDiffAt hmem)
  exact hAt.contDiffWithinAt

private lemma contDiffOn_rfWitnessVel : ContDiffOn ℝ 1 rfWitnessVel (Ioi rfWitnessRBar0) := by
  rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
  unfold rfWitnessVel
  intro r hr
  have hr_gt := mem_Ioi.mp hr
  have hr_pos : 0 < r := (zero_lt_one.trans rfWitnessRBar0_gt_one).trans hr_gt
  have hu2_lt : rfWitnessU2 < r ^ 2 := by
    rw [← rfWitnessRBar0_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hr_gt)
  have hpoly_pos :
      0 < (r ^ 2 - rfWitnessU2) * (r ^ 2 - rfWitnessU3) * (r ^ 2 - rfWitnessU4) :=
    mul_pos (mul_pos (sub_pos.mpr hu2_lt) (sub_pos.mpr ((hu3_lt.trans hu2).trans hu2_lt)))
      (sub_pos.mpr (hu4.trans (sq_pos_of_pos hr_pos)))
  have hpoly_at : ContDiffAt ℝ 1
      (fun x : ℝ ↦ (x ^ 2 - rfWitnessU2) * (x ^ 2 - rfWitnessU3) * (x ^ 2 - rfWitnessU4)) r :=
    (((contDiffAt_id.pow 2).sub contDiffAt_const).mul
      ((contDiffAt_id.pow 2).sub contDiffAt_const)).mul
        ((contDiffAt_id.pow 2).sub contDiffAt_const)
  have hnum_at : ContDiffAt ℝ 1
      (fun x : ℝ ↦ √((x ^ 2 - rfWitnessU2) * (x ^ 2 - rfWitnessU3) * (x ^ 2 - rfWitnessU4))) r :=
    (@contDiffAt_sqrt _ 1 hpoly_pos.ne').comp r hpoly_at
  exact (hnum_at.div (contDiffAt_id.pow 3) (pow_ne_zero 3 hr_pos.ne')).contDiffWithinAt

private lemma rfWitness_eq_r {b : ℝ} {R Φ Ψ : ℝ → ℝ}
    (hR_gt : ∀ t ∈ Ioo 0 b, rfWitnessRBar0 < R t)
    (hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (rfWitnessVel (R t)) t)
    (hΦ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Φ (3 / R t ^ 2) t)
    (hΨ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Ψ (3 * cos (π / 3) / (R t ^ 2 * (R t ^ 4 - 1))) t) :
    ∀ t ∈ Ioo 0 b,
      let fr := ricciFlatPotential 1 (R t)
      let fpr := deriv (ricciFlatPotential 1) (R t)
      let r2fp := 2 * R t * fr + R t ^ 2 * fpr
      deriv (deriv R) t - (fpr / (2 * fr)) * deriv R t ^ 2 -
        (R t * fr / 4) * deriv (fun _ : ℝ ↦ π / 3) t ^ 2 -
        (fr / 4) * (R t * sin (π / 3) ^ 2 + (r2fp / 2) * cos (π / 3) ^ 2) * deriv Φ t ^ 2 -
        (fr * r2fp / 4) * cos (π / 3) * deriv Φ t * deriv Ψ t -
        (fr * r2fp / 8) * deriv Ψ t ^ 2 = 0 := by
  intro t ht
  dsimp only
  have hrp := hR_gt t ht
  have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans hrp
  have hr_pos : 0 < R t := zero_lt_one.trans hr1
  have hr4_pos : 0 < R t ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
  have hf_eq : ricciFlatPotential 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
    rw [ricciFlatPotential_def]
    field_simp [hr_pos.ne']
  have hf_pos : 0 < ricciFlatPotential 1 (R t) := by
    rw [hf_eq]
    exact div_pos hr4_pos (pow_pos hr_pos 4)
  have hdf_eq : deriv (ricciFlatPotential 1) (R t) = 4 / R t ^ 5 := by
    rw [deriv_ricciFlatPotential 1 hr_pos.ne', mul_one]
  have hv_pos := rfWitnessVel_pos hrp
  have hdr_eq : ∀ τ ∈ Ioo 0 b, deriv R τ = rfWitnessVel (R τ) :=
    fun τ hτ ↦ (hR_deriv τ hτ).deriv
  have hdr_ev : EqOn (deriv R) (fun τ ↦ rfWitnessVel (R τ)) (Ioo 0 b) :=
    fun τ hτ ↦ hdr_eq τ hτ
  have hddr_eq : deriv (deriv R) t = deriv (fun τ ↦ rfWitnessVel (R τ)) t :=
    (hdr_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
  have hv_diff : DifferentiableAt ℝ (fun τ ↦ rfWitnessVel (R τ)) t :=
    ((contDiffOn_rfWitnessVel.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hrp)).comp t (hR_deriv t ht).differentiableAt
  have hv_sq_der1 : HasDerivAt (fun τ ↦ rfWitnessVel (R τ) ^ 2)
      (2 * rfWitnessVel (R t) * deriv (fun τ ↦ rfWitnessVel (R τ)) t) t :=
    (hv_diff.hasDerivAt.fun_pow 2).congr_deriv (by ring)
  have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * rfWitnessVel (R t)) t :=
    ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
  have hR4 : HasDerivAt (fun τ ↦ R τ ^ 4) (4 * R t ^ 3 * rfWitnessVel (R t)) t :=
    ((hR_deriv t ht).fun_pow 4).congr_deriv (by ring)
  have hR6 : HasDerivAt (fun τ ↦ R τ ^ 6) (6 * R t ^ 5 * rfWitnessVel (R t)) t :=
    ((hR_deriv t ht).fun_pow 6).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ ↦ 9 / (4 * R τ ^ 2))
      (-(9 * rfWitnessVel (R t)) / (2 * R t ^ 3)) t := by
    refine ((hasDerivAt_const t (9 : ℝ)).div (hR2.const_mul 4) (by positivity)).congr_deriv ?_
    field_simp [hr_pos.ne']
    ring
  have hd4 : HasDerivAt (fun τ ↦ 1 / R τ ^ 4)
      (-(4 * rfWitnessVel (R t)) / R t ^ 5) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).div hR4 (pow_ne_zero 4 hr_pos.ne')).congr_deriv ?_
    field_simp [hr_pos.ne']
    ring
  have hd6 : HasDerivAt (fun τ ↦ 27 / (16 * R τ ^ 6))
      (-(81 * rfWitnessVel (R t)) / (8 * R t ^ 7)) t := by
    refine ((hasDerivAt_const t (27 : ℝ)).div (hR6.const_mul 16) (by positivity)).congr_deriv ?_
    field_simp [hr_pos.ne']
    ring
  have hv_sq_der2 : HasDerivAt (fun τ ↦ rfWitnessVel (R τ) ^ 2)
      ((0 - -(9 * rfWitnessVel (R t)) / (2 * R t ^ 3) - -(4 * rfWitnessVel (R t)) / R t ^ 5) +
        -(81 * rfWitnessVel (R t)) / (8 * R t ^ 7)) t := by
    refine ((((hasDerivAt_const t (1 : ℝ)).sub hd2).sub hd4).add hd6).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact rfWitnessVel_sq (hR_gt τ hτ)
  have hv_eq := hv_sq_der1.unique hv_sq_der2
  have hv_deriv_eq : deriv (fun τ ↦ rfWitnessVel (R τ)) t =
      9 / (4 * R t ^ 3) + 2 / R t ^ 5 - 81 / (16 * R t ^ 7) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hv_pos.ne')
    linear_combination hv_eq
  have hcos : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have hsin2 : sin (π / 3) ^ 2 = 3 / 4 := by
    rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [hddr_eq, hv_deriv_eq, hdr_eq t ht, rfWitnessVel_sq hrp, (hΦ_deriv t ht).deriv,
    (hΨ_deriv t ht).deriv, deriv_const, hf_eq, hdf_eq, hsin2, hcos]
  field_simp [hr_pos.ne', hr4_pos.ne', hf_pos.ne']
  ring

private lemma rfWitness_isGeodesic {b : ℝ} {R Φ Ψ : ℝ → ℝ}
    (hR_gt : ∀ t ∈ Ioo 0 b, rfWitnessRBar0 < R t)
    (hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b))
    (hΦ_c2 : ContDiffOn ℝ 2 Φ (Ioo 0 b))
    (hΨ_c2 : ContDiffOn ℝ 2 Ψ (Ioo 0 b))
    (hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (rfWitnessVel (R t)) t)
    (hΦ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Φ (3 / R t ^ 2) t)
    (hΨ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Ψ (3 * cos (π / 3) / (R t ^ 2 * (R t ^ 4 - 1))) t)
    (p₀ : ricciFlatSpace 1)
    (hdom : ∀ t ∈ Ioo 0 b,
      mkCoord (R t) (π / 3) (Φ t) (Ψ t) ∈
        EguchiHansonDomain (ricciFlatPotential 1)
          (contDiffOn_ricciFlatPotential 1).continuousOn) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel
      (mkEguchiHansonCurve (contDiffOn_ricciFlatPotential 1) p₀ R (fun _ ↦ π / 3) Φ Ψ)
      (Ioo 0 b) := by
  rw [mkEguchiHansonCurve_isGeodesicCurveOn_iff (contDiffOn_ricciFlatPotential 1) p₀
    isOpen_Ioo hdom]
  refine ⟨hR_c2, contDiffOn_const, hΦ_c2, hΨ_c2,
    ⟨rfWitness_eq_r hR_gt hR_deriv hΦ_deriv hΨ_deriv, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩⟩
  · have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans (hR_gt t ht)
    have hr_pos : 0 < R t := zero_lt_one.trans hr1
    have hr4_pos : 0 < R t ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
    have hf_eq : ricciFlatPotential 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
      rw [ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    rw [(hΦ_deriv t ht).deriv, (hΨ_deriv t ht).deriv, deriv_const', deriv_const, hf_eq]
    field_simp [hr_pos.ne', hr4_pos.ne']
    ring
  · have hr_pos : 0 < R t := (zero_lt_one.trans rfWitnessRBar0_gt_one).trans (hR_gt t ht)
    have hdφ_ev : EqOn (deriv Φ) (fun τ ↦ 3 / R τ ^ 2) (Ioo 0 b) :=
      fun τ hτ ↦ (hΦ_deriv τ hτ).deriv
    have hddφ_eq : deriv (deriv Φ) t = deriv (fun τ ↦ 3 / R τ ^ 2) t :=
      (hdφ_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
    have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * rfWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hd_inv : HasDerivAt (fun τ ↦ 3 / R τ ^ 2)
        (-(6 * rfWitnessVel (R t)) / R t ^ 3) t := by
      refine ((hasDerivAt_const t (3 : ℝ)).div hR2 (pow_ne_zero 2 hr_pos.ne')).congr_deriv ?_
      field_simp [hr_pos.ne']
      ring
    rw [hddφ_eq, hd_inv.deriv, (hR_deriv t ht).deriv, (hΦ_deriv t ht).deriv, deriv_const]
    field_simp [hr_pos.ne']
    ring
  · dsimp only
    have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans (hR_gt t ht)
    have hr_pos : 0 < R t := zero_lt_one.trans hr1
    have hr4_pos : 0 < R t ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
    have hf_eq : ricciFlatPotential 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
      rw [ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    have hf_pos : 0 < ricciFlatPotential 1 (R t) := by
      rw [hf_eq]
      exact div_pos hr4_pos (pow_pos hr_pos 4)
    have hdf_eq : deriv (ricciFlatPotential 1) (R t) = 4 / R t ^ 5 := by
      rw [deriv_ricciFlatPotential 1 hr_pos.ne', mul_one]
    have hdψ_ev : EqOn (deriv Ψ)
        (fun τ ↦ 3 * cos (π / 3) / (R τ ^ 2 * (R τ ^ 4 - 1))) (Ioo 0 b) :=
      fun τ hτ ↦ (hΨ_deriv τ hτ).deriv
    have hddψ_eq : deriv (deriv Ψ) t =
        deriv (fun τ ↦ 3 * cos (π / 3) / (R τ ^ 2 * (R τ ^ 4 - 1))) t :=
      (hdψ_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
    have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * rfWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hR4 : HasDerivAt (fun τ ↦ R τ ^ 4 - 1) (4 * R t ^ 3 * rfWitnessVel (R t)) t :=
      (((hR_deriv t ht).fun_pow 4).sub_const 1).congr_deriv (by ring)
    have hden_der : HasDerivAt (fun τ ↦ R τ ^ 2 * (R τ ^ 4 - 1))
        ((6 * R t ^ 5 - 2 * R t) * rfWitnessVel (R t)) t := by
      refine (hR2.mul hR4).congr_deriv ?_
      ring
    have hd_inv : HasDerivAt (fun τ ↦ 3 * cos (π / 3) / (R τ ^ 2 * (R τ ^ 4 - 1)))
        (-(3 * cos (π / 3) * (6 * R t ^ 5 - 2 * R t) * rfWitnessVel (R t)) /
          (R t ^ 2 * (R t ^ 4 - 1)) ^ 2) t := by
      refine ((hasDerivAt_const t (3 * cos (π / 3))).div hden_der
        (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hr4_pos.ne')).congr_deriv ?_
      ring
    rw [hddψ_eq, hd_inv.deriv, (hR_deriv t ht).deriv, (hΦ_deriv t ht).deriv,
      (hΨ_deriv t ht).deriv, deriv_const, hf_eq, hdf_eq]
    field_simp [hr_pos.ne', hr4_pos.ne', hf_pos.ne']
    ring

/-- Non-vacuity witness for `ricciFlat_geodesic_const_theta`: there exist `b > 0` and a genuine
non-equatorial geodesic `γ : ℝ → ricciFlatSpace 1` on `(0, b)` with constant `θ = π / 3`,
`r₁ = 1`, `φ₀ = 3`, `ε = 1`, `t₁ = 0`, `φ₁ = 0`, `ψ₁ = 0`, and strict turning point
`r̄₀ = ricciFlatTurningRadius 1 1 3 (π / 3) > ricciFlatRadius 1` satisfying every hypothesis of
`ricciFlat_geodesic_const_theta`. -/
theorem exists_ricciFlat_geodesic_const_theta_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → ricciFlatSpace 1,
      2 * |(1 : ℝ)| / ricciFlatRadius 1 ≤ |(3 : ℝ)| ∧
      ricciFlatRadius 1 < ricciFlatTurningRadius 1 1 3 (π / 3) ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 3) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
        (𝓝 (ricciFlatTurningRadius 1 1 3 (π / 3))) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * deriv (fun s ↦ coordCurveOf γ s 2) τ)
        (𝓝[Ioo 0 b] 0) (𝓝 (√1 * 3)) ∧
      Tendsto
        (fun τ ↦
          deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 /
              ricciFlatPotential 1 (coordCurveOf γ τ 0) +
            1 * 3 ^ 2 * cos (π / 3) ^ 2 /
              (4 * coordCurveOf γ τ 0 ^ 2 * ricciFlatPotential 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0)
        (𝓝 (1 ^ 2 - 1 * 3 ^ 2 * sin (π / 3) ^ 2 /
          (4 * ricciFlatTurningRadius 1 1 3 (π / 3) ^ 2))) := by
  let rMax : ℝ := rfWitnessRBar0 + 1
  have hr_lt_max : rfWitnessRBar0 < rMax := by dsimp only [rMax]; linarith
  have hb_pos : 0 < rfWitnessTime rMax := by
    rw [← rfWitnessTime_rBar0]
    exact strictMonoOn_rfWitnessTime Set.self_mem_Ici (mem_Ici.mpr hr_lt_max.le) hr_lt_max
  let b : ℝ := rfWitnessTime rMax
  have hT_cont_Icc : ContinuousOn rfWitnessTime (Icc rfWitnessRBar0 rMax) :=
    continuousOn_rfWitnessTime.mono Icc_subset_Ici_self
  have hT_strict_Icc : StrictMonoOn rfWitnessTime (Icc rfWitnessRBar0 rMax) :=
    strictMonoOn_rfWitnessTime.mono Icc_subset_Ici_self
  have himg : rfWitnessTime '' Icc rfWitnessRBar0 rMax = Icc 0 b := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨rfWitnessTime_rBar0 ▸ hT_strict_Icc.monotoneOn ⟨le_rfl, hr_lt_max.le⟩ hr hr.1,
        hT_strict_Icc.monotoneOn hr ⟨hr_lt_max.le, le_rfl⟩ hr.2⟩
    · simpa [rfWitnessTime_rBar0] using intermediate_value_Icc hr_lt_max.le hT_cont_Icc
  let R : ℝ → ℝ := invFunOn rfWitnessTime (Icc rfWitnessRBar0 rMax)
  have hR_cont : ContinuousOn R (Icc 0 b) := by
    rw [← himg]
    exact hT_cont_Icc.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hT_strict_Icc.injOn (by simp)
  have hR_mem : ∀ t ∈ Icc 0 b, R t ∈ Icc rfWitnessRBar0 rMax ∧ rfWitnessTime (R t) = t := by
    intro t ht
    have hy : t ∈ rfWitnessTime '' Icc rfWitnessRBar0 rMax := himg.symm ▸ ht
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR_zero : R 0 = rfWitnessRBar0 := by
    have h := hT_strict_Icc.injOn.leftInvOn_invFunOn
      (⟨le_rfl, hr_lt_max.le⟩ : rfWitnessRBar0 ∈ Icc rfWitnessRBar0 rMax)
    rwa [rfWitnessTime_rBar0] at h
  have hR_gt : ∀ t ∈ Ioo 0 b, rfWitnessRBar0 < R t := by
    intro t ht
    rcases hR_mem t ⟨ht.1.le, ht.2.le⟩ with ⟨⟨h1, _⟩, hTR⟩
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    rw [← heq, rfWitnessTime_rBar0] at hTR
    exact ht.1.ne hTR
  have hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (rfWitnessVel (R t)) t := by
    intro t ht
    have hrp := hR_gt t ht
    have hcont_at : ContinuousAt R t :=
      hR_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hT_der := hasDerivAt_rfWitnessTime hrp
    have hv_pos := rfWitnessVel_pos hrp
    have hloc : ∀ᶠ τ in 𝓝 t, rfWitnessTime (R τ) = τ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
        (hR_mem τ ⟨hτ.1.le, hτ.2.le⟩).2
    simpa [one_div, inv_inv] using
      HasDerivAt.of_local_left_inverse hcont_at hT_der (one_div_ne_zero hv_pos.ne') hloc
  let Φ : ℝ → ℝ := fun t ↦
    (3 / 2) * ellipticCubicPrim1 rfWitnessU2 rfWitnessU3 rfWitnessU4 rfWitnessK (R t ^ 2)
  let Ψ : ℝ → ℝ := fun t ↦
    (3 * cos (π / 3) / 2) *
      ellipticCubicPrimQuad rfWitnessU2 rfWitnessU3 rfWitnessU4 1 rfWitnessK (R t ^ 2)
  have hΦ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Φ (3 / R t ^ 2) t := by
    intro t ht
    rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
    have hrp := hR_gt t ht
    have hr_pos : 0 < R t := (zero_lt_one.trans rfWitnessRBar0_gt_one).trans hrp
    have hu_gt : rfWitnessU2 < R t ^ 2 := by
      rw [← rfWitnessRBar0_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hrp)
    have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * rfWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt (hu3_lt.trans hu2) (hu4.trans hu3)
      rfWitness_mod_sq).comp t hR2
    refine (hp1.const_mul (3 / 2)).congr_deriv ?_
    have hv_pos := rfWitnessVel_pos hrp
    have hsqrt_eq : √((R t ^ 2 - rfWitnessU2) * (R t ^ 2 - rfWitnessU3) *
        (R t ^ 2 - rfWitnessU4)) = R t ^ 3 * rfWitnessVel (R t) := by
      unfold rfWitnessVel
      field_simp [hr_pos.ne']
    rw [hsqrt_eq]
    field_simp [hr_pos.ne', hv_pos.ne']
  have hΨ_deriv : ∀ t ∈ Ioo 0 b,
      HasDerivAt Ψ (3 * cos (π / 3) / (R t ^ 2 * (R t ^ 4 - 1))) t := by
    intro t ht
    rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
    have hrp := hR_gt t ht
    have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans hrp
    have hr_pos : 0 < R t := zero_lt_one.trans hr1
    have hu_gt : rfWitnessU2 < R t ^ 2 := by
      rw [← rfWitnessRBar0_sq]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (zero_lt_one.trans rfWitnessRBar0_gt_one), abs_of_pos hr_pos]; exact hrp)
    have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * rfWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hpq := (hasDerivAt_ellipticCubicPrimQuad hu_gt (hu3_lt.trans hu2) (hu4.trans hu3)
      one_ne_zero (by linarith) hu2 hu3_lt.ne' (by linarith) rfWitness_mod_sq).comp t hR2
    refine (hpq.const_mul (3 * cos (π / 3) / 2)).congr_deriv ?_
    have hv_pos := rfWitnessVel_pos hrp
    have hr4_pos : 0 < R t ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
    have hsqrt_eq : √((R t ^ 2 - rfWitnessU2) * (R t ^ 2 - rfWitnessU3) *
        (R t ^ 2 - rfWitnessU4)) = R t ^ 3 * rfWitnessVel (R t) := by
      unfold rfWitnessVel
      field_simp [hr_pos.ne']
    have hsq_sub : (R t ^ 2) ^ 2 - (1 : ℝ) ^ 2 = R t ^ 4 - 1 := by ring
    rw [hsqrt_eq, hsq_sub]
    field_simp [hr_pos.ne', hv_pos.ne', hr4_pos.ne']
  have hR_maps : MapsTo R (Ioo 0 b) (Ioi rfWitnessRBar0) := fun t ht ↦ hR_gt t ht
  have hR_c1 : ContDiffOn ℝ 1 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo''' (k := 0) hR_deriv
      (contDiffOn_zero.mpr (contDiffOn_rfWitnessVel.continuousOn.comp
        (hR_cont.mono Ioo_subset_Icc_self) hR_maps))
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo''' (k := 1) hR_deriv
      (contDiffOn_rfWitnessVel.comp hR_c1 hR_maps)
  have hΦ_c2 : ContDiffOn ℝ 2 Φ (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo''' (k := 1) hΦ_deriv
      (contDiffOn_const.div (hR_c1.pow 2) fun t ht ↦
        pow_ne_zero 2 ((zero_lt_one.trans rfWitnessRBar0_gt_one).trans (hR_gt t ht)).ne')
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ (Ioo 0 b) := by
    refine contDiffOn_succ_of_hasDerivAt_Ioo''' (k := 1) hΨ_deriv ?_
    refine contDiffOn_const.div ((hR_c1.pow 2).mul ((hR_c1.pow 4).sub contDiffOn_const))
      fun t ht ↦ ?_
    have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans (hR_gt t ht)
    have hr4 : 0 < R t ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
    exact mul_ne_zero (pow_ne_zero 2 (zero_lt_one.trans hr1).ne') hr4.ne'
  have hp₀_dom : mkCoord 2 (π / 3) 0 0 ∈
      EguchiHansonDomain (ricciFlatPotential 1)
        (contDiffOn_ricciFlatPotential 1).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by norm_num, by positivity, by linarith [pi_pos],
      ricciFlatPotential_pos zero_lt_one (by rw [ricciFlatRadius_one]; norm_num)⟩
  let p₀ : ricciFlatSpace 1 :=
    mkEguchiHansonPoint (contDiffOn_ricciFlatPotential 1) (mkCoord 2 (π / 3) 0 0) hp₀_dom
  let γ : ℝ → ricciFlatSpace 1 :=
    mkEguchiHansonCurve (contDiffOn_ricciFlatPotential 1) p₀ R (fun _ ↦ π / 3) Φ Ψ
  have hdom : ∀ t ∈ Ioo 0 b, mkCoord (R t) (π / 3) (Φ t) (Ψ t) ∈
      EguchiHansonDomain (ricciFlatPotential 1)
        (contDiffOn_ricciFlatPotential 1).continuousOn := by
    intro t ht
    have hr1 : 1 < R t := rfWitnessRBar0_gt_one.trans (hR_gt t ht)
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨zero_lt_one.trans hr1, by positivity, by linarith [pi_pos],
      ricciFlatPotential_pos zero_lt_one (by rw [ricciFlatRadius_one]; exact hr1)⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = mkCoord (R t) (π / 3) (Φ t) (Ψ t) :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom t ht)
  have hr_eq_R : EqOn (fun τ ↦ coordCurveOf γ τ 0) R (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_zero]
  have hφ_eq_Φ : EqOn (fun τ ↦ coordCurveOf γ τ 2) Φ (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_two]
  have hψ_eq_Ψ : EqOn (fun τ ↦ coordCurveOf γ τ 3) Ψ (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_three]
  have hdr_eq : ∀ t ∈ Ioo 0 b, deriv (fun τ ↦ coordCurveOf γ τ 0) t = rfWitnessVel (R t) := by
    intro t ht
    rw [(hr_eq_R.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hR_deriv t ht).deriv
  have hdφ_eq : ∀ t ∈ Ioo 0 b, deriv (fun τ ↦ coordCurveOf γ τ 2) t = 3 / R t ^ 2 := by
    intro t ht
    rw [(hφ_eq_Φ.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hΦ_deriv t ht).deriv
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) :=
    rfWitness_isGeodesic hR_gt hR_c2 hΦ_c2 hΨ_c2 hR_deriv hΦ_deriv hΨ_deriv p₀ hdom
  have hR_lim : Tendsto R (𝓝[Ioo 0 b] 0) (𝓝 rfWitnessRBar0) := by
    have h0 := hR_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto R (𝓝[Icc 0 b] 0) (𝓝 rfWitnessRBar0) := by simpa [hR_zero] using h0.tendsto
    exact ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 rfWitnessRBar0) :=
    hR_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hr_eq_R hτ).symm))
  have hu_tendsto :
      Tendsto (fun τ ↦ R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝[Ici rfWitnessU2] rfWitnessU2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [rfWitnessRBar0_sq] using hR_lim.pow 2) ?_
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [mem_Ici, ← rfWitnessRBar0_sq]
    exact pow_le_pow_left₀ (zero_lt_one.trans rfWitnessRBar0_gt_one).le (hR_gt τ hτ).le 2
  have hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) := by
    rcases rfWitness_roots_order with ⟨_, _, _, hu3_lt, hu2⟩
    have hp1 := (continuousOn_ellipticCubicPrim1 (hu3_lt.trans hu2) rfWitnessU4
      rfWitness_mod_lt_one).continuousWithinAt Set.self_mem_Ici
    have hp1_tend : Tendsto (ellipticCubicPrim1 rfWitnessU2 rfWitnessU3 rfWitnessU4 rfWitnessK)
        (𝓝[Ici rfWitnessU2] rfWitnessU2) (𝓝 0) := by
      simpa [ellipticCubicPrim1_self] using hp1.tendsto
    have hΦ_lim : Tendsto Φ (𝓝[Ioo 0 b] 0) (𝓝 0) := by
      simpa only [Φ, Function.comp_def, mul_zero] using (hp1_tend.comp hu_tendsto).const_mul (3 / 2)
    exact hΦ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hφ_eq_Φ hτ).symm))
  have hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) := by
    rcases rfWitness_roots_order with ⟨_, hu4, hu3, hu3_lt, hu2⟩
    have hpq := (continuousOn_ellipticCubicPrimQuad (hu3_lt.trans hu2)
      (hu4.trans (hu3.trans (hu3_lt.trans hu2))) one_ne_zero (by linarith) hu2 hu3_lt.ne'
      (by linarith) rfWitness_mod_lt_one).continuousWithinAt Set.self_mem_Ici
    have hpq_tend : Tendsto
        (ellipticCubicPrimQuad rfWitnessU2 rfWitnessU3 rfWitnessU4 1 rfWitnessK)
        (𝓝[Ici rfWitnessU2] rfWitnessU2) (𝓝 0) := by
      simpa [ellipticCubicPrimQuad_self] using hpq.tendsto
    have hΨ_lim : Tendsto Ψ (𝓝[Ioo 0 b] 0) (𝓝 0) := by
      simpa only [Ψ, Function.comp_def, mul_zero] using
        (hpq_tend.comp hu_tendsto).const_mul (3 * cos (π / 3) / 2)
    exact hΨ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hψ_eq_Ψ hτ).symm))
  have hdφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * deriv (fun s ↦ coordCurveOf γ s 2) τ)
      (𝓝[Ioo 0 b] 0) (𝓝 (√1 * 3)) := by
    rw [sqrt_one, one_mul]
    refine tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hr_pos : 0 < R τ := (zero_lt_one.trans rfWitnessRBar0_gt_one).trans (hR_gt τ hτ)
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hrt_eq, hdφ_eq τ hτ]
    field_simp [hr_pos.ne']
  have hdr_lim : Tendsto
      (fun τ ↦
        deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 / ricciFlatPotential 1 (coordCurveOf γ τ 0) +
          1 * 3 ^ 2 * cos (π / 3) ^ 2 /
            (4 * coordCurveOf γ τ 0 ^ 2 * ricciFlatPotential 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0)
      (𝓝 (1 ^ 2 - 1 * 3 ^ 2 * sin (π / 3) ^ 2 / (4 * rfWitnessRBar0 ^ 2))) := by
    have h1 : Tendsto (fun τ ↦ (1 : ℝ) ^ 2 - 1 * 3 ^ 2 * sin (π / 3) ^ 2 / (4 * R τ ^ 2))
        (𝓝[Ioo 0 b] 0)
        (𝓝 (1 ^ 2 - 1 * 3 ^ 2 * sin (π / 3) ^ 2 / (4 * rfWitnessRBar0 ^ 2))) := by
      refine tendsto_const_nhds.sub ?_
      refine (tendsto_const_nhds (x := 1 * 3 ^ 2 * sin (π / 3) ^ 2)).div
        ((hR_lim.pow 2).const_mul 4) ?_
      have : 0 < rfWitnessRBar0 := zero_lt_one.trans rfWitnessRBar0_gt_one
      positivity
    refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hrp := hR_gt τ hτ
    have hr1 : 1 < R τ := rfWitnessRBar0_gt_one.trans hrp
    have hr_pos : 0 < R τ := zero_lt_one.trans hr1
    have hr4_pos : 0 < R τ ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by decide))
    have hf_eq : ricciFlatPotential 1 (R τ) = (R τ ^ 4 - 1) / R τ ^ 4 := by
      rw [ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    have hf_pos : 0 < ricciFlatPotential 1 (R τ) := by
      rw [hf_eq]
      exact div_pos hr4_pos (pow_pos hr_pos 4)
    have hcos : cos (π / 3) ^ 2 = 1 / 4 := by rw [cos_pi_div_three]; norm_num
    have hsin2 : sin (π / 3) ^ 2 = 3 / 4 := by
      rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]; norm_num
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hdr_eq τ hτ, hrt_eq, rfWitnessVel_sq hrp, hf_eq, hcos, hsin2]
    field_simp [hr_pos.ne', hr4_pos.ne', hf_pos.ne']
    ring
  exact ⟨b, hb_pos, γ, rfWitness_hφ, rfWitness_rbar_gt_one, Or.inl rfl, ⟨le_rfl, hb_pos.le⟩,
    hγ_geod, fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one],
    fun t ht ↦ by rw [one_mul, hdr_eq t ht]; exact rfWitnessVel_pos (hR_gt t ht),
    hr_lim, hφ_lim, hψ_lim, hdφ_lim, hdr_lim⟩

/-- Non-vacuity witness for `ricciFlat_geodesic_const_theta_through_r0`: there exist `b > 0` and
a genuine geodesic `γ : ℝ → ricciFlatSpace 1` on `(0, b)` with constant `θ = π / 2`, nonconstant
`φ` (`φ₀ = 1`), `r₁ = 1`, `ε = 1`, and boundary time `t₁ = 0` passing through
`ricciFlatRadius 1 = 1` satisfying every hypothesis of
`ricciFlat_geodesic_const_theta_through_r0`. -/
theorem exists_ricciFlat_geodesic_const_theta_through_r0_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → ricciFlatSpace 1,
      ricciFlatRadius 1 * |(1 : ℝ)| / 2 < 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 2) ∧
      (∃ t ∈ Ioo 0 b, ∃ t' ∈ Ioo 0 b, coordCurveOf γ t 2 ≠ coordCurveOf γ t' 2) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (ricciFlatRadius 1)) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) ∧
      Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(ricciFlatPotential 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0)
        (𝓝 √(1 ^ 2 - √1 * 1 ^ 2 / 4)) := by
  obtain ⟨b, hb_pos, γ₂, hr₁, _, hε, ht₁, hγ₂, hθ₂, hψ₂, hε_dr₂, hr_lim₂, hφ_lim₂, hdφ_lim₂,
    hdr_lim₂⟩ := exists_scalarFlat_geodesic_const_theta_psi_witness
  have hp₀_dom : coordCurveOf γ₂ (b / 2) ∈
      EguchiHansonDomain (ricciFlatPotential 1)
        (contDiffOn_ricciFlatPotential 1).continuousOn := by
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential 2 1).continuousOn).mp
      (γ₂ (b / 2)).ofWithMetric.2 with ⟨h0, h1, h2, h3⟩
    rw [mem_eguchiHansonDomain_iff, coordCurveOf_apply, ← ricciFlatPotential_eq_scalarFlatPotential]
    exact ⟨h0, h1, h2, h3⟩
  let p₀ : ricciFlatSpace 1 :=
    mkEguchiHansonPoint (contDiffOn_ricciFlatPotential 1) (coordCurveOf γ₂ (b / 2)) hp₀_dom
  let γ : ℝ → ricciFlatSpace 1 :=
    mkEguchiHansonCurve (contDiffOn_ricciFlatPotential 1) p₀
      (fun t ↦ coordCurveOf γ₂ t 0) (fun t ↦ coordCurveOf γ₂ t 1)
      (fun t ↦ coordCurveOf γ₂ t 2) (fun t ↦ coordCurveOf γ₂ t 3)
  have hdom : ∀ t ∈ Ioo 0 b,
      mkCoord (coordCurveOf γ₂ t 0) (coordCurveOf γ₂ t 1)
          (coordCurveOf γ₂ t 2) (coordCurveOf γ₂ t 3) ∈
        EguchiHansonDomain (ricciFlatPotential 1)
          (contDiffOn_ricciFlatPotential 1).continuousOn := by
    intro t _
    have hmk : mkCoord (coordCurveOf γ₂ t 0) (coordCurveOf γ₂ t 1)
        (coordCurveOf γ₂ t 2) (coordCurveOf γ₂ t 3) = coordCurveOf γ₂ t := by
      ext i
      fin_cases i <;> simp
    rw [hmk]
    rcases (mem_eguchiHansonDomain_iff (contDiffOn_scalarFlatPotential 2 1).continuousOn).mp
      (γ₂ t).ofWithMetric.2 with ⟨h0, h1, h2, h3⟩
    rw [mem_eguchiHansonDomain_iff, coordCurveOf_apply, ← ricciFlatPotential_eq_scalarFlatPotential]
    exact ⟨h0, h1, h2, h3⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = coordCurveOf γ₂ t := by
    intro t ht
    rw [coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom t ht)]
    ext i
    fin_cases i <;> simp
  have heq₀ : EqOn (fun τ ↦ coordCurveOf γ τ 0) (fun τ ↦ coordCurveOf γ₂ τ 0) (Ioo 0 b) :=
    fun t ht ↦ by dsimp only; rw [hcoord_eq t ht]
  have heq₂ : EqOn (fun τ ↦ coordCurveOf γ τ 2) (fun τ ↦ coordCurveOf γ₂ τ 2) (Ioo 0 b) :=
    fun t ht ↦ by dsimp only; rw [hcoord_eq t ht]
  obtain ⟨hc₂, hode₂⟩ := (isGeodesicCurveOn_eguchiHansonSpace_iff
    (contDiffOn_scalarFlatPotential 2 1) isOpen_Ioo).mp hγ₂
  have hγ : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) := by
    rw [mkEguchiHansonCurve_isGeodesicCurveOn_iff (contDiffOn_ricciFlatPotential 1) p₀
      isOpen_Ioo hdom]
    have hf_eq : ricciFlatPotential 1 = scalarFlatPotential 2 1 :=
      funext fun x ↦ (ricciFlatPotential_eq_scalarFlatPotential 1 x).symm
    refine ⟨ricciFlat_contDiffOn_coord_proj hc₂ 0, ricciFlat_contDiffOn_coord_proj hc₂ 1,
      ricciFlat_contDiffOn_coord_proj hc₂ 2, ricciFlat_contDiffOn_coord_proj hc₂ 3, ?_⟩
    simpa only [hf_eq] using hode₂
  have hφ_nonconst : ∃ t ∈ Ioo 0 b, ∃ t' ∈ Ioo 0 b, coordCurveOf γ t 2 ≠ coordCurveOf γ t' 2 := by
    by_contra! hall
    have ht₀ : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
    have hd0 : ∀ τ ∈ Ioo 0 b, deriv (fun s ↦ coordCurveOf γ s 2) τ = 0 := by
      intro τ hτ
      have hev : (fun s ↦ coordCurveOf γ s 2) =ᶠ[𝓝 τ] fun _ ↦ coordCurveOf γ (b / 2) 2 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs ↦ hall s hs (b / 2) ht₀
      rw [hev.deriv_eq, deriv_const]
    have : (𝓝[Ioo 0 b] 0).NeBot := ricciFlat_nhdsWithin_Ioo_neBot hb_pos ht₁
    have hlim0 : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
        (Eventually.of_forall fun τ hτ ↦ (hd0 τ hτ).symm))
    have hlim1 : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) := by
      refine hdφ_lim₂.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
      exact (heq₂.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ)).deriv_eq.symm
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
  have hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(ricciFlatPotential 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0) (𝓝 √(1 ^ 2 - √1 * 1 ^ 2 / 4)) := by
    have hdr_lim' : Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ₂ s 0) τ| /
          √(ricciFlatPotential 1 (coordCurveOf γ₂ τ 0)))
        (𝓝[Ioo 0 b] 0) (𝓝 √(1 ^ 2 - √1 * 1 ^ 2 / 4)) := by
      simpa only [← ricciFlatPotential_eq_scalarFlatPotential, scalarFlatRadius_two,
        ricciFlatRadius_one, sqrt_one, one_pow] using hdr_lim₂
    refine hdr_lim'.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hrt : coordCurveOf γ₂ τ 0 = coordCurveOf γ τ 0 := (heq₀ hτ).symm
    rw [(heq₀.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hτ)).deriv_eq, hrt]
  refine ⟨b, hb_pos, γ, ?_, hε, ht₁, hγ,
    fun t ht ↦ by rw [hcoord_eq t ht, hθ₂ t ht],
    hφ_nonconst,
    fun t ht ↦ by
      rw [(heq₀.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
      exact hε_dr₂ t ht,
    ?_,
    hφ_lim₂.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun t ht ↦ (heq₂ ht).symm)),
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun t ht ↦ by dsimp only; rw [hcoord_eq t ht, hψ₂ t ht])),
    hdφ_lim₂.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun t ht ↦
        (heq₂.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq.symm)),
    hdr_lim⟩
  · rwa [← scalarFlatRadius_two]
  · exact (by rwa [← scalarFlatRadius_two] :
      Tendsto (fun τ ↦ coordCurveOf γ₂ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (ricciFlatRadius 1))).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (heq₀ ht).symm))

end Papers.arxiv_2305_18621
