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
public import Papers.arxiv_2305_18621.ScalarFlatHopf
public import Papers.arxiv_2305_18621.ScalarFlatRadial

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Non-Vacuity Geodesic Witnesses for Scalar-Flat Radial and Polar Reductions

This module constructs genuine, non-degenerate geodesic trajectories on `scalarFlatSpace 2 1`
(satisfying `TauCeti.Manifold.IsGeodesicCurveOn` over open intervals) inhabiting every hypothesis of
Theorems 3.1, 3.2, and 3.3.2 of `arXiv:2305.18621v1`:

1. `exists_scalarFlat_geodesic_const_theta_phi_psi_witness`: purely radial geodesic
   (`θ = π / 2`, `φ = 0`, `ψ = 0`, `r₁ = 1`, `ε = 1`) passing through `r₀ = 1` at `t₁ = 0`,
   inhabiting `scalarFlat_geodesic_const_theta_phi_psi` (Theorem 3.1).
2. `exists_scalarFlat_geodesic_const_theta_phi_through_r0_witness`: constant-`(θ, φ)` geodesic
   passing through `r₀ = 1` at `t₁ = 0`, inhabiting
   `scalarFlat_geodesic_const_theta_phi_through_r0` (Theorem 3.3.2).
3. `exists_scalarFlat_geodesic_const_phi_psi_witness`: constant-`(φ, ψ)` geodesic with genuinely
   varying polar angle `θ(t) ∈ (π / 4, π)` (`θ₀ = 1`, `r₁ = 1`, `ε = 1`) passing through `r₀ = 1`
   at `t₁ = 0`, inhabiting `scalarFlat_geodesic_const_phi_psi` (Theorem 3.2).

## Source correspondence

* Non-vacuity geodesic witnesses for Theorems 3.1 (`\ref{thm3-1}`), 3.2 (`\ref{thm3-2}`), and
  3.3.2 (`\ref{thm3-3-2}`) of `arXiv:2305.18621v1`.

## Formalization Notes

* Witnesses satisfy the repaired hypotheses (`r₁ > 0`, `r₁ > r₀ * |θ₀| / 2`, `|r'| / √f → r₁`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

private lemma scalarFlatRadius_two_one' : scalarFlatRadius 2 1 = 1 := by
  rw [scalarFlatRadius_two]
  have hp4 := ricciFlatRadius_pow_four (B := 1) zero_le_one
  have hpos := ricciFlatRadius_pos (B := 1) zero_lt_one
  have hsq : ricciFlatRadius 1 ^ 2 = 1 := by nlinarith [sq_nonneg (ricciFlatRadius 1 ^ 2 - 1)]
  nlinarith [sq_nonneg (ricciFlatRadius 1 - 1)]

private lemma contDiffOn_succ_of_hasDerivAt_Ioo' {u u' : ℝ → ℝ} {a b : ℝ} {k : ℕ}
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

/-! ### 1. Purely Radial Witness (Theorems 3.1 and 3.3.2) -/

private def radialWitnessTime (r : ℝ) : ℝ :=
  (1 / 2) * ellipticCubicPrim2 1 0 (-1) √(1 / 2) (r ^ 2)

private def radialWitnessVel (r : ℝ) : ℝ :=
  √(scalarFlatPotential 2 1 r)

private lemma radialWitness_mod_sq : √(1 / 2 : ℝ) ^ 2 = ((0 : ℝ) - -1) / (1 - -1) := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma radialWitness_mod_lt_one : √(1 / 2 : ℝ) ^ 2 < 1 := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma radialWitnessTime_one : radialWitnessTime 1 = 0 := by
  simp [radialWitnessTime]

private lemma continuousOn_radialWitnessTime : ContinuousOn radialWitnessTime (Ici 1) := by
  unfold radialWitnessTime
  refine continuousOn_const.mul ?_
  refine (continuousOn_ellipticCubicPrim2 (by norm_num : (0 : ℝ) < 1) (-1)
    radialWitness_mod_lt_one).comp (continuous_id.pow 2).continuousOn fun r hr ↦ ?_
  exact mem_Ici.mpr (by nlinarith [mem_Ici.mp hr])

private lemma radialWitnessVel_pos {r : ℝ} (hr : 1 < r) : 0 < radialWitnessVel r := by
  unfold radialWitnessVel
  exact sqrt_pos.mpr
    (scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one']))

private lemma hasDerivAt_radialWitnessTime {r : ℝ} (hr : 1 < r) :
    HasDerivAt radialWitnessTime (1 / radialWitnessVel r) r := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hr2_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
    (hasDerivAt_ellipticCubicPrim2 (a := 1) (b := 0) (c := -1) (k := √(1 / 2))
      hr2 (by norm_num) (by norm_num) radialWitness_mod_sq) hr2_deriv
  refine (hp.const_mul (1 / 2)).congr_deriv ?_
  have hr_pos : 0 < r := by linarith
  have hf_eq : scalarFlatPotential 2 1 r = (r ^ 4 - 1) / r ^ 4 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    field_simp [hr_pos.ne']
  have hv_pos := radialWitnessVel_pos hr
  have hprod : (r ^ 2 - 1) * (r ^ 2 - 0) * (r ^ 2 - -1) =
      (r ^ 3 * radialWitnessVel r) ^ 2 := by
    unfold radialWitnessVel
    have hnn : 0 ≤ scalarFlatPotential 2 1 r := (sqrt_pos.mp hv_pos).le
    rw [mul_pow, sq_sqrt hnn, hf_eq]
    field_simp [hr_pos.ne']
    ring
  have hr3v_pos : 0 < r ^ 3 * radialWitnessVel r := mul_pos (pow_pos hr_pos 3) hv_pos
  rw [hprod, sqrt_sq hr3v_pos.le]
  field_simp [hr_pos.ne', hv_pos.ne']

private lemma strictMonoOn_radialWitnessTime : StrictMonoOn radialWitnessTime (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_radialWitnessTime fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_radialWitnessTime hr).deriv]
  exact one_div_pos.mpr (radialWitnessVel_pos hr)

/-- Non-vacuity witness for `scalarFlat_geodesic_const_theta_phi_psi`: there exist `b > 0` and a
genuine radial geodesic `γ : ℝ → scalarFlatSpace 2 1` on `(0, b)` with constant
`(θ, φ, ψ) = (π / 2, 0, 0)`, `r₁ = 1`, `ε = 1`, and boundary time `t₁ = 0` satisfying every
hypothesis of `scalarFlat_geodesic_const_theta_phi_psi`. -/
theorem exists_scalarFlat_geodesic_const_theta_phi_psi_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → scalarFlatSpace 2 1,
      (0 : ℝ) < 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 2) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 2 = 0) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 3 = 0) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (scalarFlatRadius 2 1)) ∧
      Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0) (𝓝 1) := by
  let b : ℝ := radialWitnessTime 2
  have hb_pos : 0 < b := by
    rw [← radialWitnessTime_one]
    exact strictMonoOn_radialWitnessTime Set.self_mem_Ici (mem_Ici.mpr (by norm_num))
      (by norm_num)
  have hT_cont_Icc : ContinuousOn radialWitnessTime (Icc 1 2) :=
    continuousOn_radialWitnessTime.mono Icc_subset_Ici_self
  have hT_strict_Icc : StrictMonoOn radialWitnessTime (Icc 1 2) :=
    strictMonoOn_radialWitnessTime.mono Icc_subset_Ici_self
  have himg : radialWitnessTime '' Icc 1 2 = Icc 0 b := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨radialWitnessTime_one ▸ hT_strict_Icc.monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1,
        hT_strict_Icc.monotoneOn hr ⟨by norm_num, le_rfl⟩ hr.2⟩
    · simpa [radialWitnessTime_one] using
        intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hT_cont_Icc
  let R : ℝ → ℝ := invFunOn radialWitnessTime (Icc 1 2)
  have hR_cont : ContinuousOn R (Icc 0 b) := by
    rw [← himg]
    exact hT_cont_Icc.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hT_strict_Icc.injOn (by simp)
  have hR_mem : ∀ t ∈ Icc 0 b, R t ∈ Icc 1 2 ∧ radialWitnessTime (R t) = t := by
    intro t ht
    have hy : t ∈ radialWitnessTime '' Icc 1 2 := himg.symm ▸ ht
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR_zero : R 0 = 1 := by
    have h := hT_strict_Icc.injOn.leftInvOn_invFunOn (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ Icc 1 2)
    rwa [radialWitnessTime_one] at h
  have hR_gt_one : ∀ t ∈ Ioo 0 b, 1 < R t := by
    intro t ht
    rcases hR_mem t ⟨ht.1.le, ht.2.le⟩ with ⟨⟨h1, _⟩, hTR⟩
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    rw [← heq, radialWitnessTime_one] at hTR
    exact ht.1.ne hTR
  have hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (radialWitnessVel (R t)) t := by
    intro t ht
    have hr1 : 1 < R t := hR_gt_one t ht
    have hcont_at : ContinuousAt R t :=
      hR_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hT_der := hasDerivAt_radialWitnessTime hr1
    have hv_pos := radialWitnessVel_pos hr1
    have hloc : ∀ᶠ τ in 𝓝 t, radialWitnessTime (R τ) = τ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
        (hR_mem τ ⟨hτ.1.le, hτ.2.le⟩).2
    simpa [one_div, inv_inv] using
      HasDerivAt.of_local_left_inverse hcont_at hT_der (one_div_ne_zero hv_pos.ne') hloc
  have hvel_smooth : ContDiffOn ℝ 1 radialWitnessVel (Ioi 1) := by
    unfold radialWitnessVel
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hf_pos : 0 < scalarFlatPotential 2 1 r :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
    have hf_at : ContDiffAt ℝ 1 (scalarFlatPotential 2 1) r :=
      ((contDiffOn_scalarFlatPotential 2 1).contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).of_le
        (by norm_num)
    exact ((@contDiffAt_sqrt _ 1 hf_pos.ne').comp r hf_at).contDiffWithinAt
  have hR_maps : MapsTo R (Ioo 0 b) (Ioi 1) := fun t ht ↦ hR_gt_one t ht
  have hR_c1 : ContDiffOn ℝ 1 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo' (k := 0) hR_deriv
      (contDiffOn_zero.mpr (hvel_smooth.continuousOn.comp (hR_cont.mono Ioo_subset_Icc_self)
        hR_maps))
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo' (k := 1) hR_deriv (hvel_smooth.comp hR_c1 hR_maps)
  have hp₀_dom : mkCoord 2 (π / 2) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by norm_num, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one (by rw [scalarFlatRadius_two_one']; norm_num)⟩
  let p₀ : scalarFlatSpace 2 1 :=
    mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1) (mkCoord 2 (π / 2) 0 0) hp₀_dom
  let γ : ℝ → scalarFlatSpace 2 1 :=
    mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) p₀ R (fun _ ↦ π / 2) (fun _ ↦ 0)
      (fun _ ↦ 0)
  have hdom_Ioo : ∀ t ∈ Ioo 0 b, mkCoord (R t) (π / 2) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    intro t ht
    have hr1 := hR_gt_one t ht
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by linarith, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = mkCoord (R t) (π / 2) 0 0 :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom_Ioo t ht)
  have hr_eq_R : EqOn (fun τ ↦ coordCurveOf γ τ 0) R (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_zero]
  have hdr_eq : ∀ t ∈ Ioo 0 b,
      deriv (fun τ ↦ coordCurveOf γ τ 0) t = radialWitnessVel (R t) := by
    intro t ht
    rw [(hr_eq_R.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hR_deriv t ht).deriv
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) := by
    rw [scalarFlat_geodesicODE_const_theta_phi_psi 2 1
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one])
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two])
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three])]
    refine ⟨hR_c2.congr hr_eq_R, fun t ht ↦ ?_⟩
    dsimp only
    have hr1 := hR_gt_one t ht
    have hr_pos : 0 < R t := by linarith
    have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
    have hv_pos := radialWitnessVel_pos hr1
    have hddr_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 0)
        (fun τ ↦ radialWitnessVel (R τ)) (Ioo 0 b) := fun τ hτ ↦ hdr_eq τ hτ
    have hddr_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t =
        deriv (fun τ ↦ radialWitnessVel (R τ)) t :=
      (hddr_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
    have hv_diff : DifferentiableAt ℝ (fun τ ↦ radialWitnessVel (R τ)) t :=
      ((hvel_smooth.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds hr1)).comp t (hR_deriv t ht).differentiableAt
    have hv_sq_der1 : HasDerivAt (fun τ ↦ radialWitnessVel (R τ) ^ 2)
        (2 * radialWitnessVel (R t) * deriv (fun τ ↦ radialWitnessVel (R τ)) t) t :=
      (hv_diff.hasDerivAt.fun_pow 2).congr_deriv (by ring)
    have hdf_at : HasDerivAt (scalarFlatPotential 2 1)
        (deriv (scalarFlatPotential 2 1) (R t)) (R t) :=
      (hasDerivAt_scalarFlatPotential 2 1 hr_pos.ne').congr_deriv
        (deriv_scalarFlatPotential 2 1 hr_pos.ne').symm
    have hv_sq_der2 : HasDerivAt (fun τ ↦ radialWitnessVel (R τ) ^ 2)
        (deriv (scalarFlatPotential 2 1) (R t) * radialWitnessVel (R t)) t := by
      refine (hdf_at.comp t (hR_deriv t ht)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      dsimp only [radialWitnessVel]
      exact sq_sqrt (sqrt_pos.mp (radialWitnessVel_pos (hR_gt_one τ hτ))).le
    have hv_eq := hv_sq_der1.unique hv_sq_der2
    have hv_deriv_eq : 2 * deriv (fun τ ↦ radialWitnessVel (R τ)) t =
        deriv (scalarFlatPotential 2 1) (R t) := by
      apply mul_left_cancel₀ hv_pos.ne'
      linear_combination hv_eq
    have hv_sq_val : radialWitnessVel (R t) ^ 2 = scalarFlatPotential 2 1 (R t) :=
      sq_sqrt hf_pos.le
    have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
    rw [hddr_eq, hdr_eq t ht, hrt_eq, hv_sq_val]
    field_simp [hf_pos.ne']
    linarith [hv_deriv_eq]
  have hR_lim : Tendsto R (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    have h0 := hR_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto R (𝓝[Icc 0 b] 0) (𝓝 1) := by simpa [hR_zero] using h0.tendsto
    exact ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
      (𝓝 (scalarFlatRadius 2 1)) := by
    rw [scalarFlatRadius_two_one']
    exact hR_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hr_eq_R hτ).symm))
  have hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hr1 := hR_gt_one τ hτ
    have hv_pos := radialWitnessVel_pos hr1
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hdr_eq τ hτ, hrt_eq, abs_of_pos hv_pos]
    unfold radialWitnessVel
    exact (div_self hv_pos.ne').symm
  exact ⟨b, hb_pos, γ, zero_lt_one, Or.inl rfl, ⟨le_rfl, hb_pos.le⟩, hγ_geod,
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one],
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two],
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three],
    fun t ht ↦ by rw [one_mul, hdr_eq t ht]; exact radialWitnessVel_pos (hR_gt_one t ht),
    hr_lim, hdr_lim⟩

/-- Non-vacuity witness for `scalarFlat_geodesic_const_theta_phi_through_r0`: there exist `b > 0`
and a genuine geodesic `γ : ℝ → scalarFlatSpace 2 1` on `(0, b)` with constant
`(θ, φ) = (π / 2, 0)` approaching `r₀ = 1` at `t₁ = 0` with `r₁ = 1` and `ε = 1` satisfying every
hypothesis of `scalarFlat_geodesic_const_theta_phi_through_r0`. -/
theorem exists_scalarFlat_geodesic_const_theta_phi_through_r0_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → scalarFlatSpace 2 1,
      (0 : ℝ) < 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 2) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 2 = 0) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (scalarFlatRadius 2 1)) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0) (𝓝 1) := by
  rcases exists_scalarFlat_geodesic_const_theta_phi_psi_witness with
    ⟨b, hb, γ, hr₁, hε, ht₁, hγ, hθ, hφ, hψ, hε_dr, hr_lim, hdr_lim⟩
  have hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hψ τ hτ).symm))
  exact ⟨b, hb, γ, hr₁, hε, ht₁, hγ, hθ, hφ, hε_dr, hr_lim, hψ_lim, hdr_lim⟩

/-! ### 2. Polar-Varying Witness (Theorem 3.2) -/

private def polarWitnessTime (r : ℝ) : ℝ :=
  (1 / 2) * ellipticCubicPrim2 1 (1 / 4) (-1) √(5 / 8) (r ^ 2)

private def polarWitnessVel (r : ℝ) : ℝ :=
  √((1 - 1 / (4 * r ^ 2)) * scalarFlatPotential 2 1 r)

private lemma polarWitness_mod_sq : √(5 / 8 : ℝ) ^ 2 = ((1 / 4 : ℝ) - -1) / (1 - -1) := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma polarWitness_mod_lt_one : √(5 / 8 : ℝ) ^ 2 < 1 := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma polarWitnessTime_one : polarWitnessTime 1 = 0 := by
  simp [polarWitnessTime]

private lemma continuousOn_polarWitnessTime : ContinuousOn polarWitnessTime (Ici 1) := by
  unfold polarWitnessTime
  refine continuousOn_const.mul ?_
  refine (continuousOn_ellipticCubicPrim2 (by norm_num : (1 / 4 : ℝ) < 1) (-1)
    polarWitness_mod_lt_one).comp (continuous_id.pow 2).continuousOn fun r hr ↦ ?_
  exact mem_Ici.mpr (by nlinarith [mem_Ici.mp hr])

private lemma polarWitnessVel_pos {r : ℝ} (hr : 1 < r) : 0 < polarWitnessVel r := by
  unfold polarWitnessVel
  have hf_pos : 0 < scalarFlatPotential 2 1 r :=
    scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
  have hfac : 0 < 1 - 1 / (4 * r ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  exact sqrt_pos.mpr (mul_pos hfac hf_pos)

private lemma hasDerivAt_polarWitnessTime {r : ℝ} (hr : 1 < r) :
    HasDerivAt polarWitnessTime (1 / polarWitnessVel r) r := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hr2_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
    (hasDerivAt_ellipticCubicPrim2 (a := 1) (b := 1 / 4) (c := -1) (k := √(5 / 8))
      hr2 (by norm_num) (by norm_num) polarWitness_mod_sq) hr2_deriv
  refine (hp.const_mul (1 / 2)).congr_deriv ?_
  have hr_pos : 0 < r := by linarith
  have hf_eq : scalarFlatPotential 2 1 r = (r ^ 4 - 1) / r ^ 4 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    field_simp [hr_pos.ne']
  have hv_pos := polarWitnessVel_pos hr
  have hprod : (r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 - -1) =
      (r ^ 3 * polarWitnessVel r) ^ 2 := by
    unfold polarWitnessVel
    have hnn : 0 ≤ (1 - 1 / (4 * r ^ 2)) * scalarFlatPotential 2 1 r := (sqrt_pos.mp hv_pos).le
    rw [mul_pow, sq_sqrt hnn, hf_eq]
    field_simp [hr_pos.ne']
    ring
  have hr3v_pos : 0 < r ^ 3 * polarWitnessVel r := mul_pos (pow_pos hr_pos 3) hv_pos
  rw [hprod, sqrt_sq hr3v_pos.le]
  field_simp [hr_pos.ne', hv_pos.ne']

private lemma strictMonoOn_polarWitnessTime : StrictMonoOn polarWitnessTime (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_polarWitnessTime fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_polarWitnessTime hr).deriv]
  exact one_div_pos.mpr (polarWitnessVel_pos hr)

private lemma polarWitnessTime_upper_bound : polarWitnessTime (17 / 16) ≤ 1 := by
  let g : ℝ → ℝ := fun r ↦ polarWitnessTime r - 4 * √(r - 1)
  have hg_cont : ContinuousOn g (Icc 1 (17 / 16)) := by
    refine (continuousOn_polarWitnessTime.mono Icc_subset_Ici_self).sub ?_
    exact continuousOn_const.mul ((continuous_id.sub continuous_const).sqrt).continuousOn
  have hg_antitone : AntitoneOn g (Icc 1 (17 / 16)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (17 / 16)) hg_cont (fun r hr ↦ ?_) fun r hr ↦ ?_
    · rw [interior_Icc] at hr
      have hr1 : 1 < r := hr.1
      have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
      have hd1 := hasDerivAt_polarWitnessTime hr1
      have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * √(x - 1)) (2 / √(r - 1)) r := by
        have hsqrt := ((hasDerivAt_id' r).sub_const (1 : ℝ)).sqrt hsub_pos.ne'
        refine (hsqrt.const_mul 4).congr_deriv ?_
        field_simp [(sqrt_pos.mpr hsub_pos).ne']
        ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr1 : 1 < r := hr.1
      have hr_pos : 0 < r := by linarith
      have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
      have hd1 := hasDerivAt_polarWitnessTime hr1
      have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * √(x - 1)) (2 / √(r - 1)) r := by
        have hsqrt := ((hasDerivAt_id' r).sub_const (1 : ℝ)).sqrt hsub_pos.ne'
        refine (hsqrt.const_mul 4).congr_deriv ?_
        field_simp [(sqrt_pos.mpr hsub_pos).ne']
        ring
      have hg_der : HasDerivAt g (1 / polarWitnessVel r - 2 / √(r - 1)) r := hd1.sub hd2
      rw [hg_der.deriv]
      have hf_eq : scalarFlatPotential 2 1 r = (r ^ 4 - 1) / r ^ 4 := by
        rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
        field_simp [hr_pos.ne']
      have hv_pos := polarWitnessVel_pos hr1
      have hv_eq : polarWitnessVel r = √((r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1)) / r ^ 3 := by
        have hprod : (r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1) =
            (r ^ 3 * polarWitnessVel r) ^ 2 := by
          unfold polarWitnessVel
          have hnn : 0 ≤ (1 - 1 / (4 * r ^ 2)) * scalarFlatPotential 2 1 r :=
            (sqrt_pos.mp hv_pos).le
          rw [mul_pow, sq_sqrt hnn, hf_eq]
          field_simp [hr_pos.ne']
          ring
        have hr3v_pos : 0 < r ^ 3 * polarWitnessVel r := mul_pos (pow_pos hr_pos 3) hv_pos
        rw [hprod, sqrt_sq hr3v_pos.le]
        field_simp [hr_pos.ne']
      have hfac1 : 2 < r + 1 := by linarith
      have hfac2 : (3 / 4 : ℝ) < r ^ 2 - 1 / 4 := by nlinarith
      have hfac3 : 2 < r ^ 2 + 1 := by nlinarith
      have hfac12 : (3 / 2 : ℝ) < (r + 1) * (r ^ 2 - 1 / 4) := by nlinarith
      have hfac_ge : 1 ≤ (r + 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1) := by nlinarith
      have hrad_ge : r - 1 ≤ (r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1) := by
        have hid : (r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1) =
            (r - 1) * ((r + 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1)) := by ring
        rw [hid]
        nlinarith
      have hsqrt_le : √(r - 1) ≤ √((r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1)) :=
        sqrt_le_sqrt hrad_ge
      have hr3_le : r ^ 3 ≤ 2 := by nlinarith [hr.2]
      have hs_pos : 0 < √((r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 + 1)) :=
        sqrt_pos.mpr (lt_of_lt_of_le hsub_pos hrad_ge)
      have hs_sub_pos : 0 < √(r - 1) := sqrt_pos.mpr hsub_pos
      have hquot : 1 / polarWitnessVel r ≤ 2 / √(r - 1) := by
        rw [hv_eq, one_div_div, div_le_div_iff₀ hs_pos hs_sub_pos]
        nlinarith
      linarith
  have hle := hg_antitone ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hg1 : g 1 = 0 := by simp [g, polarWitnessTime_one]
  have hsqrt16 : √((17 / 16 : ℝ) - 1) = 1 / 4 := by
    rw [show (17 / 16 : ℝ) - 1 = (1 / 4) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hg1] at hle
  dsimp only [g] at hle
  rw [hsqrt16] at hle
  linarith

/-- Non-vacuity witness for `scalarFlat_geodesic_const_phi_psi`: there exist `b > 0` and a
genuine geodesic `γ : ℝ → scalarFlatSpace 2 1` on `(0, b)` with constant `(φ, ψ) = (0, 0)`,
varying polar angle `θ(t) ∈ (π / 4, π)` (`θ₁ = π / 4`, `θ₀ = 1`), `r₁ = 1`, `ε = 1`, and boundary
time `t₁ = 0` satisfying every hypothesis of `scalarFlat_geodesic_const_phi_psi`. -/
theorem exists_scalarFlat_geodesic_const_phi_psi_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → scalarFlatSpace 2 1,
      scalarFlatRadius 2 1 * |(1 : ℝ)| / 2 < 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 2 = 0) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 3 = 0) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (scalarFlatRadius 2 1)) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo 0 b] 0) (𝓝 (π / 4)) ∧
      Tendsto (deriv fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo 0 b] 0) (𝓝 1) ∧
      Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0)
        (𝓝 √(1 ^ 2 - scalarFlatRadius 2 1 ^ 2 * 1 ^ 2 / 4)) := by
  let b : ℝ := polarWitnessTime (17 / 16)
  have hb_pos : 0 < b := by
    rw [← polarWitnessTime_one]
    exact strictMonoOn_polarWitnessTime Set.self_mem_Ici (mem_Ici.mpr (by norm_num))
      (by norm_num)
  have hb_le_one : b ≤ 1 := polarWitnessTime_upper_bound
  have hT_cont_Icc : ContinuousOn polarWitnessTime (Icc 1 (17 / 16)) :=
    continuousOn_polarWitnessTime.mono Icc_subset_Ici_self
  have hT_strict_Icc : StrictMonoOn polarWitnessTime (Icc 1 (17 / 16)) :=
    strictMonoOn_polarWitnessTime.mono Icc_subset_Ici_self
  have himg : polarWitnessTime '' Icc 1 (17 / 16) = Icc 0 b := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨polarWitnessTime_one ▸ hT_strict_Icc.monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1,
        hT_strict_Icc.monotoneOn hr ⟨by norm_num, le_rfl⟩ hr.2⟩
    · simpa [polarWitnessTime_one] using
        intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 17 / 16) hT_cont_Icc
  let R : ℝ → ℝ := invFunOn polarWitnessTime (Icc 1 (17 / 16))
  have hR_cont : ContinuousOn R (Icc 0 b) := by
    rw [← himg]
    exact hT_cont_Icc.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hT_strict_Icc.injOn (by simp)
  have hR_mem : ∀ t ∈ Icc 0 b, R t ∈ Icc 1 (17 / 16) ∧ polarWitnessTime (R t) = t := by
    intro t ht
    have hy : t ∈ polarWitnessTime '' Icc 1 (17 / 16) := himg.symm ▸ ht
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR_zero : R 0 = 1 := by
    have h := hT_strict_Icc.injOn.leftInvOn_invFunOn
      (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ Icc 1 (17 / 16))
    rwa [polarWitnessTime_one] at h
  have hR_gt_one : ∀ t ∈ Ioo 0 b, 1 < R t := by
    intro t ht
    rcases hR_mem t ⟨ht.1.le, ht.2.le⟩ with ⟨⟨h1, _⟩, hTR⟩
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    rw [← heq, polarWitnessTime_one] at hTR
    exact ht.1.ne hTR
  have hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (polarWitnessVel (R t)) t := by
    intro t ht
    have hr1 : 1 < R t := hR_gt_one t ht
    have hcont_at : ContinuousAt R t :=
      hR_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hT_der := hasDerivAt_polarWitnessTime hr1
    have hv_pos := polarWitnessVel_pos hr1
    have hloc : ∀ᶠ τ in 𝓝 t, polarWitnessTime (R τ) = τ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
        (hR_mem τ ⟨hτ.1.le, hτ.2.le⟩).2
    simpa [one_div, inv_inv] using
      HasDerivAt.of_local_left_inverse hcont_at hT_der (one_div_ne_zero hv_pos.ne') hloc
  let Θ : ℝ → ℝ := fun t ↦ π / 4 + (1 / 2) * ellipticCubicPrim1 1 (1 / 4) (-1) √(5 / 8) (R t ^ 2)
  have hΘ_cont : ContinuousOn Θ (Icc 0 b) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    refine (continuousOn_ellipticCubicPrim1 (by norm_num : (1 / 4 : ℝ) < 1) (-1)
      polarWitness_mod_lt_one).comp (hR_cont.pow 2) fun t ht ↦ ?_
    exact mem_Ici.mpr (by nlinarith [(hR_mem t ht).1.1])
  have hΘ_zero : Θ 0 = π / 4 := by
    simp [Θ, hR_zero]
  have hΘ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Θ (1 / R t ^ 2) t := by
    intro t ht
    have hr1 : 1 < R t := hR_gt_one t ht
    have hr_pos : 0 < R t := by linarith
    have hu_gt : 1 < R t ^ 2 := by nlinarith
    have hR2_deriv : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * polarWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt (by norm_num) (by norm_num)
      polarWitness_mod_sq).comp t hR2_deriv
    refine ((hasDerivAt_const t (π / 4)).add (hp1.const_mul (1 / 2))).congr_deriv ?_
    have hf_eq : scalarFlatPotential 2 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
      rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    have hv_pos := polarWitnessVel_pos hr1
    have hprod : (R t ^ 2 - 1) * (R t ^ 2 - 1 / 4) * (R t ^ 2 - -1) =
        (R t ^ 3 * polarWitnessVel (R t)) ^ 2 := by
      unfold polarWitnessVel
      have hnn : 0 ≤ (1 - 1 / (4 * R t ^ 2)) * scalarFlatPotential 2 1 (R t) :=
        (sqrt_pos.mp hv_pos).le
      rw [mul_pow, sq_sqrt hnn, hf_eq]
      field_simp [hr_pos.ne']
      ring
    have hr3v_pos : 0 < R t ^ 3 * polarWitnessVel (R t) := mul_pos (pow_pos hr_pos 3) hv_pos
    rw [hprod, sqrt_sq hr3v_pos.le, zero_add]
    field_simp [hr_pos.ne', hv_pos.ne']
  have hΘ_mem : ∀ t ∈ Ioo 0 b, Θ t ∈ Ioo 0 π := by
    have hmono : StrictMonoOn Θ (Icc 0 b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hΘ_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hΘ_deriv t ht).deriv]
      have : 0 < R t := by linarith [hR_gt_one t ht]
      positivity
    have hsub_anti : AntitoneOn (fun t ↦ Θ t - t) (Icc 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (hΘ_cont.sub continuousOn_id)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact ((hΘ_deriv t ht).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have hsub_der : HasDerivAt (fun τ ↦ Θ τ - τ) (1 / R t ^ 2 - 1) t :=
          (hΘ_deriv t ht).sub (hasDerivAt_id' t)
        rw [hsub_der.deriv]
        have hr1 : 1 < R t := hR_gt_one t ht
        have : 1 / R t ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
    intro t ht
    have hgt : π / 4 < Θ t := by
      rw [← hΘ_zero]
      exact hmono ⟨le_rfl, hb_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have hle : Θ t - t ≤ π / 4 := by
      have h := hsub_anti ⟨le_rfl, hb_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
      simpa [hΘ_zero] using h
    refine ⟨by linarith [pi_pos], ?_⟩
    have : t < 1 := lt_of_lt_of_le ht.2 hb_le_one
    linarith [Real.pi_gt_three]
  have hvel_smooth : ContDiffOn ℝ 1 polarWitnessVel (Ioi 1) := by
    unfold polarWitnessVel
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hf_pos : 0 < scalarFlatPotential 2 1 r :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
    have hfac_pos : 0 < 1 - 1 / (4 * r ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith [mem_Ioi.mp hr]
    have h1 : ContDiffAt ℝ 1 (fun x : ℝ ↦ 1 - 1 / (4 * x ^ 2)) r :=
      contDiffAt_const.sub (contDiffAt_const.div
        (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by positivity))
    have h2 : ContDiffAt ℝ 1 (scalarFlatPotential 2 1) r :=
      ((contDiffOn_scalarFlatPotential 2 1).contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).of_le
        (by norm_num)
    exact ((@contDiffAt_sqrt _ 1 (mul_pos hfac_pos hf_pos).ne').comp r
      (h1.mul h2)).contDiffWithinAt
  have hR_maps : MapsTo R (Ioo 0 b) (Ioi 1) := fun t ht ↦ hR_gt_one t ht
  have hR_c1 : ContDiffOn ℝ 1 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo' (k := 0) hR_deriv
      (contDiffOn_zero.mpr (hvel_smooth.continuousOn.comp (hR_cont.mono Ioo_subset_Icc_self)
        hR_maps))
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo' (k := 1) hR_deriv (hvel_smooth.comp hR_c1 hR_maps)
  have hΘ_c2 : ContDiffOn ℝ 2 Θ (Ioo 0 b) := by
    refine contDiffOn_succ_of_hasDerivAt_Ioo' (k := 1) hΘ_deriv ?_
    exact contDiffOn_const.div (hR_c1.pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [hR_gt_one t ht])
  have hp₀_dom : mkCoord 2 (π / 2) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by norm_num, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one (by rw [scalarFlatRadius_two_one']; norm_num)⟩
  let p₀ : scalarFlatSpace 2 1 :=
    mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1) (mkCoord 2 (π / 2) 0 0) hp₀_dom
  let γ : ℝ → scalarFlatSpace 2 1 :=
    mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) p₀ R Θ (fun _ ↦ 0) (fun _ ↦ 0)
  have hdom_Ioo : ∀ t ∈ Ioo 0 b, mkCoord (R t) (Θ t) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    intro t ht
    have hr1 := hR_gt_one t ht
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by linarith, (hΘ_mem t ht).1, (hΘ_mem t ht).2,
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = mkCoord (R t) (Θ t) 0 0 :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom_Ioo t ht)
  have hr_eq_R : EqOn (fun τ ↦ coordCurveOf γ τ 0) R (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_zero]
  have hθ_eq_Θ : EqOn (fun τ ↦ coordCurveOf γ τ 1) Θ (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_one]
  have hdr_eq : ∀ t ∈ Ioo 0 b,
      deriv (fun τ ↦ coordCurveOf γ τ 0) t = polarWitnessVel (R t) := by
    intro t ht
    rw [(hr_eq_R.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hR_deriv t ht).deriv
  have hdθ_eq : ∀ t ∈ Ioo 0 b, deriv (fun τ ↦ coordCurveOf γ τ 1) t = 1 / R t ^ 2 := by
    intro t ht
    rw [(hθ_eq_Θ.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hΘ_deriv t ht).deriv
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) := by
    rw [scalarFlat_geodesicODE_const_phi_psi 2 1
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two])
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three])]
    refine ⟨hR_c2.congr hr_eq_R, hΘ_c2.congr hθ_eq_Θ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only
      have hr1 := hR_gt_one t ht
      have hr_pos : 0 < R t := by linarith
      have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
        scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
      have hv_pos := polarWitnessVel_pos hr1
      have hddr_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 0)
          (fun τ ↦ polarWitnessVel (R τ)) (Ioo 0 b) := fun τ hτ ↦ hdr_eq τ hτ
      have hddr_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t =
          deriv (fun τ ↦ polarWitnessVel (R τ)) t :=
        (hddr_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      have hv_diff : DifferentiableAt ℝ (fun τ ↦ polarWitnessVel (R τ)) t :=
        ((hvel_smooth.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds hr1)).comp t (hR_deriv t ht).differentiableAt
      have hv_sq_der1 : HasDerivAt (fun τ ↦ polarWitnessVel (R τ) ^ 2)
          (2 * polarWitnessVel (R t) * deriv (fun τ ↦ polarWitnessVel (R τ)) t) t :=
        (hv_diff.hasDerivAt.fun_pow 2).congr_deriv (by ring)
      have hdf_at : HasDerivAt (scalarFlatPotential 2 1)
          (deriv (scalarFlatPotential 2 1) (R t)) (R t) :=
        (hasDerivAt_scalarFlatPotential 2 1 hr_pos.ne').congr_deriv
          (deriv_scalarFlatPotential 2 1 hr_pos.ne').symm
      have hfac_der : HasDerivAt (fun τ ↦ 1 - 1 / (4 * R τ ^ 2))
          (polarWitnessVel (R t) / (2 * R t ^ 3)) t := by
        have hden : HasDerivAt (fun τ ↦ 4 * R τ ^ 2) (8 * R t * polarWitnessVel (R t)) t := by
          have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * polarWitnessVel (R t)) t :=
            ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
          exact (hR2.const_mul 4).congr_deriv (by ring)
        refine ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_const t (1 : ℝ)).div hden (by positivity))).congr_deriv ?_
        field_simp [hr_pos.ne']
        ring
      have hv_sq_der2' : HasDerivAt (fun τ ↦ polarWitnessVel (R τ) ^ 2)
          ((polarWitnessVel (R t) / (2 * R t ^ 3)) * scalarFlatPotential 2 1 (R t) +
            (1 - 1 / (4 * R t ^ 2)) *
              (deriv (scalarFlatPotential 2 1) (R t) * polarWitnessVel (R t))) t := by
        refine (hfac_der.mul (hdf_at.comp t (hR_deriv t ht))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        dsimp only [polarWitnessVel]
        exact sq_sqrt (sqrt_pos.mp (polarWitnessVel_pos (hR_gt_one τ hτ))).le
      have hv_eq := hv_sq_der1.unique hv_sq_der2'
      have hv_sq_val : polarWitnessVel (R t) ^ 2 =
          (1 - 1 / (4 * R t ^ 2)) * scalarFlatPotential 2 1 (R t) :=
        sq_sqrt (sqrt_pos.mp hv_pos).le
      have hv_deriv_eq : 2 * deriv (fun τ ↦ polarWitnessVel (R τ)) t =
          scalarFlatPotential 2 1 (R t) / (2 * R t ^ 3) +
            (1 - 1 / (4 * R t ^ 2)) * deriv (scalarFlatPotential 2 1) (R t) := by
        apply mul_left_cancel₀ hv_pos.ne'
        linear_combination hv_eq
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddr_eq, hdr_eq t ht, hdθ_eq t ht, hrt_eq, hv_sq_val]
      field_simp [hr_pos.ne', hf_pos.ne']
      field_simp [hr_pos.ne'] at hv_deriv_eq
      linarith [hv_deriv_eq]
    · dsimp only
      have hr_pos : 0 < R t := by linarith [hR_gt_one t ht]
      have hddθ_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 1) (fun τ ↦ 1 / R τ ^ 2) (Ioo 0 b) :=
        fun τ hτ ↦ hdθ_eq τ hτ
      have hddθ_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t =
          deriv (fun τ ↦ 1 / R τ ^ 2) t :=
        (hddθ_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * polarWitnessVel (R t)) t :=
        ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
      have hinv_der : HasDerivAt (fun τ ↦ 1 / R τ ^ 2)
          (-2 * polarWitnessVel (R t) / R t ^ 3) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).div hR2 (pow_ne_zero 2 hr_pos.ne')).congr_deriv ?_
        field_simp [hr_pos.ne']
        ring
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddθ_eq, hinv_der.deriv, hdr_eq t ht, hdθ_eq t ht, hrt_eq]
      field_simp [hr_pos.ne']
      ring
  have hR_lim : Tendsto R (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    have h0 := hR_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto R (𝓝[Icc 0 b] 0) (𝓝 1) := by simpa [hR_zero] using h0.tendsto
    exact ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
      (𝓝 (scalarFlatRadius 2 1)) := by
    rw [scalarFlatRadius_two_one']
    exact hR_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hr_eq_R hτ).symm))
  have hθ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo 0 b] 0) (𝓝 (π / 4)) := by
    have h0 := hΘ_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto Θ (𝓝[Icc 0 b] 0) (𝓝 (π / 4)) := by simpa [hΘ_zero] using h0.tendsto
    exact (ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ (hθ_eq_Θ hτ).symm))
  have hdθ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 1) (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    have h1 : Tendsto (fun τ ↦ (1 : ℝ) / R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝 ((1 : ℝ) / 1 ^ 2)) :=
      tendsto_const_nhds.div (hR_lim.pow 2) (by norm_num)
    have h2 : Tendsto (fun τ ↦ 1 / R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) := by
      simpa only [one_pow, div_one] using h1
    exact h2.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hdθ_eq τ hτ).symm))
  have hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0)
      (𝓝 √(1 ^ 2 - scalarFlatRadius 2 1 ^ 2 * 1 ^ 2 / 4)) := by
    rw [scalarFlatRadius_two_one']
    have h1 : Tendsto (fun τ ↦ √(1 - 1 / (4 * R τ ^ 2))) (𝓝[Ioo 0 b] 0)
        (𝓝 √(1 ^ 2 - 1 ^ 2 * 1 ^ 2 / 4)) := by
      have hinner : Tendsto (fun τ ↦ 1 - 1 / (4 * R τ ^ 2)) (𝓝[Ioo 0 b] 0)
          (𝓝 (1 - 1 / (4 * 1 ^ 2))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div ((hR_lim.pow 2).const_mul 4) (by norm_num))
      have heq : 1 - 1 / (4 * (1 : ℝ) ^ 2) = 1 ^ 2 - 1 ^ 2 * 1 ^ 2 / 4 := by ring
      rw [heq] at hinner
      exact continuous_sqrt.continuousAt.tendsto.comp hinner
    refine h1.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hr1 := hR_gt_one τ hτ
    have hv_pos := polarWitnessVel_pos hr1
    have hf_pos : 0 < scalarFlatPotential 2 1 (R τ) :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one'])
    have hfac_nn : 0 ≤ 1 - 1 / (4 * R τ ^ 2) := by
      have : 1 < 4 * R τ ^ 2 := by nlinarith
      exact sub_nonneg.mpr (div_le_one_of_le₀ this.le (by positivity))
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hdr_eq τ hτ, hrt_eq, abs_of_pos hv_pos]
    unfold polarWitnessVel
    rw [sqrt_mul hfac_nn, mul_div_cancel_right₀ _ (sqrt_pos.mpr hf_pos).ne']
  refine ⟨b, hb_pos, γ, ?_, Or.inl rfl, ⟨le_rfl, hb_pos.le⟩, hγ_geod,
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two],
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three],
    fun t ht ↦ by rw [one_mul, hdr_eq t ht]; exact polarWitnessVel_pos (hR_gt_one t ht),
    hr_lim, hθ_lim, hdθ_lim, hdr_lim⟩
  rw [scalarFlatRadius_two_one']
  norm_num

end Papers.arxiv_2305_18621
