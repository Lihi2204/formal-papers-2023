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
public import Papers.arxiv_2305_18621.ScalarFlatAngular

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
# Non-Vacuity Geodesic Witnesses for Scalar-Flat Angular Reductions

This module constructs genuine, non-degenerate geodesic trajectories on `scalarFlatSpace 2 1`
(satisfying `TauCeti.Manifold.IsGeodesicCurveOn` over open intervals) inhabiting every hypothesis of
the main scalar-flat angular and constant-radius geodesic theorems:

1. `exists_scalarFlat_geodesic_const_theta_psi_witness`: an equatorial (`θ = π / 2`), constant-`ψ`
   geodesic with nonconstant `φ` (`φ₀ = 1`, `r₁ = 1`, `ε = 1`) passing through the removable
   singularity `r₀ = 1` at `t₁ = 0`.
2. `exists_scalarFlat_geodesic_const_r_witness`: a constant-radius (`r_c = 2 > 1`) geodesic on
   `scalarFlatSpace 2 1` inhabiting `scalarFlat_geodesic_const_r`.

## Source correspondence

* Non-vacuity witnesses for Theorem 3.4 (`\ref{thm3-4}`) and repaired Theorem 3.5 (`\ref{thm4}`) of
  `arXiv:2305.18621v1`.

## Formalization Notes

* Uses repaired bounds `r₁ > r₀ * |φ₀| / 2` and repaired constant-`r` vanishing angular velocities
  (`ψ₀ = 0`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

private lemma scalarFlatRadius_two_one : scalarFlatRadius 2 1 = 1 := by
  rw [scalarFlatRadius_two]
  have hp4 := ricciFlatRadius_pow_four (B := 1) zero_le_one
  have hpos := ricciFlatRadius_pos (B := 1) zero_lt_one
  have hsq : ricciFlatRadius 1 ^ 2 = 1 := by nlinarith [sq_nonneg (ricciFlatRadius 1 ^ 2 - 1)]
  nlinarith [sq_nonneg (ricciFlatRadius 1 - 1)]

private def equatorialWitnessTime (r : ℝ) : ℝ :=
  (1 / 2) * ellipticCubicPrim2 1 (1 / 4) (-1) √(5 / 8) (r ^ 2)

private def equatorialWitnessVel (r : ℝ) : ℝ :=
  √((1 - 1 / (4 * r ^ 2)) * scalarFlatPotential 2 1 r)

private lemma equatorialWitness_mod_sq : √(5 / 8 : ℝ) ^ 2 = ((1 / 4 : ℝ) - -1) / (1 - -1) := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma equatorialWitness_mod_lt_one : √(5 / 8 : ℝ) ^ 2 < 1 := by
  rw [sq_sqrt (by positivity)]
  norm_num

private lemma equatorialWitnessTime_one : equatorialWitnessTime 1 = 0 := by
  simp [equatorialWitnessTime]

private lemma continuousOn_equatorialWitnessTime :
    ContinuousOn equatorialWitnessTime (Ici 1) := by
  unfold equatorialWitnessTime
  refine continuousOn_const.mul ?_
  refine (continuousOn_ellipticCubicPrim2 (by norm_num : (1 / 4 : ℝ) < 1) (-1)
    equatorialWitness_mod_lt_one).comp (continuous_id.pow 2).continuousOn fun r hr ↦ ?_
  exact mem_Ici.mpr (by nlinarith [mem_Ici.mp hr])

private lemma equatorialWitnessVel_pos {r : ℝ} (hr : 1 < r) :
    0 < equatorialWitnessVel r := by
  unfold equatorialWitnessVel
  have hf_pos : 0 < scalarFlatPotential 2 1 r :=
    scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one])
  have hfac : 0 < 1 - 1 / (4 * r ^ 2) := by
    have : 1 < 4 * r ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact this
  exact sqrt_pos.mpr (mul_pos hfac hf_pos)

private lemma hasDerivAt_equatorialWitnessTime {r : ℝ} (hr : 1 < r) :
    HasDerivAt equatorialWitnessTime (1 / equatorialWitnessVel r) r := by
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hr2_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
    (hasDerivAt_ellipticCubicPrim2 (a := 1) (b := 1 / 4) (c := -1) (k := √(5 / 8))
      hr2 (by norm_num) (by norm_num) equatorialWitness_mod_sq) hr2_deriv
  refine (hp.const_mul (1 / 2)).congr_deriv ?_
  have hr_pos : 0 < r := by linarith
  have hf_eq : scalarFlatPotential 2 1 r = (r ^ 4 - 1) / r ^ 4 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    field_simp [hr_pos.ne']
  have hprod : (r ^ 2 - 1) * (r ^ 2 - 1 / 4) * (r ^ 2 - -1) =
      (r ^ 3 * equatorialWitnessVel r) ^ 2 := by
    unfold equatorialWitnessVel
    have hnn : 0 ≤ (1 - 1 / (4 * r ^ 2)) * scalarFlatPotential 2 1 r :=
      (sqrt_pos.mp (equatorialWitnessVel_pos hr)).le
    rw [mul_pow, sq_sqrt hnn, hf_eq]
    field_simp [hr_pos.ne']
    ring
  have hv_pos := equatorialWitnessVel_pos hr
  have hr3v_pos : 0 < r ^ 3 * equatorialWitnessVel r := mul_pos (pow_pos hr_pos 3) hv_pos
  rw [hprod, sqrt_sq hr3v_pos.le]
  field_simp [hr_pos.ne', hv_pos.ne']

private lemma strictMonoOn_equatorialWitnessTime :
    StrictMonoOn equatorialWitnessTime (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_equatorialWitnessTime fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_equatorialWitnessTime hr).deriv]
  exact one_div_pos.mpr (equatorialWitnessVel_pos hr)

private lemma contDiffOn_succ_of_hasDerivAt_Ioo {u u' : ℝ → ℝ} {a b : ℝ} {k : ℕ}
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

/-- Non-vacuity witness for `scalarFlat_geodesic_const_theta_psi`: there exist `b > 0` and a
genuine geodesic `γ : ℝ → scalarFlatSpace 2 1` on `(0, b)` with constant `θ = π / 2`, constant
`ψ = 0`, nonconstant `φ` (`φ₀ = 1`), `r₁ = 1`, `ε = 1`, and boundary time `t₁ = 0` satisfying every
hypothesis of `scalarFlat_geodesic_const_theta_psi`. -/
theorem exists_scalarFlat_geodesic_const_theta_psi_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → scalarFlatSpace 2 1,
      scalarFlatRadius 2 1 * |(1 : ℝ)| / 2 < 1 ∧
      (1 : ℝ) ≠ 0 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 2) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 3 = 0) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0) (𝓝 (scalarFlatRadius 2 1)) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) ∧
      Tendsto
        (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
          √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0)
        (𝓝 √(1 ^ 2 - scalarFlatRadius 2 1 ^ 2 * 1 ^ 2 / 4)) := by
  let b : ℝ := equatorialWitnessTime 2
  have hb_pos : 0 < b := by
    rw [← equatorialWitnessTime_one]
    exact strictMonoOn_equatorialWitnessTime Set.self_mem_Ici (mem_Ici.mpr (by norm_num))
      (by norm_num)
  have hT_cont_Icc : ContinuousOn equatorialWitnessTime (Icc 1 2) :=
    continuousOn_equatorialWitnessTime.mono Icc_subset_Ici_self
  have hT_strict_Icc : StrictMonoOn equatorialWitnessTime (Icc 1 2) :=
    strictMonoOn_equatorialWitnessTime.mono Icc_subset_Ici_self
  have himg : equatorialWitnessTime '' Icc 1 2 = Icc 0 b := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨equatorialWitnessTime_one ▸ hT_strict_Icc.monotoneOn ⟨le_rfl, by norm_num⟩ hr hr.1,
        hT_strict_Icc.monotoneOn hr ⟨by norm_num, le_rfl⟩ hr.2⟩
    · simpa [equatorialWitnessTime_one] using
        intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hT_cont_Icc
  let R : ℝ → ℝ := invFunOn equatorialWitnessTime (Icc 1 2)
  have hR_cont : ContinuousOn R (Icc 0 b) := by
    rw [← himg]
    exact hT_cont_Icc.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hT_strict_Icc.injOn (by simp)
  have hR_mem : ∀ t ∈ Icc 0 b, R t ∈ Icc 1 2 ∧ equatorialWitnessTime (R t) = t := by
    intro t ht
    have hy : t ∈ equatorialWitnessTime '' Icc 1 2 := himg.symm ▸ ht
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR_zero : R 0 = 1 := by
    have h := hT_strict_Icc.injOn.leftInvOn_invFunOn (⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ Icc 1 2)
    rwa [equatorialWitnessTime_one] at h
  have hR_gt_one : ∀ t ∈ Ioo 0 b, 1 < R t := by
    intro t ht
    rcases hR_mem t ⟨ht.1.le, ht.2.le⟩ with ⟨⟨h1, _⟩, hTR⟩
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    rw [← heq, equatorialWitnessTime_one] at hTR
    exact ht.1.ne hTR
  have hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (equatorialWitnessVel (R t)) t := by
    intro t ht
    have hr1 : 1 < R t := hR_gt_one t ht
    have hcont_at : ContinuousAt R t :=
      hR_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hT_der := hasDerivAt_equatorialWitnessTime hr1
    have hv_pos := equatorialWitnessVel_pos hr1
    have hloc : ∀ᶠ τ in 𝓝 t, equatorialWitnessTime (R τ) = τ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
        (hR_mem τ ⟨hτ.1.le, hτ.2.le⟩).2
    simpa [one_div, inv_inv] using
      HasDerivAt.of_local_left_inverse hcont_at hT_der (one_div_ne_zero hv_pos.ne') hloc
  let Φ : ℝ → ℝ := fun t ↦ (1 / 2) * ellipticCubicPrim1 1 (1 / 4) (-1) √(5 / 8) (R t ^ 2)
  have hΦ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt Φ (1 / R t ^ 2) t := by
    intro t ht
    have hr1 : 1 < R t := hR_gt_one t ht
    have hr_pos : 0 < R t := by linarith
    have hu_gt : 1 < R t ^ 2 := by nlinarith
    have hR2_deriv : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * equatorialWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hp1 := (hasDerivAt_ellipticCubicPrim1 hu_gt (by norm_num) (by norm_num)
      equatorialWitness_mod_sq).comp t hR2_deriv
    refine (hp1.const_mul (1 / 2)).congr_deriv ?_
    have hf_eq : scalarFlatPotential 2 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
      rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    have hv_pos := equatorialWitnessVel_pos hr1
    have hprod : (R t ^ 2 - 1) * (R t ^ 2 - 1 / 4) * (R t ^ 2 - -1) =
        (R t ^ 3 * equatorialWitnessVel (R t)) ^ 2 := by
      unfold equatorialWitnessVel
      have hnn : 0 ≤ (1 - 1 / (4 * R t ^ 2)) * scalarFlatPotential 2 1 (R t) :=
        (sqrt_pos.mp hv_pos).le
      rw [mul_pow, sq_sqrt hnn, hf_eq]
      field_simp [hr_pos.ne']
      ring
    have hr3v_pos : 0 < R t ^ 3 * equatorialWitnessVel (R t) := mul_pos (pow_pos hr_pos 3) hv_pos
    rw [hprod, sqrt_sq hr3v_pos.le]
    field_simp [hr_pos.ne', hv_pos.ne']
  -- Smoothness `C²` of `R` and `Φ` on `(0, b)`.
  have hvel_smooth : ContDiffOn ℝ 1 equatorialWitnessVel (Ioi 1) := by
    unfold equatorialWitnessVel
    intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hf_pos : 0 < scalarFlatPotential 2 1 r :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one])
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
    contDiffOn_succ_of_hasDerivAt_Ioo (k := 0) hR_deriv
      (contDiffOn_zero.mpr (hvel_smooth.continuousOn.comp (hR_cont.mono Ioo_subset_Icc_self)
        hR_maps))
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo (k := 1) hR_deriv (hvel_smooth.comp hR_c1 hR_maps)
  have hΦ_c2 : ContDiffOn ℝ 2 Φ (Ioo 0 b) := by
    refine contDiffOn_succ_of_hasDerivAt_Ioo (k := 1) hΦ_deriv ?_
    exact contDiffOn_const.div (hR_c1.pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [hR_gt_one t ht])
  -- Lift `(R, π / 2, Φ, 0)` into `scalarFlatSpace 2 1`.
  have hp₀_dom : mkCoord 2 (π / 2) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by norm_num, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one (by rw [scalarFlatRadius_two_one]; norm_num)⟩
  let p₀ : scalarFlatSpace 2 1 :=
    mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1) (mkCoord 2 (π / 2) 0 0) hp₀_dom
  let γ : ℝ → scalarFlatSpace 2 1 :=
    mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) p₀ R (fun _ ↦ π / 2) Φ (fun _ ↦ 0)
  have hdom_Ioo : ∀ t ∈ Ioo 0 b, mkCoord (R t) (π / 2) (Φ t) 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    intro t ht
    have hr1 := hR_gt_one t ht
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by linarith, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one])⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = mkCoord (R t) (π / 2) (Φ t) 0 :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom_Ioo t ht)
  have hr_eq_R : EqOn (fun τ ↦ coordCurveOf γ τ 0) R (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_zero]
  have hφ_eq_Φ : EqOn (fun τ ↦ coordCurveOf γ τ 2) Φ (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_two]
  have hdr_eq : ∀ t ∈ Ioo 0 b,
      deriv (fun τ ↦ coordCurveOf γ τ 0) t = equatorialWitnessVel (R t) := by
    intro t ht
    rw [(hr_eq_R.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hR_deriv t ht).deriv
  have hdφ_eq : ∀ t ∈ Ioo 0 b, deriv (fun τ ↦ coordCurveOf γ τ 2) t = 1 / R t ^ 2 := by
    intro t ht
    rw [(hφ_eq_Φ.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hΦ_deriv t ht).deriv
  -- Prove `γ` satisfies the reduced geodesic ODEs on `(0, b)`.
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) := by
    rw [scalarFlat_geodesicODE_const_theta_psi_equatorial 2 1
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one])
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three])]
    refine ⟨hR_c2.congr hr_eq_R, hΦ_c2.congr hφ_eq_Φ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only
      have hr1 : 1 < R t := hR_gt_one t ht
      have hr_pos : 0 < R t := by linarith
      have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
        scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one])
      have hv_pos := equatorialWitnessVel_pos hr1
      have hddr_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 0)
          (fun τ ↦ equatorialWitnessVel (R τ)) (Ioo 0 b) := fun τ hτ ↦ hdr_eq τ hτ
      have hddr_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t =
          deriv (fun τ ↦ equatorialWitnessVel (R τ)) t :=
        (hddr_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      -- Compute `2 * v(t) * v'(t)` by differentiating `(equatorialWitnessVel (R τ))²`.
      have hv_diff : DifferentiableAt ℝ (fun τ ↦ equatorialWitnessVel (R τ)) t :=
        ((hvel_smooth.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds hr1)).comp t (hR_deriv t ht).differentiableAt
      have hv_sq_der1 : HasDerivAt (fun τ ↦ equatorialWitnessVel (R τ) ^ 2)
          (2 * equatorialWitnessVel (R t) * deriv (fun τ ↦ equatorialWitnessVel (R τ)) t) t :=
        (hv_diff.hasDerivAt.fun_pow 2).congr_deriv (by ring)
      have hdf_at : HasDerivAt (scalarFlatPotential 2 1)
          (deriv (scalarFlatPotential 2 1) (R t)) (R t) :=
        (hasDerivAt_scalarFlatPotential 2 1 hr_pos.ne').congr_deriv
          (deriv_scalarFlatPotential 2 1 hr_pos.ne').symm
      have hfac_der : HasDerivAt (fun τ ↦ 1 - 1 / (4 * R τ ^ 2))
          (equatorialWitnessVel (R t) / (2 * R t ^ 3)) t := by
        have hden : HasDerivAt (fun τ ↦ 4 * R τ ^ 2)
            (8 * R t * equatorialWitnessVel (R t)) t := by
          have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * equatorialWitnessVel (R t)) t :=
            ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
          exact (hR2.const_mul 4).congr_deriv (by ring)
        refine ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_const t (1 : ℝ)).div hden (by positivity))).congr_deriv ?_
        field_simp [hr_pos.ne']
        ring
      have hv_sq_der2 :
          HasDerivAt (fun τ ↦ (1 - 1 / (4 * R τ ^ 2)) * scalarFlatPotential 2 1 (R τ))
            ((equatorialWitnessVel (R t) / (2 * R t ^ 3)) * scalarFlatPotential 2 1 (R t) +
              (1 - 1 / (4 * R t ^ 2)) *
                (deriv (scalarFlatPotential 2 1) (R t) * equatorialWitnessVel (R t))) t :=
        hfac_der.mul (hdf_at.comp t (hR_deriv t ht))
      have hv_sq_der2' : HasDerivAt (fun τ ↦ equatorialWitnessVel (R τ) ^ 2)
          ((equatorialWitnessVel (R t) / (2 * R t ^ 3)) * scalarFlatPotential 2 1 (R t) +
            (1 - 1 / (4 * R t ^ 2)) *
              (deriv (scalarFlatPotential 2 1) (R t) * equatorialWitnessVel (R t))) t := by
        refine hv_sq_der2.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        dsimp only [equatorialWitnessVel]
        exact sq_sqrt (sqrt_pos.mp (equatorialWitnessVel_pos (hR_gt_one τ hτ))).le
      have hv_eq := hv_sq_der1.unique hv_sq_der2'
      have hv_sq_val : equatorialWitnessVel (R t) ^ 2 =
          (1 - 1 / (4 * R t ^ 2)) * scalarFlatPotential 2 1 (R t) :=
        sq_sqrt (sqrt_pos.mp hv_pos).le
      have hv_deriv_eq : 2 * deriv (fun τ ↦ equatorialWitnessVel (R τ)) t =
          scalarFlatPotential 2 1 (R t) / (2 * R t ^ 3) +
            (1 - 1 / (4 * R t ^ 2)) * deriv (scalarFlatPotential 2 1) (R t) := by
        apply mul_left_cancel₀ hv_pos.ne'
        linear_combination hv_eq
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddr_eq, hdr_eq t ht, hdφ_eq t ht, hrt_eq, hv_sq_val]
      field_simp [hr_pos.ne', hf_pos.ne']
      field_simp [hr_pos.ne'] at hv_deriv_eq
      linarith [hv_deriv_eq]
    · dsimp only
      have hr_pos : 0 < R t := by linarith [hR_gt_one t ht]
      have hddφ_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 2) (fun τ ↦ 1 / R τ ^ 2) (Ioo 0 b) :=
        fun τ hτ ↦ hdφ_eq τ hτ
      have hddφ_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t =
          deriv (fun τ ↦ 1 / R τ ^ 2) t :=
        (hddφ_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * equatorialWitnessVel (R t)) t :=
        ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
      have hinv_der : HasDerivAt (fun τ ↦ 1 / R τ ^ 2)
          (-2 * equatorialWitnessVel (R t) / R t ^ 3) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).div hR2 (pow_ne_zero 2 hr_pos.ne')).congr_deriv ?_
        field_simp [hr_pos.ne']
        ring
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddφ_eq, hinv_der.deriv, hdr_eq t ht, hdφ_eq t ht, hrt_eq]
      field_simp [hr_pos.ne']
      ring
  -- Boundary limits along `𝓝[Ioo 0 b] 0`.
  have hR_lim : Tendsto R (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    have h0 := hR_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto R (𝓝[Icc 0 b] 0) (𝓝 1) := by simpa [hR_zero] using h0.tendsto
    exact ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
      (𝓝 (scalarFlatRadius 2 1)) := by
    rw [scalarFlatRadius_two_one]
    exact hR_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hr_eq_R hτ).symm))
  have hφ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 0) := by
    have hu_tendsto : Tendsto (fun τ ↦ R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝[Ici 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hR_lim.pow 2) ?_
      refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      exact mem_Ici.mpr (by nlinarith [hR_gt_one τ hτ])
    have hp1 := (continuousOn_ellipticCubicPrim1 (by norm_num : (1 / 4 : ℝ) < 1) (-1)
      equatorialWitness_mod_lt_one).continuousWithinAt Set.self_mem_Ici
    have hp1_tend : Tendsto (ellipticCubicPrim1 1 (1 / 4) (-1) √(5 / 8)) (𝓝[Ici 1] 1) (𝓝 0) := by
      simpa [ellipticCubicPrim1_self] using hp1.tendsto
    have hΦ_lim : Tendsto Φ (𝓝[Ioo 0 b] 0) (𝓝 0) := by
      simpa only [Φ, Function.comp_def, mul_zero] using (hp1_tend.comp hu_tendsto).const_mul (1 / 2)
    exact hΦ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hφ_eq_Φ hτ).symm))
  have hdφ_lim : Tendsto (deriv fun τ ↦ coordCurveOf γ τ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    have h1 : Tendsto (fun τ ↦ (1 : ℝ) / R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝 ((1 : ℝ) / 1 ^ 2)) :=
      tendsto_const_nhds.div (hR_lim.pow 2) (by norm_num)
    have h2 : Tendsto (fun τ ↦ 1 / R τ ^ 2) (𝓝[Ioo 0 b] 0) (𝓝 1) := by
      simpa only [one_pow, div_one] using h1
    exact h2.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hdφ_eq τ hτ).symm))
  have hdr_lim : Tendsto
      (fun τ ↦ |deriv (fun s ↦ coordCurveOf γ s 0) τ| /
        √(scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0)
      (𝓝 √(1 ^ 2 - scalarFlatRadius 2 1 ^ 2 * 1 ^ 2 / 4)) := by
    rw [scalarFlatRadius_two_one]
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
    have hv_pos := equatorialWitnessVel_pos hr1
    have hf_pos : 0 < scalarFlatPotential 2 1 (R τ) :=
      scalarFlatPotential_pos (by decide) zero_lt_one (by rwa [scalarFlatRadius_two_one])
    have hfac_nn : 0 ≤ 1 - 1 / (4 * R τ ^ 2) := by
      have : 1 < 4 * R τ ^ 2 := by nlinarith
      exact sub_nonneg.mpr (div_le_one_of_le₀ this.le (by positivity))
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hdr_eq τ hτ, hrt_eq, abs_of_pos hv_pos]
    unfold equatorialWitnessVel
    rw [sqrt_mul hfac_nn, mul_div_cancel_right₀ _ (sqrt_pos.mpr hf_pos).ne']
  refine ⟨b, hb_pos, γ, ?_, one_ne_zero, Or.inl rfl, ⟨le_rfl, hb_pos.le⟩, hγ_geod,
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one],
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_three],
    fun t ht ↦ by rw [one_mul, hdr_eq t ht]; exact equatorialWitnessVel_pos (hR_gt_one t ht),
    hr_lim, hφ_lim, hdφ_lim, hdr_lim⟩
  rw [scalarFlatRadius_two_one]
  norm_num

/-- Non-vacuity witness for `scalarFlat_geodesic_const_r`: there exists a genuine geodesic
`γ : ℝ → scalarFlatSpace 2 1` on `(0, 1)` with constant radial coordinate
`r_c = 2 > scalarFlatRadius 2 1` satisfying every hypothesis of `scalarFlat_geodesic_const_r`. -/
theorem exists_scalarFlat_geodesic_const_r_witness :
    ∃ γ : ℝ → scalarFlatSpace 2 1,
      scalarFlatRadius 2 1 < 2 ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 1) ∧
      ∀ t ∈ Ioo 0 1, coordCurveOf γ t 0 = 2 := by
  have hr_gt : scalarFlatRadius 2 1 < 2 := by rw [scalarFlatRadius_two_one]; norm_num
  have hθ₁ : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  obtain ⟨hdom, hgeod⟩ :=
    isGeodesicCurveOn_const_scalarFlatSpace (by decide) zero_lt_one hr_gt hθ₁ 0 0 isOpen_Ioo
  refine ⟨fun _ ↦ mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1)
    (mkCoord 2 (π / 2) 0 0) hdom, hr_gt, hgeod, fun _ _ ↦ ?_⟩
  rw [coordCurveOf_apply, coe_mkEguchiHansonPoint, mkCoord_zero]

end Papers.arxiv_2305_18621
