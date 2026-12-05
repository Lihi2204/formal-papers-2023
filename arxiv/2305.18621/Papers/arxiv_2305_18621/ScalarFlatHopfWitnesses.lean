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
# Non-Vacuity Geodesic Witness for Scalar-Flat Hopf Fiber Motion (Theorem 3.3.1)

This module constructs a genuine, non-degenerate geodesic trajectory on `scalarFlatSpace 2 1`
(satisfying `TauCeti.Manifold.IsGeodesicCurveOn` over an open interval `(0, b)`) with constant
`(θ, φ) = (π / 2, 0)` and nonzero Hopf angular momentum `ψ₀ = 1` starting from the turning radius
`r₊ = scalarFlatTurningRadius 2 1 1 1 > r₀ = 1`, inhabiting every hypothesis of Theorem 3.3.1
(`scalarFlat_geodesic_const_theta_phi` in `arXiv:2305.18621v1`).

## Source correspondence

* Non-vacuity geodesic witness for Theorem 3.3.1 (`\ref{thm3-3-1}`) of `arXiv:2305.18621v1`.

## Formalization Notes

* Witness satisfies the repaired hypotheses (`r₁ > 0`, `ψ₀ ≠ 0`, `r² f ψ' → ψ₀` without `ε`).
-/

public section

noncomputable section

open Filter Function Manifold Real Set TauCeti TauCeti.Real TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2305_18621

private lemma scalarFlatRadius_two_one'' : scalarFlatRadius 2 1 = 1 := by
  rw [scalarFlatRadius_two]
  have hp4 := ricciFlatRadius_pow_four (B := 1) zero_le_one
  have hpos := ricciFlatRadius_pos (B := 1) zero_lt_one
  have hsq : ricciFlatRadius 1 ^ 2 = 1 := by nlinarith [sq_nonneg (ricciFlatRadius 1 ^ 2 - 1)]
  nlinarith [sq_nonneg (ricciFlatRadius 1 - 1)]

private lemma contDiffOn_succ_of_hasDerivAt_Ioo'' {u u' : ℝ → ℝ} {a b : ℝ} {k : ℕ}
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

private def hopfWitnessRPlus : ℝ := scalarFlatTurningRadius 2 1 1 1

private def hopfWitnessU0 : ℝ := (1 + √65) / 8

private def hopfWitnessU1 : ℝ := (1 - √65) / 8

private def hopfWitnessK : ℝ := √((1 / 2 : ℝ) * (1 - 1 / √65))

private lemma hopfWitnessRPlus_sq : hopfWitnessRPlus ^ 2 = hopfWitnessU0 := by
  unfold hopfWitnessRPlus hopfWitnessU0
  rw [scalarFlatTurningRadius_sq 2 zero_le_one one_ne_zero 1, scalarFlatRadius_two_one'']
  norm_num

private lemma hopfWitnessRPlus_bounds : 1 < hopfWitnessRPlus ∧ hopfWitnessRPlus < 2 := by
  have hpos : 0 < hopfWitnessRPlus :=
    (scalarFlatRadius_pos (by decide) zero_lt_one).trans_le
      (scalarFlatTurningRadius_ge (by decide) zero_lt_one one_ne_zero 1)
  have h65_gt : (8 : ℝ) < √65 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h65_lt : √65 < 9 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : hopfWitnessRPlus ^ 2 = (1 + √65) / 8 := hopfWitnessRPlus_sq
  refine ⟨?_, ?_⟩ <;> nlinarith

private lemma hopfWitness_roots_order :
    hopfWitnessU1 < 0 ∧ (0 : ℝ) < hopfWitnessU0 ∧ 1 < hopfWitnessU0 := by
  have h65_gt : (8 : ℝ) < √65 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold hopfWitnessU0 hopfWitnessU1
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma hopfWitness_mod_sq :
    hopfWitnessK ^ 2 = (0 - hopfWitnessU1) / (hopfWitnessU0 - hopfWitnessU1) := by
  have h65_gt : (8 : ℝ) < √65 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs65 : √65 ≠ 0 := by linarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / √65) := by
    have : 1 / √65 ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  unfold hopfWitnessK hopfWitnessU0 hopfWitnessU1
  rw [sq_sqrt hnn]
  field_simp [hs65]
  ring

private lemma hopfWitness_mod_lt_one : hopfWitnessK ^ 2 < 1 := by
  rw [hopfWitness_mod_sq, div_lt_one
    (sub_pos.mpr (hopfWitness_roots_order.1.trans hopfWitness_roots_order.2.1))]
  linarith [hopfWitness_roots_order.1, hopfWitness_roots_order.2.1]

private def hopfWitnessTime (r : ℝ) : ℝ :=
  (1 / 2) * ellipticCubicPrim2 hopfWitnessU0 0 hopfWitnessU1 hopfWitnessK (r ^ 2)

private def hopfWitnessVel (r : ℝ) : ℝ :=
  √(scalarFlatPotential 2 1 r - 1 / (4 * r ^ 2))

private lemma hopfWitnessTime_rPlus : hopfWitnessTime hopfWitnessRPlus = 0 := by
  unfold hopfWitnessTime
  rw [hopfWitnessRPlus_sq, ellipticCubicPrim2_self, mul_zero]

private lemma continuousOn_hopfWitnessTime :
    ContinuousOn hopfWitnessTime (Ici hopfWitnessRPlus) := by
  unfold hopfWitnessTime
  refine continuousOn_const.mul ?_
  refine (continuousOn_ellipticCubicPrim2 hopfWitness_roots_order.2.1 hopfWitnessU1
    hopfWitness_mod_lt_one).comp (continuous_id.pow 2).continuousOn fun r hr ↦ ?_
  rw [mem_Ici, ← hopfWitnessRPlus_sq]
  exact pow_le_pow_left₀ (by linarith [hopfWitnessRPlus_bounds.1]) (mem_Ici.mp hr) 2

private lemma hopfWitness_poly_eq (r : ℝ) :
    (r ^ 2 - hopfWitnessU0) * (r ^ 2 - 0) * (r ^ 2 - hopfWitnessU1) =
      r ^ 6 - r ^ 4 / 4 - r ^ 2 := by
  have hsum : hopfWitnessU0 + hopfWitnessU1 = 1 / 4 := by
    unfold hopfWitnessU0 hopfWitnessU1; ring
  have hprod : hopfWitnessU0 * hopfWitnessU1 = -1 := by
    have hsq : √65 ^ 2 = 65 := sq_sqrt (by norm_num)
    unfold hopfWitnessU0 hopfWitnessU1
    calc
      (1 + √65) / 8 * ((1 - √65) / 8) = (1 - √65 ^ 2) / 64 := by ring
      _ = -1 := by rw [hsq]; norm_num
  calc
    (r ^ 2 - hopfWitnessU0) * (r ^ 2 - 0) * (r ^ 2 - hopfWitnessU1)
      = ((r ^ 2) ^ 2 - (hopfWitnessU0 + hopfWitnessU1) * r ^ 2 +
          hopfWitnessU0 * hopfWitnessU1) * r ^ 2 := by ring
    _ = ((r ^ 2) ^ 2 - (1 / 4) * r ^ 2 + (-1)) * r ^ 2 := by rw [hsum, hprod]
    _ = r ^ 6 - r ^ 4 / 4 - r ^ 2 := by ring

private lemma hopfWitnessVel_pos {r : ℝ} (hr : hopfWitnessRPlus < r) : 0 < hopfWitnessVel r := by
  have hr_pos : 0 < r := by linarith [hopfWitnessRPlus_bounds.1]
  have hu_gt : hopfWitnessU0 < r ^ 2 := by
    rw [← hopfWitnessRPlus_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (by linarith [hopfWitnessRPlus_bounds.1]), abs_of_pos hr_pos]; exact hr)
  have hpoly_pos : 0 < (r ^ 2 - hopfWitnessU0) * (r ^ 2 - 0) * (r ^ 2 - hopfWitnessU1) :=
    mul_pos (mul_pos (sub_pos.mpr hu_gt) (by rw [sub_zero]; positivity))
      (sub_pos.mpr (hopfWitness_roots_order.1.trans (sq_pos_of_pos hr_pos)))
  rw [hopfWitness_poly_eq] at hpoly_pos
  have hf_eq : scalarFlatPotential 2 1 r - 1 / (4 * r ^ 2) =
      (r ^ 6 - r ^ 4 / 4 - r ^ 2) / r ^ 6 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    field_simp [hr_pos.ne']
    ring
  unfold hopfWitnessVel
  rw [hf_eq]
  exact sqrt_pos.mpr (div_pos hpoly_pos (pow_pos hr_pos 6))

private lemma hasDerivAt_hopfWitnessTime {r : ℝ} (hr : hopfWitnessRPlus < r) :
    HasDerivAt hopfWitnessTime (1 / hopfWitnessVel r) r := by
  have hr_pos : 0 < r := by linarith [hopfWitnessRPlus_bounds.1]
  have hu_gt : hopfWitnessU0 < r ^ 2 := by
    rw [← hopfWitnessRPlus_sq]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (by linarith [hopfWitnessRPlus_bounds.1]), abs_of_pos hr_pos]; exact hr)
  have hr2_deriv : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hp := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
    (hasDerivAt_ellipticCubicPrim2 hu_gt hopfWitness_roots_order.2.1 hopfWitness_roots_order.1
      hopfWitness_mod_sq) hr2_deriv
  refine (hp.const_mul (1 / 2)).congr_deriv ?_
  have hf_eq : scalarFlatPotential 2 1 r - 1 / (4 * r ^ 2) =
      (r ^ 6 - r ^ 4 / 4 - r ^ 2) / r ^ 6 := by
    rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
    field_simp [hr_pos.ne']
    ring
  have hv_pos := hopfWitnessVel_pos hr
  have hprod : (r ^ 2 - hopfWitnessU0) * (r ^ 2 - 0) * (r ^ 2 - hopfWitnessU1) =
      (r ^ 3 * hopfWitnessVel r) ^ 2 := by
    rw [hopfWitness_poly_eq]
    unfold hopfWitnessVel
    have hnn : 0 ≤ scalarFlatPotential 2 1 r - 1 / (4 * r ^ 2) := (sqrt_pos.mp hv_pos).le
    rw [mul_pow, sq_sqrt hnn, hf_eq]
    field_simp [hr_pos.ne']
  have hr3v_pos : 0 < r ^ 3 * hopfWitnessVel r := mul_pos (pow_pos hr_pos 3) hv_pos
  rw [hprod, sqrt_sq hr3v_pos.le]
  field_simp [hr_pos.ne', hv_pos.ne']

private lemma strictMonoOn_hopfWitnessTime :
    StrictMonoOn hopfWitnessTime (Ici hopfWitnessRPlus) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici hopfWitnessRPlus)
    continuousOn_hopfWitnessTime fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_hopfWitnessTime hr).deriv]
  exact one_div_pos.mpr (hopfWitnessVel_pos hr)

/-- Non-vacuity witness for `scalarFlat_geodesic_const_theta_phi`: there exist `b > 0` and a
genuine geodesic `γ : ℝ → scalarFlatSpace 2 1` on `(0, b)` with constant `(θ, φ) = (π / 2, 0)`,
nonzero Hopf momentum `ψ₀ = 1`, `r₁ = 1`, `ε = 1`, and boundary time `t₁ = 0` at
`r₊ = scalarFlatTurningRadius 2 1 1 1` satisfying every hypothesis of
`scalarFlat_geodesic_const_theta_phi`. -/
theorem exists_scalarFlat_geodesic_const_theta_phi_witness :
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ → scalarFlatSpace 2 1,
      (0 : ℝ) < 1 ∧
      (1 : ℝ) ≠ 0 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (0 : ℝ) ∈ Icc 0 b ∧
      TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 1 = π / 2) ∧
      (∀ t ∈ Ioo 0 b, coordCurveOf γ t 2 = 0) ∧
      (∀ t ∈ Ioo 0 b, 0 < 1 * deriv (fun τ ↦ coordCurveOf γ τ 0) t) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
        (𝓝 (scalarFlatTurningRadius 2 1 1 1)) ∧
      Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) ∧
      Tendsto
        (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential 2 1 (coordCurveOf γ τ 0) *
          deriv (fun s ↦ coordCurveOf γ s 3) τ)
        (𝓝[Ioo 0 b] 0) (𝓝 1) ∧
      Tendsto
        (fun τ ↦ deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 /
            scalarFlatPotential 2 1 (coordCurveOf γ τ 0) +
          1 ^ 2 / (4 * coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
        (𝓝[Ioo 0 b] 0) (𝓝 (1 ^ 2)) := by
  let b : ℝ := hopfWitnessTime 2
  have hrp_lt2 : hopfWitnessRPlus < 2 := hopfWitnessRPlus_bounds.2
  have hrp_gt1 : 1 < hopfWitnessRPlus := hopfWitnessRPlus_bounds.1
  have hb_pos : 0 < b := by
    rw [← hopfWitnessTime_rPlus]
    exact strictMonoOn_hopfWitnessTime Set.self_mem_Ici (mem_Ici.mpr hrp_lt2.le) hrp_lt2
  have hT_cont_Icc : ContinuousOn hopfWitnessTime (Icc hopfWitnessRPlus 2) :=
    continuousOn_hopfWitnessTime.mono Icc_subset_Ici_self
  have hT_strict_Icc : StrictMonoOn hopfWitnessTime (Icc hopfWitnessRPlus 2) :=
    strictMonoOn_hopfWitnessTime.mono Icc_subset_Ici_self
  have himg : hopfWitnessTime '' Icc hopfWitnessRPlus 2 = Icc 0 b := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨hopfWitnessTime_rPlus ▸ hT_strict_Icc.monotoneOn ⟨le_rfl, hrp_lt2.le⟩ hr hr.1,
        hT_strict_Icc.monotoneOn hr ⟨hrp_lt2.le, le_rfl⟩ hr.2⟩
    · simpa [hopfWitnessTime_rPlus] using intermediate_value_Icc hrp_lt2.le hT_cont_Icc
  let R : ℝ → ℝ := invFunOn hopfWitnessTime (Icc hopfWitnessRPlus 2)
  have hR_cont : ContinuousOn R (Icc 0 b) := by
    rw [← himg]
    exact hT_cont_Icc.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
      hT_strict_Icc.injOn (by simp)
  have hR_mem : ∀ t ∈ Icc 0 b, R t ∈ Icc hopfWitnessRPlus 2 ∧ hopfWitnessTime (R t) = t := by
    intro t ht
    have hy : t ∈ hopfWitnessTime '' Icc hopfWitnessRPlus 2 := himg.symm ▸ ht
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hR_zero : R 0 = hopfWitnessRPlus := by
    have h := hT_strict_Icc.injOn.leftInvOn_invFunOn
      (⟨le_rfl, hrp_lt2.le⟩ : hopfWitnessRPlus ∈ Icc hopfWitnessRPlus 2)
    rwa [hopfWitnessTime_rPlus] at h
  have hR_gt_rp : ∀ t ∈ Ioo 0 b, hopfWitnessRPlus < R t := by
    intro t ht
    rcases hR_mem t ⟨ht.1.le, ht.2.le⟩ with ⟨⟨h1, _⟩, hTR⟩
    refine lt_of_le_of_ne h1 fun heq ↦ ?_
    rw [← heq, hopfWitnessTime_rPlus] at hTR
    exact ht.1.ne hTR
  have hR_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt R (hopfWitnessVel (R t)) t := by
    intro t ht
    have hrp := hR_gt_rp t ht
    have hcont_at : ContinuousAt R t :=
      hR_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hT_der := hasDerivAt_hopfWitnessTime hrp
    have hv_pos := hopfWitnessVel_pos hrp
    have hloc : ∀ᶠ τ in 𝓝 t, hopfWitnessTime (R τ) = τ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
        (hR_mem τ ⟨hτ.1.le, hτ.2.le⟩).2
    simpa [one_div, inv_inv] using
      HasDerivAt.of_local_left_inverse hcont_at hT_der (one_div_ne_zero hv_pos.ne') hloc
  let Ψ : ℝ → ℝ := fun t ↦
    (1 / 2) *
      ellipticCubicPrimSqBilinear hopfWitnessU0 0 hopfWitnessU1 1 (-1) hopfWitnessK (R t ^ 2)
  have hΨ_deriv : ∀ t ∈ Ioo 0 b,
      HasDerivAt Ψ (1 / (R t ^ 2 * scalarFlatPotential 2 1 (R t))) t := by
    intro t ht
    have hrp := hR_gt_rp t ht
    have hr_pos : 0 < R t := by linarith
    have hu_gt : hopfWitnessU0 < R t ^ 2 := by
      rw [← hopfWitnessRPlus_sq]
      exact sq_lt_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos hr_pos]; exact hrp)
    have hR2_deriv : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * hopfWitnessVel (R t)) t :=
      ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
    have hp := (hasDerivAt_ellipticCubicPrimSqBilinear (a₅ := -1) hu_gt
      hopfWitness_roots_order.2.1 hopfWitness_roots_order.1 hopfWitness_roots_order.2.2
      (by norm_num) one_ne_zero (by norm_num) hopfWitness_mod_sq).comp t hR2_deriv
    refine (hp.const_mul (1 / 2)).congr_deriv ?_
    have hf_eq : scalarFlatPotential 2 1 (R t) = (R t ^ 4 - 1) / R t ^ 4 := by
      rw [ricciFlatPotential_eq_scalarFlatPotential, ricciFlatPotential_def]
      field_simp [hr_pos.ne']
    have hv_pos := hopfWitnessVel_pos hrp
    have hprod : (R t ^ 2 - hopfWitnessU0) * (R t ^ 2 - 0) * (R t ^ 2 - hopfWitnessU1) =
        (R t ^ 3 * hopfWitnessVel (R t)) ^ 2 := by
      rw [hopfWitness_poly_eq]
      unfold hopfWitnessVel
      have hnn : 0 ≤ scalarFlatPotential 2 1 (R t) - 1 / (4 * R t ^ 2) := (sqrt_pos.mp hv_pos).le
      have hf2 : scalarFlatPotential 2 1 (R t) - 1 / (4 * R t ^ 2) =
          (R t ^ 6 - R t ^ 4 / 4 - R t ^ 2) / R t ^ 6 := by
        rw [hf_eq]; field_simp [hr_pos.ne']; ring
      rw [mul_pow, sq_sqrt hnn, hf2]
      field_simp [hr_pos.ne']
    have hr3v_pos : 0 < R t ^ 3 * hopfWitnessVel (R t) := mul_pos (pow_pos hr_pos 3) hv_pos
    have h4ne : R t ^ 2 - 1 ≠ 0 := by nlinarith
    have h5ne : R t ^ 2 - -1 ≠ 0 := by rw [sub_neg_eq_add]; positivity
    have hr1 : 1 < R t := hopfWitnessRPlus_bounds.1.trans hrp
    have h4pne : R t ^ 4 - 1 ≠ 0 := by
      have : 1 < R t ^ 4 := one_lt_pow₀ hr1 (by decide)
      linarith
    rw [hprod, sqrt_sq hr3v_pos.le, hf_eq]
    field_simp [hr_pos.ne', hv_pos.ne', h4ne, h5ne, h4pne]
    ring
  have hvel_smooth : ContDiffOn ℝ 1 hopfWitnessVel (Ioi hopfWitnessRPlus) := by
    unfold hopfWitnessVel
    intro r hr
    have hr_pos : 0 < r := by linarith [mem_Ioi.mp hr]
    have hv_pos := hopfWitnessVel_pos (mem_Ioi.mp hr)
    have h1 : ContDiffAt ℝ 1 (scalarFlatPotential 2 1) r :=
      ((contDiffOn_scalarFlatPotential 2 1).contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).of_le
        (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun x : ℝ ↦ 1 / (4 * x ^ 2)) r :=
      contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by positivity)
    exact ((@contDiffAt_sqrt _ 1 (sqrt_pos.mp hv_pos).ne').comp r (h1.sub h2)).contDiffWithinAt
  have hR_maps : MapsTo R (Ioo 0 b) (Ioi hopfWitnessRPlus) := fun t ht ↦ hR_gt_rp t ht
  have hR_c1 : ContDiffOn ℝ 1 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo'' (k := 0) hR_deriv
      (contDiffOn_zero.mpr (hvel_smooth.continuousOn.comp (hR_cont.mono Ioo_subset_Icc_self)
        hR_maps))
  have hR_c2 : ContDiffOn ℝ 2 R (Ioo 0 b) :=
    contDiffOn_succ_of_hasDerivAt_Ioo'' (k := 1) hR_deriv (hvel_smooth.comp hR_c1 hR_maps)
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ (Ioo 0 b) := by
    refine contDiffOn_succ_of_hasDerivAt_Ioo'' (k := 1) hΨ_deriv ?_
    have hf_c1 : ContDiffOn ℝ 1 (fun t ↦ scalarFlatPotential 2 1 (R t)) (Ioo 0 b) :=
      ((contDiffOn_scalarFlatPotential 2 1).of_le (by norm_num)).comp hR_c1
        fun t ht ↦ mem_Ioi.mpr (by linarith [hopfWitnessRPlus_bounds.1, hR_gt_rp t ht])
    refine contDiffOn_const.div ((hR_c1.pow 2).mul hf_c1) fun t ht ↦ ?_
    have hrp := hR_gt_rp t ht
    have hr_pos : 0 < R t := by linarith [hopfWitnessRPlus_bounds.1]
    have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
      scalarFlatPotential_pos (by decide) zero_lt_one
        (by rw [scalarFlatRadius_two_one'']; linarith)
    exact mul_ne_zero (pow_ne_zero 2 hr_pos.ne') hf_pos.ne'
  have hp₀_dom : mkCoord 2 (π / 2) 0 0 ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by norm_num, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one
        (by rw [scalarFlatRadius_two_one'']; norm_num)⟩
  let p₀ : scalarFlatSpace 2 1 :=
    mkEguchiHansonPoint (contDiffOn_scalarFlatPotential 2 1) (mkCoord 2 (π / 2) 0 0) hp₀_dom
  let γ : ℝ → scalarFlatSpace 2 1 :=
    mkEguchiHansonCurve (contDiffOn_scalarFlatPotential 2 1) p₀ R (fun _ ↦ π / 2) (fun _ ↦ 0) Ψ
  have hdom_Ioo : ∀ t ∈ Ioo 0 b, mkCoord (R t) (π / 2) 0 (Ψ t) ∈
      EguchiHansonDomain (scalarFlatPotential 2 1)
        (contDiffOn_scalarFlatPotential 2 1).continuousOn := by
    intro t ht
    have hrp := hR_gt_rp t ht
    rw [mem_eguchiHansonDomain_iff, mkCoord_zero, mkCoord_one]
    exact ⟨by linarith, by positivity, by linarith [pi_pos],
      scalarFlatPotential_pos (by decide) zero_lt_one
        (by rw [scalarFlatRadius_two_one'']; linarith)⟩
  have hcoord_eq : ∀ t ∈ Ioo 0 b, coordCurveOf γ t = mkCoord (R t) (π / 2) 0 (Ψ t) :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve _ p₀ (hdom_Ioo t ht)
  have hr_eq_R : EqOn (fun τ ↦ coordCurveOf γ τ 0) R (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_zero]
  have hψ_eq_Ψ : EqOn (fun τ ↦ coordCurveOf γ τ 3) Ψ (Ioo 0 b) := fun t ht ↦ by
    dsimp only; rw [hcoord_eq t ht, mkCoord_three]
  have hdr_eq : ∀ t ∈ Ioo 0 b,
      deriv (fun τ ↦ coordCurveOf γ τ 0) t = hopfWitnessVel (R t) := by
    intro t ht
    rw [(hr_eq_R.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hR_deriv t ht).deriv
  have hdψ_eq : ∀ t ∈ Ioo 0 b,
      deriv (fun τ ↦ coordCurveOf γ τ 3) t = 1 / (R t ^ 2 * scalarFlatPotential 2 1 (R t)) := by
    intro t ht
    rw [(hψ_eq_Ψ.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq]
    exact (hΨ_deriv t ht).deriv
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo 0 b) := by
    rw [scalarFlat_geodesicODE_const_theta_phi 2 1
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one])
      (fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two])]
    refine ⟨hR_c2.congr hr_eq_R, hΨ_c2.congr hψ_eq_Ψ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only
      have hrp := hR_gt_rp t ht
      have hr_pos : 0 < R t := by linarith
      have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
        scalarFlatPotential_pos (by decide) zero_lt_one
          (by rw [scalarFlatRadius_two_one'']; linarith)
      have hv_pos := hopfWitnessVel_pos hrp
      have hddr_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 0)
          (fun τ ↦ hopfWitnessVel (R τ)) (Ioo 0 b) := fun τ hτ ↦ hdr_eq τ hτ
      have hddr_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t =
          deriv (fun τ ↦ hopfWitnessVel (R τ)) t :=
        (hddr_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      have hv_diff : DifferentiableAt ℝ (fun τ ↦ hopfWitnessVel (R τ)) t :=
        ((hvel_smooth.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds hrp)).comp t (hR_deriv t ht).differentiableAt
      have hv_sq_der1 : HasDerivAt (fun τ ↦ hopfWitnessVel (R τ) ^ 2)
          (2 * hopfWitnessVel (R t) * deriv (fun τ ↦ hopfWitnessVel (R τ)) t) t :=
        (hv_diff.hasDerivAt.fun_pow 2).congr_deriv (by ring)
      have hdf_at : HasDerivAt (scalarFlatPotential 2 1)
          (deriv (scalarFlatPotential 2 1) (R t)) (R t) :=
        (hasDerivAt_scalarFlatPotential 2 1 hr_pos.ne').congr_deriv
          (deriv_scalarFlatPotential 2 1 hr_pos.ne').symm
      have hinv_der : HasDerivAt (fun τ ↦ 1 / (4 * R τ ^ 2))
          (-hopfWitnessVel (R t) / (2 * R t ^ 3)) t := by
        have hden : HasDerivAt (fun τ ↦ 4 * R τ ^ 2) (8 * R t * hopfWitnessVel (R t)) t := by
          have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * hopfWitnessVel (R t)) t :=
            ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
          exact (hR2.const_mul 4).congr_deriv (by ring)
        refine ((hasDerivAt_const t (1 : ℝ)).div hden (by positivity)).congr_deriv ?_
        field_simp [hr_pos.ne']
        ring
      have hv_sq_der2' : HasDerivAt (fun τ ↦ hopfWitnessVel (R τ) ^ 2)
          (deriv (scalarFlatPotential 2 1) (R t) * hopfWitnessVel (R t) -
            (-hopfWitnessVel (R t) / (2 * R t ^ 3))) t := by
        refine ((hdf_at.comp t (hR_deriv t ht)).sub hinv_der).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        dsimp only [hopfWitnessVel]
        exact sq_sqrt (sqrt_pos.mp (hopfWitnessVel_pos (hR_gt_rp τ hτ))).le
      have hv_eq := hv_sq_der1.unique hv_sq_der2'
      have hv_sq_val : hopfWitnessVel (R t) ^ 2 =
          scalarFlatPotential 2 1 (R t) - 1 / (4 * R t ^ 2) :=
        sq_sqrt (sqrt_pos.mp hv_pos).le
      have hv_deriv_eq : 2 * deriv (fun τ ↦ hopfWitnessVel (R τ)) t =
          deriv (scalarFlatPotential 2 1) (R t) + 1 / (2 * R t ^ 3) := by
        apply mul_left_cancel₀ hv_pos.ne'
        linear_combination hv_eq
      have hv_deriv_eq' : deriv (fun τ ↦ hopfWitnessVel (R τ)) t =
          (deriv (scalarFlatPotential 2 1) (R t) + 1 / (2 * R t ^ 3)) / 2 := by
        linarith
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddr_eq, hdr_eq t ht, hdψ_eq t ht, hrt_eq, hv_sq_val, hv_deriv_eq']
      field_simp [hr_pos.ne', hf_pos.ne']
      ring
    · dsimp only
      have hrp := hR_gt_rp t ht
      have hr_pos : 0 < R t := by linarith
      have hf_pos : 0 < scalarFlatPotential 2 1 (R t) :=
        scalarFlatPotential_pos (by decide) zero_lt_one
          (by rw [scalarFlatRadius_two_one'']; linarith)
      have hddψ_ev : EqOn (deriv fun τ ↦ coordCurveOf γ τ 3)
          (fun τ ↦ 1 / (R τ ^ 2 * scalarFlatPotential 2 1 (R τ))) (Ioo 0 b) :=
        fun τ hτ ↦ hdψ_eq τ hτ
      have hddψ_eq : deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t =
          deriv (fun τ ↦ 1 / (R τ ^ 2 * scalarFlatPotential 2 1 (R τ))) t :=
        (hddψ_ev.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      have hdf_at : HasDerivAt (scalarFlatPotential 2 1)
          (deriv (scalarFlatPotential 2 1) (R t)) (R t) :=
        (hasDerivAt_scalarFlatPotential 2 1 hr_pos.ne').congr_deriv
          (deriv_scalarFlatPotential 2 1 hr_pos.ne').symm
      have hR2 : HasDerivAt (fun τ ↦ R τ ^ 2) (2 * R t * hopfWitnessVel (R t)) t :=
        ((hR_deriv t ht).fun_pow 2).congr_deriv (by ring)
      have hden_der : HasDerivAt (fun τ ↦ R τ ^ 2 * scalarFlatPotential 2 1 (R τ))
          ((2 * R t * scalarFlatPotential 2 1 (R t) +
            R t ^ 2 * deriv (scalarFlatPotential 2 1) (R t)) * hopfWitnessVel (R t)) t := by
        refine (hR2.mul (hdf_at.comp t (hR_deriv t ht))).congr_deriv ?_
        dsimp only [Function.comp_def]
        ring
      have hinv_der : HasDerivAt (fun τ ↦ 1 / (R τ ^ 2 * scalarFlatPotential 2 1 (R τ)))
          (-((2 * R t * scalarFlatPotential 2 1 (R t) +
            R t ^ 2 * deriv (scalarFlatPotential 2 1) (R t)) * hopfWitnessVel (R t)) /
            (R t ^ 2 * scalarFlatPotential 2 1 (R t)) ^ 2) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).div hden_der (by positivity)).congr_deriv ?_
        ring
      have hrt_eq : coordCurveOf γ t 0 = R t := hr_eq_R ht
      rw [hddψ_eq, hinv_der.deriv, hdr_eq t ht, hdψ_eq t ht, hrt_eq]
      field_simp [hr_pos.ne', hf_pos.ne']
      ring
  have hR_lim : Tendsto R (𝓝[Ioo 0 b] 0) (𝓝 hopfWitnessRPlus) := by
    have h0 := hR_cont.continuousWithinAt (⟨le_rfl, hb_pos.le⟩ : (0 : ℝ) ∈ Icc 0 b)
    have ht0 : Tendsto R (𝓝[Icc 0 b] 0) (𝓝 hopfWitnessRPlus) := by simpa [hR_zero] using h0.tendsto
    exact ht0.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hr_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 0) (𝓝[Ioo 0 b] 0)
      (𝓝 (scalarFlatTurningRadius 2 1 1 1)) :=
    hR_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hr_eq_R hτ).symm))
  have hψ_lim : Tendsto (fun τ ↦ coordCurveOf γ τ 3) (𝓝[Ioo 0 b] 0) (𝓝 0) := by
    have hu_tendsto : Tendsto (fun τ ↦ R τ ^ 2) (𝓝[Ioo 0 b] 0)
        (𝓝[Ici hopfWitnessU0] hopfWitnessU0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [hopfWitnessRPlus_sq] using hR_lim.pow 2) ?_
      refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_)
      rw [mem_Ici, ← hopfWitnessRPlus_sq]
      exact pow_le_pow_left₀ (by linarith) (hR_gt_rp τ hτ).le 2
    have hp := (continuousOn_ellipticCubicPrimSqBilinear (a₅ := -1) hopfWitness_roots_order.2.1
      (hopfWitness_roots_order.1.trans hopfWitness_roots_order.2.1) hopfWitness_roots_order.2.2
      (by norm_num) one_ne_zero (by norm_num) hopfWitness_mod_lt_one).continuousWithinAt
      Set.self_mem_Ici
    have hp_tend : Tendsto
        (ellipticCubicPrimSqBilinear hopfWitnessU0 0 hopfWitnessU1 1 (-1) hopfWitnessK)
        (𝓝[Ici hopfWitnessU0] hopfWitnessU0) (𝓝 0) := by
      simpa [ellipticCubicPrimSqBilinear_self] using hp.tendsto
    have hΨ_lim : Tendsto Ψ (𝓝[Ioo 0 b] 0) (𝓝 0) := by
      simpa only [Ψ, Function.comp_def, mul_zero] using (hp_tend.comp hu_tendsto).const_mul (1 / 2)
    exact hΨ_lim.congr' (eventuallyEq_nhdsWithin_iff.mpr
      (Eventually.of_forall fun τ hτ ↦ (hψ_eq_Ψ hτ).symm))
  have hdψ_lim : Tendsto
      (fun τ ↦ coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential 2 1 (coordCurveOf γ τ 0) *
        deriv (fun s ↦ coordCurveOf γ s 3) τ)
      (𝓝[Ioo 0 b] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hrp := hR_gt_rp τ hτ
    have hr_pos : 0 < R τ := by linarith
    have hf_pos : 0 < scalarFlatPotential 2 1 (R τ) :=
      scalarFlatPotential_pos (by decide) zero_lt_one
        (by rw [scalarFlatRadius_two_one'']; linarith)
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hrt_eq, hdψ_eq τ hτ]
    field_simp [hr_pos.ne', hf_pos.ne']
  have hdr_lim : Tendsto
      (fun τ ↦ deriv (fun s ↦ coordCurveOf γ s 0) τ ^ 2 /
          scalarFlatPotential 2 1 (coordCurveOf γ τ 0) +
        1 ^ 2 / (4 * coordCurveOf γ τ 0 ^ 2 * scalarFlatPotential 2 1 (coordCurveOf γ τ 0)))
      (𝓝[Ioo 0 b] 0) (𝓝 (1 ^ 2)) := by
    refine tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ ?_))
    dsimp only
    have hrp := hR_gt_rp τ hτ
    have hr_pos : 0 < R τ := by linarith
    have hf_pos : 0 < scalarFlatPotential 2 1 (R τ) :=
      scalarFlatPotential_pos (by decide) zero_lt_one
        (by rw [scalarFlatRadius_two_one'']; linarith)
    have hv_pos := hopfWitnessVel_pos hrp
    have hv_sq : hopfWitnessVel (R τ) ^ 2 =
        scalarFlatPotential 2 1 (R τ) - 1 / (4 * R τ ^ 2) :=
      sq_sqrt (sqrt_pos.mp hv_pos).le
    have hrt_eq : coordCurveOf γ τ 0 = R τ := hr_eq_R hτ
    rw [hdr_eq τ hτ, hrt_eq, hv_sq]
    field_simp [hr_pos.ne', hf_pos.ne']
    ring
  exact ⟨b, hb_pos, γ, zero_lt_one, one_ne_zero, Or.inl rfl, ⟨le_rfl, hb_pos.le⟩, hγ_geod,
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_one],
    fun t ht ↦ by rw [hcoord_eq t ht, mkCoord_two],
    fun t ht ↦ by rw [one_mul, hdr_eq t ht]; exact hopfWitnessVel_pos (hR_gt_rp t ht),
    hr_lim, hψ_lim, hdψ_lim, hdr_lim⟩

end Papers.arxiv_2305_18621
