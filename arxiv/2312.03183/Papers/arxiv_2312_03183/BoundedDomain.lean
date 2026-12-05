module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03183.CurvilinearFrames
public import Papers.arxiv_2312_03183.LocalMaxwellian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.LinearCombination

/-!
# Axisymmetric Enskog Flows in Bounded Domains with Impermeable Walls

This module formalizes Section 4.2 (`\label{sec:bdd}`, lines 705–945) of Shigeru Takata and Aoto
Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the Enskog
equation* (`arXiv:2312.03183`, `Note20231128.tex`), analyzing local Maxwellian solutions of the
modified Enskog equation in bounded domains with impermeable walls ($\bm{v} \cdot \bm{n} = 0$) for
circular cylinders (Case 1) and spheres (Case 2).

## Main declarations

* `cylinderDomain`, `isImpermeable_cylinder_wall`, `cylinder_axisymmetric_system_iff`,
  `cylinder_omega_deriv_zero`, `cylinder_not_radially_uniform`, `cylinder_subcase_1b`,
  `cylinder_subcase_1c`: circular cylinder domain, `\eqref{eq:tube1}`–`\eqref{eq:tube4}`, and
  Subcases 1a–1c (`\eqref{eq:bff_tube}`).
* `sphereBallDomain`, `isImpermeable_sphere_wall_iff`, `uz_eq_zero_of_isImpermeable_sphere_wall`,
  `partitionPhi_sphereBallDomain_pos`, `modifiedPairCorr_sphereBallDomain_pos`,
  `gradVec_axisymmetric_sph`, `sphere_axisymmetric_system_iff`, `sphere_omega_deriv_zero`,
  `sphere_reduced_system`, `sphere_not_radially_uniform`, `sphere_subcase_2b`: spherical domain,
  `\eqref{eq:sp1}`–`\eqref{eq:sp4}`, `\eqref{eq:sp1a}`–`\eqref{eq:sp2a}`, and Subcases 2a–2b.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - `\label{sec:bdd}` Case 1, `\label{eq:tube1}`–`\label{eq:tube4}`, `\label{eq:bff_tube}`
    (lines 706–818): `cylinderDomain`, `isImpermeable_cylinder_wall`,
    `cylinder_axisymmetric_system_iff`, `cylinder_omega_deriv_zero`,
    `cylinder_not_radially_uniform`, `cylinder_subcase_1b`, `cylinder_subcase_1c`.
  - `\label{sec:bdd}` Case 2, `\label{eq:sp1}`–`\label{eq:sp4}`,
    `\label{eq:sp1a}`–`\label{eq:sp2a}` (lines 820–945): `sphereBallDomain`,
    `partitionPhi_sphereBallDomain_pos`, `modifiedPairCorr_sphereBallDomain_pos`,
    `isImpermeable_sphere_wall_iff`, `uz_eq_zero_of_isImpermeable_sphere_wall`,
    `gradVec_axisymmetric_sph`, `sphere_axisymmetric_system_iff`, `sphere_omega_deriv_zero`,
    `sphere_reduced_system`, `sphere_not_radially_uniform`, `sphere_subcase_2b`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

/-! ### Shared boundary-cap integrability, projection, and reflection helpers -/

private lemma domainCorr_congr_mem {D : Set Vec3} {g₂ : Vec3 → Vec3 → ℝ} {X Y₁ Y₂ : Vec3}
    (hmem : Y₁ ∈ D ↔ Y₂ ∈ D) (hg₂ : g₂ X Y₁ = g₂ X Y₂) :
    domainCorr D g₂ X Y₁ = domainCorr D g₂ X Y₂ := by
  rw [domainCorr_def, domainCorr_def, hg₂]; by_cases hY : Y₂ ∈ D
  · rw [domainIndicator_of_mem (hmem.mpr hY), domainIndicator_of_mem hY]
  · rw [domainIndicator_of_notMem (fun h ↦ hY (hmem.mp h)), domainIndicator_of_notMem hY]

private lemma neg_integral_sphereMeasure_domainCorr_pos {D : Set Vec3} (hDc : IsClosed D)
    {X : Vec3} (hX : X ∈ D) (σ : ℝ) (e : Vec3) {ρ : Vec3 → ℝ} (hρ_cont : ContinuousOn ρ D)
    (hρ_pos : ∀ Y ∈ D, 0 < ρ Y) {g₂ : Vec3 → Vec3 → ℝ} (hg₂_cont : ContinuousOn (g₂ X) D)
    (hg₂_pos : ∀ Y ∈ D, 0 < g₂ X Y)
    (h_nonpos : ∀ α : Metric.sphere (0 : Vec3) 1, X + σ • α.1 ∈ D → ⟪α.1, e⟫ ≤ 0)
    {U : Set (Metric.sphere (0 : Vec3) 1)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hU_sub : ∀ α ∈ U, X + σ • α.1 ∈ D ∧ ⟪α.1, e⟫ < 0) :
    0 < -∫ α, ⟪α.1, e⟫ * (ρ (X + σ • α.1) * domainCorr D g₂ X (X + σ • α.1)) ∂sphereMeasure := by
  let S_D : Set (Metric.sphere (0 : Vec3) 1) := {α | X + σ • α.1 ∈ D}
  have hshift : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ X + σ • α.1) := by fun_prop
  have hSD : IsClosed S_D := hDc.preimage hshift
  let h : Metric.sphere (0 : Vec3) 1 → ℝ := fun α ↦ -⟪α.1, e⟫ * ρ (X + σ • α.1) * g₂ X (X + σ • α.1)
  have hh_cont : ContinuousOn h S_D :=
    ((by fun_prop : Continuous (fun α : Metric.sphere (0 : Vec3) 1 ↦ -⟪α.1, e⟫)).continuousOn.mul
      (hρ_cont.comp hshift.continuousOn (fun _ hα ↦ hα))).mul
      (hg₂_cont.comp hshift.continuousOn (fun _ hα ↦ hα))
  let f : Metric.sphere (0 : Vec3) 1 → ℝ :=
    fun α ↦ -⟪α.1, e⟫ * ρ (X + σ • α.1) * domainCorr D g₂ X (X + σ • α.1)
  have hf_int : Integrable f sphereMeasure :=
    ((integrable_indicator_iff hSD.measurableSet).mpr
      (hh_cont.integrableOn_compact hSD.isCompact)).congr (ae_of_all _ fun α ↦ by
      by_cases hα : α ∈ S_D
      · simp only [indicator_of_mem hα, h, f, domainCorr_of_mem g₂ hX hα]
      · simp only [indicator_of_notMem hα, f, domainCorr_eq_zero_of_notMem_right g₂ hα, mul_zero])
  have hf_nn : ∀ α, 0 ≤ f α := fun α ↦ by
    by_cases hY : X + σ • α.1 ∈ D
    · have hneg := neg_nonneg.mpr (h_nonpos α hY); have hρY := (hρ_pos _ hY).le
      have hgY : 0 ≤ domainCorr D g₂ X (X + σ • α.1) := by
        rw [domainCorr_of_mem g₂ hX hY]; exact (hg₂_pos _ hY).le
      dsimp only [f]; positivity
    · simp only [f, domainCorr_eq_zero_of_notMem_right g₂ hY, mul_zero, le_refl]
  have hf_pos : ∀ α ∈ U, 0 < f α := fun α hα ↦ by
    obtain ⟨hY, hlt⟩ := hU_sub α hα; have hneg := neg_pos.mpr hlt; have hρY := hρ_pos _ hY
    have hgY : 0 < domainCorr D g₂ X (X + σ • α.1) := by
      rw [domainCorr_of_mem g₂ hX hY]; exact hg₂_pos _ hY
    dsimp only [f]; positivity
  have hint_pos : 0 < ∫ α, f α ∂sphereMeasure :=
    lt_of_lt_of_le (setIntegral_sphereMeasure_pos_of_isOpen hUo hUne hf_int.integrableOn hf_pos)
      (setIntegral_le_integral hf_int (ae_of_all _ hf_nn))
  rwa [show -∫ α, ⟪α.1, e⟫ * (ρ (X + σ • α.1) * domainCorr D g₂ X (X + σ • α.1)) ∂sphereMeasure =
      ∫ α, f α ∂sphereMeasure by
    rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun α ↦ ?_); dsimp only [f]; ring]

private lemma inner_smul_integral_sphereMeasure {F_sc : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hF : Integrable F_sc sphereMeasure) (c : ℝ) (e : Vec3) :
    ⟪c • ∫ α, (F_sc α) • α.1 ∂sphereMeasure, e⟫ = c * ∫ α, ⟪α.1, e⟫ * F_sc α ∂sphereMeasure := by
  have hvec : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (F_sc α) • (α.1 : Vec3))
      sphereMeasure := hF.norm.mono'
    (hF.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
    (ae_of_all _ fun α ↦ by simp [norm_smul, mem_sphere_zero_iff_norm.mp α.2])
  rw [inner_smul_left, conj_trivial, real_inner_comm e _,
    show ⟪e, ∫ α, (F_sc α) • α.1 ∂sphereMeasure⟫ = ∫ α, ⟪e, (F_sc α) • α.1⟫ ∂sphereMeasure from by
      simpa only [innerSL_apply_apply] using (innerSL ℝ e).integral_comp_comm hvec |>.symm]
  congr 1; refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only; rw [inner_smul_right, real_inner_comm e α.1, mul_comm]

private lemma integral_sphereMeasure_eq_zero_of_odd (M : Vec3 ≃ₗᵢ[ℝ] Vec3) (F : Vec3 → ℝ)
    (hF : ∀ v : Vec3, F (M v) = -F v) : ∫ α, F α.1 ∂sphereMeasure = 0 := by
  have h1 := integral_sphereMeasure_linearIsometryEquiv M F
  rw [(funext fun α ↦ hF α.1 : (fun α : Metric.sphere (0 : Vec3) 1 ↦ F (M α.1)) = fun α ↦ -F α.1),
    integral_neg] at h1; exact eq_zero_of_neg_eq h1

private lemma fderiv_ePhi_eq_zero_of_zRot {ρ : Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {P φ z : ℝ}
    (hP : P ≠ 0) (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y)
    (hX : HasFDerivAt ρ dρ_dX (cylPoint P φ z)) : dρ_dX (ePhi φ) = 0 := by
  have hc : HasDerivAt (fun ψ ↦ Real.cos ψ * (P * Real.cos φ) - Real.sin ψ * (P * Real.sin φ))
      (-(P * Real.sin φ)) 0 := by
    convert (Real.hasDerivAt_cos 0).mul_const (P * Real.cos φ) |>.sub
      ((Real.hasDerivAt_sin 0).mul_const (P * Real.sin φ)) using 1; simp
  have hs : HasDerivAt (fun ψ ↦ Real.sin ψ * (P * Real.cos φ) + Real.cos ψ * (P * Real.sin φ))
      (P * Real.cos φ) 0 := by
    convert (Real.hasDerivAt_sin 0).mul_const (P * Real.cos φ) |>.add
      ((Real.hasDerivAt_cos 0).mul_const (P * Real.sin φ)) using 1; simp
  have hcurve : HasDerivAt (fun ψ ↦ zRot ψ (cylPoint P φ z)) (P • ePhi φ) 0 := by
    rw [show (fun ψ ↦ zRot ψ (cylPoint P φ z)) =
        fun ψ ↦ (Real.cos ψ * (P * Real.cos φ) - Real.sin ψ * (P * Real.sin φ)) • eX +
          (Real.sin ψ * (P * Real.cos φ) + Real.cos ψ * (P * Real.sin φ)) • eY + z • eZ from
      funext fun ψ ↦ by rw [zRot_apply, cylPoint_def]; apply vec3_ext <;> simp]
    convert (hc.smul_const eX |>.add (hs.smul_const eY)).add (hasDerivAt_const 0 (z • eZ)) using 1
    rw [ePhi_def]; apply vec3_ext <;> simp
  have hX0 : HasFDerivAt ρ dρ_dX (zRot 0 (cylPoint P φ z)) := by
    rwa [show zRot 0 (cylPoint P φ z) = cylPoint P φ z by rw [zRot_apply]; apply vec3_ext <;> simp]
  have hconst : HasDerivAt (fun ψ ↦ ρ (zRot ψ (cylPoint P φ z))) 0 0 := by
    rw [funext fun ψ ↦ haxis ψ (cylPoint P φ z)]; exact hasDerivAt_const 0 _
  have hu := (hX0.comp_hasDerivAt 0 hcurve).unique hconst
  rw [map_smul, smul_eq_mul] at hu; exact (mul_eq_zero.mp hu).resolve_left hP

private lemma unitReflect_inv {u : Vec3} (hu : ‖u‖ = 1) (v : Vec3) :
    (v - (2 * ⟪v, u⟫) • u) - (2 * ⟪v - (2 * ⟪v, u⟫) • u, u⟫) • u = v := by
  have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [inner_sub_left, inner_smul_left, conj_trivial, hu2,
    show 2 * (⟪v, u⟫ - 2 * ⟪v, u⟫ * 1) = -(2 * ⟪v, u⟫) by ring, neg_smul, sub_neg_eq_add,
    sub_add_cancel]

private def unitReflect (u : Vec3) (hu : ‖u‖ = 1) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv :=
    { toFun := fun v ↦ v - (2 * ⟪v, u⟫) • u
      map_add' := fun a b ↦ by rw [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun r a ↦ by
        rw [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]; ring_nf
      invFun := fun v ↦ v - (2 * ⟪v, u⟫) • u
      left_inv := unitReflect_inv hu
      right_inv := unitReflect_inv hu }
  norm_map' := fun v ↦ by
    change ‖v - (2 * ⟪v, u⟫) • u‖ = ‖v‖
    have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hu2,
      real_inner_comm u v]; simp only [conj_trivial]; ring

private lemma unitReflect_apply (u : Vec3) (hu : ‖u‖ = 1) (v : Vec3) :
    unitReflect u hu v = v - (2 * ⟪v, u⟫) • u := rfl

/-! ### Part 1: Case 1 — Axisymmetric Solution in a Circular Cylinder (`\label{sec:bdd}`, item 1) -/

/-- Circular cylinder domain $D = \{\bm{X} \in \mathbb{R}^3 \mid X_x^2 + X_y^2 \le
R_{\mathrm{cyl}}^2\}$ (`Note20231128.tex`, lines 745–746). -/
def cylinderDomain (R_cyl : ℝ) : Set Vec3 := {X : Vec3 | X 0 ^ 2 + X 1 ^ 2 ≤ R_cyl ^ 2}

theorem cylinderDomain_def (R_cyl : ℝ) :
    cylinderDomain R_cyl = {X : Vec3 | X 0 ^ 2 + X 1 ^ 2 ≤ R_cyl ^ 2} := by rfl

@[simp] theorem mem_cylinderDomain_iff {R_cyl : ℝ} {X : Vec3} :
    X ∈ cylinderDomain R_cyl ↔ X 0 ^ 2 + X 1 ^ 2 ≤ R_cyl ^ 2 := Iff.rfl

theorem isClosed_cylinderDomain (R_cyl : ℝ) : IsClosed (cylinderDomain R_cyl) :=
  isClosed_le (by fun_prop) continuous_const

theorem cylPoint_mem_cylinderDomain {P R_cyl : ℝ} (hP0 : 0 ≤ P) (hPR : P ≤ R_cyl) (φ z : ℝ) :
    cylPoint P φ z ∈ cylinderDomain R_cyl := by
  rw [mem_cylinderDomain_iff, cylPoint_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (P * Real.cos φ) ^ 2 + (P * Real.sin φ) ^ 2 = P ^ 2 by
    linear_combination P ^ 2 * Real.cos_sq_add_sin_sq φ]; exact pow_le_pow_left₀ hP0 hPR 2

/-- Automatic impermeability of the circular cylinder wall (`Note20231128.tex`, lines 707, 748). -/
theorem isImpermeable_cylinder_wall (uz ωz R_cyl φ z : ℝ) :
    IsImpermeable (rigidFlowVel (uz • eZ) (ωz • eZ) (cylPoint R_cyl φ z)) (-eP φ) := by
  rw [isImpermeable_iff, rigidFlowVel_cylPoint, inner_neg_right, inner_sub_left, inner_smul_left,
    inner_smul_left, real_inner_comm (eP φ) eZ, inner_eP_eZ,
    real_inner_comm (eP φ) (ePhi φ), inner_eP_ePhi]; simp

theorem zRot_mem_cylinderDomain_iff (ψ R_cyl : ℝ) (Y : Vec3) :
    zRot ψ Y ∈ cylinderDomain R_cyl ↔ Y ∈ cylinderDomain R_cyl := by
  rw [mem_cylinderDomain_iff, mem_cylinderDomain_iff, zRot_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (Real.cos ψ * Y 0 - Real.sin ψ * Y 1) ^ 2 +
      (Real.sin ψ * Y 0 + Real.cos ψ * Y 1) ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 by
    linear_combination (Y 0 ^ 2 + Y 1 ^ 2) * Real.cos_sq_add_sin_sq ψ]

theorem meridianReflect_mem_cylinderDomain_iff (X₁ : Vec3) (R_cyl : ℝ) (Y : Vec3) :
    meridianReflect X₁ Y ∈ cylinderDomain R_cyl ↔ Y ∈ cylinderDomain R_cyl := by
  rw [mem_cylinderDomain_iff, mem_cylinderDomain_iff,
    (meridianReflect_preserves_cylindrical X₁ Y).1]

theorem axialReflect_mem_cylinderDomain_iff (z₁ R_cyl : ℝ) (Y : Vec3) :
    axialReflect z₁ Y ∈ cylinderDomain R_cyl ↔ Y ∈ cylinderDomain R_cyl := by
  rw [mem_cylinderDomain_iff, mem_cylinderDomain_iff, axialReflect_apply]; simp

theorem domainCorr_cylinderDomain_meridianReflect (R_cyl : ℝ) {g₂ : Vec3 → Vec3 → ℝ}
    {X Y : Vec3} (hg₂ : g₂ X (meridianReflect X Y) = g₂ X Y) :
    domainCorr (cylinderDomain R_cyl) g₂ X (meridianReflect X Y) =
      domainCorr (cylinderDomain R_cyl) g₂ X Y :=
  domainCorr_congr_mem (meridianReflect_mem_cylinderDomain_iff X R_cyl Y) hg₂

theorem domainCorr_cylinderDomain_axialReflect (R_cyl : ℝ) {g₂ : Vec3 → Vec3 → ℝ}
    {X Y : Vec3} (hg₂ : g₂ X (axialReflect (X 2) Y) = g₂ X Y) :
    domainCorr (cylinderDomain R_cyl) g₂ X (axialReflect (X 2) Y) =
      domainCorr (cylinderDomain R_cyl) g₂ X Y :=
  domainCorr_congr_mem (axialReflect_mem_cylinderDomain_iff (X 2) R_cyl Y) hg₂

private lemma gradVec_axisymmetric_cyl_aux {ρ : Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ}
    {P φ z dρ_dP dρ_dz : ℝ} (hP : P ≠ 0) (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y)
    (hX : HasFDerivAt ρ dρ_dX (cylPoint P φ z))
    (hP_d : HasDerivAt (fun P' ↦ ρ (cylPoint P' φ z)) dρ_dP P)
    (hz_d : HasDerivAt (fun z' ↦ ρ (cylPoint P φ z')) dρ_dz z) :
    gradVec dρ_dX = dρ_dP • eP φ + dρ_dz • eZ := by
  have hcurve_P : HasDerivAt (fun P' ↦ cylPoint P' φ z) (eP φ) P := by
    rw [funext fun P' ↦ cylPoint_eq P' φ z]
    convert ((hasDerivAt_id' P).smul_const (eP φ)).add_const (z • eZ) using 1; rw [one_smul]
  have hcurve_z : HasDerivAt (fun z' ↦ cylPoint P φ z') eZ z := by
    rw [funext fun z' ↦ cylPoint_eq P φ z']
    convert ((hasDerivAt_id' z).smul_const eZ).const_add (P • eP φ) using 1; rw [one_smul]
  conv_lhs => rw [vec3_decomp_cyl φ (gradVec dρ_dX)]
  rw [inner_gradVec, inner_gradVec, inner_gradVec, (hX.comp_hasDerivAt P hcurve_P).unique hP_d,
    fderiv_ePhi_eq_zero_of_zRot hP haxis hX, (hX.comp_hasDerivAt z hcurve_z).unique hz_d,
    zero_smul, add_zero]

/-- Equivalence between `\eqref{eq:lnrho}`–`\eqref{eq:last}` at `cylPoint P φ z` ($0 < P$) in a
circular cylinder and `\eqref{eq:tube1}`–`\eqref{eq:tube4}` (`Note20231128.tex`, lines 750–768). -/
theorem cylinder_axisymmetric_system_iff {R_cyl P φ z σ m R T uz duz_dt ωz dωz_dt : ℝ}
    {ρ : Vec3 → ℝ} {dρ_dt dρ_dP dρ_dz : ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hP : 0 < P) (hρ : 0 < ρ (cylPoint P φ z)) (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y)
    (hρ_X : HasFDerivAt ρ dρ_dX (cylPoint P φ z))
    (hρ_P : HasDerivAt (fun P' ↦ ρ (cylPoint P' φ z)) dρ_dP P)
    (hρ_z : HasDerivAt (fun z' ↦ ρ (cylPoint P φ z')) dρ_dz z)
    (hgρ_int : Integrable (fun α ↦ ρ (cylPoint P φ z + σ • α.1) *
      domainCorr (cylinderDomain R_cyl) g₂ (cylPoint P φ z) (cylPoint P φ z + σ • α.1))
      sphereMeasure) :
    let X := cylPoint P φ z; let g := domainCorr (cylinderDomain R_cyl) g₂
    ((dρ_dt + dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) = 0) ∧
      (duz_dt • eZ + crossVec (uz • eZ) (ωz • eZ) + crossVec X (dωz_dt • eZ) +
        ⟪X, ωz • eZ⟫ • (ωz • eZ) - ‖ωz • eZ‖ ^ 2 • X + (R * T / ρ X) • gradVec dρ_dX =
        -(R * T * (σ ^ 2 / m)) • ∫ α, (ρ (X + σ • α.1) * g X (X + σ • α.1)) • α.1
          ∂sphereMeasure)) ↔
      (dρ_dt / ρ X + uz * (dρ_dz / ρ X) = 0) ∧
      (duz_dt + R * T * (dρ_dz / ρ X) = -(R * T * (σ ^ 2 / m)) *
        ∫ α, ⟪α.1, eZ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
      (-P * dωz_dt = -(R * T * (σ ^ 2 / m)) *
        ∫ α, ⟪α.1, ePhi φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
      (-P * ωz ^ 2 + R * T * (dρ_dP / ρ X) = -(R * T * (σ ^ 2 / m)) *
        ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; set X : Vec3 := cylPoint P φ z; set g := domainCorr (cylinderDomain R_cyl) g₂
  have hgrad := gradVec_axisymmetric_cyl_aux hP.ne' haxis hρ_X hρ_P hρ_z
  have hcont_iff : (dρ_dt + dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) = 0) ↔
      (dρ_dt / ρ X + uz * (dρ_dz / ρ X) = 0) := by
    rw [show dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) = uz * dρ_dz by
      rw [rigidFlowVel_cylPoint, ← inner_gradVec, hgrad, inner_vec3_eq, eP_def, ePhi_def]
      simp; ring]
    exact ⟨fun h ↦ by have hd := congrArg (· / ρ X) h; rwa [zero_div, add_div, mul_div_assoc] at hd,
      fun h ↦ by have hm := congrArg (ρ X * ·) h; field_simp [hρ.ne'] at hm; linarith⟩
  set LHS : Vec3 := duz_dt • eZ + crossVec (uz • eZ) (ωz • eZ) + crossVec X (dωz_dt • eZ) +
    ⟪X, ωz • eZ⟫ • (ωz • eZ) - ‖ωz • eZ‖ ^ 2 • X + (R * T / ρ X) • gradVec dρ_dX
  set RHS : Vec3 := -(R * T * (σ ^ 2 / m)) • ∫ α,
    (ρ (X + σ • α.1) * g X (X + σ • α.1)) • α.1 ∂sphereMeasure
  have hLHS_eq : LHS = (-P * ωz ^ 2 + R * T * (dρ_dP / ρ X)) • eP φ +
      (-P * dωz_dt) • ePhi φ + (duz_dt + R * T * (dρ_dz / ρ X)) • eZ := by
    dsimp only [LHS, X]; rw [hgrad, cylPoint_def, eP_def, ePhi_def, inner_vec3_eq, norm_smul,
      norm_eZ, mul_one, Real.norm_eq_abs, sq_abs]; apply vec3_ext <;> simp <;> ring
  have hLHS_P : ⟪LHS, eP φ⟫ = -P * ωz ^ 2 + R * T * (dρ_dP / ρ X) := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, norm_eP,
      real_inner_comm (eP φ) (ePhi φ), inner_eP_ePhi, real_inner_comm (eP φ) eZ, inner_eP_eZ]
  have hLHS_Phi : ⟪LHS, ePhi φ⟫ = -P * dωz_dt := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, inner_eP_ePhi, norm_ePhi,
      real_inner_comm (ePhi φ) eZ, inner_ePhi_eZ]
  have hLHS_Z : ⟪LHS, eZ⟫ = duz_dt + R * T * (dρ_dz / ρ X) := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, inner_eP_eZ, inner_ePhi_eZ, norm_eZ]
  have hRHS_proj (e : Vec3) := inner_smul_integral_sphereMeasure hgρ_int (-(R * T * (σ ^ 2 / m))) e
  have hmom_iff : LHS = RHS ↔
      ⟪LHS, eZ⟫ = ⟪RHS, eZ⟫ ∧ ⟪LHS, ePhi φ⟫ = ⟪RHS, ePhi φ⟫ ∧ ⟪LHS, eP φ⟫ = ⟪RHS, eP φ⟫ :=
    ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl, rfl⟩,
     fun ⟨hZ, hPhi, hPe⟩ ↦ by rw [vec3_decomp_cyl φ LHS, vec3_decomp_cyl φ RHS, hPe, hPhi, hZ]⟩
  rw [hcont_iff, hmom_iff, hLHS_Z, hLHS_Phi, hLHS_P,
    hRHS_proj eZ, hRHS_proj (ePhi φ), hRHS_proj (eP φ)]

/-- Vanishing of `\eqref{eq:tube3}` RHS and constancy of $\omega_z$ in a circular cylinder
(`Note20231128.tex`, lines 770–773). -/
theorem cylinder_omega_deriv_zero {R_cyl P φ z σ m R T : ℝ} (hP : 0 < P)
    {ρ : ℝ → Vec3 → ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ} {ωz dωz_dt : ℝ → ℝ}
    (hω_t : ∀ t : ℝ, HasDerivAt ωz (dωz_dt t) t)
    (hρ_mer : ∀ (t : ℝ) (Y : Vec3), ρ t (meridianReflect (cylPoint P φ z) Y) = ρ t Y)
    (hg₂_mer : ∀ (t : ℝ) (Y : Vec3),
      g₂ t (cylPoint P φ z) (meridianReflect (cylPoint P φ z) Y) = g₂ t (cylPoint P φ z) Y) :
    let X := cylPoint P φ z; let g := fun t ↦ domainCorr (cylinderDomain R_cyl) (g₂ t)
    (∀ t : ℝ, -P * dωz_dt t = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, ePhi φ⟫ * (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) ∂sphereMeasure) →
    (∀ t : ℝ, ∫ α, ⟪α.1, ePhi φ⟫ * (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) ∂sphereMeasure = 0) ∧
    (∀ t : ℝ, dωz_dt t = 0) ∧ (∀ t₁ t₂ : ℝ, ωz t₁ = ωz t₂) := by
  dsimp only; intro htube3; set X : Vec3 := cylPoint P φ z
  have hint_zero : ∀ t : ℝ, ∫ α, ⟪α.1, ePhi φ⟫ *
      (ρ t (X + σ • α.1) * domainCorr (cylinderDomain R_cyl) (g₂ t) X (X + σ • α.1))
      ∂sphereMeasure = 0 := fun t ↦
    integral_sphereMeasure_eq_zero_of_odd (meridianReflect X)
      (fun v ↦ ⟪v, ePhi φ⟫ *
        (ρ t (X + σ • v) * domainCorr (cylinderDomain R_cyl) (g₂ t) X (X + σ • v)))
      (fun v ↦ by
        have hshift : X + σ • meridianReflect X v = meridianReflect X (X + σ • v) := by
          rw [map_add, map_smul, meridianReflect_self]
        have hM_phi : ⟪meridianReflect X v, ePhi φ⟫ = -⟪v, ePhi φ⟫ := by
          rw [meridianReflect_cylPoint hP φ z v, inner_sub_left, inner_smul_left,
            real_inner_self_eq_norm_sq, norm_ePhi]; simp only [conj_trivial, one_pow]; ring
        rw [hM_phi, hshift, hρ_mer t (X + σ • v),
          domainCorr_cylinderDomain_meridianReflect R_cyl (hg₂_mer t (X + σ • v)), neg_mul])
  have hdω_zero : ∀ t : ℝ, dωz_dt t = 0 := fun t ↦ by
    have heq := htube3 t; rw [hint_zero t, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr hP.ne')
  exact ⟨hint_zero, hdω_zero, fun t₁ t₂ ↦ is_const_of_deriv_eq_zero
    (fun t ↦ (hω_t t).differentiableAt) (fun t ↦ by rw [(hω_t t).deriv, hdω_zero t]) t₁ t₂⟩

/-- Subcase 1a (`Note20231128.tex`, lines 775–788): at $P = R_{\mathrm{cyl}}$ ($0 < \sigma <
2 R_{\mathrm{cyl}}$), `\eqref{eq:tube4}` RHS is strictly positive when $\rho, g_2 > 0$, making
$\partial_P \rho = 0$ impossible for every $\omega_z$. -/
theorem cylinder_not_radially_uniform {R_cyl σ m R T : ℝ}
    (hR_cyl : 0 < R_cyl) (hσ_pos : 0 < σ) (hσ_lt : σ < 2 * R_cyl)
    (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (φ z : ℝ) {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hρ_cont : ContinuousOn ρ (cylinderDomain R_cyl))
    (hg₂_cont : ContinuousOn (g₂ (cylPoint R_cyl φ z)) (cylinderDomain R_cyl))
    (hρ_pos : ∀ Y ∈ cylinderDomain R_cyl, 0 < ρ Y)
    (hg₂_pos : ∀ Y ∈ cylinderDomain R_cyl, 0 < g₂ (cylPoint R_cyl φ z) Y) :
    let X := cylPoint R_cyl φ z; let g := domainCorr (cylinderDomain R_cyl) g₂
    (0 < -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
    (∀ ωz : ℝ, -R_cyl * ωz ^ 2 ≠ -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; set X : Vec3 := cylPoint R_cyl φ z; have h2Rσ : 0 < 2 * R_cyl * σ := by positivity
  let U : Set (Metric.sphere (0 : Vec3) 1) :=
    {α | (X + σ • α.1) 0 ^ 2 + (X + σ • α.1) 1 ^ 2 < R_cyl ^ 2}
  have hUne : U.Nonempty := ⟨⟨-eP φ, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eP]⟩, by
    change (X + σ • (-eP φ)) 0 ^ 2 + (X + σ • (-eP φ)) 1 ^ 2 < R_cyl ^ 2
    rw [shifted_cylRadius_sq, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_eP, inner_eP_ePhi]; simp; nlinarith⟩
  have hint_pos := neg_integral_sphereMeasure_domainCorr_pos (isClosed_cylinderDomain R_cyl)
    (cylPoint_mem_cylinderDomain hR_cyl.le le_rfl φ z) σ (eP φ) hρ_cont hρ_pos hg₂_cont hg₂_pos
    (fun α hY ↦ by
      have hrad : (X + σ • α.1) 0 ^ 2 + (X + σ • α.1) 1 ^ 2 ≤ R_cyl ^ 2 := hY
      rw [shifted_cylRadius_sq] at hrad; nlinarith [mul_nonneg (sq_nonneg σ)
        (add_nonneg (sq_nonneg ⟪α.1, eP φ⟫) (sq_nonneg ⟪α.1, ePhi φ⟫))])
    (isOpen_lt (by fun_prop) continuous_const) hUne
    (fun α hα ↦ by
      have hlt : (X + σ • α.1) 0 ^ 2 + (X + σ • α.1) 1 ^ 2 < R_cyl ^ 2 := hα
      refine ⟨hlt.le, ?_⟩; rw [shifted_cylRadius_sq] at hlt; nlinarith [mul_nonneg (sq_nonneg σ)
        (add_nonneg (sq_nonneg ⟪α.1, eP φ⟫) (sq_nonneg ⟪α.1, ePhi φ⟫))])
  have hrhs_pos : 0 < -(R * T * (σ ^ 2 / m)) * ∫ α, ⟪α.1, eP φ⟫ *
      (ρ (X + σ • α.1) * domainCorr (cylinderDomain R_cyl) g₂ X (X + σ • α.1)) ∂sphereMeasure := by
    rw [neg_mul, ← mul_neg]; exact mul_pos (by positivity) hint_pos
  exact ⟨hrhs_pos, fun ωz heq ↦ by nlinarith [sq_nonneg ωz]⟩

private def reflectZ : Vec3 ≃ₗᵢ[ℝ] Vec3 := unitReflect eZ norm_eZ

/-- Subcase 1b (`Note20231128.tex`, lines 790–802, `\eqref{eq:bff_tube}`): when $\partial_z \rho =
0$ and $\rho, g_2$ are axially symmetric, $\partial_t \rho = 0$, `\eqref{eq:tube2}` RHS vanishes so
$du_z / dt = 0$, and `\eqref{eq:tube4}` reduces to `\eqref{eq:bff_tube}`. -/
theorem cylinder_subcase_1b {R_cyl P φ z σ m R T uz duz_dt ωz dρ_dt dρ_dP dρ_dz : ℝ}
    {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hρ : 0 < ρ (cylPoint P φ z)) (hR : 0 < R) (hT : 0 < T) (hdρ_dz : dρ_dz = 0)
    (hρ_axial : ∀ Y : Vec3, ρ (axialReflect z Y) = ρ Y)
    (hg₂_axial : ∀ Y : Vec3, g₂ (cylPoint P φ z) (axialReflect z Y) = g₂ (cylPoint P φ z) Y) :
    let X := cylPoint P φ z; let g := domainCorr (cylinderDomain R_cyl) g₂
    (dρ_dt / ρ X + uz * (dρ_dz / ρ X) = 0) →
    (duz_dt + R * T * (dρ_dz / ρ X) = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eZ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    (-P * ωz ^ 2 + R * T * (dρ_dP / ρ X) = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    dρ_dt = 0 ∧ (∫ α, ⟪α.1, eZ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure = 0) ∧
    duz_dt = 0 ∧ (-P * (ωz ^ 2 / (R * T)) + dρ_dP / ρ X = -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; intro htube1 htube2 htube4; set X : Vec3 := cylPoint P φ z
  have hX2 : X 2 = z := by dsimp only [X]; rw [cylPoint_def]; simp
  have hdρ_dt : dρ_dt = 0 := by
    rw [hdρ_dz, zero_div, mul_zero, add_zero] at htube1
    exact (div_eq_zero_iff.mp htube1).resolve_right hρ.ne'
  have hint_z_zero : ∫ α, ⟪α.1, eZ⟫ *
      (ρ (X + σ • α.1) * domainCorr (cylinderDomain R_cyl) g₂ X (X + σ • α.1)) ∂sphereMeasure = 0 :=
    integral_sphereMeasure_eq_zero_of_odd reflectZ
      (fun v ↦ ⟪v, eZ⟫ * (ρ (X + σ • v) * domainCorr (cylinderDomain R_cyl) g₂ X (X + σ • v)))
      (fun v ↦ by
        have hshift : X + σ • reflectZ v = axialReflect z (X + σ • v) := by
          dsimp only [X, reflectZ]; rw [unitReflect_apply, axialReflect_apply, cylPoint_def]
          apply vec3_ext <;> simp [inner_vec3_eq]; ring
        have hRz_eZ : ⟪reflectZ v, eZ⟫ = -⟪v, eZ⟫ := by
          dsimp only [reflectZ]; rw [unitReflect_apply]; simp [inner_vec3_eq]; ring
        have hg_ax := domainCorr_cylinderDomain_axialReflect R_cyl
          (show g₂ X (axialReflect (X 2) (X + σ • v)) = g₂ X (X + σ • v) by
            rw [hX2]; exact hg₂_axial _)
        rw [hX2] at hg_ax; rw [hRz_eZ, hshift, hρ_axial (X + σ • v), hg_ax, neg_mul])
  have hduz_dt : duz_dt = 0 := by
    rwa [hdρ_dz, hint_z_zero, zero_div, mul_zero, add_zero, mul_zero] at htube2
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  refine ⟨hdρ_dt, hint_z_zero, hduz_dt, mul_left_cancel₀ hRT_ne ?_⟩
  rw [show (R * T) * (-P * (ωz ^ 2 / (R * T)) + dρ_dP / ρ X) =
    -P * ωz ^ 2 + R * T * (dρ_dP / ρ X) by field_simp [hRT_ne, hρ.ne'], htube4]; ring

/-- Subcase 1c (`Note20231128.tex`, lines 804–815): when $u_z = 0$ and $du_z / dt = 0$,
$\partial_t \rho = 0$ and `\eqref{eq:tube2}`, `\eqref{eq:tube4}` reduce to the stationary system. -/
theorem cylinder_subcase_1c {R_cyl P φ z σ m R T uz duz_dt ωz dρ_dt dρ_dP dρ_dz : ℝ}
    {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ} (hρ : 0 < ρ (cylPoint P φ z)) (hR : 0 < R) (hT : 0 < T)
    (huz : uz = 0) (hduz_dt : duz_dt = 0) :
    let X := cylPoint P φ z; let g := domainCorr (cylinderDomain R_cyl) g₂
    (dρ_dt / ρ X + uz * (dρ_dz / ρ X) = 0) →
    (duz_dt + R * T * (dρ_dz / ρ X) = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eZ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    (-P * ωz ^ 2 + R * T * (dρ_dP / ρ X) = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    dρ_dt = 0 ∧ (dρ_dz / ρ X = -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eZ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
    (-P * (ωz ^ 2 / (R * T)) + dρ_dP / ρ X = -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eP φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; intro htube1 htube2 htube4; have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  set X : Vec3 := cylPoint P φ z
  have hdρ_dt : dρ_dt = 0 := by
    rw [huz, zero_mul, add_zero] at htube1; exact (div_eq_zero_iff.mp htube1).resolve_right hρ.ne'
  refine ⟨hdρ_dt, mul_left_cancel₀ hRT_ne ?_, mul_left_cancel₀ hRT_ne ?_⟩
  · rw [hduz_dt, zero_add] at htube2; rw [htube2]; ring
  · rw [show (R * T) * (-P * (ωz ^ 2 / (R * T)) + dρ_dP / ρ X) =
      -P * ωz ^ 2 + R * T * (dρ_dP / ρ X) by field_simp [hRT_ne, hρ.ne'], htube4]; ring

/-! ### Part 2: Case 2 — Axisymmetric Solution in a Sphere (`\label{sec:bdd}`, item 2) -/

/-- Closed spherical domain $D = \overline{B}(\bm{0}, R_{\mathrm{sph}})$ (`Note20231128.tex`,
lines 820–821). -/
def sphereBallDomain (R_sph : ℝ) : Set Vec3 := Metric.closedBall (0 : Vec3) R_sph

theorem sphereBallDomain_def (R_sph : ℝ) :
    sphereBallDomain R_sph = Metric.closedBall (0 : Vec3) R_sph := by rfl

@[simp] theorem mem_sphereBallDomain_iff {R_sph : ℝ} {X : Vec3} :
    X ∈ sphereBallDomain R_sph ↔ ‖X‖ ≤ R_sph := by
  rw [sphereBallDomain_def, Metric.mem_closedBall, dist_zero_right]

theorem linearIsometryEquiv_mem_sphereBallDomain_iff (T : Vec3 ≃ₗᵢ[ℝ] Vec3) (R_sph : ℝ)
    (Y : Vec3) : T Y ∈ sphereBallDomain R_sph ↔ Y ∈ sphereBallDomain R_sph := by
  simp [mem_sphereBallDomain_iff]

theorem sphPoint_mem_sphereBallDomain {r R_sph : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R_sph) (θ φ : ℝ) :
    sphPoint r θ φ ∈ sphereBallDomain R_sph := by
  rw [mem_sphereBallDomain_iff, sphPoint_eq, norm_smul, norm_eR, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hr0]; exact hrR

/-- Non-vacuous positivity of `partitionPhi` on `sphereBallDomain R_sph` for
`R_sph ≥ N * (σ + 1) + 1`. -/
theorem partitionPhi_sphereBallDomain_pos {w : Vec3 → ℝ} {σ w_min w_max R_sph : ℝ} (hσ : 0 ≤ σ)
    (hw_meas : Measurable w) (hw_lo : ∀ x ∈ sphereBallDomain R_sph, w_min ≤ w x)
    (hw_hi : ∀ x ∈ sphereBallDomain R_sph, w x ≤ w_max) (hw_min : 0 < w_min)
    (N : ℕ) (hR : (N : ℝ) * (σ + 1) + 1 ≤ R_sph) :
    0 < partitionPhi (sphereBallDomain R_sph) σ w N :=
  partitionPhi_closedBall_pos hσ hw_meas hw_lo hw_hi hw_min N hR

/-- Non-vacuous positivity of `modifiedPairCorr` on `sphereBallDomain R_sph` for
`R_sph ≥ max ‖X₁‖ ‖X₂‖ + (M + 2) * (σ + 1) + 1`. -/
theorem modifiedPairCorr_sphereBallDomain_pos {w ρ : Vec3 → ℝ} {σ m w_min w_max R_sph : ℝ}
    (hσ : 0 ≤ σ) (hm : 0 < m) (hw_meas : Measurable w)
    (hw_lo : ∀ x ∈ sphereBallDomain R_sph, w_min ≤ w x)
    (hw_hi : ∀ x ∈ sphereBallDomain R_sph, w x ≤ w_max) (hw_min : 0 < w_min)
    (M : ℕ) (X₁ X₂ : Vec3) (hw₁ : 0 < w X₁) (hw₂ : 0 < w X₂)
    (hρ₁ : 0 < ρ X₁) (hρ₂ : 0 < ρ X₂)
    (hR : max ‖X₁‖ ‖X₂‖ + ((M + 2 : ℕ) : ℝ) * (σ + 1) + 1 ≤ R_sph) :
    0 < modifiedPairCorr (sphereBallDomain R_sph) σ m w ρ M X₁ X₂ := by
  simpa only [sphereBallDomain_def, sub_zero] using
    modifiedPairCorr_closedBall_pos hσ hm hw_meas hw_lo hw_hi hw_min M X₁ X₂ hw₁ hw₂ hρ₁ hρ₂
      (by simpa only [sub_zero] using hR)

theorem domainCorr_sphereBallDomain_of_linearIsometry_fixing (R_sph : ℝ) {g₂ : Vec3 → Vec3 → ℝ}
    (T_iso : Vec3 ≃ₗᵢ[ℝ] Vec3) {X V : Vec3} (hTX : T_iso X = X)
    (hg₂ : g₂ X (X + T_iso V) = g₂ X (X + V)) :
    domainCorr (sphereBallDomain R_sph) g₂ X (X + T_iso V) =
      domainCorr (sphereBallDomain R_sph) g₂ X (X + V) :=
  domainCorr_congr_mem (by rw [show X + T_iso V = T_iso (X + V) by rw [map_add, hTX]]; exact
    linearIsometryEquiv_mem_sphereBallDomain_iff T_iso R_sph (X + V)) hg₂

/-- Impermeability of the spherical boundary at `sphPoint R_sph θ φ` holds iff $u_z \cos\theta = 0$
(`Note20231128.tex`, lines 830, 897). -/
theorem isImpermeable_sphere_wall_iff (uz ωz R_sph θ φ : ℝ) :
    IsImpermeable (rigidFlowVel (uz • eZ) (ωz • eZ) (sphPoint R_sph θ φ)) (-eR θ φ) ↔
      uz * Real.cos θ = 0 := by
  rw [isImpermeable_iff, rigidFlowVel_sphPoint, inner_neg_right, inner_sub_left, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_eR,
    real_inner_comm (eR θ φ) (eTheta θ φ), inner_eR_eTheta,
    real_inner_comm (eR θ φ) (ePhi φ), inner_eR_ePhi]
  simp only [conj_trivial, one_pow, mul_one, mul_zero, sub_zero, neg_eq_zero]

/-- If spherical wall impermeability holds for all $\theta \in \mathbb{R}$, then $u_z = 0$. -/
theorem uz_eq_zero_of_isImpermeable_sphere_wall {uz ωz R_sph φ : ℝ}
    (himp : ∀ θ : ℝ,
      IsImpermeable (rigidFlowVel (uz • eZ) (ωz • eZ) (sphPoint R_sph θ φ)) (-eR θ φ)) :
    uz = 0 := by
  have h0 := (isImpermeable_sphere_wall_iff uz ωz R_sph 0 φ).mp (himp 0)
  rwa [Real.cos_zero, mul_one] at h0

/-- Axisymmetric spatial gradient in spherical coordinates (`Note20231128.tex`, lines 826–835)
when $r \sin\theta \ne 0$. -/
theorem gradVec_axisymmetric_sph {ρ : Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ}
    {r θ φ dρ_dr dρ_dθ : ℝ} (hrθ : r * Real.sin θ ≠ 0)
    (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y)
    (hX : HasFDerivAt ρ dρ_dX (sphPoint r θ φ))
    (hr_d : HasDerivAt (fun r' ↦ ρ (sphPoint r' θ φ)) dρ_dr r)
    (hθ_d : HasDerivAt (fun θ' ↦ ρ (sphPoint r θ' φ)) dρ_dθ θ) :
    gradVec dρ_dX = dρ_dr • eR θ φ + (dρ_dθ / r) • eTheta θ φ := by
  have hcurve_r : HasDerivAt (fun r' ↦ sphPoint r' θ φ) (eR θ φ) r := by
    rw [funext fun r' ↦ sphPoint_eq r' θ φ]
    convert (hasDerivAt_id' r).smul_const (eR θ φ) using 1; rw [one_smul]
  have hcurve_θ : HasDerivAt (fun θ' ↦ sphPoint r θ' φ) (r • eTheta θ φ) θ := by
    have hx := ((Real.hasDerivAt_sin θ).const_mul r |>.mul_const (Real.cos φ)).smul_const eX
    have hy := ((Real.hasDerivAt_sin θ).const_mul r |>.mul_const (Real.sin φ)).smul_const eY
    have hz := ((Real.hasDerivAt_cos θ).const_mul r).smul_const eZ
    rw [show (fun θ' ↦ sphPoint r θ' φ) = fun θ' ↦ (r * Real.sin θ' * Real.cos φ) • eX +
        (r * Real.sin θ' * Real.sin φ) • eY + (r * Real.cos θ') • eZ from
      funext fun θ' ↦ by rw [sphPoint_def]; apply vec3_ext <;> simp]
    convert (hx.add hy).add hz using 1; rw [eTheta_def]; apply vec3_ext <;> simp <;> ring
  have hX_cyl : HasFDerivAt ρ dρ_dX (cylPoint (r * Real.sin θ) φ (r * Real.cos θ)) := by
    rwa [← show sphPoint r θ φ = cylPoint (r * Real.sin θ) φ (r * Real.cos θ) by
      rw [sphPoint_def, cylPoint_def]]
  have hd_θ : dρ_dX (eTheta θ φ) = dρ_dθ / r := by
    have hu := (hX.comp_hasDerivAt θ hcurve_θ).unique hθ_d; rw [map_smul, smul_eq_mul] at hu
    exact eq_div_of_mul_eq (left_ne_zero_of_mul hrθ) (by linarith)
  conv_lhs => rw [vec3_decomp_sph θ φ (gradVec dρ_dX)]
  rw [inner_gradVec, inner_gradVec, inner_gradVec, (hX.comp_hasDerivAt r hcurve_r).unique hr_d,
    hd_θ, fderiv_ePhi_eq_zero_of_zRot hrθ haxis hX_cyl, zero_smul, add_zero]

/-- Equivalence between `\eqref{eq:lnrho}`–`\eqref{eq:last}` at `sphPoint r θ φ` ($r\sin\theta \ne
0$) in a sphere and `\eqref{eq:sp1}`–`\eqref{eq:sp4}` (`Note20231128.tex`, lines 831–852). -/
theorem sphere_axisymmetric_system_iff {R_sph r θ φ σ m R T uz duz_dt ωz dωz_dt : ℝ}
    {ρ : Vec3 → ℝ} {dρ_dt dρ_dr dρ_dθ : ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hrθ : r * Real.sin θ ≠ 0) (hρ : 0 < ρ (sphPoint r θ φ))
    (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y)
    (hρ_X : HasFDerivAt ρ dρ_dX (sphPoint r θ φ))
    (hρ_r : HasDerivAt (fun r' ↦ ρ (sphPoint r' θ φ)) dρ_dr r)
    (hρ_θ : HasDerivAt (fun θ' ↦ ρ (sphPoint r θ' φ)) dρ_dθ θ)
    (hgρ_int : Integrable (fun α ↦ ρ (sphPoint r θ φ + σ • α.1) *
      domainCorr (sphereBallDomain R_sph) g₂ (sphPoint r θ φ) (sphPoint r θ φ + σ • α.1))
      sphereMeasure) :
    let X := sphPoint r θ φ; let g := domainCorr (sphereBallDomain R_sph) g₂
    ((dρ_dt + dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) = 0) ∧
      (duz_dt • eZ + crossVec (uz • eZ) (ωz • eZ) + crossVec X (dωz_dt • eZ) +
        ⟪X, ωz • eZ⟫ • (ωz • eZ) - ‖ωz • eZ‖ ^ 2 • X + (R * T / ρ X) • gradVec dρ_dX =
        -(R * T * (σ ^ 2 / m)) • ∫ α, (ρ (X + σ • α.1) * g X (X + σ • α.1)) • α.1
          ∂sphereMeasure)) ↔
      (dρ_dt / ρ X + uz * Real.cos θ * (dρ_dr / ρ X) -
        (uz * Real.sin θ / r) * (dρ_dθ / ρ X) = 0) ∧
      (duz_dt * Real.cos θ - r * ωz ^ 2 * Real.sin θ ^ 2 + R * T * (dρ_dr / ρ X) =
        -(R * T * (σ ^ 2 / m)) *
          ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
      (-duz_dt * Real.sin θ - r * ωz ^ 2 * Real.cos θ * Real.sin θ +
        (R * T / r) * (dρ_dθ / ρ X) = -(R * T * (σ ^ 2 / m)) *
          ∫ α, ⟪α.1, eTheta θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
      (-r * dωz_dt * Real.sin θ = -(R * T * (σ ^ 2 / m)) *
        ∫ α, ⟪α.1, ePhi φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; set X : Vec3 := sphPoint r θ φ; set g := domainCorr (sphereBallDomain R_sph) g₂
  have hr_ne : r ≠ 0 := left_ne_zero_of_mul hrθ
  have hgrad := gradVec_axisymmetric_sph hrθ haxis hρ_X hρ_r hρ_θ
  have hcont_iff : (dρ_dt + dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) = 0) ↔
      (dρ_dt / ρ X + uz * Real.cos θ * (dρ_dr / ρ X) -
        (uz * Real.sin θ / r) * (dρ_dθ / ρ X) = 0) := by
    have hv_dρ : dρ_dX (rigidFlowVel (uz • eZ) (ωz • eZ) X) =
        uz * Real.cos θ * dρ_dr - (uz * Real.sin θ / r) * dρ_dθ := by
      dsimp only [X]; rw [rigidFlowVel_sphPoint, ← inner_gradVec, hgrad, inner_add_left]
      (repeat rw [inner_sub_right]); (repeat rw [inner_smul_left]); (repeat rw [inner_smul_right])
      rw [real_inner_self_eq_norm_sq, norm_eR, real_inner_self_eq_norm_sq, norm_eTheta,
        inner_eR_eTheta, inner_eR_ePhi, inner_eTheta_ePhi, real_inner_comm (eR θ φ) (eTheta θ φ),
        inner_eR_eTheta]; simp only [conj_trivial, one_pow]; ring
    rw [hv_dρ]; exact
      ⟨fun h ↦ by have hd := congrArg (· / ρ X) h; field_simp [hρ.ne', hr_ne] at hd ⊢; linarith,
       fun h ↦ by have hm := congrArg (ρ X * ·) h; field_simp [hρ.ne', hr_ne] at hm ⊢; linarith⟩
  set LHS : Vec3 := duz_dt • eZ + crossVec (uz • eZ) (ωz • eZ) + crossVec X (dωz_dt • eZ) +
    ⟪X, ωz • eZ⟫ • (ωz • eZ) - ‖ωz • eZ‖ ^ 2 • X + (R * T / ρ X) • gradVec dρ_dX
  set RHS : Vec3 := -(R * T * (σ ^ 2 / m)) • ∫ α,
    (ρ (X + σ • α.1) * g X (X + σ • α.1)) • α.1 ∂sphereMeasure
  have hLHS_eq : LHS =
      (duz_dt * Real.cos θ - r * ωz ^ 2 * Real.sin θ ^ 2 + R * T * (dρ_dr / ρ X)) • eR θ φ +
      (-duz_dt * Real.sin θ - r * ωz ^ 2 * Real.cos θ * Real.sin θ +
        (R * T / r) * (dρ_dθ / ρ X)) • eTheta θ φ + (-r * dωz_dt * Real.sin θ) • ePhi φ := by
    have hθ := Real.cos_sq_add_sin_sq θ
    dsimp only [LHS, X]; rw [hgrad, sphPoint_def, eR_def, eTheta_def, ePhi_def, inner_vec3_eq,
      norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, sq_abs]; apply vec3_ext
    · simp; linear_combination r * ωz ^ 2 * Real.sin θ * Real.cos φ * hθ
    · simp; linear_combination r * ωz ^ 2 * Real.sin θ * Real.sin φ * hθ
    · simp; linear_combination -duz_dt * hθ
  have hLHS_R : ⟪LHS, eR θ φ⟫ =
      duz_dt * Real.cos θ - r * ωz ^ 2 * Real.sin θ ^ 2 + R * T * (dρ_dr / ρ X) := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, norm_eR,
      real_inner_comm (eR θ φ) (eTheta θ φ), inner_eR_eTheta,
      real_inner_comm (eR θ φ) (ePhi φ), inner_eR_ePhi]
  have hLHS_Theta : ⟪LHS, eTheta θ φ⟫ =
      -duz_dt * Real.sin θ - r * ωz ^ 2 * Real.cos θ * Real.sin θ +
        (R * T / r) * (dρ_dθ / ρ X) := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, inner_eR_eTheta, norm_eTheta,
      real_inner_comm (eTheta θ φ) (ePhi φ), inner_eTheta_ePhi]
  have hLHS_Phi : ⟪LHS, ePhi φ⟫ = -r * dωz_dt * Real.sin θ := by
    simp [hLHS_eq, inner_add_left, inner_smul_left, inner_eR_ePhi, inner_eTheta_ePhi, norm_ePhi]
  have hRHS_proj (e : Vec3) := inner_smul_integral_sphereMeasure hgρ_int (-(R * T * (σ ^ 2 / m))) e
  have hmom_iff : LHS = RHS ↔
      ⟪LHS, eR θ φ⟫ = ⟪RHS, eR θ φ⟫ ∧ ⟪LHS, eTheta θ φ⟫ = ⟪RHS, eTheta θ φ⟫ ∧
        ⟪LHS, ePhi φ⟫ = ⟪RHS, ePhi φ⟫ :=
    ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl, rfl⟩,
     fun ⟨hRe, hTe, hPe⟩ ↦ by rw [vec3_decomp_sph θ φ LHS, vec3_decomp_sph θ φ RHS, hRe, hTe, hPe]⟩
  rw [hcont_iff, hmom_iff, hLHS_R, hLHS_Theta, hLHS_Phi,
    hRHS_proj (eR θ φ), hRHS_proj (eTheta θ φ), hRHS_proj (ePhi φ)]

/-- Vanishing of `\eqref{eq:sp4}` RHS and constancy of $\omega_z$ (`Note20231128.tex`,
lines 892–896). -/
theorem sphere_omega_deriv_zero {R_sph r θ φ σ m R T : ℝ} (hrθ : 0 < r * Real.sin θ)
    {ρ : ℝ → Vec3 → ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ} {ωz dωz_dt : ℝ → ℝ}
    (hω_t : ∀ t : ℝ, HasDerivAt ωz (dωz_dt t) t)
    (hρ_mer : ∀ (t : ℝ) (Y : Vec3), ρ t (meridianReflect (sphPoint r θ φ) Y) = ρ t Y)
    (hg₂_mer : ∀ (t : ℝ) (Y : Vec3),
      g₂ t (sphPoint r θ φ) (meridianReflect (sphPoint r θ φ) Y) = g₂ t (sphPoint r θ φ) Y) :
    let X := sphPoint r θ φ; let g := fun t ↦ domainCorr (sphereBallDomain R_sph) (g₂ t)
    (∀ t : ℝ, -r * dωz_dt t * Real.sin θ = -(R * T * (σ ^ 2 / m)) *
      ∫ α, ⟪α.1, ePhi φ⟫ * (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) ∂sphereMeasure) →
    (∀ t : ℝ, ∫ α, ⟪α.1, ePhi φ⟫ * (ρ t (X + σ • α.1) * g t X (X + σ • α.1)) ∂sphereMeasure = 0) ∧
    (∀ t : ℝ, dωz_dt t = 0) ∧ (∀ t₁ t₂ : ℝ, ωz t₁ = ωz t₂) := by
  dsimp only; intro hsp4; set X : Vec3 := sphPoint r θ φ
  have hint_zero : ∀ t : ℝ, ∫ α, ⟪α.1, ePhi φ⟫ *
      (ρ t (X + σ • α.1) * domainCorr (sphereBallDomain R_sph) (g₂ t) X (X + σ • α.1))
      ∂sphereMeasure = 0 := fun t ↦
    integral_sphereMeasure_eq_zero_of_odd (meridianReflect X)
      (fun v ↦ ⟪v, ePhi φ⟫ *
        (ρ t (X + σ • v) * domainCorr (sphereBallDomain R_sph) (g₂ t) X (X + σ • v)))
      (fun v ↦ by
        have hshift1 : X + σ • meridianReflect X v = X + meridianReflect X (σ • v) := by
          rw [map_smul]
        have hshift2 : X + meridianReflect X (σ • v) = meridianReflect X (X + σ • v) := by
          rw [map_add, meridianReflect_self]
        have hM_phi : ⟪meridianReflect X v, ePhi φ⟫ = -⟪v, ePhi φ⟫ := by
          rw [meridianReflect_sphPoint hrθ φ v, inner_sub_left, inner_smul_left,
            real_inner_self_eq_norm_sq, norm_ePhi]; simp only [conj_trivial, one_pow]; ring
        have hg_mer := domainCorr_sphereBallDomain_of_linearIsometry_fixing R_sph
          (meridianReflect X) (meridianReflect_self X) (by rw [hshift2]; exact hg₂_mer t _)
        rw [hM_phi, hshift1, hg_mer, hshift2, hρ_mer t (X + σ • v), neg_mul])
  have hdω_zero : ∀ t : ℝ, dωz_dt t = 0 := fun t ↦ by
    have heq := hsp4 t; rw [hint_zero t, mul_zero] at heq; nlinarith
  exact ⟨hint_zero, hdω_zero, fun t₁ t₂ ↦ is_const_of_deriv_eq_zero
    (fun t ↦ (hω_t t).differentiableAt) (fun t ↦ by rw [(hω_t t).deriv, hdω_zero t]) t₁ t₂⟩

/-- Stationary reduction `\eqref{eq:sp1a}`–`\eqref{eq:sp2a}` of `\eqref{eq:sp1}`–`\eqref{eq:sp3}`
in a sphere when $u_z = 0$ and $du_z/dt = 0$ (`Note20231128.tex`, lines 897–913). -/
theorem sphere_reduced_system {R_sph r θ φ σ m R T uz duz_dt ωz dρ_dt dρ_dr dρ_dθ : ℝ}
    {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ} (hr : 0 < r) (hρ : 0 < ρ (sphPoint r θ φ))
    (hR : 0 < R) (hT : 0 < T) (huz : uz = 0) (hduz_dt : duz_dt = 0) :
    let X := sphPoint r θ φ; let g := domainCorr (sphereBallDomain R_sph) g₂
    (dρ_dt / ρ X + uz * Real.cos θ * (dρ_dr / ρ X) -
      (uz * Real.sin θ / r) * (dρ_dθ / ρ X) = 0) →
    (duz_dt * Real.cos θ - r * ωz ^ 2 * Real.sin θ ^ 2 + R * T * (dρ_dr / ρ X) = -(R * T *
      (σ ^ 2 / m)) * ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    (-duz_dt * Real.sin θ - r * ωz ^ 2 * Real.cos θ * Real.sin θ + (R * T / r) * (dρ_dθ / ρ X) =
      -(R * T * (σ ^ 2 / m)) *
        ∫ α, ⟪α.1, eTheta θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) →
    dρ_dt = 0 ∧ (-(r * ωz ^ 2 / (R * T)) * Real.sin θ ^ 2 + dρ_dr / ρ X = -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
    (-(r * ωz ^ 2 / (R * T)) * Real.cos θ * Real.sin θ + (1 / r) * (dρ_dθ / ρ X) = -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eTheta θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; intro hsp1 hsp2 hsp3; set X : Vec3 := sphPoint r θ φ
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hdρ_dt : dρ_dt = 0 := by
    simp only [huz, zero_mul, zero_div, add_zero, sub_zero] at hsp1
    exact (div_eq_zero_iff.mp hsp1).resolve_right hρ.ne'
  refine ⟨hdρ_dt, mul_left_cancel₀ hRT_ne ?_, mul_left_cancel₀ hRT_ne ?_⟩
  · rw [show (R * T) * (-(r * ωz ^ 2 / (R * T)) * Real.sin θ ^ 2 + dρ_dr / ρ X) =
      duz_dt * Real.cos θ - r * ωz ^ 2 * Real.sin θ ^ 2 + R * T * (dρ_dr / ρ X) by
        rw [hduz_dt]; field_simp [hRT_ne, hρ.ne']; ring, hsp2]; ring
  · rw [show (R * T) * (-(r * ωz ^ 2 / (R * T)) * Real.cos θ * Real.sin θ +
      (1 / r) * (dρ_dθ / ρ X)) = -duz_dt * Real.sin θ - r * ωz ^ 2 * Real.cos θ * Real.sin θ +
        (R * T / r) * (dρ_dθ / ρ X) by
        rw [hduz_dt]; field_simp [hRT_ne, hr.ne', hρ.ne']; ring, hsp3]; ring

/-- Subcase 2a (`Note20231128.tex`, lines 916–926): at $r = R_{\mathrm{sph}}$ ($0 < \sigma <
2 R_{\mathrm{sph}}$), `\eqref{eq:sp1a}` RHS is strictly positive when $\rho, g_2 > 0$, making
$\partial_r \rho = 0$ impossible for every $\omega_z \in \mathbb{R}$. -/
theorem sphere_not_radially_uniform {R_sph σ m R T : ℝ}
    (hR_sph : 0 < R_sph) (hσ_pos : 0 < σ) (hσ_lt : σ < 2 * R_sph)
    (hm : 0 < m) (hR : 0 < R) (hT : 0 < T) (θ φ : ℝ) {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hρ_cont : ContinuousOn ρ (sphereBallDomain R_sph))
    (hg₂_cont : ContinuousOn (g₂ (sphPoint R_sph θ φ)) (sphereBallDomain R_sph))
    (hρ_pos : ∀ Y ∈ sphereBallDomain R_sph, 0 < ρ Y)
    (hg₂_pos : ∀ Y ∈ sphereBallDomain R_sph, 0 < g₂ (sphPoint R_sph θ φ) Y) :
    let X := sphPoint R_sph θ φ; let g := domainCorr (sphereBallDomain R_sph) g₂
    (0 < -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) ∧
    (∀ ωz : ℝ, -(R_sph * ωz ^ 2 / (R * T)) * Real.sin θ ^ 2 ≠ -(σ ^ 2 / m) *
      ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (X + σ • α.1) * g X (X + σ • α.1)) ∂sphereMeasure) := by
  dsimp only; set X : Vec3 := sphPoint R_sph θ φ; have h2Rσ : 0 < 2 * R_sph * σ := by positivity
  have hclosed : IsClosed (sphereBallDomain R_sph) := by
    rw [sphereBallDomain_def]; exact Metric.isClosed_closedBall
  let U : Set (Metric.sphere (0 : Vec3) 1) := {α | ‖X + σ • α.1‖ < R_sph}
  have hUne : U.Nonempty := ⟨⟨-eR θ φ, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eR]⟩, by
    change ‖sphPoint R_sph θ φ + σ • (-eR θ φ)‖ < R_sph
    rw [show sphPoint R_sph θ φ + σ • (-eR θ φ) = (R_sph - σ) • eR θ φ by
      rw [sphPoint_eq, smul_neg, sub_smul]; rfl, norm_smul, norm_eR, mul_one, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hint_pos := neg_integral_sphereMeasure_domainCorr_pos hclosed
    (sphPoint_mem_sphereBallDomain hR_sph.le le_rfl θ φ) σ (eR θ φ) hρ_cont hρ_pos hg₂_cont hg₂_pos
    (fun α hY ↦ by
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (mem_sphereBallDomain_iff.mp hY) 2
      rw [(shifted_sphPoint_identities R_sph θ φ σ (mem_sphere_zero_iff_norm.mp α.2)).1] at hsq_le
      nlinarith [sq_nonneg σ])
    (isOpen_lt (by fun_prop) continuous_const) hUne
    (fun α hα ↦ by
      have hlt : ‖X + σ • α.1‖ < R_sph := hα; refine ⟨mem_sphereBallDomain_iff.mpr hlt.le, ?_⟩
      have hsq_lt := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [(shifted_sphPoint_identities R_sph θ φ σ (mem_sphere_zero_iff_norm.mp α.2)).1] at hsq_lt
      nlinarith [sq_nonneg σ])
  have hrhs_pos : 0 < -(σ ^ 2 / m) * ∫ α, ⟪α.1, eR θ φ⟫ *
      (ρ (X + σ • α.1) * domainCorr (sphereBallDomain R_sph) g₂ X (X + σ • α.1))
      ∂sphereMeasure := by rw [neg_mul, ← mul_neg]; exact mul_pos (by positivity) hint_pos
  refine ⟨hrhs_pos, fun ωz heq ↦ ?_⟩
  have h1 : 0 ≤ (R_sph * ωz ^ 2 / (R * T)) * Real.sin θ ^ 2 := by positivity
  linarith

/-- Subcase 2b (`Note20231128.tex`, lines 928–943, Eq. (57)): when $\rho$ depends only on
$\|\bm{Y}\|$ and $g_2$ is invariant under linear isometries fixing $\bm{X}$, $\partial_\theta \rho
= 0$, `\eqref{eq:sp2a}` RHS vanishes, $\theta = \pi/4$ forces $\omega_z = 0$, and `\eqref{eq:sp1a}`
reduces to Eq. (57). -/
theorem sphere_subcase_2b {R_sph r σ m R T ωz : ℝ} {ρ_rad : ℝ → ℝ} {ρ : Vec3 → ℝ}
    {g₂ : Vec3 → Vec3 → ℝ} (hr : 0 < r) (hR : 0 < R) (hT : 0 < T) (hρ_rad : ∀ Y, ρ Y = ρ_rad ‖Y‖)
    (hg₂_iso : ∀ (θ φ : ℝ) (T_iso : Vec3 ≃ₗᵢ[ℝ] Vec3) (V : Vec3),
      T_iso (sphPoint r θ φ) = sphPoint r θ φ →
      g₂ (sphPoint r θ φ) (sphPoint r θ φ + T_iso V) =
        g₂ (sphPoint r θ φ) (sphPoint r θ φ + V)) :
    let g := domainCorr (sphereBallDomain R_sph) g₂
    (∀ θ φ : ℝ, HasDerivAt (fun θ' ↦ ρ (sphPoint r θ' φ)) 0 θ) ∧
    (∀ θ φ : ℝ, ∫ α, ⟪α.1, eTheta θ φ⟫ *
      (ρ (sphPoint r θ φ + σ • α.1) * g (sphPoint r θ φ) (sphPoint r θ φ + σ • α.1))
      ∂sphereMeasure = 0) ∧
    (∀ (φ dρ_dθ : ℝ), HasDerivAt (fun θ' ↦ ρ (sphPoint r θ' φ)) dρ_dθ (Real.pi / 4) →
      -(r * ωz ^ 2 / (R * T)) * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) +
        (1 / r) * (dρ_dθ / ρ (sphPoint r (Real.pi / 4) φ)) =
      -(σ ^ 2 / m) * ∫ α, ⟪α.1, eTheta (Real.pi / 4) φ⟫ * (ρ (sphPoint r (Real.pi / 4) φ + σ • α.1)
        * g (sphPoint r (Real.pi / 4) φ) (sphPoint r (Real.pi / 4) φ + σ • α.1)) ∂sphereMeasure →
      ωz = 0) ∧
    (ωz = 0 → ∀ (θ φ dρ_dr : ℝ),
      -(r * ωz ^ 2 / (R * T)) * Real.sin θ ^ 2 + dρ_dr / ρ (sphPoint r θ φ) = -(σ ^ 2 / m) *
        ∫ α, ⟪α.1, eR θ φ⟫ * (ρ (sphPoint r θ φ + σ • α.1) *
          g (sphPoint r θ φ) (sphPoint r θ φ + σ • α.1)) ∂sphereMeasure →
      dρ_dr / ρ (sphPoint r θ φ) = -(σ ^ 2 / m) * ∫ α, ⟪α.1, eR θ φ⟫ *
        (ρ (sphPoint r θ φ + σ • α.1) * g (sphPoint r θ φ) (sphPoint r θ φ + σ • α.1))
        ∂sphereMeasure) := by
  dsimp only
  have hd_theta : ∀ θ φ : ℝ, HasDerivAt (fun θ' ↦ ρ (sphPoint r θ' φ)) 0 θ := fun θ φ ↦ by
    rw [show (fun θ' ↦ ρ (sphPoint r θ' φ)) = fun _ ↦ ρ_rad r from funext fun _ ↦ by
      rw [hρ_rad, sphPoint_eq, norm_smul, norm_eR, mul_one, Real.norm_eq_abs, abs_of_pos hr]]
    exact hasDerivAt_const θ (ρ_rad r)
  have hint_theta : ∀ θ φ : ℝ, ∫ α, ⟪α.1, eTheta θ φ⟫ * (ρ (sphPoint r θ φ + σ • α.1) *
      domainCorr (sphereBallDomain R_sph) g₂ (sphPoint r θ φ) (sphPoint r θ φ + σ • α.1))
      ∂sphereMeasure = 0 := fun θ φ ↦ by
    set X : Vec3 := sphPoint r θ φ
    let H : Vec3 ≃ₗᵢ[ℝ] Vec3 := unitReflect (eTheta θ φ) (norm_eTheta θ φ)
    have hHX : H X = X := by
      dsimp only [H, X]; rw [unitReflect_apply, sphPoint_eq, inner_smul_left, inner_eR_eTheta]; simp
    exact integral_sphereMeasure_eq_zero_of_odd H (fun v ↦ ⟪v, eTheta θ φ⟫ *
      (ρ (X + σ • v) * domainCorr (sphereBallDomain R_sph) g₂ X (X + σ • v))) fun v ↦ by
      have hH_theta : ⟪H v, eTheta θ φ⟫ = -⟪v, eTheta θ φ⟫ := by
        dsimp only [H]; rw [unitReflect_apply, inner_sub_left, inner_smul_left,
          real_inner_self_eq_norm_sq, norm_eTheta]; simp only [conj_trivial, one_pow]; ring
      have hshift1 : X + σ • H v = X + H (σ • v) := by rw [map_smul]
      have hshift2 : X + H (σ • v) = H (X + σ • v) := by rw [map_add, hHX]
      have hρ_eq : ρ (X + H (σ • v)) = ρ (X + σ • v) := by rw [hshift2, hρ_rad, hρ_rad, H.norm_map]
      have hg_eq := domainCorr_sphereBallDomain_of_linearIsometry_fixing R_sph H hHX
        (hg₂_iso θ φ H (σ • v) hHX)
      rw [hH_theta, hshift1, hρ_eq, hg_eq, neg_mul]
  refine ⟨hd_theta, hint_theta, fun φ dρ_dθ hderiv heq ↦ ?_, fun hω0 θ φ dρ_dr heq ↦ ?_⟩
  · rw [hderiv.unique (hd_theta (Real.pi / 4) φ), hint_theta (Real.pi / 4) φ, zero_div, mul_zero,
      add_zero, mul_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      show -(r * ωz ^ 2 / (R * T)) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) =
        -(r / (2 * R * T)) * ωz ^ 2 by
        linear_combination -(r * ωz ^ 2 / (4 * R * T)) * Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
      at heq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr (by positivity)))
  · rw [hω0] at heq; simpa using heq

end Papers.arxiv_2312_03183
