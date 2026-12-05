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
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Admissible Local Maxwellians on an Unbounded Spatial Domain

This module formalizes Section 4.1 (`\label{sec:ubd}`, lines 601–704) of Shigeru Takata and Aoto
Takahashi, *Note on the summational invariant and corresponding local Maxwellian for the Enskog
equation* (`arXiv:2312.03183`, `Note20231128.tex`), classifying rigid-flow local Maxwellian
solutions of the Enskog equation on $D = \mathbb{R}^3$ under spatially uniform density (Case 1)
and cylindrical axial symmetry about the $z$-axis (Case 2, Subcases 2a–2d).

## Main declarations

* `domainCorr_univ`, `sphere_integral_const_corr_eq_zero`: unbounded correlation identity and
  vanishing of direction-independent spherical collision integrals.
* `unbounded_uniform_density_rigidity`, `unbounded_uniform_density_rigidity_modifiedPairCorr`,
  `satisfiesEnskogEqOn_univ_uniform_maxwellian`,
  `satisfiesEnskogEqOn_univ_boltzmannEnskog_uniform_maxwellian`,
  `satisfiesEnskogEqOn_univ_modifiedPairCorr_uniform_maxwellian`,
  `satisfiesEnskogEqOn_univ_modifiedPairCorr_ideal_maxwellian`: Case 1 rigidity and global
  non-vacuity witnesses on $\mathbb{R}^3$.
* `eq_meridianReflect_of_cyl_inv`, `eq_meridianReflect_of_zRot_inv`, `gradVec_axisymmetric_cyl`,
  `unbounded_cylindrical_system_iff`, `cyl3_rhs_integral_eq_zero_of_meridianReflect`,
  `unbounded_cyl_omega_const`: Case 2 cylindrical system and constancy of $\omega_z$.
* `horizInvert`, `modifiedPairCorr_closedBall_horizInvert_of_z_only`,
  `modifiedPairCorr_centeredCylinder_horizInvert_of_z_only`,
  `modifiedPairCorr_tendsto_horizInvert_of_z_only`, `unbounded_cyl_subcase_2a`,
  `shiftedCylRadius`, `cyl2_rhs_integral_eq_zero_of_axialReflect`, `unbounded_cyl_subcase_2b`,
  `unbounded_cyl_subcase_2c`, `unbounded_cyl_subcase_2d_cyl1`, `unbounded_cyl_subcase_2d`:
  Subcases 2a–2d.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`):
  - Preamble & Case 1, `\label{eq:Xind1}`–`\label{eq:Xind2}` (lines 601–617): `domainCorr_univ`,
    `sphere_integral_const_corr_eq_zero`, `unbounded_uniform_density_rigidity`,
    `unbounded_uniform_density_rigidity_modifiedPairCorr`,
    `satisfiesEnskogEqOn_univ_uniform_maxwellian`,
    `satisfiesEnskogEqOn_univ_boltzmannEnskog_uniform_maxwellian`,
    `satisfiesEnskogEqOn_univ_modifiedPairCorr_uniform_maxwellian`,
    `satisfiesEnskogEqOn_univ_modifiedPairCorr_ideal_maxwellian`.
  - Case 2, `\label{eq:cyl1}`–`\label{eq:cyl4}` & $\omega = \mathrm{const}$ (lines 619–651):
    `eq_meridianReflect_of_cyl_inv`, `eq_meridianReflect_of_zRot_inv`, `gradVec_axisymmetric_cyl`,
    `unbounded_cylindrical_system_iff`, `shiftedCylRadius`, `shiftedCylRadius_eq_sqrt_xy`,
    `shiftedCylRadius_sphere_eq`, `cyl3_rhs_integral_eq_zero_of_meridianReflect`,
    `unbounded_cyl_omega_const`.
  - Subcases 2a–2d, `\label{eq:ubd_tube}` (lines 654–701): `horizInvert`,
    `modifiedPairCorr_closedBall_horizInvert_of_z_only`,
    `modifiedPairCorr_centeredCylinder_horizInvert_of_z_only`,
    `modifiedPairCorr_tendsto_horizInvert_of_z_only`, `unbounded_cyl_subcase_2a`,
    `cyl2_rhs_integral_eq_zero_of_axialReflect`, `unbounded_cyl_subcase_2b`,
    `unbounded_cyl_subcase_2c`, `unbounded_cyl_subcase_2d_cyl1`, `unbounded_cyl_subcase_2d`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03183

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f df : ℝ → E} (hf : ∀ s, HasDerivAt f (df s) s) (hdf : ∀ s, df s = 0) (t t₀ : ℝ) :
    f t = f t₀ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ by rw [(hf s).deriv, hdf s]) t t₀

private lemma integral_sphere_odd_inner (R : Vec3 ≃ₗᵢ[ℝ] Vec3) (e X : Vec3) (σ : ℝ)
    (ρ : Vec3 → ℝ) (g₂ : Vec3 → Vec3 → ℝ) (he : ∀ v : Vec3, ⟪R v, e⟫ = -⟪v, e⟫)
    (hρ : ∀ v : Vec3, ρ (X + σ • R v) = ρ (X + σ • v))
    (hg : ∀ v : Vec3, g₂ X (X + σ • R v) = g₂ X (X + σ • v)) :
    ∫ α : Metric.sphere (0 : Vec3) 1,
      ⟪(α.1 : Vec3), e⟫ * ρ (X + σ • α.1) * g₂ X (X + σ • α.1) ∂sphereMeasure = 0 := by
  have h1 := integral_sphereMeasure_linearIsometryEquiv R
    (fun v : Vec3 ↦ ⟪v, e⟫ * ρ (X + σ • v) * g₂ X (X + σ • v))
  have hodd : (fun α : Metric.sphere (0 : Vec3) 1 ↦
      ⟪R α.1, e⟫ * ρ (X + σ • R α.1) * g₂ X (X + σ • R α.1)) =
      fun α ↦ -(⟪(α.1 : Vec3), e⟫ * ρ (X + σ • α.1) * g₂ X (X + σ • α.1)) :=
    funext fun α ↦ by rw [he α.1, hρ α.1, hg α.1]; ring
  rw [hodd, integral_neg] at h1; linarith

/-! ### 1. Unbounded domain correlation replacement -/

/-- On $\mathbb{R}^3$, $\chi_D \equiv 1$ and `domainCorr Set.univ g₂` coincides with `g₂`. -/
@[simp] theorem domainCorr_univ (g₂ : Vec3 → Vec3 → ℝ) (X Y : Vec3) :
    domainCorr Set.univ g₂ X Y = g₂ X Y :=
  domainCorr_of_mem g₂ (mem_univ X) (mem_univ Y)

/-! ### 2. Case 1: Spatially uniform density on $\mathbb{R}^3$ -/

/-- When $g_2(\bm{X}, \bm{X} + \sigma \bm{\alpha})$ is independent of $\bm{\alpha} \in S^2$, the
spherical collision vector integral vanishes identically. -/
theorem sphere_integral_const_corr_eq_zero {σ : ℝ} {g₂ : Vec3 → Vec3 → ℝ} {X : Vec3} {g₀ : ℝ}
    (hg₂ : ∀ α : Metric.sphere (0 : Vec3) 1, g₂ X (X + σ • α.1) = g₀) (ρ_val : ℝ) :
    ∫ α : Metric.sphere (0 : Vec3) 1,
      (ρ_val * g₂ X (X + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure = 0 := by
  have hcongr : (fun α : Metric.sphere (0 : Vec3) 1 ↦ (ρ_val * g₂ X (X + σ • α.1)) • (α.1 : Vec3)) =
      fun α ↦ (ρ_val * g₀) • (α.1 : Vec3) := funext fun α ↦ by rw [hg₂ α]
  rw [hcongr, integral_smul, integral_sphereMeasure_id, smul_zero]

private lemma const_corr_symm_and_int {σ : ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ} {g₀ : ℝ → Vec3 → ℝ}
    (hg₂_symm : ∀ (t : ℝ) (X Y : Vec3), g₂ t X Y = g₂ t Y X)
    (hg₂_const : ∀ (t : ℝ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      g₂ t X (X + σ • α.1) = g₀ t X) (ρ : ℝ → ℝ) :
    (∀ t : ℝ, ∀ X ∈ (Set.univ : Set Vec3), ∀ α : Metric.sphere (0 : Vec3) 1,
      domainCorr Set.univ (g₂ t) (X + σ • α.1) X = domainCorr Set.univ (g₂ t) X (X + σ • α.1)) ∧
    (∀ t : ℝ, ∀ X ∈ (Set.univ : Set Vec3), Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      domainCorr Set.univ (g₂ t) (X + σ • α.1) X * ρ t) sphereMeasure) := by
  refine ⟨fun t X _ α ↦ by simp [hg₂_symm t (X + σ • α.1) X], fun t X _ ↦ ?_⟩
  have hfun : (fun α : Metric.sphere (0 : Vec3) 1 ↦
      domainCorr Set.univ (g₂ t) (X + σ • α.1) X * ρ t) = fun _ ↦ g₀ t X * ρ t :=
    funext fun α ↦ by rw [domainCorr_univ, hg₂_symm t (X + σ • α.1) X, hg₂_const t X α]
  rw [hfun]; exact integrable_const _

/-- Rigidity of spatially uniform rigid-flow local Maxwellian solutions of the Enskog equation on
$\mathbb{R}^3$: if $\rho(t) > 0$, $T(t) > 0$, $R > 0$, and the symmetric pair correlation function
$g_2(t, \bm{X}, \bm{X} + \sigma \bm{\alpha})$ is independent of $\bm{\alpha} \in S^2$, then $T$ and
$\rho$ are constant in time, the spherical collision integral vanishes, both decoupled translational
and rotational ODEs hold, $\bm{\omega}(t) = \bm{0}$, and $\bm{u}(t) = \bm{u}(0)$ is constant. -/
theorem unbounded_uniform_density_rigidity {σ m R : ℝ} (hR : 0 < R)
    {g₂ : ℝ → Vec3 → Vec3 → ℝ} {g₀ : ℝ → Vec3 → ℝ}
    {ρ dρ_dt T dT_dt : ℝ → ℝ} {u du_dt ω dω_dt : ℝ → Vec3}
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (hT_pos : ∀ t : ℝ, 0 < T t)
    (hρ_t : ∀ t : ℝ, HasDerivAt ρ (dρ_dt t) t) (hT_t : ∀ t : ℝ, HasDerivAt T (dT_dt t) t)
    (hu_t : ∀ t : ℝ, HasDerivAt u (du_dt t) t) (hω_t : ∀ t : ℝ, HasDerivAt ω (dω_dt t) t)
    (hg₂_symm : ∀ (t : ℝ) (X Y : Vec3), g₂ t X Y = g₂ t Y X)
    (hg₂_const : ∀ (t : ℝ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      g₂ t X (X + σ • α.1) = g₀ t X)
    (hens : SatisfiesEnskogEqOn Set.univ σ m (fun t X Y ↦ domainCorr Set.univ (g₂ t) X Y)
      (fun t X ξ ↦ localMaxwellian (ρ t) R (T t) (rigidFlowVel (u t) (ω t) X) ξ)) :
    (∀ t : ℝ, dT_dt t = 0 ∧ T t = T 0) ∧ (∀ t : ℝ, dρ_dt t = 0 ∧ ρ t = ρ 0) ∧
    (∀ (t : ℝ) (X : Vec3), ∫ α : Metric.sphere (0 : Vec3) 1,
      (ρ t * domainCorr Set.univ (g₂ t) X (X + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure = 0) ∧
    (∀ t : ℝ, du_dt t + crossVec (u t) (ω t) = 0) ∧
    (∀ (t : ℝ) (X : Vec3), crossVec X (dω_dt t) + ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X = 0) ∧
    (∀ t : ℝ, ω t = 0 ∧ dω_dt t = 0 ∧ du_dt t = 0 ∧ u t = u 0) := by
  obtain ⟨hg_symm, hgρ_int⟩ := const_corr_symm_and_int hg₂_symm hg₂_const ρ
  obtain ⟨hdT, hρ_eq, hmom⟩ := (satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff univ_nonempty
    hR (fun t _ _ ↦ hρ_pos t) hT_pos (fun t _ _ ↦ hρ_t t) (fun t X _ ↦ hasFDerivAt_const (ρ t) X)
    hT_t hu_t hω_t hg_symm hgρ_int).mp hens
  have hdρ : ∀ t : ℝ, dρ_dt t = 0 := fun t ↦ by simpa using hρ_eq t 0 (mem_univ 0)
  have hcol_zero : ∀ (t : ℝ) (X : Vec3), ∫ α : Metric.sphere (0 : Vec3) 1,
      (ρ t * domainCorr Set.univ (g₂ t) X (X + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure = 0 :=
    fun t X ↦ by
      simp only [domainCorr_univ]; exact sphere_integral_const_corr_eq_zero (hg₂_const t X) (ρ t)
  have hmom_simp : ∀ (t : ℝ) (X : Vec3), du_dt t + crossVec (u t) (ω t) + crossVec X (dω_dt t) +
      ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X = 0 := fun t X ↦ by
    have hm := hmom t X (mem_univ X)
    rwa [gradVec_zero, smul_zero, add_zero, hcol_zero t X, smul_zero] at hm
  have hxind1 : ∀ t : ℝ, du_dt t + crossVec (u t) (ω t) = 0 := fun t ↦ by
    simpa only [crossVec_zero_left, inner_zero_left, zero_smul, smul_zero, add_zero, sub_zero]
      using hmom_simp t 0
  have hxind2 : ∀ (t : ℝ) (X : Vec3),
      crossVec X (dω_dt t) + ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X = 0 := fun t X ↦ by
    have hm := hmom_simp t X; rwa [hxind1 t, zero_add] at hm
  have hω_zero : ∀ t : ℝ, ω t = 0 := fun t ↦
    eq_zero_of_forall_crossVec_add_double_crossVec_eq_zero (ω := ω t) (dω := dω_dt t) fun X ↦ by
      rw [crossVec_crossVec (ω t) (ω t) X, real_inner_self_eq_norm_sq, real_inner_comm X (ω t),
        ← add_sub_assoc]; exact hxind2 t X
  have hdω_zero : ∀ t : ℝ, dω_dt t = 0 := fun t ↦
    (hω_t t).unique (by rw [funext hω_zero]; exact hasDerivAt_const t 0)
  have hdu_zero : ∀ t : ℝ, du_dt t = 0 := fun t ↦ by
    have h1 := hxind1 t; rwa [hω_zero t, crossVec_zero_right, add_zero] at h1
  exact ⟨fun t ↦ ⟨hdT t, eq_of_hasDerivAt_zero hT_t hdT t 0⟩,
    fun t ↦ ⟨hdρ t, eq_of_hasDerivAt_zero hρ_t hdρ t 0⟩, hcol_zero, hxind1, hxind2,
    fun t ↦ ⟨hω_zero t, hdω_zero t, hdu_zero t, eq_of_hasDerivAt_zero hu_t hdu_zero t 0⟩⟩

/-- Thermodynamic-limit specialization of `unbounded_uniform_density_rigidity` to any symmetric
pair correlation function `g₂` obtained as the `R_box k → ∞` limit of centered-ball
`modifiedPairCorr`s for spatially uniform weight $w_0(t)$ and density $\rho(t)$. -/
theorem unbounded_uniform_density_rigidity_modifiedPairCorr {σ m R : ℝ} (hR : 0 < R)
    {w₀ : ℝ → ℝ} {R_box : ℕ → ℝ} {M : ℕ → ℕ}
    {g₂ : ℝ → Vec3 → Vec3 → ℝ} {g₀ : ℝ → ℝ}
    {ρ dρ_dt T dT_dt : ℝ → ℝ} {u du_dt ω dω_dt : ℝ → Vec3}
    (hρ_pos : ∀ t : ℝ, 0 < ρ t) (hT_pos : ∀ t : ℝ, 0 < T t)
    (hρ_t : ∀ t : ℝ, HasDerivAt ρ (dρ_dt t) t) (hT_t : ∀ t : ℝ, HasDerivAt T (dT_dt t) t)
    (hu_t : ∀ t : ℝ, HasDerivAt u (du_dt t) t) (hω_t : ∀ t : ℝ, HasDerivAt ω (dω_dt t) t)
    (hg₂_symm : ∀ (t : ℝ) (X Y : Vec3), g₂ t X Y = g₂ t Y X)
    (hg₂_lim : ∀ (t : ℝ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
        σ m (fun _ ↦ w₀ t) (fun _ ↦ ρ t) (M k) X (X + σ • α.1))
        Filter.atTop (nhds (g₂ t X (X + σ • α.1))))
    (hg₀_lim : ∀ t : ℝ,
      Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall 0 (R_box k))
        σ m (fun _ ↦ w₀ t) (fun _ ↦ ρ t) (M k) 0 (σ • eZ))
        Filter.atTop (nhds (g₀ t)))
    (hens : SatisfiesEnskogEqOn Set.univ σ m (fun t X Y ↦ domainCorr Set.univ (g₂ t) X Y)
      (fun t X ξ ↦ localMaxwellian (ρ t) R (T t) (rigidFlowVel (u t) (ω t) X) ξ)) :
    (∀ t : ℝ, dT_dt t = 0 ∧ T t = T 0) ∧ (∀ t : ℝ, dρ_dt t = 0 ∧ ρ t = ρ 0) ∧
    (∀ t : ℝ, ω t = 0 ∧ dω_dt t = 0 ∧ du_dt t = 0 ∧ u t = u 0) := by
  obtain ⟨hT, hρ, _, _, _, hvel⟩ := unbounded_uniform_density_rigidity (g₀ := fun t _ ↦ g₀ t) hR
    hρ_pos hT_pos hρ_t hT_t hu_t hω_t hg₂_symm (fun t X α ↦ modifiedPairCorr_tendsto_of_const
      (fun _ ↦ rfl) (fun _ ↦ rfl) (hg₂_lim t) (hg₀_lim t) X α) hens
  exact ⟨hT, hρ, hvel⟩

/-- Global non-vacuity on $\mathbb{R}^3$: any stationary uniform drifting Maxwellian with
$\rho_0 > 0$, $R > 0$, $T_0 > 0$, and constant drift velocity $\bm{u}_0 \in \mathbb{R}^3$ satisfies
the Enskog kinetic equation on $\mathbb{R}^3$ for every symmetric pair correlation function with
direction-independent contact values. -/
theorem satisfiesEnskogEqOn_univ_uniform_maxwellian (σ m : ℝ) {ρ₀ R T₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hR : 0 < R) (hT₀ : 0 < T₀) (u₀ : Vec3)
    {g₂ : ℝ → Vec3 → Vec3 → ℝ} {g₀ : ℝ → Vec3 → ℝ}
    (hg₂_symm : ∀ (t : ℝ) (X Y : Vec3), g₂ t X Y = g₂ t Y X)
    (hg₂_const : ∀ (t : ℝ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      g₂ t X (X + σ • α.1) = g₀ t X) :
    SatisfiesEnskogEqOn Set.univ σ m (fun t X Y ↦ domainCorr Set.univ (g₂ t) X Y)
      (fun _ _ ξ ↦ localMaxwellian ρ₀ R T₀ u₀ ξ) := by
  rw [show (fun (_ : ℝ) (_ : Vec3) (ξ : Vec3) ↦ localMaxwellian ρ₀ R T₀ u₀ ξ) =
      fun _ X ξ ↦ localMaxwellian ρ₀ R T₀ (rigidFlowVel u₀ 0 X) ξ from
    funext fun _ ↦ funext fun X ↦ funext fun ξ ↦ by
      rw [rigidFlowVel_def, crossVec_zero_right, add_zero]]
  obtain ⟨hg_symm, hgρ_int⟩ := const_corr_symm_and_int hg₂_symm hg₂_const (fun _ ↦ ρ₀)
  refine (satisfiesEnskogEqOn_localMaxwellian_rigidFlowVel_iff univ_nonempty hR
    (fun _ _ _ ↦ hρ₀) (fun _ ↦ hT₀) (fun t _ _ ↦ hasDerivAt_const t ρ₀)
    (fun _ X _ ↦ hasFDerivAt_const ρ₀ X) (fun t ↦ hasDerivAt_const t T₀)
    (fun t ↦ hasDerivAt_const t u₀) (fun t ↦ hasDerivAt_const t (0 : Vec3))
    hg_symm hgρ_int).mpr ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun t X _ ↦ ?_⟩
  simp only [crossVec_zero_right, inner_zero_right, zero_smul, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, gradVec_zero, smul_zero, add_zero,
    sub_zero, domainCorr_univ]
  rw [sphere_integral_const_corr_eq_zero (hg₂_const t X) ρ₀, smul_zero]

/-- Stationary uniform drifting Maxwellian solution of the Boltzmann--Enskog equation
($g_2 \equiv 1$) on $\mathbb{R}^3$. -/
theorem satisfiesEnskogEqOn_univ_boltzmannEnskog_uniform_maxwellian (σ m : ℝ)
    {ρ₀ R T₀ : ℝ} (hρ₀ : 0 < ρ₀) (hR : 0 < R) (hT₀ : 0 < T₀) (u₀ : Vec3) :
    SatisfiesEnskogEqOn Set.univ σ m (fun _ X Y ↦ domainCorr Set.univ (fun _ _ ↦ (1 : ℝ)) X Y)
      (fun _ _ ξ ↦ localMaxwellian ρ₀ R T₀ u₀ ξ) :=
  satisfiesEnskogEqOn_univ_uniform_maxwellian σ m hρ₀ hR hT₀ u₀ (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Stationary uniform drifting Maxwellian solution of the Enskog equation on $\mathbb{R}^3$ for
any symmetric pair correlation function `g₂` obtained as the `R_box k → ∞` thermodynamic limit of
centered-ball `modifiedPairCorr`s for spatially constant weight $w_0(t)$ and density $\rho_0$. -/
theorem satisfiesEnskogEqOn_univ_modifiedPairCorr_uniform_maxwellian (σ m : ℝ)
    {ρ₀ R T₀ : ℝ} (hρ₀ : 0 < ρ₀) (hR : 0 < R) (hT₀ : 0 < T₀) (u₀ : Vec3)
    {w₀ : ℝ → ℝ} {R_box : ℕ → ℝ} {M : ℕ → ℕ}
    {g₂ : ℝ → Vec3 → Vec3 → ℝ} {g₀ : ℝ → ℝ}
    (hg₂_symm : ∀ (t : ℝ) (X Y : Vec3), g₂ t X Y = g₂ t Y X)
    (hg₂_lim : ∀ (t : ℝ) (X : Vec3) (α : Metric.sphere (0 : Vec3) 1),
      Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
        σ m (fun _ ↦ w₀ t) (fun _ ↦ ρ₀) (M k) X (X + σ • α.1))
        Filter.atTop (nhds (g₂ t X (X + σ • α.1))))
    (hg₀_lim : ∀ t : ℝ,
      Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall 0 (R_box k))
        σ m (fun _ ↦ w₀ t) (fun _ ↦ ρ₀) (M k) 0 (σ • eZ))
        Filter.atTop (nhds (g₀ t))) :
    SatisfiesEnskogEqOn Set.univ σ m (fun t X Y ↦ domainCorr Set.univ (g₂ t) X Y)
      (fun _ _ ξ ↦ localMaxwellian ρ₀ R T₀ u₀ ξ) :=
  satisfiesEnskogEqOn_univ_uniform_maxwellian (g₀ := fun t _ ↦ g₀ t) σ m hρ₀ hR hT₀ u₀ hg₂_symm
    (fun t X α ↦ modifiedPairCorr_tendsto_of_const (fun _ ↦ rfl) (fun _ ↦ rfl) (hg₂_lim t)
      (hg₀_lim t) X α)

/-- Non-vacuous ideal-gas ($\sigma = 0$) thermodynamic-limit witness for
`satisfiesEnskogEqOn_univ_modifiedPairCorr_uniform_maxwellian`: with $w_0, \rho_0, m > 0$ and
$R_k = \bigl(\frac{3 m (k + 2)}{4\pi\rho_0}\bigr)^{1/3}$, every finite-volume partition function
`partitionPhi` is strictly positive, every finite-volume `modifiedPairCorr` converges to $1$, and
the limiting pair correlation $g_2 \equiv 1$ admits the stationary uniform drifting Maxwellian
solution on $\mathbb{R}^3$. -/
theorem satisfiesEnskogEqOn_univ_modifiedPairCorr_ideal_maxwellian {w₀ ρ₀ m R T₀ : ℝ}
    (hw₀ : 0 < w₀) (hρ₀ : 0 < ρ₀) (hm : 0 < m) (hR : 0 < R) (hT₀ : 0 < T₀) (u₀ : Vec3) :
    let R_box : ℕ → ℝ := fun k ↦
      ((3 * m * ((k + 2 : ℕ) : ℝ)) / (4 * Real.pi * ρ₀)) ^ ((1 : ℝ) / 3)
    (∀ (X : Vec3) (k : ℕ),
      0 < partitionPhi (Metric.closedBall X (R_box k)) 0 (fun _ ↦ w₀) (k + 2)) ∧
    (∀ (X X₁ X₂ : Vec3), Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      0 m (fun _ ↦ w₀) (fun _ ↦ ρ₀) k X₁ X₂) Filter.atTop (nhds 1)) ∧
    SatisfiesEnskogEqOn Set.univ 0 m (fun _ X Y ↦ domainCorr Set.univ (fun _ _ ↦ (1 : ℝ)) X Y)
      (fun _ _ ξ ↦ localMaxwellian ρ₀ R T₀ u₀ ξ) := by
  intro R_box
  have hwit := fun X X₁ X₂ ↦ modifiedPairCorr_closedBall_ideal_tendsto_one hw₀ hρ₀ hm X X₁ X₂
  refine ⟨fun X k ↦ (hwit X 0 0).1 k, fun X X₁ X₂ ↦ (hwit X X₁ X₂).2, ?_⟩
  exact satisfiesEnskogEqOn_univ_modifiedPairCorr_uniform_maxwellian (w₀ := fun _ ↦ w₀)
    (R_box := R_box) (M := id) (g₀ := fun _ ↦ (1 : ℝ)) 0 m hρ₀ hR hT₀ u₀
    (fun _ _ _ ↦ rfl) (fun _ X α ↦ (hwit X X (X + 0 • α.1)).2) (fun _ ↦ (hwit 0 0 (0 • eZ)).2)

/-! ### 3. Case 2: Cylindrical symmetry, gradient decomposition, and scalar projection -/

@[simp] private lemma cylPoint_zero (P φ z : ℝ) : (cylPoint P φ z) 0 = P * Real.cos φ := by
  simp [cylPoint_def]
@[simp] private lemma cylPoint_one (P φ z : ℝ) : (cylPoint P φ z) 1 = P * Real.sin φ := by
  simp [cylPoint_def]
@[simp] private lemma cylPoint_two (P φ z : ℝ) : (cylPoint P φ z) 2 = z := by simp [cylPoint_def]

private lemma xy_eq_zero_of_sqrt_eq_zero {Y : Vec3} (hr : Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2) = 0) :
    Y 0 = 0 ∧ Y 1 = 0 := by
  have hsum : Y 0 ^ 2 + Y 1 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
  exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (Y 0), sq_nonneg (Y 1)]),
    sq_eq_zero_iff.mp (by linarith [sq_nonneg (Y 0), sq_nonneg (Y 1)])⟩

private lemma exists_cylPoint_of_xy_ne_zero {Y : Vec3} (hr : Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2) ≠ 0) :
    ∃ φ : ℝ, Y = cylPoint (Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2)) φ (Y 2) := by
  set r : ℝ := Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2); let w : ℂ := ⟨Y 0, Y 1⟩
  have hw_norm : ‖w‖ = r := by rw [Complex.norm_def]; dsimp [w, r, Complex.normSq]; congr 1; ring
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rwa [hw_norm])
  refine ⟨w.arg, ?_⟩; rw [cylPoint_def, Complex.cos_arg hw_ne, Complex.sin_arg w, hw_norm]
  exact vec3_ext (by simp only [Matrix.cons_val_zero]; exact (mul_div_cancel₀ (Y 0) hr).symm)
    (by simp only [Matrix.cons_val_one]; exact (mul_div_cancel₀ (Y 1) hr).symm) rfl

private lemma exists_zRot_eq_cylPoint (Y : Vec3) :
    ∃ ψ : ℝ, zRot ψ Y = cylPoint (Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2)) 0 (Y 2) := by
  set r : ℝ := Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2)
  by_cases hr : r = 0
  · obtain ⟨h0, h1⟩ := xy_eq_zero_of_sqrt_eq_zero hr
    refine ⟨0, ?_⟩; rw [zRot_apply, cylPoint_def, hr]; apply vec3_ext <;> simp [h0, h1]
  · obtain ⟨φ, hφ⟩ := exists_cylPoint_of_xy_ne_zero hr
    have hcs := Real.cos_sq_add_sin_sq φ
    refine ⟨-φ, ?_⟩; conv_lhs => rw [hφ]
    rw [zRot_apply, cylPoint_def, cylPoint_def]
    exact vec3_ext (by simp; linear_combination r * hcs) (by simp; ring) rfl

/-- Any function on $\mathbb{R}^3$ depending only on $x^2 + y^2$ and $z$ is invariant under
`meridianReflect`. -/
theorem eq_meridianReflect_of_cyl_inv {f : Vec3 → ℝ}
    (hf : ∀ Y₁ Y₂ : Vec3,
      Y₁ 0 ^ 2 + Y₁ 1 ^ 2 = Y₂ 0 ^ 2 + Y₂ 1 ^ 2 → Y₁ 2 = Y₂ 2 → f Y₁ = f Y₂)
    (X Y : Vec3) : f (meridianReflect X Y) = f Y :=
  let ⟨hr, hz⟩ := meridianReflect_preserves_cylindrical X Y
  hf (meridianReflect X Y) Y hr hz

/-- Any function on $\mathbb{R}^3$ invariant under all rotations `zRot ψ` about the $z$-axis is
invariant under `meridianReflect`. -/
theorem eq_meridianReflect_of_zRot_inv {f : Vec3 → ℝ}
    (hf : ∀ (ψ : ℝ) (Y : Vec3), f (zRot ψ Y) = f Y) (X Y : Vec3) :
    f (meridianReflect X Y) = f Y := by
  refine eq_meridianReflect_of_cyl_inv (fun Y₁ Y₂ hr hz ↦ ?_) X Y
  obtain ⟨ψ₁, hψ₁⟩ := exists_zRot_eq_cylPoint Y₁; obtain ⟨ψ₂, hψ₂⟩ := exists_zRot_eq_cylPoint Y₂
  have hrad : Real.sqrt (Y₁ 0 ^ 2 + Y₁ 1 ^ 2) = Real.sqrt (Y₂ 0 ^ 2 + Y₂ 1 ^ 2) := by rw [hr]
  rw [← hf ψ₁ Y₁, hψ₁, hrad, hz, ← hψ₂, hf ψ₂ Y₂]

private lemma hasDerivAt_cylPoint_P (P φ z : ℝ) :
    HasDerivAt (fun P' : ℝ ↦ cylPoint P' φ z) (eP φ) P := by
  convert ((hasDerivAt_id P).smul_const (eP φ)).add_const (z • eZ) using 1
  · exact funext fun P' ↦ cylPoint_eq P' φ z
  · rw [one_smul]

private lemma hasDerivAt_cylPoint_z (P φ z : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ cylPoint P φ z') eZ z := by
  convert ((hasDerivAt_id z).smul_const eZ).const_add (P • eP φ) using 1
  · exact funext fun z' ↦ cylPoint_eq P φ z'
  · rw [one_smul]

/-- Cylindrical decomposition of the spatial Fréchet derivative and Riesz gradient of an
axisymmetric scalar field $\rho$ at $\mathrm{cylPoint}(P, \phi, z)$ for $P \neq 0$:
$\nabla_{\bm{X}} \rho = (\partial_P \rho)\bm{e}_P(\phi) + (\partial_z \rho)\bm{e}_z$ with vanishing
azimuthal directional derivative along $\bm{e}_\phi(\phi)$. -/
theorem gradVec_axisymmetric_cyl {ρ : Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {P φ z dρ_dP dρ_dz : ℝ}
    (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ (zRot ψ Y) = ρ Y) (hP : P ≠ 0)
    (hρ_X : HasFDerivAt ρ dρ_dX (cylPoint P φ z))
    (hρ_P : HasDerivAt (fun P' ↦ ρ (cylPoint P' φ z)) dρ_dP P)
    (hρ_z : HasDerivAt (fun z' ↦ ρ (cylPoint P φ z')) dρ_dz z) :
    dρ_dX (eP φ) = dρ_dP ∧ dρ_dX (ePhi φ) = 0 ∧ dρ_dX eZ = dρ_dz ∧
      gradVec dρ_dX = dρ_dP • eP φ + dρ_dz • eZ := by
  have hdP := (hρ_X.comp_hasDerivAt P (hasDerivAt_cylPoint_P P φ z)).unique hρ_P
  have hdz := (hρ_X.comp_hasDerivAt z (hasDerivAt_cylPoint_z P φ z)).unique hρ_z
  have hcyl_φ : HasDerivAt (fun ψ : ℝ ↦ zRot ψ (cylPoint P φ z)) (P • ePhi φ) 0 := by
    convert (((Real.hasDerivAt_cos 0).smul_const (P • eP φ)).add
        ((Real.hasDerivAt_sin 0).smul_const (P • ePhi φ))).add_const (z • eZ) using 1
    · refine funext fun ψ ↦ ?_
      rw [zRot_apply, cylPoint_def, eP_def, ePhi_def]; apply vec3_ext <;> simp <;> ring
    · rw [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add]
  have hz0 : zRot 0 (cylPoint P φ z) = cylPoint P φ z := by
    rw [zRot_apply]; apply vec3_ext <;> simp
  have hcomp_φ := (hz0.symm ▸ hρ_X).comp_hasDerivAt 0 hcyl_φ
  have hconst_φ : HasDerivAt (fun ψ : ℝ ↦ ρ (zRot ψ (cylPoint P φ z))) 0 0 := by
    rw [funext fun ψ ↦ haxis ψ (cylPoint P φ z)]; exact hasDerivAt_const 0 _
  have hP_Phi : P * dρ_dX (ePhi φ) = 0 := by
    have heq := hcomp_φ.unique hconst_φ; rwa [map_smul, smul_eq_mul] at heq
  have hdPhi : dρ_dX (ePhi φ) = 0 := (mul_eq_zero.mp hP_Phi).resolve_left hP
  refine ⟨hdP, hdPhi, hdz, ?_⟩
  conv_lhs => rw [vec3_decomp_cyl φ (gradVec dρ_dX)]
  rw [inner_gradVec, inner_gradVec, inner_gradVec, hdP, hdPhi, hdz, zero_smul, add_zero]

private lemma cyl_linComb_eq_iff (φ cP cPhi cZ : ℝ) (w : Vec3) :
    cP • eP φ + cPhi • ePhi φ + cZ • eZ = w ↔
      cZ = ⟪w, eZ⟫ ∧ cPhi = ⟪w, ePhi φ⟫ ∧ cP = ⟪w, eP φ⟫ := by
  refine ⟨?_, fun ⟨hZ, hPhi, hP⟩ ↦ by rw [hP, hPhi, hZ, ← vec3_decomp_cyl φ w]⟩
  rintro rfl; have hcs := Real.cos_sq_add_sin_sq φ
  refine ⟨?_, ?_, ?_⟩ <;> rw [eP_def, ePhi_def, inner_vec3_eq] <;> simp
  · linear_combination -cPhi * hcs
  · linear_combination -cP * hcs

private lemma inner_sphere_integral_alpha {c : ℝ} {h : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hh_int : Integrable h sphereMeasure) (e : Vec3) :
    ⟪-c • ∫ α : Metric.sphere (0 : Vec3) 1, (h α) • (α.1 : Vec3) ∂sphereMeasure, e⟫ =
      -c * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), e⟫ * h α ∂sphereMeasure := by
  have hvec_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦ (h α) • (α.1 : Vec3))
      sphereMeasure :=
    hh_int.norm.mono' (hh_int.aestronglyMeasurable.smul continuous_subtype_val.aestronglyMeasurable)
      (ae_of_all _ fun α ↦ by simp [norm_smul, mem_sphere_zero_iff_norm.mp α.2])
  rw [inner_smul_left, conj_trivial,
    real_inner_comm e (∫ α : Metric.sphere (0 : Vec3) 1, (h α) • (α.1 : Vec3) ∂sphereMeasure)]
  have hcomm := ((innerSL ℝ e).integral_comp_comm hvec_int).symm
  rw [innerSL_apply_apply] at hcomm; rw [hcomm]; congr 1
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  simp only [innerSL_apply_apply, inner_smul_right]; rw [real_inner_comm e α.1, mul_comm]

/-- Exact equivalence between the macroscopic density-transport and momentum balance equations at
$\bm{X} = \mathrm{cylPoint}(P, \phi, z)$ ($P > 0$) for an axisymmetric state with
$\bm{u}(t) = u_z(t)\bm{e}_z$ and $\bm{\omega}(t) = \omega_z(t)\bm{e}_z$ and the four scalar
cylindrical equations along $\bm{e}_z$, $\bm{e}_\phi(\phi)$, and $\bm{e}_P(\phi)$. -/
theorem unbounded_cylindrical_system_iff {σ m R T P φ z t dρ_dt dρ_dP dρ_dz : ℝ}
    {ρ : ℝ → Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ}
    {u ω : ℝ → Vec3} {du_dt dω_dt : Vec3} {uz duz_dt ωz dωz_dt : ℝ → ℝ}
    (hP : 0 < P) (hρ_pos : 0 < ρ t (cylPoint P φ z))
    (haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ t (zRot ψ Y) = ρ t Y)
    (hρ_X : HasFDerivAt (ρ t) dρ_dX (cylPoint P φ z))
    (hρ_P : HasDerivAt (fun P' ↦ ρ t (cylPoint P' φ z)) dρ_dP P)
    (hρ_z : HasDerivAt (fun z' ↦ ρ t (cylPoint P φ z')) dρ_dz z)
    (hu : ∀ s : ℝ, u s = uz s • eZ) (hω : ∀ s : ℝ, ω s = ωz s • eZ)
    (hu_t : HasDerivAt u du_dt t) (hω_t : HasDerivAt ω dω_dt t)
    (huz_t : HasDerivAt uz (duz_dt t) t) (hωz_t : HasDerivAt ωz (dωz_dt t) t)
    (hgρ_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1)) sphereMeasure) :
    (dρ_dt + dρ_dX (rigidFlowVel (u t) (ω t) (cylPoint P φ z)) = 0 ∧
      du_dt + crossVec (u t) (ω t) + crossVec (cylPoint P φ z) dω_dt +
        ⟪cylPoint P φ z, ω t⟫ • ω t - ‖ω t‖ ^ 2 • cylPoint P φ z +
        (R * T / ρ t (cylPoint P φ z)) • gradVec dρ_dX =
        -(R * T * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
          (ρ t (cylPoint P φ z + σ • α.1) *
            g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure) ↔
    (dρ_dt / ρ t (cylPoint P φ z) + uz t * (dρ_dz / ρ t (cylPoint P φ z)) = 0 ∧
      duz_dt t + R * T * (dρ_dz / ρ t (cylPoint P φ z)) =
        -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1,
          ⟪(α.1 : Vec3), eZ⟫ * ρ t (cylPoint P φ z + σ • α.1) *
            g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure ∧
      -P * dωz_dt t =
        -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1,
          ⟪(α.1 : Vec3), ePhi φ⟫ * ρ t (cylPoint P φ z + σ • α.1) *
            g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure ∧
      -P * (ωz t) ^ 2 + R * T * (dρ_dP / ρ t (cylPoint P φ z)) =
        -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1,
          ⟪(α.1 : Vec3), eP φ⟫ * ρ t (cylPoint P φ z + σ • α.1) *
            g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) := by
  set X : Vec3 := cylPoint P φ z
  have hdu_eq : du_dt = duz_dt t • eZ := hu_t.unique (by rw [funext hu]; exact huz_t.smul_const eZ)
  have hdω_eq : dω_dt = dωz_dt t • eZ := hω_t.unique (by rw [funext hω]; exact hωz_t.smul_const eZ)
  obtain ⟨hdP, hdPhi, hdz, hgrad⟩ := gradVec_axisymmetric_cyl haxis hP.ne' hρ_X hρ_P hρ_z
  have hρ_ne : ρ t X ≠ 0 := hρ_pos.ne'
  have htrans_iff : dρ_dt + dρ_dX (rigidFlowVel (u t) (ω t) X) = 0 ↔
      dρ_dt / ρ t X + uz t * (dρ_dz / ρ t X) = 0 := by
    rw [hu t, hω t, rigidFlowVel_cylPoint, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hdz, hdPhi, mul_zero, sub_zero]
    exact ⟨fun h ↦ by have hd := congrArg (· / ρ t X) h; field_simp [hρ_ne] at hd ⊢; linarith,
      fun h ↦ by field_simp [hρ_ne] at h; linarith⟩
  have hlhs_decomp :
      du_dt + crossVec (u t) (ω t) + crossVec X dω_dt +
        ⟪X, ω t⟫ • ω t - ‖ω t‖ ^ 2 • X + (R * T / ρ t X) • gradVec dρ_dX =
        (-P * (ωz t) ^ 2 + R * T * (dρ_dP / ρ t X)) • eP φ +
          (-P * dωz_dt t) • ePhi φ + (duz_dt t + R * T * (dρ_dz / ρ t X)) • eZ := by
    rw [hdu_eq, hdω_eq, hu t, hω t, hgrad]; dsimp [X]
    rw [cylPoint_def, eP_def, ePhi_def, norm_smul, norm_eZ, mul_one, Real.norm_eq_abs, sq_abs]
    apply vec3_ext <;> simp [inner_vec3_eq] <;> ring
  have hrhs_k : ∀ e : Vec3,
      ⟪-(R * T * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
          (ρ t (X + σ • α.1) * g₂ t X (X + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure, e⟫ =
        -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1,
          ⟪(α.1 : Vec3), e⟫ * ρ t (X + σ • α.1) * g₂ t X (X + σ • α.1) ∂sphereMeasure := by
    intro e; rw [inner_sphere_integral_alpha hgρ_int e]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  rw [htrans_iff, hlhs_decomp, cyl_linComb_eq_iff φ, hrhs_k eZ, hrhs_k (ePhi φ), hrhs_k (eP φ)]

/-! ### 4. Meridian reflection oddness and constant angular velocity $\omega_z = \mathrm{const}$ -/

/-- Under meridian reflection invariance of $\rho$ and $g_2(\bm{X}, \cdot)$ at
$\bm{X} = \mathrm{cylPoint}(P, \phi, z)$ ($P > 0$), the azimuthal spherical collision integral
vanishes identically. -/
theorem cyl3_rhs_integral_eq_zero_of_meridianReflect {P : ℝ} (hP : 0 < P) (φ z σ : ℝ)
    {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hρ_mer : ∀ Y : Vec3, ρ (meridianReflect (cylPoint P φ z) Y) = ρ Y)
    (hg₂_mer : ∀ Y : Vec3,
      g₂ (cylPoint P φ z) (meridianReflect (cylPoint P φ z) Y) = g₂ (cylPoint P φ z) Y) :
    ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), ePhi φ⟫ *
      ρ (cylPoint P φ z + σ • α.1) *
      g₂ (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure = 0 := by
  set X : Vec3 := cylPoint P φ z
  have hshift : ∀ v : Vec3, X + σ • meridianReflect X v = meridianReflect X (X + σ • v) :=
    fun v ↦ by rw [map_add, map_smul, meridianReflect_self]
  refine integral_sphere_odd_inner (meridianReflect X) (ePhi φ) X σ ρ g₂ (fun v ↦ ?_)
    (fun v ↦ by rw [hshift v, hρ_mer]) (fun v ↦ by rw [hshift v, hg₂_mer])
  rw [meridianReflect_cylPoint hP φ z v, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, norm_ePhi]; simp only [conj_trivial, one_pow, mul_one]; ring

/-- Vanishing of the azimuthal collision integral at $P > 0$ forces $d\omega_z / dt = 0$ and hence
$\omega_z(t) = \omega_z(0)$ for all $t \in \mathbb{R}$. -/
theorem unbounded_cyl_omega_const {σ m R P φ z : ℝ} (hP : 0 < P)
    {T ωz dωz_dt : ℝ → ℝ} {ρ : ℝ → Vec3 → ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ}
    (hωz_t : ∀ t : ℝ, HasDerivAt ωz (dωz_dt t) t)
    (hρ_mer : ∀ (t : ℝ) (Y : Vec3), ρ t (meridianReflect (cylPoint P φ z) Y) = ρ t Y)
    (hg₂_mer : ∀ (t : ℝ) (Y : Vec3),
      g₂ t (cylPoint P φ z) (meridianReflect (cylPoint P φ z) Y) = g₂ t (cylPoint P φ z) Y)
    (hcyl3 : ∀ t : ℝ, -P * dωz_dt t = -(R * T t * (σ ^ 2 / m)) *
      ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), ePhi φ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) :
    (∀ t : ℝ, ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), ePhi φ⟫ *
      ρ t (cylPoint P φ z + σ • α.1) *
      g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure = 0) ∧
    (∀ t : ℝ, dωz_dt t = 0 ∧ ωz t = ωz 0) := by
  have hint0 := fun t ↦ cyl3_rhs_integral_eq_zero_of_meridianReflect hP φ z σ (hρ_mer t) (hg₂_mer t)
  have hdω : ∀ t : ℝ, dωz_dt t = 0 := fun t ↦ by
    have h3 := hcyl3 t; rw [hint0 t, mul_zero] at h3
    exact (mul_eq_zero.mp (by linarith : P * dωz_dt t = 0)).resolve_left hP.ne'
  exact ⟨hint0, fun t ↦ ⟨hdω t, eq_of_hasDerivAt_zero hωz_t hdω t 0⟩⟩

/-! ### 5. Subcases 2a–2d of axisymmetric unbounded flows -/

/-- Horizontal reflection $(x, y, z) \mapsto (-x, -y, z)$ preserving $z$ and reversing
$\bm{e}_P(\phi)$. -/
def horizInvert : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := { toFun := fun V ↦ WithLp.toLp 2 ![-V 0, -V 1, V 2]
                     map_add' := fun _ _ ↦ vec3_ext (by simp; ring) (by simp; ring) rfl
                     map_smul' := fun _ _ ↦ by apply vec3_ext <;> simp [mul_neg]
                     invFun := fun V ↦ WithLp.toLp 2 ![-V 0, -V 1, V 2]
                     left_inv := fun _ ↦ by apply vec3_ext <;> simp
                     right_inv := fun _ ↦ by apply vec3_ext <;> simp }
  norm_map' := fun _ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3_eq, norm_sq_vec3_eq]; simp

theorem horizInvert_apply (V : Vec3) : horizInvert V = WithLp.toLp 2 ![-V 0, -V 1, V 2] := by rfl
@[simp] theorem horizInvert_two (V : Vec3) : (horizInvert V) 2 = V 2 := by rfl

@[simp] theorem inner_horizInvert_eP (φ : ℝ) (V : Vec3) :
    ⟪horizInvert V, eP φ⟫ = -⟪V, eP φ⟫ := by
  rw [horizInvert_apply, eP_def, inner_vec3_eq, inner_vec3_eq]; simp; ring

/-- Section 4.1 Case 2a (`Note20231128.tex`, lines 656–660), centered-ball formulation: on
`Metric.closedBall X R_box`, when $w$ and $\rho$ depend only on the axial coordinate $z$,
`modifiedPairCorr` is invariant under `horizInvert`. -/
theorem modifiedPairCorr_closedBall_horizInvert_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂) (R_box σ m : ℝ) (M : ℕ) (X V : Vec3) :
    modifiedPairCorr (Metric.closedBall X R_box) σ m w ρ M X (X + horizInvert V) =
      modifiedPairCorr (Metric.closedBall X R_box) σ m w ρ M X (X + V) :=
  modifiedPairCorr_closedBall_of_z_only hw hρ horizInvert horizInvert_two R_box σ m M X V

/-- Section 4.1 Case 2a (`Note20231128.tex`, lines 656–660), centered-cylinder formulation: on
`centeredCylinder X R_cyl L`, when $w$ and $\rho$ depend only on the axial coordinate $z$,
`modifiedPairCorr` is invariant under `horizInvert`. -/
theorem modifiedPairCorr_centeredCylinder_horizInvert_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂) (R_cyl L σ m : ℝ) (M : ℕ)
    (X V : Vec3) :
    modifiedPairCorr (centeredCylinder X R_cyl L) σ m w ρ M X (X + horizInvert V) =
      modifiedPairCorr (centeredCylinder X R_cyl L) σ m w ρ M X (X + V) :=
  modifiedPairCorr_centeredCylinder_of_z_only hw hρ horizInvert horizInvert_two R_cyl L σ m M X V

/-- Thermodynamic-limit horizontal-inversion invariance for Section 4.1 Case 2a: if `g₂` is
obtained as the `R_box k → ∞` limit of centered-ball `modifiedPairCorr`s for $z$-only $w$ and
$\rho$, then $g_2(\bm{X}, \bm{X} + \mathrm{horizInvert}\,\bm{V}) = g_2(\bm{X}, \bm{X} + \bm{V})$.
-/
theorem modifiedPairCorr_tendsto_horizInvert_of_z_only {w ρ : Vec3 → ℝ}
    (hw : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → w Y₁ = w Y₂)
    (hρ : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ Y₁ = ρ Y₂)
    {σ m : ℝ} {R_box : ℕ → ℝ} {M : ℕ → ℕ} {g₂ : Vec3 → Vec3 → ℝ} (X V : Vec3)
    (hg₁ : Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + horizInvert V)) Filter.atTop (nhds (g₂ X (X + horizInvert V))))
    (hg₂ : Filter.Tendsto (fun k ↦ modifiedPairCorr (Metric.closedBall X (R_box k))
      σ m w ρ (M k) X (X + V)) Filter.atTop (nhds (g₂ X (X + V)))) :
    g₂ X (X + horizInvert V) = g₂ X (X + V) :=
  modifiedPairCorr_tendsto_of_z_only hw hρ horizInvert horizInvert_two X V hg₁ hg₂

/-- Subcase 2a: when $\rho(t, \bm{Y})$ depends only on $Y_2$ and $g_2(t, \bm{X}, \bm{X} + \bm{V})$
is invariant under `horizInvert`, at any off-axis point $\bm{X} = \mathrm{cylPoint}(P, \phi, z)$
($P > 0$) we have $\partial_P \rho = 0$, the radial collision integral vanishes, $\omega_z(t) = 0$,
and the macroscopic system reduces to the purely axial equations along $z$. -/
theorem unbounded_cyl_subcase_2a {σ m R T P φ z t dρ_dt dρ_dz : ℝ}
    {ρ : ℝ → Vec3 → ℝ} {dρ_dX : Vec3 →L[ℝ] ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ}
    {uz duz_dt ωz dωz_dt : ℝ → ℝ} (hP : 0 < P) (hρ_pos : 0 < ρ t (cylPoint P φ z))
    (hρ_z_only : ∀ Y₁ Y₂ : Vec3, Y₁ 2 = Y₂ 2 → ρ t Y₁ = ρ t Y₂)
    (hρ_X : HasFDerivAt (ρ t) dρ_dX (cylPoint P φ z))
    (hρ_z : HasDerivAt (fun z' ↦ ρ t (cylPoint P φ z')) dρ_dz z)
    (huz_t : HasDerivAt uz (duz_dt t) t) (hωz_t : HasDerivAt ωz (dωz_dt t) t)
    (hgρ_int : Integrable (fun α : Metric.sphere (0 : Vec3) 1 ↦
      ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1)) sphereMeasure)
    (hg₂_horiz : ∀ V : Vec3, g₂ t (cylPoint P φ z) (cylPoint P φ z + horizInvert V) =
      g₂ t (cylPoint P φ z) (cylPoint P φ z + V))
    (htrans : dρ_dt + dρ_dX (rigidFlowVel (uz t • eZ) (ωz t • eZ) (cylPoint P φ z)) = 0)
    (hmom : duz_dt t • eZ + crossVec (uz t • eZ) (ωz t • eZ) +
        crossVec (cylPoint P φ z) (dωz_dt t • eZ) +
        ⟪cylPoint P φ z, ωz t • eZ⟫ • (ωz t • eZ) - ‖ωz t • eZ‖ ^ 2 • cylPoint P φ z +
        (R * T / ρ t (cylPoint P φ z)) • gradVec dρ_dX =
        -(R * T * (σ ^ 2 / m)) • ∫ α : Metric.sphere (0 : Vec3) 1,
          (ρ t (cylPoint P φ z + σ • α.1) *
            g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1)) • (α.1 : Vec3) ∂sphereMeasure) :
    HasDerivAt (fun P' ↦ ρ t (cylPoint P' φ z)) 0 P ∧
    (∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eP φ⟫ * ρ t (cylPoint P φ z + σ • α.1) *
      g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure = 0) ∧ ωz t = 0 ∧
    dρ_dt / ρ t (cylPoint P φ z) + uz t * (dρ_dz / ρ t (cylPoint P φ z)) = 0 ∧
    duz_dt t + R * T * (dρ_dz / ρ t (cylPoint P φ z)) =
      -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1,
        ⟪(α.1 : Vec3), eZ⟫ * ρ t (cylPoint P φ z + σ • α.1) *
          g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure := by
  set X : Vec3 := cylPoint P φ z
  have haxis : ∀ (ψ : ℝ) (Y : Vec3), ρ t (zRot ψ Y) = ρ t Y :=
    fun ψ Y ↦ hρ_z_only (zRot ψ Y) Y (by rw [zRot_apply]; rfl)
  have hρ_P0 : HasDerivAt (fun P' ↦ ρ t (cylPoint P' φ z)) 0 P := by
    rw [show (fun P' : ℝ ↦ ρ t (cylPoint P' φ z)) = fun _ ↦ ρ t X from
      funext fun P' ↦ hρ_z_only (cylPoint P' φ z) X (by simp [X])]
    exact hasDerivAt_const P (ρ t X)
  obtain ⟨hcyl1, hcyl2, _, hcyl4⟩ :=
    (unbounded_cylindrical_system_iff hP hρ_pos haxis hρ_X hρ_P0 hρ_z (fun _ ↦ rfl) (fun _ ↦ rfl)
      (huz_t.smul_const eZ) (hωz_t.smul_const eZ) huz_t hωz_t hgρ_int).mp ⟨htrans, hmom⟩
  have hint_P0 : ∫ α : Metric.sphere (0 : Vec3) 1,
      ⟪(α.1 : Vec3), eP φ⟫ * ρ t (X + σ • α.1) * g₂ t X (X + σ • α.1) ∂sphereMeasure = 0 :=
    integral_sphere_odd_inner horizInvert (eP φ) X σ (ρ t) (g₂ t) (inner_horizInvert_eP φ)
      (fun v ↦ hρ_z_only (X + σ • horizInvert v) (X + σ • v) (by simp))
      (fun v ↦ by rw [← map_smul horizInvert σ v]; exact hg₂_horiz (σ • v))
  rw [zero_div, mul_zero, add_zero, hint_P0, mul_zero] at hcyl4
  have hω0 : ωz t = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : P * (ωz t) ^ 2 = 0)).resolve_left hP.ne')
  exact ⟨hρ_P0, hint_P0, hω0, hcyl1, hcyl2⟩

/-- Shifted cylindrical radial distance
$P' = \sqrt{P^2 + \sigma^2 (\alpha_P^2 + \alpha_\phi^2) + 2 P \sigma \alpha_P}$ from the $z$-axis
of the contact point $\mathrm{cylPoint}(P, \phi, z) + \sigma \bm{\alpha}$. -/
def shiftedCylRadius (P φ σ : ℝ) (α : Vec3) : ℝ :=
  Real.sqrt (P ^ 2 + σ ^ 2 * (⟪α, eP φ⟫ ^ 2 + ⟪α, ePhi φ⟫ ^ 2) + 2 * P * σ * ⟪α, eP φ⟫)

theorem shiftedCylRadius_def (P φ σ : ℝ) (α : Vec3) : shiftedCylRadius P φ σ α =
    Real.sqrt (P ^ 2 + σ ^ 2 * (⟪α, eP φ⟫ ^ 2 + ⟪α, ePhi φ⟫ ^ 2) + 2 * P * σ * ⟪α, eP φ⟫) := by rfl

/-- `shiftedCylRadius P φ σ α` equals $\sqrt{X_0'^2 + X_1'^2}$ for
$\bm{X}' = \mathrm{cylPoint}(P, \phi, z) + \sigma \bm{\alpha}$. -/
theorem shiftedCylRadius_eq_sqrt_xy (P φ z σ : ℝ) (α : Vec3) : shiftedCylRadius P φ σ α =
    Real.sqrt ((cylPoint P φ z + σ • α) 0 ^ 2 + (cylPoint P φ z + σ • α) 1 ^ 2) := by
  rw [shiftedCylRadius_def, shifted_cylRadius_sq P φ z σ α]

/-- For $\bm{\alpha} \in S^2$, `shiftedCylRadius P φ σ α.1` equals
$\sqrt{P^2 + \sigma^2(1 - \alpha_z^2) + 2 P \sigma \alpha_P}$. -/
theorem shiftedCylRadius_sphere_eq (P φ σ : ℝ) (α : Metric.sphere (0 : Vec3) 1) :
    shiftedCylRadius P φ σ α.1 = Real.sqrt (P ^ 2 + σ ^ 2 * (1 - ⟪(α.1 : Vec3), eZ⟫ ^ 2) +
      2 * P * σ * ⟪(α.1 : Vec3), eP φ⟫) := by
  have hnorm : ‖(α.1 : Vec3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp α.2, one_pow]
  have hdecomp : ⟪(α.1 : Vec3), eP φ⟫ ^ 2 + ⟪(α.1 : Vec3), ePhi φ⟫ ^ 2 =
      1 - ⟪(α.1 : Vec3), eZ⟫ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq φ; rw [norm_sq_vec3_eq] at hnorm
    rw [eP_def, ePhi_def, inner_vec3_eq, inner_vec3_eq, inner_vec3_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, eZ_zero, eZ_one, eZ_two]
    linear_combination ((α.1 0) ^ 2 + (α.1 1) ^ 2) * hcs + hnorm
  rw [shiftedCylRadius_def, hdecomp]

private def flipZ : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := { toFun := fun V ↦ WithLp.toLp 2 ![V 0, V 1, -V 2]
                     map_add' := fun _ _ ↦ vec3_ext rfl rfl (by simp; ring)
                     map_smul' := fun _ _ ↦ by apply vec3_ext <;> simp [mul_neg]
                     invFun := fun V ↦ WithLp.toLp 2 ![V 0, V 1, -V 2]
                     left_inv := fun _ ↦ by apply vec3_ext <;> simp
                     right_inv := fun _ ↦ by apply vec3_ext <;> simp }
  norm_map' := fun _ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3_eq, norm_sq_vec3_eq]; simp

private lemma flipZ_apply (V : Vec3) : flipZ V = WithLp.toLp 2 ![V 0, V 1, -V 2] := rfl

/-- Under axial reflection invariance of $\rho$ and $g_2(\bm{X}, \cdot)$ across the horizontal plane
through $\bm{X}$, the axial spherical collision integral vanishes identically. -/
theorem cyl2_rhs_integral_eq_zero_of_axialReflect (X : Vec3) (σ : ℝ)
    {ρ : Vec3 → ℝ} {g₂ : Vec3 → Vec3 → ℝ}
    (hρ_ax : ∀ Y : Vec3, ρ (axialReflect (X 2) Y) = ρ Y)
    (hg₂_ax : ∀ Y : Vec3, g₂ X (axialReflect (X 2) Y) = g₂ X Y) :
    ∫ α : Metric.sphere (0 : Vec3) 1,
      ⟪(α.1 : Vec3), eZ⟫ * ρ (X + σ • α.1) * g₂ X (X + σ • α.1) ∂sphereMeasure = 0 := by
  have hshift : ∀ v : Vec3, X + σ • flipZ v = axialReflect (X 2) (X + σ • v) := fun v ↦ by
    rw [flipZ_apply, axialReflect_apply]; exact vec3_ext (by simp) (by simp) (by simp; ring)
  exact integral_sphere_odd_inner flipZ eZ X σ ρ g₂
    (fun v ↦ by rw [flipZ_apply, inner_vec3_eq, inner_vec3_eq]; simp)
    (fun v ↦ by rw [hshift v, hρ_ax]) (fun v ↦ by rw [hshift v, hg₂_ax])

/-- Subcase 2b: when $\rho(t, \cdot)$ is axisymmetric and independent of $z$ and $g_2(t, \bm{X},
\cdot)$ is invariant under `axialReflect`, we have $\partial_z \rho = 0$, $\partial_t \rho = 0$, the
axial collision integral vanishes, $u_z(t) = u_z(0)$ is constant, and the radial balance reduces to
the stationary rotating-tube equation in terms of `shiftedCylRadius`. -/
theorem unbounded_cyl_subcase_2b {σ m R T P φ z : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ : ℝ → Vec3 → ℝ} {dρ_dt dρ_dP dρ_dz uz duz_dt ωz : ℝ → ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ}
    (hρ_pos : ∀ t : ℝ, 0 < ρ t (cylPoint P φ z))
    (haxis : ∀ (t ψ : ℝ) (Y : Vec3), ρ t (zRot ψ Y) = ρ t Y)
    (hρ_no_z : ∀ (t : ℝ) (Y₁ Y₂ : Vec3), Y₁ 0 = Y₂ 0 → Y₁ 1 = Y₂ 1 → ρ t Y₁ = ρ t Y₂)
    (hρ_t : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ s (cylPoint P φ z)) (dρ_dt t) t)
    (hρ_z : ∀ t : ℝ, HasDerivAt (fun z' ↦ ρ t (cylPoint P φ z')) (dρ_dz t) z)
    (huz_t : ∀ t : ℝ, HasDerivAt uz (duz_dt t) t)
    (hg₂_ax : ∀ (t : ℝ) (Y : Vec3),
      g₂ t (cylPoint P φ z) (axialReflect z Y) = g₂ t (cylPoint P φ z) Y)
    (hcyl1 : ∀ t : ℝ,
      dρ_dt t / ρ t (cylPoint P φ z) + uz t * (dρ_dz t / ρ t (cylPoint P φ z)) = 0)
    (hcyl2 : ∀ t : ℝ, duz_dt t + R * T * (dρ_dz t / ρ t (cylPoint P φ z)) =
      -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eZ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure)
    (hcyl4 : ∀ t : ℝ, -P * (ωz t) ^ 2 + R * T * (dρ_dP t / ρ t (cylPoint P φ z)) =
      -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eP φ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) :
    (∀ t : ℝ, dρ_dz t = 0) ∧
    (∀ t : ℝ, dρ_dt t = 0 ∧ ρ t (cylPoint P φ z) = ρ 0 (cylPoint P φ z)) ∧
    (∀ t : ℝ, ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eZ⟫ *
      ρ t (cylPoint P φ z + σ • α.1) *
      g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure = 0) ∧
    (∀ t : ℝ, duz_dt t = 0 ∧ uz t = uz 0) ∧
    (∀ t : ℝ, -P * ((ωz t) ^ 2 / (R * T)) + dρ_dP t / ρ t (cylPoint P φ z) =
      -(σ ^ 2 / m) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eP φ⟫ *
        ρ t (cylPoint (shiftedCylRadius P φ σ α.1) 0 0) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) := by
  set X : Vec3 := cylPoint P φ z
  have hdρ_dz : ∀ t : ℝ, dρ_dz t = 0 := fun t ↦ (hρ_z t).unique (by
    rw [show (fun z' : ℝ ↦ ρ t (cylPoint P φ z')) = fun _ ↦ ρ t X from
      funext fun z' ↦ hρ_no_z t (cylPoint P φ z') X (by simp [X]) (by simp [X])]
    exact hasDerivAt_const z (ρ t X))
  have hdρ_dt : ∀ t : ℝ, dρ_dt t = 0 := fun t ↦ by
    have h1 := hcyl1 t; rw [hdρ_dz t, zero_div, mul_zero, add_zero] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (hρ_pos t).ne'
  have hint_Z0 : ∀ t : ℝ, ∫ α : Metric.sphere (0 : Vec3) 1,
      ⟪(α.1 : Vec3), eZ⟫ * ρ t (X + σ • α.1) * g₂ t X (X + σ • α.1) ∂sphereMeasure = 0 := fun t ↦
    cyl2_rhs_integral_eq_zero_of_axialReflect X σ (fun Y ↦ hρ_no_z t (axialReflect (X 2) Y) Y
      (by rw [axialReflect_apply]; rfl) (by rw [axialReflect_apply]; rfl))
      (by simp only [X, cylPoint_two]; exact hg₂_ax t)
  have hduz : ∀ t : ℝ, duz_dt t = 0 := fun t ↦ by
    have h2 := hcyl2 t; rwa [hdρ_dz t, zero_div, mul_zero, add_zero, hint_Z0 t, mul_zero] at h2
  have hρ_rad : ∀ (t : ℝ) (α : Vec3),
      ρ t (X + σ • α) = ρ t (cylPoint (shiftedCylRadius P φ σ α) 0 0) := fun t α ↦ by
    obtain ⟨ψ, hψ⟩ := exists_zRot_eq_cylPoint (X + σ • α)
    rw [← haxis t ψ (X + σ • α), hψ, shiftedCylRadius_eq_sqrt_xy P φ z σ α]
    exact hρ_no_z t _ _ (by simp [X]) (by simp [X])
  refine ⟨hdρ_dz, fun t ↦ ⟨hdρ_dt t, eq_of_hasDerivAt_zero hρ_t hdρ_dt t 0⟩, hint_Z0,
    fun t ↦ ⟨hduz t, eq_of_hasDerivAt_zero huz_t hduz t 0⟩, fun t ↦ ?_⟩
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hdiv := congrArg (· / (R * T)) (hcyl4 t); simp_rw [hρ_rad t] at hdiv
  field_simp [hR.ne', hT.ne', hRT_ne] at hdiv ⊢; linarith

/-- Subcase 2c: when the axial drift $u_z(t)$ vanishes identically, $\rho$ is independent of $t$ and
the axial and radial cylindrical equations reduce to the stationary rigid-body rotation balance in
$(P, z)$. -/
theorem unbounded_cyl_subcase_2c {σ m R T P φ z : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ρ : ℝ → Vec3 → ℝ} {dρ_dt dρ_dP dρ_dz uz duz_dt ωz : ℝ → ℝ} {g₂ : ℝ → Vec3 → Vec3 → ℝ}
    (hρ_pos : ∀ t : ℝ, 0 < ρ t (cylPoint P φ z))
    (hρ_t : ∀ t : ℝ, HasDerivAt (fun s ↦ ρ s (cylPoint P φ z)) (dρ_dt t) t)
    (huz_zero : ∀ t : ℝ, uz t = 0) (huz_t : ∀ t : ℝ, HasDerivAt uz (duz_dt t) t)
    (hcyl1 : ∀ t : ℝ,
      dρ_dt t / ρ t (cylPoint P φ z) + uz t * (dρ_dz t / ρ t (cylPoint P φ z)) = 0)
    (hcyl2 : ∀ t : ℝ, duz_dt t + R * T * (dρ_dz t / ρ t (cylPoint P φ z)) =
      -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eZ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure)
    (hcyl4 : ∀ t : ℝ, -P * (ωz t) ^ 2 + R * T * (dρ_dP t / ρ t (cylPoint P φ z)) =
      -(R * T * (σ ^ 2 / m)) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eP φ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) :
    (∀ t : ℝ, dρ_dt t = 0 ∧ ρ t (cylPoint P φ z) = ρ 0 (cylPoint P φ z)) ∧
    (∀ t : ℝ, dρ_dz t / ρ t (cylPoint P φ z) =
      -(σ ^ 2 / m) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eZ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) ∧
    (∀ t : ℝ, -P * ((ωz t) ^ 2 / (R * T)) + dρ_dP t / ρ t (cylPoint P φ z) =
      -(σ ^ 2 / m) * ∫ α : Metric.sphere (0 : Vec3) 1, ⟪(α.1 : Vec3), eP φ⟫ *
        ρ t (cylPoint P φ z + σ • α.1) *
        g₂ t (cylPoint P φ z) (cylPoint P φ z + σ • α.1) ∂sphereMeasure) := by
  have hdρ : ∀ t : ℝ, dρ_dt t = 0 := fun t ↦ by
    have h1 := hcyl1 t; rw [huz_zero t, zero_mul, add_zero] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (hρ_pos t).ne'
  have hduz : ∀ t : ℝ, duz_dt t = 0 := fun t ↦
    (huz_t t).unique (by rw [funext huz_zero]; exact hasDerivAt_const t 0)
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  refine ⟨fun t ↦ ⟨hdρ t, eq_of_hasDerivAt_zero hρ_t hdρ t 0⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h2 := hcyl2 t; rw [hduz t, zero_add] at h2
    have hdiv := congrArg (· / (R * T)) h2; field_simp [hR.ne', hT.ne', hRT_ne] at hdiv ⊢; linarith
  · have h4 := congrArg (· / (R * T)) (hcyl4 t)
    field_simp [hR.ne', hT.ne', hRT_ne] at h4 ⊢; linarith

/-- Pointwise Subcase 2d dichotomy: when $\partial_t \rho = 0$ and $\rho > 0$, the cylindrical
transport equation forces either $u_z = 0$ (Subcase 2c) or $u_z \neq 0$ and $\partial_z \rho = 0$
(Subcase 2b). -/
theorem unbounded_cyl_subcase_2d_cyl1 {ρ_val dρ_dt uz dρ_dz : ℝ}
    (hρ : 0 < ρ_val) (hdρ_dt : dρ_dt = 0) (hcyl1 : dρ_dt / ρ_val + uz * (dρ_dz / ρ_val) = 0) :
    uz = 0 ∨ (uz ≠ 0 ∧ dρ_dz = 0) := by
  by_cases huz : uz = 0
  · exact Or.inl huz
  · refine Or.inr ⟨huz, ?_⟩; rw [hdρ_dt, zero_div, zero_add] at hcyl1
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hcyl1).resolve_left huz)).resolve_right hρ.ne'

/-- Global Subcase 2d dichotomy on $\mathbb{R}^3$: if an axisymmetric density $\rho(t, \bm{Y})$ has
vanishing time derivative everywhere and satisfies the rigid-flow transport equation on
$\mathbb{R}^3$, then either $u_z(t) = 0$ for all $t \in \mathbb{R}$ (Subcase 2c) or $u_z(t_0) \neq
0$ at some time $t_0$, $\partial_z \rho = 0$ everywhere, and $\rho(t, \bm{Y})$ is globally
independent of the axial coordinate $Y_2$ for all $t \in \mathbb{R}$ (Subcase 2b). -/
theorem unbounded_cyl_subcase_2d {ρ dρ_dt : ℝ → Vec3 → ℝ}
    {dρ_dX : ℝ → Vec3 → (Vec3 →L[ℝ] ℝ)} {uz ωz : ℝ → ℝ}
    (haxis : ∀ (t ψ : ℝ) (Y : Vec3), ρ t (zRot ψ Y) = ρ t Y)
    (hρ_t : ∀ (t : ℝ) (Y : Vec3), HasDerivAt (fun s ↦ ρ s Y) (dρ_dt t Y) t)
    (hdρ_dt : ∀ (t : ℝ) (Y : Vec3), dρ_dt t Y = 0)
    (hρ_X : ∀ (t : ℝ) (Y : Vec3), HasFDerivAt (ρ t) (dρ_dX t Y) Y)
    (htrans : ∀ (t : ℝ) (Y : Vec3),
      dρ_dt t Y + dρ_dX t Y (rigidFlowVel (uz t • eZ) (ωz t • eZ) Y) = 0) :
    (∀ t : ℝ, uz t = 0) ∨
      ((∃ t₀ : ℝ, uz t₀ ≠ 0) ∧ (∀ (t : ℝ) (Y : Vec3), dρ_dX t Y eZ = 0) ∧
        ∀ (t : ℝ) (Y₁ Y₂ : Vec3), Y₁ 0 = Y₂ 0 → Y₁ 1 = Y₂ 1 → ρ t Y₁ = ρ t Y₂) := by
  by_cases huz_all : ∀ t : ℝ, uz t = 0
  · exact Or.inl huz_all
  · push Not at huz_all; obtain ⟨t₀, hut₀⟩ := huz_all
    have hρ_time : ∀ (s : ℝ) (Y : Vec3), ρ s Y = ρ t₀ Y :=
      fun s Y ↦ eq_of_hasDerivAt_zero (fun τ ↦ hρ_t τ Y) (fun τ ↦ hdρ_dt τ Y) s t₀
    have hdz_t0 : ∀ Y : Vec3, dρ_dX t₀ Y eZ = 0 := fun Y ↦ by
      have htr := htrans t₀ Y; rw [hdρ_dt t₀ Y, zero_add] at htr
      by_cases hr : Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2) = 0
      · obtain ⟨hy0, hy1⟩ := xy_eq_zero_of_sqrt_eq_zero hr
        have hY_eq : Y = (Y 2) • eZ := by apply vec3_ext <;> simp [hy0, hy1]
        have hvel : rigidFlowVel (uz t₀ • eZ) (ωz t₀ • eZ) Y = uz t₀ • eZ := by
          rw [hY_eq, rigidFlowVel_def, crossVec_smul_left, crossVec_smul_right, crossVec_self,
            smul_zero, smul_zero, add_zero]
        rw [hvel, map_smul, smul_eq_mul] at htr; exact (mul_eq_zero.mp htr).resolve_left hut₀
      · obtain ⟨φ, hY_cyl⟩ := exists_cylPoint_of_xy_ne_zero hr
        set P₀ : ℝ := Real.sqrt (Y 0 ^ 2 + Y 1 ^ 2)
        have hX_cyl : HasFDerivAt (ρ t₀) (dρ_dX t₀ Y) (cylPoint P₀ φ (Y 2)) := hY_cyl ▸ hρ_X t₀ Y
        obtain ⟨_, hdPhi, _, _⟩ := gradVec_axisymmetric_cyl (haxis t₀) hr hX_cyl
          (hX_cyl.comp_hasDerivAt P₀ (hasDerivAt_cylPoint_P P₀ φ (Y 2)))
          (hX_cyl.comp_hasDerivAt (Y 2) (hasDerivAt_cylPoint_z P₀ φ (Y 2)))
        have hvel_Y : rigidFlowVel (uz t₀ • eZ) (ωz t₀ • eZ) Y =
            uz t₀ • eZ - (P₀ * ωz t₀) • ePhi φ := by rw [hY_cyl, rigidFlowVel_cylPoint]
        rw [hvel_Y, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hdPhi, mul_zero, sub_zero] at htr
        exact (mul_eq_zero.mp htr).resolve_left hut₀
    have hdz_all : ∀ (t : ℝ) (Y : Vec3), dρ_dX t Y eZ = 0 := fun t Y ↦ by
      have hfderiv_eq := (hρ_X t Y).unique (by rw [funext (hρ_time t)]; exact hρ_X t₀ Y)
      rw [hfderiv_eq, hdz_t0 Y]
    refine Or.inr ⟨⟨t₀, hut₀⟩, hdz_all, fun t Y₁ Y₂ h0 h1 ↦ ?_⟩
    set γ : ℝ → Vec3 := fun z' ↦ WithLp.toLp 2 ![Y₁ 0, Y₁ 1, z']
    have hγ_deriv : ∀ z' : ℝ, HasDerivAt (fun s ↦ ρ t₀ (γ s)) 0 z' := fun z' ↦ by
      have hline : HasDerivAt γ eZ z' := by
        convert ((hasDerivAt_id z').smul_const eZ).const_add
            (WithLp.toLp 2 ![Y₁ 0, Y₁ 1, 0]) using 1
        · refine funext fun s ↦ ?_; apply vec3_ext <;> simp [γ]
        · rw [one_smul]
      exact hdz_t0 (γ z') ▸ (hρ_X t₀ (γ z')).comp_hasDerivAt z' hline
    have hγ1 : γ (Y₁ 2) = Y₁ := by apply vec3_ext <;> simp [γ]
    have hγ2 : γ (Y₂ 2) = Y₂ := by apply vec3_ext <;> simp [γ, h0, h1]
    rw [hρ_time t Y₁, hρ_time t Y₂, ← hγ1, ← hγ2,
      eq_of_hasDerivAt_zero hγ_deriv (fun _ ↦ rfl) (Y₁ 2) (Y₂ 2)]

end Papers.arxiv_2312_03183
