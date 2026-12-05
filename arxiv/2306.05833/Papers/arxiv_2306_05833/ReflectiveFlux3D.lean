module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ReflectiveMoments3D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Single-Reflection 3D Radiative Flux Vector Equation

Complete formalization of the vector radiative flux identity of Section 4 (Proposition 2
`\label{prop3}`, eq. `\eqref{REE1}`, compiled lines 349–408) of Pironneau & Tournier
(`arXiv:2306.05833v1`), expressing $\mathbf{K}_\nu(\mathbf{x})$ under $M$ planar reflective
boundaries $\Gamma_1, \dots, \Gamma_M$ via the unfolded boundary and volume change-of-variables
identities (`ReflectiveBoundaryUnfolding.integral_mirror_bdry_eq` and
`ReflectiveFormulation3D.integral_mirror_volume_smul`).

## Main declarations

- `reflFluxVector3D_eq`: Proposition 2 (`\label{prop3}`, eq. `\eqref{REE1}`), decomposing
  `fluxVector3D (reflIntensity3D ...)` into `boundaryFlux3D + reflBoundaryFlux2 + reflVolumeFlux`.

## Source correspondence

- `scatteringPHT.tex`, Section 4 (compiled lines 349–408):
  Proposition 4.1 (`\label{prop3}`), eq. `\eqref{REE1}` (lines 388–406).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real RealInnerProductSpace Topology

private lemma integrableOn_reflVolumeFlux_mirror {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)}
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (hS_refl : IntegrableOn (fun y ↦ (Γ₀).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x'))
      (mirrorBouncePoint n₀ d₀ x y)) (unfoldedDomain Ω n₀ d₀)) :
    IntegrableOn (fun y ↦ (Γ₀).indicator (fun x' ↦
      (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x')) • (radialDir x' x).1)
      (mirrorBouncePoint n₀ d₀ x y)) (unfoldedDomain Ω n₀ d₀) := by
  have hmb_m : Measurable (mirrorBouncePoint n₀ d₀ x) := by
    have heq : mirrorBouncePoint n₀ d₀ x = fun y ↦ mirrorReflect n₀ d₀ x +
        ((d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ)) •
          (y - mirrorReflect n₀ d₀ x) := funext (mirrorBouncePoint_def n₀ d₀ x)
    rw [heq]
    have hcoef : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
        (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ) :=
      Measurable.div measurable_const
        (Measurable.sub measurable_const (continuous_id.inner continuous_const).measurable)
    exact Measurable.add measurable_const
      (Measurable.smul (f := fun y : EuclideanSpace ℝ (Fin 3) ↦
        (d₀ - ⟪x, n₀.1⟫_ℝ) / (2 * d₀ - ⟪x, n₀.1⟫_ℝ - ⟪y, n₀.1⟫_ℝ))
        (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ y - mirrorReflect n₀ d₀ x)
        hcoef (Measurable.sub measurable_id measurable_const))
  have hdir_m : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
      (radialDir (mirrorBouncePoint n₀ d₀ x y) x).1 := by
    classical
    let a := mirrorBouncePoint n₀ d₀ x
    have hm : Measurable fun y ↦ ‖x - a y‖⁻¹ • (x - a y) :=
      Measurable.smul (f := fun y ↦ ‖x - a y‖⁻¹) (g := fun y ↦ x - a y)
        (Measurable.inv (Measurable.norm (Measurable.sub measurable_const hmb_m)))
        (Measurable.sub measurable_const hmb_m)
    have hset : MeasurableSet {y | x = a y} := measurableSet_eq_fun measurable_const hmb_m
    have heq : (fun y ↦ (radialDir (a y) x).1) =
        Set.piecewise {y | x = a y}
          (fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1)
          (fun y ↦ ‖x - a y‖⁻¹ • (x - a y)) := by
      ext y; by_cases hy : x = a y
      · simp [Set.piecewise, hy, coe_radialDir_self]
      · simp [Set.piecewise, hy]
    rw [heq]; exact measurable_const.piecewise hset hm
  have hcongr : (fun y ↦ (Γ₀).indicator (fun x' ↦
      (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x')) • (radialDir x' x).1)
      (mirrorBouncePoint n₀ d₀ x y)) =
      fun y ↦ ((Γ₀).indicator (fun x' ↦
        Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
          (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
          R x' (radialDir x' x) * S y (radialDir y x'))
        (mirrorBouncePoint n₀ d₀ x y)) • (radialDir (mirrorBouncePoint n₀ d₀ x y) x).1 := by
    ext y; by_cases hy : mirrorBouncePoint n₀ d₀ x y ∈ Γ₀ <;> simp [hy]
  rw [hcongr]
  refine hS_refl.norm.mono'
    (hS_refl.aestronglyMeasurable.smul (Measurable.aestronglyMeasurable hdir_m)) ?_
  filter_upwards with y
  rw [norm_smul, mem_sphere_zero_iff_norm.mp (radialDir _ _).2, mul_one]

private lemma intervalIntegrable_reflVolumeFlux_ray {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {n₀ : UnitSphere 3} {d₀ : ℝ} {Γ₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_lt : ∀ z ∈ Ω, ⟪z, n₀.1⟫_ℝ < d₀)
    (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ)
    (hS_ray : ∀ ω' : UnitSphere 3,
      IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ₀).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x'))
          (mirrorBouncePoint n₀ d₀ x y)) (mirrorReflect n₀ d₀ x - s • ω'.1))
        volume 0 (backwardExitTime (unfoldedDomain Ω n₀ d₀) (mirrorReflect n₀ d₀ x) ω'))
    (ω' : UnitSphere 3) :
    IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) • Ω.indicator (fun y ↦
      (Γ₀).indicator (fun x' ↦
        (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
          (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
          R x' (radialDir x' x) * S y (radialDir y x')) • (radialDir x' x).1)
        (mirrorBouncePoint n₀ d₀ x y)) (mirrorReflect n₀ d₀ x - s • ω'.1))
      volume 0 (backwardExitTime (unfoldedDomain Ω n₀ d₀) (mirrorReflect n₀ d₀ x) ω') := by
  let W := unfoldedDomain Ω n₀ d₀
  let xRefl := mirrorReflect n₀ d₀ x
  have hT_nn : 0 ≤ backwardExitTime W xRefl ω' := by
    rw [backwardExitTime_def]
    exact le_csSup (backwardExitTime_bddAbove (isBounded_unfoldedDomain hΩb n₀ d₀) xRefl ω')
      ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1)⟩
  have hsmul : IntervalIntegrable (fun s ↦
      ((s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ₀).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x'))
          (mirrorBouncePoint n₀ d₀ x y)) (xRefl - s • ω'.1)) • (dirReflect n₀ ω').1)
      volume 0 (backwardExitTime W xRefl ω') :=
    ⟨(hS_ray ω').1.smul_const (dirReflect n₀ ω').1,
      (hS_ray ω').2.smul_const (dirReflect n₀ ω').1⟩
  refine hsmul.congr fun s hs ↦ ?_
  have hs_pos : 0 < s := (mem_Ioc.mp (by rwa [uIoc_of_le hT_nn] at hs)).1
  set y := xRefl - s • ω'.1
  by_cases hyΩ : y ∈ Ω
  · by_cases hyΓ : mirrorBouncePoint n₀ d₀ x y ∈ Γ₀
    · have hyH : ⟪y, n₀.1⟫_ℝ < d₀ := hΩ_lt y hyΩ
      have hdir2 : radialDir y xRefl = ω' := by
        have hy_xRefl : xRefl ≠ y := fun h ↦ by
          have h0 : s • ω'.1 = 0 := by
            dsimp only [y] at h; rw [← sub_self xRefl]; nth_rw 2 [h]; abel
          have h1 := congrArg norm h0
          rw [norm_smul, norm_eq_of_mem_sphere ω', mul_one, Real.norm_of_nonneg hs_pos.le,
            norm_zero] at h1
          exact hs_pos.ne' h1
        refine Subtype.ext ?_
        have hdiff : xRefl - y = s • ω'.1 := by dsimp only [y]; rw [sub_sub_cancel]
        rw [coe_radialDir_of_ne hy_xRefl, hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le,
          mem_sphere_zero_iff_norm.mp ω'.2, mul_one, smul_smul, inv_mul_cancel₀ hs_pos.ne',
          one_smul]
      have hdir : radialDir (mirrorBouncePoint n₀ d₀ x y) x = dirReflect n₀ ω' := by
        rw [radialDir_left_mirrorBouncePoint (hΩ_lt x hx) hyH, hdir2]
      rw [Ω.indicator_of_mem hyΩ, Ω.indicator_of_mem hyΩ, Γ₀.indicator_of_mem hyΓ,
        Γ₀.indicator_of_mem hyΓ, hdir, smul_smul]
    · simp [hyΩ, hyΓ]
  · simp [hyΩ]

/-- **Proposition 2 (`\label{prop3}`, eq. `\eqref{REE1}`)**: under single-reflection boundary
conditions on `M` planar mirror patches `Γ m`, the 3D radiative flux vector of `reflIntensity3D`
decomposes into the direct boundary inflow flux `boundaryFlux3D`, the single-reflection
boundary inflow flux `reflBoundaryFlux2`, and the direct-plus-reflected volume source flux
`reflVolumeFlux`. -/
theorem reflFluxVector3D_eq {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    {n : Fin M → UnitSphere 3} {d : Fin M → ℝ}
    {Γ : Fin M → Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ_sub : ∀ m, Γ m ⊆ frontier Ω ∩ {z | ⟪z, (n m).1⟫_ℝ = d m})
    (hΓ_meas : ∀ m, MeasurableSet (Γ m))
    (hΩ_lt : ∀ m, ∀ z ∈ Ω, ⟪z, (n m).1⟫_ℝ < d m)
    (hW : ∀ m, Convex ℝ (unfoldedDomain Ω (n m) (d m)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {κ : EuclideanSpace ℝ (Fin 3) → ℝ} (hκ : Continuous κ)
    {R Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hR : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2)
    (hQ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2)
    {S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hS_direct : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x y) / ‖y - x‖ ^ (2 : ℕ) *
      S y (radialDir y x)) Ω)
    (h_refl : ∀ m : Fin M, ∀ ω : UnitSphere 3, backwardEntryPoint Ω x ω ∈ Γ m →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
    (hS_refl : ∀ m : Fin M, IntegrableOn (fun y ↦ (Γ m).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
        (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x) * S y (radialDir y x'))
      (mirrorBouncePoint (n m) (d m) x y)) (unfoldedDomain Ω (n m) (d m)))
    (hS_ray : ∀ m : Fin M, ∀ ω' : UnitSphere 3,
      IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ m).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
            (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x) * S y (radialDir y x'))
          (mirrorBouncePoint (n m) (d m) x y)) (mirrorReflect (n m) (d m) x - s • ω'.1))
        volume 0
          (backwardExitTime (unfoldedDomain Ω (n m) (d m)) (mirrorReflect (n m) (d m) x) ω')) :
    fluxVector3D (reflIntensity3D Ω n Γ κ R Q S x) =
      boundaryFlux3D Ω κ Q x +
        reflBoundaryFlux2 Ω n d Γ κ R Q x +
        reflVolumeFlux Ω n d Γ κ R S x := by
  let D : Fin M → Set (UnitSphere 3) := fun m ↦ {ω | backwardEntryPoint Ω x ω ∈ Γ m}
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦
    (continuous_backwardEntryPoint hΩ hΩo hΩb hx).measurable (hΓ_meas m)
  let g_bdy : Fin M → UnitSphere 3 → ℝ := fun m ω ↦
    R (backwardEntryPoint Ω x ω) ω *
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) *
      (Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
        (dirReflect (n m) ω) *
        Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))))
  let g_vol : Fin M → UnitSphere 3 → ℝ := fun m ω ↦
    R (backwardEntryPoint Ω x ω) ω *
      Real.exp (-segmentOpticalDepth κ x (backwardEntryPoint Ω x ω)) *
      ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)),
        Real.exp (-segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
          (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1)) *
        S (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1) (dirReflect (n m) ω)
  have hbdy_int : ∀ m, Integrable (fun ω ↦ ((D m).indicator (g_bdy m) ω) • ω.1)
      (sphereMeasure 3) := fun m ↦ by
    refine (integrable_mirror_bdry_piece hΩ hΩo hΩb hx (n₀ := n m)
      (hΓ_meas m) hκ hR hQ).norm.mono'
      (((integrable_mirror_bdry_piece hΩ hΩo hΩb hx (n₀ := n m)
        (hΓ_meas m) hκ hR hQ).aestronglyMeasurable).smul
        (continuous_subtype_val.aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hvol_int : ∀ m, Integrable (fun ω ↦ ((D m).indicator (g_vol m) ω) • ω.1)
      (sphereMeasure 3) := fun m ↦ by
    refine (integrable_mirror_vol_piece hΩ hΩo hΩb hx (hΓ_sub m) (hΩ_lt m) (hW m) κ R S
      (h_refl m) (hS_refl m)).norm.mono'
      (((integrable_mirror_vol_piece hΩ hΩo hΩb hx (hΓ_sub m) (hΩ_lt m) (hW m) κ R S
        (h_refl m) (hS_refl m)).aestronglyMeasurable).smul
        (continuous_subtype_val.aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hdir_int : Integrable (fun ω : UnitSphere 3 ↦ charIntensity3D Ω κ Q S x ω • ω.1)
      (sphereMeasure 3) := by
    refine (integrable_charIntensity3D hΩ hΩo hΩb hx hκ hQ hS_direct).norm.mono'
      ((integrable_charIntensity3D hΩ hΩo hΩb hx hκ hQ hS_direct).aestronglyMeasurable.smul
        continuous_subtype_val.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have h_pt : (fun ω : UnitSphere 3 ↦ reflIntensity3D Ω n Γ κ R Q S x ω • ω.1) = fun ω ↦
      charIntensity3D Ω κ Q S x ω • ω.1 +
        ∑ m : Fin M, (((D m).indicator (g_bdy m) ω) • ω.1 +
          ((D m).indicator (g_vol m) ω) • ω.1) := by
    funext ω; rw [reflIntensity3D_apply, add_smul, Finset.sum_smul]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmem : backwardEntryPoint Ω x ω ∈ Γ m
    · have hmemD : ω ∈ D m := hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmemD, indicator_of_mem hmemD, ← add_smul]
      congr 1; dsimp only [g_bdy, g_vol]; ring
    · have hmemD : ω ∉ D m := hmem
      simp [hmem, hmemD]
  let f_sum_vec : Fin M → UnitSphere 3 → EuclideanSpace ℝ (Fin 3) :=
    fun m ω ↦ ((D m).indicator (g_bdy m) ω) • ω.1 + ((D m).indicator (g_vol m) ω) • ω.1
  have hf_sum_vec_int : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (f_sum_vec m) (sphereMeasure 3) := fun m _ ↦ (hbdy_int m).add (hvol_int m)
  rw [fluxVector3D_apply, h_pt,
    integral_add hdir_int
      (integrable_finset_sum_unitSphere Finset.univ f_sum_vec hf_sum_vec_int),
    integral_finset_sum_unitSphere Finset.univ f_sum_vec hf_sum_vec_int]
  dsimp only [f_sum_vec]
  simp_rw [integral_add (hbdy_int _) (hvol_int _)]
  have h_direct := fluxVector3D_charIntensity3D_eq hΩ hΩo hΩb hx hκ.continuousOn hQ.continuousOn
    hS_direct
  rw [fluxVector3D_apply] at h_direct
  rw [smul_add, h_direct, reflBoundaryFlux2_apply, reflVolumeFlux_apply]
  have h_bdy_m : ∀ m : Fin M,
      (4 * Real.pi)⁻¹ • ∫ ω : UnitSphere 3, ((D m).indicator (g_bdy m) ω) • ω.1 ∂sphereMeasure 3 =
        (4 * Real.pi)⁻¹ • ∫ y in frontier Ω,
          (Γ m).indicator (fun x' ↦
            (R x' (radialDir x' x) * Q y (radialDir y x') *
              (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
              (radialDir x' x).1)
            (mirrorBouncePoint (n m) (d m) x y) ∂μHE[2] := by
    intro m; congr 1
    refine ext_inner_right ℝ fun ξ ↦ ?_
    rw [real_inner_comm, ← integral_inner (hbdy_int m)]
    have h_lhs_in : ∫ ω : UnitSphere 3, ⟪ξ, ((D m).indicator (g_bdy m) ω) • ω.1⟫_ℝ
        ∂sphereMeasure 3 =
        ∫ ω in D m, g_bdy m ω * ⟪ω.1, ξ⟫_ℝ ∂sphereMeasure 3 := by
      rw [← integral_indicator (hD_meas m)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hmem : ω ∈ D m <;> simp [hmem, inner_smul_right, real_inner_comm]
    rw [h_lhs_in]
    have h1 := integral_mirror_bdry_eq hΩ hΩo hΩb hx (hΓ_sub m) (hΓ_meas m) (hΩ_lt m) (hW m)
      hκ hR hQ (ψ := fun ω : UnitSphere 3 ↦ ⟪ω.1, ξ⟫_ℝ)
      (continuous_subtype_val.inner continuous_const) (h_refl m)
    have h_lhs_congr : ∫ ω in D m, g_bdy m ω * ⟪ω.1, ξ⟫_ℝ ∂sphereMeasure 3 =
        ∫ ω in D m, R (backwardEntryPoint Ω x ω) ω *
          Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω))
            (dirReflect (n m) ω) *
          Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
            segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
              (boundaryEntryPoint Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)))) *
          ⟪ω.1, ξ⟫_ℝ ∂sphereMeasure 3 :=
      setIntegral_congr_fun (hD_meas m) fun ω _ ↦ by
        dsimp only [g_bdy]; rw [neg_add_rev, Real.exp_add]; ring
    rw [h_lhs_congr, h1]
    have hrhs_int : IntegrableOn (fun y ↦
        (Γ m).indicator (fun x' ↦
          (R x' (radialDir x' x) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
            (radialDir x' x).1)
          (mirrorBouncePoint (n m) (d m) x y)) (frontier Ω) μHE[2] := by
      let μF : Measure (EuclideanSpace ℝ (Fin 3)) :=
        (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)
      have hfinΩ : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier Ω) < ∞ := by
        simpa [finrank_euclideanSpace_fin] using
          hΩ.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hΩo hΩb
      have _ : IsFiniteMeasure μF := ⟨by rw [Measure.restrict_apply_univ]; exact hfinΩ⟩
      obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hx)
      have hmb_m : Measurable (mirrorBouncePoint (n m) (d m) x) := by
        have heq : mirrorBouncePoint (n m) (d m) x = fun y ↦ mirrorReflect (n m) (d m) x +
            ((d m - ⟪x, (n m).1⟫_ℝ) / (2 * d m - ⟪x, (n m).1⟫_ℝ - ⟪y, (n m).1⟫_ℝ)) •
              (y - mirrorReflect (n m) (d m) x) := funext (mirrorBouncePoint_def (n m) (d m) x)
        rw [heq]
        have hcoef : Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦
            (d m - ⟪x, (n m).1⟫_ℝ) / (2 * d m - ⟪x, (n m).1⟫_ℝ - ⟪y, (n m).1⟫_ℝ) :=
          Measurable.div measurable_const
            (Measurable.sub measurable_const (continuous_id.inner continuous_const).measurable)
        exact Measurable.add measurable_const
          (Measurable.smul (f := fun y : EuclideanSpace ℝ (Fin 3) ↦
            (d m - ⟪x, (n m).1⟫_ℝ) / (2 * d m - ⟪x, (n m).1⟫_ℝ - ⟪y, (n m).1⟫_ℝ))
            (g := fun y : EuclideanSpace ℝ (Fin 3) ↦ y - mirrorReflect (n m) (d m) x)
            hcoef (Measurable.sub measurable_id measurable_const))
      have hrad_m : ∀ (a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
          Measurable a → Measurable b → Measurable fun y ↦ radialDir (a y) (b y) := by
        intro a b ha hb
        classical
        have hm : Measurable fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y) :=
          Measurable.smul (f := fun y ↦ ‖b y - a y‖⁻¹) (g := fun y ↦ b y - a y)
            (Measurable.inv (Measurable.norm (Measurable.sub hb ha)))
            (Measurable.sub hb ha)
        have hset : MeasurableSet {y | b y = a y} := measurableSet_eq_fun hb ha
        have hpw' : Measurable (Set.piecewise {y | b y = a y}
            (fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1)
            (fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y))) :=
          measurable_const.piecewise hset hm
        have hval : Measurable fun y ↦ (radialDir (a y) (b y)).1 := by
          have heq : (fun y ↦ (radialDir (a y) (b y)).1) =
              Set.piecewise {y | b y = a y}
                (fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single 0 1)
                (fun y ↦ ‖b y - a y‖⁻¹ • (b y - a y)) := by
            ext y; by_cases hy : b y = a y
            · simp [Set.piecewise, hy, coe_radialDir_self]
            · simp [Set.piecewise, hy]
          rwa [heq]
        exact Measurable.subtype_mk hval
      have haes_nΩ : AEStronglyMeasurable (domainOuterNormal Ω) μF :=
        aestronglyMeasurable_domainOuterNormal hΩ hΩo hΩb
      have hR_m : Measurable fun y ↦
          R (mirrorBouncePoint (n m) (d m) x y) (radialDir (mirrorBouncePoint (n m) (d m) x y) x) :=
        Measurable.comp hR.measurable
          (Measurable.prodMk hmb_m (hrad_m _ _ hmb_m measurable_const))
      have hQ_m : Measurable fun y ↦ Q y (radialDir y (mirrorBouncePoint (n m) (d m) x y)) :=
        Measurable.comp hQ.measurable
          (Measurable.prodMk measurable_id (hrad_m _ _ measurable_id hmb_m))
      have hw_m : AEStronglyMeasurable (fun y ↦
          negPart ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ /
            (‖mirrorBouncePoint (n m) (d m) x y - y‖ *
              (‖x - mirrorBouncePoint (n m) (d m) x y‖ +
                ‖mirrorBouncePoint (n m) (d m) x y - y‖) ^ (2 : ℕ))) μF := by
        have hinner : AEStronglyMeasurable
            (fun y ↦ ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ) μF :=
          (Measurable.aestronglyMeasurable (Measurable.sub hmb_m measurable_id)).inner haes_nΩ
        have hnum : AEStronglyMeasurable
            (fun y ↦
              negPart ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ) μF := by
          have heq :
              (fun y ↦ negPart ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ) =
              fun y ↦ max 0 (-⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ) :=
            funext fun _ ↦ negPart_def _
          rw [heq]; exact (continuous_const.max continuous_id.neg).comp_aestronglyMeasurable hinner
        have hden : Measurable fun y ↦ ‖mirrorBouncePoint (n m) (d m) x y - y‖ *
            (‖x - mirrorBouncePoint (n m) (d m) x y‖ +
              ‖mirrorBouncePoint (n m) (d m) x y - y‖) ^ (2 : ℕ) :=
          Measurable.mul (Measurable.norm (Measurable.sub hmb_m measurable_id))
            (Measurable.pow_const
              (Measurable.add (Measurable.norm (Measurable.sub measurable_const hmb_m))
                (Measurable.norm (Measurable.sub hmb_m measurable_id))) 2)
        exact hnum.mul (Measurable.aestronglyMeasurable (Measurable.inv hden))
      have hE_m : Measurable fun y ↦
          Real.exp (-(segmentOpticalDepth κ x (mirrorBouncePoint (n m) (d m) x y) +
          segmentOpticalDepth κ (mirrorBouncePoint (n m) (d m) x y) y)) := by
        have hseg_m : Measurable
            (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              segmentOpticalDepth κ p.1 p.2) :=
          (jointly_continuous_segmentOpticalDepth hκ).measurable
        exact Real.continuous_exp.measurable.comp
          (continuous_neg.measurable.comp
            (Measurable.add
              (Measurable.comp
                (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                  segmentOpticalDepth κ p.1 p.2)
                hseg_m (Measurable.prodMk measurable_const hmb_m))
              (Measurable.comp
                (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                  segmentOpticalDepth κ p.1 p.2)
                hseg_m (Measurable.prodMk hmb_m measurable_id))))
      have hvec_m : AEStronglyMeasurable (fun y ↦
          (R (mirrorBouncePoint (n m) (d m) x y) (radialDir (mirrorBouncePoint (n m) (d m) x y) x) *
            Q y (radialDir y (mirrorBouncePoint (n m) (d m) x y)) *
            (negPart ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ /
              (‖mirrorBouncePoint (n m) (d m) x y - y‖ *
                (‖x - mirrorBouncePoint (n m) (d m) x y‖ +
                  ‖mirrorBouncePoint (n m) (d m) x y - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x (mirrorBouncePoint (n m) (d m) x y) +
              segmentOpticalDepth κ (mirrorBouncePoint (n m) (d m) x y) y))) •
            (radialDir (mirrorBouncePoint (n m) (d m) x y) x).1) μF :=
        ((((Measurable.aestronglyMeasurable (Measurable.mul hR_m hQ_m)).mul hw_m).mul
          (Measurable.aestronglyMeasurable hE_m)).smul
          (Measurable.aestronglyMeasurable
            (Measurable.comp measurable_subtype_coe (hrad_m _ _ hmb_m measurable_const))))
      have hcongr_ind : (fun y ↦ (Γ m).indicator (fun x' ↦
          (R x' (radialDir x' x) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y))) •
            (radialDir x' x).1) (mirrorBouncePoint (n m) (d m) x y)) =
          fun y ↦ (Γ m).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
            (mirrorBouncePoint (n m) (d m) x y) •
            ((R (mirrorBouncePoint (n m) (d m) x y)
                (radialDir (mirrorBouncePoint (n m) (d m) x y) x) *
              Q y (radialDir y (mirrorBouncePoint (n m) (d m) x y)) *
              (negPart ⟪mirrorBouncePoint (n m) (d m) x y - y, domainOuterNormal Ω y⟫_ℝ /
                (‖mirrorBouncePoint (n m) (d m) x y - y‖ *
                  (‖x - mirrorBouncePoint (n m) (d m) x y‖ +
                    ‖mirrorBouncePoint (n m) (d m) x y - y‖) ^ (2 : ℕ))) *
              Real.exp (-(segmentOpticalDepth κ x (mirrorBouncePoint (n m) (d m) x y) +
                segmentOpticalDepth κ (mirrorBouncePoint (n m) (d m) x y) y))) •
              (radialDir (mirrorBouncePoint (n m) (d m) x y) x).1) := by
        ext y; by_cases hmem : mirrorBouncePoint (n m) (d m) x y ∈ Γ m <;> simp [hmem]
      rw [IntegrableOn, hcongr_ind]
      have hcomp1 : IsCompact (closure Ω ×ˢ (Set.univ : Set (UnitSphere 3))) :=
        hΩb.isCompact_closure.prod isCompact_univ
      have hcomp2 : IsCompact (closure Ω ×ˢ closure Ω) :=
        hΩb.isCompact_closure.prod hΩb.isCompact_closure
      obtain ⟨MR, hMR⟩ := hcomp1.exists_bound_of_continuousOn hR.continuousOn
      obtain ⟨MQ, hMQ⟩ := hcomp1.exists_bound_of_continuousOn hQ.continuousOn
      have hexp_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-(segmentOpticalDepth κ x p.1 + segmentOpticalDepth κ p.1 p.2)) :=
        Real.continuous_exp.comp (((jointly_continuous_segmentOpticalDepth hκ).comp
          (continuous_const.prodMk continuous_fst)).add
          (jointly_continuous_segmentOpticalDepth hκ)).neg
      obtain ⟨ME, hME⟩ := hcomp2.exists_bound_of_continuousOn hexp_cont.continuousOn
      let M_b : ℝ := max MR 0 * max MQ 0 * r₀ ^ (-2 : ℝ) * max ME 0
      have hnorm_nΩ : ∀ᵐ y ∂μF, ‖domainOuterNormal Ω y‖ = 1 :=
        ae_norm_domainOuterNormal_eq_one hΩ hΩo
      have hind_m : Measurable fun y ↦
          (Γ m).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)
            (mirrorBouncePoint (n m) (d m) x y) :=
        Measurable.comp (g := (Γ m).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ))
          (measurable_const.indicator (hΓ_meas m)) hmb_m
      refine Integrable.of_bound
        ((Measurable.aestronglyMeasurable hind_m).smul hvec_m) M_b ?_
      filter_upwards [ae_restrict_mem measurableSet_frontier, hnorm_nΩ] with y hy hn1
      by_cases hx'Γ : mirrorBouncePoint (n m) (d m) x y ∈ Γ m
      · simp only [indicator_of_mem hx'Γ, Pi.one_apply, one_smul]
        set x' := mirrorBouncePoint (n m) (d m) x y
        have hx'cl : x' ∈ closure Ω := (hΓ_sub m hx'Γ).1.1
        have hx'_not_Ω : x' ∉ Ω := by
          have h := (hΓ_sub m hx'Γ).1.2; rwa [hΩo.interior_eq] at h
        have hxx'_ge : r₀ ≤ ‖x - x'‖ := by
          rw [norm_sub_rev]
          exact by_contra fun hlt ↦ hx'_not_Ω (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))
        have hsum_ge : r₀ ≤ ‖x - x'‖ + ‖x' - y‖ :=
          hxx'_ge.trans (le_add_of_nonneg_right (norm_nonneg _))
        have hw_nn : 0 ≤ negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ)) :=
          div_nonneg (negPart_nonneg _)
            (mul_nonneg (norm_nonneg _) (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))
        have hw_le : negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
            (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ)) ≤ r₀ ^ (-2 : ℝ) := by
          by_cases hxy0 : ‖x' - y‖ = 0
          · simp only [hxy0, zero_mul, div_zero]; positivity
          · have hxy_pos : 0 < ‖x' - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy0)
            have hnp_le : negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ ≤ ‖x' - y‖ := by
              rw [negPart_def]; refine max_le (norm_nonneg _) ?_
              calc -⟪x' - y, domainOuterNormal Ω y⟫_ℝ = ⟪y - x', domainOuterNormal Ω y⟫_ℝ := by
                    rw [← inner_neg_left, neg_sub]
                _ ≤ ‖y - x'‖ * ‖domainOuterNormal Ω y‖ := real_inner_le_norm _ _
                _ = ‖x' - y‖ := by rw [hn1, mul_one, norm_sub_rev]
            calc negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
                  (‖x' - y‖ * (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ))
                ≤ ‖x' - y‖ / (‖x' - y‖ * r₀ ^ (2 : ℕ)) := by
                  refine div_le_div₀ (norm_nonneg _) hnp_le (mul_pos hxy_pos (pow_pos hr₀ 2)) ?_
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hsum_ge 2) hxy_pos.le
              _ = r₀ ^ (-2 : ℝ) := by
                  rw [div_mul_eq_div_div, div_self hxy0, one_div, Real.rpow_neg hr₀.le]; norm_cast
        rw [norm_smul, mem_sphere_zero_iff_norm.mp (radialDir _ _).2, mul_one,
          norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hw_nn]
        refine mul_le_mul
          (mul_le_mul
            (mul_le_mul ((hMR (x', radialDir x' x) ⟨hx'cl, mem_univ _⟩).trans (le_max_left _ _))
              ((hMQ (y, radialDir y x') ⟨hy.1, mem_univ _⟩).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _))
            hw_le hw_nn (by positivity))
          ((hME (x', y) ⟨hx'cl, hy.1⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      · simp only [indicator_of_notMem hx'Γ, zero_smul, norm_zero]; positivity
    rw [real_inner_comm, ← integral_inner hrhs_int]
    refine setIntegral_congr_fun measurableSet_frontier fun y _ ↦ ?_
    by_cases hmem : mirrorBouncePoint (n m) (d m) x y ∈ Γ m
    · simp [hmem, inner_smul_right, real_inner_comm]
    · simp [hmem]
  have h_vol_m : ∀ m : Fin M,
      (4 * Real.pi)⁻¹ • ∫ ω : UnitSphere 3, ((D m).indicator (g_vol m) ω) • ω.1 ∂sphereMeasure 3 =
        (4 * Real.pi)⁻¹ • ∫ y in Ω,
          (Γ m).indicator (fun x' ↦
            (Real.exp (-(segmentOpticalDepth κ x x' + segmentOpticalDepth κ x' y)) /
              (‖x - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
              R x' (radialDir x' x) * S y (radialDir y x')) •
              (radialDir x' x).1)
            (mirrorBouncePoint (n m) (d m) x y) := by
    intro m; congr 1
    have h1 := integral_mirror_volume_smul (F := EuclideanSpace ℝ (Fin 3)) hΩ hΩo hΩb hx
      (hΓ_sub m) (hΓ_meas m) (hΩ_lt m) (hW m) κ R S (fun ω : UnitSphere 3 ↦ ω.1) (h_refl m)
      (integrableOn_reflVolumeFlux_mirror κ R S (hS_refl m))
      (intervalIntegrable_reflVolumeFlux_ray hΩb hx (hΩ_lt m) κ R S (hS_ray m))
    have h_lhs_congr : ∫ ω : UnitSphere 3, ((D m).indicator (g_vol m) ω) • ω.1 ∂sphereMeasure 3 =
        ∫ ω in D m, (R (backwardEntryPoint Ω x ω) ω *
          ∫ u in Ioo (0 : ℝ) (boundaryExitTime Ω (backwardEntryPoint Ω x ω) (dirReflect (n m) ω)),
            Real.exp (-(segmentOpticalDepth κ x (backwardEntryPoint Ω x ω) +
              segmentOpticalDepth κ (backwardEntryPoint Ω x ω)
                (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1))) *
            S (backwardEntryPoint Ω x ω - u • (dirReflect (n m) ω).1) (dirReflect (n m) ω)) •
          ω.1 ∂sphereMeasure 3 := by
      rw [← integral_indicator (hD_meas m)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      by_cases hmem : ω ∈ D m
      · rw [indicator_of_mem hmem, indicator_of_mem hmem]; dsimp only [g_vol]
        rw [mul_assoc]
        congr 1; congr 1
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [neg_add_rev, Real.exp_add, mul_comm (Real.exp (-segmentOpticalDepth κ _ _))]; ring
      · simp [hmem]
    rw [h_lhs_congr, h1]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun m _ ↦ by rw [smul_add, h_bdy_m m, h_vol_m m],
    Finset.sum_add_distrib]
  abel

end Papers.arxiv_2306_05833
