module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04489.Preliminaries
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# ODE Reparametrization, Local Quadrature, and Symmetries

This module completes the remaining Section 1 and Section 2.1 results of `arXiv:2312.04489`:
reparametrization of arbitrary integral curves of `A = ∂_x + φ ∂_u` as graph solutions, exactness
and area-form pullback under `ψ(x, u) = (x, F(x, u))`, non-constant local quadrature, coordinate
Lie-bracket identities, the flow-invariance characterization of Lie point symmetries, and the
`∂_u` symmetrizing-factor identities.

## Main declarations

* `exists_isODESolution_reparam_of_isMIntegralCurveOn`: converse integral-curve
  reparametrization.
* `isFirstIntegral_and_isIntegratingFactor_of_mextDeriv_eq`, `mpullback_stdAreaForm_eq_smul`,
  `exists_nhds_nonconstant_firstIntegral_of_isIntegratingFactor`: exactness, area-form pullback,
  and non-constant local quadrature.
* `coordX_mlieBracket`, `coordU_mlieBracket`, `isLiePointSymmetry_iff_pde`,
  `isIntegratingFactor_of_isLiePointSymmetry`, `isLiePointSymmetry_iff_flow_preserves_odeVecField`:
  coordinate Lie-bracket identities, determining PDE, integrating factors from symmetries, and
  flow-invariance characterization.
* `isSymmetrizingFactor_partialUField_iff`, `mlieBracket_smul_partialUField_odeVecField`:
  symmetrizing factors for `∂_u`.

## Source correspondence

* Section 1 & Section 2.1 (`arXiv:2312.04489`): integral-curve reparametrization, `dF = μ ω`,
  `ψ^*(dx ∧ dc) = μ Ω`, `μ = (η - ξ φ)⁻¹`, Proposition 2.1 (`propCaract`), and `∂_u`
  symmetrizing factors.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Converse Integral-Curve Reparametrization -/

/-- Any smooth integral curve `γ` of `A = ∂_x + φ ∂_u` on an open interval `J` reparametrizes by
translation to the graph curve of a smooth solution `f` of `du/dx = φ(x, u)`. -/
theorem exists_isODESolution_reparam_of_isMIntegralCurveOn {U : Opens Plane} (φ : U → ℝ)
    (p₀ : U) {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {γ : ℝ → U}
    (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ γ J)
    (hγ : IsMIntegralCurveOn γ (odeVecField φ) J) :
    let x₀ := coordX (γ t₀).1
    let I := (fun x : ℝ ↦ x - x₀ + t₀) ⁻¹' J
    let f := fun x : ℝ ↦ coordU (γ (x - x₀ + t₀)).1
    IsODESolution φ f I ∧ ∀ x ∈ I, graphCurve U p₀ f x = γ (x - x₀ + t₀) := by
  intro x₀ I f
  have hshift_cont : Continuous (fun x : ℝ ↦ x - x₀ + t₀) :=
    (continuous_id.sub continuous_const).add continuous_const
  have hI_open : IsOpen I := hJ_open.preimage hshift_cont
  have hI_ord : I.OrdConnected := by
    refine ⟨fun x₁ hx₁ x₂ hx₂ x hx ↦ ?_⟩
    exact hJ_ord.out hx₁ hx₂ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hγ_x_deriv (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (fun s ↦ coordX (γ s).1) 1 t := by
    have ht_nhds : J ∈ 𝓝 t := hJ_open.mem_nhds ht
    have hcurve := (hγ t ht).hasMFDerivAt ht_nhds
    have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_coordX U (γ t)).mdifferentiableAt (by simp)) hcurve
    refine hcomp.congr_deriv ?_
    rw [← dirDeriv_def, dirDeriv_coordX, coordX_odeVecField]
  have hγ_x_eq (t : ℝ) (ht : t ∈ J) : coordX (γ t).1 = t - t₀ + x₀ := by
    have hdiff (s : ℝ) (hs : s ∈ J) :
        HasDerivAt ((fun r ↦ coordX (γ r).1) - id) 0 s := by
      have h := (hγ_x_deriv s hs).sub (hasDerivAt_id s)
      rwa [sub_self] at h
    have hc := hJ_open.is_const_of_deriv_eq_zero hJ_ord.isPreconnected
      (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hdiff s hs).deriv) ht ht₀
    simp only [Pi.sub_apply, id_eq] at hc
    linarith
  have hmaps : ∀ x ∈ I, mkPlane x (f x) ∈ U := by
    intro x hx
    have hx_val : coordX (γ (x - x₀ + t₀)).1 = x := by
      rw [hγ_x_eq _ hx]
      ring
    have hmk : mkPlane x (f x) = (γ (x - x₀ + t₀)).1 := by
      conv_lhs => arg 1; rw [← hx_val]
      exact mkPlane_coord _
    rw [hmk]
    exact (γ (x - x₀ + t₀)).2
  have hf_sm : ContDiffOn ℝ ∞ f I := by
    have hshift_sm : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x - x₀ + t₀) I :=
      ((contDiff_id.sub contDiff_const).add contDiff_const).contDiffOn
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ coordU (γ (x - x₀ + t₀)).1) I :=
      (contMDiff_coordU U).comp_contMDiffOn (hγ_sm.comp hshift_sm.contMDiffOn fun _ hx ↦ hx)
    rwa [contMDiffOn_iff_contDiffOn] at hcm
  have hderiv_eq : ∀ x ∈ I, ∀ h : mkPlane x (f x) ∈ U,
      deriv f x = φ ⟨mkPlane x (f x), h⟩ := by
    intro x hx hxU
    have hx_nhds : J ∈ 𝓝 (x - x₀ + t₀) := hJ_open.mem_nhds hx
    have hcurve := (hγ (x - x₀ + t₀) hx).hasMFDerivAt hx_nhds
    have hshift : HasDerivAt (fun y : ℝ ↦ y - x₀ + t₀) 1 x :=
      ((hasDerivAt_id x).sub_const x₀).add_const t₀
    have hf_deriv : deriv f x = mvfderiv I2 (fun q : U ↦ coordU q.1)
        (γ (x - x₀ + t₀)) (odeVecField φ (γ (x - x₀ + t₀))) := by
      have hc := (TauCeti.Manifold.hasDerivAt_comp_curve
        ((contMDiff_coordU U _).mdifferentiableAt (by simp)) hcurve).comp x hshift
      simpa only [mul_one, Function.comp_def] using hc.deriv
    rw [hf_deriv, ← dirDeriv_def, dirDeriv_coordU, coordU_odeVecField]
    have hx_val : coordX (γ (x - x₀ + t₀)).1 = x := by
      rw [hγ_x_eq _ hx]
      ring
    have hmk_U : (⟨mkPlane x (f x), hxU⟩ : U) = γ (x - x₀ + t₀) := by
      apply Subtype.ext
      change mkPlane x (f x) = (γ (x - x₀ + t₀)).1
      conv_lhs => arg 1; rw [← hx_val]
      exact mkPlane_coord _
    rw [hmk_U]
  refine ⟨⟨hI_open, hI_ord, hf_sm, hmaps, hderiv_eq⟩, fun x hx ↦ ?_⟩
  rw [graphCurve_of_mem (hmaps x hx)]
  apply Subtype.ext
  have hx_val : coordX (γ (x - x₀ + t₀)).1 = x := by
    rw [hγ_x_eq _ hx]
    ring
  change mkPlane x (f x) = (γ (x - x₀ + t₀)).1
  conv_lhs => arg 1; rw [← hx_val]
  exact mkPlane_coord _

/-! ### Exactness, Area-Form Pullback, and Non-Constant Local Quadrature -/

/-- If `dF = μ ω` everywhere on `U` for smooth `F, μ : U → ℝ`, then `F` is a first integral of
`A = ∂_x + φ ∂_u` and `μ` is an integrating factor of `ω`. -/
theorem isFirstIntegral_and_isIntegratingFactor_of_mextDeriv_eq {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {F μ : U → ℝ}
    (hF : ContMDiff I2 𝓘(ℝ) ∞ F) (hμ : ContMDiff I2 𝓘(ℝ) ∞ μ)
    (hdF : ∀ p : U, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F) p =
      μ p • (odeForm φ hφ).1 p) :
    IsFirstIntegral (odeVecField φ) F ∧ IsIntegratingFactor φ hφ μ := by
  refine ⟨⟨hF, fun p ↦ ?_⟩, ⟨hμ, ?_⟩⟩
  · have h := congrArg (fun α : TangentSpace I2 p [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![odeVecField φ p]) (hdF p)
    rw [TauCeti.mextDeriv_ofFunction] at h
    change dirDeriv (odeVecField φ) F p = μ p * (odeForm φ hφ).1 p ![odeVecField φ p] at h
    rw [odeForm_odeVecField, mul_zero] at h
    exact h
  · have hfun : (fun p : U ↦ μ p • (odeForm φ hφ).1 p) =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F) :=
      funext fun p ↦ (hdF p).symm
    rw [hfun]
    exact TauCeti.mextDeriv_mextDeriv_ofFunction (hF.of_le (by simp))

/-- For `dF = μ ω` and the map `ψ(x, u) = (x, F(x, u))`, the pullback of the area form `dx ∧ du`
on `Plane` along `ψ` equals `μ Ω = μ (dx ∧ du)` on `U`. -/
theorem mpullback_stdAreaForm_eq_smul {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {F μ : U → ℝ} (hF : ContMDiff I2 𝓘(ℝ) ∞ F)
    (hdF : ∀ p : U, TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F) p =
      μ p • (odeForm φ hφ).1 p) (p : U) :
    let ψ : U → Plane := fun q ↦ mkPlane (coordX q.1) (F q)
    TauCeti.mpullback I2 I2 ψ
      ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 coordX)).wedge
        (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 coordU))) p =
      μ p • (stdAreaForm U).1 p := by
  intro ψ
  have hψ_md : MDifferentiable I2 I2 ψ := fun q ↦ by
    have hsm : ContMDiff I2 𝓘(ℝ, Plane) ∞ ψ :=
      contDiff_mkPlane.contMDiff.comp ((contMDiff_coordX U).prodMk_space hF)
    exact (hsm q).mdifferentiableAt (by simp)
  have hcx_md : MDifferentiable I2 𝓘(ℝ) coordX :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).differentiable.mdifferentiable
  have hcu_md : MDifferentiable I2 𝓘(ℝ) coordU :=
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).differentiable.mdifferentiable
  have hpull : TauCeti.mpullback I2 I2 ψ
      ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 coordX)).wedge
        (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 coordU))) =
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 (coordX ∘ ψ))).wedge
        (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 (coordU ∘ ψ))) := by
    rw [TauCeti.mpullback_wedge, TauCeti.mpullback_mextDeriv_ofFunction hψ_md hcx_md,
      TauCeti.mpullback_mextDeriv_ofFunction hψ_md hcu_md]
  have hcx_eq : (coordX ∘ ψ) = fun q : U ↦ coordX q.1 := by
    funext q
    simp [ψ]
  have hcu_eq : (coordU ∘ ψ) = F := by
    funext q
    simp [ψ]
  rw [hpull, hcx_eq, hcu_eq]
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 (fun q : U ↦ coordX q.1))).wedge
    (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F))) p ![v 0, v 1] =
    (μ p • (stdAreaForm U).1 p) ![v 0, v 1]
  rw [TauCeti.RoughForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    stdAreaForm_apply]
  have hdx1 : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 (fun q : U ↦ coordX q.1))
      p ![v 0] = coordX (tangentSpaceCastModel I2 p (v 0)) := by
    rw [TauCeti.mextDeriv_ofFunction]
    exact dirDeriv_coordX (fun _ ↦ v 0) p
  have hdx2 : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 (fun q : U ↦ coordX q.1))
      p ![v 1] = coordX (tangentSpaceCastModel I2 p (v 1)) := by
    rw [TauCeti.mextDeriv_ofFunction]
    exact dirDeriv_coordX (fun _ ↦ v 1) p
  have hdF1 : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F) p ![v 0] =
      μ p * (-φ p * coordX (tangentSpaceCastModel I2 p (v 0)) +
        coordU (tangentSpaceCastModel I2 p (v 0))) := by
    rw [hdF p, ContinuousAlternatingMap.smul_apply, smul_eq_mul, odeForm_apply]
  have hdF2 : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I2 F) p ![v 1] =
      μ p * (-φ p * coordX (tangentSpaceCastModel I2 p (v 1)) +
        coordU (tangentSpaceCastModel I2 p (v 1))) := by
    rw [hdF p, ContinuousAlternatingMap.smul_apply, smul_eq_mul, odeForm_apply]
  rw [hdx1, hdx2, hdF1, hdF2]
  ring

/-- When `μ` is an integrating factor and `μ p₀ ≠ 0`, the local quadrature `F` on `W ∈ 𝓝 p₀`
from `exists_nhds_firstIntegral_of_isIntegratingFactor` satisfies `∂_u F = μ` and `μ ≠ 0`
everywhere on `W`, so `F` is locally non-constant on every neighborhood of `p₀`. -/
theorem exists_nhds_nonconstant_firstIntegral_of_isIntegratingFactor {U : Opens Plane}
    (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ}
    (hμ : IsIntegratingFactor φ hφ μ) {p₀ : U} (hμ0 : μ p₀ ≠ 0) :
    ∃ W ∈ 𝓝 p₀, ∃ F : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ F ∧
      (∀ p ∈ W, (∀ v : TangentSpace I2 p, mvfderiv I2 F p v = μ p * (odeForm φ hφ).1 p ![v]) ∧
        dirDeriv (odeVecField φ) F p = 0) ∧
      (∀ p ∈ W, dirDeriv (partialUField U) F p = μ p ∧ μ p ≠ 0) := by
  obtain ⟨W₀, hW₀, F, hF, hF_prop⟩ :=
    exists_nhds_firstIntegral_of_isIntegratingFactor φ hφ hμ p₀
  have hμ_ne : {p : U | μ p ≠ 0} ∈ 𝓝 p₀ := hμ.1.continuous.continuousAt.eventually_ne hμ0
  refine ⟨W₀ ∩ {p : U | μ p ≠ 0}, Filter.inter_mem hW₀ hμ_ne, F, hF,
    fun p hp ↦ hF_prop p hp.1, fun p hp ↦ ⟨?_, hp.2⟩⟩
  rw [dirDeriv_def, (hF_prop p hp.1).1 (partialUField U p), odeForm_partialUField, mul_one]

/-! ### Coordinate Lie Brackets, Determining PDE, and Proposition 2.1 -/

/-- The `x`-component of `[V, W]` at `p : U` is `V(W^x) - W(V^x)`. -/
theorem coordX_mlieBracket {U : Opens Plane} {V W : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    (hW : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (W p : TangentBundle I2 U)))
    (p : U) :
    coordX (tangentSpaceCastModel I2 p (mlieBracket I2 V W p)) =
      dirDeriv V (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (W q))) p -
        dirDeriv W (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) p := by
  have h := dirDeriv_mlieBracket (I := I2) (V := V) (W := W)
    ((contMDiff_coordX U p).of_le (by simp))
    (hV.mdifferentiable (by simp) p) (hW.mdifferentiable (by simp) p)
  have hW_fun : dirDeriv W (fun z : U ↦ coordX z.1) =
      fun q : U ↦ coordX (tangentSpaceCastModel I2 q (W q)) :=
    funext fun q ↦ dirDeriv_coordX W q
  have hV_fun : dirDeriv V (fun z : U ↦ coordX z.1) =
      fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q)) :=
    funext fun q ↦ dirDeriv_coordX V q
  rw [dirDeriv_coordX, hW_fun, hV_fun] at h
  exact h

/-- The `u`-component of `[V, W]` at `p : U` is `V(W^u) - W(V^u)`. -/
theorem coordU_mlieBracket {U : Opens Plane} {V W : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    (hW : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (W p : TangentBundle I2 U)))
    (p : U) :
    coordU (tangentSpaceCastModel I2 p (mlieBracket I2 V W p)) =
      dirDeriv V (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (W q))) p -
        dirDeriv W (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) p := by
  have h := dirDeriv_mlieBracket (I := I2) (V := V) (W := W)
    ((contMDiff_coordU U p).of_le (by simp))
    (hV.mdifferentiable (by simp) p) (hW.mdifferentiable (by simp) p)
  have hW_fun : dirDeriv W (fun z : U ↦ coordU z.1) =
      fun q : U ↦ coordU (tangentSpaceCastModel I2 q (W q)) :=
    funext fun q ↦ dirDeriv_coordU W q
  have hV_fun : dirDeriv V (fun z : U ↦ coordU z.1) =
      fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q)) :=
    funext fun q ↦ dirDeriv_coordU V q
  rw [dirDeriv_coordU, hW_fun, hV_fun] at h
  exact h

private theorem odeForm_mlieBracket_eq {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) (p : U) :
    (odeForm φ hφ).1 p ![mlieBracket I2 V (odeVecField φ) p] =
      dirDeriv (partialUField U) φ p *
          (coordU (tangentSpaceCastModel I2 p (V p)) -
            coordX (tangentSpaceCastModel I2 p (V p)) * φ p) -
        dirDeriv (odeVecField φ)
          (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q)) -
            coordX (tangentSpaceCastModel I2 q (V q)) * φ q) p := by
  have hA := contMDiff_odeVecField hφ
  have hV_x : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) :=
    contMDiff_dirDeriv hV (contMDiff_coordX U) |>.congr fun q ↦ by simp
  have hV_u : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) :=
    contMDiff_dirDeriv hV (contMDiff_coordU U) |>.congr fun q ↦ by simp
  have hV_x_md : MDifferentiableAt I2 𝓘(ℝ)
      (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) p :=
    hV_x.mdifferentiable (by simp) p
  have hV_u_md : MDifferentiableAt I2 𝓘(ℝ)
      (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) p :=
    hV_u.mdifferentiable (by simp) p
  have hφ_md : MDifferentiableAt I2 𝓘(ℝ) φ p := hφ.mdifferentiable (by simp) p
  rw [odeForm_apply, coordX_mlieBracket hV hA p, coordU_mlieBracket hV hA p]
  simp only [coordX_odeVecField, coordU_odeVecField, dirDeriv_const]
  have hsub_eq : dirDeriv (odeVecField φ)
      (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q)) -
        coordX (tangentSpaceCastModel I2 q (V q)) * φ q) p =
      dirDeriv (odeVecField φ) (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) p -
        (coordX (tangentSpaceCastModel I2 p (V p)) * dirDeriv (odeVecField φ) φ p +
          dirDeriv (odeVecField φ) (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) p *
            φ p) := by
    change dirDeriv (odeVecField φ)
        ((fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) -
          ((fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) * φ)) p = _
    rw [dirDeriv_sub (odeVecField φ) hV_u_md (hV_x_md.mul hφ_md),
      dirDeriv_mul (odeVecField φ) hV_x_md hφ_md]
  have hV_exp : dirDeriv V (fun q : U ↦ φ q) p =
      coordX (tangentSpaceCastModel I2 p (V p)) * dirDeriv (partialXField U) φ p +
        coordU (tangentSpaceCastModel I2 p (V p)) * dirDeriv (partialUField U) φ p := by
    have hV_sum := tangent_eq_coord_sum U p (V p)
    rw [dirDeriv_def]
    conv_lhs => arg 2; rw [hV_sum]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rw [hsub_eq, hV_exp]
  simp only [dirDeriv_odeVecField]
  ring

/-- Determining PDE characterization for Lie point symmetries: a smooth vector field
`V = ξ ∂_x + η ∂_u` is a Lie point symmetry of `du/dx = φ` iff `A(η - ξ φ) = φ_u (η - ξ φ)`. -/
theorem isLiePointSymmetry_iff_pde {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) :
    IsLiePointSymmetry φ V ↔
      ∀ p : U, dirDeriv (odeVecField φ)
        (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q)) -
          coordX (tangentSpaceCastModel I2 q (V q)) * φ q) p =
        dirDeriv (partialUField U) φ p *
          (coordU (tangentSpaceCastModel I2 p (V p)) -
            coordX (tangentSpaceCastModel I2 p (V p)) * φ p) := by
  rw [isLiePointSymmetry_iff]
  constructor
  · rintro ⟨_, ρ, _, hbr⟩ p
    have h0 := congrArg (fun v ↦ (odeForm φ hφ).1 p ![v]) (hbr p)
    have hω_smul : (odeForm φ hφ).1 p ![ρ p • odeVecField φ p] = 0 := by
      have hs := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_smul ![]
        (ρ p) (odeVecField φ p)
      have hv1 : Matrix.vecCons (ρ p • odeVecField φ p) ![] = ![ρ p • odeVecField φ p] := by
        ext i; fin_cases i; rfl
      have hv2 : Matrix.vecCons (odeVecField φ p) ![] = ![odeVecField φ p] := by
        ext i; fin_cases i; rfl
      change ((odeForm φ hφ).1 p).toAlternatingMap ![ρ p • odeVecField φ p] = 0
      rw [← hv1, hs, hv2, smul_eq_mul]
      change ρ p * (odeForm φ hφ).1 p ![odeVecField φ p] = 0
      rw [odeForm_odeVecField φ hφ p, mul_zero]
    rw [hω_smul, odeForm_mlieBracket_eq φ hφ hV p] at h0
    linarith
  · intro hpde
    refine ⟨hV, ?_⟩
    let ρ : U → ℝ := fun p ↦
      coordX (tangentSpaceCastModel I2 p (mlieBracket I2 V (odeVecField φ) p))
    have hbr_sm : ContMDiff I2 I2.tangent ∞
        (fun p : U ↦ (mlieBracket I2 V (odeVecField φ) p : TangentBundle I2 U)) :=
      contMDiff_mlieBracket hV (contMDiff_odeVecField hφ)
    have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := fun p ↦ by
      have hmv := (ContMDiffAt.contMDiffAt_mvfderiv_apply ((contMDiff_coordX U) p) le_rfl).comp
        p (hbr_sm p)
      simpa only [Function.comp_def, ← dirDeriv_def, dirDeriv_coordX] using hmv
    refine ⟨ρ, hρ_sm, fun p ↦ ?_⟩
    have hω0 : (odeForm φ hφ).1 p ![mlieBracket I2 V (odeVecField φ) p] = 0 := by
      rw [odeForm_mlieBracket_eq φ hφ hV p, hpde p, sub_self]
    rw [odeForm_apply] at hω0
    apply (tangentSpaceCastModel I2 p).injective
    rw [map_smul, tangentSpaceCastModel_odeVecField]
    ext i
    fin_cases i
    · simp [ρ, coordX_def]
    · have h0' : (basisX : Plane) 1 = 0 := basisX_one
      have h1' : (basisU : Plane) 1 = 1 := basisU_one
      change (tangentSpaceCastModel I2 p (mlieBracket I2 V (odeVecField φ) p)) 1 =
        ρ p * (basisX 1 + φ p * basisU 1)
      rw [h0', h1']
      have hu : coordU (tangentSpaceCastModel I2 p (mlieBracket I2 V (odeVecField φ) p)) =
          φ p * coordX (tangentSpaceCastModel I2 p (mlieBracket I2 V (odeVecField φ) p)) := by
        linarith
      simpa [ρ, coordU_def] using hu.trans (mul_comm _ _)

/-- Lie's integrating-factor formula: if `V = ξ ∂_x + η ∂_u` is a Lie point symmetry of
`du/dx = φ` with `η - ξ φ ≠ 0` everywhere on `U`, then `μ = (η - ξ φ)⁻¹` is an integrating factor
of `ω = -φ dx + du`. -/
theorem isIntegratingFactor_of_isLiePointSymmetry {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hsymm : IsLiePointSymmetry φ V)
    (hne : ∀ p : U, coordU (tangentSpaceCastModel I2 p (V p)) -
      coordX (tangentSpaceCastModel I2 p (V p)) * φ p ≠ 0) :
    IsIntegratingFactor φ hφ (fun p : U ↦
      (coordU (tangentSpaceCastModel I2 p (V p)) -
        coordX (tangentSpaceCastModel I2 p (V p)) * φ p)⁻¹) := by
  let h : U → ℝ := fun p ↦ coordU (tangentSpaceCastModel I2 p (V p)) -
    coordX (tangentSpaceCastModel I2 p (V p)) * φ p
  have hV := hsymm.1
  have hV_x : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) :=
    contMDiff_dirDeriv hV (contMDiff_coordX U) |>.congr fun q ↦ by simp
  have hV_u : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) :=
    contMDiff_dirDeriv hV (contMDiff_coordU U) |>.congr fun q ↦ by simp
  have hh_sm : ContMDiff I2 𝓘(ℝ) ∞ h := hV_u.sub (hV_x.smul hφ)
  have hμ_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ (h p)⁻¹) := fun p ↦
    (hh_sm p).inv₀ (hne p)
  rw [isIntegratingFactor_iff_pde φ hφ hμ_sm]
  intro p
  have hpde := (isLiePointSymmetry_iff_pde φ hφ hV).1 hsymm p
  have hmul : h * (fun q ↦ (h q)⁻¹) = fun _ ↦ 1 := funext fun q ↦ mul_inv_cancel₀ (hne q)
  have h0 := dirDeriv_mul (odeVecField φ) (hh_sm.mdifferentiable (by simp) p)
    (hμ_sm.mdifferentiable (by simp) p)
  have h1 : dirDeriv (odeVecField φ) (h * fun q ↦ (h q)⁻¹) p = 0 := by
    rw [hmul, dirDeriv_const]
  rw [h1] at h0
  have h0' : h p * dirDeriv (odeVecField φ) (fun q ↦ (h q)⁻¹) p +
      dirDeriv (odeVecField φ) h p * (h p)⁻¹ = 0 := by
    simpa using h0.symm
  have hdiv : dirDeriv (odeVecField φ) (fun q ↦ (h q)⁻¹) p =
      -(dirDeriv (odeVecField φ) h p * (h p)⁻¹) / h p :=
    eq_div_of_mul_eq (hne p) (by linarith [h0'])
  rw [hdiv]
  change -(dirDeriv (odeVecField φ) h p * (h p)⁻¹) / h p +
    dirDeriv (partialUField U) φ p * (h p)⁻¹ = 0
  have hpde' : dirDeriv (odeVecField φ) h p = dirDeriv (partialUField U) φ p * h p := hpde
  rw [hpde']
  have hh0 : h p ≠ 0 := hne p
  field_simp
  ring

private theorem hasDerivAt_fderiv_schwarz_eval {h_coord : ℝ × ℝ → Plane}
    {V_ext : Plane → Plane} {s : ℝ} {w₀ : Plane}
    (hh_sm : ContDiffAt ℝ ∞ h_coord (s, 0))
    (hV_ext : DifferentiableAt ℝ V_ext (h_coord (s, 0)))
    (hw₀ : fderiv ℝ h_coord (s, 0) ((0, 1) : ℝ × ℝ) = w₀)
    (hV_along_t : (fun t ↦ fderiv ℝ h_coord (s, t) ((1, 0) : ℝ × ℝ)) =ᶠ[𝓝 0]
      fun t ↦ V_ext (h_coord (s, t))) :
    HasDerivAt (fun r ↦ fderiv ℝ h_coord (r, 0) ((0, 1) : ℝ × ℝ))
      (fderiv ℝ V_ext (h_coord (s, 0)) w₀) s := by
  have hfderiv : ContDiffAt ℝ ∞ (fderiv ℝ h_coord) (s, 0) :=
    hh_sm.fderiv_right (m := ∞) (by simp)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ h_coord) (s, 0) :=
    hfderiv.differentiableAt (by simp)
  have hderiv_r : HasDerivAt (fun r ↦ fderiv ℝ h_coord (r, 0) ((0, 1) : ℝ × ℝ))
      (fderiv ℝ (fderiv ℝ h_coord) (s, 0) (1, 0) (0, 1)) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] Plane ↦ L ((0, 1) : ℝ × ℝ))
        (ContinuousLinearMap.apply ℝ Plane ((0, 1) : ℝ × ℝ)) (fderiv ℝ h_coord (s, 0)) :=
      (ContinuousLinearMap.apply ℝ Plane ((0, 1) : ℝ × ℝ)).hasFDerivAt
    exact heval.comp_hasDerivAt s (hf2.hasFDerivAt.comp_hasDerivAt s hlin)
  have hsym_val : fderiv ℝ (fderiv ℝ h_coord) (s, 0) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ h_coord) (s, 0) (0, 1) (1, 0) :=
    (hh_sm.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hderiv_t : HasDerivAt (fun t ↦ fderiv ℝ h_coord (s, t) ((1, 0) : ℝ × ℝ))
      (fderiv ℝ (fderiv ℝ h_coord) (s, 0) (0, 1) (1, 0)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
    have heval : HasFDerivAt (fun L : ℝ × ℝ →L[ℝ] Plane ↦ L ((1, 0) : ℝ × ℝ))
        (ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × ℝ)) (fderiv ℝ h_coord (s, 0)) :=
      (ContinuousLinearMap.apply ℝ Plane ((1, 0) : ℝ × ℝ)).hasFDerivAt
    exact heval.comp_hasDerivAt 0 (hf2.hasFDerivAt.comp_hasDerivAt 0 hlin)
  have h_at0 : HasDerivAt (fun t ↦ h_coord (s, t)) w₀ 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
    have h0 := (hh_sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hlin
    rw [← hw₀]
    exact h0
  have hV_deriv_t : HasDerivAt (fun t ↦ V_ext (h_coord (s, t)))
      (fderiv ℝ V_ext (h_coord (s, 0)) w₀) 0 :=
    hV_ext.hasFDerivAt.comp_hasDerivAt 0 h_at0
  have hval : fderiv ℝ (fderiv ℝ h_coord) (s, 0) (1, 0) (0, 1) =
      fderiv ℝ V_ext (h_coord (s, 0)) w₀ := by
    rw [hsym_val, (hderiv_t.congr_of_eventuallyEq hV_along_t.symm).unique hV_deriv_t]
  exact hval ▸ hderiv_r

private theorem hasDerivAt_odeForm_pushforward_flowOf {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)))
    (p : U) {s : ℝ} (hs : (s, p) ∈ TauCeti.flowDomain V) :
    let K : ℝ → U := fun r ↦ TauCeti.flowOf V r p
    let W_vec : ℝ → Plane := fun r ↦
      tangentSpaceCastModel I2 (K r)
        (mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p))
    let g : ℝ → ℝ := fun r ↦ -φ (K r) * coordX (W_vec r) + coordU (W_vec r)
    HasDerivAt g
      (TauCeti.mlieDerivForm V (odeForm φ hφ).1 (K s)
        ![mfderiv I2 I2 (TauCeti.flowOf V s) p (odeVecField φ p)]) s := by
  intro K W_vec g
  let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
  have hV1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (V q : TangentBundle I2 U)) :=
    hV.of_le (by simp)
  have hA := contMDiff_odeVecField hφ
  have hA1 : ContMDiff I2 I2.tangent (1 : ℕ∞)
      (fun q : U ↦ (odeVecField φ q : TangentBundle I2 U)) := hA.of_le (by simp)
  let z₀ : U := K s
  let Φ_A : ℝ × ℝ → U := fun q ↦ TauCeti.flowOf V q.1 (TauCeti.flowOf (odeVecField φ) q.2 p)
  have hp0A : (0, p) ∈ TauCeti.flowDomain (odeVecField φ) := TauCeti.mem_flowDomain_zero hA1 p
  have hΦ_A_at : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I2 ∞ Φ_A (s, 0) := by
    have hAp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I2 ∞
        (fun q : ℝ × ℝ ↦ TauCeti.flowOf (odeVecField φ) q.2 p) (s, 0) :=
      TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hA contMDiffAt_snd contMDiffAt_const
        (by simpa using hp0A)
    exact TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hV contMDiffAt_fst hAp
      (by simpa [TauCeti.flowOf_zero] using hs)
  let h_coord : ℝ × ℝ → Plane := fun q ↦ (Φ_A q).1
  have hh_sm : ContDiffAt ℝ ∞ h_coord (s, 0) := by
    have hcm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) ∞ h_coord (s, 0) :=
      (TauCeti.ContMDiffAt.subtypeVal_comp_iff U Φ_A (s, 0)).2 hΦ_A_at
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      contMDiffAt_iff_contDiffAt] at hcm
  have hAp_at : ContMDiffAt 𝓘(ℝ, ℝ) I2 ∞ (fun t ↦ TauCeti.flowOf (odeVecField φ) t p) 0 :=
    TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hA contMDiffAt_id contMDiffAt_const hp0A
  have hA_0 : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (fun t ↦ TauCeti.flowOf (odeVecField φ) t p) 0 :=
    hAp_at.mdifferentiableAt (by simp)
  have htrajA : mfderiv 𝓘(ℝ, ℝ) I2 (fun t ↦ TauCeti.flowOf (odeVecField φ) t p) 0 (1 : ℝ) =
      odeVecField φ p := by
    simpa [one_smul] using TauCeti.mfderiv_flowOf_trajectory_zero_apply hA1 p (1 : ℝ)
  have hW_eq : (fun r ↦ fderiv ℝ h_coord (r, 0) ((0, 1) : ℝ × ℝ)) =ᶠ[𝓝 s] W_vec := by
    obtain ⟨u, hu, hu_sm⟩ := hh_sm.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨V₀, hV₀_sub, hV₀_open, hV₀_mem⟩ := mem_nhds_iff.1 hu
    have htend : Tendsto (fun r : ℝ ↦ (r, (0 : ℝ))) (𝓝 s) (𝓝 (s, (0 : ℝ))) :=
      continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
    have hs_nhds : ∀ᶠ r in 𝓝 s, (r, p) ∈ TauCeti.flowDomain V :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        ((TauCeti.isOpen_flowDomain hV1).mem_nhds hs)
    filter_upwards [hs_nhds, htend.eventually (hV₀_open.mem_nhds hV₀_mem)] with r hr hrV
    have hdiff : DifferentiableAt ℝ h_coord (r, 0) :=
      (hu_sm.differentiableOn one_ne_zero (r, 0) (hV₀_sub hrV)).differentiableAt
        (mem_of_superset (hV₀_open.mem_nhds hrV) hV₀_sub)
    have hcomp_fd := (hdiff.hasFDerivAt.comp 0
      ((hasFDerivAt_const r 0).prodMk (hasFDerivAt_id 0))).fderiv
    have h1 : fderiv ℝ h_coord (r, 0) ((0, 1) : ℝ × ℝ) = fderiv ℝ (fun t ↦ h_coord (r, t)) 0 1 := by
      change _ = fderiv ℝ (h_coord ∘ fun t ↦ (r, t)) 0 1
      rw [hcomp_fd]
      simp
    have hV_r : MDifferentiableAt I2 I2 (TauCeti.flowOf V r) p :=
      (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hV contMDiffAt_const contMDiffAt_id
        hr).mdifferentiableAt (by simp)
    have hchain2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I2) (I'' := I2) 0
      hV_r hA_0 (TauCeti.flowOf_zero (odeVecField φ) p) (1 : ℝ)
    have hcomp2 : (TauCeti.flowOf V r ∘ fun t ↦ TauCeti.flowOf (odeVecField φ) t p) =
        fun t ↦ Φ_A (r, t) := rfl
    have hmf_fd : fderiv ℝ (fun t ↦ h_coord (r, t)) 0 1 =
        mfderiv 𝓘(ℝ, ℝ) I2 (fun t ↦ Φ_A (r, t)) 0 (1 : ℝ) := by
      have h_a : fderiv ℝ (fun t ↦ h_coord (r, t)) 0 (1 : ℝ) =
          mvfderiv 𝓘(ℝ, ℝ) (fun t ↦ h_coord (r, t)) 0 (1 : ℝ) :=
        (TauCeti.mvfderiv_eq_fderiv_apply (fun t ↦ h_coord (r, t)) 0 (1 : ℝ)).symm
      have h_b : mvfderiv 𝓘(ℝ, ℝ) (fun t ↦ h_coord (r, t)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (Subtype.val ∘ fun t ↦ Φ_A (r, t)) 0 (1 : ℝ) :=
        mvfderiv_apply_eq_mfderiv_apply (fun t ↦ h_coord (r, t)) 0 (1 : ℝ)
      have h_c : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (Subtype.val ∘ fun t ↦ Φ_A (r, t)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) I2 (fun t ↦ Φ_A (r, t)) 0 (1 : ℝ) :=
        TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (U := U) (1 : ℝ)
      exact h_a.trans (h_b.trans h_c)
    rw [h1, hmf_fd, ← hcomp2, hchain2]
    exact congrArg (fun v : Plane ↦ tangentSpaceCastModel I2 (K r)
      (mfderiv I2 I2 (TauCeti.flowOf V r) p v)) htrajA
  classical
  let e_inv : Plane → U := fun x ↦ if hx : x ∈ (U : Set Plane) then ⟨x, hx⟩ else z₀
  have he_inv_sm : ContMDiffAt 𝓘(ℝ, Plane) I2 ∞ e_inv z₀.1 := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U]
    have hev : (Subtype.val ∘ e_inv) =ᶠ[𝓝 z₀.1] id := by
      filter_upwards [U.isOpen.mem_nhds z₀.2] with x (hx : x ∈ (U : Set Plane))
      change (e_inv x).1 = x
      exact congrArg Subtype.val (dite_eq_left hx)
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  let V_ext : Plane → Plane := fun x ↦ tangentSpaceCastModel I2 (e_inv x) (V (e_inv x))
  have hV_ext : ContDiffAt ℝ ∞ V_ext z₀.1 := by
    have hmv : ContMDiffAt I2 𝓘(ℝ, Plane) ∞
        (fun z : U ↦ mvfderiv I2 (Subtype.val : U → Plane) z (V z)) z₀ :=
      (ContMDiffAt.contMDiffAt_mvfderiv_apply (n := ∞) (m := ∞)
        (contMDiff_subtype_val z₀) (by simp)).comp z₀ (hV z₀)
    have hV_eq : (fun z : U ↦ mvfderiv I2 (Subtype.val : U → Plane) z (V z)) =
        fun z : U ↦ tangentSpaceCastModel I2 z (V z) := by
      funext z
      rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl
    have he_z : e_inv z₀.1 = z₀ := dite_eq_left z₀.2
    have hcm := (hV_eq ▸ hmv).comp_of_eq he_inv_sm he_z
    rwa [contMDiffAt_iff_contDiffAt] at hcm
  have hW_deriv : HasDerivAt W_vec (fderiv ℝ V_ext z₀.1 (W_vec s)) s := by
    have hV_along_t : (fun t ↦ fderiv ℝ h_coord (s, t) ((1, 0) : ℝ × ℝ)) =ᶠ[𝓝 0]
        fun t ↦ V_ext (h_coord (s, t)) := by
      obtain ⟨u, hu, hu_sm⟩ := hh_sm.contDiffOn (m := 1) (by simp) (by simp)
      obtain ⟨V₀, hV₀_sub, hV₀_open, hV₀_mem⟩ := mem_nhds_iff.1 hu
      have htend : Tendsto (fun t : ℝ ↦ (s, t)) (𝓝 0) (𝓝 (s, (0 : ℝ))) :=
        tendsto_const_nhds.prodMk_nhds continuousAt_id.tendsto
      have ht_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), (t, p) ∈ TauCeti.flowDomain (odeVecField φ) :=
        (continuousAt_id.prodMk continuousAt_const).eventually
          ((TauCeti.isOpen_flowDomain hA1).mem_nhds hp0A)
      have ht_V : ∀ᶠ t in 𝓝 (0 : ℝ),
          (s, TauCeti.flowOf (odeVecField φ) t p) ∈ TauCeti.flowDomain V := by
        have hcont : ContinuousAt (fun t ↦ (s, TauCeti.flowOf (odeVecField φ) t p)) 0 :=
          continuousAt_const.prodMk (TauCeti.mdifferentiableAt_flowOf hA1 hp0A).continuousAt
        exact hcont.eventually ((TauCeti.isOpen_flowDomain hV1).mem_nhds
          (by simpa [TauCeti.flowOf_zero] using hs))
      filter_upwards [ht_nhds, ht_V, htend.eventually (hV₀_open.mem_nhds hV₀_mem)]
        with t ht htV htV0
      have hdiff : DifferentiableAt ℝ h_coord (s, t) :=
        (hu_sm.differentiableOn one_ne_zero (s, t) (hV₀_sub htV0)).differentiableAt
          (mem_of_superset (hV₀_open.mem_nhds htV0) hV₀_sub)
      have hcomp_fd := (hdiff.hasFDerivAt.comp s
        ((hasFDerivAt_id (𝕜 := ℝ) (E := ℝ) s).prodMk (hasFDerivAt_const t s))).fderiv
      have h1 : fderiv ℝ h_coord (s, t) ((1, 0) : ℝ × ℝ) =
          fderiv ℝ (fun r ↦ h_coord (r, t)) s 1 := by
        change _ = fderiv ℝ (h_coord ∘ fun x ↦ (id x, t)) s 1
        rw [hcomp_fd]
        simp
      have htrajV : mfderiv 𝓘(ℝ, ℝ) I2 (fun r ↦ Φ_A (r, t)) s (1 : ℝ) = V (Φ_A (s, t)) := by
        simpa [Φ_A, one_smul] using TauCeti.mfderiv_flowOf_trajectory_apply hV1 htV (1 : ℝ)
      have hmf_t : fderiv ℝ (fun r ↦ h_coord (r, t)) s 1 =
          mfderiv 𝓘(ℝ, ℝ) I2 (fun r ↦ Φ_A (r, t)) s (1 : ℝ) := by
        have h_a : fderiv ℝ (fun r ↦ h_coord (r, t)) s (1 : ℝ) =
            mvfderiv 𝓘(ℝ, ℝ) (fun r ↦ h_coord (r, t)) s (1 : ℝ) :=
          (TauCeti.mvfderiv_eq_fderiv_apply (fun r ↦ h_coord (r, t)) s (1 : ℝ)).symm
        have h_b : mvfderiv 𝓘(ℝ, ℝ) (fun r ↦ h_coord (r, t)) s (1 : ℝ) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (Subtype.val ∘ fun r ↦ Φ_A (r, t)) s (1 : ℝ) :=
          mvfderiv_apply_eq_mfderiv_apply (fun r ↦ h_coord (r, t)) s (1 : ℝ)
        have h_c : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (Subtype.val ∘ fun r ↦ Φ_A (r, t)) s (1 : ℝ) =
            mfderiv 𝓘(ℝ, ℝ) I2 (fun r ↦ Φ_A (r, t)) s (1 : ℝ) :=
          TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (U := U) (1 : ℝ)
        exact h_a.trans (h_b.trans h_c)
      rw [h1, hmf_t, htrajV]
      have he_eq : e_inv (h_coord (s, t)) = Φ_A (s, t) := dite_eq_left (Φ_A (s, t)).2
      have h_cast : ∀ (y : U), y = Φ_A (s, t) →
          (V (Φ_A (s, t)) : Plane) = tangentSpaceCastModel I2 y (V y) := by
        intro y hy
        subst y
        rfl
      exact h_cast (e_inv (h_coord (s, t))) he_eq
    have hVz : h_coord (s, 0) = z₀.1 := by simp [h_coord, Φ_A, z₀, K]
    have hw₀ : fderiv ℝ h_coord (s, 0) ((0, 1) : ℝ × ℝ) = W_vec s :=
      Filter.EventuallyEq.eq_of_nhds hW_eq
    have hV_d : DifferentiableAt ℝ V_ext (h_coord (s, 0)) := by
      rw [hVz]
      exact hV_ext.differentiableAt (by simp)
    have hsch := hasDerivAt_fderiv_schwarz_eval hh_sm hV_d hw₀ hV_along_t
    rw [hVz] at hsch
    exact hsch.congr_of_eventuallyEq hW_eq.symm
  have hφ_deriv : HasDerivAt (fun r ↦ φ (K r)) (dirDeriv V φ z₀) s :=
    TauCeti.hasDerivAt_comp_flowOf hV1 hs ((hφ z₀).mdifferentiableAt (by simp))
  let πx : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let πu : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hπx_d : HasDerivAt (fun r ↦ πx (W_vec r)) (πx (fderiv ℝ V_ext z₀.1 (W_vec s))) s :=
    πx.hasFDerivAt.comp_hasDerivAt s hW_deriv
  have hπu_d : HasDerivAt (fun r ↦ πu (W_vec r)) (πu (fderiv ℝ V_ext z₀.1 (W_vec s))) s :=
    πu.hasFDerivAt.comp_hasDerivAt s hW_deriv
  have hg_d : HasDerivAt g
      (-(dirDeriv V φ z₀) * coordX (W_vec s) - φ z₀ * coordX (fderiv ℝ V_ext z₀.1 (W_vec s)) +
        coordU (fderiv ℝ V_ext z₀.1 (W_vec s))) s := by
    have hmul := (hφ_deriv.neg.mul hπx_d).add hπu_d
    refine hmul.congr_deriv ?_
    change -dirDeriv V φ z₀ * coordX (W_vec s) + -φ z₀ * coordX (fderiv ℝ V_ext z₀.1 (W_vec s)) +
      coordU (fderiv ℝ V_ext z₀.1 (W_vec s)) = _
    ring
  refine hg_d.congr_deriv ?_
  let w : TangentSpace I2 z₀ := mfderiv I2 I2 (TauCeti.flowOf V s) p (odeVecField φ p)
  have hcartan : TauCeti.mlieDerivForm V (odeForm φ hφ).1 z₀ ![w] =
      TauCeti.mextDeriv (odeForm φ hφ).1 z₀ ![V z₀, w] +
        mvfderiv I2 (fun q : U ↦ (odeForm φ hφ).1 q ![V q]) z₀ w :=
    TauCeti.mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl)
      ((odeForm φ hφ).mdifferentiableAt z₀) (hV.mdifferentiable (by simp) z₀) w
  have hdω_val : TauCeti.mextDeriv (odeForm φ hφ).1 z₀ ![V z₀, w] =
      (coordX (tangentSpaceCastModel I2 z₀ (V z₀)) * coordU (W_vec s) -
        coordX (W_vec s) * coordU (tangentSpaceCastModel I2 z₀ (V z₀))) *
        dirDeriv (partialUField U) φ z₀ := by
    have hdω_basis : TauCeti.mextDeriv (odeForm φ hφ).1 z₀
        ![partialXField U z₀, partialUField U z₀] = dirDeriv (partialUField U) φ z₀ := by
      rw [TauCeti.SmoothForm.mextDeriv_apply_one
        ((contMDiff_partialXField U).mdifferentiable (by simp) z₀)
        ((contMDiff_partialUField U).mdifferentiable (by simp) z₀)]
      simp only [odeForm_apply, partialXField_apply, partialUField_apply, coordX_basisX,
        coordU_basisX, coordX_basisU, coordU_basisU, mul_one, mul_zero, add_zero, zero_add,
        mlieBracket_partialXField_partialUField]
      have hconst : mvfderiv I2 (fun _ : U ↦ (1 : ℝ)) z₀ (partialXField U z₀) = 0 := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
        rfl
      have hneg : mvfderiv I2 (fun y : U ↦ -φ y) z₀ (partialUField U z₀) =
          -dirDeriv (partialUField U) φ z₀ := by
        rw [← dirDeriv_def, dirDeriv_neg]
      simp only [neg_mul] at hneg ⊢
      rw [hconst, hneg]
      have h0' : (odeForm φ hφ).1 z₀ ![0] = 0 := by rw [odeForm_apply]; simp
      have h0'' : -(φ z₀ * coordX (tangentSpaceCastModel I2 z₀ 0)) +
          coordU (tangentSpaceCastModel I2 z₀ 0) = (odeForm φ hφ).1 z₀ ![0] := by
        rw [odeForm_apply]
        ring
      rw [h0'', h0', sub_zero, zero_sub, neg_neg]
    let β := TauCeti.mextDeriv (odeForm φ hφ).1 z₀
    have hskew (a b : TangentSpace I2 z₀) : β ![a, b] = -β ![b, a] := by
      have hs := β.map_swap ![a, b] (by decide : (0 : Fin 2) ≠ 1)
      have hswap' : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
        ext i; fin_cases i <;> rfl
      rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hs
      rw [hswap'] at hs
      linarith
    have hself (a : TangentSpace I2 z₀) : β ![a, a] = 0 := by
      have h := hskew a a
      linarith
    have hlin_l (c₁ c₂ : ℝ) (a₁ a₂ b : TangentSpace I2 z₀) :
        β ![c₁ • a₁ + c₂ • a₂, b] = c₁ * β ![a₁, b] + c₂ * β ![a₂, b] := by
      have ha := β.toAlternatingMap.map_vecCons_add ![b] (c₁ • a₁) (c₂ • a₂)
      have hs1 := β.toAlternatingMap.map_vecCons_smul ![b] c₁ a₁
      have hs2 := β.toAlternatingMap.map_vecCons_smul ![b] c₂ a₂
      have hv0 : Matrix.vecCons (c₁ • a₁ + c₂ • a₂) ![b] = ![c₁ • a₁ + c₂ • a₂, b] := by
        ext i; fin_cases i <;> rfl
      have hv1 : Matrix.vecCons (c₁ • a₁) ![b] = ![c₁ • a₁, b] := by
        ext i; fin_cases i <;> rfl
      have hv2 : Matrix.vecCons (c₂ • a₂) ![b] = ![c₂ • a₂, b] := by
        ext i; fin_cases i <;> rfl
      have hv1' : Matrix.vecCons a₁ ![b] = ![a₁, b] := by ext i; fin_cases i <;> rfl
      have hv2' : Matrix.vecCons a₂ ![b] = ![a₂, b] := by ext i; fin_cases i <;> rfl
      change β.toAlternatingMap ![c₁ • a₁ + c₂ • a₂, b] =
        c₁ * β.toAlternatingMap ![a₁, b] + c₂ * β.toAlternatingMap ![a₂, b]
      rw [← hv0, ha, hv1, hv2, ← hv1, ← hv2, hs1, hs2, hv1', hv2']
      simp [smul_eq_mul]
    have hlin_r (c₁ c₂ : ℝ) (a b₁ b₂ : TangentSpace I2 z₀) :
        β ![a, c₁ • b₁ + c₂ • b₂] = c₁ * β ![a, b₁] + c₂ * β ![a, b₂] := by
      rw [hskew, hlin_l, hskew b₁ a, hskew b₂ a]
      ring
    have hV_exp := tangent_eq_coord_sum U z₀ (V z₀)
    have hw_exp := tangent_eq_coord_sum U z₀ w
    have hW_eq_w : tangentSpaceCastModel I2 z₀ w = W_vec s := rfl
    change β ![V z₀, w] = _
    conv_lhs => rw [hV_exp, hw_exp]
    rw [hlin_l, hlin_r, hlin_r, hself (partialXField U z₀), hself (partialUField U z₀),
      hskew (partialUField U z₀) (partialXField U z₀), hW_eq_w]
    rw [show β ![partialXField U z₀, partialUField U z₀] = dirDeriv (partialUField U) φ z₀ from
      hdω_basis]
    ring
  have hfun_V : (fun q : U ↦ (odeForm φ hφ).1 q ![V q]) =
      fun q : U ↦ -φ q * coordX (tangentSpaceCastModel I2 q (V q)) +
        coordU (tangentSpaceCastModel I2 q (V q)) := by
    funext q
    rw [odeForm_apply]
  have hVx_sm : ContMDiffAt I2 𝓘(ℝ) ∞
      (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) z₀ :=
    ((contMDiff_dirDeriv hV (contMDiff_coordX U)).congr fun q ↦ by simp) z₀
  have hVu_sm : ContMDiffAt I2 𝓘(ℝ) ∞
      (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) z₀ :=
    ((contMDiff_dirDeriv hV (contMDiff_coordU U)).congr fun q ↦ by simp) z₀
  have hVx_deriv : mvfderiv I2 (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) z₀ w =
      coordX (fderiv ℝ V_ext z₀.1 (W_vec s)) := by
    have hcomp : (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) =
        (πx ∘ V_ext) ∘ Subtype.val := by
      funext q
      have hq : e_inv q.1 = q := dite_eq_left q.2
      have h_eq : ∀ (y : U), y = q →
          coordX (tangentSpaceCastModel I2 q (V q)) = πx (tangentSpaceCastModel I2 y (V y)) := by
        intro y hy
        subst y
        rfl
      exact h_eq (e_inv q.1) hq
    rw [hcomp, mvfderiv_comp_apply z₀
      (πx.differentiableAt.mdifferentiableAt.comp z₀.1
        (hV_ext.differentiableAt (by simp)).mdifferentiableAt)
      ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero)]
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    have hm1 := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ)
      (fun x : Plane ↦ πx (V_ext x)) z₀.1 (tangentSpaceCastModel I2 z₀ w)
    have hf1 : fderiv ℝ (fun x : Plane ↦ πx (V_ext x)) z₀.1 =
        πx.comp (fderiv ℝ V_ext z₀.1) :=
      (πx.hasFDerivAt.comp z₀.1 (hV_ext.differentiableAt (by simp)).hasFDerivAt).fderiv
    change mvfderiv I2 (fun x : Plane ↦ πx (V_ext x)) z₀.1 (tangentSpaceCastModel I2 z₀ w) = _
    rw [hm1, hf1, ContinuousLinearMap.comp_apply]
    rfl
  have hVu_deriv : mvfderiv I2 (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) z₀ w =
      coordU (fderiv ℝ V_ext z₀.1 (W_vec s)) := by
    have hcomp : (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) =
        (πu ∘ V_ext) ∘ Subtype.val := by
      funext q
      have hq : e_inv q.1 = q := dite_eq_left q.2
      have h_eq : ∀ (y : U), y = q →
          coordU (tangentSpaceCastModel I2 q (V q)) = πu (tangentSpaceCastModel I2 y (V y)) := by
        intro y hy
        subst y
        rfl
      exact h_eq (e_inv q.1) hq
    rw [hcomp, mvfderiv_comp_apply z₀
      (πu.differentiableAt.mdifferentiableAt.comp z₀.1
        (hV_ext.differentiableAt (by simp)).mdifferentiableAt)
      ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero)]
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    have hm1 := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ)
      (fun x : Plane ↦ πu (V_ext x)) z₀.1 (tangentSpaceCastModel I2 z₀ w)
    have hf1 : fderiv ℝ (fun x : Plane ↦ πu (V_ext x)) z₀.1 =
        πu.comp (fderiv ℝ V_ext z₀.1) :=
      (πu.hasFDerivAt.comp z₀.1 (hV_ext.differentiableAt (by simp)).hasFDerivAt).fderiv
    change mvfderiv I2 (fun x : Plane ↦ πu (V_ext x)) z₀.1 (tangentSpaceCastModel I2 z₀ w) = _
    rw [hm1, hf1, ContinuousLinearMap.comp_apply]
    rfl
  have hφ_w : mvfderiv I2 φ z₀ w =
      coordX (W_vec s) * dirDeriv (partialXField U) φ z₀ +
        coordU (W_vec s) * dirDeriv (partialUField U) φ z₀ := by
    have hw_sum := tangent_eq_coord_sum U z₀ w
    conv_lhs => rw [hw_sum]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hV_sum_φ : dirDeriv V φ z₀ =
      coordX (tangentSpaceCastModel I2 z₀ (V z₀)) * dirDeriv (partialXField U) φ z₀ +
        coordU (tangentSpaceCastModel I2 z₀ (V z₀)) * dirDeriv (partialUField U) φ z₀ := by
    have hV_sum := tangent_eq_coord_sum U z₀ (V z₀)
    rw [dirDeriv_def]
    conv_lhs => arg 2; rw [hV_sum]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hfw : mvfderiv I2 (fun q : U ↦ (odeForm φ hφ).1 q ![V q]) z₀ w =
      -(φ z₀ * coordX (fderiv ℝ V_ext z₀.1 (W_vec s)) +
        mvfderiv I2 φ z₀ w * coordX (tangentSpaceCastModel I2 z₀ (V z₀))) +
      coordU (fderiv ℝ V_ext z₀.1 (W_vec s)) := by
    rw [hfun_V]
    change mvfderiv I2 ((-φ * fun q ↦ coordX (tangentSpaceCastModel I2 q (V q))) +
        fun q ↦ coordU (tangentSpaceCastModel I2 q (V q))) z₀ w = _
    rw [mvfderiv_add (((hφ z₀).mdifferentiableAt (by simp)).neg.mul
        (hVx_sm.mdifferentiableAt (by simp))) (hVu_sm.mdifferentiableAt (by simp)),
      mvfderiv_mul ((hφ z₀).mdifferentiableAt (by simp)).neg
        (hVx_sm.mdifferentiableAt (by simp)),
      mvfderiv_neg]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply]
    rw [hVx_deriv, hVu_deriv]
    ring
  rw [hcartan, hdω_val, hfw, hφ_w, hV_sum_φ]
  ring

private theorem mlieDerivForm_odeForm_partialU_eq {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) (q : U) :
    TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![partialUField U q] =
      coordX (tangentSpaceCastModel I2 q (V q)) * dirDeriv (partialUField U) φ q +
        dirDeriv (partialUField U) (fun z : U ↦ (odeForm φ hφ).1 z ![V z]) q := by
  have hcartan := TauCeti.mlieDerivForm_apply_eq_mextDeriv_add (V := V)
    (φ := (odeForm φ hφ).1) (f := fun z : U ↦ (odeForm φ hφ).1 z ![V z])
    (fun _ ↦ rfl) ((odeForm φ hφ).mdifferentiableAt q)
    (hV.mdifferentiable (by simp) q) (partialUField U q)
  have hdω_basis : TauCeti.mextDeriv (odeForm φ hφ).1 q
      ![partialXField U q, partialUField U q] = dirDeriv (partialUField U) φ q := by
    rw [TauCeti.SmoothForm.mextDeriv_apply_one
      ((contMDiff_partialXField U).mdifferentiable (by simp) q)
      ((contMDiff_partialUField U).mdifferentiable (by simp) q)]
    simp only [odeForm_apply, partialXField_apply, partialUField_apply, coordX_basisX,
      coordU_basisX, coordX_basisU, coordU_basisU, mul_one, mul_zero, add_zero, zero_add,
      mlieBracket_partialXField_partialUField]
    have hconst : mvfderiv I2 (fun _ : U ↦ (1 : ℝ)) q (partialXField U q) = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
      rfl
    have hneg : mvfderiv I2 (fun y : U ↦ -φ y) q (partialUField U q) =
        -dirDeriv (partialUField U) φ q := by
      rw [← dirDeriv_def, dirDeriv_neg]
    simp only [neg_mul] at hneg ⊢
    rw [hconst, hneg]
    have h0' : (odeForm φ hφ).1 q ![0] = 0 := by rw [odeForm_apply]; simp
    have h0'' : -(φ q * coordX (tangentSpaceCastModel I2 q 0)) +
        coordU (tangentSpaceCastModel I2 q 0) = (odeForm φ hφ).1 q ![0] := by
      rw [odeForm_apply]
      ring
    rw [h0'', h0', sub_zero, zero_sub, neg_neg]
  let β := TauCeti.mextDeriv (odeForm φ hφ).1 q
  have hskew (a b : TangentSpace I2 q) : β ![a, b] = -β ![b, a] := by
    have hs := β.map_swap ![a, b] (by decide : (0 : Fin 2) ≠ 1)
    have hswap' : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
      ext i; fin_cases i <;> rfl
    rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hs
    rw [hswap'] at hs
    linarith
  have hself (a : TangentSpace I2 q) : β ![a, a] = 0 := by
    have h := hskew a a
    linarith
  have hlin_l (c₁ c₂ : ℝ) (a₁ a₂ b : TangentSpace I2 q) :
      β ![c₁ • a₁ + c₂ • a₂, b] = c₁ * β ![a₁, b] + c₂ * β ![a₂, b] := by
    have ha := β.toAlternatingMap.map_vecCons_add ![b] (c₁ • a₁) (c₂ • a₂)
    have hs1 := β.toAlternatingMap.map_vecCons_smul ![b] c₁ a₁
    have hs2 := β.toAlternatingMap.map_vecCons_smul ![b] c₂ a₂
    have hv0 : Matrix.vecCons (c₁ • a₁ + c₂ • a₂) ![b] = ![c₁ • a₁ + c₂ • a₂, b] := by
      ext i; fin_cases i <;> rfl
    have hv1 : Matrix.vecCons (c₁ • a₁) ![b] = ![c₁ • a₁, b] := by
      ext i; fin_cases i <;> rfl
    have hv2 : Matrix.vecCons (c₂ • a₂) ![b] = ![c₂ • a₂, b] := by
      ext i; fin_cases i <;> rfl
    have hv1' : Matrix.vecCons a₁ ![b] = ![a₁, b] := by ext i; fin_cases i <;> rfl
    have hv2' : Matrix.vecCons a₂ ![b] = ![a₂, b] := by ext i; fin_cases i <;> rfl
    change β.toAlternatingMap ![c₁ • a₁ + c₂ • a₂, b] =
      c₁ * β.toAlternatingMap ![a₁, b] + c₂ * β.toAlternatingMap ![a₂, b]
    rw [← hv0, ha, hv1, hv2, ← hv1, ← hv2, hs1, hs2, hv1', hv2']
    simp [smul_eq_mul]
  have hdω_Vu : β ![V q, partialUField U q] =
      coordX (tangentSpaceCastModel I2 q (V q)) * dirDeriv (partialUField U) φ q := by
    have hV_exp := tangent_eq_coord_sum U q (V q)
    conv_lhs => rw [hV_exp]
    rw [hlin_l, hself (partialUField U q), mul_zero, add_zero]
    rw [show β ![partialXField U q, partialUField U q] = dirDeriv (partialUField U) φ q from
      hdω_basis]
  rw [hcartan, show TauCeti.mextDeriv (odeForm φ hφ).1 q ![V q, partialUField U q] =
      β ![V q, partialUField U q] from rfl, hdω_Vu]
  rfl

/-- Flow-invariance characterization of Lie point symmetries: a smooth vector field `V` is a Lie
point symmetry of `du/dx = φ` iff its local flow maps `A` to scalar multiples of `A` everywhere
on `U`. -/
theorem isLiePointSymmetry_iff_flow_preserves_odeVecField {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {V : Π p : U, TangentSpace I2 p}
    (hV : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U))) :
    IsLiePointSymmetry φ V ↔
      ∀ (p : U) (s : ℝ), (∀ τ ∈ uIcc 0 s, (τ, p) ∈ TauCeti.flowDomain V) →
        ∃ c : ℝ, mfderiv I2 I2 (TauCeti.flowOf V s) p (odeVecField φ p) =
          c • odeVecField φ (TauCeti.flowOf V s p) := by
  let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
  have hV1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (V q : TangentBundle I2 U)) :=
    hV.of_le (by simp)
  have hA := contMDiff_odeVecField hφ
  have h_char (p : U) (v : TangentSpace I2 p) :
      (∃ c : ℝ, v = c • odeVecField φ p) ↔ (odeForm φ hφ).1 p ![v] = 0 := by
    constructor
    · rintro ⟨c, rfl⟩
      have hs := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_smul ![] c (odeVecField φ p)
      have hv1 : Matrix.vecCons (c • odeVecField φ p) ![] = ![c • odeVecField φ p] := by
        ext i; fin_cases i; rfl
      have hv2 : Matrix.vecCons (odeVecField φ p) ![] = ![odeVecField φ p] := by
        ext i; fin_cases i; rfl
      change ((odeForm φ hφ).1 p).toAlternatingMap ![c • odeVecField φ p] = 0
      rw [← hv1, hs, hv2, smul_eq_mul]
      change c * (odeForm φ hφ).1 p ![odeVecField φ p] = 0
      rw [odeForm_odeVecField, mul_zero]
    · intro hω
      refine ⟨coordX (tangentSpaceCastModel I2 p v), ?_⟩
      apply (tangentSpaceCastModel I2 p).injective
      rw [map_smul, tangentSpaceCastModel_odeVecField]
      rw [odeForm_apply] at hω
      ext i
      fin_cases i
      · simp [coordX_def]
      · have h0' : (basisX : Plane) 1 = 0 := basisX_one
        have h1' : (basisU : Plane) 1 = 1 := basisU_one
        change (tangentSpaceCastModel I2 p v) 1 =
          coordX (tangentSpaceCastModel I2 p v) * (basisX 1 + φ p * basisU 1)
        rw [h0', h1']
        have hu : coordU (tangentSpaceCastModel I2 p v) =
            φ p * coordX (tangentSpaceCastModel I2 p v) := by linarith
        simpa [coordU_def] using hu.trans (mul_comm _ _)
  constructor
  · rintro ⟨_, ρ, hρ, hbr⟩ p s hs
    rw [h_char]
    let K : ℝ → U := fun r ↦ TauCeti.flowOf V r p
    let g : ℝ → ℝ := fun r ↦
      -φ (K r) * coordX (tangentSpaceCastModel I2 (K r)
        (mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p))) +
        coordU (tangentSpaceCastModel I2 (K r)
          (mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p)))
    have hg_eq (r : ℝ) : g r = (odeForm φ hφ).1 (K r)
        ![mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p)] := by
      simp [g, odeForm_apply]
    rw [← hg_eq s]
    have hg0 : g 0 = 0 := by
      rw [hg_eq 0]
      change (odeForm φ hφ).1 (TauCeti.flowOf V 0 p)
          ![mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p)] = 0
      have hV0 : mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p) = odeVecField φ p := by
        have hdom_x : (TauCeti.flowOf V 0) =ᶠ[𝓝 p] id :=
          Filter.Eventually.of_forall (TauCeti.flowOf_zero V)
        have hm := (hasMFDerivAt_id (I := I2) p).congr_of_eventuallyEq hdom_x
        rw [hm.mfderiv]
        rfl
      have hK0 : TauCeti.flowOf V 0 p = p := TauCeti.flowOf_zero V p
      have h0_eq : (odeForm φ hφ).1 (TauCeti.flowOf V 0 p)
          ![mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p)] =
          (odeForm φ hφ).1 p ![odeVecField φ p] := by
        have h_eq : ∀ (q : U) (hq : q = p) (v : TangentSpace I2 q),
            tangentSpaceCastModel I2 q v = tangentSpaceCastModel I2 p (odeVecField φ p) →
            (odeForm φ hφ).1 q ![v] = (odeForm φ hφ).1 p ![odeVecField φ p] := by
          intro q hq v hv
          subst q
          rw [(tangentSpaceCastModel I2 p).injective hv]
        refine h_eq (TauCeti.flowOf V 0 p) hK0 _ ?_
        rw [hV0]
        rfl
      rw [h0_eq, odeForm_odeVecField]
    let a := min 0 s
    let b := max 0 s
    have hK_mem (τ : ℝ) (hτ : τ ∈ Icc a b) : (τ, p) ∈ TauCeti.flowDomain V := by
      rcases le_total 0 s with h0s | hs0
      · have hτ' : τ ∈ Icc 0 s :=
          ⟨(min_eq_left h0s).symm ▸ hτ.1, (max_eq_right h0s).symm ▸ hτ.2⟩
        exact hs τ (uIcc_of_le h0s ▸ hτ')
      · have hτ' : τ ∈ Icc s 0 :=
          ⟨(min_eq_right hs0).symm ▸ hτ.1, (max_eq_left hs0).symm ▸ hτ.2⟩
        exact hs τ (uIcc_of_ge hs0 ▸ hτ')
    have hlie_ω_simple (q : U) (v : TangentSpace I2 q) :
        TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![v] =
          TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![partialUField U q] *
            (odeForm φ hφ).1 q ![v] := by
      have hA_van : TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![odeVecField φ q] = 0 := by
        rw [TauCeti.mlieDerivForm_apply_one ((odeForm φ hφ).mdifferentiableAt q)
          (hA.mdifferentiable (by simp) q)]
        have hfun0 : (fun z : U ↦ (odeForm φ hφ).1 z ![odeVecField φ z]) = fun _ ↦ (0 : ℝ) :=
          funext fun z ↦ odeForm_odeVecField φ hφ z
        have hm0 : mvfderiv I2 (fun z : U ↦ (odeForm φ hφ).1 z ![odeVecField φ z]) q (V q) = 0 := by
          rw [hfun0, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]
          rfl
        rw [hm0, hbr q]
        have hs0 := ((odeForm φ hφ).1 q).toAlternatingMap.map_vecCons_smul ![] (ρ q)
          (odeVecField φ q)
        have hv1 : Matrix.vecCons (ρ q • odeVecField φ q) ![] = ![ρ q • odeVecField φ q] := by
          ext i; fin_cases i; rfl
        have hv2 : Matrix.vecCons (odeVecField φ q) ![] = ![odeVecField φ q] := by
          ext i; fin_cases i; rfl
        have hsm0 : (odeForm φ hφ).1 q ![ρ q • odeVecField φ q] = 0 := by
          change ((odeForm φ hφ).1 q).toAlternatingMap ![ρ q • odeVecField φ q] = 0
          rw [← hv1, hs0, hv2, smul_eq_mul]
          change ρ q * (odeForm φ hφ).1 q ![odeVecField φ q] = 0
          rw [odeForm_odeVecField, mul_zero]
        rw [hsm0, sub_self]
      have hv_split : v = coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q +
          (odeForm φ hφ).1 q ![v] • partialUField U q := by
        apply (tangentSpaceCastModel I2 q).injective
        rw [map_add, map_smul, map_smul, tangentSpaceCastModel_odeVecField, partialUField_apply,
          odeForm_apply]
        ext i
        fin_cases i
        · simp [coordX_def, coordU_def]
        · simp [coordX_def, coordU_def]
          ring
      let α := TauCeti.mlieDerivForm V (odeForm φ hφ).1 q
      change α ![v] = α ![partialUField U q] * (odeForm φ hφ).1 q ![v]
      conv_lhs => rw [hv_split]
      have ha := α.toAlternatingMap.map_vecCons_add ![]
        (coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q)
        ((odeForm φ hφ).1 q ![v] • partialUField U q)
      have hs1 := α.toAlternatingMap.map_vecCons_smul ![]
        (coordX (tangentSpaceCastModel I2 q v)) (odeVecField φ q)
      have hs2 := α.toAlternatingMap.map_vecCons_smul ![]
        ((odeForm φ hφ).1 q ![v]) (partialUField U q)
      have hv0 : Matrix.vecCons (coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q +
          (odeForm φ hφ).1 q ![v] • partialUField U q) ![] =
          ![coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q +
            (odeForm φ hφ).1 q ![v] • partialUField U q] := by ext i; fin_cases i; rfl
      have hv1 : Matrix.vecCons (coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q) ![] =
          ![coordX (tangentSpaceCastModel I2 q v) • odeVecField φ q] := by ext i; fin_cases i; rfl
      have hv2 : Matrix.vecCons ((odeForm φ hφ).1 q ![v] • partialUField U q) ![] =
          ![(odeForm φ hφ).1 q ![v] • partialUField U q] := by ext i; fin_cases i; rfl
      have hv1' : Matrix.vecCons (odeVecField φ q) ![] = ![odeVecField φ q] := by
        ext i; fin_cases i; rfl
      have hv2' : Matrix.vecCons (partialUField U q) ![] = ![partialUField U q] := by
        ext i; fin_cases i; rfl
      change α.toAlternatingMap _ = _
      rw [← hv0, ha, hv1, hv2, ← hv1, ← hv2, hs1, hs2, hv1', hv2']
      simp only [smul_eq_mul]
      change coordX (tangentSpaceCastModel I2 q v) * α ![odeVecField φ q] +
        (odeForm φ hφ).1 q ![v] * α ![partialUField U q] =
        α ![partialUField U q] * (odeForm φ hφ).1 q ![v]
      rw [show α ![odeVecField φ q] = 0 from hA_van, mul_zero, zero_add, mul_comm]
    let κ_fn : U → ℝ := fun q ↦
      coordX (tangentSpaceCastModel I2 q (V q)) * dirDeriv (partialUField U) φ q +
        dirDeriv (partialUField U) (fun z : U ↦ (odeForm φ hφ).1 z ![V z]) q
    have hκ_fn_sm : ContMDiff I2 𝓘(ℝ) ∞ κ_fn := by
      have hVx : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordX (tangentSpaceCastModel I2 q (V q))) :=
        (contMDiff_dirDeriv hV (contMDiff_coordX U)).congr fun q ↦ by simp
      have hVu : ContMDiff I2 𝓘(ℝ) ∞ (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (V q))) :=
        (contMDiff_dirDeriv hV (contMDiff_coordU U)).congr fun q ↦ by simp
      have hφ_u : ContMDiff I2 𝓘(ℝ) ∞ (dirDeriv (partialUField U) φ) :=
        contMDiff_dirDeriv (contMDiff_partialUField U) hφ
      have hωV : ContMDiff I2 𝓘(ℝ) ∞ (fun z : U ↦ (odeForm φ hφ).1 z ![V z]) := by
        have hfun : (fun z : U ↦ (odeForm φ hφ).1 z ![V z]) =
            fun z : U ↦ -φ z * coordX (tangentSpaceCastModel I2 z (V z)) +
              coordU (tangentSpaceCastModel I2 z (V z)) := by
          funext z; rw [odeForm_apply]
        rw [hfun]
        exact (hφ.neg.smul hVx).add hVu
      have hωV_u : ContMDiff I2 𝓘(ℝ) ∞
          (dirDeriv (partialUField U) (fun z : U ↦ (odeForm φ hφ).1 z ![V z])) :=
        contMDiff_dirDeriv (contMDiff_partialUField U) hωV
      exact (hVx.smul hφ_u).add hωV_u
    let κ : ℝ → ℝ := fun r ↦ κ_fn (K r)
    have hκ_eq (q : U) : TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![partialUField U q] =
        κ_fn q := mlieDerivForm_odeForm_partialU_eq φ hφ hV q
    have hκ_cont_at (τ : ℝ) (hτ : τ ∈ Icc a b) : ContinuousAt κ τ := by
      have hK_τ : ContinuousAt K τ :=
        (TauCeti.mdifferentiableAt_flowOf hV1 (hK_mem τ hτ)).continuousAt
      exact hκ_fn_sm.continuous.continuousAt.comp hK_τ
    have hκ_cont : ContinuousOn κ (Icc a b) := fun τ hτ ↦
      (hκ_cont_at τ hτ).continuousWithinAt
    have hg_deriv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt g (κ τ * g τ) τ := by
      have h1 := hasDerivAt_odeForm_pushforward_flowOf φ hφ hV p (hK_mem τ hτ)
      have h2 := hlie_ω_simple (K τ) (mfderiv I2 I2 (TauCeti.flowOf V τ) p (odeVecField φ p))
      rw [hκ_eq (K τ), ← hg_eq τ] at h2
      change HasDerivAt g
        (TauCeti.mlieDerivForm V (odeForm φ hφ).1 (K τ)
          ![mfderiv I2 I2 (TauCeti.flowOf V τ) p (odeVecField φ p)]) τ at h1
      rwa [h2] at h1
    let Λ : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, κ t
    have hΛ_deriv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt Λ (κ τ) τ := by
      have hint : IntervalIntegrable κ volume 0 τ :=
        (hκ_cont.mono (uIcc_subset_Icc ⟨min_le_left 0 s, le_max_left 0 s⟩ hτ)).intervalIntegrable
      have hcont_at : ContinuousAt κ τ := hκ_cont_at τ hτ
      have hdom_open : IsOpen {r : ℝ | (r, p) ∈ TauCeti.flowDomain V} :=
        (TauCeti.isOpen_flowDomain hV1).preimage (continuous_id.prodMk continuous_const)
      have hmeas : StronglyMeasurableAtFilter κ (𝓝 τ) volume := by
        refine ContinuousAt.stronglyMeasurableAtFilter hdom_open (fun r hr ↦ ?_) τ
          (hK_mem τ hτ)
        exact hκ_fn_sm.continuous.continuousAt.comp
          (TauCeti.mdifferentiableAt_flowOf hV1 hr).continuousAt
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    let H : ℝ → ℝ := fun r ↦ Real.exp (-Λ r) * g r
    have hH_deriv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt H 0 τ := by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-Λ r)) (Real.exp (-Λ τ) * (-κ τ)) τ :=
        (hΛ_deriv τ hτ).neg.exp
      have hm := hexp.mul (hg_deriv τ hτ)
      refine hm.congr_deriv ?_
      ring
    have hH_const : H s = H 0 := by
      rcases le_total 0 s with h0s | hs0
      · by_cases heq : (0 : ℝ) = s
        · rw [← heq]
        · have h0lt : 0 < s := lt_of_le_of_ne h0s heq
          have ha : a = 0 := min_eq_left h0s
          have hb : b = s := max_eq_right h0s
          have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) s) := uniqueDiffOn_Icc h0lt
          refine (convex_Icc (0 : ℝ) s).is_const_of_fderivWithin_eq_zero
            (fun t ht ↦ (hH_deriv t ⟨ha ▸ ht.1, hb ▸ ht.2⟩).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ ?_) ⟨h0s, le_rfl⟩ ⟨le_rfl, h0s⟩
          rw [(hH_deriv t ⟨ha ▸ ht.1, hb ▸ ht.2⟩).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (hu t ht)]
          exact ContinuousLinearMap.ext fun (_ : ℝ) ↦ by simp
      · by_cases heq : s = 0
        · rw [heq]
        · have hslt : s < 0 := lt_of_le_of_ne hs0 heq
          have ha : a = s := min_eq_right hs0
          have hb : b = 0 := max_eq_left hs0
          have hu : UniqueDiffOn ℝ (Icc s (0 : ℝ)) := uniqueDiffOn_Icc hslt
          refine (convex_Icc s (0 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun t ht ↦ (hH_deriv t ⟨ha ▸ ht.1, hb ▸ ht.2⟩).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ ?_) ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩
          rw [(hH_deriv t ⟨ha ▸ ht.1, hb ▸ ht.2⟩).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (hu t ht)]
          exact ContinuousLinearMap.ext fun (_ : ℝ) ↦ by simp
    have hH0 : H 0 = 0 := by simp [H, hg0]
    rw [hH0] at hH_const
    have hexp_ne : Real.exp (-Λ s) ≠ 0 := Real.exp_ne_zero _
    exact (mul_eq_zero.mp hH_const).resolve_left hexp_ne
  · intro hflow
    refine ⟨hV, ?_⟩
    have hω_br (p : U) : (odeForm φ hφ).1 p ![mlieBracket I2 V (odeVecField φ) p] = 0 := by
      have hp0V : (0, p) ∈ TauCeti.flowDomain V := TauCeti.mem_flowDomain_zero hV1 p
      have hopen := (TauCeti.isOpen_flowDomain hV1).mem_nhds hp0V
      have hdom_r : ∀ᶠ r in 𝓝 (0 : ℝ), (r, p) ∈ TauCeti.flowDomain V :=
        (continuousAt_id.prodMk continuousAt_const).eventually hopen
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hdom_r
      have hs_mem (r : ℝ) (hr : |r| < ε) (τ : ℝ) (hτ : τ ∈ uIcc 0 r) :
          (τ, p) ∈ TauCeti.flowDomain V := by
        apply hball
        rw [Real.dist_eq, sub_zero]
        rcases le_total 0 r with h0r | hr0
        · rw [uIcc_of_le h0r] at hτ
          rw [abs_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 (by rwa [abs_of_nonneg h0r] at hr)
        · rw [uIcc_of_ge hr0] at hτ
          rw [abs_of_nonpos hτ.2]
          exact lt_of_le_of_lt (neg_le_neg hτ.1) (by rwa [abs_of_nonpos hr0] at hr)
      let g : ℝ → ℝ := fun r ↦ -φ (TauCeti.flowOf V r p) *
        coordX (tangentSpaceCastModel I2 (TauCeti.flowOf V r p)
          (mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p))) +
        coordU (tangentSpaceCastModel I2 (TauCeti.flowOf V r p)
          (mfderiv I2 I2 (TauCeti.flowOf V r) p (odeVecField φ p)))
      have hg_zero : g =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        change ∀ᶠ r in 𝓝 (0 : ℝ), g r = 0
        rw [Metric.eventually_nhds_iff]
        refine ⟨ε, hε, fun r hr ↦ ?_⟩
        obtain ⟨c, hc⟩ := hflow p r (hs_mem r (by simpa [Real.dist_eq] using hr))
        have hchar := (h_char (TauCeti.flowOf V r p) _).1 ⟨c, hc⟩
        simpa only [g, odeForm_apply] using hchar
      have hg_d := hasDerivAt_odeForm_pushforward_flowOf φ hφ hV p hp0V
      have hg_d0 : HasDerivAt g 0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        hg_zero
      have hlie0 : TauCeti.mlieDerivForm V (odeForm φ hφ).1 (TauCeti.flowOf V 0 p)
          ![mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p)] = 0 :=
        hg_d.unique hg_d0
      have hV0_id : mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p) = odeVecField φ p := by
        have hdom_x : (TauCeti.flowOf V 0) =ᶠ[𝓝 p] id :=
          Filter.Eventually.of_forall (TauCeti.flowOf_zero V)
        have hm := (hasMFDerivAt_id (I := I2) p).congr_of_eventuallyEq hdom_x
        rw [hm.mfderiv]
        rfl
      have hK0 : TauCeti.flowOf V 0 p = p := TauCeti.flowOf_zero V p
      have hlie_p : TauCeti.mlieDerivForm V (odeForm φ hφ).1 p ![odeVecField φ p] = 0 := by
        have h_eq : ∀ (q : U) (hq : q = p) (v : TangentSpace I2 q),
            tangentSpaceCastModel I2 q v = tangentSpaceCastModel I2 p (odeVecField φ p) →
            TauCeti.mlieDerivForm V (odeForm φ hφ).1 q ![v] =
              TauCeti.mlieDerivForm V (odeForm φ hφ).1 p ![odeVecField φ p] := by
          intro q hq v hv
          subst q
          rw [(tangentSpaceCastModel I2 p).injective hv]
        have h_cast : tangentSpaceCastModel I2 (TauCeti.flowOf V 0 p)
            (mfderiv I2 I2 (TauCeti.flowOf V 0) p (odeVecField φ p)) =
            tangentSpaceCastModel I2 p (odeVecField φ p) := by
          rw [hV0_id]
          rfl
        exact (h_eq (TauCeti.flowOf V 0 p) hK0 _ h_cast).symm.trans hlie0
      rw [TauCeti.mlieDerivForm_apply_one ((odeForm φ hφ).mdifferentiableAt p)
        (hA.mdifferentiable (by simp) p)] at hlie_p
      have hfun0 : (fun z : U ↦ (odeForm φ hφ).1 z ![odeVecField φ z]) = fun _ ↦ (0 : ℝ) :=
        funext fun z ↦ odeForm_odeVecField φ hφ z
      have hm0 : mvfderiv I2 (fun z : U ↦ (odeForm φ hφ).1 z ![odeVecField φ z]) p (V p) = 0 := by
        rw [hfun0, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]
        rfl
      rw [hm0, zero_sub, neg_eq_zero] at hlie_p
      exact hlie_p
    let ρ : U → ℝ := fun p ↦
      coordX (tangentSpaceCastModel I2 p (mlieBracket I2 V (odeVecField φ) p))
    have hbr_sm : ContMDiff I2 I2.tangent ∞
        (fun p : U ↦ (mlieBracket I2 V (odeVecField φ) p : TangentBundle I2 U)) :=
      contMDiff_mlieBracket hV hA
    have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := fun p ↦ by
      have hmv := (ContMDiffAt.contMDiffAt_mvfderiv_apply ((contMDiff_coordX U) p) le_rfl).comp
        p (hbr_sm p)
      simpa only [Function.comp_def, ← dirDeriv_def, dirDeriv_coordX] using hmv
    refine ⟨ρ, hρ_sm, fun p ↦ ?_⟩
    obtain ⟨c, hc⟩ := (h_char p (mlieBracket I2 V (odeVecField φ) p)).2 (hω_br p)
    have hc_eq : c = ρ p := by
      have h := congrArg (fun w ↦ coordX (tangentSpaceCastModel I2 p w)) hc
      simpa only [ρ, map_smul, coordX_smul, coordX_odeVecField, mul_one] using h.symm
    rw [hc, hc_eq]

/-! ### Symmetrizing Factors for `∂_u` -/

/-- A smooth function `δ : U → ℝ` is a symmetrizing factor for `∂_u` with respect to `du/dx = φ`
iff `δ` is smooth and satisfies `A(δ) = δ φ_u`. -/
theorem isSymmetrizingFactor_partialUField_iff {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (δ : U → ℝ) :
    IsSymmetrizingFactor φ (partialUField U) δ ↔
      ContMDiff I2 𝓘(ℝ) ∞ δ ∧
        ∀ p : U, dirDeriv (odeVecField φ) δ p = δ p * dirDeriv (partialUField U) φ p := by
  rw [isSymmetrizingFactor_iff]
  constructor
  · rintro ⟨hδ, hsymm⟩
    refine ⟨hδ, fun p ↦ ?_⟩
    have hV_sm : ContMDiff I2 I2.tangent ∞
        (fun q : U ↦ ((δ q • partialUField U q : TangentSpace I2 q) : TangentBundle I2 U)) :=
      hδ.smul_section (contMDiff_partialUField U)
    have hpde := (isLiePointSymmetry_iff_pde φ hφ hV_sm).1 hsymm p
    have hsub_eq : (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (δ q • partialUField U q)) -
        coordX (tangentSpaceCastModel I2 q (δ q • partialUField U q)) * φ q) = δ := by
      funext q
      simp [partialUField_apply]
    rw [hsub_eq] at hpde
    simp only [map_smul, partialUField_apply, coordU_smul, coordX_smul, coordU_basisU,
      coordX_basisU, mul_one, mul_zero, zero_mul, sub_zero] at hpde
    rw [hpde]
    ring
  · rintro ⟨hδ, hpde⟩
    have hV_sm : ContMDiff I2 I2.tangent ∞
        (fun q : U ↦ ((δ q • partialUField U q : TangentSpace I2 q) : TangentBundle I2 U)) :=
      hδ.smul_section (contMDiff_partialUField U)
    refine ⟨hδ, (isLiePointSymmetry_iff_pde φ hφ hV_sm).2 fun p ↦ ?_⟩
    have hsub_eq : (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (δ q • partialUField U q)) -
        coordX (tangentSpaceCastModel I2 q (δ q • partialUField U q)) * φ q) = δ := by
      funext q
      simp [partialUField_apply]
    rw [hsub_eq]
    simp only [map_smul, partialUField_apply, coordU_smul, coordX_smul, coordU_basisU,
      coordX_basisU, mul_one, mul_zero, zero_mul, sub_zero]
    rw [hpde p]
    ring

/-- If `δ` is a symmetrizing factor for `∂_u` with respect to `du/dx = φ`, then `δ ∂_u` and `A`
commute: `[δ ∂_u, A] = 0`. -/
theorem mlieBracket_smul_partialUField_odeVecField {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {δ : U → ℝ}
    (hδ : IsSymmetrizingFactor φ (partialUField U) δ) (p : U) :
    mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p = 0 := by
  have hiff := (isSymmetrizingFactor_partialUField_iff φ hφ δ).1 hδ
  have hδ_sm : ContMDiff I2 𝓘(ℝ) ∞ δ := hiff.1
  have hpde := hiff.2 p
  have hV_sm : ContMDiff I2 I2.tangent ∞
      (fun q : U ↦ ((δ q • partialUField U q : TangentSpace I2 q) : TangentBundle I2 U)) :=
    hδ_sm.smul_section (contMDiff_partialUField U)
  have hA_sm := contMDiff_odeVecField hφ
  apply (tangentSpaceCastModel I2 p).injective
  rw [map_zero]
  ext i
  fin_cases i
  · change coordX (tangentSpaceCastModel I2 p
      (mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p)) = 0
    rw [coordX_mlieBracket hV_sm hA_sm p]
    simp only [coordX_odeVecField, map_smul, partialUField_apply, coordX_smul, coordX_basisU,
      mul_zero, dirDeriv_const, sub_self]
  · change coordU (tangentSpaceCastModel I2 p
      (mlieBracket I2 (fun q : U ↦ δ q • partialUField U q) (odeVecField φ) p)) = 0
    rw [coordU_mlieBracket hV_sm hA_sm p]
    simp only [coordU_odeVecField, map_smul, partialUField_apply, coordU_smul, coordU_basisU,
      mul_one]
    have hdirV : dirDeriv (fun q : U ↦ δ q • partialUField U q) φ p =
        δ p * dirDeriv (partialUField U) φ p :=
      dirDeriv_smul_field δ (partialUField U) φ p
    rw [hdirV, hpde, sub_self]

end Papers.arxiv_2312_04489
