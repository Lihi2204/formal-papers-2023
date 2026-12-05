module

/- Source paper attribution (adapted work):
Creators: Gil Marques, Marco Martins Afonso, Sílvio Gama.
Title: Tracking Point Vortices and Circulations via Advected Passive Particles: an Estimation
Approach.
Source: arXiv:2305.02737 (v1), https://arxiv.org/abs/2305.02737v1 (arXiv math.OC, 2023-05-04).
Copyright: Copyright © 2023 Gil Marques, Marco Martins Afonso, Sílvio Gama.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
Section 5).
Modifications: Adapted in this AI-generated Lean 4 formalization; modifications were made, and
no endorsement by the authors is implied. -/

public import PaperLib.Analysis.PlanarEuler.VelocityRegularity
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Classical 2D Incompressible Vorticity Transport Equation

Formalization of the 2D incompressible vorticity transport formulation in Section 2
(, Eq. (1) , lines 59–65 of
`root.tex`) of Marques, Martins Afonso, and Gama
(`arXiv:2305.02737v1`).

## Main declarations

* `Papers.arxiv_2305_02737.IsClassicalVorticity2DOn`: classical 2D incompressible vorticity
  transport predicate `∂_t ω + ⟪u, ∇ ω⟫_ℝ = ν Δ ω` with `ω = planarCurl u` and `div u = 0`.
* `Papers.arxiv_2305_02737.isClassicalVorticity2DOn_iff`: pointwise characterization of
  `Papers.arxiv_2305_02737.IsClassicalVorticity2DOn`.
* `Papers.arxiv_2305_02737.IsClassicalVorticity2DOn.mono`: space-time domain monotonicity.
* `Papers.arxiv_2305_02737.isClassicalVorticity2DOn_of_isClassicalNavierStokesOn`: derivation of
  the classical 2D vorticity transport equation from the 2D incompressible Navier–Stokes / Euler
  equations.
* `Papers.arxiv_2305_02737.exists_isClassicalVorticity2DOn_couette`: non-vacuous planar Couette
  shear-flow witness with nonzero vorticity `ω = -1`.
* `Papers.arxiv_2305_02737.not_isClassicalVorticity2DOn_radial`: sharpness witness showing that
  the radial flow `u (t, z) = z` (with divergence `2 ≠ 0`) fails `IsClassicalVorticity2DOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02737

open TauCeti.PDE
open InnerProductSpace Set
open scoped Gradient Laplacian RealInnerProductSpace Topology

/-- A velocity-vorticity pair `(u, ω)` satisfies the classical 2D incompressible vorticity
transport equation with viscosity `ν` on `I × Ω` if at every `t ∈ I`, `u (t, ·)` is `C²` and
classically divergence-free on `Ω`, and at every `z ∈ Ω`, `u (t, ·)` is `C¹` at `z`, `ω (t, ·)` is
`C²` at `z` and equals the counterclockwise planar curl
`PlanarEuler.planarCurl (fun y ↦ u (t, y)) z`, `ω (·, z)` is differentiable at `t`, and
`∂_t ω + ⟪u, ∇ ω⟫_ℝ = ν Δ ω`. -/
def IsClassicalVorticity2DOn (ν : ℝ) (I : Set ℝ) (Ω : Set ℂ)
    (u : ℝ × ℂ → ℂ) (ω : ℝ × ℂ → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun z ↦ u (t, z)) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun z ↦ u (t, z)) ∧
    ∀ z ∈ Ω,
      ContDiffAt ℝ 1 (fun y ↦ u (t, y)) z ∧
      ContDiffAt ℝ 2 (fun y ↦ ω (t, y)) z ∧
      PlanarEuler.planarCurl (fun y ↦ u (t, y)) z = ω (t, z) ∧
      DifferentiableAt ℝ (fun s ↦ ω (s, z)) t ∧
      deriv (fun s ↦ ω (s, z)) t + ⟪u (t, z), gradient (fun y ↦ ω (t, y)) z⟫_ℝ =
        ν * Laplacian.laplacian (fun y ↦ ω (t, y)) z

/-- Equivalence characterization of `IsClassicalVorticity2DOn`. -/
@[grind =]
theorem isClassicalVorticity2DOn_iff {ν : ℝ} {I : Set ℝ} {Ω : Set ℂ}
    {u : ℝ × ℂ → ℂ} {ω : ℝ × ℂ → ℝ} :
    IsClassicalVorticity2DOn ν I Ω u ω ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun z ↦ u (t, z)) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun z ↦ u (t, z)) ∧
        ∀ z ∈ Ω,
          ContDiffAt ℝ 1 (fun y ↦ u (t, y)) z ∧
          ContDiffAt ℝ 2 (fun y ↦ ω (t, y)) z ∧
          PlanarEuler.planarCurl (fun y ↦ u (t, y)) z = ω (t, z) ∧
          DifferentiableAt ℝ (fun s ↦ ω (s, z)) t ∧
          deriv (fun s ↦ ω (s, z)) t + ⟪u (t, z), gradient (fun y ↦ ω (t, y)) z⟫_ℝ =
            ν * Laplacian.laplacian (fun y ↦ ω (t, y)) z :=
  Iff.rfl

/-- Domain monotonicity for classical 2D vorticity transport solutions in both time and space. -/
theorem IsClassicalVorticity2DOn.mono {ν : ℝ} {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set ℂ}
    {u : ℝ × ℂ → ℂ} {ω : ℝ × ℂ → ℝ}
    (h : IsClassicalVorticity2DOn ν I₂ Ω₂ u ω) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalVorticity2DOn ν I₁ Ω₁ u ω := by
  intro t ht
  obtain ⟨hcd, hdiv, hpt⟩ := h t (hI ht)
  exact ⟨hcd.mono hΩ, hdiv.mono hΩ, fun z hz ↦ hpt z (hΩ hz)⟩

private lemma planarCurl_neg_aux (f : ℂ → ℂ) (z : ℂ) :
    PlanarEuler.planarCurl (fun y ↦ -f y) z = -PlanarEuler.planarCurl f z := by
  rw [PlanarEuler.planarCurl_def, PlanarEuler.planarCurl_def, fderiv_fun_neg]
  simp only [neg_apply, Complex.neg_im, Complex.neg_re]
  ring

private lemma planarCurl_sub_aux {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    PlanarEuler.planarCurl (fun y ↦ f y - g y) z =
      PlanarEuler.planarCurl f z - PlanarEuler.planarCurl g z := by
  have hfn : (fun y ↦ f y - g y) = fun y ↦ f y + (-g) y := rfl
  rw [hfn, PlanarEuler.planarCurl_add hf hg.neg]
  change PlanarEuler.planarCurl f z + PlanarEuler.planarCurl (fun y ↦ -g y) z = _
  rw [planarCurl_neg_aux]
  ring

private lemma planarCurl_gradient_eq_zero_aux {φ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    PlanarEuler.planarCurl (∇ φ) z = 0 := by
  have hgrad1 : DifferentiableAt ℝ (∇ φ) z :=
    (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have him : (fderiv ℝ (∇ φ) z 1).im =
      fderiv ℝ (fun w ↦ fderiv ℝ φ w Complex.I) z 1 := by
    have hcomp := Complex.imCLM.hasFDerivAt.comp z hgrad1.hasFDerivAt
    have hfn : Complex.imCLM ∘ ∇ φ = fun w ↦ fderiv ℝ φ w Complex.I := funext fun w ↦ by
      have him_eq : (∇ φ w).im = ⟪∇ φ w, Complex.I⟫_ℝ := by
        rw [Complex.inner]
        simp
      rw [Function.comp_apply, Complex.imCLM_apply, him_eq, inner_gradient_left]
    rw [hfn] at hcomp
    simpa [Complex.imCLM_apply] using congr_arg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) hcomp.fderiv.symm
  have hre : (fderiv ℝ (∇ φ) z Complex.I).re =
      fderiv ℝ (fun w ↦ fderiv ℝ φ w 1) z Complex.I := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp z hgrad1.hasFDerivAt
    have hfn : Complex.reCLM ∘ ∇ φ = fun w ↦ fderiv ℝ φ w 1 := funext fun w ↦ by
      have hre0 : (∇ φ w).re = ⟪∇ φ w, 1⟫_ℝ := by
        rw [Complex.inner]
        simp
      rw [Function.comp_apply, Complex.reCLM_apply, hre0, inner_gradient_left]
    rw [hfn] at hcomp
    simpa [Complex.reCLM_apply] using
      congr_arg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) hcomp.fderiv.symm
  rw [PlanarEuler.planarCurl_def, him, hre]
  rw [fderiv_clm_apply hf1 (differentiableAt_const _),
    fderiv_clm_apply hf1 (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [hφ.isSymmSndFDerivAt (by simp) Complex.I 1, sub_self]

private lemma fderiv_laplacian_comm_aux {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 3 v z) (a : ℂ) :
    fderiv ℝ (Δ v) z a = Δ (fun w ↦ fderiv ℝ v w a) z := by
  have hv_ev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 3 v y := hv.eventually (by simp)
  have hlap_ev : Δ v =ᶠ[𝓝 z] fun y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ v w 1) y 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) y Complex.I :=
    hv_ev.mono fun y hy ↦ TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hge : ∀ e : ℂ, ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ v w e) z := fun e ↦
    (hv.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hdiff_diag : ∀ e : ℂ,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y e) z := fun e ↦
    (((hge e).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hswap : ∀ e : ℂ,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y e) z a =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w a) y e) z e := fun e ↦ by
    have hge_diff : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ fderiv ℝ v w e)) z :=
      ((hge e).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y e) z a =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y a) z e := by
      rw [fderiv_clm_apply hge_diff (differentiableAt_const _),
        fderiv_clm_apply hge_diff (differentiableAt_const _)]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact (hge e).isSymmSndFDerivAt (by simp) a e
    have hev : (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y a) =ᶠ[𝓝 z]
        fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w a) y e :=
      hv_ev.mono fun y hy ↦ by
        have hy2 : ContDiffAt ℝ 2 v y := hy.of_le (by norm_num)
        have hy_diff : DifferentiableAt ℝ (fderiv ℝ v) y :=
          (hy2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        dsimp only
        rw [fderiv_clm_apply hy_diff (differentiableAt_const _),
          fderiv_clm_apply hy_diff (differentiableAt_const _)]
        simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply]
        exact hy2.isSymmSndFDerivAt (by simp) a e
    rw [h1, hev.fderiv_eq]
  rw [hlap_ev.fderiv_eq, fderiv_fun_add (hdiff_diag 1) (hdiff_diag Complex.I)]
  simp only [add_apply]
  rw [hswap 1, hswap Complex.I,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (((hge a).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]

private lemma contDiffAt_laplacian_one_aux {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 3 v z) :
    ContDiffAt ℝ 1 (Δ v) z := by
  have hv_ev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 3 v y := hv.eventually (by simp)
  have hlap_ev : Δ v =ᶠ[𝓝 z] fun y ↦
      fderiv ℝ (fun w ↦ fderiv ℝ v w 1) y 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) y Complex.I :=
    hv_ev.mono fun y hy ↦ TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hterm : ∀ e : ℂ,
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun w ↦ fderiv ℝ v w e) y e) z := fun e ↦
    (((hv.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).fderiv_right
      (m := 1) le_rfl).clm_apply contDiffAt_const
  exact ((hterm 1).add (hterm Complex.I)).congr_of_eventuallyEq hlap_ev

private lemma planarCurl_laplacian_eq_aux {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 3 v z) :
    PlanarEuler.planarCurl (Δ v) z = Δ (PlanarEuler.planarCurl v) z := by
  have hv1 : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ v w 1) z :=
    (hv.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hvI : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ v w Complex.I) z :=
    (hv.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hfn : PlanarEuler.planarCurl v =
      (fun w ↦ Complex.imCLM (fderiv ℝ v w 1)) -
        (fun w ↦ Complex.reCLM (fderiv ℝ v w Complex.I)) := funext fun w ↦ by
    simp [PlanarEuler.planarCurl_def, Complex.imCLM_apply, Complex.reCLM_apply]
  have him_cd : ContDiffAt ℝ 2 (fun w ↦ Complex.imCLM (fderiv ℝ v w 1)) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hv1
  have hre_cd : ContDiffAt ℝ 2 (fun w ↦ Complex.reCLM (fderiv ℝ v w Complex.I)) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hvI
  rw [PlanarEuler.planarCurl_def, fderiv_laplacian_comm_aux hv 1,
    fderiv_laplacian_comm_aux hv Complex.I, hfn, him_cd.laplacian_sub hre_cd]
  have him_eq : (Δ (fun w ↦ fderiv ℝ v w 1) z).im =
      Δ (fun w ↦ Complex.imCLM (fderiv ℝ v w 1)) z :=
    (hv1.laplacian_CLM_comp_left (l := Complex.imCLM)).symm
  have hre_eq : (Δ (fun w ↦ fderiv ℝ v w Complex.I) z).re =
      Δ (fun w ↦ Complex.reCLM (fderiv ℝ v w Complex.I)) z :=
    (hvI.laplacian_CLM_comp_left (l := Complex.reCLM)).symm
  rw [him_eq, hre_eq]

private lemma planarCurl_directionalConvection_self_aux {v : ℂ → ℂ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) :
    PlanarEuler.planarCurl (directionalConvection v v) z =
      ⟪v z, ∇ (PlanarEuler.planarCurl v) z⟫_ℝ + pointwiseDiv v z * PlanarEuler.planarCurl v z := by
  have hv1 : DifferentiableAt ℝ v z := hv.differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdc : HasFDerivAt (directionalConvection v v)
      ((fderiv ℝ (fderiv ℝ v) z).flip (v z) + (fderiv ℝ v z).comp (fderiv ℝ v z)) z := by
    have hfun : directionalConvection v v = fun y ↦ fderiv ℝ v y (v y) :=
      funext fun y ↦ directionalConvection_apply v v y
    rw [hfun]
    refine (hf1.hasFDerivAt.clm_apply hv1.hasFDerivAt).congr_fderiv ?_
    ext a
    simp [add_comm]
  have hde_im : (fderiv ℝ (fun y ↦ fderiv ℝ v y 1) z (v z)).im -
      (fderiv ℝ (fun y ↦ fderiv ℝ v y Complex.I) z (v z)).re =
      ⟪v z, ∇ (PlanarEuler.planarCurl v) z⟫_ℝ := by
    have hdiff1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y 1) z :=
      ((hv.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hdiffI : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y Complex.I) z :=
      ((hv.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have hcurl_fderiv : HasFDerivAt (PlanarEuler.planarCurl v)
        (Complex.imCLM.comp (fderiv ℝ (fun y ↦ fderiv ℝ v y 1) z) -
          Complex.reCLM.comp (fderiv ℝ (fun y ↦ fderiv ℝ v y Complex.I) z)) z := by
      have hfn : PlanarEuler.planarCurl v =
          (fun y ↦ Complex.imCLM (fderiv ℝ v y 1)) -
            (fun y ↦ Complex.reCLM (fderiv ℝ v y Complex.I)) := funext fun y ↦ by
        simp [PlanarEuler.planarCurl_def, Complex.imCLM_apply, Complex.reCLM_apply]
      rw [hfn]
      exact (Complex.imCLM.hasFDerivAt.comp z hdiff1.hasFDerivAt).sub
        (Complex.reCLM.hasFDerivAt.comp z hdiffI.hasFDerivAt)
    rw [real_inner_comm, inner_gradient_left, hcurl_fderiv.fderiv]
    simp [sub_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.reCLM_apply]
  have hsymm_eval : ∀ a : ℂ,
      fderiv ℝ (fderiv ℝ v) z a (v z) = fderiv ℝ (fun y ↦ fderiv ℝ v y a) z (v z) := by
    intro a
    rw [fderiv_clm_apply hf1 (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact hv.isSymmSndFDerivAt (by simp) a (v z)
  have hquad :
      (fderiv ℝ v z (fderiv ℝ v z 1)).im - (fderiv ℝ v z (fderiv ℝ v z Complex.I)).re =
        pointwiseDiv v z * PlanarEuler.planarCurl v z := by
    set L := fderiv ℝ v z
    have hdec : ∀ w : ℂ, L w = w.re • L 1 + w.im • L Complex.I := fun w ↦ by
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rw [hdec (L 1), hdec (L Complex.I), PlanarEuler.pointwiseDiv_eq_re_add_im,
      PlanarEuler.planarCurl_def]
    simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    ring
  rw [PlanarEuler.planarCurl_def, hdc.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, Complex.add_im, Complex.add_re]
  rw [hsymm_eval 1, hsymm_eval Complex.I]
  linarith

private lemma deriv_planarCurl_comm_aux {u : ℝ × ℂ → ℂ} {t : ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (t, z)) :
    HasDerivAt (fun s ↦ PlanarEuler.planarCurl (fun y ↦ u (s, y)) z)
      (PlanarEuler.planarCurl (fun y ↦ deriv (fun s ↦ u (s, y)) t) z) t := by
  have hu_ev : ∀ᶠ q in 𝓝 (t, z), DifferentiableAt ℝ u q :=
    (hu.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hus_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u (s, z) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hu_ev
  have huy_ev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u (t, y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hu_ev
  have hfu : DifferentiableAt ℝ (fderiv ℝ u) (t, z) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp_deriv : ∀ a : ℂ,
      HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) z a)
        (fderiv ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) z a) t := fun a ↦ by
    have htime_eq : (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) z a) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ u (s, z) ((0 : ℝ), a) :=
      hus_ev.mono fun s hs ↦ by
        have hc := hs.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
        have hfn : u ∘ (fun y : ℂ ↦ (s, y)) = fun y : ℂ ↦ u (s, y) := rfl
        rw [hfn] at hc
        dsimp only
        rw [hc.fderiv]
        rfl
    have hspace_eq : (fun y ↦ deriv (fun s ↦ u (s, y)) t) =ᶠ[𝓝 z]
        fun y ↦ fderiv ℝ u (t, y) ((1 : ℝ), (0 : ℂ)) :=
      huy_ev.mono fun y hy ↦ by
        have hcurve : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℂ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
        exact (hy.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
    have hhd : HasDerivAt (fun s ↦ fderiv ℝ u (s, z) ((0 : ℝ), a))
        (fderiv ℝ (fderiv ℝ u) (t, z) ((1 : ℝ), (0 : ℂ)) ((0 : ℝ), a)) t := by
      have hcurve : HasDerivAt (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : ℂ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have h1 := (hfu.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), a) (t, z))).comp_hasDerivAt
        t hcurve
      have hfn : (fun q ↦ fderiv ℝ u q ((0 : ℝ), a)) ∘ (fun s : ℝ ↦ (s, z)) =
          fun s ↦ fderiv ℝ u (s, z) ((0 : ℝ), a) := rfl
      rw [hfn] at h1
      simpa using h1
    have hfy : fderiv ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) z a =
        fderiv ℝ (fderiv ℝ u) (t, z) ((0 : ℝ), a) ((1 : ℝ), (0 : ℂ)) := by
      rw [hspace_eq.fderiv_eq]
      have hc := (hfu.hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) (t, z))).comp z (hasFDerivAt_prodMk_right t z)
      have hfn : (fun q ↦ fderiv ℝ u q ((1 : ℝ), (0 : ℂ))) ∘ (fun y : ℂ ↦ (t, y)) =
          fun y : ℂ ↦ fderiv ℝ u (t, y) ((1 : ℝ), (0 : ℂ)) := rfl
      rw [hfn] at hc
      rw [hc.fderiv]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [hfy, ← hu.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℂ)) ((0 : ℝ), a)]
    exact hhd.congr_of_eventuallyEq htime_eq
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hcomp_deriv 1)
  have hI := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcomp_deriv Complex.I)
  simpa [PlanarEuler.planarCurl_def, Complex.imCLM_apply, Complex.reCLM_apply] using h1.fun_sub hI

/-- **Classical 2D vorticity transport equation from Navier–Stokes / Euler.** If `Ω ⊆ ℂ` is open
and `(u, p)` is a classical solution of the incompressible Navier–Stokes (or Euler when `ν = 0`)
equations on `I × Ω` with `C³` spatial velocity slices, `C²` spatial pressure slices, and
joint `C²` regularity of `u` at every `(t, z) ∈ I × Ω`, then the counterclockwise scalar vorticity
`ω(t, z) = PlanarEuler.planarCurl (fun y ↦ u (t, y)) z` solves
`∂_t ω + ⟪u, ∇ ω⟫_ℝ = ν Δ ω` classically on `I × Ω`. -/
theorem isClassicalVorticity2DOn_of_isClassicalNavierStokesOn
    {ν : ℝ} {I : Set ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {u : ℝ × ℂ → ℂ} {p : ℝ × ℂ → ℝ}
    (hns : IsClassicalNavierStokesOn ν 0 I Ω u p)
    (hu3 : ∀ t ∈ I, ContDiffOn ℝ 3 (fun z ↦ u (t, z)) Ω)
    (hp2 : ∀ t ∈ I, ContDiffOn ℝ 2 (fun z ↦ p (t, z)) Ω)
    (hu_joint : ∀ t ∈ I, ∀ z ∈ Ω, ContDiffAt ℝ 2 u (t, z)) :
    IsClassicalVorticity2DOn ν I Ω u (fun q ↦ PlanarEuler.planarCurl (fun y ↦ u (q.1, y)) q.2) := by
  intro t ht
  obtain ⟨hu2, hdiv, _, hmom⟩ := isClassicalNavierStokesOn_iff.mp hns t ht
  refine ⟨hu2, hdiv, fun z hz ↦ ?_⟩
  let v : ℂ → ℂ := fun y ↦ u (t, y)
  have hv3 : ContDiffAt ℝ 3 v z := (hu3 t ht).contDiffAt (hΩ.mem_nhds hz)
  have hv2 : ContDiffAt ℝ 2 v z := hv3.of_le (by norm_num)
  have hv1 : ContDiffAt ℝ 1 v z := hv3.of_le (by norm_num)
  have hcurl_cd : ContDiffAt ℝ 2 (PlanarEuler.planarCurl v) z := by
    have hfn : PlanarEuler.planarCurl v =
        (fun w ↦ Complex.imCLM (fderiv ℝ v w 1)) -
          (fun w ↦ Complex.reCLM (fderiv ℝ v w Complex.I)) := funext fun w ↦ by
      simp [PlanarEuler.planarCurl_def, Complex.imCLM_apply, Complex.reCLM_apply]
    rw [hfn]
    exact (Complex.imCLM.contDiff.contDiffAt.comp z
      ((hv3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const)).sub
      (Complex.reCLM.contDiff.contDiffAt.comp z
        ((hv3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const))
  refine ⟨hv1, hcurl_cd, rfl, ?_⟩
  have hdt := deriv_planarCurl_comm_aux (hu_joint t ht z hz)
  refine ⟨hdt.differentiableAt, ?_⟩
  have hp2_at : ContDiffAt ℝ 2 (fun y ↦ p (t, y)) z := (hp2 t ht).contDiffAt (hΩ.mem_nhds hz)
  have hdt_ev : (fun y ↦ deriv (fun s ↦ u (s, y)) t) =ᶠ[𝓝 z]
      fun y ↦ -(directionalConvection v v y) + ν • Δ v y - ∇ (fun w ↦ p (t, w)) y := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy ↦ ?_
    have heq := (hmom y hy).2
    simp only [Pi.zero_apply] at heq
    change deriv (fun s ↦ u (s, y)) t + directionalConvection v v y -
        ν • Δ v y + ∇ (fun w ↦ p (t, w)) y = 0 at heq
    linear_combination heq
  have hd_conv : DifferentiableAt ℝ (directionalConvection v v) z := by
    have hfun : directionalConvection v v = fun y ↦ fderiv ℝ v y (v y) :=
      funext fun y ↦ directionalConvection_apply v v y
    rw [hfun]
    exact (((hv2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (hv2.differentiableAt (by norm_num)))
  have hd_lap : DifferentiableAt ℝ (fun y ↦ ν • Δ v y) z :=
    ((contDiffAt_laplacian_one_aux hv3).differentiableAt one_ne_zero).const_smul ν
  have hd_grad : DifferentiableAt ℝ (∇ (fun w ↦ p (t, w))) z :=
    (hp2_at.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcurl_dt : PlanarEuler.planarCurl (fun y ↦ deriv (fun s ↦ u (s, y)) t) z =
      -⟪v z, ∇ (PlanarEuler.planarCurl v) z⟫_ℝ + ν * Δ (PlanarEuler.planarCurl v) z := by
    rw [PlanarEuler.planarCurl_def, hdt_ev.fderiv_eq, ← PlanarEuler.planarCurl_def]
    rw [planarCurl_sub_aux (f := fun y ↦ -directionalConvection v v y + ν • Δ v y)
        (g := ∇ (fun w ↦ p (t, w))) (hd_conv.neg.add hd_lap) hd_grad,
      PlanarEuler.planarCurl_add (u := fun y ↦ -directionalConvection v v y)
        (v := fun y ↦ ν • Δ v y) hd_conv.neg hd_lap,
      planarCurl_neg_aux,
      PlanarEuler.planarCurl_smul ν
        ((contDiffAt_laplacian_one_aux hv3).differentiableAt one_ne_zero),
      planarCurl_gradient_eq_zero_aux hp2_at, planarCurl_laplacian_eq_aux hv3,
      planarCurl_directionalConvection_self_aux hv2, hdiv.pointwiseDiv_eq_zero hz,
      zero_mul, add_zero, sub_zero]
  rw [hdt.deriv, hcurl_dt]
  dsimp only [v]
  ring

/-- Concrete non-vacuous witness: the stationary planar Couette shear flow `u (t, z) = (z.im : ℂ)`
with zero pressure solves both the 2D incompressible Navier–Stokes equations (for any viscosity `ν`)
and the 2D vorticity transport equation with constant nonzero vorticity `ω = -1`. -/
theorem exists_isClassicalVorticity2DOn_couette (ν : ℝ) :
    ∃ u : ℝ × ℂ → ℂ, (∀ t z, u (t, z) = (z.im : ℂ)) ∧
      IsClassicalNavierStokesOn ν 0 Set.univ Set.univ u 0 ∧
      IsClassicalVorticity2DOn ν Set.univ Set.univ u (fun _ ↦ -1) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
  let u : ℝ × ℂ → ℂ := fun q ↦ L q.2
  have hL_apply : ∀ z : ℂ, L z = (z.im : ℂ) := fun z ↦ rfl
  have hL1 : L 1 = 0 := by simp [hL_apply]
  have hLI : L Complex.I = 1 := by simp [hL_apply]
  have hns : IsClassicalNavierStokesOn ν 0 Set.univ Set.univ u 0 := by
    rw [isClassicalNavierStokesOn_iff]
    intro t _
    have hcd : ContDiffOn ℝ 2 (fun z ↦ u (t, z)) Set.univ := L.contDiff.contDiffOn
    have hdiv : IsClassicalDivergenceFreeOn Set.univ (fun z ↦ u (t, z)) := by
      rw [isClassicalDivergenceFreeOn_iff]
      refine ⟨L.differentiable.differentiableOn, fun z _ ↦ ?_⟩
      rw [PlanarEuler.pointwiseDiv_eq_re_add_im]
      change (fderiv ℝ L z 1).re + (fderiv ℝ L z Complex.I).im = 0
      rw [L.fderiv, hL1, hLI]
      simp
    refine ⟨hcd, hdiv, differentiableOn_const 0, fun z _ ↦ ⟨differentiableAt_const (u (t, z)), ?_⟩⟩
    have hdt : deriv (fun s ↦ u (s, z)) t = 0 := deriv_const t (L z)
    have hconv : directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) z = 0 := by
      rw [directionalConvection_apply]
      change fderiv ℝ L z (L z) = 0
      rw [L.fderiv, hL_apply, hL_apply]
      simp
    have hlap : Δ (fun y ↦ u (t, y)) z = 0 := by
      change Δ (⇑L) z = 0
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
        fderiv_fun_const, Pi.zero_apply, map_zero]
    have hgrad : ∇ (fun _ : ℂ ↦ (0 : ℝ)) z = 0 := by simp [gradient]
    change deriv (fun s ↦ u (s, z)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) z -
        ν • Δ (fun y ↦ u (t, y)) z + ∇ (fun _ : ℂ ↦ (0 : ℝ)) z = 0
    rw [hdt, hconv, hlap, smul_zero, hgrad]
    simp
  have hvort_curl := isClassicalVorticity2DOn_of_isClassicalNavierStokesOn isOpen_univ hns
    (fun t _ ↦ L.contDiff.contDiffOn) (fun t _ ↦ contDiffOn_const)
    (fun t _ z _ ↦ (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.contDiffAt)
  have hcurl_val : ∀ q : ℝ × ℂ, PlanarEuler.planarCurl (fun y ↦ u (q.1, y)) q.2 = -1 := fun q ↦ by
    rw [PlanarEuler.planarCurl_def]
    change (fderiv ℝ L q.2 1).im - (fderiv ℝ L q.2 Complex.I).re = -1
    rw [L.fderiv, hL1, hLI]
    norm_num
  refine ⟨u, fun t z ↦ rfl, hns, ?_⟩
  rw [show (fun _ : ℝ × ℂ ↦ (-1 : ℝ)) = fun q ↦ PlanarEuler.planarCurl (fun y ↦ u (q.1, y)) q.2 from
    funext fun q ↦ (hcurl_val q).symm]
  exact hvort_curl

/-- Negative sharpness witness: the radial expansion flow `u (t, z) = z` has planar divergence
`2 ≠ 0` everywhere, so `(u, ω)` never satisfies `IsClassicalVorticity2DOn` on any nonempty
time set `I` and nonempty spatial set `Ω`. -/
theorem not_isClassicalVorticity2DOn_radial (ν : ℝ) {I : Set ℝ} {Ω : Set ℂ}
    (hI : I.Nonempty) (hΩ : Ω.Nonempty) (ω : ℝ × ℂ → ℝ) :
    ¬ IsClassicalVorticity2DOn ν I Ω (fun q : ℝ × ℂ ↦ q.2) ω := by
  intro h
  obtain ⟨t, ht⟩ := hI
  obtain ⟨z, hz⟩ := hΩ
  obtain ⟨_, hdiv, _⟩ := h t ht
  have hdiv0 := hdiv.pointwiseDiv_eq_zero hz
  rw [PlanarEuler.pointwiseDiv_eq_re_add_im] at hdiv0
  change (fderiv ℝ (id : ℂ → ℂ) z 1).re + (fderiv ℝ (id : ℂ → ℂ) z Complex.I).im = 0 at hdiv0
  simp at hdiv0

end Papers.arxiv_2305_02737

end
