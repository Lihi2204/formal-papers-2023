module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Helmholtz Flux Moments, Mean-Value Theorem, and Disjoint-Ball Equivalence

This module formalizes Section 2 (`sec:reconstructions`) of Kaltenbacher & Rundell
(`arXiv:2303.09796`, `BB16.tex` lines 127–288 and
`reconstructions.tex` lines 1–245):

1. **Green's second identity on compact smooth-boundary domains** (`greenSecondIdentity_complex`,
   Eq. line 169).
2. **Flux-moment identities under impedance boundary conditions**
   (`helmholtzFluxMoment_eq_boundary_potential`, `helmholtzFluxMoment_eq_source_integral`,
   `helmholtzFluxMoment_inclusion`, Eq. (11)).
3. **Helmholtz spherical mean-value identity on Euclidean balls**
   (`helmholtzMeanValueFactor_zero`, `helmholtzMeanValueFactor_eq_besselJ`,
   `helmholtz_ball_mean_value`, Eq. (12)).
4. **Equivalence of disjoint-ball inclusions and point sources** (Lemma 2.1,
   `helmholtz_disjointBalls_fluxMoment_eq_pointSources`).
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2303_09796

public section

/-! ### 1. Green's Second Identity on Compact Smooth-Boundary Domains (Eq. line 169) -/

section GreenSecondIdentity

private lemma laplacian_re_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian (fun y ↦ (u y).re) x = (Laplacian.laplacian u x).re :=
  hu.laplacian_CLM_comp_left (l := Complex.reCLM)

private lemma laplacian_im_eq {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian (fun y ↦ (u y).im) x = (Laplacian.laplacian u x).im :=
  hu.laplacian_CLM_comp_left (l := Complex.imCLM)

private lemma fderiv_re_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x v : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y ↦ (u y).re) x v = (fderiv ℝ u x v).re :=
  DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv v

private lemma fderiv_im_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {x v : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y ↦ (u y).im) x v = (fderiv ℝ u x v).im :=
  DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv v

private lemma integrableOn_real_mul_laplacian {d : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g W) :
    IntegrableOn (fun x ↦ f x * Laplacian.laplacian g x) Ω :=
  ContinuousOn.integrableOn_compact hΩ.isCompact
    ((hf.continuousOn.mul (hg.continuousOn_laplacian hW)).mono hsub)

private lemma integrable_surface_real_mul_fderiv {d : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g W) :
    Integrable (fun x ↦ f x * fderiv ℝ g x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))
      (TauCeti.PDE.surfaceMeasure Ω) := by
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← hΩ.surfaceMeasure_interior]
    exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ.isSmoothBoundedDomain_interior
  have hdg : ContinuousOn (fderiv ℝ g) W :=
    (hg.fderiv_of_isOpen hW (m := 1) le_rfl).continuousOn
  have hcont : ContinuousOn
      (fun x ↦ f x * fderiv ℝ g x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) (frontier Ω) :=
    (hf.continuousOn.mono (hΩ.frontier_subset.trans hsub)).mul
      ((hdg.mono (hΩ.frontier_subset.trans hsub)).clm_apply
        (hΩ.continuousOn_boundaryOutwardUnitNormal hd))
  have hae : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω := by
    rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
    exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.isCompact.of_isClosed_subset isClosed_frontier hΩ.frontier_subset
  have hres : (TauCeti.PDE.surfaceMeasure Ω).restrict (frontier Ω) =
      TauCeti.PDE.surfaceMeasure Ω :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hmeas : AEStronglyMeasurable
      (fun x ↦ f x * fderiv ℝ g x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))
      (TauCeti.PDE.surfaceMeasure Ω) := by
    rw [← hres]
    exact ContinuousOn.aestronglyMeasurable (μ := TauCeti.PDE.surfaceMeasure Ω)
      hcont hfr_comp.measurableSet
  obtain ⟨C, hC⟩ := hfr_comp.exists_bound_of_continuousOn hcont
  exact Integrable.mono' (integrable_const C) hmeas (hae.mono fun x hx ↦ hC x hx)

/-- **Green's second identity for real-valued `C²` functions on a compact smooth-boundary domain**:
`∫_Ω (f Δg - g Δf) dx = ∫_{∂Ω} (f ∂_ν g - g ∂_ν f) ds`. -/
private theorem greenSecondIdentity_real {d : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f W) (hg : ContDiffOn ℝ 2 g W) :
    ∫ x in Ω, (f x * Laplacian.laplacian g x - g x * Laplacian.laplacian f x) =
      ∫ x, (f x * fderiv ℝ g x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
        g x * fderiv ℝ f x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ f x • gradient g x - g x • gradient f x
  have hgrad_f : ContDiffOn ℝ 1 (gradient f) W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hW (m := 1) le_rfl)
  have hgrad_g : ContDiffOn ℝ 1 (gradient g) W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen hW (m := 1) le_rfl)
  have hF : ContDiffOn ℝ 1 F W :=
    ((hf.of_le (by norm_num)).smul hgrad_g).sub ((hg.of_le (by norm_num)).smul hgrad_f)
  have hgg := TauCeti.PDE.gaussGreen_outward hd hΩ hW hsub hF
  have hdiv : ∀ x ∈ W,
      TauCeti.PDE.divVec F x = f x * Laplacian.laplacian g x - g x * Laplacian.laplacian f x := by
    intro x hx
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hW.mem_nhds hx)
    have hgx : ContDiffAt ℝ 2 g x := hg.contDiffAt (hW.mem_nhds hx)
    have h1 : DifferentiableAt ℝ (fun y ↦ f y • gradient g y) x :=
      (hfx.differentiableAt (by norm_num)).smul
        ((hgrad_g.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero)
    have h2 : DifferentiableAt ℝ (fun y ↦ g y • gradient f y) x :=
      (hgx.differentiableAt (by norm_num)).smul
        ((hgrad_f.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero)
    have hlin : TauCeti.PDE.divVec F x =
        TauCeti.PDE.divVec (fun y ↦ f y • gradient g y) x -
          TauCeti.PDE.divVec (fun y ↦ g y • gradient f y) x := by
      change TauCeti.PDE.divVec ((fun y ↦ f y • gradient g y) - (fun y ↦ g y • gradient f y)) x = _
      rw [TauCeti.PDE.divVec_eq_sum_single (h1.sub h2),
        TauCeti.PDE.divVec_eq_sum_single h1, TauCeti.PDE.divVec_eq_sum_single h2,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : DifferentiableAt ℝ (fun y ↦ (f y • gradient g y) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h1
      have hi2 : DifferentiableAt ℝ (fun y ↦ (g y • gradient f y) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x h2
      change fderiv ℝ (fun y ↦ (f y • gradient g y) i - (g y • gradient f y) i) x
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ (f y • gradient g y) i) x (EuclideanSpace.single i 1) -
          fderiv ℝ (fun y ↦ (g y • gradient f y) i) x (EuclideanSpace.single i 1)
      rw [fderiv_fun_sub hi1 hi2, sub_apply]
    rw [hlin,
      TauCeti.PDE.divVec_smul_fun (hfx.differentiableAt (by norm_num))
        ((hgrad_g.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero),
      TauCeti.PDE.divVec_smul_fun (hgx.differentiableAt (by norm_num))
        ((hgrad_f.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero),
      TauCeti.PDE.divVec_gradient_eq_laplacian hgx,
      TauCeti.PDE.divVec_gradient_eq_laplacian hfx, real_inner_comm (gradient g x)]
    ring
  have hbnd : ∀ x ∈ frontier Ω,
      ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
        f x * fderiv ℝ g x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          g x * fderiv ℝ f x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) := by
    intro x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_subset hx)
    have hfx : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
    have hgx : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
    simp only [F, inner_sub_left, real_inner_smul_left, inner_gradient_left]
  have hae : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω := by
    rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
    exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
  rw [← setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ hdiv x (hsub hx), hgg]
  exact integral_congr_ae (hae.mono fun x hx ↦ hbnd x hx)

/-- **Green's second identity for complex-valued Helmholtz operators** (`BB16.tex`, Eq. line 169):
for `d ≥ 2`, a compact smooth-boundary domain `Ω ⊆ ℝ^d`, and `u, w ∈ C²(W; ℂ)` on an open
neighborhood `W` of `Ω`,
`∫_Ω (u (Δw + κ² w) - w (Δu + κ² u)) dx = ∫_{∂Ω} (u (∂_ν w + i κ w) - w (∂_ν u + i κ u)) ds`. -/
theorem greenSecondIdentity_complex {d : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {u w : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiffOn ℝ 2 u W) (hw : ContDiffOn ℝ 2 w W) (κ : ℝ) :
    ∫ x in Ω, (u x * (Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x) -
      w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x)) =
    ∫ x, (u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x) -
      w x * (normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x))
      ∂TauCeti.PDE.surfaceMeasure Ω := by
  let ur : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (u x).re
  let ui : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (u x).im
  let wr : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (w x).re
  let wi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (w x).im
  have hur : ContDiffOn ℝ 2 ur W := Complex.reCLM.contDiff.comp_contDiffOn hu
  have hui : ContDiffOn ℝ 2 ui W := Complex.imCLM.contDiff.comp_contDiffOn hu
  have hwr : ContDiffOn ℝ 2 wr W := Complex.reCLM.contDiff.comp_contDiffOn hw
  have hwi : ContDiffOn ℝ 2 wi W := Complex.imCLM.contDiff.comp_contDiffOn hw
  have hvol_eq : ∀ x ∈ Ω,
      u x * (Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x) -
        w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x) =
      (((ur x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ur x) -
        (ui x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ui x) : ℝ) : ℂ) +
      Complex.I * (((ur x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ur x) +
        (ui x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ui x) : ℝ) : ℂ) := by
    intro x hx
    have hux := hu.contDiffAt (hW.mem_nhds (hsub hx))
    have hwx := hw.contDiffAt (hW.mem_nhds (hsub hx))
    have hcancel :
        u x * (Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x) -
          w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x) =
        u x * Laplacian.laplacian w x - w x * Laplacian.laplacian u x := by ring
    rw [hcancel]
    dsimp only [ur, ui, wr, wi]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, laplacian_re_eq hux, laplacian_re_eq hwx,
        laplacian_im_eq hux, laplacian_im_eq hwx]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, laplacian_re_eq hux, laplacian_re_eq hwx,
        laplacian_im_eq hux, laplacian_im_eq hwx]
      ring
  have hsrf_eq : ∀ x ∈ frontier Ω,
      u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x) -
        w x * (normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x) =
      (((ur x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wr x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) -
        (ui x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wi x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) : ℝ) : ℂ) +
      Complex.I * (((ur x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wi x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) +
        (ui x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wr x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) : ℝ) : ℂ) := by
    intro x hx
    have hxW : x ∈ W := hsub (hΩ.frontier_subset hx)
    have hux : DifferentiableAt ℝ u x :=
      (hu.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
    have hwx : DifferentiableAt ℝ w x :=
      (hw.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
    have hcancel :
        u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x) -
          w x * (normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x) =
        u x * normalDerivComplex Ω w x - w x * normalDerivComplex Ω u x := by ring
    rw [hcancel, normalDerivComplex_def, normalDerivComplex_def]
    dsimp only [ur, ui, wr, wi]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, fderiv_re_apply hux, fderiv_im_apply hux,
        fderiv_re_apply hwx, fderiv_im_apply hwx]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, fderiv_re_apply hux, fderiv_im_apply hux,
        fderiv_re_apply hwx, fderiv_im_apply hwx]
      ring
  have hi_v1 := (integrableOn_real_mul_laplacian hΩ hW hsub hur hwr).sub
    (integrableOn_real_mul_laplacian hΩ hW hsub hwr hur)
  have hi_v2 := (integrableOn_real_mul_laplacian hΩ hW hsub hui hwi).sub
    (integrableOn_real_mul_laplacian hΩ hW hsub hwi hui)
  have hi_v3 := (integrableOn_real_mul_laplacian hΩ hW hsub hur hwi).sub
    (integrableOn_real_mul_laplacian hΩ hW hsub hwi hur)
  have hi_v4 := (integrableOn_real_mul_laplacian hΩ hW hsub hui hwr).sub
    (integrableOn_real_mul_laplacian hΩ hW hsub hwr hui)
  have hi_vre : Integrable (fun x ↦ (((ur x * Laplacian.laplacian wr x -
      wr x * Laplacian.laplacian ur x) - (ui x * Laplacian.laplacian wi x -
      wi x * Laplacian.laplacian ui x) : ℝ) : ℂ)) (volume.restrict Ω) := (hi_v1.sub hi_v2).ofReal
  have hi_vim : Integrable (fun x ↦ Complex.I * (((ur x * Laplacian.laplacian wi x -
      wi x * Laplacian.laplacian ur x) + (ui x * Laplacian.laplacian wr x -
      wr x * Laplacian.laplacian ui x) : ℝ) : ℂ)) (volume.restrict Ω) :=
    (hi_v3.add hi_v4).ofReal.const_mul Complex.I
  have hi_s1 := (integrable_surface_real_mul_fderiv hd hΩ hW hsub hur hwr).sub
    (integrable_surface_real_mul_fderiv hd hΩ hW hsub hwr hur)
  have hi_s2 := (integrable_surface_real_mul_fderiv hd hΩ hW hsub hui hwi).sub
    (integrable_surface_real_mul_fderiv hd hΩ hW hsub hwi hui)
  have hi_s3 := (integrable_surface_real_mul_fderiv hd hΩ hW hsub hur hwi).sub
    (integrable_surface_real_mul_fderiv hd hΩ hW hsub hwi hur)
  have hi_s4 := (integrable_surface_real_mul_fderiv hd hΩ hW hsub hui hwr).sub
    (integrable_surface_real_mul_fderiv hd hΩ hW hsub hwr hui)
  have hae : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω := by
    rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
    exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
  have hi_sre : Integrable
      (fun x ↦ (((ur x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wr x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) -
        (ui x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wi x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) : ℝ) : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω) := (hi_s1.sub hi_s2).ofReal
  have hi_sim : Integrable
      (fun x ↦ Complex.I * (((ur x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wi x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) +
        (ui x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
          wr x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) : ℝ) : ℂ))
      (TauCeti.PDE.surfaceMeasure Ω) := (hi_s3.add hi_s4).ofReal.const_mul Complex.I
  have hc_v_re := Complex.ofRealCLM.integral_comp_comm (hi_v1.sub hi_v2)
  have hc_v_im := Complex.ofRealCLM.integral_comp_comm (hi_v3.add hi_v4)
  have hc_s_re := Complex.ofRealCLM.integral_comp_comm (hi_s1.sub hi_s2)
  have hc_s_im := Complex.ofRealCLM.integral_comp_comm (hi_s3.add hi_s4)
  simp only [Complex.ofRealCLM_apply, Pi.sub_apply, Pi.add_apply] at hc_v_re hc_v_im hc_s_re hc_s_im
  have hv12 : ∫ x in Ω, (ur x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ur x) -
      (ui x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ui x) =
      (∫ x in Ω, ur x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ur x) -
      (∫ x in Ω, ui x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ui x) :=
    integral_sub hi_v1 hi_v2
  have hv34 : ∫ x in Ω, (ur x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ur x) +
      (ui x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ui x) =
      (∫ x in Ω, ur x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ur x) +
      (∫ x in Ω, ui x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ui x) :=
    integral_add hi_v3 hi_v4
  have hs12 : ∫ x, (ur x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wr x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) -
      (ui x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wi x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))
      ∂TauCeti.PDE.surfaceMeasure Ω =
      (∫ x, ur x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wr x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)
      ∂TauCeti.PDE.surfaceMeasure Ω) -
      (∫ x, ui x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wi x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)
      ∂TauCeti.PDE.surfaceMeasure Ω) := integral_sub hi_s1 hi_s2
  have hs34 : ∫ x, (ur x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wi x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)) +
      (ui x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wr x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x))
      ∂TauCeti.PDE.surfaceMeasure Ω =
      (∫ x, ur x * fderiv ℝ wi x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wi x * fderiv ℝ ur x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)
      ∂TauCeti.PDE.surfaceMeasure Ω) +
      (∫ x, ui x * fderiv ℝ wr x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) -
      wr x * fderiv ℝ ui x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)
      ∂TauCeti.PDE.surfaceMeasure Ω) := integral_add hi_s3 hi_s4
  rw [setIntegral_congr_fun hΩ.isClosed.measurableSet hvol_eq]
  change (∫ x, (((ur x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ur x) -
      (ui x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ui x) : ℝ) : ℂ) +
      Complex.I * (((ur x * Laplacian.laplacian wi x - wi x * Laplacian.laplacian ur x) +
      (ui x * Laplacian.laplacian wr x - wr x * Laplacian.laplacian ui x) : ℝ) : ℂ)
      ∂volume.restrict Ω) = _
  rw [integral_add hi_vre hi_vim, integral_const_mul, hc_v_re, hc_v_im, hv12, hv34,
    integral_congr_ae (hae.mono fun x hx ↦ hsrf_eq x hx),
    integral_add hi_sre hi_sim, integral_const_mul, hc_s_re, hc_s_im, hs12, hs34,
    greenSecondIdentity_real hd hΩ hW hsub hur hwr,
    greenSecondIdentity_real hd hΩ hW hsub hui hwi,
    greenSecondIdentity_real hd hΩ hW hsub hur hwi,
    greenSecondIdentity_real hd hΩ hW hsub hui hwr]

end GreenSecondIdentity

/-! ### 2. Flux-Moment Identities under Impedance BC (Eq. (11)) -/

section FluxMoments

/-- **Boundary potential representation of the Helmholtz flux moment** (`BB16.tex`, Eq. (11)):
when `u` satisfies the impedance boundary condition `∂_ν u + i κ u = 0` on `frontier Ω`,
`∫_{∂Ω} ∂_ν u (∂_ν w + i κ w) ds = -i κ ∫_{∂Ω} u (∂_ν w + i κ w) ds`. -/
theorem helmholtzFluxMoment_eq_boundary_potential {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    {u w : EuclideanSpace ℝ (Fin d) → ℂ} {κ : ℝ}
    (hbc : ∀ x ∈ frontier Ω, normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x = 0) :
    helmholtzFluxMoment Ω κ u w =
      -Complex.I * (κ : ℂ) *
        ∫ x, u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x)
          ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hae : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω := by
    rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
    exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
  rw [helmholtzFluxMoment_def, ← integral_const_mul]
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  dsimp only
  have hux : normalDerivComplex Ω u x = -Complex.I * (κ : ℂ) * u x := by linear_combination hbc x hx
  rw [hux]; ring

/-- **Volume source integral representation of the Helmholtz flux moment** (`BB16.tex`, Eq. (11)):
when `u` satisfies `∂_ν u + i κ u = 0` on `frontier Ω` and `w` solves `Δw + κ² w = 0` on `W ⊇ Ω`,
`helmholtzFluxMoment Ω κ u w = i κ ∫_Ω w (Δu + κ² u) dx`. -/
theorem helmholtzFluxMoment_eq_source_integral {d : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    {u w : EuclideanSpace ℝ (Fin d) → ℂ} {κ : ℝ}
    (hu : ContDiffOn ℝ 2 u W)
    (hbc : ∀ x ∈ frontier Ω, normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x = 0)
    (hw : IsHelmholtzHomogeneous W κ w) :
    helmholtzFluxMoment Ω κ u w =
      Complex.I * (κ : ℂ) * ∫ x in Ω, w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x) := by
  obtain ⟨hw_cd, hw_pde⟩ := (isHelmholtzHomogeneous_iff _ _ _).mp hw
  have hgreen := greenSecondIdentity_complex hd hΩ hW hsub hu hw_cd κ
  have hlhs :
      ∫ x in Ω, (u x * (Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x) -
        w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x)) =
      -∫ x in Ω, w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    rw [hw_pde x (hsub hx)]; ring
  have hae : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω := by
    rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
    exact TauCeti.PDE.ae_surfaceMeasure_frontier (interior Ω)
  have hrhs :
      ∫ x, (u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x) -
        w x * (normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x))
        ∂TauCeti.PDE.surfaceMeasure Ω =
      ∫ x, u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x)
        ∂TauCeti.PDE.surfaceMeasure Ω :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hbc x hx]; ring)
  rw [hlhs, hrhs] at hgreen
  rw [helmholtzFluxMoment_eq_boundary_potential hΩ hbc, ← hgreen]; ring

/-- **Inclusion flux-moment identity** (`BB16.tex`, Eq. (11) for Eq. (8)):
if `Δu + κ² u = κ² χ_D f` in `Ω` with `∂_ν u + i κ u = 0` on `∂Ω`, then for every homogeneous
Helmholtz solution `w` on `W ⊇ Ω`,
`helmholtzFluxMoment Ω κ u w = i κ ∫_D κ² f w dx`. -/
theorem helmholtzFluxMoment_inclusion {d : ℕ} (hd : 2 ≤ d)
    {Ω W D : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (hD_meas : MeasurableSet D) (hD_sub : D ⊆ Ω)
    {u w f : EuclideanSpace ℝ (Fin d) → ℂ} {κ : ℝ}
    (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ Ω, Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x =
      (κ : ℂ) ^ 2 * D.indicator f x)
    (hbc : ∀ x ∈ frontier Ω, normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x = 0)
    (hw : IsHelmholtzHomogeneous W κ w) :
    helmholtzFluxMoment Ω κ u w =
      Complex.I * (κ : ℂ) * ∫ x in D, (κ : ℂ) ^ 2 * f x * w x := by
  rw [helmholtzFluxMoment_eq_source_integral hd hΩ hW hsub hu hbc hw]
  congr 1
  have hcongr :
      ∫ x in Ω, w x * (Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x) =
        ∫ x in Ω, D.indicator (fun y ↦ (κ : ℂ) ^ 2 * f y * w y) x := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    rw [hpde x hx]
    by_cases hxD : x ∈ D <;> simp [hxD]; ring
  rw [hcongr, setIntegral_indicator hD_meas, inter_eq_right.mpr hD_sub]

end FluxMoments

/-! ### 3. Helmholtz Mean-Value Identity on Euclidean Balls (Eq. (12)) -/

section MeanValueTheorem

/-- Normalization at `z = 0`: `Λ_{d/2}(0) = 1`. -/
@[simp]
theorem helmholtzMeanValueFactor_zero (d : ℕ) : helmholtzMeanValueFactor d 0 = 1 := by
  rw [helmholtzMeanValueFactor_def]
  have hsum :
      (∑' j : ℕ, (-1 : ℝ) ^ j * ((0 : ℝ) / 2) ^ (2 * j) /
        ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1))) =
      1 / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [zero_div, zero_pow (by omega : 2 * j ≠ 0)])]
    simp
  rw [hsum, mul_one_div_cancel (Real.Gamma_pos_of_pos (by positivity)).ne']

/-- Bessel-function representation of `helmholtzMeanValueFactor` for `z > 0`:
`Λ_{d/2}(z) = Γ(d/2 + 1) J_{d/2}(z) / (z / 2)^{d/2}` (`BB16.tex`, Eq. (12)). -/
theorem helmholtzMeanValueFactor_eq_besselJ {d : ℕ} {z : ℝ} (hz : 0 < z) :
    helmholtzMeanValueFactor d z =
      Real.Gamma ((d : ℝ) / 2 + 1) * Real.besselJ ((d : ℝ) / 2) z /
        (z / 2) ^ ((d : ℝ) / 2) := by
  have hz2_pos : 0 < z / 2 := half_pos hz
  have hrpow_ne : (z / 2) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hz2_pos _).ne'
  have hhas :
      HasSum (fun j : ℕ ↦ ((z / 2) ^ ((d : ℝ) / 2)) *
        ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j) /
          ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1))))
        (Real.besselJ ((d : ℝ) / 2) z) := by
    convert Real.hasSum_besselJ ((d : ℝ) / 2) z using 2 with j
    have hcast : 2 * (j : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + ((2 * j : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_add_natCast hz2_pos.ne']; ring
  rw [helmholtzMeanValueFactor_def, ← hhas.tsum_eq, tsum_mul_left]
  field_simp [hrpow_ne]

/-- Normalized Bessel-series coefficient solving `r y'' + (d - 1) y' + κ² r y = 0`
with `y(0) = 1`, `y'(0) = 0`. -/
private noncomputable def radialBesselCoeff (d : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) * (-1 : ℝ) ^ j * (κ / 2) ^ (2 * j) /
    ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2))

private noncomputable def radialBesselSeries (d : ℕ) (κ r : ℝ) : ℝ :=
  ∑' j : ℕ, radialBesselCoeff d κ j * r ^ (2 * j)

private lemma radialBesselCoeff_bound {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) (j : ℕ) :
    |radialBesselCoeff d κ j| ≤ (|κ| / 2) ^ (2 * j) / (j.factorial : ℝ) := by
  have hg0_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hmono : Real.Gamma ((d : ℝ) / 2) ≤ Real.Gamma ((j : ℝ) + (d : ℝ) / 2) := by
    induction j with
    | zero => simp
    | succ k ih =>
      have hk_pos : 0 < (k : ℝ) + (d : ℝ) / 2 := by positivity
      have hk1 : 1 ≤ (k : ℝ) + (d : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
      have heq : (((k + 1 : ℕ) : ℝ) + (d : ℝ) / 2) = ((k : ℝ) + (d : ℝ) / 2) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one hk_pos.ne']
      exact le_trans ih (le_mul_of_one_le_left (Real.Gamma_pos_of_pos hk_pos).le hk1)
  have hgj_pos : 0 < Real.Gamma ((j : ℝ) + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2_abs : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
  have hfac_abs : |(j.factorial : ℝ)| = (j.factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr j.factorial_pos)
  simp only [radialBesselCoeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos hg0_pos, h2_abs, hfac_abs, abs_of_pos hgj_pos]
  rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr j.factorial_pos) hgj_pos)
    (Nat.cast_pos.mpr j.factorial_pos)]
  calc Real.Gamma ((d : ℝ) / 2) * (|κ| / 2) ^ (2 * j) * (j.factorial : ℝ)
      ≤ Real.Gamma ((j : ℝ) + (d : ℝ) / 2) * (|κ| / 2) ^ (2 * j) * (j.factorial : ℝ) := by gcongr
    _ = (|κ| / 2) ^ (2 * j) * ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2)) := by ring

private lemma summable_radialBessel_majorant (κ R : ℝ) (k : ℕ) :
    Summable fun j : ℕ ↦ ((2 * j : ℝ) ^ k * (|κ| / 2) ^ (2 * j) * R ^ (2 * j)) /
      (j.factorial : ℝ) := by
  by_cases hκR : (|κ| / 2) * R = 0
  · refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by simpa using hj
    rw [mul_assoc, ← mul_pow, hκR, zero_pow (by omega), mul_zero, zero_div]
  · refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    have htend :
        Tendsto (fun j : ℕ ↦
          (((j + 1 : ℝ) / (j : ℝ)) ^ k) * (((|κ| / 2) * R) ^ 2 / (j + 1 : ℝ)))
          atTop (𝓝 (1 ^ k * 0)) := by
      refine Tendsto.mul ?_ (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine (h1.pow k).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      congr 1
      field_simp [hj_pos.ne']
    rw [one_pow, mul_zero] at htend
    filter_upwards [eventually_ge_atTop 1,
      htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj hlt
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hj1_pos : (0 : ℝ) < j + 1 := by linarith
    have hu_nn :
        0 ≤ ((2 * j : ℝ) ^ k * (|κ| / 2) ^ (2 * j) * R ^ (2 * j)) / (j.factorial : ℝ) := by
      have hpow_r : 0 ≤ R ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg R) _
      exact div_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) _)
        (pow_nonneg (div_nonneg (abs_nonneg _) zero_le_two) _)) hpow_r) (Nat.cast_nonneg _)
    have hu1_nn :
        0 ≤ ((2 * (j + 1 : ℕ) : ℝ) ^ k * (|κ| / 2) ^ (2 * (j + 1)) * R ^ (2 * (j + 1))) /
          ((j + 1).factorial : ℝ) := by
      have hpow_r : 0 ≤ R ^ (2 * (j + 1)) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg R) _
      exact div_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) _)
        (pow_nonneg (div_nonneg (abs_nonneg _) zero_le_two) _)) hpow_r) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hu1_nn, Real.norm_of_nonneg hu_nn]
    have hfac : (((j + 1).factorial : ℕ) : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h2j1 : (2 * (j + 1 : ℕ) : ℝ) = ((j + 1 : ℝ) / (j : ℝ)) * (2 * (j : ℝ)) := by
      push_cast; field_simp [hj_pos.ne']
    have hratio :
        (((2 * (j + 1 : ℕ) : ℝ) ^ k * (|κ| / 2) ^ (2 * (j + 1)) * R ^ (2 * (j + 1))) /
          ((j + 1).factorial : ℝ)) =
        (((j + 1 : ℝ) / (j : ℝ)) ^ k * (((|κ| / 2) * R) ^ 2 / (j + 1 : ℝ))) *
          (((2 * j : ℝ) ^ k * (|κ| / 2) ^ (2 * j) * R ^ (2 * j)) / (j.factorial : ℝ)) := by
      rw [hfac, h2j1, mul_pow, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, pow_add]
      field_simp [hj_pos.ne', hj1_pos.ne', (Nat.cast_pos.mpr j.factorial_pos).ne']
    rw [hratio]
    exact mul_le_mul_of_nonneg_right hlt.le hu_nn

private lemma radialBesselSeries_zero (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) :
    radialBesselSeries d κ 0 = 1 := by
  rw [radialBesselSeries, tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow (by omega : 2 * j ≠ 0)])]
  simp only [mul_zero, pow_zero, mul_one, radialBesselCoeff, Nat.cast_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one, one_mul]
  exact div_self (Real.Gamma_pos_of_pos (by positivity)).ne'

private lemma hasDerivAt_radialBesselSeries {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) {R r : ℝ}
    (hR : 0 < R) (hr : r ∈ Ioo (-R) R) :
    HasDerivAt (radialBesselSeries d κ)
      (∑' j : ℕ, radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * r ^ (2 * j + 1)) r := by
  let g : ℕ → ℝ → ℝ := fun j t ↦ radialBesselCoeff d κ j * t ^ (2 * j)
  let g' : ℕ → ℝ → ℝ := fun j t ↦
    if j = 0 then 0 else radialBesselCoeff d κ j * (2 * (j : ℝ)) * t ^ (2 * j - 1)
  let u : ℕ → ℝ := fun j ↦ ((2 * j : ℝ) ^ 1 * (|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) /
    (j.factorial : ℝ)
  have hR1 : 1 ≤ max R 1 := le_max_right R 1
  have hd_term : ∀ j y, y ∈ Ioo (-R) R → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa [g, g'] using hasDerivAt_const y (radialBesselCoeff d κ 0)
    · have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * j)) ((2 * (j : ℝ)) * y ^ (2 * j - 1)) y := by
        convert hasDerivAt_pow (2 * j) y using 2; push_cast; ring
      simpa [g, g', hj.ne', mul_assoc] using hp.const_mul (radialBesselCoeff d κ j)
  have hbnd : ∀ j y, y ∈ Ioo (-R) R → ‖g' j y‖ ≤ u j := by
    intro j y hy
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [g', u]
    · have hy_le : |y| ≤ max R 1 := (abs_lt.mpr hy).le.trans (le_max_left R 1)
      have hpow_le : |y| ^ (2 * j - 1) ≤ (max R 1) ^ (2 * j) :=
        (pow_le_pow_left₀ (abs_nonneg _) hy_le _).trans (pow_le_pow_right₀ hR1 (by omega))
      simp only [g', hj.ne', ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow, pow_one, u,
        abs_of_pos (by positivity : 0 < 2 * (j : ℝ))]
      calc |radialBesselCoeff d κ j| * (2 * (j : ℝ)) * |y| ^ (2 * j - 1)
          ≤ ((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) * (2 * (j : ℝ)) * (max R 1) ^ (2 * j) := by
            gcongr; exact radialBesselCoeff_bound hd κ j
        _ = ((2 * (j : ℝ)) * (|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) / (j.factorial : ℝ) := by
            ring
  have hg0_sum : Summable fun j : ℕ ↦ g j 0 :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      have hj0 : j ≠ 0 := by simpa using hj
      simp [g, zero_pow (by omega : 2 * j ≠ 0)]
  have hsum : HasDerivAt (fun t ↦ ∑' j : ℕ, g j t) (∑' j : ℕ, g' j r) r :=
    hasDerivAt_tsum_of_isPreconnected (summable_radialBessel_majorant κ (max R 1) 1)
      isOpen_Ioo (convex_Ioo (-R) R).isPreconnected hd_term hbnd
      ⟨neg_lt_zero.mpr hR, hR⟩ hg0_sum hr
  have hg'_sum : Summable fun j : ℕ ↦ g' j r :=
    Summable.of_norm_bounded (summable_radialBessel_majorant κ (max R 1) 1)
      (fun j ↦ hbnd j r hr)
  have hshift : (∑' j : ℕ, g' j r) =
      ∑' j : ℕ, radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * r ^ (2 * j + 1) := by
    rw [hg'_sum.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      show ∀ j : ℕ, 2 * (j + 1) - 1 = 2 * j + 1 by intro j; omega]
    congr 1; funext j; push_cast; ring
  rwa [hshift] at hsum

private lemma radialBesselCoeff_deriv2_norm_le {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) {R y : ℝ}
    (hy : |y| ≤ max R 1) (j : ℕ) :
    ‖radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) *
        (2 * (j : ℝ) + 1) * y ^ (2 * j)‖ ≤
      ((2 * (j + 1 : ℕ) : ℝ) ^ 2 * (|κ| / 2) ^ (2 * (j + 1)) * (max R 1) ^ (2 * (j + 1))) /
        ((j + 1).factorial : ℝ) := by
  have hR1 : 1 ≤ max R 1 := le_max_right R 1
  have hpow_le : |y| ^ (2 * j) ≤ (max R 1) ^ (2 * (j + 1)) :=
    (pow_le_pow_left₀ (abs_nonneg _) hy _).trans (pow_le_pow_right₀ hR1 (by omega))
  have hsq_le : (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) ≤ (2 * (j + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith
  simp only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (by positivity : 0 < 2 * (j + 1 : ℝ)),
    abs_of_pos (by positivity : 0 < 2 * (j : ℝ) + 1)]
  calc |radialBesselCoeff d κ (j + 1)| * (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) * |y| ^ (2 * j)
      ≤ ((|κ| / 2) ^ (2 * (j + 1)) / ((j + 1).factorial : ℝ)) *
          (2 * (j + 1 : ℕ) : ℝ) ^ 2 * (max R 1) ^ (2 * (j + 1)) := by
        rw [mul_assoc (|radialBesselCoeff d κ (j + 1)|)]; gcongr
        exact radialBesselCoeff_bound hd κ (j + 1)
    _ = ((2 * (j + 1 : ℕ) : ℝ) ^ 2 * (|κ| / 2) ^ (2 * (j + 1)) * (max R 1) ^ (2 * (j + 1))) /
          ((j + 1).factorial : ℝ) := by ring

private lemma hasDerivAt_deriv_radialBesselSeries {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) {R r : ℝ}
    (hR : 0 < R) (hr : r ∈ Ioo (-R) R) :
    HasDerivAt (deriv (radialBesselSeries d κ))
      (∑' j : ℕ, radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) *
        (2 * (j : ℝ) + 1) * r ^ (2 * j)) r := by
  have hev : deriv (radialBesselSeries d κ) =ᶠ[𝓝 r]
      fun t ↦ ∑' j : ℕ, radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * t ^ (2 * j + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact (hasDerivAt_radialBesselSeries hd κ hR ht).deriv
  let g : ℕ → ℝ → ℝ := fun j t ↦
    radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * t ^ (2 * j + 1)
  let g' : ℕ → ℝ → ℝ := fun j t ↦
    radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) * t ^ (2 * j)
  let u : ℕ → ℝ := fun j ↦
    ((2 * (j + 1 : ℕ) : ℝ) ^ 2 * (|κ| / 2) ^ (2 * (j + 1)) * (max R 1) ^ (2 * (j + 1))) /
      ((j + 1).factorial : ℝ)
  have hd_term : ∀ j y, y ∈ Ioo (-R) R → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * j + 1)) ((2 * (j : ℝ) + 1) * y ^ (2 * j)) y := by
      convert hasDerivAt_pow (2 * j + 1) y using 2
      · push_cast; ring
      · rw [Nat.add_sub_cancel]
    simpa [g, g', mul_assoc] using hp.const_mul (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)))
  have hbnd : ∀ j y, y ∈ Ioo (-R) R → ‖g' j y‖ ≤ u j := fun j y hy ↦
    radialBesselCoeff_deriv2_norm_le hd κ ((abs_lt.mpr hy).le.trans (le_max_left R 1)) j
  have hu_sum : Summable u :=
    (summable_radialBessel_majorant κ (max R 1) 2).comp_injective (add_left_injective 1)
  have hg0_sum : Summable fun j : ℕ ↦ g j 0 :=
    summable_of_ne_finset_zero (s := ∅) fun j _ ↦ by
      simp [g, zero_pow (Nat.succ_ne_zero _)]
  have hsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected hd_term hbnd
    ⟨neg_lt_zero.mpr hR, hR⟩ hg0_sum hr
  exact hsum.congr_of_eventuallyEq hev

private lemma radialBesselSeries_ode {d : ℕ} (hd : 2 ≤ d) (κ : ℝ) {R r : ℝ}
    (hR : 0 < R) (hr : r ∈ Ioo (-R) R) :
    r * deriv (deriv (radialBesselSeries d κ)) r +
      ((d - 1 : ℕ) : ℝ) * deriv (radialBesselSeries d κ) r +
      κ ^ 2 * r * radialBesselSeries d κ r = 0 := by
  rw [(hasDerivAt_deriv_radialBesselSeries hd κ hR hr).deriv,
    (hasDerivAt_radialBesselSeries hd κ hR hr).deriv, radialBesselSeries]
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hr_le : |r| ≤ max R 1 := (abs_lt.mpr hr).le.trans (le_max_left R 1)
  have hsum1 : Summable fun j : ℕ ↦
      r * (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) *
        (2 * (j : ℝ) + 1) * r ^ (2 * j)) := by
    refine Summable.mul_left r (Summable.of_norm_bounded
      ((summable_radialBessel_majorant κ (max R 1) 2).comp_injective (add_left_injective 1))
      fun j ↦ radialBesselCoeff_deriv2_norm_le hd κ hr_le j)
  have hsum2 : Summable fun j : ℕ ↦
      ((d - 1 : ℕ) : ℝ) *
        (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * r ^ (2 * j + 1)) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded
      ((summable_radialBessel_majorant κ (max R 1) 1).comp_injective (add_left_injective 1))
      fun j ↦ ?_)
    have hpow_le : |r| ^ (2 * j + 1) ≤ (max R 1) ^ (2 * (j + 1)) :=
      (pow_le_pow_left₀ (abs_nonneg _) hr_le _).trans
        (pow_le_pow_right₀ (le_max_right R 1) (by omega))
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, pow_one,
      abs_of_pos (by positivity : 0 < 2 * (j + 1 : ℝ))]
    calc |radialBesselCoeff d κ (j + 1)| * (2 * (j + 1 : ℝ)) * |r| ^ (2 * j + 1)
        ≤ ((|κ| / 2) ^ (2 * (j + 1)) / ((j + 1).factorial : ℝ)) *
            (2 * (j + 1 : ℕ) : ℝ) * (max R 1) ^ (2 * (j + 1)) := by
          gcongr
          · exact radialBesselCoeff_bound hd κ (j + 1)
          · push_cast; rfl
      _ = ((2 * (j + 1 : ℕ) : ℝ) * (|κ| / 2) ^ (2 * (j + 1)) * (max R 1) ^ (2 * (j + 1))) /
            ((j + 1).factorial : ℝ) := by ring
  have hsum3 : Summable fun j : ℕ ↦ κ ^ 2 * r * (radialBesselCoeff d κ j * r ^ (2 * j)) := by
    refine Summable.mul_left (κ ^ 2 * r)
      (Summable.of_norm_bounded (summable_radialBessel_majorant κ (max R 1) 0) fun j ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, pow_zero, one_mul]
    calc |radialBesselCoeff d κ j| * |r| ^ (2 * j)
        ≤ ((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) * (max R 1) ^ (2 * j) := by
          gcongr; exact radialBesselCoeff_bound hd κ j
      _ = ((|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) / (j.factorial : ℝ) := by ring
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add hsum1 hsum2, ← Summable.tsum_add (hsum1.add hsum2) hsum3]
  have hterm0 : ∀ j : ℕ,
      r * (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) *
        (2 * (j : ℝ) + 1) * r ^ (2 * j)) +
      ((d - 1 : ℕ) : ℝ) *
        (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * r ^ (2 * j + 1)) +
      κ ^ 2 * r * (radialBesselCoeff d κ j * r ^ (2 * j)) = 0 := by
    intro j
    have hj1_ne : (j + 1 : ℝ) ≠ 0 := by positivity
    have hjd_pos : 0 < (j : ℝ) + (d : ℝ) / 2 := by positivity
    have hfac : (((j + 1).factorial : ℕ) : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hgam : Real.Gamma (((j + 1 : ℕ) : ℝ) + (d : ℝ) / 2) =
        ((j : ℝ) + (d : ℝ) / 2) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2) := by
      have heq : (((j + 1 : ℕ) : ℝ) + (d : ℝ) / 2) = ((j : ℝ) + (d : ℝ) / 2) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one hjd_pos.ne']
    have hcoeff_rel : radialBesselCoeff d κ (j + 1) * (4 * (j + 1 : ℝ) * ((j : ℝ) + (d : ℝ) / 2)) =
        -κ ^ 2 * radialBesselCoeff d κ j := by
      simp only [radialBesselCoeff, hfac, hgam, show 2 * (j + 1) = 2 * j + 2 by omega, pow_succ]
      field_simp [hj1_ne, hjd_pos.ne', (Nat.cast_pos.mpr j.factorial_pos).ne',
        (Real.Gamma_pos_of_pos hjd_pos).ne']
      ring
    have hpow : r ^ (2 * j + 1) = r * r ^ (2 * j) := by rw [pow_succ]; ring
    calc r * (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) * r ^ (2 * j)) +
          ((d - 1 : ℕ) : ℝ) *
            (radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) * r ^ (2 * j + 1)) +
          κ ^ 2 * r * (radialBesselCoeff d κ j * r ^ (2 * j))
        = (radialBesselCoeff d κ (j + 1) * (4 * (j + 1 : ℝ) * ((j : ℝ) + (d : ℝ) / 2)) +
            κ ^ 2 * radialBesselCoeff d κ j) * r * r ^ (2 * j) := by rw [hd_sub, hpow]; ring
      _ = 0 := by rw [hcoeff_rel]; ring
  simp_rw [hterm0]
  exact tsum_zero

/-- Energy-method uniqueness for the radial Bessel ODE on `[0, R)`: any `C²` solution `y` on
`(-R, R)` with `y(0) = 0` and `y'(0) = 0` vanishes identically on `[0, R)`. -/
private lemma radialBesselODE_eq_zero {d : ℕ} (_hd : 2 ≤ d) (κ : ℝ) {R : ℝ} (hR : 0 < R)
    {y : ℝ → ℂ} (hy : ContDiffOn ℝ 2 y (Ioo (-R) R))
    (hy0 : y 0 = 0) (hdy0 : deriv y 0 = 0)
    (hode : ∀ r ∈ Ioo (-R) R,
      (r : ℂ) * deriv (deriv y) r + ((d - 1 : ℕ) : ℂ) * deriv y r +
        (κ : ℂ) ^ 2 * (r : ℂ) * y r = 0) :
    ∀ r ∈ Ico (0 : ℝ) R, y r = 0 := by
  let E : ℝ → ℝ := fun r ↦ ‖deriv y r‖ ^ 2 + κ ^ 2 * ‖y r‖ ^ 2
  have hE0 : E 0 = 0 := by simp [E, hy0, hdy0]
  have hy_cd : ∀ r ∈ Ioo (-R) R, ContDiffAt ℝ 2 y r := fun r hr ↦
    hy.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hE_deriv : ∀ r ∈ Ioo (0 : ℝ) R,
      HasDerivAt E (-2 * (((d - 1 : ℕ) : ℝ) / r) * ‖deriv y r‖ ^ 2) r := by
    intro r hr
    have hrIoo : r ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans hr.1, hr.2⟩
    have hyr := hy_cd r hrIoo
    have hd1 : HasDerivAt y (deriv y r) r := (hyr.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (deriv y) (deriv (deriv y) r) r :=
      ((hyr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.clm_apply
        (differentiableAt_const (1 : ℝ))).hasDerivAt
    have hnorm_sq : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' r →
        HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * (f' * star (f r)).re) r := by
      intro f f' hf
      have hre : HasDerivAt (fun t ↦ (f t).re) f'.re r :=
        (Complex.reCLM.hasFDerivAt.comp r hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      have him : HasDerivAt (fun t ↦ (f t).im) f'.im r :=
        (Complex.imCLM.hasFDerivAt.comp r hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      have heq : (fun t ↦ ‖f t‖ ^ 2) = fun t ↦ (f t).re ^ 2 + (f t).im ^ 2 :=
        funext fun t ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hre_ofReal : ∀ (c : ℝ) (z w : ℂ), (((c : ℂ) * z) * w).re = c * (z * w).re := by
      intro c z w
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    refine ((hnorm_sq hd2).add ((hnorm_sq hd1).const_mul (κ ^ 2))).congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hode_r := hode r hrIoo
    have hd2_eq : deriv (deriv y) r + (κ : ℂ) ^ 2 * y r =
        -((((d - 1 : ℕ) : ℝ) / r : ℝ) : ℂ) * deriv y r := by
      push_cast
      apply mul_left_cancel₀ hr_ne
      calc (r : ℂ) * (deriv (deriv y) r + (κ : ℂ) ^ 2 * y r)
          = (r : ℂ) * deriv (deriv y) r + (κ : ℂ) ^ 2 * (r : ℂ) * y r := by ring
        _ = -((d - 1 : ℕ) : ℂ) * deriv y r := by linear_combination hode_r
        _ = (r : ℂ) * (-(((d - 1 : ℕ) : ℂ) / (r : ℂ)) * deriv y r) := by field_simp [hr_ne]
    have hsymm : (deriv y r * star (y r)).re = (y r * star (deriv y r)).re := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hre_comb :
        2 * (deriv (deriv y) r * star (deriv y r)).re + κ ^ 2 * (2 * (deriv y r * star (y r)).re) =
        2 * ((deriv (deriv y) r + (κ : ℂ) ^ 2 * y r) * star (deriv y r)).re := by
      have h2 : κ ^ 2 * (2 * (deriv y r * star (y r)).re) =
          2 * (κ ^ 2 * (y r * star (deriv y r)).re) := by rw [hsymm]; ring
      rw [h2, ← hre_ofReal (κ ^ 2) (y r) (star (deriv y r))]
      have hκ : ((κ ^ 2 : ℝ) : ℂ) = (κ : ℂ) ^ 2 := Complex.ofReal_pow κ 2
      rw [hκ, add_mul, Complex.add_re]
      ring
    have hzz : (deriv y r * star (deriv y r)).re = ‖deriv y r‖ ^ 2 := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hre_comb, hd2_eq, neg_mul, neg_mul, Complex.neg_re, hre_ofReal, hzz]
    ring
  have hsub_ico : Ico (0 : ℝ) R ⊆ Ioo (-R) R := fun r hr ↦
    ⟨(neg_lt_zero.mpr hR).trans_le hr.1, hr.2⟩
  have hE_cont : ContinuousOn E (Ico 0 R) := by
    have hy1 : ContinuousOn (deriv y) (Ioo (-R) R) :=
      (hy.fderiv_of_isOpen isOpen_Ioo (m := 1) le_rfl).continuousOn.clm_apply
        continuousOn_const
    exact ((hy1.mono hsub_ico).norm.pow 2).add
      (continuousOn_const.mul ((hy.continuousOn.mono hsub_ico).norm.pow 2))
  have hanti : AntitoneOn E (Ico 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R) hE_cont
      (fun r hr ↦
        (hE_deriv r (by simpa [interior_Ico] using hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr' : r ∈ Ioo (0 : ℝ) R := by simpa [interior_Ico] using hr
    rw [(hE_deriv r hr').deriv]
    have hnonneg : 0 ≤ (((d - 1 : ℕ) : ℝ) / r) * ‖deriv y r‖ ^ 2 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hr'.1.le) (sq_nonneg _)
    linarith
  have hdy_zero : ∀ r ∈ Ico (0 : ℝ) R, deriv y r = 0 := by
    intro r hr
    have hle : E r ≤ E 0 := hanti ⟨le_rfl, hR⟩ hr hr.1
    rw [hE0] at hle
    have hnn1 : 0 ≤ ‖deriv y r‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ κ ^ 2 * ‖y r‖ ^ 2 := by positivity
    have hnorm0 : ‖deriv y r‖ ^ 2 = 0 := by dsimp only [E] at hle; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hcomp_zero : ∀ (L : ℂ →L[ℝ] ℝ) (r : ℝ), r ∈ Ico (0 : ℝ) R → L (y r) = 0 := by
    intro L r hr
    have hyd : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ y t := fun t ht ↦
      (hy_cd t ⟨(neg_lt_zero.mpr hR).trans ht.1, ht.2⟩).differentiableAt
        (show (2 : WithTop ℕ∞) ≠ 0 by simp)
    have hL_anti : AntitoneOn (fun t ↦ L (y t)) (Ico 0 R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R)
        (L.continuous.comp_continuousOn (hy.continuousOn.mono hsub_ico))
        (fun t ht ↦ (L.hasFDerivAt.comp t (hyd t (by simpa [interior_Ico] using ht)).hasFDerivAt
          ).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' : t ∈ Ioo (0 : ℝ) R := by simpa [interior_Ico] using ht
      have hdL : HasDerivAt (fun s ↦ L (y s)) (L (deriv y t)) t :=
        (L.hasFDerivAt.comp t (hyd t ht').hasFDerivAt).hasDerivAt
      rw [hdL.deriv, hdy_zero t (interior_subset ht), map_zero]
    have hneg_anti : AntitoneOn (fun t ↦ -(L (y t))) (Ico 0 R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R)
        (L.continuous.comp_continuousOn (hy.continuousOn.mono hsub_ico)).neg
        (fun t ht ↦ ((L.hasFDerivAt.comp t (hyd t (by simpa [interior_Ico] using ht)).hasFDerivAt
          ).neg).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht' : t ∈ Ioo (0 : ℝ) R := by simpa [interior_Ico] using ht
      have hdL : HasDerivAt (fun s ↦ -(L (y s))) (-(L (deriv y t))) t :=
        ((L.hasFDerivAt.comp t (hyd t ht').hasFDerivAt).neg).hasDerivAt
      rw [hdL.deriv, hdy_zero t (interior_subset ht), map_zero, neg_zero]
    have hle1 : L (y r) ≤ L (y 0) := hL_anti ⟨le_rfl, hR⟩ hr hr.1
    have hle2 : -(L (y r)) ≤ -(L (y 0)) := hneg_anti ⟨le_rfl, hR⟩ hr hr.1
    rw [hy0, map_zero] at hle1 hle2
    linarith
  intro r hr
  exact Complex.ext (hcomp_zero Complex.reCLM r hr) (hcomp_zero Complex.imCLM r hr)

private lemma exists_global_extension_closedBall {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ U) :
    ∃ (w' : EuclideanSpace ℝ (Fin d) → ℂ) (R' : ℝ),
      R < R' ∧ Metric.closedBall x₀ R' ⊆ U ∧
      (∀ w : EuclideanSpace ℝ (Fin d) → ℂ, ContDiffOn ℝ 2 w U →
        ContDiff ℝ 2 (fun y ↦ by classical exact if y ∈ U then (w' y) * w y else 0) ∧
        ∀ y ∈ Metric.closedBall x₀ R,
          (by classical exact if y ∈ U then (w' y) * w y else 0) = w y) := by
  classical
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall x₀ R).exists_thickening_subset_open hU hsub
  let R' : ℝ := R + δ / 2
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hcbR' : Metric.closedBall x₀ R' ⊆ U := by
    refine Subset.trans ?_ hthick
    intro y hy
    rw [mem_closedBall] at hy
    dsimp only [R'] at hy
    rw [Metric.mem_thickening_iff]
    by_cases hyR : dist y x₀ ≤ R
    · exact ⟨y, mem_closedBall.mpr hyR, by simpa using hδ⟩
    · push Not at hyR
      let z : EuclideanSpace ℝ (Fin d) := x₀ + (R / dist y x₀) • (y - x₀)
      refine ⟨z, ?_, ?_⟩
      · dsimp only [z]
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR (hR.trans hyR)), ← dist_eq_norm,
          div_mul_cancel₀ _ (hR.trans hyR).ne']
      · have hyz : y - z = (1 - R / dist y x₀) • (y - x₀) := by
          simp only [z, sub_smul, one_smul]; abel
        have hpos : 0 < 1 - R / dist y x₀ := sub_pos.mpr ((div_lt_one (hR.trans hyR)).mpr hyR)
        rw [dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
          sub_mul, one_mul, div_mul_cancel₀ _ (hR.trans hyR).ne']
        linarith
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    (Metric.isOpen_ball : IsOpen (Metric.ball x₀ R')).isClosed_compl
    Metric.isClosed_closedBall
    (disjoint_compl_left_iff_subset.mpr (Metric.closedBall_subset_ball hRR')) (n := (⊤ : ℕ∞))
  refine ⟨fun y ↦ (χ y : ℂ), R', hRR', hcbR', fun w hw ↦ ⟨?_, ?_⟩⟩
  · refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall x₀ R'
    · have hyU : y ∈ U := hcbR' hy
      have hev : (fun z ↦ if z ∈ U then (χ z : ℂ) * w z else 0) =ᶠ[𝓝 y]
          fun z ↦ (χ z : ℂ) * w z := by
        filter_upwards [hU.mem_nhds hyU] with z hz; simp [hz]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact ((Complex.ofRealCLM.contDiff.comp χ.contMDiff.contDiff).of_le
        (by norm_num)).contDiffAt.mul (hw.contDiffAt (hU.mem_nhds hyU))
    · have hev : (fun z ↦ if z ∈ U then (χ z : ℂ) * w z else 0) =ᶠ[𝓝 y] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hnotball : z ∈ (Metric.ball x₀ R')ᶜ := fun hb ↦ hz (Metric.ball_subset_closedBall hb)
        simp [hχ0.self_of_nhdsSet z hnotball]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · intro y hy
    have hyU : y ∈ U := hsub hy
    have hχy : χ y = 1 := hχ1.self_of_nhdsSet y hy
    dsimp only
    rw [ite_eq_left hyU, hχy, Complex.ofReal_one, one_mul]

/-- **Helmholtz spherical mean-value identity on Euclidean balls** (`BB16.tex`, Eq. (12)):
for `d ≥ 2`, `R > 0`, and any homogeneous Helmholtz solution `w` (`Δw + κ² w = 0`) on an open
neighborhood `U` of `closedBall x₀ R`,
`|B_R(x₀)|⁻¹ ∫_{B_R(x₀)} w(x) dx = Λ_{d/2}(κ R) w(x₀)`. -/
theorem helmholtz_ball_mean_value {d : ℕ} (hd : 2 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ U)
    {w : EuclideanSpace ℝ (Fin d) → ℂ} {κ : ℝ}
    (hw : IsHelmholtzHomogeneous U κ w) :
    (MeasureTheory.volume.real (Metric.ball x₀ R))⁻¹ •
        ∫ x in Metric.ball x₀ R, w x =
      (helmholtzMeanValueFactor d (κ * R) : ℂ) * w x₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hw_cd, hw_pde⟩ := (isHelmholtzHomogeneous_iff _ _ _).mp hw
  obtain ⟨w', _, _, _, hext⟩ := exists_global_extension_closedBall hU hR hsub
  let w_ext : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ by
    classical exact if y ∈ U then w' y * w y else 0
  obtain ⟨hw_ext_cd, hw_ext_eq⟩ := hext w hw_cd
  have hball_eq : ∀ y ∈ Metric.ball x₀ R, w_ext y = w y := fun y hy ↦
    hw_ext_eq y (Metric.ball_subset_closedBall hy)
  have hΔ_ball : ∀ y ∈ Metric.ball x₀ R,
      Laplacian.laplacian w_ext y + (κ : ℂ) ^ 2 * w_ext y = 0 := by
    intro y hy
    have hev : w_ext =ᶠ[𝓝 y] w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact hball_eq z hz
    have hd_ext : DifferentiableAt ℝ (fderiv ℝ w_ext) y :=
      (hw_ext_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hd_w : DifferentiableAt ℝ (fderiv ℝ w) y :=
      ((hw_cd.contDiffAt (hU.mem_nhds (hsub (Metric.ball_subset_closedBall hy)))).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    have hΔeq : Laplacian.laplacian w_ext y = Laplacian.laplacian w y := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _) hd_ext,
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _) hd_w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun z ↦ fderiv ℝ w_ext z (stdOrthonormalBasis ℝ _ i)) =ᶠ[𝓝 y]
          fun z ↦ fderiv ℝ w z (stdOrthonormalBasis ℝ _ i) :=
        hev.fderiv.mono fun z hz ↦ by dsimp only; rw [hz]
      rw [hev_i.fderiv_eq]
    rw [hΔeq, hball_eq y hy, hw_pde y (hsub (Metric.ball_subset_closedBall hy))]
  let M : ℝ → ℂ := fun r ↦ TauCeti.sphericalMean w_ext r x₀
  let S : ℝ → ℂ := fun r ↦ (radialBesselSeries d κ r : ℂ) * w x₀
  have hM_cd : ContDiff ℝ 2 M :=
    (TauCeti.contDiff_sphericalMean hw_ext_cd).comp (contDiff_id.prodMk (contDiff_const (c := x₀)))
  have hS_d1 : ∀ t ∈ Ioo (-R) R,
      HasDerivAt S (Complex.ofReal (deriv (radialBesselSeries d κ) t) * w x₀) t := fun t ht ↦
    (((Complex.ofRealCLM.hasFDerivAt.comp t
      (hasDerivAt_radialBesselSeries hd κ hR ht).hasFDerivAt).hasDerivAt).mul_const
        (w x₀)).congr_deriv (by simp [(hasDerivAt_radialBesselSeries hd κ hR ht).deriv])
  have hS_d2 : ∀ t ∈ Ioo (-R) R,
      HasDerivAt (deriv S)
        (Complex.ofReal (deriv (deriv (radialBesselSeries d κ)) t) * w x₀) t := by
    intro t ht
    have hev' : deriv S =ᶠ[𝓝 t]
        fun s ↦ Complex.ofReal (deriv (radialBesselSeries d κ) s) * w x₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hS_d1 s hs).deriv
    refine ((((Complex.ofRealCLM.hasFDerivAt.comp t
      (hasDerivAt_deriv_radialBesselSeries hd κ hR ht).hasFDerivAt).hasDerivAt).mul_const
        (w x₀)).congr_deriv
        (by simp [(hasDerivAt_deriv_radialBesselSeries hd κ hR ht).deriv])).congr_of_eventuallyEq
      hev'
  have hS_cd : ContDiffOn ℝ 2 S (Ioo (-R) R) := by
    have hcont2 : ContinuousOn (deriv (deriv S)) (Ioo (-R) R) := by
      have hR1 : 1 ≤ max R 1 := le_max_right R 1
      have hcont_tsum : Continuous (fun t : Ioo (-R) R ↦
          ∑' j : ℕ, radialBesselCoeff d κ (j + 1) * (2 * (j + 1 : ℝ)) *
            (2 * (j : ℝ) + 1) * (t : ℝ) ^ (2 * j)) := by
        refine continuous_tsum
          (fun j : ℕ ↦
            continuous_const.mul ((continuous_pow (2 * j)).comp continuous_subtype_val))
          ((summable_radialBessel_majorant κ (max R 1) 2).comp_injective (add_left_injective 1))
          fun j t ↦ ?_
        have hy_le : |(t : ℝ)| ≤ max R 1 := (abs_lt.mpr t.2).le.trans (le_max_left R 1)
        have hpow_le : |(t : ℝ)| ^ (2 * j) ≤ (max R 1) ^ (2 * (j + 1)) :=
          (pow_le_pow_left₀ (abs_nonneg _) hy_le _).trans (pow_le_pow_right₀ hR1 (by omega))
        have hsq_le : (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) ≤ (2 * (j + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        simp only [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_pos (by positivity : 0 < 2 * (j + 1 : ℝ)),
          abs_of_pos (by positivity : 0 < 2 * (j : ℝ) + 1)]
        calc |radialBesselCoeff d κ (j + 1)| * (2 * (j + 1 : ℝ)) * (2 * (j : ℝ) + 1) *
              |(t : ℝ)| ^ (2 * j)
            ≤ ((|κ| / 2) ^ (2 * (j + 1)) / ((j + 1).factorial : ℝ)) *
                (2 * (j + 1 : ℕ) : ℝ) ^ 2 * (max R 1) ^ (2 * (j + 1)) := by
              rw [mul_assoc (|radialBesselCoeff d κ (j + 1)|)]; gcongr
              exact radialBesselCoeff_bound hd κ (j + 1)
          _ = ((2 * (j + 1 : ℕ) : ℝ) ^ 2 * (|κ| / 2) ^ (2 * (j + 1)) * (max R 1) ^ (2 * (j + 1))) /
                ((j + 1).factorial : ℝ) := by ring
      have hcont_on_series : ContinuousOn (deriv (deriv (radialBesselSeries d κ))) (Ioo (-R) R) :=
        (continuousOn_iff_continuous_domRestrict.mpr hcont_tsum).congr fun t ht ↦
          (hasDerivAt_deriv_radialBesselSeries hd κ hR ht).deriv
      exact (Complex.continuous_ofReal.comp_continuousOn hcont_on_series |>.mul
        continuousOn_const).congr fun t ht ↦ (hS_d2 t ht).deriv
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
      ⟨fun r hr ↦ (hS_d1 r hr).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
      ⟨fun r hr ↦ (hS_d2 r hr).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
        contDiffOn_zero.mpr hcont2⟩
  have hM_eq_S : ∀ r ∈ Ico (0 : ℝ) R, M r = S r := by
    have hdiff_cd : ContDiffOn ℝ 2 (fun r ↦ M r - S r) (Ioo (-R) R) :=
      hM_cd.contDiffOn.sub hS_cd
    have h0 : (M 0 - S 0) = 0 := by
      simp only [M, S, TauCeti.sphericalMean_zero_radius, radialBesselSeries_zero d hd κ,
        Complex.ofReal_one, one_mul]
      dsimp only [w_ext]
      rw [hw_ext_eq x₀ (Metric.mem_closedBall_self hR.le), sub_self]
    have hd0 : deriv (fun r ↦ M r - S r) 0 = 0 := by
      have h0mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
      have hdS0 : deriv S 0 = 0 := by
        rw [(hS_d1 0 h0mem).deriv, (hasDerivAt_radialBesselSeries hd κ hR h0mem).deriv]
        simp
      rw [deriv_fun_sub (hM_cd.differentiable (by norm_num) 0)
          (hS_d1 0 h0mem).differentiableAt,
        TauCeti.deriv_sphericalMean_zero (hM_cd.differentiable (by norm_num) 0), hdS0, sub_self]
    have hode_diff : ∀ r ∈ Ioo (-R) R,
        (r : ℂ) * deriv (deriv (fun s ↦ M s - S s)) r +
          ((d - 1 : ℕ) : ℂ) * deriv (fun s ↦ M s - S s) r +
          (κ : ℂ) ^ 2 * (r : ℂ) * (M r - S r) = 0 := by
      intro r hr
      have hd1_sub : deriv (fun s ↦ M s - S s) r =
          deriv M r - Complex.ofReal (deriv (radialBesselSeries d κ) r) * w x₀ :=
        ((hM_cd.differentiable (by norm_num) r).hasDerivAt.sub (hS_d1 r hr)).deriv
      have hd2_sub : deriv (deriv (fun s ↦ M s - S s)) r =
          deriv (deriv M) r - Complex.ofReal (deriv (deriv (radialBesselSeries d κ)) r) * w x₀ := by
        have hev'' : deriv (fun s ↦ M s - S s) =ᶠ[𝓝 r] fun s ↦ deriv M s - deriv S s := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
          rw [deriv_fun_sub (hM_cd.differentiable (by norm_num) s)
            (hS_d1 s hs).differentiableAt]
        exact (((hM_cd.deriv'.differentiable one_ne_zero r).hasDerivAt.sub
          (hS_d2 r hr)).congr_of_eventuallyEq hev'').deriv
      rw [hd1_sub, hd2_sub]
      have hdarb := TauCeti.smul_deriv_deriv_sphericalMean_add hw_ext_cd x₀ r
      rw [finrank_euclideanSpace_fin] at hdarb
      have hdarb_c : (r : ℂ) * deriv (deriv M) r + ((d - 1 : ℕ) : ℂ) * deriv M r =
          (r : ℂ) * TauCeti.sphericalMean (Laplacian.laplacian w_ext) r x₀ := by
        simpa [Complex.real_smul, M] using hdarb
      have hmean_pde :
          TauCeti.sphericalMean (Laplacian.laplacian w_ext) r x₀ + (κ : ℂ) ^ 2 * M r = 0 := by
        simp only [M, TauCeti.sphericalMean_def]
        have hcongr : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            Laplacian.laplacian w_ext (x₀ + r • (θ : EuclideanSpace ℝ (Fin d)))) =
            fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              -((κ : ℂ) ^ 2 * w_ext (x₀ + r • (θ : EuclideanSpace ℝ (Fin d)))) := by
          funext θ
          have hmem : x₀ + r • (θ : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x₀ R := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              norm_eq_of_mem_sphere θ, mul_one]
            exact abs_lt.mpr hr
          linear_combination hΔ_ball _ hmem
        rw [hcongr, average_fun_neg, average_const_mul]; ring
      have hS_ode := radialBesselSeries_ode hd κ hR hr
      have hS_ode_c :
          Complex.ofReal (r * deriv (deriv (radialBesselSeries d κ)) r +
            ((d - 1 : ℕ) : ℝ) * deriv (radialBesselSeries d κ) r +
            κ ^ 2 * r * radialBesselSeries d κ r) * w x₀ = 0 := by
        rw [hS_ode, Complex.ofReal_zero, zero_mul]
      push_cast at hS_ode_c
      calc (r : ℂ) *
            (deriv (deriv M) r - Complex.ofReal (deriv (deriv (radialBesselSeries d κ)) r) * w x₀) +
            ((d - 1 : ℕ) : ℂ) *
              (deriv M r - Complex.ofReal (deriv (radialBesselSeries d κ) r) * w x₀) +
            (κ : ℂ) ^ 2 * (r : ℂ) * (M r - (radialBesselSeries d κ r : ℂ) * w x₀)
          = ((r : ℂ) * deriv (deriv M) r + ((d - 1 : ℕ) : ℂ) * deriv M r) +
              (κ : ℂ) ^ 2 * (r : ℂ) * M r -
            ((r : ℂ) * Complex.ofReal (deriv (deriv (radialBesselSeries d κ)) r) +
              ((d - 1 : ℕ) : ℂ) * Complex.ofReal (deriv (radialBesselSeries d κ) r) +
              (κ : ℂ) ^ 2 * (r : ℂ) * (radialBesselSeries d κ r : ℂ)) * w x₀ := by ring
        _ = (r : ℂ) * (TauCeti.sphericalMean (Laplacian.laplacian w_ext) r x₀ +
              (κ : ℂ) ^ 2 * M r) - 0 := by
            rw [hdarb_c, hS_ode_c]; ring
        _ = 0 := by rw [hmean_pde, mul_zero, sub_zero]
    exact fun r hr ↦ sub_eq_zero.mp (radialBesselODE_eq_zero hd κ hR hdiff_cd h0 hd0 hode_diff r hr)
  have htrans : ∫ x in Metric.ball x₀ R, w x =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, w_ext (x₀ + y) := by
    rw [← setIntegral_congr_fun measurableSet_ball hball_eq]
    have hpre : (Homeomorph.addLeft x₀) ⁻¹' Metric.ball x₀ R =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by ext y; simp [dist_eq_norm]
    rw [← hpre, ← (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
      (Homeomorph.addLeft x₀).measurableEmbedding w_ext (Metric.ball x₀ R)]
    rfl
  have hint_ball : IntegrableOn (fun y ↦ w_ext (x₀ + y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R)
      (hw_ext_cd.continuous.comp (continuous_const.add continuous_id)).continuousOn).mono_set
      Metric.ball_subset_closedBall
  rw [htrans, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hradial_congr :
      ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) •
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          w_ext (x₀ + r • (θ : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
        (∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * radialBesselSeries d κ r)) • w x₀ := by
    have hstep :
        ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) •
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            w_ext (x₀ + r • (θ : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere =
        ∫ r in Ioo (0 : ℝ) R,
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
            (r ^ (d - 1) * radialBesselSeries d κ r)) • w x₀ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hsp : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          w_ext (x₀ + r • (θ : EuclideanSpace ℝ (Fin d))) ∂volume.toSphere =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ • M r := by
        dsimp only [M]
        rw [TauCeti.sphericalMean_eq_integral, smul_smul,
          mul_inv_cancel₀ (by
            have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
              ⟨(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere_ne_zero⟩
            exact measureReal_univ_ne_zero), one_smul]
      rw [hsp, hM_eq_S r ⟨hr.1.le, hr.2⟩]
      simp only [S, Complex.real_smul, Complex.ofReal_mul]; ring
    rw [hstep, integral_smul_const, integral_const_mul]
  have hseries_int :
      ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * radialBesselSeries d κ r =
        (R ^ d / (d : ℝ)) * helmholtzMeanValueFactor d (κ * R) := by
    have hcongr :
        ∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * radialBesselSeries d κ r =
        ∫ r in Ioo (0 : ℝ) R, ∑' j : ℕ, radialBesselCoeff d κ j * r ^ (2 * j + d - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [radialBesselSeries, ← tsum_mul_left]
      congr 1; funext j
      have hpow : r ^ (d - 1) * r ^ (2 * j) = r ^ (2 * j + d - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [← mul_assoc, mul_comm (r ^ (d - 1)), mul_assoc, hpow]
    have hdom : (∑' j : ℕ,
        ∫⁻ r in Ioo (0 : ℝ) R, ‖radialBesselCoeff d κ j * r ^ (2 * j + d - 1)‖ₑ) ≠ ⊤ := by
      have hle : (∑' j : ℕ,
          ∫⁻ r in Ioo (0 : ℝ) R, ‖radialBesselCoeff d κ j * r ^ (2 * j + d - 1)‖ₑ) ≤
          ∑' j : ℕ, ENNReal.ofReal ((max R 1) ^ d *
            ((|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) / (j.factorial : ℝ)) := by
        refine tsum_le_tsum fun j ↦ ?_
        have hR1 : 1 ≤ max R 1 := le_max_right R 1
        calc ∫⁻ r in Ioo (0 : ℝ) R, ‖radialBesselCoeff d κ j * r ^ (2 * j + d - 1)‖ₑ
            ≤ ∫⁻ _ in Ioo (0 : ℝ) R, ENNReal.ofReal
                (((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) * (max R 1) ^ (2 * j + d - 1)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1]
              exact mul_le_mul (radialBesselCoeff_bound hd κ j)
                (pow_le_pow_left₀ hr.1.le (hr.2.le.trans (le_max_left R 1)) _)
                (pow_nonneg hr.1.le _) (by positivity)
          _ = ENNReal.ofReal (((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) *
                (max R 1) ^ (2 * j + d - 1)) * volume (Ioo (0 : ℝ) R) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal ((max R 1) ^ d *
                ((|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) / (j.factorial : ℝ)) := by
              rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hp : (max R 1) ^ (2 * j + d - 1) * R ≤ (max R 1) ^ (2 * j + d) := by
                calc (max R 1) ^ (2 * j + d - 1) * R
                    ≤ (max R 1) ^ (2 * j + d - 1) * max R 1 := by gcongr; exact le_max_left R 1
                  _ = (max R 1) ^ (2 * j + d) := by rw [← pow_succ]; congr 1; omega
              calc ((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) * (max R 1) ^ (2 * j + d - 1) * R
                  ≤ ((|κ| / 2) ^ (2 * j) / (j.factorial : ℝ)) * (max R 1) ^ (2 * j + d) := by
                    rw [mul_assoc]; gcongr
                _ = (max R 1) ^ d * ((|κ| / 2) ^ (2 * j) * (max R 1) ^ (2 * j)) /
                      (j.factorial : ℝ) := by rw [pow_add]; ring
      refine ne_top_of_le_ne_top ?_ hle
      have hsum_maj := (summable_radialBessel_majorant κ (max R 1) 0).mul_left ((max R 1) ^ d)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (by convert hsum_maj using 2 with j; simp [mul_div_assoc])]
      exact ENNReal.ofReal_ne_top
    rw [hcongr, integral_tsum (f := fun j r ↦ radialBesselCoeff d κ j * r ^ (2 * j + d - 1))
      (fun _ ↦ (continuous_const.mul (continuous_pow _)).aestronglyMeasurable) hdom]
    have hterm_int : ∀ j : ℕ,
        (∫ r in Ioo (0 : ℝ) R, radialBesselCoeff d κ j * r ^ (2 * j + d - 1)) =
        (R ^ d / (d : ℝ)) * (Real.Gamma ((d : ℝ) / 2 + 1) *
          ((-1 : ℝ) ^ j * (κ * R / 2) ^ (2 * j) /
            ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1)))) := by
      intro j
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le, integral_pow,
        zero_pow (by omega : 2 * j + d - 1 + 1 ≠ 0), sub_zero,
        show 2 * j + d - 1 + 1 = 2 * j + d by omega]
      have hcast : ((2 * j + d - 1 : ℕ) : ℝ) = 2 * (j : ℝ) + (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
      rw [hcast]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hjd_pos : 0 < (j : ℝ) + (d : ℝ) / 2 := by positivity
      have h2jd_ne : 2 * (j : ℝ) + (d : ℝ) ≠ 0 := by positivity
      have hd2_pos : 0 < (d : ℝ) / 2 := by positivity
      have hgam1 : Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1) =
          ((j : ℝ) + (d : ℝ) / 2) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2) :=
        Real.Gamma_add_one hjd_pos.ne'
      have hgam2 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
        Real.Gamma_add_one hd2_pos.ne'
      simp only [radialBesselCoeff, hgam1, hgam2, pow_add, mul_pow, div_pow]
      field_simp [hd_ne, hjd_pos.ne', h2jd_ne, hd2_pos.ne', (Nat.cast_pos.mpr j.factorial_pos).ne',
        (Real.Gamma_pos_of_pos hjd_pos).ne', (Real.Gamma_pos_of_pos hd2_pos).ne']
      ring
    simp_rw [hterm_int, tsum_mul_left, helmholtzMeanValueFactor_def]
  rw [hradial_congr, hseries_int]
  have hvol_rel :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ * (R ^ d / (d : ℝ)) =
      MeasureTheory.volume.real (Metric.ball x₀ R) := by
    have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := R)
    rw [finrank_euclideanSpace_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, integral_pow,
      zero_pow (by omega : d - 1 + 1 ≠ 0), sub_zero, show d - 1 + 1 = d by omega,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h1
    norm_num at h1
    simp only [Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin] at h1 ⊢
    rw [mul_comm, h1]
    simp only [Measure.real_def, Measure.addHaar_ball_center]
  have hvol_ne : MeasureTheory.volume.real (Metric.ball x₀ R) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(Metric.measure_ball_pos volume x₀ hR).ne', measure_ball_lt_top.ne⟩
  rw [← mul_assoc (volume.toSphere.real univ), hvol_rel, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hvol_ne, one_mul, Complex.real_smul]

end MeanValueTheorem

/-! ### 4. Equivalence of Disjoint-Ball Inclusions and Point Sources (Lemma 2.1) -/

section DisjointBallsLemma

/-- **Lemma 2.1 (`BB16.tex`, `lem:discs`)**:
for a disjoint union of `n` open balls `D = ⋃_{k=1}^n B_{r_k}(S_k) ⊆ interior Ω` in `ℝ^d` (`d ≥ 2`)
with constant background `f ≡ f₀`, the boundary flux moments `∫_{∂Ω} ∂_ν u (∂_ν w + i κ w) ds`
of `u` solving `Δu + κ² u = κ² χ_D f₀` with `∂_ν u + i κ u = 0` coincide with the flux moments
`i κ ∑_{k=1}^n λ_k w(S_k)` of finitely many weighted point sources with weights
`λ_k = κ² f₀ |B_{r_k}(S_k)| Λ_{d/2}(κ r_k)`. -/
theorem helmholtz_disjointBalls_fluxMoment_eq_pointSources {d n : ℕ} (hd : 2 ≤ d)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (B : DisjointBallUnion d n Ω)
    {u w : EuclideanSpace ℝ (Fin d) → ℂ} {κ : ℝ} {f₀ : ℂ}
    (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ Ω, Laplacian.laplacian u x + (κ : ℂ) ^ 2 * u x =
      (κ : ℂ) ^ 2 * B.toSet.indicator (fun _ ↦ f₀) x)
    (hbc : ∀ x ∈ frontier Ω, normalDerivComplex Ω u x + Complex.I * (κ : ℂ) * u x = 0)
    (hw : IsHelmholtzHomogeneous W κ w) :
    helmholtzFluxMoment Ω κ u w =
      Complex.I * (κ : ℂ) * ∑ k : Fin n, B.equivPointWeight κ f₀ k * w (B.center k) := by
  have hD_meas : MeasurableSet B.toSet := by
    rw [DisjointBallUnion.toSet_def]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  have hD_sub : B.toSet ⊆ Ω := by
    rw [DisjointBallUnion.toSet_def]
    exact iUnion_subset fun k ↦
      Metric.ball_subset_closedBall.trans ((B.closedBall_subset k).trans interior_subset)
  rw [helmholtzFluxMoment_inclusion hd hΩ hW hsub hD_meas hD_sub hu hpde hbc hw]
  congr 1
  have hw_cd : ContDiffOn ℝ 2 w W := ((isHelmholtzHomogeneous_iff _ _ _).mp hw).1
  have hint_Ω : IntegrableOn (fun x ↦ (κ : ℂ) ^ 2 * f₀ * w x) Ω :=
    ContinuousOn.integrableOn_compact hΩ.isCompact
      (continuousOn_const.mul (hw_cd.continuousOn.mono hsub))
  have hint_union : IntegrableOn (fun x ↦ (κ : ℂ) ^ 2 * f₀ * w x) B.toSet :=
    hint_Ω.mono_set hD_sub
  rw [DisjointBallUnion.toSet_def] at hint_union ⊢
  rw [integral_iUnion (fun _ ↦ measurableSet_ball) B.pairwise_disjoint hint_union, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  have hmv := helmholtz_ball_mean_value hd hW (B.radius_pos k)
    ((B.closedBall_subset k).trans (interior_subset.trans hsub)) hw
  have hvol_ne : MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr
      ⟨(Metric.measure_ball_pos volume (B.center k) (B.radius_pos k)).ne', measure_ball_lt_top.ne⟩
  have hvol_c_ne :
      ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hvol_ne
  have hcancel :
      ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) *
        ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hvol_c_ne
  have hball_int :
      ∫ x in Metric.ball (B.center k) (B.radius k), w x =
      ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) *
        ((helmholtzMeanValueFactor d (κ * B.radius k) : ℂ) * w (B.center k)) := by
    have hsmul := congrArg (fun z : ℂ ↦
      ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) * z) hmv
    simpa [Complex.real_smul, ← mul_assoc, hcancel] using hsmul
  rw [hball_int, DisjointBallUnion.equivPointWeight_def]
  ring

end DisjointBallsLemma

end

end Papers.arxiv_2303_09796
