module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2311_04134.FunctionSpaces

import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Holomorphic Models of Univalent Disc Self-Maps (`arXiv:2311.04134`)

This module develops Riemann-surface helper theorems, Riemann-surface univalent self-maps and
centralizers, and the theory of holomorphic models from `main.tex`
(§2.4 and §3):

1. **Riemann surface analytic helpers**: open mapping for injective holomorphic maps
   (`isOpenMap_of_injective_mdifferentiable`), holomorphicity of inverses
   (`mdifferentiableOn_invFun_of_injective`), biholomorphism from bijective holomorphic maps
   (`biholomorph_of_bijective_mdifferentiable`), and the identity principle
   (`eq_of_eqOn_nonempty_isOpen`).
2. **Univalent self-maps and centralizers on Riemann surfaces** (`RiemannUnivalentMap`,
   `RiemannUnivalentSelfMap`, `riemannCentralizer`): monoid structure under composition and
   bridges to `UnivalentSelfMap unitDisc` and biholomorphic automorphisms.
3. **Holomorphic models (`IsHolomorphicModel`)**: invariance and absorption properties, automatic
   connectedness, second-countability, and simple connectivity
   (`connectedSpace_of_isHolomorphicModel`, `secondCountableTopology_of_isHolomorphicModel`,
   `simplyConnectedSpace_of_isHolomorphicModel`, `isSimplyConnectedSpace_of_isHolomorphicModel`),
   uniqueness up to model isomorphism (`holomorphicModel_unique`), and universal factorization
   (`factorization_of_isHolomorphicModel`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`):

- `\label{DF_holomorphic-model}`: `IsHolomorphicModel`
- `\label{RM_invariance_wrt_alpha}`: `IsHolomorphicModel.image_alpha_range_h`,
  `IsHolomorphicModel.image_alpha_range_h_subset`, `IsHolomorphicModel.symm_iterate_image_mono`,
  `IsHolomorphicModel.exists_iterate_mapsTo_range_h_of_isCompact`
- `\label{Thm:uniqness}` (uniqueness): `holomorphicModel_unique`
- `\label{RM_factorization}`: `factorization_of_isHolomorphicModel`
- Section 3 (line 581): `RiemannUnivalentSelfMap`, `riemannCentralizer`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold

/-! ### Riemann Surface Analytic Helpers -/

section ManifoldHelpers

/-- An injective holomorphic map between $1$-dimensional complex manifolds is an open map. -/
theorem isOpenMap_of_injective_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Function.Injective f) :
    IsOpenMap f := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  refine TauCeti.RiemannSurface.isOpenMap_of_forall_not_eventuallyConst hf fun x hconst ↦ ?_
  have : Nonempty Y := ⟨f x⟩
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
  have hc' : ∀ᶠ y in 𝓝 x, f y = f x :=
    hc.mono fun y hy ↦ hy.trans hc.self_of_nhds.symm
  have hsrc : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have htgt : chartAt ℂ x x ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hsrc
  have hev : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      z ∈ (chartAt ℂ x).target ∧ f ((chartAt ℂ x).symm z) = f x := by
    have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).open_target.mem_nhds htgt
    have h2 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), f ((chartAt ℂ x).symm z) = f x :=
      ((chartAt ℂ x).continuousAt_symm htgt).eventually
        (by rw [(chartAt ℂ x).left_inv hsrc]; exact hc')
    exact h1.and h2
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let w : ℂ := chartAt ℂ x x + (r / 2 : ℝ)
  have hw_dist : dist w (chartAt ℂ x x) < r := by
    rw [dist_eq_norm, show w - chartAt ℂ x x = ((r / 2 : ℝ) : ℂ) by simp [w],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨hwt, hfw⟩ := hr hw_dist
  have hw_ne : w ≠ chartAt ℂ x x := by
    intro heq
    have h0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : r / 2 = 0 := by exact_mod_cast h0
    linarith
  exact hw_ne (by rw [← (chartAt ℂ x).right_inv hwt, hinj hfw])

/-- The inverse of an injective holomorphic map between $1$-dimensional complex manifolds is
holomorphic on the range of the map. -/
theorem mdifferentiableOn_invFun_of_injective
    {X Y : Type*} [Nonempty X] [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : Function.Injective f) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Function.invFun f) (Set.range f) := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  rintro _ ⟨x, rfl⟩
  let c₀ := chartAt ℂ x
  let c := chartAt ℂ (f x)
  let V : Set ℂ := c₀.target ∩ c₀.symm ⁻¹' (f ⁻¹' c.source)
  have hVo : IsOpen V :=
    c₀.continuousOn_symm.isOpen_inter_preimage c₀.open_target (c.open_source.preimage hf.continuous)
  have hxV : c₀ x ∈ V := ⟨c₀.map_source (mem_chart_source ℂ x), by
    rw [mem_preimage, mem_preimage, c₀.left_inv (mem_chart_source ℂ x)]
    exact mem_chart_source ℂ (f x)⟩
  let g : ℂ → ℂ := c ∘ f ∘ c₀.symm
  have hg_diff : DifferentiableOn ℂ g V := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₀.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hw.1
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (c₀.symm w) := hf (c₀.symm w)
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (f (c₀.symm w)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hw.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (h3.comp w (h2.comp w h1))).differentiableWithinAt
  have hg_inj : Set.InjOn g V := fun w₁ hw₁ w₂ hw₂ heq ↦
    c₀.symm.injOn hw₁.1 hw₂.1 (hinj (c.injOn hw₁.2 hw₂.2 heq))
  have hgV_open : IsOpen (g '' V) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo hg_diff hg_inj
  have hcfx : c (f x) ∈ g '' V :=
    ⟨c₀ x, hxV, by simp only [g, Function.comp_apply, c₀.left_inv (mem_chart_source ℂ x)]⟩
  have hinv_diff : DifferentiableAt ℂ (Function.invFunOn g V) (c (f x)) :=
    (hg_diff.invFunOn hVo hg_inj).differentiableAt (hgV_open.mem_nhds hcfx)
  have hloc_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c₀.symm ∘ Function.invFunOn g V ∘ c) (f x) := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (f x) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) (mem_chart_source ℂ (f x))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFunOn g V) (c (f x)) :=
      mdifferentiableAt_iff_differentiableAt.mpr hinv_diff
    have hinv_cfx : Function.invFunOn g V (c (f x)) = c₀ x := by
      have hgx : g (c₀ x) = c (f x) := by
        simp only [g, Function.comp_apply, c₀.left_inv (mem_chart_source ℂ x)]
      rw [← hgx]
      exact hg_inj.leftInvOn_invFunOn hxV
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c₀.symm (Function.invFunOn g V (c (f x))) := by
      rw [hinv_cfx]
      exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hxV.1
    exact h3.comp (f x) (h2.comp (f x) h1)
  have hW_open : IsOpen (c.source ∩ c ⁻¹' (g '' V)) :=
    c.continuousOn.isOpen_inter_preimage c.open_source hgV_open
  have hyW : f x ∈ c.source ∩ c ⁻¹' (g '' V) := ⟨mem_chart_source ℂ (f x), hcfx⟩
  refine (hloc_mdiff.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [hW_open.mem_nhds hyW] with y ⟨hy_src, w, hwV, hgw⟩
  have hy_eq : f (c₀.symm w) = y := c.injOn hwV.2 hy_src hgw
  have hinv_y : Function.invFun f y = c₀.symm w := by
    rw [← hy_eq]
    exact Function.leftInverse_invFun hinj (c₀.symm w)
  simp only [Function.comp_apply, ← hgw, hg_inj.leftInvOn_invFunOn hwV, hinv_y]

/-- Package a bijective holomorphic map between $1$-dimensional complex manifolds as a
biholomorphism `X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y`. -/
@[expose] def biholomorph_of_bijective_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Function.Bijective f) :
    X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y where
  toEquiv := Equiv.ofBijective f hbij
  contMDiff_toFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact hf.contMDiff
  contMDiff_invFun := by
    have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    let e := Equiv.ofBijective f hbij
    have hinv_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := fun y ↦ by
      have : Nonempty X := ⟨e.symm y⟩
      have hOn := mdifferentiableOn_invFun_of_injective hf hbij.1
      have hr : Set.range f = Set.univ := Set.range_eq_univ.mpr hbij.2
      rw [hr, mdifferentiableOn_univ] at hOn
      refine (hOn y).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      have hfe : f (e.symm w) = w := e.apply_symm_apply w
      calc
        e.symm w = Function.invFun f (f (e.symm w)) :=
          (Function.leftInverse_invFun hbij.1 (e.symm w)).symm
        _ = Function.invFun f w := congrArg (Function.invFun f) hfe
    exact hinv_mdiff.contMDiff

@[simp, grind =]
lemma biholomorph_of_bijective_mdifferentiable_apply
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Function.Bijective f) (x : X) :
    biholomorph_of_bijective_mdifferentiable hf hbij x = f x := rfl

lemma apply_biholomorph_of_bijective_mdifferentiable_symm
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Function.Bijective f) (y : Y) :
    f ((biholomorph_of_bijective_mdifferentiable hf hbij).symm y) = y :=
  (Equiv.ofBijective f hbij).apply_symm_apply y

lemma mdifferentiable_biholomorph
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (e : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  exact e.mdifferentiable (by simp)

/-- **Identity theorem for pairs of holomorphic maps between Riemann surfaces**: if two
holomorphic maps on a connected $1$-dimensional complex manifold into a Hausdorff complex manifold
agree on a nonempty open set, they are equal everywhere. -/
theorem eq_of_eqOn_nonempty_isOpen {S S₁ : Type*}
    [TopologicalSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
    {f g : S → S₁} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    {U : Set S} (hUo : IsOpen U) (hUne : U.Nonempty) (heq : Set.EqOn f g U) : f = g := by
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 S₁ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  let E : Set S := {x : S | f x = g x}
  let A : Set S := interior E
  have hE_closed : IsClosed E := isClosed_eq hf.continuous hg.continuous
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxE : x ∈ E := hE_closed.closure_subset (closure_mono interior_subset hx)
    have hfx : f x = g x := hxE
    let c := chartAt ℂ x
    let c' := chartAt ℂ (f x)
    let W : Set S := c.source ∩ f ⁻¹' c'.source ∩ g ⁻¹' c'.source
    have hWo : IsOpen W :=
      (c.open_source.inter (c'.open_source.preimage hf.continuous)).inter
        (c'.open_source.preimage hg.continuous)
    have hxW : x ∈ W :=
      ⟨⟨mem_chart_source ℂ x, mem_chart_source ℂ (f x)⟩, by
        change g x ∈ c'.source
        rw [← hfx]
        exact mem_chart_source ℂ (f x)⟩
    have hV_open : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
      c.continuousOn_symm.isOpen_inter_preimage c.open_target hWo
    have hcxV : c x ∈ c.target ∩ c.symm ⁻¹' W := by
      refine ⟨c.map_source (mem_chart_source ℂ x), ?_⟩
      rw [mem_preimage, c.left_inv (mem_chart_source ℂ x)]
      exact hxW
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open (c x) hcxV
    let B : Set ℂ := Metric.ball (c x) r
    let NB : Set S := c.source ∩ c ⁻¹' B
    have hNBo : IsOpen NB := c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hxNB : x ∈ NB := ⟨mem_chart_source ℂ x, Metric.mem_ball_self hr⟩
    obtain ⟨y, hyNB, hyA⟩ := mem_closure_iff.mp hx NB hNBo hxNB
    have hyB : c y ∈ B := hyNB.2
    let F : ℂ → ℂ := fun z ↦ c' (f (c.symm z))
    let G : ℂ → ℂ := fun z ↦ c' (g (c.symm z))
    have hFB : AnalyticOnNhd ℂ F B := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
      have hzV := hball hz
      have hf_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c' ∘ f ∘ c.symm) z :=
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hzV.2.1.2).comp z
          ((hf (c.symm z)).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hzV.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp hf_at).differentiableWithinAt
    have hGB : AnalyticOnNhd ℂ G B := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
      have hzV := hball hz
      have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (c' ∘ g ∘ c.symm) z :=
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hzV.2.2).comp z
          ((hg (c.symm z)).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hzV.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp hg_at).differentiableWithinAt
    have hFG_ev : F =ᶠ[𝓝 (c y)] G := by
      have hO1 : IsOpen (c.target ∩ c.symm ⁻¹' A) :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target isOpen_interior
      have hO_eq : B ∩ c.symm ⁻¹' A = B ∩ (c.target ∩ c.symm ⁻¹' A) := by
        ext w
        constructor
        · rintro ⟨hwB, hwA⟩
          exact ⟨hwB, (hball hwB).1, hwA⟩
        · rintro ⟨hwB, _, hwA⟩
          exact ⟨hwB, hwA⟩
      have hO_open : IsOpen (B ∩ c.symm ⁻¹' A) := by
        rw [hO_eq]
        exact (Metric.isOpen_ball (α := ℂ)).inter hO1
      have hcyO : c y ∈ B ∩ c.symm ⁻¹' A := ⟨hyB, by
        rw [mem_preimage, c.left_inv hyNB.1]
        exact hyA⟩
      filter_upwards [hO_open.mem_nhds hcyO] with z ⟨_, hzA⟩
      have hzE : c.symm z ∈ E := interior_subset hzA
      change c' (f (c.symm z)) = c' (g (c.symm z))
      rw [hzE]
    have hFG_eq : Set.EqOn F G B :=
      hFB.eqOn_of_preconnected_of_eventuallyEq hGB (convex_ball (c x) r).isPreconnected hyB hFG_ev
    have hNB_sub : NB ⊆ E := by
      intro u hu
      have hcuB : c u ∈ B := hu.2
      have hcuV := hball hcuB
      have huW : u ∈ W := by
        simpa [c.left_inv hu.1] using hcuV.2
      have hEq_u := hFG_eq hcuB
      simp only [F, G, c.left_inv hu.1] at hEq_u
      exact c'.injOn huW.1.2 huW.2 hEq_u
    exact interior_maximal hNB_sub hNBo hxNB
  have hAne : A.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hUne
    exact ⟨u₀, interior_maximal heq hUo hu₀⟩
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, isOpen_interior⟩ hAne
  ext x
  have hxE : x ∈ E := interior_subset (by change x ∈ A; rw [hA_univ]; trivial)
  exact hxE

end ManifoldHelpers

/-! ### Univalent Maps and Centralizers on Riemann Surfaces -/

section RiemannMaps

/-- The set $\mathcal{U}(S_1, S_2)$ of univalent (injective holomorphic) maps between
$1$-dimensional complex manifolds $S_1$ and $S_2$. -/
structure RiemannUnivalentMap (S₁ S₂ : Type*)
    [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
    [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ω S₂] where
  /-- The underlying function `S₁ → S₂`. -/
  toFun : S₁ → S₂
  /-- Complex-manifold holomorphy on `S₁`. -/
  mdifferentiable' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  /-- Injectivity on `S₁`. -/
  injective' : Function.Injective toFun

namespace RiemannUnivalentMap

variable {S₁ S₂ S₃ : Type*}
  [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
  [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ω S₂]
  [TopologicalSpace S₃] [ChartedSpace ℂ S₃] [IsManifold 𝓘(ℂ) ω S₃]

instance instFunLike : FunLike (RiemannUnivalentMap S₁ S₂) S₁ S₂ where
  coe g := g.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : RiemannUnivalentMap S₁ S₂} (h : ∀ x : S₁, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma mdifferentiable (g : RiemannUnivalentMap S₁ S₂) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g :=
  g.mdifferentiable'

lemma injective (g : RiemannUnivalentMap S₁ S₂) : Function.Injective g :=
  g.injective'

lemma continuous (g : RiemannUnivalentMap S₁ S₂) : Continuous g :=
  g.mdifferentiable.continuous

/-- The identity univalent self-map on `S`. -/
@[expose] def id (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] :
    RiemannUnivalentMap S S where
  toFun := _root_.id
  mdifferentiable' := mdifferentiable_id
  injective' := Function.injective_id

@[simp, grind =]
lemma id_apply (x : S₁) : RiemannUnivalentMap.id S₁ x = x := rfl

/-- Composition of univalent maps between Riemann surfaces. -/
@[expose] def comp (g : RiemannUnivalentMap S₂ S₃) (f : RiemannUnivalentMap S₁ S₂) :
    RiemannUnivalentMap S₁ S₃ where
  toFun := g ∘ f
  mdifferentiable' := g.mdifferentiable.comp f.mdifferentiable
  injective' := g.injective.comp f.injective

@[simp, grind =]
lemma comp_apply (g : RiemannUnivalentMap S₂ S₃) (f : RiemannUnivalentMap S₁ S₂) (x : S₁) :
    g.comp f x = g (f x) := rfl

end RiemannUnivalentMap

/-- Univalent self-maps $\mathcal{U}(S) := \mathcal{U}(S, S)$ of a $1$-dimensional complex
manifold `S`. -/
abbrev RiemannUnivalentSelfMap (S : Type*)
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] :=
  RiemannUnivalentMap S S

namespace RiemannUnivalentSelfMap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

instance instMonoid : Monoid (RiemannUnivalentSelfMap S) where
  mul := RiemannUnivalentMap.comp
  one := RiemannUnivalentMap.id S
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

@[simp, grind =]
lemma one_apply (x : S) : (1 : RiemannUnivalentSelfMap S) x = x := rfl

@[simp, grind =]
lemma mul_apply (f g : RiemannUnivalentSelfMap S) (x : S) : (f * g) x = f (g x) := rfl

@[simp, grind =]
lemma pow_apply (f : RiemannUnivalentSelfMap S) (n : ℕ) (x : S) : (f ^ n) x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih, Function.iterate_succ_apply]

/-- View a biholomorphism `α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S` as an element of
`RiemannUnivalentSelfMap S`. -/
@[expose] def ofBiholomorph (α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) : RiemannUnivalentSelfMap S where
  toFun := α
  mdifferentiable' := by
    have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact α.mdifferentiable (by simp)
  injective' := α.injective

@[simp, grind =]
lemma coe_ofBiholomorph (α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) (x : S) :
    ofBiholomorph α x = α x := rfl

/-- Embed `UnivalentSelfMap unitDisc` into `RiemannUnivalentSelfMap unitDisc`. -/
@[expose] def ofUnitDisc (φ : UnivalentSelfMap unitDisc) : RiemannUnivalentSelfMap unitDisc where
  toFun := φ
  mdifferentiable' := φ.mdifferentiable_unitDisc
  injective' := φ.injective

@[simp, grind =]
lemma coe_ofUnitDisc (φ : UnivalentSelfMap unitDisc) (z : unitDisc) :
    ofUnitDisc φ z = φ z := rfl

/-- Convert a `RiemannUnivalentSelfMap unitDisc` back to `UnivalentSelfMap unitDisc`. -/
@[expose] def toUnitDisc (φ : RiemannUnivalentSelfMap unitDisc) : UnivalentSelfMap unitDisc :=
  UnivalentSelfMap.ofMDifferentiable_unitDisc φ.mdifferentiable φ.injective

@[simp, grind =]
lemma coe_toUnitDisc (φ : RiemannUnivalentSelfMap unitDisc) (z : unitDisc) :
    toUnitDisc φ z = φ z :=
  UnivalentSelfMap.ofMDifferentiable_unitDisc_apply φ.mdifferentiable φ.injective z

end RiemannUnivalentSelfMap

/-- The centralizer $\mathcal{Z}_S(g) := \{\psi \in \mathcal{U}(S) : g \circ \psi = \psi \circ g\}$
of a univalent self-map $g$ of a Riemann surface $S$. -/
@[expose] def riemannCentralizer {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (g : RiemannUnivalentSelfMap S) : Submonoid (RiemannUnivalentSelfMap S) where
  carrier := {ψ : RiemannUnivalentSelfMap S | g * ψ = ψ * g}
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    change g * (ψ₁ * ψ₂) = (ψ₁ * ψ₂) * g
    rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
  one_mem' := by simp

lemma riemannCentralizer_def {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (g : RiemannUnivalentSelfMap S) :
    (riemannCentralizer g : Set (RiemannUnivalentSelfMap S)) = {ψ | g * ψ = ψ * g} := rfl

@[simp, grind =]
lemma mem_riemannCentralizer_iff {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {g ψ : RiemannUnivalentSelfMap S} :
    ψ ∈ riemannCentralizer g ↔ g * ψ = ψ * g := Iff.rfl

lemma mem_riemannCentralizer_iff_forall {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {g ψ : RiemannUnivalentSelfMap S} :
    ψ ∈ riemannCentralizer g ↔ ∀ x : S, g (ψ x) = ψ (g x) := by
  simp only [mem_riemannCentralizer_iff, RiemannUnivalentMap.ext_iff,
    RiemannUnivalentSelfMap.mul_apply]

end RiemannMaps

/-! ### Holomorphic Models (`DF_holomorphic-model`, `Thm:uniqness`, `RM_factorization`) -/

section HolomorphicModel

/-- Definition `\label{DF_holomorphic-model}`: a *holomorphic model* of
$\varphi \in \mathcal{U}(\mathbb{D})$ is a triple $(S, h, \alpha)$ consisting of a Hausdorff
$1$-dimensional complex manifold $S$, a biholomorphic automorphism $\alpha$ of $S$, and an
injective holomorphic map $h : \mathbb{D} \to S$ satisfying:
1. **(HM1)** $h \circ \varphi = \alpha \circ h$, and
2. **(HM2)** $S = \bigcup_{n \ge 0} \alpha^{\circ -n}(h(\mathbb{D}))$. -/
structure IsHolomorphicModel (φ : UnivalentSelfMap unitDisc)
    (S : Type*) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (h : unitDisc → S) (α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) : Prop where
  /-- Holomorphy of the intertwining map `h : unitDisc → S`. -/
  mdifferentiable_h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h
  /-- Univalence (injectivity) of `h`. -/
  injective_h : Function.Injective h
  /-- Condition (HM1): `h ∘ φ = α ∘ h`. -/
  intertwine : ∀ z : unitDisc, h (φ z) = α (h z)
  /-- Condition (HM2): `⋃ n, α⁻ⁿ(h(𝔻)) = univ`. -/
  absorb : (⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range h) = Set.univ

namespace IsHolomorphicModel

section BasicProperties

variable {φ : UnivalentSelfMap unitDisc}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S}

lemma continuous_h (hM : IsHolomorphicModel φ S h α) : Continuous h :=
  hM.mdifferentiable_h.continuous

lemma intertwine_iterate (hM : IsHolomorphicModel φ S h α) (n : ℕ) (z : unitDisc) :
    h (φ^[n] z) = α^[n] (h z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (φ z), hM.intertwine z]

omit [T2Space S] [IsManifold 𝓘(ℂ) ω S] in
lemma mem_symm_iterate_image_range_iff {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S}
    (n : ℕ) (x : S) :
    x ∈ (⇑α.symm)^[n] '' Set.range h ↔ α^[n] x ∈ Set.range h := by
  have hLR : ∀ k : ℕ, ∀ y : S, α^[k] ((⇑α.symm)^[k] y) = y := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', α.apply_symm_apply, ih]
  have hRL : ∀ k : ℕ, ∀ y : S, (⇑α.symm)^[k] (α^[k] y) = y := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', α.symm_apply_apply, ih]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (hLR n (h z)).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨h z, ⟨z, rfl⟩, by rw [hz, hRL n x]⟩

lemma exists_iterate_mem_range_h (hM : IsHolomorphicModel φ S h α) (x : S) :
    ∃ n : ℕ, α^[n] x ∈ Set.range h := by
  have hx : x ∈ ⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range h := by
    rw [hM.absorb]
    trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact ⟨n, (mem_symm_iterate_image_range_iff n x).mp hn⟩

lemma isOpenMap_h (hM : IsHolomorphicModel φ S h α) : IsOpenMap h :=
  isOpenMap_of_injective_mdifferentiable hM.mdifferentiable_h hM.injective_h

lemma isOpen_range_h (hM : IsHolomorphicModel φ S h α) : IsOpen (Set.range h) :=
  hM.isOpenMap_h.isOpen_range

lemma isOpenEmbedding_h (hM : IsHolomorphicModel φ S h α) : IsOpenEmbedding h :=
  .of_continuous_injective_isOpenMap hM.continuous_h hM.injective_h hM.isOpenMap_h

/-- Remark `\label{RM_invariance_wrt_alpha}`: $\alpha(h(\mathbb{D})) = h(\varphi(\mathbb{D}))$. -/
theorem image_alpha_range_h (hM : IsHolomorphicModel φ S h α) :
    α '' Set.range h = h '' (φ '' Set.univ) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨φ z, ⟨z, trivial, rfl⟩, hM.intertwine z⟩
  · rintro ⟨_, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨h z, ⟨z, rfl⟩, (hM.intertwine z).symm⟩

/-- Remark `\label{RM_invariance_wrt_alpha}`: $\alpha(h(\mathbb{D})) \subset h(\mathbb{D})$. -/
theorem image_alpha_range_h_subset (hM : IsHolomorphicModel φ S h α) :
    α '' Set.range h ⊆ Set.range h := by
  rw [hM.image_alpha_range_h]
  exact Set.image_subset_range h _

lemma range_h_subset_symm_image_range_h (hM : IsHolomorphicModel φ S h α) :
    Set.range h ⊆ (⇑α.symm) '' Set.range h := by
  rintro _ ⟨z, rfl⟩
  refine ⟨h (φ z), ⟨φ z, rfl⟩, ?_⟩
  rw [hM.intertwine z, α.symm_apply_apply]

/-- The expanding chain $A_n = \alpha^{\circ -n}(h(\mathbb{D}))$ in (HM2) is monotone increasing. -/
theorem symm_iterate_image_mono (hM : IsHolomorphicModel φ S h α) :
    Monotone (fun n : ℕ ↦ (⇑α.symm)^[n] '' Set.range h) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  calc
    (⇑α.symm)^[n] '' Set.range h
        ⊆ (⇑α.symm)^[n] '' ((⇑α.symm) '' Set.range h) :=
          Set.image_mono hM.range_h_subset_symm_image_range_h
    _ = (⇑α.symm)^[n + 1] '' Set.range h := by
          rw [← Set.image_comp]
          rfl

lemma isOpen_symm_iterate_image (hM : IsHolomorphicModel φ S h α) (n : ℕ) :
    IsOpen ((⇑α.symm)^[n] '' Set.range h) := by
  have heq : (⇑α.symm)^[n] '' Set.range h = (⇑α)^[n] ⁻¹' Set.range h := by
    ext x
    exact mem_symm_iterate_image_range_iff n x
  rw [heq]
  exact hM.isOpen_range_h.preimage (α.continuous.iterate n)

/-- Compact absorption: every compact subset $K \subset S$ is mapped into $h(\mathbb{D})$ by
$\alpha^{\circ n}$ for all sufficiently large $n \in \mathbb{N}$. -/
theorem exists_iterate_mapsTo_range_h_of_isCompact (hM : IsHolomorphicModel φ S h α)
    {K : Set S} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Set.MapsTo (α^[n]) K (Set.range h) := by
  have hcov : K ⊆ ⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range h := by
    rw [hM.absorb]
    exact Set.subset_univ K
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ hM.isOpen_symm_iterate_image hcov
  refine ⟨s.sup _root_.id, fun n hn x hxK ↦ ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hs hxK)
  obtain ⟨hms, hxm⟩ := Set.mem_iUnion.mp hm
  have hmn : m ≤ n := (Finset.le_sup (f := _root_.id) hms).trans hn
  exact (mem_symm_iterate_image_range_iff n x).mp (hM.symm_iterate_image_mono hmn hxm)

lemma isOpenEmbedding_symm_iterate_comp_h (hM : IsHolomorphicModel φ S h α) (n : ℕ) :
    IsOpenEmbedding ((⇑α.symm)^[n] ∘ h) := by
  have hαs : IsOpenMap (⇑α.symm) := α.symm.toHomeomorph.isOpenMap
  have hopen : IsOpenMap ((⇑α.symm)^[n]) := by
    induction n with
    | zero => exact IsOpenMap.id
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp hαs
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (α.symm.continuous.iterate n) (α.symm.injective.iterate n) hopen).comp hM.isOpenEmbedding_h

/-- The base space $S$ of any holomorphic model is automatically connected. -/
theorem connectedSpace_of_isHolomorphicModel (hM : IsHolomorphicModel φ S h α) :
    ConnectedSpace S := by
  have : Nonempty S := ⟨h ⟨0, zero_mem_unitDisc⟩⟩
  refine connectedSpace_iff_univ.mpr ⟨⟨h ⟨0, zero_mem_unitDisc⟩, trivial⟩, ?_⟩
  let A : ℕ → Set S := fun n ↦ (⇑α.symm)^[n] '' Set.range h
  let x₀ : S := h ⟨0, zero_mem_unitDisc⟩
  have hx₀ : ∀ s ∈ Set.range A, x₀ ∈ s := by
    rintro _ ⟨n, rfl⟩
    exact hM.symm_iterate_image_mono (Nat.zero_le n) ⟨x₀, ⟨⟨0, zero_mem_unitDisc⟩, rfl⟩, rfl⟩
  have hpre : ∀ s ∈ Set.range A, IsPreconnected s := by
    rintro _ ⟨n, rfl⟩
    dsimp only [A]
    rw [← Set.range_comp (⇑α.symm)^[n] h, ← Set.image_univ]
    exact connectedSpace_unitDisc.isPreconnected_univ.image _
      ((hM.isOpenEmbedding_symm_iterate_comp_h n).continuous.continuousOn)
  have hU : (⋃₀ Set.range A) = Set.univ := by
    rw [Set.sUnion_range]
    exact hM.absorb
  rw [← hU]
  exact isPreconnected_sUnion x₀ (Set.range A) hx₀ hpre

/-- The base space $S$ of any holomorphic model is automatically second-countable. -/
theorem secondCountableTopology_of_isHolomorphicModel (hM : IsHolomorphicModel φ S h α) :
    SecondCountableTopology S := by
  let A : ℕ → Set S := fun n ↦ (⇑α.symm)^[n] '' Set.range h
  have hsc : ∀ n : ℕ, SecondCountableTopology (A n) := fun n ↦ by
    let e : unitDisc ≃ₜ A n :=
      (hM.isOpenEmbedding_symm_iterate_comp_h n).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (Set.range_comp (⇑α.symm)^[n] h))
    exact e.symm.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    hM.isOpen_symm_iterate_image hM.absorb

/-- The base space $S$ of any holomorphic model is automatically simply connected. -/
theorem simplyConnectedSpace_of_isHolomorphicModel (hM : IsHolomorphicModel φ S h α) :
    SimplyConnectedSpace S := by
  have : PathConnectedSpace unitDisc := pathConnectedSpace_unitDisc
  have : SimplyConnectedSpace unitDisc := isSimplyConnected_unitDisc
  let A : ℕ → Set S := fun n ↦ (⇑α.symm)^[n] '' Set.range h
  have hpc : PathConnectedSpace S := by
    refine ⟨⟨h ⟨0, zero_mem_unitDisc⟩⟩, fun x y ↦ ?_⟩
    have hx : x ∈ ⋃ n, A n := by rw [hM.absorb]; trivial
    obtain ⟨m, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx
    have hy : y ∈ ⋃ n, A n := by rw [hM.absorb]; trivial
    obtain ⟨n, _, ⟨w, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hy
    let k : ℕ := max m n
    have hxAk : (⇑α.symm)^[m] (h z) ∈ A k :=
      hM.symm_iterate_image_mono (le_max_left m n) ⟨h z, ⟨z, rfl⟩, rfl⟩
    have hyAk : (⇑α.symm)^[n] (h w) ∈ A k :=
      hM.symm_iterate_image_mono (le_max_right m n) ⟨h w, ⟨w, rfl⟩, rfl⟩
    dsimp only [A] at hxAk hyAk
    rw [← Set.range_comp (⇑α.symm)^[k] h] at hxAk hyAk
    obtain ⟨z', hz'⟩ := hxAk
    obtain ⟨w', hw'⟩ := hyAk
    obtain ⟨γ⟩ := PathConnectedSpace.joined z' w'
    have hfk : Continuous ((⇑α.symm)^[k] ∘ h) :=
      (hM.isOpenEmbedding_symm_iterate_comp_h k).continuous
    exact ⟨(γ.map hfk).cast hz'.symm hw'.symm⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun x γ ↦ ?_⟩
  have hcov : Set.range γ ⊆ ⋃ n : ℕ, A n := by
    rw [hM.absorb]
    exact Set.subset_univ _
  obtain ⟨s, hs⟩ := (isCompact_range γ.continuous).elim_finite_subcover _
    hM.isOpen_symm_iterate_image hcov
  let N : ℕ := s.sup _root_.id
  have hγ_sub : ∀ t : unitInterval, γ t ∈ A N := fun t ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hs (Set.mem_range_self t))
    obtain ⟨hms, hmt⟩ := Set.mem_iUnion.mp hm
    exact hM.symm_iterate_image_mono (Finset.le_sup (f := _root_.id) hms) hmt
  let fN : unitDisc → S := (⇑α.symm)^[N] ∘ h
  have hfN_emb : IsOpenEmbedding fN := hM.isOpenEmbedding_symm_iterate_comp_h N
  have hfN_range : Set.range fN = A N := Set.range_comp (⇑α.symm)^[N] h
  let eN : unitDisc ≃ₜ A N :=
    hfN_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfN_range)
  have heN_coe : ∀ z : unitDisc, (eN z : S) = fN z := fun _ ↦ rfl
  have hxA : x ∈ A N := by simpa using hγ_sub 0
  let z₀ : unitDisc := eN.symm ⟨x, hxA⟩
  have hz₀_eq : fN z₀ = x :=
    (heN_coe z₀).symm.trans (congrArg Subtype.val (eN.apply_symm_apply ⟨x, hxA⟩))
  let γ₀ : Path z₀ z₀ :=
    { toFun := fun t ↦ eN.symm ⟨γ t, hγ_sub t⟩
      continuous_toFun :=
        eN.symm.continuous.comp (γ.continuous.subtype_mk fun t ↦ hγ_sub t)
      source' := by
        apply congrArg eN.symm
        ext
        simp
      target' := by
        apply congrArg eN.symm
        ext
        simp }
  have hhom₀ : Path.Homotopic γ₀ (Path.refl z₀) :=
    SimplyConnectedSpace.paths_homotopic γ₀ (Path.refl z₀)
  have hmap := hhom₀.map ⟨fN, hfN_emb.continuous⟩
  have hγ_eq : γ₀.map hfN_emb.continuous = γ.cast hz₀_eq hz₀_eq := by
    ext t
    change fN (eN.symm ⟨γ t, hγ_sub t⟩) = γ t
    rw [← heN_coe]
    exact congrArg Subtype.val (eN.apply_symm_apply ⟨γ t, hγ_sub t⟩)
  have hrefl_eq : (Path.refl z₀).map hfN_emb.continuous =
      (Path.refl x).cast hz₀_eq hz₀_eq := by
    ext t
    exact hz₀_eq
  rw [hγ_eq, hrefl_eq] at hmap
  exact hmap.pathCast rfl rfl

/-- The base space $S$ of any holomorphic model satisfies `IsSimplyConnectedSpace S`. -/
theorem isSimplyConnectedSpace_of_isHolomorphicModel (hM : IsHolomorphicModel φ S h α) :
    TopologicalSpace.IsSimplyConnectedSpace S :=
  have : SimplyConnectedSpace S := hM.simplyConnectedSpace_of_isHolomorphicModel
  TopologicalSpace.isSimplyConnectedSpace_of_simplyConnectedSpace S

end BasicProperties

section FactorizationAndUniqueness

variable {φ : UnivalentSelfMap unitDisc}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S}

private def factorMap (hM : IsHolomorphicModel φ S h α)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]
    (h₁ : unitDisc → S₁) (α₁ : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁) (x : S) : S₁ :=
  let n := Classical.choose (hM.exists_iterate_mem_range_h x)
  let z := Classical.choose (Classical.choose_spec (hM.exists_iterate_mem_range_h x))
  (⇑α₁.symm)^[n] (h₁ z)

private lemma symm_iterate_h₁_eq_of_eq (hM : IsHolomorphicModel φ S h α)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]
    {h₁ : unitDisc → S₁} {α₁ : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁}
    (hinter : ∀ z : unitDisc, h₁ (φ z) = α₁ (h₁ z))
    {x : S} {n m : ℕ} {z w : unitDisc}
    (hxz : h z = α^[n] x) (hxw : h w = α^[m] x) :
    (⇑α₁.symm)^[n] (h₁ z) = (⇑α₁.symm)^[m] (h₁ w) := by
  have hinter_it : ∀ k : ℕ, ∀ u : unitDisc, h₁ (φ^[k] u) = α₁^[k] (h₁ u) := fun k u ↦ by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (φ u), hinter u]
  have symm_apply_it : ∀ k : ℕ, ∀ y : S₁, (⇑α₁.symm)^[k] (α₁^[k] y) = y := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', α₁.symm_apply_apply, ih]
  wlog hmn : m ≤ n generalizing n m z w
  · exact (this hxw hxz (le_of_not_ge hmn)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hz_eq : h z = h (φ^[k] w) := by
    rw [hxz, add_comm m k, Function.iterate_add_apply, ← hxw, hM.intertwine_iterate k w]
  have hzw : z = φ^[k] w := hM.injective_h hz_eq
  rw [hzw, hinter_it k w, Function.iterate_add_apply, symm_apply_it k (h₁ w)]

private lemma factorMap_eq (hM : IsHolomorphicModel φ S h α)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]
    {h₁ : unitDisc → S₁} {α₁ : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁}
    (hinter : ∀ z : unitDisc, h₁ (φ z) = α₁ (h₁ z))
    {x : S} {m : ℕ} {w : unitDisc} (hxw : h w = α^[m] x) :
    factorMap hM h₁ α₁ x = (⇑α₁.symm)^[m] (h₁ w) := by
  dsimp only [factorMap]
  have hspec := Classical.choose_spec (Classical.choose_spec (hM.exists_iterate_mem_range_h x))
  exact symm_iterate_h₁_eq_of_eq hM hinter hspec hxw

/-- Remark `\label{RM_factorization}` (universal factorization property of a holomorphic model):
if $(S, h, \alpha)$ is a holomorphic model for $\varphi$, $S_1$ is a $1$-dimensional complex
manifold, $h_1 : \mathbb{D} \to S_1$ is holomorphic, and $\alpha_1$ is an automorphism of $S_1$
satisfying $h_1 \circ \varphi = \alpha_1 \circ h_1$, then there exists a unique holomorphic map
$\eta : S \to S_1$ such that $\eta \circ h = h_1$ and $\eta \circ \alpha = \alpha_1 \circ \eta$.
-/
theorem factorization_of_isHolomorphicModel (hM : IsHolomorphicModel φ S h α)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
    {h₁ : unitDisc → S₁} (hh₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₁)
    (α₁ : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁) (hinter : ∀ z : unitDisc, h₁ (φ z) = α₁ (h₁ z)) :
    ∃! η : S → S₁, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) η ∧
      (∀ z : unitDisc, η (h z) = h₁ z) ∧ (∀ x : S, η (α x) = α₁ (η x)) := by
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : IsManifold 𝓘(ℂ) 1 S₁ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  have : Nonempty unitDisc := nonempty_unitDisc
  have hα_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) α := mdifferentiable_biholomorph α
  have hα₁_symm_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) α₁.symm := mdifferentiable_biholomorph α₁.symm
  have hα_it : ∀ k : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((⇑α)^[k]) := fun k ↦ by
    induction k with
    | zero => exact mdifferentiable_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact hα_mdiff.comp ih
  have hα₁_it : ∀ k : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((⇑α₁.symm)^[k]) := fun k ↦ by
    induction k with
    | zero => exact mdifferentiable_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact hα₁_symm_mdiff.comp ih
  have hcomm_symm : ∀ k : ℕ, ∀ y : S₁, (⇑α₁.symm)^[k] (α₁ y) = α₁ ((⇑α₁.symm)^[k] y) :=
    fun k y ↦ by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y,
          α₁.symm_apply_apply, α₁.apply_symm_apply]
  let η : S → S₁ := factorMap hM h₁ α₁
  have hη_h : ∀ z : unitDisc, η (h z) = h₁ z := fun z ↦ by
    dsimp only [η]
    exact factorMap_eq hM hinter (x := h z) (m := 0) (w := z) rfl
  have hη_alpha : ∀ x : S, η (α x) = α₁ (η x) := fun x ↦ by
    obtain ⟨n, z, hzx⟩ := hM.exists_iterate_mem_range_h x
    have hzα : h (φ z) = α^[n] (α x) := by
      rw [hM.intertwine z, hzx, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    dsimp only [η]
    rw [factorMap_eq hM hinter hzα, factorMap_eq hM hinter hzx, hinter z, hcomm_symm n (h₁ z)]
  have hη_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) η := fun x ↦ by
    obtain ⟨n, z, hzx⟩ := hM.exists_iterate_mem_range_h x
    let U : Set S := (⇑α)^[n] ⁻¹' Set.range h
    have hUo : IsOpen U := hM.isOpen_range_h.preimage (α.continuous.iterate n)
    have hxU : x ∈ U := ⟨z, hzx⟩
    have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFun h) (α^[n] x) := by
      have hOn := mdifferentiableOn_invFun_of_injective hM.mdifferentiable_h hM.injective_h
      have hU' : Set.range h ∈ 𝓝 (α^[n] x) := hM.isOpen_range_h.mem_nhds ⟨z, hzx⟩
      exact hOn.mdifferentiableAt hU'
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((⇑α₁.symm)^[n] ∘ h₁ ∘ Function.invFun h ∘ (⇑α)^[n]) x :=
      (hα₁_it n _).comp x ((hh₁ _).comp x (hinv.comp x (hα_it n x)))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hxU] with y ⟨w, hwy⟩
    have hinv_y : Function.invFun h (α^[n] y) = w := by
      rw [← hwy]
      exact Function.leftInverse_invFun hM.injective_h w
    simp only [Function.comp_apply, hinv_y]
    dsimp only [η]
    exact factorMap_eq hM hinter hwy
  refine ⟨η, ⟨hη_mdiff, hη_h, hη_alpha⟩, fun η' ⟨_, hη'_h, hη'_alpha⟩ ↦ ?_⟩
  ext x
  obtain ⟨n, z, hzx⟩ := hM.exists_iterate_mem_range_h x
  have hinter_η' : ∀ k : ℕ, ∀ y : S, η' (α^[k] y) = α₁^[k] (η' y) := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (α y), hη'_alpha y]
  have hEq : α₁^[n] (η' x) = α₁^[n] (η x) := by
    rw [← hinter_η' n x, ← hzx, hη'_h z, ← hη_h z, hzx]
    clear hzx
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (α x), hη_alpha x]
  exact (α₁.injective.iterate n) hEq

/-- Theorem `\label{Thm:uniqness}` (uniqueness): any two holomorphic models $(S_1, h_1, \alpha_1)$
and $(S_2, h_2, \alpha_2)$ of $\varphi \in \mathcal{U}(\mathbb{D})$ are uniquely isomorphic via a
biholomorphism $\eta : S_1 \simeq_m^\omega S_2$ satisfying $\eta \circ h_1 = h_2$ and
$\alpha_2 = \eta \circ \alpha_1 \circ \eta^{-1}$. -/
theorem holomorphicModel_unique {φ : UnivalentSelfMap unitDisc}
    {S₁ : Type*} [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
    {h₁ : unitDisc → S₁} {α₁ : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁}
    (hM₁ : IsHolomorphicModel φ S₁ h₁ α₁)
    {S₂ : Type*} [TopologicalSpace S₂] [T2Space S₂] [ChartedSpace ℂ S₂] [IsManifold 𝓘(ℂ) ω S₂]
    {h₂ : unitDisc → S₂} {α₂ : S₂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂}
    (hM₂ : IsHolomorphicModel φ S₂ h₂ α₂) :
    ∃! η : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂,
      (∀ z : unitDisc, η (h₁ z) = h₂ z) ∧
      (∀ x : S₁, α₂ (η x) = η (α₁ x)) ∧
      (∀ y : S₂, α₂ y = η (α₁ (η.symm y))) := by
  obtain ⟨η₁₂, ⟨hη₁₂_diff, hη₁₂_h, hη₁₂_α⟩, huniq₁₂⟩ :=
    hM₁.factorization_of_isHolomorphicModel hM₂.mdifferentiable_h α₂ hM₂.intertwine
  obtain ⟨η₂₁, ⟨hη₂₁_diff, hη₂₁_h, hη₂₁_α⟩, _⟩ :=
    hM₂.factorization_of_isHolomorphicModel hM₁.mdifferentiable_h α₁ hM₁.intertwine
  obtain ⟨_, _, huniq₁₁⟩ :=
    hM₁.factorization_of_isHolomorphicModel hM₁.mdifferentiable_h α₁ hM₁.intertwine
  obtain ⟨_, _, huniq₂₂⟩ :=
    hM₂.factorization_of_isHolomorphicModel hM₂.mdifferentiable_h α₂ hM₂.intertwine
  have hleft : η₂₁ ∘ η₁₂ = _root_.id := by
    have hA : (η₂₁ ∘ η₁₂) = _ := huniq₁₁ (η₂₁ ∘ η₁₂)
      ⟨hη₂₁_diff.comp hη₁₂_diff, fun z ↦ by simp [hη₁₂_h z, hη₂₁_h z],
        fun x ↦ by simp [hη₁₂_α x, hη₂₁_α (η₁₂ x)]⟩
    have hB : _root_.id = _ := huniq₁₁ _root_.id
      ⟨mdifferentiable_id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact hA.trans hB.symm
  have hright : η₁₂ ∘ η₂₁ = _root_.id := by
    have hA : (η₁₂ ∘ η₂₁) = _ := huniq₂₂ (η₁₂ ∘ η₂₁)
      ⟨hη₁₂_diff.comp hη₂₁_diff, fun z ↦ by simp [hη₂₁_h z, hη₁₂_h z],
        fun y ↦ by simp [hη₂₁_α y, hη₁₂_α (η₂₁ y)]⟩
    have hB : _root_.id = _ := huniq₂₂ _root_.id
      ⟨mdifferentiable_id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact hA.trans hB.symm
  have hbij : Function.Bijective η₁₂ :=
    Function.bijective_iff_has_inverse.mpr ⟨η₂₁, congrFun hleft, congrFun hright⟩
  let η : S₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₂ := biholomorph_of_bijective_mdifferentiable hη₁₂_diff hbij
  refine ⟨η, ⟨hη₁₂_h, fun x ↦ (hη₁₂_α x).symm, fun y ↦ ?_⟩, fun η' ⟨h1, h2, _⟩ ↦ ?_⟩
  · have h1 : η₁₂ (η.symm y) = y :=
      apply_biholomorph_of_bijective_mdifferentiable_symm hη₁₂_diff hbij y
    have h2 : η₁₂ (α₁ (η.symm y)) = α₂ (η₁₂ (η.symm y)) := hη₁₂_α (η.symm y)
    change α₂ y = η₁₂ (α₁ (η.symm y))
    rw [h2, h1]
  · ext x
    have hη'diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) η' := by
      have : IsManifold 𝓘(ℂ) 1 S₁ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
      have : IsManifold 𝓘(ℂ) 1 S₂ := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
      exact η'.mdifferentiable (by simp)
    exact congrFun (huniq₁₂ η' ⟨hη'diff, h1, fun a ↦ (h2 a).symm⟩) x

end FactorizationAndUniqueness

end IsHolomorphicModel

end HolomorphicModel

end Papers.arxiv_2311_04134

end
