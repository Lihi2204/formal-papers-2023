module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Continuous Gaussian Scale-Space, Differential Invariants, and Scale Invariance

Formalization of the continuous scale-space foundations from Parzer, Kirisits, and Scherzer,
*Uncertainty Quantification for Scale-Space Blob Detection* (`arXiv:2307.15489v1`):

* continuous function tubes `[uLow, uUpp]` and their convexity and nonemptiness;
* the continuous Gaussian scale-space representation `u(x, t) = (K_{t/2} ⋆ f)(x)` on `ℝ²`, its
  spatial smoothness, half-heat PDE `∂ₜ u = (1 / 2) Δ u`, and initial limit;
* classical Neumann scale-space solutions `IsClassicalNeumannScaleSpace` and `L²`-semigroup
  solutions `neumannScaleSpaceL2` on open domains `Ω ⊆ ℝ²`;
* scale-normalized spatial and temporal derivatives, the scale-normalized Laplacian, the
  space-time gradient `normGradST`, the continuous ULoG energy `ulogEnergyCont`, and the continuous
  TV-ULoG energy `normTVCont`;
* parabolic scale invariance of the scale-space representation, differential invariants, feature
  minima, and the continuous TV-ULoG variational problem (with bounded-domain witnesses and a
  disproof for the unrescaled-domain remark).

## Main declarations

* `Papers.«arxiv-2307.15489».functionTube`, `Papers.«arxiv-2307.15489».functionTube_def`,
  `Papers.«arxiv-2307.15489».mem_functionTube_iff`, `Papers.«arxiv-2307.15489».convex_functionTube`,
  `Papers.«arxiv-2307.15489».nonempty_functionTube_iff`: continuous tubes.
* `Papers.«arxiv-2307.15489».scaleSpaceRep`, `Papers.«arxiv-2307.15489».scaleSpaceRep_zero`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_of_pos`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_eq_integral`,
  `Papers.«arxiv-2307.15489».contDiff_scaleSpaceRep`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_solves_half_heat`,
  `Papers.«arxiv-2307.15489».tendsto_scaleSpaceRep_zero`: continuous Gaussian scale-space on `ℝ²`.
* `Papers.«arxiv-2307.15489».IsClassicalNeumannScaleSpace`,
  `Papers.«arxiv-2307.15489».isClassicalNeumannScaleSpace_const_ball`,
  `Papers.«arxiv-2307.15489».exists_nonconst_isClassicalNeumannScaleSpace_rect`,
  `Papers.«arxiv-2307.15489».neumannScaleSpaceL2`,
  `Papers.«arxiv-2307.15489».neumannScaleSpaceL2_zero`,
  `Papers.«arxiv-2307.15489».neumannScaleSpaceL2_hasDerivWithinAt`,
  `Papers.«arxiv-2307.15489».neumannScaleSpaceL2_const`: Neumann PDE and `L²`-semigroup on `Ω`.
* `Papers.«arxiv-2307.15489».normPartial`, `Papers.«arxiv-2307.15489».normLaplacian`,
  `Papers.«arxiv-2307.15489».normLaplacian_eq_sum_second_normPartial`,
  `Papers.«arxiv-2307.15489».normPartialTime`, `Papers.«arxiv-2307.15489».normGradST`,
  `Papers.«arxiv-2307.15489».ulogEnergyCont`, `Papers.«arxiv-2307.15489».ennulogEnergyCont`,
  `Papers.«arxiv-2307.15489».ofReal_ulogEnergyCont_eq_ennulogEnergyCont`,
  `Papers.«arxiv-2307.15489».normTVCont`, `Papers.«arxiv-2307.15489».ennormTVCont`,
  `Papers.«arxiv-2307.15489».ofReal_normTVCont_eq_ennormTVCont`,
  `Papers.«arxiv-2307.15489».normTVCont_eq_toReal_ennormTVCont`: differential invariants and
  continuous ULoG / TV energies.
* `Papers.«arxiv-2307.15489».rescaledImage`, `Papers.«arxiv-2307.15489».rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».scaleSpaceRep_rescaledImage`,
  `Papers.«arxiv-2307.15489».normPartial_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normLaplacian_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normPartialTime_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normGradST_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».ulogEnergyCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».ennulogEnergyCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normTVCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».ennormTVCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».ennormTVCont_univ_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normLaplacian_rescaledScaleSpace_isMinOn_iff`,
  `Papers.«arxiv-2307.15489».normLaplacian_rescaledScaleSpace_isLocalMinOn_iff`,
  `Papers.«arxiv-2307.15489».IsTVULoGAdmissible`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_univ`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_domain`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_domain_real`,
  `Papers.«arxiv-2307.15489».exists_nonconst_isTVULoGAdmissible_ball`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_ball_witness`,
  `Papers.«arxiv-2307.15489».erratum_scaleInvariance_unrescaledDomain`: parabolic scale
  invariance and witnesses.

## Source correspondence

* `\eqref{eq:tube}`: `Papers.«arxiv-2307.15489».functionTube`,
  `Papers.«arxiv-2307.15489».convex_functionTube`,
  `Papers.«arxiv-2307.15489».nonempty_functionTube_iff`.
* `\eqref{eq:continuous_scale_space}`: `Papers.«arxiv-2307.15489».scaleSpaceRep`,
  `Papers.«arxiv-2307.15489».IsClassicalNeumannScaleSpace`,
  `Papers.«arxiv-2307.15489».exists_nonconst_isClassicalNeumannScaleSpace_rect`,
  `Papers.«arxiv-2307.15489».neumannScaleSpaceL2`.
* `\eqref{eq:scale_normalized_derivative}`, `\eqref{eq:normalized_laplacian}`,
  `\eqref{eq:old_cost_function}`, `\eqref{eq:dnorm}`, `\eqref{eq:total_variation}`:
  `Papers.«arxiv-2307.15489».normPartial`, `Papers.«arxiv-2307.15489».normLaplacian`,
  `Papers.«arxiv-2307.15489».normLaplacian_eq_sum_second_normPartial`,
  `Papers.«arxiv-2307.15489».normPartialTime`, `Papers.«arxiv-2307.15489».normGradST`,
  `Papers.«arxiv-2307.15489».ulogEnergyCont`, `Papers.«arxiv-2307.15489».ennulogEnergyCont`,
  `Papers.«arxiv-2307.15489».normTVCont`, `Papers.«arxiv-2307.15489».ennormTVCont`.
* `\eqref{eq:tv_ulog}`, `\label{subsubsec:scale_invariance}`, and Remark (lines 509–527):
  `Papers.«arxiv-2307.15489».IsTVULoGAdmissible`, `Papers.«arxiv-2307.15489».rescaledImage`,
  `Papers.«arxiv-2307.15489».rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».normLaplacian_rescaledScaleSpace_isMinOn_iff`,
  `Papers.«arxiv-2307.15489».normLaplacian_rescaledScaleSpace_isLocalMinOn_iff`,
  `Papers.«arxiv-2307.15489».normTVCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».ennormTVCont_rescaledScaleSpace`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_univ`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_domain`,
  `Papers.«arxiv-2307.15489».tvUlogCont_scale_invariance_domain_real`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_15489

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Convolution ContDiff ENNReal NNReal Pointwise

/-! ### Section 1: Continuous tubes -/

/-- A continuous tube `[uLow, uUpp]` of functions `u : α → ℝ` satisfying `uLow x ≤ u x ≤ uUpp x`
pointwise. -/
def functionTube {α : Type*} (uLow uUpp : α → ℝ) : Set (α → ℝ) :=
  {u | ∀ x, uLow x ≤ u x ∧ u x ≤ uUpp x}

/-- Defining set expression for `functionTube`. -/
theorem functionTube_def {α : Type*} (uLow uUpp : α → ℝ) :
    functionTube uLow uUpp = {u | ∀ x, uLow x ≤ u x ∧ u x ≤ uUpp x} :=
  rfl

@[simp, grind =]
theorem mem_functionTube_iff {α : Type*} {uLow uUpp u : α → ℝ} :
    u ∈ functionTube uLow uUpp ↔ ∀ x, uLow x ≤ u x ∧ u x ≤ uUpp x :=
  Iff.rfl

/-- Characterization of `functionTube` as the pointwise order interval `Set.Icc uLow uUpp`. -/
theorem functionTube_eq_Icc {α : Type*} (uLow uUpp : α → ℝ) :
    functionTube uLow uUpp = Set.Icc uLow uUpp := by
  ext u
  simp only [mem_functionTube_iff, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩, fun ⟨h₁, h₂⟩ x ↦ ⟨h₁ x, h₂ x⟩⟩

/-- Every continuous tube `functionTube uLow uUpp` is convex. -/
theorem convex_functionTube {α : Type*} (uLow uUpp : α → ℝ) :
    Convex ℝ (functionTube uLow uUpp) := by
  rw [functionTube_eq_Icc]
  exact convex_Icc uLow uUpp

/-- A continuous tube `[uLow, uUpp]` is nonempty if and only if `uLow ≤ uUpp` pointwise. -/
theorem nonempty_functionTube_iff {α : Type*} {uLow uUpp : α → ℝ} :
    (functionTube uLow uUpp).Nonempty ↔ ∀ x, uLow x ≤ uUpp x := by
  refine ⟨fun ⟨u, hu⟩ x ↦ (hu x).1.trans (hu x).2, fun h ↦ ⟨uLow, fun x ↦ ⟨le_rfl, h x⟩⟩⟩

/-! ### Section 2: Continuous Gaussian scale-space representation -/

/-- The continuous Gaussian scale-space representation on `ℝ²`:
`u(x, t) = (K_{t/2} ⋆ f)(x)` for `t > 0`, and `u(x, t) = f(x)` for `t ≤ 0`. -/
def scaleSpaceRep (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if 0 < t then (TauCeti.heatKernel (t / 2) ⋆ f) x else f x

@[simp, grind =]
theorem scaleSpaceRep_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scaleSpaceRep f x 0 = f x := by
  simp [scaleSpaceRep]

/-- At nonpositive scale `t ≤ 0`, `scaleSpaceRep` reduces to the initial image `f`. -/
theorem scaleSpaceRep_of_nonpos {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : t ≤ 0) :
    scaleSpaceRep f x t = f x := by
  simp [scaleSpaceRep, not_lt.mpr ht]

/-- At positive scale `0 < t`, `scaleSpaceRep` equals convolution with
`TauCeti.heatKernel (t / 2)`. -/
theorem scaleSpaceRep_of_pos {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 < t) :
    scaleSpaceRep f x t = (TauCeti.heatKernel (t / 2) ⋆ f) x := by
  simp [scaleSpaceRep, ht]

/-- Explicit 2D heat kernel formula at time `t / 2`. -/
theorem heatKernel_two_dim_half (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel (t / 2) z = (2 * Real.pi * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num,
    show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring, Real.rpow_neg_one,
    show -‖z‖ ^ 2 / (4 * (t / 2)) = -‖z‖ ^ 2 / (2 * t) by ring]

/-- Integral formula for the 2D Gaussian scale-space representation at positive scale `0 < t`. -/
theorem scaleSpaceRep_eq_integral {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 < t) :
    scaleSpaceRep f x t =
      ∫ y, (2 * Real.pi * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) * f y := by
  rw [scaleSpaceRep_of_pos ht, convolution_def, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ContinuousLinearMap.lsmul_apply, heatKernel_two_dim_half]

/-- For `0 < t` and measurable essentially bounded `f`, `x ↦ scaleSpaceRep f x t` is smooth. -/
theorem contDiff_scaleSpaceRep {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ} (ht : 0 < t)
    (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, ‖f y‖ ≤ M) :
    ContDiff ℝ ∞ (fun x ↦ scaleSpaceRep f x t) := by
  have _ := hf
  have hfun : (fun x ↦ scaleSpaceRep f x t) = TauCeti.heatKernel (t / 2) ⋆ f := by
    ext x
    exact scaleSpaceRep_of_pos ht
  rw [hfun]
  exact TauCeti.contDiff_heatKernel_convolution (half_pos ht) hM

/-- For `0 < t` and measurable essentially bounded `f`, `scaleSpaceRep` solves the half-heat
equation `∂_t u(x, t) = (1 / 2) Δ_x u(x, t)`. -/
theorem scaleSpaceRep_solves_half_heat {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M t : ℝ} (ht : 0 < t)
    (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, ‖f y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ scaleSpaceRep f x s)
      ((1 / 2 : ℝ) * Δ (fun y ↦ scaleSpaceRep f y t) x) t := by
  have _ := hf
  have hheat := TauCeti.hasDerivAt_heatKernel_convolution (half_pos ht) hM x
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const (2 : ℝ)
  have hcomp := hheat.comp t hhalf
  dsimp only [Function.comp_def] at hcomp
  have hcongr : (fun s ↦ scaleSpaceRep f x s) =ᶠ[𝓝 t]
      fun s ↦ (TauCeti.heatKernel (s / 2) ⋆ f) x := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact scaleSpaceRep_of_pos hs
  have hlap : Δ (fun y ↦ scaleSpaceRep f y t) x = Δ (TauCeti.heatKernel (t / 2) ⋆ f) x :=
    congrArg (fun g : EuclideanSpace ℝ (Fin 2) → ℝ ↦ Δ g x)
      (funext fun _ ↦ scaleSpaceRep_of_pos ht)
  rw [hlap, mul_comm]
  exact hcomp.congr_of_eventuallyEq hcongr

/-- At every point of continuity `x₀` of measurable essentially bounded `f`, `scaleSpaceRep f x t`
converges to `f x₀` as `(t, x) → (0⁺, x₀)`. -/
theorem tendsto_scaleSpaceRep_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, ‖f y‖ ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ContinuousAt f x₀) :
    Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ scaleSpaceRep f p.2 p.1)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (f x₀)) := by
  have hbase := TauCeti.tendsto_heatKernel_convolution hf hM hx₀
  have hdiv : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] (0 / 2 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Set.mem_Ioi.2 (by linarith)
  have hfst : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 / 2)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0) := by
    simpa only [Function.comp_def, zero_div] using hdiv.comp tendsto_fst
  have hmap : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1 / 2, p.2))
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0 ×ˢ 𝓝 x₀) :=
    hfst.prodMk tendsto_snd
  refine (hbase.comp hmap).congr' ?_
  filter_upwards [(eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).prod_mk
    (Filter.univ_mem : ∀ᶠ _ : EuclideanSpace ℝ (Fin 2) in 𝓝 x₀, True)] with p ⟨hp, _⟩
  exact (scaleSpaceRep_of_pos hp).symm

/-- Classical solution predicate for the Neumann Gaussian scale-space PDE on an open domain
`Ω ⊆ ℝ²` with unit boundary normal field `ν`: joint smoothness on `Ω × (0, ∞)`,
`∂_t u = (1 / 2) Δ_x u` on `Ω × (0, ∞)`, initial datum `u(·, 0) = f` on `Ω` with right limit as
`t → 0⁺`, and vanishing normal derivative `∂_ν u(x, t) = 0` on `∂Ω × (0, ∞)`. -/
structure IsClassicalNeumannScaleSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop where
  /-- Joint smoothness on `Ω × (0, ∞)`. -/
  smooth_on : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2)
    ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Set.Ioi (0 : ℝ))
  /-- Half-heat diffusion equation `∂_t u(x, t) = (1 / 2) Δ_x u(x, t)` on `Ω × (0, ∞)`. -/
  pde : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∀ t ∈ Set.Ioi (0 : ℝ),
    HasDerivAt (fun τ ↦ u x τ) ((1 / 2 : ℝ) * Δ (fun y ↦ u y t) x) t
  /-- Initial value `u(x, 0) = f(x)` for `x ∈ Ω`. -/
  initial_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), u x 0 = f x
  /-- Right limit `u(x, t) → f(x)` as `t → 0⁺` for `x ∈ Ω`. -/
  initial_tendsto : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 (f x))
  /-- Unit-length normal field on `frontier Ω`. -/
  normal_unit : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖ν x‖ = 1
  /-- Homogeneous Neumann boundary condition `∂_ν u(x, t) = 0` on `frontier Ω × (0, ∞)`. -/
  neumann : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∀ t ∈ Set.Ioi (0 : ℝ),
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y ↦ u y t) D (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) x ∧
        D (ν x) = 0

/-- Constant functions satisfy `IsClassicalNeumannScaleSpace` on any open ball `B(0, R)` (`R > 0`)
with non-empty boundary `S(0, R)` and outward unit normal `ν(x) = R⁻¹ • x`. -/
theorem isClassicalNeumannScaleSpace_const_ball {R : ℝ} (hR : 0 < R) (c : ℝ) :
    IsClassicalNeumannScaleSpace
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩
      (fun x ↦ R⁻¹ • x) (fun _ ↦ c) (fun _ _ ↦ c) where
  smooth_on := contDiffOn_const
  pde := fun _ _ _ _ ↦ by
    simpa [laplacian_const] using hasDerivAt_const _ c
  initial_eq := fun _ _ ↦ rfl
  initial_tendsto := fun _ _ ↦ tendsto_const_nhds
  normal_unit := fun x hx ↦ by
    change x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) at hx
    rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx, inv_mul_cancel₀ hR.ne']
  neumann := fun x _ _ _ ↦ ⟨0, (hasFDerivAt_const c x).hasFDerivWithinAt, rfl⟩

/-- Non-constant bounded-domain witness for `IsClassicalNeumannScaleSpace`: on the bounded open
rectangle `Ω = (0, π) × (0, π)` with outward unit normal `ν` on all four open boundary faces,
`u(x, t) = exp(-t / 2) cos(x₀)` is spatially non-constant at every time `t`, strictly
time-varying on `Ω × (0, ∞)`, and satisfies `IsClassicalNeumannScaleSpace Ω ν f u` for
`f(x) = cos(x₀)`. -/
theorem exists_nonconst_isClassicalNeumannScaleSpace_rect :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨{x | x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioo 0 Real.pi},
        (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      if x 0 = 0 then -EuclideanSpace.single 0 1
      else if x 0 = Real.pi then EuclideanSpace.single 0 1
      else if x 1 ≤ 0 then -EuclideanSpace.single 1 1
      else EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (x 0)
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x t ↦ Real.exp (-t / 2) * Real.cos (x 0)
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t, ∃ x ∈ Ω, ∃ y ∈ Ω, u x t ≠ u y t) ∧
      (∃ x ∈ Ω, ∃ t₁ ∈ Set.Ioi (0 : ℝ), ∃ t₂ ∈ Set.Ioi (0 : ℝ), u x t₁ ≠ u x t₂) ∧
      IsClassicalNeumannScaleSpace Ω ν f u := by
  dsimp only
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (Real.pi / 4) + EuclideanSpace.single 1 (Real.pi / 2)
  let p₂ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (Real.pi / 2) + EuclideanSpace.single 1 (Real.pi / 2)
  have hfd_u : ∀ x t, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-t / 2) * Real.cos (y 0))
      ((-Real.exp (-t / 2) * Real.sin (x 0)) • L₀) x := fun x t ↦ by
    have hcos := (Real.hasDerivAt_cos (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
    simpa [L₀, smul_smul, mul_assoc, mul_neg, neg_mul] using hcos.const_mul (Real.exp (-t / 2))
  have hp₁c : p₁ 0 = Real.pi / 4 ∧ p₁ 1 = Real.pi / 2 := ⟨by simp [p₁], by simp [p₁]⟩
  have hp₂c : p₂ 0 = Real.pi / 2 ∧ p₂ 1 = Real.pi / 2 := ⟨by simp [p₂], by simp [p₂]⟩
  have hp₁ : p₁ ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioo 0 Real.pi} := by
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hp₁c.1, hp₁c.2]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hp₂ : p₂ ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioo 0 Real.pi} := by
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hp₂c.1, hp₂c.2]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  refine ⟨Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2 * Real.pi, fun x hx ↦ ?_⟩,
    fun t ↦ ⟨p₁, hp₁, p₂, hp₂, ?_⟩, ⟨p₁, hp₁, 1, one_pos, 2, two_pos, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      have h0 : x 0 ^ 2 ≤ Real.pi ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_pos hx.1.1, abs_of_pos Real.pi_pos]; exact hx.1.2.le)
      have h1 : x 1 ^ 2 ≤ Real.pi ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_pos hx.2.1, abs_of_pos Real.pi_pos]; exact hx.2.2.le)
      nlinarith [sq_nonneg Real.pi]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · rw [hp₁c.1, hp₂c.1, Real.cos_pi_div_two, mul_zero]
    exact mul_ne_zero (Real.exp_pos _).ne' (by rw [Real.cos_pi_div_four]; positivity)
  · rw [hp₁c.1]; intro heq
    have hc : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
    linarith [Real.exp_injective (mul_right_cancel₀ hc heq)]
  · refine ⟨((Real.contDiff_exp.comp (contDiff_snd.neg.div_const 2)).mul
        (Real.contDiff_cos.comp (L₀.contDiff.comp contDiff_fst))).contDiffOn,
      fun x _ t _ ↦ ?_, fun x _ ↦ by simp, fun x _ ↦ ?_,
      fun _ _ ↦ by split_ifs <;> simp [PiLp.norm_single],
      fun x _ t _ ↦ ⟨(-Real.exp (-t / 2) * Real.sin (x 0)) • L₀, (hfd_u x t).hasFDerivWithinAt, by
        split_ifs with h0 hpi
        · simp [h0]
        · simp [hpi]
        · simp [L₀]
        · simp [L₀]⟩⟩
    · have hfd_map : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-t / 2) * Real.cos (y 0)) =
          fun y ↦ (-Real.exp (-t / 2) * Real.sin (y 0)) • L₀ := funext fun y ↦ (hfd_u y t).fderiv
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-t / 2) * Real.cos (y 0))) x :=
        hfd_map ▸ ((Real.differentiableAt_sin.comp x L₀.differentiableAt).const_mul _).smul_const L₀
      have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -Real.exp (-t / 2) * Real.sin (y 0))
          ((-Real.exp (-t / 2) * Real.cos (x 0)) • L₀) x := by
        have hsin := (Real.hasDerivAt_sin (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
        simpa [L₀, smul_smul, mul_assoc, neg_mul] using hsin.const_mul (-Real.exp (-t / 2))
      have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-t / 2) * Real.cos (y 0)) x =
          -Real.exp (-t / 2) * Real.cos (x 0) := by
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff1,
          Fin.sum_univ_two, hfd_map]
        have h0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ((-Real.exp (-t / 2) * Real.sin (z 0)) • L₀) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
            fun z ↦ -Real.exp (-t / 2) * Real.sin (z 0) := by ext z; simp [L₀]
        have h1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
            ((-Real.exp (-t / 2) * Real.sin (z 0)) • L₀) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
            fun _ ↦ 0 := by ext z; simp [L₀]
        rw [h0, h1, hs.fderiv]
        simp [L₀]
      rw [hlap]
      have hlin : HasDerivAt (fun τ : ℝ ↦ -τ / 2) (-1 / 2 : ℝ) t := by
        simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (2 : ℝ)
      exact ((hlin.exp).mul_const (Real.cos (x 0))).congr_deriv (by ring)
    · have hcont : ContinuousAt (fun τ : ℝ ↦ Real.exp (-τ / 2) * Real.cos (x 0)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The `L²`-semigroup scale-space evolution on an open domain `Ω ⊆ ℝ²`:
`u(t) = exp((t / 2) Δ_{N,2}) f`. -/
def neumannScaleSpaceL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (t : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.PDE.neumannSemigroupL2 Ω (t / 2) f

/-- Unfolding identity for `neumannScaleSpaceL2`. -/
theorem neumannScaleSpaceL2_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) (t : ℝ≥0) :
    neumannScaleSpaceL2 Ω f t = TauCeti.PDE.neumannSemigroupL2 Ω (t / 2) f :=
  rfl

@[simp, grind =]
theorem neumannScaleSpaceL2_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    neumannScaleSpaceL2 Ω f 0 = f := by
  rw [neumannScaleSpaceL2_def, zero_div,
    ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.map_zero_apply]

/-- Semigroup property of `neumannScaleSpaceL2`. -/
theorem neumannScaleSpaceL2_add (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) (s t : ℝ≥0) :
    neumannScaleSpaceL2 Ω f (s + t) =
      neumannScaleSpaceL2 Ω (neumannScaleSpaceL2 Ω f t) s := by
  rw [neumannScaleSpaceL2_def, neumannScaleSpaceL2_def, neumannScaleSpaceL2_def,
    add_div, ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.map_add_apply]

/-- The `L²`-semigroup scale-space evolution preserves the domain of `neumannLaplacianL2 Ω`. -/
theorem neumannScaleSpaceL2_mem_domain (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : f ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain) (t : ℝ≥0) :
    neumannScaleSpaceL2 Ω f t ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain := by
  let S := (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hdom : S.domain = (TauCeti.PDE.neumannLaplacianL2 Ω).domain := by
    rw [← S.generator_domain, TauCeti.PDE.neumannSemigroupL2_generator Ω]
  rw [← hdom] at hf ⊢
  rw [neumannScaleSpaceL2_def,
    ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact S.map_mem_domain (t / 2) hf

private lemma generator_apply_neumannSemigroupL2 (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu₁ : u ∈ (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.domain)
    (hu₂ : u ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain) :
    (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.generator
      ⟨u, by
        rw [(TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.generator_domain]
        exact hu₁⟩ =
      TauCeti.PDE.neumannLaplacianL2 Ω ⟨u, hu₂⟩ := by
  have hgen : (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup.generator =
      TauCeti.PDE.neumannLaplacianL2 Ω :=
    TauCeti.PDE.neumannSemigroupL2_generator Ω
  apply (LinearPMap.ext_iff.mp hgen).2

/-- On `(TauCeti.PDE.neumannLaplacianL2 Ω).domain`, the semigroup evolution `neumannScaleSpaceL2`
is differentiable within `[0, ∞)` with derivative `(1 / 2) • neumannLaplacianL2 Ω`. -/
theorem neumannScaleSpaceL2_hasDerivWithinAt (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : f ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ neumannScaleSpaceL2 Ω f s.toNNReal)
      ((1 / 2 : ℝ) • TauCeti.PDE.neumannLaplacianL2 Ω
        ⟨neumannScaleSpaceL2 Ω f t.toNNReal, neumannScaleSpaceL2_mem_domain Ω hf t.toNNReal⟩)
      (Set.Ici 0) t := by
  let S := (TauCeti.PDE.neumannSemigroupL2 Ω).toStronglyContinuousSemigroup
  have hdom : S.domain = (TauCeti.PDE.neumannLaplacianL2 Ω).domain := by
    rw [← S.generator_domain, TauCeti.PDE.neumannSemigroupL2_generator Ω]
  have hfS : f ∈ S.domain := hdom ▸ hf
  have hnn : ∀ s : ℝ, (s / 2).toNNReal = s.toNNReal / 2 := fun s ↦ by
    ext
    simp only [Real.coe_toNNReal', NNReal.coe_div, NNReal.coe_ofNat]
    rcases le_total s 0 with hs | hs
    · simp [hs, div_nonpos_of_nonpos_of_nonneg hs zero_le_two]
    · simp [hs, div_nonneg hs zero_le_two]
  have heq : ∀ s : ℝ, neumannScaleSpaceL2 Ω f s.toNNReal = S.realOperator (s / 2) f := fun s ↦ by
    rw [neumannScaleSpaceL2_def, S.realOperator_def, hnn s,
      ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have horb := S.realOperator_hasDerivWithinAt_Ici ⟨f, hfS⟩ (div_nonneg ht zero_le_two)
  have hdiv : HasDerivWithinAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) (Set.Ici 0) t := by
    simpa [one_div] using ((hasDerivAt_id t).div_const (2 : ℝ)).hasDerivWithinAt
  have hcomp := horb.scomp t hdiv (fun s hs ↦ div_nonneg hs zero_le_two)
  dsimp only [Function.comp_def] at hcomp
  have hderiv :
      S.generator ⟨S.realOperator (t / 2) f, by
        rw [S.generator_domain]
        exact S.realOperator_mem_domain hfS⟩ =
        TauCeti.PDE.neumannLaplacianL2 Ω
          ⟨neumannScaleSpaceL2 Ω f t.toNNReal, neumannScaleSpaceL2_mem_domain Ω hf t.toNNReal⟩ := by
    rw [generator_apply_neumannSemigroupL2 Ω (S.realOperator_mem_domain hfS)
      (hdom ▸ S.realOperator_mem_domain hfS)]
    congr 1
    exact Subtype.ext (heq t).symm
  rw [← hderiv]
  exact hcomp.congr (fun s _ ↦ heq s) (heq t)

/-- At positive times `0 < t`, `neumannScaleSpaceL2` satisfies the two-sided evolution equation
`∂_t u(t) = (1 / 2) Δ_{N,2} u(t)` on `(TauCeti.PDE.neumannLaplacianL2 Ω).domain`. -/
theorem neumannScaleSpaceL2_hasDerivAt (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hf : f ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ neumannScaleSpaceL2 Ω f s.toNNReal)
      ((1 / 2 : ℝ) • TauCeti.PDE.neumannLaplacianL2 Ω
        ⟨neumannScaleSpaceL2 Ω f t.toNNReal, neumannScaleSpaceL2_mem_domain Ω hf t.toNNReal⟩)
      t :=
  (neumannScaleSpaceL2_hasDerivWithinAt Ω hf ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Non-vacuity witness on bounded / finite-measure open domains `Ω`: constant `L²(Ω)` functions
lie in `(TauCeti.PDE.neumannLaplacianL2 Ω).domain`, have zero Neumann Laplacian, and are fixed by
`neumannScaleSpaceL2 Ω t`. -/
theorem neumannScaleSpaceL2_const (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ (⊤ : ℝ≥0∞)) (c : ℝ) (t : ℝ≥0) :
    let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.mpr hΩ
    let cLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (memLp_const c).toLp (fun _ ↦ c)
    neumannScaleSpaceL2 Ω cLp t = cLp ∧
      ∃ hc : cLp ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain,
        TauCeti.PDE.neumannLaplacianL2 Ω ⟨cLp, hc⟩ = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hΩ
  let cLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (memLp_const c).toLp (fun _ ↦ c)
  have hfix : neumannScaleSpaceL2 Ω cLp t = cLp :=
    TauCeti.PDE.neumannSemigroupL2_const Ω hΩ c (t / 2)
  let cW : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const c
  have hcW : TauCeti.W1p.value cW = cLp := TauCeti.W1p.value_const c
  have hW : cW = TauCeti.PDE.neumannResolventW1p Ω one_pos cLp :=
    TauCeti.PDE.eq_neumannResolventW1p Ω one_pos fun v ↦ by
      rw [TauCeti.PDE.neumannForm_apply, TauCeti.W1p.gradient_const, inner_zero_left, zero_add,
        one_mul, hcW]
  have hres : TauCeti.PDE.neumannResolventL2 Ω one_pos cLp = cLp := by
    rw [TauCeti.PDE.neumannResolventL2_apply, ← hW, hcW]
  have hmem : cLp ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain := by
    rw [← hres]
    exact TauCeti.PDE.neumannResolventL2_mem_domain Ω cLp
  have hlap : TauCeti.PDE.neumannLaplacianL2 Ω ⟨cLp, hmem⟩ = 0 := by
    have h0 := TauCeti.PDE.neumannLaplacianL2_apply_resolvent_one Ω cLp
    have hsub : (⟨TauCeti.PDE.neumannResolventL2 Ω one_pos cLp,
        TauCeti.PDE.neumannResolventL2_mem_domain Ω cLp⟩ :
        (TauCeti.PDE.neumannLaplacianL2 Ω).domain) = ⟨cLp, hmem⟩ := Subtype.ext hres
    rw [hsub, hres, sub_self] at h0
    exact h0
  exact ⟨hfix, hmem, hlap⟩

/-- Bounded open domains have finite Lebesgue measure, so `neumannScaleSpaceL2_const` applies. -/
theorem neumannScaleSpaceL2_const_of_isBounded (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (c : ℝ) (t : ℝ≥0) :
    let : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    let cLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (memLp_const c).toLp (fun _ ↦ c)
    neumannScaleSpaceL2 Ω cLp t = cLp ∧
      ∃ hc : cLp ∈ (TauCeti.PDE.neumannLaplacianL2 Ω).domain,
        TauCeti.PDE.neumannLaplacianL2 Ω ⟨cLp, hc⟩ = 0 :=
  neumannScaleSpaceL2_const Ω hΩ.measure_lt_top.ne c t

/-! ### Section 3: Scale-normalized differential invariants -/

/-- Scale-normalized spatial partial derivative `\tilde{∂}_{x_i} u(x, t) = √t ∂_{x_i} u(x, t)`
on `ℝ²`. -/
def normPartial (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  √t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)

/-- Unfolding identity for `normPartial`. -/
theorem normPartial_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normPartial u i x t = √t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1) := rfl

/-- Scale-normalized Laplacian `\tilde{Δ} u(x, t) = t Δ_x u(x, t)` on `ℝ²`. -/
def normLaplacian (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := t * Δ (fun y ↦ u y t) x

/-- Unfolding identity for `normLaplacian`. -/
theorem normLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normLaplacian u x t = t * Δ (fun y ↦ u y t) x := rfl

/-- For `0 ≤ t` and `u(·, t)` of class `C²`, the scale-normalized Laplacian equals the sum of the
iterated scale-normalized spatial partial derivatives:
`t Δ u(x, t) = \tilde{∂}_{x₁}² u(x, t) + \tilde{∂}_{x₂}² u(x, t)`. -/
theorem normLaplacian_eq_sum_second_normPartial
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t)
    (hu : ContDiff ℝ 2 (fun y ↦ u y t)) :
    normLaplacian u x t =
      ∑ i : Fin 2,
        √t * fderiv ℝ (fun y ↦ normPartial u i y t) x (EuclideanSpace.single i 1) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y t)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [normLaplacian_def,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hclm : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single i 1)) x :=
    hdiff.clm_apply (differentiableAt_const _)
  have hfun : (fun y ↦ normPartial u i y t) =
      fun y ↦ √t * fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single i 1) := rfl
  rw [hfun, fderiv_const_mul hclm, smul_apply, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt ht, EuclideanSpace.basisFun_apply]

/-- Scale-normalized temporal partial derivative `\tilde{∂}_t u(x, t) = t ∂_t u(x, t)`. -/
def normPartialTime (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := t * deriv (fun s ↦ u x s) t

/-- Unfolding identity for `normPartialTime`. -/
theorem normPartialTime_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normPartialTime u x t = t * deriv (fun s ↦ u x s) t := rfl

/-- Scale-normalized space-time gradient
`\tilde{∇}_{x, t} u(x, t) = (\tilde{∂}_{x₁} u, \tilde{∂}_{x₂} u, \tilde{∂}_t u) ∈ ℝ³`. -/
def normGradST (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![normPartial u 0 x t, normPartial u 1 x t, normPartialTime u x t]

@[simp, grind =]
theorem normGradST_apply_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : normGradST u x t 0 = normPartial u 0 x t := rfl

@[simp, grind =]
theorem normGradST_apply_one (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : normGradST u x t 1 = normPartial u 1 x t := rfl

@[simp, grind =]
theorem normGradST_apply_two (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : normGradST u x t 2 = normPartialTime u x t := rfl

/-- Squared Euclidean norm of `normGradST u x t`. -/
theorem norm_normGradST_sq (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖normGradST u x t‖ ^ 2 =
      normPartial u 0 x t ^ 2 + normPartial u 1 x t ^ 2 + normPartialTime u x t ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- Continuous scale-normalized total variation on `D × (0, ∞)`:
`\tilde{TV}(w) = ∫_{D × (0, ∞)} ‖\tilde{∇}_{x, t} w(x, t)‖ dx dt`. -/
def normTVCont (D : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : ℝ :=
  ∫ p in D ×ˢ Set.Ioi (0 : ℝ), ‖normGradST w p.1 p.2‖

/-- Unfolding identity for `normTVCont`. -/
theorem normTVCont_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    normTVCont D w = ∫ p in D ×ˢ Set.Ioi (0 : ℝ), ‖normGradST w p.1 p.2‖ := rfl

/-- `normTVCont` is always nonnegative. -/
theorem normTVCont_nonneg (D : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : 0 ≤ normTVCont D w :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Extended-nonnegative-real continuous scale-normalized total variation on `D × (0, ∞)`:
`\tilde{TV}_{ℝ≥0∞}(w) = ∫⁻_{D × (0, ∞)} ENNReal.ofReal ‖\tilde{∇}_{x, t} w(x, t)‖ dx dt`. -/
def ennormTVCont (D : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in D ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal ‖normGradST w p.1 p.2‖

/-- Unfolding identity for `ennormTVCont`. -/
theorem ennormTVCont_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ennormTVCont D w = ∫⁻ p in D ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal ‖normGradST w p.1 p.2‖ := rfl

/-- Under `IntegrableOn` of `‖normGradST w‖` on `D × (0, ∞)`, `ENNReal.ofReal (normTVCont D w)`
coincides with `ennormTVCont D w`. -/
theorem ofReal_normTVCont_eq_ennormTVCont {D : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hw : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖normGradST w p.1 p.2‖)
      (D ×ˢ Set.Ioi (0 : ℝ)) volume) :
    ENNReal.ofReal (normTVCont D w) = ennormTVCont D w :=
  ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun _ ↦ norm_nonneg _)

/-- Under `IntegrableOn` of `‖normGradST w‖` on `D × (0, ∞)`, `normTVCont D w` equals
`(ennormTVCont D w).toReal`. -/
theorem normTVCont_eq_toReal_ennormTVCont {D : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hw : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖normGradST w p.1 p.2‖)
      (D ×ˢ Set.Ioi (0 : ℝ)) volume) :
    normTVCont D w = (ennormTVCont D w).toReal := by
  rw [← ofReal_normTVCont_eq_ennormTVCont hw, ENNReal.toReal_ofReal (normTVCont_nonneg D w)]

/-- Continuous ULoG energy `J(u) = ∫_{D × (0, ∞)} (\tilde{Δ} u(x, t))^2 dx dt`. -/
def ulogEnergyCont (D : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : ℝ :=
  ∫ p in D ×ˢ Set.Ioi (0 : ℝ), normLaplacian u p.1 p.2 ^ 2

/-- Unfolding identity for `ulogEnergyCont`. -/
theorem ulogEnergyCont_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ulogEnergyCont D u = ∫ p in D ×ˢ Set.Ioi (0 : ℝ), normLaplacian u p.1 p.2 ^ 2 := rfl

/-- `ulogEnergyCont` is always nonnegative. -/
theorem ulogEnergyCont_nonneg (D : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : 0 ≤ ulogEnergyCont D u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-nonnegative-real continuous ULoG energy on `D × (0, ∞)`:
`J_{ℝ≥0∞}(u) = ∫⁻_{D × (0, ∞)} ENNReal.ofReal ((\tilde{Δ} u(x, t))^2) dx dt`. -/
def ennulogEnergyCont (D : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in D ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal (normLaplacian u p.1 p.2 ^ 2)

/-- Unfolding identity for `ennulogEnergyCont`. -/
theorem ennulogEnergyCont_def (D : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ennulogEnergyCont D u =
      ∫⁻ p in D ×ˢ Set.Ioi (0 : ℝ), ENNReal.ofReal (normLaplacian u p.1 p.2 ^ 2) := rfl

/-- Under `IntegrableOn` of `normLaplacian u ^ 2` on `D × (0, ∞)`,
`ENNReal.ofReal (ulogEnergyCont D u)` coincides with `ennulogEnergyCont D u`. -/
theorem ofReal_ulogEnergyCont_eq_ennulogEnergyCont {D : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2 ^ 2)
      (D ×ˢ Set.Ioi (0 : ℝ)) volume) :
    ENNReal.ofReal (ulogEnergyCont D u) = ennulogEnergyCont D u :=
  ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun _ ↦ sq_nonneg _)

/-! ### Section 4: Parabolic scale invariance -/

/-- Parabolically rescaled image `f_s(x) = f(x / √s)`. -/
def rescaledImage (s : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := f ((√s)⁻¹ • x)

/-- Unfolding identity for `rescaledImage`. -/
theorem rescaledImage_def (s : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : rescaledImage s f x = f ((√s)⁻¹ • x) := rfl

/-- Parabolically rescaled scale-space function `u_s(x, t) = u(x / √s, t / s)`. -/
def rescaledScaleSpace (s : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ := u ((√s)⁻¹ • x) (t / s)

/-- Unfolding identity for `rescaledScaleSpace`. -/
theorem rescaledScaleSpace_def (s : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    rescaledScaleSpace s u x t = u ((√s)⁻¹ • x) (t / s) := rfl

/-- Parabolic scaling commutes with the continuous Gaussian scale-space representation:
`scaleSpaceRep (rescaledImage s f) x t = rescaledScaleSpace s (scaleSpaceRep f) x t` for `0 < s`. -/
theorem scaleSpaceRep_rescaledImage {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    scaleSpaceRep (rescaledImage s f) x t = rescaledScaleSpace s (scaleSpaceRep f) x t := by
  rw [rescaledScaleSpace_def]
  rcases le_or_gt t 0 with ht | ht
  · have hts : t / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hs.le
    rw [scaleSpaceRep_of_nonpos ht, scaleSpaceRep_of_nonpos hts, rescaledImage_def]
  · have hts : 0 < t / s := div_pos ht hs
    have hst : 0 < √s := Real.sqrt_pos.mpr hs
    rw [scaleSpaceRep_of_pos ht, scaleSpaceRep_of_pos hts, convolution_def, convolution_def]
    have hsub := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.heatKernel (t / 2) y * rescaledImage s f (x - y)) (√s) (hR := hst.le)
    rw [finrank_euclideanSpace_fin, Real.sq_sqrt hs.le, smul_eq_mul] at hsub
    have heq :
        ∫ z : EuclideanSpace ℝ (Fin 2),
            TauCeti.heatKernel (t / 2) (√s • z) * rescaledImage s f (x - √s • z) =
          s⁻¹ * ∫ z : EuclideanSpace ℝ (Fin 2),
            TauCeti.heatKernel (t / 2 / s) z * f ((√s)⁻¹ • x - z) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hK : TauCeti.heatKernel (t / 2) (√s • z) =
          s⁻¹ * TauCeti.heatKernel (t / 2 / s) z := by
        have hm : TauCeti.heatKernel (s * (t / 2 / s)) (√s • z) =
            (√s)⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) *
              TauCeti.heatKernel (t / 2 / s) ((√s)⁻¹ • (√s • z)) :=
          TauCeti.heatKernel_mul_eq_mul_heatKernel_smul hs.le (√s • z)
        rw [finrank_euclideanSpace_fin, mul_div_cancel₀ _ hs.ne', smul_smul,
          inv_mul_cancel₀ hst.ne', one_smul, inv_pow, Real.sq_sqrt hs.le] at hm
        exact hm
      have hfarg : rescaledImage s f (x - √s • z) = f ((√s)⁻¹ • x - z) := by
        rw [rescaledImage_def, smul_sub, smul_smul, inv_mul_cancel₀ hst.ne', one_smul]
      dsimp only
      rw [hK, hfarg]
      ring
    rw [heq] at hsub
    have hmul := congrArg (s * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne',
      one_mul] at hmul
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, div_right_comm] using hmul.symm

/-- Scale invariance of `normPartial` for `0 < s`. -/
theorem normPartial_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normPartial (rescaledScaleSpace s u) i x t = normPartial u i ((√s)⁻¹ • x) (t / s) := by
  have hfder : fderiv ℝ (fun y ↦ rescaledScaleSpace s u y t) x =
      (√s)⁻¹ • fderiv ℝ (fun z ↦ u z (t / s)) ((√s)⁻¹ • x) :=
    fderiv_comp_smul (x := x) (f := fun z ↦ u z (t / s)) (√s)⁻¹
  rw [normPartial_def, normPartial_def, hfder, smul_apply,
    smul_eq_mul, ← mul_assoc, mul_comm √t (√s)⁻¹]
  rcases le_total t 0 with ht | ht
  · have hts : t / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hs.le
    rw [Real.sqrt_eq_zero_of_nonpos ht, Real.sqrt_eq_zero_of_nonpos hts, mul_zero]
  · rw [Real.sqrt_div ht]
    ring

/-- Scale invariance of `normLaplacian` for `0 < s`. -/
theorem normLaplacian_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normLaplacian (rescaledScaleSpace s u) x t = normLaplacian u ((√s)⁻¹ • x) (t / s) := by
  have hlap : Δ (fun y ↦ rescaledScaleSpace s u y t) x =
      ((√s)⁻¹) ^ 2 * Δ (fun z ↦ u z (t / s)) ((√s)⁻¹ • x) :=
    congrFun (TauCeti.laplacian_comp_smul_right (√s)⁻¹ (fun z ↦ u z (t / s))) x
  rw [normLaplacian_def, normLaplacian_def, hlap, inv_pow, Real.sq_sqrt hs.le,
    ← mul_assoc, mul_comm t s⁻¹, ← div_eq_inv_mul]

/-- Scale invariance of `normPartialTime` for `0 < s`. -/
theorem normPartialTime_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normPartialTime (rescaledScaleSpace s u) x t = normPartialTime u ((√s)⁻¹ • x) (t / s) := by
  have hfun : (fun τ ↦ rescaledScaleSpace s u x τ) =
      fun τ ↦ (fun r ↦ u ((√s)⁻¹ • x) r) (s⁻¹ * τ) := by
    ext τ
    simp only [rescaledScaleSpace_def, div_eq_inv_mul]
  rw [normPartialTime_def, normPartialTime_def, hfun, deriv_comp_mul_left, smul_eq_mul,
    div_eq_mul_inv]
  field_simp [hs.ne']

/-- Scale invariance of `normGradST` for `0 < s`. -/
theorem normGradST_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    normGradST (rescaledScaleSpace s w) x t = normGradST w ((√s)⁻¹ • x) (t / s) := by
  ext i
  fin_cases i
  · exact normPartial_rescaledScaleSpace hs w 0 x t
  · exact normPartial_rescaledScaleSpace hs w 1 x t
  · exact normPartialTime_rescaledScaleSpace hs w x t

private def parabolicRescaleEquiv {s : ℝ} (hs : 0 < s) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ((Homeomorph.smul (Units.mk0 (√s) (Real.sqrt_pos.mpr hs).ne')).toMeasurableEquiv).prodCongr
    ((Homeomorph.smul (Units.mk0 s hs.ne')).toMeasurableEquiv)

private lemma restrict_volume_parabolicRescale {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)).restrict (D ×ˢ Set.Ioi (0 : ℝ)) =
      ENNReal.ofReal (s ^ 2) •
        Measure.map (parabolicRescaleEquiv hs)
          (volume.restrict (((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ))) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  let e₁ : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smul (Units.mk0 (√s) hst.ne')).toMeasurableEquiv
  let e₂ : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 s hs.ne')).toMeasurableEquiv
  have hmap₁ : Measure.map e₁ (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal s⁻¹ • volume := by
    change Measure.map (fun x ↦ √s • x) volume = _
    rw [Measure.map_addHaar_smul volume hst.ne', finrank_euclideanSpace_fin,
      Real.sq_sqrt hs.le, abs_of_pos (inv_pos.mpr hs)]
  have hmap₂ : Measure.map e₂ (volume : Measure ℝ) = ENNReal.ofReal s⁻¹ • volume := by
    change Measure.map (fun t ↦ s • t) volume = _
    rw [Measure.map_addHaar_smul volume hs.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hs)]
  have hmape : Measure.map (parabolicRescaleEquiv hs)
      (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      ENNReal.ofReal (s ^ 2)⁻¹ • volume := by
    change Measure.map (Prod.map e₁ e₂) (volume.prod volume) = _
    rw [← Measure.map_prod_map volume volume e₁.measurable e₂.measurable, hmap₁, hmap₂,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ← mul_inv, ← sq]
    rfl
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      ENNReal.ofReal (s ^ 2) • Measure.map (parabolicRescaleEquiv hs) volume := by
    rw [hmape, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg s),
      mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), ENNReal.ofReal_one, one_smul]
  have hpre : (parabolicRescaleEquiv hs) ⁻¹' (D ×ˢ Set.Ioi (0 : ℝ)) =
      ((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ) := by
    have he : ∀ p, parabolicRescaleEquiv hs p = (√s • p.1, s * p.2) := fun _ ↦ rfl
    ext ⟨y, τ⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_smul_set, he]
    constructor
    · rintro ⟨hy, hτ⟩
      exact ⟨⟨√s • y, hy, by rw [smul_smul, inv_mul_cancel₀ hst.ne', one_smul]⟩,
        pos_of_mul_pos_right hτ hs.le⟩
    · rintro ⟨⟨x, hx, rfl⟩, hτ⟩
      exact ⟨by rwa [smul_smul, mul_inv_cancel₀ hst.ne', one_smul], mul_pos hs hτ⟩
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, (parabolicRescaleEquiv hs).restrict_map, hpre]

private lemma setIntegral_parabolicRescale {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    ∫ p in D ×ˢ Set.Ioi (0 : ℝ), F p =
      s ^ 2 * ∫ p in ((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ), F (√s • p.1, s * p.2) := by
  rw [restrict_volume_parabolicRescale hs D, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg s),
    (parabolicRescaleEquiv hs).measurableEmbedding.integral_map]
  rfl

private lemma setLIntegral_parabolicRescale {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞) :
    ∫⁻ p in D ×ˢ Set.Ioi (0 : ℝ), F p =
      ENNReal.ofReal (s ^ 2) *
        ∫⁻ p in ((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ), F (√s • p.1, s * p.2) := by
  rw [restrict_volume_parabolicRescale hs D, lintegral_smul_measure, smul_eq_mul,
    (parabolicRescaleEquiv hs).measurableEmbedding.lintegral_map]
  rfl

private lemma integrableOn_parabolicRescale_iff {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IntegrableOn F (D ×ˢ Set.Ioi (0 : ℝ)) volume ↔
      IntegrableOn (fun p ↦ F (√s • p.1, s * p.2)) (((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ)) volume := by
  have hc0 : ENNReal.ofReal (s ^ 2) ≠ 0 := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs) |>.ne'
  rw [IntegrableOn, IntegrableOn, restrict_volume_parabolicRescale hs D,
    integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
    (parabolicRescaleEquiv hs).measurableEmbedding.integrable_map_iff]
  rfl

/-- Scale invariance of `normTVCont` under spatial rescaling `D ↦ (√s)⁻¹ • D` for `0 < s`:
`normTVCont D (rescaledScaleSpace s w) = s ^ 2 * normTVCont ((√s)⁻¹ • D) w`. -/
theorem normTVCont_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    normTVCont D (rescaledScaleSpace s w) = s ^ 2 * normTVCont ((√s)⁻¹ • D) w := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  rw [normTVCont_def, setIntegral_parabolicRescale hs D, normTVCont_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ⟨y, τ⟩ ↦ ?_)
  dsimp only; rw [normGradST_rescaledScaleSpace hs w (√s • y) (s * τ), smul_smul,
    inv_mul_cancel₀ hst.ne', one_smul, mul_div_cancel_left₀ _ hs.ne']

/-- Scale invariance of `ennormTVCont` under spatial rescaling `D ↦ (√s)⁻¹ • D` for `0 < s`:
`ennormTVCont D (rescaledScaleSpace s w) = ENNReal.ofReal (s ^ 2) * ennormTVCont ((√s)⁻¹ • D) w`. -/
theorem ennormTVCont_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ennormTVCont D (rescaledScaleSpace s w) =
      ENNReal.ofReal (s ^ 2) * ennormTVCont ((√s)⁻¹ • D) w := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  rw [ennormTVCont_def, setLIntegral_parabolicRescale hs D, ennormTVCont_def]
  congr 1; refine lintegral_congr fun ⟨y, τ⟩ ↦ ?_
  dsimp only; rw [normGradST_rescaledScaleSpace hs w (√s • y) (s * τ), smul_smul,
    inv_mul_cancel₀ hst.ne', one_smul, mul_div_cancel_left₀ _ hs.ne']

/-- Scale invariance of `ulogEnergyCont` under spatial rescaling `D ↦ (√s)⁻¹ • D` for `0 < s`:
`ulogEnergyCont D (rescaledScaleSpace s u) = s ^ 2 * ulogEnergyCont ((√s)⁻¹ • D) u`. -/
theorem ulogEnergyCont_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ulogEnergyCont D (rescaledScaleSpace s u) = s ^ 2 * ulogEnergyCont ((√s)⁻¹ • D) u := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  rw [ulogEnergyCont_def, setIntegral_parabolicRescale hs D, ulogEnergyCont_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ⟨y, τ⟩ ↦ ?_)
  dsimp only; rw [normLaplacian_rescaledScaleSpace hs u (√s • y) (s * τ), smul_smul,
    inv_mul_cancel₀ hst.ne', one_smul, mul_div_cancel_left₀ _ hs.ne']

/-- Scale invariance of `ennulogEnergyCont` under spatial rescaling `D ↦ (√s)⁻¹ • D` for
`0 < s`. -/
theorem ennulogEnergyCont_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ennulogEnergyCont D (rescaledScaleSpace s u) =
      ENNReal.ofReal (s ^ 2) * ennulogEnergyCont ((√s)⁻¹ • D) u := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  rw [ennulogEnergyCont_def, setLIntegral_parabolicRescale hs D, ennulogEnergyCont_def]
  congr 1; refine lintegral_congr fun ⟨y, τ⟩ ↦ ?_
  dsimp only; rw [normLaplacian_rescaledScaleSpace hs u (√s • y) (s * τ), smul_smul,
    inv_mul_cancel₀ hst.ne', one_smul, mul_div_cancel_left₀ _ hs.ne']

/-- Scale invariance of `normTVCont` on all of `ℝ²`:
`normTVCont Set.univ (rescaledScaleSpace s w) = s ^ 2 * normTVCont Set.univ w` for `0 < s`. -/
theorem normTVCont_univ_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    normTVCont Set.univ (rescaledScaleSpace s w) = s ^ 2 * normTVCont Set.univ w := by
  rw [normTVCont_rescaledScaleSpace hs Set.univ w,
    smul_set_univ₀ (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')]

/-- Scale invariance of `ennormTVCont` on all of `ℝ²` for `0 < s`. -/
theorem ennormTVCont_univ_rescaledScaleSpace {s : ℝ} (hs : 0 < s)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    ennormTVCont Set.univ (rescaledScaleSpace s w) =
      ENNReal.ofReal (s ^ 2) * ennormTVCont Set.univ w := by
  rw [ennormTVCont_rescaledScaleSpace hs Set.univ w,
    smul_set_univ₀ (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')]

/-- Admissibility constraints of the continuous TV-ULoG variational problem on `D × [0, ∞)`:
tube membership `[uLow, uUpp]` on `D × [0, ∞)`, spatial `C²` regularity of `u(·, t)` on `D` for
`t > 0`, joint space-time differentiability of `normLaplacian u` on `D × (0, ∞)`, and homogeneous
Neumann boundary conditions for both `u` and `normLaplacian u` on `frontier D × (0, ∞)`. -/
structure IsTVULoGAdmissible
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop where
  /-- Tube containment `uLow(x, t) ≤ u(x, t) ≤ uUpp(x, t)` on `D × [0, ∞)`. -/
  tube : ∀ x ∈ D, ∀ t ∈ Set.Ici (0 : ℝ), uLow x t ≤ u x t ∧ u x t ≤ uUpp x t
  /-- Spatial `C²` regularity of `x ↦ u(x, t)` on `D` at each positive scale `t > 0`. -/
  contDiff_x : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun x ↦ u x t) D
  /-- Space-time differentiability of `normLaplacian u` on `D × (0, ∞)`. -/
  diff_lap : DifferentiableOn ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2)
    (D ×ˢ Set.Ioi (0 : ℝ))
  /-- Homogeneous Neumann condition `∂_ν u(x, t) = 0` on `frontier D × (0, ∞)`. -/
  neumann_u : ∀ x ∈ frontier D, ∀ t ∈ Set.Ioi (0 : ℝ),
    ∃ D₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y ↦ u y t) D₁ (closure D) x ∧ D₁ (ν x) = 0
  /-- Homogeneous Neumann condition `∂_ν (\tilde{Δ} u)(x, t) = 0` on `frontier D × (0, ∞)`. -/
  neumann_lap : ∀ x ∈ frontier D, ∀ t ∈ Set.Ioi (0 : ℝ),
    ∃ D₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y ↦ normLaplacian u y t) D₂ (closure D) x ∧ D₂ (ν x) = 0

/-- On `D = ℝ²`, `frontier Set.univ = ∅`, so `IsTVULoGAdmissible` reduces to tube containment
together with spatial `C²` regularity and space-time differentiability of `normLaplacian u`. -/
theorem isTVULoGAdmissible_univ_iff
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsTVULoGAdmissible Set.univ ν uLow uUpp u ↔
      (∀ x, ∀ t ∈ Set.Ici (0 : ℝ), uLow x t ≤ u x t ∧ u x t ≤ uUpp x t) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ u x t)) ∧
        DifferentiableOn ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2)
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  ⟨fun h ↦ ⟨fun x t ht ↦ h.tube x (Set.mem_univ x) t ht,
      fun t ht ↦ contDiffOn_univ.mp (h.contDiff_x t ht), h.diff_lap⟩,
    fun ⟨htube, hcd, hdl⟩ ↦ ⟨fun x _ t ht ↦ htube x t ht,
      fun t ht ↦ contDiffOn_univ.mpr (hcd t ht), hdl,
      by simp [frontier_univ], by simp [frontier_univ]⟩⟩

private lemma rescaledScaleSpace_inv_comp {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    rescaledScaleSpace s⁻¹ (rescaledScaleSpace s u) = u := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  ext x t
  simp [rescaledScaleSpace_def, Real.sqrt_inv, smul_smul, inv_mul_cancel₀ hst.ne',
    div_inv_eq_mul, mul_div_cancel_right₀ _ hs.ne']

private lemma isTVULoGAdmissible_rescaledScaleSpace_of {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp u_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (h : IsTVULoGAdmissible ((√s)⁻¹ • D) (fun y ↦ ν (√s • y))
      (fun y τ ↦ uLow (√s • y) (s * τ)) (fun y τ ↦ uUpp (√s • y) (s * τ)) u_s) :
    IsTVULoGAdmissible D ν uLow uUpp (rescaledScaleSpace s u_s) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Homeomorph.smul (Units.mk0 (√s)⁻¹ (inv_ne_zero hst.ne'))
  have hfr : frontier ((√s)⁻¹ • D) = (√s)⁻¹ • frontier D := (e.image_frontier D).symm
  have hcl : closure ((√s)⁻¹ • D) = (√s)⁻¹ • closure D := (e.image_closure D).symm
  have hneu : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)},
      (∃ D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        HasFDerivWithinAt g D' (closure ((√s)⁻¹ • D)) ((√s)⁻¹ • x) ∧
          D' (ν (√s • ((√s)⁻¹ • x))) = 0) →
      ∃ D₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        HasFDerivWithinAt (fun y ↦ g ((√s)⁻¹ • y)) D₁ (closure D) x ∧ D₁ (ν x) = 0 := by
    rintro g x ⟨D', hD', hν⟩
    refine ⟨(√s)⁻¹ • D', (hasFDerivWithinAt_comp_smul_smul_iff (c := (√s)⁻¹)).mpr (hcl ▸ hD'), ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hst.ne', one_smul] at hν
    rw [smul_apply, smul_eq_mul, hν, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    simpa [rescaledScaleSpace_def, smul_smul, mul_inv_cancel₀ hst.ne', mul_div_cancel₀ _ hs.ne']
      using h.tube ((√s)⁻¹ • x) ⟨x, hx, rfl⟩ (t / s) (div_nonneg ht hs.le)
  · intro t ht
    exact (h.contDiff_x (t / s) (div_pos ht hs)).comp
      (contDiff_const_smul (√s)⁻¹).contDiffOn (fun x hx ↦ ⟨x, hx, rfl⟩)
  · have hdl := h.diff_lap.comp
      (by fun_prop : DifferentiableOn ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ((√s)⁻¹ • p.1, p.2 / s))
        (D ×ˢ Set.Ioi (0 : ℝ)))
      (by rintro ⟨x, t⟩ ⟨hx, ht⟩; exact ⟨⟨x, hx, rfl⟩, div_pos ht hs⟩)
    exact hdl.congr fun ⟨x, t⟩ _ ↦ normLaplacian_rescaledScaleSpace hs u_s x t
  · intro x hx t ht
    exact hneu (h.neumann_u ((√s)⁻¹ • x) (hfr ▸ ⟨x, hx, rfl⟩) (t / s) (div_pos ht hs))
  · intro x hx t ht
    have hfun : (fun z ↦ normLaplacian (rescaledScaleSpace s u_s) z t) =
        fun z ↦ normLaplacian u_s ((√s)⁻¹ • z) (t / s) :=
      funext fun z ↦ normLaplacian_rescaledScaleSpace hs u_s z t
    rw [hfun]
    exact hneu (h.neumann_lap ((√s)⁻¹ • x) (hfr ▸ ⟨x, hx, rfl⟩) (t / s) (div_pos ht hs))

/-- Equivalence between TV-ULoG admissibility on `(D, ν, uLow, uUpp)` for `rescaledScaleSpace s u_s`
and TV-ULoG admissibility for `u_s` on the parabolically rescaled problem. -/
theorem isTVULoGAdmissible_rescaledScaleSpace_iff {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp u_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsTVULoGAdmissible D ν uLow uUpp (rescaledScaleSpace s u_s) ↔
      IsTVULoGAdmissible ((√s)⁻¹ • D) (fun y ↦ ν (√s • y))
        (fun y τ ↦ uLow (√s • y) (s * τ)) (fun y τ ↦ uUpp (√s • y) (s * τ)) u_s := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  refine ⟨fun h ↦ ?_, isTVULoGAdmissible_rescaledScaleSpace_of hs D ν uLow uUpp u_s⟩
  have hdom : (√s⁻¹)⁻¹ • ((√s)⁻¹ • D) = D := by
    rw [Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ hst.ne', one_smul]
  have hν : (fun x ↦ ν (√s • (√s⁻¹ • x))) = ν := by
    ext x i; rw [Real.sqrt_inv, smul_smul, mul_inv_cancel₀ hst.ne', one_smul]
  have hL : (fun x t ↦ uLow (√s • (√s⁻¹ • x)) (s * (s⁻¹ * t))) = uLow := by
    ext x t; rw [Real.sqrt_inv, smul_smul, mul_inv_cancel₀ hst.ne', one_smul,
      ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hU : (fun x t ↦ uUpp (√s • (√s⁻¹ • x)) (s * (s⁻¹ * t))) = uUpp := by
    ext x t; rw [Real.sqrt_inv, smul_smul, mul_inv_cancel₀ hst.ne', one_smul,
      ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hadm := isTVULoGAdmissible_rescaledScaleSpace_of (inv_pos.mpr hs) ((√s)⁻¹ • D)
    (fun y ↦ ν (√s • y)) (fun y τ ↦ uLow (√s • y) (s * τ)) (fun y τ ↦ uUpp (√s • y) (s * τ))
    (rescaledScaleSpace s u_s) (by rwa [hdom, hν, hL, hU])
  rwa [rescaledScaleSpace_inv_comp hs u_s] at hadm

/-- **Scale invariance of the continuous TV-ULoG problem on a general domain `D ⊆ ℝ²`**.
`uBar_s` is an admissible minimizer of `ennormTVCont` for the scaled problem on `(√s)⁻¹ • D` if
and only if `uBar = rescaledScaleSpace s uBar_s` is an admissible minimizer of `ennormTVCont` for
the original problem on `D`. -/
theorem tvUlogCont_scale_invariance_domain {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp uBar_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    let D_s := (√s)⁻¹ • D
    let ν_s := fun y ↦ ν (√s • y)
    let uLow_s := fun y τ ↦ uLow (√s • y) (s * τ)
    let uUpp_s := fun y τ ↦ uUpp (√s • y) (s * τ)
    (IsTVULoGAdmissible D_s ν_s uLow_s uUpp_s uBar_s ∧
        IsMinOn (fun w ↦ ennormTVCont D_s (normLaplacian w))
          {w | IsTVULoGAdmissible D_s ν_s uLow_s uUpp_s w} uBar_s) ↔
      (IsTVULoGAdmissible D ν uLow uUpp (rescaledScaleSpace s uBar_s) ∧
        IsMinOn (fun u ↦ ennormTVCont D (normLaplacian u))
          {u | IsTVULoGAdmissible D ν uLow uUpp u} (rescaledScaleSpace s uBar_s)) := by
  have hs2_ne0 : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hobj : ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      ennormTVCont D (normLaplacian (rescaledScaleSpace s w)) =
        ENNReal.ofReal (s ^ 2) * ennormTVCont ((√s)⁻¹ • D) (normLaplacian w) := fun w ↦ by
    have hlap : normLaplacian (rescaledScaleSpace s w) = rescaledScaleSpace s (normLaplacian w) :=
      funext fun x ↦ funext fun t ↦ normLaplacian_rescaledScaleSpace hs w x t
    rw [hlap, ennormTVCont_rescaledScaleSpace hs D (normLaplacian w)]
  constructor
  · rintro ⟨hadm, hmin⟩
    refine ⟨(isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp uBar_s).mpr hadm,
      fun u hu ↦ ?_⟩
    let w := rescaledScaleSpace s⁻¹ u
    have hwu : rescaledScaleSpace s w = u :=
      inv_inv s ▸ rescaledScaleSpace_inv_comp (inv_pos.mpr hs) u
    have hwadm := (isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp w).mp (hwu.symm ▸ hu)
    change ennormTVCont D (normLaplacian (rescaledScaleSpace s uBar_s)) ≤
      ennormTVCont D (normLaplacian u)
    rw [← hwu, hobj uBar_s, hobj w]
    exact (ENNReal.mul_le_mul_iff_right hs2_ne0 ENNReal.ofReal_ne_top).mpr (hmin hwadm)
  · rintro ⟨hadm, hmin⟩
    refine ⟨(isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp uBar_s).mp hadm,
      fun w hw ↦ ?_⟩
    have hle : ennormTVCont D (normLaplacian (rescaledScaleSpace s uBar_s)) ≤
        ennormTVCont D (normLaplacian (rescaledScaleSpace s w)) :=
      hmin ((isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp w).mpr hw)
    rw [hobj uBar_s, hobj w] at hle
    exact (ENNReal.mul_le_mul_iff_right hs2_ne0 ENNReal.ofReal_ne_top).mp hle

/-- **Scale invariance of the continuous TV-ULoG problem on `ℝ²` (`D = Set.univ`)**: verbatim
formulation where the spatial domain `ℝ²` is invariant under `x ↦ (√s)⁻¹ • x`. -/
theorem tvUlogCont_scale_invariance_univ {s : ℝ} (hs : 0 < s)
    (uLow uUpp uBar_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    let ν₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let uLow_s := fun y τ ↦ uLow (√s • y) (s * τ)
    let uUpp_s := fun y τ ↦ uUpp (√s • y) (s * τ)
    (IsTVULoGAdmissible Set.univ ν₀ uLow_s uUpp_s uBar_s ∧
        IsMinOn (fun w ↦ ennormTVCont Set.univ (normLaplacian w))
          {w | IsTVULoGAdmissible Set.univ ν₀ uLow_s uUpp_s w} uBar_s) ↔
      (IsTVULoGAdmissible Set.univ ν₀ uLow uUpp (rescaledScaleSpace s uBar_s) ∧
        IsMinOn (fun u ↦ ennormTVCont Set.univ (normLaplacian u))
          {u | IsTVULoGAdmissible Set.univ ν₀ uLow uUpp u}
          (rescaledScaleSpace s uBar_s)) := by
  have h := tvUlogCont_scale_invariance_domain hs Set.univ (fun _ ↦ 0) uLow uUpp uBar_s
  dsimp only at h
  rwa [smul_set_univ₀ (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')] at h

/-- **Real-valued scale invariance of `normTVCont`** restricted to integrable TV-ULoG candidates on
`D × (0, ∞)`. -/
theorem tvUlogCont_scale_invariance_domain_real {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uLow uUpp uBar_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    let D_s := (√s)⁻¹ • D
    let ν_s := fun y ↦ ν (√s • y)
    let uLow_s := fun y τ ↦ uLow (√s • y) (s * τ)
    let uUpp_s := fun y τ ↦ uUpp (√s • y) (s * τ)
    let S_s := {w | IsTVULoGAdmissible D_s ν_s uLow_s uUpp_s w ∧
      IntegrableOn (fun p ↦ ‖normGradST (normLaplacian w) p.1 p.2‖)
        (D_s ×ˢ Set.Ioi (0 : ℝ)) volume}
    let S := {u | IsTVULoGAdmissible D ν uLow uUpp u ∧
      IntegrableOn (fun p ↦ ‖normGradST (normLaplacian u) p.1 p.2‖)
        (D ×ˢ Set.Ioi (0 : ℝ)) volume}
    (uBar_s ∈ S_s ∧ IsMinOn (fun w ↦ normTVCont D_s (normLaplacian w)) S_s uBar_s) ↔
      (rescaledScaleSpace s uBar_s ∈ S ∧
        IsMinOn (fun u ↦ normTVCont D (normLaplacian u)) S (rescaledScaleSpace s uBar_s)) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hint_iff : ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      IntegrableOn (fun p ↦ ‖normGradST (normLaplacian (rescaledScaleSpace s w)) p.1 p.2‖)
          (D ×ˢ Set.Ioi (0 : ℝ)) volume ↔
        IntegrableOn (fun p ↦ ‖normGradST (normLaplacian w) p.1 p.2‖)
          (((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ)) volume := fun w ↦ by
    have hlap : normLaplacian (rescaledScaleSpace s w) = rescaledScaleSpace s (normLaplacian w) :=
      funext fun x ↦ funext fun t ↦ normLaplacian_rescaledScaleSpace hs w x t
    rw [integrableOn_parabolicRescale_iff hs D]
    refine integrable_congr (ae_of_all _ fun ⟨y, τ⟩ ↦ ?_)
    dsimp only; rw [hlap, normGradST_rescaledScaleSpace hs (normLaplacian w) (√s • y) (s * τ),
      smul_smul, inv_mul_cancel₀ hst.ne', one_smul, mul_div_cancel_left₀ _ hs.ne']
  have hobj : ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      normTVCont D (normLaplacian (rescaledScaleSpace s w)) =
        s ^ 2 * normTVCont ((√s)⁻¹ • D) (normLaplacian w) := fun w ↦ by
    have hlap : normLaplacian (rescaledScaleSpace s w) = rescaledScaleSpace s (normLaplacian w) :=
      funext fun x ↦ funext fun t ↦ normLaplacian_rescaledScaleSpace hs w x t
    rw [hlap, normTVCont_rescaledScaleSpace hs D (normLaplacian w)]
  constructor
  · rintro ⟨⟨hadm, hint⟩, hmin⟩
    refine ⟨⟨(isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp uBar_s).mpr hadm,
      (hint_iff uBar_s).mpr hint⟩, fun u ⟨hu_adm, hu_int⟩ ↦ ?_⟩
    let w := rescaledScaleSpace s⁻¹ u
    have hwu : rescaledScaleSpace s w = u :=
      inv_inv s ▸ rescaledScaleSpace_inv_comp (inv_pos.mpr hs) u
    have hw_mem := And.intro
      ((isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp w).mp (hwu.symm ▸ hu_adm))
      ((hint_iff w).mp (hwu.symm ▸ hu_int))
    change normTVCont D (normLaplacian (rescaledScaleSpace s uBar_s)) ≤
      normTVCont D (normLaplacian u)
    rw [← hwu, hobj uBar_s, hobj w]
    exact mul_le_mul_of_nonneg_left (hmin hw_mem) hs2.le
  · rintro ⟨⟨hadm, hint⟩, hmin⟩
    refine ⟨⟨(isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp uBar_s).mp hadm,
      (hint_iff uBar_s).mp hint⟩, fun w ⟨hw_adm, hw_int⟩ ↦ ?_⟩
    have hle : normTVCont D (normLaplacian (rescaledScaleSpace s uBar_s)) ≤
        normTVCont D (normLaplacian (rescaledScaleSpace s w)) :=
      hmin ⟨(isTVULoGAdmissible_rescaledScaleSpace_iff hs D ν uLow uUpp w).mpr hw_adm,
        (hint_iff w).mpr hw_int⟩
    rw [hobj uBar_s, hobj w] at hle
    exact (mul_le_mul_iff_right₀ hs2).mp hle

/-- Global feature-scale correspondence: for `0 < s`, `(x₀, t₀)` is a global minimizer of
`normLaplacian u` on `((√s)⁻¹ • D) × (0, ∞)` if and only if `(√s • x₀, s * t₀)` is a global
minimizer of `normLaplacian (rescaledScaleSpace s u)` on `D × (0, ∞)`. -/
theorem normLaplacian_rescaledScaleSpace_isMinOn_iff {s : ℝ} (hs : 0 < s)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2)
        (((√s)⁻¹ • D) ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          normLaplacian (rescaledScaleSpace s u) p.1 p.2)
        (D ×ˢ Set.Ioi (0 : ℝ)) (√s • x₀, s * t₀) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  have heq : ∀ x t,
      normLaplacian (rescaledScaleSpace s u) (√s • x) (s * t) = normLaplacian u x t := fun x t ↦ by
    rw [normLaplacian_rescaledScaleSpace hs, smul_smul, inv_mul_cancel₀ hst.ne', one_smul,
      mul_div_cancel_left₀ _ hs.ne']
  refine ⟨fun hmin ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_, by
    rintro hmin ⟨_, τ⟩ ⟨⟨x, hx, rfl⟩, hτ⟩
    change normLaplacian u x₀ t₀ ≤ normLaplacian u ((√s)⁻¹ • x) τ
    rw [← heq x₀ t₀, ← heq ((√s)⁻¹ • x) τ, smul_smul, mul_inv_cancel₀ hst.ne', one_smul]
    exact hmin (a := (x, s * τ)) ⟨hx, mul_pos hs hτ⟩⟩
  change normLaplacian (rescaledScaleSpace s u) (√s • x₀) (s * t₀) ≤
    normLaplacian (rescaledScaleSpace s u) x t
  rw [heq, normLaplacian_rescaledScaleSpace hs]
  exact hmin (a := ((√s)⁻¹ • x, t / s)) ⟨⟨x, hx, rfl⟩, div_pos ht hs⟩

private lemma isLocalMinOn_rescaledScaleSpace_mpr {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ)
    (hmin : IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        normLaplacian (rescaledScaleSpace s u) p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (√s • x₀, s * t₀)) :
    IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  have htend : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (√s • p.1, s * p.2))
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] (x₀, t₀))
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] (√s • x₀, s * t₀)) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin fun ⟨_, t⟩ ⟨_, ht⟩ ↦
      ⟨Set.mem_univ _, mul_pos hs ht⟩
  refine (htend.eventually hmin).mono fun ⟨x, t⟩ hp ↦ ?_
  simpa [normLaplacian_rescaledScaleSpace hs, smul_smul, inv_mul_cancel₀ hst.ne',
    mul_div_cancel_left₀ _ hs.ne'] using hp

/-- Local feature-scale correspondence: for `0 < s`, `(x₀, t₀)` is a local minimizer of
`normLaplacian u` on `ℝ² × (0, ∞)` if and only if `(√s • x₀, s * t₀)` is a local minimizer of
`normLaplacian (rescaledScaleSpace s u)` on `ℝ² × (0, ∞)`. -/
theorem normLaplacian_rescaledScaleSpace_isLocalMinOn_iff {s : ℝ} (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ normLaplacian u p.1 p.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) ↔
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          normLaplacian (rescaledScaleSpace s u) p.1 p.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (√s • x₀, s * t₀) := by
  have hst : 0 < √s := Real.sqrt_pos.mpr hs
  refine ⟨fun hmin ↦ ?_, isLocalMinOn_rescaledScaleSpace_mpr hs u x₀ t₀⟩
  refine isLocalMinOn_rescaledScaleSpace_mpr (inv_pos.mpr hs) (rescaledScaleSpace s u)
    (√s • x₀) (s * t₀) ?_
  rw [rescaledScaleSpace_inv_comp hs u, Real.sqrt_inv, smul_smul, inv_mul_cancel₀ hst.ne',
    one_smul, inv_mul_cancel_left₀ hs.ne']
  exact hmin

private lemma normLaplacian_const (c : ℝ) :
    normLaplacian (fun _ _ ↦ c) = fun _ _ ↦ 0 := by
  ext x t; simp [normLaplacian_def, laplacian_const]

private lemma ennormTVCont_normLaplacian_const (D : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    ennormTVCont D (normLaplacian (fun _ _ ↦ c)) = 0 := by
  have h0 : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
      normGradST (normLaplacian (fun _ _ ↦ c)) p.1 p.2 = 0 := fun ⟨y, τ⟩ ↦ by
    ext i; fin_cases i <;> simp [normGradST, normPartial_def, normPartialTime_def,
      normLaplacian_const c]
  simp [ennormTVCont_def, h0]

private lemma isTVULoGAdmissible_const (D : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {uLow uUpp : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {c : ℝ}
    (hc : ∀ x ∈ D, ∀ t ∈ Set.Ici (0 : ℝ), uLow x t ≤ c ∧ c ≤ uUpp x t) :
    IsTVULoGAdmissible D ν uLow uUpp (fun _ _ ↦ c) where
  tube := hc
  contDiff_x := fun _ _ ↦ contDiffOn_const
  diff_lap := by simp only [normLaplacian_const]; exact differentiableOn_const 0
  neumann_u := fun x _ _ _ ↦ ⟨0, (hasFDerivAt_const c x).hasFDerivWithinAt, rfl⟩
  neumann_lap := fun x _ _ _ ↦ ⟨0, by
    rw [normLaplacian_const]; exact (hasFDerivAt_const (0 : ℝ) x).hasFDerivWithinAt, rfl⟩

/-- Bounded-domain non-vacuity witness for `IsTVULoGAdmissible`: on `D = B(0, 2)` with outward
unit normal `ν(x) = 2⁻¹ • x`, there exists a genuinely nonconstant `u` satisfying
`IsTVULoGAdmissible D ν (fun _ _ ↦ 0) (fun _ _ ↦ 1) u`. -/
theorem exists_nonconst_isTVULoGAdmissible_ball :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      (∀ t, ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2, u x t ≠ u y t) ∧
        IsTVULoGAdmissible (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
          (fun x ↦ (2 : ℝ)⁻¹ • x) (fun _ _ ↦ 0) (fun _ _ ↦ 1) u := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_zero : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      ‖x‖ = 2 → ‖y - x‖ < 1 / 2 → b y = 0 := fun {x y} hx hy ↦ by
    have htri := norm_add_le y (x - y)
    rw [add_sub_cancel, norm_sub_rev] at htri
    exact b.zero_of_le_dist (by rw [dist_zero_right]; change (1 : ℝ) ≤ ‖y‖; linarith)
  have hvanish : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2),
      (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) two_ne_zero, mem_sphere_zero_iff_norm] at hx
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) ?_
    intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy; exact hb_zero hx hy
  have hb_f1 : ContDiff ℝ 2 (fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (b.contDiff (n := 3)).fderiv_right (m := 2) (by norm_num)
  have hb_lap_diff : Differentiable ℝ (Δ (b : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
    have hsum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) :=
      ContDiff.sum fun i _ ↦
        ((hb_f1.clm_apply contDiff_const).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiff_const
    have heq : Δ (b : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦
        ∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) y
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ by
        simpa [EuclideanSpace.basisFun_apply] using TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
          (EuclideanSpace.basisFun (Fin 2) ℝ) (hb_f1.differentiable (by norm_num) x)
    exact heq ▸ hsum.differentiable one_ne_zero
  refine ⟨fun x _ ↦ b x, fun _ ↦ ⟨0, Metric.mem_ball_self two_pos,
    EuclideanSpace.single 0 1, ?_, ?_⟩, ?_⟩
  · simp [Metric.mem_ball, dist_zero_right, PiLp.norm_single]
  · have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hb1 : b (EuclideanSpace.single 0 1) = 0 :=
      b.zero_of_le_dist (by simp [b, dist_zero_right, PiLp.norm_single])
    simp [hb0, hb1]
  · refine ⟨fun _ _ _ _ ↦ ⟨b.nonneg, b.le_one⟩, fun _ _ ↦ (b.contDiff (n := 2)).contDiffOn,
      (differentiable_snd.mul (hb_lap_diff.comp differentiable_fst)).differentiableOn,
      fun x hx _ _ ↦ ⟨0, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (hvanish x hx)).hasFDerivWithinAt, rfl⟩,
      fun x hx t _ ↦ ⟨0, ?_, rfl⟩⟩
    have hlap_ev : (fun y ↦ normLaplacian (fun z _ ↦ b z) y t) =ᶠ[𝓝 x] 0 := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) two_ne_zero, mem_sphere_zero_iff_norm] at hx
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)) ?_
      intro y hy
      have hloc : (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 y] 0 :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ by
          rw [Metric.mem_ball, dist_eq_norm] at hz; exact hb_zero hx hz
      have hf1 : fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hloc.eventuallyEq_nhds] with z hz
        exact ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hz).fderiv
      have hlap0 : Δ (b : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := by
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
          (hb_f1.differentiable (by norm_num) y)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [EuclideanSpace.basisFun_apply]
        have hclm : (fun z ↦ fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) z
            (EuclideanSpace.single i 1)) =ᶠ[𝓝 y] 0 := hf1.mono fun z hz ↦ by simp [hz]
        rw [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hclm).fderiv, zero_apply]
      simp [normLaplacian_def, hlap0]
    exact ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hlap_ev).hasFDerivWithinAt

/-- Joint non-vacuity witness for `tvUlogCont_scale_invariance_domain` on the bounded ball
`D = B(0, 2)` with `s = 4`, nondegenerate bounds `uLow = 0 ≤ 1 = uUpp`, and `uBar_s = 1 / 2`. -/
theorem tvUlogCont_scale_invariance_ball_witness :
    let D := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ)⁻¹ • x
    let uLow : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 0
    let uUpp : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    let uBar_s : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let D_s := (√4)⁻¹ • D
    let ν_s := fun y ↦ ν (√4 • y)
    let uLow_s := fun y τ ↦ uLow (√4 • y) (4 * τ)
    let uUpp_s := fun y τ ↦ uUpp (√4 • y) (4 * τ)
    (IsTVULoGAdmissible D_s ν_s uLow_s uUpp_s uBar_s ∧
        IsMinOn (fun w ↦ ennormTVCont D_s (normLaplacian w))
          {w | IsTVULoGAdmissible D_s ν_s uLow_s uUpp_s w} uBar_s) ∧
      (IsTVULoGAdmissible D ν uLow uUpp (rescaledScaleSpace 4 uBar_s) ∧
        IsMinOn (fun u ↦ ennormTVCont D (normLaplacian u))
          {u | IsTVULoGAdmissible D ν uLow uUpp u} (rescaledScaleSpace 4 uBar_s)) := by
  dsimp only
  have hadm : IsTVULoGAdmissible ((√4)⁻¹ • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
      (fun y ↦ (2 : ℝ)⁻¹ • (√4 • y)) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 2) :=
    isTVULoGAdmissible_const _ _ fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hmin : IsMinOn (fun w ↦ ennormTVCont ((√4)⁻¹ • Metric.ball 0 2) (normLaplacian w))
      {w | IsTVULoGAdmissible ((√4)⁻¹ • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
        (fun y ↦ (2 : ℝ)⁻¹ • (√4 • y)) (fun _ _ ↦ 0) (fun _ _ ↦ 1) w} (fun _ _ ↦ 1 / 2) :=
    fun w _ ↦ by
      change ennormTVCont _ (normLaplacian (fun _ _ ↦ (1 / 2 : ℝ))) ≤ _
      rw [ennormTVCont_normLaplacian_const]; exact bot_le
  exact ⟨⟨hadm, hmin⟩, (tvUlogCont_scale_invariance_domain (by norm_num : (0 : ℝ) < 4)
    (Metric.ball 0 2) (fun x ↦ (2 : ℝ)⁻¹ • x) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ 1 / 2)).mp ⟨hadm, hmin⟩⟩

/-- Counterexample to unrescaled-domain scale invariance on `D = B(0, 1)` with `s = 4`:
even when `uLow ≤ uUpp` globally on `ℝ² × [0, ∞)` and `uBar` is an admissible minimizer of
`ennormTVCont` on `D`, `uBar_s(y, τ) = uBar(√4 • y, 4 * τ)` violates the unrescaled-domain
tube constraint `uLow(√4 • y, 4 * τ) ≤ uBar_s(y, τ)` on `D × [0, ∞)`. -/
theorem erratum_scaleInvariance_unrescaledDomain :
    let D := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let uLow : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ if ‖x‖ ≤ 1 then 0 else 1
    let uUpp : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    let uBar : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 0
    (∀ x t, uLow x t ≤ uUpp x t) ∧
      IsTVULoGAdmissible D ν uLow uUpp uBar ∧
      IsMinOn (fun u ↦ ennormTVCont D (normLaplacian u))
        {u | IsTVULoGAdmissible D ν uLow uUpp u} uBar ∧
      ¬ (∀ y ∈ D, ∀ τ ∈ Set.Ici (0 : ℝ),
          uLow (√4 • y) (4 * τ) ≤ uBar (√4 • y) (4 * τ)) := by
  refine ⟨fun x _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, fun u _ ↦ ?_, fun h ↦ ?_⟩
  · refine isTVULoGAdmissible_const _ _ fun x hx _ _ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hx; simp [hx.le]
  · change ennormTVCont _ (normLaplacian (fun _ _ ↦ (0 : ℝ))) ≤ _
    rw [ennormTVCont_normLaplacian_const]; exact bot_le
  · let y₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 4)
    have hy₀_norm : ‖y₀‖ = 3 / 4 := by simp [y₀, PiLp.norm_single]
    have hy₀ : y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy₀_norm]; norm_num
    have hbad := h y₀ hy₀ 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hgt : ¬ ‖√4 • y₀‖ ≤ 1 := by
      rw [hsqrt4, norm_smul, Real.norm_of_nonneg zero_le_two, hy₀_norm]; norm_num
    simp only [hgt, ↓reduceIte] at hbad; norm_num at hbad
end Papers.arxiv_2307_15489
end
end
