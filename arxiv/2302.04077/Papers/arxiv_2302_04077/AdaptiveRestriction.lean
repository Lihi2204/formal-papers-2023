/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077v3, https://arxiv.org/abs/2302.04077v3, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Adaptive Restriction and Subdifferential Collapse for Multigrid Proximal Gradient

Given a composite optimization problem $\min_{x_0} F_0(x_0) = f_0(x_0) + g_0(x_0)$ with smooth
convex $f_0$ and separable nonsmooth $g_0(x) = \sum_i g_{0,i}(x_i)$, the Full Approximation Scheme
(FAS) coarse-grid $\tau$-correction set
$$\underline{\tau_{0 \to 1}} = \partial F_1(x_1) \oplus (-R)\,\partial F_0(x_0)$$
is a priori a Minkowski difference of two set-valued subdifferentials. This module formalizes the
adaptive restriction operator $R(x)$ of Ang, De Sterck, and Vavasis, which zeros out columns of a
full restriction operator $\overline{R}$ at coordinates $i$ where $\partial g_{0,i}(x_i)$ is
multi-valued, thereby collapsing $R(x)\,\partial F_0(x)$ to a singleton and reducing
$\underline{\tau_{0 \to 1}}$ to a singleton translation of $\partial F_1(x_1)$.

## Main declarations

* `IsSubdiffSingletonUnder`, `isSubdiffSingletonUnder_def`,
  `isSubdiffSingletonUnder_iff`,
  `image_subdifferential_eq_singleton_of_isSubdiffSingletonUnder`,
  `isSubdiffSingletonUnder_erealCompositeObj`,
  `image_subdifferential_erealCompositeObj_eq_singleton`: abstract singleton
  subdifferential collapse under a continuous linear restriction operator $R$ and transfer to
  composite objectives $F_0 = f_0 + \psi$.
* `mgproxTauSet`, `mgproxTauSet_def`,
  `mem_mgproxTauSet_iff`,
  `mgproxTauSet_eq_image_of_isSubdiffSingletonUnder`,
  `mem_mgproxTauSet_iff_add_mem_of_isSubdiffSingletonUnder`: the cross-level FAS
  $\tau$-correction set and its collapse to a singleton translation of $\partial F_1(x_1)$.
* `separableERealObj`, `separableObj`,
  `mem_subdifferential_separableERealObj_iff`: separable objectives on
  `EuclideanSpace ℝ ι` and exact coordinatewise factorization of their subdifferentials.
* `activeCoordProj`, `smoothCoordSet`,
  `adaptiveRestriction`, `adaptiveProlongation_apply_of_not_subsingleton`,
  `isSubdiffSingletonUnder_adaptiveRestriction`,
  `adaptiveRestriction_apply_self_eq`,
  `adaptiveRestriction_shifted_abs_ne_self`: orthogonal coordinate projection,
  smooth-coordinate active set, adaptive restriction operator, main singleton-collapse theorem,
  kink-at-zero invariance $R(x)x = \overline{R}x$, and shifted-kink counterexample.
* `subdifferential_scaled_abs_eq`, `subdifferential_scaled_relu_eq`,
  `subdifferential_nonneg_indicator_eq`,
  `adaptiveRestriction_scaled_abs_apply_self`,
  `adaptiveRestriction_scaled_relu_apply_self`,
  `adaptiveRestriction_nonneg_indicator_apply_self`,
  `exists_fin2_not_isSubdiffSingletonUnder_and_adaptive`: exact 1D subdifferentials
  and global $R(x)x = \overline{R}x$ invariance for scaled $\ell_1$, ReLU, and the nonnegative
  orthant indicator, together with a `Fin 2` witness separating full and adaptive restriction.

## Source correspondence

Read against `2mgprox.tex` (lines 245–391):

* `\label{def:tau_mgprox1}`, `\label{def:tau_mgprox2}`: `IsSubdiffSingletonUnder`,
  `isSubdiffSingletonUnder_erealCompositeObj`, `mgproxTauSet`,
  `mgproxTauSet_eq_image_of_isSubdiffSingletonUnder`,
  `mem_mgproxTauSet_iff_add_mem_of_isSubdiffSingletonUnder`.
* `\label{eg:adaptiveR_L1}`, `\label{def:adaptiveR}`: `separableERealObj`,
  `separableObj`, `mem_subdifferential_separableERealObj_iff`,
  `activeCoordProj`, `smoothCoordSet`,
  `adaptiveRestriction`, `adaptiveProlongation_apply_of_not_subsingleton`,
  `isSubdiffSingletonUnder_adaptiveRestriction`.
* Remarks at `2mgprox.tex:382–389`: `adaptiveRestriction_apply_self_eq`,
  `adaptiveRestriction_shifted_abs_ne_self`,
  `adaptiveRestriction_scaled_abs_apply_self`,
  `adaptiveRestriction_scaled_relu_apply_self`,
  `adaptiveRestriction_nonneg_indicator_apply_self`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_04077

/-! ### 1. Abstract singleton subdifferential collapse and the MGProx $\tau$-set -/

section AbstractCollapse

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- A continuous linear restriction operator `R : H₀ →L[ℝ] H₁` collapses the subdifferential of
`ψ : H₀ → EReal` at `x` to a subsingleton when `R '' ∂ψ(x)` contains at most one element. -/
def IsSubdiffSingletonUnder (R : H₀ →L[ℝ] H₁) (ψ : H₀ → EReal) (x : H₀) : Prop :=
  Set.Subsingleton (R '' TauCeti.subdifferential (innerₗ H₀) ψ x)

/-- Defining formula for `IsSubdiffSingletonUnder`. -/
theorem isSubdiffSingletonUnder_def (R : H₀ →L[ℝ] H₁) (ψ : H₀ → EReal) (x : H₀) :
    IsSubdiffSingletonUnder R ψ x =
      Set.Subsingleton (R '' TauCeti.subdifferential (innerₗ H₀) ψ x) := rfl

@[simp, grind =]
theorem isSubdiffSingletonUnder_iff {R : H₀ →L[ℝ] H₁} {ψ : H₀ → EReal} {x : H₀} :
    IsSubdiffSingletonUnder R ψ x ↔
      Set.Subsingleton (R '' TauCeti.subdifferential (innerₗ H₀) ψ x) := Iff.rfl

/-- Pairwise equality form of `IsSubdiffSingletonUnder`: any two subgradients of `ψ` at `x` have
the same `R`-image. -/
theorem isSubdiffSingletonUnder_iff_forall_eq {R : H₀ →L[ℝ] H₁} {ψ : H₀ → EReal} {x : H₀} :
    IsSubdiffSingletonUnder R ψ x ↔
      ∀ q₁ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x,
        ∀ q₂ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x, R q₁ = R q₂ := by
  rw [isSubdiffSingletonUnder_iff]
  constructor
  · intro h q₁ hq₁ q₂ hq₂
    exact h ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
  · rintro h _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact h q₁ hq₁ q₂ hq₂

/-- Under `IsSubdiffSingletonUnder R ψ x`, any two subgradients `q₁, q₂ ∈ ∂ψ(x)` satisfy
`R q₁ = R q₂`. -/
theorem IsSubdiffSingletonUnder.map_eq {R : H₀ →L[ℝ] H₁} {ψ : H₀ → EReal} {x : H₀}
    (h : IsSubdiffSingletonUnder R ψ x) {q₁ q₂ : H₀}
    (hq₁ : q₁ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x)
    (hq₂ : q₂ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x) : R q₁ = R q₂ :=
  isSubdiffSingletonUnder_iff_forall_eq.1 h q₁ hq₁ q₂ hq₂

/-- The zero restriction operator collapses every subdifferential to a subsingleton. -/
theorem isSubdiffSingletonUnder_zero (ψ : H₀ → EReal) (x : H₀) :
    IsSubdiffSingletonUnder (0 : H₀ →L[ℝ] H₁) ψ x :=
  isSubdiffSingletonUnder_iff_forall_eq.2 fun _ _ _ _ ↦ rfl

/-- When `∂ψ(x)` is itself a subsingleton, every continuous linear operator `R` satisfies
`IsSubdiffSingletonUnder R ψ x`. -/
theorem isSubdiffSingletonUnder_of_subsingleton (R : H₀ →L[ℝ] H₁) {ψ : H₀ → EReal} {x : H₀}
    (h : (TauCeti.subdifferential (innerₗ H₀) ψ x).Subsingleton) :
    IsSubdiffSingletonUnder R ψ x :=
  h.image R

/-- If `IsSubdiffSingletonUnder R ψ x` holds and `q₀ ∈ ∂ψ(x)`, then `R '' ∂ψ(x)` equals the
singleton `{R q₀}`. -/
theorem image_subdifferential_eq_singleton_of_isSubdiffSingletonUnder {R : H₀ →L[ℝ] H₁}
    {ψ : H₀ → EReal} {x q₀ : H₀} (h : IsSubdiffSingletonUnder R ψ x)
    (hq₀ : q₀ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x) :
    R '' TauCeti.subdifferential (innerₗ H₀) ψ x = {R q₀} :=
  h.eq_singleton_of_mem ⟨q₀, hq₀, rfl⟩

/-- Exact subdifferential shift rule for `TauCeti.erealCompositeObj f ψ` when `f : H₀ → ℝ` is
convex on `Set.univ` with Fréchet derivative `innerSL ℝ g₀` at `x` and `ψ` has convex real
epigraph: `s ∈ ∂(f + ψ)(x) ↔ s - g₀ ∈ ∂ψ(x)`. No qualification or completeness hypothesis is
needed because `f` is finite and Fréchet differentiable at `x`. -/
theorem mem_subdifferential_erealCompositeObj_iff {f : H₀ → ℝ} {g₀ : H₀} {ψ : H₀ → EReal}
    {x s : H₀} (hf_conv : ConvexOn ℝ univ f) (hf_deriv : HasFDerivAt f (innerSL ℝ g₀) x)
    (hψ_conv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) :
    s ∈ TauCeti.subdifferential (innerₗ H₀) (TauCeti.erealCompositeObj f ψ) x ↔
      s - g₀ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x := by
  constructor
  · intro hs
    have hF_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H₀) hs
    have hψ_bot : ∀ z, ψ z ≠ ⊥ := fun z hbot ↦
      hF_bot z (TauCeti.erealCompositeObj_eq_bot_iff.2 hbot)
    have hx_top : ψ x ≠ ⊤ := fun htop ↦
      TauCeti.ne_top_of_mem_subdifferential (innerₗ H₀) hs
        (TauCeti.erealCompositeObj_eq_top_iff.2 htop)
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₀) hψ_bot hx_top).2
      fun z hz ↦ ?_
    rw [innerₗ_apply_apply, inner_sub_right]
    have hcomm : ⟪z - x, g₀⟫ = ⟪g₀, z - x⟫ := real_inner_comm _ _
    rw [hcomm]
    let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x z
    have hderiv : HasDerivAt φ ⟪g₀, z - x⟫ 0 := by
      have hd : HasFDerivAt f (innerSL ℝ g₀) (AffineMap.lineMap (k := ℝ) x z (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]; exact hf_deriv
      exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := H₀) (E := ℝ) (0 : ℝ)
        hd AffineMap.hasDerivAt_lineMap
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g₀, z - x⟫) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
    have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (ψ x).toReal - (ψ z).toReal + ⟪z - x, s⟫ ≤ slope φ 0 t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set w := AffineMap.lineMap (k := ℝ) x z t
      have hw_epi := TauCeti.le_coe_of_convex_epigraph hψ_conv hx_top hz
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← AffineMap.lineMap_apply_module (k := ℝ) x z t] at hw_epi
      have hw_top : ψ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
      have hw_real := EReal.toReal_le_toReal hw_epi (hψ_bot w) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hw_real
      have hF_w : TauCeti.erealCompositeObj f ψ w ≠ ⊤ :=
        mt TauCeti.erealCompositeObj_eq_top_iff.1 hw_top
      have hsub_w := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₀) hs hF_w
      have htoReal_x : (TauCeti.erealCompositeObj f ψ x).toReal = f x + (ψ x).toReal := by
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot x) hx_top, EReal.toReal_coe,
          TauCeti.compositeObj_def]
      have htoReal_w : (TauCeti.erealCompositeObj f ψ w).toReal = f w + (ψ w).toReal := by
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot w) hw_top, EReal.toReal_coe,
          TauCeti.compositeObj_def]
      have hwx : w - x = t • (z - x) := by
        dsimp only [w]
        rw [AffineMap.lineMap_apply_module' (k := ℝ) x z t, add_sub_cancel_right]
      rw [htoReal_x, htoReal_w, innerₗ_apply_apply, hwx, real_inner_smul_left] at hsub_w
      simp only [slope_def_field, φ, Function.comp_apply, AffineMap.lineMap_apply_zero, sub_zero]
      rw [le_div_iff₀ ht.1]
      change ((ψ x).toReal - (ψ z).toReal + ⟪z - x, s⟫) * t ≤ f w - f x
      nlinarith
    linarith [ge_of_tendsto hslope_lim hslope_ge]
  · intro hsub
    have hψ_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H₀) hsub
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₀) hsub
    have hF_bot := TauCeti.erealCompositeObj_ne_bot (f := f) hψ_bot
    have hFx_top : TauCeti.erealCompositeObj f ψ x ≠ ⊤ :=
      mt TauCeti.erealCompositeObj_eq_top_iff.1 hx_top
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₀) hF_bot hFx_top).2
      fun z hz_F ↦ ?_
    have hz_top : ψ z ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.2 hz_F
    have hpsi_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₀) hsub hz_top
    rw [innerₗ_apply_apply, inner_sub_right] at hpsi_le
    have hcomm : ⟪z - x, g₀⟫ = ⟪g₀, z - x⟫ := real_inner_comm _ _
    rw [hcomm] at hpsi_le
    have hf_le := (strongConvexOn_zero.2 hf_conv).add_add_le_of_hasFDerivWithinAt
      (mem_univ x) (mem_univ z) hf_deriv.hasFDerivWithinAt
    simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hf_le
    have htoReal_x : (TauCeti.erealCompositeObj f ψ x).toReal = f x + (ψ x).toReal := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot x) hx_top, EReal.toReal_coe,
        TauCeti.compositeObj_def]
    have htoReal_z : (TauCeti.erealCompositeObj f ψ z).toReal = f z + (ψ z).toReal := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ_bot z) hz_top, EReal.toReal_coe,
        TauCeti.compositeObj_def]
    rw [htoReal_x, htoReal_z, innerₗ_apply_apply]
    linarith

/-- Singleton subdifferential collapse transfers from the nonsmooth regularizer `ψ` to the
composite objective `TauCeti.erealCompositeObj f ψ` whenever `f` is convex and Fréchet
differentiable at `x` and `ψ` has convex real epigraph. -/
theorem isSubdiffSingletonUnder_erealCompositeObj {R : H₀ →L[ℝ] H₁} {f : H₀ → ℝ}
    {grad_f : H₀ → H₀} {ψ : H₀ → EReal} {x : H₀} (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hψ_conv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hR : IsSubdiffSingletonUnder R ψ x) :
    IsSubdiffSingletonUnder R (TauCeti.erealCompositeObj f ψ) x := by
  refine isSubdiffSingletonUnder_iff_forall_eq.2 fun s₁ hs₁ s₂ hs₂ ↦ ?_
  have h₁ := (mem_subdifferential_erealCompositeObj_iff hf_conv hf_deriv hψ_conv).1 hs₁
  have h₂ := (mem_subdifferential_erealCompositeObj_iff hf_conv hf_deriv hψ_conv).1 hs₂
  have heq := hR.map_eq h₁ h₂
  rw [map_sub, map_sub, sub_left_inj] at heq
  exact heq

/-- Explicit singleton formula for `R '' ∂(f + ψ)(x)` when `IsSubdiffSingletonUnder R ψ x` holds
and `q₀ ∈ ∂ψ(x)`: `R '' ∂(f + ψ)(x) = {R (grad_f x) + R q₀}`. -/
theorem image_subdifferential_erealCompositeObj_eq_singleton {R : H₀ →L[ℝ] H₁} {f : H₀ → ℝ}
    {grad_f : H₀ → H₀} {ψ : H₀ → EReal} {x q₀ : H₀} (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hψ_conv : Convex ℝ {p : H₀ × ℝ | ψ p.1 ≤ p.2}) (hR : IsSubdiffSingletonUnder R ψ x)
    (hq₀ : q₀ ∈ TauCeti.subdifferential (innerₗ H₀) ψ x) :
    R '' TauCeti.subdifferential (innerₗ H₀) (TauCeti.erealCompositeObj f ψ) x =
      {R (grad_f x) + R q₀} := by
  have hs₀ : grad_f x + q₀ ∈
      TauCeti.subdifferential (innerₗ H₀) (TauCeti.erealCompositeObj f ψ) x := by
    rw [mem_subdifferential_erealCompositeObj_iff hf_conv hf_deriv hψ_conv, add_sub_cancel_left]
    exact hq₀
  rw [image_subdifferential_eq_singleton_of_isSubdiffSingletonUnder
    (isSubdiffSingletonUnder_erealCompositeObj hf_conv hf_deriv hψ_conv hR) hs₀, map_add]

/-- The MGProx cross-level FAS $\tau$-correction set
$\underline{\tau_{0 \to 1}} = \partial F_1(x_1) \oplus (-R)\,\partial F_0(x_0)$ connecting a fine
point `x₀ : H₀` and a coarse point `x₁ : H₁`. -/
def mgproxTauSet (R : H₀ →L[ℝ] H₁) (F₀ : H₀ → EReal) (F₁ : H₁ → EReal) (x₀ : H₀) (x₁ : H₁) :
    Set H₁ :=
  {τ | ∃ s₁ ∈ TauCeti.subdifferential (innerₗ H₁) F₁ x₁,
    ∃ s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀ x₀, τ = s₁ - R s₀}

/-- Defining formula for `mgproxTauSet`. -/
theorem mgproxTauSet_def (R : H₀ →L[ℝ] H₁) (F₀ : H₀ → EReal) (F₁ : H₁ → EReal)
    (x₀ : H₀) (x₁ : H₁) :
    mgproxTauSet R F₀ F₁ x₀ x₁ =
      {τ | ∃ s₁ ∈ TauCeti.subdifferential (innerₗ H₁) F₁ x₁,
        ∃ s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀ x₀, τ = s₁ - R s₀} := rfl

@[simp, grind =]
theorem mem_mgproxTauSet_iff {R : H₀ →L[ℝ] H₁} {F₀ : H₀ → EReal} {F₁ : H₁ → EReal}
    {x₀ : H₀} {x₁ τ : H₁} :
    τ ∈ mgproxTauSet R F₀ F₁ x₀ x₁ ↔
      ∃ s₁ ∈ TauCeti.subdifferential (innerₗ H₁) F₁ x₁,
        ∃ s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀ x₀, τ = s₁ - R s₀ := Iff.rfl

/-- When `IsSubdiffSingletonUnder R F₀ x₀` holds and `s₀ ∈ ∂F₀(x₀)`, the Minkowski difference
`mgproxTauSet R F₀ F₁ x₀ x₁` collapses to the singleton translation `(· - R s₀) '' ∂F₁(x₁)`. -/
theorem mgproxTauSet_eq_image_of_isSubdiffSingletonUnder {R : H₀ →L[ℝ] H₁} {F₀ : H₀ → EReal}
    {F₁ : H₁ → EReal} {x₀ s₀ : H₀} (x₁ : H₁) (hR : IsSubdiffSingletonUnder R F₀ x₀)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀ x₀) :
    mgproxTauSet R F₀ F₁ x₀ x₁ =
      (fun s₁ ↦ s₁ - R s₀) '' TauCeti.subdifferential (innerₗ H₁) F₁ x₁ := by
  ext τ
  rw [mem_mgproxTauSet_iff, Set.mem_image]
  constructor
  · rintro ⟨s₁, hs₁, s₀', hs₀', rfl⟩
    exact ⟨s₁, hs₁, by rw [hR.map_eq hs₀ hs₀']⟩
  · rintro ⟨s₁, hs₁, rfl⟩
    exact ⟨s₁, hs₁, s₀, hs₀, rfl⟩

/-- Under `IsSubdiffSingletonUnder R F₀ x₀` and `s₀ ∈ ∂F₀(x₀)`, `τ` belongs to
`mgproxTauSet R F₀ F₁ x₀ x₁` if and only if `R s₀ + τ ∈ ∂F₁(x₁)`. -/
theorem mem_mgproxTauSet_iff_add_mem_of_isSubdiffSingletonUnder {R : H₀ →L[ℝ] H₁}
    {F₀ : H₀ → EReal} {F₁ : H₁ → EReal} {x₀ s₀ : H₀} {x₁ τ : H₁}
    (hR : IsSubdiffSingletonUnder R F₀ x₀)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀ x₀) :
    τ ∈ mgproxTauSet R F₀ F₁ x₀ x₁ ↔
      R s₀ + τ ∈ TauCeti.subdifferential (innerₗ H₁) F₁ x₁ := by
  rw [mgproxTauSet_eq_image_of_isSubdiffSingletonUnder x₁ hR hs₀, Set.mem_image]
  exact ⟨by rintro ⟨s₁, hs₁, rfl⟩; simpa using hs₁, fun h ↦ ⟨R s₀ + τ, h, by abel⟩⟩

end AbstractCollapse

/-! ### 2. Separable functions and coordinatewise subdifferential factorization -/

section SeparableFunctions

private lemma ereal_sum_ne_bot {α : Type*} {s : Finset α} {f : α → EReal}
    (hf : ∀ a ∈ s, f a ≠ ⊥) : ∑ a ∈ s, f a ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)⟩

private lemma ereal_sum_ne_top {α : Type*} {s : Finset α} {f : α → EReal}
    (hf : ∀ a ∈ s, f a ≠ ⊤) : ∑ a ∈ s, f a ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma ereal_sum_eq_top_of_exists {α : Type*} {s : Finset α} {f : α → EReal}
    (hbot : ∀ a ∈ s, f a ≠ ⊥) {a₀ : α} (ha₀ : a₀ ∈ s) (htop : f a₀ = ⊤) :
    ∑ a ∈ s, f a = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f ha₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot fun b hb ↦ hbot b (Finset.mem_of_mem_erase hb))

private lemma ereal_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_toReal_sum {α : Type*} {s : Finset α} {f : α → EReal}
    (hbot : ∀ a ∈ s, f a ≠ ⊥) (htop : ∀ a ∈ s, f a ≠ ⊤) :
    (∑ a ∈ s, f a).toReal = ∑ a ∈ s, (f a).toReal := by
  have heq : ∑ a ∈ s, f a = ((∑ a ∈ s, (f a).toReal : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    exact Finset.sum_congr rfl fun a ha ↦ (EReal.coe_toReal (htop a ha) (hbot a ha)).symm
  rw [heq, EReal.toReal_coe]

variable {ι : Type*} [Fintype ι]

/-- Extended-real separable functional $g(x) = \sum_{i \in \iota} g_i(x_i)$ on
`EuclideanSpace ℝ ι`. -/
def separableERealObj (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) : EReal :=
  ∑ i : ι, g i (x i)

/-- Defining formula for `separableERealObj`. -/
theorem separableERealObj_def (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) :
    separableERealObj g x = ∑ i : ι, g i (x i) := rfl

@[simp, grind =]
theorem separableERealObj_apply (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) :
    separableERealObj g x = ∑ i : ι, g i (x i) := rfl

/-- Real-valued separable functional $g(x) = \sum_{i \in \iota} g_i(x_i)$ on
`EuclideanSpace ℝ ι`. -/
def separableObj (g : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, g i (x i)

/-- Defining formula for `separableObj`. -/
theorem separableObj_def (g : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    separableObj g x = ∑ i : ι, g i (x i) := rfl

@[simp, grind =]
theorem separableObj_apply (g : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    separableObj g x = ∑ i : ι, g i (x i) := rfl

/-- Coercing coordinatewise real functions `g i : ℝ → ℝ` into `separableERealObj` agrees with
coercing `separableObj g x` to `EReal`. -/
theorem separableERealObj_coe (g : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) :
    separableERealObj (fun i t ↦ (g i t : EReal)) x = (separableObj g x : EReal) := by
  rw [separableERealObj_def, separableObj_def, ereal_coe_sum]

/-- When no coordinate component `g i` takes the value `⊥`, neither does `separableERealObj g`. -/
theorem separableERealObj_ne_bot {g : ι → ℝ → EReal} (hbot : ∀ i t, g i t ≠ ⊥)
    (x : EuclideanSpace ℝ ι) : separableERealObj g x ≠ ⊥ :=
  ereal_sum_ne_bot fun i _ ↦ hbot i (x i)

/-- When no coordinate component `g i` takes `⊥`, `separableERealObj g z ≠ ⊤` holds if and only if
`g i (z i) ≠ ⊤` for every coordinate `i : ι`. -/
theorem separableERealObj_ne_top_iff {g : ι → ℝ → EReal} (hbot : ∀ i t, g i t ≠ ⊥)
    (z : EuclideanSpace ℝ ι) :
    separableERealObj g z ≠ ⊤ ↔ ∀ i : ι, g i (z i) ≠ ⊤ := by
  rw [separableERealObj_def]
  refine ⟨fun h i hi ↦ h (ereal_sum_eq_top_of_exists (fun j _ ↦ hbot j (z j))
    (Finset.mem_univ i) hi), fun h ↦ ereal_sum_ne_top fun i _ ↦ h i⟩

/-- If every coordinate component `g i : ℝ → EReal` has convex real epigraph and never takes `⊥`,
then `separableERealObj g` has convex real epigraph on `EuclideanSpace ℝ ι`. -/
theorem convex_epigraph_separableERealObj {g : ι → ℝ → EReal}
    (hg_conv : ∀ i, Convex ℝ {p : ℝ × ℝ | g i p.1 ≤ p.2}) (hbot : ∀ i t, g i t ≠ ⊥) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | separableERealObj g p.1 ≤ p.2} := by
  rintro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hx_top : separableERealObj g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top rx) hx
  have hy_top : separableERealObj g y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top ry) hy
  have hxi_top := (separableERealObj_ne_top_iff hbot x).1 hx_top
  have hyi_top := (separableERealObj_ne_top_iff hbot y).1 hy_top
  have hx_le : ∑ i : ι, (g i (x i)).toReal ≤ rx := by
    have hr := EReal.toReal_le_toReal hx (separableERealObj_ne_bot hbot x) (EReal.coe_ne_top rx)
    rwa [separableERealObj_def, ereal_toReal_sum (fun i _ ↦ hbot i _) (fun i _ ↦ hxi_top i),
      EReal.toReal_coe] at hr
  have hy_le : ∑ i : ι, (g i (y i)).toReal ≤ ry := by
    have hr := EReal.toReal_le_toReal hy (separableERealObj_ne_bot hbot y) (EReal.coe_ne_top ry)
    rwa [separableERealObj_def, ereal_toReal_sum (fun i _ ↦ hbot i _) (fun i _ ↦ hyi_top i),
      EReal.toReal_coe] at hr
  calc
    separableERealObj g (a • x + b • y)
      ≤ ∑ i : ι, ((a * (g i (x i)).toReal + b * (g i (y i)).toReal : ℝ) : EReal) := by
        rw [separableERealObj_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          TauCeti.le_coe_of_convex_epigraph (hg_conv i) (hxi_top i) (hyi_top i) ha hb hab
    _ = ((a * ∑ i : ι, (g i (x i)).toReal + b * ∑ i : ι, (g i (y i)).toReal : ℝ) : EReal) := by
        rw [← ereal_coe_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ((a * rx + b * ry : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        nlinarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]

/-- **Coordinatewise subdifferential factorization on `EuclideanSpace ℝ ι`:** assuming
`∀ i, g i (x i) ≠ ⊤` and `∀ i t, g i t ≠ ⊥`, a vector `q` belongs to the subdifferential of
`separableERealObj g` at `x` if and only if each coordinate `q i` belongs to `∂(g i)(x i)`. -/
theorem mem_subdifferential_separableERealObj_iff {g : ι → ℝ → EReal}
    {x q : EuclideanSpace ℝ ι} (htop : ∀ i, g i (x i) ≠ ⊤) (hbot : ∀ i t, g i t ≠ ⊥) :
    q ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (separableERealObj g) x ↔
      ∀ i : ι, q i ∈ TauCeti.subdifferential (innerₗ ℝ) (g i) (x i) := by
  classical
  have hx_top : separableERealObj g x ≠ ⊤ := (separableERealObj_ne_top_iff hbot x).2 htop
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (EuclideanSpace ℝ ι))
    (separableERealObj_ne_bot hbot) hx_top]
  constructor
  · intro h i
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) (hbot i) (htop i)).2
      fun t ht ↦ ?_
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update (fun j ↦ x j) i t)
    have hz_coord : ∀ j : ι, g j (z j) ≠ ⊤ := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [z] using ht
      · simpa [z, Function.update_of_ne hji] using htop j
    have hz_top : separableERealObj g z ≠ ⊤ := (separableERealObj_ne_top_iff hbot z).2 hz_coord
    have hz := h z hz_top
    rw [separableERealObj_def, separableERealObj_def,
      ereal_toReal_sum (fun j _ ↦ hbot j _) (fun j _ ↦ htop j),
      ereal_toReal_sum (fun j _ ↦ hbot j _) (fun j _ ↦ hz_coord j),
      innerₗ_apply_apply, PiLp.inner_apply] at hz
    have hinner : (∑ j : ι, ⟪z j - x j, q j⟫) = ⟪t - x i, q i⟫ := by
      rw [Finset.sum_eq_single i]
      · simp [z]
      · intro j _ hji; simp [z, Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiff :
        (∑ j : ι, (g j (z j)).toReal) - (∑ j : ι, (g j (x j)).toReal) =
          (g i t).toReal - (g i (x i)).toReal := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [z]
      · intro j _ hji; simp [z, Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [innerₗ_apply_apply]
    have hz' : (∑ j : ι, (g j (x j)).toReal) + ⟪t - x i, q i⟫ ≤
        ∑ j : ι, (g j (z j)).toReal := by
      simpa only [PiLp.sub_apply] using hinner ▸ hz
    linarith
  · intro h z hz_top
    have hz_coord := (separableERealObj_ne_top_iff hbot z).1 hz_top
    rw [separableERealObj_def, separableERealObj_def,
      ereal_toReal_sum (fun j _ ↦ hbot j _) (fun j _ ↦ htop j),
      ereal_toReal_sum (fun j _ ↦ hbot j _) (fun j _ ↦ hz_coord j),
      innerₗ_apply_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) (h i) (hz_coord i)
    simpa only [innerₗ_apply_apply, PiLp.sub_apply] using hi

end SeparableFunctions

/-! ### 3. Adaptive restriction operator and kink-at-zero invariance -/

section SmoothCoordSet

variable {ι : Type*}

/-- Set of coordinates `i : ι` at which the 1D subdifferential `∂(g i)(x i)` is a subsingleton
(hence not multi-valued). -/
def smoothCoordSet (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) : Set ι :=
  {i : ι | (TauCeti.subdifferential (innerₗ ℝ) (g i) (x i)).Subsingleton}

/-- Defining formula for `smoothCoordSet`. -/
theorem smoothCoordSet_def (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) :
    smoothCoordSet g x =
      {i : ι | (TauCeti.subdifferential (innerₗ ℝ) (g i) (x i)).Subsingleton} := rfl

@[simp, grind =]
theorem mem_smoothCoordSet_iff {g : ι → ℝ → EReal} {x : EuclideanSpace ℝ ι} {i : ι} :
    i ∈ smoothCoordSet g x ↔
      (TauCeti.subdifferential (innerₗ ℝ) (g i) (x i)).Subsingleton := Iff.rfl

end SmoothCoordSet

section AdaptiveRestriction

variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Orthogonal coordinate projection onto a subset `S : Set ι` on `EuclideanSpace ℝ ι`, zeroing out
coordinates outside `S` without requiring decidability binders in public signatures. -/
def activeCoordProj (S : Set ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := by
  classical
  exact LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i ∈ S then x i else 0)
      map_add' := fun x y ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- Coordinate formula for `activeCoordProj` via classical choice. -/
theorem activeCoordProj_def (S : Set ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    activeCoordProj S x i =
      @ite ℝ (i ∈ S) (Classical.propDecidable (i ∈ S)) (x i) 0 := by
  simp only [activeCoordProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp]

@[simp, grind =]
theorem activeCoordProj_apply_of_mem {S : Set ι} {i : ι} (hi : i ∈ S)
    (x : EuclideanSpace ℝ ι) : activeCoordProj S x i = x i := by
  rw [activeCoordProj_def, ite_eq_left hi]

@[simp, grind =]
theorem activeCoordProj_apply_of_notMem {S : Set ι} {i : ι} (hi : i ∉ S)
    (x : EuclideanSpace ℝ ι) : activeCoordProj S x i = 0 := by
  rw [activeCoordProj_def, ite_eq_right hi]

/-- Explicit `ite` evaluation lemma for `activeCoordProj S x i` under any `[Decidable (i ∈ S)]`. -/
theorem activeCoordProj_apply (S : Set ι) [DecidablePred (· ∈ S)] (x : EuclideanSpace ℝ ι)
    (i : ι) : activeCoordProj S x i = if i ∈ S then x i else 0 := by
  by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem activeCoordProj_univ :
    activeCoordProj (Set.univ : Set ι) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext x i; simp

@[simp]
theorem activeCoordProj_empty :
    activeCoordProj (∅ : Set ι) = 0 := by
  ext x i; simp

/-- `activeCoordProj S` is symmetric with respect to the Euclidean inner product. -/
theorem inner_activeCoordProj_left (S : Set ι) (x y : EuclideanSpace ℝ ι) :
    ⟪activeCoordProj S x, y⟫ = ⟪x, activeCoordProj S y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- `activeCoordProj S` is self-adjoint (`(activeCoordProj S).adjoint = activeCoordProj S`). -/
@[simp, grind =]
theorem adjoint_activeCoordProj (S : Set ι) :
    (activeCoordProj S).adjoint = activeCoordProj S := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun z ↦ ?_
  calc
    ⟪(activeCoordProj S).adjoint y, z⟫ = ⟪y, activeCoordProj S z⟫ :=
      ContinuousLinearMap.adjoint_inner_left _ z y
    _ = ⟪activeCoordProj S y, z⟫ := (inner_activeCoordProj_left S y z).symm

/-- `activeCoordProj S` is idempotent. -/
@[simp, grind =]
theorem activeCoordProj_idem (S : Set ι) :
    (activeCoordProj S).comp (activeCoordProj S) = activeCoordProj S := by
  ext x i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Pointwise norm contraction `‖activeCoordProj S x‖ ≤ ‖x‖`. -/
theorem norm_activeCoordProj_apply_le (S : Set ι) (x : EuclideanSpace ℝ ι) :
    ‖activeCoordProj S x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, sq_nonneg]

/-- Operator norm bound `‖activeCoordProj S‖ ≤ 1`. -/
theorem norm_activeCoordProj_le_one (S : Set ι) : ‖activeCoordProj S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_activeCoordProj_apply_le S x

/-- Adaptive restriction operator $R(x) = \overline{R} \circ P_{\mathrm{smooth}(g, x)}$ associated
with a full restriction operator `Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁` and a separable regularizer
`g` at `x`, zeroing out columns corresponding to coordinates with multi-valued subdifferentials. -/
def adaptiveRestriction (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (g : ι → ℝ → EReal)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] H₁ :=
  Rbar.comp (activeCoordProj (smoothCoordSet g x))

/-- Defining formula for `adaptiveRestriction`. -/
theorem adaptiveRestriction_def (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (g : ι → ℝ → EReal)
    (x : EuclideanSpace ℝ ι) :
    adaptiveRestriction Rbar g x = Rbar.comp (activeCoordProj (smoothCoordSet g x)) := rfl

@[simp, grind =]
theorem adaptiveRestriction_apply (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (g : ι → ℝ → EReal)
    (x z : EuclideanSpace ℝ ι) :
    adaptiveRestriction Rbar g x z = Rbar (activeCoordProj (smoothCoordSet g x) z) := rfl

/-- Operator norm bound `‖adaptiveRestriction Rbar g x‖ ≤ ‖Rbar‖`. -/
theorem norm_adaptiveRestriction_le (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (g : ι → ℝ → EReal)
    (x : EuclideanSpace ℝ ι) : ‖adaptiveRestriction Rbar g x‖ ≤ ‖Rbar‖ := by
  calc
    ‖adaptiveRestriction Rbar g x‖ ≤ ‖Rbar‖ * ‖activeCoordProj (smoothCoordSet g x)‖ :=
      ContinuousLinearMap.opNorm_comp_le Rbar _
    _ ≤ ‖Rbar‖ * 1 := mul_le_mul_of_nonneg_left (norm_activeCoordProj_le_one _) (norm_nonneg Rbar)
    _ = ‖Rbar‖ := mul_one _

/-- Adjoint formula for `adaptiveRestriction` on a complete coarse Hilbert space `H₁`:
`(adaptiveRestriction Rbar g x).adjoint = (activeCoordProj (smoothCoordSet g x)).comp Rbar.adjoint`,
zeroing out rows of `Rbar.adjoint` at non-differentiable fine coordinates. -/
theorem adjoint_adaptiveRestriction [CompleteSpace H₁] (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι) :
    (adaptiveRestriction Rbar g x).adjoint =
      (activeCoordProj (smoothCoordSet g x)).comp Rbar.adjoint := by
  rw [adaptiveRestriction_def, ContinuousLinearMap.adjoint_comp, adjoint_activeCoordProj]

/-- At any fine coordinate `i` where `∂(g i)(x i)` is multi-valued (`¬ Subsingleton`), the scaled
adaptive prolongation `(c • (adaptiveRestriction Rbar g x).adjoint) u` vanishes at coordinate `i`,
so non-differentiable fine coordinates receive zero coarse-grid correction. -/
theorem adaptiveProlongation_apply_of_not_subsingleton [CompleteSpace H₁]
    (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (g : ι → ℝ → EReal) (x : EuclideanSpace ℝ ι)
    (c : ℝ) (u : H₁) {i : ι}
    (hi : ¬ (TauCeti.subdifferential (innerₗ ℝ) (g i) (x i)).Subsingleton) :
    (c • (adaptiveRestriction Rbar g x).adjoint) u i = 0 := by
  have hi' : i ∉ smoothCoordSet g x := by simpa only [mem_smoothCoordSet_iff] using hi
  rw [smul_apply, adjoint_adaptiveRestriction, ContinuousLinearMap.comp_apply,
    PiLp.smul_apply, activeCoordProj_apply_of_notMem hi', smul_zero]

/-- **Main adaptive subdifferential collapse theorem:** for any continuous linear full restriction
operator `Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁`, any separable regularizer `g` finite at `x`
(`∀ i, g i (x i) ≠ ⊤`) and avoiding `⊥` (`∀ i t, g i t ≠ ⊥`), and any `x : EuclideanSpace ℝ ι`,
`adaptiveRestriction Rbar g x` collapses `∂(separableERealObj g)(x)` to a subsingleton! -/
theorem isSubdiffSingletonUnder_adaptiveRestriction (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    {g : ι → ℝ → EReal} {x : EuclideanSpace ℝ ι} (htop : ∀ i, g i (x i) ≠ ⊤)
    (hbot : ∀ i t, g i t ≠ ⊥) :
    IsSubdiffSingletonUnder (adaptiveRestriction Rbar g x) (separableERealObj g) x := by
  refine isSubdiffSingletonUnder_iff_forall_eq.2 fun q₁ hq₁ q₂ hq₂ ↦ ?_
  have h₁ := (mem_subdifferential_separableERealObj_iff htop hbot).1 hq₁
  have h₂ := (mem_subdifferential_separableERealObj_iff htop hbot).1 hq₂
  rw [adaptiveRestriction_apply, adaptiveRestriction_apply]
  congr 1
  ext i
  by_cases hi : i ∈ smoothCoordSet g x
  · rw [activeCoordProj_apply_of_mem hi, activeCoordProj_apply_of_mem hi]
    exact hi (h₁ i) (h₂ i)
  · rw [activeCoordProj_apply_of_notMem hi, activeCoordProj_apply_of_notMem hi]

/-- **Kink-at-zero invariance:** whenever every coordinate `i` with a multi-valued subdifferential
`∂(g i)(x i)` satisfies `x i = 0`, applying `adaptiveRestriction Rbar g x` to `x` itself agrees
with the full restriction `Rbar x`. -/
theorem adaptiveRestriction_apply_self_eq (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    {g : ι → ℝ → EReal} {x : EuclideanSpace ℝ ι}
    (hkink : ∀ i, ¬ (TauCeti.subdifferential (innerₗ ℝ) (g i) (x i)).Subsingleton → x i = 0) :
    adaptiveRestriction Rbar g x x = Rbar x := by
  rw [adaptiveRestriction_apply]
  congr 1
  ext i
  by_cases hi : i ∈ smoothCoordSet g x
  · exact activeCoordProj_apply_of_mem hi x
  · rw [activeCoordProj_apply_of_notMem hi, hkink i (by simpa [mem_smoothCoordSet_iff] using hi)]

end AdaptiveRestriction

/-! ### 4. Canonical nonsmooth regularizers, shifted-kink counterexample, and witnesses -/

section CanonicalRegularizersAndWitnesses

/-- Exact 1D subdifferential of the scaled absolute value $t \mapsto w |t|$ (`0 ≤ w`):
`[-w, w]` at `0`, `{w}` for `0 < t`, and `{-w}` for `t < 0`. -/
theorem subdifferential_scaled_abs_eq {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun s : ℝ ↦ ((w * |s| : ℝ) : EReal)) t =
      if t = 0 then Set.Icc (-w) w else if 0 < t then {w} else {-w} := by
  ext q
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right ht.ne, ite_eq_right (not_lt.2 ht.le), Set.mem_singleton_iff]
    constructor
    · intro h
      have hp := h (t / 2)
      have hm := h (2 * t)
      rw [abs_of_neg ht, abs_of_neg (by linarith : t / 2 < 0)] at hp
      rw [abs_of_neg ht, abs_of_neg (by linarith : 2 * t < 0)] at hm
      nlinarith
    · intro hq s
      subst q
      rw [abs_of_neg ht]
      have hs : -w * s ≤ w * |s| := by
        have hle := neg_abs_le s
        nlinarith
      nlinarith
  · simp only [ite_true, abs_zero, mul_zero, zero_add, sub_zero, Set.mem_Icc]
    constructor
    · intro h
      have h1 := h 1
      have hm1 := h (-1)
      norm_num at h1 hm1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩ s
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]; nlinarith
      · rw [abs_of_nonpos hs]; nlinarith
  · rw [ite_eq_right ht.ne', ite_eq_left ht, Set.mem_singleton_iff]
    constructor
    · intro h
      have hp := h (2 * t)
      have hm := h (t / 2)
      rw [abs_of_pos ht, abs_of_pos (by linarith : 0 < 2 * t)] at hp
      rw [abs_of_pos ht, abs_of_pos (by linarith : 0 < t / 2)] at hm
      nlinarith
    · intro hq s
      subst q
      rw [abs_of_pos ht]
      have hs : w * s ≤ w * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hw
      nlinarith

/-- For `0 < w`, the 1D subdifferential of `s ↦ w * |s|` at `t` is a subsingleton if and only if
`t ≠ 0`. -/
theorem subsingleton_subdifferential_scaled_abs_iff {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (TauCeti.subdifferential (innerₗ ℝ) (fun s : ℝ ↦ ((w * |s| : ℝ) : EReal)) t).Subsingleton ↔
      t ≠ 0 := by
  rw [subdifferential_scaled_abs_eq hw.le]
  by_cases ht : t = 0
  · subst ht
    simp only [ite_true, ne_eq, not_true_eq_false, iff_false]
    intro hsub
    have hmem1 : w ∈ Set.Icc (-w) w := ⟨by linarith, le_rfl⟩
    have hmem2 : -w ∈ Set.Icc (-w) w := ⟨le_rfl, by linarith⟩
    have heq := hsub hmem1 hmem2
    linarith
  · rw [ite_eq_right ht]
    simp only [ne_eq, ht, not_false_eq_true, iff_true]
    split_ifs <;> exact Set.subsingleton_singleton

/-- Exact 1D subdifferential of the scaled ReLU $t \mapsto w \max(t, 0)$ (`0 ≤ w`):
`[0, w]` at `0`, `{w}` for `0 < t`, and `{0}` for `t < 0`. -/
theorem subdifferential_scaled_relu_eq {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun s : ℝ ↦ ((w * max s 0 : ℝ) : EReal)) t =
      if t = 0 then Set.Icc 0 w else if 0 < t then {w} else {0} := by
  ext q
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right ht.ne, ite_eq_right (not_lt.2 ht.le), Set.mem_singleton_iff]
    constructor
    · intro h
      have hp := h (t / 2)
      have hm := h (2 * t)
      rw [max_eq_right ht.le, max_eq_right (by linarith : t / 2 ≤ 0)] at hp
      rw [max_eq_right ht.le, max_eq_right (by linarith : 2 * t ≤ 0)] at hm
      nlinarith
    · intro hq s
      subst q
      rw [max_eq_right ht.le]
      nlinarith [le_max_right s 0]
  · simp only [ite_true, max_self, mul_zero, zero_add, sub_zero, Set.mem_Icc]
    constructor
    · intro h
      have h1 := h 1
      have hm1 := h (-1)
      norm_num at h1 hm1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩ s
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; nlinarith
      · rw [max_eq_right hs]; nlinarith
  · rw [ite_eq_right ht.ne', ite_eq_left ht, Set.mem_singleton_iff]
    constructor
    · intro h
      have hp := h (2 * t)
      have hm := h (t / 2)
      rw [max_eq_left ht.le, max_eq_left (by linarith : 0 ≤ 2 * t)] at hp
      rw [max_eq_left ht.le, max_eq_left (by linarith : 0 ≤ t / 2)] at hm
      nlinarith
    · intro hq s
      subst q
      rw [max_eq_left ht.le]
      have hs : w * s ≤ w * max s 0 := mul_le_mul_of_nonneg_left (le_max_left s 0) hw
      nlinarith

/-- Exact 1D subdifferential of the nonnegative-ray indicator $\iota_{[0, \infty)}(t)$:
`(-∞, 0]` at `0`, `{0}` for `0 < t`, and `∅` for `t < 0`. -/
theorem subdifferential_nonneg_indicator_eq (t : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun s : ℝ ↦ if 0 ≤ s then (0 : EReal) else ⊤) t =
      if t = 0 then Set.Iic 0 else if 0 < t then {0} else ∅ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right ht.ne, ite_eq_right (not_lt.2 ht.le)]
    exact TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ ℝ) (ite_eq_right (not_le.2 ht))
  · simp only [ite_true]
    ext q
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    change q ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun s : ℝ ↦ if s ∈ Set.Ici (0 : ℝ) then ((0 : ℝ) : EReal) else ⊤) 0 ↔ q ∈ Set.Iic 0
    rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) h0]
    simp only [Set.mem_Ici, zero_add, sub_zero, innerₗ_apply_apply, RCLike.inner_apply,
      conj_trivial, Set.mem_Iic]
    exact ⟨fun h ↦ by simpa using h 1 zero_le_one,
      fun hq s hs ↦ mul_nonpos_of_nonpos_of_nonneg hq hs⟩
  · rw [ite_eq_right ht.ne', ite_eq_left ht]
    ext q
    have ht' : t ∈ Set.Ici (0 : ℝ) := ht.le
    change q ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun s : ℝ ↦ if s ∈ Set.Ici (0 : ℝ) then ((0 : ℝ) : EReal) else ⊤) t ↔ q ∈ ({0} : Set ℝ)
    rw [TauCeti.mem_subdifferential_ite_iff (innerₗ ℝ) ht']
    simp only [Set.mem_Ici, zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have hp := h (2 * t) (by linarith)
      have hm := h (t / 2) (by linarith)
      nlinarith
    · rintro rfl _ _
      simp

/-- **Global kink-at-zero invariance for weighted $\ell_1$:** for any weights `w : ι → ℝ` with
`0 ≤ w i` and any full restriction operator `Rbar`, `adaptiveRestriction` applied to `x` equals
`Rbar x` everywhere on `EuclideanSpace ℝ ι`. -/
theorem adaptiveRestriction_scaled_abs_apply_self {ι H₁ : Type*} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ ι) :
    adaptiveRestriction Rbar (fun i s ↦ ((w i * |s| : ℝ) : EReal)) x x = Rbar x := by
  refine adaptiveRestriction_apply_self_eq Rbar fun i hi ↦ ?_
  by_contra hne
  apply hi
  rw [subdifferential_scaled_abs_eq (hw i), ite_eq_right hne]
  split_ifs <;> exact Set.subsingleton_singleton

/-- **Global kink-at-zero invariance for weighted ReLU:** for any weights `w : ι → ℝ` with
`0 ≤ w i` and any full restriction operator `Rbar`, `adaptiveRestriction` applied to `x` equals
`Rbar x` everywhere on `EuclideanSpace ℝ ι`. -/
theorem adaptiveRestriction_scaled_relu_apply_self {ι H₁ : Type*} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ ι) :
    adaptiveRestriction Rbar (fun i s ↦ ((w i * max s 0 : ℝ) : EReal)) x x = Rbar x := by
  refine adaptiveRestriction_apply_self_eq Rbar fun i hi ↦ ?_
  by_contra hne
  apply hi
  rw [subdifferential_scaled_relu_eq (hw i), ite_eq_right hne]
  split_ifs <;> exact Set.subsingleton_singleton

/-- **Global kink-at-zero invariance for the nonnegative orthant indicator**
$g_i(s) = \iota_{[0, \infty)}(s)$: for any full restriction operator `Rbar` and EVERY vector
`x : EuclideanSpace ℝ ι` (even outside the nonnegative orthant, where `∂g_i(x_i) = ∅` is already
a subsingleton!), `adaptiveRestriction` applied to `x` equals `Rbar x`. -/
theorem adaptiveRestriction_nonneg_indicator_apply_self {ι H₁ : Type*} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)
    (x : EuclideanSpace ℝ ι) :
    adaptiveRestriction Rbar (fun _ s ↦ if 0 ≤ s then (0 : EReal) else ⊤) x x = Rbar x := by
  refine adaptiveRestriction_apply_self_eq Rbar fun i hi ↦ ?_
  by_contra hne
  apply hi
  rw [subdifferential_nonneg_indicator_eq, ite_eq_right hne]
  split_ifs
  · exact Set.subsingleton_singleton
  · exact Set.subsingleton_empty

/-- **Shifted-kink sharpness counterexample (`2mgprox.tex:386–388`):** when the non-differentiable
kink is shifted to `x = 1` via $g_0(s) = |s - 1|$, at $x = (1, 0) \in \mathbb{R}^2$ the identity
restriction `Rbar = id` satisfies `adaptiveRestriction id g x x = 0 ≠ x = id x`. -/
theorem adaptiveRestriction_shifted_abs_ne_self :
    let g : Fin 2 → ℝ → EReal := fun _ s ↦ ((|s - 1| : ℝ) : EReal)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    adaptiveRestriction (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) g x x ≠ x := by
  intro g x heq
  have hx0 : x 0 = 1 := rfl
  have hnot_sub : ¬ (TauCeti.subdifferential (innerₗ ℝ) (g 0) (x 0)).Subsingleton := by
    intro hsub
    have hmem1 : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 0) (x 0) := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro s
      simpa only [hx0, sub_self, abs_zero, zero_add, innerₗ_apply_apply, RCLike.inner_apply,
        conj_trivial, one_mul] using le_abs_self (s - 1)
    have hmem2 : (-1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 0) (x 0) := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro s
      simpa only [hx0, sub_self, abs_zero, zero_add, innerₗ_apply_apply, RCLike.inner_apply,
        conj_trivial, neg_mul, one_mul] using neg_le_abs (s - 1)
    have h1 := hsub hmem1 hmem2
    norm_num at h1
  have hnot_mem : (0 : Fin 2) ∉ smoothCoordSet g x := by
    simpa only [mem_smoothCoordSet_iff] using hnot_sub
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  rw [adaptiveRestriction_apply, ContinuousLinearMap.id_apply,
    activeCoordProj_apply_of_notMem hnot_mem, hx0] at h0
  norm_num at h0

/-- **Domain-authentic `Fin 2` non-vacuity and non-tautology witness:** for the 2-to-1 summing
restriction $\overline{R}(x_0, x_1) = x_0 + x_1$ from `EuclideanSpace ℝ (Fin 2)` to `ℝ` and the
$\ell_1$ regularizer $g_i(s) = |s|$ at $x = (0, 2)$:
1. Full restriction fails singleton collapse:
   `¬ IsSubdiffSingletonUnder Rbar (separableERealObj g) x`.
2. Adaptive restriction achieves singleton collapse:
   `IsSubdiffSingletonUnder (adaptiveRestriction Rbar g x) (separableERealObj g) x`.
3. Adaptive restriction is nontrivial at `x`: `adaptiveRestriction Rbar g x x = 2 ≠ 0` and agrees
   with `Rbar x`. -/
theorem exists_fin2_not_isSubdiffSingletonUnder_and_adaptive :
    ∃ (Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (g : Fin 2 → ℝ → EReal) (x : EuclideanSpace ℝ (Fin 2)),
      ¬ IsSubdiffSingletonUnder Rbar (separableERealObj g) x ∧
      IsSubdiffSingletonUnder (adaptiveRestriction Rbar g x) (separableERealObj g) x ∧
      adaptiveRestriction Rbar g x x = Rbar x ∧
      adaptiveRestriction Rbar g x x ≠ 0 := by
  let Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
  let g : Fin 2 → ℝ → EReal := fun _ s ↦ ((1 * |s| : ℝ) : EReal)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  have htop : ∀ i : Fin 2, g i (x i) ≠ ⊤ := fun _ ↦ EReal.coe_ne_top _
  have hbot : ∀ (i : Fin 2) (t : ℝ), g i t ≠ ⊥ := fun _ _ ↦ EReal.coe_ne_bot _
  refine ⟨Rbar, g, x, ?_, isSubdiffSingletonUnder_adaptiveRestriction Rbar htop hbot,
    adaptiveRestriction_scaled_abs_apply_self Rbar (fun _ ↦ zero_le_one) x, ?_⟩
  · intro hsub
    let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hq₁ : q₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (separableERealObj g) x := by
      rw [mem_subdifferential_separableERealObj_iff htop hbot]
      intro i
      fin_cases i
      · change (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 0) 0
        rw [subdifferential_scaled_abs_eq zero_le_one]
        simp
      · change (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 1) 2
        rw [subdifferential_scaled_abs_eq zero_le_one]
        norm_num
    have hq₂ : q₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (separableERealObj g) x := by
      rw [mem_subdifferential_separableERealObj_iff htop hbot]
      intro i
      fin_cases i
      · change (-1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 0) 0
        rw [subdifferential_scaled_abs_eq zero_le_one]
        simp
      · change (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g 1) 2
        rw [subdifferential_scaled_abs_eq zero_le_one]
        norm_num
    have heq := hsub.map_eq hq₁ hq₂
    have hval1 : Rbar q₁ = 2 := by simp [Rbar, q₁]; norm_num
    have hval2 : Rbar q₂ = 0 := by simp [Rbar, q₂]
    linarith
  · rw [adaptiveRestriction_scaled_abs_apply_self Rbar (fun _ ↦ zero_le_one) x]
    simp [Rbar, x]

end CanonicalRegularizersAndWitnesses

end Papers.arxiv_2302_04077
end
end
