/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2302_07545.Preliminaries
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Inexact Inertial Proximal-Gradient Subproblems and Primal-Dual Stopping

Composite optimization setup, inertial proximal-gradient subproblem, $\varepsilon$-subdifferential
inexactness criterion, and primal-dual stopping procedure in Section 4 (through Section 4.1.1) of
Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence
framework with application to inertial inexact forward--backward methods*, Computational
Optimization and Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean
axioms.

## Main declarations
- `IsProperClosedConvex`, `IsSmoothOnDomainClosure`, `HasLipschitzGradOnDomain`,
  `IsCompositeBoundedBelow`, `lowerSemicontinuous_erealCompositeObj`,
  `descent_lemma_on_effectiveDomain`, `isStationaryPoint_erealCompositeObj_iff`.
- `inertialSubproblem`, `exactInertialProx`, `IsInexactInertialProx`,
  `isInexactInertialProx_iff_ratio_le`,
  `isInexactInertialProx_iff_zero_mem_approxSubdifferential`.
- `primalDualPoint`, `primalDualObj`, `primalDualObj_le_inertialSubproblem`,
  `isInexactInertialProx_of_primalDual_certificate`, `exists_nat_primalDual_stopping`.

## Source correspondence
Anchored to `Section_applications_COAP.tex` (`arXiv:2302.07545v1`,
lines 1–142):
- `Section_applications_COAP.tex:2–22` (`\eqref{composite_problem}`,
  –, `\eqref{sum:subdiff}`): `effectiveDomain_erealCompositeObj`,
  `IsProperClosedConvex`, `IsSmoothOnDomainClosure`, `HasLipschitzGradOnDomain`,
  `IsCompositeBoundedBelow`, `isProperPotential_erealCompositeObj`,
  `lowerSemicontinuous_erealCompositeObj`, `descent_lemma_on_effectiveDomain`,
  `toDual_mem_limitingSubdiff_erealCompositeObj_iff`, `isStationaryPoint_erealCompositeObj_iff`.
- `Section_applications_COAP.tex:37–75` (`\eqref{hsigma}`, `\eqref{hydef}`, `\eqref{eq:optimal}`,
  `\eqref{inexact_crit1}`–`\eqref{inexact_crit3}`): `inertialSubproblem`, `exactInertialProx`,
  `eq_exactInertialProx_iff_isMinOn`, `eq_exactInertialProx_iff_zero_mem_subdifferential`,
  `eq_exactInertialProx_iff_mem_subdifferential_f₁`, `IsInexactInertialProx`,
  `isInexactInertialProx_iff_ratio_le`,
  `isInexactInertialProx_iff_zero_mem_approxSubdifferential`, `eq_exactInertialProx_of_tau_zero`.
- `Section_applications_COAP.tex:76–142` (`\eqref{f1form}`, `\eqref{eq:dual}`,
  `\eqref{eq:ty_practical}`): `primalDualPoint`, `primalDualSmoothPart`, `primalDualObj`,
  `primalDualObj_le_inertialSubproblem`, `isInexactInertialProx_of_primalDual_certificate`,
  `eventually_primalDual_stopping`, `exists_nat_primalDual_stopping`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Composite Objective and Standing Assumptions -/
section CompositeBasic
variable {H : Type*}
/-- Adding a finite real-valued function `f₀` preserves the effective domain of `f₁`. -/
@[simp] theorem effectiveDomain_erealCompositeObj (f₀ : H → ℝ) (f₁ : H → EReal) :
    effectiveDomain (TauCeti.erealCompositeObj f₀ f₁) = effectiveDomain f₁ := by
  ext x; simp [TauCeti.erealCompositeObj_eq_top_iff]
/-- Lower boundedness of `TauCeti.erealCompositeObj f₀ f₁` by a real constant. -/
def IsCompositeBoundedBelow (f₀ : H → ℝ) (f₁ : H → EReal) : Prop :=
  ∃ m : ℝ, ∀ x : H, (m : EReal) ≤ TauCeti.erealCompositeObj f₀ f₁ x
theorem isCompositeBoundedBelow_def (f₀ : H → ℝ) (f₁ : H → EReal) :
    IsCompositeBoundedBelow f₀ f₁ =
      ∃ m : ℝ, ∀ x : H, (m : EReal) ≤ TauCeti.erealCompositeObj f₀ f₁ x := rfl
@[simp, grind =] theorem isCompositeBoundedBelow_iff {f₀ : H → ℝ} {f₁ : H → EReal} :
    IsCompositeBoundedBelow f₀ f₁ ↔
      ∃ m : ℝ, ∀ x : H, (m : EReal) ≤ TauCeti.erealCompositeObj f₀ f₁ x := Iff.rfl
/-- Properness of `TauCeti.erealCompositeObj f₀ f₁` when `f₁` is a proper potential. -/
theorem isProperPotential_erealCompositeObj (f₀ : H → ℝ) {f₁ : H → EReal}
    (hf₁ : IsProperPotential f₁) : IsProperPotential (TauCeti.erealCompositeObj f₀ f₁) :=
  let ⟨z₀, hz₀⟩ := hf₁.exists_ne_top
  ⟨TauCeti.erealCompositeObj_ne_bot hf₁.ne_bot, z₀, mt TauCeti.erealCompositeObj_eq_top_iff.1 hz₀⟩
end CompositeBasic
section ProperClosedConvex
variable {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
/-- Properness, lower semicontinuity, and epigraphical convexity of `f₁ : H → EReal`. -/
def IsProperClosedConvex (f₁ : H → EReal) : Prop :=
  IsProperPotential f₁ ∧ LowerSemicontinuous f₁ ∧ Convex ℝ {p : H × ℝ | f₁ p.1 ≤ (p.2 : EReal)}
theorem isProperClosedConvex_def (f₁ : H → EReal) : IsProperClosedConvex f₁ =
    (IsProperPotential f₁ ∧ LowerSemicontinuous f₁ ∧
      Convex ℝ {p : H × ℝ | f₁ p.1 ≤ (p.2 : EReal)}) := rfl
@[simp, grind =] theorem isProperClosedConvex_iff {f₁ : H → EReal} : IsProperClosedConvex f₁ ↔
    IsProperPotential f₁ ∧ LowerSemicontinuous f₁ ∧
      Convex ℝ {p : H × ℝ | f₁ p.1 ≤ (p.2 : EReal)} := Iff.rfl
/-- Properness extracted from `IsProperClosedConvex`. -/
theorem IsProperClosedConvex.isProperPotential {f₁ : H → EReal} (h : IsProperClosedConvex f₁) :
    IsProperPotential f₁ := h.1
/-- Lower semicontinuity extracted from `IsProperClosedConvex`. -/
theorem IsProperClosedConvex.lowerSemicontinuous {f₁ : H → EReal} (h : IsProperClosedConvex f₁) :
    LowerSemicontinuous f₁ := h.2.1
/-- Epigraphical convexity extracted from `IsProperClosedConvex`. -/
theorem IsProperClosedConvex.convex_epigraph {f₁ : H → EReal} (h : IsProperClosedConvex f₁) :
    Convex ℝ {p : H × ℝ | f₁ p.1 ≤ (p.2 : EReal)} := h.2.2
/-- A proper closed convex extended-real function never takes `⊥`. -/
theorem IsProperClosedConvex.ne_bot {f₁ : H → EReal} (h : IsProperClosedConvex f₁) (x : H) :
    f₁ x ≠ ⊥ := h.1.ne_bot x
/-- The effective domain of a proper closed convex function is convex. -/
theorem IsProperClosedConvex.convex_effectiveDomain {f₁ : H → EReal}
    (h : IsProperClosedConvex f₁) : Convex ℝ (effectiveDomain f₁) :=
  TauCeti.convex_setOf_ne_top h.convex_epigraph
end ProperClosedConvex
section SmoothDomainClosure
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Continuous differentiability of `f₀` on an open neighborhood `Ω₀` of `closure (dom f₁)`. -/
def IsSmoothOnDomainClosure (f₀ : H → ℝ) (f₁ : H → EReal) (Ω₀ : Set H) : Prop :=
  IsOpen Ω₀ ∧ closure (effectiveDomain f₁) ⊆ Ω₀ ∧ ContDiffOn ℝ 1 f₀ Ω₀
theorem isSmoothOnDomainClosure_def (f₀ : H → ℝ) (f₁ : H → EReal) (Ω₀ : Set H) :
    IsSmoothOnDomainClosure f₀ f₁ Ω₀ =
      (IsOpen Ω₀ ∧ closure (effectiveDomain f₁) ⊆ Ω₀ ∧ ContDiffOn ℝ 1 f₀ Ω₀) := rfl
@[simp, grind =] theorem isSmoothOnDomainClosure_iff {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} :
    IsSmoothOnDomainClosure f₀ f₁ Ω₀ ↔
      IsOpen Ω₀ ∧ closure (effectiveDomain f₁) ⊆ Ω₀ ∧ ContDiffOn ℝ 1 f₀ Ω₀ := Iff.rfl
/-- Pointwise `C¹` regularity of `f₀` at any point of `effectiveDomain f₁`. -/
theorem IsSmoothOnDomainClosure.contDiffAt_of_mem_effectiveDomain {f₀ : H → ℝ} {f₁ : H → EReal}
    {Ω₀ : Set H} (h : IsSmoothOnDomainClosure f₀ f₁ Ω₀) {z : H} (hz : z ∈ effectiveDomain f₁) :
    ContDiffAt ℝ 1 f₀ z := h.2.2.contDiffAt (h.1.mem_nhds (h.2.1 (subset_closure hz)))
/-- Global lower semicontinuity of `TauCeti.erealCompositeObj f₀ f₁` on `H`. -/
theorem lowerSemicontinuous_erealCompositeObj {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) :
    LowerSemicontinuous (TauCeti.erealCompositeObj f₀ f₁) := fun x ↦ by
  by_cases hx : x ∈ Ω₀
  · exact ((continuous_coe_real_ereal.continuousAt.comp
      (hsm.2.2.contDiffAt (hsm.1.mem_nhds hx)).continuousAt).lowerSemicontinuousAt).add'
        (hf₁.lowerSemicontinuous x)
        (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _)))
  · have hx_cl : x ∉ closure (effectiveDomain f₁) := fun hcl ↦ hx (hsm.2.1 hcl)
    have htop : ∀ y ∈ (closure (effectiveDomain f₁))ᶜ, TauCeti.erealCompositeObj f₀ f₁ y = ⊤ :=
      fun y hy ↦ TauCeti.erealCompositeObj_eq_top_iff.2 (not_not.1 fun d ↦ hy (subset_closure d))
    intro c hc; rw [htop x hx_cl] at hc
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_cl] with y hy
    change c < TauCeti.erealCompositeObj f₀ f₁ y; rwa [htop y hy]
end SmoothDomainClosure
section HilbertCompositeCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- `L`-Lipschitz continuity of `gradient f₀` across `effectiveDomain f₁` (`L > 0`). -/
def HasLipschitzGradOnDomain (f₀ : H → ℝ) (f₁ : H → EReal) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ effectiveDomain f₁, ∀ y ∈ effectiveDomain f₁,
    ‖gradient f₀ x - gradient f₀ y‖ ≤ L * ‖x - y‖
theorem hasLipschitzGradOnDomain_def (f₀ : H → ℝ) (f₁ : H → EReal) (L : ℝ) :
    HasLipschitzGradOnDomain f₀ f₁ L = (0 < L ∧ ∀ x ∈ effectiveDomain f₁,
      ∀ y ∈ effectiveDomain f₁, ‖gradient f₀ x - gradient f₀ y‖ ≤ L * ‖x - y‖) := rfl
@[simp, grind =] theorem hasLipschitzGradOnDomain_iff {f₀ : H → ℝ} {f₁ : H → EReal} {L : ℝ} :
    HasLipschitzGradOnDomain f₀ f₁ L ↔ 0 < L ∧ ∀ x ∈ effectiveDomain f₁,
      ∀ y ∈ effectiveDomain f₁, ‖gradient f₀ x - gradient f₀ y‖ ≤ L * ‖x - y‖ := Iff.rfl
/-- **Descent inequality on `effectiveDomain f₁`**:
$f_0(y) \le f_0(x) + \langle \nabla f_0(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$. -/
theorem descent_lemma_on_effectiveDomain {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) {x y : H}
    (hx : x ∈ effectiveDomain f₁) (hy : y ∈ effectiveDomain f₁) :
    f₀ y ≤ f₀ x + ⟪gradient f₀ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f₀ ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f₀ x + t * ⟪gradient f₀ x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ effectiveDomain f₁ :=
    fun t ht ↦ AffineMap.lineMap_apply_module (k := ℝ) x y t ▸
      hf₁.convex_effectiveDomain hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪gradient f₀ (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt t ((hsm.contDiffAt_of_mem_effectiveDomain
      (hseg t ht)).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
      AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f₀ x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradient f₀ x, y - x⟫; rw [one_mul] at hid
    have hcm := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 : ℝ)).const_mul
      (L * ‖y - x‖ ^ 2)
    have hsimp : L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t := by ring
    exact (hid.const_add (f₀ x)).add (hsimp ▸ hcm)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ⟪gradient f₀ (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤
      ⟪gradient f₀ x, y - x⟫ + L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := real_inner_le_norm
      (gradient f₀ (AffineMap.lineMap (k := ℝ) x y t) - gradient f₀ x) (y - x)
    have hlg := hlip.2 (AffineMap.lineMap (k := ℝ) x y t) (hseg t ⟨ht.1, ht.2.le⟩) x hx
    have hnorm : ‖AffineMap.lineMap (k := ℝ) x y t - x‖ = t * ‖y - x‖ := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht.1]
    rw [inner_sub_left] at hcs; rw [hnorm] at hlg
    have hprod := mul_le_mul_of_nonneg_right hlg (norm_nonneg (y - x))
    have hrew : L * (t * ‖y - x‖) * ‖y - x‖ = L * ‖y - x‖ ^ 2 * t := by ring
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ (hB t).hasDerivWithinAt)
    hbound (right_mem_Icc.2 zero_le_one)
  have hB1 : B 1 = f₀ x + ⟪gradient f₀ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  have hφ1 : φ 1 = f₀ y := by simp [φ]
  rwa [hφ1, hB1] at hle
/-- **Limiting subdifferential sum rule**: `toDual ℝ H v ∈ limitingSubdiff (f₀ + f₁) z` iff
`v - gradient f₀ z ∈ TauCeti.subdifferential (innerₗ H) f₁ z`. -/
theorem toDual_mem_limitingSubdiff_erealCompositeObj_iff {f₀ : H → ℝ} {f₁ : H → EReal}
    {Ω₀ : Set H} (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (z v : H) : InnerProductSpace.toDual ℝ H v ∈ limitingSubdiff
      (TauCeti.erealCompositeObj f₀ f₁) z ↔
      v - gradient f₀ z ∈ TauCeti.subdifferential (innerₗ H) f₁ z := by
  by_cases hz : z ∈ effectiveDomain f₁
  · have hcomm : TauCeti.erealCompositeObj f₀ f₁ = fun y ↦ f₁ y + (f₀ y : EReal) := by
      ext y; rw [TauCeti.erealCompositeObj_def, add_comm]
    rw [hcomm, mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (hsm.contDiffAt_of_mem_effectiveDomain hz), ← toDual_gradient, ← map_sub,
      toDual_mem_limitingSubdiff_iff_mem_subdifferential hf₁.convex_epigraph]
  · rw [mem_effectiveDomain_iff, not_not] at hz
    rw [limitingSubdiff_eq_empty_of_eq_top (TauCeti.erealCompositeObj_eq_top_iff.2 hz),
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) hz]; simp
/-- Stationarity of `z` for `TauCeti.erealCompositeObj f₀ f₁` iff `-∇f₀(z) ∈ ∂f₁(z)`. -/
theorem isStationaryPoint_erealCompositeObj_iff {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (z : H) :
    IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) z ↔
      -gradient f₀ z ∈ TauCeti.subdifferential (innerₗ H) f₁ z := by
  rw [isStationaryPoint_iff, ← map_zero (InnerProductSpace.toDual ℝ H),
    toDual_mem_limitingSubdiff_erealCompositeObj_iff hf₁ hsm z 0, zero_sub]
end HilbertCompositeCalculus

/-! ### Inertial Proximal-Gradient Subproblem and Inexactness Criterion -/

section InertialSubproblem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Inertial proximal-gradient subproblem objective $h(y; x, s)$ in `EReal`. -/
noncomputable def inertialSubproblem (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s y : H) :
    EReal := f₁ y + ((-(f₁ x).toReal + ⟪gradient f₀ x - (β / α) • (x - s), y - x⟫ +
      1 / (2 * α) * ‖y - x‖ ^ 2 : ℝ) : EReal)
theorem inertialSubproblem_def (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s : H) :
    inertialSubproblem f₀ f₁ α β x s = fun y ↦ f₁ y + ((-(f₁ x).toReal +
      ⟪gradient f₀ x - (β / α) • (x - s), y - x⟫ + 1 / (2 * α) * ‖y - x‖ ^ 2 : ℝ) : EReal) := rfl
@[simp, grind =] theorem inertialSubproblem_apply (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ)
    (x s y : H) : inertialSubproblem f₀ f₁ α β x s y = f₁ y + ((-(f₁ x).toReal +
      ⟪gradient f₀ x - (β / α) • (x - s), y - x⟫ + 1 / (2 * α) * ‖y - x‖ ^ 2 : ℝ) : EReal) := rfl
/-- At `y = x`, `inertialSubproblem f₀ f₁ α β x s x = 0` whenever `f₁ x` is finite. -/
theorem inertialSubproblem_self (f₀ : H → ℝ) {f₁ : H → EReal} (α β : ℝ) {x : H} (s : H)
    (hbot : f₁ x ≠ ⊥) (hx : x ∈ effectiveDomain f₁) : inertialSubproblem f₀ f₁ α β x s x = 0 := by
  conv_lhs => rw [inertialSubproblem_apply, sub_self, inner_zero_right, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero, add_zero]; arg 1; rw [← EReal.coe_toReal hx hbot]
  rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
/-- If `f₁ y ≠ ⊥`, then `inertialSubproblem f₀ f₁ α β x s y ≠ ⊥`. -/
theorem inertialSubproblem_ne_bot (f₀ : H → ℝ) {f₁ : H → EReal} (α β : ℝ) (x s : H) {y : H}
    (hy : f₁ y ≠ ⊥) : inertialSubproblem f₀ f₁ α β x s y ≠ ⊥ := by
  rw [inertialSubproblem_apply, ne_eq, EReal.add_eq_bot_iff]
  rintro (h1 | h2); exacts [hy h1, EReal.coe_ne_bot _ h2]
/-- `inertialSubproblem f₀ f₁ α β x s y ≠ ⊤` if and only if `f₁ y ≠ ⊤`. -/
@[grind =] theorem inertialSubproblem_ne_top_iff (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ)
    (x s y : H) : inertialSubproblem f₀ f₁ α β x s y ≠ ⊤ ↔ f₁ y ≠ ⊤ := by
  rw [inertialSubproblem_apply]
  set r : ℝ := -(f₁ x).toReal + ⟪gradient f₀ x - (β / α) • (x - s), y - x⟫ +
    1 / (2 * α) * ‖y - x‖ ^ 2
  rw [ne_eq, EReal.add_eq_top_iff]; simp [EReal.coe_ne_top r, EReal.coe_ne_bot r]
/-- Real value of `inertialSubproblem` at a point `y ∈ effectiveDomain f₁` with `f₁ y ≠ ⊥`. -/
theorem toReal_inertialSubproblem (f₀ : H → ℝ) {f₁ : H → EReal} (α β : ℝ) (x s : H) {y : H}
    (hbot : f₁ y ≠ ⊥) (hy : y ∈ effectiveDomain f₁) :
    (inertialSubproblem f₀ f₁ α β x s y).toReal = (f₁ y).toReal - (f₁ x).toReal +
      ⟪gradient f₀ x - (β / α) • (x - s), y - x⟫ + 1 / (2 * α) * ‖y - x‖ ^ 2 := by
  conv_lhs => rw [inertialSubproblem_apply]; arg 1; rw [← EReal.coe_toReal hy hbot]
  rw [← EReal.coe_add, EReal.toReal_coe]; ring
private lemma inertialSubproblem_eq_moreau_shift (f₀ : H → ℝ) (f₁ : H → EReal) {α : ℝ} (β : ℝ)
    (hα : 0 < α) (x s y : H) : inertialSubproblem f₀ f₁ α β x s y =
      (f₁ y + ((‖(x - α • gradient f₀ x + β • (x - s)) - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) +
        ((-(f₁ x).toReal - α / 2 * ‖gradient f₀ x - (β / α) • (x - s)‖ ^ 2 : ℝ) : EReal) := by
  have hadd (a : EReal) (r₁ r₂ : ℝ) :
      a + (r₁ : EReal) + (r₂ : EReal) = a + ((r₁ + r₂ : ℝ) : EReal) := by
    cases a using EReal.rec <;> simp [EReal.top_add_of_ne_bot, ← EReal.coe_add, add_assoc]
  rw [hadd, inertialSubproblem_apply]; congr 2
  set d : H := gradient f₀ x - (β / α) • (x - s)
  have hαβ : α • ((β / α) • (x - s)) = β • (x - s) := by rw [smul_smul, mul_div_cancel₀ β hα.ne']
  have hshift : (x - α • gradient f₀ x + β • (x - s)) - y = -(y - x + α • d) := by
    dsimp only [d]; rw [smul_sub α, hαβ]; abel
  have hexp : ‖y - x + α • d‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * α * ⟪d, y - x⟫ + α ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (y - x) d, norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow]; ring
  rw [hshift, norm_neg, hexp]; field_simp [hα.ne']; ring
/-- Exact inertial proximal-gradient point $\hat{y} = \mathrm{prox}_{\alpha f_1}(\bar{x})$. -/
noncomputable def exactInertialProx (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s : H) : H :=
  proximalOp f₁ (Real.toNNReal α) (x - α • gradient f₀ x + β • (x - s))
theorem exactInertialProx_def (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s : H) :
    exactInertialProx f₀ f₁ α β x s =
      proximalOp f₁ (Real.toNNReal α) (x - α • gradient f₀ x + β • (x - s)) := rfl
/-- Under `IsProperClosedConvex f₁` and `0 < α`, `exactInertialProx` lies in `dom(f₁)`. -/
theorem exactInertialProx_mem_effectiveDomain (f₀ : H → ℝ) {f₁ : H → EReal} {α : ℝ} (β : ℝ)
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (x s : H) :
    exactInertialProx f₀ f₁ α β x s ∈ effectiveDomain f₁ :=
  apply_proximalOp_ne_top hf₁.isProperPotential hf₁.convex_epigraph hf₁.lowerSemicontinuous
    (Real.toNNReal_pos.2 hα) _
/-- `y = exactInertialProx f₀ f₁ α β x s` iff `y` globally minimizes `inertialSubproblem`. -/
theorem eq_exactInertialProx_iff_isMinOn {f₀ : H → ℝ} {f₁ : H → EReal} {α β : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (x s : H) {y : H} :
    y = exactInertialProx f₀ f₁ α β x s ↔
      IsMinOn (inertialSubproblem f₀ f₁ α β x s) Set.univ y := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hle_iff {a b : EReal} (c : ℝ) : a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
    cases a using EReal.rec <;> cases b using EReal.rec <;>
      simp [EReal.top_add_of_ne_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [exactInertialProx_def, eq_proximalOp_iff_mem_moreauYosidaResolvent hf₁.isProperPotential
      hf₁.convex_epigraph hf₁.lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal α hα.le, inertialSubproblem_eq_moreau_shift f₀ f₁ β hα x s y,
    inertialSubproblem_eq_moreau_shift f₀ f₁ β hα x s z, hle_iff]
/-- `y = exactInertialProx f₀ f₁ α β x s` iff `0 ∈ ∂(inertialSubproblem f₀ f₁ α β x s)(y)`. -/
theorem eq_exactInertialProx_iff_zero_mem_subdifferential {f₀ : H → ℝ} {f₁ : H → EReal}
    {α β : ℝ} (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (x s : H) {y : H} :
    y = exactInertialProx f₀ f₁ α β x s ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (inertialSubproblem f₀ f₁ α β x s) y := by
  have hprop : IsProperPotential (inertialSubproblem f₀ f₁ α β x s) :=
    let ⟨z₀, hz₀⟩ := hf₁.isProperPotential.exists_ne_top
    ⟨fun z ↦ inertialSubproblem_ne_bot f₀ α β x s (hf₁.ne_bot z), z₀,
      (inertialSubproblem_ne_top_iff f₀ f₁ α β x s z₀).2 hz₀⟩
  rw [eq_exactInertialProx_iff_isMinOn hf₁ hα,
    zero_mem_subdifferential_iff_isMinOn (innerₗ H) hprop]
/-- Regularizer subdifferential optimality characterization of `exactInertialProx`. -/
theorem eq_exactInertialProx_iff_mem_subdifferential_f₁ {f₀ : H → ℝ} {f₁ : H → EReal}
    {α β : ℝ} (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (x s : H) {y : H} :
    y = exactInertialProx f₀ f₁ α β x s ↔
      -(1 / α) • (y - x + α • gradient f₀ x - β • (x - s)) ∈
        TauCeti.subdifferential (innerₗ H) f₁ y := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  rw [exactInertialProx_def, eq_proximalOp_iff_mem_subdifferential hf₁.isProperPotential
      hf₁.convex_epigraph hf₁.lowerSemicontinuous hτ, Real.coe_toNNReal α hα.le]
  have hvec : α⁻¹ • (x - α • gradient f₀ x + β • (x - s) - y) =
      -(1 / α) • (y - x + α • gradient f₀ x - β • (x - s)) := by
    rw [neg_smul, one_div, ← smul_neg]; congr 1; abel
  rw [hvec]
/-- Three-point strong-convexity inequality for `inertialSubproblem` at `exactInertialProx`. -/
theorem toReal_inertialSubproblem_exactInertialProx_add_norm_sq_le (f₀ : H → ℝ) {f₁ : H → EReal}
    {α : ℝ} (β : ℝ) (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (x s : H) {z : H}
    (hz : z ∈ effectiveDomain f₁) :
    (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal +
        1 / (2 * α) * ‖z - exactInertialProx f₀ f₁ α β x s‖ ^ 2 ≤
      (inertialSubproblem f₀ f₁ α β x s z).toReal := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hqg := PaperLib.Optimization.toReal_proximalOp_add_norm_sq_le hf₁.isProperPotential
    hf₁.convex_epigraph hf₁.lowerSemicontinuous hτ (x - α • gradient f₀ x + β • (x - s)) hz
  rw [← exactInertialProx_def f₀ f₁ α β x s, Real.coe_toNNReal α hα.le] at hqg
  have hid : ∀ u ∈ effectiveDomain f₁, (inertialSubproblem f₀ f₁ α β x s u).toReal =
      (f₁ u).toReal + ‖u - (x - α • gradient f₀ x + β • (x - s))‖ ^ 2 / (2 * α) +
        (-(f₁ x).toReal - α / 2 * ‖gradient f₀ x - (β / α) • (x - s)‖ ^ 2) := fun u hu ↦ by
    have heq := inertialSubproblem_eq_moreau_shift f₀ f₁ β hα x s u; rw [norm_sub_rev] at heq
    conv_lhs => rw [heq, ← EReal.coe_toReal hu (hf₁.ne_bot u), ← EReal.coe_add, ← EReal.coe_add,
      EReal.toReal_coe]
  rw [hid _ (exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s), hid z hz, one_div_mul_eq_div]
  linarith
/-- Nonpositivity $h(\hat{y}; x, s) \le 0$ at `exactInertialProx` when `x ∈ dom(f₁)`. -/
theorem toReal_inertialSubproblem_exactInertialProx_nonpos (f₀ : H → ℝ) {f₁ : H → EReal}
    {α : ℝ} (β : ℝ) (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) {x : H} (s : H)
    (hx : x ∈ effectiveDomain f₁) :
    (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal ≤ 0 := by
  have hle := toReal_inertialSubproblem_exactInertialProx_add_norm_sq_le f₀ β hf₁ hα x s hx
  rw [inertialSubproblem_self f₀ α β s (hf₁.ne_bot x) hx, EReal.toReal_zero] at hle
  have hnn : 0 ≤ 1 / (2 * α) * ‖x - exactInertialProx f₀ f₁ α β x s‖ ^ 2 := by positivity
  linarith
/-- Inexactness criterion `y_tilde ∈ dom(f₁)` and
$h(\tilde{y}; x, s) - h(\hat{y}; x, s) \le -\frac{\tau}{2} h(\tilde{y}; x, s)$. -/
def IsInexactInertialProx (f₀ : H → ℝ) (f₁ : H → EReal) (α β τ : ℝ) (x s y_tilde : H) : Prop :=
  y_tilde ∈ effectiveDomain f₁ ∧ (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal -
    (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal ≤
      -(τ / 2) * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
theorem isInexactInertialProx_def (f₀ : H → ℝ) (f₁ : H → EReal) (α β τ : ℝ) (x s y_tilde : H) :
    IsInexactInertialProx f₀ f₁ α β τ x s y_tilde = (y_tilde ∈ effectiveDomain f₁ ∧
      (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal -
        (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal ≤
          -(τ / 2) * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal) := rfl
@[simp, grind =] theorem isInexactInertialProx_iff {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    {x s y_tilde : H} : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde ↔
      y_tilde ∈ effectiveDomain f₁ ∧ (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal -
        (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal ≤
          -(τ / 2) * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal := Iff.rfl
/-- Ratio form $h(\tilde{y}; x, s) \le \frac{2}{2 + \tau} h(\hat{y}; x, s)$ for `0 ≤ τ`. -/
theorem isInexactInertialProx_iff_ratio_le {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    (hτ : 0 ≤ τ) (x s y_tilde : H) :
    IsInexactInertialProx f₀ f₁ α β τ x s y_tilde ↔ y_tilde ∈ effectiveDomain f₁ ∧
      (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal ≤ 2 / (2 + τ) *
        (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal := by
  rw [isInexactInertialProx_iff]; refine and_congr_right' ?_
  set ht := (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  set hh := (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal
  have hden : 0 < 2 + τ := by linarith
  refine ⟨fun h ↦ ((le_div_iff₀ hden).2 (by linarith : ht * (2 + τ) ≤ 2 * hh)).trans_eq (by ring),
    fun h ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h hden.le
  rw [(by field_simp [hden.ne'] : (2 + τ) * (2 / (2 + τ) * hh) = 2 * hh)] at hmul; linarith
/-- Every inexact inertial proximal point satisfies $h(\tilde{y}; x, s) \le 0$ (`0 ≤ τ`). -/
theorem toReal_inertialSubproblem_nonpos_of_isInexactInertialProx {f₀ : H → ℝ} {f₁ : H → EReal}
    {α β τ : ℝ} (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (hτ : 0 ≤ τ) {x s y_tilde : H}
    (hx : x ∈ effectiveDomain f₁) (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal ≤ 0 :=
  (((isInexactInertialProx_iff_ratio_le hτ x s y_tilde).1 hy).2).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (toReal_inertialSubproblem_exactInertialProx_nonpos f₀ β hf₁ hα s hx))
/-- Local alias preserving `Optimization.approxSubdifferential` for `TauCeti.epsSubdifferential`
(with the legacy `(B, ε, f, x)` argument order). -/
abbrev Optimization.approxSubdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (ε : ℝ) (f : E → EReal)
    (x : E) : Set F :=
  TauCeti.epsSubdifferential B f ε x
/-- Equivalence of `IsInexactInertialProx` and $0 \in \partial_\varepsilon h(\tilde{y}; x, s)$
with $\varepsilon = -\frac{\tau}{2} h(\tilde{y}; x, s)$ (`0 ≤ τ`, `x ∈ effectiveDomain f₁`). -/
theorem isInexactInertialProx_iff_zero_mem_approxSubdifferential {f₀ : H → ℝ} {f₁ : H → EReal}
    {α β τ : ℝ} (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (hτ : 0 ≤ τ) {x : H} (s y_tilde : H)
    (hx : x ∈ effectiveDomain f₁) : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde ↔
      (0 : H) ∈ Optimization.approxSubdifferential (innerₗ H)
        (-(τ / 2) * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal)
        (inertialSubproblem f₀ f₁ α β x s) y_tilde := by
  have hzero_iff : ∀ {ε : ℝ} {g : H → EReal} {y : H},
      (0 : H) ∈ Optimization.approxSubdifferential (innerₗ H) ε g y ↔
        0 ≤ ε ∧ g y ≠ ⊥ ∧ g y ≠ ⊤ ∧ ∀ z : H, g y - (ε : EReal) ≤ g z := by
    intro ε g y
    rw [Optimization.approxSubdifferential, TauCeti.zero_mem_epsSubdifferential_iff, le_iInf_iff]
    refine ⟨fun ⟨hbot, htop, hle⟩ ↦ ⟨?_, hbot, htop, hle⟩,
      fun ⟨_, hbot, htop, hle⟩ ↦ ⟨hbot, htop, hle⟩⟩
    have hself := hle y
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hself
    linarith
  rw [hzero_iff]
  set ε : ℝ := -(τ / 2) * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  set y_hat := exactInertialProx f₀ f₁ α β x s
  have hbot_h := inertialSubproblem_ne_bot f₀ α β x s (hf₁.ne_bot y_hat)
  have htop_h := (inertialSubproblem_ne_top_iff f₀ f₁ α β x s y_hat).2
    (exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s)
  have hy_hat_min := isMinOn_univ_iff.1 ((eq_exactInertialProx_iff_isMinOn (f₀ := f₀) (β := β)
    hf₁ hα x s (y := y_hat)).1 rfl)
  refine ⟨fun hy ↦ ?_, fun ⟨_, hbot_t, htop_t, hmin⟩ ↦ ?_⟩
  · have hε : 0 ≤ ε := mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy)
    have hbot_t := inertialSubproblem_ne_bot f₀ α β x s (hf₁.ne_bot y_tilde)
    have htop_t := (inertialSubproblem_ne_top_iff f₀ f₁ α β x s y_tilde).2 hy.1
    refine ⟨hε, hbot_t, htop_t, fun z ↦ (?_ : _ ≤ inertialSubproblem f₀ f₁ α β x s y_hat).trans
      (hy_hat_min z)⟩
    rw [← EReal.coe_toReal htop_t hbot_t, ← EReal.coe_toReal htop_h hbot_h, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hy2 := hy.2; dsimp only [ε, y_hat] at *; linarith
  · have hle := hmin y_hat
    rw [← EReal.coe_toReal htop_t hbot_t, ← EReal.coe_toReal htop_h hbot_h, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    refine ⟨(inertialSubproblem_ne_top_iff f₀ f₁ α β x s y_tilde).1 htop_t, ?_⟩
    dsimp only [ε, y_hat] at *; linarith
/-- For tolerance $\tau = 0$, `IsInexactInertialProx` implies `y_tilde = exactInertialProx`. -/
theorem eq_exactInertialProx_of_tau_zero {f₀ : H → ℝ} {f₁ : H → EReal} {α β : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) {x s y_tilde : H}
    (hy : IsInexactInertialProx f₀ f₁ α β 0 x s y_tilde) :
    y_tilde = exactInertialProx f₀ f₁ α β x s := by
  have hqg := toReal_inertialSubproblem_exactInertialProx_add_norm_sq_le f₀ β hf₁ hα x s hy.1
  have hdiff := hy.2; rw [zero_div, neg_zero, zero_mul] at hdiff
  have hsq_zero : ‖y_tilde - exactInertialProx f₀ f₁ α β x s‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith : 1 / (2 * α) * _ ≤ 0) (by positivity)
  exact sub_eq_zero.1 (norm_le_zero_iff.1
    (by nlinarith [norm_nonneg (y_tilde - exactInertialProx f₀ f₁ α β x s)]))
/-- `exactInertialProx` satisfies `IsInexactInertialProx` for every `0 ≤ τ` when `x ∈ dom(f₁)`. -/
theorem isInexactInertialProx_exactInertialProx {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (hτ : 0 ≤ τ) {x : H} (s : H)
    (hx : x ∈ effectiveDomain f₁) :
    IsInexactInertialProx f₀ f₁ α β τ x s (exactInertialProx f₀ f₁ α β x s) :=
  ⟨exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s, by
    rw [sub_self]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (toReal_inertialSubproblem_exactInertialProx_nonpos f₀ β hf₁ hα s hx)⟩
end InertialSubproblem

/-! ### Primal-Dual Stopping Criterion for Structured Regularizers -/
section PrimalDualStopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, InnerProductSpace ℝ (W i)] [∀ i, CompleteSpace (W i)]
private lemma sum_ereal_ne_bot_and_top {κ : Type*} (S : Finset κ) {φ : κ → EReal}
    (hbot : ∀ i ∈ S, φ i ≠ ⊥) :
    (∑ i ∈ S, φ i) ≠ ⊥ ∧ ((∑ i ∈ S, φ i) = ⊤ ↔ ∃ i ∈ S, φ i = ⊤) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨hbT, htT⟩ := ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hba := hbot a (Finset.mem_insert_self a T)
    rw [Finset.sum_insert ha, EReal.add_eq_top_iff]
    exact ⟨fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hba hbT, by simp [hba, hbT, htT]⟩
/-- Primal candidate $\tilde{y}(w)$ recovered from a dual iterate $w$. -/
noncomputable def primalDualPoint (f₀ : H → ℝ) (M : ∀ i, H →L[ℝ] W i) (ξ : H → EReal)
    (α β : ℝ) (x s : H) (w : ∀ i, W i) : H :=
  proximalOp ξ (Real.toNNReal α)
    ((x - α • gradient f₀ x + β • (x - s)) - α • ∑ i, (M i).adjoint (w i))
theorem primalDualPoint_def (f₀ : H → ℝ) (M : ∀ i, H →L[ℝ] W i) (ξ : H → EReal)
    (α β : ℝ) (x s : H) (w : ∀ i, W i) : primalDualPoint f₀ M ξ α β x s w =
      proximalOp ξ (Real.toNNReal α)
        ((x - α • gradient f₀ x + β • (x - s)) - α • ∑ i, (M i).adjoint (w i)) := rfl
/-- When $\mathrm{dom}(\xi) \subseteq \mathrm{dom}(g_i \circ M_i)$, `primalDualPoint` lies in
`effectiveDomain f₁`. -/
theorem primalDualPoint_mem_effectiveDomain (f₀ : H → ℝ) {f₁ : H → EReal}
    (M : ∀ i, H →L[ℝ] W i) {g : ∀ i, W i → EReal} {ξ : H → EReal} {α : ℝ} (β : ℝ)
    (hg : ∀ i, IsProperClosedConvex (g i)) (hξ : IsProperClosedConvex ξ)
    (hf₁ : ∀ z, f₁ z = (∑ i, g i (M i z)) + ξ z)
    (hdom : ∀ i, effectiveDomain ξ ⊆ effectiveDomain (fun z ↦ g i (M i z)))
    (hα : 0 < α) (x s : H) (w : ∀ i, W i) :
    primalDualPoint f₀ M ξ α β x s w ∈ effectiveDomain f₁ := by
  have hp_ξ : primalDualPoint f₀ M ξ α β x s w ∈ effectiveDomain ξ :=
    apply_proximalOp_ne_top hξ.isProperPotential hξ.convex_epigraph hξ.lowerSemicontinuous
      (Real.toNNReal_pos.2 hα) _
  rw [mem_effectiveDomain_iff, hf₁]
  refine EReal.add_ne_top
    (mt (sum_ereal_ne_bot_and_top Finset.univ fun i _ ↦ (hg i).ne_bot _).2.1 ?_) hp_ξ
  rintro ⟨i, -, hi⟩; exact hdom i hp_ξ hi
/-- Smooth concave part $G(w; x, s)$ of the dual objective. -/
noncomputable def primalDualSmoothPart (f₀ : H → ℝ) (f₁ : H → EReal) (M : ∀ i, H →L[ℝ] W i)
    (ξ : H → EReal) (α β : ℝ) (x s : H) (w : ∀ i, W i) : ℝ :=
  let x_bar : H := x - α • gradient f₀ x + β • (x - s)
  let u : H := x_bar - α • ∑ i, (M i).adjoint (w i)
  let p : H := primalDualPoint f₀ M ξ α β x s w
  (ξ p).toReal + 1 / (2 * α) * ‖p - u‖ ^ 2 - 1 / (2 * α) * ‖u‖ ^ 2 + 1 / (2 * α) * ‖x_bar‖ ^ 2 -
    α / 2 * ‖gradient f₀ x - (β / α) • (x - s)‖ ^ 2 - (f₁ x).toReal
theorem primalDualSmoothPart_def (f₀ : H → ℝ) (f₁ : H → EReal) (M : ∀ i, H →L[ℝ] W i)
    (ξ : H → EReal) (α β : ℝ) (x s : H) (w : ∀ i, W i) :
    primalDualSmoothPart f₀ f₁ M ξ α β x s w = (ξ (primalDualPoint f₀ M ξ α β x s w)).toReal +
      1 / (2 * α) * ‖primalDualPoint f₀ M ξ α β x s w -
        ((x - α • gradient f₀ x + β • (x - s)) - α • ∑ i, (M i).adjoint (w i))‖ ^ 2 -
      1 / (2 * α) * ‖(x - α • gradient f₀ x + β • (x - s)) - α • ∑ i, (M i).adjoint (w i)‖ ^ 2 +
      1 / (2 * α) * ‖x - α • gradient f₀ x + β • (x - s)‖ ^ 2 -
      α / 2 * ‖gradient f₀ x - (β / α) • (x - s)‖ ^ 2 - (f₁ x).toReal := rfl
/-- Dual objective $\psi(w; x, s) = G(w; x, s) - \sum_i g_i^*(w_i)$ in `EReal`. -/
noncomputable def primalDualObj (f₀ : H → ℝ) (f₁ : H → EReal) (M : ∀ i, H →L[ℝ] W i)
    (g : ∀ i, W i → EReal) (ξ : H → EReal) (α β : ℝ) (x s : H) (w : ∀ i, W i) : EReal :=
  (primalDualSmoothPart f₀ f₁ M ξ α β x s w : EReal) -
    ∑ i, TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i)
theorem primalDualObj_def (f₀ : H → ℝ) (f₁ : H → EReal) (M : ∀ i, H →L[ℝ] W i)
    (g : ∀ i, W i → EReal) (ξ : H → EReal) (α β : ℝ) (x s : H) (w : ∀ i, W i) :
    primalDualObj f₀ f₁ M g ξ α β x s w = (primalDualSmoothPart f₀ f₁ M ξ α β x s w : EReal) -
      ∑ i, TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i) := rfl
/-- When every $g_i$ is proper, `primalDualObj` never takes the value `⊤`. -/
theorem primalDualObj_ne_top (f₀ : H → ℝ) (f₁ : H → EReal) (M : ∀ i, H →L[ℝ] W i)
    {g : ∀ i, W i → EReal} (ξ : H → EReal) (α β : ℝ)
    (hg : ∀ i, IsProperClosedConvex (g i)) (x s : H) (w : ∀ i, W i) :
    primalDualObj f₀ f₁ M g ξ α β x s w ≠ ⊤ := by
  rw [primalDualObj_def]
  have hsum_ne_bot := (sum_ereal_ne_bot_and_top Finset.univ fun i _ ↦
    let ⟨_, hu₀⟩ := (hg i).isProperPotential.exists_ne_top
    TauCeti.fenchelConjugate_ne_bot (innerₗ (W i)) hu₀ (w i)).1
  rcases eq_or_ne (∑ i, TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i)) ⊤ with htop | hntop
  · rw [htop]; simp
  · rw [← EReal.coe_toReal hntop hsum_ne_bot, ← EReal.coe_sub]; exact EReal.coe_ne_top _
section WeakDualityAndStopping
variable {f₀ : H → ℝ} {f₁ : H → EReal} {M : ∀ i, H →L[ℝ] W i} {g : ∀ i, W i → EReal}
  {ξ : H → EReal} {α β τ : ℝ}
/-- **Weak duality** $\psi(w; x, s) \le h(z; x, s)$ for every primal `z` and dual `w`. -/
theorem primalDualObj_le_inertialSubproblem (f₀ : H → ℝ) {f₁ : H → EReal}
    (M : ∀ i, H →L[ℝ] W i) {g : ∀ i, W i → EReal} {ξ : H → EReal} {α : ℝ} (β : ℝ)
    (hg : ∀ i, IsProperClosedConvex (g i)) (hξ : IsProperClosedConvex ξ)
    (hf₁ : ∀ z, f₁ z = (∑ i, g i (M i z)) + ξ z) (hα : 0 < α) (x s z : H) (w : ∀ i, W i) :
    primalDualObj f₀ f₁ M g ξ α β x s w ≤ inertialSubproblem f₀ f₁ α β x s z := by
  rcases eq_or_ne (inertialSubproblem f₀ f₁ α β x s z) ⊤ with hz_top | hz_ntop
  · rw [hz_top]; exact le_top
  have hfz_ntop : f₁ z ≠ ⊤ := (inertialSubproblem_ne_top_iff f₀ f₁ α β x s z).1 hz_ntop
  have hg_bot : ∀ i, g i (M i z) ≠ ⊥ := fun i ↦ (hg i).ne_bot (M i z)
  obtain ⟨hsum_g_bot, hsum_g_top_iff⟩ := sum_ereal_ne_bot_and_top Finset.univ fun i _ ↦ hg_bot i
  have hξz_ntop : ξ z ≠ ⊤ := fun htop ↦ hfz_ntop <| by
    rw [hf₁ z, htop, EReal.add_top_of_ne_bot hsum_g_bot]
  have hg_ntop : ∀ i, g i (M i z) ≠ ⊤ := fun i htop ↦ hfz_ntop <| by
    rw [hf₁ z, hsum_g_top_iff.2 ⟨i, Finset.mem_univ i, htop⟩,
      EReal.top_add_of_ne_bot (hξ.ne_bot z)]
  have hconj_bot : ∀ i, TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i) ≠ ⊥ := fun i ↦
    let ⟨_, hu₀⟩ := (hg i).isProperPotential.exists_ne_top
    TauCeti.fenchelConjugate_ne_bot (innerₗ (W i)) hu₀ (w i)
  have hsum_coe {φ : ι → EReal} (hb : ∀ i, φ i ≠ ⊥) (ht : ∀ i, φ i ≠ ⊤) :
      (∑ i, φ i) = ((∑ i, (φ i).toReal : ℝ) : EReal) := by
    classical
    refine (?_ : ∀ S : Finset ι, (∀ i ∈ S, φ i ≠ ⊥) → (∀ i ∈ S, φ i ≠ ⊤) →
      (∑ i ∈ S, φ i) = ((∑ i ∈ S, (φ i).toReal : ℝ) : EReal)) Finset.univ
        (fun i _ ↦ hb i) (fun i _ ↦ ht i)
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      intro hbS htS; have hm := Finset.mem_insert_self a T
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, EReal.coe_toReal (htS a hm)
        (hbS a hm), ih (fun i hi ↦ hbS i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htS i (Finset.mem_insert_of_mem hi))]
  by_cases hconj_ex : ∃ i, TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := hconj_ex
    rw [primalDualObj_def, (sum_ereal_ne_bot_and_top Finset.univ fun j _ ↦ hconj_bot j).2.2
      ⟨i₀, Finset.mem_univ i₀, hi₀⟩]; simp
  · push Not at hconj_ex
    have hfz_coe : f₁ z = (((∑ i, (g i (M i z)).toReal) + (ξ z).toReal : ℝ) : EReal) := by
      rw [hf₁ z, hsum_coe hg_bot hg_ntop, EReal.coe_add, EReal.coe_toReal hξz_ntop (hξ.ne_bot z)]
    rw [primalDualObj_def, hsum_coe hconj_bot hconj_ex, ← EReal.coe_sub,
      inertialSubproblem_eq_moreau_shift f₀ f₁ β hα x s z, hfz_coe, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff, primalDualSmoothPart_def]
    set x_bar : H := x - α • gradient f₀ x + β • (x - s)
    set adj_w : H := ∑ i, (M i).adjoint (w i)
    set u : H := x_bar - α • adj_w
    set p : H := primalDualPoint f₀ M ξ α β x s w
    have hp_def : proximalOp ξ (Real.toNNReal α) u = p := rfl
    have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
    have hp_le := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ
      (proximalOp_mem_moreauYosidaResolvent hξ.isProperPotential hξ.convex_epigraph
        hξ.lowerSemicontinuous hτ u) z
    have hp_ntop : ξ p ≠ ⊤ := apply_proximalOp_ne_top hξ.isProperPotential hξ.convex_epigraph
      hξ.lowerSemicontinuous hτ u
    rw [hp_def, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α hα.le, norm_sub_rev u p,
      norm_sub_rev u z, ← EReal.coe_toReal hp_ntop (hξ.ne_bot p),
      ← EReal.coe_toReal hξz_ntop (hξ.ne_bot z), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp_le
    have hfy : ⟪adj_w, z⟫ - ∑ i, (TauCeti.fenchelConjugate (innerₗ (W i)) (g i) (w i)).toReal ≤
        ∑ i, (g i (M i z)).toReal := by
      have hinner_sum : ⟪adj_w, z⟫ = ∑ i, ⟪M i z, w i⟫ := by
        dsimp only [adj_w]; rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      rw [hinner_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (W i))
        (hg_ntop i) (hconj_ex i)
      rw [innerₗ_apply_apply] at hle_i; linarith
    have hquad : 1 / (2 * α) * ‖z - u‖ ^ 2 - 1 / (2 * α) * ‖u‖ ^ 2 + 1 / (2 * α) * ‖x_bar‖ ^ 2 =
        ‖x_bar - z‖ ^ 2 / (2 * α) + ⟪adj_w, z⟫ := by
      have h1 : ‖z - u‖ ^ 2 =
          ‖z - x_bar‖ ^ 2 + 2 * α * ⟪adj_w, z - x_bar⟫ + α ^ 2 * ‖adj_w‖ ^ 2 := by
        rw [(by dsimp only [u]; abel : z - u = (z - x_bar) + α • adj_w), norm_add_sq_real,
          real_inner_smul_right, real_inner_comm (z - x_bar) adj_w, norm_smul,
          Real.norm_of_nonneg hα.le, mul_pow]; ring
      have h2 : ‖u‖ ^ 2 = ‖x_bar‖ ^ 2 - 2 * α * ⟪adj_w, x_bar⟫ + α ^ 2 * ‖adj_w‖ ^ 2 := by
        dsimp only [u]; rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x_bar adj_w,
          norm_smul, Real.norm_of_nonneg hα.le, mul_pow]; ring
      rw [h1, h2, norm_sub_rev x_bar z]; field_simp [hα.ne']
      linear_combination 2 * α * (by rw [← inner_add_right, sub_add_cancel] :
        ⟪adj_w, z - x_bar⟫ + ⟪adj_w, x_bar⟫ = ⟪adj_w, z⟫)
    rw [one_div_mul_eq_div] at *; linarith
/-- **Primal-dual stopping certificate**: if $h(\tilde{y}; x, s) \le \frac{2}{2 + \tau}
\psi(\tilde{w}; x, s)$ with finite dual value, then `IsInexactInertialProx` holds. -/
theorem isInexactInertialProx_of_primalDual_certificate (hf₁_pcc : IsProperClosedConvex f₁)
    (hg : ∀ i, IsProperClosedConvex (g i)) (hξ : IsProperClosedConvex ξ)
    (hf₁ : ∀ z, f₁ z = (∑ i, g i (M i z)) + ξ z) (hα : 0 < α) (hτ : 0 ≤ τ)
    {x s y_tilde : H} {w_tilde : ∀ i, W i} (hy_dom : y_tilde ∈ effectiveDomain f₁)
    (hw_bot : primalDualObj f₀ f₁ M g ξ α β x s w_tilde ≠ ⊥)
    (hcert : (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal ≤
      2 / (2 + τ) * (primalDualObj f₀ f₁ M g ξ α β x s w_tilde).toReal) :
    IsInexactInertialProx f₀ f₁ α β τ x s y_tilde :=
  (isInexactInertialProx_iff_ratio_le hτ x s y_tilde).2 ⟨hy_dom, hcert.trans
    (mul_le_mul_of_nonneg_left (EReal.toReal_le_toReal
      (primalDualObj_le_inertialSubproblem f₀ M β hg hξ hf₁ hα x s
        (exactInertialProx f₀ f₁ α β x s) w_tilde) hw_bot
      ((inertialSubproblem_ne_top_iff f₀ f₁ α β x s _).2
        (exactInertialProx_mem_effectiveDomain f₀ β hf₁_pcc hα x s))) (by positivity))⟩
section StoppingConvergence
variable (hf₁_pcc : IsProperClosedConvex f₁) (hg : ∀ i, IsProperClosedConvex (g i))
  (hξ : IsProperClosedConvex ξ) (hf₁ : ∀ z, f₁ z = (∑ i, g i (M i z)) + ξ z)
  (hα : 0 < α) (hτ : 0 < τ) {x s : H}
  (hopt_neg : (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal < 0)
  {w_seq : ℕ → ∀ i, W i} {y_seq : ℕ → H}
  (hw_dom : ∀ ℓ, primalDualObj f₀ f₁ M g ξ α β x s (w_seq ℓ) ≠ ⊥)
  (hy_dom : ∀ ℓ, y_seq ℓ ∈ effectiveDomain f₁)
  (hw_lim : Tendsto (fun ℓ ↦ (primalDualObj f₀ f₁ M g ξ α β x s (w_seq ℓ)).toReal) atTop
    (𝓝 (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal))
  (hy_lim : Tendsto (fun ℓ ↦ (inertialSubproblem f₀ f₁ α β x s (y_seq ℓ)).toReal) atTop
    (𝓝 (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal))
include hf₁_pcc hg hξ hf₁ hα hτ hopt_neg hw_dom hy_dom hw_lim hy_lim
/-- **Eventual primal-dual stopping**: when `0 < τ`, $h(\hat{y}; x, s) < 0$, and primal/dual
values converge to $h(\hat{y}; x, s)$, the stopping inequality holds eventually. -/
theorem eventually_primalDual_stopping :
    ∀ᶠ ℓ in atTop, (inertialSubproblem f₀ f₁ α β x s (y_seq ℓ)).toReal ≤
        2 / (2 + τ) * (primalDualObj f₀ f₁ M g ξ α β x s (w_seq ℓ)).toReal ∧
      IsInexactInertialProx f₀ f₁ α β τ x s (y_seq ℓ) := by
  set v_star := (inertialSubproblem f₀ f₁ α β x s (exactInertialProx f₀ f₁ α β x s)).toReal
  have hden : 0 < 2 + τ := by linarith
  have hgap : v_star - 2 / (2 + τ) * v_star < 0 := by
    rw [(by field_simp [hden.ne']; ring : v_star - 2 / (2 + τ) * v_star = τ / (2 + τ) * v_star)]
    exact mul_neg_of_pos_of_neg (div_pos hτ hden) hopt_neg
  filter_upwards [(tendsto_order.1 (hy_lim.sub (hw_lim.const_mul (2 / (2 + τ))))).2 0 hgap]
    with ℓ hℓ
  have hle : (inertialSubproblem f₀ f₁ α β x s (y_seq ℓ)).toReal ≤
      2 / (2 + τ) * (primalDualObj f₀ f₁ M g ξ α β x s (w_seq ℓ)).toReal := by linarith
  exact ⟨hle, isInexactInertialProx_of_primalDual_certificate hf₁_pcc hg hξ hf₁ hα hτ.le
    (hy_dom ℓ) (hw_dom ℓ) hle⟩
/-- **Finite-step termination of the primal-dual inner loop**. -/
theorem exists_nat_primalDual_stopping :
    ∃ ℓ : ℕ, (inertialSubproblem f₀ f₁ α β x s (y_seq ℓ)).toReal ≤
        2 / (2 + τ) * (primalDualObj f₀ f₁ M g ξ α β x s (w_seq ℓ)).toReal ∧
      IsInexactInertialProx f₀ f₁ α β τ x s (y_seq ℓ) :=
  (eventually_primalDual_stopping hf₁_pcc hg hξ hf₁ hα hτ hopt_neg hw_dom hy_dom hw_lim
    hy_lim).exists
end StoppingConvergence
end WeakDualityAndStopping
end PrimalDualStopping
end Papers.arxiv_2302_07545
