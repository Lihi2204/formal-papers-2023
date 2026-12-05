module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CurveBienergy
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import TauCeti.Geometry.Manifold.Riemannian.Energy

import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Problem Statement and Variational Setup for Multi-Objective Variational Curves

This module formalizes Section 2 (`\label{problem}`) of *Multi-objective Variational Curves*
(`arXiv:2306.15180v1`) on canonical Riemannian manifolds (`TauCeti.Manifold`):

- **Admissible clamped curve space $\mathcal{X}$**: `clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf`, the set
  of smooth curves $x : [t_0, t_f] \to M$ with prescribed endpoint positions $x(t_0) = x_0$,
  $x(t_f) = x_1$ and end-velocities $\dot{x}(t_0) = v_0$, $\dot{x}(t_f) = v_1$.
- **Objective functionals and cubics in tension**: `velocityEnergyObj` ($F_1(x) = 2 E(x)$),
  `accelerationEnergyObj` ($F_2(x) = 2 E_2(x)$), `cubicsInTensionFunctional`
  ($\tau F_1(x) + F_2(x)$, equation `\eqref{CIT}`), and the two-objective map `biobjectiveCurveMap`.
- **First variation and Euler--Lagrange characterization**: `IsCubicInTensionCritical`,
  `hasDerivAt_cubicsInTensionFunctional`, and `isCubicInTensionCritical_iff` proving equivalence
  with $\nabla_t^3 \dot{x} + R(\nabla_t \dot{x}, \dot{x})\dot{x} - \tau \nabla_t \dot{x} = 0$
  (`\eqref{cubELeq}`).
- **Geodesic vanishing criteria**: `accelerationEnergyObj_eq_zero_iff_isGeodesicCurveOn` and
  `accelerationEnergyObj_eq_zero_of_velocityEnergyObj_eq_zero`.

## Main declarations

- `Papers.arxiv_2306_15180.clampedCurveSet`
- `Papers.arxiv_2306_15180.velocityEnergyObj`, `Papers.arxiv_2306_15180.accelerationEnergyObj`,
  `Papers.arxiv_2306_15180.cubicsInTensionFunctional`,
  `Papers.arxiv_2306_15180.biobjectiveCurveMap`
- `Papers.arxiv_2306_15180.IsCubicInTensionCritical`,
  `Papers.arxiv_2306_15180.hasDerivAt_cubicsInTensionFunctional`,
  `Papers.arxiv_2306_15180.isCubicInTensionCritical_iff`
- `Papers.arxiv_2306_15180.accelerationEnergyObj_eq_zero_iff_isGeodesicCurveOn`,
  `Papers.arxiv_2306_15180.accelerationEnergyObj_eq_zero_of_velocityEnergyObj_eq_zero`

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{problem}`,
lines 161--194), including equations `\eqref{CIT}` and `\eqref{cubELeq}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15180

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Admissible clamped curve set $\mathcal{X}$ -/

section AdmissibleCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The admissible space $\mathcal{X}$ of smooth curves $x : [t_0, t_f] \to M$ satisfying the
clamped boundary conditions $x(t_0) = x_0$, $\dot{x}(t_0) = v_0$, $x(t_f) = x_1$, and
$\dot{x}(t_f) = v_1$. -/
def clampedCurveSet (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : Set (ℝ → M) :=
  {x | (∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ x t) ∧
    TotalSpace.mk' E (x t₀) (curveVelocity I x t₀) = TotalSpace.mk' E x₀ v₀ ∧
    TotalSpace.mk' E (x tf) (curveVelocity I x tf) = TotalSpace.mk' E x₁ v₁}

/-- Defining characterization of `clampedCurveSet`. -/
theorem clampedCurveSet_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) :
    clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf =
      {x | (∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ x t) ∧
        TotalSpace.mk' E (x t₀) (curveVelocity I x t₀) = TotalSpace.mk' E x₀ v₀ ∧
        TotalSpace.mk' E (x tf) (curveVelocity I x tf) = TotalSpace.mk' E x₁ v₁} :=
  rfl

/-- Membership characterization for `clampedCurveSet`. -/
@[simp, grind =]
theorem mem_clampedCurveSet_iff {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf : ℝ} {x : ℝ → M} :
    x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ↔
      (∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ x t) ∧
        TotalSpace.mk' E (x t₀) (curveVelocity I x t₀) = TotalSpace.mk' E x₀ v₀ ∧
        TotalSpace.mk' E (x tf) (curveVelocity I x tf) = TotalSpace.mk' E x₁ v₁ :=
  Iff.rfl

/-- Initial-point identity `x t₀ = x₀` for a curve in `clampedCurveSet`. -/
theorem mem_clampedCurveSet_apply_left {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} {x : ℝ → M}
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) : x t₀ = x₀ :=
  congrArg TotalSpace.proj hx.2.1

/-- Terminal-point identity `x tf = x₁` for a curve in `clampedCurveSet`. -/
theorem mem_clampedCurveSet_apply_right {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} {x : ℝ → M}
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) : x tf = x₁ :=
  congrArg TotalSpace.proj hx.2.2

/-- A `C^∞` two-parameter family `F : ℝ → ℝ → M` whose slices `F s` lie in `clampedCurveSet` near
`s = 0` is a `C^∞` clamped curve variation (`TauCeti.Manifold.IsClampedCurveVariation`). -/
theorem isClampedCurveVariation_of_eventually_mem_clampedCurveSet
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {t₀ tf : ℝ}
    {F : ℝ → ℝ → M}
    (hF : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hmem : ∀ᶠ s in 𝓝 0, F s ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    IsClampedCurveVariation I ∞ F t₀ tf := by
  refine (isClampedCurveVariation_iff ∞ F t₀ tf).mpr ⟨hF, ?_, ?_⟩
  · filter_upwards [hmem] with s hs
    exact hs.2.1.trans hmem.self_of_nhds.2.1.symm
  · filter_upwards [hmem] with s hs
    exact hs.2.2.trans hmem.self_of_nhds.2.2.symm

end AdmissibleCurves

/-! ### Objective functionals $F_1, F_2$ and cubics in tension -/

section ObjectiveFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The squared-velocity functional $F_1(x) = \int_{t_0}^{t_f} \|\dot{x}(t)\|^2\,dt = 2 E(x)$. -/
def velocityEnergyObj (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  2 * energy I x t₀ tf

/-- Defining equation for `velocityEnergyObj`. -/
theorem velocityEnergyObj_def (x : ℝ → M) (t₀ tf : ℝ) :
    velocityEnergyObj I x t₀ tf = 2 * energy I x t₀ tf := rfl

/-- Integral representation $F_1(x) = \int_{t_0}^{t_f} \|\dot{x}(t)\|^2\,dt$. -/
theorem velocityEnergyObj_eq_integral (x : ℝ → M) (t₀ tf : ℝ) :
    velocityEnergyObj I x t₀ tf = ∫ t in t₀..tf, ‖curveVelocity I x t‖ ^ 2 := by
  rw [velocityEnergyObj_def, energy_def]; ring

/-- Nonnegativity of $F_1(x)$ for $t_0 \le t_f$. -/
theorem velocityEnergyObj_nonneg (x : ℝ → M) {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    0 ≤ velocityEnergyObj I x t₀ tf :=
  mul_nonneg zero_le_two (energy_nonneg x ht)

@[simp]
theorem velocityEnergyObj_const (p : M) (t₀ tf : ℝ) :
    velocityEnergyObj I (fun _ : ℝ ↦ p) t₀ tf = 0 := by
  simp [velocityEnergyObj_def]

@[simp]
theorem velocityEnergyObj_same (x : ℝ → M) (t₀ : ℝ) :
    velocityEnergyObj I x t₀ t₀ = 0 := by
  simp [velocityEnergyObj_def]

section BienergyObj

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The squared-acceleration functional
$F_2(x) = \int_{t_0}^{t_f} \|\nabla_t \dot{x}(t)\|^2\,dt = 2 E_2(x)$. -/
def accelerationEnergyObj (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  2 * curveBienergy I x t₀ tf

/-- Defining equation for `accelerationEnergyObj`. -/
theorem accelerationEnergyObj_def (x : ℝ → M) (t₀ tf : ℝ) :
    accelerationEnergyObj I x t₀ tf = 2 * curveBienergy I x t₀ tf := rfl

/-- Integral representation $F_2(x) = \int_{t_0}^{t_f} \|\nabla_t \dot{x}(t)\|^2\,dt$. -/
theorem accelerationEnergyObj_eq_integral (x : ℝ → M) (t₀ tf : ℝ) :
    accelerationEnergyObj I x t₀ tf =
      ∫ t in t₀..tf, ‖acceleration (leviCivitaConnection I M) x t‖ ^ 2 := by
  rw [accelerationEnergyObj_def, curveBienergy_def]; ring

/-- Nonnegativity of $F_2(x)$ for $t_0 \le t_f$. -/
theorem accelerationEnergyObj_nonneg (x : ℝ → M) {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    0 ≤ accelerationEnergyObj I x t₀ tf :=
  mul_nonneg zero_le_two (curveBienergy_nonneg x ht)

@[simp]
theorem accelerationEnergyObj_const (p : M) (t₀ tf : ℝ) :
    accelerationEnergyObj I (fun _ : ℝ ↦ p) t₀ tf = 0 := by
  simp [accelerationEnergyObj_def]

@[simp]
theorem accelerationEnergyObj_same (x : ℝ → M) (t₀ : ℝ) :
    accelerationEnergyObj I x t₀ t₀ = 0 := by
  simp [accelerationEnergyObj_def]

/-- Any geodesic on `(t₀, tf)` has zero squared-acceleration objective `F₂`. -/
theorem accelerationEnergyObj_eq_zero_of_isGeodesicCurveOn {x : ℝ → M} {t₀ tf : ℝ}
    (hx : IsGeodesicCurveOn I x (uIoo t₀ tf)) :
    accelerationEnergyObj I x t₀ tf = 0 := by
  rw [accelerationEnergyObj_def, curveBienergy_eq_zero_of_isGeodesicCurveOn hx, mul_zero]

/-- The Riemannian cubics-in-tension functional (`\eqref{CIT}`):
$\int_{t_0}^{t_f} (\tau \|\dot{x}(t)\|^2 + \|\nabla_t \dot{x}(t)\|^2)\,dt
= \tau F_1(x) + F_2(x)$. -/
def cubicsInTensionFunctional (τ : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  τ * velocityEnergyObj I x t₀ tf + accelerationEnergyObj I x t₀ tf

/-- Defining equation for `cubicsInTensionFunctional`. -/
theorem cubicsInTensionFunctional_def (τ : ℝ) (x : ℝ → M) (t₀ tf : ℝ) :
    cubicsInTensionFunctional I τ x t₀ tf =
      τ * velocityEnergyObj I x t₀ tf + accelerationEnergyObj I x t₀ tf := rfl

@[simp]
theorem cubicsInTensionFunctional_zero (x : ℝ → M) (t₀ tf : ℝ) :
    cubicsInTensionFunctional I 0 x t₀ tf = accelerationEnergyObj I x t₀ tf := by
  simp [cubicsInTensionFunctional_def]

/-- Integral form of `cubicsInTensionFunctional` matching `\eqref{CIT}` when both integrands are
interval integrable. -/
theorem cubicsInTensionFunctional_eq_integral (τ : ℝ) {x : ℝ → M} {t₀ tf : ℝ}
    (hv : IntervalIntegrable (fun t ↦ ‖curveVelocity I x t‖ ^ 2) volume t₀ tf)
    (ha : IntervalIntegrable
      (fun t ↦ ‖acceleration (leviCivitaConnection I M) x t‖ ^ 2) volume t₀ tf) :
    cubicsInTensionFunctional I τ x t₀ tf =
      ∫ t in t₀..tf, (τ * ‖curveVelocity I x t‖ ^ 2 +
        ‖acceleration (leviCivitaConnection I M) x t‖ ^ 2) := by
  rw [cubicsInTensionFunctional_def, velocityEnergyObj_eq_integral,
    accelerationEnergyObj_eq_integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hv.const_mul τ) ha]

/-- The vector-valued bi-objective map $F(x) = (F_1(x), F_2(x)) \in \mathbb{R}^2$ for problem
`(MOP)`. -/
def biobjectiveCurveMap (t₀ tf : ℝ) (x : ℝ → M) : Fin 2 → ℝ :=
  ![velocityEnergyObj I x t₀ tf, accelerationEnergyObj I x t₀ tf]

/-- Defining equation for `biobjectiveCurveMap`. -/
theorem biobjectiveCurveMap_def (t₀ tf : ℝ) (x : ℝ → M) :
    biobjectiveCurveMap I t₀ tf x =
      ![velocityEnergyObj I x t₀ tf, accelerationEnergyObj I x t₀ tf] := rfl

@[simp]
theorem biobjectiveCurveMap_zero (t₀ tf : ℝ) (x : ℝ → M) :
    biobjectiveCurveMap I t₀ tf x 0 = velocityEnergyObj I x t₀ tf := rfl

@[simp]
theorem biobjectiveCurveMap_one (t₀ tf : ℝ) (x : ℝ → M) :
    biobjectiveCurveMap I t₀ tf x 1 = accelerationEnergyObj I x t₀ tf := rfl

end BienergyObj

end ObjectiveFunctionals

/-! ### First variation and Euler--Lagrange equation for Riemannian cubics in tension -/

section CubicsInTensionEL

section CriticalDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A curve `x : ℝ → M` is **`C^n` clamped-critical for Riemannian cubics in tension** with
parameter `τ` on `[t₀, tf]` when `x` is `C^n` on `uIcc t₀ tf` and `s ↦ cubicsInTensionFunctional I
τ (F s) t₀ tf` has derivative `0` at `s = 0` for every `C^n` clamped curve variation `F` with
`F 0 = x`. -/
def IsCubicInTensionCritical (n : WithTop ℕ∞) (τ : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : Prop :=
  (∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I n x t) ∧
    ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = x → IsClampedCurveVariation I n F t₀ tf →
      HasDerivAt (fun s ↦ cubicsInTensionFunctional I τ (F s) t₀ tf) 0 0

/-- Defining characterization of `IsCubicInTensionCritical`. -/
theorem isCubicInTensionCritical_def (n : WithTop ℕ∞) (τ : ℝ) (x : ℝ → M) (t₀ tf : ℝ) :
    IsCubicInTensionCritical I n τ x t₀ tf ↔
      (∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I n x t) ∧
        ∀ ⦃F : ℝ → ℝ → M⦄, F 0 = x → IsClampedCurveVariation I n F t₀ tf →
          HasDerivAt (fun s ↦ cubicsInTensionFunctional I τ (F s) t₀ tf) 0 0 :=
  Iff.rfl

end CriticalDef

section VarFieldHelper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiffAt_variationField_lift {F : ℝ → ℝ → M} {m : ℕ∞ω} {r : ℝ}
    (h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (m + 1) (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun q ↦ TotalSpace.mk' E (F 0 q) (variationField I F q)) r := by
  have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (m + 1) (fun z : ℝ × ℝ ↦ F z.2 z.1) (r, 0) :=
    ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2) (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (r, 0)
      h (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffAt
  exact (ContMDiffAt.comp
    (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1) (curveVelocity I (fun q ↦ F q z.1) z.2))
    (f := fun q : ℝ ↦ (q, (0 : ℝ))) r
    (ContMDiffAt.contMDiffAt_curveVelocity_snd hswap (f := fun a b ↦ F b a) (m := m) le_rfl)
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := m) (0 : ℝ))).contMDiffAt)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [variationField_apply])
end VarFieldHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiffOn_open_cubicEL_lift {x : ℝ → M} {W : Set ℝ} (hWo : IsOpen W)
    (hx : ContMDiffOn 𝓘(ℝ, ℝ) I 4 x W) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (x r) (acceleration (leviCivitaConnection I M) x r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (x r)
        (alongCurve (leviCivitaConnection I M) x
            (alongCurve (leviCivitaConnection I M) x
              (acceleration (leviCivitaConnection I M) x)) r +
          (leviCivitaConnection I M).curvatureTensor (x r)
            (acceleration (leviCivitaConnection I M) x r)
            (curveVelocity I x r) (curveVelocity I x r))) W := by
  let cov := leviCivitaConnection I M
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (x r) (curveVelocityWithin I x W r)) W :=
    (hx.contMDiffOn_curveVelocityLiftWithin (m := 3) (by norm_num) hWo.uniqueMDiffOn).congr
      fun r _ ↦ (curveVelocityLiftWithin_apply x W r).symm
  have hvel_u : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (x r) (curveVelocity I x r)) W :=
    hvel.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
      (curveVelocityWithin_of_mem_nhds (hWo.mem_nhds hr)).symm
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (x r) (acceleration cov x r)) W := by
    let _ : IsManifold I ((2 : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((2 : ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((2 : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hc := CovariantDerivative.contMDiffOn_alongCurveWithin (n := 2) cov x
      (curveVelocity I x)
      (fun p ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) p).open_baseSet (by simp) (by simp))
      hWo.uniqueDiffOn hvel_u
    exact hc.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
      ((acceleration_def cov x r).trans
        (alongCurveWithin_of_mem_nhds cov x _ (hWo.mem_nhds hr)).symm)
  have hDA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (x r) (alongCurve cov x (acceleration cov x) r)) W := by
    let _ : IsManifold I ((1 : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((1 : ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((1 : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hc := CovariantDerivative.contMDiffOn_alongCurveWithin (n := 1) cov x
      (acceleration cov x)
      (fun p ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) p).open_baseSet (by simp) (by simp))
      hWo.uniqueDiffOn hA
    exact hc.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
      (alongCurveWithin_of_mem_nhds cov x _ (hWo.mem_nhds hr)).symm
  have hD2A : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (x r)
        (alongCurve cov x (alongCurve cov x (acceleration cov x)) r)) W := by
    let _ : IsManifold I ((0 : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((0 : ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((0 : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have hc := CovariantDerivative.contMDiffOn_alongCurveWithin (n := 0) cov x
      (alongCurve cov x (acceleration cov x))
      (fun p ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) p).open_baseSet (by simp) (by simp))
      hWo.uniqueDiffOn hDA
    exact hc.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
      (alongCurveWithin_of_mem_nhds cov x _ (hWo.mem_nhds hr)).symm
  have hR := contMDiffOn_curvatureTensor_sectionAlong cov (hA.of_le zero_le_two)
    (hvel_u.of_le (by norm_num)) (hvel_u.of_le (by norm_num))
  exact ⟨hA, hD2A.add_sectionAlong hR⟩

/-- **First variation of the cubics-in-tension functional** along a `C⁴` clamped curve variation
`F`:
$$\frac{d}{ds}\Big|_{s=0} (\tau F_1(F_s) + F_2(F_s)) = 2 \int_{t_0}^{t_f} \langle V(t),
\nabla_t^3 \dot{x}(t) + R(\nabla_t \dot{x}(t), \dot{x}(t))\dot{x}(t) - \tau \nabla_t \dot{x}(t)
\rangle\,dt.$$ -/
theorem hasDerivAt_cubicsInTensionFunctional (τ : ℝ) {F : ℝ → ℝ → M} {t₀ tf : ℝ}
    (hF : IsClampedCurveVariation I 4 F t₀ tf) :
    HasDerivAt (fun s ↦ cubicsInTensionFunctional I τ (F s) t₀ tf)
      (2 * ∫ t in t₀..tf, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I M) (F 0)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0))) t +
          (leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          τ • acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  let cov := leviCivitaConnection I M
  have hE1 : HasDerivAt (fun s ↦ velocityEnergyObj I (F s) t₀ tf)
      (2 * (-∫ t in t₀..tf, inner ℝ (variationField I F t) (acceleration cov (F 0) t))) 0 :=
    ((hF.isFixedEndpointVariation.of_le (by norm_num)).hasDerivAt_energy).const_mul 2
  have hE2 : HasDerivAt (fun s ↦ accelerationEnergyObj I (F s) t₀ tf)
      (2 * ∫ t in t₀..tf, inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) 0 :=
    hF.hasDerivAt_curveBienergy.const_mul 2
  refine ((hE1.const_mul τ).add hE2).congr_deriv ?_
  have hint1 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t) (acceleration cov (F 0) t)) volume t₀ tf :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      (continuousAt_inner_variationField_acceleration
        ((hF.contMDiffAt ht).of_le (by norm_num))).continuousWithinAt
  have hV_cont : ContinuousOn
      (fun t ↦ TotalSpace.mk' E (F 0 t) (variationField I F t)) (uIcc t₀ tf) := fun t ht ↦
    (contMDiffAt_variationField_lift I (m := 1)
      ((hF.contMDiffAt ht).of_le (by norm_num))).continuousAt.continuousWithinAt
  let Wo := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 4 (F 0) t}
  have hWo : IsOpen Wo := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨_, hEL_0⟩ := contMDiffOn_open_cubicEL_lift I hWo fun _ hr ↦ hr.contMDiffWithinAt
  have hint2 : IntervalIntegrable
      (fun t ↦ inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t))) volume t₀ tf :=
    (continuousOn_inner_sectionAlong hV_cont
      (hEL_0.continuousOn.mono fun t ht ↦ hF.contMDiffAt_apply_zero ht)).intervalIntegrable
  have hsub := intervalIntegral.integral_sub hint2 (hint1.const_mul τ)
  have hsmul : (∫ t in t₀..tf, τ * inner ℝ (variationField I F t) (acceleration cov (F 0) t)) =
      τ * ∫ t in t₀..tf, inner ℝ (variationField I F t) (acceleration cov (F 0) t) :=
    intervalIntegral.integral_const_mul τ _
  have hcongr : (∫ t in t₀..tf,
      (inner ℝ (variationField I F t)
          (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
            cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
              (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) -
        τ * inner ℝ (variationField I F t) (acceleration cov (F 0) t))) =
      ∫ t in t₀..tf, inner ℝ (variationField I F t)
        (alongCurve cov (F 0) (alongCurve cov (F 0) (acceleration cov (F 0))) t +
          cov.curvatureTensor (F 0 t) (acceleration cov (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          τ • acceleration cov (F 0) t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [inner_sub_right, inner_smul_right]
  linarith [hsub, hsmul, hcongr]

/-- **Euler--Lagrange equivalence for Riemannian cubics in tension (`\eqref{cubELeq}`)**: on a
boundaryless manifold, a `C^n` curve (`4 ≤ n`) on `[t₀, tf]` (`t₀ < tf`) is clamped-critical for
$\tau F_1 + F_2$ if and only if
$$\nabla_t^3 \dot{x}(t) + R(\nabla_t \dot{x}(t), \dot{x}(t))\dot{x}(t) - \tau \nabla_t \dot{x}(t)
= 0$$
for every $t \in [t_0, t_f]$. -/
theorem isCubicInTensionCritical_iff [I.Boundaryless] {n : ℕ∞} (hn : 4 ≤ n)
    {t₀ tf : ℝ} (ht : t₀ < tf) (τ : ℝ) {x : ℝ → M}
    (hx : ∀ t ∈ Icc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I n x t) :
    IsCubicInTensionCritical I n τ x t₀ tf ↔
      ∀ t ∈ Icc t₀ tf,
        alongCurve (leviCivitaConnection I M) x
            (alongCurve (leviCivitaConnection I M) x
              (acceleration (leviCivitaConnection I M) x)) t +
          (leviCivitaConnection I M).curvatureTensor (x t)
            (acceleration (leviCivitaConnection I M) x t)
            (curveVelocity I x t) (curveVelocity I x t) -
          τ • acceleration (leviCivitaConnection I M) x t = 0 := by
  have hn4 : (4 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.mpr hn
  have hx_u : ∀ t ∈ uIcc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I n x t := by rwa [uIcc_of_le ht.le]
  constructor
  · intro hcrit
    let Wo := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 4 x t}
    have hWo : IsOpen Wo := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
    obtain ⟨hA, hEL_0⟩ := contMDiffOn_open_cubicEL_lift I hWo fun _ hr ↦ hr.contMDiffWithinAt
    have htauA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun r ↦ TotalSpace.mk' E (x r) ((-τ) • acceleration (leviCivitaConnection I M) x r)) Wo :=
      contMDiffOn_const.smul_totalSpace (hA.of_le zero_le_two)
    have hZ_cont : ContinuousOn
        (fun r ↦ TotalSpace.mk' E (x r)
          (alongCurve (leviCivitaConnection I M) x
              (alongCurve (leviCivitaConnection I M) x
                (acceleration (leviCivitaConnection I M) x)) r +
            (leviCivitaConnection I M).curvatureTensor (x r)
              (acceleration (leviCivitaConnection I M) x r)
              (curveVelocity I x r) (curveVelocity I x r) -
            τ • acceleration (leviCivitaConnection I M) x r)) (Icc t₀ tf) := by
      refine ((hEL_0.add_sectionAlong htauA).continuousOn.mono
        fun r hr ↦ (hx r hr).of_le hn4).congr fun r _ ↦ congrArg (TotalSpace.mk' E (x r)) ?_
      simp [sub_eq_add_neg, neg_smul]
    exact eq_zero_on_Icc_of_integral_clamped_eq_zero (le_trans (by norm_num) hn) ht hx hZ_cont
      fun F hF0 hF ↦ by
        subst hF0
        have hd := (hasDerivAt_cubicsInTensionFunctional I τ (hF.of_le hn4)).unique
          (hcrit.2 rfl hF)
        linarith
  · intro hEL
    refine ⟨hx_u, fun F hF0 hF ↦ ?_⟩; subst hF0
    refine (hasDerivAt_cubicsInTensionFunctional I τ (hF.of_le hn4)).congr_deriv ?_
    have hint0 : (∫ t in t₀..tf, inner ℝ (variationField I F t)
        (alongCurve (leviCivitaConnection I M) (F 0)
            (alongCurve (leviCivitaConnection I M) (F 0)
              (acceleration (leviCivitaConnection I M) (F 0))) t +
          (leviCivitaConnection I M).curvatureTensor (F 0 t)
            (acceleration (leviCivitaConnection I M) (F 0) t)
            (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) -
          τ • acceleration (leviCivitaConnection I M) (F 0) t)) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t htu ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le ht.le] at htu
      rw [hEL t htu, inner_zero_right]
    rw [hint0, mul_zero]

end CubicsInTensionEL

/-! ### Geodesic and constant-curve vanishing properties of $F_1$ and $F_2$ -/

section VanishingCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth curve on `[t₀, tf]` (`t₀ < tf`) has zero squared-acceleration objective `F₂(x) = 0`
if and only if `x` is a geodesic on `(t₀, tf)`. -/
theorem accelerationEnergyObj_eq_zero_iff_isGeodesicCurveOn {t₀ tf : ℝ} (ht : t₀ < tf)
    {x : ℝ → M} (hx : ∀ t ∈ Icc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I 3 x t) :
    accelerationEnergyObj I x t₀ tf = 0 ↔ IsGeodesicCurveOn I x (Ioo t₀ tf) := by
  let cov := leviCivitaConnection I M
  constructor
  · intro hF2
    rw [accelerationEnergyObj_eq_integral, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo] at hF2
    let Wo := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 3 x t}
    have hWo : IsOpen Wo := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
    have hx_W : ContMDiffOn 𝓘(ℝ, ℝ) I 3 x Wo := fun _ hr ↦ hr.contMDiffWithinAt
    have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
        (fun r ↦ TotalSpace.mk' E (x r) (curveVelocity I x r)) Wo := by
      have hv := (hx_W.contMDiffOn_curveVelocityLiftWithin (m := 2) (by norm_num)
        hWo.uniqueMDiffOn).congr fun r _ ↦ (curveVelocityLiftWithin_apply x Wo r).symm
      exact hv.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
        (curveVelocityWithin_of_mem_nhds (hWo.mem_nhds hr)).symm
    have hA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (x r) (acceleration cov x r)) Wo := by
      let _ : IsManifold I ((1 : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsManifold I ((1 : ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
      let _ : ContMDiffVectorBundle ((1 : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
        TangentBundle.contMDiffVectorBundle
      have hc := CovariantDerivative.contMDiffOn_alongCurveWithin (n := 1) cov x
        (curveVelocity I x)
        (fun p ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
          (trivializationAt E (TangentSpace I) p).open_baseSet (by simp) (by simp))
        hWo.uniqueDiffOn hvel
      exact hc.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
        ((acceleration_def cov x r).trans
          (alongCurveWithin_of_mem_nhds cov x _ (hWo.mem_nhds hr)).symm)
    have hnorm_cont_Icc : ContinuousOn (fun r ↦ ‖acceleration cov x r‖ ^ 2) (Icc t₀ tf) := by
      have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun p : M ↦ TangentSpace I p)
      exact ((TauCeti.continuous_norm_bundle E (fun p : M ↦ TangentSpace I p)).comp_continuousOn
        (hA.continuousOn.mono fun r hr ↦ hx r hr)).pow 2
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hnorm_cont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hF2
    have hacc_zero : ∀ r ∈ Ioo t₀ tf, acceleration cov x r = 0 := fun r hr ↦ by
      have hsq : ‖acceleration cov x r‖ ^ 2 = 0 :=
        Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hnorm_cont_Icc.mono Ioo_subset_Icc_self)
          continuousOn_const hr
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine (isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mpr ⟨?_, hacc_zero⟩
    exact fun r hr ↦ ((hx r (Ioo_subset_Icc_self hr)).of_le (by norm_num)).contMDiffWithinAt
  · intro hgeo
    have hgeo_u : IsGeodesicCurveOn I x (uIoo t₀ tf) := by rwa [uIoo_of_le ht.le]
    exact accelerationEnergyObj_eq_zero_of_isGeodesicCurveOn I hgeo_u

/-- A smooth curve on `[t₀, tf]` (`t₀ < tf`) with `F₁(x) = 0` is constant on `[t₀, tf]` and hence
also satisfies `F₂(x) = 0`. -/
theorem accelerationEnergyObj_eq_zero_of_velocityEnergyObj_eq_zero {t₀ tf : ℝ} (ht : t₀ < tf)
    {x : ℝ → M} (hx : ∀ t ∈ Icc t₀ tf, ContMDiffAt 𝓘(ℝ, ℝ) I 3 x t)
    (hF1 : velocityEnergyObj I x t₀ tf = 0) :
    accelerationEnergyObj I x t₀ tf = 0 := by
  rw [velocityEnergyObj_eq_integral, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo] at hF1
  let Wo := {t : ℝ | ContMDiffAt 𝓘(ℝ, ℝ) I 3 x t}
  have hWo : IsOpen Wo := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hx_W : ContMDiffOn 𝓘(ℝ, ℝ) I 3 x Wo := fun _ hr ↦ hr.contMDiffWithinAt
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (x r) (curveVelocity I x r)) Wo := by
    have hv := (hx_W.contMDiffOn_curveVelocityLiftWithin (m := 2) (by norm_num)
      hWo.uniqueMDiffOn).congr fun r _ ↦ (curveVelocityLiftWithin_apply x Wo r).symm
    exact hv.congr fun r hr ↦ congrArg (TotalSpace.mk' E (x r))
      (curveVelocityWithin_of_mem_nhds (hWo.mem_nhds hr)).symm
  have hnorm_cont_Icc : ContinuousOn (fun r ↦ ‖curveVelocity I x r‖ ^ 2) (Icc t₀ tf) := by
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun p : M ↦ TangentSpace I p)
    exact ((TauCeti.continuous_norm_bundle E (fun p : M ↦ TangentSpace I p)).comp_continuousOn
      (hvel.continuousOn.mono fun r hr ↦ hx r hr)).pow 2
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hnorm_cont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hF1
  have hvel_zero : ∀ r ∈ Ioo t₀ tf, curveVelocity I x r = 0 := fun r hr ↦ by
    have hsq : ‖curveVelocity I x r‖ ^ 2 = 0 :=
      Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hnorm_cont_Icc.mono Ioo_subset_Icc_self)
        continuousOn_const hr
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hloc : IsLocallyConstant (fun r : Ioo t₀ tf ↦ x r.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨r, hr⟩
    have hchart : ∀ᶠ q in 𝓝 r, x q ∈ (chartAt H (x r)).source :=
      ((hx r (Ioo_subset_Icc_self hr)).continuousAt).preimage_mem_nhds
        ((chartAt H (x r)).open_source.mem_nhds (mem_chart_source H (x r)))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hchart (isOpen_Ioo.mem_nhds hr))
    have hder : ∀ z ∈ Metric.ball r δ, HasFDerivAt (extChartAt I (x r) ∘ x) 0 z := fun z hz ↦ by
      have hzd := ((hx z (Ioo_subset_Icc_self (hball hz).2)).of_le (by norm_num)).mdifferentiableAt
        one_ne_zero
      have hcd := ((contMDiffAt_extChartAt' (I := I) (hball hz).1).mdifferentiableAt
        one_ne_zero).comp z hzd
      have hfd := (mdifferentiableAt_iff_differentiableAt.mp hcd).hasFDerivAt
      have hzero_z : fderiv ℝ (extChartAt I (x r) ∘ x) z = 0 := by
        have hv := curveVelocityWithin_map (s := Set.univ)
          ((contMDiffAt_extChartAt' (I := I) (hball hz).1).mdifferentiableAt one_ne_zero)
          uniqueDiffWithinAt_univ hzd.mdifferentiableWithinAt
        simp only [curveVelocityWithin_univ, curveVelocity_eq_deriv,
          hvel_zero z (hball hz).2, map_zero] at hv
        apply ContinuousLinearMap.ext_ring
        exact congrArg (NormedSpace.fromTangentSpace _) hv
      rwa [hzero_z] at hfd
    have hball_eq : ∀ q ∈ Metric.ball r δ, x q = x r := fun q hq ↦ by
      have hφ_const : extChartAt I (x r) (x q) = extChartAt I (x r) (x r) :=
        (convex_ball r δ).is_const_of_fderivWithin_eq_zero
          (fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [(hder z hz).differentiableAt.fderivWithin ((Metric.isOpen_ball.uniqueDiffOn) z hz),
              (hder z hz).fderiv])
          hq (Metric.mem_ball_self hδ)
      exact (extChartAt I (x r)).injOn ((extChartAt_source I (x r)).symm ▸ (hball hq).1)
        (mem_extChartAt_source (x r)) hφ_const
    rw [nhds_subtype_eq_comap]
    filter_upwards [preimage_mem_comap (Metric.ball_mem_nhds r hδ)] with q hq
    exact hball_eq q.1 hq
  have hconst : ∀ r ∈ Ioo t₀ tf, x r = x ((t₀ + tf) / 2) := fun r hr ↦ by
    have : PreconnectedSpace (Ioo t₀ tf) := isPreconnected_iff_preconnectedSpace.mp
      (isConnected_Ioo ht).isPreconnected
    exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨r, hr⟩)
      (mem_univ ⟨(t₀ + tf) / 2, ⟨by linarith, by linarith⟩⟩)
  rw [accelerationEnergyObj_def,
    curveBienergy_congr (γ₂ := fun _ : ℝ ↦ x ((t₀ + tf) / 2))
      (by rw [uIoo_of_le ht.le]; exact hconst),
    curveBienergy_const, mul_zero]

end VanishingCriteria

end

end Papers.arxiv_2306_15180
