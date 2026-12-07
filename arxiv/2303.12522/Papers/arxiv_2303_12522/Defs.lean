module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IntervalHeat.Linear
public import PaperLib.Analysis.PDE.IntervalHeat.Modes
public import PaperLib.Analysis.Sobolev.LogHessian
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions for 1D Thermoelasticity with Positive Temperature (`arXiv:2303.12522`)

This module formalizes the mathematical setup, energy and Fisher-information functionals,
classical regular solution concepts, weak/strong-regularity solution concept, and half-Galerkin
approximate solution concept from Bies and Cieślak, *Global-in-time regular unique solutions with
positive temperature to the 1d thermoelasticity* (`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».totalEnergy1D`: total conserved energy functional
  $\frac{1}{2}\int_a^b u_t^2\,dx + \frac{1}{2}\int_a^b u_x^2\,dx + \int_a^b \theta\,dx$.
* `Papers.«arxiv-2303.12522».fisherEnergy1D`: Fisher-information energy functional
  $\int_a^b \frac{\theta_x^2}{\theta}\,dx + \int_a^b u_{tx}^2\,dx + \int_a^b u_{xx}^2\,dx$.
* `Papers.«arxiv-2303.12522».IsClassicalSolution1D`: regular $C^3 \times C^{1,2}$ solution with
  positive temperature to the minimal 1D thermoelasticity system.
* `Papers.«arxiv-2303.12522».IsInitialDataRegular1D`: initial data regularity
  $u_0 \in H^2(a, b) \cap H^1_0(a, b)$, $v_0 \in H^1_0(a, b)$, $\theta_0 \in H^1(a, b)$ with uniform
  strict positivity $\theta_0(x) \ge \tilde{\theta} > 0$ on $[a, b]$.
* `Papers.«arxiv-2303.12522».IsWeakSolution1D`: weak/strong-regularity global-in-time solution
  concept (Definition 1.2).
* `Papers.«arxiv-2303.12522».IsApproxSolution1D`: half-Galerkin approximate solution concept
  (Definition 4.1).
* `Papers.«arxiv-2303.12522».IsClassicalSolutionND`: higher-dimensional smooth regular solution
  concept for Section 6 (System (43)).

## Source correspondence

* `main.tex`:
  * System (1): `IsClassicalSolution1D`.
  * Proposition 1.1: `totalEnergy1D`.
  * Definition 1.2: `IsInitialDataRegular1D`, `IsWeakSolution1D`.
  * Lemma 3.1: `fisherEnergy1D`.
  * Definition 4.1: `IsApproxSolution1D`.
  * System (43): `IsClassicalSolutionND`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Section 1: Energy and Fisher Functionals -/

/-- Total mechanical and thermal energy functional
`E(t) = (1/2) ∫_a^b u_t(x)^2 dx + (1/2) ∫_a^b u_x(x)^2 dx + ∫_a^b θ(x) dx`. -/
@[expose] def totalEnergy1D (a b : ℝ) (u_t u_x θ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in a..b, u_t x ^ 2) +
    (1 / 2 : ℝ) * (∫ x in a..b, u_x x ^ 2) +
    ∫ x in a..b, θ x

/-- Unfolding lemma for `totalEnergy1D`. -/
theorem totalEnergy1D_def (a b : ℝ) (u_t u_x θ : ℝ → ℝ) :
    totalEnergy1D a b u_t u_x θ =
      (1 / 2 : ℝ) * (∫ x in a..b, u_t x ^ 2) +
        (1 / 2 : ℝ) * (∫ x in a..b, u_x x ^ 2) +
        ∫ x in a..b, θ x :=
  rfl

/-- Higher-order Fisher-information energy functional
`F(t) = ∫_a^b (θ_x(x)^2 / θ(x)) dx + ∫_a^b u_{tx}(x)^2 dx + ∫_a^b u_{xx}(x)^2 dx`. -/
@[expose] def fisherEnergy1D (a b : ℝ) (θ u_tx u_xx : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, deriv θ x ^ 2 / θ x) +
    (∫ x in a..b, u_tx x ^ 2) +
    ∫ x in a..b, u_xx x ^ 2

/-- Unfolding lemma for `fisherEnergy1D`. -/
theorem fisherEnergy1D_def (a b : ℝ) (θ u_tx u_xx : ℝ → ℝ) :
    fisherEnergy1D a b θ u_tx u_xx =
      (∫ x in a..b, deriv θ x ^ 2 / θ x) +
        (∫ x in a..b, u_tx x ^ 2) +
        ∫ x in a..b, u_xx x ^ 2 :=
  rfl

/-- Pointwise identity `(∂_x(√ψ(x)))^2 = (∂_x ψ(x))^2 / (4 ψ(x))` for `ψ(x) > 0`
differentiable at `x`. -/
theorem deriv_sqrt_sq_eq {ψ : ℝ → ℝ} {x : ℝ} (hψ : DifferentiableAt ℝ ψ x) (hpos : 0 < ψ x) :
    deriv (fun y ↦ Real.sqrt (ψ y)) x ^ 2 = deriv ψ x ^ 2 / (4 * ψ x) := by
  have hd : HasDerivAt (fun y ↦ Real.sqrt (ψ y))
      (1 / (2 * Real.sqrt (ψ x)) * deriv ψ x) x :=
    (Real.hasDerivAt_sqrt hpos.ne').comp x hψ.hasDerivAt
  rw [hd.deriv]
  have hsq : Real.sqrt (ψ x) ^ 2 = ψ x := Real.sq_sqrt hpos.le
  field_simp
  nlinarith

/-- Integral identity `∫_a^b (∂_x θ)^2 / θ dx = 4 ∫_a^b (∂_x(√θ))^2 dx` for positive `C¹`
functions on `[a, b]`. -/
theorem integral_deriv_sq_div_eq_four_mul_integral_deriv_sqrt_sq {a b : ℝ} (hab : a ≤ b)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ 1 θ (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < θ x) :
    (∫ x in a..b, deriv θ x ^ 2 / θ x) =
      4 * ∫ x in a..b, deriv (fun y ↦ Real.sqrt (θ y)) x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with x hxb hxI
    rw [uIoc_of_le hab] at hxI
    have hx_ioo : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩
    have hθ_at : DifferentiableAt ℝ θ x :=
      ((hθ x (Ioo_subset_Icc_self hx_ioo)).contDiffAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
          Ioo_subset_Icc_self)).differentiableAt one_ne_zero
    rw [deriv_sqrt_sq_eq hθ_at (hpos x (Ioo_subset_Icc_self hx_ioo))]
    have hne : θ x ≠ 0 := (hpos x (Ioo_subset_Icc_self hx_ioo)).ne'
    field_simp

/-! ### Section 2: Classical Regular Solutions to System (1) -/

/-- Classical regular solution `(u, θ)` to the 1D minimal thermoelasticity system on
`[0, T] × [a, b]`:
* `u` is `C³` and `θ` is `C²` in `(t, x)` on `[0, T] × [a, b]` with `θ(t, x) > 0` everywhere on
  `[0, T] × [a, b]`,
* `u_{tt} - u_{xx} = μ θ_x` and `θ_t - θ_{xx} = μ θ u_{tx}` hold pointwise on `[0, T] × [a, b]`,
* `u(t, a) = u(t, b) = 0` and `θ_x(t, a) = θ_x(t, b) = 0` for all `t ∈ [0, T]`. -/
@[expose] def IsClassicalSolution1D (a b T μ : ℝ) (u θ : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 (Function.uncurry u) (Icc 0 T ×ˢ Icc a b) ∧
    ContDiffOn ℝ 2 (Function.uncurry θ) (Icc 0 T ×ˢ Icc a b) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, 0 < θ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
      iteratedDerivWithin 2 (fun s ↦ u s x) (Icc 0 T) t -
        iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x =
        μ * derivWithin (fun y ↦ θ t y) (Icc a b) x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
      derivWithin (fun s ↦ θ s x) (Icc 0 T) t -
        iteratedDerivWithin 2 (fun y ↦ θ t y) (Icc a b) x =
        μ * θ t x *
          derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ∧
    (∀ t ∈ Icc 0 T, u t a = 0 ∧ u t b = 0) ∧
    (∀ t ∈ Icc 0 T,
      derivWithin (fun y ↦ θ t y) (Icc a b) a = 0 ∧
      derivWithin (fun y ↦ θ t y) (Icc a b) b = 0)

/-- Unfolding lemma for `IsClassicalSolution1D`. -/
theorem isClassicalSolution1D_def (a b T μ : ℝ) (u θ : ℝ → ℝ → ℝ) :
    IsClassicalSolution1D a b T μ u θ =
      (ContDiffOn ℝ 3 (Function.uncurry u) (Icc 0 T ×ˢ Icc a b) ∧
        ContDiffOn ℝ 2 (Function.uncurry θ) (Icc 0 T ×ˢ Icc a b) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, 0 < θ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
          iteratedDerivWithin 2 (fun s ↦ u s x) (Icc 0 T) t -
            iteratedDerivWithin 2 (fun y ↦ u t y) (Icc a b) x =
            μ * derivWithin (fun y ↦ θ t y) (Icc a b) x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
          derivWithin (fun s ↦ θ s x) (Icc 0 T) t -
            iteratedDerivWithin 2 (fun y ↦ θ t y) (Icc a b) x =
            μ * θ t x *
              derivWithin (fun y ↦ derivWithin (fun s ↦ u s y) (Icc 0 T) t) (Icc a b) x) ∧
        (∀ t ∈ Icc 0 T, u t a = 0 ∧ u t b = 0) ∧
        (∀ t ∈ Icc 0 T,
          derivWithin (fun y ↦ θ t y) (Icc a b) a = 0 ∧
          derivWithin (fun y ↦ θ t y) (Icc a b) b = 0)) :=
  rfl

/-- Trivial uniform-temperature equilibrium `u ≡ 0`, `θ ≡ θ_c > 0` satisfies
`IsClassicalSolution1D` for every `a, b, T, μ`. -/
theorem isClassicalSolution1D_const_temp (a b T μ θc : ℝ) (hθ : 0 < θc) :
    IsClassicalSolution1D a b T μ (fun _ _ ↦ 0) (fun _ _ ↦ θc) := by
  refine ⟨contDiff_const.contDiffOn, contDiff_const.contDiffOn, fun _ _ _ _ ↦ hθ, ?_, ?_, ?_, ?_⟩
  · intro t _ x _
    simp
  · intro t _ x _
    simp [iteratedDerivWithin_const]
  · intro t _
    exact ⟨rfl, rfl⟩
  · intro t _
    simp

/-! ### Section 3: Weak / Strong-Regularity Solutions (Definition 1.2) -/

/-- Initial data regularity and uniform strict positivity required in Definition 1.2:
* `u₀ ∈ H²(a, b) ∩ H¹₀(a, b)` (encoded by `Wkp.firstOrder 1 u₀ ∈ W1p0`),
* `θ₀ ∈ H¹(a, b)`, and
* there exists `θ̃ > 0` such that the continuous representative of `θ₀` satisfies
  `θ̃ ≤ W1p.intervalRepresentativeL hab θ₀ x` for all `x ∈ [a, b]`. -/
@[expose] def IsInitialDataRegular1D (a b : ℝ) (hab : a < b)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) : Prop :=
  Wkp.firstOrder 1 u₀ ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
    ∃ θ_tilde : ℝ, 0 < θ_tilde ∧
      ∀ x : Icc a b, θ_tilde ≤ W1p.intervalRepresentativeL hab θ₀ x

/-- Unfolding lemma for `IsInitialDataRegular1D`. -/
theorem isInitialDataRegular1D_def (a b : ℝ) (hab : a < b)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IsInitialDataRegular1D a b hab u₀ θ₀ =
      (Wkp.firstOrder 1 u₀ ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
        ∃ θ_tilde : ℝ, 0 < θ_tilde ∧
          ∀ x : Icc a b, θ_tilde ≤ W1p.intervalRepresentativeL hab θ₀ x) :=
  rfl

/-- Weak/strong-regularity solution `(u, θ)` to the 1D minimal thermoelasticity system on
`[0, T] × [a, b]` in the sense of Definition 1.2:
1. Initial data `(u₀, v₀, θ₀)` satisfy `u₀ ∈ H²(a, b) ∩ H¹₀(a, b)`, `v₀ ∈ H¹₀(a, b)`,
   `θ₀ ∈ H¹(a, b)` with `θ₀ ≥ θ̃ > 0` on `[a, b]`.
2. `u ∈ L^∞(0, T; H²(a, b))`, `u_t ∈ L^∞(0, T; H¹₀(a, b))`, `u_{tt} ∈ L^∞(0, T; L²(a, b))`,
   `θ ∈ L^∞(0, T; H¹(a, b))`, `θ_t ∈ L²(0, T; L²(a, b))`, with Bochner time-antiderivative
   relations on `[0, T]`.
3. Momentum equation `u_{tt} - u_{xx} = μ θ_x` holds for a.e. `(t, x) ∈ (0, T) × (a, b)`.
4. Entropy equation `∫_a^b θ_t ψ dx + ∫_a^b θ_x ψ_x dx = μ ∫_a^b θ u_{tx} ψ dx` holds for all
   `ψ ∈ C^∞(ℝ)` and a.e. `t ∈ (0, T)`.
5. Initial conditions are attained continuously: `u ∈ C([0, T]; H¹₀(a, b))` with `u(0) = u₀`,
   `u_t ∈ C([0, T]; L²(a, b))` with `u_t(0) = v₀`, and `θ ∈ C([0, T]; L²(a, b))`
   with `θ(0) = θ₀`. -/
@[expose] def IsWeakSolution1D (a b T μ : ℝ) (hab : a < b)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) : Prop :=
  IsInitialDataRegular1D a b hab u₀ θ₀ ∧
    MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
    MemLp u_t ⊤ (volume.restrict (Ioo 0 T)) ∧
    MemLp u_tt ⊤ (volume.restrict (Ioo 0 T)) ∧
    MemLp θ ⊤ (volume.restrict (Ioo 0 T)) ∧
    MemLp θ_t 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T,
      Wkp.firstOrder 1 (u t) = Wkp.firstOrder 1 u₀ + ∫ s in (0 : ℝ)..t, (u_t s).1) ∧
    (∀ t ∈ Icc 0 T,
      W1p.value (u_t t).1 = W1p.value v₀.1 + ∫ s in (0 : ℝ)..t, u_tt s) ∧
    (∀ t ∈ Icc 0 T,
      W1p.value (θ t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_t s) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt t : ℝ → ℝ) x - Wkp.iteratedGradient 1 (u t) x 1 =
        μ * (W1p.gradient (θ t) : ℝ → ℝ) x) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ ⊤ ψ → ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
        (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x) =
        μ * ∫ x in a..b,
          (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x) ∧
    (∀ t ∈ Icc 0 T, Wkp.firstOrder 1 (u t) ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
    ContinuousOn (fun t ↦ Wkp.firstOrder 1 (u t)) (Icc 0 T) ∧
    Wkp.firstOrder 1 (u 0) = Wkp.firstOrder 1 u₀ ∧
    ContinuousOn (fun t ↦ W1p.value (u_t t).1) (Icc 0 T) ∧
    u_t 0 = v₀ ∧
    ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 T) ∧
    θ 0 = θ₀

/-- Unfolding lemma for `IsWeakSolution1D`. -/
theorem isWeakSolution1D_def (a b T μ : ℝ) (hab : a < b)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t =
      (IsInitialDataRegular1D a b hab u₀ θ₀ ∧
        MemLp u ⊤ (volume.restrict (Ioo 0 T)) ∧
        MemLp u_t ⊤ (volume.restrict (Ioo 0 T)) ∧
        MemLp u_tt ⊤ (volume.restrict (Ioo 0 T)) ∧
        MemLp θ ⊤ (volume.restrict (Ioo 0 T)) ∧
        MemLp θ_t 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T,
          Wkp.firstOrder 1 (u t) = Wkp.firstOrder 1 u₀ + ∫ s in (0 : ℝ)..t, (u_t s).1) ∧
        (∀ t ∈ Icc 0 T,
          W1p.value (u_t t).1 = W1p.value v₀.1 + ∫ s in (0 : ℝ)..t, u_tt s) ∧
        (∀ t ∈ Icc 0 T,
          W1p.value (θ t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_t s) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
          (u_tt t : ℝ → ℝ) x - Wkp.iteratedGradient 1 (u t) x 1 =
            μ * (W1p.gradient (θ t) : ℝ → ℝ) x) ∧
        (∀ ψ : ℝ → ℝ, ContDiff ℝ ⊤ ψ → ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
            (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x) =
            μ * ∫ x in a..b,
              (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x) ∧
        (∀ t ∈ Icc 0 T, Wkp.firstOrder 1 (u t) ∈ W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2) ∧
        ContinuousOn (fun t ↦ Wkp.firstOrder 1 (u t)) (Icc 0 T) ∧
        Wkp.firstOrder 1 (u 0) = Wkp.firstOrder 1 u₀ ∧
        ContinuousOn (fun t ↦ W1p.value (u_t t).1) (Icc 0 T) ∧
        u_t 0 = v₀ ∧
        ContinuousOn (fun t ↦ W1p.value (θ t)) (Icc 0 T) ∧
        θ 0 = θ₀) :=
  rfl

/-! ### Section 4: Half-Galerkin Approximate Solutions (Definition 4.1) -/

/-- Half-Galerkin approximate solution `(u_n, θ_n)` at truncation order `n` (Definition 4.1),
where `u_n(t) = ∑_{k < n} c_n(t, k) e_k^D` lies in the `n`-dimensional sine
Galerkin subspace `V_n ⊂ H¹₀(a, b)` with initial projections `P_{V_n} u₀`, `P_{V_n} v₀`, and
`θ_n ∈ C([0, T]; H¹(a, b))` solves the weak Neumann heat equation with `θ_n(0) = θ₀`. -/
@[expose] def IsApproxSolution1D (a b T μ : ℝ) (hab : a < b) (n : ℕ)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (c : ℝ → Fin n → ℝ)
    (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) : Prop :=
  ContDiff ℝ 2 c ∧
    (∀ k : Fin n,
      c 0 k = intervalSineProjCoeff hab (Wkp.value 2 u₀) k.1 ∧
      deriv (fun t ↦ c t k) 0 = intervalSineProjCoeff hab (W1p.value v₀.1) k.1) ∧
    (∀ t ∈ Icc 0 T, ∀ k : Fin n,
      iteratedDeriv 2 (fun s ↦ c s k) t + intervalSineEigenvalue a b k.1 * c t k =
        -μ * ∫ x in a..b,
          (W1p.value (θ_n t) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) ∧
    ContinuousOn θ_n (Icc 0 T) ∧
    θ_n 0 = θ₀ ∧
    MemLp θ_nt 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T, W1p.value (θ_n t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_nt s) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (∫ x in a..b, (θ_nt t : ℝ → ℝ) x * (W1p.value ψ : ℝ → ℝ) x) +
        (∫ x in a..b, (W1p.gradient (θ_n t) : ℝ → ℝ) x * (W1p.gradient ψ : ℝ → ℝ) x) =
        μ * ∫ x in a..b,
          (W1p.value (θ_n t) : ℝ → ℝ) x *
            deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
            (W1p.value ψ : ℝ → ℝ) x)

/-- Unfolding lemma for `IsApproxSolution1D`. -/
theorem isApproxSolution1D_def (a b T μ : ℝ) (hab : a < b) (n : ℕ)
    (u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (c : ℝ → Fin n → ℝ)
    (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IsApproxSolution1D a b T μ hab n u₀ v₀ θ₀ c θ_n θ_nt =
      (ContDiff ℝ 2 c ∧
        (∀ k : Fin n,
          c 0 k = intervalSineProjCoeff hab (Wkp.value 2 u₀) k.1 ∧
          deriv (fun t ↦ c t k) 0 = intervalSineProjCoeff hab (W1p.value v₀.1) k.1) ∧
        (∀ t ∈ Icc 0 T, ∀ k : Fin n,
          iteratedDeriv 2 (fun s ↦ c s k) t + intervalSineEigenvalue a b k.1 * c t k =
            -μ * ∫ x in a..b,
              (W1p.value (θ_n t) : ℝ → ℝ) x * deriv (intervalSineMode a b k.1) x) ∧
        ContinuousOn θ_n (Icc 0 T) ∧
        θ_n 0 = θ₀ ∧
        MemLp θ_nt 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T, W1p.value (θ_n t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_nt s) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ ψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          (∫ x in a..b, (θ_nt t : ℝ → ℝ) x * (W1p.value ψ : ℝ → ℝ) x) +
            (∫ x in a..b, (W1p.gradient (θ_n t) : ℝ → ℝ) x * (W1p.gradient ψ : ℝ → ℝ) x) =
            μ * ∫ x in a..b,
              (W1p.value (θ_n t) : ℝ → ℝ) x *
                deriv (intervalSineGalerkinFun a b (fun k ↦ deriv (fun s ↦ c s k) t)) x *
                (W1p.value ψ : ℝ → ℝ) x)) :=
  rfl

/-! ### Section 5: Higher-Dimensional Regular Solutions (Section 6) -/

/-- Spatial divergence on `EuclideanSpace ℝ (Fin d)` defined as the trace of the Fréchet
derivative `∑ i, fderiv ℝ v x (EuclideanSpace.single i 1) i`. -/
@[expose] def spatialDiv {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ v x (EuclideanSpace.single i 1) i

/-- Unfolding lemma for `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv v x = ∑ i : Fin d, fderiv ℝ v x (EuclideanSpace.single i 1) i :=
  rfl

/-- Spatial Laplacian on `EuclideanSpace ℝ (Fin d)` defined as the trace of the second Fréchet
derivative
`∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)`. -/
@[expose] def spatialLaplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Unfolding lemma for `spatialLaplacian`. -/
theorem spatialLaplacian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialLaplacian f x =
      ∑ i : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) :=
  rfl

/-- Smooth regular solution `(u, θ)` to the higher-dimensional minimal thermoelasticity system
(Section 6, System (43)): `u_{tt} - Δ u = μ ∇ θ` and `θ_t - Δ θ = μ θ div(u_t)` on
`[0, T] × Ω` with `θ > 0`. -/
@[expose] def IsClassicalSolutionND {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T μ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry u) ∧
    ContDiff ℝ 2 (Function.uncurry θ) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 < θ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ i : Fin d,
      iteratedDeriv 2 (fun s ↦ u s x i) t - spatialLaplacian (fun y ↦ u t y i) x =
        μ * fderiv ℝ (fun y ↦ θ t y) x (EuclideanSpace.single i 1)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      deriv (fun s ↦ θ s x) t - spatialLaplacian (fun y ↦ θ t y) x =
        μ * θ t x * spatialDiv (fun y ↦ deriv (fun s ↦ u s y) t) x)

end Papers.arxiv_2303_12522
