module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.Concentration
public import Papers.arxiv_2302_04612.CortexCouplingForces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2302_04612.MomentumLimit

/-!
# Inner Coupling Integral Limits and Surface-Integral Calculus

Formalization of the diffuse variational coupling pairings, inner parameter-dependent limits of
$C_\psi$ and $C_\phi$, $(C^0)'$ vs $(L^2)'$ Banach–Steinhaus concentration analysis, and
surface-integral differentiation calculus from Section 4.2.5 (L7704–8072) of
Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Diffuse coupling pairings & splits**: `membrCouplingPairingA`, `membrCouplingPairingB`,
  `cortexCouplingPairingC`, `cortexCouplingPairingD`, `cortexCouplingPairingE`,
  `activeLinkerPairingG`, `activeLinkerPairingH`, `inner_gradient_eq_norm_mul_inner_pfUnitNormal`,
  `membrCouplingPairing_eq_add`, `cortexCouplingPairing_eq_sum`,
  `membrCouplingPairings_localize_tube`, `cortexCouplingPairings_localize_tube`.
- **Inner coupling limits & $(C^0)'$ vs $(L^2)'$ analysis**: `tendsto_couplingIntCortex_joint`,
  `tendsto_couplingIntCortex_tube`, `tendsto_couplingIntMembr_joint`,
  `tendsto_couplingIntMembr_tube`, `erratum_coupling_banachSteinhaus_l2_unbounded`.
- **Surface-integral calculus**: `gradient_sharpCouplingIntCortex_eq`,
  `inner_gradient_sharpCouplingIntMembr_normal_eq`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 4.2.5:
- Variational coupling pairings and $L^2$-gradient splits (L7705–7801, L8045–8072):
  `membrCouplingPairingA`–`activeLinkerPairingH`, `membrCouplingPairing_eq_add`,
  `cortexCouplingPairing_eq_sum`.
- Parameter-dependent convergence of $C_\psi, C_\phi$ and Banach–Steinhaus concentration
  (L7802–7914): `tendsto_couplingIntCortex_joint`, `tendsto_couplingIntMembr_joint`,
  `erratum_coupling_banachSteinhaus_l2_unbounded`.
- Surface-integral differentiation and normal-gradient chain rule with
  $\langle\nabla\rho_{a,0}, \nabla d_\Sigma\rangle = 0$ (L7972–8033, L8277–8306):
  `gradient_sharpCouplingIntCortex_eq`, `inner_gradient_sharpCouplingIntMembr_normal_eq`.

## Formalization notes

- **L7835, L7861**: At L7835 the optimal-profile equipartition relation writes
  $W(\psi_0) = (\hat\psi_0')^2$ instead of $W(q) = \frac{1}{2}(q')^2$, yielding $\frac{3}{2}Z$
  for inner coupling integrals. Exact equipartition (`PhaseField.ginzburgLandauProfile_eq_deriv_sq`)
  gives $\frac{1}{2}(q')^2 + W(q) = (q')^2$, so inner coupling integrals carry prefactor $Z$.
- **L7884–7914**: Equation `(4.20)` invokes Banach–Steinhaus on $L^2(\Omega)$ to claim
  $\sup_\varepsilon \|F_\varepsilon\|_{(L^2(\Omega))'} < \infty$, whereas
  $\|F_\varepsilon\|_{(L^2(\Omega))'} \to \infty$ (`erratum_coupling_banachSteinhaus_l2_unbounded`);
  the concentration bound holds in $(C^0(\overline{T_\delta}))'$
  (`tendsto_couplingIntCortex_joint`).
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)
/-! ### 1. Diffuse variational coupling pairings and exact decompositions -/

section DiffuseCouplingPairings

/-- Membrane chemical-potential variational coupling pairing $\bar A_\varepsilon$. -/
noncomputable def membrCouplingPairingA (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ y in U, couplingGradMembrA Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫
theorem membrCouplingPairingA_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : membrCouplingPairingA U Ω ε c φ ψ ρa ξ =
      ∫ y in U, couplingGradMembrA Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫ := by rfl

/-- Membrane gradient-transport variational coupling pairing $\bar B_\varepsilon$. -/
noncomputable def membrCouplingPairingB (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ y in U, couplingGradMembrB Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫
theorem membrCouplingPairingB_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : membrCouplingPairingB U Ω ε c φ ψ ρa ξ =
      ∫ y in U, couplingGradMembrB Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫ := by rfl

/-- Cortex chemical-potential variational coupling pairing $\bar C_\varepsilon$. -/
noncomputable def cortexCouplingPairingC (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ x in U, couplingGradCortexC Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫
theorem cortexCouplingPairingC_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : cortexCouplingPairingC U Ω ε c φ ψ ρa ξ =
      ∫ x in U, couplingGradCortexC Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫ := by rfl

/-- Cortex gradient-transport variational coupling pairing $\bar D_\varepsilon$. -/
noncomputable def cortexCouplingPairingD (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ x in U, couplingGradCortexD Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫
theorem cortexCouplingPairingD_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : cortexCouplingPairingD U Ω ε c φ ψ ρa ξ =
      ∫ x in U, couplingGradCortexD Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫ := by rfl

/-- Cortex normal-variation divergence variational coupling pairing $\bar E_\varepsilon$. -/
noncomputable def cortexCouplingPairingE (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ :=
  ∫ x in U, couplingGradCortexE Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫
theorem cortexCouplingPairingE_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : cortexCouplingPairingE U Ω ε c φ ψ ρa ξ =
      ∫ x in U, couplingGradCortexE Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫ := by rfl

/-- Normal active-linker variational momentum pairing $\bar G_\varepsilon$. -/
noncomputable def activeLinkerPairingG (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ := ∫ x in U, ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫
theorem activeLinkerPairingG_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) :
    activeLinkerPairingG U Ω ε c φ ψ ρa ξ = ∫ x in U, ⟪momentumForceG Ω ε c φ ψ ρa x, ξ x⟫ := by rfl

/-- Tangential active-linker variational momentum pairing $\bar H_\varepsilon$. -/
noncomputable def activeLinkerPairingH (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) : ℝ := ∫ x in U, ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫
theorem activeLinkerPairingH_def (U Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (ξ : E3 → E3) :
    activeLinkerPairingH U Ω ε c φ ψ ρa ξ = ∫ x in U, ⟪momentumForceH Ω ε c φ ψ ρa x, ξ x⟫ := by rfl

/-- Unconditional rewrite $\langle\nabla\varphi(x),\xi(x)\rangle =
\|\nabla\varphi(x)\|\,\langle\nu_\varphi(x),\xi(x)\rangle$ (including when $\nabla\varphi = 0$). -/
theorem inner_gradient_eq_norm_mul_inner_pfUnitNormal (φ : E3 → ℝ) (ξ : E3 → E3) (x : E3) :
    ⟪gradient φ x, ξ x⟫ = ‖gradient φ x‖ * ⟪pfUnitNormal φ x, ξ x⟫ := by
  by_cases h : gradient φ x = 0
  · simp [h]
  · rw [pfUnitNormal_def, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

/-- Exact variational decomposition of the membrane coupling $L^2$-gradient pairing into the
diffuse-normal form and $\bar A_\varepsilon + \bar B_\varepsilon$. -/
theorem membrCouplingPairing_eq_add {U Ω : Set E3} {ε : ℝ} {c : E3 → E3 → ℝ → E3 → ℝ}
    {φ ψ ρa : E3 → ℝ} {ξ : E3 → E3}
    (hA : IntegrableOn (fun y ↦ couplingGradMembrA Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫) U)
    (hB : IntegrableOn (fun y ↦ couplingGradMembrB Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫) U) :
    (∫ y in U, l2GradCouplingMembr Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫) =
        (∫ y in U, ‖gradient φ y‖ * (couplingGradMembrA Ω ε c φ ψ ρa y +
          couplingGradMembrB Ω ε c φ ψ ρa y) * ⟪pfUnitNormal φ y, ξ y⟫) ∧
      (∫ y in U, l2GradCouplingMembr Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫) =
        membrCouplingPairingA U Ω ε c φ ψ ρa ξ + membrCouplingPairingB U Ω ε c φ ψ ρa ξ := by
  refine ⟨integral_congr_ae (Eventually.of_forall fun y ↦ ?_), ?_⟩
  · dsimp only; rw [l2GradCouplingMembr_eq_add, inner_gradient_eq_norm_mul_inner_pfUnitNormal]; ring
  · rw [show (fun y ↦ l2GradCouplingMembr Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫) =
        fun y ↦ couplingGradMembrA Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫ +
          couplingGradMembrB Ω ε c φ ψ ρa y * ⟪gradient φ y, ξ y⟫ from
        funext fun y ↦ by rw [l2GradCouplingMembr_eq_add, add_mul],
      integral_add hA hB, ← membrCouplingPairingA_def, ← membrCouplingPairingB_def]

/-- Exact variational decomposition of the cortex coupling $L^2$-gradient pairing into the
diffuse-normal form and $\bar C_\varepsilon + \bar D_\varepsilon + \bar E_\varepsilon$. -/
theorem cortexCouplingPairing_eq_sum {U Ω : Set E3} {ε : ℝ} {c : E3 → E3 → ℝ → E3 → ℝ}
    {φ ψ ρa : E3 → ℝ} {ξ : E3 → E3}
    (hC : IntegrableOn (fun x ↦ couplingGradCortexC Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) U)
    (hD : IntegrableOn (fun x ↦ couplingGradCortexD Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) U)
    (hE : IntegrableOn (fun x ↦ couplingGradCortexE Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) U) :
    (∫ x in U, l2GradCouplingCortex Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) =
        (∫ x in U, ‖gradient ψ x‖ * (couplingGradCortexC Ω ε c φ ψ ρa x +
          couplingGradCortexD Ω ε c φ ψ ρa x + couplingGradCortexE Ω ε c φ ψ ρa x) *
          ⟪pfUnitNormal ψ x, ξ x⟫) ∧
      (∫ x in U, l2GradCouplingCortex Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) =
        cortexCouplingPairingC U Ω ε c φ ψ ρa ξ + cortexCouplingPairingD U Ω ε c φ ψ ρa ξ +
          cortexCouplingPairingE U Ω ε c φ ψ ρa ξ := by
  refine ⟨integral_congr_ae (Eventually.of_forall fun x ↦ ?_), ?_⟩
  · dsimp only; rw [l2GradCouplingCortex_eq_sum, inner_gradient_eq_norm_mul_inner_pfUnitNormal]
    ring
  · let fCD : E3 → ℝ := fun x ↦ couplingGradCortexC Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫ +
      couplingGradCortexD Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫
    let fE : E3 → ℝ := fun x ↦ couplingGradCortexE Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫
    rw [show (fun x ↦ l2GradCouplingCortex Ω ε c φ ψ ρa x * ⟪gradient ψ x, ξ x⟫) =
        fun x ↦ fCD x + fE x from funext fun x ↦ by
          dsimp only [fCD, fE]; rw [l2GradCouplingCortex_eq_sum]; ring,
      integral_add (f := fCD) (g := fE) (hC.add hD) hE, integral_add hC hD,
      ← cortexCouplingPairingC_def, ← cortexCouplingPairingD_def, ← cortexCouplingPairingE_def]

private lemma setIntegral_eq_of_eq_zero_sdiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω T : Set E3} (hT_sub : T ⊆ Ω) (hΩ_meas : MeasurableSet Ω) (hT_meas : MeasurableSet T)
    {f : E3 → V} (hint : IntegrableOn f Ω) (hzero : ∀ x ∈ Ω \ T, f x = 0) :
    ∫ x in Ω, f x = ∫ x in T, f x := by
  rw [← Set.union_sdiff_cancel hT_sub, setIntegral_union disjoint_sdiff_self_right
    (hΩ_meas.diff hT_meas) (hint.mono_set hT_sub) (hint.mono_set Set.sdiff_subset),
    setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero]

/-- Localization of the inner cortex domain from $\Omega$ to $T \subseteq \Omega$ in
`membrCouplingPairingA` and `membrCouplingPairingB` when $g_\varepsilon(\psi) = 0$ outside $T$. -/
theorem membrCouplingPairings_localize_tube {U Ω T : Set E3} (hU_meas : MeasurableSet U)
    (hT_sub : T ⊆ Ω) (hΩ_meas : MeasurableSet Ω) (hT_meas : MeasurableSet T) {ε : ℝ}
    {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ ρa : E3 → ℝ} {ξ : E3 → E3}
    (hzero : ∀ x ∈ Ω \ T, glEnergyDensity ε ψ x = 0)
    (hintA : ∀ y ∈ U,
      IntegrableOn (fun x ↦ glEnergyDensity ε ψ x * c x y (ρa x) (pfUnitNormal ψ x)) Ω)
    (hintB : ∀ y ∈ U, IntegrableOn (fun x ↦ ε * glEnergyDensity ε ψ x *
      ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫) Ω) :
    membrCouplingPairingA U Ω ε c φ ψ ρa ξ = membrCouplingPairingA U T ε c φ ψ ρa ξ ∧
      membrCouplingPairingB U Ω ε c φ ψ ρa ξ = membrCouplingPairingB U T ε c φ ψ ρa ξ :=
  ⟨by rw [membrCouplingPairingA_def, membrCouplingPairingA_def]
      exact setIntegral_congr_fun hU_meas fun y hy ↦ by
        rw [couplingGradMembrA_def, couplingGradMembrA_def, couplingIntCortex_def,
          couplingIntCortex_def, setIntegral_eq_of_eq_zero_sdiff hT_sub hΩ_meas hT_meas
            (hintA y hy) fun x hx ↦ by rw [hzero x hx, zero_mul]],
   by rw [membrCouplingPairingB_def, membrCouplingPairingB_def]
      exact setIntegral_congr_fun hU_meas fun y hy ↦ by
        rw [couplingGradMembrB_def, couplingGradMembrB_def, setIntegral_eq_of_eq_zero_sdiff
          hT_sub hΩ_meas hT_meas (hintB y hy) fun x hx ↦ by rw [hzero x hx, mul_zero, zero_mul]]⟩

/-- Localization of the inner membrane domain from $\Omega$ to $T \subseteq \Omega$ in
`cortexCouplingPairingC`–`activeLinkerPairingH` when $g_\varepsilon(\phi) = 0$ outside $T$. -/
theorem cortexCouplingPairings_localize_tube {U Ω T : Set E3} (hU_meas : MeasurableSet U)
    (hT_sub : T ⊆ Ω) (hΩ_meas : MeasurableSet Ω) (hT_meas : MeasurableSet T) {ε : ℝ}
    {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ ρa : E3 → ℝ} {ξ : E3 → E3}
    (hzero : ∀ y ∈ Ω \ T, glEnergyDensity ε φ y = 0)
    (hintC : ∀ x ∈ U,
      IntegrableOn (fun y ↦ glEnergyDensity ε φ y * c x y (ρa x) (pfUnitNormal ψ x)) Ω)
    (hintD : ∀ x ∈ U, IntegrableOn (fun y ↦ ε * glEnergyDensity ε φ y *
      ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫) Ω)
    (hintE : ∀ x ∈ U, IntegrableOn (fun y ↦ glEnergyDensity ε φ y * cortexNormalDiv ε c ψ ρa y x) Ω)
    (hintG : ∀ x ∈ U, IntegrableOn (fun y ↦ glEnergyDensity ε φ y *
      deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x)) Ω)
    (hintH : ∀ x ∈ U, IntegrableOn (fun y ↦ (glEnergyDensity ε φ y * glEnergyDensity ε ψ x *
      ρa x) • matVecMul (pfTangentProj ψ x)
        (gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) x)) Ω) :
    cortexCouplingPairingC U Ω ε c φ ψ ρa ξ = cortexCouplingPairingC U T ε c φ ψ ρa ξ ∧
      cortexCouplingPairingD U Ω ε c φ ψ ρa ξ = cortexCouplingPairingD U T ε c φ ψ ρa ξ ∧
      cortexCouplingPairingE U Ω ε c φ ψ ρa ξ = cortexCouplingPairingE U T ε c φ ψ ρa ξ ∧
      activeLinkerPairingG U Ω ε c φ ψ ρa ξ = activeLinkerPairingG U T ε c φ ψ ρa ξ ∧
      activeLinkerPairingH U Ω ε c φ ψ ρa ξ = activeLinkerPairingH U T ε c φ ψ ρa ξ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cortexCouplingPairingC_def, cortexCouplingPairingC_def]
    exact setIntegral_congr_fun hU_meas fun x hx ↦ by
      rw [couplingGradCortexC_def, couplingGradCortexC_def, couplingIntMembr_def,
        couplingIntMembr_def, setIntegral_eq_of_eq_zero_sdiff hT_sub hΩ_meas hT_meas (hintC x hx)
          fun y hy ↦ by rw [hzero y hy, zero_mul]]
  · rw [cortexCouplingPairingD_def, cortexCouplingPairingD_def]
    exact setIntegral_congr_fun hU_meas fun x hx ↦ by
      rw [couplingGradCortexD_def, couplingGradCortexD_def, setIntegral_eq_of_eq_zero_sdiff
        hT_sub hΩ_meas hT_meas (hintD x hx) fun y hy ↦ by rw [hzero y hy, mul_zero, zero_mul]]
  · rw [cortexCouplingPairingE_def, cortexCouplingPairingE_def]
    exact setIntegral_congr_fun hU_meas fun x hx ↦ by
      rw [couplingGradCortexE_def, couplingGradCortexE_def, setIntegral_eq_of_eq_zero_sdiff
        hT_sub hΩ_meas hT_meas (hintE x hx) fun y hy ↦ by rw [hzero y hy, zero_mul]]
  · rw [activeLinkerPairingG_def, activeLinkerPairingG_def]
    exact setIntegral_congr_fun hU_meas fun x hx ↦ by
      rw [momentumForceG_def, momentumForceG_def, setIntegral_eq_of_eq_zero_sdiff
        hT_sub hΩ_meas hT_meas (hintG x hx) fun y hy ↦ by rw [hzero y hy, zero_mul]]
  · rw [activeLinkerPairingH_def, activeLinkerPairingH_def]
    exact setIntegral_congr_fun hU_meas fun x hx ↦ by
      rw [momentumForceH_def, momentumForceH_def, setIntegral_eq_of_eq_zero_sdiff hT_sub hΩ_meas
        hT_meas (hintH x hx) fun y hy ↦ by rw [hzero y hy, zero_mul, zero_mul, zero_smul]]

end DiffuseCouplingPairings

/-! ### 2. Inner coupling integrals and Banach–Steinhaus $(C^0)'$ vs $(L^2)'$ analysis -/

section InnerCouplingLimits

/-- Unit-norm bound $\|\nu_\varphi(x)\| \le 1$ (valid also at critical points). -/
theorem norm_pfUnitNormal_le_one (φ : E3 → ℝ) (x : E3) : ‖pfUnitNormal φ x‖ ≤ 1 := by
  by_cases h : gradient φ x = 0
  · simp [pfUnitNormal_def, h]
  · exact (norm_pfUnitNormal_eq_one h).le

/-- Boundedness of a finite-width open tubular neighborhood of a compact level set. -/
theorem isBounded_openTube {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    (hcomp : IsCompact (levelSet d 0)) : Bornology.IsBounded (openTube d δ) := by
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.exists_norm_le
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨R₀ + |δ|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcp := closestPointMap_mem_levelSet_zero hcont hC2 heik hx
  have hx_eq : x = closestPointMap d x + d x • gradient d x := by rw [closestPointMap_def]; abel
  calc ‖x‖ = ‖closestPointMap d x + d x • gradient d x‖ := congrArg norm hx_eq
    _ ≤ ‖closestPointMap d x‖ + ‖d x • gradient d x‖ := norm_add_le _ _
    _ = ‖closestPointMap d x‖ + |d x| * 1 := by rw [norm_smul, Real.norm_eq_abs, heik.2 x hx]
    _ ≤ R₀ + |δ| := by linarith [hR₀ _ hcp, (mem_openTube_iff.mp hx).le.trans (le_abs_self δ)]

/-- Uniform sup-norm bound on an open tube for a function continuous on the closed tube. -/
theorem exists_bound_on_openTube_of_continuousOn_closedTube {α : Type*} [SeminormedAddGroup α]
    {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0)) {f : E3 → α}
    (hf : ContinuousOn f (closedTube d δ)) : ∃ M ≥ 0, ∀ x ∈ openTube d δ, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isBounded_openTube hcont hC2 heik hcomp).isCompact_closure
    |>.exists_bound_of_continuousOn (hf.mono <|
      closure_minimal (openTube_subset_closedTube d δ) (isClosed_closedTube hcont δ))
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x (subset_closure hx)).trans (le_max_left _ _)⟩

private lemma integrableOn_of_le_profile_add_eps {V : Type*} [NormedAddCommGroup V]
    {d : E3 → ℝ} {δ ε C₁ C₂ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    (hcomp : IsCompact (levelSet d 0)) {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hC₁ : 0 ≤ C₁) (hε : 0 < ε) {R : E3 → V}
    (hR_meas : AEStronglyMeasurable R (volume.restrict (openTube d δ)))
    (hR_le : ∀ x ∈ openTube d δ, ‖R x‖ ≤ C₁ * |p (d x / ε)| + C₂ * ε) :
    IntegrableOn R (openTube d δ) := by
  have hp_tube : IntegrableOn (fun x ↦ |p (d x / ε)| * C₁) (openTube d δ) :=
    integrableOn_concentration_tube hδ hcont hC2 heik hcomp
      (continuous_abs.measurable.comp hp_meas) hp_int.abs continuousOn_const
      (fun _ _ ↦ by rw [abs_of_nonneg hC₁]) hε
  refine (hp_tube.add (integrableOn_const (C := C₂ * ε)
    (volume_openTube_lt_top hδ hcont hC2 heik hcomp).ne)).mono' hR_meas
    ((ae_restrict_mem (isOpen_openTube hcont δ).measurableSet).mono fun x hx ↦ ?_)
  simp only [Pi.add_apply, mul_comm |p (d x / ε)| C₁]; exact hR_le x hx

private lemma tendsto_tube_o_eps_and_profile {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    (hcomp : IsCompact (levelSet d 0)) {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {R : ℝ → E3 → V}
    (hR_meas : ∀ᶠ ε in N0, AEStronglyMeasurable (R ε) (volume.restrict (openTube d δ)))
    (hR_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
      ‖R ε x‖ ≤ C₁ * |p (d x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ ∫ x in openTube d δ, R ε x) N0 (𝓝 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := hR_bdd
  have hU := isOpen_openTube hcont δ; have hvol_lt := volume_openTube_lt_top hδ hcont hC2 heik hcomp
  have hp_conc := tendsto_concentration_integral_tube hδ hcont hC2 heik hcomp
    (continuous_abs.measurable.comp hp_meas) hp_int.abs (f_ε := fun _ _ ↦ (1 : ℝ))
    (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ continuousOn_const) ⟨1, zero_le_one, fun _ _ _ _ ↦ by simp⟩
    (fun _ _ ↦ tendsto_const_nhds)
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) N0 (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp_zero : Tendsto (fun ε ↦ ∫ x in openTube d δ, |p (d x / ε)|) N0 (𝓝 0) := by
    have hmul := hε0.mul hp_conc; rw [zero_mul] at hmul
    refine hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    simp only [Function.comp_apply, mul_one, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have hmaj_lim : Tendsto (fun ε : ℝ ↦ C₁ * (∫ x in openTube d δ, |p (d x / ε)|) +
      C₂ * ε * (volume (openTube d δ)).toReal) N0 (𝓝 0) := by
    simpa using (hp_zero.const_mul C₁).add ((hε0.const_mul C₂).mul_const _)
  refine squeeze_zero_norm' ?_ hmaj_lim
  filter_upwards [self_mem_nhdsWithin, hR_meas, hbd] with ε (hε : 0 < ε) hmeas hle
  have hp_tube : IntegrableOn (fun x ↦ |p (d x / ε)| * C₁) (openTube d δ) :=
    integrableOn_concentration_tube hδ hcont hC2 heik hcomp
      (continuous_abs.measurable.comp hp_meas) hp_int.abs continuousOn_const
      (fun _ _ ↦ by rw [abs_of_nonneg hC₁]) hε
  have hconst_tube : IntegrableOn (fun _ : E3 ↦ C₂ * ε) (openTube d δ) :=
    integrableOn_const hvol_lt.ne
  calc ‖∫ x in openTube d δ, R ε x‖ ≤ ∫ x in openTube d δ, ‖R ε x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in openTube d δ, (|p (d x / ε)| * C₁ + C₂ * ε) :=
        setIntegral_mono_on (integrableOn_of_le_profile_add_eps hδ hcont hC2 heik hcomp
          hp_meas hp_int hC₁ hε hmeas hle).norm (hp_tube.add hconst_tube) hU.measurableSet
          fun x hx ↦ by rw [mul_comm |p (d x / ε)| C₁]; exact hle x hx
    _ = C₁ * (∫ x in openTube d δ, |p (d x / ε)|) + C₂ * ε * (volume (openTube d δ)).toReal := by
        rw [integral_add hp_tube hconst_tube, integral_mul_const, setIntegral_const, smul_eq_mul,
          Measure.real]; ring

/-- Continuity of a uniform joint limit along $\mathcal{N}_0^+ \times \mathcal{N}(x)$. -/
theorem continuousOn_of_tendsto_prod_nhds {α : Type*} [TopologicalSpace α] [RegularSpace α]
    {S : Set E3} {u : ℝ → E3 → α} {u₀ : E3 → α}
    (hlim : ∀ x ∈ S, Tendsto (fun q : ℝ × E3 ↦ u q.1 q.2) (N0 ×ˢ 𝓝 x) (𝓝 (u₀ x))) :
    ContinuousOn u₀ S := by
  have : (N0).NeBot := nhdsGT_neBot 0
  intro x₀ hx₀ W hW
  obtain ⟨V, ⟨hV_nhds, hV_cl⟩, hVW⟩ := (closed_nhds_basis (u₀ x₀)).mem_iff.mp hW
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp ((hlim x₀ hx₀).eventually hV_nhds)
  refine Filter.mem_inf_iff_superset.mpr
    ⟨B, hB, S, Filter.mem_principal_self S, fun x ⟨hxB, hxS⟩ ↦ hVW <| hV_cl.mem_of_tendsto
      ((hlim x hxS).comp (tendsto_id.prodMk tendsto_const_nhds))
      (Filter.eventually_of_mem hA fun ε hεA ↦ hAB (Set.mk_mem_prod hεA hxB))⟩

private lemma tendsto_outer_concentration_add_rem {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0))
    {F f_ε rem : ℝ → E3 → ℝ} {f₀ : E3 → ℝ} {p_rem : ℝ → ℝ} (hp_meas : Measurable p_rem)
    (hp_int : Integrable p_rem) (hF_eq : ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
      F ε x = ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 * f_ε ε x + rem ε x)
    (hf_cont : ∀ᶠ ε in N0, ContinuousOn (f_ε ε) (openTube d δ))
    (hf_bdd : ∃ M ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ, |f_ε ε x| ≤ M)
    (hf_lim : ∀ x ∈ levelSet d 0, Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (N0 ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hrem_cont : ∀ᶠ ε in N0, ContinuousOn (rem ε) (openTube d δ))
    (hrem_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
      |rem ε x| ≤ C₁ * |p_rem (d x / ε)| + C₂ * ε) :
    Tendsto (fun ε ↦ ∫ x in openTube d δ, F ε x) N0
      (𝓝 (surfaceTensionConst * ∫ x in levelSet d 0, f₀ x ∂μHE[2])) := by
  have hU := isOpen_openTube hcont δ
  obtain ⟨M, hM0, hf_le⟩ := hf_bdd; obtain ⟨C₁, hC₁, C₂, hC₂, hr_le⟩ := hrem_bdd
  obtain ⟨ε₁, hε₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf_cont.and hf_le)
  let g_ε : ℝ → E3 → ℝ := fun ε x ↦ if ε < ε₁ then f_ε ε x else 0
  have hq_meas : Measurable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) :=
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
  have hlead := tendsto_concentration_integral_tube hδ hcont hC2 heik hcomp
    hq_meas integrable_optimalProfileDeriv_sq (f_ε := g_ε) (f := f₀)
    (fun ε hε ↦ by
      by_cases hlt : ε < ε₁
      · rw [show g_ε ε = f_ε ε from funext fun x ↦ by simp [g_ε, hlt]]; exact (hIoo ⟨hε, hlt⟩).1
      · rw [show g_ε ε = fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [g_ε, hlt]]
        exact continuousOn_const)
    ⟨M, hM0, fun ε hε x hx ↦ by
      by_cases hlt : ε < ε₁
      · simpa [g_ε, hlt] using (hIoo ⟨hε, hlt⟩).2 x hx
      · simp [g_ε, hlt, hM0]⟩
    (fun x hx ↦ (hf_lim x hx).congr' <| by
      filter_upwards [(tendsto_fst.eventually (Ioo_mem_nhdsGT hε₁)).mono fun _ h ↦ h.2] with q hq
      simp [g_ε, hq])
  have hrem := tendsto_tube_o_eps_and_profile hδ hcont hC2 heik hcomp hp_meas hp_int
    (hrem_cont.mono fun ε hc ↦ hc.aestronglyMeasurable hU.measurableSet)
    ⟨C₁, hC₁, C₂, hC₂, hr_le.mono fun ε h x hx ↦ by rw [Real.norm_eq_abs]; exact h x hx⟩
  have hsum := hlead.add hrem; rw [add_zero, ← surfaceTensionConst_def] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₁, hF_eq, hrem_cont, hr_le] with ε ⟨hε, hlt⟩ hFeq hrc hr
  obtain ⟨hfc, hfx⟩ := hIoo ⟨hε, hlt⟩
  have hi1 : IntegrableOn (fun x ↦ ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 * f_ε ε x)
      (openTube d δ) :=
    ((integrableOn_concentration_tube hδ hcont hC2 heik hcomp hq_meas
      integrable_optimalProfileDeriv_sq hfc hfx hε).const_mul ε⁻¹).congr
      ((ae_restrict_mem hU.measurableSet).mono fun x _ ↦ by dsimp only; ring)
  have hi2 := integrableOn_of_le_profile_add_eps hδ hcont hC2 heik hcomp hp_meas hp_int hC₁ hε
    (hrc.aestronglyMeasurable hU.measurableSet) fun x hx ↦ by rw [Real.norm_eq_abs]; exact hr x hx
  rw [setIntegral_congr_fun hU.measurableSet fun x hx ↦ hFeq x hx, integral_add hi1 hi2,
    ← integral_const_mul]; congr 1
  exact setIntegral_congr_fun hU.measurableSet fun x _ ↦ by simp [g_ε, hlt, mul_assoc]

private lemma glEnergyDensity_tube_l1_bound {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) (hcomp : IsCompact (levelSet d 0)) {p_g : ℝ → ℝ}
    (hp_g_meas : Measurable p_g) (hp_g_int : Integrable p_g) {φ rem_g : ℝ → E3 → ℝ}
    (hg_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
      glEnergyDensity ε (φ ε) x = ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 + rem_g ε x)
    (hrem_g_cont : ∀ᶠ ε in N0, ContinuousOn (rem_g ε) (openTube d δ))
    (hrem_g_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
      |rem_g ε x| ≤ C₁ * |p_g (d x / ε)| + C₂ * ε) :
    (∀ᶠ ε in N0, ContinuousOn (glEnergyDensity ε (φ ε)) (openTube d δ) ∧
      IntegrableOn (glEnergyDensity ε (φ ε)) (openTube d δ)) ∧
    (∃ L_g ≥ 0, ∀ᶠ ε in N0, (∫ x in openTube d δ, |glEnergyDensity ε (φ ε) x|) ≤ L_g) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := hrem_g_bdd; have hU := isOpen_openTube hcont δ
  have hq_meas : Measurable (fun z : ℝ ↦ optimalProfileDeriv z ^ 2) :=
    ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
  have hlead_c (ε : ℝ) : ContinuousOn (fun x ↦ ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2)
      (openTube d δ) := continuousOn_const.mul
    (((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).comp
      (hcont.div_const ε)).continuousOn
  have hreg : ∀ᶠ ε in N0, ContinuousOn (glEnergyDensity ε (φ ε)) (openTube d δ) ∧
      IntegrableOn (glEnergyDensity ε (φ ε)) (openTube d δ) := by
    filter_upwards [self_mem_nhdsWithin, hg_decomp, hrem_g_cont, hbd] with
      ε (hε : 0 < ε) hdec hrc hle
    have hl_i : IntegrableOn (fun x ↦ ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2) (openTube d δ) :=
      ((integrableOn_concentration_tube hδ hcont hC2 heik hcomp hq_meas
        integrable_optimalProfileDeriv_sq (f := fun _ ↦ (1 : ℝ)) continuousOn_const
        (M := 1) (fun _ _ ↦ by norm_num) hε).const_mul ε⁻¹).congr
        ((ae_restrict_mem hU.measurableSet).mono fun x _ ↦ by dsimp only; ring)
    have hr_i := integrableOn_of_le_profile_add_eps hδ hcont hC2 heik hcomp hp_g_meas hp_g_int
      hC₁ hε (hrc.aestronglyMeasurable hU.measurableSet) fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hle x hx
    exact ⟨((hlead_c ε).add hrc).congr fun x hx ↦ hdec x hx,
      (hl_i.add hr_i).congr ((ae_restrict_mem hU.measurableSet).mono fun x hx ↦
        by simp only [Pi.add_apply, hdec x hx])⟩
  have hl1_lim := tendsto_outer_concentration_add_rem hδ hcont hC2 heik hcomp hp_g_meas hp_g_int
    (F := fun ε x ↦ |glEnergyDensity ε (φ ε) x|) (f_ε := fun _ _ ↦ 1) (f₀ := fun _ ↦ 1)
    (rem := fun ε x ↦ |glEnergyDensity ε (φ ε) x| - ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2)
    (Eventually.of_forall fun _ _ _ ↦ by ring) (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨1, zero_le_one, Eventually.of_forall fun _ _ _ ↦ by norm_num⟩ (fun _ _ ↦ tendsto_const_nhds)
    (hreg.mono fun ε ⟨hgc, _⟩ ↦ hgc.abs.sub (hlead_c ε))
    ⟨C₁, hC₁, C₂, hC₂, by
      filter_upwards [self_mem_nhdsWithin, hg_decomp, hbd] with ε (hε : 0 < ε) hdec hle x hx
      have ha : 0 ≤ ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
      have habs := abs_abs_sub_abs_le_abs_sub (glEnergyDensity ε (φ ε) x)
        (ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2)
      rw [abs_of_nonneg ha, hdec x hx, add_sub_cancel_left] at habs
      rw [hdec x hx]; exact habs.trans (hle x hx)⟩
  set L₀ := surfaceTensionConst * ∫ _ in levelSet d 0, (1 : ℝ) ∂μHE[2]
  exact ⟨hreg, ⟨|L₀| + 1, by positivity, (hl1_lim.eventually
    (Iio_mem_nhds (by linarith [le_abs_self L₀] : L₀ < |L₀| + 1))).mono fun _ h ↦ h.le⟩⟩

section GlEnergyParamHelpers

variable {P : Type*} [PseudoMetricSpace P] [ProperSpace P] {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
  (hd_cont : Continuous d) (hd_C2 : ContDiffOn ℝ 2 d (openTube d δ))
  (hd_eik : IsEikonalOn d (openTube d δ)) (hd_comp : IsCompact (levelSet d 0)) {p_g : ℝ → ℝ}
  (hp_g_meas : Measurable p_g) (hp_g_int : Integrable p_g) {φ ρ rem_g : ℝ → E3 → ℝ}
  {ν : ℝ → E3 → E3} {ρ₀ : E3 → ℝ} {ν₀ : E3 → E3}
  (hg_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
    glEnergyDensity ε (φ ε) x = ε⁻¹ * optimalProfileDeriv (d x / ε) ^ 2 + rem_g ε x)
  (hrem_g_cont : ∀ᶠ ε in N0, ContinuousOn (rem_g ε) (openTube d δ))
  (hrem_g_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ,
    |rem_g ε x| ≤ C₁ * |p_g (d x / ε)| + C₂ * ε)
  (hρ_cont : ∀ᶠ ε in N0, ContinuousOn (ρ ε) (openTube d δ))
  (hρ_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube d δ, |ρ ε x| ≤ R_ρ)
  (hρ_lim : ∀ x ∈ levelSet d 0, Tendsto (fun q : ℝ × E3 ↦ ρ q.1 q.2) (N0 ×ˢ 𝓝 x) (𝓝 (ρ₀ x)))
  (hν_cont : ∀ᶠ ε in N0, ContinuousOn (ν ε) (openTube d δ)) (hν_bdd : ∀ ε x, ‖ν ε x‖ ≤ 1)
  (hν_lim : ∀ x ∈ levelSet d 0, Tendsto (fun q : ℝ × E3 ↦ ν q.1 q.2) (N0 ×ˢ 𝓝 x) (𝓝 (ν₀ x)))

include hδ hd_cont hd_C2 hd_eik hd_comp hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd
  hρ_cont hρ_bdd hρ_lim hν_cont hν_bdd hν_lim in
private lemma tendsto_glEnergy_param_tube {K : P → E3 → ℝ → E3 → ℝ}
    (hK : Continuous (fun q : P × E3 × ℝ × E3 ↦ K q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    (∀ p₀ : P, Tendsto (fun q : ℝ × P ↦ ∫ x in openTube d δ,
        glEnergyDensity q.1 (φ q.1) x * K q.2 x (ρ q.1 x) (ν q.1 x)) (N0 ×ˢ 𝓝 p₀)
      (𝓝 (surfaceTensionConst * ∫ x in levelSet d 0, K p₀ x (ρ₀ x) (ν₀ x) ∂μHE[2]))) ∧
    (∀ᶠ ε in N0, (∀ p : P, IntegrableOn (fun x ↦ glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x))
        (openTube d δ)) ∧ Continuous (fun p : P ↦
        ∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x))) ∧
    (∀ {B : Set P}, Bornology.IsBounded B → ∃ M ≥ 0, ∀ᶠ ε in N0, ∀ p ∈ B,
      |∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x)| ≤ M) := by
  have hU := isOpen_openTube hd_cont δ; obtain ⟨R_ρ, _, hρ_le⟩ := hρ_bdd
  obtain ⟨C₁, hC₁, C₂, hC₂, hrem_le⟩ := hrem_g_bdd
  obtain ⟨hg_reg, ⟨L_g, hLg0, hLg⟩⟩ := glEnergyDensity_tube_l1_bound hδ hd_cont hd_C2 hd_eik
    hd_comp hp_g_meas hp_g_int hg_decomp hrem_g_cont ⟨C₁, hC₁, C₂, hC₂, hrem_le⟩
  let K_unc : (E3 × ℝ × E3) × P → ℝ := fun q ↦ K q.2 q.1.1 q.1.2.1 q.1.2.2
  have hK_unc : Continuous K_unc := hK.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk
    (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)))
  let S_x : Set (E3 × ℝ × E3) :=
    closure (openTube d δ) ×ˢ (Metric.closedBall (0 : ℝ) R_ρ ×ˢ Metric.closedBall (0 : E3) 1)
  have hSx_comp : IsCompact S_x :=
    (isBounded_openTube hd_cont hd_C2 hd_eik hd_comp).isCompact_closure.prod
      ((isCompact_closedBall (0 : ℝ) R_ρ).prod (isCompact_closedBall (0 : E3) 1))
  have hmem_Sx {ε : ℝ} (hρx : ∀ x ∈ openTube d δ, |ρ ε x| ≤ R_ρ) {x : E3}
      (hx : x ∈ openTube d δ) : (x, ρ ε x, ν ε x) ∈ S_x :=
    ⟨subset_closure hx, ⟨by simpa [Real.dist_0_eq_abs] using hρx x hx,
      by simpa [dist_zero_right] using hν_bdd ε x⟩⟩
  have hK_bd {Q : Set P} (hQc : IsCompact Q) :
      ∃ M ≥ 0, ∀ ε, (∀ x ∈ openTube d δ, |ρ ε x| ≤ R_ρ) → ∀ p ∈ Q, ∀ x ∈ openTube d δ,
        |K p x (ρ ε x) (ν ε x)| ≤ M := by
    obtain ⟨M, hM⟩ := (hSx_comp.prod hQc).exists_bound_of_continuousOn hK_unc.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ε hρx p hp x hx ↦
      (hM ((x, ρ ε x, ν ε x), p) ⟨hmem_Sx hρx hx, hp⟩).trans (le_max_left _ _)⟩
  have hcont_ev : ∀ᶠ ε in N0,
      (∀ p : P, IntegrableOn (fun x ↦ glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x))
        (openTube d δ)) ∧ Continuous (fun p : P ↦
        ∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x)) := by
    filter_upwards [hg_reg, hρ_cont, hρ_le, hν_cont] with ε ⟨hgc, hgi⟩ hρc hρx hνc
    have hKp_c (p : P) : ContinuousOn (fun x ↦ K p x (ρ ε x) (ν ε x)) (openTube d δ) :=
      hK.comp_continuousOn (continuousOn_const.prodMk (continuousOn_id.prodMk (hρc.prodMk hνc)))
    refine ⟨fun p ↦ ?_, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_⟩
    · obtain ⟨M_p, _, hMp⟩ := hK_bd (isCompact_closedBall p 1)
      exact (hgi.abs.mul_const M_p).mono'
        ((hgc.mul (hKp_c p)).aestronglyMeasurable hU.measurableSet)
        ((ae_restrict_mem hU.measurableSet).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hMp ε hρx p (Metric.mem_closedBall_self zero_le_one) x hx) (abs_nonneg _))
    · obtain ⟨M_p, _, hMp⟩ := hK_bd (isCompact_closedBall p₀ 1)
      exact (MeasureTheory.continuousOn_of_dominated
        (F := fun p x ↦ glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x))
        (bound := fun x ↦ |glEnergyDensity ε (φ ε) x| * M_p)
        (μ := volume.restrict (openTube d δ)) (s := Metric.closedBall p₀ 1)
        (fun p _ ↦ (hgc.mul (hKp_c p)).aestronglyMeasurable hU.measurableSet)
        (fun p hp ↦ (ae_restrict_mem hU.measurableSet).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hMp ε hρx p hp x hx) (abs_nonneg _))
        (hgi.abs.mul_const M_p) ((ae_restrict_mem hU.measurableSet).mono fun x _ ↦
          (hK.comp (continuous_id.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_const)))).continuousOn.const_mul _)).continuousAt
        (Metric.closedBall_mem_nhds p₀ zero_lt_one)
  have hbdd_B {B : Set P} (hB : Bornology.IsBounded B) : ∃ M ≥ 0, ∀ᶠ ε in N0, ∀ p ∈ B,
      |∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x)| ≤ M := by
    obtain ⟨M_B, hMB0, hMB⟩ := hK_bd hB.isCompact_closure
    refine ⟨L_g * M_B, mul_nonneg hLg0 hMB0, ?_⟩
    filter_upwards [hg_reg, hLg, hcont_ev, hρ_le] with ε ⟨_, hgi⟩ hLε ⟨hint_p, _⟩ hρx p hp
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (hint_p p).norm (hgi.abs.mul_const M_B) hU.measurableSet fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hMB ε hρx p (subset_closure hp) x hx) (abs_nonneg _)
      ).trans ((integral_mul_const _ _).trans_le (mul_le_mul_of_nonneg_right hLε hMB0))
  refine ⟨fun p₀ ↦ ?_, hcont_ev, fun hB ↦ hbdd_B hB⟩
  obtain ⟨M₀', hM₀'0, hM₀⟩ := hK_bd (isCompact_closedBall p₀ 1)
  have hp₀_cb : p₀ ∈ Metric.closedBall p₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hfixed := tendsto_outer_concentration_add_rem hδ hd_cont hd_C2 hd_eik hd_comp
    hp_g_meas hp_g_int (F := fun ε x ↦ glEnergyDensity ε (φ ε) x * K p₀ x (ρ ε x) (ν ε x))
    (f_ε := fun ε x ↦ K p₀ x (ρ ε x) (ν ε x)) (f₀ := fun x ↦ K p₀ x (ρ₀ x) (ν₀ x))
    (rem := fun ε x ↦ rem_g ε x * K p₀ x (ρ ε x) (ν ε x))
    (hg_decomp.mono fun ε hd x hx ↦ by rw [hd x hx, add_mul])
    (by filter_upwards [hρ_cont, hν_cont] with ε hρc hνc
        exact hK.comp_continuousOn (continuousOn_const.prodMk
          (continuousOn_id.prodMk (hρc.prodMk hνc))))
    ⟨M₀', hM₀'0, hρ_le.mono fun ε hρx x hx ↦ hM₀ ε hρx p₀ hp₀_cb x hx⟩
    (fun x hx ↦ (hK.tendsto (p₀, x, ρ₀ x, ν₀ x)).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_snd.prodMk_nhds ((hρ_lim x hx).prodMk_nhds (hν_lim x hx)))))
    (by filter_upwards [hrem_g_cont, hρ_cont, hν_cont] with ε hrc hρc hνc
        exact hrc.mul (hK.comp_continuousOn (continuousOn_const.prodMk
          (continuousOn_id.prodMk (hρc.prodMk hνc)))))
    ⟨M₀' * C₁, mul_nonneg hM₀'0 hC₁, M₀' * C₂, mul_nonneg hM₀'0 hC₂, by
      filter_upwards [self_mem_nhdsWithin, hrem_le, hρ_le] with ε (hε : 0 < ε) hr hρx x hx
      rw [abs_mul]; exact (mul_le_mul (hr x hx) (hM₀ ε hρx p₀ hp₀_cb x hx)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨r_u, hr_u, hdist_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((hSx_comp.prod (isCompact_closedBall p₀ 1)).uniformContinuousOn_of_continuous
      hK_unc.continuousOn) (η / (2 * (L_g + 1))) (by positivity)
  have hev_ε := (hg_reg.and (hLg.and (hcont_ev.and hρ_le))).and
    (Metric.tendsto_nhds.mp hfixed (η / 2) (half_pos hη))
  filter_upwards [hev_ε.prod_mk (Metric.ball_mem_nhds p₀ (lt_min hr_u zero_lt_one))] with
    ⟨ε, p⟩ ⟨⟨⟨⟨_, hgi⟩, hLε, ⟨hint_p, _⟩, hρx⟩, hfix_η⟩, hp_ball⟩
  have hp_cb : p ∈ Metric.closedBall p₀ 1 :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hp_ball).le.trans (min_le_right _ _))
  set δ_η := η / (2 * (L_g + 1))
  have hdiff_int : dist (∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x))
      (∫ x in openTube d δ, glEnergyDensity ε (φ ε) x * K p₀ x (ρ ε x) (ν ε x)) < η / 2 := by
    rw [Real.dist_eq, ← integral_sub (hint_p p) (hint_p p₀), ← Real.norm_eq_abs]
    calc ‖∫ x in openTube d δ, (glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x) -
            glEnergyDensity ε (φ ε) x * K p₀ x (ρ ε x) (ν ε x))‖
        ≤ ∫ x in openTube d δ, |glEnergyDensity ε (φ ε) x| * δ_η :=
          (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
            ((hint_p p).sub (hint_p p₀)).norm (hgi.abs.mul_const δ_η) hU.measurableSet fun x hx ↦ by
              rw [← mul_sub, Real.norm_eq_abs, abs_mul]
              have hlt := hdist_u ((x, ρ ε x, ν ε x), p) ⟨hmem_Sx hρx hx, hp_cb⟩
                ((x, ρ ε x, ν ε x), p₀) ⟨hmem_Sx hρx hx, hp₀_cb⟩
                (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
                    exact lt_of_lt_of_le (Metric.mem_ball.mp hp_ball) (min_le_left _ _))
              exact mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hlt).le (abs_nonneg _)
      _ = (∫ x in openTube d δ, |glEnergyDensity ε (φ ε) x|) * δ_η := integral_mul_const _ _
      _ < (L_g + 1) * δ_η := (mul_le_mul_of_nonneg_right hLε (by positivity)).trans_lt
          (mul_lt_mul_of_pos_right (by linarith) (by positivity))
      _ = η / 2 := by dsimp only [δ_η]; field_simp [(by positivity : (0 : ℝ) < L_g + 1).ne']
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdiff_int hfix_η).trans_eq (add_halves η))

private lemma e3_eq_sum_stdBasisVec (v : E3) : v = ∑ i : Fin 3, v i • stdBasisVec i := by
  ext j; simp [Finset.sum_apply, stdBasisVec_apply]

include hδ hd_cont hd_C2 hd_eik hd_comp hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd
  hρ_cont hρ_bdd hρ_lim hν_cont hν_bdd hν_lim in
/-- Joint parameter-dependent concentration limit for vector integrands against $g_\varepsilon$. -/
theorem tendsto_glEnergy_param_vec_tube {K : P → E3 → ℝ → E3 → E3}
    (hK : Continuous (fun q : P × E3 × ℝ × E3 ↦ K q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    (∀ p₀ : P, Tendsto (fun q : ℝ × P ↦ ∫ x in openTube d δ,
        glEnergyDensity q.1 (φ q.1) x • K q.2 x (ρ q.1 x) (ν q.1 x)) (N0 ×ˢ 𝓝 p₀)
      (𝓝 (surfaceTensionConst • ∫ x in levelSet d 0, K p₀ x (ρ₀ x) (ν₀ x) ∂μHE[2]))) ∧
    (∀ᶠ ε in N0, (∀ p : P, IntegrableOn (fun x ↦ glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x))
        (openTube d δ)) ∧ Continuous (fun p : P ↦
        ∫ x in openTube d δ, glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x))) ∧
    (∀ {B : Set P}, Bornology.IsBounded B → ∃ M ≥ 0, ∀ᶠ ε in N0, ∀ p ∈ B,
      ‖∫ x in openTube d δ, glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x)‖ ≤ M) := by
  have hcoord (i : Fin 3) := tendsto_glEnergy_param_tube hδ hd_cont hd_C2 hd_eik hd_comp
    hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd hρ_cont hρ_bdd hρ_lim hν_cont hν_bdd
    hν_lim (K := fun p x r w ↦ K p x r w i)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp hK)
  have hρ₀_c := continuousOn_of_tendsto_prod_nhds hρ_lim
  have hν₀_c := continuousOn_of_tendsto_prod_nhds hν_lim
  have hH_fin := levelSet_zero_hausdorffMeasure_lt_top hδ hd_cont hd_C2 hd_eik hd_comp
  have hdecomp_vec (g : ℝ) (v : E3) : g • v = ∑ i : Fin 3, (g * v i) • stdBasisVec i := by
    conv_lhs => rw [e3_eq_sum_stdBasisVec v]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
  have hint_ev := Filter.eventually_all.mpr fun i : Fin 3 ↦ (hcoord i).2.1
  have hvec_int {ε : ℝ} (hi : ∀ i : Fin 3, ∀ p : P, IntegrableOn
      (fun x ↦ glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x) i) (openTube d δ)) (p : P) :
      IntegrableOn (fun x ↦ glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x)) (openTube d δ) ∧
      (∫ x in openTube d δ, glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x)) =
        ∑ i : Fin 3, (∫ x in openTube d δ,
          glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x) i) • stdBasisVec i := by
    rw [show (fun x ↦ glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x)) = fun x ↦ ∑ i : Fin 3,
        (glEnergyDensity ε (φ ε) x * K p x (ρ ε x) (ν ε x) i) • stdBasisVec i from
      funext fun _ ↦ hdecomp_vec _ _]
    refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ (hi i p).smul_const _, ?_⟩
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hi i p).smul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _
  refine ⟨fun p₀ ↦ ?_, ?_, fun {B} hB ↦ ?_⟩
  · have hK0_c : ContinuousOn (fun x ↦ K p₀ x (ρ₀ x) (ν₀ x)) (levelSet d 0) :=
      hK.comp_continuousOn (continuousOn_const.prodMk (continuousOn_id.prodMk (hρ₀_c.prodMk hν₀_c)))
    obtain ⟨M_surf, hMs⟩ := hd_comp.exists_bound_of_continuousOn hK0_c
    have hsurf_int (i : Fin 3) :
        IntegrableOn (fun x ↦ K p₀ x (ρ₀ x) (ν₀ x) i) (levelSet d 0) μHE[2] :=
      (integrableOn_const hH_fin.ne (C := max M_surf 0)).mono'
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp_continuousOn
          hK0_c).aestronglyMeasurable hd_comp.isClosed.measurableSet)
        ((ae_restrict_mem hd_comp.isClosed.measurableSet).mono fun x hx ↦
          (PiLp.norm_apply_le (K p₀ x (ρ₀ x) (ν₀ x)) i).trans ((hMs x hx).trans (le_max_left _ _)))
    rw [show surfaceTensionConst • (∫ x in levelSet d 0, K p₀ x (ρ₀ x) (ν₀ x) ∂μHE[2]) =
        ∑ i : Fin 3, (surfaceTensionConst * ∫ x in levelSet d 0, K p₀ x (ρ₀ x) (ν₀ x) i ∂μHE[2]) •
          stdBasisVec i by
      rw [show (fun x ↦ K p₀ x (ρ₀ x) (ν₀ x)) = fun x ↦ ∑ i : Fin 3,
          (K p₀ x (ρ₀ x) (ν₀ x) i) • stdBasisVec i from funext fun _ ↦ e3_eq_sum_stdBasisVec _,
        integral_finsetSum Finset.univ fun i _ ↦ (hsurf_int i).smul_const _, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_smul_const, smul_smul]]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦ ((hcoord i).1 p₀).smul_const _).congr'
      ((tendsto_fst.eventually hint_ev).mono fun q hq ↦ ((hvec_int (fun i ↦ (hq i).1) q.2).2).symm)
  · filter_upwards [hint_ev] with ε hε
    refine ⟨fun p ↦ (hvec_int (fun i ↦ (hε i).1) p).1, ?_⟩
    rw [show (fun p : P ↦ ∫ x in openTube d δ, glEnergyDensity ε (φ ε) x • K p x (ρ ε x) (ν ε x)) =
        fun p ↦ ∑ i : Fin 3, (∫ x in openTube d δ, glEnergyDensity ε (φ ε) x *
          K p x (ρ ε x) (ν ε x) i) • stdBasisVec i from
      funext fun p ↦ (hvec_int (fun i ↦ (hε i).1) p).2]
    exact continuous_finsetSum Finset.univ fun i _ ↦ ((hε i).2).smul continuous_const
  · choose M hM0 hM using fun i : Fin 3 ↦ (hcoord i).2.2 hB
    refine ⟨∑ i : Fin 3, M i, Finset.sum_nonneg fun i _ ↦ hM0 i, ?_⟩
    filter_upwards [hint_ev, Filter.eventually_all.mpr hM] with ε hε hMε p hp
    rw [(hvec_int (fun i ↦ (hε i).1) p).2]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs]; exact hMε i p hp)

end GlEnergyParamHelpers

section CortexParamLimits

variable {dC : E3 → ℝ} {δC : ℝ} (hδC : 0 < δC) (hdC_cont : Continuous dC)
  (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC)) (hdC_eik : IsEikonalOn dC (openTube dC δC))
  (hdC_comp : IsCompact (levelSet dC 0)) {c : E3 → E3 → ℝ → E3 → ℝ}
  (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2)) {p_g : ℝ → ℝ}
  (hp_g_meas : Measurable p_g) (hp_g_int : Integrable p_g) {ψ ρa rem_g : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
  (hg_decomp : ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
    glEnergyDensity ε (ψ ε) x = ε⁻¹ * optimalProfileDeriv (dC x / ε) ^ 2 + rem_g ε x)
  (hrem_g_cont : ∀ᶠ ε in N0, ContinuousOn (rem_g ε) (openTube dC δC))
  (hrem_g_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
    |rem_g ε x| ≤ C₁ * |p_g (dC x / ε)| + C₂ * ε)
  (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
  (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
  (hρa_lim : ∀ x ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x) (𝓝 (ρa₀ x)))
  (hν_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
  (hν_lim : ∀ x ∈ levelSet dC 0,
    Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x) (𝓝 (gradient dC x)))

include hδC hdC_cont hdC_C2 hdC_eik hdC_comp hc hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd
  hρa_cont hρa_bdd hρa_lim hν_cont hν_lim

/-- **Parameter-dependent convergence and $(C^0)'$ boundedness of `couplingIntCortex`**. -/
theorem tendsto_couplingIntCortex_joint :
    (∀ y₀ : E3, Tendsto
      (fun q : ℝ × E3 ↦ couplingIntCortex (openTube dC δC) q.1 c (ψ q.1) (ρa q.1) q.2)
      (N0 ×ˢ 𝓝 y₀) (𝓝 (surfaceTensionConst * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y₀))) ∧
    (∀ᶠ ε in N0, Continuous (couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε))) ∧
    (∀ {B : Set E3}, Bornology.IsBounded B → ∃ M ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ B,
      |couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε) y| ≤ M) := by
  have hK : Continuous (fun q : E3 × E3 × ℝ × E3 ↦ c q.2.1 q.1 q.2.2.1 q.2.2.2) :=
    hc.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd)))
  obtain ⟨hlim, hcont, hbdd⟩ := tendsto_glEnergy_param_tube hδC hdC_cont hdC_C2 hdC_eik hdC_comp
    hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd hρa_cont hρa_bdd hρa_lim hν_cont
    (fun ε x ↦ norm_pfUnitNormal_le_one (ψ ε) x) hν_lim (K := fun y x r ν ↦ c x y r ν) hK
  refine ⟨fun y₀ ↦ by simpa only [couplingIntCortex_def, sharpCouplingIntCortex_def] using hlim y₀,
    hcont.mono fun ε hcε ↦ ?_, fun hB ↦ let ⟨M, hM0, hM⟩ := hbdd hB
      ⟨M, hM0, hM.mono fun ε hε y hy ↦ by simpa only [couplingIntCortex_def] using hε y hy⟩⟩
  rw [show couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε) = fun p ↦
      ∫ x in openTube dC δC, glEnergyDensity ε (ψ ε) x * c x p (ρa ε x) (pfUnitNormal (ψ ε) x)
      from funext (couplingIntCortex_def _ _ _ _ _)]
  exact hcε.2

/-- Fixed-point concentration limit and membrane-tube uniform bound for `couplingIntCortex`. -/
theorem tendsto_couplingIntCortex_tube {dM : E3 → ℝ} {δM : ℝ} (hdM_cont : Continuous dM)
    (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM)) (hdM_eik : IsEikonalOn dM (openTube dM δM))
    (hdM_comp : IsCompact (levelSet dM 0)) :
    (∀ y₀ : E3, Tendsto (fun ε ↦ couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε) y₀) N0
      (𝓝 (surfaceTensionConst * sharpCouplingIntCortex (levelSet dC 0) c dC ρa₀ y₀))) ∧
    (∃ M ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
      |couplingIntCortex (openTube dC δC) ε c (ψ ε) (ρa ε) y| ≤ M) := by
  obtain ⟨hjoint, -, hbdd⟩ := tendsto_couplingIntCortex_joint hδC hdC_cont hdC_C2 hdC_eik hdC_comp
    hc hp_g_meas hp_g_int hg_decomp hrem_g_cont hrem_g_bdd hρa_cont hρa_bdd hρa_lim hν_cont hν_lim
  exact ⟨fun y₀ ↦ (hjoint y₀).comp (tendsto_id.prodMk tendsto_const_nhds),
    hbdd (isBounded_openTube hdM_cont hdM_C2 hdM_eik hdM_comp)⟩

end CortexParamLimits

section MembrParamLimits

variable {dM dC : E3 → ℝ} {δM δC : ℝ} (hδM : 0 < δM)
  (hdM_cont : Continuous dM) (hdM_C2 : ContDiffOn ℝ 2 dM (openTube dM δM))
  (hdM_eik : IsEikonalOn dM (openTube dM δM)) (hdM_comp : IsCompact (levelSet dM 0))
  (hdC_cont : Continuous dC) (hdC_C2 : ContDiffOn ℝ 2 dC (openTube dC δC))
  (hdC_eik : IsEikonalOn dC (openTube dC δC)) (hdC_comp : IsCompact (levelSet dC 0))
  {p_gM : ℝ → ℝ} (hp_gM_meas : Measurable p_gM) (hp_gM_int : Integrable p_gM)
  {φ ψ ρa rem_gM : ℝ → E3 → ℝ} {ρa₀ : E3 → ℝ}
  (hgM_decomp : ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
    glEnergyDensity ε (φ ε) y = ε⁻¹ * optimalProfileDeriv (dM y / ε) ^ 2 + rem_gM ε y)
  (hrem_gM_cont : ∀ᶠ ε in N0, ContinuousOn (rem_gM ε) (openTube dM δM))
  (hrem_gM_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ y ∈ openTube dM δM,
    |rem_gM ε y| ≤ C₁ * |p_gM (dM y / ε)| + C₂ * ε)
  (hρa_cont : ∀ᶠ ε in N0, ContinuousOn (ρa ε) (openTube dC δC))
  (hρa_bdd : ∃ R_ρ ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |ρa ε x| ≤ R_ρ)
  (hρa_lim : ∀ x₀ ∈ levelSet dC 0,
    Tendsto (fun q : ℝ × E3 ↦ ρa q.1 q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (ρa₀ x₀)))
  (hν_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (ψ ε)) (openTube dC δC))
  (hν_lim : ∀ x₀ ∈ levelSet dC 0,
    Tendsto (fun q : ℝ × E3 ↦ pfUnitNormal (ψ q.1) q.2) (N0 ×ˢ 𝓝 x₀) (𝓝 (gradient dC x₀)))

include hδM hdM_cont hdM_C2 hdM_eik hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int
  hgM_decomp hrem_gM_cont hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hν_cont hν_lim

/-- Joint parameter-dependent concentration limit for membrane scalar integrals. -/
theorem tendsto_membr_param_scalar {Φ : E3 → E3 → ℝ → E3 → ℝ}
    (hΦ : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦ ∫ y in openTube dM δM,
        glEnergyDensity q.1 (φ q.1) y * Φ q.2 y (ρa q.1 q.2) (pfUnitNormal (ψ q.1) q.2))
      (N0 ×ˢ 𝓝 x₀)
      (𝓝 (surfaceTensionConst * ∫ y in levelSet dM 0, Φ x₀ y (ρa₀ x₀) (gradient dC x₀) ∂μHE[2]))) ∧
    (∀ᶠ ε in N0, (∀ x : E3, IntegrableOn (fun y ↦
        glEnergyDensity ε (φ ε) y * Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)) (openTube dM δM)) ∧
      ContinuousOn (fun x ↦ ∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y * Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)) (openTube dC δC)) ∧
    (∃ M ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, |∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y * Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)| ≤ M) := by
  let K : (E3 × ℝ × E3) → E3 → ℝ → E3 → ℝ := fun p y _ _ ↦ Φ p.1 y p.2.1 p.2.2
  have hK : Continuous (fun q : (E3 × ℝ × E3) × E3 × ℝ × E3 ↦ K q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    hΦ.comp (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk
      (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)))
  obtain ⟨hlim, hcont, hbdd⟩ := tendsto_glEnergy_param_tube hδM hdM_cont hdM_C2 hdM_eik hdM_comp
    hp_gM_meas hp_gM_int hgM_decomp hrem_gM_cont hrem_gM_bdd
    (Eventually.of_forall fun _ ↦ continuousOn_const (c := (0 : ℝ)))
    ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩ (fun _ _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ continuousOn_const (c := (0 : E3))) (fun _ _ ↦ by simp)
    (fun _ _ ↦ tendsto_const_nhds) (K := K) hK
  obtain ⟨R_ρ, _, hρ_le⟩ := hρa_bdd
  obtain ⟨M, hM0, hM⟩ := hbdd ((isBounded_openTube hdC_cont hdC_C2 hdC_eik hdC_comp).prod
    ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R_ρ)).prod
      (Metric.isBounded_closedBall (x := (0 : E3)) (r := 1))))
  refine ⟨fun x₀ hx₀ ↦ by simpa only [Function.comp_def, K] using
      (hlim (x₀, ρa₀ x₀, gradient dC x₀)).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds
        ((hρa_lim x₀ hx₀).prodMk_nhds (hν_lim x₀ hx₀)))),
    by filter_upwards [hcont, hρa_cont, hν_cont] with ε ⟨hi, hcε⟩ hρc hνc
       exact ⟨fun x ↦ hi (x, ρa ε x, pfUnitNormal (ψ ε) x),
         hcε.comp_continuousOn (continuousOn_id.prodMk (hρc.prodMk hνc))⟩,
    ⟨M, hM0, by filter_upwards [hM, hρ_le] with ε hMε hρx x hx
                exact hMε (x, ρa ε x, pfUnitNormal (ψ ε) x) ⟨hx,
                  ⟨by simpa [Real.dist_0_eq_abs] using hρx x hx,
                   by simpa [dist_zero_right] using norm_pfUnitNormal_le_one (ψ ε) x⟩⟩⟩⟩

/-- Joint parameter-dependent concentration limit for membrane vector integrals. -/
theorem tendsto_membr_param_vec {Φ : E3 → E3 → ℝ → E3 → E3}
    (hΦ : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∀ x₀ ∈ levelSet dC 0, Tendsto (fun q : ℝ × E3 ↦ ∫ y in openTube dM δM,
        glEnergyDensity q.1 (φ q.1) y • Φ q.2 y (ρa q.1 q.2) (pfUnitNormal (ψ q.1) q.2))
      (N0 ×ˢ 𝓝 x₀)
      (𝓝 (surfaceTensionConst • ∫ y in levelSet dM 0, Φ x₀ y (ρa₀ x₀) (gradient dC x₀) ∂μHE[2]))) ∧
    (∀ᶠ ε in N0, (∀ x : E3, IntegrableOn (fun y ↦
        glEnergyDensity ε (φ ε) y • Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)) (openTube dM δM)) ∧
      ContinuousOn (fun x ↦ ∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y • Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)) (openTube dC δC)) ∧
    (∃ M ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC, ‖∫ y in openTube dM δM,
        glEnergyDensity ε (φ ε) y • Φ x y (ρa ε x) (pfUnitNormal (ψ ε) x)‖ ≤ M) := by
  let K : (E3 × ℝ × E3) → E3 → ℝ → E3 → E3 := fun p y _ _ ↦ Φ p.1 y p.2.1 p.2.2
  have hK : Continuous (fun q : (E3 × ℝ × E3) × E3 × ℝ × E3 ↦ K q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    hΦ.comp (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk
      (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd)))
  obtain ⟨hlim, hcont, hbdd⟩ := tendsto_glEnergy_param_vec_tube hδM hdM_cont hdM_C2 hdM_eik hdM_comp
    hp_gM_meas hp_gM_int hgM_decomp hrem_gM_cont hrem_gM_bdd
    (Eventually.of_forall fun _ ↦ continuousOn_const (c := (0 : ℝ)))
    ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩ (fun _ _ ↦ tendsto_const_nhds)
    (Eventually.of_forall fun _ ↦ continuousOn_const (c := (0 : E3))) (fun _ _ ↦ by simp)
    (fun _ _ ↦ tendsto_const_nhds) (K := K) hK
  obtain ⟨R_ρ, _, hρ_le⟩ := hρa_bdd
  obtain ⟨M, hM0, hM⟩ := hbdd ((isBounded_openTube hdC_cont hdC_C2 hdC_eik hdC_comp).prod
    ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R_ρ)).prod
      (Metric.isBounded_closedBall (x := (0 : E3)) (r := 1))))
  refine ⟨fun x₀ hx₀ ↦ by simpa only [Function.comp_def, K] using
      (hlim (x₀, ρa₀ x₀, gradient dC x₀)).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds
        ((hρa_lim x₀ hx₀).prodMk_nhds (hν_lim x₀ hx₀)))),
    by filter_upwards [hcont, hρa_cont, hν_cont] with ε ⟨hi, hcε⟩ hρc hνc
       exact ⟨fun x ↦ hi (x, ρa ε x, pfUnitNormal (ψ ε) x),
         hcε.comp_continuousOn (continuousOn_id.prodMk (hρc.prodMk hνc))⟩,
    ⟨M, hM0, by filter_upwards [hM, hρ_le] with ε hMε hρx x hx
                exact hMε (x, ρa ε x, pfUnitNormal (ψ ε) x) ⟨hx,
                  ⟨by simpa [Real.dist_0_eq_abs] using hρx x hx,
                   by simpa [dist_zero_right] using norm_pfUnitNormal_le_one (ψ ε) x⟩⟩⟩⟩

/-- **Parameter-dependent convergence and $(C^0)'$ boundedness of `couplingIntMembr`**:
for $x_0 \in \{d_C = 0\}$, `couplingIntMembr (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x` converges
along `𝓝[>] 0 ×ˢ 𝓝 x₀` to `surfaceTensionConst * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x₀`,
and is continuous and uniformly bounded on `openTube dC δC`. -/
theorem tendsto_couplingIntMembr_joint {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∀ x₀ ∈ levelSet dC 0, Tendsto
      (fun q : ℝ × E3 ↦ couplingIntMembr (openTube dM δM) q.1 c (φ q.1) (ψ q.1) (ρa q.1) q.2)
      (N0 ×ˢ 𝓝 x₀)
      (𝓝 (surfaceTensionConst * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x₀))) ∧
    (∀ᶠ ε in N0, ContinuousOn (couplingIntMembr (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε))
      (openTube dC δC)) ∧
    (∃ M ≥ 0, ∀ᶠ ε in N0, ∀ x ∈ openTube dC δC,
      |couplingIntMembr (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x| ≤ M) := by
  obtain ⟨hlim, hcont, M, hM0, hM⟩ := tendsto_membr_param_scalar hδM hdM_cont hdM_C2 hdM_eik
    hdM_comp hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hgM_decomp hrem_gM_cont
    hrem_gM_bdd hρa_cont hρa_bdd hρa_lim hν_cont hν_lim hc
  exact ⟨fun x₀ hx₀ ↦ by
      simpa only [couplingIntMembr_def, sharpCouplingIntMembr_def] using hlim x₀ hx₀,
    hcont.mono fun ε ⟨_, hcε⟩ ↦ hcε.congr fun x _ ↦
      (couplingIntMembr_def _ ε c (φ ε) (ψ ε) (ρa ε) x).symm,
    ⟨M, hM0, hM.mono fun ε hε x hx ↦ by simpa only [couplingIntMembr_def] using hε x hx⟩⟩

/-- Fixed-point concentration limit for `couplingIntMembr` at `x₀ ∈ levelSet dC 0`. -/
theorem tendsto_couplingIntMembr_tube {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : Continuous (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    ∀ x₀ ∈ levelSet dC 0,
      Tendsto (fun ε ↦ couplingIntMembr (openTube dM δM) ε c (φ ε) (ψ ε) (ρa ε) x₀) N0
        (𝓝 (surfaceTensionConst * sharpCouplingIntMembr (levelSet dM 0) c dC ρa₀ x₀)) := by
  obtain ⟨hjoint, -, -⟩ := tendsto_couplingIntMembr_joint hδM hdM_cont hdM_C2 hdM_eik hdM_comp
    hdC_cont hdC_C2 hdC_eik hdC_comp hp_gM_meas hp_gM_int hgM_decomp hrem_gM_cont hrem_gM_bdd
    hρa_cont hρa_bdd hρa_lim hν_cont hν_lim hc
  exact fun x₀ hx₀ ↦ (hjoint x₀ hx₀).comp (tendsto_id.prodMk tendsto_const_nhds)

end MembrParamLimits

/-- **Erratum witness (L7884–7914): $(C^0)'$ boundedness versus $(L^2(\Omega))'$ blow-up** of the
optimal-profile Ginzburg–Landau concentration functional on `Metric.sphere 0 1 ⊆ Metric.ball 0 2`:
its $L^1 / (C^0)'$ norm converges to $Z\,\mathcal{H}^2(S^2)$, whereas its $(L^2(B(0,2)))'$ operator
norm is unbounded as $\varepsilon \to 0^+$. -/
theorem erratum_coupling_banachSteinhaus_l2_unbounded :
    Tendsto (fun ε ↦ ∫ x in Metric.ball (0 : E3) 2,
        |ε⁻¹ * optimalProfileDeriv (sphereSignedDist 1 x / ε) ^ 2|)
      N0 (𝓝 (surfaceTensionConst * (μHE[2] (Metric.sphere (0 : E3) 1)).toReal)) ∧
    ∀ B : ℝ, ∃ ε > 0, ∃ g : E3 → ℝ, Continuous g ∧ g ≠ 0 ∧
      Function.support g ⊆ openTube (sphereSignedDist 1) (1 / 2) ∧
      B * Real.sqrt (∫ x in Metric.ball (0 : E3) 2, g x ^ 2) <
        |∫ x in Metric.ball (0 : E3) 2,
          ε⁻¹ * optimalProfileDeriv (sphereSignedDist 1 x / ε) ^ 2 * g x| := by
  let d : E3 → ℝ := sphereSignedDist 1
  have hne0 : ∀ x ∈ openTube d (1 / 2), x ≠ 0 := fun x hx h0 ↦ by
    rw [mem_openTube_iff] at hx; dsimp only [d] at hx
    rw [sphereSignedDist_apply, h0, norm_zero] at hx; norm_num at hx
  have hsub : openTube d (1 / 2) ⊆ Metric.ball (0 : E3) 2 := fun x hx ↦ by
    rw [mem_openTube_iff] at hx; dsimp only [d] at hx; rw [sphereSignedDist_apply] at hx
    rw [Metric.mem_ball, dist_zero_right]; linarith [(abs_lt.mp hx).2]
  have hC2 : ContDiffOn ℝ 2 d (openTube d (1 / 2)) := fun x hx ↦
    (((contDiffAt_norm ℝ (hne0 x hx)).sub contDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (sphereSignedDist_apply 1 y).symm)).contDiffWithinAt
  have heik : IsEikonalOn d (openTube d (1 / 2)) := (isEikonalOn_sphereSignedDist 1).mono hne0
  have hlev : levelSet d 0 = Metric.sphere (0 : E3) 1 := by
    ext x; rw [mem_levelSet_iff, Metric.mem_sphere, dist_zero_right]; dsimp only [d]
    rw [sphereSignedDist_apply]; exact sub_eq_zero
  have hcomp : IsCompact (levelSet d 0) := hlev ▸ isCompact_sphere (0 : E3) 1
  obtain ⟨C_dec, hC_dec, hdec1⟩ := optimalProfileDeriv_sq_mul_decay 1
  refine ⟨?_, fun B ↦ ?_⟩
  · have hl1 := tendsto_concentration_l1_norm (p := fun z : ℝ ↦ optimalProfileDeriv z ^ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) Metric.isOpen_ball.measurableSet
      MeasureTheory.measure_ball_lt_top hsub (continuous_sphereSignedDist 1) hC2 heik hcomp
      ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).measurable
      integrable_optimalProfileDeriv_sq ⟨C_dec, hC_dec, 1, zero_lt_one,
        fun s hs t hst ↦ by simpa [Real.rpow_one] using hdec1 s hs t hst⟩
    rw [show (∫ s : ℝ, |optimalProfileDeriv s ^ 2|) = surfaceTensionConst from
      surfaceTensionConst_def ▸ integral_congr_ae (Eventually.of_forall fun s ↦
        abs_of_nonneg (sq_nonneg _)), hlev] at hl1
    refine hl1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    rw [← integral_const_mul]; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun x _ ↦ ?_
    dsimp only [d]; rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  · obtain ⟨ε, hε, g, hg_cont, hg_ne, hg_supp, hblow⟩ := concentration_l2_dual_unbounded B
    refine ⟨ε, hε, g, hg_cont, hg_ne, hg_supp, ?_⟩
    rwa [show (∫ x in Metric.ball (0 : E3) 2,
          ε⁻¹ * optimalProfileDeriv (sphereSignedDist 1 x / ε) ^ 2 * g x) =
        ε⁻¹ * ∫ x in Metric.ball (0 : E3) 2,
          optimalProfileDeriv (sphereSignedDist 1 x / ε) ^ 2 * g x by
      simpa only [mul_assoc] using integral_const_mul ε⁻¹
        (fun x ↦ optimalProfileDeriv (sphereSignedDist 1 x / ε) ^ 2 * g x)]

end InnerCouplingLimits

/-! ### 3. Differentiation under surface integrals and normal-gradient chain rule -/

section SurfaceIntegralCalculus

private lemma hasFDerivAt_innerSL_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  convert hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt using 1; ext v; rfl

private lemma fderiv_eq_inner_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (v : E3) : fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  rw [(hasFDerivAt_innerSL_gradient hf).fderiv]; rfl

/-- Differentiability of the gradient of a $C^2$ scalar function. -/
theorem differentiableAt_gradient_of_contDiffAt_two {φ : E3 → ℝ} {x : E3}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

/-- Chain-rule gradient identity for $z \mapsto \Phi(z, y, \rho_{a,0}(z), \nabla d_C(z))$. -/
theorem sharp_composite_gradient_eq {Φ : E3 → E3 → ℝ → E3 → ℝ} {dC ρa₀ : E3 → ℝ}
    {z y : E3} (hdC : ContDiffAt ℝ 2 dC z) (hρa : DifferentiableAt ℝ ρa₀ z)
    (hΦ : DifferentiableAt ℝ (fun p : E3 × ℝ × E3 ↦ Φ p.1 y p.2.1 p.2.2)
      (z, ρa₀ z, gradient dC z)) :
    DifferentiableAt ℝ (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) z ∧
    gradient (fun w ↦ Φ w y (ρa₀ w) (gradient dC w)) z =
      gradient (fun w ↦ Φ w y (ρa₀ z) (gradient dC z)) z +
        deriv (fun r ↦ Φ z y r (gradient dC z)) (ρa₀ z) • gradient ρa₀ z +
        matVecMul (euclideanHessian dC z) (gradient (fun ν ↦ Φ z y (ρa₀ z) ν) (gradient dC z)) := by
  set F : E3 × ℝ × E3 → ℝ := fun p ↦ Φ p.1 y p.2.1 p.2.2
  set p₀ : E3 × ℝ × E3 := (z, ρa₀ z, gradient dC z)
  have hgd := differentiableAt_gradient_of_contDiffAt_two hdC
  have hcomp := hΦ.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk
    (hρa.hasFDerivAt.prodMk hgd.hasFDerivAt) : HasFDerivAt (fun w : E3 ↦ (w, ρa₀ w, gradient dC w))
      ((ContinuousLinearMap.id ℝ E3).prod ((fderiv ℝ ρa₀ z).prod (fderiv ℝ (gradient dC) z))) z)
  have hz_fd := hΦ.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk
    ((hasFDerivAt_const (ρa₀ z) z).prodMk (hasFDerivAt_const (gradient dC z) z)) :
    HasFDerivAt (fun w : E3 ↦ (w, ρa₀ z, gradient dC z))
      ((ContinuousLinearMap.id ℝ E3).prod ((0 : E3 →L[ℝ] ℝ).prod (0 : E3 →L[ℝ] E3))) z)
  have hr_fd := hΦ.hasFDerivAt.comp (ρa₀ z) ((hasFDerivAt_const z (ρa₀ z)).prodMk
    ((hasFDerivAt_id (ρa₀ z)).prodMk (hasFDerivAt_const (gradient dC z) (ρa₀ z))) :
    HasFDerivAt (fun r : ℝ ↦ (z, r, gradient dC z))
      ((0 : ℝ →L[ℝ] E3).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E3))) (ρa₀ z))
  have hν_fd := hΦ.hasFDerivAt.comp (gradient dC z) ((hasFDerivAt_const z _).prodMk
    ((hasFDerivAt_const (ρa₀ z) _).prodMk (hasFDerivAt_id (gradient dC z))) :
    HasFDerivAt (fun ν : E3 ↦ (z, ρa₀ z, ν))
      ((0 : E3 →L[ℝ] E3).prod ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)))
      (gradient dC z))
  refine ⟨hcomp.differentiableAt, ext_inner_right ℝ fun v ↦ ?_⟩
  have hfg : (F ∘ fun w ↦ (id w, ρa₀ w, gradient dC w)) = fun w ↦ Φ w y (ρa₀ w) (gradient dC w) :=
    rfl
  rw [← hfg, ← fderiv_eq_inner_gradient hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderiv_eq_inner_gradient hρa,
    fderiv_gradient_eq_matVecMul_euclideanHessian hgd]
  have hz_in : fderiv ℝ F p₀ (v, 0, 0) =
      ⟪gradient (fun w ↦ Φ w y (ρa₀ z) (gradient dC z)) z, v⟫ := by
    have h1 : (F ∘ fun w ↦ (id w, ρa₀ z, gradient dC z)) = fun w ↦ Φ w y (ρa₀ z) (gradient dC z) :=
      rfl
    rw [← h1, ← fderiv_eq_inner_gradient hz_fd.differentiableAt, hz_fd.fderiv]; rfl
  have hν_in (u : E3) : fderiv ℝ F p₀ (0, 0, u) =
      ⟪gradient (fun ν ↦ Φ z y (ρa₀ z) ν) (gradient dC z), u⟫ := by
    have h1 : (F ∘ fun ν ↦ (z, ρa₀ z, ν)) = fun ν ↦ Φ z y (ρa₀ z) ν := rfl
    rw [← h1, ← fderiv_eq_inner_gradient hν_fd.differentiableAt, hν_fd.fderiv]; rfl
  have hr_eq : fderiv ℝ F p₀ (0, 1, 0) = deriv (fun r ↦ Φ z y r (gradient dC z)) (ρa₀ z) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, F] using hr_fd.hasDerivAt.deriv.symm
  rw [show (v, ⟪gradient ρa₀ z, v⟫, matVecMul (euclideanHessian dC z) v) =
      (v, (0 : ℝ), (0 : E3)) + ⟪gradient ρa₀ z, v⟫ • ((0 : E3), (1 : ℝ), (0 : E3)) +
        ((0 : E3), (0 : ℝ), matVecMul (euclideanHessian dC z) v) from by ext <;> simp,
    map_add, map_add, map_smul, smul_eq_mul, hz_in, hr_eq, hν_in, inner_add_left, inner_add_left,
    real_inner_smul_left, inner_matVecMul_of_isSymm (euclideanHessian_isSymm hdC)]; ring

private lemma hasGradientAt_surfaceIntegral_of_dominated {S V : Set E3} {y₀ : E3}
    (hV : V ∈ 𝓝 y₀) {F : E3 → E3 → ℝ} {bound : E3 → ℝ}
    (hF_meas : ∀ y ∈ V, AEStronglyMeasurable (F y) ((μHE[2] : Measure E3).restrict S))
    (hF_int : IntegrableOn (F y₀) S μHE[2])
    (hg_meas : AEStronglyMeasurable (fun x ↦ gradient (fun w ↦ F w x) y₀)
      ((μHE[2] : Measure E3).restrict S)) (hbound : IntegrableOn bound S μHE[2])
    (hdiff : ∀ᵐ x ∂(μHE[2] : Measure E3).restrict S, ∀ y ∈ V,
      DifferentiableAt ℝ (fun w ↦ F w x) y ∧ ‖gradient (fun w ↦ F w x) y‖ ≤ bound x) :
    HasGradientAt (fun y ↦ ∫ x in S, F y x ∂μHE[2])
      (∫ x in S, gradient (fun w ↦ F w x) y₀ ∂μHE[2]) y₀ := by
  let D : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E3).toLinearIsometry.toContinuousLinearMap
  have hg_int : IntegrableOn (fun x ↦ gradient (fun w ↦ F w x) y₀) S μHE[2] :=
    hbound.mono' hg_meas (hdiff.mono fun x hx ↦ (hx y₀ (mem_of_mem_nhds hV)).2)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := V) (F := F)
    (F' := fun y x ↦ D (gradient (fun w ↦ F w x) y)) hV (Filter.eventually_of_mem hV hF_meas)
    hF_int (D.continuous.comp_aestronglyMeasurable hg_meas)
    (hdiff.mono fun x hx y hy ↦ by
      change ‖(InnerProductSpace.toDual ℝ E3) (gradient (fun w ↦ F w x) y)‖ ≤ bound x
      rw [LinearIsometryEquiv.norm_map]; exact (hx y hy).2)
    hbound (hdiff.mono fun x hx y hy ↦ hasGradientAt_iff_hasFDerivAt.mp (hx y hy).1.hasGradientAt)
  exact hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv (D.integral_comp_comm hg_int))

/-- Differentiation under $\mathcal{H}^2$ integrals over compact sets. -/
theorem hasGradientAt_surfaceIntegral_compact {G U : Set E3} (hG_comp : IsCompact G)
    (hG_fin : μHE[2] G < ⊤) (hU : IsOpen U) {x₀ : E3} (hx₀ : x₀ ∈ U) {F : E3 → E3 → ℝ}
    (hF_cont : ContinuousOn (fun p : E3 × E3 ↦ F p.1 p.2) (U ×ˢ G))
    (hF_diff : ∀ y ∈ G, ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ F w y) z)
    (hg_cont : ContinuousOn (fun p : E3 × E3 ↦ gradient (fun w ↦ F w p.2) p.1) (U ×ˢ G)) :
    HasGradientAt (fun z ↦ ∫ y in G, F z y ∂μHE[2])
      (∫ y in G, gradient (fun w ↦ F w y) x₀ ∂μHE[2]) x₀ := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  have hG_meas := hG_comp.isClosed.measurableSet
  have hprod_sub : Metric.closedBall x₀ r ×ˢ G ⊆ U ×ˢ G := Set.prod_mono_left hr_sub
  obtain ⟨M_F, hMF⟩ := ((isCompact_closedBall x₀ r).prod hG_comp).exists_bound_of_continuousOn
    (hF_cont.mono hprod_sub)
  obtain ⟨M_g, hMg⟩ := ((isCompact_closedBall x₀ r).prod hG_comp).exists_bound_of_continuousOn
    (hg_cont.mono hprod_sub)
  have hx₀_cb : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr.le
  have hF_z_c (z : E3) (hz : z ∈ Metric.closedBall x₀ r) : ContinuousOn (F z) G :=
    (hF_cont.mono hprod_sub).comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hz, hy⟩
  have hg_x0_c : ContinuousOn (fun y ↦ gradient (fun w ↦ F w y) x₀) G :=
    (hg_cont.mono hprod_sub).comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨hx₀_cb, hy⟩
  exact hasGradientAt_surfaceIntegral_of_dominated (Metric.closedBall_mem_nhds x₀ hr)
    (fun z hz ↦ (hF_z_c z hz).aestronglyMeasurable hG_meas)
    ((integrableOn_const hG_fin.ne (C := max M_F 0)).mono'
      ((hF_z_c x₀ hx₀_cb).aestronglyMeasurable hG_meas)
      ((ae_restrict_mem hG_meas).mono fun y hy ↦
        (hMF (x₀, y) ⟨hx₀_cb, hy⟩).trans (le_max_left _ _)))
    (hg_x0_c.aestronglyMeasurable hG_meas) (integrableOn_const hG_fin.ne (C := max M_g 0))
    ((ae_restrict_mem hG_meas).mono fun y hy z hz ↦
      ⟨hF_diff y hy z (hr_sub hz), (hMg (z, y) ⟨hz, hy⟩).trans (le_max_left _ _)⟩)

/-- **Differentiation under $\mathcal{H}^2$ surface integrals for `sharpCouplingIntCortex`**:
if $y \mapsto c(x, y, \rho_{a,0}(x), \nabla d_C(x))$ is differentiable on an open neighborhood $U$
of $y_0$ for $x \in S$ with integrable dominating bound on $S$, then
$\nabla(C_\Sigma^0)(y_0) = \int_S \nabla_y c(x, y_0, \rho_{a,0}(x), \nabla d_C(x))\,d\mathcal{H}^2$.
-/
theorem gradient_sharpCouplingIntCortex_eq {S U : Set E3} (hS : MeasurableSet S) (hU : IsOpen U)
    {y₀ : E3} (hy₀ : y₀ ∈ U) {c : E3 → E3 → ℝ → E3 → ℝ} {dC ρa₀ bound : E3 → ℝ}
    (hc_meas : ∀ y ∈ U, AEStronglyMeasurable
      (fun x ↦ c x y (ρa₀ x) (gradient dC x)) ((μHE[2] : Measure E3).restrict S))
    (hc_int : IntegrableOn (fun x ↦ c x y₀ (ρa₀ x) (gradient dC x)) S μHE[2])
    (hg_meas : AEStronglyMeasurable (fun x ↦ gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y₀)
      ((μHE[2] : Measure E3).restrict S)) (hbound : IntegrableOn bound S μHE[2])
    (hdiff : ∀ x ∈ S, ∀ y ∈ U, DifferentiableAt ℝ (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y ∧
      ‖gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y‖ ≤ bound x) :
    gradient (sharpCouplingIntCortex S c dC ρa₀) y₀ =
      ∫ x in S, gradient (fun w ↦ c x w (ρa₀ x) (gradient dC x)) y₀ ∂μHE[2] := by
  rw [show sharpCouplingIntCortex S c dC ρa₀ =
      fun y ↦ ∫ x in S, c x y (ρa₀ x) (gradient dC x) ∂μHE[2] from
      funext (sharpCouplingIntCortex_def S c dC ρa₀)]
  exact (hasGradientAt_surfaceIntegral_of_dominated (hU.mem_nhds hy₀) hc_meas hc_int hg_meas
    hbound ((ae_restrict_mem hS).mono hdiff)).gradient

/-- **Normal-gradient chain-rule cancellation for `sharpCouplingIntMembr`**:
on an open $C^2$ eikonal set $U$ containing $x_0$ where $\langle\nabla\rho_{a,0}(x_0),
\nabla d_C(x_0)\rangle = 0$ and $(z, r, \nu) \mapsto c(z, y, r, \nu)$ has bounded Fréchet
derivatives over $y \in G$ ($\mathcal{H}^2(G) < \infty$), both the species-gradient and the
eikonal-Hessian (`matVecMul_euclideanHessian_gradient_eq_zero`) chain-rule contributions vanish in
the normal direction $\nabla d_C(x_0)$. -/
theorem inner_gradient_sharpCouplingIntMembr_normal_eq {G U : Set E3} (hG_meas : MeasurableSet G)
    (hG_fin : μHE[2] G < ⊤) (hU : IsOpen U) {x₀ : E3} (hx₀ : x₀ ∈ U) {dC ρa₀ : E3 → ℝ}
    (hdC_C2 : ContDiffOn ℝ 2 dC U) (hdC_eik : IsEikonalOn dC U) (hρa_C1 : ContDiffOn ℝ 1 ρa₀ U)
    (horth : ⟪gradient ρa₀ x₀, gradient dC x₀⟫ = 0) {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc_meas : ∀ z ∈ U, AEStronglyMeasurable
      (fun y ↦ c z y (ρa₀ z) (gradient dC z)) ((μHE[2] : Measure E3).restrict G))
    (hc_int : IntegrableOn (fun y ↦ c x₀ y (ρa₀ x₀) (gradient dC x₀)) G μHE[2])
    (hg_meas : AEStronglyMeasurable (fun y ↦ gradient (fun w ↦ c w y (ρa₀ w) (gradient dC w)) x₀)
      ((μHE[2] : Measure E3).restrict G)) {M : ℝ}
    (hc_diff : ∀ y ∈ G, ∀ z ∈ U, DifferentiableAt ℝ (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2)
      (z, ρa₀ z, gradient dC z) ∧
      ‖fderiv ℝ (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2) (z, ρa₀ z, gradient dC z)‖ ≤ M) :
    ⟪gradient (sharpCouplingIntMembr G c dC ρa₀) x₀, gradient dC x₀⟫ =
      ∫ y in G, ⟪gradient (fun w ↦ c w y (ρa₀ x₀) (gradient dC x₀)) x₀, gradient dC x₀⟫
        ∂μHE[2] := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  let g : E3 → E3 × ℝ × E3 := fun w ↦ (w, ρa₀ w, gradient dC w)
  have hg_C1 : ContDiffOn ℝ 1 g U := contDiffOn_id.prodMk
    (hρa_C1.prodMk (contDiffOn_gradient_of_contDiffOn (n := 1) hU hdC_C2))
  obtain ⟨M_g, hMg⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((hg_C1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hr_sub)
  set B_const : ℝ := max M 0 * max M_g 0
  have hdiff_cb : ∀ y ∈ G, ∀ z ∈ Metric.closedBall x₀ r,
      DifferentiableAt ℝ (fun w ↦ c w y (ρa₀ w) (gradient dC w)) z ∧
        ‖gradient (fun w ↦ c w y (ρa₀ w) (gradient dC w)) z‖ ≤ B_const := fun y hy z hz ↦ by
    have hzU := hr_sub hz
    have hgd := ((hg_C1 z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hcomp := (hc_diff y hy z hzU).1.hasFDerivAt.comp z hgd.hasFDerivAt
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E3),
      show (fun w ↦ c w y (ρa₀ w) (gradient dC w)) =
        (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2) ∘ g from rfl,
      ← (hasGradientAt_iff_hasFDerivAt.mp hcomp.differentiableAt.hasGradientAt).fderiv,
      hcomp.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      ((hc_diff y hy z hzU).2.trans (le_max_left _ _))
      ((hMg z hz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  have hgrad_int : IntegrableOn (fun y ↦ gradient (fun w ↦ c w y (ρa₀ w) (gradient dC w)) x₀)
      G μHE[2] := (integrableOn_const hG_fin.ne (C := B_const)).mono' hg_meas
    ((ae_restrict_mem hG_meas).mono fun y hy ↦
      (hdiff_cb y hy x₀ (Metric.mem_closedBall_self hr.le)).2)
  have hgrad_membr : gradient (sharpCouplingIntMembr G c dC ρa₀) x₀ =
      ∫ y in G, gradient (fun w ↦ c w y (ρa₀ w) (gradient dC w)) x₀ ∂μHE[2] := by
    rw [show sharpCouplingIntMembr G c dC ρa₀ =
        fun z ↦ ∫ y in G, c z y (ρa₀ z) (gradient dC z) ∂μHE[2] from
        funext (sharpCouplingIntMembr_def G c dC ρa₀)]
    exact (hasGradientAt_surfaceIntegral_of_dominated (Metric.closedBall_mem_nhds x₀ hr)
      (fun z hz ↦ hc_meas z (hr_sub hz)) hc_int hg_meas
      (integrableOn_const hG_fin.ne (C := B_const))
      ((ae_restrict_mem hG_meas).mono hdiff_cb)).gradient
  rw [hgrad_membr, real_inner_comm]
  change (innerSL ℝ (gradient dC x₀)) _ = _
  rw [← (innerSL ℝ (gradient dC x₀)).integral_comp_comm hgrad_int]
  refine setIntegral_congr_fun hG_meas fun y hy ↦ ?_
  dsimp only [Function.comp_def, innerSL_apply_apply]
  have hdC_at := (hdC_C2 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)
  have hρa_at := ((hρa_C1 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)).differentiableAt one_ne_zero
  rw [real_inner_comm, (sharp_composite_gradient_eq hdC_at hρa_at (hc_diff y hy x₀ hx₀).1).2,
    inner_add_left, inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero,
    inner_matVecMul_of_isSymm (euclideanHessian_isSymm hdC_at),
    matVecMul_euclideanHessian_gradient_eq_zero hU hdC_C2 hdC_eik hx₀, inner_zero_right, add_zero]

end SurfaceIntegralCalculus

/-! ### 4. Outer-times-inner concentration and coupling-derivative helpers -/

section OuterInnerConcentrationHelpers

/-- $C^k$ regularity of the partial gradients and derivative of a $C^{k+1}$ coupling density. -/
theorem contDiff_partials_of_contDiff_coupling {k : ℕ} {c : E3 → E3 → ℝ → E3 → ℝ}
    (hc : ContDiff ℝ (k + 1 : ℕ) (fun p : E3 × E3 × ℝ × E3 ↦ c p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    ContDiff ℝ k (fun p : E3 × E3 × ℝ × E3 ↦ gradient (fun w ↦ c w p.2.1 p.2.2.1 p.2.2.2) p.1) ∧
      ContDiff ℝ k (fun p : E3 × E3 × ℝ × E3 ↦ gradient (fun w ↦ c p.1 w p.2.2.1 p.2.2.2) p.2.1) ∧
      ContDiff ℝ k (fun p : E3 × E3 × ℝ × E3 ↦ deriv (fun r ↦ c p.1 p.2.1 r p.2.2.2) p.2.2.1) ∧
      ContDiff ℝ k (fun p : E3 × E3 × ℝ × E3 ↦
        gradient (fun ν ↦ c p.1 p.2.1 p.2.2.1 ν) p.2.2.2) := by
  let D_inv := (InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap
  have hnm : (k : WithTop ℕ∞) + 1 ≤ (k + 1 : ℕ) := by norm_cast
  exact ⟨D_inv.contDiff.comp ((hc.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv
      contDiff_fst hnm),
    D_inv.contDiff.comp ((hc.comp (contDiff_fst.fst.prodMk
      (contDiff_snd.prodMk contDiff_fst.snd.snd))).fderiv contDiff_snd.fst hnm),
    (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.comp ((hc.comp (contDiff_fst.fst.prodMk
      (contDiff_fst.snd.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd.snd)))).fderiv
      contDiff_snd.snd.fst hnm),
    D_inv.contDiff.comp ((hc.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
      (contDiff_fst.snd.snd.fst.prodMk contDiff_snd)))).fderiv contDiff_snd.snd.snd hnm)⟩

private lemma tendsto_outer_mul_inner_add_rem_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hd_cont : Continuous d) (hd_C2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (hd_eik : IsEikonalOn d (openTube d δ₀)) (hd_comp : IsCompact (levelSet d 0))
    {p_Q : ℝ → ℝ} (hp_meas : Measurable p_Q) (hp_int : Integrable p_Q)
    {F Q rem_Q I_ε R : ℝ → E3 → ℝ} {q₀ I₀ : E3 → ℝ}
    (hF_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, F ε z = Q ε z * I_ε ε z + R ε z)
    (hQ_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      Q ε z = ε⁻¹ * optimalProfileDeriv (d z / ε) ^ 2 * q₀ z + rem_Q ε z)
    (hq₀_cont : ContinuousOn q₀ (closedTube d δ))
    (hrem_cont : ∀ᶠ ε in N0, ContinuousOn (rem_Q ε) (openTube d δ))
    (hrem_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |rem_Q ε z| ≤ C₁ * |p_Q (d z / ε)| + C₂ * ε)
    (hI_cont : ∀ᶠ ε in N0, ContinuousOn (I_ε ε) (openTube d δ))
    (hI_bdd : ∃ M_I ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, |I_ε ε z| ≤ M_I)
    (hI_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ I_ε r.1 r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (I₀ z₀)))
    (hR_cont : ∀ᶠ ε in N0, ContinuousOn (R ε) (openTube d δ))
    (hR_bdd : ∃ CR₁ ≥ 0, ∃ CR₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |R ε z| ≤ CR₁ * |p_Q (d z / ε)| + CR₂ * ε) :
    Tendsto (fun ε ↦ ∫ z in openTube d δ, F ε z) N0
      (𝓝 (surfaceTensionConst * ∫ z in levelSet d 0, q₀ z * I₀ z ∂μHE[2])) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  have hd_C2δ := hd_C2.mono hsub₀; have hd_eikδ := hd_eik.mono hsub₀
  obtain ⟨M_q, hMq0, hMq⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    hd_cont hd_C2δ hd_eikδ hd_comp hq₀_cont
  obtain ⟨M_I, hMI0, hMI⟩ := hI_bdd; obtain ⟨C₁, hC₁, C₂, hC₂, hr⟩ := hrem_bdd
  obtain ⟨CR₁, hCR₁, CR₂, hCR₂, hR⟩ := hR_bdd
  have hq₀_open := hq₀_cont.mono (openTube_subset_closedTube d δ)
  exact tendsto_outer_concentration_add_rem hδ hd_cont hd_C2δ hd_eikδ hd_comp hp_meas hp_int
    (f_ε := fun ε z ↦ q₀ z * I_ε ε z) (f₀ := fun z ↦ q₀ z * I₀ z)
    (rem := fun ε z ↦ rem_Q ε z * I_ε ε z + R ε z)
    ((hF_eq.and hQ_eq).mono fun ε ⟨hf, hq⟩ z hz ↦ by rw [hf z hz, hq z hz]; ring)
    (hI_cont.mono fun ε hc ↦ hq₀_open.mul hc)
    ⟨M_q * M_I, mul_nonneg hMq0 hMI0, hMI.mono fun ε hi z hz ↦ by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMq z hz) (hi z hz) (abs_nonneg _) hMq0⟩
    (fun z₀ hz₀ ↦ ((hq₀_open.continuousAt ((isOpen_openTube hd_cont δ).mem_nhds
      (levelSet_subset_openTube (abs_zero.trans_lt hδ) hz₀))).tendsto.comp tendsto_snd).mul
      (hI_lim z₀ hz₀))
    ((hrem_cont.and (hI_cont.and hR_cont)).mono fun ε ⟨hrc, hic, hRc⟩ ↦ (hrc.mul hic).add hRc)
    ⟨C₁ * M_I + CR₁, by positivity, C₂ * M_I + CR₂, by positivity,
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun ε (hε : 0 < ε) ↦ hε) |>.and
        (hr.and (hMI.and hR))).mono fun ε ⟨_, hrε, hiε, hRε⟩ z hz ↦ by
          have hb1 : |rem_Q ε z * I_ε ε z| ≤ (C₁ * |p_Q (d z / ε)| + C₂ * ε) * M_I := by
            rw [abs_mul]; exact mul_le_mul (hrε z hz) (hiε z hz) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans ((add_le_add hb1 (hRε z hz)).trans_eq (by ring))⟩

/-- Outer-times-inner concentration limit on a $C^2$ eikonal tube. -/
theorem tendsto_outer_mul_inner_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hd_cont : Continuous d) (hd_C2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (hd_eik : IsEikonalOn d (openTube d δ₀)) (hd_comp : IsCompact (levelSet d 0))
    {p_Q : ℝ → ℝ} (hp_meas : Measurable p_Q) (hp_int : Integrable p_Q)
    {F Q rem_Q I_ε : ℝ → E3 → ℝ} {q₀ I₀ : E3 → ℝ}
    (hF_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, F ε z = Q ε z * I_ε ε z)
    (hQ_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      Q ε z = ε⁻¹ * optimalProfileDeriv (d z / ε) ^ 2 * q₀ z + rem_Q ε z)
    (hq₀_cont : ContinuousOn q₀ (closedTube d δ))
    (hrem_cont : ∀ᶠ ε in N0, ContinuousOn (rem_Q ε) (openTube d δ))
    (hrem_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |rem_Q ε z| ≤ C₁ * |p_Q (d z / ε)| + C₂ * ε)
    (hI_cont : ∀ᶠ ε in N0, ContinuousOn (I_ε ε) (openTube d δ))
    (hI_bdd : ∃ M_I ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, |I_ε ε z| ≤ M_I)
    (hI_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ I_ε r.1 r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (I₀ z₀))) :
    Tendsto (fun ε ↦ ∫ z in openTube d δ, F ε z) N0
      (𝓝 (surfaceTensionConst * ∫ z in levelSet d 0, q₀ z * I₀ z ∂μHE[2])) :=
  tendsto_outer_mul_inner_add_rem_tube hδ hδ₀ hd_cont hd_C2 hd_eik hd_comp hp_meas hp_int
    (R := fun _ _ ↦ 0) (hF_eq.mono fun ε hf z hz ↦ (hf z hz).trans (add_zero _).symm)
    hQ_eq hq₀_cont hrem_cont hrem_bdd hI_cont hI_bdd hI_lim
    (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩

/-- Outer-times-inner normal concentration limit with profile-dominated remainder. -/
theorem tendsto_outer_mul_inner_normal_add_rem_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hd_cont : Continuous d) (hd_C2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (hd_eik : IsEikonalOn d (openTube d δ₀)) (hd_comp : IsCompact (levelSet d 0))
    {p_Q : ℝ → ℝ} (hp_meas : Measurable p_Q) (hp_int : Integrable p_Q)
    {F Q rem_Q J_ε φ R : ℝ → E3 → ℝ} {q₀ J₀ : E3 → ℝ} {ξ : E3 → E3}
    (hξ : ContinuousOn ξ (closedTube d δ))
    (hν_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (φ ε)) (openTube d δ))
    (hν_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1) r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (gradient d z₀)))
    (hF_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      F ε z = Q ε z * (J_ε ε z * ⟪pfUnitNormal (φ ε) z, ξ z⟫) + R ε z)
    (hQ_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      Q ε z = ε⁻¹ * optimalProfileDeriv (d z / ε) ^ 2 * q₀ z + rem_Q ε z)
    (hq₀_cont : ContinuousOn q₀ (closedTube d δ))
    (hrem_cont : ∀ᶠ ε in N0, ContinuousOn (rem_Q ε) (openTube d δ))
    (hrem_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |rem_Q ε z| ≤ C₁ * |p_Q (d z / ε)| + C₂ * ε)
    (hJ_cont : ∀ᶠ ε in N0, ContinuousOn (J_ε ε) (openTube d δ))
    (hJ_bdd : ∃ M_J ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, |J_ε ε z| ≤ M_J)
    (hJ_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ J_ε r.1 r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (J₀ z₀)))
    (hR_cont : ∀ᶠ ε in N0, ContinuousOn (R ε) (openTube d δ))
    (hR_bdd : ∃ CR₁ ≥ 0, ∃ CR₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |R ε z| ≤ CR₁ * |p_Q (d z / ε)| + CR₂ * ε) :
    Tendsto (fun ε ↦ ∫ z in openTube d δ, F ε z) N0
      (𝓝 (surfaceTensionConst *
        ∫ z in levelSet d 0, q₀ z * (J₀ z * ⟪gradient d z, ξ z⟫) ∂μHE[2])) := by
  have hsub₀ := (openTube_subset_closedTube d δ).trans (closedTube_subset_openTube_of_lt hδ₀)
  obtain ⟨M_ξ, hMξ0, hMξ⟩ := exists_bound_on_openTube_of_continuousOn_closedTube
    hd_cont (hd_C2.mono hsub₀) (hd_eik.mono hsub₀) hd_comp hξ
  obtain ⟨M_J, hMJ0, hMJ⟩ := hJ_bdd; have hξ_open := hξ.mono (openTube_subset_closedTube d δ)
  exact tendsto_outer_mul_inner_add_rem_tube hδ hδ₀ hd_cont hd_C2 hd_eik hd_comp hp_meas hp_int
    hF_eq hQ_eq hq₀_cont hrem_cont hrem_bdd
    ((hJ_cont.and hν_cont).mono fun ε ⟨hj, hν⟩ ↦ hj.mul (hν.inner hξ_open))
    ⟨M_J * M_ξ, mul_nonneg hMJ0 hMξ0, hMJ.mono fun ε hj z hz ↦ by
      rw [abs_mul]; exact mul_le_mul (hj z hz) ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_pfUnitNormal_le_one _ _) (norm_nonneg _)).trans
          (by simpa [one_mul] using hMξ z hz))) (abs_nonneg _) hMJ0⟩
    (fun z₀ hz₀ ↦ (hJ_lim z₀ hz₀).mul ((hν_lim z₀ hz₀).inner
      ((hξ_open.continuousAt ((isOpen_openTube hd_cont δ).mem_nhds
        (levelSet_subset_openTube (abs_zero.trans_lt hδ) hz₀))).tendsto.comp tendsto_snd)))
    hR_cont hR_bdd

/-- Outer-times-inner normal concentration limit without remainder. -/
theorem tendsto_outer_mul_inner_normal_tube {d : E3 → ℝ} {δ δ₀ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) (hd_cont : Continuous d) (hd_C2 : ContDiffOn ℝ 2 d (openTube d δ₀))
    (hd_eik : IsEikonalOn d (openTube d δ₀)) (hd_comp : IsCompact (levelSet d 0))
    {p_Q : ℝ → ℝ} (hp_meas : Measurable p_Q) (hp_int : Integrable p_Q)
    {F Q rem_Q J_ε φ : ℝ → E3 → ℝ} {q₀ J₀ : E3 → ℝ} {ξ : E3 → E3}
    (hξ : ContinuousOn ξ (closedTube d δ))
    (hν_cont : ∀ᶠ ε in N0, ContinuousOn (pfUnitNormal (φ ε)) (openTube d δ))
    (hν_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ pfUnitNormal (φ r.1) r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (gradient d z₀)))
    (hF_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      F ε z = Q ε z * (J_ε ε z * ⟪pfUnitNormal (φ ε) z, ξ z⟫))
    (hQ_eq : ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      Q ε z = ε⁻¹ * optimalProfileDeriv (d z / ε) ^ 2 * q₀ z + rem_Q ε z)
    (hq₀_cont : ContinuousOn q₀ (closedTube d δ))
    (hrem_cont : ∀ᶠ ε in N0, ContinuousOn (rem_Q ε) (openTube d δ))
    (hrem_bdd : ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ,
      |rem_Q ε z| ≤ C₁ * |p_Q (d z / ε)| + C₂ * ε)
    (hJ_cont : ∀ᶠ ε in N0, ContinuousOn (J_ε ε) (openTube d δ))
    (hJ_bdd : ∃ M_J ≥ 0, ∀ᶠ ε in N0, ∀ z ∈ openTube d δ, |J_ε ε z| ≤ M_J)
    (hJ_lim : ∀ z₀ ∈ levelSet d 0,
      Tendsto (fun r : ℝ × E3 ↦ J_ε r.1 r.2) (N0 ×ˢ 𝓝 z₀) (𝓝 (J₀ z₀))) :
    Tendsto (fun ε ↦ ∫ z in openTube d δ, F ε z) N0
      (𝓝 (surfaceTensionConst *
        ∫ z in levelSet d 0, q₀ z * (J₀ z * ⟪gradient d z, ξ z⟫) ∂μHE[2])) :=
  tendsto_outer_mul_inner_normal_add_rem_tube hδ hδ₀ hd_cont hd_C2 hd_eik hd_comp hp_meas hp_int
    hξ hν_cont hν_lim (R := fun _ _ ↦ 0)
    (hF_eq.mono fun ε hf z hz ↦ (hf z hz).trans (add_zero _).symm) hQ_eq hq₀_cont hrem_cont
    hrem_bdd hJ_cont hJ_bdd hJ_lim (Eventually.of_forall fun _ ↦ continuousOn_const)
    ⟨0, le_rfl, 0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩

end OuterInnerConcentrationHelpers

end Papers.arxiv_2302_04612
