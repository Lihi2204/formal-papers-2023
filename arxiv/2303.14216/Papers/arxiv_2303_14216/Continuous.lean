/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.PorousMedium.Pressure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Continuous Porous Medium Equation Formulations, Properties, and Witnesses

Continuous PDE formulations, equivalence theorems, conservation/positivity/dissipation properties,
and non-vacuous bounded polyhedral witnesses from Arjun Vijaywargiya and Guosheng Fu, *Two Finite
Element Approaches for the Porous Medium Equation that are Positivity Preserving and Energy Stable*
(`arXiv:2303.14216`, `main.tex`).

## Main declarations

All declarations reside in `Papers.«arxiv-2303.14216»`:

* **Formulations & energies**: `IsDensityPME`, `IsLogDensityPME`, `logDensityEnergy`,
  `mixedEnergyDensity`, `mixedEnergy`, `IsMixedPME`.
* **Equivalences, conservation & dissipation**: `isDensityPME_exp_of_isLogDensityPME`,
  `isLogDensityPME_log_of_isDensityPME`, `hasDerivAt_mass_of_isLogDensityPME`,
  `mass_conservation_of_isLogDensityPME`, `hasDerivAt_logDensityEnergy_of_isLogDensityPME`,
  `logDensityEnergy_antitone_of_isLogDensityPME`, `mass_conservation_of_isDensityPME`,
  `gradient_rpow_eq_smul_gradient_pmePressure`, `isMixedPME_of_isDensityPME`,
  `isMixedPME_pde_eq_density_pde`, `isMixedPME_neumann_rpow`,
  `mass_conservation_of_isMixedPME`, `hasDerivAt_mixedEnergy_of_isMixedPME`,
  `mixedEnergy_antitone_of_isMixedPME`.
* **Bounded unit-cube witnesses**: `neumannHeatMode`, `isDensityPME_neumannHeatMode`,
  `isLogDensityPME_neumannHeatMode`, `isDensityPME_const_unitCube`,
  `isLogDensityPME_const_unitCube`, `isMixedPME_const_unitCube`.

## Source correspondence

Corresponds to `main.tex`: Sections 1–2 ((1), (2), (3), (3a)–(3d)) and Section 3 (lines 471–473,
(26)).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module PorousMedium Real Set
  TauCeti
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_14216

/-! ### 1. Continuous PDE Formulations and Energies -/

section Formulations

/-- Classical density formulation of the porous medium equation on
`Ω = openPolyhedron ν c ⊆ ℝ^d` over `[0, T]` with homogeneous Neumann boundary conditions. -/
def IsDensityPME {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ρ t x ^ m) U) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, 0 ≤ ρ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ ρ s x) t - Δ (fun y ↦ ρ t y ^ m) x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪∇ (fun y ↦ ρ t y ^ m) x, ν i⟫_ℝ = 0) ∧
    ∀ x ∈ openPolyhedron ν c, ρ 0 x = ρ₀ x

/-- Definitional unfolding of `IsDensityPME`. -/
@[grind =]
theorem isDensityPME_iff {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDensityPME ν c m T ρ ρ₀ ↔ ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
      ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ U) ∧
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ ρ t x ^ m) U) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, 0 ≤ ρ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
        deriv (fun s ↦ ρ s x) t - Δ (fun y ↦ ρ t y ^ m) x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
        ⟪∇ (fun y ↦ ρ t y ^ m) x, ν i⟫_ℝ = 0) ∧
      ∀ x ∈ openPolyhedron ν c, ρ 0 x = ρ₀ x := Iff.rfl

/-- Log-density formulation of the porous medium equation on `Ω = openPolyhedron ν c ⊆ ℝ^d` over
`[0, T]`: `∂_t exp(u) - ∇ · (m exp(m u) ∇u) = 0` in `Ω`, `⟨∇u, ν_i⟩ = 0` on `Γ_i`,
`u(0) = log ρ₀`. -/
def IsLogDensityPME {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧ (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ Real.exp (u s x)) t - LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ (m * Real.exp (m * u t y)) • ∇ (u t) y) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪∇ (u t) x, ν i⟫_ℝ = 0) ∧
    ∀ x ∈ openPolyhedron ν c, 0 < ρ₀ x ∧ u 0 x = Real.log (ρ₀ x)

/-- Definitional unfolding of `IsLogDensityPME`. -/
@[grind =]
theorem isLogDensityPME_iff {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogDensityPME ν c m T u ρ₀ ↔ ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧ (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
        deriv (fun s ↦ Real.exp (u s x)) t - LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ (m * Real.exp (m * u t y)) • ∇ (u t) y) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪∇ (u t) x, ν i⟫_ℝ = 0) ∧
      ∀ x ∈ openPolyhedron ν c, 0 < ρ₀ x ∧ u 0 x = Real.log (ρ₀ x) := Iff.rfl

/-- Entropy / log-density energy: `∫_Ω exp(u) (u - 1) dx`. -/
def logDensityEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, Real.exp (u t x) * (u t x - 1)

/-- Definitional unfolding of `logDensityEnergy`. -/
theorem logDensityEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    logDensityEnergy Ω u t = ∫ x in Ω, Real.exp (u t x) * (u t x - 1) := rfl

/-- Equivalent density-entropy form of the log-density energy:
`∫_Ω exp(u) (u - 1) dx = ∫_Ω ρ (log ρ - 1) dx` whenever `ρ = exp ∘ u`. -/
theorem logDensityEnergy_eq_integral_density_log {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {u ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hρ : ∀ x ∈ Ω, ρ t x = Real.exp (u t x)) :
    logDensityEnergy Ω u t = ∫ x in Ω, ρ t x * (Real.log (ρ t x) - 1) := by
  rw [logDensityEnergy_def]
  exact setIntegral_congr_fun hΩ fun x hx ↦ by rw [hρ x hx, Real.log_exp]

/-- Physical energy density `U(ρ) = ρ^m / (m - 1)` for the mixed PME formulation. -/
def mixedEnergyDensity (m r : ℝ) : ℝ := r ^ m / (m - 1)

/-- Definitional unfolding of `mixedEnergyDensity`. -/
theorem mixedEnergyDensity_def (m r : ℝ) : mixedEnergyDensity m r = r ^ m / (m - 1) := rfl

/-- Derivative identity `U'(ρ) = pmePressure m ρ` for `m > 1`. -/
theorem hasDerivAt_mixedEnergyDensity {m : ℝ} (hm : 1 < m) (r : ℝ) :
    HasDerivAt (mixedEnergyDensity m) (pmePressure m r) r := by
  refine ((Real.hasDerivAt_rpow_const (Or.inr hm.le)).div_const (m - 1)).congr_deriv ?_
  rw [pmePressure_def]; ring

/-- Physical energy functional `∫_Ω (ρ^m / (m - 1)) dx` for the mixed PME formulation. -/
def mixedEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, mixedEnergyDensity m (ρ t x)

/-- Definitional unfolding of `mixedEnergy`. -/
theorem mixedEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    mixedEnergy Ω m ρ t = ∫ x in Ω, mixedEnergyDensity m (ρ t x) := rfl

/-- Mixed first-order formulation of the porous medium equation on `Ω = openPolyhedron ν c ⊆ ℝ^d`:
`ρ_t + ∇ · (ρ vel) = 0`, `vel + ∇μ = 0`, `μ = pmePressure m ρ`, `⟨vel, ν_i⟩ = 0` on `Γ_i`. -/
def IsMixedPME {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 1 (μ t) U) ∧ (∀ t ∈ I, ContDiffOn ℝ 1 (vel t) U) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, 0 ≤ ρ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ ρ s x) t + LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ ρ t y • vel t y) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, vel t x + ∇ (μ t) x = 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, μ t x = pmePressure m (ρ t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪vel t x, ν i⟫_ℝ = 0) ∧
    ∀ x ∈ openPolyhedron ν c, ρ 0 x = ρ₀ x

/-- Definitional unfolding of `IsMixedPME`. -/
@[grind =]
theorem isMixedPME_iff {d : ℕ} {ι : Type*} (ν : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ)
    (m T : ℝ) (ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedPME ν c m T ρ μ vel ρ₀ ↔ ∃ (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen I ∧ IsOpen U ∧ Icc 0 T ⊆ I ∧ closure (openPolyhedron ν c) ⊆ U ∧
      ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ U) ∧
      (∀ t ∈ I, ContDiffOn ℝ 1 (μ t) U) ∧ (∀ t ∈ I, ContDiffOn ℝ 1 (vel t) U) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, 0 ≤ ρ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
        deriv (fun s ↦ ρ s x) t + LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ ρ t y • vel t y) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, vel t x + ∇ (μ t) x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, μ t x = pmePressure m (ρ t x)) ∧
      (∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪vel t x, ν i⟫_ℝ = 0) ∧
      ∀ x ∈ openPolyhedron ν c, ρ 0 x = ρ₀ x := Iff.rfl

end Formulations

/-! ### 2. Continuous Equivalences, Conservation Laws, and Energy Dissipation -/

section ContinuousProperties

private lemma contDiffOn_space_of_uncurry {d : ℕ} {n : WithTop ℕ∞} {I : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ n (f t) U :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ ⟨ht, hx⟩

private lemma differentiableAt_space_of_contDiffOn {d : ℕ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ n g U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    DifferentiableAt ℝ g x :=
  (hg.differentiableOn hn x hx).differentiableAt (hU.mem_nhds hx)

private lemma hasFDerivAt_time_slice_of_uncurry {d : ℕ} {I : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasFDerivAt (fun s ↦ f s x) ((fderiv ℝ (Function.uncurry f) (t, x)).comp
      (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d)))) t := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (hf.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).differentiableAt
      ((hI.prod hU).mem_nhds ⟨ht, hx⟩)
  have hslice : HasFDerivAt (fun s : ℝ ↦ (s, x))
      (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact hdiff.hasFDerivAt.comp t hslice

private lemma contDiffOn_gradient_of_contDiffOn_two {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (∇ g) U := by
  rw [show ∇ g = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ g from rfl]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
    (hg.fderiv_of_isOpen hU (by norm_num))

private lemma continuousOn_gradient_of_contDiffOn_one {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) :
    ContinuousOn (∇ g) U := by
  rw [show ∇ g = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ g from rfl]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl)

private lemma gradient_eq_of_hasFDerivAt {d : ℕ} {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hg : HasFDerivAt g (c • fderiv ℝ h x) x) :
    ∇ g x = c • ∇ h x := by
  refine (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
  rw [toDual_gradient, hg.fderiv, map_smul, toDual_gradient]

private lemma gradient_rpow_const_at {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {m : ℝ} (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    ∇ (fun z ↦ ρ z ^ m) x = (m * ρ x ^ (m - 1)) • ∇ ρ x :=
  gradient_eq_of_hasFDerivAt (by
    simpa [Function.comp_def, smul_smul] using
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp_hasFDerivAt x hρ.hasFDerivAt)

private lemma gradient_log_at {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρ : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x) :
    ∇ (fun z ↦ Real.log (ρ z)) x = (ρ x)⁻¹ • ∇ ρ x :=
  gradient_eq_of_hasFDerivAt ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x hρ.hasFDerivAt)

private lemma gradient_exp_rpow_at {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {m : ℝ} (hu : DifferentiableAt ℝ u x) :
    ∇ (fun z ↦ Real.exp (u z) ^ m) x = (m * Real.exp (m * u x)) • ∇ u x := by
  have h1 : HasFDerivAt (fun z ↦ Real.exp (m * u z))
      ((m * Real.exp (m * u x)) • fderiv ℝ u x) x := by
    simpa only [smul_smul, mul_comm (Real.exp _)] using (hu.hasFDerivAt.const_mul m).exp
  exact gradient_eq_of_hasFDerivAt (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by dsimp only; rw [← Real.exp_mul, mul_comm]))

private lemma continuousOn_time_slice_fderiv {d : ℕ} {I : Set ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hI : IsOpen I)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t) U := by
  have hsub : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (fderiv ℝ (Function.uncurry f) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ _)) U :=
    ((ContinuousLinearMap.compL ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ _)).continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen (hI.prod hU) le_rfl).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩)
  exact hsub.congr fun _ hx ↦ (hasFDerivAt_time_slice_of_uncurry hI hU hf ht hx).fderiv

private lemma hasDerivAt_setIntegral_of_contDiffOn {d : ℕ} {I : Set ℝ}
    {U Ω : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} (hI : IsOpen I) (ht : t ∈ I) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (hbdd : IsBounded Ω) {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U)) :
    HasDerivAt (fun s ↦ ∫ x in Ω, f s x) (∫ x in Ω, deriv (fun s ↦ f s x) t) t := by
  have hK := hbdd.isCompact_closure
  have hvol : volume Ω ≠ ⊤ := ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hderiv := (hasFDerivAt_integral_of_contDiffOn (hI.mem_nhds ht) hK hvol subset_closure
    (hf.mono (prod_mono_right hΩU))).hasDerivAt
  rw [ContinuousLinearMap.integral_apply (((continuousOn_time_slice_fderiv hI hU hf ht).mono
    hΩU).integrableOn_compact hK |>.mono_set subset_closure) 1] at hderiv
  simpa only [fderiv_apply_one_eq_deriv] using hderiv

private lemma setIntegral_openPolyhedron_trace_fderiv_eq_zero_of_contDiffOn {d : ℕ} {ι : Type*}
    [Finite ι] {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hΩU : closure (openPolyhedron ν c) ⊆ U)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiffOn ℝ 1 Φ U)
    (hbc : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪Φ x, ν i⟫_ℝ = 0) :
    ∫ x in openPolyhedron ν c, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ψ, hψ, -, hψ1, -, hψU⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one hU hΩU
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ x • Φ x
  have hΨ : ContDiff ℝ 1 Ψ :=
    hΦ.contDiff_smul_of_tsupport_subset hU ((hψ.of_le (by simp)).contDiffOn) hψU
  have hlhs : ∫ x in openPolyhedron ν c, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ x in openPolyhedron ν c, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ by
      have hloc : Ψ =ᶠ[𝓝 x] Φ :=
        (hψ1 x (subset_closure hx)).mono fun y hy ↦ by simp [Ψ, hy]
      rw [hloc.fderiv_eq]
  rw [← hlhs, setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΨ]
  exact Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    simp [Ψ, (hψ1 x (frontier_subset_closure hx.1)).self_of_nhds, hbc i x hx]

private lemma exists_open_prod_pos_of_continuousOn {d : ℕ} {I : Set ℝ}
    {U Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hI : IsOpen I) (hTI : Icc 0 T ⊆ I)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) (hbdd : IsBounded Ω)
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContinuousOn (Function.uncurry ρ) (I ×ˢ U))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x) :
    ∃ (I' : Set ℝ) (U' : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen I' ∧ IsOpen U' ∧ I' ⊆ I ∧ U' ⊆ U ∧ Icc 0 T ⊆ I' ∧ closure Ω ⊆ U' ∧
        ∀ t ∈ I', ∀ x ∈ U', 0 < ρ t x := by
  obtain ⟨I₀, U₀, hI₀, hU₀, hTI₀, hΩU₀, hprod⟩ := generalized_tube_lemma isCompact_Icc
    hbdd.isCompact_closure (hρ.isOpen_inter_preimage (hI.prod hU) isOpen_Ioi)
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨⟨hTI ht, hΩU hx⟩, hpos t ht x hx⟩
  exact ⟨I₀ ∩ I, U₀ ∩ U, hI₀.inter hI, hU₀.inter hU, inter_subset_right, inter_subset_right,
    subset_inter hTI₀ hTI, subset_inter hΩU₀ hΩU,
    fun t ht x hx ↦ by simpa using (@hprod (t, x) ⟨ht.1, hx.1⟩).2⟩

private lemma laplacian_eq_trace_fderiv_gradient {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (∇ f) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
    iteratedGradientChain_zero]

private lemma eqOn_closure_of_continuousOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {f g : α → β} {s : Set α} (hfg : EqOn f g s)
    (hf : ContinuousOn f (closure s)) (hg : ContinuousOn g (closure s)) :
    EqOn f g (closure s) := fun x hx ↦ by
  have hx' := hx; rw [mem_closure_iff_nhdsWithin_neBot] at hx'
  exact tendsto_nhds_unique ((hf x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((hg x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventually_nhdsWithin_of_forall fun _ hy ↦ (hfg hy).symm))

private lemma eq_setIntegral_zero_of_hasDerivAt_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ ∫ x in Ω, f τ x) 0 s)
    (hic : ∀ x ∈ Ω, f 0 x = ρ₀ x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ω, f t x = ∫ x in Ω, ρ₀ x := by
  rw [constant_of_has_deriv_right_zero (f := fun τ ↦ ∫ x in Ω, f τ x)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht]
  exact setIntegral_congr_fun hΩ fun x hx ↦ hic x hx

private lemma antitoneOn_of_hasDerivAt_neg_setIntegral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) {T : ℝ} {E : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt E (-∫ x in Ω, g t x) t)
    (hnonneg : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, 0 ≤ g t x) : AntitoneOn E (Icc 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun _ ht ↦ (hd _ ht).continuousAt.continuousWithinAt)
    (fun _ ht ↦ (hd _ (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ neg_nonpos.mpr (setIntegral_nonneg hΩ (hnonneg t
      (Ioo_subset_Ico_self (by simpa only [interior_Icc] using ht))))

private lemma hasDerivAt_mass_of_flux {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hI : IsOpen I) (hU : IsOpen U)
    (hΩU : closure (openPolyhedron ν c) ⊆ U) {t : ℝ} (ht : t ∈ I)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 (Function.uncurry g) (I ×ˢ U))
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΦ : ContDiffOn ℝ 1 Φ U)
    (hpde : ∀ x ∈ openPolyhedron ν c, deriv (fun τ ↦ g τ x) t =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hbc : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪Φ x, ν i⟫_ℝ = 0) :
    HasDerivAt (fun τ ↦ ∫ x in openPolyhedron ν c, g τ x) 0 t := by
  have hd := hasDerivAt_setIntegral_of_contDiffOn hI ht hU hΩU hbdd hg
  have hzero := setIntegral_openPolyhedron_trace_fderiv_eq_zero_of_contDiffOn
    hν hdist c hbdd hU hΩU hΦ hbc
  rwa [setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet hpde, hzero] at hd

private lemma hasDerivAt_energy_of_div_eq {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hI : IsOpen I) (hU : IsOpen U)
    (hΩU : closure (openPolyhedron ν c) ⊆ U) {t : ℝ} (ht : t ∈ I)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ U))
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hbc : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, ⟪Ψ x, ν i⟫_ℝ = 0)
    {D : EuclideanSpace ℝ (Fin d) → ℝ} (hD : ContinuousOn D U)
    (hdiv : ∀ x ∈ openPolyhedron ν c, deriv (fun s ↦ f s x) t + D x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, f s x) (-∫ x in openPolyhedron ν c, D x) t := by
  have hderiv := hasDerivAt_setIntegral_of_contDiffOn hI ht hU hΩU hbdd hf
  have hgg := setIntegral_openPolyhedron_trace_fderiv_eq_zero_of_contDiffOn
    hν hdist c hbdd hU hΩU hΨ hbc
  have hint1 : IntegrableOn (fun x ↦ deriv (fun s ↦ f s x) t) (openPolyhedron ν c) volume := by
    have hcont : ContinuousOn (fun x ↦ deriv (fun s ↦ f s x) t) U :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
        (continuousOn_time_slice_fderiv hI hU hf ht)).congr fun x _ ↦ by simp
    exact ((hcont.mono hΩU).integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn D (openPolyhedron ν c) volume :=
    ((hD.mono hΩU).integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hsum_zero : ∫ x in openPolyhedron ν c, (deriv (fun s ↦ f s x) t + D x) = 0 := by
    rw [setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet hdiv]; exact hgg
  rw [integral_add hint1 hint2, add_eq_zero_iff_eq_neg] at hsum_zero
  rwa [hsum_zero] at hderiv

/-- **Equivalence (Log-density → Density):** Every log-density PME solution `u` induces a
strictly positive density PME solution `ρ(t, x) = exp(u(t, x))`. -/
theorem isDensityPME_exp_of_isLogDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {m T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsLogDensityPME ν c m T u ρ₀) :
    IsDensityPME ν c m T (fun t x ↦ Real.exp (u t x)) ρ₀ ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c, 0 < Real.exp (u t x) := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hu1, hu2, hpde, hbc, hic⟩
  refine ⟨⟨I, U, hI, hU, hTI, hΩU, contDiff_exp.comp_contDiffOn hu1, fun t ht ↦
    (contDiff_exp.comp_contDiffOn ((contDiffOn_const (c := m)).mul (hu2 t ht))).congr fun x _ ↦ by
      dsimp only [Function.comp_apply]; rw [← Real.exp_mul, mul_comm],
    fun _ _ _ _ ↦ (Real.exp_pos _).le, fun t ht x hx ↦ ?_, fun t ht i x hx ↦ ?_,
    fun x hx ↦ by dsimp only; rw [(hic x hx).2, Real.exp_log (hic x hx).1]⟩,
    fun _ _ _ _ ↦ Real.exp_pos _⟩
  · have heq : ∇ (fun y ↦ Real.exp (u t y) ^ m) =ᶠ[𝓝 x]
        fun y ↦ (m * Real.exp (m * u t y)) • ∇ (u t) y :=
      ((isOpen_openPolyhedron ν c).eventually_mem hx).mono fun y hy ↦ gradient_exp_rpow_at
        (differentiableAt_space_of_contDiffOn (by norm_num) hU (hu2 t (hTI ht))
          (hΩU (subset_closure hy)))
    rw [laplacian_eq_trace_fderiv_gradient, heq.fderiv_eq]; exact hpde t ht x hx
  · rw [gradient_exp_rpow_at (differentiableAt_space_of_contDiffOn (by norm_num) hU
        (hu2 t (hTI ht)) (hΩU (frontier_subset_closure hx.1))),
      real_inner_smul_left, hbc t ht i x hx, mul_zero]

/-- **Equivalence (Density → Log-density):** Every positive density PME solution `ρ` (`m > 0`)
gives a log-density PME solution `u = log ∘ ρ`. -/
theorem isLogDensityPME_log_of_isDensityPME {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {m T : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (hbdd : IsBounded (openPolyhedron ν c)) {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsDensityPME ν c m T ρ ρ₀)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c), 0 < ρ t x) :
    IsLogDensityPME ν c m T (fun t x ↦ Real.log (ρ t x)) ρ₀ := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, hρm2, -, hpde, hbc, hic⟩
  obtain ⟨I', U', hI', hU', hII', hUU', hTI', hΩU', hpos'⟩ :=
    exists_open_prod_pos_of_continuousOn hI hTI hU hΩU hbdd hρ1.continuousOn hpos
  refine ⟨I', U', hI', hU', hTI', hΩU',
    fun p hp ↦ (Real.contDiffAt_log.2 (hpos' p.1 hp.1 p.2 hp.2).ne').contDiffWithinAt.comp
      p ((hρ1.mono (prod_mono hII' hUU')) p hp) (mapsTo_univ _ _),
    fun t ht ↦ ((contDiffOn_const (c := m⁻¹)).mul (fun x hx ↦ (Real.contDiffAt_log.2
      (Real.rpow_pos_of_pos (hpos' t ht x hx) m).ne').contDiffWithinAt.comp x
        (((hρm2 t (hII' ht)).mono hUU') x hx) (mapsTo_univ _ _))).congr fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.log_rpow (hpos' t ht x hx), inv_mul_cancel_left₀ hm.ne'],
    fun t ht x hx ↦ ?_, fun t ht i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hexp : (fun s ↦ Real.exp (Real.log (ρ s x))) =ᶠ[𝓝 t] fun s ↦ ρ s x :=
      (hI'.eventually_mem (hTI' ht)).mono fun s hs ↦
        Real.exp_log (hpos' s hs x (hΩU' (subset_closure hx)))
    have hgrad : (fun y ↦ (m * Real.exp (m * Real.log (ρ t y))) •
        ∇ (fun z ↦ Real.log (ρ t z)) y) =ᶠ[𝓝 x] ∇ (fun y ↦ ρ t y ^ m) := by
      filter_upwards [hU'.eventually_mem (hΩU' (subset_closure hx))] with y hy
      have hy_pos := hpos' t (hTI' ht) y hy
      have hρt := differentiableAt_space_of_contDiffOn one_ne_zero hU'
        (contDiffOn_space_of_uncurry (hρ1.mono (prod_mono hII' hUU')) (hTI' ht)) hy
      rw [gradient_rpow_const_at hρt hy_pos, gradient_log_at hρt hy_pos, smul_smul,
        show Real.exp (m * Real.log (ρ t y)) = ρ t y ^ m by
          rw [Real.rpow_def_of_pos hy_pos, mul_comm]]
      congr 1; rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hy_pos, sub_eq_add_neg]
    rw [hexp.deriv_eq, hgrad.fderiv_eq, ← laplacian_eq_trace_fderiv_gradient]
    exact hpde t ht x hx
  · have hxU' := hΩU' (frontier_subset_closure hx.1)
    have hx_pos := hpos' t (hTI' ht) x hxU'
    have hρt := differentiableAt_space_of_contDiffOn one_ne_zero hU'
      (contDiffOn_space_of_uncurry (hρ1.mono (prod_mono hII' hUU')) (hTI' ht)) hxU'
    have hbc_pt := hbc t ht i x hx
    rw [gradient_rpow_const_at hρt hx_pos, real_inner_smul_left, mul_eq_zero] at hbc_pt
    rw [gradient_log_at hρt hx_pos, real_inner_smul_left,
      hbc_pt.resolve_left (mul_ne_zero hm.ne' (Real.rpow_pos_of_pos hx_pos _).ne'), mul_zero]
  · have h0pos := hpos 0 ⟨le_rfl, hT⟩ x (subset_closure hx)
    dsimp only; rw [hic x hx] at h0pos ⊢; exact ⟨h0pos, rfl⟩

/-- Instantaneous zero time derivative of total mass for a log-density PME solution. -/
theorem hasDerivAt_mass_of_isLogDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsLogDensityPME ν c m T u ρ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s ↦ ∫ x in openPolyhedron ν c, Real.exp (u s x)) 0 t := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hu1, hu2, hpde, hbc, -⟩
  have hcd_exp : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ Real.exp (u s x)) (I ×ˢ U) :=
    contDiff_exp.comp_contDiffOn hu1
  have hflux_cd : ContDiffOn ℝ 1 (fun y ↦ (m * Real.exp (m * u t y)) • ∇ (u t) y) U :=
    (contDiffOn_const.mul (contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul ((hu2 t (hTI ht)).of_le (by norm_num))))).smul
      (contDiffOn_gradient_of_contDiffOn_two hU (hu2 t (hTI ht)))
  exact hasDerivAt_mass_of_flux hν hdist hbdd hI hU hΩU (hTI ht) hcd_exp hflux_cd
    (fun x hx ↦ sub_eq_zero.mp (hpde t ht x hx))
    fun i x hx ↦ by rw [real_inner_smul_left, hbc t ht i x hx, mul_zero]

/-- **Mass conservation for the log-density PME:**
`∫_Ω exp(u(t, x)) dx = ∫_Ω ρ₀(x) dx` for every `t ∈ [0, T]`. -/
theorem mass_conservation_of_isLogDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsLogDensityPME ν c m T u ρ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in openPolyhedron ν c, Real.exp (u t x) = ∫ x in openPolyhedron ν c, ρ₀ x := by
  refine eq_setIntegral_zero_of_hasDerivAt_zero (isOpen_openPolyhedron ν c).measurableSet
    (fun s hs ↦ hasDerivAt_mass_of_isLogDensityPME hν hdist hbdd hsol hs) (fun x hx ↦ ?_) ht
  rcases hsol with ⟨-, -, -, -, -, -, -, -, -, -, hic⟩
  rw [(hic x hx).2, Real.exp_log (hic x hx).1]

/-- **Energy dissipation identity for the log-density PME:**
`d/dt E(t) = -∫_Ω m exp(u(t, x))^m ‖∇u(t, x)‖^2 dx` at every `t ∈ [0, T]`. -/
theorem hasDerivAt_logDensityEnergy_of_isLogDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsLogDensityPME ν c m T u ρ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (logDensityEnergy (openPolyhedron ν c) u)
      (-∫ x in openPolyhedron ν c, m * Real.exp (u t x) ^ m * ‖∇ (u t) x‖ ^ 2) t := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hu1, hu2, hpde, hbc, -⟩
  rw [show logDensityEnergy (openPolyhedron ν c) u =
    fun s ↦ ∫ x in openPolyhedron ν c, Real.exp (u s x) * (u s x - 1) from
    funext (logDensityEnergy_def (openPolyhedron ν c) u)]
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (m * Real.exp (m * u t y)) • ∇ (u t) y
  have hF_cd : ContDiffOn ℝ 1 F U :=
    (contDiffOn_const.mul (contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul ((hu2 t (hTI ht)).of_le (by norm_num))))).smul
      (contDiffOn_gradient_of_contDiffOn_two hU (hu2 t (hTI ht)))
  refine hasDerivAt_energy_of_div_eq hν hdist hbdd hI hU hΩU (hTI ht)
    ((contDiff_exp.comp_contDiffOn hu1).mul (hu1.sub contDiffOn_const))
    (((hu2 t (hTI ht)).of_le (by norm_num)).smul hF_cd)
    (fun i x hx ↦ by
      rw [Pi.smul_apply', real_inner_smul_left, show ⟪F x, ν i⟫_ℝ = 0 by
        simp only [F, real_inner_smul_left, hbc t ht i x hx, mul_zero], mul_zero])
    ((continuousOn_const.mul ((continuous_exp.continuousOn.comp (hu2 t (hTI ht)).continuousOn
      (mapsTo_univ _ _)).rpow_const fun _ _ ↦ Or.inl (Real.exp_pos _).ne')).mul
      ((continuousOn_gradient_of_contDiffOn_one hU
        (contDiffOn_space_of_uncurry hu1 (hTI ht))).norm.pow 2))
    fun x hx ↦ ?_
  have hxU : x ∈ U := hΩU (subset_closure hx)
  have hut := (hasFDerivAt_time_slice_of_uncurry hI hU hu1 (hTI ht) hxU).differentiableAt
  have hexp_d : HasDerivAt (fun s ↦ Real.exp (u s x))
      (Real.exp (u t x) * deriv (fun s ↦ u s x) t) t := hut.hasDerivAt.exp
  have hprod_d : HasDerivAt (fun s ↦ Real.exp (u s x) * (u s x - 1))
      (u t x * (Real.exp (u t x) * deriv (fun s ↦ u s x) t)) t :=
    (hexp_d.mul (hut.hasDerivAt.sub_const 1)).congr_deriv (by ring)
  rw [hprod_d.deriv, ← hexp_d.deriv, sub_eq_zero.mp (hpde t ht x hx),
    show (u t • F) = fun y ↦ u t y • F y from funext fun _ ↦ Pi.smul_apply' _ _ _,
    trace_fderiv_smul (differentiableAt_space_of_contDiffOn (by norm_num) hU (hu2 t (hTI ht)) hxU)
      ((hF_cd.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU))]
  congr 1; rw [← inner_gradient_left]
  simp only [F, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.exp_mul, mul_comm m]

/-- **Energy dissipation monotonicity (`m ≥ 0`):** `logDensityEnergy Ω u` is antitone on
`[0, T]`. -/
theorem logDensityEnergy_antitone_of_isLogDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} (hm : 0 ≤ m) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsLogDensityPME ν c m T u ρ₀) :
    AntitoneOn (logDensityEnergy (openPolyhedron ν c) u) (Icc 0 T) :=
  antitoneOn_of_hasDerivAt_neg_setIntegral (isOpen_openPolyhedron ν c).measurableSet
    (fun _ ht ↦ hasDerivAt_logDensityEnergy_of_isLogDensityPME hν hdist hbdd hsol ht)
    fun _ _ _ _ ↦ mul_nonneg (mul_nonneg hm (Real.rpow_nonneg (Real.exp_pos _).le _)) (sq_nonneg _)

/-- **Mass conservation for the density PME:**
`∫_Ω ρ(t, x) dx = ∫_Ω ρ₀(x) dx` for every `t ∈ [0, T]`. -/
theorem mass_conservation_of_isDensityPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsDensityPME ν c m T ρ ρ₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in openPolyhedron ν c, ρ t x = ∫ x in openPolyhedron ν c, ρ₀ x := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, hρm2, -, hpde, hbc, hic⟩
  refine eq_setIntegral_zero_of_hasDerivAt_zero (isOpen_openPolyhedron ν c).measurableSet
    (fun s hs ↦ hasDerivAt_mass_of_flux hν hdist hbdd hI hU hΩU (hTI hs) hρ1
      (contDiffOn_gradient_of_contDiffOn_two hU (hρm2 s (hTI hs)))
      (fun x hx ↦ by
        rw [← laplacian_eq_trace_fderiv_gradient]; exact sub_eq_zero.mp (hpde s hs x hx))
      (hbc s hs)) hic ht

/-- **Darcy flux identity:** If `m > 1`, `ρ` is differentiable at `x`, `ρ x > 0`,
and `μ = pmePressure m ∘ ρ` near `x`, then `∇(ρ^m)(x) = ρ(x) ∇μ(x)`. -/
theorem gradient_rpow_eq_smul_gradient_pmePressure {d : ℕ} {m : ℝ} (hm : 1 < m)
    {ρ μ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρd : DifferentiableAt ℝ ρ x) (hpos : 0 < ρ x)
    (hμ : μ =ᶠ[𝓝 x] fun y ↦ pmePressure m (ρ y)) :
    ∇ (fun y ↦ ρ y ^ m) x = ρ x • ∇ μ x := by
  have hm1_ne : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hfd_μ : HasFDerivAt μ ((m * ρ x ^ (m - 2)) • fderiv ℝ ρ x) x := by
    have hp : HasDerivAt (fun r : ℝ ↦ m / (m - 1) * r ^ (m - 1))
        (m / (m - 1) * ((m - 1) * ρ x ^ (m - 1 - 1))) (ρ x) :=
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul (m / (m - 1))
    have hder : HasDerivAt (pmePressure m) (m * ρ x ^ (m - 2)) (ρ x) :=
      (hp.congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (pmePressure_def m r).symm)).congr_deriv
        (by rw [show m - 1 - 1 = m - 2 by ring]; field_simp)
    exact (hder.comp_hasFDerivAt x hρd.hasFDerivAt).congr_of_eventuallyEq hμ
  rw [gradient_rpow_const_at hρd hpos, gradient_eq_of_hasFDerivAt hfd_μ, smul_smul]
  congr 1
  calc m * ρ x ^ (m - 1) = m * (ρ x ^ (1 + (m - 2))) := by ring_nf
    _ = m * (ρ x ^ (1 : ℝ) * ρ x ^ (m - 2)) := by rw [Real.rpow_add hpos]
    _ = ρ x * (m * ρ x ^ (m - 2)) := by rw [Real.rpow_one]; ring

/-- **Equivalence (Density → Mixed):** Every positive density PME solution `ρ` (`m > 1`) induces
a mixed PME solution `(ρ, pmePressure m ∘ ρ, -∇μ)`. -/
theorem isMixedPME_of_isDensityPME {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {m T : ℝ} (hm : 1 < m)
    (hbdd : IsBounded (openPolyhedron ν c))
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsDensityPME ν c m T ρ ρ₀)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c), 0 < ρ t x) :
    IsMixedPME ν c m T ρ (fun t x ↦ pmePressure m (ρ t x))
      (fun t x ↦ -∇ (fun y ↦ pmePressure m (ρ t y)) x) ρ₀ := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, hρm2, -, hpde, hbc, hic⟩
  obtain ⟨I', U', hI', hU', hII', hUU', hTI', hΩU', hpos'⟩ :=
    exists_open_prod_pos_of_continuousOn hI hTI hU hΩU hbdd hρ1.continuousOn hpos
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hμ2 : ∀ t ∈ I', ContDiffOn ℝ 2 (fun x ↦ pmePressure m (ρ t x)) U' := fun t ht ↦ by
    have hp_pow : ContDiffOn ℝ 2 ((fun y : ℝ ↦ y ^ ((m - 1) / m)) ∘ fun x ↦ ρ t x ^ m) U' :=
      fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne
        (Real.rpow_pos_of_pos (hpos' t ht x hx) m).ne').contDiffWithinAt.comp x
        (((hρm2 t (hII' ht)).mono hUU') x hx) (mapsTo_univ _ _)
    exact (contDiffOn_const.mul hp_pow).congr fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [pmePressure_def, ← Real.rpow_mul (hpos' t ht x hx).le, mul_div_cancel₀ _ hm0]
  have hflux_eq : ∀ t ∈ I', ∀ x ∈ U',
      ρ t x • (-∇ (fun y ↦ pmePressure m (ρ t y)) x) = -∇ (fun y ↦ ρ t y ^ m) x :=
    fun t ht x hx ↦ by
      have hρt := differentiableAt_space_of_contDiffOn one_ne_zero hU'
        (contDiffOn_space_of_uncurry (hρ1.mono (prod_mono hII' hUU')) ht) hx
      rw [smul_neg, ← gradient_rpow_eq_smul_gradient_pmePressure hm hρt (hpos' t ht x hx)
        EventuallyEq.rfl]
  refine ⟨I', U', hI', hU', hTI', hΩU', hρ1.mono (prod_mono hII' hUU'),
    fun t ht ↦ (hμ2 t ht).of_le (by norm_num),
    fun t ht ↦ (contDiffOn_gradient_of_contDiffOn_two hU' (hμ2 t ht)).neg,
    fun t ht x hx ↦ (hpos' t (hTI' ht) x (hΩU' (subset_closure hx))).le,
    fun t ht x hx ↦ ?_, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl, fun t ht i x hx ↦ ?_, hic⟩
  · have heq : (fun y ↦ ρ t y • (-∇ (fun z ↦ pmePressure m (ρ t z)) y)) =ᶠ[𝓝 x]
        fun y ↦ -∇ (fun z ↦ ρ t z ^ m) y :=
      (hU'.eventually_mem (hΩU' (subset_closure hx))).mono (hflux_eq t (hTI' ht))
    rw [heq.fderiv_eq,
      show (fun y ↦ -∇ (fun z ↦ ρ t z ^ m) y) = -(∇ (fun z ↦ ρ t z ^ m)) from rfl,
      fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
      ← laplacian_eq_trace_fderiv_gradient]
    simpa only [← sub_eq_add_neg] using hpde t ht x hx
  · have hxU' : x ∈ U' := hΩU' (frontier_subset_closure hx.1)
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, ν i⟫_ℝ)
      (hflux_eq t (hTI' ht) x hxU')
    simp only [real_inner_smul_left, inner_neg_left, hbc t ht i x hx, neg_zero, mul_eq_zero]
      at hinner
    simpa only [inner_neg_left, neg_eq_zero] using
      hinner.resolve_left (hpos' t (hTI' ht) x hxU').ne'

/-- **Equivalence (Mixed → Density PDE & Flux):** Along a positive mixed PME solution `(ρ, μ, vel)`
with `m > 1`, `ρ` satisfies the density PME in `Ω` and `∇(ρ^m) = -(ρ vel)` on `closure Ω`. -/
theorem isMixedPME_pde_eq_density_pde {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {m T : ℝ} (hm : 1 < m)
    (hbdd : IsBounded (openPolyhedron ν c))
    {ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsMixedPME ν c m T ρ μ vel ρ₀)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c), 0 < ρ t x) :
    (∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c),
      ∇ (fun y ↦ ρ t y ^ m) x = -(ρ t x • vel t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ openPolyhedron ν c,
      deriv (fun s ↦ ρ s x) t - Δ (fun y ↦ ρ t y ^ m) x = 0) := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, hμ1, hvel1, -, hpde, hvel_eq, hμ_eq, -, -⟩
  obtain ⟨I', U', hI', hU', hII', hUU', hTI', hΩU', hpos'⟩ :=
    exists_open_prod_pos_of_continuousOn hI hTI hU hΩU hbdd hρ1.continuousOn hpos
  have hflux_closure : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c),
      ∇ (fun y ↦ ρ t y ^ m) x = -(ρ t x • vel t x) := fun t ht ↦ by
    have heq_open : EqOn (fun y ↦ ∇ (fun z ↦ ρ t z ^ m) y)
        (fun y ↦ -(ρ t y • vel t y)) (openPolyhedron ν c) := fun y hy ↦ by
      have hρt := differentiableAt_space_of_contDiffOn one_ne_zero hU'
        (contDiffOn_space_of_uncurry (hρ1.mono (prod_mono hII' hUU')) (hTI' ht))
        (hΩU' (subset_closure hy))
      dsimp only
      rw [gradient_rpow_eq_smul_gradient_pmePressure hm hρt
          (hpos' t (hTI' ht) y (hΩU' (subset_closure hy)))
          (((isOpen_openPolyhedron ν c).eventually_mem hy).mono fun z hz ↦ hμ_eq t ht z hz),
        eq_neg_of_add_eq_zero_right (hvel_eq t ht y hy), smul_neg]
    have hpow1 : ContDiffOn ℝ 1 (fun y ↦ ρ t y ^ m) U' := fun y hy ↦
      (Real.contDiffAt_rpow_const_of_ne (hpos' t (hTI' ht) y hy).ne').contDiffWithinAt.comp y
        ((contDiffOn_space_of_uncurry (hρ1.mono (prod_mono hII' hUU')) (hTI' ht)) y hy)
        (mapsTo_univ _ _)
    exact eqOn_closure_of_continuousOn heq_open
      ((continuousOn_gradient_of_contDiffOn_one hU' hpow1).mono hΩU')
      ((((contDiffOn_space_of_uncurry hρ1 (hTI ht)).continuousOn.smul
        (hvel1 t (hTI ht)).continuousOn).neg).mono hΩU)
  refine ⟨hflux_closure, fun t ht x hx ↦ ?_⟩
  have heq : ∇ (fun y ↦ ρ t y ^ m) =ᶠ[𝓝 x] -(fun y ↦ ρ t y • vel t y) :=
    ((isOpen_openPolyhedron ν c).eventually_mem hx).mono fun y hy ↦
      hflux_closure t ht y (subset_closure hy)
  rw [laplacian_eq_trace_fderiv_gradient, heq.fderiv_eq, fderiv_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg, sub_neg_eq_add]
  exact hpde t ht x hx

/-- **Mixed → Density Neumann BC:** Any positive mixed PME solution satisfies `⟨∇(ρ^m), ν_i⟩ = 0`
on every facet `Γ_i`. -/
theorem isMixedPME_neumann_rpow {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ} {m T : ℝ} (hm : 1 < m)
    (hbdd : IsBounded (openPolyhedron ν c))
    {ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsMixedPME ν c m T ρ μ vel ρ₀)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (openPolyhedron ν c), 0 < ρ t x) :
    ∀ t ∈ Icc 0 T, ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i,
      ⟪∇ (fun y ↦ ρ t y ^ m) x, ν i⟫_ℝ = 0 := by
  have hflux := (isMixedPME_pde_eq_density_pde hm hbdd hsol hpos).1
  rcases hsol with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hbc, -⟩
  intro t ht i x hx
  rw [hflux t ht x (frontier_subset_closure hx.1), inner_neg_left, real_inner_smul_left,
    hbc t ht i x hx, mul_zero, neg_zero]

/-- **Mass conservation for the mixed PME:**
`∫_Ω ρ(t, x) dx = ∫_Ω ρ₀(x) dx` for every `t ∈ [0, T]`. -/
theorem mass_conservation_of_isMixedPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} {ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsMixedPME ν c m T ρ μ vel ρ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in openPolyhedron ν c, ρ t x = ∫ x in openPolyhedron ν c, ρ₀ x := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, -, hvel1, -, hpde, -, -, hbc, hic⟩
  refine eq_setIntegral_zero_of_hasDerivAt_zero (isOpen_openPolyhedron ν c).measurableSet
    (fun s hs ↦ hasDerivAt_mass_of_flux hν hdist hbdd hI hU hΩU (hTI hs) hρ1
      ((contDiffOn_space_of_uncurry hρ1 (hTI hs)).smul (hvel1 s (hTI hs))).neg
      (fun x hx ↦ by
        change deriv (fun τ ↦ ρ τ x) s = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (-(fun y ↦ ρ s y • vel s y)) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        rw [fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg, eq_neg_iff_add_eq_zero]
        exact hpde s hs x hx)
      fun i x hx ↦ by
        change ⟪-(ρ s x • vel s x), ν i⟫_ℝ = 0
        rw [inner_neg_left, real_inner_smul_left, hbc s hs i x hx, mul_zero, neg_zero]) hic ht

/-- **Physical energy dissipation identity for the mixed PME:** For `m > 1`,
`d/dt ∫_Ω (ρ^m / (m - 1)) dx = -∫_Ω ρ ‖vel‖^2 dx` at every `t ∈ [0, T]`. -/
theorem hasDerivAt_mixedEnergy_of_isMixedPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} (hm : 1 < m) {ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsMixedPME ν c m T ρ μ vel ρ₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (mixedEnergy (openPolyhedron ν c) m ρ)
      (-∫ x in openPolyhedron ν c, ρ t x * ‖vel t x‖ ^ 2) t := by
  rcases hsol with ⟨I, U, hI, hU, hTI, hΩU, hρ1, hμ1, hvel1, -, hpde, hvel_eq, hμ_eq, hbc, -⟩
  rw [show mixedEnergy (openPolyhedron ν c) m ρ =
    fun s ↦ ∫ x in openPolyhedron ν c, mixedEnergyDensity m (ρ s x) from
    funext (mixedEnergy_def (openPolyhedron ν c) m ρ)]
  have hpow1 : ContDiff ℝ 1 (mixedEnergyDensity m) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hm.le)).div_const (m - 1)
  have hf_cd : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ mixedEnergyDensity m (ρ s x))
      (I ×ˢ U) := hpow1.comp_contDiffOn hρ1
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ρ t y • vel t y
  have hF_cd : ContDiffOn ℝ 1 F U :=
    (contDiffOn_space_of_uncurry hρ1 (hTI ht)).smul (hvel1 t (hTI ht))
  refine hasDerivAt_energy_of_div_eq hν hdist hbdd hI hU hΩU (hTI ht) hf_cd
    (((hμ1 t (hTI ht)).smul hF_cd).neg)
    (fun i x hx ↦ by
      change ⟪-(μ t x • F x), ν i⟫_ℝ = 0
      rw [inner_neg_left, real_inner_smul_left, show ⟪F x, ν i⟫_ℝ = 0 by
        simp only [F, real_inner_smul_left, hbc t ht i x hx, mul_zero], mul_zero, neg_zero])
    ((contDiffOn_space_of_uncurry hρ1 (hTI ht)).continuousOn.mul
      ((hvel1 t (hTI ht)).continuousOn.norm.pow 2))
    fun x hx ↦ ?_
  have hxU : x ∈ U := hΩU (subset_closure hx)
  have hut := (hasFDerivAt_time_slice_of_uncurry hI hU hρ1 (hTI ht) hxU).differentiableAt
  have hU_deriv : deriv (fun s ↦ mixedEnergyDensity m (ρ s x)) t =
      μ t x * deriv (fun s ↦ ρ s x) t := by
    rw [show (fun s ↦ mixedEnergyDensity m (ρ s x)) =
        mixedEnergyDensity m ∘ fun s ↦ ρ s x from rfl,
      ((hasDerivAt_mixedEnergyDensity hm (ρ t x)).comp t hut.hasDerivAt).deriv, ← hμ_eq t ht x hx]
  have hgrad_pt : fderiv ℝ (μ t) x (F x) = -(ρ t x * ‖vel t x‖ ^ 2) := by
    rw [← inner_gradient_left, eq_neg_of_add_eq_zero_right (hvel_eq t ht x hx)]
    simp only [F, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hU_deriv, eq_neg_of_add_eq_zero_left (hpde t ht x hx),
    show (fun x ↦ -(μ t • F) x) = -(fun y ↦ μ t y • F y) from rfl,
    fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
    trace_fderiv_smul (differentiableAt_space_of_contDiffOn one_ne_zero hU (hμ1 t (hTI ht)) hxU)
      ((hF_cd.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)),
    hgrad_pt]
  ring

/-- **Physical energy dissipation monotonicity for the mixed PME:** For `m > 1`, `mixedEnergy`
is antitone on `[0, T]`. -/
theorem mixedEnergy_antitone_of_isMixedPME {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {m T : ℝ} (hm : 1 < m) {ρ μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsMixedPME ν c m T ρ μ vel ρ₀) :
    AntitoneOn (mixedEnergy (openPolyhedron ν c) m ρ) (Icc 0 T) := by
  have hnonneg : ∀ t ∈ Ico 0 T, ∀ x ∈ openPolyhedron ν c, 0 ≤ ρ t x := by
    rcases hsol with ⟨-, -, -, -, -, -, -, -, -, hnn, -, -, -, -, -⟩
    exact fun t ht x hx ↦ hnn t (Ico_subset_Icc_self ht) x hx
  exact antitoneOn_of_hasDerivAt_neg_setIntegral (isOpen_openPolyhedron ν c).measurableSet
    (fun _ ht ↦ hasDerivAt_mixedEnergy_of_isMixedPME hν hdist hbdd hm hsol ht)
    fun t ht x hx ↦ mul_nonneg (hnonneg t ht x hx) (sq_nonneg _)

end ContinuousProperties

/-! ### 3. Non-Vacuous Positive Witnesses on Bounded Unit Cubes -/

section ContinuousWitnesses

/-- Spatially non-constant Neumann heat mode `2 + exp(-π^2 t) cos(π x₀)` on `(0, 1)^(n + 1)`. -/
def neumannHeatMode (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  2 + Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0)

/-- Definitional unfolding of `neumannHeatMode`. -/
theorem neumannHeatMode_def (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    neumannHeatMode n t x = 2 + Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0) := rfl

private lemma neumannHeatMode_pos {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 < neumannHeatMode n t x := by
  have hexp : Real.exp (-Real.pi ^ 2 * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht)
  have hprod : -1 ≤ Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0) :=
    (mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (Real.exp_pos _).le).trans' (by linarith)
  rw [neumannHeatMode_def]; linarith

private lemma hasDerivAt_neumannHeatMode_time (n : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasDerivAt (fun s ↦ neumannHeatMode n s x)
      (-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0)) t := by
  have h1 : HasDerivAt (fun s ↦ -Real.pi ^ 2 * s) (-Real.pi ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (-Real.pi ^ 2)
  exact ((hasDerivAt_const t (2 : ℝ)).add (h1.exp.mul_const (Real.cos (Real.pi * x 0)))
    ).congr_deriv (by simp [mul_assoc, mul_comm])

private lemma gradient_neumannHeatMode (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∇ (neumannHeatMode n t) x =
      (-Real.pi * Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * x 0)) •
        EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  let p₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
      (Real.pi • p₀) x :=
    (Real.pi • p₀).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [p₀])
  have hcos1 : HasFDerivAt (Real.cos ∘ fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
      ((-Real.sin (Real.pi * x 0)) • (Real.pi • p₀)) x :=
    (Real.hasDerivAt_cos (Real.pi * x 0)).comp_hasFDerivAt x hlin
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.cos (Real.pi * y 0))
      ((-Real.sin (Real.pi * x 0) * Real.pi) • p₀) x := by
    simpa only [Function.comp_def] using hcos1.congr_fderiv (by ext v; simp [smul_apply, p₀]; ring)
  have htot : HasFDerivAt (neumannHeatMode n t)
      ((-Real.pi * Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * x 0)) • p₀) x :=
    ((hcos.const_mul (Real.exp (-Real.pi ^ 2 * t))).const_add 2).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul, p₀]; ring)
  refine (toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).injective ?_
  rw [toDual_gradient, htot.fderiv]; ext v; simp [p₀, EuclideanSpace.inner_single_left]

private lemma laplacian_neumannHeatMode (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Δ (neumannHeatMode n t) x =
      -Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0) := by
  let p₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
      (Real.pi • p₀) x :=
    (Real.pi • p₀).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [p₀])
  have hsin1 : HasFDerivAt (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.pi * y 0)
      ((Real.cos (Real.pi * x 0)) • (Real.pi • p₀)) x :=
    (Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x hlin
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.sin (Real.pi * y 0))
      ((Real.cos (Real.pi * x 0) * Real.pi) • p₀) x := by
    simpa only [Function.comp_def] using hsin1.congr_fderiv (by ext v; simp [smul_apply, p₀]; ring)
  have hcoeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      -Real.pi * Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * y 0))
      ((-Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) * Real.cos (Real.pi * x 0)) • p₀) x :=
    (hsin.const_mul (-Real.pi * Real.exp (-Real.pi ^ 2 * t))).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul, p₀]; ring)
  have hfd_grad := hcoeff.smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [laplacian_eq_trace_fderiv_gradient,
    show ∇ (neumannHeatMode n t) = fun y ↦
      (-Real.pi * Real.exp (-Real.pi ^ 2 * t) * Real.sin (Real.pi * y 0)) •
        EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) from funext (gradient_neumannHeatMode n t),
    hfd_grad.fderiv, LinearMap.trace_eq_sum_inner _ b, Finset.sum_eq_single 0]
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, real_inner_smul_right, p₀, PiLp.proj_apply,
      ← EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ 0]
    rw [← EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ (b 0) 0, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0]; ring
  · intro j _ hj
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, real_inner_smul_right, p₀, PiLp.proj_apply,
      ← EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ 0]
    rw [← EuclideanSpace.basisFun_inner (Fin (n + 1)) ℝ (b j) 0, b.orthonormal.2 hj.symm]; ring
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Non-vacuous, spatially non-constant solution witness for `IsDensityPME` at `m = 1` on
`(0, 1)^(n + 1)`. -/
theorem isDensityPME_neumannHeatMode (n : ℕ) {T : ℝ} :
    IsDensityPME (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) 1 T
      (neumannHeatMode n) (neumannHeatMode n 0) := by
  let p₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcd_uncurry : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
      neumannHeatMode n p.1 p.2) :=
    contDiff_const.add ((contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (contDiff_cos.comp (contDiff_const.mul (p₀.contDiff.comp contDiff_snd))))
  have hrpow1 : ∀ s : ℝ, (fun y ↦ neumannHeatMode n s y ^ (1 : ℝ)) = neumannHeatMode n s :=
    fun _ ↦ funext fun _ ↦ Real.rpow_one _
  refine ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
    (hcd_uncurry.of_le (by norm_num)).contDiffOn,
    fun t _ ↦ by rw [hrpow1]; exact
      ((hcd_uncurry.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)).contDiffOn,
    fun t ht x _ ↦ (neumannHeatMode_pos ht.1 x).le,
    fun t _ x _ ↦ by
      rw [hrpow1, (hasDerivAt_neumannHeatMode_time n t x).deriv, laplacian_neumannHeatMode,
        sub_self],
    fun t _ i x hx ↦ ?_, fun _ _ ↦ rfl⟩
  rw [hrpow1, gradient_neumannHeatMode, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  rcases i with j | j <;> by_cases hj : j = 0
  · subst hj
    have hx0 : x 0 = 1 := by
      have hmem : ⟪x, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ = 1 :=
        mem_polyhedronHyperplane_iff.mp hx.2
      simpa [EuclideanSpace.inner_single_right] using hmem
    simp [hx0, Real.sin_pi]
  · have h0 : unitCubeNormal (n + 1) (Sum.inl j) 0 = 0 := by
      change EuclideanSpace.single j (1 : ℝ) 0 = 0; simp [hj]
    rw [h0, mul_zero]
  · subst hj
    have hx0 : x 0 = 0 := by
      have hmem : ⟪x, -EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ = 0 :=
        mem_polyhedronHyperplane_iff.mp hx.2
      simpa [EuclideanSpace.inner_single_right] using hmem
    simp [hx0, Real.sin_zero]
  · have h0 : unitCubeNormal (n + 1) (Sum.inr j) 0 = 0 := by
      change (-EuclideanSpace.single j (1 : ℝ)) 0 = 0; simp [hj]
    rw [h0, mul_zero]

/-- Non-vacuous, spatially non-constant solution witness for `IsLogDensityPME` at `m = 1` on
`(0, 1)^(n + 1)` via `u = log(neumannHeatMode n)`. -/
theorem isLogDensityPME_neumannHeatMode (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IsLogDensityPME (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) 1 T
      (fun t x ↦ Real.log (neumannHeatMode n t x)) (neumannHeatMode n 0) :=
  isLogDensityPME_log_of_isDensityPME zero_lt_one hT
    (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).2
    (isDensityPME_neumannHeatMode n) fun _ ht x _ ↦ neumannHeatMode_pos ht.1 x

/-- Positive constant equilibrium witness for `IsDensityPME` on `(0, 1)^(n + 1)`. -/
theorem isDensityPME_const_unitCube (n : ℕ) {m T c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsDensityPME (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) m T
      (fun _ _ ↦ c₀) (fun _ ↦ c₀) :=
  ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, contDiffOn_const,
    fun _ _ ↦ contDiffOn_const, fun _ _ _ _ ↦ hc₀.le, fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Positive constant equilibrium witness for `IsLogDensityPME` on `(0, 1)^(n + 1)`. -/
theorem isLogDensityPME_const_unitCube (n : ℕ) {m T c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsLogDensityPME (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) m T
      (fun _ _ ↦ Real.log c₀) (fun _ ↦ c₀) :=
  ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, contDiffOn_const,
    fun _ _ ↦ contDiffOn_const, fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ ⟨hc₀, rfl⟩⟩

/-- Positive constant equilibrium witness for `IsMixedPME` on `(0, 1)^(n + 1)`. -/
theorem isMixedPME_const_unitCube (n : ℕ) {m T c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsMixedPME (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)) m T
      (fun _ _ ↦ c₀) (fun _ _ ↦ pmePressure m c₀) (fun _ _ ↦ 0) (fun _ ↦ c₀) :=
  ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _, contDiffOn_const,
    fun _ _ ↦ contDiffOn_const, fun _ _ ↦ contDiffOn_const, fun _ _ _ _ ↦ hc₀.le,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩

end ContinuousWitnesses

end Papers.arxiv_2303_14216
