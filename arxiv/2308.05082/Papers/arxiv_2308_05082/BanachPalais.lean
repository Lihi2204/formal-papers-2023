module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.SymmetricCriticality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Banach-Space Palais Principle of Symmetric Criticality

This module establishes Palais's Principle of Symmetric Criticality for any `T`-periodic strongly
continuous action of `(ℝ, +)` by linear isometry equivalences on a real Banach space `W`, via
periodic Haar averaging (`CircleIsometricAction.haarAverage`,
`palais_symmetricCriticality_banach`), specializing `TauCeti.isometricFixedSubspace` for
Appendix D (`Appendix.tex` `\label{sec:ProofPalaisTW}`).

## Main declarations

- `Papers.arxiv_2308_05082.CircleIsometricAction`: strongly continuous `T`-periodic linear
  isometry action of `ℝ` on a real normed space.
- `Papers.arxiv_2308_05082.CircleIsometricAction.fixedSubspace`: closed fixed-point subspace.
- `Papers.arxiv_2308_05082.CircleIsometricAction.haarAverage`: periodic Haar averaging projector.
- `Papers.arxiv_2308_05082.palais_symmetricCriticality_banach`,
  `Papers.arxiv_2308_05082.palais_symmetricCriticality_banach_iff_forall`,
  `Papers.arxiv_2308_05082.hasFDerivAt_restrict_fixedSubspace`: Banach-space Palais symmetric
  criticality equivalences and restricted derivative formula.

## Source correspondence

* `Appendix.tex`, `\label{sec:ProofPalaisTW}` (lines 299–325), proving Palais's Principle of
  Symmetric Criticality for compact circle isometric actions on Banach spaces.

## Formalization Notes

None.
-/


@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

/-! ### Part 1: Banach-Space Palais's Principle of Symmetric Criticality -/

section BanachPalais

/-- A `T`-periodic strongly continuous action of `(ℝ, +)` by linear isometry equivalences on a
real normed space `W` (equivalently, a continuous isometric representation of the compact circle
group `ℝ / Tℤ`). -/
@[ext]
structure CircleIsometricAction (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The positive period `T > 0` of the circle action. -/
  period : ℝ
  /-- Positivity of the period. -/
  period_pos : 0 < period
  /-- The family of linear isometry equivalences `ρ(s) : W ≃ₗᵢ[ℝ] W`. -/
  act : ℝ → (W ≃ₗᵢ[ℝ] W)
  /-- Identity axiom: `ρ(0) = id`. -/
  act_zero : ∀ v : W, act 0 v = v
  /-- Group action homomorphism law: `ρ(s₁ + s₂) v = ρ(s₁) (ρ(s₂) v)`. -/
  act_add : ∀ s₁ s₂ : ℝ, ∀ v : W, act (s₁ + s₂) v = act s₁ (act s₂ v)
  /-- Periodicity: `ρ(s + T) = ρ(s)`. -/
  act_periodic : ∀ s : ℝ, ∀ v : W, act (s + period) v = act s v
  /-- Strong continuity: each orbit `s ↦ ρ(s) v` is continuous. -/
  continuous_orbit : ∀ v : W, Continuous (fun s : ℝ ↦ act s v)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The closed subspace `Σ = {u ∈ W | ∀ s, ρ(s) u = u}` of vectors fixed by a circle action,
specializing `TauCeti.isometricFixedSubspace`. -/
def CircleIsometricAction.fixedSubspace (ρ : CircleIsometricAction W) : Submodule ℝ W :=
  TauCeti.isometricFixedSubspace ρ.act

theorem CircleIsometricAction.fixedSubspace_def (ρ : CircleIsometricAction W) :
    ρ.fixedSubspace = TauCeti.isometricFixedSubspace ρ.act := rfl

@[simp, grind =]
theorem CircleIsometricAction.mem_fixedSubspace_iff (ρ : CircleIsometricAction W) {u : W} :
    u ∈ ρ.fixedSubspace ↔ ∀ s : ℝ, ρ.act s u = u := Iff.rfl

/-- The fixed-point subspace of a circle isometric action is closed. -/
theorem CircleIsometricAction.isClosed_fixedSubspace (ρ : CircleIsometricAction W) :
    IsClosed (ρ.fixedSubspace : Set W) :=
  TauCeti.isClosed_isometricFixedSubspace ρ.act

/-- The Haar averaging operator `P(v) = (1 / T) ∫₀ᵀ ρ(s) v ds` on a real Banach space `W`. -/
noncomputable def CircleIsometricAction.haarAverage (ρ : CircleIsometricAction W) (v : W) : W :=
  ρ.period⁻¹ • ∫ s in (0 : ℝ)..ρ.period, ρ.act s v

theorem CircleIsometricAction.haarAverage_def (ρ : CircleIsometricAction W) (v : W) :
    ρ.haarAverage v = ρ.period⁻¹ • ∫ s in (0 : ℝ)..ρ.period, ρ.act s v := rfl

/-- For any `v : W`, the Haar average `P(v)` lies in the fixed-point subspace `Σ`. -/
theorem CircleIsometricAction.haarAverage_mem_fixedSubspace [CompleteSpace W]
    (ρ : CircleIsometricAction W) (v : W) :
    ρ.haarAverage v ∈ ρ.fixedSubspace := by
  intro r
  rw [haarAverage_def, map_smul]
  congr 1
  have hcomm :
      ρ.act r (∫ s in (0 : ℝ)..ρ.period, ρ.act s v) =
        ∫ s in (0 : ℝ)..ρ.period, ρ.act r (ρ.act s v) :=
    ((ρ.act r).toLinearIsometry.intervalIntegral_comp_comm (fun s ↦ ρ.act s v)).symm
  rw [hcomm]
  have hadd : (fun s : ℝ ↦ ρ.act r (ρ.act s v)) = fun s : ℝ ↦ ρ.act (s + r) v := by
    ext s; rw [← ρ.act_add, add_comm]
  rw [hadd, intervalIntegral.integral_comp_add_right (f := fun s : ℝ ↦ ρ.act s v) r]
  have hper : Function.Periodic (fun s : ℝ ↦ ρ.act s v) ρ.period := fun s ↦ ρ.act_periodic s v
  simpa [add_comm] using hper.intervalIntegral_add_eq r 0

/-- At a fixed point `u ∈ Σ`, the Fréchet derivative of a `ρ`-invariant functional `S : W → ℝ`
is `ρ`-invariant: `f' (ρ(s) v) = f' v`. -/
theorem CircleIsometricAction.fderiv_invariant {ρ : CircleIsometricAction W} {S : W → ℝ}
    {f' : W →L[ℝ] ℝ} {u : W} (hinv : ∀ s : ℝ, ∀ w : W, S (ρ.act s w) = S w)
    (hu : u ∈ ρ.fixedSubspace) (hf' : HasFDerivAt S f' u) (s : ℝ) (v : W) :
    f' (ρ.act s v) = f' v :=
  TauCeti.fderiv_apply_isometric_eq hinv hu hf' s v

/-- A `ρ`-invariant continuous linear functional `f' : W →L[ℝ] ℝ` satisfies `f' (P v) = f' v`. -/
theorem CircleIsometricAction.apply_haarAverage_of_invariant [CompleteSpace W]
    (ρ : CircleIsometricAction W) (f' : W →L[ℝ] ℝ)
    (hf'_inv : ∀ s : ℝ, ∀ v : W, f' (ρ.act s v) = f' v) (v : W) :
    f' (ρ.haarAverage v) = f' v := by
  rw [haarAverage_def, map_smul]
  have hint : IntervalIntegrable (fun s : ℝ ↦ ρ.act s v) volume 0 ρ.period :=
    (ρ.continuous_orbit v).intervalIntegrable 0 ρ.period
  rw [← f'.intervalIntegral_comp_comm hint]
  have hconst : (fun s : ℝ ↦ f' (ρ.act s v)) = fun _ ↦ f' v := funext fun s ↦ hf'_inv s v
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ ρ.period_pos.ne', one_mul]

/-- **Banach-space Palais's Principle of Symmetric Criticality.**
Let `W` be a real Banach space equipped with a `T`-periodic strongly continuous isometric action
`ρ`, and let `S : W → ℝ` be a `ρ`-invariant functional with Fréchet derivative `f'` at a fixed
point `u ∈ Σ`. Then `u` is a stationary point of `S` on `W` if and only if `u` is a stationary
point of the restricted functional `S|_Σ` on `Σ`. -/
theorem palais_symmetricCriticality_banach [CompleteSpace W] (ρ : CircleIsometricAction W)
    {S : W → ℝ} {f' : W →L[ℝ] ℝ} {u : W}
    (hinv : ∀ s : ℝ, ∀ w : W, S (ρ.act s w) = S w)
    (hu : u ∈ ρ.fixedSubspace) (hf' : HasFDerivAt S f' u) :
    f' = 0 ↔ f'.comp ρ.fixedSubspace.subtypeL = 0 := by
  constructor
  · intro hf0; simp [hf0]
  · intro hres
    ext v
    have hinv_f' : ∀ s : ℝ, ∀ w : W, f' (ρ.act s w) = f' w :=
      fun s w ↦ ρ.fderiv_invariant hinv hu hf' s w
    rw [← ρ.apply_haarAverage_of_invariant f' hinv_f' v]
    have hmem : ρ.haarAverage v ∈ ρ.fixedSubspace := ρ.haarAverage_mem_fixedSubspace v
    simpa using DFunLike.congr_fun hres ⟨ρ.haarAverage v, hmem⟩

/-- Test-vector form of Banach-space Palais's Principle of Symmetric Criticality. -/
theorem palais_symmetricCriticality_banach_iff_forall [CompleteSpace W]
    (ρ : CircleIsometricAction W) {S : W → ℝ} {f' : W →L[ℝ] ℝ} {u : W}
    (hinv : ∀ s : ℝ, ∀ w : W, S (ρ.act s w) = S w)
    (hu : u ∈ ρ.fixedSubspace) (hf' : HasFDerivAt S f' u) :
    f' = 0 ↔ ∀ v ∈ ρ.fixedSubspace, f' v = 0 := by
  rw [palais_symmetricCriticality_banach ρ hinv hu hf', ContinuousLinearMap.ext_iff]
  simp

/-- Restricting a Fréchet-differentiable functional `S : W → ℝ` to `ρ.fixedSubspace` has Fréchet
derivative `f'.comp ρ.fixedSubspace.subtypeL`. -/
theorem hasFDerivAt_restrict_fixedSubspace (ρ : CircleIsometricAction W) {S : W → ℝ}
    {f' : W →L[ℝ] ℝ} {u : W} (hu : u ∈ ρ.fixedSubspace) (hf' : HasFDerivAt S f' u) :
    HasFDerivAt (fun w : ρ.fixedSubspace ↦ S w)
      (f'.comp ρ.fixedSubspace.subtypeL) ⟨u, hu⟩ :=
  TauCeti.hasFDerivAt_restrict_isometricFixedSubspace hu hf'

end BanachPalais

end Papers.arxiv_2308_05082
