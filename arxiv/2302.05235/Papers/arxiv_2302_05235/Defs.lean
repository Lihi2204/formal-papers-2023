module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Foundations and Step Operators for Multiple-Relaxation Runge–Kutta Methods

Core mathematical definitions and basic invariance properties from Sections 1–3 of
Biswas and Ketcheson (`arXiv:2302.05235`):
- non-autonomous ODE initial-value problems and smooth conserved quantities
  (`∇ G(u)^T f(t, u) = 0`),
- single-invariant relaxation Runge–Kutta (RRK) updates and exact reduction of `ℓ = 1` MRRK to RRK,
- multiple-relaxation Runge–Kutta (MRRK) conservation equations and linear/affine/space–time
  invariant preservation,
- the divided-difference map `g(Δt, γ)` used in the local existence analysis.

## Main declarations

- `IsODEIVP`, `IsConservedInvariantOn`, `IsConservedInvariantOn.hasDerivAt_comp`,
  `IsConservedInvariantOn.eq_on_convex`, `IsConservedInvariantOn.eq_on_uIcc`,
  `isConservedInvariantOn_pi_iff`.
- `rrkTime`, `rrkUpdate`, `rrkUpdate_one`, `rrkUpdate_preserves_affine`,
  `rrkUpdate_preserves_linear`.
- `HasMRRKConservation`, `mrrkUpdate_finOne_eq_rrkUpdate`, `mrrkTotalTime_finOne_eq_rrkTime`,
  `mrrkLinearInvariant_preserved`, `mrrkAffineInvariant_preserved`,
  `mrrkSpaceTimeInvariant_preserved_iff`, `mrrkDivDiff`, `mrrkDivDiffEuc`,
  `mrrkDivDiff_eq_zero_iff`, `mrrkDivDiffEuc_eq_zero_iff`,
  `mrrkUpdate_sub_baseline_eq_sum_diff`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 1 (`body.tex:41-47`, ): `IsODEIVP`, `IsConservedInvariantOn`,
    `IsConservedInvariantOn.eq_on_convex`, `IsConservedInvariantOn.eq_on_uIcc`.
  - Section 2 (`body.tex:97-115`, , ,
    ): `rrkTime`, `rrkUpdate`, `rrkUpdate_one`,
    `rrkUpdate_preserves_linear`.
  - Section 3 (`body.tex:141-160`, , ,
    ): `HasMRRKConservation`, `mrrkUpdate_finOne_eq_rrkUpdate`,
    `mrrkTotalTime_finOne_eq_rrkTime`, `mrrkLinearInvariant_preserved`,
    `mrrkAffineInvariant_preserved`, `mrrkSpaceTimeInvariant_preserved_iff`,
    `mrrkUpdate_sub_baseline_eq_sum_diff`.
  - Section 4 setup (`body.tex:181-184`, ): `mrrkDivDiff`,
    `mrrkDivDiffEuc`, `mrrkDivDiff_eq_zero_iff`, `mrrkDivDiffEuc_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05235

open NumericalAnalysis (EmbeddedButcherSet)

section ODEInvariants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A curve `u : ℝ → E` solves the initial-value problem `u'(t) = f(t, u(t))` on `J ⊆ ℝ` with
initial value `u(t₀) = u₀`. -/
@[expose] def IsODEIVP (f : ℝ → E → E) (t₀ : ℝ) (u₀ : E) (u : ℝ → E) (J : Set ℝ) : Prop :=
  u t₀ = u₀ ∧ ∀ t ∈ J, HasDerivAt u (f t (u t)) t

/-- Definitional unfolding of `IsODEIVP`. -/
lemma isODEIVP_def (f : ℝ → E → E) (t₀ : ℝ) (u₀ : E) (u : ℝ → E) (J : Set ℝ) :
    IsODEIVP f t₀ u₀ u J = (u t₀ = u₀ ∧ ∀ t ∈ J, HasDerivAt u (f t (u t)) t) := by rfl

/-- Characterization of `IsODEIVP`. -/
@[simp, grind =] lemma isODEIVP_iff {f : ℝ → E → E} {t₀ : ℝ} {u₀ : E} {u : ℝ → E}
    {J : Set ℝ} :
    IsODEIVP f t₀ u₀ u J ↔ u t₀ = u₀ ∧ ∀ t ∈ J, HasDerivAt u (f t (u t)) t := by exact Iff.rfl

/-- A differentiable map `G : E → W` is a conserved quantity of `u'(t) = f(t, u)` on
`D ⊆ ℝ × E` when `DG(u) f(t, u) = 0` at every `(t, u) ∈ D`. -/
@[expose] def IsConservedInvariantOn (G : E → W) (f : ℝ → E → E) (D : Set (ℝ × E)) : Prop :=
  ∀ p ∈ D, DifferentiableAt ℝ G p.2 ∧ fderiv ℝ G p.2 (f p.1 p.2) = 0

/-- Definitional unfolding of `IsConservedInvariantOn`. -/
lemma isConservedInvariantOn_def (G : E → W) (f : ℝ → E → E) (D : Set (ℝ × E)) :
    IsConservedInvariantOn G f D =
      ∀ p ∈ D, DifferentiableAt ℝ G p.2 ∧ fderiv ℝ G p.2 (f p.1 p.2) = 0 := by rfl

/-- Characterization of `IsConservedInvariantOn`. -/
@[simp, grind =] lemma isConservedInvariantOn_iff {G : E → W} {f : ℝ → E → E}
    {D : Set (ℝ × E)} :
    IsConservedInvariantOn G f D ↔
      ∀ p ∈ D, DifferentiableAt ℝ G p.2 ∧ fderiv ℝ G p.2 (f p.1 p.2) = 0 := by exact Iff.rfl

/-- Coordinatewise characterization of conserved vector invariants `G : E → Fin ℓ → ℝ`. -/
theorem isConservedInvariantOn_pi_iff {ℓ : ℕ} {G : E → Fin ℓ → ℝ} {f : ℝ → E → E}
    {D : Set (ℝ × E)} :
    IsConservedInvariantOn G f D ↔
      ∀ i : Fin ℓ, IsConservedInvariantOn (fun u ↦ G u i) f D := by
  constructor
  · intro hG i p hp
    rcases hG p hp with ⟨hdiff, hzero⟩
    have hcomp : DifferentiableAt ℝ (fun u ↦ G u i) p.2 := (differentiableAt_pi.mp hdiff) i
    refine ⟨hcomp, ?_⟩
    have hfd : HasFDerivAt (fun u ↦ G u i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).comp
          (fderiv ℝ G p.2)) p.2 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).hasFDerivAt).comp
        p.2 hdiff.hasFDerivAt
    rw [hfd.fderiv]
    simpa using congrArg (fun w : Fin ℓ → ℝ ↦ w i) hzero
  · intro hi p hp
    have hdiff : DifferentiableAt ℝ G p.2 := differentiableAt_pi.mpr fun i ↦ (hi i p hp).1
    refine ⟨hdiff, ?_⟩
    ext i
    have hfd : HasFDerivAt (fun u ↦ G u i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).comp
          (fderiv ℝ G p.2)) p.2 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) i).hasFDerivAt).comp
        p.2 hdiff.hasFDerivAt
    have hzero := (hi i p hp).2
    rw [hfd.fderiv] at hzero
    simpa using hzero

/-- Along an ODE solution `u` remaining in `D`, any conserved invariant `G` has zero time
derivative `HasDerivAt (G ∘ u) 0 t`. -/
theorem IsConservedInvariantOn.hasDerivAt_comp {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    (hG : IsConservedInvariantOn G f D) {u : ℝ → E} {t : ℝ} (hmem : (t, u t) ∈ D)
    (hu : HasDerivAt u (f t (u t)) t) :
    HasDerivAt (fun s ↦ G (u s)) 0 t := by
  rcases hG (t, u t) hmem with ⟨hdiff, hzero⟩
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt t hu
  simpa only [Function.comp_def, hzero] using hc

/-- Along an ODE solution on a convex set `J ⊆ ℝ`, any conserved invariant `G` is constant on
`J`. -/
theorem IsConservedInvariantOn.eq_on_convex {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    (hG : IsConservedInvariantOn G f D) {u : ℝ → E} {J : Set ℝ} (hJ : Convex ℝ J)
    (hmem : ∀ t ∈ J, (t, u t) ∈ D) (hode : ∀ t ∈ J, HasDerivAt u (f t (u t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    G (u t₁) = G (u t₂) := by
  have hbound : ‖G (u t₂) - G (u t₁)‖ ≤ 0 * ‖t₂ - t₁‖ :=
    hJ.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := (0 : ℝ))
      (fun t ht ↦ by
        simpa using (hG.hasDerivAt_comp (hmem t ht) (hode t ht)).hasFDerivAt.hasFDerivWithinAt)
      (fun t _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound.symm

/-- Along an ODE solution on the closed interval between `t₀` and `t₁`, any conserved invariant `G`
satisfies `G(u(t₁)) = G(u(t₀))`. -/
theorem IsConservedInvariantOn.eq_on_uIcc {G : E → W} {f : ℝ → E → E} {D : Set (ℝ × E)}
    (hG : IsConservedInvariantOn G f D) {u : ℝ → E} {t₀ t₁ : ℝ}
    (hmem : ∀ t ∈ Set.uIcc t₀ t₁, (t, u t) ∈ D)
    (hode : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt u (f t (u t)) t) :
    G (u t₁) = G (u t₀) :=
  hG.eq_on_convex (convex_uIcc t₀ t₁) hmem hode Set.right_mem_uIcc Set.left_mem_uIcc

end ODEInvariants

section RRKSteps

variable {s : ℕ}

/-- Relaxation-shifted time node `t₀ + γ * h` for single-invariant relaxation Runge–Kutta
(RRK) methods. -/
def rrkTime (t₀ h γ : ℝ) : ℝ := t₀ + γ * h

/-- Definitional unfolding of `rrkTime`. -/
lemma rrkTime_def (t₀ h γ : ℝ) : rrkTime t₀ h γ = t₀ + γ * h := by rfl

/-- Evaluation formula for `rrkTime`. -/
@[simp, grind =] lemma rrkTime_apply (t₀ h γ : ℝ) : rrkTime t₀ h γ = t₀ + γ * h := by rfl

/-- At `γ = 1`, `rrkTime` reduces to the unrelaxed step time `t₀ + h`. -/
@[grind =] lemma rrkTime_one (t₀ h : ℝ) : rrkTime t₀ h 1 = t₀ + h := by simp [rrkTime]

section AlgebraicRRK

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Single-invariant relaxation Runge–Kutta (RRK) update
`u^{n+1}_γ = u^n + γ Δt ∑ j, b_j f(t_n + c_j Δt, Y_j)`. -/
def rrkUpdate (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E)
    (γ : ℝ) : E :=
  y₀ + (γ * h) • ∑ j : Fin s, T.weights j • f (t₀ + h * T.nodes j) (Y j)

/-- Definitional unfolding of `rrkUpdate`. -/
lemma rrkUpdate_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E)
    (γ : ℝ) :
    rrkUpdate T f t₀ h y₀ Y γ =
      y₀ + (γ * h) • ∑ j : Fin s, T.weights j • f (t₀ + h * T.nodes j) (Y j) := by rfl

/-- Evaluation formula for `rrkUpdate`. -/
@[simp, grind =] lemma rrkUpdate_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (Y : Fin s → E) (γ : ℝ) :
    rrkUpdate T f t₀ h y₀ Y γ =
      y₀ + (γ * h) • ∑ j : Fin s, T.weights j • f (t₀ + h * T.nodes j) (Y j) := by rfl

/-- At `γ = 1`, `rrkUpdate` reduces to the baseline Runge–Kutta step `T.stageOutNonauto`. -/
@[grind =] lemma rrkUpdate_one (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    rrkUpdate T f t₀ h y₀ Y 1 = T.stageOutNonauto f t₀ h y₀ Y := by
  simp [rrkUpdate, ButcherTableau.stageOutNonauto_apply]

/-- The RRK update preserves every affine invariant `u ↦ Λ u + w₀` whenever `Λ(f(t, u)) = 0`. -/
theorem rrkUpdate_preserves_affine {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (T : ButcherTableau s) (Λ : E →ₗ[ℝ] W) (w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) = 0)
    (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : ℝ) :
    Λ (rrkUpdate T f t₀ h y₀ Y γ) + w₀ = Λ y₀ + w₀ := by
  rw [rrkUpdate_apply, map_add, map_smul, map_sum]; simp [hf]

/-- The RRK update preserves every linear invariant `Λ : E →ₗ[ℝ] W` whenever
`Λ(f(t, u)) = 0`. -/
theorem rrkUpdate_preserves_linear {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (T : ButcherTableau s) (Λ : E →ₗ[ℝ] W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) = 0)
    (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : ℝ) :
    Λ (rrkUpdate T f t₀ h y₀ Y γ) = Λ y₀ := by
  simpa using rrkUpdate_preserves_affine T Λ 0 f hf t₀ h y₀ Y γ

end AlgebraicRRK

end RRKSteps

section MRRKFoundations

variable {s ℓ : ℕ}

/-- Discrete conservation predicate `G(u^{n+1}_γ) = G(u^n)` for a generalized MRRK step. -/
def HasMRRKConservation {E W : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : E → W) (uNext : E) (h : ℝ) (d : Fin ℓ → E) (y₀ : E) (γ : Fin ℓ → ℝ) : Prop :=
  G (EmbeddedButcherSet.mrrkStepUpdate uNext h d γ) = G y₀

/-- Definitional unfolding of `HasMRRKConservation`. -/
lemma hasMRRKConservation_def {E W : Type*} [AddCommMonoid E] [Module ℝ E]
    (G : E → W) (uNext : E) (h : ℝ) (d : Fin ℓ → E) (y₀ : E) (γ : Fin ℓ → ℝ) :
    HasMRRKConservation G uNext h d y₀ γ =
      (G (EmbeddedButcherSet.mrrkStepUpdate uNext h d γ) = G y₀) := by rfl

/-- Characterization of `HasMRRKConservation`. -/
@[simp, grind =] lemma hasMRRKConservation_iff {E W : Type*} [AddCommMonoid E] [Module ℝ E]
    {G : E → W} {uNext : E} {h : ℝ} {d : Fin ℓ → E} {y₀ : E} {γ : Fin ℓ → ℝ} :
    HasMRRKConservation G uNext h d y₀ γ ↔
      G (EmbeddedButcherSet.mrrkStepUpdate uNext h d γ) = G y₀ := by exact Iff.rfl

/-- For `ℓ = 1`, the canonical MRRK state update `T.mrrkUpdate` reduces identically to the
single-invariant RRK update `rrkUpdate (T.toButcherTableau 0)` with relaxation scalar
`1 + γ 0`. -/
theorem mrrkUpdate_finOne_eq_rrkUpdate {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : EmbeddedButcherSet s 1) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E)
    (γ : Fin 1 → ℝ) :
    T.mrrkUpdate f t₀ h y₀ Y γ = rrkUpdate (T.toButcherTableau 0) f t₀ h y₀ Y (1 + γ 0) := by
  rw [T.mrrkUpdate_eq_add_smul_effWeights, rrkUpdate_apply,
    EmbeddedButcherSet.toButcherTableau_weights,
    EmbeddedButcherSet.toButcherTableau_nodes]
  simp_rw [Fin.sum_univ_one]
  have hsum : (∑ j : Fin s, (T.weights 0 j + γ 0 * T.weights 0 j) •
      f (t₀ + h * T.nodes j) (Y j)) =
      (1 + γ 0) • ∑ j : Fin s, T.weights 0 j • f (t₀ + h * T.nodes j) (Y j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hsum, smul_smul]; congr 2; ring

/-- For `ℓ = 1`, the MRRK shifted time `t_n + (1 + Γ) h` reduces to `rrkTime t_n h (1 + γ 0)`. -/
theorem mrrkTotalTime_finOne_eq_rrkTime (t₀ h : ℝ) (γ : Fin 1 → ℝ) :
    EmbeddedButcherSet.mrrkTotalTime t₀ h (EmbeddedButcherSet.mrrkTotalGamma γ) =
      rrkTime t₀ h (1 + γ 0) := by
  simp [EmbeddedButcherSet.mrrkTotalTime_apply, EmbeddedButcherSet.mrrkTotalGamma_apply,
    rrkTime_apply]

/-- Every MRRK update preserves linear invariants annihilating `f`. -/
theorem mrrkLinearInvariant_preserved [NeZero ℓ] {E W : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid W] [Module ℝ W]
    (T : EmbeddedButcherSet s ℓ) (Λ : E →ₗ[ℝ] W) (f : ℝ → E → E)
    (hf : ∀ t u, Λ (f t u) = 0) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) = Λ y₀ :=
  T.mrrkUpdate_preserves_linear Λ f hf t₀ h y₀ Y γ

/-- Every MRRK update preserves autonomous affine invariants annihilating `f`. -/
theorem mrrkAffineInvariant_preserved [NeZero ℓ] {E W : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid W] [Module ℝ W]
    (T : EmbeddedButcherSet s ℓ) (Λ : E →ₗ[ℝ] W) (w₀ : W) (f : ℝ → E → E)
    (hf : ∀ t u, Λ (f t u) = 0) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + w₀ = Λ y₀ + w₀ :=
  T.mrrkUpdate_preserves_affine Λ w₀ f hf t₀ h y₀ Y γ

/-- Characterization of space–time affine invariant preservation for weight-consistent MRRK
methods. -/
theorem mrrkSpaceTimeInvariant_preserved_iff [NeZero ℓ] {E W : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
    {T : EmbeddedButcherSet s ℓ} (hW : T.IsWeightConsistent)
    (Λ : E →ₗ[ℝ] W) (v₀ w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) + v₀ = 0)
    (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (hv : v₀ ≠ 0) (y₀ : E) (Y : Fin s → E)
    (γ : Fin ℓ → ℝ) (Γ : ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + EmbeddedButcherSet.mrrkTotalTime t₀ h Γ • v₀ + w₀ =
        Λ y₀ + t₀ • v₀ + w₀ ↔
      Γ = EmbeddedButcherSet.mrrkTotalGamma γ :=
  T.mrrkUpdate_preserves_spaceTime_iff_weightConsistent hW Λ v₀ w₀ f hf t₀ hh hv y₀ Y γ Γ

section DividedDifference

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Divided-difference map `g(Δt, γ) = (Δt^2)⁻¹ • (G(u^{n+1}_γ(Δt)) - G(u^n))` from the
existence analysis (totalized to `0` at `Δt = 0`). -/
noncomputable def mrrkDivDiff (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E)
    (Δt : ℝ) (γ : Fin ℓ → ℝ) : W :=
  (Δt ^ 2)⁻¹ • (G (EmbeddedButcherSet.mrrkStepUpdate (uNext Δt) Δt (d Δt) γ) - G y₀)

/-- Definitional unfolding of `mrrkDivDiff`. -/
lemma mrrkDivDiff_def (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E) :
    mrrkDivDiff G uNext d y₀ = fun Δt γ ↦
      (Δt ^ 2)⁻¹ • (G (EmbeddedButcherSet.mrrkStepUpdate (uNext Δt) Δt (d Δt) γ) - G y₀) := by
  rfl

/-- Evaluation formula for `mrrkDivDiff`. -/
@[simp, grind =] lemma mrrkDivDiff_apply (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E)
    (y₀ : E) (Δt : ℝ) (γ : Fin ℓ → ℝ) :
    mrrkDivDiff G uNext d y₀ Δt γ =
      (Δt ^ 2)⁻¹ • (G (EmbeddedButcherSet.mrrkStepUpdate (uNext Δt) Δt (d Δt) γ) - G y₀) := by
  rfl

/-- `EuclideanSpace ℝ (Fin ℓ)`-argument wrapper for `mrrkDivDiff`. -/
noncomputable def mrrkDivDiffEuc (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E)
    (Δt : ℝ) (γ : EuclideanSpace ℝ (Fin ℓ)) : W :=
  mrrkDivDiff G uNext d y₀ Δt (WithLp.ofLp γ)

/-- Definitional unfolding of `mrrkDivDiffEuc`. -/
lemma mrrkDivDiffEuc_def (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E) :
    mrrkDivDiffEuc G uNext d y₀ = fun Δt γ ↦
      mrrkDivDiff G uNext d y₀ Δt (WithLp.ofLp γ) := by rfl

/-- Evaluation formula for `mrrkDivDiffEuc`. -/
@[simp, grind =] lemma mrrkDivDiffEuc_apply (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E)
    (y₀ : E) (Δt : ℝ) (γ : EuclideanSpace ℝ (Fin ℓ)) :
    mrrkDivDiffEuc G uNext d y₀ Δt γ =
      mrrkDivDiff G uNext d y₀ Δt (WithLp.ofLp γ) := by rfl

/-- For `Δt ≠ 0`, vanishing of `mrrkDivDiff` is equivalent to discrete conservation
`HasMRRKConservation`. -/
theorem mrrkDivDiff_eq_zero_iff (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (γ : Fin ℓ → ℝ) :
    mrrkDivDiff G uNext d y₀ Δt γ = 0 ↔ HasMRRKConservation G (uNext Δt) Δt (d Δt) y₀ γ := by
  rw [mrrkDivDiff_apply, smul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
    or_iff_right hΔt, sub_eq_zero, hasMRRKConservation_iff]

/-- For `Δt ≠ 0`, vanishing of `mrrkDivDiffEuc` is equivalent to discrete conservation
`HasMRRKConservation`. -/
theorem mrrkDivDiffEuc_eq_zero_iff (G : E → W) (uNext : ℝ → E) (d : ℝ → Fin ℓ → E) (y₀ : E)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (γ : EuclideanSpace ℝ (Fin ℓ)) :
    mrrkDivDiffEuc G uNext d y₀ Δt γ = 0 ↔
      HasMRRKConservation G (uNext Δt) Δt (d Δt) y₀ (WithLp.ofLp γ) :=
  mrrkDivDiff_eq_zero_iff G uNext d y₀ hΔt (WithLp.ofLp γ)

/-- Algebraic equivalence between the MRRK update along embedded directions and incremental
directional projection along step differences `Δu_i = u^{n+1, i} - u^{n+1, 0}`. -/
theorem mrrkUpdate_sub_baseline_eq_sum_diff (T : EmbeddedButcherSet s (ℓ + 1))
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin (ℓ + 1) → ℝ) :
    T.mrrkUpdate f t₀ h y₀ Y γ =
      ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y +
        (∑ i : Fin (ℓ + 1), γ i) •
          ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y - y₀)) +
        ∑ i : Fin ℓ, γ i.succ •
          ((T.toButcherTableau i.succ).stageOutNonauto f t₀ h y₀ Y -
            (T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) := by
  rw [EmbeddedButcherSet.mrrkUpdate_apply, EmbeddedButcherSet.mrrkStepUpdate_apply,
    Fin.sum_univ_succ]
  have hd0 : h • T.mrrkDirection f t₀ h Y 0 =
      (T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y - y₀ := by
    rw [ButcherTableau.stageOutNonauto_apply, EmbeddedButcherSet.mrrkDirection_apply,
      EmbeddedButcherSet.toButcherTableau_weights,
      EmbeddedButcherSet.toButcherTableau_nodes]
    abel
  have hdi : ∀ i : Fin ℓ, h • T.mrrkDirection f t₀ h Y i.succ =
      ((T.toButcherTableau i.succ).stageOutNonauto f t₀ h y₀ Y -
        (T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) +
        ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y - y₀) := fun i ↦ by
    simp only [ButcherTableau.stageOutNonauto_apply, EmbeddedButcherSet.mrrkDirection_apply,
      EmbeddedButcherSet.toButcherTableau_weights,
      EmbeddedButcherSet.toButcherTableau_nodes]
    abel
  have hsum : h • (γ 0 • T.mrrkDirection f t₀ h Y 0 +
        ∑ i : Fin ℓ, γ i.succ • T.mrrkDirection f t₀ h Y i.succ) =
      (γ 0 + ∑ i : Fin ℓ, γ i.succ) •
        ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y - y₀) +
        ∑ i : Fin ℓ, γ i.succ •
          ((T.toButcherTableau i.succ).stageOutNonauto f t₀ h y₀ Y -
            (T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) := by
    rw [smul_add, Finset.smul_sum, smul_comm, hd0, add_smul, Finset.sum_smul]
    have hrest : (∑ i : Fin ℓ, h • (γ i.succ • T.mrrkDirection f t₀ h Y i.succ)) =
        (∑ i : Fin ℓ, γ i.succ •
          ((T.toButcherTableau i.succ).stageOutNonauto f t₀ h y₀ Y -
            (T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y)) +
        ∑ i : Fin ℓ, γ i.succ •
          ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y - y₀) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_comm, hdi i, smul_add]
    rw [hrest]; abel
  rw [hsum, ← Fin.sum_univ_succ]; abel

end DividedDifference

end MRRKFoundations

end Papers.arxiv_2302_05235
