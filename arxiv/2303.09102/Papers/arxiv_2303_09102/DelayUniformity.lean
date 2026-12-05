module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_09102.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Delay Uniformity Invariance and First-Integral Example

Infinitesimal invariance criterion for second-order delay ordinary differential equations (DODEs)
with constant delay, the three-stage hierarchy of delay-preserving time transformations (local
left-right equal delay, uniform delay across all points, and undistorted time-ratio preservation)
together with separating witnesses, and the illustrative differential/difference first-integral
example with its repaired difference invariant and counterexample to the sign-error formula.

## Main declarations

- `IsDODESymmetryOn`, `IsDODESymmetry`, `prolongDODE_explicitDODE`,
  `isDODESymmetryOn_explicitDODE_iff`, `isDODESymmetry_explicitDODE_iff`: infinitesimal DODE
  invariance on the constant-delay locus and explicit solved-form reduction.
- `PreservesLocalEqualDelay`, `preservesLocalEqualDelay_iff_periodic_affine`: equal left/right
  delay preservation and its `ξ(t) = f(t) t + g(t)` characterization.
- `PreservesUniformDelay`, `preservesUniformDelay_iff_const_linear_add_periodic`, `xiCos`,
  `cosDelaySymmetry`, `preservesLocalEqualDelay_xiCos`, `not_preservesUniformDelay_xiCos`,
  `PreservesUniformDelay.deriv_add_tau`, `PreservesUniformDelay.deriv_sub_tau`: uniform delay
  preservation, `ξ(t) = α t + f(t)` characterization, cosine witness, and derivative periodicity.
- `PreservesTimeRatio`, `preservesTimeRatio_iff_affine`, `xiSin`, `sinDelaySymmetry`,
  `preservesUniformDelay_xiSin`, `not_preservesTimeRatio_xiSin`: time-ratio preservation,
  `ξ(t) = α t + β` characterization, and sine witness.
- `example71DODE`, `example71DiffIntegral`, `example71DiffceIntegralRepaired`,
  `example71DiffceIntegralPaper`, `example71Counterexample`,
  `isDifferentialFirstIntegralOn_example71`, `isDifferenceFirstIntegralOn_example71_repaired`,
  `not_isDifferenceFirstIntegralOn_example71_paper`: illustrative first-integral example and
  counterexample to the un-repaired difference formula.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- , , , , ,

- Example in the section on first integrals of DODEs (`\ddot{u}^+ = \ddot{u}^-`,
  `I = \dot{u}^+ - \dot{u}^-`, `J = \ddot{u} - \ddot{u}^-`).

## Formalization Notes

In the illustrative first-integral example for `\ddot{u}^+ = \ddot{u}^-`, the candidate difference
first integral `J = \ddot{u} - \ddot{u}^-` fails `(S_+ - 1) J = 0` on solutions such as
`u(t) = \cos(\pi t / \tau)` (`\tau > 0`), whereas the repaired `J_+ = \ddot{u} + \ddot{u}^-`
is a genuine difference first integral; see `README.md#formalization-notes`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2303_09102

/-! ### 1. Infinitesimal invariance criterion for DODEs with constant delay -/

/-- Infinitesimal invariance of a three-point second-order DODE `Δ = 0` under a Lie point symmetry
generator `X` on a jet domain `S ⊆ DODEJet` restricted to the constant-delay locus
`t⁺ - t = τ` and `t - t⁻ = τ`. -/
def IsDODESymmetryOn (S : Set DODEJet) (τ : ℝ) (X : Manifold.PointVectorField 1)
    (Δ : DODEJet → ℝ) : Prop :=
  ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → Δ z = 0 → prolongDODE X Δ z = 0

/-- Global infinitesimal invariance of a three-point second-order DODE `Δ = 0` under `X` on the
constant-delay locus `t⁺ - t = τ` and `t - t⁻ = τ`. -/
def IsDODESymmetry (τ : ℝ) (X : Manifold.PointVectorField 1) (Δ : DODEJet → ℝ) : Prop :=
  IsDODESymmetryOn Set.univ τ X Δ

lemma isDODESymmetryOn_def (S : Set DODEJet) (τ : ℝ) (X : Manifold.PointVectorField 1)
    (Δ : DODEJet → ℝ) :
    IsDODESymmetryOn S τ X Δ =
      ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → Δ z = 0 →
        prolongDODE X Δ z = 0 := by rfl

@[simp] lemma isDODESymmetryOn_iff (S : Set DODEJet) (τ : ℝ) (X : Manifold.PointVectorField 1)
    (Δ : DODEJet → ℝ) :
    IsDODESymmetryOn S τ X Δ ↔
      ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → Δ z = 0 →
        prolongDODE X Δ z = 0 := by rfl

lemma isDODESymmetry_def (τ : ℝ) (X : Manifold.PointVectorField 1) (Δ : DODEJet → ℝ) :
    IsDODESymmetry τ X Δ = IsDODESymmetryOn Set.univ τ X Δ := by rfl

@[simp] lemma isDODESymmetry_iff (τ : ℝ) (X : Manifold.PointVectorField 1) (Δ : DODEJet → ℝ) :
    IsDODESymmetry τ X Δ ↔
      ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ → Δ z = 0 →
        prolongDODE X Δ z = 0 := by
  simp [isDODESymmetry_def]

private def ptJet2To1CLM : PtJet2 →L[ℝ] PtJet1 :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))

private def dodeAccelPlusCLM : DODEJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ PtJet2 (PtJet2 × PtJet2))))

private def dodeExplicitArgCLM : DODEJet →L[ℝ] PtJet1 × PtJet2 × PtJet2 :=
  (ptJet2To1CLM.comp (ContinuousLinearMap.fst ℝ PtJet2 (PtJet2 × PtJet2))).prod
    (ContinuousLinearMap.snd ℝ PtJet2 (PtJet2 × PtJet2))

/-- Prolongation formula `X(ü⁺ - F) = ζ₂⁺ - X(F)` for an explicit solved-form DODE. -/
theorem prolongDODE_explicitDODE (X : Manifold.PointVectorField 1)
    {F : PtJet1 × PtJet2 × PtJet2 → ℝ} {z : DODEJet}
    (hF : DifferentiableAt ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)) :
    prolongDODE X (explicitDODE F) z =
      zeta2 X z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 -
        fderiv ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)
          (chi1 X (ptJet2To1 z.1), chi2 X z.2.1, chi2 X z.2.2) := by
  have hexp : explicitDODE F = fun w : DODEJet ↦ dodeAccelPlusCLM w - F (dodeExplicitArgCLM w) := by
    funext w
    simp [explicitDODE_def, dodeAccelPlusCLM, dodeExplicitArgCLM, ptJet2To1CLM, ptJet2To1_def]
  have h1 : HasFDerivAt (fun w : DODEJet ↦ dodeAccelPlusCLM w) dodeAccelPlusCLM z :=
    dodeAccelPlusCLM.hasFDerivAt
  have harg : dodeExplicitArgCLM z = (ptJet2To1 z.1, z.2.1, z.2.2) := by
    simp [dodeExplicitArgCLM, ptJet2To1CLM, ptJet2To1_def]
  have h2 : HasFDerivAt (fun w : DODEJet ↦ F (dodeExplicitArgCLM w))
      ((fderiv ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)).comp dodeExplicitArgCLM) z := by
    have hF' : HasFDerivAt F (fderiv ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)) (dodeExplicitArgCLM z) := by
      simpa [harg] using hF.hasFDerivAt
    exact hF'.comp z dodeExplicitArgCLM.hasFDerivAt
  have hsub := h1.fun_sub h2
  rw [prolongDODE_def, hexp, hsub.fderiv]
  have hchi : dodeExplicitArgCLM (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2) =
      (chi1 X (ptJet2To1 z.1), chi2 X z.2.1, chi2 X z.2.2) := by
    simp [dodeExplicitArgCLM, ptJet2To1CLM, chi2_def, chi1_def, ptJet2To1_def]
  rw [sub_apply, ContinuousLinearMap.comp_apply, hchi]
  simp [dodeAccelPlusCLM, chi2_def]

/-- Explicit solved-form invariance criterion `ζ₂⁺ = X(F)` on `S` along `ü⁺ = F` and constant
delay `τ`. -/
theorem isDODESymmetryOn_explicitDODE_iff (S : Set DODEJet) (τ : ℝ)
    (X : Manifold.PointVectorField 1) {F : PtJet1 × PtJet2 × PtJet2 → ℝ}
    (hF : ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      z.1.2.2.2 = F (ptJet2To1 z.1, z.2.1, z.2.2) →
      DifferentiableAt ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)) :
    IsDODESymmetryOn S τ X (explicitDODE F) ↔
      ∀ z ∈ S, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
        z.1.2.2.2 = F (ptJet2To1 z.1, z.2.1, z.2.2) →
        zeta2 X z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 =
          fderiv ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)
            (chi1 X (ptJet2To1 z.1), chi2 X z.2.1, chi2 X z.2.2) := by
  simp only [isDODESymmetryOn_iff, explicitDODE_def, sub_eq_zero]
  refine forall_congr' fun z ↦ forall_congr' fun hz ↦ forall_congr' fun h1 ↦
    forall_congr' fun h2 ↦ forall_congr' fun h3 ↦ ?_
  rw [prolongDODE_explicitDODE X (hF z hz h1 h2 h3), sub_eq_zero]

/-- Global explicit solved-form invariance criterion `ζ₂⁺ = X(F)` along `ü⁺ = F` and constant
delay `τ`. -/
theorem isDODESymmetry_explicitDODE_iff (τ : ℝ) (X : Manifold.PointVectorField 1)
    {F : PtJet1 × PtJet2 × PtJet2 → ℝ}
    (hF : ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
      z.1.2.2.2 = F (ptJet2To1 z.1, z.2.1, z.2.2) →
      DifferentiableAt ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)) :
    IsDODESymmetry τ X (explicitDODE F) ↔
      ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
        z.1.2.2.2 = F (ptJet2To1 z.1, z.2.1, z.2.2) →
        zeta2 X z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 =
          fderiv ℝ F (ptJet2To1 z.1, z.2.1, z.2.2)
            (chi1 X (ptJet2To1 z.1), chi2 X z.2.1, chi2 X z.2.2) := by
  rw [isDODESymmetry_def, isDODESymmetryOn_explicitDODE_iff Set.univ τ X (fun z _ ↦ hF z)]
  simp

/-! ### 2. Condition A: local equality of left and right delays -/

/-- Infinitesimal preservation of equal left and right delays `ξ(t + τ) - ξ(t) = ξ(t) - ξ(t - τ)`
at every point `t`. -/
def PreservesLocalEqualDelay (τ : ℝ) (ξ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ξ (t + τ) - ξ t = ξ t - ξ (t - τ)

lemma preservesLocalEqualDelay_def (τ : ℝ) (ξ : ℝ → ℝ) :
    PreservesLocalEqualDelay τ ξ = ∀ t : ℝ, ξ (t + τ) - ξ t = ξ t - ξ (t - τ) := by rfl

@[simp] lemma preservesLocalEqualDelay_iff (τ : ℝ) (ξ : ℝ → ℝ) :
    PreservesLocalEqualDelay τ ξ ↔ ∀ t : ℝ, ξ (t + τ) - ξ t = ξ t - ξ (t - τ) := by rfl

/-- Characterization of local left-right delay preservation for nonzero delay `τ`: `ξ` preserves
local equal delay if and only if `ξ(t) = f(t) t + g(t)` for `τ`-periodic functions `f` and `g`. -/
theorem preservesLocalEqualDelay_iff_periodic_affine {τ : ℝ} (hτ : τ ≠ 0) (ξ : ℝ → ℝ) :
    PreservesLocalEqualDelay τ ξ ↔
      ∃ f g : ℝ → ℝ, Function.Periodic f τ ∧ Function.Periodic g τ ∧
        ∀ t : ℝ, ξ t = f t * t + g t := by
  constructor
  · intro h
    refine ⟨fun t ↦ (ξ (t + τ) - ξ t) / τ, fun t ↦ ξ t - ((ξ (t + τ) - ξ t) / τ) * t, ?_, ?_, ?_⟩
    · intro t
      dsimp only
      have ht := h (t + τ)
      rw [add_sub_cancel_right] at ht
      rw [ht]
    · intro t
      dsimp only
      have ht := h (t + τ)
      rw [add_sub_cancel_right] at ht
      have hmul : (ξ (t + τ) - ξ t) / τ * τ = ξ (t + τ) - ξ t := div_mul_cancel₀ _ hτ
      rw [ht]
      calc
        ξ (t + τ) - (ξ (t + τ) - ξ t) / τ * (t + τ)
            = ξ (t + τ) - (ξ (t + τ) - ξ t) / τ * t - (ξ (t + τ) - ξ t) / τ * τ := by ring
        _ = ξ t - (ξ (t + τ) - ξ t) / τ * t := by rw [hmul]; ring
    · intro t
      ring
  · rintro ⟨f, g, hf, hg, hξ⟩ t
    have hf_sub : f (t - τ) = f t := by simpa [sub_add_cancel] using (hf (t - τ)).symm
    have hg_sub : g (t - τ) = g t := by simpa [sub_add_cancel] using (hg (t - τ)).symm
    rw [hξ (t + τ), hξ t, hξ (t - τ), hf t, hg t, hf_sub, hg_sub]
    ring

/-! ### 3. Condition B: uniform delay across all points -/

/-- Infinitesimal preservation of delay uniformity `ξ(t) - ξ(t - τ) = ξ(s) - ξ(s - τ)` across all
pairs of points `t, s ∈ ℝ`. -/
def PreservesUniformDelay (τ : ℝ) (ξ : ℝ → ℝ) : Prop :=
  ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)

lemma preservesUniformDelay_def (τ : ℝ) (ξ : ℝ → ℝ) :
    PreservesUniformDelay τ ξ = ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ) := by rfl

@[simp] lemma preservesUniformDelay_iff (τ : ℝ) (ξ : ℝ → ℝ) :
    PreservesUniformDelay τ ξ ↔ ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ) := by rfl

/-- Uniform delay preservation implies local equal left/right delay preservation. -/
theorem PreservesUniformDelay.preservesLocalEqualDelay {τ : ℝ} {ξ : ℝ → ℝ}
    (h : PreservesUniformDelay τ ξ) : PreservesLocalEqualDelay τ ξ := by
  intro t
  have ht := h (t + τ) t
  rwa [add_sub_cancel_right] at ht

/-- Time component `ξ_cos(t) = t cos(2πt / τ)` of the generator `X_cos` separating local equal
delay from uniform delay. -/
noncomputable def xiCos (τ t : ℝ) : ℝ := t * Real.cos (2 * Real.pi * t / τ)

lemma xiCos_def (τ t : ℝ) : xiCos τ t = t * Real.cos (2 * Real.pi * t / τ) := by rfl

/-- Projectable point symmetry generator `X_cos = t cos(2πt / τ) ∂_t`. -/
noncomputable def cosDelaySymmetry (τ : ℝ) : Manifold.PointVectorField 1 :=
  mkProjectableSymmetry (xiCos τ) (fun _ _ ↦ 0)

lemma cosDelaySymmetry_def (τ : ℝ) :
    cosDelaySymmetry τ = mkProjectableSymmetry (xiCos τ) (fun _ _ ↦ 0) := by rfl

/-- The generator `X_cos` preserves local equal left/right delay for every nonzero `τ`. -/
theorem preservesLocalEqualDelay_xiCos {τ : ℝ} (hτ : τ ≠ 0) :
    PreservesLocalEqualDelay τ (xiCos τ) := by
  rw [preservesLocalEqualDelay_iff_periodic_affine hτ]
  refine ⟨fun t ↦ Real.cos (2 * Real.pi * t / τ), fun _ ↦ 0, ?_, fun _ ↦ rfl, ?_⟩
  · intro t
    dsimp only
    have harg : 2 * Real.pi * (t + τ) / τ = 2 * Real.pi * t / τ + 2 * Real.pi := by
      field_simp [hτ]
    rw [harg, Real.cos_add_two_pi]
  · intro t
    rw [xiCos_def]
    ring

/-- The generator `X_cos` fails uniform delay preservation for every nonzero `τ`. -/
theorem not_preservesUniformDelay_xiCos {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ PreservesUniformDelay τ (xiCos τ) := by
  intro h
  have hval := h 0 (τ / 2)
  have h0m : (0 : ℝ) - τ = -τ := zero_sub τ
  have h1 : 2 * Real.pi * (-τ) / τ = -(2 * Real.pi) := by field_simp [hτ]
  have h2 : 2 * Real.pi * (τ / 2) / τ = Real.pi := by field_simp [hτ]
  have h3 : 2 * Real.pi * (τ / 2 - τ) / τ = -Real.pi := by field_simp [hτ]; ring
  rw [xiCos_def, xiCos_def, xiCos_def, xiCos_def, h0m, h1, h2, h3] at hval
  simp only [zero_mul, Real.cos_neg, Real.cos_two_pi, Real.cos_pi] at hval
  exact hτ (by linarith)

/-- Characterization of uniform delay preservation for nonzero delay `τ`: `ξ` preserves uniform
delay if and only if `ξ(t) = α t + f(t)` for a constant `α` and a `τ`-periodic function `f`. -/
theorem preservesUniformDelay_iff_const_linear_add_periodic {τ : ℝ} (hτ : τ ≠ 0) (ξ : ℝ → ℝ) :
    PreservesUniformDelay τ ξ ↔
      ∃ (α : ℝ) (f : ℝ → ℝ), Function.Periodic f τ ∧ ∀ t : ℝ, ξ t = α * t + f t := by
  constructor
  · intro h
    refine ⟨(ξ τ - ξ 0) / τ, fun t ↦ ξ t - ((ξ τ - ξ 0) / τ) * t, ?_, ?_⟩
    · intro t
      have ht := h (t + τ) τ
      rw [add_sub_cancel_right, sub_self] at ht
      have hmul : (ξ τ - ξ 0) / τ * τ = ξ τ - ξ 0 := div_mul_cancel₀ _ hτ
      calc
        ξ (t + τ) - (ξ τ - ξ 0) / τ * (t + τ)
            = ξ (t + τ) - (ξ τ - ξ 0) / τ * t - (ξ τ - ξ 0) / τ * τ := by ring
        _ = ξ t - (ξ τ - ξ 0) / τ * t := by rw [hmul]; linarith
    · intro t
      ring
  · rintro ⟨α, f, hf, hξ⟩ t s
    have hft : f (t - τ) = f t := by simpa [sub_add_cancel] using (hf (t - τ)).symm
    have hfs : f (s - τ) = f s := by simpa [sub_add_cancel] using (hf (s - τ)).symm
    rw [hξ t, hξ (t - τ), hξ s, hξ (s - τ), hft, hfs]
    ring

/-- Forward-shift additive identity for a uniform-delay-preserving time component `ξ`. -/
theorem PreservesUniformDelay.shift_add_eq {τ : ℝ} {ξ : ℝ → ℝ}
    (h : PreservesUniformDelay τ ξ) (t : ℝ) :
    ξ (t + τ) = ξ t + (ξ τ - ξ 0) := by
  have ht := h (t + τ) τ
  rw [add_sub_cancel_right, sub_self] at ht
  linarith

/-- Forward-shift periodicity of `deriv ξ` under uniform delay preservation. -/
theorem PreservesUniformDelay.deriv_add_tau {τ : ℝ} {ξ : ℝ → ℝ}
    (h : PreservesUniformDelay τ ξ) (t : ℝ) :
    deriv ξ (t + τ) = deriv ξ t := by
  have hfun : (fun s ↦ ξ (s + τ)) = fun s ↦ ξ s + (ξ τ - ξ 0) := funext h.shift_add_eq
  calc
    deriv ξ (t + τ) = deriv (fun s ↦ ξ (s + τ)) t := (deriv_comp_add_const ξ τ t).symm
    _ = deriv (fun s ↦ ξ s + (ξ τ - ξ 0)) t := by rw [hfun]
    _ = deriv ξ t := deriv_add_const (ξ τ - ξ 0)

/-- Backward-shift periodicity of `deriv ξ` under uniform delay preservation. -/
theorem PreservesUniformDelay.deriv_sub_tau {τ : ℝ} {ξ : ℝ → ℝ}
    (h : PreservesUniformDelay τ ξ) (t : ℝ) :
    deriv ξ (t - τ) = deriv ξ t := by
  have ht := h.deriv_add_tau (t - τ)
  rw [sub_add_cancel] at ht
  exact ht.symm

/-- Periodicity of `deriv ξ` with period `τ` under uniform delay preservation. -/
theorem PreservesUniformDelay.periodic_deriv {τ : ℝ} {ξ : ℝ → ℝ}
    (h : PreservesUniformDelay τ ξ) : Function.Periodic (deriv ξ) τ :=
  h.deriv_add_tau

/-! ### 4. Condition C: undistorted time scale (ratio preservation) -/

/-- Infinitesimal preservation of arbitrary four-point time ratios
`t₁ - t₂ = γ (t₃ - t₄) → ξ(t₁) - ξ(t₂) = γ (ξ(t₃) - ξ(t₄))` for pairwise distinct
`t₁, t₂, t₃, t₄ ∈ ℝ`. -/
def PreservesTimeRatio (ξ : ℝ → ℝ) : Prop :=
  ∀ ⦃t₁ t₂ t₃ t₄ γ : ℝ⦄,
    t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ → t₂ ≠ t₄ → t₃ ≠ t₄ →
    t₁ - t₂ = γ * (t₃ - t₄) → ξ t₁ - ξ t₂ = γ * (ξ t₃ - ξ t₄)

lemma preservesTimeRatio_def (ξ : ℝ → ℝ) :
    PreservesTimeRatio ξ =
      ∀ ⦃t₁ t₂ t₃ t₄ γ : ℝ⦄,
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ → t₂ ≠ t₄ → t₃ ≠ t₄ →
        t₁ - t₂ = γ * (t₃ - t₄) → ξ t₁ - ξ t₂ = γ * (ξ t₃ - ξ t₄) := by rfl

@[simp] lemma preservesTimeRatio_iff (ξ : ℝ → ℝ) :
    PreservesTimeRatio ξ ↔
      ∀ ⦃t₁ t₂ t₃ t₄ γ : ℝ⦄,
        t₁ ≠ t₂ → t₁ ≠ t₃ → t₁ ≠ t₄ → t₂ ≠ t₃ → t₂ ≠ t₄ → t₃ ≠ t₄ →
        t₁ - t₂ = γ * (t₃ - t₄) → ξ t₁ - ξ t₂ = γ * (ξ t₃ - ξ t₄) := by rfl

/-- Time component `ξ_sin(t) = sin(2πt / τ)` of the generator `X_sin` separating uniform delay
preservation from time-ratio preservation. -/
noncomputable def xiSin (τ t : ℝ) : ℝ := Real.sin (2 * Real.pi * t / τ)

lemma xiSin_def (τ t : ℝ) : xiSin τ t = Real.sin (2 * Real.pi * t / τ) := by rfl

/-- Projectable point symmetry generator `X_sin = sin(2πt / τ) ∂_t`. -/
noncomputable def sinDelaySymmetry (τ : ℝ) : Manifold.PointVectorField 1 :=
  mkProjectableSymmetry (xiSin τ) (fun _ _ ↦ 0)

lemma sinDelaySymmetry_def (τ : ℝ) :
    sinDelaySymmetry τ = mkProjectableSymmetry (xiSin τ) (fun _ _ ↦ 0) := by rfl

/-- The generator `X_sin` preserves uniform delay for every nonzero `τ`. -/
theorem preservesUniformDelay_xiSin {τ : ℝ} (hτ : τ ≠ 0) :
    PreservesUniformDelay τ (xiSin τ) := by
  rw [preservesUniformDelay_iff_const_linear_add_periodic hτ]
  refine ⟨0, xiSin τ, ?_, fun t ↦ by ring⟩
  intro t
  have harg : 2 * Real.pi * (t + τ) / τ = 2 * Real.pi * t / τ + 2 * Real.pi := by
    field_simp [hτ]
  rw [xiSin_def, xiSin_def, harg, Real.sin_add_two_pi]

/-- The generator `X_sin` fails time-ratio preservation for every nonzero `τ`. -/
theorem not_preservesTimeRatio_xiSin {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ PreservesTimeRatio (xiSin τ) := by
  intro h
  have h12 : τ / 4 ≠ 0 := by intro heq; exact hτ (by linarith)
  have h13 : τ / 4 ≠ 3 * τ / 4 := by intro heq; exact hτ (by linarith)
  have h14 : τ / 4 ≠ τ / 2 := by intro heq; exact hτ (by linarith)
  have h23 : (0 : ℝ) ≠ 3 * τ / 4 := by intro heq; exact hτ (by linarith)
  have h24 : (0 : ℝ) ≠ τ / 2 := by intro heq; exact hτ (by linarith)
  have h34 : 3 * τ / 4 ≠ τ / 2 := by intro heq; exact hτ (by linarith)
  have heq := h h12 h13 h14 h23 h24 h34 (γ := 1) (by ring)
  have h1 : 2 * Real.pi * (τ / 4) / τ = Real.pi / 2 := by field_simp [hτ]; ring
  have h2 : 2 * Real.pi * (3 * τ / 4) / τ = 3 * Real.pi / 2 := by field_simp [hτ]; ring
  have h3 : 2 * Real.pi * (τ / 2) / τ = Real.pi := by field_simp [hτ]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have hsplit : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [hsplit, Real.sin_add_pi, Real.sin_pi_div_two]
  simp only [xiSin_def, h1, h2, h3, mul_zero, zero_div, Real.sin_pi_div_two, Real.sin_zero,
    hsin3, Real.sin_pi] at heq
  norm_num at heq

/-- Purely algebraic characterization of time-ratio preservation: `ξ` preserves four-point time
ratios if and only if `ξ(t) = α t + β` for constants `α, β ∈ ℝ`. -/
theorem preservesTimeRatio_iff_affine (ξ : ℝ → ℝ) :
    PreservesTimeRatio ξ ↔ ∃ α β : ℝ, ∀ t : ℝ, ξ t = α * t + β := by
  constructor
  · intro h
    set α : ℝ := ξ 2 - ξ 1
    set β : ℝ := ξ 0
    have hgen : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ 2 → ξ t = α * t + β := by
      intro t ht0 ht1 ht2
      have heq := h ht0 ht2 ht1 (by norm_num) (by norm_num) (by norm_num) (γ := t) (by ring)
      dsimp only [α, β]
      linarith
    have h3 : ξ 3 = α * 3 + β := hgen 3 (by norm_num) (by norm_num) (by norm_num)
    have h4 : ξ 4 = α * 4 + β := hgen 4 (by norm_num) (by norm_num) (by norm_num)
    have h1 : ξ 1 = α * 1 + β := by
      have heq := h (t₁ := 1) (t₂ := 0) (t₃ := 4) (t₄ := 3) (γ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by ring)
      dsimp only [β] at h3 h4 ⊢
      linarith
    have h2 : ξ 2 = α * 2 + β := by
      dsimp only [α] at h1 ⊢
      linarith
    refine ⟨α, β, fun t ↦ ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simp [β]
    · by_cases ht1 : t = 1
      · subst ht1; exact h1
      · by_cases ht2 : t = 2
        · subst ht2; exact h2
        · exact hgen t ht0 ht1 ht2
  · rintro ⟨α, β, hξ⟩ t₁ t₂ t₃ t₄ γ _ _ _ _ _ _ hrat
    rw [hξ t₁, hξ t₂, hξ t₃, hξ t₄]
    calc
      α * t₁ + β - (α * t₂ + β) = α * (t₁ - t₂) := by ring
      _ = α * (γ * (t₃ - t₄)) := by rw [hrat]
      _ = γ * (α * t₃ + β - (α * t₄ + β)) := by ring

/-- Time-ratio preservation implies uniform delay preservation for every delay `τ`. -/
theorem PreservesTimeRatio.preservesUniformDelay {ξ : ℝ → ℝ} (h : PreservesTimeRatio ξ)
    (τ : ℝ) : PreservesUniformDelay τ ξ := by
  obtain ⟨α, β, hξ⟩ := (preservesTimeRatio_iff_affine ξ).mp h
  intro t s
  rw [hξ t, hξ (t - τ), hξ s, hξ (s - τ)]
  ring

/-! ### 5. Illustrative first-integral example (`ü⁺ = ü⁻`) and errata witness -/

/-- Illustrative two-delay DODE residual `ü⁺ - ü⁻ = 0`. -/
def example71DODE (z : DODEJet) : ℝ := z.1.2.2.2 - z.2.2.2.2.2

lemma example71DODE_def (z : DODEJet) : example71DODE z = z.1.2.2.2 - z.2.2.2.2.2 := by rfl

/-- Differential first integral `I = u̇⁺ - u̇⁻` for `ü⁺ = ü⁻`. -/
def example71DiffIntegral (r : DiffIntJet) : ℝ := r.1.2.2 - r.2.2.2.2

lemma example71DiffIntegral_def (r : DiffIntJet) :
    example71DiffIntegral r = r.1.2.2 - r.2.2.2.2 := by rfl

/-- Repaired difference first integral `J₊ = ü + ü⁻` for `ü⁺ = ü⁻`. -/
def example71DiffceIntegralRepaired (w : DiffceIntJet) : ℝ := w.1.2.2.2 + w.2.2.2.2

lemma example71DiffceIntegralRepaired_def (w : DiffceIntJet) :
    example71DiffceIntegralRepaired w = w.1.2.2.2 + w.2.2.2.2 := by rfl

/-- Candidate difference functional `J₋ = ü - ü⁻` stated in the illustrative example of the source
preprint (refuted below by `example71Counterexample`). -/
def example71DiffceIntegralPaper (w : DiffceIntJet) : ℝ := w.1.2.2.2 - w.2.2.2.2

lemma example71DiffceIntegralPaper_def (w : DiffceIntJet) :
    example71DiffceIntegralPaper w = w.1.2.2.2 - w.2.2.2.2 := by rfl

private def example71DiffIntegralCLM : DiffIntJet →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ PtJet1 (PtJet1 × PtJet1)))) -
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ PtJet1 PtJet1).comp
          (ContinuousLinearMap.snd ℝ PtJet1 (PtJet1 × PtJet1)))))

/-- Infinitesimal differential conservation `D̄(u̇⁺ - u̇⁻) = 0` on solutions of `ü⁺ = ü⁻`. -/
theorem satisfiesDiffFirstIntegralEqOn_example71 (τ : ℝ) :
    SatisfiesDiffFirstIntegralEqOn example71DODE τ Set.univ example71DiffIntegral := by
  rw [satisfiesDiffFirstIntegralEqOn_def]
  intro u _ hsol t ht
  have heq : example71DiffIntegral = fun r ↦ example71DiffIntegralCLM r := by
    funext r
    simp [example71DiffIntegral_def, example71DiffIntegralCLM]
  rw [totalDerivBar_def, heq, example71DiffIntegralCLM.fderiv]
  have hzero := (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  simpa [example71DiffIntegralCLM, dtTangent1_def, example71DODE_def] using hzero

/-- `I = u̇⁺ - u̇⁻` is a differential first integral of `ü⁺ = ü⁻` on `ℝ`. -/
theorem isDifferentialFirstIntegralOn_example71 (τ : ℝ) :
    IsDifferentialFirstIntegralOn example71DODE τ Set.univ example71DiffIntegral := by
  refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_univ isPreconnected_univ
    ?_ (satisfiesDiffFirstIntegralEqOn_example71 τ)
  intro u _ t _
  have heq : example71DiffIntegral = fun r ↦ example71DiffIntegralCLM r := by
    funext r
    simp [example71DiffIntegral_def, example71DiffIntegralCLM]
  rw [heq]
  exact example71DiffIntegralCLM.differentiableAt

/-- The repaired quantity `J₊ = ü + ü⁻` is a difference first integral of `ü⁺ = ü⁻` on `ℝ`. -/
theorem isDifferenceFirstIntegralOn_example71_repaired (τ : ℝ) :
    IsDifferenceFirstIntegralOn example71DODE τ Set.univ example71DiffceIntegralRepaired := by
  rw [isDifferenceFirstIntegralOn_def]
  intro u _ hsol t ht
  have hzero := (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  rw [shiftDiff2_def, example71DiffceIntegralRepaired_def, example71DiffceIntegralRepaired_def]
  rw [example71DODE_def] at hzero
  linarith

/-- Smooth periodic counterexample `u(t) = cos(πt / τ)` solving `ü⁺ = ü⁻` while refuting
`(S₊ - 1)(ü - ü⁻) = 0`. -/
noncomputable def example71Counterexample (τ t : ℝ) : ℝ := Real.cos (Real.pi * t / τ)

lemma example71Counterexample_def (τ t : ℝ) :
    example71Counterexample τ t = Real.cos (Real.pi * t / τ) := by rfl

/-- The counterexample `u(t) = cos(πt / τ)` is `C^∞` on `ℝ`. -/
theorem contDiff_example71Counterexample (τ : ℝ) :
    ContDiff ℝ ∞ (example71Counterexample τ) := by
  have heq : example71Counterexample τ = fun t ↦ Real.cos ((Real.pi / τ) * t) := by
    funext t
    rw [example71Counterexample_def]
    congr 1
    ring
  rw [heq]
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma deriv_example71Counterexample (τ t : ℝ) :
    deriv (example71Counterexample τ) t = -(Real.pi / τ) * Real.sin (Real.pi * t / τ) := by
  have heq : example71Counterexample τ = Real.cos ∘ fun s ↦ (Real.pi / τ) * s := by
    funext s
    rw [example71Counterexample_def, Function.comp_apply]
    congr 1
    ring
  have h1 : HasDerivAt (fun s ↦ (Real.pi / τ) * s) (Real.pi / τ) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.pi / τ)
  have h2 := (Real.hasDerivAt_cos ((Real.pi / τ) * t)).comp t h1
  rw [heq, h2.deriv]
  have harg : Real.pi / τ * t = Real.pi * t / τ := by ring
  rw [harg]
  ring

private lemma deriv2_example71Counterexample (τ t : ℝ) :
    deriv (deriv (example71Counterexample τ)) t =
      -(Real.pi / τ) ^ 2 * Real.cos (Real.pi * t / τ) := by
  have heq : deriv (example71Counterexample τ) =
      fun s ↦ -(Real.pi / τ) * (Real.sin ∘ fun r ↦ (Real.pi / τ) * r) s := by
    funext s
    rw [deriv_example71Counterexample, Function.comp_apply]
    have harg : Real.pi / τ * s = Real.pi * s / τ := by ring
    rw [harg]
  have h1 : HasDerivAt (fun s ↦ (Real.pi / τ) * s) (Real.pi / τ) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.pi / τ)
  have h2 := ((Real.hasDerivAt_sin ((Real.pi / τ) * t)).comp t h1).const_mul (-(Real.pi / τ))
  rw [heq, h2.deriv]
  have harg : Real.pi / τ * t = Real.pi * t / τ := by ring
  rw [harg]
  ring

/-- For every `τ > 0`, `u(t) = cos(πt / τ)` solves `ü⁺ = ü⁻` on all of `ℝ`. -/
theorem isDODESolutionOn_example71Counterexample {τ : ℝ} (hτ : 0 < τ) :
    IsDODESolutionOn example71DODE τ Set.univ (example71Counterexample τ) := by
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  rw [isDODESolutionOn_iff]
  intro t _
  simp only [example71DODE_def, curveDODEJet_def, curveJet2_def, deriv2_example71Counterexample]
  have hp : Real.pi * (t + τ) / τ = Real.pi * t / τ + Real.pi := by field_simp [hτ0]
  have hm : Real.pi * (t - τ) / τ = Real.pi * t / τ - Real.pi := by field_simp [hτ0]
  rw [hp, hm, Real.cos_add_pi, Real.cos_sub_pi]
  ring

/-- Counterexample refuting the source preprint's formula `J = ü - ü⁻` as a difference first
integral of `ü⁺ = ü⁻` for every positive delay `τ > 0`. -/
theorem not_isDifferenceFirstIntegralOn_example71_paper {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsDifferenceFirstIntegralOn example71DODE τ Set.univ example71DiffceIntegralPaper := by
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  rw [isDifferenceFirstIntegralOn_def]
  intro hJ
  have h0 := hJ ((contDiff_example71Counterexample τ).of_le (by simp))
    (isDODESolutionOn_example71Counterexample hτ) 0 (Set.mem_univ 0)
  simp only [shiftDiff2_def, example71DiffceIntegralPaper_def, curveDODEJet_def, curveJet2_def,
    deriv2_example71Counterexample] at h0
  have hp : Real.pi * (0 + τ) / τ = Real.pi := by field_simp [hτ0]; ring
  have hm : Real.pi * (0 - τ) / τ = -Real.pi := by field_simp [hτ0]; ring
  simp only [hp, hm, mul_zero, zero_div, Real.cos_pi, Real.cos_zero, Real.cos_neg] at h0
  have hpi : (Real.pi / τ) ^ 2 > 0 := sq_pos_of_pos (div_pos Real.pi_pos hτ)
  linarith

end Papers.arxiv_2303_09102
