module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.Systems2D
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Validations: 2D Gaussian ADE and Compressible Navier-Stokes Couette Flows

Formalizes the exact analytical benchmark solutions and physical parameters from Section 5 of
Wissocq and Abgrall (`arXiv:2312.16323`), under standard Lean axioms.

## Main declarations

- `adeGaussianExact`, `adeGaussianPaper`, `adeGaussianInit`, `adePaperKnudsen`:
  exact 2D Gaussian advection-diffusion solution, initial condition, and Knudsen number
  (`main.tex:1423-1455`).
- `isConvectionDiffusionSolution_adeGaussianExact`,
  `isConvectionDiffusionSolution_adeGaussianPaper`, `adePaperCases_valid`: PDE verification on
  `{tx | 0 < delta^2 + 4 * α * tx.1}` (covering both `α > 0` and pure-advection `α = 0`) and
  parameter verification for cases (a), (b), and (c).
- `nsTemperature`, `couetteState`, `couetteIsoTemp`, `couetteAdiabTemp`: ideal-gas temperature,
  Couette conservative state, and isothermal/adiabatic exact temperature profiles
  (`main.tex:1606-1661`).
- `isConvectionDiffusionSolution_couetteIso`, `isConvectionDiffusionSolution_couetteAdiab`,
  `couette_paper_nonvacuous`: full 2D Navier-Stokes PDE verification for both thermal Couette
  profiles, wall boundary conditions, domain membership, and joint non-vacuity at the paper
  parameters.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Section 5.1 (`main.tex:1423-1455`): `adeGaussianExact`, `adeGaussianPaper`,
    `adeGaussianInit`, `adePaperKnudsen`, `isConvectionDiffusionSolution_adeGaussianExact`,
    `adePaperCases_valid`.
  - Section 5.2 (, `main.tex:1606-1661`): `nsTemperature`,
    `couetteState`, `couetteIsoTemp`, `couetteAdiabTemp`,
    `isConvectionDiffusionSolution_couetteIso`, `isConvectionDiffusionSolution_couetteAdiab`,
    `couette_paper_nonvacuous`.

## Formalization Notes

None in this module; the literal subcharacteristic condition without absolute values on
`main.tex:1431, 1611` is recorded in `Errata.lean`, and the sharp `|·|` bound is verified here.
-/

public section

open Matrix
open scoped Topology

namespace Papers.arxiv_2312_16323

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private noncomputable def coordProj2 (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) j

private noncomputable def timeProj : (ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)

private noncomputable def spaceProj (j : Fin 2) : (ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
  (coordProj2 j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))

@[simp]
private lemma coordProj2_single (j i : Fin 2) :
    coordProj2 j (Pi.single i (1 : ℝ)) = if j = i then 1 else 0 := by
  simp [coordProj2, Pi.single_apply]

@[simp]
private lemma timeProj_unit_t : timeProj (1, (0 : Fin 2 → ℝ)) = 1 := rfl

@[simp]
private lemma spaceProj_unit_t (j : Fin 2) : spaceProj j (1, (0 : Fin 2 → ℝ)) = 0 := rfl

private lemma hasFDerivAt_div_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv (𝕜 := ℝ) hg0).comp x hg).congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  refine ((hf.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (f y) (g y)).symm)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

/-! ### 1. Section 5.1: 2D Gaussian Advection-Diffusion Exact Solution -/

section GaussianADE

/-- Exact 2D Gaussian advection-diffusion solution (`main.tex:1444`):
`u(t, x) = u0 + amp * (1 / (1 + 4 α t / δ²)) * exp(-((x₁ - 1/2 - c₁ t)² + (x₂ - 1/2 - c₂ t)²) /`
`(δ² + 4 α t))`. -/
noncomputable def adeGaussianExact (u0 amp delta c₁ c₂ α : ℝ)
    (tx : ℝ × (Fin 2 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ u0 + amp * (1 / (1 + 4 * α * tx.1 / delta ^ 2)) *
    Real.exp (-(((tx.2 0 - 1 / 2 - c₁ * tx.1) ^ 2 +
      (tx.2 1 - 1 / 2 - c₂ * tx.1) ^ 2) / (delta ^ 2 + 4 * α * tx.1)))

lemma adeGaussianExact_def (u0 amp delta c₁ c₂ α : ℝ) :
    adeGaussianExact u0 amp delta c₁ c₂ α = fun tx _ ↦
      u0 + amp * (1 / (1 + 4 * α * tx.1 / delta ^ 2)) *
        Real.exp (-(((tx.2 0 - 1 / 2 - c₁ * tx.1) ^ 2 +
          (tx.2 1 - 1 / 2 - c₂ * tx.1) ^ 2) / (delta ^ 2 + 4 * α * tx.1))) := by rfl

@[simp, grind =]
lemma adeGaussianExact_apply (u0 amp delta c₁ c₂ α : ℝ)
    (tx : ℝ × (Fin 2 → ℝ)) (r : Fin 1) :
    adeGaussianExact u0 amp delta c₁ c₂ α tx r =
      u0 + amp * (1 / (1 + 4 * α * tx.1 / delta ^ 2)) *
        Real.exp (-(((tx.2 0 - 1 / 2 - c₁ * tx.1) ^ 2 +
          (tx.2 1 - 1 / 2 - c₂ * tx.1) ^ 2) / (delta ^ 2 + 4 * α * tx.1))) := by rfl

/-- Paper specialization of the exact 2D Gaussian solution with `u0 = 1`, `amp = 0.01`, `δ = 0.1`
(`main.tex:1444`). -/
noncomputable def adeGaussianPaper (c₁ c₂ α : ℝ) : ℝ × (Fin 2 → ℝ) → (Fin 1 → ℝ) :=
  adeGaussianExact 1 (1 / 100) (1 / 10) c₁ c₂ α

lemma adeGaussianPaper_def (c₁ c₂ α : ℝ) :
    adeGaussianPaper c₁ c₂ α = adeGaussianExact 1 (1 / 100) (1 / 10) c₁ c₂ α := by rfl

@[simp, grind =]
lemma adeGaussianPaper_apply (c₁ c₂ α : ℝ) (tx : ℝ × (Fin 2 → ℝ)) (r : Fin 1) :
    adeGaussianPaper c₁ c₂ α tx r =
      adeGaussianExact 1 (1 / 100) (1 / 10) c₁ c₂ α tx r := by rfl

/-- Initial Gaussian state at `t = 0` (`main.tex:1436`, `δ = 0.1`). -/
noncomputable def adeGaussianInit (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 1 + (1 / 100 : ℝ) *
    Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) / (1 / 10 : ℝ) ^ 2))

lemma adeGaussianInit_def :
    adeGaussianInit = fun x _ ↦ 1 + (1 / 100 : ℝ) *
      Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) / (1 / 10 : ℝ) ^ 2)) := by rfl

@[simp, grind =]
lemma adeGaussianInit_apply (x : Fin 2 → ℝ) (r : Fin 1) :
    adeGaussianInit x r = 1 + (1 / 100 : ℝ) *
      Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) / (1 / 10 : ℝ) ^ 2)) := by rfl

/-- Evaluation of `adeGaussianExact` at `t = 0` recovers the initial Gaussian profile. -/
theorem adeGaussianExact_zero (u0 amp delta c₁ c₂ α : ℝ) (x : Fin 2 → ℝ) :
    adeGaussianExact u0 amp delta c₁ c₂ α (0, x) =
      fun _ ↦ u0 + amp * Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) / delta ^ 2)) := by
  ext r
  simp [adeGaussianExact_apply]

/-- Evaluation of `adeGaussianPaper` at `t = 0` equals `adeGaussianInit` (`main.tex:1436`). -/
theorem adeGaussianPaper_zero (c₁ c₂ α : ℝ) (x : Fin 2 → ℝ) :
    adeGaussianPaper c₁ c₂ α (0, x) = adeGaussianInit x := by
  ext r
  simp [adeGaussianPaper_apply, adeGaussianInit_apply]

/-- Knudsen number `ε = α / (a δ)` for the advection-diffusion Gaussian benchmark
(`main.tex:1440`). -/
noncomputable def adePaperKnudsen (α a delta : ℝ) : ℝ := α / (a * delta)

lemma adePaperKnudsen_def : adePaperKnudsen = fun α a delta ↦ α / (a * delta) := by rfl

@[simp, grind =]
lemma adePaperKnudsen_apply (α a delta : ℝ) :
    adePaperKnudsen α a delta = α / (a * delta) := by rfl

private noncomputable def adeSpatialScalar (u0 amp delta c₁ c₂ α t : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  let s0 := delta ^ 2 + 4 * α * t
  let ampT := amp * (delta ^ 2 / s0)
  let ξ0 := y 0 - 1 / 2 - c₁ * t
  let ξ1 := y 1 - 1 / 2 - c₂ * t
  u0 + ampT * Real.exp (-((ξ0 ^ 2 + ξ1 ^ 2) / s0))

private lemma adeGaussianExact_eq_spatialScalar {u0 amp delta c₁ c₂ α t : ℝ}
    (hdelta : delta ≠ 0) (hs : delta ^ 2 + 4 * α * t ≠ 0) (y : Fin 2 → ℝ) :
    adeGaussianExact u0 amp delta c₁ c₂ α (t, y) =
      fun _ ↦ adeSpatialScalar u0 amp delta c₁ c₂ α t y := by
  ext r
  simp only [adeGaussianExact_apply, adeSpatialScalar]
  have h1 : 1 / (1 + 4 * α * t / delta ^ 2) = delta ^ 2 / (delta ^ 2 + 4 * α * t) := by
    field_simp
  rw [h1]

private lemma hasFDerivAt_adeSpatialScalar {u0 amp delta c₁ c₂ α t : ℝ} (y : Fin 2 → ℝ) :
    let s0 := delta ^ 2 + 4 * α * t
    let ξ0 := y 0 - 1 / 2 - c₁ * t
    let ξ1 := y 1 - 1 / 2 - c₂ * t
    let G := amp * (delta ^ 2 / s0) * Real.exp (-((ξ0 ^ 2 + ξ1 ^ 2) / s0))
    HasFDerivAt (adeSpatialScalar u0 amp delta c₁ c₂ α t)
      ((-(2 / s0) * G) • (ξ0 • coordProj2 0 + ξ1 • coordProj2 1)) y := by
  let s0 := delta ^ 2 + 4 * α * t
  let ampT := amp * (delta ^ 2 / s0)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 - 1 / 2 - c₁ * t) (coordProj2 0) y :=
    ((coordProj2 0).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub_const (c₁ * t)
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 - 1 / 2 - c₂ * t) (coordProj2 1) y :=
    ((coordProj2 1).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub_const (c₂ * t)
  have hr2 : HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ -(((z 0 - 1 / 2 - c₁ * t) ^ 2 + (z 1 - 1 / 2 - c₂ * t) ^ 2) / s0))
      ((-(2 / s0)) • ((y 0 - 1 / 2 - c₁ * t) • coordProj2 0 +
        (y 1 - 1 / 2 - c₂ * t) • coordProj2 1)) y := by
    have hsq := (((h0.pow 2).add (h1.pow 2)).const_mul (-(s0⁻¹)))
    refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply]; ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hexp := (hr2.exp.const_mul ampT).const_add u0
  refine (hexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_ade_spacetime {u0 amp delta c₁ c₂ α : ℝ} (hdelta : delta ≠ 0)
    {t : ℝ} {x : Fin 2 → ℝ} (ht : 0 < delta ^ 2 + 4 * α * t) :
    let s0 := delta ^ 2 + 4 * α * t
    let ξ0 := x 0 - 1 / 2 - c₁ * t
    let ξ1 := x 1 - 1 / 2 - c₂ * t
    let G := amp * (delta ^ 2 / s0) * Real.exp (-((ξ0 ^ 2 + ξ1 ^ 2) / s0))
    DifferentiableAt ℝ (adeGaussianExact u0 amp delta c₁ c₂ α) (t, x) ∧
      fderiv ℝ (adeGaussianExact u0 amp delta c₁ c₂ α) (t, x) (1, 0) 0 =
        (-4 * α / s0 + 2 * (c₁ * ξ0 + c₂ * ξ1) / s0 +
          4 * α * (ξ0 ^ 2 + ξ1 ^ 2) / s0 ^ 2) * G := by
  let s0 := delta ^ 2 + 4 * α * t
  have hs0 : s0 ≠ 0 := ht.ne'
  let s : (ℝ × (Fin 2 → ℝ)) → ℝ := fun p ↦ delta ^ 2 + 4 * α * p.1
  have hs' : HasFDerivAt s ((4 * α) • timeProj) (t, x) := by
    have ht0 : HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦ p.1) timeProj (t, x) := timeProj.hasFDerivAt
    exact (ht0.const_mul (4 * α)).const_add (delta ^ 2)
  have hw : HasFDerivAt (fun p ↦ amp * (delta ^ 2 / s p))
      ((-(4 * α * amp * delta ^ 2 / s0 ^ 2)) • timeProj) (t, x) := by
    have hd := (hasFDerivAt_div_fun (hasFDerivAt_const (delta ^ 2) (t, x)) hs' hs0).const_mul amp
    refine hd.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, smul_zero, zero_sub, neg_apply, smul_eq_mul]
    change amp * -(delta ^ 2 / s0 ^ 2 * (4 * α * timeProj v)) =
      -(4 * α * amp * delta ^ 2 / s0 ^ 2) * timeProj v
    field_simp
  have hξ0 : HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 - 1 / 2 - c₁ * p.1)
      (spaceProj 0 - c₁ • timeProj) (t, x) :=
    ((spaceProj 0).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub (timeProj.hasFDerivAt.const_mul c₁)
  have hξ1 : HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 1 - 1 / 2 - c₂ * p.1)
      (spaceProj 1 - c₂ • timeProj) (t, x) :=
    ((spaceProj 1).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub (timeProj.hasFDerivAt.const_mul c₂)
  have hr2 : HasFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) ↦
        (p.2 0 - 1 / 2 - c₁ * p.1) ^ 2 + (p.2 1 - 1 / 2 - c₂ * p.1) ^ 2)
      ((2 • (x 0 - 1 / 2 - c₁ * t) ^ (2 - 1)) • (spaceProj 0 - c₁ • timeProj) +
        (2 • (x 1 - 1 / 2 - c₂ * t) ^ (2 - 1)) • (spaceProj 1 - c₂ • timeProj)) (t, x) :=
    (hξ0.pow 2).add (hξ1.pow 2)
  have hq : HasFDerivAt
      (fun p : ℝ × (Fin 2 → ℝ) ↦
        -(((p.2 0 - 1 / 2 - c₁ * p.1) ^ 2 + (p.2 1 - 1 / 2 - c₂ * p.1) ^ 2) / s p))
      (-((s (t, x))⁻¹ •
          ((2 • (x 0 - 1 / 2 - c₁ * t) ^ (2 - 1)) • (spaceProj 0 - c₁ • timeProj) +
            (2 • (x 1 - 1 / 2 - c₂ * t) ^ (2 - 1)) • (spaceProj 1 - c₂ • timeProj)) -
        (((x 0 - 1 / 2 - c₁ * t) ^ 2 + (x 1 - 1 / 2 - c₂ * t) ^ 2) / s (t, x) ^ 2) •
          ((4 * α) • timeProj))) (t, x) :=
    (hasFDerivAt_div_fun hr2 hs' hs0).neg
  have hexp := (hw.mul hq.exp).const_add u0
  have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ adeGaussianExact u0 amp delta c₁ c₂ α p 0) =ᶠ[𝓝 (t, x)]
      fun p : ℝ × (Fin 2 → ℝ) ↦
        u0 + ((fun q ↦ amp * (delta ^ 2 / s q)) *
          fun q ↦ Real.exp (-(((q.2 0 - 1 / 2 - c₁ * q.1) ^ 2 +
            (q.2 1 - 1 / 2 - c₂ * q.1) ^ 2) / s q))) p := by
    have hopen : IsOpen {p : ℝ × (Fin 2 → ℝ) | 0 < delta ^ 2 + 4 * α * p.1} :=
      isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul continuous_fst))
    filter_upwards [hopen.mem_nhds ht] with p hp
    have h1 : 1 / (1 + 4 * α * p.1 / delta ^ 2) = delta ^ 2 / s p := by
      have hp' : s p ≠ 0 := hp.ne'
      dsimp only [s]
      field_simp
    simp only [adeGaussianExact_apply, Pi.mul_apply, s]
    rw [h1]
  have hcomp := hexp.congr_of_eventuallyEq heq
  have hvec : HasFDerivAt (adeGaussianExact u0 amp delta c₁ c₂ α)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (amp * (delta ^ 2 / s (t, x))) •
            Real.exp (-((((t, x).2 0 - 1 / 2 - c₁ * (t, x).1) ^ 2 +
              ((t, x).2 1 - 1 / 2 - c₂ * (t, x).1) ^ 2) / s (t, x))) •
              -((s (t, x))⁻¹ •
                  ((2 • (x 0 - 1 / 2 - c₁ * t) ^ (2 - 1)) • (spaceProj 0 - c₁ • timeProj) +
                    (2 • (x 1 - 1 / 2 - c₂ * t) ^ (2 - 1)) • (spaceProj 1 - c₂ • timeProj)) -
                (((x 0 - 1 / 2 - c₁ * t) ^ 2 + (x 1 - 1 / 2 - c₂ * t) ^ 2) / s (t, x) ^ 2) •
                  (4 * α) • timeProj) +
          Real.exp (-((((t, x).2 0 - 1 / 2 - c₁ * (t, x).1) ^ 2 +
            ((t, x).2 1 - 1 / 2 - c₂ * (t, x).1) ^ 2) / s (t, x))) •
            -(4 * α * amp * delta ^ 2 / s0 ^ 2) • timeProj) (t, x) := by
    rw [hasFDerivAt_pi]
    intro r
    fin_cases r
    exact hcomp
  refine ⟨hvec.differentiableAt, ?_⟩
  rw [hvec.fderiv, ContinuousLinearMap.pi_apply]
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, timeProj_unit_t, spaceProj_unit_t, zero_sub, s]
  norm_num only [pow_one]
  field_simp [hs0]
  ring

/-- Exact PDE verification for Section 5.1 (`main.tex:1427, 1444`): whenever `delta ≠ 0`,
`adeGaussianExact u0 amp delta c₁ c₂ α` is a classical solution of `adeSystem c₁ c₂ α` on
`{tx | 0 < delta ^ 2 + 4 * α * tx.1}` (covering both `α > 0` and pure-advection `α = 0`). -/
theorem isConvectionDiffusionSolution_adeGaussianExact {u0 amp delta c₁ c₂ α : ℝ}
    (hdelta : delta ≠ 0) :
    IsConvectionDiffusionSolution (adeSystem c₁ c₂ α)
      {tx : ℝ × (Fin 2 → ℝ) | 0 < delta ^ 2 + 4 * α * tx.1}
      (adeGaussianExact u0 amp delta c₁ c₂ α) := by
  rw [isConvectionDiffusionSolution_def]
  intro t x hx
  change 0 < delta ^ 2 + 4 * α * t at hx
  let s0 := delta ^ 2 + 4 * α * t
  have hs0 : s0 ≠ 0 := hx.ne'
  let ux : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun y ↦ adeGaussianExact u0 amp delta c₁ c₂ α (t, y)
  have hux_eq : ux = fun y _ ↦ adeSpatialScalar u0 amp delta c₁ c₂ α t y :=
    funext fun y ↦ adeGaussianExact_eq_spatialScalar hdelta hs0 y
  have hux_deriv : ∀ y : Fin 2 → ℝ,
      HasFDerivAt ux
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (-(2 / s0) * (amp * (delta ^ 2 / s0) *
            Real.exp (-(((y 0 - 1 / 2 - c₁ * t) ^ 2 +
              (y 1 - 1 / 2 - c₂ * t) ^ 2) / s0)))) •
            ((y 0 - 1 / 2 - c₁ * t) • coordProj2 0 +
              (y 1 - 1 / 2 - c₂ * t) • coordProj2 1)) y := by
    intro y
    rw [hux_eq, hasFDerivAt_pi]
    intro r
    fin_cases r
    exact hasFDerivAt_adeSpatialScalar y
  have hflux_deriv : ∀ i : Fin 2,
      HasFDerivAt (fun y ↦ (adeSystem c₁ c₂ α).flux i (ux y))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (match i.val with | 0 => c₁ | _ => c₂) •
            ((-(2 / s0) * (amp * (delta ^ 2 / s0) *
              Real.exp (-(((x 0 - 1 / 2 - c₁ * t) ^ 2 +
                (x 1 - 1 / 2 - c₂ * t) ^ 2) / s0)))) •
              ((x 0 - 1 / 2 - c₁ * t) • coordProj2 0 +
                (x 1 - 1 / 2 - c₂ * t) • coordProj2 1))) x := by
    intro i
    rw [hasFDerivAt_pi]
    intro r
    fin_cases r
    have hcomp := (hasFDerivAt_adeSpatialScalar (u0 := u0) (amp := amp) (delta := delta)
      (c₁ := c₁) (c₂ := c₂) (α := α) (t := t) x).const_mul (match i.val with | 0 => c₁ | _ => c₂)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy := congrFun (adeGaussianExact_eq_spatialScalar (u0 := u0) (amp := amp)
      (delta := delta) (c₁ := c₁) (c₂ := c₂) (α := α) hdelta hs0 y) 0
    fin_cases i
    · change (adeSystem c₁ c₂ α).flux 0 (ux y) 0 = c₁ * adeSpatialScalar u0 amp delta c₁ c₂ α t y
      rw [adeSystem_flux_zero]
      exact congrArg (c₁ * ·) hy
    · change (adeSystem c₁ c₂ α).flux 1 (ux y) 0 = c₂ * adeSpatialScalar u0 amp delta c₁ c₂ α t y
      rw [adeSystem_flux_one]
      exact congrArg (c₂ * ·) hy
  let G : (Fin 2 → ℝ) → ℝ := fun y ↦
    amp * (delta ^ 2 / s0) *
      Real.exp (-(((y 0 - 1 / 2 - c₁ * t) ^ 2 + (y 1 - 1 / 2 - c₂ * t) ^ 2) / s0))
  have hG_deriv : ∀ y : Fin 2 → ℝ,
      HasFDerivAt G
        ((-(2 / s0) * G y) •
          ((y 0 - 1 / 2 - c₁ * t) • coordProj2 0 +
            (y 1 - 1 / 2 - c₂ * t) • coordProj2 1)) y := by
    intro y
    have hsp := hasFDerivAt_adeSpatialScalar (u0 := 0) (amp := amp) (delta := delta)
      (c₁ := c₁) (c₂ := c₂) (α := α) (t := t) y
    refine hsp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [G, adeSpatialScalar, s0]
    ring
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdiff_eq : ∀ (i : Fin 2) (y : Fin 2 → ℝ),
      (∑ j : Fin 2, (adeSystem c₁ c₂ α).diff (ux y) i j *ᵥ fderiv ℝ ux y (Pi.single j 1)) =
        fun _ ↦ α * (-(2 / s0) * (match i.val with
          | 0 => y 0 - 1 / 2 - c₁ * t
          | _ => y 1 - 1 / 2 - c₂ * t) * G y) := by
    intro i y
    ext r
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [(hux_deriv y).fderiv]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [Finset.sum_apply, Fin.sum_univ_two, adeSystem_diff_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
        smul_eq_mul, mul_one, zero_mul, ite_true, ite_false, add_zero, Fin.val_zero,
        ContinuousLinearMap.pi_apply, smul_apply, add_apply, coordProj2_single, h01, h10, G, s0]
      ring
    · simp only [Finset.sum_apply, Fin.sum_univ_two, adeSystem_diff_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
        smul_eq_mul, mul_one, zero_mul, ite_true, ite_false, zero_add, Fin.val_one,
        ContinuousLinearMap.pi_apply, smul_apply, add_apply, coordProj2_single, h01, h10, G, s0]
      ring
  have hdiff_deriv : ∀ i : Fin 2,
      HasFDerivAt
        (fun y ↦ ∑ j : Fin 2, (adeSystem c₁ c₂ α).diff (ux y) i j *ᵥ fderiv ℝ ux y (Pi.single j 1))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (-(2 * α / s0)) •
            (G x • coordProj2 i +
              (match i.val with
              | 0 => x 0 - 1 / 2 - c₁ * t
              | _ => x 1 - 1 / 2 - c₂ * t) •
                ((-(2 / s0) * G x) •
                  ((x 0 - 1 / 2 - c₁ * t) • coordProj2 0 +
                    (x 1 - 1 / 2 - c₂ * t) • coordProj2 1)))) x := by
    intro i
    rw [hasFDerivAt_pi]
    intro r
    fin_cases r
    have hlin : HasFDerivAt
        (fun y : Fin 2 → ℝ ↦ match i.val with
          | 0 => y 0 - 1 / 2 - c₁ * t
          | _ => y 1 - 1 / 2 - c₂ * t)
        (coordProj2 i) x := by
      fin_cases i
      · exact ((coordProj2 0).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub_const (c₁ * t)
      · exact ((coordProj2 1).hasFDerivAt.sub_const (1 / 2 : ℝ)).sub_const (c₂ * t)
    have hprod := (hlin.mul (hG_deriv x)).const_mul (-(2 * α / s0))
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · rw [hdiff_eq i y]
      dsimp
      ring
    · ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      fin_cases i <;> dsimp <;> ring
  have htime := hasFDerivAt_ade_spacetime (u0 := u0) (amp := amp) (delta := delta)
    (c₁ := c₁) (c₂ := c₂) (α := α) hdelta (x := x) hx
  refine ⟨htime.1, (hux_deriv x).differentiableAt,
    fun i ↦ (hflux_deriv i).differentiableAt,
    fun i ↦ (hdiff_deriv i).differentiableAt, ?_⟩
  ext r
  obtain rfl := Subsingleton.elim r 0
  simp only [Pi.add_apply, Finset.sum_apply]
  conv_lhs => rw [Fin.sum_univ_two]
  conv_rhs => rw [Fin.sum_univ_two]
  rw [htime.2, (hflux_deriv 0).fderiv, (hflux_deriv 1).fderiv,
    (hdiff_deriv 0).fderiv, (hdiff_deriv 1).fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, add_apply, coordProj2_single, smul_eq_mul,
    Fin.val_zero, Fin.val_one]
  norm_num [Fin.ext_iff]
  have hs0' : delta ^ 2 + 4 * α * t ≠ 0 := hs0
  dsimp [G, s0]
  field_simp [hs0']
  ring

/-- Paper specialization: whenever `0 ≤ α`, `adeGaussianPaper c₁ c₂ α` solves `adeSystem c₁ c₂ α`
on the nonnegative time half-space `{tx | 0 ≤ tx.1}` (`main.tex:1444`). -/
theorem isConvectionDiffusionSolution_adeGaussianPaper {c₁ c₂ α : ℝ} (hα : 0 ≤ α) :
    IsConvectionDiffusionSolution (adeSystem c₁ c₂ α)
      {tx : ℝ × (Fin 2 → ℝ) | 0 ≤ tx.1} (adeGaussianPaper c₁ c₂ α) := by
  rw [isConvectionDiffusionSolution_def]
  intro t x ht
  have hpos : 0 < (1 / 10 : ℝ) ^ 2 + 4 * α * t := by
    have ht0 : 0 ≤ t := ht
    positivity
  have hsol := isConvectionDiffusionSolution_adeGaussianExact (u0 := 1) (amp := 1 / 100)
    (delta := 1 / 10) (c₁ := c₁) (c₂ := c₂) (α := α) (by norm_num)
  rw [isConvectionDiffusionSolution_def] at hsol
  exact hsol t x hpos

/-- Verification of the three benchmark parameter regimes (a), (b), and (c) of Section 5.1
(`main.tex:1452-1454`): subcharacteristic condition, exact Knudsen numbers, and PDE validity. -/
theorem adePaperCases_valid :
    (let α : ℝ := 1 / 100
     let a : ℝ := 21
     let delta : ℝ := 1 / 10
     let c₁ : ℝ := 10
     let c₂ : ℝ := 10
     2 * max |c₁| |c₂| < a ∧
       adePaperKnudsen α a delta = 1 / 210 ∧
       adePaperKnudsen α a delta < 1 / 200 ∧
       IsConvectionDiffusionSolution (adeSystem c₁ c₂ α)
         {tx : ℝ × (Fin 2 → ℝ) | 0 ≤ tx.1} (adeGaussianPaper c₁ c₂ α)) ∧
    (let α : ℝ := 1 / 100
     let a : ℝ := 1000
     let delta : ℝ := 1 / 10
     let c₁ : ℝ := 10
     let c₂ : ℝ := 10
     2 * max |c₁| |c₂| < a ∧
       adePaperKnudsen α a delta = 1 / 10000 ∧
       IsConvectionDiffusionSolution (adeSystem c₁ c₂ α)
         {tx : ℝ × (Fin 2 → ℝ) | 0 ≤ tx.1} (adeGaussianPaper c₁ c₂ α)) ∧
    (let α : ℝ := 0
     let a : ℝ := 21
     let delta : ℝ := 1 / 10
     let c₁ : ℝ := 10
     let c₂ : ℝ := 10
     2 * max |c₁| |c₂| < a ∧
       adePaperKnudsen α a delta = 0 ∧
       IsConvectionDiffusionSolution (adeSystem c₁ c₂ α)
         Set.univ (adeGaussianPaper c₁ c₂ α)) := by
  refine ⟨⟨by norm_num, by norm_num [adePaperKnudsen_apply],
      by norm_num [adePaperKnudsen_apply],
      isConvectionDiffusionSolution_adeGaussianPaper (by norm_num)⟩,
    ⟨by norm_num, by norm_num [adePaperKnudsen_apply],
      isConvectionDiffusionSolution_adeGaussianPaper (by norm_num)⟩,
    ⟨by norm_num, by norm_num [adePaperKnudsen_apply], ?_⟩⟩
  rw [isConvectionDiffusionSolution_def]
  intro t x _
  have hsol := isConvectionDiffusionSolution_adeGaussianExact (u0 := 1) (amp := 1 / 100)
    (delta := 1 / 10) (c₁ := 10) (c₂ := 10) (α := 0) (by norm_num)
  rw [isConvectionDiffusionSolution_def] at hsol
  exact hsol t x (by norm_num)

end GaussianADE

/-! ### 2. Section 5.2: Compressible Navier-Stokes Thermal Couette Solutions -/

section NavierStokesCouette

/-- Ideal-gas thermodynamic temperature `T = P / ρ` (`main.tex:1625`). -/
noncomputable def nsTemperature (γ : ℝ) (u : Fin 4 → ℝ) : ℝ := nsPressure γ u / u 0

lemma nsTemperature_def (γ : ℝ) : nsTemperature γ = fun u ↦ nsPressure γ u / u 0 := by rfl

@[simp, grind =]
lemma nsTemperature_apply (γ : ℝ) (u : Fin 4 → ℝ) :
    nsTemperature γ u = nsPressure γ u / u 0 := by rfl

/-- Conservative 2D Navier-Stokes state for steady compressible thermal Couette flow with
uniform pressure `P0`, vertical shear velocity `v(x₁) = vL * (1 - x₁ / L)`, and prescribed
temperature profile `T(x₁)` (`main.tex:1622-1660`). -/
noncomputable def couetteState (γ P0 L vL : ℝ) (T : ℝ → ℝ)
    (tx : ℝ × (Fin 2 → ℝ)) : Fin 4 → ℝ :=
  let x₁ := tx.2 0
  let v := vL * (1 - x₁ / L)
  let ρ := P0 / T x₁
  ![ρ, 0, ρ * v, P0 / (γ - 1) + ρ * v ^ 2 / 2]

lemma couetteState_def (γ P0 L vL : ℝ) (T : ℝ → ℝ) :
    couetteState γ P0 L vL T = fun tx ↦
      let x₁ := tx.2 0
      let v := vL * (1 - x₁ / L)
      let ρ := P0 / T x₁
      ![ρ, 0, ρ * v, P0 / (γ - 1) + ρ * v ^ 2 / 2] := by rfl

@[simp, grind =]
lemma couetteState_apply (γ P0 L vL : ℝ) (T : ℝ → ℝ) (tx : ℝ × (Fin 2 → ℝ)) :
    couetteState γ P0 L vL T tx =
      let x₁ := tx.2 0
      let v := vL * (1 - x₁ / L)
      let ρ := P0 / T x₁
      ![ρ, 0, ρ * v, P0 / (γ - 1) + ρ * v ^ 2 / 2] := by rfl

/-- Horizontal velocity of `couetteState` vanishes identically. -/
theorem nsVelU_couetteState (γ P0 L vL : ℝ) (T : ℝ → ℝ) (tx : ℝ × (Fin 2 → ℝ)) :
    nsVelU (couetteState γ P0 L vL T tx) = 0 := by
  simp [nsVelU_def, couetteState_apply]

/-- Vertical velocity of `couetteState` is the linear Couette shear profile `vL * (1 - x₁ / L)`. -/
theorem nsVelV_couetteState {γ P0 L vL : ℝ} {T : ℝ → ℝ} {tx : ℝ × (Fin 2 → ℝ)}
    (hP0 : P0 ≠ 0) (hT : T (tx.2 0) ≠ 0) :
    nsVelV (couetteState γ P0 L vL T tx) = vL * (1 - tx.2 0 / L) := by
  simp only [nsVelV_def, couetteState_apply, fin4_0, fin4_2]
  have hρ : P0 / T (tx.2 0) ≠ 0 := div_ne_zero hP0 hT
  field_simp

/-- Thermodynamic pressure of `couetteState` equals the constant `P0`. -/
theorem nsPressure_couetteState {γ P0 L vL : ℝ} {T : ℝ → ℝ} {tx : ℝ × (Fin 2 → ℝ)}
    (hγ : γ ≠ 1) (hP0 : P0 ≠ 0) (hT : T (tx.2 0) ≠ 0) :
    nsPressure γ (couetteState γ P0 L vL T tx) = P0 := by
  simp only [nsPressure_def, couetteState_apply, fin4_0, fin4_1, fin4_2, fin4_3]
  have hρ : P0 / T (tx.2 0) ≠ 0 := div_ne_zero hP0 hT
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp
  ring

/-- Ideal-gas temperature of `couetteState` equals `T (tx.2 0)`. -/
theorem nsTemperature_couetteState {γ P0 L vL : ℝ} {T : ℝ → ℝ} {tx : ℝ × (Fin 2 → ℝ)}
    (hγ : γ ≠ 1) (hP0 : P0 ≠ 0) (hT : T (tx.2 0) ≠ 0) :
    nsTemperature γ (couetteState γ P0 L vL T tx) = T (tx.2 0) := by
  rw [nsTemperature_apply, nsPressure_couetteState hγ hP0 hT]
  simp only [couetteState_apply, fin4_0]
  field_simp

/-- Whenever `1 < γ`, `0 < P0`, and `0 < T (tx.2 0)`, `couetteState` lies in `nsDomain γ`. -/
theorem couetteState_mem_nsDomain {γ P0 L vL : ℝ} {T : ℝ → ℝ} {tx : ℝ × (Fin 2 → ℝ)}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hT : 0 < T (tx.2 0)) :
    couetteState γ P0 L vL T tx ∈ nsDomain γ := by
  rw [nsDomain_def]
  refine ⟨?_, ?_⟩
  · simp only [couetteState_apply, fin4_0]
    exact div_pos hP0 hT
  · rw [nsPressure_couetteState hγ.ne' hP0.ne' hT.ne']
    exact hP0

/-- Exact isothermal-wall thermal Couette temperature profile (`main.tex:1633`):
`T(x₁) = 1 + ((γ - 1) * Pr / (2 * γ)) * vL² * (x₁ / L) * (1 - x₁ / L)`. -/
noncomputable def couetteIsoTemp (γ Pr L vL x₁ : ℝ) : ℝ :=
  1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (x₁ / L) * (1 - x₁ / L)

lemma couetteIsoTemp_def (γ Pr L vL : ℝ) :
    couetteIsoTemp γ Pr L vL = fun x₁ ↦
      1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (x₁ / L) * (1 - x₁ / L) := by rfl

@[simp, grind =]
lemma couetteIsoTemp_apply (γ Pr L vL x₁ : ℝ) :
    couetteIsoTemp γ Pr L vL x₁ =
      1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (x₁ / L) * (1 - x₁ / L) := by rfl

/-- Exact adiabatic-left / isothermal-right thermal Couette temperature profile (`main.tex:1659`):
`T(x₁) = 1 + ((γ - 1) * Pr / (2 * γ)) * vL² * (1 - (x₁ / L)²)`. -/
noncomputable def couetteAdiabTemp (γ Pr L vL x₁ : ℝ) : ℝ :=
  1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (1 - (x₁ / L) ^ 2)

lemma couetteAdiabTemp_def (γ Pr L vL : ℝ) :
    couetteAdiabTemp γ Pr L vL = fun x₁ ↦
      1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (1 - (x₁ / L) ^ 2) := by rfl

@[simp, grind =]
lemma couetteAdiabTemp_apply (γ Pr L vL x₁ : ℝ) :
    couetteAdiabTemp γ Pr L vL x₁ =
      1 + ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (1 - (x₁ / L) ^ 2) := by rfl

/-- Left isothermal wall temperature `T(0) = 1`. -/
theorem couetteIsoTemp_zero (γ Pr L vL : ℝ) : couetteIsoTemp γ Pr L vL 0 = 1 := by
  simp [couetteIsoTemp_apply]

/-- Right isothermal wall temperature `T(L) = 1` for `L ≠ 0`. -/
theorem couetteIsoTemp_right {L : ℝ} (hL : L ≠ 0) (γ Pr vL : ℝ) :
    couetteIsoTemp γ Pr L vL L = 1 := by
  simp [couetteIsoTemp_apply, div_self hL]

/-- Isothermal Couette temperature satisfies `1 ≤ T(x₁)` on `[0, L]` when `1 ≤ γ`, `0 ≤ Pr`,
and `0 < L`. -/
theorem couetteIsoTemp_ge_one_of_mem_Icc {γ Pr L vL x₁ : ℝ}
    (hγ : 1 ≤ γ) (hPr : 0 ≤ Pr) (hL : 0 < L) (hx : x₁ ∈ Set.Icc 0 L) :
    1 ≤ couetteIsoTemp γ Pr L vL x₁ := by
  rw [couetteIsoTemp_apply]
  have h0 : 0 ≤ x₁ / L := div_nonneg hx.1 hL.le
  have h1 : 0 ≤ 1 - x₁ / L := sub_nonneg.mpr ((div_le_one hL).mpr hx.2)
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  have hcoef : 0 ≤ ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (x₁ / L) * (1 - x₁ / L) := by positivity
  linarith

/-- Right isothermal wall temperature `T(L) = 1` for the adiabatic-isothermal profile (`L ≠ 0`). -/
theorem couetteAdiabTemp_right {L : ℝ} (hL : L ≠ 0) (γ Pr vL : ℝ) :
    couetteAdiabTemp γ Pr L vL L = 1 := by
  simp [couetteAdiabTemp_apply, div_self hL]

/-- Adiabatic left-wall boundary condition `T'(0) = 0` for `couetteAdiabTemp`. -/
theorem hasDerivAt_couetteAdiabTemp_zero (γ Pr L vL : ℝ) :
    HasDerivAt (couetteAdiabTemp γ Pr L vL) 0 0 := by
  have hdiv : HasDerivAt (fun x₁ : ℝ ↦ x₁ / L) (1 / L) 0 := (hasDerivAt_id (0 : ℝ)).div_const L
  have h := ((hdiv.pow 2).const_sub 1 |>.const_mul (((γ - 1) * Pr / (2 * γ)) * vL ^ 2)).const_add 1
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x₁ ↦ rfl)).congr_deriv ?_
  simp

/-- Adiabatic-isothermal Couette temperature satisfies `1 ≤ T(x₁)` on `[0, L]` when `1 ≤ γ`,
`0 ≤ Pr`, and `0 < L`. -/
theorem couetteAdiabTemp_ge_one_of_mem_Icc {γ Pr L vL x₁ : ℝ}
    (hγ : 1 ≤ γ) (hPr : 0 ≤ Pr) (hL : 0 < L) (hx : x₁ ∈ Set.Icc 0 L) :
    1 ≤ couetteAdiabTemp γ Pr L vL x₁ := by
  rw [couetteAdiabTemp_apply]
  have h0 : 0 ≤ x₁ / L := div_nonneg hx.1 hL.le
  have h1 : x₁ / L ≤ 1 := (div_le_one hL).mpr hx.2
  have hsq : (x₁ / L) ^ 2 ≤ 1 := by nlinarith
  have hsub : 0 ≤ 1 - (x₁ / L) ^ 2 := sub_nonneg.mpr hsq
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  have hcoef : 0 ≤ ((γ - 1) * Pr / (2 * γ)) * vL ^ 2 * (1 - (x₁ / L) ^ 2) := by positivity
  linarith

private noncomputable def couette1D (γ P0 L vL : ℝ) (T : ℝ → ℝ) (x₁ : ℝ) : Fin 4 → ℝ :=
  let v := vL * (1 - x₁ / L)
  let ρ := P0 / T x₁
  ![ρ, 0, ρ * v, P0 / (γ - 1) + ρ * v ^ 2 / 2]

private noncomputable def couette1D' (P0 L vL : ℝ) (T T' : ℝ → ℝ) (x₁ : ℝ) : Fin 4 → ℝ :=
  let v := vL * (1 - x₁ / L)
  let v' := -(vL / L)
  let ρ := P0 / T x₁
  let ρ' := -(P0 / T x₁ ^ 2) * T' x₁
  ![ρ', 0, ρ' * v + ρ * v', (ρ' * v ^ 2 + 2 * ρ * v * v') / 2]

private lemma hasDerivAt_couette1D {γ P0 L vL : ℝ} {T T' : ℝ → ℝ} {x₁ : ℝ}
    (hT : HasDerivAt T (T' x₁) x₁) (hTx : T x₁ ≠ 0) (r : Fin 4) :
    HasDerivAt (fun z ↦ couette1D γ P0 L vL T z r) (couette1D' P0 L vL T T' x₁ r) x₁ := by
  have hv : HasDerivAt (fun z : ℝ ↦ vL * (1 - z / L)) (-(vL / L)) x₁ := by
    have h1 := ((hasDerivAt_id x₁).div_const L).const_sub 1 |>.const_mul vL
    refine h1.congr_deriv ?_
    ring
  have hρ : HasDerivAt (fun z : ℝ ↦ P0 / T z) (-(P0 / T x₁ ^ 2) * T' x₁) x₁ := by
    have h1 := (hasDerivAt_const x₁ P0).fun_div hT hTx
    refine h1.congr_deriv ?_
    field_simp
    ring
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · exact hρ
  · exact hasDerivAt_const x₁ 0
  · refine (hρ.mul hv).congr_deriv ?_
    dsimp [couette1D']
  · have hkin := ((hρ.mul (hv.pow 2)).div_const 2).const_add (P0 / (γ - 1))
    refine hkin.congr_deriv ?_
    dsimp [couette1D']
    ring

private lemma couette_nsDiff_00_mulVec {γ μ lam Pr P0 L vL : ℝ} {T T' : ℝ → ℝ} {x₁ : ℝ}
    (hγ : γ ≠ 1) (hPr : Pr ≠ 0) (hP0 : P0 ≠ 0) (hTx : T x₁ ≠ 0) :
    nsDiff μ lam γ Pr (couette1D γ P0 L vL T x₁) 0 0 *ᵥ couette1D' P0 L vL T T' x₁ =
      ![0, 0, -(μ * vL / L),
        -(μ * vL ^ 2 * (1 - x₁ / L) / L) + (γ * μ / ((γ - 1) * Pr)) * T' x₁] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext r
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nsDiff_def, couette1D, couette1D',
        Fin.val_zero, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        fin4_0, fin4_1, fin4_2, fin4_3]
      field_simp
      ring

private lemma couette_nsDiff_10_mulVec {γ μ lam Pr P0 L vL : ℝ} {T T' : ℝ → ℝ} {x₁ : ℝ}
    (hP0 : P0 ≠ 0) (hTx : T x₁ ≠ 0) :
    nsDiff μ lam γ Pr (couette1D γ P0 L vL T x₁) 1 0 *ᵥ couette1D' P0 L vL T T' x₁ =
      ![0, -(μ * vL / L), 0, 0] := by
  ext r
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nsDiff_def, couette1D, couette1D',
        Fin.val_zero, Fin.val_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        fin4_0, fin4_1, fin4_2, fin4_3]
      field_simp
      ring

private lemma couette_nsFlux_zero {γ P0 L vL : ℝ} {T : ℝ → ℝ} {x₁ : ℝ}
    (hγ : γ ≠ 1) (hP0 : P0 ≠ 0) (hTx : T x₁ ≠ 0) :
    nsFlux γ 0 (couette1D γ P0 L vL T x₁) = ![0, P0, 0, 0] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext r
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · simp [nsFlux_def, couette1D]
  · simp only [nsFlux_def, nsPressure_def, couette1D, Fin.val_zero,
      fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp
    ring
  · simp [nsFlux_def, couette1D]
  · simp [nsFlux_def, couette1D]

private lemma couette_nsFlux_one {γ P0 L vL : ℝ} {T : ℝ → ℝ} {x₁ : ℝ}
    (hγ : γ ≠ 1) (hP0 : P0 ≠ 0) (hTx : T x₁ ≠ 0) :
    nsFlux γ 1 (couette1D γ P0 L vL T x₁) =
      ![(P0 / T x₁) * (vL * (1 - x₁ / L)),
        0,
        (P0 / T x₁) * (vL * (1 - x₁ / L)) ^ 2 + P0,
        (P0 / (γ - 1) + (P0 / T x₁) * (vL * (1 - x₁ / L)) ^ 2 / 2 + P0) *
          (vL * (1 - x₁ / L))] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext r
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · simp [nsFlux_def, couette1D]
  · simp [nsFlux_def, couette1D]
  · simp only [nsFlux_def, nsPressure_def, couette1D, Fin.val_one,
      fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp
    ring
  · simp only [nsFlux_def, nsPressure_def, couette1D, Fin.val_one,
      fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp
    ring

private lemma isConvectionDiffusionSolution_couette_of_ode {γ μ lam Pr P0 L vL : ℝ}
    {T T' T'' : ℝ → ℝ} {U : Set (ℝ × (Fin 2 → ℝ))}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hPr : 0 < Pr) (hL : 0 < L)
    (hT : ∀ z, HasDerivAt T (T' z) z) (hT' : ∀ z, HasDerivAt T' (T'' z) z)
    (hODE : ∀ z, T'' z = -((γ - 1) * Pr / γ) * (vL / L) ^ 2)
    (hU : ∀ tx ∈ U, T (tx.2 0) ≠ 0) :
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr) U (couetteState γ P0 L vL T) := by
  rw [isConvectionDiffusionSolution_def]
  intro t x hx
  change (t, x) ∈ U at hx
  have hTx : T (x 0) ≠ 0 := hU (t, x) hx
  have hTcont : Continuous T :=
    continuous_iff_continuousAt.mpr fun z ↦ (hT z).continuousAt
  have hopen_x : IsOpen {y : Fin 2 → ℝ | T (y 0) ≠ 0} :=
    isOpen_ne.preimage (hTcont.comp (continuous_apply 0))
  have hnhds_x : {y : Fin 2 → ℝ | T (y 0) ≠ 0} ∈ 𝓝 x := hopen_x.mem_nhds hTx
  have hU_eq : couetteState γ P0 L vL T = fun p ↦ couette1D γ P0 L vL T (p.2 0) := by
    ext p r
    simp [couetteState_apply, couette1D]
  have hU_deriv : HasFDerivAt (couetteState γ P0 L vL T)
      (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (couette1D' P0 L vL T T' (x 0) r) • spaceProj 0) (t, x) := by
    rw [hU_eq, hasFDerivAt_pi]
    intro r
    exact (hasDerivAt_couette1D (hT (x 0)) hTx r).comp_hasFDerivAt (t, x) (spaceProj 0).hasFDerivAt
  let ux : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦ couetteState γ P0 L vL T (t, y)
  have hux_deriv_at : ∀ y : Fin 2 → ℝ, T (y 0) ≠ 0 →
      HasFDerivAt ux
        (ContinuousLinearMap.pi fun r : Fin 4 ↦
          (couette1D' P0 L vL T T' (y 0) r) • coordProj2 0) y := by
    intro y hy
    rw [hasFDerivAt_pi]
    intro r
    have hcomp := (hasDerivAt_couette1D (γ := γ) (P0 := P0) (L := L) (vL := vL)
      (hT (y 0)) hy r).comp_hasFDerivAt y (coordProj2 0).hasFDerivAt
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [couetteState_apply, couette1D, coordProj2])
  have hflux0_deriv : HasFDerivAt (fun y ↦ (nsSystem γ μ lam Pr).flux 0 (ux y))
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)) x := by
    refine (hasFDerivAt_const (![0, P0, 0, 0] : Fin 4 → ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_x] with y hy
    change (nsSystem γ μ lam Pr).flux 0 (ux y) = ![0, P0, 0, 0]
    simpa [nsSystem_def, ux, couetteState_apply, couette1D] using
      couette_nsFlux_zero (γ := γ) (P0 := P0) (L := L) (vL := vL) (T := T) hγ.ne' hP0.ne' hy
  have hflux1_deriv : ∃ L1 : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (fun y ↦ (nsSystem γ μ lam Pr).flux 1 (ux y)) L1 x ∧
        L1 (Pi.single 1 1) = 0 := by
    let f1 : ℝ → Fin 4 → ℝ := fun z ↦
      ![(P0 / T z) * (vL * (1 - z / L)),
        0,
        (P0 / T z) * (vL * (1 - z / L)) ^ 2 + P0,
        (P0 / (γ - 1) + (P0 / T z) * (vL * (1 - z / L)) ^ 2 / 2 + P0) *
          (vL * (1 - z / L))]
    have hρ_d : DifferentiableAt ℝ (fun z ↦ P0 / T z) (x 0) :=
      (differentiableAt_const P0).div (hT (x 0)).differentiableAt hTx
    have hv_d : DifferentiableAt ℝ (fun z ↦ vL * (1 - z / L)) (x 0) :=
      (((differentiableAt_id (𝕜 := ℝ)).div_const L).const_sub 1).const_mul vL
    have hf1_d : DifferentiableAt ℝ f1 (x 0) := by
      rw [differentiableAt_pi]
      intro r
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · exact hρ_d.mul hv_d
      · exact differentiableAt_const (0 : ℝ)
      · exact (hρ_d.mul (hv_d.pow 2)).add_const P0
      · exact (((hρ_d.mul (hv_d.pow 2)).div_const 2).const_add (P0 / (γ - 1)) |>.add_const P0).mul
          hv_d
    have hfull := hf1_d.hasFDerivAt.comp x (coordProj2 0).hasFDerivAt
    refine ⟨_, hfull.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hnhds_x] with y hy
      change (nsSystem γ μ lam Pr).flux 1 (ux y) = f1 (coordProj2 0 y)
      simpa [nsSystem_def, ux, couetteState_apply, couette1D, coordProj2, f1] using
        couette_nsFlux_one (γ := γ) (P0 := P0) (L := L) (vL := vL) (T := T) hγ.ne' hP0.ne' hy
    · simp [coordProj2_single]
  let g0 : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y ↦
    ![0, 0, -(μ * vL / L),
      -(μ * vL ^ 2 * (1 - y 0 / L) / L) + (γ * μ / ((γ - 1) * Pr)) * T' (y 0)]
  have hg0_deriv : HasFDerivAt g0
      (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (match r.val with
        | 3 => μ * (vL / L) ^ 2 + (γ * μ / ((γ - 1) * Pr)) * T'' (x 0)
        | _ => 0) • coordProj2 0) x := by
    rw [hasFDerivAt_pi]
    intro r
    rcases fin4_cases r with rfl | rfl | rfl | rfl
    · simpa using hasFDerivAt_const (0 : ℝ) x
    · simpa using hasFDerivAt_const (0 : ℝ) x
    · simpa using hasFDerivAt_const (-(μ * vL / L)) x
    · have hlin : HasDerivAt (fun z : ℝ ↦ -(μ * vL ^ 2 * (1 - z / L) / L))
          (μ * (vL / L) ^ 2) (x 0) := by
        have h1 := (((hasDerivAt_id (x 0)).div_const L).const_sub 1).const_mul (μ * vL ^ 2)
          |>.div_const L |>.neg
        refine h1.congr_deriv ?_
        field_simp [hL.ne']
      have hterm := (hT' (x 0)).const_mul (γ * μ / ((γ - 1) * Pr))
      have hsum := hlin.add hterm
      exact (hsum.comp_hasFDerivAt x (coordProj2 0).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ rfl)
  have hdiff0_deriv : HasFDerivAt
      (fun y ↦ ∑ j : Fin 2,
        (nsSystem γ μ lam Pr).diff (ux y) 0 j *ᵥ fderiv ℝ ux y (Pi.single j 1))
      (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (match r.val with
        | 3 => μ * (vL / L) ^ 2 + (γ * μ / ((γ - 1) * Pr)) * T'' (x 0)
        | _ => 0) • coordProj2 0) x := by
    refine hg0_deriv.congr_of_eventuallyEq ?_
    filter_upwards [hnhds_x] with y hy
    rw [(hux_deriv_at y hy).fderiv, Fin.sum_univ_two]
    have hj1 : (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (couette1D' P0 L vL T T' (y 0) r) • coordProj2 0) (Pi.single 1 1) = 0 := by
      ext r
      simp [ContinuousLinearMap.pi_apply, coordProj2_single]
    have hj0 : (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (couette1D' P0 L vL T T' (y 0) r) • coordProj2 0) (Pi.single 0 1) =
        couette1D' P0 L vL T T' (y 0) := by
      ext r
      simp [ContinuousLinearMap.pi_apply, coordProj2_single]
    rw [hj1, Matrix.mulVec_zero, add_zero, hj0, nsSystem_def]
    exact couette_nsDiff_00_mulVec hγ.ne' hPr.ne' hP0.ne' hy
  have hdiff1_deriv : HasFDerivAt
      (fun y ↦ ∑ j : Fin 2,
        (nsSystem γ μ lam Pr).diff (ux y) 1 j *ᵥ fderiv ℝ ux y (Pi.single j 1))
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)) x := by
    refine (hasFDerivAt_const (![0, -(μ * vL / L), 0, 0] : Fin 4 → ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds_x] with y hy
    rw [(hux_deriv_at y hy).fderiv, Fin.sum_univ_two]
    have hj1 : (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (couette1D' P0 L vL T T' (y 0) r) • coordProj2 0) (Pi.single 1 1) = 0 := by
      ext r
      simp [ContinuousLinearMap.pi_apply, coordProj2_single]
    have hj0 : (ContinuousLinearMap.pi fun r : Fin 4 ↦
        (couette1D' P0 L vL T T' (y 0) r) • coordProj2 0) (Pi.single 0 1) =
        couette1D' P0 L vL T T' (y 0) := by
      ext r
      simp [ContinuousLinearMap.pi_apply, coordProj2_single]
    rw [hj1, Matrix.mulVec_zero, add_zero, hj0, nsSystem_def]
    exact couette_nsDiff_10_mulVec hP0.ne' hy
  rcases hflux1_deriv with ⟨L1, hL1, hL1_zero⟩
  refine ⟨hU_deriv.differentiableAt, (hux_deriv_at x hTx).differentiableAt,
    fun i ↦ by
      fin_cases i
      · exact hflux0_deriv.differentiableAt
      · exact hL1.differentiableAt,
    fun i ↦ by
      fin_cases i
      · exact hdiff0_deriv.differentiableAt
      · exact hdiff1_deriv.differentiableAt,
    ?_⟩
  rw [hU_deriv.fderiv, Fin.sum_univ_two, hflux0_deriv.fderiv, hL1.fderiv,
    Fin.sum_univ_two, hdiff0_deriv.fderiv, hdiff1_deriv.fderiv, hL1_zero]
  ext r
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · simp [spaceProj_unit_t, coordProj2_single]
  · simp [spaceProj_unit_t, coordProj2_single]
  · simp [spaceProj_unit_t, coordProj2_single]
  · simp only [Pi.add_apply, Pi.zero_apply, ContinuousLinearMap.pi_apply, zero_apply,
      smul_apply, spaceProj_unit_t, coordProj2_single, smul_eq_mul, ite_true, hODE]
    change couette1D' P0 L vL T T' (x 0) 3 * 0 + (0 + 0) =
      (μ * (vL / L) ^ 2 + γ * μ / ((γ - 1) * Pr) * (-((γ - 1) * Pr / γ) * (vL / L) ^ 2)) * 1 + 0
    field_simp [hγ0, hγ1, hPr.ne']
    ring

/-- Full 2D Navier-Stokes PDE verification for the isothermal-wall thermal Couette solution
(`main.tex:1633`) on the open strip `{tx | 0 < couetteIsoTemp γ Pr L vL (tx.2 0)}`. -/
theorem isConvectionDiffusionSolution_couetteIso {γ μ lam Pr P0 L vL : ℝ}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hPr : 0 < Pr) (hL : 0 < L) :
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | 0 < couetteIsoTemp γ Pr L vL (tx.2 0)}
      (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL)) := by
  let c := ((γ - 1) * Pr / (2 * γ)) * vL ^ 2
  let T' : ℝ → ℝ := fun z ↦ c * (1 / L - 2 * z / L ^ 2)
  let T'' : ℝ → ℝ := fun _ ↦ -((γ - 1) * Pr / γ) * (vL / L) ^ 2
  refine isConvectionDiffusionSolution_couette_of_ode hγ hP0 hPr hL
    (T' := T') (T'' := T'') ?_ ?_ (fun _ ↦ rfl) (fun tx htx ↦ htx.ne')
  · intro z
    have h1 : HasDerivAt (fun w : ℝ ↦ 1 + c * (w / L) * (1 - w / L))
        (c * (1 / L) * (1 - z / L) + c * (z / L) * (-(1 / L))) z := by
      have hd : HasDerivAt (fun w : ℝ ↦ w / L) (1 / L) z := (hasDerivAt_id z).div_const L
      have hprod := (hd.const_mul c).mul (hd.const_sub 1)
      refine (hprod.const_add 1).congr_deriv ?_
      ring
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [couetteIsoTemp_apply, c])).congr_deriv ?_
    dsimp [T']
    ring
  · intro z
    have hd := ((((hasDerivAt_id z).const_mul 2).div_const (L ^ 2)).const_sub (1 / L)).const_mul c
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ rfl)).congr_deriv ?_
    dsimp [T'', c]
    field_simp [hL.ne']

/-- Full 2D Navier-Stokes PDE verification for the adiabatic-isothermal thermal Couette solution
(`main.tex:1659`) on the open strip `{tx | 0 < couetteAdiabTemp γ Pr L vL (tx.2 0)}`. -/
theorem isConvectionDiffusionSolution_couetteAdiab {γ μ lam Pr P0 L vL : ℝ}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hPr : 0 < Pr) (hL : 0 < L) :
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | 0 < couetteAdiabTemp γ Pr L vL (tx.2 0)}
      (couetteState γ P0 L vL (couetteAdiabTemp γ Pr L vL)) := by
  let c := ((γ - 1) * Pr / (2 * γ)) * vL ^ 2
  let T' : ℝ → ℝ := fun z ↦ -(2 * c * z / L ^ 2)
  let T'' : ℝ → ℝ := fun _ ↦ -((γ - 1) * Pr / γ) * (vL / L) ^ 2
  refine isConvectionDiffusionSolution_couette_of_ode hγ hP0 hPr hL
    (T' := T') (T'' := T'') ?_ ?_ (fun _ ↦ rfl) (fun tx htx ↦ htx.ne')
  · intro z
    have hd := (((hasDerivAt_id z).div_const L).pow 2 |>.const_sub 1 |>.const_mul c).const_add 1
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [couetteAdiabTemp_apply, c])).congr_deriv ?_
    dsimp [T']
    field_simp [hL.ne']
  · intro z
    have h1 : HasDerivAt (fun w : ℝ ↦ -(2 * c * w / L ^ 2)) (-(2 * c * 1 / L ^ 2)) z :=
      (((hasDerivAt_id z).const_mul (2 * c)).div_const (L ^ 2)).neg
    refine h1.congr_deriv ?_
    dsimp [T'', c]
    field_simp [hL.ne']

/-- The isothermal Couette state solves the 2D Navier-Stokes PDE on the physical slab `[0, L]`. -/
theorem isConvectionDiffusionSolution_couetteIso_Icc {γ μ lam Pr P0 L vL : ℝ}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hPr : 0 < Pr) (hL : 0 < L) :
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | tx.2 0 ∈ Set.Icc 0 L}
      (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL)) := by
  rw [isConvectionDiffusionSolution_def]
  intro t x hx
  have hpos : 0 < couetteIsoTemp γ Pr L vL (x 0) :=
    lt_of_lt_of_le zero_lt_one (couetteIsoTemp_ge_one_of_mem_Icc hγ.le hPr.le hL hx)
  have hsol := isConvectionDiffusionSolution_couetteIso (μ := μ) (lam := lam) (vL := vL)
    hγ hP0 hPr hL
  rw [isConvectionDiffusionSolution_def] at hsol
  exact hsol t x hpos

/-- The adiabatic-isothermal Couette state solves the 2D Navier-Stokes PDE on `[0, L]`. -/
theorem isConvectionDiffusionSolution_couetteAdiab_Icc {γ μ lam Pr P0 L vL : ℝ}
    (hγ : 1 < γ) (hP0 : 0 < P0) (hPr : 0 < Pr) (hL : 0 < L) :
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | tx.2 0 ∈ Set.Icc 0 L}
      (couetteState γ P0 L vL (couetteAdiabTemp γ Pr L vL)) := by
  rw [isConvectionDiffusionSolution_def]
  intro t x hx
  have hpos : 0 < couetteAdiabTemp γ Pr L vL (x 0) :=
    lt_of_lt_of_le zero_lt_one (couetteAdiabTemp_ge_one_of_mem_Icc hγ.le hPr.le hL hx)
  have hsol := isConvectionDiffusionSolution_couetteAdiab (μ := μ) (lam := lam) (vL := vL)
    hγ hP0 hPr hL
  rw [isConvectionDiffusionSolution_def] at hsol
  exact hsol t x hpos

/-- Joint non-vacuity witness at the exact Section 5.2 parameters (`main.tex:1619-1660`):
`L = 1`, `γ = 7/5`, `Pr = 73/100`, `μ = 1/100`, `λ = -(2/3) μ`, `P0 = 1`, `vL = 1.3 √γ`,
verifying physical domain membership, isothermal and adiabatic wall boundary conditions,
and classical 2D Navier-Stokes PDE solutions for both Couette flows. -/
theorem couette_paper_nonvacuous :
    let L : ℝ := 1
    let γ : ℝ := 7 / 5
    let Pr : ℝ := 73 / 100
    let μ : ℝ := 1 / 100
    let lam : ℝ := -(2 / 3) * μ
    let P0 : ℝ := 1
    let vL : ℝ := (13 / 10) * Real.sqrt γ
    (∀ tx : ℝ × (Fin 2 → ℝ), tx.2 0 ∈ Set.Icc 0 L →
      couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL) tx ∈ nsDomain γ ∧
      couetteState γ P0 L vL (couetteAdiabTemp γ Pr L vL) tx ∈ nsDomain γ) ∧
    (couetteIsoTemp γ Pr L vL 0 = 1 ∧ couetteIsoTemp γ Pr L vL L = 1) ∧
    (HasDerivAt (couetteAdiabTemp γ Pr L vL) 0 0 ∧ couetteAdiabTemp γ Pr L vL L = 1) ∧
    (nsVelU (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL) (0, ![0, 0])) = 0 ∧
     nsVelV (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL) (0, ![0, 0])) = vL ∧
     nsVelU (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL) (0, ![L, 0])) = 0 ∧
     nsVelV (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL) (0, ![L, 0])) = 0) ∧
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | tx.2 0 ∈ Set.Icc 0 L}
      (couetteState γ P0 L vL (couetteIsoTemp γ Pr L vL)) ∧
    IsConvectionDiffusionSolution (nsSystem γ μ lam Pr)
      {tx : ℝ × (Fin 2 → ℝ) | tx.2 0 ∈ Set.Icc 0 L}
      (couetteState γ P0 L vL (couetteAdiabTemp γ Pr L vL)) := by
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hP0 : (0 : ℝ) < 1 := by norm_num
  have hPr : (0 : ℝ) < 73 / 100 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  have hT_iso0 : couetteIsoTemp (7 / 5) (73 / 100) 1 ((13 / 10) * Real.sqrt (7 / 5)) 0 ≠ 0 := by
    simp
  have hT_iso1 : couetteIsoTemp (7 / 5) (73 / 100) 1 ((13 / 10) * Real.sqrt (7 / 5)) 1 ≠ 0 := by
    simp
  refine ⟨fun tx htx ↦ ⟨?_, ?_⟩,
    ⟨couetteIsoTemp_zero _ _ _ _, couetteIsoTemp_right hL.ne' _ _ _⟩,
    ⟨hasDerivAt_couetteAdiabTemp_zero _ _ _ _, couetteAdiabTemp_right hL.ne' _ _ _⟩,
    ⟨nsVelU_couetteState _ _ _ _ _ _, ?_, nsVelU_couetteState _ _ _ _ _ _, ?_⟩,
    isConvectionDiffusionSolution_couetteIso_Icc hγ hP0 hPr hL,
    isConvectionDiffusionSolution_couetteAdiab_Icc hγ hP0 hPr hL⟩
  · exact couetteState_mem_nsDomain hγ hP0
      (lt_of_lt_of_le zero_lt_one (couetteIsoTemp_ge_one_of_mem_Icc hγ.le hPr.le hL htx))
  · exact couetteState_mem_nsDomain hγ hP0
      (lt_of_lt_of_le zero_lt_one (couetteAdiabTemp_ge_one_of_mem_Icc hγ.le hPr.le hL htx))
  · rw [nsVelV_couetteState hP0.ne' hT_iso0]
    simp
  · rw [nsVelV_couetteState hP0.ne' hT_iso1]
    simp

end NavierStokesCouette

end Papers.arxiv_2312_16323
