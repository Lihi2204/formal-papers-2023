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

public import Papers.arxiv_2312_16323.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.CompressibleEuler.Entropy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 2D Convection-Diffusion Systems and Entropy Compatibility

Formalizes Section 2.1 Example 1 (, 2D isotropic advection-diffusion) and
Example 2 (, 2D compressible Navier-Stokes with ideal-gas physical entropy,
Stokes hypothesis, flux symmetrization, diffusion compatibility, and Harten-family uniqueness)
of Wissocq and Abgrall (`arXiv:2312.16323`).

## Main declarations

- `adeSystem`, `adeEntropy`, `adeEntropyFlux`, `adeHessian`,
  `adeSystem_isEntropyCompatibleSystem`, `adeSystem_nonvacuous`: Example 1 (`ex:ADE_2D`).
- `nsVelU`, `nsVelV`, `nsInternalEnergy`, `nsPressure`, `nsDomain`, `isOpen_nsDomain`,
  `convex_nsDomain`: ideal-gas thermodynamic variables and open convexity of `{u | ρ > 0 ∧ P > 0}`.
- `nsFlux`, `nsDiff`, `nsSystem`, `nsEntropy`, `nsEntropyFlux`, `nsHessian`, `nsHessianInv`:
  2D compressible Navier-Stokes system, physical entropy `-ρ log(P / ρ^γ)`, Hessian, and its
  explicit inverse.
- `strictConvexOn_nsEntropy`, `posDef_nsHessian`, `nsHessian_eq_hessian`,
  `nsSystem_isEntropyCompatibleSystem`, `nsSystem_isEntropyCompatibleSystem_stokes`,
  `nsHessian_mul_fluxJacobian_isSymm`, `nsSystem_nonvacuous`,
  `hartenEntropy_affine_of_diff_compat`: full entropy compatibility (`ex:NS_2D`), Stokes
  corollary, flux symmetrization, Harten-entropy uniqueness under viscous compatibility, and
  joint non-vacuity.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Example 1 (, `main.tex:133-150`): `adeSystem`,
    `adeSystem_isEntropyCompatibleSystem`.
  - Example 2 (, `main.tex:152-211`): `nsSystem`, `nsEntropy`, `nsEntropyFlux`,
    `nsHessian`, `nsSystem_isEntropyCompatibleSystem`,
    `nsSystem_isEntropyCompatibleSystem_stokes`, `hartenEntropy_affine_of_diff_compat`.

## Formalization Notes

None in the statements formalized here; in `main.tex:193,200`, the `(4, 4)` entries of
`D₁₂` and `D₂₁` are left blank for zero.
-/

public section

open Matrix
open scoped Kronecker Topology

namespace Papers.arxiv_2312_16323

/-! ### 1. Example 1 (`ex:ADE_2D`): 2D Isotropic Advection-Diffusion Equation -/

section ADE2D

/-- 2D scalar (`d = 2, p = 1`) isotropic advection-diffusion system (,
`main.tex:135-149`) with advection velocities `(c₁, c₂)` and diffusivity `α`. -/
def adeSystem (c₁ c₂ α : ℝ) : ConvectionDiffusionSystem 2 1 where
  flux i u _ := match i.val with
    | 0 => c₁ * u 0
    | _ => c₂ * u 0
  diff _ i j := if i = j then α • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0

lemma adeSystem_def (c₁ c₂ α : ℝ) :
    adeSystem c₁ c₂ α =
      { flux := fun i u _ ↦ match i.val with
          | 0 => c₁ * u 0
          | _ => c₂ * u 0
        diff := fun _ i j ↦ if i = j then α • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0 } := by rfl

@[simp, grind =]
lemma adeSystem_flux_zero (c₁ c₂ α : ℝ) (u : Fin 1 → ℝ) :
    (adeSystem c₁ c₂ α).flux 0 u 0 = c₁ * u 0 := by rfl

@[simp, grind =]
lemma adeSystem_flux_one (c₁ c₂ α : ℝ) (u : Fin 1 → ℝ) :
    (adeSystem c₁ c₂ α).flux 1 u 0 = c₂ * u 0 := by rfl

@[simp, grind =]
lemma adeSystem_diff_apply (c₁ c₂ α : ℝ) (u : Fin 1 → ℝ) (i j : Fin 2) :
    (adeSystem c₁ c₂ α).diff u i j =
      if i = j then α • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0 := by rfl

/-- Quadratic entropy `η(u) = u² / 2` for Example 1 (`main.tex:149`). -/
noncomputable def adeEntropy (u : Fin 1 → ℝ) : ℝ := (u 0) ^ 2 / 2

lemma adeEntropy_def (u : Fin 1 → ℝ) : adeEntropy u = (u 0) ^ 2 / 2 := by rfl

/-- Entropy flux `g_i(u) = c_i u² / 2` for Example 1. -/
noncomputable def adeEntropyFlux (c₁ c₂ : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) : ℝ :=
  (match i.val with | 0 => c₁ | _ => c₂) * (u 0) ^ 2 / 2

lemma adeEntropyFlux_def (c₁ c₂ : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) :
    adeEntropyFlux c₁ c₂ i u = (match i.val with | 0 => c₁ | _ => c₂) * (u 0) ^ 2 / 2 := by rfl

/-- Constant unit Hessian `A₀(u) = I₁` of `adeEntropy`. -/
def adeHessian (_ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

lemma adeHessian_def (u : Fin 1 → ℝ) : adeHessian u = 1 := by rfl

private theorem strictConvexOn_adeEntropy : StrictConvexOn ℝ Set.univ adeEntropy := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : x 0 ≠ y 0 := fun h ↦ hxy (funext fun r ↦ by fin_cases r; exact h)
  have hpos : 0 < a * b * (x 0 - y 0) ^ 2 / 2 := by
    have hsq : 0 < (x 0 - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)
    positivity
  have hid :
      a * ((x 0) ^ 2 / 2) + b * ((y 0) ^ 2 / 2) - (a * x 0 + b * y 0) ^ 2 / 2 =
        a * b * (x 0 - y 0) ^ 2 / 2 := by
    calc
      a * ((x 0) ^ 2 / 2) + b * ((y 0) ^ 2 / 2) - (a * x 0 + b * y 0) ^ 2 / 2
          = (a * (a + b) * x 0 ^ 2 + b * (a + b) * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2) / 2 := by
            rw [hab]; ring
      _ = a * b * (x 0 - y 0) ^ 2 / 2 := by ring
  change (a * x 0 + b * y 0) ^ 2 / 2 < a * ((x 0) ^ 2 / 2) + b * ((y 0) ^ 2 / 2)
  linarith

private lemma hasFDerivAt_adeEntropy (u : Fin 1 → ℝ) :
    HasFDerivAt adeEntropy
      (u 0 • (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0)) u := by
  have h0 : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  have hsq := ((h0.pow 2).const_mul (1 / 2 : ℝ))
  convert hsq using 1
  · ext w
    simp only [adeEntropy_def]
    ring
  · ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring

private lemma hasFDerivAt_adeEntropyFlux (c₁ c₂ : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) :
    HasFDerivAt (adeEntropyFlux c₁ c₂ i)
      (((match i.val with | 0 => c₁ | _ => c₂) * u 0) •
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0)) u := by
  have h0 := (hasFDerivAt_adeEntropy u).const_mul (match i.val with | 0 => c₁ | _ => c₂)
  convert h0 using 1
  · ext w; simp only [adeEntropyFlux, adeEntropy]; ring
  · ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_adeFlux (c₁ c₂ α : ℝ) (i : Fin 2) (u : Fin 1 → ℝ) :
    HasFDerivAt ((adeSystem c₁ c₂ α).flux i)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (match i.val with | 0 => c₁ | _ => c₂) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) u := by
  rw [hasFDerivAt_pi]
  intro r; fin_cases r
  have h0 : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  have h1 := h0.const_mul (match i.val with | 0 => c₁ | _ => c₂)
  convert h1 using 1
  ext w
  fin_cases i <;> rfl

/-- Example 1 (, `main.tex:133-150`): for `α ≥ 0`, the 2D scalar
advection-diffusion system is entropy compatible on `Set.univ` with `η(u) = u² / 2`. -/
theorem adeSystem_isEntropyCompatibleSystem {c₁ c₂ α : ℝ} (hα : 0 ≤ α) :
    IsEntropyCompatibleSystem (adeSystem c₁ c₂ α) Set.univ adeEntropy
      (adeEntropyFlux c₁ c₂) adeHessian := by
  rw [isEntropyCompatibleSystem_def]
  have hgrad : ∀ r : Fin 1,
      (fun x : Fin 1 → ℝ ↦ fderiv ℝ adeEntropy x (Pi.single r 1)) = fun x ↦ x 0 := by
    intro r; fin_cases r; ext x
    rw [(hasFDerivAt_adeEntropy x).fderiv]
    simp [smul_apply, ContinuousLinearMap.proj_apply]
  have hgradDeriv : ∀ (u : Fin 1 → ℝ) (r : Fin 1),
      HasFDerivAt (fun x ↦ fderiv ℝ adeEntropy x (Pi.single r 1))
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0) u := by
    intro u r
    rw [hgrad r]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
  have hPosDef1 : ∀ u : Fin 1 → ℝ, (adeHessian u).PosDef := by
    intro u
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext r c; fin_cases r; fin_cases c; rfl
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun r ↦ by fin_cases r; exact h)
      have hq : dotProduct (star x) (adeHessian u *ᵥ x) = x 0 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, adeHessian]
        ring
      rw [hq]
      exact sq_pos_of_ne_zero hx0
  refine ⟨strictConvexOn_adeEntropy,
    fun u _ ↦ ⟨(hasFDerivAt_adeEntropy u).differentiableAt,
      fun r ↦ (hgradDeriv u r).differentiableAt⟩,
    fun u _ r c ↦ ?_,
    fun u _ ↦ hPosDef1 u,
    fun u _ i ↦ ⟨(hasFDerivAt_adeFlux c₁ c₂ α i u).differentiableAt,
      (hasFDerivAt_adeEntropyFlux c₁ c₂ i u).differentiableAt⟩,
    ?_, ?_⟩
  · have hrc : r = 0 ∧ c = 0 := by fin_cases r; fin_cases c; exact ⟨rfl, rfl⟩
    rcases hrc with ⟨rfl, rfl⟩
    rw [(hgradDeriv u 0).fderiv]
    simp [adeHessian_def, ContinuousLinearMap.proj_apply]
  · intro u _ i v
    rw [(hasFDerivAt_adeEntropy u).fderiv, (hasFDerivAt_adeFlux c₁ c₂ α i u).fderiv,
      (hasFDerivAt_adeEntropyFlux c₁ c₂ i u).fderiv]
    simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, Pi.single_apply,
      ite_true, smul_eq_mul, mul_one]
    ring
  · intro u _ W
    have hq : dotProduct W
        ((blockDiffusionMatrix (adeSystem c₁ c₂ α) u *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (adeHessian u)⁻¹)) *ᵥ W) =
        α * (W (0, 0) ^ 2 + W (1, 0) ^ 2) := by
      simp [adeHessian, blockDiffusionMatrix_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hq]
    positivity

/-- Non-vacuity witness for Example 1 (`c₁ = 10, c₂ = 10, α = 1/100`). -/
theorem adeSystem_nonvacuous :
    ∃ (c₁ c₂ α : ℝ), 0 < α ∧
      IsEntropyCompatibleSystem (adeSystem c₁ c₂ α) Set.univ adeEntropy
        (adeEntropyFlux c₁ c₂) adeHessian :=
  ⟨10, 10, 1 / 100, by norm_num, adeSystem_isEntropyCompatibleSystem (by norm_num)⟩

end ADE2D

/-! ### 2. Example 2 (`ex:NS_2D`): 2D Compressible Navier-Stokes Equations -/

section NavierStokes2D

/-- Horizontal velocity `u = m₁ / ρ` from conservative state `uvec = (ρ, m₁, m₂, E)`. -/
noncomputable def nsVelU (u : Fin 4 → ℝ) : ℝ := u 1 / u 0

lemma nsVelU_def (u : Fin 4 → ℝ) : nsVelU u = u 1 / u 0 := by rfl

/-- Vertical velocity `v = m₂ / ρ` from conservative state `uvec = (ρ, m₁, m₂, E)`. -/
noncomputable def nsVelV (u : Fin 4 → ℝ) : ℝ := u 2 / u 0

lemma nsVelV_def (u : Fin 4 → ℝ) : nsVelV u = u 2 / u 0 := by rfl

/-- Specific internal energy `e = E / ρ - (u² + v²) / 2`. -/
noncomputable def nsInternalEnergy (u : Fin 4 → ℝ) : ℝ :=
  u 3 / u 0 - ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2

lemma nsInternalEnergy_def (u : Fin 4 → ℝ) :
    nsInternalEnergy u = u 3 / u 0 - ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2 := by rfl

/-- Ideal-gas thermodynamic pressure `P = (γ - 1)(E - (m₁² + m₂²) / (2ρ))` (`main.tex:1615`). -/
noncomputable def nsPressure (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (u 3 - (u 1 ^ 2 + u 2 ^ 2) / (2 * u 0))

lemma nsPressure_def (γ : ℝ) (u : Fin 4 → ℝ) :
    nsPressure γ u = (γ - 1) * (u 3 - (u 1 ^ 2 + u 2 ^ 2) / (2 * u 0)) := by rfl

/-- Admissible thermodynamic state domain `{u | ρ > 0 ∧ P(u) > 0}`. -/
def nsDomain (γ : ℝ) : Set (Fin 4 → ℝ) := {u | 0 < u 0 ∧ 0 < nsPressure γ u}

lemma nsDomain_def (γ : ℝ) : nsDomain γ = {u | 0 < u 0 ∧ 0 < nsPressure γ u} := by rfl

lemma nsPressure_eq_internalEnergy {γ : ℝ} {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    nsPressure γ u = (γ - 1) * u 0 * nsInternalEnergy u := by
  simp only [nsPressure_def, nsInternalEnergy_def]
  field_simp

lemma nsInternalEnergy_pos_of_mem {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    0 < nsInternalEnergy u := by
  rcases hu with ⟨hρ, hP⟩
  have hEq : nsPressure γ u = (γ - 1) * u 0 * nsInternalEnergy u :=
    nsPressure_eq_internalEnergy hρ.ne'
  have h1 : 0 < (γ - 1) * u 0 := mul_pos (sub_pos.mpr hγ) hρ
  nlinarith

private lemma kinetic_perspective_gap {a b ρ ρ' m m' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hsum : 0 < a * ρ + b * ρ') :
    a * (m ^ 2 / ρ) + b * (m' ^ 2 / ρ') - (a * m + b * m') ^ 2 / (a * ρ + b * ρ') =
      a * b * (ρ' * m - ρ * m') ^ 2 / (ρ * ρ' * (a * ρ + b * ρ')) := by
  have h1 : ρ ≠ 0 := hρ.ne'
  have h2 : ρ' ≠ 0 := hρ'.ne'
  have h3 : a * ρ + b * ρ' ≠ 0 := hsum.ne'
  field_simp
  ring

private lemma kinetic_energy_convex {a b ρ ρ' m₁ m₁' m₂ m₂' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : 0 < a * ρ + b * ρ') :
    ((a * m₁ + b * m₁') ^ 2 + (a * m₂ + b * m₂') ^ 2) / (2 * (a * ρ + b * ρ')) ≤
      a * ((m₁ ^ 2 + m₂ ^ 2) / (2 * ρ)) + b * ((m₁' ^ 2 + m₂' ^ 2) / (2 * ρ')) := by
  have g1 := kinetic_perspective_gap (m := m₁) (m' := m₁') hρ hρ' hsum
  have g2 := kinetic_perspective_gap (m := m₂) (m' := m₂') hρ hρ' hsum
  have h_id :
      a * ((m₁ ^ 2 + m₂ ^ 2) / (2 * ρ)) + b * ((m₁' ^ 2 + m₂' ^ 2) / (2 * ρ')) -
        ((a * m₁ + b * m₁') ^ 2 + (a * m₂ + b * m₂') ^ 2) / (2 * (a * ρ + b * ρ')) =
      ((a * (m₁ ^ 2 / ρ) + b * (m₁' ^ 2 / ρ') - (a * m₁ + b * m₁') ^ 2 / (a * ρ + b * ρ')) +
        (a * (m₂ ^ 2 / ρ) + b * (m₂' ^ 2 / ρ') -
          (a * m₂ + b * m₂') ^ 2 / (a * ρ + b * ρ'))) / 2 := by
    field_simp [hρ.ne', hρ'.ne', hsum.ne']
    ring
  rw [g1, g2] at h_id
  have hn1 : 0 ≤ a * b * (ρ' * m₁ - ρ * m₁') ^ 2 / (ρ * ρ' * (a * ρ + b * ρ')) := by positivity
  have hn2 : 0 ≤ a * b * (ρ' * m₂ - ρ * m₂') ^ 2 / (ρ * ρ' * (a * ρ + b * ρ')) := by positivity
  linarith

/-- Convexity of the physical Navier-Stokes domain `nsDomain γ` for `γ > 1`. -/
theorem convex_nsDomain {γ : ℝ} (hγ : 1 < γ) : Convex ℝ (nsDomain γ) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxP⟩
  rcases hy with ⟨hy0, hyP⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa [nsDomain] using And.intro hy0 hyP
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simpa [nsDomain] using And.intro hx0 hxP
  have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hz0 : 0 < (a • x + b • y) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  refine ⟨hz0, ?_⟩
  have hkin := kinetic_energy_convex (m₁ := x 1) (m₁' := y 1) (m₂ := x 2) (m₂' := y 2)
    hx0 hy0 ha hb (by simpa using hz0)
  have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
  have hPbar : 0 < a * nsPressure γ x + b * nsPressure γ y := by positivity
  have hPge : a * nsPressure γ x + b * nsPressure γ y ≤ nsPressure γ (a • x + b • y) := by
    simp only [nsPressure_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  linarith

/-- Convective Euler fluxes `f₁, f₂` for 2D Navier-Stokes (`main.tex:161-169`). -/
noncomputable def nsFlux (γ : ℝ) (i : Fin 2) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match i.val with
  | 0 => ![u 1, u 1 ^ 2 / u 0 + nsPressure γ u, u 1 * u 2 / u 0,
      (u 3 + nsPressure γ u) * (u 1 / u 0)]
  | _ => ![u 2, u 1 * u 2 / u 0, u 2 ^ 2 / u 0 + nsPressure γ u,
      (u 3 + nsPressure γ u) * (u 2 / u 0)]

lemma nsFlux_def (γ : ℝ) (i : Fin 2) (u : Fin 4 → ℝ) :
    nsFlux γ i u =
      match i.val with
      | 0 => ![u 1, u 1 ^ 2 / u 0 + nsPressure γ u, u 1 * u 2 / u 0,
          (u 3 + nsPressure γ u) * (u 1 / u 0)]
      | _ => ![u 2, u 1 * u 2 / u 0, u 2 ^ 2 / u 0 + nsPressure γ u,
          (u 3 + nsPressure γ u) * (u 2 / u 0)] := by rfl

/-- Viscous and thermal diffusion tensor `D_{ij}(u)` for 2D Navier-Stokes (`main.tex:181-208`). -/
noncomputable def nsDiff (μ lam γ Pr : ℝ) (u : Fin 4 → ℝ) (i j : Fin 2) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := u 0
  let vx := u 1 / ρ
  let vy := u 2 / ρ
  let e_raw := u 3 / ρ - vx ^ 2 - vy ^ 2
  match i.val, j.val with
  | 0, 0 => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
      ![-(2 * μ + lam) * vx, 2 * μ + lam, 0, 0],
      ![-μ * vy, 0, μ, 0],
      ![-(2 * μ + lam) * vx ^ 2 - μ * vy ^ 2 - γ * μ * e_raw / Pr,
        (2 * μ + lam - γ * μ / Pr) * vx, μ * (1 - γ / Pr) * vy, γ * μ / Pr]]
  | 0, _ => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
      ![-lam * vy, 0, lam, 0],
      ![-μ * vx, μ, 0, 0],
      ![-(μ + lam) * vx * vy, μ * vy, lam * vx, 0]]
  | _, 0 => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
      ![-μ * vy, 0, μ, 0],
      ![-lam * vx, lam, 0, 0],
      ![-(μ + lam) * vx * vy, lam * vy, μ * vx, 0]]
  | _, _ => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
      ![-μ * vx, μ, 0, 0],
      ![-(2 * μ + lam) * vy, 0, 2 * μ + lam, 0],
      ![-(2 * μ + lam) * vy ^ 2 - μ * vx ^ 2 - γ * μ * e_raw / Pr,
        μ * (1 - γ / Pr) * vx, (2 * μ + lam - γ * μ / Pr) * vy, γ * μ / Pr]]

lemma nsDiff_def (μ lam γ Pr : ℝ) (u : Fin 4 → ℝ) (i j : Fin 2) :
    nsDiff μ lam γ Pr u i j =
      let ρ := u 0
      let vx := u 1 / ρ
      let vy := u 2 / ρ
      let e_raw := u 3 / ρ - vx ^ 2 - vy ^ 2
      match i.val, j.val with
      | 0, 0 => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
          ![-(2 * μ + lam) * vx, 2 * μ + lam, 0, 0],
          ![-μ * vy, 0, μ, 0],
          ![-(2 * μ + lam) * vx ^ 2 - μ * vy ^ 2 - γ * μ * e_raw / Pr,
            (2 * μ + lam - γ * μ / Pr) * vx, μ * (1 - γ / Pr) * vy, γ * μ / Pr]]
      | 0, _ => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
          ![-lam * vy, 0, lam, 0],
          ![-μ * vx, μ, 0, 0],
          ![-(μ + lam) * vx * vy, μ * vy, lam * vx, 0]]
      | _, 0 => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
          ![-μ * vy, 0, μ, 0],
          ![-lam * vx, lam, 0, 0],
          ![-(μ + lam) * vx * vy, lam * vy, μ * vx, 0]]
      | _, _ => (1 / ρ) • Matrix.of ![![0, 0, 0, 0],
          ![-μ * vx, μ, 0, 0],
          ![-(2 * μ + lam) * vy, 0, 2 * μ + lam, 0],
          ![-(2 * μ + lam) * vy ^ 2 - μ * vx ^ 2 - γ * μ * e_raw / Pr,
            μ * (1 - γ / Pr) * vx, (2 * μ + lam - γ * μ / Pr) * vy, γ * μ / Pr]] := by rfl

/-- 2D compressible Navier-Stokes system (, `main.tex:152-211`). -/
noncomputable def nsSystem (γ μ lam Pr : ℝ) : ConvectionDiffusionSystem 2 4 where
  flux := nsFlux γ
  diff := nsDiff μ lam γ Pr

lemma nsSystem_def (γ μ lam Pr : ℝ) :
    nsSystem γ μ lam Pr = { flux := nsFlux γ, diff := nsDiff μ lam γ Pr } := by rfl

/-- Physical ideal-gas entropy `η(u) = -ρ log(P / ρ^γ)` (`main.tex:210`). -/
noncomputable def nsEntropy (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  -u 0 * Real.log (nsPressure γ u / (u 0) ^ γ)

lemma nsEntropy_def (γ : ℝ) (u : Fin 4 → ℝ) :
    nsEntropy γ u = -u 0 * Real.log (nsPressure γ u / (u 0) ^ γ) := by rfl

/-- Physical entropy flux `g_i(u) = (m_i / ρ) η(u)` (`main.tex:119, 210`). -/
noncomputable def nsEntropyFlux (γ : ℝ) (i : Fin 2) (u : Fin 4 → ℝ) : ℝ :=
  (match i.val with | 0 => u 1 | _ => u 2) / u 0 * nsEntropy γ u

lemma nsEntropyFlux_def (γ : ℝ) (i : Fin 2) (u : Fin 4 → ℝ) :
    nsEntropyFlux γ i u = (match i.val with | 0 => u 1 | _ => u 2) / u 0 * nsEntropy γ u := by rfl

/-- Explicit Hessian matrix `A₀(u) = ∇²_u η(u)` of the physical Navier-Stokes entropy. -/
noncomputable def nsHessian (γ : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := u 0
  let vx := u 1 / ρ
  let vy := u 2 / ρ
  let k := (vx ^ 2 + vy ^ 2) / 2
  let e := u 3 / ρ - k
  (1 / (ρ * e ^ 2)) • Matrix.of
    ![![γ * e ^ 2 + k ^ 2, -vx * k, -vy * k, k - e],
      ![-vx * k, e + vx ^ 2, vx * vy, -vx],
      ![-vy * k, vx * vy, e + vy ^ 2, -vy],
      ![k - e, -vx, -vy, 1]]

lemma nsHessian_def (γ : ℝ) (u : Fin 4 → ℝ) :
    nsHessian γ u =
      let ρ := u 0
      let vx := u 1 / ρ
      let vy := u 2 / ρ
      let k := (vx ^ 2 + vy ^ 2) / 2
      let e := u 3 / ρ - k
      (1 / (ρ * e ^ 2)) • Matrix.of
        ![![γ * e ^ 2 + k ^ 2, -vx * k, -vy * k, k - e],
          ![-vx * k, e + vx ^ 2, vx * vy, -vx],
          ![-vy * k, vx * vy, e + vy ^ 2, -vy],
          ![k - e, -vx, -vy, 1]] := by rfl

private lemma fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private noncomputable def nsHessianNum (vx vy e γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := (vx ^ 2 + vy ^ 2) / 2
  Matrix.of
    ![![γ * e ^ 2 + k ^ 2, -vx * k, -vy * k, k - e],
      ![-vx * k, e + vx ^ 2, vx * vy, -vx],
      ![-vy * k, vx * vy, e + vy ^ 2, -vy],
      ![k - e, -vx, -vy, 1]]

/-- Explicit inverse Hessian `A₀(u)⁻¹` of the physical Navier-Stokes entropy. -/
noncomputable def nsHessianInv (γ : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := u 0
  let vx := u 1 / ρ
  let vy := u 2 / ρ
  let e := u 3 / ρ - (vx ^ 2 + vy ^ 2) / 2
  let E_rho := u 3 / ρ
  let ut : Fin 4 → ℝ := ![1, vx, vy, E_rho]
  (ρ / (γ - 1)) • Matrix.of (fun i j ↦ ut i * ut j) +
    (ρ * e) • Matrix.of ![![0, 0, 0, 0],
      ![0, 1, 0, vx],
      ![0, 0, 1, vy],
      ![0, vx, vy, vx ^ 2 + vy ^ 2 + e]]

lemma nsHessianInv_def (γ : ℝ) (u : Fin 4 → ℝ) :
    nsHessianInv γ u =
      let ρ := u 0
      let vx := u 1 / ρ
      let vy := u 2 / ρ
      let e := u 3 / ρ - (vx ^ 2 + vy ^ 2) / 2
      let E_rho := u 3 / ρ
      let ut : Fin 4 → ℝ := ![1, vx, vy, E_rho]
      (ρ / (γ - 1)) • Matrix.of (fun i j ↦ ut i * ut j) +
        (ρ * e) • Matrix.of ![![0, 0, 0, 0],
          ![0, 1, 0, vx],
          ![0, 0, 1, vy],
          ![0, vx, vy, vx ^ 2 + vy ^ 2 + e]] := by rfl

private noncomputable def nsHessianInvNum (vx vy e γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let E_rho := e + (vx ^ 2 + vy ^ 2) / 2
  let ut : Fin 4 → ℝ := ![1, vx, vy, E_rho]
  Matrix.of (fun i j ↦ ut i * ut j) +
    ((γ - 1) * e) • Matrix.of ![![0, 0, 0, 0],
      ![0, 1, 0, vx],
      ![0, 0, 1, vy],
      ![0, vx, vy, vx ^ 2 + vy ^ 2 + e]]

private lemma nsHessianNum_mul_nsHessianInvNum (vx vy e γ : ℝ) :
    nsHessianNum vx vy e γ * nsHessianInvNum vx vy e γ =
      ((γ - 1) * e ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_four, nsHessianNum, nsHessianInvNum,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          fin4_0, fin4_1, fin4_2, fin4_3]
        first
        | (rw [Matrix.one_apply_eq]; ring)
        | (rw [Matrix.one_apply_ne (by decide)]; ring)

theorem nsHessian_mul_nsHessianInv {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    nsHessian γ u * nsHessianInv γ u = 1 := by
  have he := nsInternalEnergy_pos_of_mem hγ hu
  have hρ : u 0 ≠ 0 := hu.1.ne'
  have hene : nsInternalEnergy u ≠ 0 := he.ne'
  have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hH : nsHessian γ u =
      (1 / (u 0 * nsInternalEnergy u ^ 2)) •
        nsHessianNum (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ := rfl
  have hI : nsHessianInv γ u =
      (u 0 / (γ - 1)) •
        nsHessianInvNum (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ := by
    ext i j
    simp only [nsHessianInv_def, nsHessianInvNum, nsInternalEnergy_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hE : u 3 / u 0 - ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2 +
        ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2 = u 3 / u 0 := by ring
    rw [hE]
    field_simp
  rw [hH, hI, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    nsHessianNum_mul_nsHessianInvNum, smul_smul]
  have hc : (1 / (u 0 * nsInternalEnergy u ^ 2) * (u 0 / (γ - 1))) *
      ((γ - 1) * nsInternalEnergy u ^ 2) = 1 := by
    field_simp
  rw [hc, one_smul]

theorem nsHessianInv_eq_inv {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    (nsHessian γ u)⁻¹ = nsHessianInv γ u :=
  Matrix.inv_eq_right_inv (nsHessian_mul_nsHessianInv hγ hu)

theorem posDef_nsHessianInv {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    (nsHessianInv γ u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have hρ : 0 < u 0 := hu.1
  have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
  refine ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, nsHessianInv_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    congr 1
    · ring
    · fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial]
    have hq : dotProduct c (nsHessianInv γ u *ᵥ c) =
        (u 0 / (γ - 1)) * (c 0 + (u 1 / u 0) * c 1 + (u 2 / u 0) * c 2 + (u 3 / u 0) * c 3) ^ 2 +
          (u 0 * nsInternalEnergy u) *
            ((c 1 + (u 1 / u 0) * c 3) ^ 2 + (c 2 + (u 2 / u 0) * c 3) ^ 2 +
              nsInternalEnergy u * c 3 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, nsHessianInv_def, nsInternalEnergy_def,
        Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hq]
    have hcoeff1 : 0 < u 0 / (γ - 1) := div_pos hρ hγ0
    have hcoeff2 : 0 < u 0 * nsInternalEnergy u := mul_pos hρ he
    have ht1 : 0 ≤ (u 0 / (γ - 1)) *
        (c 0 + (u 1 / u 0) * c 1 + (u 2 / u 0) * c 2 + (u 3 / u 0) * c 3) ^ 2 := by positivity
    have ht2 : 0 ≤ (u 0 * nsInternalEnergy u) *
        ((c 1 + (u 1 / u 0) * c 3) ^ 2 + (c 2 + (u 2 / u 0) * c 3) ^ 2 +
          nsInternalEnergy u * c 3 ^ 2) := by positivity
    refine lt_of_le_of_ne (add_nonneg ht1 ht2) fun h0 ↦ ?_
    have hs1 : (c 0 + (u 1 / u 0) * c 1 + (u 2 / u 0) * c 2 + (u 3 / u 0) * c 3) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hcoeff1.ne'
    have hs2 : (c 1 + (u 1 / u 0) * c 3) ^ 2 + (c 2 + (u 2 / u 0) * c 3) ^ 2 +
        nsInternalEnergy u * c 3 ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hcoeff2.ne'
    have ha : 0 ≤ (c 1 + (u 1 / u 0) * c 3) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (c 2 + (u 2 / u 0) * c 3) ^ 2 := sq_nonneg _
    have hd : 0 ≤ nsInternalEnergy u * c 3 ^ 2 := by positivity
    have hc3 : c 3 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left he.ne')
    have hc1 : c 1 = 0 := by simpa [hc3] using sq_eq_zero_iff.mp (by linarith :
      (c 1 + (u 1 / u 0) * c 3) ^ 2 = 0)
    have hc2 : c 2 = 0 := by simpa [hc3] using sq_eq_zero_iff.mp (by linarith :
      (c 2 + (u 2 / u 0) * c 3) ^ 2 = 0)
    have hc0 : c 0 = 0 := by simpa [hc1, hc2, hc3] using sq_eq_zero_iff.mp hs1
    exact hc (funext fun r ↦ by fin_cases r <;> assumption)

/-- Positive definiteness of `nsHessian γ u` on `nsDomain γ` for `γ > 1`. -/
theorem posDef_nsHessian {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    (nsHessian γ u).PosDef := by
  have hinv : (nsHessianInv γ u)⁻¹ = nsHessian γ u :=
    Matrix.inv_eq_left_inv (nsHessian_mul_nsHessianInv hγ hu)
  rw [← hinv]
  exact (posDef_nsHessianInv hγ hu).inv

/-- The physical Navier-Stokes domain `nsDomain γ` is open. -/
theorem isOpen_nsDomain (γ : ℝ) : IsOpen (nsDomain γ) := by
  have h1 : IsOpen {u : Fin 4 → ℝ | 0 < u 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hcont : ContinuousOn (nsPressure γ) {u : Fin 4 → ℝ | 0 < u 0} := by
    refine continuousOn_const.mul ((continuous_apply 3).continuousOn.sub ?_)
    refine (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).continuousOn.div
      (continuous_const.mul (continuous_apply 0)).continuousOn ?_
    intro u hu
    exact (mul_pos two_pos hu).ne'
  have h2 := hcont.isOpen_inter_preimage h1 (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
  convert h2 using 1
  ext u
  rfl

private noncomputable def finToCons2 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) × ℝ where
  toFun u := (u 0, WithLp.toLp 2 (fun i : Fin 2 ↦ u i.castSucc.succ), u 3)
  map_add' u v := by
    ext
    · rfl
    · simp
    · rfl
  map_smul' c u := by
    ext
    · rfl
    · simp
    · rfl

private lemma finToCons2_norm_sq (u : Fin 4 → ℝ) :
    ‖(finToCons2 u).2.1‖ ^ 2 = u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [finToCons2, Real.norm_eq_abs, sq_abs]

private lemma finToCons2_mem_iff {γ : ℝ} (hγ : 1 < γ) (u : Fin 4 → ℝ) :
    finToCons2 u ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔ u ∈ nsDomain γ := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, nsDomain_def, Set.mem_ofPred_eq,
    nsPressure_def, finToCons2_norm_sq]
  have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
  simp only [finToCons2, LinearMap.coe_mk, AddHom.coe_mk]
  exact and_congr_right fun _ ↦ (mul_pos_iff_of_pos_left hγ0).symm

private lemma nsEntropy_eq_eulerMathEntropy_sub {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    nsEntropy γ u =
      CompressibleEuler.eulerMathEntropy γ (finToCons2 u) - u 0 * Real.log (γ - 1) := by
  have hρ : 0 < u 0 := hu.1
  have hP : 0 < nsPressure γ u := hu.2
  have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpow : (u 0) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  have hp_eq : CompressibleEuler.eulerPressureOfCons γ (finToCons2 u) = nsPressure γ u := by
    rw [CompressibleEuler.eulerPressureOfCons_def, finToCons2_norm_sq, nsPressure_def]
    rfl
  have hdiv : nsPressure γ u / ((γ - 1) * u 0 ^ γ) = (nsPressure γ u / u 0 ^ γ) / (γ - 1) := by
    field_simp [hpow, hγ0.ne']
  rw [CompressibleEuler.eulerMathEntropy_def, CompressibleEuler.idealGasEntropy_def, hp_eq]
  simp only [finToCons2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hdiv, Real.log_div (div_pos hP (Real.rpow_pos_of_pos hρ γ)).ne' hγ0.ne', nsEntropy_def]
  ring

/-- Strict convexity of the physical Navier-Stokes entropy `nsEntropy γ` on `nsDomain γ`
for `γ > 1` (`main.tex:210`). -/
theorem strictConvexOn_nsEntropy {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (nsDomain γ) (nsEntropy γ) := by
  refine ⟨convex_nsDomain hγ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsc := CompressibleEuler.strictConvexOn_eulerMathEntropy (d := 2) hγ
  have hexy : finToCons2 x ≠ finToCons2 y := by
    intro h
    apply hxy
    ext r
    fin_cases r
    · exact congrArg Prod.fst h
    · exact congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2.1 0) h
    · exact congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2.1 1) h
    · exact congrArg (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2.2) h
  have hlt := hsc.2 ((finToCons2_mem_iff hγ x).mpr hx) ((finToCons2_mem_iff hγ y).mpr hy)
    hexy ha hb hab
  have hcomb : a • finToCons2 x + b • finToCons2 y = finToCons2 (a • x + b • y) := by
    rw [map_add, map_smul, map_smul]
  have hz : a • x + b • y ∈ nsDomain γ := convex_nsDomain hγ hx hy ha.le hb.le hab
  rw [hcomb] at hlt
  rw [nsEntropy_eq_eulerMathEntropy_sub hγ hz, nsEntropy_eq_eulerMathEntropy_sub hγ hx,
    nsEntropy_eq_eulerMathEntropy_sub hγ hy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlt ⊢
  linarith

private noncomputable def coordProj4 (r : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) r

private noncomputable def dotCLM4 (v : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ r : Fin 4, v r • coordProj4 r

@[simp]
private lemma dotCLM4_apply (v w : Fin 4 → ℝ) : dotCLM4 v w = dotProduct v w := by
  simp [dotCLM4, coordProj4, dotProduct]

private lemma dotCLM4_single (v : Fin 4 → ℝ) (c : Fin 4) :
    dotCLM4 v (Pi.single c 1) = v c := by
  simp [dotCLM4_apply, dotProduct, Pi.single_apply]

private lemma coordProj4_single (r c : Fin 4) :
    coordProj4 r (Pi.single c 1) = if r = c then 1 else 0 := by
  simp [coordProj4, Pi.single_apply]

private lemma hasFDerivAt_fun_div {f g : (Fin 4 → ℝ) → ℝ}
    {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {u : Fin 4 → ℝ}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hg0 : g u ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((g u)⁻¹ • f' - (f u / g u ^ 2) • g') u := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) (-(g u ^ 2)⁻¹ • g') u := by
    have h1 := (hasFDerivAt_inv (𝕜 := ℝ) hg0).comp u hg
    refine h1.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  refine ((hf.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (g x)).symm)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma hasFDerivAt_nsPressure (γ : ℝ) {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (nsPressure γ)
      (dotCLM4 ![(γ - 1) * ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2,
        -(γ - 1) * (u 1 / u 0), -(γ - 1) * (u 2 / u 0), γ - 1]) u := by
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hraw := (h3.sub (hasFDerivAt_fun_div ((h1.pow 2).add (h2.pow 2)) (h0.const_mul 2)
    (mul_ne_zero two_ne_zero hρ))).const_mul (γ - 1)
  refine (hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [nsPressure_def])).congr_fderiv ?_
  ext v
  simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, smul_apply, sub_apply, add_apply,
    Pi.add_apply, coordProj4, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, fin4_0, fin4_1, fin4_2, fin4_3]
  field_simp
  ring

/-- Explicit gradient vector `∇_u η(u)` of `nsEntropy γ` on `nsDomain γ`. -/
noncomputable def nsEntropyGrad (γ : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let vx := u 1 / u 0
  let vy := u 2 / u 0
  let k := (vx ^ 2 + vy ^ 2) / 2
  let e := nsInternalEnergy u
  ![-Real.log (nsPressure γ u / (u 0) ^ γ) + γ - k / e, vx / e, vy / e, -1 / e]

private lemma hasFDerivAt_nsEntropy {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    HasFDerivAt (nsEntropy γ) (dotCLM4 (nsEntropyGrad γ u)) u := by
  have hρ : 0 < u 0 := hu.1
  have hP : 0 < nsPressure γ u := hu.2
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have hP' := hasFDerivAt_nsPressure γ hρ.ne'
  have hlogP := hP'.log hP.ne'
  have hlog0 := (h0.log hρ.ne').const_mul γ
  have hdiff := h0.neg.mul (hlogP.sub hlog0)
  have heq : (fun x : Fin 4 → ℝ ↦ -x 0 * (Real.log (nsPressure γ x) - γ * Real.log (x 0))) =ᶠ[𝓝 u]
      nsEntropy γ := by
    filter_upwards [(isOpen_nsDomain γ).mem_nhds hu] with x hx
    have hxρ : 0 < x 0 := hx.1
    have hxP : 0 < nsPressure γ x := hx.2
    rw [nsEntropy_def, Real.log_div hxP.ne' (Real.rpow_pos_of_pos hxρ γ).ne',
      Real.log_rpow hxρ γ]
  refine (hdiff.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
  ext v
  have hlogeq : Real.log (nsPressure γ u) - γ * Real.log (u 0) =
      Real.log (nsPressure γ u / (u 0) ^ γ) := by
    rw [Real.log_div hP.ne' (Real.rpow_pos_of_pos hρ γ).ne', Real.log_rpow hρ γ]
  have hPe : nsPressure γ u = (γ - 1) * u 0 * nsInternalEnergy u :=
    nsPressure_eq_internalEnergy hρ.ne'
  simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsEntropyGrad, add_apply, neg_apply,
    sub_apply, smul_apply, Pi.sub_apply, Pi.neg_apply, coordProj4,
    ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3]
  rw [hlogeq]
  nth_rw 1 [hPe]
  simp only [nsInternalEnergy_def] at he ⊢
  field_simp
  ring

private lemma nsHessian_eq_num (γ : ℝ) (u : Fin 4 → ℝ) :
    nsHessian γ u = (1 / (u 0 * nsInternalEnergy u ^ 2)) •
      nsHessianNum (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ := rfl

/-- Verification that `nsHessian γ u` equals the exact second derivative matrix of `nsEntropy γ`
on `nsDomain γ`. -/
theorem nsHessian_eq_hessian {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ)
    (r c : Fin 4) :
    nsHessian γ u r c =
      fderiv ℝ (fun x ↦ fderiv ℝ (nsEntropy γ) x (Pi.single r 1)) u (Pi.single c 1) := by
  have heq : (fun x ↦ fderiv ℝ (nsEntropy γ) x (Pi.single r 1)) =ᶠ[𝓝 u]
      fun x ↦ nsEntropyGrad γ x r := by
    filter_upwards [(isOpen_nsDomain γ).mem_nhds hu] with x hx
    rw [(hasFDerivAt_nsEntropy hγ hx).fderiv]
    exact dotCLM4_single _ r
  have hρ : 0 < u 0 := hu.1
  have hP : 0 < nsPressure γ u := hu.2
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hvx := hasFDerivAt_fun_div h1 h0 hρ.ne'
  have hvy := hasFDerivAt_fun_div h2 h0 hρ.ne'
  have hk : HasFDerivAt (fun x : Fin 4 → ℝ ↦ ((x 1 / x 0) ^ 2 + (x 2 / x 0) ^ 2) / 2) _ u :=
    (((hvx.pow 2).add (hvy.pow 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  have he' : HasFDerivAt nsInternalEnergy _ u :=
    ((hasFDerivAt_fun_div h3 h0 hρ.ne').sub hk).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [nsInternalEnergy_def])
  have hPe : nsPressure γ u = (γ - 1) * u 0 * nsInternalEnergy u :=
    nsPressure_eq_internalEnergy hρ.ne'
  have hgradDeriv : DifferentiableAt ℝ (fun x ↦ nsEntropyGrad γ x r) u ∧
      fderiv ℝ (fun x ↦ nsEntropyGrad γ x r) u (Pi.single c 1) = nsHessian γ u r c := by
    rcases fin4_cases r with rfl | rfl | rfl | rfl
    · have hlogP := (hasFDerivAt_nsPressure γ hρ.ne').log hP.ne'
      have hlog0 := (h0.log hρ.ne').const_mul γ
      have hfd := ((hlogP.sub hlog0).neg.add_const γ).sub (hasFDerivAt_fun_div hk he' he.ne')
      have heq0 : (fun x : Fin 4 → ℝ ↦
          -(Real.log (nsPressure γ x) - γ * Real.log (x 0)) + γ -
            ((x 1 / x 0) ^ 2 + (x 2 / x 0) ^ 2) / 2 / nsInternalEnergy x) =ᶠ[𝓝 u]
          fun x ↦ nsEntropyGrad γ x 0 := by
        filter_upwards [(isOpen_nsDomain γ).mem_nhds hu] with x hx
        simp only [nsEntropyGrad, fin4_0]
        rw [Real.log_div hx.2.ne' (Real.rpow_pos_of_pos hx.1 γ).ne', Real.log_rpow hx.1 γ]
      have hfd' := hfd.congr_of_eventuallyEq heq0.symm
      refine ⟨hfd'.differentiableAt, ?_⟩
      rw [hfd'.fderiv]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [sub_apply, neg_apply, add_apply, smul_apply, dotCLM4_single,
            coordProj4_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, nsHessian_eq_num,
            nsHessianNum, Matrix.smul_apply, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          norm_num [Fin.ext_iff]
          rw [hPe]
          have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
          field_simp [hρ.ne', he.ne', hγne]
          first | done | (simp only [nsInternalEnergy_def]; field_simp [hρ.ne']; ring)
    · have hfd : HasFDerivAt (fun x ↦ nsEntropyGrad γ x 1) _ u := hasFDerivAt_fun_div hvx he' he.ne'
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [sub_apply, add_apply, smul_apply, coordProj4_single, smul_eq_mul,
            nsmul_eq_mul, Nat.cast_ofNat, nsHessian_eq_num, nsHessianNum, Matrix.smul_apply,
            Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          norm_num [Fin.ext_iff]
          field_simp [hρ.ne', he.ne']
          first | done | (simp only [nsInternalEnergy_def]; field_simp [hρ.ne']; ring)
    · have hfd : HasFDerivAt (fun x ↦ nsEntropyGrad γ x 2) _ u := hasFDerivAt_fun_div hvy he' he.ne'
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [sub_apply, add_apply, smul_apply, coordProj4_single, smul_eq_mul,
            nsmul_eq_mul, Nat.cast_ofNat, nsHessian_eq_num, nsHessianNum, Matrix.smul_apply,
            Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          norm_num [Fin.ext_iff]
          field_simp [hρ.ne', he.ne']
          first | done | (simp only [nsInternalEnergy_def]; field_simp [hρ.ne']; ring)
    · have hfd : HasFDerivAt (fun x ↦ nsEntropyGrad γ x 3) _ u :=
        hasFDerivAt_fun_div (hasFDerivAt_const (-1 : ℝ) u) he' he.ne'
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [sub_apply, add_apply, smul_apply, zero_apply, coordProj4_single, smul_eq_mul,
            nsmul_eq_mul, Nat.cast_ofNat, nsHessian_eq_num, nsHessianNum, Matrix.smul_apply,
            Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          norm_num [Fin.ext_iff]
          field_simp [hρ.ne', he.ne']
          first | done | (simp only [nsInternalEnergy_def]; field_simp [hρ.ne']; ring)
  rw [heq.fderiv_eq]
  exact hgradDeriv.2.symm

private lemma differentiableAt_nsEntropyGrad {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (r : Fin 4) :
    DifferentiableAt ℝ (fun x ↦ fderiv ℝ (nsEntropy γ) x (Pi.single r 1)) u := by
  have heq : (fun x ↦ fderiv ℝ (nsEntropy γ) x (Pi.single r 1)) =ᶠ[𝓝 u]
      fun x ↦ nsEntropyGrad γ x r := by
    filter_upwards [(isOpen_nsDomain γ).mem_nhds hu] with x hx
    rw [(hasFDerivAt_nsEntropy hγ hx).fderiv]
    exact dotCLM4_single _ r
  have hρ : 0 < u 0 := hu.1
  have hP : 0 < nsPressure γ u := hu.2
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hvx := hasFDerivAt_fun_div h1 h0 hρ.ne'
  have hvy := hasFDerivAt_fun_div h2 h0 hρ.ne'
  have hk : HasFDerivAt (fun x : Fin 4 → ℝ ↦ ((x 1 / x 0) ^ 2 + (x 2 / x 0) ^ 2) / 2) _ u :=
    (((hvx.pow 2).add (hvy.pow 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  have he' : HasFDerivAt nsInternalEnergy _ u :=
    ((hasFDerivAt_fun_div h3 h0 hρ.ne').sub hk).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [nsInternalEnergy_def])
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · have hlogP := (hasFDerivAt_nsPressure γ hρ.ne').log hP.ne'
    have hlog0 := (h0.log hρ.ne').const_mul γ
    have hfd := ((hlogP.sub hlog0).neg.add_const γ).sub (hasFDerivAt_fun_div hk he' he.ne')
    have heq0 : (fun x : Fin 4 → ℝ ↦
        -(Real.log (nsPressure γ x) - γ * Real.log (x 0)) + γ -
          ((x 1 / x 0) ^ 2 + (x 2 / x 0) ^ 2) / 2 / nsInternalEnergy x) =ᶠ[𝓝 u]
        fun x ↦ nsEntropyGrad γ x 0 := by
      filter_upwards [(isOpen_nsDomain γ).mem_nhds hu] with x hx
      simp only [nsEntropyGrad, fin4_0]
      rw [Real.log_div hx.2.ne' (Real.rpow_pos_of_pos hx.1 γ).ne', Real.log_rpow hx.1 γ]
    exact (hfd.congr_of_eventuallyEq heq0.symm).differentiableAt
  · exact (hasFDerivAt_fun_div hvx he' he.ne').differentiableAt
  · exact (hasFDerivAt_fun_div hvy he' he.ne').differentiableAt
  · exact (hasFDerivAt_fun_div (hasFDerivAt_const (-1 : ℝ) u) he' he.ne').differentiableAt

private noncomputable def nsFluxJac (γ : ℝ) (i : Fin 2) (u : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let vx := u 1 / u 0
  let vy := u 2 / u 0
  let k := (vx ^ 2 + vy ^ 2) / 2
  let H := (u 3 + nsPressure γ u) / u 0
  match i.val with
  | 0 => Matrix.of
      ![![0, 1, 0, 0],
        ![-vx ^ 2 + (γ - 1) * k, (3 - γ) * vx, -(γ - 1) * vy, γ - 1],
        ![-vx * vy, vy, vx, 0],
        ![vx * ((γ - 1) * k - H), H - (γ - 1) * vx ^ 2, -(γ - 1) * vx * vy, γ * vx]]
  | _ => Matrix.of
      ![![0, 0, 1, 0],
        ![-vx * vy, vy, vx, 0],
        ![-vy ^ 2 + (γ - 1) * k, -(γ - 1) * vx, (3 - γ) * vy, γ - 1],
        ![vy * ((γ - 1) * k - H), -(γ - 1) * vx * vy, H - (γ - 1) * vy ^ 2, γ * vy]]

private lemma hasFDerivAt_nsFlux (γ : ℝ) (i : Fin 2) {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (nsFlux γ i)
      (ContinuousLinearMap.pi fun r : Fin 4 ↦ dotCLM4 (nsFluxJac γ i u r)) u := by
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hP := hasFDerivAt_nsPressure γ hρ
  rw [hasFDerivAt_pi]
  intro r
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases r with rfl | rfl | rfl | rfl
  · refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_four, nsFluxJac, coordProj4]
  · refine (((hasFDerivAt_fun_div (h1.mul h1) h0 hρ).add hP).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def, sq])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_zero,
      Matrix.of_apply, add_apply, sub_apply, smul_apply, Pi.mul_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp; ring
  · refine ((hasFDerivAt_fun_div (h1.mul h2) h0 hρ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def, fin4_2])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_zero,
      Matrix.of_apply, sub_apply, smul_apply, add_apply, Pi.mul_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp; ring
  · refine (((h3.add hP).mul (hasFDerivAt_fun_div h1 h0 hρ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def, fin4_3])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_zero,
      Matrix.of_apply, add_apply, sub_apply, smul_apply, Pi.add_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, nsPressure_def]
    field_simp; ring
  · refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v
    simp [dotProduct, Fin.sum_univ_four, nsFluxJac, coordProj4, fin4_2]
  · refine ((hasFDerivAt_fun_div (h1.mul h2) h0 hρ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_one,
      Matrix.of_apply, sub_apply, smul_apply, add_apply, Pi.mul_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp; ring
  · refine (((hasFDerivAt_fun_div (h2.mul h2) h0 hρ).add hP).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def, fin4_2, sq])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_one,
      Matrix.of_apply, add_apply, sub_apply, smul_apply, Pi.mul_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp; ring
  · refine (((h3.add hP).mul (hasFDerivAt_fun_div h2 h0 hρ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by
          simp [nsFlux_def, fin4_3])).congr_fderiv ?_
    ext v
    simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, nsFluxJac, Fin.val_one,
      Matrix.of_apply, add_apply, sub_apply, smul_apply, Pi.add_apply, coordProj4,
      ContinuousLinearMap.proj_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, nsPressure_def]
    field_simp; ring

private lemma hasFDerivAt_nsEntropyFlux {γ : ℝ} (hγ : 1 < γ) (i : Fin 2) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    HasFDerivAt (nsEntropyFlux γ i)
      (((match i.val with | 0 => u 1 | _ => u 2) / u 0) • dotCLM4 (nsEntropyGrad γ u) +
        nsEntropy γ u •
          ((u 0)⁻¹ • coordProj4 (match i.val with | 0 => 1 | _ => 2) -
            ((match i.val with | 0 => u 1 | _ => u 2) / u 0 ^ 2) • coordProj4 0)) u := by
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have hm : HasFDerivAt (fun x : Fin 4 → ℝ ↦ match i.val with | 0 => x 1 | _ => x 2)
      (coordProj4 (match i.val with | 0 => 1 | _ => 2)) u := by
    rcases fin2_cases i with rfl | rfl <;> exact (coordProj4 _).hasFDerivAt
  have hv := hasFDerivAt_fun_div hm h0 hu.1.ne'
  have hη := hasFDerivAt_nsEntropy hγ hu
  refine ((hv.mul hη).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    ?_
  · rw [Pi.mul_apply, nsEntropyFlux_def]
    rfl
  · ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]

private noncomputable def nsFluxJacPoly (vx vy e γ : ℝ) (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := (vx ^ 2 + vy ^ 2) / 2
  let H := γ * e + k
  match i.val with
  | 0 => Matrix.of
      ![![0, 1, 0, 0],
        ![-vx ^ 2 + (γ - 1) * k, (3 - γ) * vx, -(γ - 1) * vy, γ - 1],
        ![-vx * vy, vy, vx, 0],
        ![vx * ((γ - 1) * k - H), H - (γ - 1) * vx ^ 2, -(γ - 1) * vx * vy, γ * vx]]
  | _ => Matrix.of
      ![![0, 0, 1, 0],
        ![-vx * vy, vy, vx, 0],
        ![-vy ^ 2 + (γ - 1) * k, -(γ - 1) * vx, (3 - γ) * vy, γ - 1],
        ![vy * ((γ - 1) * k - H), -(γ - 1) * vx * vy, H - (γ - 1) * vy ^ 2, γ * vy]]

private lemma nsHessianNum_mul_fluxJacPoly_isSymm (vx vy e γ : ℝ) (i : Fin 2) :
    (nsHessianNum vx vy e γ * nsFluxJacPoly vx vy e γ i).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply]
  rcases fin2_cases i with rfl | rfl
  · rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [Matrix.mul_apply, Fin.sum_univ_four, nsHessianNum, nsFluxJacPoly,
            Fin.val_zero, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          first | done | ring
  · rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
        · simp only [Matrix.mul_apply, Fin.sum_univ_four, nsHessianNum, nsFluxJacPoly,
            Fin.val_one, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]
          first | done | ring

/-- Flux symmetrization: `A₀(u) f'_i(u)` is symmetric on `nsDomain γ`. -/
theorem nsHessian_mul_fluxJacobian_isSymm {γ : ℝ} (i : Fin 2) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    (nsHessian γ u * fluxJacobian (nsFlux γ i) u).IsSymm := by
  have hρ : u 0 ≠ 0 := hu.1.ne'
  have hjac : fluxJacobian (nsFlux γ i) u =
      nsFluxJacPoly (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ i := by
    ext r c
    rw [fluxJacobian_apply, (hasFDerivAt_nsFlux γ i hρ).fderiv,
      ContinuousLinearMap.pi_apply, dotCLM4_single]
    have hH : (u 3 + nsPressure γ u) / u 0 =
        γ * nsInternalEnergy u + ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2 := by
      simp only [nsPressure_def, nsInternalEnergy_def]
      field_simp
      ring
    rcases fin2_cases i with rfl | rfl
    · rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
          simp only [nsFluxJac, nsFluxJacPoly, Fin.val_zero, Matrix.of_apply, hH,
            fin4_0, fin4_1, fin4_2, fin4_3]
    · rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
          simp only [nsFluxJac, nsFluxJacPoly, Fin.val_one, Matrix.of_apply, hH,
            fin4_0, fin4_1, fin4_2, fin4_3]
  have hH : nsHessian γ u =
      (1 / (u 0 * nsInternalEnergy u ^ 2)) •
        nsHessianNum (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ := rfl
  rw [hjac, hH, Matrix.smul_mul]
  exact (nsHessianNum_mul_fluxJacPoly_isSymm _ _ _ _ i).smul _

private lemma nsHessianInv_mulVec_eq (γ : ℝ) (u w : Fin 4 → ℝ) :
    let vx := u 1 / u 0
    let vy := u 2 / u 0
    let e := nsInternalEnergy u
    let E_rho := u 3 / u 0
    let s := w 0 + vx * w 1 + vy * w 2 + E_rho * w 3
    nsHessianInv γ u *ᵥ w =
      ![(u 0 / (γ - 1)) * s,
        (u 0 / (γ - 1)) * s * vx + (u 0 * e) * (w 1 + vx * w 3),
        (u 0 / (γ - 1)) * s * vy + (u 0 * e) * (w 2 + vy * w 3),
        (u 0 / (γ - 1)) * s * E_rho + (u 0 * e) *
          (vx * w 1 + vy * w 2 + (vx ^ 2 + vy ^ 2 + e) * w 3)] := by
  ext r
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nsHessianInv_def,
        nsInternalEnergy_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        fin4_0, fin4_1, fin4_2, fin4_3]
      ring

private lemma one_kronecker_mulVec (B : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 2 × Fin 4 → ℝ) (i : Fin 2) (r : Fin 4) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B) *ᵥ W) (i, r) =
      (B *ᵥ fun c ↦ W (i, c)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kronecker_apply]
  rcases fin2_cases i with rfl | rfl
  · simp [Matrix.one_apply_eq, Matrix.one_apply_ne]
  · simp [Matrix.one_apply_eq, Matrix.one_apply_ne]

/-- Exact sum-of-squares representation of the Navier-Stokes viscous entropy dissipation
quadratic form `Wᵀ (D (I₂ ⊗ A₀⁻¹)) W`. -/
theorem nsDiff_mul_nsHessianInv_quadForm_eq {γ : ℝ} (hγ : 1 < γ) (μ lam Pr : ℝ) (hPr : Pr ≠ 0)
    {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) (W : Fin 2 × Fin 4 → ℝ) :
    let vx := u 1 / u 0
    let vy := u 2 / u 0
    let e := nsInternalEnergy u
    let a₁ := W (0, 1) + vx * W (0, 3)
    let b₁ := W (0, 2) + vy * W (0, 3)
    let a₂ := W (1, 1) + vx * W (1, 3)
    let b₂ := W (1, 2) + vy * W (1, 3)
    dotProduct W
        ((blockDiffusionMatrix (nsSystem γ μ lam Pr) u *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (nsHessian γ u)⁻¹)) *ᵥ W) =
      e * (μ * (a₁ - b₂) ^ 2 + (μ + lam) * (a₁ + b₂) ^ 2 + μ * (b₁ + a₂) ^ 2 +
        (γ * μ / Pr) * e * (W (0, 3) ^ 2 + W (1, 3) ^ 2)) := by
  have hρ : u 0 ≠ 0 := hu.1.ne'
  have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [nsHessianInv_eq_inv hγ hu, ← Matrix.mulVec_mulVec]
  have hK : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ nsHessianInv γ u) *ᵥ W =
      fun p ↦ (nsHessianInv γ u *ᵥ fun c ↦ W (p.1, c)) p.2 := by
    ext ⟨i, r⟩
    exact one_kronecker_mulVec _ W i r
  have hD' :
      (blockDiffusionMatrix (nsSystem γ μ lam Pr) u *ᵥ
        fun p ↦ (nsHessianInv γ u *ᵥ fun c ↦ W (p.1, c)) p.2) =
        fun p ↦ ∑ j : Fin 2, ∑ c : Fin 4,
          blockDiffusionMatrix (nsSystem γ μ lam Pr) u p (j, c) *
            (nsHessianInv γ u *ᵥ fun c' ↦ W (j, c')) c := by
    ext ⟨i, r⟩
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [hK, hD']
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    blockDiffusionMatrix_apply, nsSystem_def, nsHessianInv_mulVec_eq,
    nsDiff_def, Fin.val_zero, Fin.val_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    fin4_0, fin4_1, fin4_2, fin4_3, nsInternalEnergy_def]
  field_simp
  ring

/-- Nonnegativity of `Wᵀ (D (I₂ ⊗ A₀⁻¹)) W` for `μ ≥ 0`, `μ + λ ≥ 0`, `γ > 1`, and `Pr > 0`. -/
theorem nsDiff_mul_nsHessianInv_quadForm_nonneg {γ μ lam Pr : ℝ} (hγ : 1 < γ) (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ μ + lam) (hPr : 0 < Pr) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ)
    (W : Fin 2 × Fin 4 → ℝ) :
    0 ≤ dotProduct W
      ((blockDiffusionMatrix (nsSystem γ μ lam Pr) u *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (nsHessian γ u)⁻¹)) *ᵥ W) := by
  rw [nsDiff_mul_nsHessianInv_quadForm_eq hγ μ lam Pr hPr.ne' hu W]
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have hγ0 : 0 ≤ γ := by linarith
  positivity

/-- Example 2 (, `main.tex:152-211`): the 2D compressible Navier-Stokes
system is entropy compatible on `nsDomain γ` with physical entropy `nsEntropy γ` whenever
`γ > 1`, `μ ≥ 0`, `μ + λ ≥ 0`, and `Pr > 0`. -/
theorem nsSystem_isEntropyCompatibleSystem {γ μ lam Pr : ℝ} (hγ : 1 < γ) (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ μ + lam) (hPr : 0 < Pr) :
    IsEntropyCompatibleSystem (nsSystem γ μ lam Pr) (nsDomain γ) (nsEntropy γ)
      (nsEntropyFlux γ) (nsHessian γ) := by
  rw [isEntropyCompatibleSystem_def]
  refine ⟨strictConvexOn_nsEntropy hγ,
    fun u hu ↦ ⟨(hasFDerivAt_nsEntropy hγ hu).differentiableAt,
      fun r ↦ differentiableAt_nsEntropyGrad hγ hu r⟩,
    fun u hu r c ↦ nsHessian_eq_hessian hγ hu r c,
    fun u hu ↦ posDef_nsHessian hγ hu,
    fun u hu i ↦ ⟨(hasFDerivAt_nsFlux γ i hu.1.ne').differentiableAt,
      (hasFDerivAt_nsEntropyFlux hγ i hu).differentiableAt⟩,
    ?_,
    fun u hu W ↦ nsDiff_mul_nsHessianInv_quadForm_nonneg hγ hμ hbulk hPr hu W⟩
  intro u hu i v
  simp only [nsSystem_def]
  rw [(hasFDerivAt_nsEntropy hγ hu).fderiv, (hasFDerivAt_nsFlux γ i hu.1.ne').fderiv,
    (hasFDerivAt_nsEntropyFlux hγ i hu).fderiv]
  have hρ : 0 < u 0 := hu.1
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  simp only [dotCLM4_single]
  rcases fin2_cases i with rfl | rfl
  · simp only [dotProduct, Fin.sum_univ_four, dotCLM4_apply, ContinuousLinearMap.pi_apply,
      add_apply, sub_apply, smul_apply, coordProj4, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsEntropyGrad, nsFluxJac, nsEntropy_def, nsPressure_def, Fin.val_zero, Matrix.of_apply,
      fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp [hρ.ne', he.ne', hγne]
    simp only [nsInternalEnergy_def]
    field_simp [hρ.ne']
    ring
  · simp only [dotProduct, Fin.sum_univ_four, dotCLM4_apply, ContinuousLinearMap.pi_apply,
      add_apply, sub_apply, smul_apply, coordProj4, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsEntropyGrad, nsFluxJac, nsEntropy_def, nsPressure_def, Fin.val_one, Matrix.of_apply,
      fin4_0, fin4_1, fin4_2, fin4_3]
    field_simp [hρ.ne', he.ne', hγne]
    simp only [nsInternalEnergy_def]
    field_simp [hρ.ne']
    ring

/-- Stokes' hypothesis specialization (`λ = -(2 / 3) μ`, `main.tex:210`): for `γ > 1`, `μ ≥ 0`,
and `Pr > 0`, `nsSystem γ μ (-(2 / 3) * μ) Pr` is entropy compatible. -/
theorem nsSystem_isEntropyCompatibleSystem_stokes {γ μ Pr : ℝ} (hγ : 1 < γ) (hμ : 0 ≤ μ)
    (hPr : 0 < Pr) :
    IsEntropyCompatibleSystem (nsSystem γ μ (-(2 / 3) * μ) Pr) (nsDomain γ) (nsEntropy γ)
      (nsEntropyFlux γ) (nsHessian γ) :=
  nsSystem_isEntropyCompatibleSystem hγ hμ (by linarith) hPr

/-- Joint non-vacuity witness for Example 2 (`γ = 7/5`, `μ = 1/100`, `λ = -2μ/3`, `Pr = 73/100`)
together with an admissible state `u = ![1, 1, 0, 3] ∈ nsDomain (7 / 5)`. -/
theorem nsSystem_nonvacuous :
    ∃ (γ μ Pr : ℝ) (u : Fin 4 → ℝ),
      1 < γ ∧ 0 < μ ∧ 0 < Pr ∧ u ∈ nsDomain γ ∧
        IsEntropyCompatibleSystem (nsSystem γ μ (-(2 / 3) * μ) Pr) (nsDomain γ)
          (nsEntropy γ) (nsEntropyFlux γ) (nsHessian γ) := by
  refine ⟨7 / 5, 1 / 100, 73 / 100, ![1, 1, 0, 3], by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num [nsPressure_def]⟩,
    nsSystem_isEntropyCompatibleSystem_stokes (by norm_num) (by norm_num) (by norm_num)⟩

/-- Harten's generalized entropy family `η_h(u) = -ρ h(log(P / ρ^γ))` (`main.tex:210`,
citing Harten 1983). -/
noncomputable def hartenEntropy (γ : ℝ) (h : ℝ → ℝ) (u : Fin 4 → ℝ) : ℝ :=
  -u 0 * h (Real.log (nsPressure γ u / (u 0) ^ γ))

lemma hartenEntropy_def (γ : ℝ) (h : ℝ → ℝ) (u : Fin 4 → ℝ) :
    hartenEntropy γ h u = -u 0 * h (Real.log (nsPressure γ u / (u 0) ^ γ)) := by rfl

/-- Uniqueness of physical entropy among Harten entropies under viscous compatibility
(`main.tex:210`, citing Hughes--Franca--Mallet 1986): for any smooth `h : ℝ → ℝ` making
`hartenEntropy γ h` entropy-compatible with `nsSystem γ μ lam Pr` (`γ > 1`, `μ > 0`, `Pr > 0`),
`h` must satisfy `deriv (deriv h) = 0` everywhere, i.e., `h s = c₁ s + c₀` is affine. -/
theorem hartenEntropy_affine_of_diff_compat {γ μ lam Pr : ℝ} {h : ℝ → ℝ}
    {g : Fin 2 → (Fin 4 → ℝ) → ℝ} {A₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : 1 < γ) (hμ : 0 < μ) (hPr : 0 < Pr) (hh : ContDiff ℝ 2 h)
    (hCompat : IsEntropyCompatibleSystem (nsSystem γ μ lam Pr) (nsDomain γ)
      (hartenEntropy γ h) g A₀) :
    ∀ s : ℝ, h s = deriv h 0 * s + h 0 := by
  rw [isEntropyCompatibleSystem_def] at hCompat
  have h2_zero : ∀ s₀ : ℝ, deriv (deriv h) (s₀ + Real.log (γ - 1)) = 0 := by
    intro s₀
    let e₀ := Real.exp s₀
    have he₀ : 0 < e₀ := Real.exp_pos s₀
    let u₀ : Fin 4 → ℝ := ![1, 0, 0, e₀]
    have hu₀ : u₀ ∈ nsDomain γ := by
      refine ⟨by norm_num [u₀], ?_⟩
      simp only [nsPressure_def, u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hγ0 : 0 < γ - 1 := sub_pos.mpr hγ
      nlinarith
    have hint₀ : nsInternalEnergy u₀ = e₀ := by
      simp [nsInternalEnergy_def, u₀]
    have hsLog : ∀ x ∈ nsDomain γ,
        HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.log (nsPressure γ y / (y 0) ^ γ))
          ((nsPressure γ x)⁻¹ •
            dotCLM4 ![(γ - 1) * ((x 1 / x 0) ^ 2 + (x 2 / x 0) ^ 2) / 2,
              -(γ - 1) * (x 1 / x 0), -(γ - 1) * (x 2 / x 0), γ - 1] -
            (γ * (x 0)⁻¹) • coordProj4 0) x := by
      intro x hx
      have hxρ : 0 < x 0 := hx.1
      have hxP : 0 < nsPressure γ x := hx.2
      have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (coordProj4 0) x :=
        (coordProj4 0).hasFDerivAt
      have hlogP := (hasFDerivAt_nsPressure γ hxρ.ne').log hxP.ne'
      have hlog0 := (h0.log hxρ.ne').const_mul γ
      have hsub := hlogP.sub hlog0
      have heq : (fun y : Fin 4 → ℝ ↦ Real.log (nsPressure γ y) - γ * Real.log (y 0)) =ᶠ[𝓝 x]
          fun y ↦ Real.log (nsPressure γ y / (y 0) ^ γ) := by
        filter_upwards [(isOpen_nsDomain γ).mem_nhds hx] with y hy
        rw [Real.log_div hy.2.ne' (Real.rpow_pos_of_pos hy.1 γ).ne', Real.log_rpow hy.1 γ]
      refine (hsub.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul, coordProj4, ContinuousLinearMap.proj_apply]
      ring
    have hE_deriv : ∀ x ∈ nsDomain γ,
        fderiv ℝ (hartenEntropy γ h) x (Pi.single 3 1) =
          -deriv h (Real.log (nsPressure γ x / (x 0) ^ γ)) / nsInternalEnergy x := by
      intro x hx
      have hxρ : 0 < x 0 := hx.1
      have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (coordProj4 0) x :=
        (coordProj4 0).hasFDerivAt
      have hsx := hsLog x hx
      have hhx : HasDerivAt h (deriv h (Real.log (nsPressure γ x / (x 0) ^ γ)))
          (Real.log (nsPressure γ x / (x 0) ^ γ)) :=
        (hh.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hcomp := hhx.comp_hasFDerivAt x hsx
      have hprod := h0.neg.mul hcomp
      have heq_h :
          ((-fun y : Fin 4 → ℝ ↦ y 0) * h ∘ fun y : Fin 4 → ℝ ↦
              Real.log (nsPressure γ y / (y 0) ^ γ)) =
            hartenEntropy γ h := by
        ext y
        simp [hartenEntropy_def]
      rw [heq_h] at hprod
      rw [hprod.fderiv]
      have hPe : nsPressure γ x = (γ - 1) * x 0 * nsInternalEnergy x :=
        nsPressure_eq_internalEnergy hxρ.ne'
      have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
      have hene : nsInternalEnergy x ≠ 0 := (nsInternalEnergy_pos_of_mem hγ hx).ne'
      have h03 : (0 : Fin 4) ≠ 3 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      simp only [add_apply, neg_apply, sub_apply, smul_apply, dotCLM4_apply, dotProduct,
        Fin.sum_univ_four, coordProj4, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Pi.neg_apply, Function.comp_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h03, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h23,
        fin4_0, fin4_1, fin4_2, fin4_3]
      have hPe_inv : (nsPressure γ x)⁻¹ = ((γ - 1) * x 0 * nsInternalEnergy x)⁻¹ :=
        congrArg Inv.inv hPe
      rw [hPe_inv]
      field_simp
      ring
    have heq_grad3 : (fun x ↦ fderiv ℝ (hartenEntropy γ h) x (Pi.single 3 1)) =ᶠ[𝓝 u₀]
        fun x ↦ (-deriv h ∘ fun y : Fin 4 → ℝ ↦
          Real.log (nsPressure γ y / (y 0) ^ γ)) x / nsInternalEnergy x := by
      filter_upwards [(isOpen_nsDomain γ).mem_nhds hu₀] with x hx
      exact hE_deriv x hx
    have h0' : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (coordProj4 0) u₀ := (coordProj4 0).hasFDerivAt
    have h1' : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1) (coordProj4 1) u₀ := (coordProj4 1).hasFDerivAt
    have h2' : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2) (coordProj4 2) u₀ := (coordProj4 2).hasFDerivAt
    have h3' : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 3) (coordProj4 3) u₀ := (coordProj4 3).hasFDerivAt
    have hvx' := hasFDerivAt_fun_div h1' h0' hu₀.1.ne'
    have hvy' := hasFDerivAt_fun_div h2' h0' hu₀.1.ne'
    have hk' : HasFDerivAt (fun y : Fin 4 → ℝ ↦ ((y 1 / y 0) ^ 2 + (y 2 / y 0) ^ 2) / 2) _ u₀ :=
      (((hvx'.pow 2).add (hvy'.pow 2)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
    have he' : HasFDerivAt nsInternalEnergy _ u₀ :=
      ((hasFDerivAt_fun_div h3' h0' hu₀.1.ne').sub hk').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [nsInternalEnergy_def])
    have hd_diff : Differentiable ℝ (deriv h) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.differentiable (by norm_num)
    have hdh : HasDerivAt (deriv h) (deriv (deriv h) (Real.log (nsPressure γ u₀ / (u₀ 0) ^ γ)))
        (Real.log (nsPressure γ u₀ / (u₀ 0) ^ γ)) :=
      hd_diff.differentiableAt.hasDerivAt
    have hdiv_dh := hasFDerivAt_fun_div (hdh.comp_hasFDerivAt u₀ (hsLog u₀ hu₀)).neg he'
      (hint₀ ▸ he₀.ne')
    have hhess3 := (hdiv_dh.congr_of_eventuallyEq heq_grad3).fderiv
    have hP_u₀ : nsPressure γ u₀ = (γ - 1) * e₀ := by simp [nsPressure_def, u₀]
    have hlog_u₀ : Real.log (nsPressure γ u₀ / (u₀ 0) ^ γ) = s₀ + Real.log (γ - 1) := by
      rw [show u₀ 0 = 1 by rfl, Real.one_rpow, div_one, hP_u₀,
        Real.log_mul (sub_pos.mpr hγ).ne' he₀.ne', Real.log_exp]
      ring
    have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have hA30 : A₀ u₀ 3 0 =
        (γ * deriv (deriv h) (s₀ + Real.log (γ - 1)) -
          deriv h (s₀ + Real.log (γ - 1))) / e₀ := by
      rw [hCompat.2.2.1 u₀ hu₀ 3 0, hhess3]
      simp only [sub_apply, neg_apply, add_apply, smul_apply, dotCLM4_single, coordProj4_single,
        smul_eq_mul, fin4_0, Pi.neg_apply, Function.comp_apply]
      rw [hlog_u₀, hint₀, hP_u₀]
      simp only [show u₀ 0 = 1 by rfl, show u₀ 1 = 0 by rfl,
        show u₀ 2 = 0 by rfl, show u₀ 3 = e₀ by rfl]
      norm_num [Fin.ext_iff]
      field_simp; ring
    have hA33 : A₀ u₀ 3 3 =
        (-deriv (deriv h) (s₀ + Real.log (γ - 1)) +
          deriv h (s₀ + Real.log (γ - 1))) / e₀ ^ 2 := by
      rw [hCompat.2.2.1 u₀ hu₀ 3 3, hhess3]
      simp only [sub_apply, neg_apply, add_apply, smul_apply, dotCLM4_single, coordProj4_single,
        smul_eq_mul, fin4_3, Pi.neg_apply, Function.comp_apply]
      rw [hlog_u₀, hint₀, hP_u₀]
      simp only [show u₀ 0 = 1 by rfl, show u₀ 1 = 0 by rfl,
        show u₀ 2 = 0 by rfl, show u₀ 3 = e₀ by rfl]
      norm_num [Fin.ext_iff]
      field_simp; ring
    have hA0_inv : (A₀ u₀)⁻¹ * A₀ u₀ = 1 :=
      Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ (hCompat.2.2.2.1 u₀ hu₀).det_pos.ne')
    have hquad_nonneg : ∀ t : ℝ, 0 ≤ (A₀ u₀ 3 0 * t + A₀ u₀ 3 3) * (1 - e₀ * t) := by
      intro t
      let z : Fin 4 → ℝ := ![t, 0, 0, 1]
      let W : Fin 2 × Fin 4 → ℝ := fun ⟨i, r⟩ ↦ if i = 0 then (A₀ u₀ *ᵥ z) r else 0
      have hW := hCompat.2.2.2.2.2.2 u₀ hu₀ W
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      have hV : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A₀ u₀)⁻¹) *ᵥ W =
          fun ⟨i, r⟩ ↦ if i = 0 then z r else 0 := by
        ext ⟨i, r⟩
        rcases fin2_cases i with rfl | rfl
        · rw [one_kronecker_mulVec,
            show (fun c ↦ W (0, c)) = A₀ u₀ *ᵥ z from
              funext fun c ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            Matrix.mulVec_mulVec, hA0_inv, Matrix.one_mulVec]
          rfl
        · rw [one_kronecker_mulVec,
            show (fun c ↦ W (1, c)) = 0 from
              funext fun c ↦ ite_eq_right_iff.mpr fun h ↦ (h10.mp h).elim,
            Matrix.mulVec_zero]
          exact (ite_eq_right_iff.mpr fun h ↦ (h10.mp h).elim).symm
      have hform : dotProduct W
            ((blockDiffusionMatrix (nsSystem γ μ lam Pr) u₀ *
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (A₀ u₀)⁻¹)) *ᵥ W) =
          (γ * μ / Pr) * ((A₀ u₀ 3 0 * t + A₀ u₀ 3 3) * (1 - e₀ * t)) := by
        rw [← Matrix.mulVec_mulVec, hV]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_four, blockDiffusionMatrix_apply, nsSystem_def, nsDiff_def,
          Fin.val_zero, Fin.val_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          fin4_0, fin4_1, fin4_2, fin4_3, W, z, h10, ite_true, ite_false,
          show u₀ 0 = 1 by rfl, show u₀ 1 = 0 by rfl,
          show u₀ 2 = 0 by rfl, show u₀ 3 = e₀ by rfl]
        ring
      rw [hform] at hW
      have hk_pos : 0 < γ * μ / Pr := by
        have hγ0 : 0 < γ := by linarith
        positivity
      exact (mul_nonneg_iff_of_pos_left hk_pos).mp hW
    have hc_zero : A₀ u₀ 3 0 + A₀ u₀ 3 3 * e₀ = 0 := by
      by_contra hc
      let a := A₀ u₀ 3 0
      let b := A₀ u₀ 3 3
      let c := a + b * e₀
      let D := |a| * e₀ + 1
      let ε := c / (2 * D)
      have hD : 0 < D := by positivity
      have hne_val := hquad_nonneg (1 / e₀ + ε)
      have hdecomp : (a * (1 / e₀ + ε) + b) * (1 - e₀ * (1 / e₀ + ε)) =
          -(c ^ 2 / (4 * D ^ 2) * (2 * |a| * e₀ + 2 + a * e₀)) := by
        dsimp only [c, ε]
        field_simp [he₀.ne', hD.ne']
        ring
      have hlin : 0 < 2 * |a| * e₀ + 2 + a * e₀ := by
        have h1 : 0 ≤ (|a| + a) * e₀ := mul_nonneg (by linarith [neg_le_abs a]) he₀.le
        linarith [mul_nonneg (abs_nonneg a) he₀.le]
      have hcsq : 0 < c ^ 2 / (4 * D ^ 2) := div_pos (sq_pos_of_ne_zero hc) (by positivity)
      linarith [mul_pos hcsq hlin]
    have hsum_eq : A₀ u₀ 3 0 + A₀ u₀ 3 3 * e₀ =
        (γ - 1) * deriv (deriv h) (s₀ + Real.log (γ - 1)) / e₀ := by
      rw [hA30, hA33]
      field_simp [he₀.ne']
      ring
    rw [hsum_eq] at hc_zero
    have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    have hnum0 : (γ - 1) * deriv (deriv h) (s₀ + Real.log (γ - 1)) = 0 :=
      (div_eq_zero_iff.mp hc_zero).resolve_right he₀.ne'
    exact (mul_eq_zero.mp hnum0).resolve_left hγne
  have h2_all : ∀ s : ℝ, deriv (deriv h) s = 0 := by
    intro s
    have hs := h2_zero (s - Real.log (γ - 1))
    rwa [sub_add_cancel] at hs
  have hd_diff : Differentiable ℝ (deriv h) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hh).2.2.differentiable (by norm_num)
  have hd_const : ∀ t : ℝ, deriv h t = deriv h 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hd_diff h2_all t 0
  have hf_diff : Differentiable ℝ (fun t ↦ h t - deriv h 0 * t) :=
    (hh.differentiable (by norm_num)).sub (differentiable_id.const_mul (deriv h 0))
  have hf_deriv : ∀ t : ℝ, deriv (fun u ↦ h u - deriv h 0 * u) t = 0 := by
    intro t
    have hh_d : HasDerivAt h (deriv h t) t :=
      (hh.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hl_d : HasDerivAt (fun u : ℝ ↦ deriv h 0 * u) (deriv h 0 * 1) t :=
      (hasDerivAt_id t).const_mul (deriv h 0)
    have hsub := hh_d.fun_sub hl_d
    rw [hsub.deriv, mul_one, hd_const t, sub_self]
  intro s
  have hs := is_const_of_deriv_eq_zero hf_diff hf_deriv s 0
  simp only [mul_zero, sub_zero] at hs
  linarith

end NavierStokes2D

end Papers.arxiv_2312_16323
