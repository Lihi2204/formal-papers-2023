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

public import Papers.arxiv_2312_16323.Models2D

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Compressible Euler D2Q4 Model and Bouchut Monotonicity

Formalizes Example 4 (, `main.tex:282-318`) of Wissocq and Abgrall
(`arXiv:2312.16323`), including explicit Euler flux Jacobians, eigenvalues and eigenvectors,
Bouchut monotonicity of all four `D2Q4` Maxwellian wave blocks under the sharp subcharacteristic
condition `2 max (|u| + c, |v| + c) < a`, symmetrizability and invertibility of `J_Λ - J_f`,
and joint non-vacuity on `nsDomain γ`.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Example 4 (, `main.tex:282-318`): `isValidMaxwellian_d2q4_ns`,
    `differentiableAt_nsFlux`, `differentiableAt_d2q4Maxwellian_ns`, `nsSoundSpeed_sq`,
    `eigenvectors_fluxJacobian_nsFlux_{zero,one}`, `charpoly_fluxJacobian_nsFlux_{zero,one}`,
    `spectrum_fluxJacobian_nsFlux_{zero,one}`, `posDef_nsHessian_mul_maxwellianBlock_d2q4`,
    `posDef_bouchut_d2q4_ns`, `isUnit_jVel_sub_jFlux_d2q4_ns`, `d2q4_ns_nonvacuous`.

## Formalization Notes

- Example 4 (`main.tex:317`) writes `a > 2 max[ρ(f'_1(ℙ F)), ρ(f'_2(ℙ F))]`, where the paper
  later omits absolute values around `u, v` (`main.tex:1611`); this module uses the sharp `|·|`
  spectral-radius bound (the literal bound without `|·|` is refuted in `Errata.lean`).
-/

public section

open Matrix Polynomial
open scoped Kronecker

namespace Papers.arxiv_2312_16323

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
private lemma fin4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

section EulerD2Q4

/-- For `a ≠ 0`, `d2q4Maxwellian a (nsFlux γ)` is a valid Maxwellian for the 2D Euler fluxes
`nsFlux γ`. -/
theorem isValidMaxwellian_d2q4_ns {a : ℝ} (ha : a ≠ 0) (γ : ℝ) :
    IsValidMaxwellian (d2q4Vel a) (nsFlux γ) (d2q4Maxwellian a (nsFlux γ)) :=
  isValidMaxwellian_d2q4 ha (nsFlux γ)

private noncomputable def coordProj4 (r : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) r

private noncomputable def dotCLM4 (v : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ r : Fin 4, v r • coordProj4 r

@[simp]
private lemma dotCLM4_apply (v w : Fin 4 → ℝ) : dotCLM4 v w = dotProduct v w := by
  simp [dotCLM4, coordProj4, dotProduct]

private lemma dotCLM4_single (v : Fin 4 → ℝ) (c : Fin 4) :
    dotCLM4 v (Pi.single c 1) = v c := by simp [dotCLM4_apply, dotProduct, Pi.single_apply]

private lemma hasFDerivAt_fun_div4 {f g : (Fin 4 → ℝ) → ℝ}
    {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ} {u : Fin 4 → ℝ}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hg0 : g u ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((g u)⁻¹ • f' - (f u / g u ^ 2) • g') u := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) (-(g u ^ 2)⁻¹ • g') u := by
    refine ((hasFDerivAt_inv (𝕜 := ℝ) hg0).comp u hg).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  refine ((hf.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv (f x) (g x)).symm)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; field_simp; ring

private lemma hasFDerivAt_nsPressure_u (γ : ℝ) {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (nsPressure γ)
      (dotCLM4 ![(γ - 1) * ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2,
        -(γ - 1) * (u 1 / u 0), -(γ - 1) * (u 2 / u 0), γ - 1]) u := by
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hraw := (h3.sub (hasFDerivAt_fun_div4 ((h1.pow 2).add (h2.pow 2)) (h0.const_mul 2)
    (mul_ne_zero two_ne_zero hρ))).const_mul (γ - 1)
  refine (hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [nsPressure_def])).congr_fderiv ?_
  ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, smul_apply, sub_apply, add_apply,
    Pi.add_apply, coordProj4, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, fin4_0, fin4_1, fin4_2, fin4_3]; field_simp; ring

private noncomputable def eulerJacMat0 (vx vy e γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := (vx ^ 2 + vy ^ 2) / 2; let H := γ * e + k
  Matrix.of ![![0, 1, 0, 0], ![-vx ^ 2 + (γ - 1) * k, (3 - γ) * vx, -(γ - 1) * vy, γ - 1],
    ![-vx * vy, vy, vx, 0],
    ![vx * ((γ - 1) * k - H), H - (γ - 1) * vx ^ 2, -(γ - 1) * vx * vy, γ * vx]]

private noncomputable def eulerJacMat1 (vx vy e γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k := (vx ^ 2 + vy ^ 2) / 2; let H := γ * e + k
  Matrix.of ![![0, 0, 1, 0], ![-vx * vy, vy, vx, 0],
    ![-vy ^ 2 + (γ - 1) * k, -(γ - 1) * vx, (3 - γ) * vy, γ - 1],
    ![vy * ((γ - 1) * k - H), -(γ - 1) * vx * vy, H - (γ - 1) * vy ^ 2, γ * vy]]

private noncomputable def eulerJacMat (vx vy e γ : ℝ) (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  if i = 0 then eulerJacMat0 vx vy e γ else eulerJacMat1 vx vy e γ

private lemma eulerJacMat_zero (vx vy e γ : ℝ) :
    eulerJacMat vx vy e γ 0 = eulerJacMat0 vx vy e γ := rfl

private lemma eulerJacMat_one (vx vy e γ : ℝ) :
    eulerJacMat vx vy e γ 1 = eulerJacMat1 vx vy e γ := rfl

private lemma hasFDerivAt_nsFlux_u (γ : ℝ) (i : Fin 2) {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt (nsFlux γ i)
      (ContinuousLinearMap.pi fun r : Fin 4 ↦
        dotCLM4 (eulerJacMat (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ i r)) u := by
  have h0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) (coordProj4 0) u := (coordProj4 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) (coordProj4 1) u := (coordProj4 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) (coordProj4 2) u := (coordProj4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) (coordProj4 3) u := (coordProj4 3).hasFDerivAt
  have hP := hasFDerivAt_nsPressure_u γ hρ
  have hH : γ * nsInternalEnergy u + ((u 1 / u 0) ^ 2 + (u 2 / u 0) ^ 2) / 2 =
      (u 3 + nsPressure γ u) / u 0 := by
    simp only [nsPressure_def, nsInternalEnergy_def]; field_simp; ring
  rw [hasFDerivAt_pi]; intro r
  rcases fin2_cases i with rfl | rfl <;> rcases fin4_cases r with rfl | rfl | rfl | rfl
  · refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [nsFlux_def])).congr_fderiv ?_
    ext v; simp [dotProduct, Fin.sum_univ_four, eulerJacMat_zero, eulerJacMat0, coordProj4]
  · refine (((hasFDerivAt_fun_div4 (h1.mul h1) h0 hρ).add hP).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def, sq])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_zero, eulerJacMat0,
      add_apply, sub_apply, smul_apply, Pi.mul_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply]; field_simp; ring
  · refine ((hasFDerivAt_fun_div4 (h1.mul h2) h0 hρ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def, fin4_2])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_zero, eulerJacMat0,
      sub_apply, smul_apply, add_apply, Pi.mul_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply]; field_simp; ring
  · refine (((h3.add hP).mul (hasFDerivAt_fun_div4 h1 h0 hρ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def, fin4_3])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_zero, eulerJacMat0,
      add_apply, sub_apply, smul_apply, Pi.add_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply, hH, nsPressure_def]
    field_simp; ring
  · refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [nsFlux_def])).congr_fderiv ?_
    ext v; simp [dotProduct, Fin.sum_univ_four, eulerJacMat_one, eulerJacMat1, coordProj4, fin4_2]
  · refine ((hasFDerivAt_fun_div4 (h1.mul h2) h0 hρ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_one, eulerJacMat1,
      sub_apply, smul_apply, add_apply, Pi.mul_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply]; field_simp; ring
  · refine (((hasFDerivAt_fun_div4 (h2.mul h2) h0 hρ).add hP).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def, fin4_2, sq])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_one, eulerJacMat1,
      add_apply, sub_apply, smul_apply, Pi.mul_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply]; field_simp; ring
  · refine (((h3.add hP).mul (hasFDerivAt_fun_div4 h2 h0 hρ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [nsFlux_def, fin4_3])).congr_fderiv ?_
    ext v; simp only [dotCLM4_apply, dotProduct, Fin.sum_univ_four, eulerJacMat_one, eulerJacMat1,
      add_apply, sub_apply, smul_apply, Pi.add_apply, coordProj4, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fin4_0, fin4_1, fin4_2, fin4_3, Matrix.of_apply, hH, nsPressure_def]
    field_simp; ring

/-- Differentiability of the 2D Euler flux `nsFlux γ i` on `nsDomain γ`. -/
theorem differentiableAt_nsFlux {γ : ℝ} (i : Fin 2) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    DifferentiableAt ℝ (nsFlux γ i) u :=
  (hasFDerivAt_nsFlux_u γ i (nsDomain_def γ ▸ hu).1.ne').differentiableAt

/-- Differentiability of `d2q4Maxwellian a (nsFlux γ)` on `nsDomain γ`. -/
theorem differentiableAt_d2q4Maxwellian_ns (a : ℝ) {γ : ℝ} {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    DifferentiableAt ℝ (d2q4Maxwellian a (nsFlux γ)) u :=
  differentiableAt_d2q4Maxwellian (nsFlux γ) (differentiableAt_nsFlux 0 hu)
    (differentiableAt_nsFlux 1 hu)

private lemma fluxJacobian_nsFlux_eq_eulerJacMat {γ : ℝ} (i : Fin 2) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    fluxJacobian (nsFlux γ i) u =
      eulerJacMat (u 1 / u 0) (u 2 / u 0) (nsInternalEnergy u) γ i := by
  ext r c
  rw [fluxJacobian_apply, (hasFDerivAt_nsFlux_u γ i (nsDomain_def γ ▸ hu).1.ne').fderiv,
    ContinuousLinearMap.pi_apply, dotCLM4_single]

/-- Sound speed squared identity `c² = γ (γ - 1) e` on `nsDomain γ`. -/
theorem nsSoundSpeed_sq {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    (√(γ * nsPressure γ u / u 0)) ^ 2 = γ * (γ - 1) * nsInternalEnergy u := by
  have ⟨hρpos, hPpos⟩ := nsDomain_def γ ▸ hu
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hPpos.le) hρpos.le),
    nsPressure_eq_internalEnergy hρpos.ne']
  have hρ : u 0 ≠ 0 := hρpos.ne'; field_simp

private lemma nsSoundSpeed_pos {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ) :
    0 < √(γ * nsPressure γ u / u 0) :=
  have ⟨hρpos, hPpos⟩ := nsDomain_def γ ▸ hu
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hPpos) hρpos)

private lemma eulerJacMat_eigenvectors_zero (vx vy e γ c : ℝ) (hc : c ^ 2 = γ * (γ - 1) * e) :
    let k := (vx ^ 2 + vy ^ 2) / 2; let H := γ * e + k; let J := eulerJacMat vx vy e γ 0
    J *ᵥ ![0, 0, 1, vy] = vx • ![0, 0, 1, vy] ∧ J *ᵥ ![1, vx, vy, k] = vx • ![1, vx, vy, k] ∧
      J *ᵥ ![1, vx - c, vy, H - vx * c] = (vx - c) • ![1, vx - c, vy, H - vx * c] ∧
      J *ᵥ ![1, vx + c, vy, H + vx * c] = (vx + c) • ![1, vx + c, vy, H + vx * c] := by
  intro k H J
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_zero,
          eulerJacMat0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
          fin4_3]
        ring
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_zero,
          eulerJacMat0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
          fin4_3, k]
        ring
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_zero,
        eulerJacMat0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
        fin4_3, k, H]
    · ring
    · linear_combination -hc
    · ring
    · linear_combination -vx * hc
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_zero,
        eulerJacMat0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
        fin4_3, k, H]
    · ring
    · linear_combination -hc
    · ring
    · linear_combination -vx * hc

private lemma eulerJacMat_eigenvectors_one (vx vy e γ c : ℝ) (hc : c ^ 2 = γ * (γ - 1) * e) :
    let k := (vx ^ 2 + vy ^ 2) / 2; let H := γ * e + k; let J := eulerJacMat vx vy e γ 1
    J *ᵥ ![0, 1, 0, vx] = vy • ![0, 1, 0, vx] ∧ J *ᵥ ![1, vx, vy, k] = vy • ![1, vx, vy, k] ∧
      J *ᵥ ![1, vx, vy - c, H - vy * c] = (vy - c) • ![1, vx, vy - c, H - vy * c] ∧
      J *ᵥ ![1, vx, vy + c, H + vy * c] = (vy + c) • ![1, vx, vy + c, H + vy * c] := by
  intro k H J
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_one,
          eulerJacMat1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
          fin4_3]
        ring
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_one,
          eulerJacMat1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
          fin4_3, k]
        ring
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_one,
        eulerJacMat1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
        fin4_3, k, H]
    · ring
    · ring
    · linear_combination -hc
    · linear_combination -vy * hc
  · ext r; rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, J, eulerJacMat_one,
        eulerJacMat1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, fin4_0, fin4_1, fin4_2,
        fin4_3, k, H]
    · ring
    · ring
    · linear_combination -hc
    · linear_combination -vy * hc

/-- Explicit eigenvectors of `fluxJacobian (nsFlux γ 0) u` corresponding to `{vx, vx, vx - c,
vx + c}` on `nsDomain γ`. -/
theorem eigenvectors_fluxJacobian_nsFlux_zero {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    let vx := u 1 / u 0; let vy := u 2 / u 0; let k := (vx ^ 2 + vy ^ 2) / 2
    let H := γ * nsInternalEnergy u + k; let c := √(γ * nsPressure γ u / u 0)
    let J := fluxJacobian (nsFlux γ 0) u
    J *ᵥ ![0, 0, 1, vy] = vx • ![0, 0, 1, vy] ∧ J *ᵥ ![1, vx, vy, k] = vx • ![1, vx, vy, k] ∧
      J *ᵥ ![1, vx - c, vy, H - vx * c] = (vx - c) • ![1, vx - c, vy, H - vx * c] ∧
      J *ᵥ ![1, vx + c, vy, H + vx * c] = (vx + c) • ![1, vx + c, vy, H + vx * c] := by
  rw [fluxJacobian_nsFlux_eq_eulerJacMat 0 hu]
  exact eulerJacMat_eigenvectors_zero _ _ _ γ _ (nsSoundSpeed_sq hγ hu)

/-- Explicit eigenvectors of `fluxJacobian (nsFlux γ 1) u` corresponding to `{vy, vy, vy - c,
vy + c}` on `nsDomain γ`. -/
theorem eigenvectors_fluxJacobian_nsFlux_one {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    let vx := u 1 / u 0; let vy := u 2 / u 0; let k := (vx ^ 2 + vy ^ 2) / 2
    let H := γ * nsInternalEnergy u + k; let c := √(γ * nsPressure γ u / u 0)
    let J := fluxJacobian (nsFlux γ 1) u
    J *ᵥ ![0, 1, 0, vx] = vy • ![0, 1, 0, vx] ∧ J *ᵥ ![1, vx, vy, k] = vy • ![1, vx, vy, k] ∧
      J *ᵥ ![1, vx, vy - c, H - vy * c] = (vy - c) • ![1, vx, vy - c, H - vy * c] ∧
      J *ᵥ ![1, vx, vy + c, H + vy * c] = (vy + c) • ![1, vx, vy + c, H + vy * c] := by
  rw [fluxJacobian_nsFlux_eq_eulerJacMat 1 hu]
  exact eulerJacMat_eigenvectors_one _ _ _ γ _ (nsSoundSpeed_sq hγ hu)

private lemma det_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
        M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
        M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
        M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
        M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs : ∀ i : Fin 4, ∀ j : Fin 3,
      i.succAbove j = ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 by rfl, hs, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 by rfl, fin4_2, fin4_3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma charpoly_of_eigenvectors4 {J : Matrix (Fin 4) (Fin 4) ℝ}
    {v₀ v₁ v₂ v₃ : Fin 4 → ℝ} {lam₀ lam₁ lam₂ lam₃ : ℝ}
    (h0 : J *ᵥ v₀ = lam₀ • v₀) (h1 : J *ᵥ v₁ = lam₁ • v₁)
    (h2 : J *ᵥ v₂ = lam₂ • v₂) (h3 : J *ᵥ v₃ = lam₃ • v₃)
    (hPne : (Matrix.of ![v₀, v₁, v₂, v₃]).det ≠ 0) :
    J.charpoly = (X - C lam₀) * (X - C lam₁) * (X - C lam₂) * (X - C lam₃) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.of ![v₀, v₁, v₂, v₃])ᵀ
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![lam₀, lam₁, lam₂, lam₃]
  have hJP : J * P = P * D := by
    ext r j
    have hj : (J * P) r j = (J *ᵥ fun s ↦ P s j) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hD : (P * D) r j = P r j * D j j := by simp [Matrix.mul_apply, D, Matrix.diagonal_apply]
    rw [hj, hD]; rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [P, D, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
        fin4_0, fin4_1, fin4_2, fin4_3]
    · rw [show (fun s ↦ v₀ s) = v₀ from rfl, h0]; simp [mul_comm]
    · rw [show (fun s ↦ v₁ s) = v₁ from rfl, h1]; simp [mul_comm]
    · rw [show (fun s ↦ v₂ s) = v₂ from rfl, h2]; simp [mul_comm]
    · rw [show (fun s ↦ v₃ s) = v₃ from rfl, h3]; simp [mul_comm]
  have hPdet_ne : P.det ≠ 0 := by rwa [Matrix.det_transpose]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hPdet_ne hJP, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  simp only [fin4_0, fin4_1, fin4_2, fin4_3]

/-- Characteristic polynomial of `fluxJacobian (nsFlux γ 0) u` on `nsDomain γ`. -/
theorem charpoly_fluxJacobian_nsFlux_zero {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    let vx := u 1 / u 0; let c := √(γ * nsPressure γ u / u 0)
    (fluxJacobian (nsFlux γ 0) u).charpoly =
      (X - C vx) ^ 2 * (X - C (vx - c)) * (X - C (vx + c)) := by
  intro vx c
  have hev := eigenvectors_fluxJacobian_nsFlux_zero hγ hu
  have hcpos := nsSoundSpeed_pos hγ hu; have hepos := nsInternalEnergy_pos_of_mem hγ hu
  have hγpos : 0 < γ := by linarith
  have hdet : (Matrix.of ![
      ![0, 0, 1, u 2 / u 0], ![1, vx, u 2 / u 0, (vx ^ 2 + (u 2 / u 0) ^ 2) / 2],
      ![1, vx - c, u 2 / u 0, γ * nsInternalEnergy u + (vx ^ 2 + (u 2 / u 0) ^ 2) / 2 - vx * c],
      ![1, vx + c, u 2 / u 0,
        γ * nsInternalEnergy u + (vx ^ 2 + (u 2 / u 0) ^ 2) / 2 + vx * c]]).det =
      -2 * c * γ * nsInternalEnergy u := by
    rw [det_fin_four_eq]; simp only [Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; ring
  rw [charpoly_of_eigenvectors4 hev.1 hev.2.1 hev.2.2.1 hev.2.2.2
    (by rw [hdet]; nlinarith [mul_pos (mul_pos hcpos hγpos) hepos])]
  ring

/-- Characteristic polynomial of `fluxJacobian (nsFlux γ 1) u` on `nsDomain γ`. -/
theorem charpoly_fluxJacobian_nsFlux_one {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) :
    let vy := u 2 / u 0; let c := √(γ * nsPressure γ u / u 0)
    (fluxJacobian (nsFlux γ 1) u).charpoly =
      (X - C vy) ^ 2 * (X - C (vy - c)) * (X - C (vy + c)) := by
  intro vy c
  have hev := eigenvectors_fluxJacobian_nsFlux_one hγ hu
  have hcpos := nsSoundSpeed_pos hγ hu; have hepos := nsInternalEnergy_pos_of_mem hγ hu
  have hdet : (Matrix.of ![
      ![0, 1, 0, u 1 / u 0], ![1, u 1 / u 0, vy, ((u 1 / u 0) ^ 2 + vy ^ 2) / 2],
      ![1, u 1 / u 0, vy - c, γ * nsInternalEnergy u + ((u 1 / u 0) ^ 2 + vy ^ 2) / 2 - vy * c],
      ![1, u 1 / u 0, vy + c,
        γ * nsInternalEnergy u + ((u 1 / u 0) ^ 2 + vy ^ 2) / 2 + vy * c]]).det =
      2 * c * γ * nsInternalEnergy u := by
    rw [det_fin_four_eq]; simp only [Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; ring
  rw [charpoly_of_eigenvectors4 hev.1 hev.2.1 hev.2.2.1 hev.2.2.2 (by rw [hdet]; positivity)]
  ring

private lemma spectrum_of_charpoly_euler {J : Matrix (Fin 4) (Fin 4) ℝ} {v c : ℝ}
    (hc : 0 ≤ c) (hcp : J.charpoly = (X - C v) ^ 2 * (X - C (v - c)) * (X - C (v + c)))
    (μ : ℝ) :
    (μ ∈ spectrum ℝ J ↔ μ = v ∨ μ = v - c ∨ μ = v + c) ∧
      (μ ∈ spectrum ℝ J → |μ| ≤ |v| + c) := by
  have hiff : μ ∈ spectrum ℝ J ↔ μ = v ∨ μ = v - c ∨ μ = v + c := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hcp]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero]
    tauto
  refine ⟨hiff, fun hμ ↦ ?_⟩
  rcases hiff.mp hμ with rfl | rfl | rfl
  · linarith
  · exact (abs_sub _ _).trans (by rw [abs_of_nonneg hc])
  · exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc])

/-- Real spectrum characterization and spectral radius bound for `fluxJacobian (nsFlux γ 0) u`
on `nsDomain γ`. -/
theorem spectrum_fluxJacobian_nsFlux_zero {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (μ : ℝ) :
    (μ ∈ spectrum ℝ (fluxJacobian (nsFlux γ 0) u) ↔
        μ = u 1 / u 0 ∨ μ = u 1 / u 0 - √(γ * nsPressure γ u / u 0) ∨
          μ = u 1 / u 0 + √(γ * nsPressure γ u / u 0)) ∧
      (μ ∈ spectrum ℝ (fluxJacobian (nsFlux γ 0) u) →
        |μ| ≤ |u 1 / u 0| + √(γ * nsPressure γ u / u 0)) :=
  spectrum_of_charpoly_euler (Real.sqrt_nonneg _) (charpoly_fluxJacobian_nsFlux_zero hγ hu) μ

/-- Real spectrum characterization and spectral radius bound for `fluxJacobian (nsFlux γ 1) u`
on `nsDomain γ`. -/
theorem spectrum_fluxJacobian_nsFlux_one {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (μ : ℝ) :
    (μ ∈ spectrum ℝ (fluxJacobian (nsFlux γ 1) u) ↔
        μ = u 2 / u 0 ∨ μ = u 2 / u 0 - √(γ * nsPressure γ u / u 0) ∨
          μ = u 2 / u 0 + √(γ * nsPressure γ u / u 0)) ∧
      (μ ∈ spectrum ℝ (fluxJacobian (nsFlux γ 1) u) →
        |μ| ≤ |u 2 / u 0| + √(γ * nsPressure γ u / u 0)) :=
  spectrum_of_charpoly_euler (Real.sqrt_nonneg _) (charpoly_fluxJacobian_nsFlux_one hγ hu) μ

private lemma nsHessianInv_quadForm_decomp {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (y : Fin 4 → ℝ) :
    let ρ := u 0; let vx := u 1 / ρ; let vy := u 2 / ρ; let e := nsInternalEnergy u
    let s := y 0 + vx * y 1 + vy * y 2 + (u 3 / ρ) * y 3
    let q₁ := y 1 + vx * y 3; let q₂ := y 2 + vy * y 3; let A := s + (γ - 1) * e * y 3
    y ⬝ᵥ (nsHessianInv γ u *ᵥ y) =
      (ρ / (γ * (γ - 1))) * A ^ 2 + (ρ / γ) * (s - e * y 3) ^ 2 +
        ρ * e * q₁ ^ 2 + ρ * e * q₂ ^ 2 := by
  have hρ : u 0 ≠ 0 := (nsDomain_def γ ▸ hu).1.ne'
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, nsHessianInv_def,
    nsInternalEnergy_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    fin4_0, fin4_1, fin4_2, fin4_3]
  field_simp; ring

private lemma eulerJac_mul_nsHessianInv_quadForm {γ : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (y : Fin 4 → ℝ) :
    let ρ := u 0; let vx := u 1 / ρ; let vy := u 2 / ρ; let e := nsInternalEnergy u
    let s := y 0 + vx * y 1 + vy * y 2 + (u 3 / ρ) * y 3
    let q₁ := y 1 + vx * y 3; let q₂ := y 2 + vy * y 3; let A := s + (γ - 1) * e * y 3
    y ⬝ᵥ ((fluxJacobian (nsFlux γ 0) u * nsHessianInv γ u) *ᵥ y) =
        vx * (y ⬝ᵥ (nsHessianInv γ u *ᵥ y)) + 2 * ρ * e * q₁ * A ∧
      y ⬝ᵥ ((fluxJacobian (nsFlux γ 1) u * nsHessianInv γ u) *ᵥ y) =
        vy * (y ⬝ᵥ (nsHessianInv γ u *ᵥ y)) + 2 * ρ * e * q₂ * A := by
  have hρ : u 0 ≠ 0 := (nsDomain_def γ ▸ hu).1.ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [fluxJacobian_nsFlux_eq_eulerJacMat 0 hu, fluxJacobian_nsFlux_eq_eulerJacMat 1 hu]
  constructor
  · simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four, eulerJacMat_zero,
      eulerJacMat0, nsHessianInv_def, nsInternalEnergy_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; field_simp; ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four, eulerJacMat_one,
      eulerJacMat1, nsHessianInv_def, nsInternalEnergy_def, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, fin4_0, fin4_1, fin4_2, fin4_3]; field_simp; ring

private lemma posDef_nsHessian_d2q4_block_aux {γ a : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ) (ha : 0 < a) (i : Fin 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hBound : 2 * (|(if i = 0 then u 1 / u 0 else u 2 / u 0)| +
      √(γ * nsPressure γ u / u 0)) < a) :
    (nsHessian γ u * ((1 / 4 : ℝ) • 1 + (σ / (2 * a)) • fluxJacobian (nsFlux γ i) u)).PosDef := by
  have hA₀Pos := posDef_nsHessian hγ hu; have hA₀InvPos := posDef_nsHessianInv hγ hu
  have hA₀Sym : (nsHessian γ u).IsSymm := hA₀Pos.isHermitian.isSymm
  have hSym : (nsHessian γ u *
      ((1 / 4 : ℝ) • 1 + (σ / (2 * a)) • fluxJacobian (nsFlux γ i) u)).IsSymm := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    exact (hA₀Sym.smul _).add ((nsHessian_mul_fluxJacobian_isSymm i hu).smul _)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSym.eq)
    fun w hw ↦ ?_
  let y : Fin 4 → ℝ := nsHessian γ u *ᵥ w
  have hw_eq : w = nsHessianInv γ u *ᵥ y := by
    have hLR : nsHessianInv γ u * nsHessian γ u = 1 :=
      (nsHessianInv_eq_inv hγ hu) ▸ Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hA₀Pos.det_pos.ne')
    dsimp only [y]; rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hw (by rw [hw_eq, hy0, Matrix.mulVec_zero])
  have hQ0_pos : 0 < y ⬝ᵥ (nsHessianInv γ u *ᵥ y) := by
    simpa using hA₀InvPos.dotProduct_mulVec_pos hy_ne
  have hQuad1 : w ⬝ᵥ (nsHessian γ u *ᵥ w) = y ⬝ᵥ (nsHessianInv γ u *ᵥ y) := by
    have h1 : w ⬝ᵥ (nsHessian γ u *ᵥ w) = y ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← hA₀Sym.eq, Matrix.vecMul_transpose, dotProduct_comm]
    rw [h1, ← hw_eq]
  have hQuad2 : w ⬝ᵥ ((nsHessian γ u * fluxJacobian (nsFlux γ i) u) *ᵥ w) =
      y ⬝ᵥ ((fluxJacobian (nsFlux γ i) u * nsHessianInv γ u) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hA₀Sym.eq, Matrix.vecMul_transpose]
    change y ⬝ᵥ (fluxJacobian (nsFlux γ i) u *ᵥ w) = _
    rw [hw_eq, Matrix.mulVec_mulVec]
  have hRewrite : star w ⬝ᵥ ((nsHessian γ u * ((1 / 4 : ℝ) • 1 +
      (σ / (2 * a)) • fluxJacobian (nsFlux γ i) u)) *ᵥ w) =
      (1 / (2 * a)) * ((a / 2) * (y ⬝ᵥ (nsHessianInv γ u *ᵥ y)) +
        σ * (y ⬝ᵥ ((fluxJacobian (nsFlux γ i) u * nsHessianInv γ u) *ᵥ y))) := by
    simp only [star_trivial, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hQuad1, hQuad2]
    field_simp [ha.ne']; ring
  rw [hRewrite]; refine mul_pos (by positivity) ?_
  set c := √(γ * nsPressure γ u / u 0)
  have hc_pos : 0 < c := nsSoundSpeed_pos hγ hu
  have hc_sq : c ^ 2 = γ * (γ - 1) * nsInternalEnergy u := nsSoundSpeed_sq hγ hu
  have hDecomp := nsHessianInv_quadForm_decomp hγ hu y
  have hJacQ := eulerJac_mul_nsHessianInv_quadForm hγ hu y
  set Q₀ := y ⬝ᵥ (nsHessianInv γ u *ᵥ y)
  set vi := if i = 0 then u 1 / u 0 else u 2 / u 0
  set qi := if i = 0 then y 1 + (u 1 / u 0) * y 3 else y 2 + (u 2 / u 0) * y 3
  set s := y 0 + (u 1 / u 0) * y 1 + (u 2 / u 0) * y 2 + (u 3 / u 0) * y 3
  set A := s + (γ - 1) * nsInternalEnergy u * y 3
  have hJac_eq : y ⬝ᵥ ((fluxJacobian (nsFlux γ i) u * nsHessianInv γ u) *ᵥ y) =
      vi * Q₀ + 2 * u 0 * nsInternalEnergy u * qi * A := by
    rcases fin2_cases i with rfl | rfl
    · simpa [vi, qi, s, A, Q₀] using hJacQ.1
    · simpa [vi, qi, s, A, Q₀] using hJacQ.2
  have ⟨hρ, _⟩ := nsDomain_def γ ▸ hu
  have he : 0 < nsInternalEnergy u := nsInternalEnergy_pos_of_mem hγ hu
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hQ₀_ge : (u 0 / (γ * (γ - 1))) * A ^ 2 + u 0 * nsInternalEnergy u * qi ^ 2 ≤ Q₀ := by
    have ht1 : 0 ≤ (u 0 / γ) * (s - nsInternalEnergy u * y 3) ^ 2 := by positivity
    have ht2 : 0 ≤ u 0 * nsInternalEnergy u * (y 1 + (u 1 / u 0) * y 3) ^ 2 := by positivity
    have ht3 : 0 ≤ u 0 * nsInternalEnergy u * (y 2 + (u 2 / u 0) * y 3) ^ 2 := by positivity
    rw [hDecomp]
    rcases fin2_cases i with rfl | rfl
    · simp only [↓reduceIte, qi]; linarith only [ht1, ht3]
    · simp only [one_ne_zero, ↓reduceIte, qi]; linarith only [ht1, ht2]
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCauchy : 0 ≤ c * Q₀ + σ * (2 * u 0 * nsInternalEnergy u * qi * A) := by
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hSoS : c * ((u 0 / (γ * (γ - 1))) * A ^ 2 + u 0 * nsInternalEnergy u * qi ^ 2) +
        σ * (2 * u 0 * nsInternalEnergy u * qi * A) =
        (u 0 / (γ * (γ - 1) * c)) *
          (c * A + σ * γ * (γ - 1) * nsInternalEnergy u * qi) ^ 2 := by
      have hid : c * ((u 0 / (γ * (γ - 1))) * A ^ 2 + u 0 * nsInternalEnergy u * qi ^ 2) +
          σ * (2 * u 0 * nsInternalEnergy u * qi * A) -
          (u 0 / (γ * (γ - 1) * c)) *
            (c * A + σ * γ * (γ - 1) * nsInternalEnergy u * qi) ^ 2 =
          (u 0 * nsInternalEnergy u * qi ^ 2 / c) *
            (c ^ 2 - σ ^ 2 * γ * (γ - 1) * nsInternalEnergy u) := by
        field_simp [hγ0.ne', hγ1.ne', hc_pos.ne']; ring
      rw [hσ_sq, one_mul, hc_sq, sub_self, mul_zero] at hid; linarith only [hid]
    have hnonneg : 0 ≤ (u 0 / (γ * (γ - 1) * c)) *
        (c * A + σ * γ * (γ - 1) * nsInternalEnergy u * qi) ^ 2 := by positivity
    have hcQ := mul_le_mul_of_nonneg_left hQ₀_ge hc_pos.le
    linarith only [hSoS, hnonneg, hcQ]
  have hVelAbs : 0 ≤ (|vi| + σ * vi) * Q₀ :=
    mul_nonneg (by rcases hσ with rfl | rfl <;> linarith only [neg_le_abs vi, le_abs_self vi])
      hQ0_pos.le
  have hMargin : 0 < (a / 2 - (|vi| + c)) * Q₀ := mul_pos (by linarith only [hBound]) hQ0_pos
  rw [hJac_eq]; linarith only [hCauchy, hVelAbs, hMargin]

/-- Bouchut monotonicity for the 2D Euler `D2Q4` model: under the sharp subcharacteristic condition
`2 * max (|u 1 / u 0| + c) (|u 2 / u 0| + c) < a` with `c = √(γ * P / ρ)`, every wave block
`nsHessian γ u * maxwellianBlock (d2q4Maxwellian a (nsFlux γ)) u l` is symmetric positive
definite on `nsDomain γ`. -/
theorem posDef_nsHessian_mul_maxwellianBlock_d2q4 {γ a : ℝ} (hγ : 1 < γ)
    {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ)
    (ha : 2 * max (|u 1 / u 0| + √(γ * nsPressure γ u / u 0))
      (|u 2 / u 0| + √(γ * nsPressure γ u / u 0)) < a) (l : Fin 4) :
    (nsHessian γ u * maxwellianBlock (d2q4Maxwellian a (nsFlux γ)) u l).PosDef := by
  have ha_pos : 0 < a := lt_of_le_of_lt
    (mul_nonneg two_pos.le (le_trans (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (le_max_left _ _))) ha
  have hb0 : 2 * (|(if (0 : Fin 2) = 0 then u 1 / u 0 else u 2 / u 0)| +
      √(γ * nsPressure γ u / u 0)) < a := by
    simpa using lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) two_pos.le) ha
  have hb1 : 2 * (|(if (1 : Fin 2) = 0 then u 1 / u 0 else u 2 / u 0)| +
      √(γ * nsPressure γ u / u 0)) < a := by
    simpa using lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le) ha
  rw [maxwellianBlock_d2q4 (differentiableAt_nsFlux 0 hu) (differentiableAt_nsFlux 1 hu) l]
  rcases fin4_cases l with rfl | rfl | rfl | rfl
  · simpa [sub_eq_add_neg, neg_div, neg_smul] using
      posDef_nsHessian_d2q4_block_aux hγ hu ha_pos 0 (-1) (Or.inr rfl) hb0
  · exact posDef_nsHessian_d2q4_block_aux hγ hu ha_pos 0 1 (Or.inl rfl) hb0
  · simpa [sub_eq_add_neg, neg_div, neg_smul] using
      posDef_nsHessian_d2q4_block_aux hγ hu ha_pos 1 (-1) (Or.inr rfl) hb1
  · exact posDef_nsHessian_d2q4_block_aux hγ hu ha_pos 1 1 (Or.inl rfl) hb1

/-- Bouchut symmetrizability of `(I₂ ⊗ A₀)(J_Λ - J_f)` for the 2D compressible Euler `D2Q4`
model on `nsDomain γ` under the sharp subcharacteristic condition. -/
theorem posDef_bouchut_d2q4_ns {γ a : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ} (hu : u ∈ nsDomain γ)
    (ha : 2 * max (|u 1 / u 0| + √(γ * nsPressure γ u / u 0))
      (|u 2 / u 0| + √(γ * nsPressure γ u / u 0)) < a) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ nsHessian γ u *
      (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a (nsFlux γ)) u -
        jFluxMatrix (nsFlux γ) u)).PosDef := by
  have ha_ne : a ≠ 0 := (lt_of_le_of_lt
    (mul_nonneg two_pos.le (le_trans (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (le_max_left _ _))) ha).ne'
  exact bouchut_posDef (fun i ↦ nsHessian_mul_fluxJacobian_isSymm i hu)
    (isValidMaxwellian_d2q4_ns ha_ne γ) (differentiableAt_d2q4Maxwellian_ns a hu)
    (fun i ↦ differentiableAt_nsFlux i hu) (posDef_nsHessian hγ hu)
    (posDef_nsHessian_mul_maxwellianBlock_d2q4 hγ hu ha)
    (linearIndependent_d2q4_reducedRows ha_ne 4)

/-- Invertibility of `J_Λ - J_f` for the 2D compressible Euler `D2Q4` model on `nsDomain γ`
under the sharp subcharacteristic condition. -/
theorem isUnit_jVel_sub_jFlux_d2q4_ns {γ a : ℝ} (hγ : 1 < γ) {u : Fin 4 → ℝ}
    (hu : u ∈ nsDomain γ)
    (ha : 2 * max (|u 1 / u 0| + √(γ * nsPressure γ u / u 0))
      (|u 2 / u 0| + √(γ * nsPressure γ u / u 0)) < a) :
    IsUnit (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a (nsFlux γ)) u -
      jFluxMatrix (nsFlux γ) u) := by
  have ha_ne : a ≠ 0 := (lt_of_le_of_lt
    (mul_nonneg two_pos.le (le_trans (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (le_max_left _ _))) ha).ne'
  exact bouchut_isUnit (fun i ↦ nsHessian_mul_fluxJacobian_isSymm i hu)
    (isValidMaxwellian_d2q4_ns ha_ne γ) (differentiableAt_d2q4Maxwellian_ns a hu)
    (fun i ↦ differentiableAt_nsFlux i hu) (posDef_nsHessian hγ hu)
    (posDef_nsHessian_mul_maxwellianBlock_d2q4 hγ hu ha)
    (linearIndependent_d2q4_reducedRows ha_ne 4)

/-- Joint non-vacuity witness for the 2D Euler `D2Q4` model at `u = ![1, 1, 0, 3]`, `γ = 7 / 5`,
and `a = 10`. -/
theorem d2q4_ns_nonvacuous :
    let γ : ℝ := 7 / 5; let u : Fin 4 → ℝ := ![1, 1, 0, 3]; let a : ℝ := 10
    1 < γ ∧ u ∈ nsDomain γ ∧
      2 * max (|u 1 / u 0| + √(γ * nsPressure γ u / u 0))
        (|u 2 / u 0| + √(γ * nsPressure γ u / u 0)) < a ∧
      IsValidMaxwellian (d2q4Vel a) (nsFlux γ) (d2q4Maxwellian a (nsFlux γ)) ∧
      (∀ l : Fin 4,
        (nsHessian γ u * maxwellianBlock (d2q4Maxwellian a (nsFlux γ)) u l).PosDef) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ nsHessian γ u *
        (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a (nsFlux γ)) u -
          jFluxMatrix (nsFlux γ) u)).PosDef ∧
      IsUnit (jVelMatrix (d2q4Vel a) (d2q4Maxwellian a (nsFlux γ)) u -
        jFluxMatrix (nsFlux γ) u) := by
  intro γ u a
  have hγ : 1 < γ := by norm_num [γ]
  have hu : u ∈ nsDomain γ := by
    rw [nsDomain_def]; refine ⟨by norm_num [u], ?_⟩; norm_num [nsPressure_def, u, γ]
  have hc_lt : √(γ * nsPressure γ u / u 0) < 2 := by
    have hP : nsPressure γ u = 1 := by norm_num [nsPressure_def, u, γ]
    rw [hP, show u 0 = 1 by rfl]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [γ])
  have ha : 2 * max (|u 1 / u 0| + √(γ * nsPressure γ u / u 0))
      (|u 2 / u 0| + √(γ * nsPressure γ u / u 0)) < a := by
    rw [show |u 1 / u 0| = 1 by norm_num [u], show |u 2 / u 0| = 0 by norm_num [u]]
    have hmax : max (1 + √(γ * nsPressure γ u / u 0))
        (0 + √(γ * nsPressure γ u / u 0)) < 3 := max_lt (by linarith) (by linarith)
    linarith [show a = 10 by rfl]
  exact ⟨hγ, hu, ha, isValidMaxwellian_d2q4_ns (by norm_num [a]) γ,
    posDef_nsHessian_mul_maxwellianBlock_d2q4 hγ hu ha,
    posDef_bouchut_d2q4_ns hγ hu ha, isUnit_jVel_sub_jFlux_d2q4_ns hγ hu ha⟩

end EulerD2Q4

end Papers.arxiv_2312_16323
