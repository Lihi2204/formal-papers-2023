module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2306_00692.LinearizedSystem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Normal-Mode Dispersion Analysis and Quadratic Root Formula

Formalization of the normal-mode dispersion analysis and complex square-root formula in Section 5
of Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Normal modes, dispersion matrix, and kernel-to-PDE bridge**: complex normal modes
   `normalMode` with exact space/time derivatives and modulus growth, the $2 \times 2$ single-class
   dispersion block `stabilityClassBlock`, the car and motorcycle blocks `carStabilityBlock` and
   `motoStabilityBlock`, the $4 \times 4$ dispersion matrix `stabilityDispersionMatrix` in $(c, m)$
   block order, determinant factorization `stabilityDispersionMatrix_det_eq_mul` via
   `Matrix.det_blockDiagonal'`, nontrivial kernel equivalence, and real normal-mode solutions of
   `SatisfiesLinearizedAR`.
2. **Quadratic dispersion roots and complex square-root formula**: discriminant
   `stabilityDiscriminant` decomposed into `stabilityDiscRealPart` and `stabilityDiscImagCoeff`,
   quadratic dispersion branches `stabilityRootPlus` and `stabilityRootMinus`, characterization
   `det_stabilityClassBlock_eq_zero_iff`, principal square-root real-part identity
   `re_complexSqrt_add_im_eq` (together with signed upper/lower branches), exact real parts
   `re_stabilityRootPlus` and `re_stabilityRootMinus`, and unconditional damping
   `re_stabilityRootMinus_neg` of the minus branch.

## Main declarations

- `Papers.arxiv_2306_00692.normalMode`,
  `Papers.arxiv_2306_00692.normalMode_def`,
  `Papers.arxiv_2306_00692.hasDerivAt_normalMode_time`,
  `Papers.arxiv_2306_00692.hasDerivAt_normalMode_space`,
  `Papers.arxiv_2306_00692.norm_normalMode_eq`.
- `Papers.arxiv_2306_00692.stabilityClassBlock`,
  `Papers.arxiv_2306_00692.stabilityClassBlock_def`,
  `Papers.arxiv_2306_00692.stabilityClassBlock_zero_zero`,
  `Papers.arxiv_2306_00692.stabilityClassBlock_zero_one`,
  `Papers.arxiv_2306_00692.stabilityClassBlock_one_zero`,
  `Papers.arxiv_2306_00692.stabilityClassBlock_one_one`,
  `Papers.arxiv_2306_00692.carStabilityBlock`,
  `Papers.arxiv_2306_00692.carStabilityBlock_def`,
  `Papers.arxiv_2306_00692.motoStabilityBlock`,
  `Papers.arxiv_2306_00692.motoStabilityBlock_def`,
  `Papers.arxiv_2306_00692.stabilityDispersionMatrix`,
  `Papers.arxiv_2306_00692.stabilityDispersionMatrix_def`,
  `Papers.arxiv_2306_00692.stabilityDispersionMatrix_det_eq_mul`,
  `Papers.arxiv_2306_00692.exists_ne_zero_mulVec_stabilityDispersionMatrix_eq_zero_iff`,
  `Papers.arxiv_2306_00692.linearizedARResiduals_normalMode_re`,
  `Papers.arxiv_2306_00692.normalMode_re_satisfiesLinearizedAR_of_mulVec_eq_zero`,
  `Papers.arxiv_2306_00692.exists_nontrivial_normalMode_re_satisfiesLinearizedAR`.
- `Papers.arxiv_2306_00692.stabilityDiscRealPart`,
  `Papers.arxiv_2306_00692.stabilityDiscImagCoeff`,
  `Papers.arxiv_2306_00692.stabilityDiscriminant`,
  `Papers.arxiv_2306_00692.stabilityRootPlus`,
  `Papers.arxiv_2306_00692.stabilityRootMinus`,
  `Papers.arxiv_2306_00692.stabilityDiscriminant_eq_real_sub_im`,
  `Papers.arxiv_2306_00692.det_stabilityClassBlock_eq_zero_iff`,
  `Papers.arxiv_2306_00692.re_complexSqrt_add_im_eq`,
  `Papers.arxiv_2306_00692.complexSqrt_add_im_of_nonneg`,
  `Papers.arxiv_2306_00692.complexSqrt_sub_im_of_pos`,
  `Papers.arxiv_2306_00692.re_stabilityRootPlus`,
  `Papers.arxiv_2306_00692.re_stabilityRootMinus`,
  `Papers.arxiv_2306_00692.re_stabilityRootMinus_neg`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 5 (`\label{Stability}`, lines 612–692).

## Formalization Notes

None. (Minor notation typos in lines 652–679 of `Manu1ArXivSubmission.tex` swap $A_1, A_2$, write
$\partial p_m(\rho_{c0})/\partial \rho_m$ for $\partial p_m(\rho_{m0})/\partial \rho_m$, and omit
class subscripts on $G$ and $\psi$.)
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open Complex
open scoped Matrix

/-! ### 1. Normal-Mode Dispersion Matrix and Determinant Factorization -/

/-- Complex normal-mode perturbation $A e^{i k x + r t}$. -/
noncomputable def normalMode (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) : ℂ :=
  A * Complex.exp (Complex.I * k * x + r * t)

/-- Defining formula for `normalMode`. -/
theorem normalMode_def (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    normalMode A k r t x = A * Complex.exp (Complex.I * k * x + r * t) := rfl

/-- Exact time derivative $\partial_t (A e^{i k x + r t}) = r A e^{i k x + r t}$. -/
theorem hasDerivAt_normalMode_time (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ normalMode A k r s x) (r * normalMode A k r t x) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * k * x + r * (s : ℂ)) r t := by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa using (hof.const_mul r).const_add (Complex.I * k * x)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * k * x + r * (s : ℂ)))
      (r * Complex.exp (Complex.I * k * x + r * t)) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp (Complex.I * k * x + r * t)).scomp t harg
  simpa [normalMode_def, mul_left_comm, mul_assoc] using hexp.const_mul A

/-- Exact spatial derivative $\partial_x (A e^{i k x + r t}) = i k A e^{i k x + r t}$. -/
theorem hasDerivAt_normalMode_space (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ normalMode A k r t y) (Complex.I * k * normalMode A k r t x) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * k * (y : ℂ) + r * t) (Complex.I * k) x := by
    have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    simpa using (hof.const_mul (Complex.I * k)).add_const (r * t)
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * k * (y : ℂ) + r * t))
      (Complex.I * k * Complex.exp (Complex.I * k * x + r * t)) x := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp (Complex.I * k * x + r * t)).scomp x harg
  simpa [normalMode_def, mul_left_comm, mul_assoc] using hexp.const_mul A

/-- Exact modulus of a normal mode: $\|A e^{i k x + r t}\| = \|A\| \exp(\mathrm{Re}(r) t)$. -/
theorem norm_normalMode_eq (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    ‖normalMode A k r t x‖ = ‖A‖ * Real.exp (r.re * t) := by
  rw [normalMode_def, norm_mul, Complex.norm_exp]
  simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]

/-- Single-class $2 \times 2$ complex dispersion block at equilibrium velocity `v0`, equilibrium
density `ρ0`, pressure derivative `pDeriv`, occupancy factor `ψ`, equilibrium-velocity derivative
`veDeriv`, relaxation time `τ`, wavenumber `k`, and complex growth rate `r`. -/
noncomputable def stabilityClassBlock (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) (r : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r + v0 * Complex.I * k
    | 0, 1 => ρ0 * Complex.I * k
    | 1, 0 => (r + v0 * Complex.I * k) * pDeriv - (ψ * veDeriv / τ : ℝ)
    | 1, 1 => r + v0 * Complex.I * k + (1 / τ : ℝ)

section StabilityClassBlockAPI

variable (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) (r : ℂ)

/-- Defining formula for `stabilityClassBlock`. -/
theorem stabilityClassBlock_def :
    stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => r + v0 * Complex.I * k
        | 0, 1 => ρ0 * Complex.I * k
        | 1, 0 => (r + v0 * Complex.I * k) * pDeriv - (ψ * veDeriv / τ : ℝ)
        | 1, 1 => r + v0 * Complex.I * k + (1 / τ : ℝ) := rfl

/-- Top-left entry `(0, 0)` of `stabilityClassBlock`. -/
@[simp, grind =]
theorem stabilityClassBlock_zero_zero :
    stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r 0 0 = r + v0 * Complex.I * k := rfl

/-- Top-right entry `(0, 1)` of `stabilityClassBlock`. -/
@[simp, grind =]
theorem stabilityClassBlock_zero_one :
    stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r 0 1 = ρ0 * Complex.I * k := rfl

/-- Bottom-left entry `(1, 0)` of `stabilityClassBlock`. -/
@[simp, grind =]
theorem stabilityClassBlock_one_zero :
    stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r 1 0 =
      (r + v0 * Complex.I * k) * pDeriv - (ψ * veDeriv / τ : ℝ) := rfl

/-- Bottom-right entry `(1, 1)` of `stabilityClassBlock`. -/
@[simp, grind =]
theorem stabilityClassBlock_one_one :
    stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r 1 1 =
      r + v0 * Complex.I * k + (1 / τ : ℝ) := rfl

end StabilityClassBlockAPI

/-- Car $2 \times 2$ dispersion block $J_c$ in the two-class linearized model. -/
noncomputable def carStabilityBlock (cfg : TrafficGeometry) (vEqCar : ℝ → ℝ)
    (vEqCar' ρc0 k : ℝ) (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stabilityClassBlock (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
    (psiCar cfg) vEqCar' cfg.tauCar k r

/-- Motorcycle $2 \times 2$ dispersion block $J_m$ in the two-class linearized model. -/
noncomputable def motoStabilityBlock (cfg : TrafficGeometry) (vEqMoto : ℝ → ℝ)
    (vEqMoto' ρm0 k : ℝ) (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stabilityClassBlock (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
    (psiMoto cfg) vEqMoto' cfg.tauMoto k r

/-- Defining formula for `carStabilityBlock`. -/
theorem carStabilityBlock_def (cfg : TrafficGeometry) (vEqCar : ℝ → ℝ)
    (vEqCar' ρc0 k : ℝ) (r : ℂ) :
    carStabilityBlock cfg vEqCar vEqCar' ρc0 k r =
      stabilityClassBlock (vEqCar (psiCar cfg * ρc0)) ρc0 (carPressureDeriv cfg ρc0)
        (psiCar cfg) vEqCar' cfg.tauCar k r := rfl

/-- Defining formula for `motoStabilityBlock`. -/
theorem motoStabilityBlock_def (cfg : TrafficGeometry) (vEqMoto : ℝ → ℝ)
    (vEqMoto' ρm0 k : ℝ) (r : ℂ) :
    motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r =
      stabilityClassBlock (vEqMoto (psiMoto cfg * ρm0)) ρm0 (motoPressureDeriv cfg ρm0)
        (psiMoto cfg) vEqMoto' cfg.tauMoto k r := rfl

/-- Full $4 \times 4$ dispersion matrix $J$ in $(c, m)$ block order
$(\sigma_{\rho c}, \sigma_{vc}, \sigma_{\rho m}, \sigma_{vm})$. -/
noncomputable def stabilityDispersionMatrix (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ) (r : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let Jc := carStabilityBlock cfg vEqCar vEqCar' ρc0 k r
  let Jm := motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Jc 0 0
    | 0, 1 => Jc 0 1
    | 1, 0 => Jc 1 0
    | 1, 1 => Jc 1 1
    | 2, 2 => Jm 0 0
    | 2, 3 => Jm 0 1
    | 3, 2 => Jm 1 0
    | 3, 3 => Jm 1 1
    | _, _ => 0

/-- Defining formula for `stabilityDispersionMatrix`. -/
theorem stabilityDispersionMatrix_def (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ) (r : ℂ) :
    stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r =
      let Jc := carStabilityBlock cfg vEqCar vEqCar' ρc0 k r
      let Jm := motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Jc 0 0
        | 0, 1 => Jc 0 1
        | 1, 0 => Jc 1 0
        | 1, 1 => Jc 1 1
        | 2, 2 => Jm 0 0
        | 2, 3 => Jm 0 1
        | 3, 2 => Jm 1 0
        | 3, 3 => Jm 1 1
        | _, _ => 0 := rfl

private def sigmaFinTwoEquivFinFour : (Σ _ : Fin 2, Fin 2) ≃ Fin 4 where
  toFun
    | ⟨0, 0⟩ => 0
    | ⟨0, 1⟩ => 1
    | ⟨1, 0⟩ => 2
    | ⟨1, 1⟩ => 3
  invFun
    | 0 => ⟨0, 0⟩
    | 1 => ⟨0, 1⟩
    | 2 => ⟨1, 0⟩
    | 3 => ⟨1, 1⟩
  left_inv x := by rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv y := by fin_cases y <;> rfl

/-- Determinant factorization $\det J = \det J_c \cdot \det J_m$ for the $4 \times 4$ dispersion
matrix, proved via `Matrix.det_blockDiagonal'`. -/
theorem stabilityDispersionMatrix_det_eq_mul (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ) (r : ℂ) :
    (stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r).det =
      (carStabilityBlock cfg vEqCar vEqCar' ρc0 k r).det *
        (motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r).det := by
  let blocks : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun i ↦
    if i = 0 then carStabilityBlock cfg vEqCar vEqCar' ρc0 k r
    else motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r
  have hmat :
      stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r =
        (Matrix.blockDiagonal' blocks).reindex sigmaFinTwoEquivFinFour
          sigmaFinTwoEquivFinFour := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hmat, Matrix.det_reindex_self, Matrix.det_blockDiagonal']
  simp [Fin.prod_univ_two, blocks]

/-- A nontrivial normal-mode solution $J u = 0$ ($u \ne 0$) exists if and only if at least one of
the single-class dispersion blocks is singular ($\det J_c = 0 \lor \det J_m = 0$). -/
theorem exists_ne_zero_mulVec_stabilityDispersionMatrix_eq_zero_iff (cfg : TrafficGeometry)
    (vEqMoto vEqCar : ℝ → ℝ) (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ) (r : ℂ) :
    (∃ u : Fin 4 → ℂ, u ≠ 0 ∧
      stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r *ᵥ u = 0) ↔
      (carStabilityBlock cfg vEqCar vEqCar' ρc0 k r).det = 0 ∨
        (motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r).det = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff, stabilityDispersionMatrix_det_eq_mul, mul_eq_zero]

private lemma re_ofReal_mul (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := by
  simp [Complex.mul_re]

private lemma deriv_normalMode_re_time (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    deriv (fun s : ℝ ↦ (normalMode A k r s x).re) t =
      (r * A * Complex.exp (Complex.I * k * x + r * t)).re := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_normalMode_time A k r t x)
  simpa only [Function.comp_def, Complex.reCLM_apply, normalMode_def, mul_assoc] using h.deriv

private lemma deriv_normalMode_re_space (A : ℂ) (k : ℝ) (r : ℂ) (t x : ℝ) :
    deriv (fun y : ℝ ↦ (normalMode A k r t y).re) x =
      (Complex.I * k * A * Complex.exp (Complex.I * k * x + r * t)).re := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_normalMode_space A k r t x)
  simpa only [Function.comp_def, Complex.reCLM_apply, normalMode_def, mul_assoc] using h.deriv

/-- Exact formula expressing `linearizedARResiduals` of the real normal-mode perturbations
$(\mathrm{Re}(u_2 e^{ikx+rt}), \mathrm{Re}(u_3 e^{ikx+rt}), \mathrm{Re}(u_0 e^{ikx+rt}),
\mathrm{Re}(u_1 e^{ikx+rt}))$ in terms of the matrix-vector product $J u$. -/
theorem linearizedARResiduals_normalMode_re (cfg : TrafficGeometry) (vEqMoto vEqCar : ℝ → ℝ)
    (vEqMoto' vEqCar' ρm0 ρc0 k : ℝ) (r : ℂ) (u : Fin 4 → ℂ) (t x : ℝ) :
    let e := Complex.exp (Complex.I * k * x + r * t)
    let J := stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r
    linearizedARResiduals cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
      (fun s y ↦ (normalMode (u 2) k r s y).re)
      (fun s y ↦ (normalMode (u 3) k r s y).re)
      (fun s y ↦ (normalMode (u 0) k r s y).re)
      (fun s y ↦ (normalMode (u 1) k r s y).re) t x =
      ![((J *ᵥ u) 2 * e).re, ((J *ᵥ u) 3 * e).re,
        ((J *ᵥ u) 0 * e).re, ((J *ᵥ u) 1 * e).re] := by
  intro e J
  have hmul0 : (J *ᵥ u) 0 =
      (r + vEqCar (psiCar cfg * ρc0) * Complex.I * k) * u 0 + ρc0 * Complex.I * k * u 1 := by
    simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
      carStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply]
    ring
  have hmul1 : (J *ᵥ u) 1 =
      ((r + vEqCar (psiCar cfg * ρc0) * Complex.I * k) * carPressureDeriv cfg ρc0 -
        (psiCar cfg * vEqCar' / cfg.tauCar : ℝ)) * u 0 +
        (r + vEqCar (psiCar cfg * ρc0) * Complex.I * k + (1 / cfg.tauCar : ℝ)) * u 1 := by
    simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
      carStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply]
    ring
  have hmul2 : (J *ᵥ u) 2 =
      (r + vEqMoto (psiMoto cfg * ρm0) * Complex.I * k) * u 2 + ρm0 * Complex.I * k * u 3 := by
    simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
      motoStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply]
    ring
  have hmul3 : (J *ᵥ u) 3 =
      ((r + vEqMoto (psiMoto cfg * ρm0) * Complex.I * k) * motoPressureDeriv cfg ρm0 -
        (psiMoto cfg * vEqMoto' / cfg.tauMoto : ℝ)) * u 2 +
        (r + vEqMoto (psiMoto cfg * ρm0) * Complex.I * k + (1 / cfg.tauMoto : ℝ)) * u 3 := by
    simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, stabilityDispersionMatrix_def,
      motoStabilityBlock_def, stabilityClassBlock_def, Matrix.of_apply]
    ring
  ext i
  match i with
  | 0 =>
    rw [linearizedARResiduals_zero, deriv_normalMode_re_time, deriv_normalMode_re_space,
      deriv_normalMode_re_space]
    change _ = ((J *ᵥ u) 2 * e).re
    rw [hmul2]
    simp only [e, ← re_ofReal_mul, ← Complex.add_re]
    exact congrArg Complex.re (by ring)
  | 1 =>
    rw [linearizedARResiduals_one, deriv_normalMode_re_time, deriv_normalMode_re_space,
      deriv_normalMode_re_time, deriv_normalMode_re_space]
    change _ = ((J *ᵥ u) 3 * e).re
    rw [hmul3, normalMode_def, normalMode_def]
    simp only [e, ← re_ofReal_mul, ← Complex.sub_re, ← Complex.add_re, ← Complex.div_ofReal_re]
    refine congrArg Complex.re ?_
    push_cast
    ring
  | 2 =>
    rw [linearizedARResiduals_two, deriv_normalMode_re_time, deriv_normalMode_re_space,
      deriv_normalMode_re_space]
    change _ = ((J *ᵥ u) 0 * e).re
    rw [hmul0]
    simp only [e, ← re_ofReal_mul, ← Complex.add_re]
    exact congrArg Complex.re (by ring)
  | 3 =>
    rw [linearizedARResiduals_three, deriv_normalMode_re_time, deriv_normalMode_re_space,
      deriv_normalMode_re_time, deriv_normalMode_re_space]
    change _ = ((J *ᵥ u) 1 * e).re
    rw [hmul1, normalMode_def, normalMode_def]
    simp only [e, ← re_ofReal_mul, ← Complex.sub_re, ← Complex.add_re, ← Complex.div_ofReal_re]
    refine congrArg Complex.re ?_
    push_cast
    ring

/-- Every vector $u \in \ker J$ produces a global classical solution to `SatisfiesLinearizedAR`
via the real parts of the normal modes `normalMode (u i) k r`. -/
theorem normalMode_re_satisfiesLinearizedAR_of_mulVec_eq_zero {cfg : TrafficGeometry}
    {vEqMoto vEqCar : ℝ → ℝ} {vEqMoto' vEqCar' ρm0 ρc0 k : ℝ} {r : ℂ} {u : Fin 4 → ℂ}
    (hu : stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r *ᵥ u = 0) :
    SatisfiesLinearizedAR cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
      (fun s y ↦ (normalMode (u 2) k r s y).re)
      (fun s y ↦ (normalMode (u 3) k r s y).re)
      (fun s y ↦ (normalMode (u 0) k r s y).re)
      (fun s y ↦ (normalMode (u 1) k r s y).re) Set.univ := by
  rw [satisfiesLinearizedAR_iff]
  intro p _
  have hdt : ∀ A : ℂ, DifferentiableAt ℝ (fun s ↦ (normalMode A k r s p.2).re) p.1 := fun A ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_normalMode_time A k r p.1 p.2)).differentiableAt
  have hdx : ∀ A : ℂ, DifferentiableAt ℝ (fun y ↦ (normalMode A k r p.1 y).re) p.2 := fun A ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_normalMode_space A k r p.1 p.2)).differentiableAt
  refine ⟨hdt (u 2), hdx (u 2), hdt (u 3), hdx (u 3), hdt (u 0), hdx (u 0), hdt (u 1),
    hdx (u 1), ?_⟩
  rw [linearizedARResiduals_normalMode_re, hu]
  ext i
  fin_cases i <;> simp

/-- Whenever $\det J_c = 0 \lor \det J_m = 0$, there exists a nontrivial normal-mode kernel
vector $u \ne 0$ whose real part is nonzero at $(0, 0)$ and solves `SatisfiesLinearizedAR` globally
on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_nontrivial_normalMode_re_satisfiesLinearizedAR {cfg : TrafficGeometry}
    {vEqMoto vEqCar : ℝ → ℝ} {vEqMoto' vEqCar' ρm0 ρc0 k : ℝ} {r : ℂ}
    (hdet : (carStabilityBlock cfg vEqCar vEqCar' ρc0 k r).det = 0 ∨
      (motoStabilityBlock cfg vEqMoto vEqMoto' ρm0 k r).det = 0) :
    ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ (∃ i : Fin 4, (normalMode (u i) k r 0 0).re ≠ 0) ∧
      SatisfiesLinearizedAR cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0
        (fun s y ↦ (normalMode (u 2) k r s y).re)
        (fun s y ↦ (normalMode (u 3) k r s y).re)
        (fun s y ↦ (normalMode (u 0) k r s y).re)
        (fun s y ↦ (normalMode (u 1) k r s y).re) Set.univ := by
  obtain ⟨u, hu0, hJu⟩ :=
    (exists_ne_zero_mulVec_stabilityDispersionMatrix_eq_zero_iff
      cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r).mpr hdet
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra! hall
    exact hu0 (funext hall)
  obtain ⟨i, hi⟩ := hex
  by_cases hre : (u i).re ≠ 0
  · refine ⟨u, hu0, ⟨i, ?_⟩, normalMode_re_satisfiesLinearizedAR_of_mulVec_eq_zero hJu⟩
    simpa [normalMode_def] using hre
  · push Not at hre
    have him : (u i).im ≠ 0 := by
      intro him0
      exact hi (Complex.ext hre him0)
    let u' : Fin 4 → ℂ := (-Complex.I) • u
    have hu'0 : u' ≠ 0 := smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu0
    have hJu' : stabilityDispersionMatrix cfg vEqMoto vEqCar vEqMoto' vEqCar' ρm0 ρc0 k r *ᵥ u' =
        0 := by
      dsimp only [u']
      rw [Matrix.mulVec_smul, hJu, smul_zero]
    refine ⟨u', hu'0, ⟨i, ?_⟩, normalMode_re_satisfiesLinearizedAR_of_mulVec_eq_zero hJu'⟩
    simpa [normalMode_def, u', Complex.mul_re] using him

/-! ### 2. Quadratic Dispersion Roots and Square-Root Formula -/

/-- Real part $R = 1 - (p')^2 k^2 \rho_0^2 \tau^2$ of the quadratic dispersion discriminant. -/
def stabilityDiscRealPart (pDeriv ρ0 τ k : ℝ) : ℝ :=
  1 - pDeriv ^ 2 * k ^ 2 * ρ0 ^ 2 * τ ^ 2

/-- Imaginary-part coefficient $I = 4 \psi k \rho_0 \tau v_e' + 2 p' k \rho_0 \tau$ of the
quadratic dispersion discriminant. -/
def stabilityDiscImagCoeff (pDeriv ψ veDeriv ρ0 τ k : ℝ) : ℝ :=
  4 * ψ * k * ρ0 * τ * veDeriv + 2 * pDeriv * k * ρ0 * τ

/-- Complex dispersion discriminant $G = (p' i k \rho_0 \tau)^2 - 4 \psi i k \rho_0 \tau v_e' -
2 p' i k \rho_0 \tau + 1$. -/
noncomputable def stabilityDiscriminant (pDeriv ψ veDeriv ρ0 τ k : ℝ) : ℂ :=
  ((pDeriv : ℂ) * Complex.I * k * ρ0 * τ) ^ 2 -
    4 * ψ * Complex.I * k * ρ0 * τ * veDeriv -
    2 * pDeriv * Complex.I * k * ρ0 * τ + 1

/-- Plus branch $r_+$ of the single-class dispersion relation. -/
noncomputable def stabilityRootPlus (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) : ℂ :=
  (pDeriv * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 +
    Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)) / (2 * τ)

/-- Minus branch $r_-$ of the single-class dispersion relation. -/
noncomputable def stabilityRootMinus (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) : ℂ :=
  (pDeriv * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 -
    Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)) / (2 * τ)

section StabilityRootsAPI

variable (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ)

/-- Defining formula for `stabilityDiscRealPart`. -/
theorem stabilityDiscRealPart_def :
    stabilityDiscRealPart pDeriv ρ0 τ k = 1 - pDeriv ^ 2 * k ^ 2 * ρ0 ^ 2 * τ ^ 2 := rfl

/-- Defining formula for `stabilityDiscImagCoeff`. -/
theorem stabilityDiscImagCoeff_def :
    stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k =
      4 * ψ * k * ρ0 * τ * veDeriv + 2 * pDeriv * k * ρ0 * τ := rfl

/-- Defining formula for `stabilityDiscriminant`. -/
theorem stabilityDiscriminant_def :
    stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k =
      ((pDeriv : ℂ) * Complex.I * k * ρ0 * τ) ^ 2 -
        4 * ψ * Complex.I * k * ρ0 * τ * veDeriv -
        2 * pDeriv * Complex.I * k * ρ0 * τ + 1 := rfl

/-- Defining formula for `stabilityRootPlus`. -/
theorem stabilityRootPlus_def :
    stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k =
      (pDeriv * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 +
        Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)) / (2 * τ) := rfl

/-- Defining formula for `stabilityRootMinus`. -/
theorem stabilityRootMinus_def :
    stabilityRootMinus v0 ρ0 pDeriv ψ veDeriv τ k =
      (pDeriv * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 -
        Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)) / (2 * τ) := rfl

end StabilityRootsAPI

/-- Decomposition of the complex dispersion discriminant $G = R - i I$ into real and imaginary
parts. -/
theorem stabilityDiscriminant_eq_real_sub_im (pDeriv ψ veDeriv ρ0 τ k : ℝ) :
    stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k =
      (stabilityDiscRealPart pDeriv ρ0 τ k : ℂ) -
        (stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k : ℂ) * Complex.I := by
  rw [stabilityDiscriminant_def, stabilityDiscRealPart_def, stabilityDiscImagCoeff_def]
  push_cast
  linear_combination (pDeriv : ℂ) ^ 2 * (k : ℂ) ^ 2 * (ρ0 : ℂ) ^ 2 * (τ : ℂ) ^ 2 * Complex.I_sq

/-- Roots of $\det(\mathrm{stabilityClassBlock}\;\dots\;r) = 0$ when $\tau \ne 0$: $r$ annihilates
the $2 \times 2$ dispersion determinant if and only if $r = r_+$ or $r = r_-$. -/
theorem det_stabilityClassBlock_eq_zero_iff {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ} (hτ : τ ≠ 0)
    (r : ℂ) :
    (stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r).det = 0 ↔
      r = stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k ∨
        r = stabilityRootMinus v0 ρ0 pDeriv ψ veDeriv τ k := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have h4τ : (4 : ℂ) * (τ : ℂ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hτC)
  have h2τ : (2 : ℂ) * (τ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hτC
  let b : ℂ := pDeriv * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1
  let w : ℂ := Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)
  have hw : w ^ 2 = stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k := Complex.sq_sqrt _
  have hdet :
      (4 : ℂ) * (τ : ℂ) ^ 2 * (stabilityClassBlock v0 ρ0 pDeriv ψ veDeriv τ k r).det =
        (2 * (τ : ℂ) * r - b - w) * (2 * (τ : ℂ) * r - b + w) := by
    rw [Matrix.det_fin_two, stabilityClassBlock_zero_zero, stabilityClassBlock_zero_one,
      stabilityClassBlock_one_zero, stabilityClassBlock_one_one]
    push_cast
    have hmul :
        (4 : ℂ) * (τ : ℂ) ^ 2 *
          ((r + v0 * Complex.I * k) * (r + v0 * Complex.I * k + 1 / (τ : ℂ)) -
            ρ0 * Complex.I * k * ((r + v0 * Complex.I * k) * pDeriv -
              ψ * veDeriv / (τ : ℂ))) =
          (2 * (τ : ℂ) * r - b) ^ 2 - w ^ 2 := by
      rw [hw, stabilityDiscriminant_def]
      dsimp only [b]
      field_simp [hτC]
      ring
    rw [hmul]
    ring
  rw [← mul_eq_zero_iff_left h4τ, hdet, mul_eq_zero]
  constructor <;> rintro (h | h)
  · left; rw [stabilityRootPlus_def]; dsimp only [b, w] at h ⊢
    exact (eq_div_iff h2τ).mpr (by linear_combination h)
  · right; rw [stabilityRootMinus_def]; dsimp only [b, w] at h ⊢
    exact (eq_div_iff h2τ).mpr (by linear_combination h)
  · left; rw [h, stabilityRootPlus_def]; dsimp only [b, w]; field_simp [h2τ]; ring
  · right; rw [h, stabilityRootMinus_def]; dsimp only [b, w]; field_simp [h2τ]; ring

/-- Real part of the principal complex square root: for any real $R, y$,
$\mathrm{Re}\sqrt{R + i y} = \sqrt{\frac{1}{2}(\sqrt{R^2 + y^2} + R)}$. -/
theorem re_complexSqrt_add_im_eq (R y : ℝ) :
    (Complex.sqrt ((R : ℂ) + (y : ℂ) * Complex.I)).re =
      Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) + R) / 2) := by
  let z : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
  have hz := congrArg Complex.re (Complex.sqrt_eq_real_add_ite (a := z))
  have hre : z.re = R := by simp [z]
  have hnorm : ‖z‖ = Real.sqrt (R ^ 2 + y ^ 2) := Complex.norm_add_mul_I R y
  rw [hre, hnorm, Complex.add_re, Complex.ofReal_re] at hz
  have him0 : ((if 0 ≤ z.im then (1 : ℂ) else -1) *
      Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) - R) / 2) * Complex.I).re = 0 := by
    split_ifs <;> simp
  rw [him0, add_zero] at hz
  exact hz

/-- Principal complex square root of $R + i y$ in the upper half-plane $y \ge 0$. -/
theorem complexSqrt_add_im_of_nonneg {R y : ℝ} (hy : 0 ≤ y) :
    Complex.sqrt ((R : ℂ) + (y : ℂ) * Complex.I) =
      Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) + R) / 2) +
        Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) - R) / 2) * Complex.I := by
  let z : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
  have hre : z.re = R := by simp [z]
  have him : z.im = y := by simp [z]
  have hnorm : ‖z‖ = Real.sqrt (R ^ 2 + y ^ 2) := Complex.norm_add_mul_I R y
  rw [show (R : ℂ) + (y : ℂ) * Complex.I = z from rfl, Complex.sqrt_eq_real_add_ite, hre, him,
    hnorm]
  split_ifs
  simp

/-- Principal complex square root of $R - i y$ in the strictly lower half-plane $y > 0$. -/
theorem complexSqrt_sub_im_of_pos {R y : ℝ} (hy : 0 < y) :
    Complex.sqrt ((R : ℂ) - (y : ℂ) * Complex.I) =
      Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) + R) / 2) -
        Real.sqrt ((Real.sqrt (R ^ 2 + y ^ 2) - R) / 2) * Complex.I := by
  let z : ℂ := (R : ℂ) - (y : ℂ) * Complex.I
  have hre : z.re = R := by simp [z]
  have him : z.im = -y := by simp [z]
  have hnorm : ‖z‖ = Real.sqrt (R ^ 2 + y ^ 2) := by
    simpa [z, sub_eq_add_neg, neg_sq] using Complex.norm_add_mul_I R (-y)
  rw [show (R : ℂ) - (y : ℂ) * Complex.I = z from rfl, Complex.sqrt_eq_real_add_ite, hre, him,
    hnorm]
  split_ifs with h
  · exfalso; linarith
  · simp [sub_eq_add_neg]

private lemma re_sqrt_stabilityDiscriminant (pDeriv ψ veDeriv ρ0 τ k : ℝ) :
    (Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)).re =
      Real.sqrt ((Real.sqrt (stabilityDiscRealPart pDeriv ρ0 τ k ^ 2 +
        stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k ^ 2) +
        stabilityDiscRealPart pDeriv ρ0 τ k) / 2) := by
  rw [stabilityDiscriminant_eq_real_sub_im, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg]
  simpa [neg_sq] using
    re_complexSqrt_add_im_eq (stabilityDiscRealPart pDeriv ρ0 τ k)
      (-stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k)

/-- Exact real part of the plus dispersion root $r_+$. -/
theorem re_stabilityRootPlus (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) :
    (stabilityRootPlus v0 ρ0 pDeriv ψ veDeriv τ k).re =
      (-1 + Real.sqrt ((Real.sqrt (stabilityDiscRealPart pDeriv ρ0 τ k ^ 2 +
        stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k ^ 2) +
        stabilityDiscRealPart pDeriv ρ0 τ k) / 2)) / (2 * τ) := by
  rw [stabilityRootPlus_def]
  have hre :
      ((pDeriv : ℂ) * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 +
        Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)).re =
        -1 + (Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)).re := by
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  rw [show (2 : ℂ) * (τ : ℂ) = ((2 * τ : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, hre,
    re_sqrt_stabilityDiscriminant]

/-- Exact real part of the minus dispersion root $r_-$. -/
theorem re_stabilityRootMinus (v0 ρ0 pDeriv ψ veDeriv τ k : ℝ) :
    (stabilityRootMinus v0 ρ0 pDeriv ψ veDeriv τ k).re =
      (-1 - Real.sqrt ((Real.sqrt (stabilityDiscRealPart pDeriv ρ0 τ k ^ 2 +
        stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k ^ 2) +
        stabilityDiscRealPart pDeriv ρ0 τ k) / 2)) / (2 * τ) := by
  rw [stabilityRootMinus_def]
  have hre :
      ((pDeriv : ℂ) * Complex.I * k * ρ0 * τ - 2 * Complex.I * k * τ * v0 - 1 -
        Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)).re =
        -1 - (Complex.sqrt (stabilityDiscriminant pDeriv ψ veDeriv ρ0 τ k)).re := by
    norm_num [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  rw [show (2 : ℂ) * (τ : ℂ) = ((2 * τ : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, hre,
    re_sqrt_stabilityDiscriminant]

/-- Unconditional damping of the minus dispersion root: for every $\tau > 0$,
$\mathrm{Re}(r_-) < 0$. -/
theorem re_stabilityRootMinus_neg {v0 ρ0 pDeriv ψ veDeriv τ k : ℝ} (hτ : 0 < τ) :
    (stabilityRootMinus v0 ρ0 pDeriv ψ veDeriv τ k).re < 0 := by
  rw [re_stabilityRootMinus]
  have hsqrt : 0 ≤ Real.sqrt ((Real.sqrt (stabilityDiscRealPart pDeriv ρ0 τ k ^ 2 +
      stabilityDiscImagCoeff pDeriv ψ veDeriv ρ0 τ k ^ 2) +
      stabilityDiscRealPart pDeriv ρ0 τ k) / 2) := Real.sqrt_nonneg _
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end Papers.arxiv_2306_00692
