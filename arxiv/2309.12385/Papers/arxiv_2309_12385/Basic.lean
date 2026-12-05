module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.Defs
public import PaperLib.Optimization.Control.BoxControl
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Co-Infection and Optimal Control Definitions (`Fin 8`, `Fin 3 → ℝ`)

Eight-compartment HIV/ZIKV co-infection vector field, invariant region, disease-free equilibrium,
next-generation matrices, basic reproduction number `R₀`, normalized sensitivity index, Jacobian
matrix, subsystem reduction identities, and three-intervention Pontryagin optimal control
definitions on `EuclideanSpace ℝ (Fin 8)`.

## Main declarations

* **HIV/ZIKV co-infection model (`Fin 8`)**: `coinfField`, `coinfHumanPop`, `coinfMosquitoPop`,
  `coinfKappa1`, `coinfKappa2`, `coinfKappa3`, `coinfKappa4`, `coinfOmega`, `coinfDFE`,
  `coinfFMatrix`, `coinfVMatrix`, `coinfR0`, `sensitivityIndex`, `coinfJacobian`,
  `coinfField_reduces_to_hivField`, `coinfField_reduces_to_zikvField`.
* **Optimal control problem (`Fin 8`, `Fin 3 → ℝ`)**: `ocpField`, `ocpControlSet`,
  `IsAdmissibleControl`, `IsOCPSolution`, `ocpLagrangian`, `ocpCost`, `ocpHamiltonian`,
  `ocpAdjointRHS`, `ocpControlUnclamped`, `ocpControlFormula`, `ocpControlPrinted`,
  `ocpField_zero_control`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Full co-infection ODE system `\label{model1}` (`Template3.tex:261-282`) and
  `\label{sec-coinfection}`:
  `\label{kappas}`,
  `\label{jacobian}` (`Template3.tex:700-844`).
* Optimal control formulation `\label{sec-optimal-control}`: `\label{model_ocp}`, and
  Appendix A.8 (`Template3.tex:849-930`, `Template3.tex:1481-1505`).

## Formalization Notes

* `\label{model_ocp}` (`Template3.tex:877`) includes a fixed terminal state `X(T) = X_f` alongside
  `X(0) = X₀`, conflicting with the free-terminal existence (`Template3.tex:907`) and adjoint
  transversality `p(T) = 0` (`Template3.tex:919, 1498`); `IsOCPSolution` formalizes the
  initial-value system (`X 0 = X₀`), and `OptimalControlWellPosed.lean` proves mosquito-sum
  conservation (`isOCPSolution_mosquito_sum_eq_div`) and terminal unreachability
  (`exists_ocp_terminal_state_unreachable`).
* In `\label{Prop-OCP-2}` (`Template3.tex:920-926`) and Appendix A.8 (`Template3.tex:1486-1503`),
  the printed control formula omits clamping onto `[0, η_i^max]` and omits the factor `ω₁` on
  `(p₄ - p₃) * I_h * β_m * I_m` in `η₁*`; `ocpControlFormula` and `ocpAdjointRHS` record the
  exact Hamiltonian minimization and adjoint equations while `ocpControlPrinted` records the
  printed formula for formal refutation.
-/

public section

namespace Papers.arxiv_2309_12385

open Matrix MeasureTheory Set

/-! ### 1. Full HIV/ZIKV Co-Infection Model Definitions (`Fin 8`) -/

/-- Autonomous vector field of the full eight-compartment HIV/ZIKV co-infection ODE system
`(S, I_z, I_h, I_{hz}, A, R, S_m, I_m)` on `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def coinfField (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    Λ - (β_m * x 7 + β_z * x 1 + β_h * x 2) * x 0 - μ * x 0,
    (β_m * x 7 + β_z * x 1) * x 0 - ω₂ * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1,
    β_h * x 2 * x 0 - ω₁ * (β_m * x 7 + β_z * x 1) * x 2 - (σ₁ + μ) * x 2,
    ω₁ * (β_m * x 7 + β_z * x 1) * x 2 + ω₂ * β_h * x 2 * x 1 -
      ε * δ_z * x 3 - (σ₂ + μ_hz + μ) * x 3,
    σ₁ * x 2 + σ₂ * x 3 - (μ_h + μ) * x 4,
    δ_z * x 1 + ε * δ_z * x 3 - μ * x 5,
    Λ_m - α_m * (x 1 + x 3) * x 6 - μ_m * x 6,
    α_m * (x 1 + x 3) * x 6 - μ_m * x 7]

theorem coinfField_def (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x =
      WithLp.toLp 2 ![
        Λ - (β_m * x 7 + β_z * x 1 + β_h * x 2) * x 0 - μ * x 0,
        (β_m * x 7 + β_z * x 1) * x 0 - ω₂ * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1,
        β_h * x 2 * x 0 - ω₁ * (β_m * x 7 + β_z * x 1) * x 2 - (σ₁ + μ) * x 2,
        ω₁ * (β_m * x 7 + β_z * x 1) * x 2 + ω₂ * β_h * x 2 * x 1 -
          ε * δ_z * x 3 - (σ₂ + μ_hz + μ) * x 3,
        σ₁ * x 2 + σ₂ * x 3 - (μ_h + μ) * x 4,
        δ_z * x 1 + ε * δ_z * x 3 - μ * x 5,
        Λ_m - α_m * (x 1 + x 3) * x 6 - μ_m * x 6,
        α_m * (x 1 + x 3) * x 6 - μ_m * x 7] := by rfl

@[simp] theorem coinfField_apply_zero
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 0 =
      Λ - (β_m * x 7 + β_z * x 1 + β_h * x 2) * x 0 - μ * x 0 := by rfl

@[simp] theorem coinfField_apply_one
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 1 =
      (β_m * x 7 + β_z * x 1) * x 0 - ω₂ * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1 := by rfl

@[simp] theorem coinfField_apply_two
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 2 =
      β_h * x 2 * x 0 - ω₁ * (β_m * x 7 + β_z * x 1) * x 2 - (σ₁ + μ) * x 2 := by rfl

@[simp] theorem coinfField_apply_three
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 3 =
      ω₁ * (β_m * x 7 + β_z * x 1) * x 2 + ω₂ * β_h * x 2 * x 1 -
        ε * δ_z * x 3 - (σ₂ + μ_hz + μ) * x 3 := by rfl

@[simp] theorem coinfField_apply_four
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 4 =
      σ₁ * x 2 + σ₂ * x 3 - (μ_h + μ) * x 4 := by rfl

@[simp] theorem coinfField_apply_five
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 5 =
      δ_z * x 1 + ε * δ_z * x 3 - μ * x 5 := by rfl

@[simp] theorem coinfField_apply_six
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 6 =
      Λ_m - α_m * (x 1 + x 3) * x 6 - μ_m * x 6 := by rfl

@[simp] theorem coinfField_apply_seven
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 7 =
      α_m * (x 1 + x 3) * x 6 - μ_m * x 7 := by rfl

/-- Total human population `N = S + I_z + I_h + I_{hz} + A + R` in the co-infection model. -/
def coinfHumanPop (x : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5

@[simp] theorem coinfHumanPop_apply (x : EuclideanSpace ℝ (Fin 8)) :
    coinfHumanPop x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by rfl

/-- Total mosquito population `N_m = S_m + I_m` in the co-infection model. -/
def coinfMosquitoPop (x : EuclideanSpace ℝ (Fin 8)) : ℝ := x 6 + x 7

@[simp] theorem coinfMosquitoPop_apply (x : EuclideanSpace ℝ (Fin 8)) :
    coinfMosquitoPop x = x 6 + x 7 := by rfl

/-- Outflow rate `κ₁ = μ_z + δ_z + μ` of ZIKV-only infected humans. -/
def coinfKappa1 (μ μ_z δ_z : ℝ) : ℝ := μ_z + δ_z + μ

/-- Outflow rate `κ₂ = σ₁ + μ` of HIV-only infected humans. -/
def coinfKappa2 (σ₁ μ : ℝ) : ℝ := σ₁ + μ

/-- Outflow rate `κ₃ = σ₂ + μ_{hz} + μ` of co-infected humans. -/
def coinfKappa3 (σ₂ μ μ_hz : ℝ) : ℝ := σ₂ + μ_hz + μ

/-- Outflow rate `κ₄ = μ_h + μ` of AIDS-infected humans. -/
def coinfKappa4 (μ μ_h : ℝ) : ℝ := μ_h + μ

@[simp] theorem coinfKappa1_apply (μ μ_z δ_z : ℝ) :
    coinfKappa1 μ μ_z δ_z = μ_z + δ_z + μ := by rfl
@[simp] theorem coinfKappa2_apply (σ₁ μ : ℝ) : coinfKappa2 σ₁ μ = σ₁ + μ := by rfl
@[simp] theorem coinfKappa3_apply (σ₂ μ μ_hz : ℝ) :
    coinfKappa3 σ₂ μ μ_hz = σ₂ + μ_hz + μ := by rfl
@[simp] theorem coinfKappa4_apply (μ μ_h : ℝ) : coinfKappa4 μ μ_h = μ_h + μ := by rfl

/-- Biological region of interest `Ω` for the eight-compartment HIV/ZIKV co-infection model. -/
def coinfOmega (Λ μ Λ_m μ_m : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x ∈ ODE.nonnegOrthant (Fin 8) |
    coinfHumanPop x ≤ Λ / μ ∧ coinfMosquitoPop x ≤ Λ_m / μ_m}

theorem coinfOmega_def (Λ μ Λ_m μ_m : ℝ) :
    coinfOmega Λ μ Λ_m μ_m = {x ∈ ODE.nonnegOrthant (Fin 8) |
      coinfHumanPop x ≤ Λ / μ ∧ coinfMosquitoPop x ≤ Λ_m / μ_m} := by rfl

@[simp] theorem mem_coinfOmega_iff {Λ μ Λ_m μ_m : ℝ} {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ coinfOmega Λ μ Λ_m μ_m ↔
      (∀ i : Fin 8, 0 ≤ x i) ∧
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 ≤ Λ / μ ∧ x 6 + x 7 ≤ Λ_m / μ_m := by
  simp [coinfOmega, ODE.mem_nonnegOrthant_iff]

/-- Disease-free equilibrium `E₀ = (Λ / μ, 0, 0, 0, 0, 0, Λ_m / μ_m, 0)` of the co-infection
model. -/
noncomputable def coinfDFE (Λ μ Λ_m μ_m : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![Λ / μ, 0, 0, 0, 0, 0, Λ_m / μ_m, 0]

theorem coinfDFE_def (Λ μ Λ_m μ_m : ℝ) :
    coinfDFE Λ μ Λ_m μ_m = WithLp.toLp 2 ![Λ / μ, 0, 0, 0, 0, 0, Λ_m / μ_m, 0] := by rfl

@[simp] theorem coinfDFE_apply_zero (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 0 = Λ / μ := by rfl
@[simp] theorem coinfDFE_apply_one (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 1 = 0 := by rfl
@[simp] theorem coinfDFE_apply_two (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 2 = 0 := by rfl
@[simp] theorem coinfDFE_apply_three (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 3 = 0 := by rfl
@[simp] theorem coinfDFE_apply_four (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 4 = 0 := by rfl
@[simp] theorem coinfDFE_apply_five (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 5 = 0 := by rfl
@[simp] theorem coinfDFE_apply_six (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 6 = Λ_m / μ_m := by rfl
@[simp] theorem coinfDFE_apply_seven (Λ μ Λ_m μ_m : ℝ) : coinfDFE Λ μ Λ_m μ_m 7 = 0 := by rfl

/-- Five-by-five next-generation transmission matrix `F` of the co-infection model across
infected compartments `(I_z, I_h, I_{hz}, A, I_m)` (`Template3.tex:728-737`). -/
noncomputable def coinfFMatrix (Λ β_m β_z β_h μ Λ_m α_m μ_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![β_z * (Λ / μ), 0, 0, 0, β_m * (Λ / μ)],
    ![0, β_h * (Λ / μ), 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![α_m * (Λ_m / μ_m), 0, α_m * (Λ_m / μ_m), 0, 0]]

theorem coinfFMatrix_def (Λ β_m β_z β_h μ Λ_m α_m μ_m : ℝ) :
    coinfFMatrix Λ β_m β_z β_h μ Λ_m α_m μ_m = Matrix.of ![
      ![β_z * (Λ / μ), 0, 0, 0, β_m * (Λ / μ)],
      ![0, β_h * (Λ / μ), 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![α_m * (Λ_m / μ_m), 0, α_m * (Λ_m / μ_m), 0, 0]] := by rfl

/-- Five-by-five next-generation transition matrix `V` of the co-infection model across
infected compartments `(I_z, I_h, I_{hz}, A, I_m)` (`Template3.tex:738-745`). -/
def coinfVMatrix (σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![coinfKappa1 μ μ_z δ_z, 0, 0, 0, 0],
    ![0, coinfKappa2 σ₁ μ, 0, 0, 0],
    ![0, 0, ε * δ_z + coinfKappa3 σ₂ μ μ_hz, 0, 0],
    ![0, 0, 0, coinfKappa4 μ μ_h, 0],
    ![0, 0, 0, 0, μ_m]]

theorem coinfVMatrix_def (σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m : ℝ) :
    coinfVMatrix σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ε μ_m = Matrix.of ![
      ![coinfKappa1 μ μ_z δ_z, 0, 0, 0, 0],
      ![0, coinfKappa2 σ₁ μ, 0, 0, 0],
      ![0, 0, ε * δ_z + coinfKappa3 σ₂ μ μ_hz, 0, 0],
      ![0, 0, 0, coinfKappa4 μ μ_h, 0],
      ![0, 0, 0, 0, μ_m]] := by rfl

/-- Basic reproduction number `R₀ = max(R_h, R_z)` of the full HIV/ZIKV co-infection model. -/
noncomputable def coinfR0 (Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  max (hivRh Λ β_h σ₁ μ) (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)

theorem coinfR0_def (Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    coinfR0 Λ β_m β_z β_h σ₁ μ μ_z δ_z Λ_m α_m μ_m =
      max (hivRh Λ β_h σ₁ μ) (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by rfl

/-- Normalized forward sensitivity index `Γ_p^X = (∂X / ∂p) * (p / X)` of a scalar quantity
`X : ℝ → ℝ` at parameter value `p`. -/
noncomputable def sensitivityIndex (X : ℝ → ℝ) (p : ℝ) : ℝ :=
  deriv X p * (p / X p)

theorem sensitivityIndex_def (X : ℝ → ℝ) (p : ℝ) :
    sensitivityIndex X p = deriv X p * (p / X p) := by rfl

/-- Eight-by-eight Jacobian matrix `J(E)` of the full HIV/ZIKV co-infection system at state `x` in
the canonical `(S, I_z, I_h, I_{hz}, A, R, S_m, I_m)` ordering. -/
def coinfJacobian (β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) : Matrix (Fin 8) (Fin 8) ℝ :=
  let κ₁ := μ_z + δ_z + μ
  let κ₂ := σ₁ + μ
  let κ₃ := σ₂ + μ_hz + μ
  let κ₄ := μ_h + μ
  Matrix.of ![
    ![-(β_m * x 7 + β_z * x 1 + β_h * x 2 + μ), -β_z * x 0, -β_h * x 0, 0, 0, 0, 0, -β_m * x 0],
    ![β_m * x 7 + β_z * x 1, β_z * x 0 - ω₂ * β_h * x 2 - κ₁, -ω₂ * β_h * x 1, 0, 0, 0, 0,
      β_m * x 0],
    ![β_h * x 2, -ω₁ * β_z * x 2, β_h * x 0 - ω₁ * (β_m * x 7 + β_z * x 1) - κ₂, 0, 0, 0, 0,
      -ω₁ * β_m * x 2],
    ![0, ω₁ * β_z * x 2 + ω₂ * β_h * x 2,
      ω₁ * (β_m * x 7 + β_z * x 1) + ω₂ * β_h * x 1, -(ε * δ_z + κ₃), 0, 0, 0, ω₁ * β_m * x 2],
    ![0, 0, σ₁, σ₂, -κ₄, 0, 0, 0],
    ![0, δ_z, 0, ε * δ_z, 0, -μ, 0, 0],
    ![0, -α_m * x 6, 0, -α_m * x 6, 0, 0, -(α_m * (x 1 + x 3) + μ_m), 0],
    ![0, α_m * x 6, 0, α_m * x 6, 0, 0, α_m * (x 1 + x 3), -μ_m]]

theorem coinfJacobian_def (β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    coinfJacobian β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m x =
      let κ₁ := μ_z + δ_z + μ
      let κ₂ := σ₁ + μ
      let κ₃ := σ₂ + μ_hz + μ
      let κ₄ := μ_h + μ
      Matrix.of ![
        ![-(β_m * x 7 + β_z * x 1 + β_h * x 2 + μ), -β_z * x 0, -β_h * x 0, 0, 0, 0, 0,
          -β_m * x 0],
        ![β_m * x 7 + β_z * x 1, β_z * x 0 - ω₂ * β_h * x 2 - κ₁, -ω₂ * β_h * x 1, 0, 0, 0, 0,
          β_m * x 0],
        ![β_h * x 2, -ω₁ * β_z * x 2, β_h * x 0 - ω₁ * (β_m * x 7 + β_z * x 1) - κ₂, 0, 0, 0, 0,
          -ω₁ * β_m * x 2],
        ![0, ω₁ * β_z * x 2 + ω₂ * β_h * x 2,
          ω₁ * (β_m * x 7 + β_z * x 1) + ω₂ * β_h * x 1, -(ε * δ_z + κ₃), 0, 0, 0, ω₁ * β_m * x 2],
        ![0, 0, σ₁, σ₂, -κ₄, 0, 0, 0],
        ![0, δ_z, 0, ε * δ_z, 0, -μ, 0, 0],
        ![0, -α_m * x 6, 0, -α_m * x 6, 0, 0, -(α_m * (x 1 + x 3) + μ_m), 0],
        ![0, α_m * x 6, 0, α_m * x 6, 0, 0, α_m * (x 1 + x 3), -μ_m]] := by rfl

/-! ### 2. Optimal Control Problem Definitions (`Fin 8`, `Fin 3 → ℝ`) -/

/-- Controlled eight-compartment HIV/ZIKV vector field under personal mosquito protection `η 0`,
antiretroviral therapy `η 1`, and condom use `η 2`. -/
noncomputable def ocpField (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    Λ - ((1 - η 0) * β_m * x 7 + (1 - η 2) * (β_z * x 1 + β_h * x 2)) * x 0 - μ * x 0,
    ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 0 -
      ω₂ * (1 - η 2) * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1,
    (1 - η 2) * β_h * x 2 * x 0 -
      ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 -
      ((1 - η 1) * σ₁ + μ) * x 2,
    ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 +
      ω₂ * (1 - η 2) * β_h * x 2 * x 1 - ε * δ_z * x 3 - ((1 - η 1) * σ₂ + μ_hz + μ) * x 3,
    (1 - η 1) * σ₁ * x 2 + (1 - η 1) * σ₂ * x 3 - (μ_h + μ) * x 4,
    δ_z * x 1 + ε * δ_z * x 3 - μ * x 5,
    Λ_m - (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 6,
    (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 7]

theorem ocpField_def (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η =
      WithLp.toLp 2 ![
        Λ - ((1 - η 0) * β_m * x 7 + (1 - η 2) * (β_z * x 1 + β_h * x 2)) * x 0 - μ * x 0,
        ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 0 -
          ω₂ * (1 - η 2) * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1,
        (1 - η 2) * β_h * x 2 * x 0 -
          ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 -
          ((1 - η 1) * σ₁ + μ) * x 2,
        ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 +
          ω₂ * (1 - η 2) * β_h * x 2 * x 1 - ε * δ_z * x 3 - ((1 - η 1) * σ₂ + μ_hz + μ) * x 3,
        (1 - η 1) * σ₁ * x 2 + (1 - η 1) * σ₂ * x 3 - (μ_h + μ) * x 4,
        δ_z * x 1 + ε * δ_z * x 3 - μ * x 5,
        Λ_m - (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 6,
        (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 7] := by rfl

@[simp] theorem ocpField_apply_zero
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 0 =
      Λ - ((1 - η 0) * β_m * x 7 + (1 - η 2) * (β_z * x 1 + β_h * x 2)) * x 0 - μ * x 0 := by rfl

@[simp] theorem ocpField_apply_one
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 1 =
      ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 0 -
        ω₂ * (1 - η 2) * β_h * x 1 * x 2 - (μ_z + δ_z + μ) * x 1 := by rfl

@[simp] theorem ocpField_apply_two
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 2 =
      (1 - η 2) * β_h * x 2 * x 0 -
        ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 -
        ((1 - η 1) * σ₁ + μ) * x 2 := by rfl

@[simp] theorem ocpField_apply_three
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 3 =
      ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) * x 2 +
        ω₂ * (1 - η 2) * β_h * x 2 * x 1 - ε * δ_z * x 3 -
        ((1 - η 1) * σ₂ + μ_hz + μ) * x 3 := by rfl

@[simp] theorem ocpField_apply_four
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 4 =
      (1 - η 1) * σ₁ * x 2 + (1 - η 1) * σ₂ * x 3 - (μ_h + μ) * x 4 := by rfl

@[simp] theorem ocpField_apply_five
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 5 =
      δ_z * x 1 + ε * δ_z * x 3 - μ * x 5 := by rfl

@[simp] theorem ocpField_apply_six
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 6 =
      Λ_m - (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 6 := by rfl

@[simp] theorem ocpField_apply_seven
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η 7 =
      (1 - η 0) * α_m * (x 1 + x 3) * x 6 - μ_m * x 7 := by rfl

/-- Pointwise box `[0, η₁_max] × [0, η₂_max] × [0, η₃_max]` of control values
(`Template3.tex:887`). -/
def ocpControlSet (η₁_max η₂_max η₃_max : ℝ) : Set (Fin 3 → ℝ) :=
  {u | u 0 ∈ Icc 0 η₁_max ∧ u 1 ∈ Icc 0 η₂_max ∧ u 2 ∈ Icc 0 η₃_max}

theorem ocpControlSet_def (η₁_max η₂_max η₃_max : ℝ) :
    ocpControlSet η₁_max η₂_max η₃_max =
      {u | u 0 ∈ Icc 0 η₁_max ∧ u 1 ∈ Icc 0 η₂_max ∧ u 2 ∈ Icc 0 η₃_max} := by rfl

@[simp] theorem mem_ocpControlSet_iff {η₁_max η₂_max η₃_max : ℝ} {u : Fin 3 → ℝ} :
    u ∈ ocpControlSet η₁_max η₂_max η₃_max ↔
      u 0 ∈ Icc 0 η₁_max ∧ u 1 ∈ Icc 0 η₂_max ∧ u 2 ∈ Icc 0 η₃_max := by rfl

/-- Admissible Lebesgue-measurable control functions `η ∈ A` on `[0, T]` taking values in
`[0, η₁_max] × [0, η₂_max] × [0, η₃_max]` (`Template3.tex:886-889`). -/
def IsAdmissibleControl (T η₁_max η₂_max η₃_max : ℝ) (η : ℝ → Fin 3 → ℝ) : Prop :=
  AEStronglyMeasurable η (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, η t ∈ ocpControlSet η₁_max η₂_max η₃_max

theorem isAdmissibleControl_def (T η₁_max η₂_max η₃_max : ℝ) (η : ℝ → Fin 3 → ℝ) :
    IsAdmissibleControl T η₁_max η₂_max η₃_max η =
      (AEStronglyMeasurable η (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, η t ∈ ocpControlSet η₁_max η₂_max η₃_max) := by rfl

@[simp] theorem isAdmissibleControl_iff {T η₁_max η₂_max η₃_max : ℝ} {η : ℝ → Fin 3 → ℝ} :
    IsAdmissibleControl T η₁_max η₂_max η₃_max η ↔
      AEStronglyMeasurable η (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, η t ∈ ocpControlSet η₁_max η₂_max η₃_max := by rfl

/-- Carathéodory absolutely continuous state trajectory `X` on `[0, T]` solving the controlled
co-infection ODE system `\label{model_ocp}` from initial condition `X 0 = X₀` (the free-terminal
formulation matching `\label{Prop_existence_OCP}` and `\label{Prop-OCP-2}`; fixed `X(T) = X_f` at
`Template3.tex:877` is refuted in `exists_ocp_terminal_state_unreachable`). -/
def IsOCPSolution (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (η : ℝ → Fin 3 → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
    ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
      ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s)

theorem isOCPSolution_def (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (η : ℝ → Fin 3 → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X =
      (AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
        ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
          ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s)) := by
  rfl

@[simp] theorem isOCPSolution_iff
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T : ℝ}
    {X₀ : EuclideanSpace ℝ (Fin 8)} {η : ℝ → Fin 3 → ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} :
    IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X ↔
      AbsolutelyContinuousOnInterval X 0 T ∧ X 0 = X₀ ∧
        ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t,
          ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (X s) (η s) := by
  rfl

/-- Hybrid linear-quadratic running cost Lagrangian `L` of the optimal control problem. -/
noncomputable def ocpLagrangian (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) : ℝ :=
  c₁ * x 1 + c₂ * x 2 + c₃ * x 3 + c₄ * x 7 + c₅ * x 4 +
    d₁ * (η 0) ^ 2 / 2 + d₂ * (η 1) ^ 2 / 2 + d₃ * (η 2) ^ 2 / 2

theorem ocpLagrangian_def (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x η =
      c₁ * x 1 + c₂ * x 2 + c₃ * x 3 + c₄ * x 7 + c₅ * x 4 +
        d₁ * (η 0) ^ 2 / 2 + d₂ * (η 1) ^ 2 / 2 + d₃ * (η 2) ^ 2 / 2 := by rfl

/-- Objective cost functional `J(X, η) = ∫₀^T L(X(t), η(t)) dt`. -/
noncomputable def ocpCost (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 8)) (η : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X t) (η t)

theorem ocpCost_def (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 8)) (η : ℝ → Fin 3 → ℝ) :
    ocpCost c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ T X η =
      ∫ t in (0 : ℝ)..T, ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X t) (η t) := by rfl

/-- Pontryagin Hamiltonian `H(X, p, η) = L(X, η) + ⟨p, ocpField(X, η)⟩`,
instantiating `Dynamics.pontryaginHamiltonian`. -/
noncomputable def ocpHamiltonian
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ y u ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m y u)
    (fun _ y u ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ y u) 0 x p η

theorem ocpHamiltonian_def
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpHamiltonian Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x p η =
      ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ x η +
        inner ℝ p (ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η) := by
  simp [ocpHamiltonian, Dynamics.pontryaginHamiltonian_apply]

/-- Exact costate right-hand side `-∇_X H(X, p, η)` for `dp_i / dt = -∂H / ∂X_i` (`i = 1, ..., 8`,
`Template3.tex:915` and Appendix A.8 with exact partial derivatives). -/
noncomputable def ocpAdjointRHS
    (β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m c₁ c₂ c₃ c₄ c₅ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![
    p 0 * ((1 - η 0) * β_m * x 7 + (1 - η 2) * (β_z * x 1 + β_h * x 2) + μ) -
      p 1 * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) -
      p 2 * ((1 - η 2) * β_h * x 2),
    -c₁ + p 0 * (1 - η 2) * β_z * x 0 -
      p 1 * ((1 - η 2) * β_z * x 0 - ω₂ * (1 - η 2) * β_h * x 2 - (μ_z + δ_z + μ)) +
      p 2 * ω₁ * (1 - η 2) * β_z * x 2 -
      p 3 * (ω₁ * (1 - η 2) * β_z * x 2 + ω₂ * (1 - η 2) * β_h * x 2) -
      p 5 * δ_z + p 6 * (1 - η 0) * α_m * x 6 - p 7 * (1 - η 0) * α_m * x 6,
    -c₂ + p 0 * (1 - η 2) * β_h * x 0 + p 1 * ω₂ * (1 - η 2) * β_h * x 1 -
      p 2 * ((1 - η 2) * β_h * x 0 -
        ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) - (1 - η 1) * σ₁ - μ) -
      p 3 * (ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) +
        ω₂ * (1 - η 2) * β_h * x 1) -
      p 4 * (1 - η 1) * σ₁,
    -c₃ + p 3 * (ε * δ_z + (1 - η 1) * σ₂ + μ_hz + μ) - p 4 * (1 - η 1) * σ₂ -
      p 5 * ε * δ_z + p 6 * (1 - η 0) * α_m * x 6 - p 7 * (1 - η 0) * α_m * x 6,
    -c₅ + p 4 * (μ_h + μ),
    p 5 * μ,
    p 6 * ((1 - η 0) * α_m * (x 1 + x 3) + μ_m) -
      p 7 * (1 - η 0) * α_m * (x 1 + x 3),
    -c₄ + p 0 * (1 - η 0) * β_m * x 0 - p 1 * (1 - η 0) * β_m * x 0 +
      p 2 * ω₁ * (1 - η 0) * β_m * x 2 - p 3 * ω₁ * (1 - η 0) * β_m * x 2 + p 7 * μ_m]

theorem ocpAdjointRHS_def
    (β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m c₁ c₂ c₃ c₄ c₅ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpAdjointRHS β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε α_m μ_m
      c₁ c₂ c₃ c₄ c₅ x p η =
      WithLp.toLp 2 ![
        p 0 * ((1 - η 0) * β_m * x 7 + (1 - η 2) * (β_z * x 1 + β_h * x 2) + μ) -
          p 1 * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) -
          p 2 * ((1 - η 2) * β_h * x 2),
        -c₁ + p 0 * (1 - η 2) * β_z * x 0 -
          p 1 * ((1 - η 2) * β_z * x 0 - ω₂ * (1 - η 2) * β_h * x 2 - (μ_z + δ_z + μ)) +
          p 2 * ω₁ * (1 - η 2) * β_z * x 2 -
          p 3 * (ω₁ * (1 - η 2) * β_z * x 2 + ω₂ * (1 - η 2) * β_h * x 2) -
          p 5 * δ_z + p 6 * (1 - η 0) * α_m * x 6 - p 7 * (1 - η 0) * α_m * x 6,
        -c₂ + p 0 * (1 - η 2) * β_h * x 0 + p 1 * ω₂ * (1 - η 2) * β_h * x 1 -
          p 2 * ((1 - η 2) * β_h * x 0 -
            ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) - (1 - η 1) * σ₁ - μ) -
          p 3 * (ω₁ * ((1 - η 0) * β_m * x 7 + (1 - η 2) * β_z * x 1) +
            ω₂ * (1 - η 2) * β_h * x 1) -
          p 4 * (1 - η 1) * σ₁,
        -c₃ + p 3 * (ε * δ_z + (1 - η 1) * σ₂ + μ_hz + μ) - p 4 * (1 - η 1) * σ₂ -
          p 5 * ε * δ_z + p 6 * (1 - η 0) * α_m * x 6 - p 7 * (1 - η 0) * α_m * x 6,
        -c₅ + p 4 * (μ_h + μ),
        p 5 * μ,
        p 6 * ((1 - η 0) * α_m * (x 1 + x 3) + μ_m) -
          p 7 * (1 - η 0) * α_m * (x 1 + x 3),
        -c₄ + p 0 * (1 - η 0) * β_m * x 0 - p 1 * (1 - η 0) * β_m * x 0 +
          p 2 * ω₁ * (1 - η 0) * β_m * x 2 - p 3 * ω₁ * (1 - η 0) * β_m * x 2 +
          p 7 * μ_m] := by rfl

/-- Unconstrained stationary control values `(η̃₁, η̃₂, η̃₃)` solving `∂H / ∂η_i = 0`, including the
exact factor `ω₁` on `(p 3 - p 2) * x 2 * β_m * x 7` in `η̃₁`. -/
noncomputable def ocpControlUnclamped (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ :=
  ![(((p 1 - p 0) * x 0 + (p 3 - p 2) * ω₁ * x 2) * β_m * x 7 +
      (p 7 - p 6) * α_m * (x 1 + x 3) * x 6) / d₁,
    ((p 4 - p 2) * σ₁ * x 2 + (p 4 - p 3) * σ₂ * x 3) / d₂,
    ((p 1 - p 0) * β_z * x 1 * x 0 + (p 2 - p 0) * β_h * x 2 * x 0 +
      (p 3 - p 2) * ω₁ * β_z * x 1 * x 2 + (p 3 - p 1) * ω₂ * β_h * x 1 * x 2) / d₃]

theorem ocpControlUnclamped_def (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p =
      ![(((p 1 - p 0) * x 0 + (p 3 - p 2) * ω₁ * x 2) * β_m * x 7 +
          (p 7 - p 6) * α_m * (x 1 + x 3) * x 6) / d₁,
        ((p 4 - p 2) * σ₁ * x 2 + (p 4 - p 3) * σ₂ * x 3) / d₂,
        ((p 1 - p 0) * β_z * x 1 * x 0 + (p 2 - p 0) * β_h * x 2 * x 0 +
          (p 3 - p 2) * ω₁ * β_z * x 1 * x 2 +
          (p 3 - p 1) * ω₂ * β_h * x 1 * x 2) / d₃] := by rfl

@[simp] theorem ocpControlUnclamped_apply_zero (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0 =
      (((p 1 - p 0) * x 0 + (p 3 - p 2) * ω₁ * x 2) * β_m * x 7 +
        (p 7 - p 6) * α_m * (x 1 + x 3) * x 6) / d₁ := by rfl

@[simp] theorem ocpControlUnclamped_apply_one (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1 =
      ((p 4 - p 2) * σ₁ * x 2 + (p 4 - p 3) * σ₂ * x 3) / d₂ := by rfl

@[simp] theorem ocpControlUnclamped_apply_two (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2 =
      ((p 1 - p 0) * β_z * x 1 * x 0 + (p 2 - p 0) * β_h * x 2 * x 0 +
        (p 3 - p 2) * ω₁ * β_z * x 1 * x 2 +
        (p 3 - p 1) * ω₂ * β_h * x 1 * x 2) / d₃ := by rfl

/-- Box-projected Pontryagin optimal control law `η_i* = min(η_i^max, max(0, η̃_i))` minimizing
`ocpHamiltonian` over `ocpControlSet η₁_max η₂_max η₃_max` (repaired `\label{asser1-3}`). -/
noncomputable def ocpControlFormula
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ :=
  let ηTilde := ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p
  ![min η₁_max (max 0 (ηTilde 0)),
    min η₂_max (max 0 (ηTilde 1)),
    min η₃_max (max 0 (ηTilde 2))]

theorem ocpControlFormula_def
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p =
      let ηTilde := ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p
      ![min η₁_max (max 0 (ηTilde 0)),
        min η₂_max (max 0 (ηTilde 1)),
        min η₃_max (max 0 (ηTilde 2))] := by rfl

@[simp] theorem ocpControlFormula_apply_zero
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p 0 =
      min η₁_max (max 0
        (ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 0)) := by rfl

@[simp] theorem ocpControlFormula_apply_one
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p 1 =
      min η₂_max (max 0
        (ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 1)) := by rfl

@[simp] theorem ocpControlFormula_apply_two
    (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlFormula β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ η₁_max η₂_max η₃_max x p 2 =
      min η₃_max (max 0
        (ocpControlUnclamped β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p 2)) := by rfl

/-- Printed unclamped control formula in `\label{asser1-3}` (`Template3.tex:920-926`), which omits
projection onto `[0, η_i^max]` and omits `ω₁` in the first component. -/
noncomputable def ocpControlPrinted (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) : Fin 3 → ℝ :=
  ![(((p 1 - p 0) * x 0 + (p 3 - p 2) * x 2) * β_m * x 7 +
      (p 7 - p 6) * α_m * (x 1 + x 3) * x 6) / d₁,
    ((p 4 - p 2) * σ₁ * x 2 + (p 4 - p 3) * σ₂ * x 3) / d₂,
    ((p 1 - p 0) * β_z * x 1 * x 0 + (p 2 - p 0) * β_h * x 2 * x 0 +
      (p 3 - p 2) * ω₁ * β_z * x 1 * x 2 + (p 3 - p 1) * ω₂ * β_h * x 1 * x 2) / d₃]

theorem ocpControlPrinted_def (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 8)) :
    ocpControlPrinted β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m d₁ d₂ d₃ x p =
      ![(((p 1 - p 0) * x 0 + (p 3 - p 2) * x 2) * β_m * x 7 +
          (p 7 - p 6) * α_m * (x 1 + x 3) * x 6) / d₁,
        ((p 4 - p 2) * σ₁ * x 2 + (p 4 - p 3) * σ₂ * x 3) / d₂,
        ((p 1 - p 0) * β_z * x 1 * x 0 + (p 2 - p 0) * β_h * x 2 * x 0 +
          (p 3 - p 2) * ω₁ * β_z * x 1 * x 2 +
          (p 3 - p 1) * ω₂ * β_h * x 1 * x 2) / d₃] := by rfl

/-! ### 3. Subsystem Reduction Identities -/

/-- Setting `I_z = I_{hz} = R = S_m = I_m = 0` in the eight-compartment co-infection system
reduces its `(S, I_h, A)` coordinates identically to `hivField` (`Template3.tex:299-314`). -/
theorem coinfField_reduces_to_hivField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let x : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![y 0, 0, y 1, 0, y 2, 0, 0, 0]
    let v := coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x
    WithLp.toLp 2 ![v 0, v 2, v 4] = hivField Λ β_h σ₁ μ μ_h y := by
  ext i
  fin_cases i <;> simp [coinfField_def]

/-- Setting `I_h = I_{hz} = A = 0` in the eight-compartment co-infection system reduces its
`(S, I_z, R, S_m, I_m)` coordinates identically to `zikvField` (`Template3.tex:422-440`). -/
theorem coinfField_reduces_to_zikvField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (y : EuclideanSpace ℝ (Fin 5)) :
    let x : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![y 0, y 1, 0, 0, 0, y 2, y 3, y 4]
    let v := coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x
    WithLp.toLp 2 ![v 0, v 1, v 5, v 6, v 7] =
      zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m y := by
  ext i
  fin_cases i <;> simp [coinfField_def]

/-- Setting `η = 0` in the controlled co-infection vector field `ocpField` recovers the
uncontrolled vector field `coinfField` (`Template3.tex:861-875`). -/
@[simp] theorem ocpField_zero_control
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x 0 =
      coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x := by
  rw [ocpField_def, coinfField_def]
  ext i
  fin_cases i <;> dsimp <;> ring

end Papers.arxiv_2309_12385
