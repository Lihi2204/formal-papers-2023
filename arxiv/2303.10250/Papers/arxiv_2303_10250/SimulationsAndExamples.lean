module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy,
"Discrete-Time High Order Tuner With A Time-Varying Learning Rate", arXiv:2303.10250,
https://arxiv.org/abs/2303.10250. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_10250.GainBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Simulation Plant, Excitation Signals, and Comparison to RLS With Forgetting

This module formalizes the benchmark systems, excitation signals, recursive least squares with
forgetting factor (RLS-FF), and hyperparameter admissibility checks from Section 5 of
`arXiv:2303.10250`:

1. **Benchmark discrete-time linear plant (`\eqref{eq:21}`) and excitation signals
   (`\eqref{eq:22}`)**: `simPlantA`, `simPlantB`, `simPlantStep`, `peInputSignal`, and
   `weakInputSignal`.
2. **Recursive least squares with forgetting factor (`\eqref{eq:rls_p}`–`\eqref{eq:rls_v}`)**:
   `rlsCovarianceStep`, `rlsCovarianceHist`, `rlsParamStep`, `rlsParamTrajectory`,
   `rlsCovarianceStep_posDef`, `inv_rlsCovarianceStep_eq`, and
   `inv_rlsCovarianceStep_eq_inv_gainMatrixStep_limit`, proving the exact rank-one inverse
   covariance identity `P_k⁻¹ = \bar{\lambda} P_{k-1}⁻¹ + \phi_k \phi_kᵀ` and showing how
   `\bar{\lambda} = \lambda⁻¹` matches the forgetting rate in `\eqref{eq:5}`.
3. **Hyperparameter verification for Section 5.1**: `simSectionFiveOne_admissible_hyperparams`,
   verifying that the simulation parameters `(\lambda, \kappa, \beta, \eta) = (1.01, 0.7, 0.6, 3.6)`
   satisfy every inequality of `IsAdmissibleHyperparams`.

## Main declarations

* `Papers.arxiv_2303_10250.simPlantA`, `Papers.arxiv_2303_10250.simPlantB`,
  `Papers.arxiv_2303_10250.simPlantStep`, `Papers.arxiv_2303_10250.peInputSignal`,
  `Papers.arxiv_2303_10250.weakInputSignal`.
* `Papers.arxiv_2303_10250.rlsCovarianceStep`, `Papers.arxiv_2303_10250.rlsCovarianceHist`,
  `Papers.arxiv_2303_10250.rlsParamStep`, `Papers.arxiv_2303_10250.rlsParamTrajectory`,
  `Papers.arxiv_2303_10250.rlsCovarianceStep_posDef`,
  `Papers.arxiv_2303_10250.inv_rlsCovarianceStep_eq`,
  `Papers.arxiv_2303_10250.inv_rlsCovarianceStep_eq_inv_gainMatrixStep_limit`.
* `Papers.arxiv_2303_10250.simSectionFiveOne_admissible_hyperparams`.

## Source correspondence

`main.tex` (compiled lines 420–498):
* `\eqref{eq:21}` (lines 423–426): `simPlantA`, `simPlantB`, `simPlantStep`.
* `\eqref{eq:22}` (lines 431–434) and weakening input (lines 472–475): `peInputSignal`,
  `weakInputSignal`.
* `\eqref{eq:rls_p}`, `\eqref{eq:rls_v}` (lines 463–468): `rlsCovarianceStep`,
  `rlsCovarianceHist`, `rlsParamStep`, `rlsParamTrajectory`, `rlsCovarianceStep_posDef`,
  `inv_rlsCovarianceStep_eq`.
* Section 5.1 hyperparameters (line 436): `simSectionFiveOne_admissible_hyperparams`.

## Formalization Notes

* Section 5.2 (`\eqref{eq:rls_v}`, line 467): the display writes
  `\theta_{k+1} = \theta_k + \frac{P_{k-1} \phi_k (y_{k+1} - \phi_k^\top \theta_k)}
  {\bar\lambda + \phi_k^\top P_{k-1} \phi_k}`, indexing the plant output as `y_{k+1}` rather than
  `y_k = \phi_k^\top \theta^*` from `\eqref{eq:11}` (whereas with `y_k = \phi_k^\top \theta^*`,
  `y_k - \phi_k^\top \theta_k = -e_{y,k}`). `rlsParamStep` takes the scalar target `y` explicitly
  so both conventions are represented without ambiguity.
-/

@[expose] public section

open InnerProductSpace Real
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2303_10250

/-! ### 1. Simulation Plant and Excitation Signals -/

section SimulationSystems

/-- Autoregressive parameter vector `a = [-1.8403, 0.8591]ᵀ` for the discrete-time transfer
function `G(q) = (-0.6213 q + 0.5839) / (q² - 1.8403 q + 0.8591)` in `\eqref{eq:21}`. -/
noncomputable def simPlantA : Fin 2 → ℝ := ![-18403 / 10000, 8591 / 10000]

/-- Input parameter vector `b = [-0.6213, 0.5839]ᵀ` for the discrete-time transfer function
`G(q)` in `\eqref{eq:21}`. -/
noncomputable def simPlantB : Fin 2 → ℝ := ![-6213 / 10000, 5839 / 10000]

/-- Single-step update of the second-order linear plant `\eqref{eq:21}`:
`y_k = 1.8403 y_{k-1} - 0.8591 y_{k-2} - 0.6213 u_{k-1} + 0.5839 u_{k-2}`. -/
noncomputable def simPlantStep (y u : ℤ → ℝ) (k : ℤ) : ℝ :=
  armaNonlinearStep simPlantA simPlantB Fin.elim0 (fun ℓ ↦ Fin.elim0 ℓ) 0 y u k

/-- Explicit expanded formula for `simPlantStep`. -/
theorem simPlantStep_eq (y u : ℤ → ℝ) (k : ℤ) :
    simPlantStep y u k =
      (18403 / 10000) * y (k - 1) - (8591 / 10000) * y (k - 2) -
        (6213 / 10000) * u (k - 1) + (5839 / 10000) * u (k - 2) := by
  simp only [simPlantStep, armaNonlinearStep_def, simPlantA, simPlantB, Fin.sum_univ_two,
    Fin.sum_univ_zero, armaOutputHistory_apply, armaInputHistory_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
    Nat.cast_zero, Nat.cast_one, sub_zero, add_zero]
  have h0 : k - (0 + 1 : ℤ) = k - 1 := by ring
  have h1 : k - (1 + 1 : ℤ) = k - 2 := by ring
  rw [h0, h1]
  ring

/-- Persistently exciting multi-sine input signal `\eqref{eq:22}`:
`u(k) = 1 + sin(3 π k / 4) + sin(2 π k / 5) + sin(π k / 5)`. -/
noncomputable def peInputSignal (k : ℕ) : ℝ :=
  1 + Real.sin (3 * Real.pi * k / 4) + Real.sin (2 * Real.pi * k / 5) +
    Real.sin (Real.pi * k / 5)

/-- Definitional expansion of `peInputSignal`. -/
theorem peInputSignal_def (k : ℕ) :
    peInputSignal k =
      1 + Real.sin (3 * Real.pi * k / 4) + Real.sin (2 * Real.pi * k / 5) +
        Real.sin (Real.pi * k / 5) := rfl

/-- Increasingly weaker excitation signal from Section 5.2:
`u(k) = 1 + exp(-0.03 k) (sin(3 π k / 4) + sin(2 π k / 5) + sin(π k / 5))`. -/
noncomputable def weakInputSignal (k : ℕ) : ℝ :=
  1 + Real.exp (-(3 / 100 : ℝ) * k) *
    (Real.sin (3 * Real.pi * k / 4) + Real.sin (2 * Real.pi * k / 5) +
      Real.sin (Real.pi * k / 5))

/-- Definitional expansion of `weakInputSignal`. -/
theorem weakInputSignal_def (k : ℕ) :
    weakInputSignal k =
      1 + Real.exp (-(3 / 100 : ℝ) * k) *
        (Real.sin (3 * Real.pi * k / 4) + Real.sin (2 * Real.pi * k / 5) +
          Real.sin (Real.pi * k / 5)) := rfl

end SimulationSystems

/-! ### 2. Recursive Least Squares With Forgetting Factor (RLS-FF) -/

section RlsWithForgettingDefs

variable {ι : Type*} [Fintype ι]

/-- Single-step covariance matrix update `\eqref{eq:rls_p}` in RLS with forgetting factor `λ̄`:
`P_k = λ̄⁻¹ P_{k-1} - (P_{k-1} φ_k φ_kᵀ P_{k-1}) / (λ̄ + φ_kᵀ P_{k-1} φ_k)`. -/
noncomputable def rlsCovarianceStep (lmdBar : ℝ) (φ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  lmdBar⁻¹ • P -
    (1 / (lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp))) • (P * outerSelf φ * P)

/-- Definitional expansion of `rlsCovarianceStep`. -/
theorem rlsCovarianceStep_def (lmdBar : ℝ) (φ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    rlsCovarianceStep lmdBar φ P =
      lmdBar⁻¹ • P -
        (1 / (lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp))) • (P * outerSelf φ * P) := rfl

/-- Covariance matrix trajectory in RLS with forgetting factor `λ̄` starting from `P₀`. -/
noncomputable def rlsCovarianceHist (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (P₀ : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => P₀
  | k + 1 => rlsCovarianceStep lmdBar (φ k) (rlsCovarianceHist lmdBar φ P₀ k)

/-- Initial covariance of `rlsCovarianceHist`. -/
@[simp, grind =]
theorem rlsCovarianceHist_zero (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι) (P₀ : Matrix ι ι ℝ) :
    rlsCovarianceHist lmdBar φ P₀ 0 = P₀ := rfl

/-- Recursive step of `rlsCovarianceHist`. -/
@[simp, grind =]
theorem rlsCovarianceHist_succ (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι) (P₀ : Matrix ι ι ℝ)
    (k : ℕ) :
    rlsCovarianceHist lmdBar φ P₀ (k + 1) =
      rlsCovarianceStep lmdBar (φ k) (rlsCovarianceHist lmdBar φ P₀ k) := rfl

/-- Single-step parameter update `\eqref{eq:rls_v}` in RLS with forgetting factor `λ̄`:
`θ_{k+1} = θ_k + ((y - ⟪φ_k, θ_k⟫) / (λ̄ + φ_kᵀ P_{k-1} φ_k)) • P_{k-1} φ_k`. -/
noncomputable def rlsParamStep (lmdBar : ℝ) (φ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (y : ℝ) (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  θ + ((y - ⟪φ, θ⟫_ℝ) / (lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp))) •
    WithLp.toLp 2 (P *ᵥ φ.ofLp)

/-- Definitional expansion of `rlsParamStep`. -/
theorem rlsParamStep_def (lmdBar : ℝ) (φ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (y : ℝ) (θ : EuclideanSpace ℝ ι) :
    rlsParamStep lmdBar φ P y θ =
      θ + ((y - ⟪φ, θ⟫_ℝ) / (lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp))) •
        WithLp.toLp 2 (P *ᵥ φ.ofLp) := rfl

/-- Parameter trajectory in RLS with forgetting factor `λ̄` driven by regressor sequence `φ` and
scalar output sequence `y`. -/
noncomputable def rlsParamTrajectory (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (P₀ : Matrix ι ι ℝ) (θ₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => θ₀
  | k + 1 =>
    rlsParamStep lmdBar (φ k) (rlsCovarianceHist lmdBar φ P₀ k) (y k)
      (rlsParamTrajectory lmdBar φ y P₀ θ₀ k)

/-- Initial parameter of `rlsParamTrajectory`. -/
@[simp, grind =]
theorem rlsParamTrajectory_zero (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (P₀ : Matrix ι ι ℝ) (θ₀ : EuclideanSpace ℝ ι) :
    rlsParamTrajectory lmdBar φ y P₀ θ₀ 0 = θ₀ := rfl

/-- Recursive step of `rlsParamTrajectory`. -/
@[simp, grind =]
theorem rlsParamTrajectory_succ (lmdBar : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (y : ℕ → ℝ) (P₀ : Matrix ι ι ℝ) (θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    rlsParamTrajectory lmdBar φ y P₀ θ₀ (k + 1) =
      rlsParamStep lmdBar (φ k) (rlsCovarianceHist lmdBar φ P₀ k) (y k)
        (rlsParamTrajectory lmdBar φ y P₀ θ₀ k) := rfl

/-- Relation between `rlsCovarianceStep` and `gainMatrixStep`:
`rlsCovarianceStep λ̄ φ P = gainMatrixStep λ̄⁻¹ 1 λ̄⁻¹ φ P` whenever `λ̄ ≠ 0`. -/
theorem rlsCovarianceStep_eq_gainMatrixStep {lmdBar : ℝ} (hlmd : lmdBar ≠ 0)
    (φ : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    rlsCovarianceStep lmdBar φ P = gainMatrixStep lmdBar⁻¹ 1 lmdBar⁻¹ φ P := by
  rw [rlsCovarianceStep_def, gainMatrixStep_def, tunerNormalizer_def, smul_sub, smul_smul]
  congr 1
  congr 1
  have hden : lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp) ≠ 0 →
      1 + lmdBar⁻¹ * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp) ≠ 0 := by
    intro h1 h2
    apply h1
    calc lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)
        = lmdBar * (1 + lmdBar⁻¹ * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)) := by field_simp [hlmd]
      _ = 0 := by rw [h2, mul_zero]
  by_cases h0 : lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp) = 0
  · have h0' : 1 + lmdBar⁻¹ * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp) = 0 := by
      calc 1 + lmdBar⁻¹ * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)
          = lmdBar⁻¹ * (lmdBar + (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)) := by field_simp [hlmd]
        _ = 0 := by rw [h0, mul_zero]
    simp [h0, h0']
  · have h0' := hden h0
    field_simp [hlmd, h0, h0']

/-- Positive-definiteness preservation for `rlsCovarianceStep` when `0 < lmdBar ≤ 1` and
`P.PosDef`. -/
theorem rlsCovarianceStep_posDef {lmdBar : ℝ} (hlmd0 : 0 < lmdBar) (hlmd1 : lmdBar ≤ 1)
    (φ : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (rlsCovarianceStep lmdBar φ P).PosDef := by
  rw [rlsCovarianceStep_eq_gainMatrixStep hlmd0.ne']
  exact gainMatrixStep_posDef (inv_pos.mpr hlmd0) zero_le_one (one_le_inv₀ hlmd0 |>.mpr hlmd1) φ hP

end RlsWithForgettingDefs

section RlsWithForgettingInv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact rank-one inverse covariance identity for the literal RLS-FF update `\eqref{eq:rls_p}`:
`(rlsCovarianceStep lmdBar φ P)⁻¹ = lmdBar • P⁻¹ +
(lmdBar² / (lmdBar + (1 - lmdBar) φᵀ P φ)) • φ φᵀ` for `0 < lmdBar ≤ 1` and `P.PosDef` (reducing
to `lmdBar • P⁻¹ + φ φᵀ` when `lmdBar = 1`, whereas standard RLS-FF includes an extra `lmdBar⁻¹`
factor on the rank-one downdate). -/
theorem inv_rlsCovarianceStep_eq {lmdBar : ℝ} (hlmd0 : 0 < lmdBar) (hlmd1 : lmdBar ≤ 1)
    (φ : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (rlsCovarianceStep lmdBar φ P)⁻¹ =
      lmdBar • P⁻¹ +
        (lmdBar ^ 2 / (lmdBar + (1 - lmdBar) * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp))) • outerSelf φ := by
  have hinv := inv_pos.mpr hlmd0
  have h1 : 1 ≤ lmdBar⁻¹ := one_le_inv₀ hlmd0 |>.mpr hlmd1
  rw [rlsCovarianceStep_eq_gainMatrixStep hlmd0.ne',
    inv_gainMatrixStep_eq hinv zero_le_one h1 φ hP, inv_inv]
  congr 1
  congr 1
  have hq : 0 ≤ φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp := hP.posSemidef.dotProduct_mulVec_nonneg φ.ofLp
  have hsub1 : 0 ≤ lmdBar⁻¹ - 1 := sub_nonneg.mpr h1
  have hsub2 : 0 ≤ 1 - lmdBar := sub_nonneg.mpr hlmd1
  have hd1 : 0 < lmdBar⁻¹ * (1 + (lmdBar⁻¹ - 1) * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)) := by positivity
  have hd2 : 0 < lmdBar + (1 - lmdBar) * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp) := by positivity
  field_simp [hlmd0.ne', hd1.ne', hd2.ne']

/-- Comparison of inverse update rates when `λ̄ = λ⁻¹` (`1 ≤ λ`): both
`(rlsCovarianceStep λ⁻¹ φ P)⁻¹` and `(gainMatrixStep λ κ η φ P)⁻¹` share the exact forgetting
factor `λ⁻¹` on `P⁻¹`. -/
theorem inv_rlsCovarianceStep_eq_inv_gainMatrixStep_limit {lmd κ η : ℝ} (hlmd : 1 ≤ lmd)
    (hκ : 0 ≤ κ) (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (rlsCovarianceStep lmd⁻¹ φ P)⁻¹ - (gainMatrixStep lmd κ η φ P)⁻¹ =
      (lmd⁻¹ ^ 2 / (lmd⁻¹ + (1 - lmd⁻¹) * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)) -
        κ / (lmd * (1 + (η - κ) * (φ.ofLp ⬝ᵥ P *ᵥ φ.ofLp)))) • outerSelf φ := by
  have hlmd0 : 0 < lmd := zero_lt_one.trans_le hlmd
  rw [inv_rlsCovarianceStep_eq (inv_pos.mpr hlmd0) (inv_le_one_of_one_le₀ hlmd) φ hP,
    inv_gainMatrixStep_eq hlmd0 hκ hκη φ hP, add_sub_add_left_eq_sub, ← sub_smul]

end RlsWithForgettingInv

/-! ### 3. Section 5.1 Simulation Hyperparameter Verification -/

section SectionFiveVerification

/-- Verification of the Section 5.1 simulation hyperparameters (`main.tex` line 436):
`λ = 1.01`, `κ = 0.7`, `β = 0.6`, `η = 3.6` satisfy `IsAdmissibleHyperparams`. -/
theorem simSectionFiveOne_admissible_hyperparams :
    IsAdmissibleHyperparams (101 / 100) (7 / 10) (6 / 10) (36 / 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [etaThresholdOne_def, div_le_iff₀ (by norm_num)]
    have hsqrt : Real.sqrt (5 * (7 / 10 : ℝ) ^ 2 - 4 * (101 / 100) * (7 / 10) +
        4 * (101 / 100) ^ 2) ≤ 198 / 100 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  · rw [etaThresholdTwo_def, div_le_iff₀ (by norm_num)]
    norm_num

end SectionFiveVerification

end Papers.arxiv_2303_10250
