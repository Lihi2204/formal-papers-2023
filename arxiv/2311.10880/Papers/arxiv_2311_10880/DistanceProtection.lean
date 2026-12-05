module

/- Source paper attribution (adapted work):
Title: Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems
Authors: Josh A. Taylor, Alejandro D. Domínguez-García
Source: arXiv:2311.10880 (v1), https://arxiv.org/abs/2311.10880v1
Copyright: Copyright (c) 2023 Josh A. Taylor, Alejandro D. Domínguez-García
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2311_10880.CcpAlgorithm
public import Papers.arxiv_2311_10880.Duality
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Application to Distance Protection in Single-IBR Single-Load Systems

This module formalizes Section 5 (, , and Section 5.2)
and the Appendix of Josh A. Taylor and Alejandro D. Domínguez-García,
*Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems*
(`arXiv:2311.10880v1`):

1. **Complex-to-real phasor isomorphism**: `complexToRealVec`,
   `complexToRealMatrix`, `complexPairToEuclidean`, proving that multiplication by `z : ℂ`
   corresponds to `complexToRealMatrix z = !![z.re, -z.im; z.im, z.re]`
   (`complexToRealMatrix_mulVec`) and Euclidean `ℓ_2` norm squared equals the sum of complex
   squared moduli (`norm_sq_complexPairToEuclidean`).
2. **Single-IBR single-load phasor model and real parameterization (,
   –, )**: `sislProblem`,
   `IsSislComplexModeFeasible`, `IsSislComplexJointlyFeasible`, and exact equivalence between
   the complex phasor equations and the real `AuxSignalProblem` formulation
   (`isModeFeasible_sislProblem_iff`, `isJointlyModeFeasible_sislProblem_iff`).
3. **Closed-form distinguishability and minimum auxiliary signal (`Section 5.1–5.2`)**: exact
   formula `p0OptVal_sislProblem` showing `σ(θ) = (1/4) * normSq (z_f - z_-) * normSq θ`,
   feasibility characterization `isP1Feasible_sislProblem_iff`
   (`4 ≤ normSq (z_f - z_-) * normSq θ`), global optimality characterization
   `isP1Optimal_sislProblem_iff`, the benchmark parameter family `sislBenchmarkProb`
   (`z_- = z_+ = 30 + 35j`, `z_f = 26 + x_f j`), strict containment of feasible auxiliary signals
   between `x_f = 35` and `x_f = 25` (`sislBenchmark_feasible_subset`, `sislBenchmark_cost_lt`),
   and joint intended-domain non-vacuity (`sisl_intended_domain_nonvacuity`).
4. **Compiled-source discrepancy in Appendix (, line 355)**:
   `complexToRealMatrixPrinted` (`[[r_-, -x_-], [r_-, x_-]]`), proving it disagrees with complex
   multiplication whenever `z.re ≠ z.im` and `w ≠ 0`, and specializing to `z_- = 30 + 35j`
   (`printed_appendix_matrix_counterexample`).

## Main declarations

- `Papers.arxiv_2311_10880.complexToRealVec`, `complexToRealMatrix`,
  `complexPairToEuclidean`, `complexToRealMatrix_mulVec`, `norm_sq_complexPairToEuclidean`.
- `Papers.arxiv_2311_10880.sislProblem`, `IsSislComplexModeFeasible`,
  `IsSislComplexJointlyFeasible`, `isModeFeasible_sislProblem_iff`,
  `isJointlyModeFeasible_sislProblem_iff`.
- `Papers.arxiv_2311_10880.p0OptVal_sislProblem`, `isP1Feasible_sislProblem_iff`,
  `isP1Optimal_sislProblem_iff`, `sislBenchmarkProb`, `sislBenchmark_feasible_subset`,
  `sislBenchmark_cost_lt`, `sisl_intended_domain_nonvacuity`.
- `Papers.arxiv_2311_10880.complexToRealMatrixPrinted`,
  `printed_appendix_matrix_counterexample`.

## Source correspondence

Anchored to `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

- , , , ,
  , , : `IsSislComplexModeFeasible`,
  `IsSislComplexJointlyFeasible`, `isModeFeasible_sislProblem_iff`,
  `isJointlyModeFeasible_sislProblem_iff`.
- Section 5.2 (lines 285–316, `z_- = z_+ = 30 + j35`, `z_f = 26 + j x_f`, `x_f ∈ {25, 35}`):
  `p0OptVal_sislProblem`, `isP1Feasible_sislProblem_iff`, `isP1Optimal_sislProblem_iff`,
  `sislBenchmarkProb`, `sislBenchmark_feasible_subset`, `sislBenchmark_cost_lt`,
  `sisl_intended_domain_nonvacuity`.
-  (lines 344–392): `complexToRealVec`, `complexToRealMatrix`,
  `complexPairToEuclidean`, `sislProblem`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3): line 355 of the Appendix writes
`M_- = [[r_-, -x_-], [r_-, x_-]]` with `r_-` and `x_-` transposed in the second row instead of
`[[r_-, -x_-], [x_-, r_-]]`. On the paper's benchmark impedance `z_- = 30 + 35j`, printed `M_-`
maps `1 + 0j` to `[30, 30]ᵀ` instead of `[30, 35]ᵀ` (`printed_appendix_matrix_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2311_10880

open Matrix Set

/-! ### Complex-to-real phasor maps (, lines 344–376) -/

/-- Real coordinate vector `[z.re, z.im]` in `Fin 2 → ℝ` representing a complex phasor `z : ℂ`. -/
def complexToRealVec (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- Definitional unfolding of `complexToRealVec`. -/
lemma complexToRealVec_def (z : ℂ) : complexToRealVec z = ![z.re, z.im] := rfl

@[simp, grind =]
lemma complexToRealVec_zero : complexToRealVec 0 = 0 := by
  ext i
  fin_cases i <;> simp [complexToRealVec]

@[simp, grind =]
lemma complexToRealVec_apply_zero (z : ℂ) : complexToRealVec z 0 = z.re := rfl

@[simp, grind =]
lemma complexToRealVec_apply_one (z : ℂ) : complexToRealVec z 1 = z.im := rfl

@[simp, grind =]
lemma complexToRealVec_add (z w : ℂ) :
    complexToRealVec (z + w) = complexToRealVec z + complexToRealVec w := by
  ext i
  fin_cases i <;> simp [complexToRealVec]

@[simp, grind =]
lemma complexToRealVec_sub (z w : ℂ) :
    complexToRealVec (z - w) = complexToRealVec z - complexToRealVec w := by
  ext i
  fin_cases i <;> simp [complexToRealVec]

@[simp, grind =]
lemma complexToRealVec_smul (r : ℝ) (z : ℂ) :
    complexToRealVec ((r : ℂ) * z) = r • complexToRealVec z := by
  ext i
  fin_cases i <;> simp [complexToRealVec]

/-- Injectivity of `complexToRealVec`. -/
@[simp, grind =]
theorem complexToRealVec_inj {z w : ℂ} :
    complexToRealVec z = complexToRealVec w ↔ z = w := by
  refine ⟨fun h ↦ Complex.ext ?_ ?_, fun h ↦ h ▸ rfl⟩
  · exact congrFun h 0
  · exact congrFun h 1

/-- Euclidean dot product of `complexToRealVec z` with itself equals `Complex.normSq z`. -/
theorem dotProduct_complexToRealVec_self (z : ℂ) :
    complexToRealVec z ⬝ᵥ complexToRealVec z = Complex.normSq z := by
  simp [complexToRealVec, dotProduct, Complex.normSq_apply]

/-- Real `2 × 2` matrix representing left multiplication by `z = r + j x` on `ℝ²`:
`[[z.re, -z.im], [z.im, z.re]]` (repaired form of Appendix line 355). -/
def complexToRealMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => z.re
    | 0, 1 => -z.im
    | 1, 0 => z.im
    | 1, 1 => z.re

/-- Definitional unfolding of `complexToRealMatrix`. -/
lemma complexToRealMatrix_def (z : ℂ) :
    complexToRealMatrix z =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => z.re
        | 0, 1 => -z.im
        | 1, 0 => z.im
        | 1, 1 => z.re := rfl

@[simp, grind =]
lemma complexToRealMatrix_apply_zero_zero (z : ℂ) : complexToRealMatrix z 0 0 = z.re := rfl

@[simp, grind =]
lemma complexToRealMatrix_apply_zero_one (z : ℂ) : complexToRealMatrix z 0 1 = -z.im := rfl

@[simp, grind =]
lemma complexToRealMatrix_apply_one_zero (z : ℂ) : complexToRealMatrix z 1 0 = z.im := rfl

@[simp, grind =]
lemma complexToRealMatrix_apply_one_one (z : ℂ) : complexToRealMatrix z 1 1 = z.re := rfl

/-- Left multiplication by `complexToRealMatrix z` corresponds to complex multiplication `z * w`. -/
@[simp, grind =]
theorem complexToRealMatrix_mulVec (z w : ℂ) :
    complexToRealMatrix z *ᵥ complexToRealVec w = complexToRealVec (z * w) := by
  ext i
  fin_cases i <;>
    simp [complexToRealMatrix, complexToRealVec, mulVec, dotProduct, Complex.mul_re,
      Complex.mul_im] <;>
    ring

/-- Stacked real `4`-vector `[z₁.re, z₁.im, z₂.re, z₂.im]` in `EuclideanSpace ℝ (Fin 4)`
representing a pair of complex noise phasors `(z₁, z₂)` (, line 375). -/
noncomputable def complexPairToEuclidean (z₁ z₂ : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z₁.re, z₁.im, z₂.re, z₂.im]

/-- Definitional unfolding of `complexPairToEuclidean`. -/
lemma complexPairToEuclidean_def (z₁ z₂ : ℂ) :
    complexPairToEuclidean z₁ z₂ = WithLp.toLp 2 ![z₁.re, z₁.im, z₂.re, z₂.im] := rfl

/-- Squared Euclidean norm of `complexPairToEuclidean z₁ z₂` equals
`Complex.normSq z₁ + Complex.normSq z₂`. -/
@[simp, grind =]
theorem norm_sq_complexPairToEuclidean (z₁ z₂ : ℂ) :
    ‖complexPairToEuclidean z₁ z₂‖ ^ 2 = Complex.normSq z₁ + Complex.normSq z₂ := by
  rw [complexPairToEuclidean_def, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_four, Complex.normSq_apply, sq]
  ring

/-- Every `lam : EuclideanSpace ℝ (Fin 4)` arises as `complexPairToEuclidean z₁ z₂` for unique
complex phasors `z₁, z₂ : ℂ`. -/
theorem exists_complexPairToEuclidean_eq (lam : EuclideanSpace ℝ (Fin 4)) :
    ∃ z₁ z₂ : ℂ, complexPairToEuclidean z₁ z₂ = lam := by
  refine ⟨⟨lam.ofLp 0, lam.ofLp 1⟩, ⟨lam.ofLp 2, lam.ofLp 3⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

/-- Stacked real `6`-vector `[e_-.re, e_-.im, e_+.re, e_+.im, i_+.re, i_+.im]` in `Fin 6 → ℝ`
representing the three measured/known complex phasors `(e_-, e_+, i_+)`
(, line 375). -/
def sislStateVec (eNeg ePos iPos : ℂ) : Fin 6 → ℝ :=
  ![eNeg.re, eNeg.im, ePos.re, ePos.im, iPos.re, iPos.im]

/-- Every `x : Fin 6 → ℝ` arises as `sislStateVec eNeg ePos iPos` for unique complex phasors. -/
theorem exists_sislStateVec_eq (x : Fin 6 → ℝ) :
    ∃ eNeg ePos iPos : ℂ, sislStateVec eNeg ePos iPos = x := by
  refine ⟨⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

/-! ### Single-IBR single-load system and real form -/

/-- Block matrix `Θ_k = [-M(z); 0]` in `Fin 4 × Fin 2` for the single-IBR single-load real
parameterization (, line 380). -/
def sislThetaMat (z : ℂ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -z.re
    else if i = 0 ∧ j = 1 then z.im
    else if i = 1 ∧ j = 0 then -z.im
    else if i = 1 ∧ j = 1 then -z.re
    else 0

/-- Block matrix `X_k = [[I_2, 0, 0], [0, I_2, -M(z)]]` in `Fin 4 × Fin 6` for the single-IBR
single-load real parameterization (, lines 382–389). -/
def sislXMat (z : ℂ) : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
    else if i = 2 ∧ j = 4 then -z.re
    else if i = 2 ∧ j = 5 then z.im
    else if i = 3 ∧ j = 4 then -z.im
    else if i = 3 ∧ j = 5 then -z.re
    else 0

private lemma sisl_row_eqs (zA zB θ eNeg ePos iPos lamNeg lamPos : ℂ) :
    (sislThetaMat zA *ᵥ complexToRealVec θ + sislXMat zB *ᵥ sislStateVec eNeg ePos iPos =
        (complexPairToEuclidean lamNeg lamPos).ofLp) ↔
      (eNeg = zA * θ + lamNeg ∧ ePos = zB * iPos + lamPos) := by
  have h0 :
      (sislThetaMat zA *ᵥ complexToRealVec θ + sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 0 =
        eNeg.re - (zA * θ).re := by
    simp [sislThetaMat, sislXMat, complexToRealVec, sislStateVec, Matrix.vecHead,
      Matrix.vecTail, Complex.mul_re]
    ring
  have h1 :
      (sislThetaMat zA *ᵥ complexToRealVec θ + sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 1 =
        eNeg.im - (zA * θ).im := by
    simp [sislThetaMat, sislXMat, complexToRealVec, sislStateVec, Matrix.vecHead,
      Matrix.vecTail, Complex.mul_im]
    ring
  have h2 :
      (sislThetaMat zA *ᵥ complexToRealVec θ + sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 2 =
        ePos.re - (zB * iPos).re := by
    simp [sislThetaMat, sislXMat, complexToRealVec, sislStateVec, Matrix.vecHead,
      Matrix.vecTail, Complex.mul_re]
    ring
  have h3 :
      (sislThetaMat zA *ᵥ complexToRealVec θ + sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 3 =
        ePos.im - (zB * iPos).im := by
    simp [sislThetaMat, sislXMat, complexToRealVec, sislStateVec, Matrix.vecHead,
      Matrix.vecTail, Complex.mul_im]
    ring
  constructor
  · intro heq
    have c0 := congrFun heq 0
    have c1 := congrFun heq 1
    have c2 := congrFun heq 2
    have c3 := congrFun heq 3
    rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3
    change eNeg.re - (zA * θ).re = lamNeg.re at c0
    change eNeg.im - (zA * θ).im = lamNeg.im at c1
    change ePos.re - (zB * iPos).re = lamPos.re at c2
    change ePos.im - (zB * iPos).im = lamPos.im at c3
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
      simp only [Complex.add_re, Complex.add_im] <;> linarith
  · rintro ⟨heNeg, hePos⟩
    ext i
    fin_cases i
    · change (sislThetaMat zA *ᵥ complexToRealVec θ +
          sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 0 = lamNeg.re
      rw [h0, heNeg]; simp
    · change (sislThetaMat zA *ᵥ complexToRealVec θ +
          sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 1 = lamNeg.im
      rw [h1, heNeg]; simp
    · change (sislThetaMat zA *ᵥ complexToRealVec θ +
          sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 2 = lamPos.re
      rw [h2, hePos]; simp
    · change (sislThetaMat zA *ᵥ complexToRealVec θ +
          sislXMat zB *ᵥ sislStateVec eNeg ePos iPos) 3 = lamPos.im
      rw [h3, hePos]; simp

/-- Real-valued `AuxSignalProblem` parameterization of the single-IBR single-load distance
protection system (,  lines 373–392) with negative-sequence
impedance `zNeg`, positive-sequence impedance `zPos`, and fault impedance `zFault`. -/
def sislProblem (zNeg zPos zFault : ℂ) :
    AuxSignalProblem (Fin 2) (Fin 6) (fun _ ↦ Fin 4) (fun _ ↦ Fin 4) (fun _ ↦ Empty) where
  Θ := fun k ↦ if k = 0 then sislThetaMat zNeg else sislThetaMat zFault
  X := fun k ↦ if k = 0 then sislXMat zPos else sislXMat zFault
  H := fun _ ↦ 1
  A := fun _ ↦ 0
  b := fun _ ↦ Empty.elim

/-- Complex phasor mode-`k` feasibility ( for `k = 0`,  for
`k = 1`, with strict Euclidean noise bound `< 1` matching ). -/
def IsSislComplexModeFeasible (zNeg zPos zFault : ℂ) (k : Fin 2)
    (θ eNeg ePos iPos : ℂ) : Prop :=
  ∃ lamNeg lamPos : ℂ,
    (if k = 0 then eNeg = zNeg * θ + lamNeg ∧ ePos = zPos * iPos + lamPos
     else eNeg = zFault * θ + lamNeg ∧ ePos = zFault * iPos + lamPos) ∧
      Complex.normSq lamNeg + Complex.normSq lamPos < 1

/-- Definitional unfolding of `IsSislComplexModeFeasible`. -/
lemma isSislComplexModeFeasible_def (zNeg zPos zFault : ℂ) (k : Fin 2)
    (θ eNeg ePos iPos : ℂ) :
    IsSislComplexModeFeasible zNeg zPos zFault k θ eNeg ePos iPos =
      (∃ lamNeg lamPos : ℂ,
        (if k = 0 then eNeg = zNeg * θ + lamNeg ∧ ePos = zPos * iPos + lamPos
         else eNeg = zFault * θ + lamNeg ∧ ePos = zFault * iPos + lamPos) ∧
          Complex.normSq lamNeg + Complex.normSq lamPos < 1) := rfl

/-- Complex phasor joint mode feasibility: there exist measured voltage/current phasors
`(e_-, e_+, i_+)` simultaneously consistent with both normal (`k = 0`) and faulty (`k = 1`)
models under `‖[λ_{-,k}; λ_{+,k}]‖ < 1`. -/
def IsSislComplexJointlyFeasible (zNeg zPos zFault θ : ℂ) : Prop :=
  ∃ eNeg ePos iPos : ℂ,
    IsSislComplexModeFeasible zNeg zPos zFault 0 θ eNeg ePos iPos ∧
      IsSislComplexModeFeasible zNeg zPos zFault 1 θ eNeg ePos iPos

/-- Exact equivalence between real `IsModeFeasible` on `sislProblem` and complex phasor mode
feasibility. -/
theorem isModeFeasible_sislProblem_iff (zNeg zPos zFault : ℂ) (k : Fin 2)
    (θ eNeg ePos iPos : ℂ) :
    IsModeFeasible (sislProblem zNeg zPos zFault) k (complexToRealVec θ)
        (sislStateVec eNeg ePos iPos) ↔
      IsSislComplexModeFeasible zNeg zPos zFault k θ eNeg ePos iPos := by
  rw [isModeFeasible_iff, isSislComplexModeFeasible_def]
  constructor
  · rintro ⟨lam, hlin, _, hlt⟩
    obtain ⟨lamNeg, lamPos, rfl⟩ := exists_complexPairToEuclidean_eq lam
    refine ⟨lamNeg, lamPos, ?_, ?_⟩
    · fin_cases k
      · simp only [sislProblem, one_mulVec] at hlin
        simpa using (sisl_row_eqs zNeg zPos θ eNeg ePos iPos lamNeg lamPos).mp hlin
      · simp only [sislProblem, one_mulVec] at hlin
        simpa using (sisl_row_eqs zFault zFault θ eNeg ePos iPos lamNeg lamPos).mp hlin
    · have hsq : ‖complexPairToEuclidean lamNeg lamPos‖ ^ 2 < 1 := by
        simpa using pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      rwa [norm_sq_complexPairToEuclidean] at hsq
  · rintro ⟨lamNeg, lamPos, heqs, hlt⟩
    refine ⟨complexPairToEuclidean lamNeg lamPos, ?_, fun i ↦ isEmptyElim i, ?_⟩
    · fin_cases k
      · simp only [sislProblem, one_mulVec]
        exact (sisl_row_eqs zNeg zPos θ eNeg ePos iPos lamNeg lamPos).mpr (by simpa using heqs)
      · simp only [sislProblem, one_mulVec]
        exact (sisl_row_eqs zFault zFault θ eNeg ePos iPos lamNeg lamPos).mpr (by simpa using heqs)
    · have hsq : ‖complexPairToEuclidean lamNeg lamPos‖ ^ 2 < 1 := by
        rw [norm_sq_complexPairToEuclidean]
        exact hlt
      exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)

/-- Exact equivalence between real `IsJointlyModeFeasible` on `sislProblem` and complex phasor
joint feasibility (`IsSislComplexJointlyFeasible`). -/
theorem isJointlyModeFeasible_sislProblem_iff (zNeg zPos zFault θ : ℂ) :
    IsJointlyModeFeasible (sislProblem zNeg zPos zFault) (complexToRealVec θ) ↔
      IsSislComplexJointlyFeasible zNeg zPos zFault θ := by
  rw [isJointlyModeFeasible_def, IsSislComplexJointlyFeasible]
  refine ⟨fun ⟨x, h0, h1⟩ ↦ ?_, fun ⟨eNeg, ePos, iPos, h0, h1⟩ ↦ ?_⟩
  · obtain ⟨eNeg, ePos, iPos, rfl⟩ := exists_sislStateVec_eq x
    exact ⟨eNeg, ePos, iPos,
      (isModeFeasible_sislProblem_iff zNeg zPos zFault 0 θ eNeg ePos iPos).mp h0,
      (isModeFeasible_sislProblem_iff zNeg zPos zFault 1 θ eNeg ePos iPos).mp h1⟩
  · exact ⟨sislStateVec eNeg ePos iPos,
      (isModeFeasible_sislProblem_iff zNeg zPos zFault 0 θ eNeg ePos iPos).mpr h0,
      (isModeFeasible_sislProblem_iff zNeg zPos zFault 1 θ eNeg ePos iPos).mpr h1⟩

/-! ### Closed-form solution of `P_0`, `P_1`, `P_2`, and Section 5.2 numerical results -/

/-- Exact closed-form optimal value `σ(θ)` of `P_0(θ)` for the unconstrained single-IBR
single-load system:
`σ(θ) = (1 / 4) * Complex.normSq (zFault - zNeg) * Complex.normSq θ`. -/
theorem p0OptVal_sislProblem (zNeg zPos zFault θ : ℂ) :
    p0OptVal (sislProblem zNeg zPos zFault) (complexToRealVec θ) =
      (((1 / 4 : ℝ) * Complex.normSq (zFault - zNeg) * Complex.normSq θ : ℝ) : EReal) := by
  let ω₀ : ℝ := (1 / 4 : ℝ) * Complex.normSq (zFault - zNeg) * Complex.normSq θ
  refine le_antisymm ?_ ?_
  · let eNeg : ℂ := ((1 / 2 : ℝ) : ℂ) * (zNeg + zFault) * θ
    let lamNeg₀ : ℂ := ((1 / 2 : ℝ) : ℂ) * (zFault - zNeg) * θ
    let lamNeg₁ : ℂ := -(((1 / 2 : ℝ) : ℂ) * (zFault - zNeg) * θ)
    let x : Fin 6 → ℝ := sislStateVec eNeg 0 0
    let lam : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 4) := fun k ↦
      if k = 0 then complexPairToEuclidean lamNeg₀ 0 else complexPairToEuclidean lamNeg₁ 0
    have hfeas : IsP0Feasible (sislProblem zNeg zPos zFault) (complexToRealVec θ) x ω₀ lam := by
      intro k
      fin_cases k
      · refine ⟨?_, fun i ↦ isEmptyElim i, ?_⟩
        · simp only [sislProblem, one_mulVec, lam, x]
          refine (sisl_row_eqs zNeg zPos θ eNeg 0 0 lamNeg₀ 0).mpr ⟨?_, by simp⟩
          dsimp only [eNeg, lamNeg₀]
          push_cast
          ring
        · have hlam0 : lam 0 = complexPairToEuclidean lamNeg₀ 0 := rfl
          change ‖lam 0‖ ^ 2 ≤ ω₀
          rw [hlam0, norm_sq_complexPairToEuclidean, map_zero, add_zero]
          have hnorm : Complex.normSq lamNeg₀ = ω₀ := by
            dsimp only [lamNeg₀, ω₀]
            rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
            ring
          exact le_of_eq hnorm
      · refine ⟨?_, fun i ↦ isEmptyElim i, ?_⟩
        · simp only [sislProblem, one_mulVec, lam, x]
          refine (sisl_row_eqs zFault zFault θ eNeg 0 0 lamNeg₁ 0).mpr ⟨?_, by simp⟩
          dsimp only [eNeg, lamNeg₁]
          push_cast
          ring
        · have hlam1 : lam 1 = complexPairToEuclidean lamNeg₁ 0 := rfl
          change ‖lam 1‖ ^ 2 ≤ ω₀
          rw [hlam1, norm_sq_complexPairToEuclidean, map_zero, add_zero]
          have hnorm : Complex.normSq lamNeg₁ = ω₀ := by
            dsimp only [lamNeg₁, ω₀]
            rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
            ring
          exact le_of_eq hnorm
    exact p0OptVal_le_of_feasible hfeas
  · rw [le_p0OptVal_iff]
    intro x ω lam hfeas
    rw [EReal.coe_le_coe_iff]
    obtain ⟨eNeg, ePos, iPos, rfl⟩ := exists_sislStateVec_eq x
    obtain ⟨lamNeg₀, lamPos₀, hlam₀⟩ := exists_complexPairToEuclidean_eq (lam 0)
    obtain ⟨lamNeg₁, lamPos₁, hlam₁⟩ := exists_complexPairToEuclidean_eq (lam 1)
    have heq₀ : eNeg = zNeg * θ + lamNeg₀ ∧ ePos = zPos * iPos + lamPos₀ := by
      have h0 := (hfeas 0).1
      simp only [sislProblem, one_mulVec, ← hlam₀] at h0
      exact (sisl_row_eqs zNeg zPos θ eNeg ePos iPos lamNeg₀ lamPos₀).mp h0
    have heq₁ : eNeg = zFault * θ + lamNeg₁ ∧ ePos = zFault * iPos + lamPos₁ := by
      have h1 := (hfeas 1).1
      simp only [sislProblem, one_mulVec, ← hlam₁] at h1
      exact (sisl_row_eqs zFault zFault θ eNeg ePos iPos lamNeg₁ lamPos₁).mp h1
    have hdiff : (zFault - zNeg) * θ = lamNeg₀ - lamNeg₁ := by
      linear_combination heq₀.1 - heq₁.1
    have hpara :
        Complex.normSq (lamNeg₀ - lamNeg₁) ≤
          2 * (Complex.normSq lamNeg₀ + Complex.normSq lamNeg₁) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (lamNeg₀.re + lamNeg₁.re), sq_nonneg (lamNeg₀.im + lamNeg₁.im)]
    have h0_le : Complex.normSq lamNeg₀ ≤ ω := by
      have h := (hfeas 0).2.2
      rw [← hlam₀, norm_sq_complexPairToEuclidean] at h
      linarith [Complex.normSq_nonneg lamPos₀]
    have h1_le : Complex.normSq lamNeg₁ ≤ ω := by
      have h := (hfeas 1).2.2
      rw [← hlam₁, norm_sq_complexPairToEuclidean] at h
      linarith [Complex.normSq_nonneg lamPos₁]
    have hmul : Complex.normSq ((zFault - zNeg) * θ) =
        Complex.normSq (zFault - zNeg) * Complex.normSq θ := Complex.normSq_mul _ _
    rw [mul_assoc, ← hmul, hdiff]
    linarith

/-- Exact distinguishability (`P_1` feasibility) characterization for the single-IBR single-load
system: `θ` is `P_1`-feasible if and only if
`4 ≤ Complex.normSq (zFault - zNeg) * Complex.normSq θ`. -/
theorem isP1Feasible_sislProblem_iff (zNeg zPos zFault θ : ℂ) :
    IsP1Feasible (sislProblem zNeg zPos zFault) (complexToRealVec θ) ↔
      4 ≤ Complex.normSq (zFault - zNeg) * Complex.normSq θ := by
  rw [isP1Feasible_iff, p0OptVal_sislProblem, ← EReal.coe_one, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

/-- Exact global optimality characterization for `P_1` with identity weight `Q = I_2`
(, line 392) on the single-IBR single-load system whenever `zFault ≠ zNeg`:
`θ` is globally optimal if and only if `Complex.normSq θ = 4 / Complex.normSq (zFault - zNeg)`. -/
theorem isP1Optimal_sislProblem_iff (zNeg zPos zFault θ : ℂ) (hne : zFault ≠ zNeg) :
    IsP1Optimal (sislProblem zNeg zPos zFault) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (complexToRealVec θ) ↔
      Complex.normSq θ = 4 / Complex.normSq (zFault - zNeg) := by
  have hpos : 0 < Complex.normSq (zFault - zNeg) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hobj (w : ℂ) : p1Obj (1 : Matrix (Fin 2) (Fin 2) ℝ) (complexToRealVec w) =
      Complex.normSq w := by
    simp [p1Obj_def, complexToRealVec, dotProduct, Complex.normSq_apply]
  rw [isP1Optimal_iff, isP1Feasible_sislProblem_iff]
  constructor
  · rintro ⟨hfeas, hmin⟩
    let r : ℝ := Real.sqrt (4 / Complex.normSq (zFault - zNeg))
    have hr_sq : r ^ 2 = 4 / Complex.normSq (zFault - zNeg) := Real.sq_sqrt (by positivity)
    have hw_feas : IsP1Feasible (sislProblem zNeg zPos zFault) (complexToRealVec (r : ℂ)) := by
      rw [isP1Feasible_sislProblem_iff, Complex.normSq_ofReal, ← sq, hr_sq]
      exact (mul_div_cancel₀ 4 hpos.ne').ge
    have hle1 : Complex.normSq θ ≤ 4 / Complex.normSq (zFault - zNeg) := by
      have h := hmin (complexToRealVec (r : ℂ)) hw_feas
      rw [hobj θ, hobj (r : ℂ), Complex.normSq_ofReal, ← sq, hr_sq] at h
      exact h
    have hle2 : 4 / Complex.normSq (zFault - zNeg) ≤ Complex.normSq θ :=
      (div_le_iff₀' hpos).mpr hfeas
    exact le_antisymm hle1 hle2
  · intro heq
    refine ⟨?_, fun θ' hfeas' ↦ ?_⟩
    · rw [heq, mul_div_cancel₀ 4 hpos.ne']
    · obtain ⟨w', rfl⟩ : ∃ w' : ℂ, complexToRealVec w' = θ' :=
        ⟨⟨θ' 0, θ' 1⟩, by ext i; fin_cases i <;> rfl⟩
      have h4 : 4 ≤ Complex.normSq (zFault - zNeg) * Complex.normSq w' :=
        (isP1Feasible_sislProblem_iff zNeg zPos zFault w').mp hfeas'
      rw [hobj θ, hobj w', heq]
      exact (div_le_iff₀' hpos).mpr h4

/-- Numerical benchmark instance from Section 5.2 (`AuxiliarySignalsECC.tex`, lines 286–290):
`z_- = 30 + j 35`, `z_+ = 30 + j 35`, `z_f = 26 + j x_f`. -/
def sislBenchmarkProb (xf : ℝ) :
    AuxSignalProblem (Fin 2) (Fin 6) (fun _ ↦ Fin 4) (fun _ ↦ Fin 4) (fun _ ↦ Empty) :=
  sislProblem (30 + 35 * Complex.I) (30 + 35 * Complex.I) (26 + (xf : ℂ) * Complex.I)

private lemma benchmark_normSq_diff (xf : ℝ) :
    Complex.normSq ((26 + (xf : ℂ) * Complex.I) - (30 + 35 * Complex.I)) =
      16 + (xf - 35) ^ 2 := by
  have hdiff : (26 + (xf : ℂ) * Complex.I) - (30 + 35 * Complex.I) =
      ((-4 : ℝ) : ℂ) + ((xf - 35 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [hdiff, Complex.normSq_add_mul_I]
  ring

/-- Benchmark feasibility at `x_f = 25` and `x_f = 35` (`Section 5.2`, lines 295–304):
at `x_f = 25`, `P_1` feasibility requires `1 ≤ 29 * Complex.normSq θ`; at `x_f = 35`, `P_1`
feasibility requires `1 ≤ 4 * Complex.normSq θ`. Consequently, the `x_f = 35` feasible set is a
strict subset of the `x_f = 25` feasible set (e.g., `θ = 1 / 4` is feasible for `x_f = 25` but
infeasible for `x_f = 35`). -/
theorem sislBenchmark_feasible_subset :
    (∀ θ : ℂ, IsP1Feasible (sislBenchmarkProb 35) (complexToRealVec θ) →
      IsP1Feasible (sislBenchmarkProb 25) (complexToRealVec θ)) ∧
    IsP1Feasible (sislBenchmarkProb 25) (complexToRealVec (1 / 4 : ℂ)) ∧
    ¬ IsP1Feasible (sislBenchmarkProb 35) (complexToRealVec (1 / 4 : ℂ)) := by
  have h25 (θ : ℂ) :
      IsP1Feasible (sislBenchmarkProb 25) (complexToRealVec θ) ↔ 1 ≤ 29 * Complex.normSq θ := by
    simp only [sislBenchmarkProb, isP1Feasible_sislProblem_iff, benchmark_normSq_diff]
    constructor <;> intro h <;> linarith [Complex.normSq_nonneg θ]
  have h35 (θ : ℂ) :
      IsP1Feasible (sislBenchmarkProb 35) (complexToRealVec θ) ↔ 1 ≤ 4 * Complex.normSq θ := by
    simp only [sislBenchmarkProb, isP1Feasible_sislProblem_iff, benchmark_normSq_diff]
    constructor <;> intro h <;> linarith [Complex.normSq_nonneg θ]
  refine ⟨fun θ h ↦ (h25 θ).mpr ?_, (h25 (1 / 4 : ℂ)).mpr ?_, fun h ↦ ?_⟩
  · have h4 := (h35 θ).mp h
    linarith [Complex.normSq_nonneg θ]
  · have hn : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
      norm_num
    rw [hn]
    norm_num
  · have h4 := (h35 (1 / 4 : ℂ)).mp h
    have hn : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
      norm_num
    rw [hn] at h4
    norm_num at h4

/-- Minimum auxiliary signal cost comparison (`Section 5.2`, lines 306–316): `θ = 1 / √29` is
globally optimal at `x_f = 25` with cost `1 / 29`, `θ = 1 / 2` is globally optimal at `x_f = 35`
with cost `1 / 4`, and `1 / 29 < 1 / 4`. -/
theorem sislBenchmark_cost_lt :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ₂₅ : ℂ := ((1 / Real.sqrt 29 : ℝ) : ℂ)
    let θ₃₅ : ℂ := ((1 / 2 : ℝ) : ℂ)
    IsP1Optimal (sislBenchmarkProb 25) Q (complexToRealVec θ₂₅) ∧
      IsP1Optimal (sislBenchmarkProb 35) Q (complexToRealVec θ₃₅) ∧
      p1Obj Q (complexToRealVec θ₂₅) = 1 / 29 ∧
      p1Obj Q (complexToRealVec θ₃₅) = 1 / 4 ∧
      p1Obj Q (complexToRealVec θ₂₅) < p1Obj Q (complexToRealVec θ₃₅) := by
  intro Q θ₂₅ θ₃₅
  have hobj (w : ℂ) : p1Obj Q (complexToRealVec w) = Complex.normSq w := by
    simp [Q, p1Obj_def, complexToRealVec, dotProduct, Complex.normSq_apply]
  have hne25 : (26 + ((25 : ℝ) : ℂ) * Complex.I) ≠ (30 + 35 * Complex.I) := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hne35 : (26 + ((35 : ℝ) : ℂ) * Complex.I) ≠ (30 + 35 * Complex.I) := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hn25 : Complex.normSq θ₂₅ = 1 / 29 := by
    dsimp only [θ₂₅]
    rw [Complex.normSq_ofReal, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hn35 : Complex.normSq θ₃₅ = 1 / 4 := by
    dsimp only [θ₃₅]
    rw [Complex.normSq_ofReal]
    norm_num
  have hopt25 : IsP1Optimal (sislBenchmarkProb 25) Q (complexToRealVec θ₂₅) := by
    rw [sislBenchmarkProb, isP1Optimal_sislProblem_iff _ _ _ _ hne25,
      benchmark_normSq_diff, hn25]
    norm_num
  have hopt35 : IsP1Optimal (sislBenchmarkProb 35) Q (complexToRealVec θ₃₅) := by
    rw [sislBenchmarkProb, isP1Optimal_sislProblem_iff _ _ _ _ hne35,
      benchmark_normSq_diff, hn35]
    norm_num
  have hc25 : p1Obj Q (complexToRealVec θ₂₅) = 1 / 29 := by
    rw [hobj, hn25]
  have hc35 : p1Obj Q (complexToRealVec θ₃₅) = 1 / 4 := by
    rw [hobj, hn35]
  exact ⟨hopt25, hopt35, hc25, hc35, by linarith⟩

/-- Joint intended-domain non-vacuity witness on the Section 5.2 single-IBR single-load
benchmark (`z_- = z_+ = 30 + 35j`, `z_f = 26 + 35j`, `Q = I_2`, `θ = 1 / 2`): simultaneously
inhabits `IsP0Optimal`, `IsP1Optimal`, `IsP2Optimal`, and zero-slack `IsCcpStepOptimal` on a
non-degenerate power-system instance. -/
theorem sisl_intended_domain_nonvacuity :
    let prob := sislBenchmarkProb 35
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ : Fin 2 → ℝ := complexToRealVec ((1 / 2 : ℝ) : ℂ)
    (∃ x ω lam, IsP0Optimal prob θ x ω lam) ∧
      IsP1Optimal prob Q θ ∧
      (∃ α β ε δ, IsP2Optimal prob Q θ α β ε δ) ∧
      (∃ α β ε δ, IsCcpStepOptimal prob Q 1 β θ θ α β ε δ 0) := by
  intro prob Q θ
  have hP1 : IsP1Optimal prob Q θ := sislBenchmark_cost_lt.2.1
  obtain ⟨α, β, ε, δ, hP2⟩ := isP1Optimal_iff_exists_isP2Optimal.mp hP1
  have hP0_feas : ∃ x ω lam, IsP0Feasible prob θ x ω lam := by
    by_contra hemp
    push Not at hemp
    have htop : p0OptVal prob θ = ⊤ := p0OptVal_eq_top_of_empty hemp
    have hval := p0OptVal_sislProblem (30 + 35 * Complex.I) (30 + 35 * Complex.I)
      (26 + ((35 : ℝ) : ℂ) * Complex.I) ((1 / 2 : ℝ) : ℂ)
    change p0OptVal prob θ = _ at hval
    rw [htop] at hval
    exact EReal.top_ne_coe _ hval
  obtain ⟨x, ω, lam, hP0⟩ := exists_isP0Optimal_of_feasible hP0_feas
  have hstep_feas : IsCcpStepFeasible prob β θ θ α β ε δ 0 :=
    isCcpStepFeasible_self_zero_of_isP2Feasible hP2.1
  have hstep_opt : IsCcpStepOptimal prob Q 1 β θ θ α β ε δ 0 := by
    rw [isCcpStepOptimal_iff]
    refine ⟨hstep_feas, fun θ' α' β' ε' δ' ξ' hfeas' ↦ ?_⟩
    rw [ccpStepObj_zero_slack, ccpStepObj_def]
    let w' : ℂ := ⟨θ' 0, θ' 1⟩
    have hw' : complexToRealVec w' = θ' := by ext i; fin_cases i <;> rfl
    rw [← hw'] at hfeas' ⊢
    have hdual_le : (p0DualObj prob (complexToRealVec w') β' ε' δ' : EReal) ≤
        p0OptVal prob (complexToRealVec w') := by
      have hmem : (p0DualObj prob (complexToRealVec w') β' ε' δ' : EReal) ∈
          (fun r : ℝ ↦ (r : EReal)) ''
            {r | ∃ α β ε δ, IsP0DualFeasible prob α β ε δ ∧
              r = p0DualObj prob (complexToRealVec w') β ε δ} :=
        ⟨p0DualObj prob (complexToRealVec w') β' ε' δ',
          ⟨α', β', ε', δ', hfeas'.2.2, rfl⟩, rfl⟩
      refine (le_sSup hmem).trans ?_
      rw [← p0DualOptVal_def]
      exact p0DualOptVal_le_p0OptVal prob (complexToRealVec w')
    have hopt_eq : p0OptVal prob (complexToRealVec w') =
        (((1 / 4 : ℝ) * (16 + (35 - 35) ^ 2) * Complex.normSq w' : ℝ) : EReal) := by
      dsimp only [prob, sislBenchmarkProb]
      rw [p0OptVal_sislProblem, benchmark_normSq_diff]
    rw [hopt_eq, EReal.coe_le_coe_iff] at hdual_le
    have hsurr := ccpSurrogateObj_le_p0DualObj prob β θ β' (complexToRealVec w') ε' δ'
    have hobj_w : p1Obj Q (complexToRealVec w') = Complex.normSq w' := by
      simp [Q, p1Obj_def, complexToRealVec, dotProduct, Complex.normSq_apply]
    have hobj_θ : p1Obj Q θ = 1 / 4 := sislBenchmark_cost_lt.2.2.2.1
    have hξ0 : 0 ≤ ξ' := hfeas'.1
    have hstep_ineq : 1 - ξ' ≤ ccpSurrogateObj prob β θ β' (complexToRealVec w') ε' δ' :=
      hfeas'.2.1
    rw [hobj_θ, hobj_w]
    linarith
  exact ⟨⟨x, ω, lam, hP0⟩, hP1, ⟨α, β, ε, δ, hP2⟩, ⟨α, β, ε, δ, hstep_opt⟩⟩

/-! ### Compiled-source discrepancy in Appendix (, line 355) -/

/-- Literal printed `2 × 2` matrix `M_- = [[r_-, -x_-], [r_-, x_-]]` from Appendix line 355,
where `r_-` and `x_-` are transposed in the second row. -/
def complexToRealMatrixPrinted (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => z.re
    | 0, 1 => -z.im
    | 1, 0 => z.re
    | 1, 1 => z.im

/-- Discrepancy identity and benchmark counterexample for Appendix line 355:
`complexToRealMatrixPrinted z *ᵥ complexToRealVec w` differs from `complexToRealVec (z * w)` in
its imaginary coordinate by `(z.re - z.im) * (w.re - w.im)`. On the paper's benchmark negative-
sequence impedance `z_- = 30 + j 35` and `θ = 1`, printed `M_-` gives `[30, 30]ᵀ` instead of
`[30, 35]ᵀ`. -/
theorem printed_appendix_matrix_counterexample :
    (∀ z w : ℂ,
      (complexToRealMatrixPrinted z *ᵥ complexToRealVec w) 1 -
        (complexToRealVec (z * w)) 1 = (z.re - z.im) * (w.re - w.im)) ∧
    complexToRealMatrixPrinted (30 + 35 * Complex.I) *ᵥ complexToRealVec 1 = ![30, 30] ∧
    complexToRealVec ((30 + 35 * Complex.I) * 1) = ![30, 35] := by
  refine ⟨fun z w ↦ ?_, ?_, ?_⟩
  · simp [complexToRealMatrixPrinted, complexToRealVec, mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_im]
    ring
  · ext i
    fin_cases i <;>
      simp [complexToRealMatrixPrinted, complexToRealVec, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [complexToRealVec]

end Papers.arxiv_2311_10880
