module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.LinearAlgebra.Matrix.Pauli

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Notation, Single-Qubit Rotations, and Matrix Norm Inequalities

Formalizes Section 3 (`\label{sec:notation}`, `main.tex:135-183`) of Kuroiwa and Nakagawa
(`arXiv:2301.04150`), together with the matrix norm inequalities cited from Watrous (2018) and
used throughout Sections 4–5 and Appendix A.

## Main definitions

- `pauliX`, `pauliY`, `pauliZ`: single-qubit Pauli operators.
- `rotGate`: single-qubit rotation gate `R_n(θ) = exp(-i (θ / 2) (n · σ))`.
- `rzGate`: single-qubit `z`-rotation gate `R_z(θ)`.

## Main results

- `exp_smul_involution`: closed form of `NormedSpace.exp (z • P)` for any involutory matrix
  `P * P = 1`.
- `rotGate_eq_cos_sub_sin`: closed-form expansion of `R_n(θ)` for unit axis `n`.
- `pauli_twirl_sum`: single-qubit Pauli twirl identity
  `A + σ_x A σ_x + σ_y A σ_y + σ_z A σ_z = 2 Tr(A) I`.
- `l2_opNorm_eq_max_sqrt_inner`: variational characterization of the operator norm
  `‖A‖ = max_{‖φ‖ = 1} √⟨φ, Aᴴ A φ⟩`.
- `traceNorm_eq_one_of_isDensityMatrix`: every density matrix has trace norm equal to `1`.
- `norm_trace_mul_le_traceNorm_mul_l2_opNorm`: matrix Hölder inequality
  `‖Tr(A B)‖ ≤ ‖A‖₁ ‖B‖`.
- `traceNorm_mul_mul_le`: three-factor Schatten–operator inequality
  `‖A B C‖₁ ≤ ‖A‖ ‖B‖₁ ‖C‖`.
-/

public section

namespace Papers.arxiv_2301_04150

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section Pauli

/-- The Pauli `σ_x` operator on `ℂ²`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli `σ_y` operator on `ℂ²`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli `σ_z` operator on `ℂ²`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Entrywise representation of `σ_x` in the computational basis. -/
theorem pauliX_eq : pauliX = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]

/-- Entrywise representation of `σ_y` in the computational basis. -/
theorem pauliY_eq : pauliY = Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, TauCeti.pauli_apply]

/-- Entrywise representation of `σ_z` in the computational basis. -/
theorem pauliZ_eq : pauliZ = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]

/-- Expansion of `n · σ = TauCeti.pauli n` in terms of `σ_x`, `σ_y`, and `σ_z`. -/
theorem pauli_eq_linear_comb (n : Fin 3 → ℝ) :
    TauCeti.pauli n = (n 0 : ℂ) • pauliX + (n 1 : ℂ) • pauliY + (n 2 : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX_eq, pauliY_eq, pauliZ_eq, TauCeti.pauli_apply, sub_eq_add_neg]

/-- `σ_x` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli ![1, 0, 0]

/-- `σ_y` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 1, 0]

/-- `σ_z` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, 1]

/-- `σ_x² = I`. -/
@[simp]
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  simpa [pauliX, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![1, 0, 0]

/-- `σ_y² = I`. -/
@[simp]
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  simpa [pauliY, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![0, 1, 0]

/-- `σ_z² = I`. -/
@[simp]
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  simpa [pauliZ, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![0, 0, 1]

/-- `σ_x` is unitary. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliX_isHermitian.eq,
    pauliX_mul_self]

/-- `σ_y` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
    pauliY_mul_self]

/-- `σ_z` is unitary. -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq,
    pauliZ_mul_self]

/-- Single-qubit Pauli twirl identity: `A + σ_x A σ_x + σ_y A σ_y + σ_z A σ_z = 2 Tr(A) I`. -/
theorem pauli_twirl_sum (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A + pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ =
      (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [pauliX_eq, pauliY_eq, pauliZ_eq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- Sum of `σ_x A σ_x + σ_y A σ_y + σ_z A σ_z` expressed via `Tr(A) I` and `A`. -/
theorem pauli_xyz_conj_sum (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliX * A * pauliX + pauliY * A * pauliY + pauliZ * A * pauliZ =
      (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A := by
  have h := pauli_twirl_sum A
  rw [eq_sub_iff_add_eq']
  simpa [add_assoc] using h

end Pauli

section ExponentialAndRotations

/-- Closed form of the matrix exponential `exp(z • P)` for any involutory complex matrix
`P * P = 1`. -/
theorem exp_smul_involution {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P * P = 1) (z : ℂ) :
    NormedSpace.exp (z • P) =
      ((Complex.exp z + Complex.exp (-z)) / 2) • (1 : Matrix ι ι ℂ) +
        ((Complex.exp z - Complex.exp (-z)) / 2) • P := by
  let qPlus : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (1 + P)
  let qMinus : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (1 - P)
  have hsum : qPlus + qMinus = 1 := by
    simp only [qPlus, qMinus, ← smul_add]
    have h1 : (1 + P) + (1 - P) = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [two_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hdiff : qPlus - qMinus = P := by
    simp only [qPlus, qMinus, ← smul_sub]
    have h1 : (1 + P) - (1 - P) = (2 : ℂ) • P := by
      rw [two_smul]; abel
    rw [h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hpp : qPlus * qPlus = qPlus := by
    simp only [qPlus, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hP]
    have h1 : (1 : Matrix ι ι ℂ) + P + (P + 1) = (2 : ℂ) • (1 + P) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]
    congr 1
    ring
  have hmm : qMinus * qMinus = qMinus := by
    simp only [qMinus, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hP]
    have h1 : (1 : Matrix ι ι ℂ) - P - (P - 1) = (2 : ℂ) • (1 - P) := by
      rw [two_smul]; abel
    rw [h1, smul_smul]
    congr 1
    ring
  have hpm : qPlus * qMinus = 0 := by
    simp only [qPlus, qMinus, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hP]
    have h1 : (1 : Matrix ι ι ℂ) + P - (P + 1) = 0 := by abel
    rw [h1, smul_zero]
  have hmp : qMinus * qPlus = 0 := by
    simp only [qPlus, qMinus, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hP]
    have h1 : (1 : Matrix ι ι ℂ) - P + (P - 1) = 0 := by abel
    rw [h1, smul_zero]
  let φ : ℂ × ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun p => p.1 • qPlus + p.2 • qMinus
      map_one' := by simp [hsum]
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
          hpp, hmm, hpm, hmp, smul_zero, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
          Prod.snd_one, smul_eq_mul, mul_one, ← smul_add, hsum] }
  have hcont : Continuous φ := by
    change Continuous (fun p : ℂ × ℂ => p.1 • qPlus + p.2 • qMinus)
    fun_prop
  have hmap := NormedSpace.map_exp (𝔸 := ℂ × ℂ) (𝔹 := Matrix ι ι ℂ) φ hcont (z, -z)
  have harg : φ (z, -z) = z • P := by
    change z • qPlus + (-z) • qMinus = z • P
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, hdiff]
  have hexp_prod : NormedSpace.exp (z, -z) = (Complex.exp z, Complex.exp (-z)) := by
    ext
    · rw [Prod.fst_exp, ← Complex.exp_eq_exp_ℂ]
    · rw [Prod.snd_exp, ← Complex.exp_eq_exp_ℂ]
  rw [harg, hexp_prod] at hmap
  rw [← hmap]
  change Complex.exp z • qPlus + Complex.exp (-z) • qMinus = _
  simp only [qPlus, qMinus, smul_smul, smul_add, smul_sub]
  have h1 : (Complex.exp z * 2⁻¹) • (1 : Matrix ι ι ℂ) + (Complex.exp (-z) * 2⁻¹) • 1 =
      ((Complex.exp z + Complex.exp (-z)) / 2) • (1 : Matrix ι ι ℂ) := by
    rw [← add_smul]
    congr 1
    ring
  have h2 : (Complex.exp z * 2⁻¹) • P - (Complex.exp (-z) * 2⁻¹) • P =
      ((Complex.exp z - Complex.exp (-z)) / 2) • P := by
    rw [← sub_smul]
    congr 1
    ring
  rw [← h1, ← h2]
  abel

/-- Closed form `exp(i θ P) = cos θ • I + i sin θ • P` for any involutory matrix `P * P = 1`. -/
theorem exp_I_mul_involution {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin θ : ℂ)) • P := by
  rw [exp_smul_involution hP (Complex.I * (θ : ℂ))]
  have hcos : (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 =
      (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hsin : (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 =
      Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination (Complex.exp (Complex.I * (θ : ℂ)) -
      Complex.exp (-(Complex.I * (θ : ℂ)))) * hi
  rw [hcos, hsin]

/-- Single-qubit rotation gate `R_n(θ) = exp(-i (θ / 2) (n_x σ_x + n_y σ_y + n_z σ_z))`
(`\label{eq:definition_Rn}`, `main.tex:141`). -/
noncomputable def rotGate (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • TauCeti.pauli n)

/-- Single-qubit `z`-rotation gate `R_z(θ) = R_{(0,0,1)}(θ)` (`main.tex:172`). -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotGate ![0, 0, 1] θ

/-- Closed-form decomposition `R_n(θ) = cos(θ/2) I - i sin(θ/2) (n · σ)` for any unit axis
`n_x² + n_y² + n_z² = 1` (`main.tex:164-170`). -/
theorem rotGate_eq_cos_sub_sin {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotGate n θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • TauCeti.pauli n := by
  have hP : TauCeti.pauli n * TauCeti.pauli n = 1 := by
    rw [TauCeti.pauli_mul_self, hn, Complex.ofReal_one, one_smul]
  have harg : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.I * (((-(θ / 2) : ℝ) : ℂ)) := by
    push_cast; ring
  unfold rotGate
  rw [harg, exp_I_mul_involution hP (-(θ / 2))]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, sub_eq_add_neg]

/-- Computational-basis matrix entries of `R_n(θ)` (`main.tex:165-169`). -/
theorem rotGate_eq_matrix {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotGate n θ = Matrix.of
      ![![(Real.cos (θ / 2) : ℂ) - Complex.I * (n 2 : ℂ) * (Real.sin (θ / 2) : ℂ),
          -Complex.I * ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * (Real.sin (θ / 2) : ℂ)],
        ![-Complex.I * ((n 0 : ℂ) + Complex.I * (n 1 : ℂ)) * (Real.sin (θ / 2) : ℂ),
          (Real.cos (θ / 2) : ℂ) + Complex.I * (n 2 : ℂ) * (Real.sin (θ / 2) : ℂ)]] := by
  rw [rotGate_eq_cos_sub_sin hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring

/-- Diagonal form of `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
theorem rzGate_eq_diagonal (θ : ℝ) :
    rzGate θ = Matrix.diagonal ![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))] := by
  have hn : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [rzGate, rotGate_eq_cos_sub_sin hn]
  ext i j
  fin_cases i <;> fin_cases j
  · have h : Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) =
        Complex.cos ((θ : ℂ) / 2) - Complex.I * Complex.sin ((θ : ℂ) / 2) := by
      rw [show -(Complex.I * ((θ : ℂ) / 2)) = (-((θ : ℂ) / 2)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    simp [TauCeti.pauli_apply, h]
  · simp [TauCeti.pauli_apply]
  · simp [TauCeti.pauli_apply]
  · have h : Complex.exp (Complex.I * ((θ : ℂ) / 2)) =
        Complex.cos ((θ : ℂ) / 2) + Complex.I * Complex.sin ((θ : ℂ) / 2) := by
      rw [show Complex.I * ((θ : ℂ) / 2) = ((θ : ℂ) / 2) * Complex.I by ring, Complex.exp_mul_I]
      ring
    simp [TauCeti.pauli_apply, h]

/-- The conjugate transpose of `R_n(θ)` is `R_n(-θ)`. -/
theorem rotGate_conjTranspose (n : Fin 3 → ℝ) (θ : ℝ) :
    (rotGate n θ)ᴴ = rotGate n (-θ) := by
  unfold rotGate
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    (TauCeti.isHermitian_pauli n).eq]
  congr 2
  simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- `R_n(0) = I`. -/
@[simp]
theorem rotGate_zero (n : Fin 3 → ℝ) : rotGate n 0 = 1 := by
  simp [rotGate]

/-- Rotation gates along the same axis satisfy `R_n(θ₁ + θ₂) = R_n(θ₁) * R_n(θ₂)`. -/
theorem rotGate_add (n : Fin 3 → ℝ) (θ₁ θ₂ : ℝ) :
    rotGate n (θ₁ + θ₂) = rotGate n θ₁ * rotGate n θ₂ := by
  unfold rotGate
  have hcomm : Commute (-(Complex.I * ((θ₁ / 2 : ℝ) : ℂ)) • TauCeti.pauli n)
      (-(Complex.I * ((θ₂ / 2 : ℝ) : ℂ)) • TauCeti.pauli n) :=
    (Commute.refl (TauCeti.pauli n)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- Every single-qubit rotation gate `R_n(θ)` is unitary. -/
theorem rotGate_mem_unitaryGroup (n : Fin 3 → ℝ) (θ : ℝ) :
    rotGate n θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rotGate_conjTranspose,
    ← rotGate_add, add_neg_cancel, rotGate_zero]

/-- Every single-qubit rotation gate `R_n(θ)` along a unit axis lies in `SU(2)`. -/
theorem rotGate_mem_specialUnitaryGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rotGate n θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨rotGate_mem_unitaryGroup n θ, ?_⟩
  change (rotGate n θ).det = 1
  rw [rotGate_eq_matrix hn, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdot : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    have h1 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hn
    exact_mod_cast (show n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 by nlinarith)
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    ((Real.cos (θ / 2) : ℂ) - Complex.I * (n 2 : ℂ) * (Real.sin (θ / 2) : ℂ)) *
        ((Real.cos (θ / 2) : ℂ) + Complex.I * (n 2 : ℂ) * (Real.sin (θ / 2) : ℂ)) -
      (-Complex.I * ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * (Real.sin (θ / 2) : ℂ)) *
        (-Complex.I * ((n 0 : ℂ) + Complex.I * (n 1 : ℂ)) * (Real.sin (θ / 2) : ℂ))
      = (Real.cos (θ / 2) : ℂ) ^ 2 -
          Complex.I ^ 2 * ((n 0 : ℂ) ^ 2 - Complex.I ^ 2 * (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) *
            (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
    _ = (Real.cos (θ / 2) : ℂ) ^ 2 +
          ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) * (Real.sin (θ / 2) : ℂ) ^ 2 := by
        rw [hi]; ring
    _ = 1 := by rw [hdot, one_mul, hcs]

/-- Every `R_z(θ)` is unitary. -/
theorem rzGate_mem_unitaryGroup (θ : ℝ) : rzGate θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  rotGate_mem_unitaryGroup ![0, 0, 1] θ

end ExponentialAndRotations

section MatrixNorms

/-- Variational characterization of the operator norm (`main.tex:180`):
`‖A‖ = max_{‖φ‖ = 1} √(Re ⟨φ, Aᴴ A φ⟩)`. -/
theorem l2_opNorm_eq_max_sqrt_inner {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℂ) :
    (∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
        Real.sqrt (inner ℂ v ((Aᴴ * A).toEuclideanLin v)).re ≤ ‖A‖) ∧
      ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
        Real.sqrt (inner ℂ v ((Aᴴ * A).toEuclideanLin v)).re = ‖A‖ := by
  classical
  have hinner : ∀ v : EuclideanSpace ℂ n,
      (inner ℂ v ((Aᴴ * A).toEuclideanLin v)).re = ‖A.toEuclideanLin v‖ ^ 2 := by
    intro v
    have h1 : inner ℂ v ((Aᴴ * A).toEuclideanLin v) =
        inner ℂ (A.toEuclideanLin v) (A.toEuclideanLin v) := by
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
      have hcomp : (Aᴴ * A).toEuclideanLin v = Aᴴ.toEuclideanLin (A.toEuclideanLin v) := by
        change Matrix.toLpLin 2 2 (Aᴴ * A) v = Matrix.toLpLin 2 2 Aᴴ (Matrix.toLpLin 2 2 A v)
        rw [Matrix.toLpLin_mul_same]
        rfl
      rw [hcomp, hadj]
      exact LinearMap.adjoint_inner_right _ _ _
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  constructor
  · intro v hv
    rw [hinner v, Real.sqrt_sq (norm_nonneg _)]
    have hmv : A.toEuclideanLin v = (EuclideanSpace.equiv m ℂ).symm (A *ᵥ v.ofLp) := rfl
    calc
      ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
        rw [hmv]
        exact Matrix.l2_opNorm_mulVec A v
      _ = ‖A‖ := by rw [hv, mul_one]
  · obtain ⟨v, hv1, _, hvA⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
    exact ⟨v, hv1, by rw [hinner v, Real.sqrt_sq (norm_nonneg _), hvA]⟩

/-- Every unitary matrix on a nonempty index type has operator norm `1`. -/
theorem l2_opNorm_eq_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ = 1 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUU]
    have h1 : (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n => (1 : ℂ)) := by
      ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.l2_opNorm_diagonal]
    simp
  nlinarith [norm_nonneg U]

/-- Left multiplication by a unitary preserves the L2 operator norm. -/
theorem l2_opNorm_unitary_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary preserves the L2 operator norm. -/
theorem l2_opNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖A * U‖ = ‖A‖ := by
  classical
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  rw [← Matrix.l2_opNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    l2_opNorm_unitary_mul hU', Matrix.l2_opNorm_conjTranspose]

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_eq_trace_re_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have htr : A.trace = ∑ i : n, (hA.isHermitian.eigenvalues i : ℂ) :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

/-- Every density matrix has trace norm equal to `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  rw [traceNorm_eq_trace_re_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

/-- Matrix Hölder inequality (`‖Tr(A B)‖ ≤ ‖A‖₁ ‖B‖`), used in Eq.
and Remark `\ref{remark:triangle}`. -/
theorem norm_trace_mul_le_traceNorm_mul_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ A.traceNorm * ‖B‖ := by
  obtain ⟨U, hU, hpolar⟩ := A.exists_unitary_polar
  set M : Matrix n n ℂ := CFC.sqrt (Aᴴ * A) with hMdef
  have hMpsd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hM : M.IsHermitian := hMpsd.isHermitian
  let V : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hM.eigenvectorUnitary.2
  have hV' : Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hV
  have hspec : M = V * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Vᴴ := by
    simpa [V, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  set C : Matrix n n ℂ := Vᴴ * B * U * V
  have htr : (A * B).trace = ∑ i : n, (hM.eigenvalues i : ℂ) * C i i := by
    calc
      (A * B).trace = (U * M * B).trace := by rw [← hpolar, hMdef]
      _ = (M * (B * U)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
      _ = (V * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Vᴴ * (B * U)).trace := by
          exact congrArg (fun X => (X * (B * U)).trace) hspec
      _ = (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * C).trace := by
          rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
          simp [C, Matrix.mul_assoc]
      _ = ∑ i : n, (hM.eigenvalues i : ℂ) * C i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hCnorm : ‖C‖ = ‖B‖ := by
    dsimp only [C]
    rw [l2_opNorm_mul_unitary _ hV, l2_opNorm_mul_unitary _ hU, l2_opNorm_unitary_mul hV']
  have hMtr : A.traceNorm = ∑ i : n, hM.eigenvalues i := by
    rw [Matrix.traceNorm]
    have htrM : M.trace = ∑ i : n, (hM.eigenvalues i : ℂ) := hM.trace_eq_sum_eigenvalues
    simpa [M] using congrArg Complex.re htrM
  rw [htr, hMtr, Finset.sum_mul]
  calc
    ‖∑ i : n, (hM.eigenvalues i : ℂ) * C i i‖
      ≤ ∑ i : n, ‖(hM.eigenvalues i : ℂ) * C i i‖ := norm_sum_le _ _
    _ = ∑ i : n, hM.eigenvalues i * ‖C i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hMpsd.eigenvalues_nonneg i)]
    _ ≤ ∑ i : n, hM.eigenvalues i * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hMpsd.eigenvalues_nonneg i)
        rw [← hCnorm]
        exact Matrix.norm_apply_le_l2_opNorm C i i

/-- Three-factor trace-norm inequality `‖A B C‖₁ ≤ ‖A‖ ‖B‖₁ ‖C‖`
(Remark `\ref{remark:triangle}`, `main.tex:612`). -/
theorem traceNorm_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    (A * B * C).traceNorm ≤ ‖A‖ * B.traceNorm * ‖C‖ := by
  by_cases hn : IsEmpty n
  · have hzero : A * B * C = 0 := Matrix.ext fun i => isEmptyElim i
    have hB0 : B = 0 := Matrix.ext fun i => isEmptyElim i
    rw [hzero, hB0, Matrix.traceNorm_zero]
    simp
  · rw [not_isEmpty_iff] at hn
    obtain ⟨U, hU, hmax, _⟩ := (A * B * C).traceNorm_eq_max_re_trace
    have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hU
    have htr : (Uᴴ * (A * B * C)).trace = (B * (C * Uᴴ * A)).trace := by
      calc
        (Uᴴ * (A * B * C)).trace = ((Uᴴ * A) * (B * C)).trace := by simp [Matrix.mul_assoc]
        _ = ((B * C) * (Uᴴ * A)).trace := Matrix.trace_mul_comm _ _
        _ = (B * (C * Uᴴ * A)).trace := by simp [Matrix.mul_assoc]
    calc
      (A * B * C).traceNorm = (Uᴴ * (A * B * C)).trace.re := hmax.symm
      _ ≤ ‖(Uᴴ * (A * B * C)).trace‖ := Complex.re_le_norm _
      _ = ‖(B * (C * Uᴴ * A)).trace‖ := by rw [htr]
      _ ≤ B.traceNorm * ‖C * Uᴴ * A‖ := norm_trace_mul_le_traceNorm_mul_l2_opNorm B (C * Uᴴ * A)
      _ ≤ B.traceNorm * (‖C * Uᴴ‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul (C * Uᴴ) A) (Matrix.traceNorm_nonneg B)
      _ = B.traceNorm * (‖C‖ * ‖A‖) := by rw [l2_opNorm_mul_unitary C hU']
      _ = ‖A‖ * B.traceNorm * ‖C‖ := by ring

end MatrixNorms

end Papers.arxiv_2301_04150
