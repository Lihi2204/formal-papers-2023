module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader El Makouri, Abdallah Slaoui,
   Rachid Ahl Laamara, "Monitored non-adiabatic and coherent-controlled quantum unital Otto heat
   engines: First four cumulants", arXiv:2305.10285 (v1), https://arxiv.org/abs/2305.10285v1, DOI:
   https://doi.org/10.1103/PhysRevE.108.044114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10285/README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Definitions for the Monitored Quantum Unital Otto Engine

Defines the single-qubit two-level Hamiltonians, Gibbs thermal equilibrium states, expansion and
compression unitaries, arbitrary and unital qubit quantum channels, Pauli channels, the two-point
measurement 16-path probability measure, and closed-form characteristic functions and cumulants.

## Main declarations
* `Papers.arxiv_2305_10285.pauliMat`, `Papers.arxiv_2305_10285.basisProj`,
  `Papers.arxiv_2305_10285.twoLevelHam`, `Papers.arxiv_2305_10285.gibbsPop`
* `Papers.arxiv_2305_10285.transProbU`, `Papers.arxiv_2305_10285.transProbV`,
  `Papers.arxiv_2305_10285.transProbChannel`, `Papers.arxiv_2305_10285.deltaOf`,
  `Papers.arxiv_2305_10285.zetaOf`, `Papers.arxiv_2305_10285.thetaOf`,
  `Papers.arxiv_2305_10285.hParamOf`, `Papers.arxiv_2305_10285.pauliChannel`
* `Papers.arxiv_2305_10285.CyclePath`, `Papers.arxiv_2305_10285.pathProb`,
  `Papers.arxiv_2305_10285.pathMeasure`, `Papers.arxiv_2305_10285.ottoCharFun`
* `Papers.arxiv_2305_10285.chiArbitrary`, `Papers.arxiv_2305_10285.chiUnital`,
  `Papers.arxiv_2305_10285.avgQM`, `Papers.arxiv_2305_10285.varQM`,
  `Papers.arxiv_2305_10285.avgQT`, `Papers.arxiv_2305_10285.avgW`,
  `Papers.arxiv_2305_10285.varW`

## Source correspondence
* `ElMakouri-Slaoui-AhlLaamara.tex` Sections II.A–II.D and Appendix A.

## Formalization Notes
* Section II.C states every unital qubit map has the diagonal Pauli form
  `∑ i, p_i σ_i (·) σ_i†` in the fixed `H_2` eigenbasis; `exists_unital_not_pauliChannel` exhibits
  a unital qubit quantum channel outside this diagonal subclass (only up to pre/post unitaries).
-/

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace Papers.arxiv_2305_10285

/-! ### Pauli matrices, two-level Hamiltonians, and Gibbs initial states -/

/-- The four `2 × 2` Pauli matrices `σ₀ = I, σ₁, σ₂, σ₃`, constructed via `TauCeti.pauli`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0]
  | 3 => TauCeti.pauli ![0, 0, 1]

lemma pauliMat_zero : pauliMat 0 = 1 := rfl
lemma pauliMat_one : pauliMat 1 = TauCeti.pauli ![1, 0, 0] := rfl
lemma pauliMat_two : pauliMat 2 = TauCeti.pauli ![0, 1, 0] := rfl
lemma pauliMat_three : pauliMat 3 = TauCeti.pauli ![0, 0, 1] := rfl

/-- Each Pauli matrix `pauliMat i` is Hermitian (`σᵢᴴ = σᵢ`). -/
lemma isHermitian_pauliMat (i : Fin 4) : (pauliMat i).IsHermitian := by
  fin_cases i
  · exact isHermitian_one
  · exact TauCeti.isHermitian_pauli ![1, 0, 0]
  · exact TauCeti.isHermitian_pauli ![0, 1, 0]
  · exact TauCeti.isHermitian_pauli ![0, 0, 1]

/-- Each Pauli matrix squares to the identity: `σᵢ * σᵢ = 1`. -/
@[simp]
lemma pauliMat_mul_self (i : Fin 4) : pauliMat i * pauliMat i = 1 := by
  fin_cases i
  · simp [pauliMat_zero]
  · change pauliMat 1 * pauliMat 1 = 1
    rw [pauliMat_one, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  · change pauliMat 2 * pauliMat 2 = 1
    rw [pauliMat_two, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  · change pauliMat 3 * pauliMat 3 = 1
    rw [pauliMat_three, TauCeti.pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]

/-- Each Pauli matrix is unitary: `pauliMat i ∈ Matrix.unitaryGroup (Fin 2) ℂ`. -/
lemma pauliMat_mem_unitaryGroup (i : Fin 4) :
    pauliMat i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hh := (isHermitian_pauliMat i).eq
  simp [star_eq_conjTranspose, hh]

/-- Basis-rotated Pauli matrices `B σᵢ Bᴴ` in an orthonormal eigenbasis `B ∈ U(2)`. -/
def rotatedPauli (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  B.1 * pauliMat i * B.1ᴴ

lemma rotatedPauli_def (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 4) :
    rotatedPauli B i = B.1 * pauliMat i * B.1ᴴ := rfl

/-- Energy level signs `+1` (index `0`, excited `|+⟩`) and `-1` (index `1`, ground `|-⟩`). -/
def levelSign : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

@[simp] lemma levelSign_zero : levelSign 0 = 1 := rfl
@[simp] lemma levelSign_one : levelSign 1 = -1 := rfl

/-- Rank-1 orthogonal projection `|i⟩_B⟨i|` onto the `i`-th eigenstate of `B ∈ U(2)`. -/
def basisProj (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  B.1 * Matrix.single i i 1 * B.1ᴴ

lemma basisProj_def (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    basisProj B i = B.1 * Matrix.single i i 1 * B.1ᴴ := rfl

lemma unitary_mul_conjTranspose (B : Matrix.unitaryGroup (Fin 2) ℂ) :
    B.1 * B.1ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp B.2
  simpa [star_eq_conjTranspose] using h

lemma unitary_conjTranspose_mul (B : Matrix.unitaryGroup (Fin 2) ℂ) :
    B.1ᴴ * B.1 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp B.2
  simpa [star_eq_conjTranspose] using h

/-- The rank-1 projections onto `|+⟩_B` and `|-⟩_B` sum to the identity `1`. -/
@[simp]
lemma basisProj_zero_add_one (B : Matrix.unitaryGroup (Fin 2) ℂ) :
    basisProj B 0 + basisProj B 1 = 1 := by
  have h1 : Matrix.single (0 : Fin 2) 0 (1 : ℂ) + Matrix.single 1 1 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  calc basisProj B 0 + basisProj B 1
      = B.1 * (Matrix.single 0 0 1 + Matrix.single 1 1 1) * B.1ᴴ := by
        simp only [basisProj_def, Matrix.mul_add, Matrix.add_mul]
    _ = B.1 * 1 * B.1ᴴ := by rw [h1]
    _ = 1 := by rw [Matrix.mul_one, unitary_mul_conjTranspose]

/-- Every eigenbasis projector `basisProj B i` is positive semidefinite. -/
lemma posSemidef_basisProj (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    (basisProj B i).PosSemidef := by
  have hs : (Matrix.single i i (1 : ℂ)).PosSemidef := by
    have heq : Matrix.single i i (1 : ℂ) =
        Matrix.vecMulVec (fun j ↦ if j = i then (1 : ℂ) else 0)
          (star fun j ↦ if j = i then (1 : ℂ) else 0) := by
      ext a b
      simp [Matrix.vecMulVec_apply, Matrix.single_apply, eq_comm]
      aesop
    rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  rw [basisProj_def]
  exact hs.mul_mul_conjTranspose_same B.1

/-- Every eigenbasis projector `basisProj B i` is a pure density matrix. -/
lemma isDensityMatrix_basisProj (B : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    (basisProj B i).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_basisProj B i, ?_⟩
  rw [basisProj_def, Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
  simp [Matrix.trace]

/-- Two-level qubit Hamiltonian `H = ν (|+⟩_B⟨+| - |-⟩_B⟨-|)` in eigenbasis `B ∈ U(2)`. -/
def twoLevelHam (B : Matrix.unitaryGroup (Fin 2) ℂ) (ν : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (ν : ℂ) • (basisProj B 0 - basisProj B 1)

lemma twoLevelHam_def (B : Matrix.unitaryGroup (Fin 2) ℂ) (ν : ℝ) :
    twoLevelHam B ν = (ν : ℂ) • (basisProj B 0 - basisProj B 1) := rfl

lemma twoLevelHam_eq_rotatedPauli (B : Matrix.unitaryGroup (Fin 2) ℂ) (ν : ℝ) :
    twoLevelHam B ν = (ν : ℂ) • rotatedPauli B 3 := by
  have hdiag : Matrix.single (0 : Fin 2) 0 (1 : ℂ) - Matrix.single 1 1 1 = pauliMat 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat_three, TauCeti.pauli_apply]
  rw [twoLevelHam_def, rotatedPauli_def, ← hdiag]
  simp only [basisProj_def, Matrix.mul_sub, Matrix.sub_mul]

lemma isHermitian_twoLevelHam (B : Matrix.unitaryGroup (Fin 2) ℂ) (ν : ℝ) :
    (twoLevelHam B ν).IsHermitian := by
  rw [twoLevelHam_eq_rotatedPauli, rotatedPauli_def]
  have hσ : (pauliMat 3).IsHermitian := isHermitian_pauliMat 3
  have hconj : (B.1 * pauliMat 3 * B.1ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hσ.eq, Matrix.mul_assoc]
  have hsa : IsSelfAdjoint (ν : ℂ) := by simp [IsSelfAdjoint]
  exact hconj.smul hsa

/-- Partition function `Z = 2 cosh(β ν)` of the two-level Hamiltonian `±ν` at inverse
temperature `β`. -/
def partitionFn (β ν : ℝ) : ℝ := 2 * Real.cosh (β * ν)

lemma partitionFn_def (β ν : ℝ) : partitionFn β ν = 2 * Real.cosh (β * ν) := rfl

lemma partitionFn_pos (β ν : ℝ) : 0 < partitionFn β ν := by
  rw [partitionFn_def]
  positivity

/-- Initial Gibbs populations `e^{-β ν} / Z` (`i = 0`) and `e^{β ν} / Z` (`i = 1`). -/
def gibbsPop (β ν : ℝ) (i : Fin 2) : ℝ :=
  Real.exp (-(levelSign i * β * ν)) / partitionFn β ν

lemma gibbsPop_def (β ν : ℝ) (i : Fin 2) :
    gibbsPop β ν i = Real.exp (-(levelSign i * β * ν)) / partitionFn β ν := rfl

@[simp] lemma gibbsPop_zero (β ν : ℝ) :
    gibbsPop β ν 0 = Real.exp (-(β * ν)) / (2 * Real.cosh (β * ν)) := by
  simp [gibbsPop_def, partitionFn_def]

@[simp] lemma gibbsPop_one (β ν : ℝ) :
    gibbsPop β ν 1 = Real.exp (β * ν) / (2 * Real.cosh (β * ν)) := by
  simp [gibbsPop_def, partitionFn_def]

lemma gibbsPop_nonneg (β ν : ℝ) (i : Fin 2) : 0 ≤ gibbsPop β ν i :=
  div_nonneg (Real.exp_nonneg _) (partitionFn_pos β ν).le

lemma gibbsPop_zero_add_one (β ν : ℝ) :
    gibbsPop β ν 0 + gibbsPop β ν 1 = 1 := by
  simp only [gibbsPop_zero, gibbsPop_one, ← add_div]
  rw [Real.cosh_eq, add_comm (Real.exp (-(β * ν)))]
  have hpos : Real.exp (β * ν) + Real.exp (-(β * ν)) ≠ 0 := by positivity
  field_simp [hpos]

lemma gibbsPop_one_sub_zero (β ν : ℝ) :
    gibbsPop β ν 1 - gibbsPop β ν 0 = Real.tanh (β * ν) := by
  simp only [gibbsPop_zero, gibbsPop_one, ← sub_div, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp (β * ν) + Real.exp (-(β * ν)) ≠ 0 := by positivity
  field_simp [hpos]

/-- Explicit spectral representation of `Matrix.gibbsDensity (twoLevelHam B ν) β⁻¹` in basis `B`
for all nonzero inverse temperatures `β ≠ 0` (including `β < 0`). -/
lemma gibbsDensity_twoLevelHam (B : Matrix.unitaryGroup (Fin 2) ℂ) (β ν : ℝ) (hβ : β ≠ 0) :
    Matrix.gibbsDensity (twoLevelHam B ν) β⁻¹ =
      B.1 * Matrix.diagonal (fun i ↦ (gibbsPop β ν i : ℂ)) * B.1ᴴ := by
  let uB : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨B.1, B.1ᴴ, unitary_mul_conjTranspose B, unitary_conjTranspose_mul B⟩
  have harg : -((β⁻¹)⁻¹ • twoLevelHam B ν) =
      (uB : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i ↦ ((-(levelSign i * β * ν) : ℝ) : ℂ)) *
        ((uB⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hbinv : (β⁻¹)⁻¹ = β :=
      mul_left_cancel₀ (inv_ne_zero hβ)
        (by rw [mul_inv_cancel₀ (inv_ne_zero hβ), inv_mul_cancel₀ hβ])
    rw [hbinv, twoLevelHam_def]
    have hsub : Matrix.single (0 : Fin 2) 0 (1 : ℂ) - Matrix.single 1 1 1 =
        Matrix.diagonal ![(1 : ℂ), -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmulsub : B.1 * Matrix.single 0 0 (1 : ℂ) * B.1ᴴ - B.1 * Matrix.single 1 1 1 * B.1ᴴ =
        B.1 * (Matrix.single 0 0 1 - Matrix.single 1 1 1) * B.1ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [basisProj_def, basisProj_def, hmulsub, hsub]
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, uB, Units.inv_mk]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hexp : NormedSpace.exp (-((β⁻¹)⁻¹ • twoLevelHam B ν)) =
      B.1 * Matrix.diagonal (fun i ↦ (Real.exp (-(levelSign i * β * ν)) : ℂ)) * B.1ᴴ := by
    rw [harg, Matrix.exp_units_conj, Matrix.exp_diagonal]
    change B.1 * Matrix.diagonal (NormedSpace.exp _) * B.1ᴴ = _
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  have htr : RCLike.re (NormedSpace.exp (-((β⁻¹)⁻¹ • twoLevelHam B ν))).trace =
      partitionFn β ν := by
    rw [hexp, Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp only [Fin.sum_univ_two, levelSign_zero, levelSign_one, one_mul, neg_one_mul,
      ← Complex.ofReal_add, RCLike.re_to_complex, Complex.ofReal_re, partitionFn_def,
      Real.cosh_eq]
    ring_nf
  rw [Matrix.gibbsDensity_def, htr, hexp, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, Complex.real_smul, gibbsPop_def, div_eq_inv_mul]

/-! ### Stroke transition probabilities, Pauli channels, and unitality -/

/-- Transition probability `|⟨m|₂ U |n⟩₁|²` under the expansion unitary `U`. -/
def transProbU (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) (n m : Fin 2) : ℝ :=
  ‖(B₂.1ᴴ * U.1 * B₁.1) m n‖ ^ 2

lemma transProbU_def (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) (n m : Fin 2) :
    transProbU B₁ B₂ U n m = ‖(B₂.1ᴴ * U.1 * B₁.1) m n‖ ^ 2 := rfl

/-- Non-adiabatic expansion parameter `δ = |⟨+|₂ U |-⟩₁|²`. -/
def deltaOf (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ :=
  transProbU B₁ B₂ U 1 0

lemma deltaOf_def (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) :
    deltaOf B₁ B₂ U = transProbU B₁ B₂ U 1 0 := rfl

/-- Transition probability `|⟨l|₁ V |k⟩₂|²` under the compression unitary `V`. -/
def transProbV (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) (k l : Fin 2) : ℝ :=
  ‖(B₁.1ᴴ * V.1 * B₂.1) l k‖ ^ 2

lemma transProbV_def (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) (k l : Fin 2) :
    transProbV B₁ B₂ V k l = ‖(B₁.1ᴴ * V.1 * B₂.1) l k‖ ^ 2 := rfl

/-- Non-adiabatic compression parameter `ζ = |⟨+|₁ V |-⟩₂|²`. -/
def zetaOf (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ :=
  transProbV B₁ B₂ V 1 0

lemma zetaOf_def (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) :
    zetaOf B₁ B₂ V = transProbV B₁ B₂ V 1 0 := rfl

private lemma unitary_two_normSq_rows_cols (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖W.1 0 0‖ ^ 2 + ‖W.1 0 1‖ ^ 2 = 1 ∧ ‖W.1 1 0‖ ^ 2 + ‖W.1 1 1‖ ^ 2 = 1 ∧
      ‖W.1 0 0‖ ^ 2 + ‖W.1 1 0‖ ^ 2 = 1 ∧ ‖W.1 0 1‖ ^ 2 + ‖W.1 1 1‖ ^ 2 = 1 := by
  have h1 := unitary_mul_conjTranspose W
  have h2 := unitary_conjTranspose_mul W
  have hmul (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcmul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, hmul]
  have c00' : ‖W.1 0 0‖ ^ 2 + ‖W.1 0 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re (congrFun₂ h1 0 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ite_true, Complex.one_re, Complex.add_re] at this
    rwa [hmul, hmul] at this
  have c11' : ‖W.1 1 0‖ ^ 2 + ‖W.1 1 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re (congrFun₂ h1 1 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ite_true, Complex.one_re, Complex.add_re] at this
    rwa [hmul, hmul] at this
  have d00' : ‖W.1 0 0‖ ^ 2 + ‖W.1 1 0‖ ^ 2 = 1 := by
    have := congrArg Complex.re (congrFun₂ h2 0 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ite_true, Complex.one_re, Complex.add_re] at this
    rwa [hcmul, hcmul] at this
  have d11' : ‖W.1 0 1‖ ^ 2 + ‖W.1 1 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re (congrFun₂ h2 1 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply,
      ite_true, Complex.one_re, Complex.add_re] at this
    rwa [hcmul, hcmul] at this
  exact ⟨c00', c11', d00', d11'⟩

private lemma unitary_conj_mem (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) :
    B₂.1ᴴ * U.1 * B₁.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  let b2 : Matrix.unitaryGroup (Fin 2) ℂ := ⟨B₂.1ᴴ, by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_eq_conjTranspose] using unitary_conjTranspose_mul B₂⟩
  exact (b2 * U * B₁).2

lemma deltaOf_nonneg (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) : 0 ≤ deltaOf B₁ B₂ U :=
  sq_nonneg _

lemma deltaOf_le_one (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) : deltaOf B₁ B₂ U ≤ 1 := by
  let W : Matrix.unitaryGroup (Fin 2) ℂ := ⟨_, unitary_conj_mem B₁ B₂ U⟩
  have ⟨h0, _, _, _⟩ := unitary_two_normSq_rows_cols W
  dsimp [W] at h0
  have hn : 0 ≤ ‖(B₂.1ᴴ * U.1 * B₁.1) 0 0‖ ^ 2 := sq_nonneg _
  rw [deltaOf_def, transProbU_def]
  linarith

lemma transProbU_eq (B₁ B₂ U : Matrix.unitaryGroup (Fin 2) ℂ) (n m : Fin 2) :
    transProbU B₁ B₂ U n m =
      if n = m then 1 - deltaOf B₁ B₂ U else deltaOf B₁ B₂ U := by
  let W : Matrix.unitaryGroup (Fin 2) ℂ := ⟨_, unitary_conj_mem B₁ B₂ U⟩
  have ⟨h0, h1, h2, h3⟩ := unitary_two_normSq_rows_cols W
  dsimp [W] at h0 h1 h2 h3
  rw [transProbU_def, deltaOf_def, transProbU_def]
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    linarith

lemma zetaOf_nonneg (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) : 0 ≤ zetaOf B₁ B₂ V :=
  sq_nonneg _

lemma zetaOf_le_one (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) : zetaOf B₁ B₂ V ≤ 1 :=
  deltaOf_le_one B₂ B₁ V

lemma transProbV_eq (B₁ B₂ V : Matrix.unitaryGroup (Fin 2) ℂ) (k l : Fin 2) :
    transProbV B₁ B₂ V k l =
      if k = l then 1 - zetaOf B₁ B₂ V else zetaOf B₁ B₂ V :=
  transProbU_eq B₂ B₁ V k l

/-- Channel transition probability `⟨k|₂ Φ(|m⟩₂⟨m|₂) |k⟩₂` of a qubit channel `Φ`. -/
def transProbChannel (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (m k : Fin 2) : ℝ :=
  Complex.re ((B₂.1ᴴ * Φ (basisProj B₂ m) * B₂.1) k k)

lemma transProbChannel_def (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (m k : Fin 2) :
    transProbChannel B₂ Φ m k =
      Complex.re ((B₂.1ᴴ * Φ (basisProj B₂ m) * B₂.1) k k) := rfl

/-- Channel flip probability `θ = ⟨-|₂ Φ(|+⟩₂⟨+|₂) |-⟩₂`. -/
def thetaOf (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  transProbChannel B₂ Φ 0 1

lemma thetaOf_def (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    thetaOf B₂ Φ = transProbChannel B₂ Φ 0 1 := rfl

/-- Non-unitality parameter `h = ⟨-|₂ Φ(I) |-⟩₂`, equal to `1` whenever `Φ 1 = 1`. -/
def hParamOf (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.re ((B₂.1ᴴ * Φ 1 * B₂.1) 1 1)

lemma hParamOf_def (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    hParamOf B₂ Φ = Complex.re ((B₂.1ᴴ * Φ 1 * B₂.1) 1 1) := rfl

lemma hParamOf_eq_one (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} (hun : Φ 1 = 1) :
    hParamOf B₂ Φ = 1 := by
  rw [hParamOf_def, hun, Matrix.mul_one, unitary_conjTranspose_mul]
  simp

lemma transProbChannel_nonneg (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (m k : Fin 2) :
    0 ≤ transProbChannel B₂ Φ m k := by
  have hpsd : (Φ (basisProj B₂ m)).PosSemidef :=
    hΦ.isPositiveMap (posSemidef_basisProj B₂ m)
  have hconj : (B₂.1ᴴ * Φ (basisProj B₂ m) * B₂.1).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      hpsd.mul_mul_conjTranspose_same B₂.1ᴴ
  have hdiag : (0 : ℂ) ≤ (B₂.1ᴴ * Φ (basisProj B₂ m) * B₂.1) k k := hconj.diag_nonneg
  exact (Complex.nonneg_iff.mp hdiag).1

lemma transProbChannel_sum_eq_one (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (m : Fin 2) :
    transProbChannel B₂ Φ m 0 + transProbChannel B₂ Φ m 1 = 1 := by
  have htr : (B₂.1ᴴ * Φ (basisProj B₂ m) * B₂.1).trace = 1 := by
    rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul,
      hΦ.isTracePreservingMap (basisProj B₂ m), (isDensityMatrix_basisProj B₂ m).trace]
  have hre := congrArg Complex.re htr
  simpa [transProbChannel_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hre

lemma transProbChannel_one_add_one (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    transProbChannel B₂ Φ 0 1 + transProbChannel B₂ Φ 1 1 = hParamOf B₂ Φ := by
  simp only [transProbChannel_def, hParamOf_def, ← Complex.add_re, ← Matrix.add_apply,
    ← Matrix.add_mul, ← Matrix.mul_add, ← map_add, basisProj_zero_add_one]

lemma transProbChannel_eq (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (m k : Fin 2) :
    transProbChannel B₂ Φ m k =
      match m, k with
      | 0, 0 => 1 - thetaOf B₂ Φ
      | 0, 1 => thetaOf B₂ Φ
      | 1, 1 => hParamOf B₂ Φ - thetaOf B₂ Φ
      | 1, 0 => 1 - hParamOf B₂ Φ + thetaOf B₂ Φ := by
  have hs0 := transProbChannel_sum_eq_one B₂ hΦ 0
  have hs1 := transProbChannel_sum_eq_one B₂ hΦ 1
  have hs2 := transProbChannel_one_add_one B₂ Φ
  rw [thetaOf_def]
  fin_cases m <;> fin_cases k <;> simp only [Fin.isValue] <;> dsimp <;> linarith

lemma thetaOf_nonneg (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) : 0 ≤ thetaOf B₂ Φ :=
  transProbChannel_nonneg B₂ hΦ 0 1

lemma thetaOf_le_one (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) : thetaOf B₂ Φ ≤ 1 := by
  have hs := transProbChannel_sum_eq_one B₂ hΦ 0
  have hn := transProbChannel_nonneg B₂ hΦ 0 0
  rw [thetaOf_def]; linarith

private lemma diag_conj_single (A : Matrix (Fin 2) (Fin 2) ℂ) (m k : Fin 2) :
    Complex.re ((A * Matrix.single m m (1 : ℂ) * Aᴴ) k k) = ‖A k m‖ ^ 2 := by
  have h : (A * Matrix.single m m (1 : ℂ) * Aᴴ) k k = A k m * star (A k m) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · rw [Matrix.mul_apply, Finset.sum_eq_single m]
      · simp [Matrix.conjTranspose_apply]
      · intro y _ hy; rw [Matrix.single_apply]; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro x _ hx
      have h0 : (A * Matrix.single m m (1 : ℂ)) k x = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by rw [Matrix.single_apply]; simp [Ne.symm hx]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ m)).elim
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma transProbChannel_kraus (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin 2) (Fin 2) ℂ) (m k : Fin 2) :
    transProbChannel B₂ (Matrix.krausChannel K) m k =
      ∑ j : ι, ‖(B₂.1ᴴ * K j * B₂.1) k m‖ ^ 2 := by
  rw [transProbChannel_def, Matrix.krausChannel_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hM : B₂.1ᴴ * (K j * basisProj B₂ m * (K j)ᴴ) * B₂.1 =
      (B₂.1ᴴ * K j * B₂.1) * Matrix.single m m 1 * (B₂.1ᴴ * K j * B₂.1)ᴴ := by
    rw [basisProj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hM, diag_conj_single]

/-- Backward channel `Φ† = Matrix.adjointMap Φ` is a quantum channel whenever `Φ` is a unital
quantum channel (`Φ 1 = 1`), and its flip probability equals `thetaOf B₂ Φ`. -/
lemma isQuantumChannel_adjointMap_of_unital
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hun : Φ 1 = 1) :
    Matrix.IsQuantumChannel (Matrix.adjointMap Φ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hid : Matrix.idTensorMap (Fin k) (Matrix.adjointMap Φ) =
        Matrix.adjointMap (Matrix.idTensorMap (Fin k) Φ) := by
      ext Y ⟨a, i⟩ ⟨b, j⟩
      have hsub_single (y x : Fin k) :
          (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (y, ·) (x, ·) =
            if y = b ∧ x = a then Matrix.single j i (1 : ℂ) else 0 := by
        ext r s
        rw [Matrix.submatrix_apply]
        by_cases hy : y = b <;> by_cases hx : x = a
        · subst hy hx; simp [Matrix.single_apply]
        · rw [Matrix.single_apply]; simp [hx, Ne.symm hx]
        · rw [Matrix.single_apply]; simp [hy, Ne.symm hy]
        · rw [Matrix.single_apply]; simp [hy, Ne.symm hy]
      have hcol (x : Fin k) (r : Fin 2) :
          (∑ y : Fin k, ∑ s : Fin 2,
            Y (x, r) (y, s) * (Matrix.idTensorMap (Fin k) Φ
              (Matrix.single (b, j) (a, i) 1)) (y, s) (x, r)) =
            if x = a then
              ∑ s : Fin 2, Y (a, r) (b, s) * Φ (Matrix.single j i 1) s r else 0 := by
        by_cases hx : x = a
        · subst hx
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [Matrix.idTensorMap_apply, hsub_single, and_self, ↓reduceIte]
          · intro y _ hy
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            simp only [Matrix.idTensorMap_apply, hsub_single, hy, false_and, ↓reduceIte,
              map_zero, Matrix.zero_apply, mul_zero]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
          simp only [Matrix.idTensorMap_apply, hsub_single, hx, and_false, ↓reduceIte,
            map_zero, Matrix.zero_apply, mul_zero]
      rw [Matrix.idTensorMap_apply, Matrix.adjointMap_apply, Matrix.adjointMap_apply,
        Matrix.trace, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hcol]
      rw [Finset.sum_eq_single a]
      · simp only [ite_true]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rfl
      · intro x _ hx
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [hx, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hid]
    exact Matrix.IsPositiveMap.adjointMap (hΦ.isCompletelyPositiveMap k) hX
  · have := Matrix.trace_mul_adjointMap_eq Φ A 1
    rw [Matrix.mul_one, hun, Matrix.mul_one] at this
    exact this

private lemma conj_diag_eq_trace_mul_basisProj (B : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) :
    (B.1ᴴ * M * B.1) k k = (M * basisProj B k).trace := by
  have h := (Matrix.trace_mul_single (B.1ᴴ * M * B.1) k k (1 : ℂ)).symm
  simp only [MulOpposite.op_one, one_smul] at h
  rw [h, basisProj_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm B.1ᴴ]
  simp only [Matrix.mul_assoc]

lemma thetaOf_adjointMap_of_unital (B₂ : Matrix.unitaryGroup (Fin 2) ℂ)
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (hun : Φ 1 = 1) :
    thetaOf B₂ (Matrix.adjointMap Φ) = thetaOf B₂ Φ := by
  rw [thetaOf_def, transProbChannel_def,
    conj_diag_eq_trace_mul_basisProj B₂ (Matrix.adjointMap Φ (basisProj B₂ 0)) 1,
    Matrix.trace_mul_adjointMap_eq Φ (basisProj B₂ 0) (basisProj B₂ 1),
    Matrix.trace_mul_comm (basisProj B₂ 0) _,
    ← conj_diag_eq_trace_mul_basisProj B₂ (Φ (basisProj B₂ 1)) 0]
  have h10 : Complex.re ((B₂.1ᴴ * Φ (basisProj B₂ 1) * B₂.1) 0 0) =
      transProbChannel B₂ Φ 1 0 := rfl
  rw [h10, transProbChannel_eq B₂ hΦ 1 0, hParamOf_eq_one B₂ hun]
  ring

/-- Pauli channel `Φ(ρ) = ∑ i : Fin 4, p i • (B₂ σᵢ B₂ᴴ) ρ (B₂ σᵢ B₂ᴴ)ᴴ` (Eq. 194). -/
def pauliChannel (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) (p : Fin 4 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel fun i ↦ ((Real.sqrt (p i) : ℂ)) • rotatedPauli B₂ i

lemma pauliChannel_apply (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel B₂ p X =
      ∑ i : Fin 4, (p i : ℂ) • (rotatedPauli B₂ i * X * (rotatedPauli B₂ i)ᴴ) := by
  rw [pauliChannel, Matrix.krausChannel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul, hsq]

private lemma rotatedPauli_sq (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 4) :
    (rotatedPauli B₂ i)ᴴ * rotatedPauli B₂ i = 1 := by
  simp only [rotatedPauli_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_pauliMat i).eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B₂.1ᴴ B₂.1, unitary_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (pauliMat i) (pauliMat i), pauliMat_mul_self, Matrix.one_mul,
    unitary_mul_conjTranspose]

lemma isQuantumChannel_pauliChannel (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) :
    Matrix.IsQuantumChannel (pauliChannel B₂ p) := by
  refine Matrix.isQuantumChannel_krausChannel ?_
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
  simp_rw [Real.mul_self_sqrt (hp _), rotatedPauli_sq, ← Finset.sum_smul,
    ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

lemma pauliChannel_one (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin 4, p i = 1) :
    pauliChannel B₂ p 1 = 1 := by
  rw [pauliChannel_apply B₂ hp 1]
  have hsq (i : Fin 4) : rotatedPauli B₂ i * 1 * (rotatedPauli B₂ i)ᴴ = 1 := by
    rw [Matrix.mul_one]
    have hh : (rotatedPauli B₂ i)ᴴ = rotatedPauli B₂ i := by
      rw [rotatedPauli_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (isHermitian_pauliMat i).eq, Matrix.mul_assoc]
    calc rotatedPauli B₂ i * (rotatedPauli B₂ i)ᴴ
        = (rotatedPauli B₂ i)ᴴ * rotatedPauli B₂ i := by rw [hh]
      _ = 1 := rotatedPauli_sq B₂ i
  simp_rw [hsq, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

lemma thetaOf_pauliChannel (B₂ : Matrix.unitaryGroup (Fin 2) ℂ) {p : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    thetaOf B₂ (pauliChannel B₂ p) = p 1 + p 2 := by
  rw [thetaOf_def, pauliChannel, transProbChannel_kraus, Fin.sum_univ_four]
  have hnorm (i : Fin 4) :
      ‖(B₂.1ᴴ * (((Real.sqrt (p i) : ℂ) • rotatedPauli B₂ i)) * B₂.1) 1 0‖ ^ 2 =
        p i * ‖(pauliMat i) 1 0‖ ^ 2 := by
    have hconj : B₂.1ᴴ * rotatedPauli B₂ i * B₂.1 = pauliMat i := by
      rw [rotatedPauli_def]
      calc B₂.1ᴴ * (B₂.1 * pauliMat i * B₂.1ᴴ) * B₂.1
          = (B₂.1ᴴ * B₂.1) * pauliMat i * (B₂.1ᴴ * B₂.1) := by simp only [Matrix.mul_assoc]
        _ = pauliMat i := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj, Matrix.smul_apply, smul_eq_mul, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp i)]
  simp_rw [hnorm]
  have h0 : ‖(pauliMat 0) 1 0‖ ^ 2 = 0 := by simp [pauliMat_zero]
  have h1 : ‖(pauliMat 1) 1 0‖ ^ 2 = 1 := by simp [pauliMat_one, TauCeti.pauli_apply]
  have h2 : ‖(pauliMat 2) 1 0‖ ^ 2 = 1 := by simp [pauliMat_two, TauCeti.pauli_apply]
  have h3 : ‖(pauliMat 3) 1 0‖ ^ 2 = 0 := by simp [pauliMat_three, TauCeti.pauli_apply]
  rw [h0, h1, h2, h3]
  ring

/-- Counterexample showing not every unital qubit quantum channel is a diagonal Pauli channel
`pauliChannel 1 p` in the fixed `H₂` eigenbasis (cf. Section II.C wording): unitary conjugation by
a rational rotation `R ∈ SO(2) ⊂ U(2)` is a unital quantum channel yet maps `σ₃` to a matrix with
nonzero off-diagonal entry `24 / 25`, whereas every `pauliChannel 1 p` keeps `σ₃` diagonal. -/
theorem exists_unital_not_pauliChannel :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.IsQuantumChannel Φ ∧ Φ 1 = 1 ∧
        ∀ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) → Φ ≠ pauliChannel 1 p := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then 3 / 5 else -4 / 5
    else if j = 0 then 4 / 5 else 3 / 5
  have hR_unit : R ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_neg,
        map_ofNat] <;> norm_num
  have hR_mul : R * Rᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR_unit
  refine ⟨Matrix.unitaryChannel R,
    Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup hR_unit,
    by simp [Matrix.unitaryChannel_apply, hR_mul], fun p hp heq ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
    (congrArg (fun Ψ : _ →ₗ[ℂ] _ ↦ Ψ (pauliMat 3)) heq)
  have hlhs : Matrix.unitaryChannel R (pauliMat 3) 0 1 = (24 / 25 : ℂ) := by
    simp [Matrix.unitaryChannel_apply, R, pauliMat_three, TauCeti.pauli_apply,
      Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]
    norm_num
  have hterm (i : Fin 4) : (rotatedPauli 1 i * pauliMat 3 * (rotatedPauli 1 i)ᴴ) 0 1 = 0 := by
    fin_cases i <;>
      simp [rotatedPauli_def, pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three,
        TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs : pauliChannel 1 p (pauliMat 3) 0 1 = 0 := by
    rw [pauliChannel_apply 1 hp]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hterm, mul_zero,
      Finset.sum_const_zero]
  rw [hlhs, hrhs] at h01
  norm_num at h01

/-! ### TPM 16-path space, probability measure, and closed-form expressions -/

/-- Outcome `(n, m, k, l)` of the four projective measurements at `A, B, C, D`. -/
abbrev CyclePath : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Stochastic work `W = -(W₁ + W₂)` along path `(n, m, k, l)`. -/
def pathWork (ν₁ ν₂ : ℝ) (ω : CyclePath) : ℝ :=
  -((levelSign ω.2.1 * ν₂ - levelSign ω.1 * ν₁) +
    (levelSign ω.2.2.2 * ν₁ - levelSign ω.2.2.1 * ν₂))

lemma pathWork_def (ν₁ ν₂ : ℝ) (ω : CyclePath) :
    pathWork ν₁ ν₂ ω = -((levelSign ω.2.1 * ν₂ - levelSign ω.1 * ν₁) +
      (levelSign ω.2.2.2 * ν₁ - levelSign ω.2.2.1 * ν₂)) := rfl

/-- Stochastic heat `Q_M = ν_k - ν_m` absorbed from the channel along path `(n, m, k, l)`. -/
def pathHeatM (ν₂ : ℝ) (ω : CyclePath) : ℝ :=
  levelSign ω.2.2.1 * ν₂ - levelSign ω.2.1 * ν₂

lemma pathHeatM_def (ν₂ : ℝ) (ω : CyclePath) :
    pathHeatM ν₂ ω = levelSign ω.2.2.1 * ν₂ - levelSign ω.2.1 * ν₂ := rfl

/-- Joint probability `P(n, m, k, l)` of path `ω` in terms of `δ, ζ, θ, h, β, ν₁`. -/
def pathProb (β ν₁ δ ζ θ h : ℝ) (ω : CyclePath) : ℝ :=
  gibbsPop β ν₁ ω.1 *
    (if ω.1 = ω.2.1 then 1 - δ else δ) *
    (match ω.2.1, ω.2.2.1 with
      | 0, 0 => 1 - θ
      | 0, 1 => θ
      | 1, 1 => h - θ
      | 1, 0 => 1 - h + θ) *
    (if ω.2.2.1 = ω.2.2.2 then 1 - ζ else ζ)

lemma pathProb_def (β ν₁ δ ζ θ h : ℝ) (ω : CyclePath) :
    pathProb β ν₁ δ ζ θ h ω = gibbsPop β ν₁ ω.1 *
      (if ω.1 = ω.2.1 then 1 - δ else δ) *
      (match ω.2.1, ω.2.2.1 with
        | 0, 0 => 1 - θ
        | 0, 1 => θ
        | 1, 1 => h - θ
        | 1, 0 => 1 - h + θ) *
      (if ω.2.2.1 = ω.2.2.2 then 1 - ζ else ζ) := rfl

lemma pathProb_nonneg (β ν₁ : ℝ) {δ ζ θ h : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    (ω : CyclePath) :
    0 ≤ pathProb β ν₁ δ ζ θ h ω := by
  rw [pathProb_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg (gibbsPop_nonneg β ν₁ ω.1) ?_) ?_) ?_
  · split_ifs <;> linarith
  · rcases ω with ⟨_, m, k, _⟩
    fin_cases m <;> fin_cases k <;> simp <;> linarith
  · split_ifs <;> linarith

lemma sum_pathProb_eq_one (β ν₁ δ ζ θ h : ℝ) :
    ∑ ω : CyclePath, pathProb β ν₁ δ ζ θ h ω = 1 := by
  simp only [pathProb_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have hp := gibbsPop_zero_add_one β ν₁
  linarith

/-- Joint probability measure `P(W, Q_M)_F` on `CyclePath` induced by `pathProb`. -/
def pathMeasure (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) :
    Measure CyclePath :=
  (PMF.ofFintype (fun ω ↦ ENNReal.ofReal (pathProb β ν₁ δ ζ θ h ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦
      pathProb_nonneg β ν₁ hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 ω)]
    rw [sum_pathProb_eq_one, ENNReal.ofReal_one])).toMeasure

/-- `pathMeasure` is a probability measure on `CyclePath`. -/
scoped instance instIsProbabilityMeasure_pathMeasure (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ) :
    IsProbabilityMeasure (pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1) := by
  rw [pathMeasure]
  infer_instance

/-- Singleton probability mass of `pathMeasure` at path `ω`. -/
@[simp]
lemma pathMeasure_singleton (β ν₁ δ ζ θ h : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh0 : 0 ≤ h - θ) (hh1 : 0 ≤ 1 - h + θ)
    (ω : CyclePath) :
    pathMeasure β ν₁ δ ζ θ h hδ0 hδ1 hζ0 hζ1 hθ0 hθ1 hh0 hh1 {ω} =
      ENNReal.ofReal (pathProb β ν₁ δ ζ θ h ω) := by
  rw [pathMeasure, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω),
    PMF.ofFintype_apply]

/-- Characteristic function `χ(γ_W, γ_M)_F = ∑ ω P(ω) exp(i (γ_W W(ω) + γ_M Q_M(ω)))`. -/
def ottoCharFun (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) : ℂ :=
  ∑ ω : CyclePath, (pathProb β ν₁ δ ζ θ h ω : ℂ) *
    Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ))

lemma ottoCharFun_def (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) :
    ottoCharFun β ν₁ ν₂ δ ζ θ h γW γM =
      ∑ ω : CyclePath, (pathProb β ν₁ δ ζ θ h ω : ℂ) *
        Complex.exp (Complex.I * ((γW * pathWork ν₁ ν₂ ω + γM * pathHeatM ν₂ ω : ℝ) : ℂ)) :=
  rfl

/-- Explicit 16-term characteristic function `χ(γ_W, γ_M)_F` for an arbitrary qubit channel
(Eq. 169 / Eq. 862). -/
def chiArbitrary (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) : ℂ :=
  let Z : ℂ := (partitionFn β ν₁ : ℂ)
  let ep : ℂ := Complex.exp (((β * ν₁ : ℝ) : ℂ))
  let em : ℂ := Complex.exp (((-(β * ν₁) : ℝ) : ℂ))
  let eW1m : ℂ := Complex.exp (-(2 * Complex.I * γW * ν₁))
  let eW1p : ℂ := Complex.exp (2 * Complex.I * γW * ν₁)
  let e2p : ℂ := Complex.exp (2 * Complex.I * γW * ν₂) * Complex.exp (2 * Complex.I * γM * ν₂)
  let e2m : ℂ := Complex.exp (-(2 * Complex.I * γW * ν₂)) * Complex.exp (-(2 * Complex.I * γM * ν₂))
  let e21p : ℂ :=
    Complex.exp (2 * Complex.I * γW * (ν₂ - ν₁)) * Complex.exp (2 * Complex.I * γM * ν₂)
  let e21m : ℂ :=
    Complex.exp (-(2 * Complex.I * γW * (ν₂ - ν₁))) * Complex.exp (-(2 * Complex.I * γM * ν₂))
  let e12p : ℂ :=
    Complex.exp (2 * Complex.I * γW * (ν₁ + ν₂)) * Complex.exp (2 * Complex.I * γM * ν₂)
  let e12m : ℂ :=
    Complex.exp (-(2 * Complex.I * γW * (ν₁ + ν₂))) * Complex.exp (-(2 * Complex.I * γM * ν₂))
  ((1 - δ) * (1 - ζ) : ℂ) * (ep / Z * (h - θ) + em / Z * (1 - θ)) +
  ((1 - δ) * ζ : ℂ) * (ep / Z * eW1m * (h - θ) + em / Z * eW1p * (1 - θ)) +
  ((1 - δ) * ζ : ℂ) * (ep / Z * (1 - h + θ) * e2p + em / Z * e2m * θ) +
  ((1 - δ) * (1 - ζ) : ℂ) * (ep / Z * (1 - h + θ) * e21p + em / Z * e21m * θ) +
  (δ * (1 - ζ) : ℂ) * (ep / Z * e2m * θ + em / Z * e2p * (1 - h + θ)) +
  (δ * ζ : ℂ) * (ep / Z * e12m * θ + em / Z * e12p * (1 - h + θ)) +
  (δ * ζ : ℂ) * (ep / Z * (1 - θ) + em / Z * (h - θ)) +
  (δ * (1 - ζ) : ℂ) * (ep / Z * eW1m * (1 - θ) + em / Z * eW1p * (h - θ))

/-- Definitional expansion of `chiArbitrary`. -/
lemma chiArbitrary_def (β ν₁ ν₂ δ ζ θ h γW γM : ℝ) :
    chiArbitrary β ν₁ ν₂ δ ζ θ h γW γM =
      let Z : ℂ := (partitionFn β ν₁ : ℂ)
      let ep : ℂ := Complex.exp (((β * ν₁ : ℝ) : ℂ))
      let em : ℂ := Complex.exp (((-(β * ν₁) : ℝ) : ℂ))
      let eW1m : ℂ := Complex.exp (-(2 * Complex.I * γW * ν₁))
      let eW1p : ℂ := Complex.exp (2 * Complex.I * γW * ν₁)
      let e2p : ℂ := Complex.exp (2 * Complex.I * γW * ν₂) * Complex.exp (2 * Complex.I * γM * ν₂)
      let e2m : ℂ :=
        Complex.exp (-(2 * Complex.I * γW * ν₂)) * Complex.exp (-(2 * Complex.I * γM * ν₂))
      let e21p : ℂ :=
        Complex.exp (2 * Complex.I * γW * (ν₂ - ν₁)) * Complex.exp (2 * Complex.I * γM * ν₂)
      let e21m : ℂ :=
        Complex.exp (-(2 * Complex.I * γW * (ν₂ - ν₁))) * Complex.exp (-(2 * Complex.I * γM * ν₂))
      let e12p : ℂ :=
        Complex.exp (2 * Complex.I * γW * (ν₁ + ν₂)) * Complex.exp (2 * Complex.I * γM * ν₂)
      let e12m : ℂ :=
        Complex.exp (-(2 * Complex.I * γW * (ν₁ + ν₂))) * Complex.exp (-(2 * Complex.I * γM * ν₂))
      ((1 - δ) * (1 - ζ) : ℂ) * (ep / Z * (h - θ) + em / Z * (1 - θ)) +
      ((1 - δ) * ζ : ℂ) * (ep / Z * eW1m * (h - θ) + em / Z * eW1p * (1 - θ)) +
      ((1 - δ) * ζ : ℂ) * (ep / Z * (1 - h + θ) * e2p + em / Z * e2m * θ) +
      ((1 - δ) * (1 - ζ) : ℂ) * (ep / Z * (1 - h + θ) * e21p + em / Z * e21m * θ) +
      (δ * (1 - ζ) : ℂ) * (ep / Z * e2m * θ + em / Z * e2p * (1 - h + θ)) +
      (δ * ζ : ℂ) * (ep / Z * e12m * θ + em / Z * e12p * (1 - h + θ)) +
      (δ * ζ : ℂ) * (ep / Z * (1 - θ) + em / Z * (h - θ)) +
      (δ * (1 - ζ) : ℂ) * (ep / Z * eW1m * (1 - θ) + em / Z * eW1p * (h - θ)) := rfl

/-- Closed-form cosine characteristic function `χ(γ_W, γ_M)_F` for an arbitrary unital qubit
channel (`h = 1`, Eq. 201 / Eq. 900). -/
def chiUnital (β ν₁ ν₂ δ ζ θ γW γM : ℝ) : ℂ :=
  let Z : ℂ := (partitionFn β ν₁ : ℂ)
  (1 - θ : ℂ) * (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) *
    (δ + ζ - 2 * δ * ζ)) +
  (θ : ℂ) *
    ((1 - δ : ℂ) * ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ - Complex.I * β * ν₁) / Z) +
      (1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁) / Z)) +
    (δ : ℂ) * ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ + Complex.I * β * ν₁) / Z) +
      (ζ : ℂ) * (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁) / Z)))

/-- Definitional expansion of `chiUnital`. -/
lemma chiUnital_def (β ν₁ ν₂ δ ζ θ γW γM : ℝ) :
    chiUnital β ν₁ ν₂ δ ζ θ γW γM =
      let Z : ℂ := (partitionFn β ν₁ : ℂ)
      (1 - θ : ℂ) * (1 + (2 * Complex.cos ((2 * γW + Complex.I * β) * ν₁) / Z - 1) *
        (δ + ζ - 2 * δ * ζ)) +
      (θ : ℂ) *
        ((1 - δ : ℂ) *
          ((ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ - Complex.I * β * ν₁) / Z) +
          (1 - ζ : ℂ) *
            (2 * Complex.cos (2 * (γW * (ν₂ - ν₁) + γM * ν₂) - Complex.I * β * ν₁) / Z)) +
        (δ : ℂ) *
          ((1 - ζ : ℂ) * (2 * Complex.cos (2 * (γW + γM) * ν₂ + Complex.I * β * ν₁) / Z) +
          (ζ : ℂ) *
            (2 * Complex.cos (2 * ((ν₁ + ν₂) * γW + γM * ν₂) + Complex.I * β * ν₁) / Z))) :=
  rfl

/-- Exact first cumulant of channel heat `⟨⟨Q_M⟩⟩_F` (Eq. 215). -/
def avgQM (β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁)

/-- Exact second cumulant of channel heat `⟨⟨Q_M²⟩⟩_F` (Eq. 218). -/
def varQM (β ν₁ ν₂ δ θ : ℝ) : ℝ :=
  -4 * θ * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2)

/-- Exact first cumulant of bath heat `⟨⟨Q_T⟩⟩` (Eq. 221). -/
def avgQT (β ν₁ δ ζ θ : ℝ) : ℝ :=
  -2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁)

/-- Exact first cumulant of extracted work `⟨⟨W⟩⟩_F` (Eq. 225). -/
def avgW (β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁) *
    Real.tanh (β * ν₁)

/-- Exact second cumulant of extracted work `⟨⟨W²⟩⟩_F` (Eq. 230). -/
def varW (β ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  4 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ ^ 2 +
    8 * θ * (-1 + δ + ζ) * ν₁ * ν₂ + 4 * θ * ν₂ ^ 2 -
    4 * ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
      (-1 + 2 * δ) * θ * ν₂) ^ 2 * Real.tanh (β * ν₁) ^ 2

/-- Symmetric Otto efficiency `⟨η⟩ = ⟨⟨W⟩⟩ / ⟨⟨Q_M⟩⟩` (Eq. 328). -/
def symEta (ν₁ ν₂ δ θ : ℝ) : ℝ :=
  1 - (ν₁ / ν₂) * ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ))

/-- Asymmetric cycle efficiency `⟨η⟩ = (⟨⟨W⟩⟩_F + ⟨⟨W⟩⟩_B) / (⟨⟨Q_M⟩⟩_F + ⟨⟨Q_M⟩⟩_B)` (Eq. 332). -/
def asyEta (ν₁ ν₂ δ ζ θ : ℝ) : ℝ :=
  1 - (ν₁ / ν₂) * ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) / ((1 - δ - ζ) * θ))

lemma avgQM_def (β ν₁ ν₂ δ θ : ℝ) :
    avgQM β ν₁ ν₂ δ θ = 2 * (1 - 2 * δ) * θ * ν₂ * Real.tanh (β * ν₁) := rfl

lemma varQM_def (β ν₁ ν₂ δ θ : ℝ) :
    varQM β ν₁ ν₂ δ θ =
      -4 * θ * ν₂ ^ 2 * (-1 + (1 - 2 * δ) ^ 2 * θ * Real.tanh (β * ν₁) ^ 2) := rfl

lemma avgQT_def (β ν₁ δ ζ θ : ℝ) :
    avgQT β ν₁ δ ζ θ =
      -2 * (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁ * Real.tanh (β * ν₁) := rfl

lemma avgW_def (β ν₁ ν₂ δ ζ θ : ℝ) :
    avgW β ν₁ ν₂ δ ζ θ =
      2 * ((1 - 2 * δ) * θ * ν₂ - (θ + (1 - 2 * θ) * (δ + ζ - 2 * δ * ζ)) * ν₁) *
        Real.tanh (β * ν₁) := rfl

lemma varW_def (β ν₁ ν₂ δ ζ θ : ℝ) :
    varW β ν₁ ν₂ δ ζ θ =
      4 * (θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ ^ 2 +
        8 * θ * (-1 + δ + ζ) * ν₁ * ν₂ + 4 * θ * ν₂ ^ 2 -
        4 * ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) * ν₁ +
          (-1 + 2 * δ) * θ * ν₂) ^ 2 * Real.tanh (β * ν₁) ^ 2 := rfl

lemma symEta_def (ν₁ ν₂ δ θ : ℝ) :
    symEta ν₁ ν₂ δ θ =
      1 - (ν₁ / ν₂) * ((θ + 2 * δ * (1 - 2 * θ) * (1 - δ)) / ((1 - 2 * δ) * θ)) := rfl

lemma asyEta_def (ν₁ ν₂ δ ζ θ : ℝ) :
    asyEta ν₁ ν₂ δ ζ θ =
      1 - (ν₁ / ν₂) *
        ((θ + ζ - 2 * θ * ζ + δ * (-1 + 2 * θ) * (-1 + 2 * ζ)) / ((1 - δ - ζ) * θ)) := rfl

end Papers.arxiv_2305_10285
