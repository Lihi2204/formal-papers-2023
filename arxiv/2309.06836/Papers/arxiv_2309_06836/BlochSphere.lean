module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.QuasiClassicalization
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Spin-1/2 Operators, Bloch Sphere, and Fundamental Exponentials

This module formalizes Subsection 3.1 and the spin-1/2 unitary exponential formulas of
Subsections 3.2 and 3.4 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano, *Advantages of the
Kirkwood-Dirac distribution among general quasi-probabilities for finite-state quantum systems*
(`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Pauli and spin-1/2 generators**: `pauliMat`, `spinHalf`, `isHermitian_spinHalf`,
  `trace_spinHalf`, `spinHalf_mul_self`, `spinHalf_commutator`, `spinHalf_casimir`,
  `eigenvalueFinset_spinHalf`.
- **Bloch vector and Bloch ball**: `blochVec`, `eq_half_one_add_pauli_blochVec`,
  `eq_iff_blochVec_eq`, `isDensityMatrix_iff_blochVec`.
- **Reference spin-1/2 states**: `ketZPlus`, `ketZMinus`, `ketYPlus`, `rhoZPlus`, `rhoZMinus`,
  `rhoYPlus`, `isDensityMatrix_rhoZPlus`, `isDensityMatrix_rhoZMinus`,
  `isDensityMatrix_rhoYPlus`, `rhoZPlus_ne_rhoZMinus`.
- **Closed-form spin-1/2 exponentials**: `unitaryExp_spinHalf_zero`, `unitaryExp_spinHalf_one`,
  `unitaryExp_spinHalf_two`, `spinHalfPossibleValues`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`):
- Subsection 3.1 (Equations (31)–(34), lines 338–389): `pauliMat`, `spinHalf`,
  `spinHalf_commutator`, `spinHalf_casimir`, `eigenvalueFinset_spinHalf`, `blochVec`,
  `eq_half_one_add_pauli_blochVec`, `isDensityMatrix_iff_blochVec`.
- Subsection 3.2 (Equations (35)–(36), lines 395–410, 470–578) and Subsection 3.4
  (Equations (78)–(79), lines 845–861): `unitaryExp_spinHalf_zero`, `unitaryExp_spinHalf_one`,
  `rhoZPlus`, `rhoZMinus`, `rhoYPlus`.

## Formalization notes

No source formula adjustments were required in Subsection 3.1 or the spin-1/2 generator
exponentials.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex
open scoped ComplexOrder Matrix

/-! ### 1. Pauli Matrices and Spin-1/2 Operators (Subsection 3.1) -/

/-- The three Pauli matrices `σ₁, σ₂, σ₃` indexed by `Fin 3`, realized via `TauCeti.pauli`. -/
def pauliMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single i 1)

/-- Definitional formula for `pauliMat`. -/
theorem pauliMat_def (i : Fin 3) : pauliMat i = TauCeti.pauli (Pi.single i 1) := by rfl

/-- Explicit `2 × 2` entries of `σ₁, σ₂, σ₃` (Equation 34). -/
theorem pauliMat_entries :
    pauliMat 0 = Matrix.of ![![0, 1], ![1, 0]] ∧
      pauliMat 1 = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] ∧
      pauliMat 2 = Matrix.of ![![1, 0], ![0, -1]] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, TauCeti.pauli_apply])

/-- The spin-1/2 operators `Jᵢ = σᵢ / 2` (`i ∈ {0, 1, 2}` corresponding to `x, y, z`). -/
def spinHalf (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauliMat i

/-- Definitional formula for `spinHalf`. -/
theorem spinHalf_def (i : Fin 3) : spinHalf i = ((1 / 2 : ℝ) : ℂ) • pauliMat i := by rfl

/-- Each Pauli matrix `pauliMat i` is Hermitian. -/
theorem isHermitian_pauliMat (i : Fin 3) : (pauliMat i).IsHermitian :=
  TauCeti.isHermitian_pauli (Pi.single i 1)

/-- Each spin-1/2 operator `spinHalf i` is Hermitian. -/
theorem isHermitian_spinHalf (i : Fin 3) : (spinHalf i).IsHermitian := by
  rw [spinHalf_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_pauliMat i).eq]
  simp

/-- Each spin-1/2 operator `spinHalf i` has zero trace. -/
theorem trace_spinHalf (i : Fin 3) : (spinHalf i).trace = 0 := by
  rw [spinHalf_def, pauliMat_def, Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]

/-- Square identity `(spinHalf i)^2 = (1/4) I` for each spin-1/2 generator. -/
theorem spinHalf_mul_self (i : Fin 3) :
    spinHalf i * spinHalf i = ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [spinHalf_def, pauliMat_def, smul_mul_smul_comm, TauCeti.pauli_mul_self]
  have hdot : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
    fin_cases i <;> simp [Fin.sum_univ_three, dotProduct]
  rw [hdot]
  norm_num

/-- Equation (31): canonical `𝔰𝔲(2)` commutation relations `[J_x, J_y] = i J_z`,
`[J_y, J_z] = i J_x`, and `[J_z, J_x] = i J_y` for `spinHalf`. -/
theorem spinHalf_commutator :
    (spinHalf 0 * spinHalf 1 - spinHalf 1 * spinHalf 0 = Complex.I • spinHalf 2) ∧
      (spinHalf 1 * spinHalf 2 - spinHalf 2 * spinHalf 1 = Complex.I • spinHalf 0) ∧
      (spinHalf 2 * spinHalf 0 - spinHalf 0 * spinHalf 2 = Complex.I • spinHalf 1) := by
  have hcomm (i j k : Fin 3)
      (hcross : Pi.single i (1 : ℝ) ⨯₃ Pi.single j (1 : ℝ) = Pi.single k (1 : ℝ)) :
      spinHalf i * spinHalf j - spinHalf j * spinHalf i = Complex.I • spinHalf k := by
    rw [spinHalf_def, spinHalf_def, spinHalf_def, pauliMat_def, pauliMat_def, pauliMat_def,
      smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, TauCeti.pauli_mul_sub_mul_pauli, hcross,
      smul_smul, smul_smul]
    congr 1; push_cast; ring
  refine ⟨hcomm 0 1 2 ?_, hcomm 1 2 0 ?_, hcomm 2 0 1 ?_⟩ <;>
    (ext r; fin_cases r <;> simp [crossProduct])

/-- Equation (32): spin-1/2 Casimir identity `J₁² + J₂² + J₃² = (3/4) I = (1/2)(1/2 + 1) I`. -/
theorem spinHalf_casimir :
    spinHalf 0 * spinHalf 0 + spinHalf 1 * spinHalf 1 + spinHalf 2 * spinHalf 2 =
      ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [spinHalf_mul_self 0, spinHalf_mul_self 1, spinHalf_mul_self 2, ← add_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Distinct eigenvalues of each spin-1/2 operator `spinHalf i` are `{1/2, -1/2}`. -/
theorem eigenvalueFinset_spinHalf (i : Fin 3) :
    (isHermitian_spinHalf i).eigenvalueFinset = {1 / 2, -1 / 2} := by
  ext μ
  rw [(isHermitian_spinHalf i).mem_eigenvalueFinset_iff_exists_eigenvector]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, heig⟩
    have hsq : (spinHalf i * spinHalf i) *ᵥ v = ((μ : ℂ) ^ 2) • v := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, ← sq]; rfl
    rw [spinHalf_mul_self i, Matrix.smul_mulVec, Matrix.one_mulVec] at hsq
    have hzero : (((1 / 4 : ℝ) : ℂ) - (μ : ℂ) ^ 2) • v = 0 := by
      rw [sub_smul, hsq, sub_self]
    rcases smul_eq_zero.mp hzero with hscal | hv0
    · have hreal : (1 / 4 : ℝ) - μ ^ 2 = 0 := by exact_mod_cast hscal
      have : (μ - 1 / 2) * (μ + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    · exact absurd hv0 hv
  · intro hμ
    fin_cases i
    · rcases hμ with rfl | rfl
      · refine ⟨![1, 1], by intro h; simpa using congrFun h 0, ?_⟩
        ext r; fin_cases r <;>
          simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct]
      · refine ⟨![1, -1], by intro h; simpa using congrFun h 0, ?_⟩
        ext r; fin_cases r <;>
          simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct] <;> ring
    · rcases hμ with rfl | rfl
      · refine ⟨![1, Complex.I], by intro h; simpa using congrFun h 0, ?_⟩
        ext r; fin_cases r <;>
          simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, mul_assoc]
      · refine ⟨![1, -Complex.I], by intro h; simpa using congrFun h 0, ?_⟩
        ext r; fin_cases r <;>
          simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, mul_assoc] <;>
          ring
    · rcases hμ with rfl | rfl
      · refine ⟨![1, 0], by intro h; simpa using congrFun h 0, ?_⟩
        ext r; fin_cases r <;>
          simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct]
      · refine ⟨![0, 1], by intro h; simpa using congrFun h 1, ?_⟩
        ext r
        fin_cases r
        · simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct]
        · simp [spinHalf, pauliMat, TauCeti.pauli_apply, Matrix.mulVec, dotProduct]; ring

/-- The four-element finite set `{(±1/2, ±1/2)}` of possible values of `(J₁, J₂)` in `ℝ²`. -/
def spinHalfPossibleValues : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
    phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)}

/-- Agreement of `spinHalfPossibleValues` with `possibleValueFinset` for
`![spinHalf 0, spinHalf 1]`. -/
theorem possibleValueFinset_spinHalf_xy :
    possibleValueFinset
        (A := ![spinHalf 0, spinHalf 1])
        (fun k ↦ by fin_cases k <;> exact isHermitian_spinHalf _) =
      spinHalfPossibleValues := by
  ext p
  rw [mem_possibleValueFinset_iff, isPossibleValue_iff]
  have h0 := eigenvalueFinset_spinHalf 0
  have h1 := eigenvalueFinset_spinHalf 1
  simp only [spinHalfPossibleValues, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hp0 : p.ofLp 0 = 1 / 2 ∨ p.ofLp 0 = -1 / 2 := by
      have := hp 0; simp only [Matrix.cons_val_zero] at this
      rwa [h0, Finset.mem_insert, Finset.mem_singleton] at this
    have hp1 : p.ofLp 1 = 1 / 2 ∨ p.ofLp 1 = -1 / 2 := by
      have := hp 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rwa [h1, Finset.mem_insert, Finset.mem_singleton] at this
    rw [← phaseVec2_eta p]
    rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> simp [h0', h1']
  · rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;>
      simp [h0, h1]

/-! ### 2. Bloch Vector and Reference States (Subsection 3.1) -/

/-- Bloch expectation vector `(⟨J₁⟩_ρ, ⟨J₂⟩_ρ, ⟨J₃⟩_ρ) ∈ ℝ³` of a two-state operator `ρ`. -/
def blochVec (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun i ↦ ((spinHalf i * ρ).trace).re

@[simp]
theorem blochVec_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) :
    blochVec ρ i = ((spinHalf i * ρ).trace).re := by rfl

/-- Reconstruction of any Hermitian trace-`1` two-state matrix from its Bloch vector:
`ρ = (1/2) I + TauCeti.pauli (blochVec ρ)`. -/
theorem eq_half_one_add_pauli_blochVec {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    ρ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli (blochVec ρ) := by
  let c2 : ℂ := ((1 / 2 : ℝ) : ℂ)
  let M : Matrix (Fin 2) (Fin 2) ℂ := ρ - c2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simp [M, c2]
  have hMtr : M.trace = 0 := by
    simp only [M, c2, Matrix.trace_sub, htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hpauli := TauCeti.pauli_pauliCoord hMH hMtr
  have hcoord : TauCeti.pauliCoord M = blochVec ρ := by
    have htr1 := congrArg Complex.re htr
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Complex.add_re,
      Complex.one_re] at htr1
    have h01 : ρ 0 1 = star (ρ 1 0) := by
      have h := congrFun (congrFun hH.eq 0) 1
      simpa [Matrix.conjTranspose_apply] using h.symm
    ext i
    fin_cases i <;>
      · simp only [M, c2, blochVec_apply, spinHalf_def, pauliMat_def, TauCeti.pauli_apply,
          TauCeti.pauliCoord_apply, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Pi.single_apply, h01]
        norm_num; linarith
  rw [hcoord] at hpauli
  calc ρ = c2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M := by
        ext a b; simp [M, c2]
    _ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli (blochVec ρ) := by
        rw [hpauli]

/-- Two two-state density matrices are equal if and only if their Bloch vectors coincide. -/
theorem eq_iff_blochVec_eq {ρ ρ' : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix)
    (hρ' : ρ'.IsDensityMatrix) : ρ = ρ' ↔ blochVec ρ = blochVec ρ' := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [eq_half_one_add_pauli_blochVec hρ.isHermitian (Matrix.isDensityMatrix_iff.mp hρ).2,
    eq_half_one_add_pauli_blochVec hρ'.isHermitian (Matrix.isDensityMatrix_iff.mp hρ').2, h]

/-- Reference spin-up state vector `|z+⟩ = (1, 0)ᵀ` along `+z`. -/
def ketZPlus : Fin 2 → ℂ := ![1, 0]

/-- Reference spin-down state vector `|z-⟩ = (0, 1)ᵀ` along `-z`. -/
def ketZMinus : Fin 2 → ℂ := ![0, 1]

/-- Reference spin-up state vector `|y+⟩ = (1/√2, i/√2)ᵀ` along `+y`. -/
def ketYPlus : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]

/-- Pure density matrix `|z+⟩⟨z+|` of the `+1/2` eigenstate of `J₃`. -/
def rhoZPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ketZPlus (star ketZPlus)

/-- Pure density matrix `|z-⟩⟨z-|` of the `-1/2` eigenstate of `J₃`. -/
def rhoZMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ketZMinus (star ketZMinus)

/-- Pure density matrix `|y+⟩⟨y+|` of the `+1/2` eigenstate of `J₂`. -/
def rhoYPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ketYPlus (star ketYPlus)

/-- Explicit matrix form of `rhoZPlus = diag(1, 0)`. -/
theorem rhoZPlus_eq : rhoZPlus = Matrix.of ![![1, 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoZPlus, ketZPlus, Matrix.vecMulVec_apply]

/-- Explicit matrix form of `rhoZMinus = diag(0, 1)`. -/
theorem rhoZMinus_eq : rhoZMinus = Matrix.of ![![0, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rhoZMinus, ketZMinus, Matrix.vecMulVec_apply]

/-- Definitional expansion of `ketYPlus`. -/
theorem ketYPlus_def :
    ketYPlus = ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)] := by rfl

/-- Explicit matrix form of `rhoYPlus = |y+⟩⟨y+|`. -/
theorem rhoYPlus_eq :
    rhoYPlus =
      Matrix.of ![![((1 / 2 : ℝ) : ℂ), -Complex.I / 2], ![Complex.I / 2, ((1 / 2 : ℝ) : ℂ)]] := by
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rhoYPlus, ketYPlus, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I, h12]
  · exact hsq
  · calc (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        = -Complex.I * ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) := by ring
      _ = -Complex.I / 2 := by rw [hsq]; ring
  · calc Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        = Complex.I * ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) := by ring
      _ = Complex.I / 2 := by rw [hsq]; ring
  · calc Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))
        = -(Complex.I * Complex.I) *
            ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))) := by ring
      _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul, hsq]

/-- `rhoZPlus` is a genuine two-state density matrix. -/
theorem isDensityMatrix_rhoZPlus : rhoZPlus.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [rhoZPlus_eq, Matrix.trace]; simp

/-- `rhoZMinus` is a genuine two-state density matrix. -/
theorem isDensityMatrix_rhoZMinus : rhoZMinus.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [rhoZMinus_eq, Matrix.trace]; simp

/-- `rhoYPlus` is a genuine two-state density matrix. -/
theorem isDensityMatrix_rhoYPlus : rhoYPlus.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have hsq : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [rhoYPlus, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, ketYPlus,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  linear_combination 2 * hsq

/-- `rhoZPlus` and `rhoZMinus` are distinct states (`rhoZPlus ≠ rhoZMinus`). -/
theorem rhoZPlus_ne_rhoZMinus : rhoZPlus ≠ rhoZMinus := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [rhoZPlus_eq, rhoZMinus_eq] at h00

/-! ### 3. Closed-Form Spin-1/2 Exponentials (Subsections 3.2 & 3.4) -/

private lemma exp_neg_I_mul_pauli_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • TauCeti.pauli u) =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • (Real.sin θ : ℂ) • TauCeti.pauli u := by
  let P := TauCeti.pauli u
  have hP2 : P * P = 1 := by
    simp [P, TauCeti.pauli_mul_self, hu]
  let Pplus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + P)
  let Pminus : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - P)
  have hH : P.IsHermitian := TauCeti.isHermitian_pauli u
  have heig : hH.eigenvalueFinset = {1, -1} := by
    ext μ
    rw [hH.mem_eigenvalueFinset_iff_exists_eigenvector]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, hev⟩
      have hsq : (P * P) *ᵥ v = ((μ : ℂ) ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul, ← sq]; rfl
      rw [hP2, Matrix.one_mulVec] at hsq
      have hzero : ((1 : ℂ) - (μ : ℂ) ^ 2) • v = 0 := by rw [sub_smul, one_smul, ← hsq, sub_self]
      rcases smul_eq_zero.mp hzero with hsc | hv0
      · have hr : (1 : ℝ) - μ ^ 2 = 0 := by exact_mod_cast hsc
        have : (μ - 1) * (μ + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linarith
        · right; linarith
      · exact absurd hv0 hv
    · rintro (rfl | rfl)
      · by_contra hno
        push Not at hno
        have hall : ∀ v : Fin 2 → ℂ, (P - 1) *ᵥ v = 0 → v = 0 := fun v hv ↦ by
          by_contra hne
          refine hno v hne ?_
          have := sub_eq_zero.mp (by rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at hv)
          simpa using this
        have hdet0 : (P - 1).det = 0 := by
          -- Tr(P) = 0 and det(P) = -1, so charpoly roots are ±1:
          have htrP := TauCeti.trace_pauli u
          have hdetP : P.det = -1 := by simp [P, TauCeti.det_pauli, hu]
          rw [Matrix.det_fin_two] at hdetP ⊢
          simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htrP
          simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue,
             zero_ne_one, one_ne_zero, sub_zero]
          linear_combination hdetP - htrP
        exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 |> fun ⟨v, hv0, hmul⟩ ↦ hv0 (hall v hmul)
      · by_contra hno
        push Not at hno
        have hall : ∀ v : Fin 2 → ℂ, (P + 1) *ᵥ v = 0 → v = 0 := fun v hv ↦ by
          by_contra hne
          refine hno v hne ?_
          rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg] at hv
          simp [hv]
        have hdet0 : (P + 1).det = 0 := by
          have htrP := TauCeti.trace_pauli u
          have hdetP : P.det = -1 := by simp [P, TauCeti.det_pauli, hu]
          rw [Matrix.det_fin_two] at hdetP ⊢
          simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htrP
          simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue,
            zero_ne_one, one_ne_zero, add_zero]
          linear_combination hdetP + htrP
        exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 |> fun ⟨v, hv0, hmul⟩ ↦ hv0 (hall v hmul)
  have hsum1 : hH.eigenvalueProj 1 + hH.eigenvalueProj (-1) = 1 := by
    have hs := hH.sum_eigenvalueProj
    rwa [heig, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at hs
  have hsumP : hH.eigenvalueProj 1 - hH.eigenvalueProj (-1) = P := by
    have hs := hH.sum_smul_eigenvalueProj
    rw [heig, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at hs
    simpa [sub_eq_add_neg] using hs
  have hproj1 : hH.eigenvalueProj 1 = Pplus := by
    ext a b
    have h1 := congrFun (congrFun hsum1 a) b
    have h2 := congrFun (congrFun hsumP a) b
    simp only [Pplus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    push_cast at *; linear_combination (1 / 2 : ℂ) * (h1 + h2)
  have hproj_neg1 : hH.eigenvalueProj (-1) = Pminus := by
    ext a b
    have h1 := congrFun (congrFun hsum1 a) b
    have h2 := congrFun (congrFun hsumP a) b
    simp only [Pminus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      at h1 h2 ⊢
    push_cast at *; linear_combination (1 / 2 : ℂ) * (h1 - h2)
  rw [hH.exp_complex_smul_eq_sum_eigenvalueProj, heig,
    Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1), hproj1, hproj_neg1]
  have hcos : Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hsin : Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  ext a b
  have hexp_eq : Complex.exp (-(-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    congr 1; ring
  simp only [Pplus, Pminus, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg, hexp_eq]
  have h12 : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; ring
  rw [h12]
  linear_combination
    ((1 / 2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * hcos +
      ((1 / 2 : ℂ) * P a b) * hsin

/-- Equation (35): closed-form matrix exponential `e^{-i s J₁}` for spin `1/2`. -/
theorem unitaryExp_spinHalf_zero (s : ℝ) :
    unitaryExp (spinHalf 0) s =
      Matrix.of ![![(Real.cos (s / 2) : ℂ), -Complex.I * (Real.sin (s / 2) : ℂ)],
        ![-Complex.I * (Real.sin (s / 2) : ℂ), (Real.cos (s / 2) : ℂ)]] := by
  have hsmul : (-Complex.I * (s : ℂ)) • spinHalf 0 =
      (-Complex.I * ((s / 2 : ℝ) : ℂ)) • TauCeti.pauli (Pi.single 0 1) := by
    rw [spinHalf_def, pauliMat_def, smul_smul]
    congr 1; push_cast; ring
  have hu : Pi.single (0 : Fin 3) (1 : ℝ) ⬝ᵥ Pi.single (0 : Fin 3) (1 : ℝ) = 1 := by
    simp [Fin.sum_univ_three, dotProduct]
  rw [unitaryExp_def, hsmul, exp_neg_I_mul_pauli_unit hu (s / 2)]
  ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]

/-- Equation (36): closed-form matrix exponential `e^{-i t J₂}` for spin `1/2`. -/
theorem unitaryExp_spinHalf_one (t : ℝ) :
    unitaryExp (spinHalf 1) t =
      Matrix.of ![![(Real.cos (t / 2) : ℂ), -(Real.sin (t / 2) : ℂ)],
        ![(Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]] := by
  have hsmul : (-Complex.I * (t : ℂ)) • spinHalf 1 =
      (-Complex.I * ((t / 2 : ℝ) : ℂ)) • TauCeti.pauli (Pi.single 1 1) := by
    rw [spinHalf_def, pauliMat_def, smul_smul]
    congr 1; push_cast; ring
  have hu : Pi.single (1 : Fin 3) (1 : ℝ) ⬝ᵥ Pi.single (1 : Fin 3) (1 : ℝ) = 1 := by
    simp [Fin.sum_univ_three, dotProduct]
  have hII : ∀ z : ℂ, Complex.I * (z * Complex.I) = -z := fun z ↦ by
    rw [← mul_assoc, mul_comm Complex.I z, mul_assoc, Complex.I_mul_I, mul_neg_one]
  rw [unitaryExp_def, hsmul, exp_neg_I_mul_pauli_unit hu (t / 2)]
  ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply, hII]

/-- Closed-form matrix exponential `e^{-i u J₃}` for spin `1/2`. -/
theorem unitaryExp_spinHalf_two (u : ℝ) :
    unitaryExp (spinHalf 2) u =
      Matrix.of ![![Complex.exp (-Complex.I * ((u / 2 : ℝ) : ℂ)), 0],
        ![0, Complex.exp (Complex.I * ((u / 2 : ℝ) : ℂ))]] := by
  have hsmul : (-Complex.I * (u : ℂ)) • spinHalf 2 =
      (-Complex.I * ((u / 2 : ℝ) : ℂ)) • TauCeti.pauli (Pi.single 2 1) := by
    rw [spinHalf_def, pauliMat_def, smul_smul]
    congr 1; push_cast; ring
  have hu : Pi.single (2 : Fin 3) (1 : ℝ) ⬝ᵥ Pi.single (2 : Fin 3) (1 : ℝ) = 1 := by
    simp [Fin.sum_univ_three, dotProduct]
  have hneg : Complex.exp (-(Complex.I * ((u : ℂ) / 2))) =
      Complex.cos ((u : ℂ) / 2) - Complex.I * Complex.sin ((u : ℂ) / 2) := by
    have h := Complex.exp_mul_I (-((u : ℂ) / 2))
    rw [Complex.cos_neg, Complex.sin_neg] at h
    calc Complex.exp (-(Complex.I * ((u : ℂ) / 2)))
        = Complex.exp (-((u : ℂ) / 2) * Complex.I) := by congr 1; ring
      _ = Complex.cos ((u : ℂ) / 2) - Complex.I * Complex.sin ((u : ℂ) / 2) := by rw [h]; ring
  have hpos : Complex.exp (Complex.I * ((u : ℂ) / 2)) =
      Complex.cos ((u : ℂ) / 2) + Complex.I * Complex.sin ((u : ℂ) / 2) := by
    have h := Complex.exp_mul_I ((u : ℂ) / 2)
    calc Complex.exp (Complex.I * ((u : ℂ) / 2))
        = Complex.exp (((u : ℂ) / 2) * Complex.I) := by congr 1; ring
      _ = Complex.cos ((u : ℂ) / 2) + Complex.I * Complex.sin ((u : ℂ) / 2) := by rw [h]; ring
  rw [unitaryExp_def, hsmul, exp_neg_I_mul_pauli_unit hu (u / 2)]
  ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply, hneg, hpos]

/-- Bloch-ball characterization (Figure 2): a `2 × 2` complex matrix `ρ` is a density matrix if
and only if `ρ` is Hermitian, `Tr[ρ] = 1`, and `‖blochVec ρ‖² = ∑ᵢ ⟨Jᵢ⟩_ρ² ≤ 1/4`. -/
theorem isDensityMatrix_iff_blochVec {ρ : Matrix (Fin 2) (Fin 2) ℂ} :
    ρ.IsDensityMatrix ↔
      ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochVec ρ ⬝ᵥ blochVec ρ ≤ 1 / 4 := by
  have hdet_formula (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
      ρ.det = ((1 / 4 - blochVec ρ ⬝ᵥ blochVec ρ : ℝ) : ℂ) := by
    let b := blochVec ρ
    have hrec : ρ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli b :=
      eq_half_one_add_pauli_blochVec hH htr
    change ρ.det = ((1 / 4 - b ⬝ᵥ b : ℝ) : ℂ)
    rw [hrec, Matrix.det_fin_two]
    simp only [TauCeti.pauli_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_three, dotProduct,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  constructor
  · intro hρ
    have hH := hρ.isHermitian
    have htr := (Matrix.isDensityMatrix_iff.mp hρ).2
    have hpsd := (Matrix.isDensityMatrix_iff.mp hρ).1
    have hdet0 : 0 ≤ ρ.det := (hH.posSemidef_iff_trace_nonneg_and_det_nonneg.mp hpsd).2
    rw [hdet_formula hH htr, RCLike.nonneg_iff] at hdet0
    have hle : 0 ≤ 1 / 4 - blochVec ρ ⬝ᵥ blochVec ρ := by simpa using hdet0.1
    exact ⟨hH, htr, by linarith⟩
  · rintro ⟨hH, htr, hball⟩
    have hdet0 : (0 : ℂ) ≤ ((1 / 4 - blochVec ρ ⬝ᵥ blochVec ρ : ℝ) : ℂ) := by
      rw [RCLike.nonneg_iff]
      refine ⟨?_, by simp⟩
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      linarith
    rw [Matrix.isDensityMatrix_iff, hH.posSemidef_iff_trace_nonneg_and_det_nonneg, htr,
      hdet_formula hH htr]
    exact ⟨⟨zero_le_one, hdet0⟩, rfl⟩

end Papers.arxiv_2309_06836
