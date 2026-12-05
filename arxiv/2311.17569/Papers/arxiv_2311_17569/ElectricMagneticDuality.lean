module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcheng Li, "Characterizing the ambiguity
   in topological entanglement entropy", arXiv:2311.17569 (v1),
   https://arxiv.org/abs/2311.17569. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2311_17569.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Electric-Magnetic Duality and General State Decompositions for `D(ℤ₂)`

This module formalizes Section 5 of `arXiv:2311.17569v1` (`draft006.tex`),
constructing reduced density matrices on the composite electric-magnetic Hilbert space
`\mathcal{H}^{\mathrm{EM}} = \mathcal{H}^e \oplus \mathcal{H}^m` for the `D(ℤ₂)` toric code
and computing their exact von Neumann entropies under standard Lean axioms.

## Main declarations

- `emElectricDensityMatrix`, `emMagneticDensityMatrix`, `emIncoherentDensityMatrix`,
  `emIncoherentDensityMatrix_isDensityMatrix`, `emIncoherentDensityMatrix_vonNeumannEntropy`,
  `emIncoherentDensityMatrix_vonNeumannEntropy_half`.
- `closedEMBlock`, `closedEMDensityMatrix`, `closedEMUnitary`,
  `closedEMUnitary_conjTranspose_mul_self`, `closedEMBlock_eq_conj_diagonal`,
  `closedEMDensityMatrix_isDensityMatrix`, `closedEMDensityMatrix_vonNeumannEntropy`,
  `closedEMDensityMatrix_vonNeumannEntropy_of_one_le`.
- `openEMBlock`, `openEMDensityMatrix`, `openEMUnitary`, `openEMUnitary_conjTranspose_mul_self`,
  `openEMBlock_eq_conj_diagonal`, `openEMDensityMatrix_isDensityMatrix`,
  `openEMDensityMatrix_vonNeumannEntropy`, `openEMTopologicalEntropy`,
  `openEMTopologicalEntropy_zero`, `openEMTopologicalEntropy_one`,
  `openEMTopologicalEntropy_neg_one`, `openEMTopologicalEntropy_even`,
  `exists_unique_kMatrix_coherence_param`, `exists_unique_neg_kMatrix_coherence_param`.

## Source correspondence

Corresponds to `draft006.tex` (`arXiv:2311.17569v1`):
- Section 5.2 (Eqs. (5.1)–(5.3)): composite space `\mathcal{H}^{\mathrm{EM}}` and incoherent
  mixture `emIncoherentDensityMatrix`.
- Section 5.3.1 (Eqs. (5.5)–(5.8)): closed entanglement boundary on a sphere with EM-dual
  coherence (`closedEMBlock`, `closedEMDensityMatrix`), whose entropy `(n - 1) ln 2` is
  independent of `p` and `φ`.
- Section 5.3.2 (Eqs. (5.10)–(5.13)): open entanglement boundary on a disk with EM-dual
  coherence (`openEMBlock`, `openEMDensityMatrix`), topological entropy functional
  `openEMTopologicalEntropy`, and unique coherence parameters `±λ_* ∈ [-1, 1]` matching
  `-(1/2) ln 2`.

## Formalization Notes

1. In `draft006.tex` Section 5.3.1 (text after Eq. (5.8)), the eigenvectors of the `2 × 2` block
   `[[p, √(p(1-p)) e^{iφ}], [√(p(1-p)) e^{-iφ}, 1-p]]` are written with swapped coefficients
   `√(1-p) |e⟩ ± √p e^{iφ/2} |m⟩`. `closedEMBlock_eq_conj_diagonal` uses the exact orthonormal
   eigenvectors `[√p, √(1-p) e^{-iφ}]^T` (eigenvalue `1/2^{n-1}`) and
   `[√(1-p), -√p e^{-iφ}]^T` (eigenvalue `0`).
2. In `draft006.tex` Eq. (5.11), the `(1, 2)` coherence entry `f` of the `3 × 3` open-EB block is
   written `(λ / √2) e^{i(φ - φ')}`. For the block to be Hermitian with the eigenvectors in
   Eq. (5.12), the `(1, 2)` entry is `(λ / √2) e^{-i(φ - φ')}` and the `(2, 1)` entry is
   `(λ / √2) e^{i(φ - φ')}`, encoded in `openEMBlock`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2311_17569

/-! ### Section 5.2: Composite EM Hilbert Space and Incoherent Mixture -/

section IncoherentMixture

/-- Uniform reduced density matrix `ρ^e = 2^{-(n+1)} I` on the `2^{n+1}`-dimensional electric
boundary sector `\mathcal{H}^e`. -/
def emElectricDensityMatrix (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  ((2 : ℝ) ^ (n + 1))⁻¹ • 1

/-- Uniform reduced density matrix `ρ^m = 2^{-n} I` on the `2^n`-dimensional magnetic
boundary sector `\mathcal{H}^m`. -/
def emMagneticDensityMatrix (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℝ) ^ n)⁻¹ • 1

/-- `emElectricDensityMatrix n` is a quantum density matrix. -/
theorem emElectricDensityMatrix_isDensityMatrix (n : ℕ) :
    (emElectricDensityMatrix n).IsDensityMatrix := by
  have h :
      emElectricDensityMatrix n =
        ((Fintype.card (Fin (2 ^ (n + 1))) : ℝ)⁻¹ •
          (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)) := by
    simp [emElectricDensityMatrix]
  rw [h]
  exact Matrix.isDensityMatrix_inv_card_smul_one

/-- The von Neumann entropy of `emElectricDensityMatrix n` is `(n + 1) ln 2`. -/
@[simp]
theorem emElectricDensityMatrix_vonNeumannEntropy (n : ℕ) :
    (emElectricDensityMatrix n).vonNeumannEntropy = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
  have h :
      emElectricDensityMatrix n =
        ((Fintype.card (Fin (2 ^ (n + 1))) : ℝ)⁻¹ •
          (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ)) := by
    simp [emElectricDensityMatrix]
  rw [h, Matrix.vonNeumannEntropy_inv_card_smul_one]
  simp [Real.log_pow]

/-- `emMagneticDensityMatrix n` is a quantum density matrix. -/
theorem emMagneticDensityMatrix_isDensityMatrix (n : ℕ) :
    (emMagneticDensityMatrix n).IsDensityMatrix := by
  have h :
      emMagneticDensityMatrix n =
        ((Fintype.card (Fin (2 ^ n)) : ℝ)⁻¹ •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    simp [emMagneticDensityMatrix]
  rw [h]
  exact Matrix.isDensityMatrix_inv_card_smul_one

/-- The von Neumann entropy of `emMagneticDensityMatrix n` is `n ln 2`. -/
@[simp]
theorem emMagneticDensityMatrix_vonNeumannEntropy (n : ℕ) :
    (emMagneticDensityMatrix n).vonNeumannEntropy = (n : ℝ) * Real.log 2 := by
  have h :
      emMagneticDensityMatrix n =
        ((Fintype.card (Fin (2 ^ n)) : ℝ)⁻¹ •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    simp [emMagneticDensityMatrix]
  rw [h, Matrix.vonNeumannEntropy_inv_card_smul_one]
  simp [Real.log_pow]

/-- Incoherent block-diagonal reduced density matrix `ρ^p = p ρ^e ⊕ (1 - p) ρ^m` on the composite
electric-magnetic Hilbert space `\mathcal{H}^{\mathrm{EM}} = \mathcal{H}^e \oplus \mathcal{H}^m`. -/
def emIncoherentDensityMatrix (n : ℕ) (p : ℝ) :
    Matrix (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ n)) (Fin (2 ^ (n + 1)) ⊕ Fin (2 ^ n)) ℂ :=
  Matrix.fromBlocks
    (((p / (2 : ℝ) ^ (n + 1) : ℝ) : ℂ) • 1) 0 0
    ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) • 1)

private lemma real_smul_one_eq_diagonal {m : Type*} [DecidableEq m] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix m m ℂ)) = Matrix.diagonal fun _ : m ↦ RCLike.ofReal c := by
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma posSemidef_real_smul_one {m : Type*} [DecidableEq m] {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  rw [real_smul_one_eq_diagonal, Matrix.posSemidef_diagonal_iff]
  intro _
  rw [RCLike.nonneg_iff]
  exact ⟨by simpa using hc, by simp⟩

private lemma isHermitian_real_smul_one {m : Type*} [DecidableEq m] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

private lemma vonNeumannEntropy_real_smul_one {m : Type*} [Fintype m] [DecidableEq m] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix m m ℂ)).vonNeumannEntropy =
      (Fintype.card m : ℝ) * Real.negMulLog c := by
  rw [real_smul_one_eq_diagonal, Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) (fun _ : m ↦ c)]
  simp

/-- For `0 ≤ p ≤ 1`, the incoherent EM mixture `emIncoherentDensityMatrix n p` is a density
matrix. -/
theorem emIncoherentDensityMatrix_isDensityMatrix (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (emIncoherentDensityMatrix n p).IsDensityMatrix := by
  rw [emIncoherentDensityMatrix, Matrix.isDensityMatrix_fromBlocks_zero_iff]
  refine ⟨posSemidef_real_smul_one (by positivity),
    posSemidef_real_smul_one (div_nonneg (sub_nonneg.mpr hp1) (by positivity)), ?_⟩
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have h1 : (2 : ℂ) ^ (n + 1) ≠ 0 := by positivity
  have h2 : (2 : ℂ) ^ n ≠ 0 := by positivity
  push_cast
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
  ring

private lemma two_pow_mul_negMulLog_div (k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ k * Real.negMulLog (x / (2 : ℝ) ^ k) =
      Real.negMulLog x + x * (k : ℝ) * Real.log 2 := by
  have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [div_eq_mul_inv, Real.negMulLog_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  simp only [Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul]
  calc
    -(x * Real.log x) + (2 : ℝ) ^ k * (x * -(((2 : ℝ) ^ k)⁻¹ * -((k : ℝ) * Real.log 2))) =
      -(x * Real.log x) + x * (((2 : ℝ) ^ k) * ((2 : ℝ) ^ k)⁻¹) * (k : ℝ) * Real.log 2 := by
        ring
    _ = -(x * Real.log x) + x * (k : ℝ) * Real.log 2 := by
        rw [mul_inv_cancel₀ hk, mul_one]

/-- Exact von Neumann entropy of the incoherent electric-magnetic mixture `ρ^p`. -/
theorem emIncoherentDensityMatrix_vonNeumannEntropy (n : ℕ) (p : ℝ) :
    (emIncoherentDensityMatrix n p).vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 - p * Real.log p - (1 - p) * Real.log (2 - 2 * p) := by
  rw [emIncoherentDensityMatrix,
    (isHermitian_real_smul_one _).vonNeumannEntropy_fromBlocks_zero (isHermitian_real_smul_one _),
    vonNeumannEntropy_real_smul_one, vonNeumannEntropy_real_smul_one]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [two_pow_mul_negMulLog_div (n + 1) p, two_pow_mul_negMulLog_div n (1 - p)]
  have hlog : (1 - p) * Real.log (2 - 2 * p) =
      (1 - p) * Real.log 2 + (1 - p) * Real.log (1 - p) := by
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have h2p : 2 - 2 * p = 2 * (1 - p) := by ring
      rw [h2p, Real.log_mul two_ne_zero (sub_ne_zero.mpr (Ne.symm hp1))]
      ring
  rw [hlog]
  simp only [Real.negMulLog, Nat.cast_add, Nat.cast_one]
  ring

/-- At the EM-symmetric probability `p = 1 / 2`, the incoherent mixture `ρ^{1/2}` has von Neumann
entropy `(n + 1) ln 2 + (1 / 2) ln 2`. -/
theorem emIncoherentDensityMatrix_vonNeumannEntropy_half (n : ℕ) :
    (emIncoherentDensityMatrix n (1 / 2)).vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 2 := by
  rw [emIncoherentDensityMatrix_vonNeumannEntropy]
  have h1 : (2 : ℝ) - 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_one, mul_zero, sub_zero, h2, Real.log_inv]
  ring

end IncoherentMixture

/-! ### Section 5.3.1: Closed Entanglement Boundary with EM-Dual Coherence -/

section ClosedEB

/-- Single `2 × 2` EM-coherent block for a closed-EB configuration on a sphere with electric
weight `p`, magnetic weight `1 - p`, and relative phase `φ`. -/
def closedEMBlock (n : ℕ) (p φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoByTwoHermitian (p / (2 : ℝ) ^ (n - 1)) ((1 - p) / (2 : ℝ) ^ (n - 1))
    (((Real.sqrt (p * (1 - p)) / (2 : ℝ) ^ (n - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ : ℂ)))

lemma closedEMBlock_def (n : ℕ) (p φ : ℝ) :
    closedEMBlock n p φ =
      Matrix.twoByTwoHermitian (p / (2 : ℝ) ^ (n - 1)) ((1 - p) / (2 : ℝ) ^ (n - 1))
        (((Real.sqrt (p * (1 - p)) / (2 : ℝ) ^ (n - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ))) := by
  simp [closedEMBlock]

/-- Reduced density matrix `ρ^p` on a sphere decomposed into `2^{n - 1}` identical `2 × 2`
EM-coherent blocks. -/
def closedEMDensityMatrix (n : ℕ) (p φ : ℝ) :
    Matrix (Fin 2 × Fin (2 ^ (n - 1))) (Fin 2 × Fin (2 ^ (n - 1))) ℂ :=
  Matrix.blockDiagonal fun _ : Fin (2 ^ (n - 1)) ↦ closedEMBlock n p φ

private def closedEMUnitaryEntry (p φ : ℝ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => (Real.sqrt p : ℂ)
  | 0, 1 => (Real.sqrt (1 - p) : ℂ)
  | 1, 0 => (Real.sqrt (1 - p) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
  | 1, 1 => -(Real.sqrt p : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))

/-- Explicit `2 × 2` unitary eigenbasis matrix diagonalizing `closedEMBlock n p φ`. -/
def closedEMUnitary (p φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (closedEMUnitaryEntry p φ)

/-- For `0 ≤ p ≤ 1` and any phase `φ`, `closedEMUnitary p φ` is unitary (`Uᴴ * U = 1`). -/
theorem closedEMUnitary_conjTranspose_mul_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) :
    (closedEMUnitary p φ)ᴴ * closedEMUnitary p φ = 1 := by
  have hp_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hq_sq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = 1 - (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hexp_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp_mul :
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [closedEMUnitary, closedEMUnitaryEntry, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
      neg_mul, mul_neg, neg_neg, hexp_conj]
  · linear_combination hp_sq + (1 - (p : ℂ)) * hexp_mul +
      (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) * hq_sq
  · linear_combination -(Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * hexp_mul
  · linear_combination -(Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * hexp_mul
  · linear_combination hq_sq + (p : ℂ) * hexp_mul +
      (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) * hp_sq

/-- Eigenvalue profile `![2^{-(n - 1)}, 0]` of each `2 × 2` closed-EB EM-coherent block. -/
def closedEMEigenvalues (n : ℕ) : Fin 2 → ℝ :=
  ![((2 : ℝ) ^ (n - 1))⁻¹, 0]

/-- Spectral factorization `closedEMBlock n p φ = U * diagonal ![2^{-(n - 1)}, 0] * Uᴴ` for
`0 ≤ p ≤ 1`. -/
theorem closedEMBlock_eq_conj_diagonal (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) :
    closedEMBlock n p φ =
      closedEMUnitary p φ *
        (Matrix.diagonal fun i : Fin 2 ↦ RCLike.ofReal (closedEMEigenvalues n i)) *
        (closedEMUnitary p φ)ᴴ := by
  have hp_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hq_sq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = 1 - (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hpq : (Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) = (Real.sqrt (p * (1 - p)) : ℂ) := by
    exact_mod_cast (Real.sqrt_mul hp0 (1 - p)).symm
  have hexp_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp_conj_pos :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hexp_mul :
      Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [closedEMBlock, closedEMUnitary, closedEMUnitaryEntry, closedEMEigenvalues,
      Matrix.twoByTwoHermitian_zero_zero, Matrix.twoByTwoHermitian_zero_one,
      Matrix.twoByTwoHermitian_one_zero, Matrix.twoByTwoHermitian_one_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add,
      Complex.star_def, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_one, neg_mul, hexp_conj, hexp_conj_pos]
  · rw [div_eq_mul_inv, ← hp_sq]; ring
  · rw [div_eq_mul_inv, ← hpq]; ring
  · rw [div_eq_mul_inv, ← hpq]; ring
  · rw [div_eq_mul_inv, ← hq_sq]
    linear_combination -((Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ)) *
      ((2 : ℂ) ^ (n - 1))⁻¹ * hexp_mul

/-- For `0 ≤ p ≤ 1` and any phase `φ`, `closedEMDensityMatrix n p φ` is a density matrix. -/
theorem closedEMDensityMatrix_isDensityMatrix (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : ℝ) :
    (closedEMDensityMatrix n p φ).IsDensityMatrix := by
  rw [closedEMDensityMatrix, Matrix.isDensityMatrix_blockDiagonal_iff]
  have hU := closedEMUnitary_conjTranspose_mul_self hp0 hp1 φ
  have hblk := closedEMBlock_eq_conj_diagonal n hp0 hp1 φ
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [hblk, Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self hU,
      Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simp⟩
    rw [RCLike.ofReal_re]
    fin_cases i <;> simp [closedEMEigenvalues]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have htr : (closedEMBlock n p φ).trace = (((2 : ℝ) ^ (n - 1))⁻¹ : ℂ) := by
      rw [hblk, Matrix.trace_conj_of_conjTranspose_mul_self hU]
      simp [Matrix.trace_diagonal, closedEMEigenvalues, Fin.sum_univ_two]
    rw [htr]
    have h2 : (2 : ℂ) ^ (n - 1) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ h2

/-- The von Neumann entropy of `closedEMDensityMatrix n p φ` equals `(n - 1) ln 2`, independent
of the probability parameter `p ∈ [0, 1]` and phase `φ`. -/
theorem closedEMDensityMatrix_vonNeumannEntropy (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : ℝ) :
    (closedEMDensityMatrix n p φ).vonNeumannEntropy = ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
  have hU := closedEMUnitary_conjTranspose_mul_self hp0 hp1 φ
  have hblk := closedEMBlock_eq_conj_diagonal n hp0 hp1 φ
  have hB : ∀ _ : Fin (2 ^ (n - 1)), (closedEMBlock n p φ).IsHermitian := fun _ ↦
    Matrix.isHermitian_twoByTwoHermitian _ _ _
  rw [closedEMDensityMatrix, Matrix.IsHermitian.vonNeumannEntropy_blockDiagonal hB]
  have hent :
      (closedEMBlock n p φ).vonNeumannEntropy =
        ((2 : ℝ) ^ (n - 1))⁻¹ * (((n - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [hblk,
      Matrix.vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal
        (𝕜 := ℂ) hU (closedEMEigenvalues n),
      Fin.sum_univ_two]
    simp only [closedEMEigenvalues, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul]
    ring
  simp only [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]

/-- For `1 ≤ n` and `0 ≤ p ≤ 1`, the closed-EB EM-coherent density matrix has von Neumann entropy
`n ln 2 - ln 2`. -/
theorem closedEMDensityMatrix_vonNeumannEntropy_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) :
    (closedEMDensityMatrix n p φ).vonNeumannEntropy = (n : ℝ) * Real.log 2 - Real.log 2 := by
  rw [closedEMDensityMatrix_vonNeumannEntropy n hp0 hp1 φ, Nat.cast_sub hn, Nat.cast_one]
  ring

end ClosedEB

/-! ### Section 5.3.2: Open Entanglement Boundary with EM-Dual Coherence -/

section OpenEB

private def openEMCoreEntry (lam φ φ' : ℝ) : Fin 3 → Fin 3 → ℂ
  | 0, 0 => (1 / 2 : ℂ)
  | 0, 1 => (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  | 0, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ' : ℂ))
  | 1, 0 => (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
  | 1, 1 => (1 / 2 : ℂ)
  | 1, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((φ : ℂ) - (φ' : ℂ)))
  | 2, 0 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ' : ℂ))
  | 2, 1 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ)))
  | 2, 2 => 1

/-- Single `3 × 3` EM-coherent block for an open-EB triplet on a disk with junction coherence
parameter `λ` and relative phases `φ, φ'`. -/
def openEMBlock (n : ℕ) (lam φ φ' : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) • Matrix.of (openEMCoreEntry lam φ φ')

/-- Reduced density matrix on a disk decomposed into `2^n` identical `3 × 3` EM-coherent
triplet blocks. -/
def openEMDensityMatrix (n : ℕ) (lam φ φ' : ℝ) :
    Matrix (Fin 3 × Fin (2 ^ n)) (Fin 3 × Fin (2 ^ n)) ℂ :=
  Matrix.blockDiagonal fun _ : Fin (2 ^ n) ↦ openEMBlock n lam φ φ'

private lemma openEMBlock_isHermitian (n : ℕ) (lam φ φ' : ℝ) :
    (openEMBlock n lam φ φ').IsHermitian := by
  have hexp1 :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hexp1' :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp2 :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ' : ℂ))) =
        Complex.exp (-(Complex.I * (φ' : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hexp2' :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ' : ℂ)))) =
        Complex.exp (Complex.I * (φ' : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp3 :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((φ : ℂ) - (φ' : ℂ))))) =
        Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ))) := by
    rw [← Complex.exp_conj]; simp
  have hexp3' :
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ)))) =
        Complex.exp (-(Complex.I * ((φ : ℂ) - (φ' : ℂ)))) := by
    rw [← Complex.exp_conj]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [openEMBlock, openEMCoreEntry, Matrix.conjTranspose_apply, neg_mul,
      hexp1, hexp1', hexp2, hexp2', hexp3, hexp3']

private def openEMUnitaryEntry (φ φ' : ℝ) : Fin 3 → Fin 3 → ℂ
  | 0, 0 => (1 / 2 : ℂ)
  | 0, 1 => (1 / 2 : ℂ)
  | 0, 2 => ((Real.sqrt 2)⁻¹ : ℂ)
  | 1, 0 => (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
  | 1, 1 => (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
  | 1, 2 => -((Real.sqrt 2)⁻¹ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
  | 2, 0 => ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ' : ℂ))
  | 2, 1 => -((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ' : ℂ))
  | 2, 2 => 0

/-- Explicit `3 × 3` unitary eigenbasis matrix diagonalizing `openEMBlock n lam φ φ'`. -/
def openEMUnitary (φ φ' : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (openEMUnitaryEntry φ φ')

/-- For any phases `φ, φ'`, `openEMUnitary φ φ'` is unitary (`Uᴴ * U = 1`). -/
theorem openEMUnitary_conjTranspose_mul_self (φ φ' : ℝ) :
    (openEMUnitary φ φ')ᴴ * openEMUnitary φ φ' = 1 := by
  have hr2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    rw [← mul_inv, hr2]; norm_num
  have hhalf2 : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = (1 / 2 : ℂ) := by
    linear_combination (1 / 4 : ℂ) * hr2
  have hexp1_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp2_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ' : ℂ)))) =
        Complex.exp (Complex.I * (φ' : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp1 :
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2 :
      Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ' : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [openEMUnitary, openEMUnitaryEntry, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      zero_ne_one, one_ne_zero, (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      Complex.star_def, Complex.ofReal_div, Complex.ofReal_ofNat,
      map_mul, map_div₀, map_inv₀, map_neg, map_zero, map_one, map_ofNat, Complex.conj_ofReal,
      neg_mul, mul_neg, neg_zero, mul_zero, zero_mul, add_zero, hexp1_conj, hexp2_conj]
  · linear_combination (1 / 4 : ℂ) * hexp1 + (1 / 2 : ℂ) * hexp2 +
      (Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ' : ℂ)))) * hhalf2
  · linear_combination (1 / 4 : ℂ) * hexp1 - (1 / 2 : ℂ) * hexp2 -
      (Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ' : ℂ)))) * hhalf2
  · linear_combination -(1 / 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * hexp1
  · linear_combination (1 / 4 : ℂ) * hexp1 - (1 / 2 : ℂ) * hexp2 -
      (Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ' : ℂ)))) * hhalf2
  · linear_combination (1 / 4 : ℂ) * hexp1 + (1 / 2 : ℂ) * hexp2 +
      (Complex.exp (Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ' : ℂ)))) * hhalf2
  · linear_combination -(1 / 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * hexp1
  · linear_combination -(1 / 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * hexp1
  · linear_combination -(1 / 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) * hexp1
  · linear_combination
      (1 + Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) * hinv2 +
        (1 / 2 : ℂ) * hexp1

/-- Eigenvalue profile `![(1 + λ) / 2^{n + 1}, (1 - λ) / 2^{n + 1}, 0]` of each `3 × 3` open-EB
EM-coherent block. -/
def openEMEigenvalues (n : ℕ) (lam : ℝ) : Fin 3 → ℝ :=
  ![(1 + lam) / (2 : ℝ) ^ (n + 1), (1 - lam) / (2 : ℝ) ^ (n + 1), 0]

/-- Spectral factorization
`openEMBlock n lam φ φ' = U * diagonal ![(1 + λ)/2^{n+1}, (1 - λ)/2^{n+1}, 0] * Uᴴ`. -/
theorem openEMBlock_eq_conj_diagonal (n : ℕ) (lam φ φ' : ℝ) :
    openEMBlock n lam φ φ' =
      openEMUnitary φ φ' *
        (Matrix.diagonal fun i : Fin 3 ↦ RCLike.ofReal (openEMEigenvalues n lam i)) *
        (openEMUnitary φ φ')ᴴ := by
  have hr2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hexp1_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)))) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp2_conj :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ' : ℂ)))) =
        Complex.exp (Complex.I * (φ' : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hexp1_mul :
      Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2_mul :
      Complex.exp (-(Complex.I * (φ' : ℂ))) * Complex.exp (Complex.I * (φ' : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp12 :
      Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ' : ℂ)) =
        Complex.exp (-(Complex.I * ((φ : ℂ) - (φ' : ℂ)))) := by
    rw [← Complex.exp_add]
    congr 1; ring
  have hexp21 :
      Complex.exp (-(Complex.I * (φ' : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1; ring
  have hsqrt_div : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    have hr0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    calc
      (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
        rw [hr2]
      _ = (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [div_mul_eq_div_div, div_self hr0, one_div]
  have hd0 :
      RCLike.ofReal (openEMEigenvalues n lam 0) = (1 + (lam : ℂ)) * ((2 : ℂ) ^ (n + 1))⁻¹ := by
    simp [openEMEigenvalues, div_eq_mul_inv]
  have hd1 :
      RCLike.ofReal (openEMEigenvalues n lam 1) = (1 - (lam : ℂ)) * ((2 : ℂ) ^ (n + 1))⁻¹ := by
    simp [openEMEigenvalues, div_eq_mul_inv]
  have hd2 : (RCLike.ofReal (openEMEigenvalues n lam 2) : ℂ) = 0 := by
    simp [openEMEigenvalues]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [openEMBlock, openEMCoreEntry, openEMUnitary, openEMUnitaryEntry,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      zero_ne_one, one_ne_zero, (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      hd0, hd1, hd2, mul_zero, zero_mul, add_zero, zero_add,
      Complex.star_def, Complex.ofReal_div, Complex.ofReal_ofNat,
      map_mul, map_div₀, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      neg_mul, mul_neg, hexp1_conj, hexp2_conj]
  · ring
  · ring
  · rw [hsqrt_div, div_eq_mul_inv]; ring
  · ring
  · linear_combination -((2 : ℂ) ^ (n + 1))⁻¹ * (1 / 2) * hexp1_mul
  · rw [← hexp12, hsqrt_div, div_eq_mul_inv]; ring
  · rw [hsqrt_div, div_eq_mul_inv]; ring
  · rw [← hexp21, hsqrt_div, div_eq_mul_inv]; ring
  · rw [hsqrt_div]
    have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, hr2]; norm_num
    linear_combination -((2 : ℂ) ^ (n + 1))⁻¹ * hexp2_mul -
      2 * ((2 : ℂ) ^ (n + 1))⁻¹ *
        (Complex.exp (-(Complex.I * (φ' : ℂ))) * Complex.exp (Complex.I * (φ' : ℂ))) * hinv2

/-- For `-1 ≤ λ ≤ 1` and any phases `φ, φ'`, `openEMDensityMatrix n lam φ φ'` is a density
matrix. -/
theorem openEMDensityMatrix_isDensityMatrix (n : ℕ) {lam : ℝ} (h1 : -1 ≤ lam) (h2 : lam ≤ 1)
    (φ φ' : ℝ) :
    (openEMDensityMatrix n lam φ φ').IsDensityMatrix := by
  rw [openEMDensityMatrix, Matrix.isDensityMatrix_blockDiagonal_iff]
  have hU := openEMUnitary_conjTranspose_mul_self φ φ'
  have hblk := openEMBlock_eq_conj_diagonal n lam φ φ'
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [hblk, Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self hU,
      Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simp⟩
    rw [RCLike.ofReal_re]
    fin_cases i
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
    · exact le_rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have htr : (openEMBlock n lam φ φ').trace = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
      rw [hblk, Matrix.trace_conj_of_conjTranspose_mul_self hU]
      simp only [Matrix.trace_diagonal, openEMEigenvalues, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.ofReal_eq_complex_ofReal]
      have hd2 : (![(1 + lam) / (2 : ℝ) ^ (n + 1), (1 - lam) / (2 : ℝ) ^ (n + 1), 0] 2) = 0 := rfl
      rw [hd2]
      push_cast
      have hpow : (2 : ℂ) ^ n ≠ 0 := by positivity
      have h2n1 : (2 : ℂ) ^ (n + 1) = 2 * (2 : ℂ) ^ n := by ring
      rw [h2n1]
      field_simp [hpow]
      ring
    rw [htr]
    have hpow : (2 : ℂ) ^ n ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hpow

/-- Exact von Neumann entropy of the open-EB EM-coherent density matrix on a disk. -/
theorem openEMDensityMatrix_vonNeumannEntropy (n : ℕ) (lam φ φ' : ℝ) :
    (openEMDensityMatrix n lam φ φ').vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 -
        ((1 + lam) / 2) * Real.log (1 + lam) - ((1 - lam) / 2) * Real.log (1 - lam) := by
  have hU := openEMUnitary_conjTranspose_mul_self φ φ'
  have hblk := openEMBlock_eq_conj_diagonal n lam φ φ'
  have hB : ∀ _ : Fin (2 ^ n), (openEMBlock n lam φ φ').IsHermitian := fun _ ↦
    openEMBlock_isHermitian n lam φ φ'
  rw [openEMDensityMatrix, Matrix.IsHermitian.vonNeumannEntropy_blockDiagonal hB]
  have hent :
      (openEMBlock n lam φ φ').vonNeumannEntropy =
        ((2 : ℝ) ^ (n + 1))⁻¹ *
          (Real.negMulLog (1 + lam) + Real.negMulLog (1 - lam) +
            2 * ((n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [hblk,
      Matrix.vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal
        (𝕜 := ℂ) hU (openEMEigenvalues n lam),
      Fin.sum_univ_three]
    have hd2 : openEMEigenvalues n lam 2 = 0 := rfl
    rw [hd2, Real.negMulLog_zero, add_zero]
    simp only [openEMEigenvalues, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h1 := two_pow_mul_negMulLog_div (n + 1) (1 + lam)
    have h2 := two_pow_mul_negMulLog_div (n + 1) (1 - lam)
    calc
      Real.negMulLog ((1 + lam) / (2 : ℝ) ^ (n + 1)) +
          Real.negMulLog ((1 - lam) / (2 : ℝ) ^ (n + 1)) =
        ((2 : ℝ) ^ (n + 1))⁻¹ *
          ((2 : ℝ) ^ (n + 1) * Real.negMulLog ((1 + lam) / (2 : ℝ) ^ (n + 1)) +
            (2 : ℝ) ^ (n + 1) * Real.negMulLog ((1 - lam) / (2 : ℝ) ^ (n + 1))) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul, one_mul]
      _ = ((2 : ℝ) ^ (n + 1))⁻¹ *
            (Real.negMulLog (1 + lam) + Real.negMulLog (1 - lam) +
              2 * ((n + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [h1, h2]
        ring
  simp only [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hratio : (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1))⁻¹ = (1 / 2 : ℝ) := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul, one_div]
  rw [← mul_assoc, hratio]
  simp only [Real.negMulLog]
  ring

/-- Subleading topological entanglement entropy term `S_{\mathrm{TEE}}(λ)` for the open-EB
EM-coherent density matrix on a disk. -/
def openEMTopologicalEntropy (lam : ℝ) : ℝ :=
  -((1 + lam) / 2) * Real.log (1 + lam) - ((1 - lam) / 2) * Real.log (1 - lam)

lemma openEMTopologicalEntropy_def (lam : ℝ) :
    openEMTopologicalEntropy lam =
      -((1 + lam) / 2) * Real.log (1 + lam) - ((1 - lam) / 2) * Real.log (1 - lam) := by
  simp [openEMTopologicalEntropy]

private lemma openEMTopologicalEntropy_eq_half_negMulLog (lam : ℝ) :
    openEMTopologicalEntropy lam =
      (1 / 2 : ℝ) * (Real.negMulLog (1 + lam) + Real.negMulLog (1 - lam)) := by
  simp only [openEMTopologicalEntropy, Real.negMulLog]
  ring

/-- Decomposition of `openEMDensityMatrix`'s von Neumann entropy into the area-law term
`(n + 1) ln 2` and `openEMTopologicalEntropy lam`. -/
theorem openEMDensityMatrix_vonNeumannEntropy_eq_add_topological (n : ℕ) (lam φ φ' : ℝ) :
    (openEMDensityMatrix n lam φ φ').vonNeumannEntropy =
      ((n + 1 : ℕ) : ℝ) * Real.log 2 + openEMTopologicalEntropy lam := by
  rw [openEMDensityMatrix_vonNeumannEntropy, openEMTopologicalEntropy_def]
  ring

/-- `openEMTopologicalEntropy` is continuous on `ℝ`. -/
theorem openEMTopologicalEntropy_continuous : Continuous openEMTopologicalEntropy := by
  have h :
      openEMTopologicalEntropy =
        fun lam ↦ (1 / 2 : ℝ) * (Real.negMulLog (1 + lam) + Real.negMulLog (1 - lam)) := by
    ext lam
    exact openEMTopologicalEntropy_eq_half_negMulLog lam
  rw [h]
  exact continuous_const.mul
    ((Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)))

/-- At `λ = 0`, `openEMTopologicalEntropy 0 = 0`. -/
@[simp]
theorem openEMTopologicalEntropy_zero : openEMTopologicalEntropy 0 = 0 := by
  simp [openEMTopologicalEntropy]

/-- At `λ = 1`, `openEMTopologicalEntropy 1 = -ln 2`. -/
@[simp]
theorem openEMTopologicalEntropy_one : openEMTopologicalEntropy 1 = -Real.log 2 := by
  simp only [openEMTopologicalEntropy, sub_self, zero_div, Real.log_zero, mul_zero, sub_zero]
  norm_num

/-- `openEMTopologicalEntropy` is an even function of `λ`. -/
@[simp]
theorem openEMTopologicalEntropy_even (lam : ℝ) :
    openEMTopologicalEntropy (-lam) = openEMTopologicalEntropy lam := by
  simp only [openEMTopologicalEntropy, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- At `λ = -1`, `openEMTopologicalEntropy (-1) = -ln 2`. -/
theorem openEMTopologicalEntropy_neg_one : openEMTopologicalEntropy (-1) = -Real.log 2 := by
  rw [openEMTopologicalEntropy_even, openEMTopologicalEntropy_one]

/-- `openEMTopologicalEntropy` is strictly antitone on `[0, 1]`. -/
theorem openEMTopologicalEntropy_strictAntiOn :
    StrictAntiOn openEMTopologicalEntropy (Set.Icc (0 : ℝ) 1) := by
  have hfn :
      openEMTopologicalEntropy =
        fun lam ↦ (1 / 2 : ℝ) * (Real.negMulLog (1 + lam) + Real.negMulLog (1 - lam)) := by
    ext lam
    exact openEMTopologicalEntropy_eq_half_negMulLog lam
  rw [hfn]
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · rw [← hfn]
    exact openEMTopologicalEntropy_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hx1⟩
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.negMulLog (1 + y)) ((-Real.log (1 + x) - 1) * 1) x :=
      (Real.hasDerivAt_negMulLog (by linarith)).comp x h1
    have hd2 :
        HasDerivAt (fun y : ℝ ↦ Real.negMulLog (1 - y)) ((-Real.log (1 - x) - 1) * (-1)) x :=
      (Real.hasDerivAt_negMulLog (by linarith)).comp x h2
    have hd :
        HasDerivAt
          (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.negMulLog (1 + y) + Real.negMulLog (1 - y)))
          ((1 / 2 : ℝ) * ((-Real.log (1 + x) - 1) * 1 + (-Real.log (1 - x) - 1) * (-1))) x :=
      (hd1.add hd2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]
    have hlog_lt : Real.log (1 - x) < Real.log (1 + x) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith

/-- There exists a unique coherence parameter `λ ∈ [0, 1]` reproducing the `K`-matrix
topological entanglement entropy `-(1 / 2) ln 2`. -/
theorem exists_unique_kMatrix_coherence_param :
    ∃! lam ∈ Set.Icc (0 : ℝ) 1, openEMTopologicalEntropy lam = -(1 / 2 : ℝ) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmem :
      -(1 / 2 : ℝ) * Real.log 2 ∈
        Set.Icc (openEMTopologicalEntropy 1) (openEMTopologicalEntropy 0) := by
    rw [openEMTopologicalEntropy_one, openEMTopologicalEntropy_zero]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      openEMTopologicalEntropy_continuous.continuousOn hmem
  refine ⟨lam, ⟨hlam_mem, hlam_eq⟩, fun μ ⟨hμ_mem, hμ_eq⟩ ↦ ?_⟩
  exact openEMTopologicalEntropy_strictAntiOn.injOn hμ_mem hlam_mem (hμ_eq.trans hlam_eq.symm)

/-- There exists a unique negative coherence parameter `λ ∈ [-1, 0]` reproducing the `K`-matrix
topological entanglement entropy `-(1 / 2) ln 2`. -/
theorem exists_unique_neg_kMatrix_coherence_param :
    ∃! lam ∈ Set.Icc (-1 : ℝ) 0, openEMTopologicalEntropy lam = -(1 / 2 : ℝ) * Real.log 2 := by
  obtain ⟨lam, ⟨hlam_mem, hlam_eq⟩, huniq⟩ := exists_unique_kMatrix_coherence_param
  refine ⟨-lam, ⟨⟨by linarith [hlam_mem.2], by linarith [hlam_mem.1]⟩, ?_⟩,
      fun μ ⟨hμ_mem, hμ_eq⟩ ↦ ?_⟩
  · rw [openEMTopologicalEntropy_even, hlam_eq]
  · have hneg_mem : -μ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hμ_mem.2], by linarith [hμ_mem.1]⟩
    have hneg_eq : openEMTopologicalEntropy (-μ) = -(1 / 2 : ℝ) * Real.log 2 := by
      rw [openEMTopologicalEntropy_even, hμ_eq]
    have h := huniq (-μ) ⟨hneg_mem, hneg_eq⟩
    linarith

end OpenEB

end Papers.arxiv_2311_17569

end

end
