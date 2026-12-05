module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wu, "Topological invariant of multilayer
   Haldane models with irregular stackings", arXiv:2302.00307 (v1),
   https://arxiv.org/abs/2302.00307v1, DOI: https://doi.org/10.1088/1361-648X/acdbf6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilayer Graphene and Multilayer Haldane Models

Formalizes the monolayer and multilayer graphene and Haldane tight-binding Hamiltonians, chiral
interlayer hoppings, anticommutation relations, AA and ABAB graphene dispersion spectra, and the
chiral decomposition of irregular stacking sequences from `arXiv:2302.00307v1` under standard Lean
axioms.

## Main declarations

* `sigma1`, `sigma2`, `sigma3`, `pauli_eq_smul_sigma`: Pauli matrices via `TauCeti.pauli`.
* `monolayerGraphene`, `monolayerHaldane`, `interlayerHopping`, `stackingHopping`: monolayer
  Hamiltonians and nearest-layer couplings.
* `blockDiagLayers`, `tridiagHoppingMatrix`, `multilayerBlockHam`, `multilayerGrapheneGen`,
  `multilayerHaldaneGen`, `multilayerGraphene`, `multilayerHaldane`, `aaMultilayerGraphene`,
  `ababMultilayerGraphene`, `abcMultilayerGraphene`: multilayer block Hamiltonians.
* `one_kronecker_sigma3_mul_tridiagHoppingMatrix`, `h3_anticomm_multilayerGrapheneGen`,
  `h3_anticomm_multilayerGraphene`: sublattice-chiral anticommutation relations.
* `det_aaMultilayerGraphene_sub_smul_one`, `mem_spectrum_real_aaMultilayerGraphene_iff`,
  `det_ababMultilayerGraphene_sub_smul_one`, `mem_spectrum_real_ababMultilayerGraphene_iff`:
  exact characteristic polynomials and real spectra of AA- and ABAB-stacked multilayer graphene.
* `chiralDecomposition`, `chiralDecomposition_sum`, `exists_two_le_mem_chiralDecomposition`:
  longest-chain chiral decomposition of irregular stacking sequences.

## Source correspondence

* , : `multilayerGraphene`, `aaMultilayerGraphene`,
  `ababMultilayerGraphene`, `abcMultilayerGraphene`, `det_aaMultilayerGraphene_sub_smul_one`,
  `det_ababMultilayerGraphene_sub_smul_one`, `chiralDecomposition`.
* , , , : `monolayerHaldane`,
  `stackingHopping_true_eq`, `stackingHopping_false_eq`, `multilayerHaldane_eq_h3_add_graphene`,
  `multilayerHaldane_eq_sum_sigma_add`, `h3_anticomm_multilayerGrapheneGen`,
  `h3_anticomm_multilayerGraphene`.

## Formalization Notes

* In , `t_{i,i+1} (\sigma_1 \pm i \sigma_2)` omits a factor of `1 / 2` because
  `\sigma_1 \pm i \sigma_2` has off-diagonal entry `2`; `stackingHopping_true_eq` and
  `stackingHopping_false_eq` prove `(t / 2) • (\sigma_1 \pm i \sigma_2)`.
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Matrix Polynomial
open scoped BigOperators Kronecker Matrix

/-! ### 1. Pauli Matrices via `TauCeti.pauli` -/

/-- First Pauli matrix `σ₁` defined via `TauCeti.pauli`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- Second Pauli matrix `σ₂` defined via `TauCeti.pauli`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- Third Pauli matrix `σ₃` defined via `TauCeti.pauli`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem sigma1_def : sigma1 = TauCeti.pauli ![1, 0, 0] := by rfl
theorem sigma2_def : sigma2 = TauCeti.pauli ![0, 1, 0] := by rfl
theorem sigma3_def : sigma3 = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Explicit `2 × 2` matrix entry form of `sigma1`. -/
theorem sigma1_eq : sigma1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [sigma1_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit `2 × 2` matrix entry form of `sigma2`. -/
theorem sigma2_eq : sigma2 = !![(0 : ℂ), -I; I, 0] := by
  rw [sigma2_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit `2 × 2` matrix entry form of `sigma3`. -/
theorem sigma3_eq : sigma3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [sigma3_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem sigma1_apply (i j : Fin 2) : sigma1 i j = !![(0 : ℂ), 1; 1, 0] i j := by
  rw [sigma1_eq]
@[simp] theorem sigma2_apply (i j : Fin 2) : sigma2 i j = !![(0 : ℂ), -I; I, 0] i j := by
  rw [sigma2_eq]
@[simp] theorem sigma3_apply (i j : Fin 2) : sigma3 i j = !![(1 : ℂ), 0; 0, -1] i j := by
  rw [sigma3_eq]

/-- Linear expansion of `TauCeti.pauli ![h₁, h₂, h₃]` in the `sigma1, sigma2, sigma3` basis. -/
theorem pauli_eq_smul_sigma (h₁ h₂ h₃ : ℝ) :
    TauCeti.pauli ![h₁, h₂, h₃] =
      (h₁ : ℂ) • sigma1 + (h₂ : ℂ) • sigma2 + (h₃ : ℂ) • sigma3 := by
  rw [TauCeti.pauli_apply]; ext i j; (fin_cases i <;> fin_cases j <;> simp); ring

theorem isHermitian_sigma1 : sigma1.IsHermitian := TauCeti.isHermitian_pauli _
theorem isHermitian_sigma2 : sigma2.IsHermitian := TauCeti.isHermitian_pauli _
theorem isHermitian_sigma3 : sigma3.IsHermitian := TauCeti.isHermitian_pauli _

@[simp] theorem sigma1_mul_sigma1 : sigma1 * sigma1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma2_mul_sigma2 : sigma2 * sigma2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma3_mul_sigma3 : sigma3 * sigma3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sigma1_mul_sigma3_add : sigma1 * sigma3 + sigma3 * sigma1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sigma2_mul_sigma3_add : sigma2 * sigma3 + sigma3 * sigma2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem sigma1_mul_sigma2_add : sigma1 * sigma2 + sigma2 * sigma1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem sigma3_transpose : sigma3ᵀ = sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Monolayer Hamiltonians and Nearest-Layer Hoppings -/

/-- Monolayer graphene Dirac-cone Hamiltonian `H₁^G` at Fermi velocity `v` and momentum `(p₁, p₂)`.
-/
def monolayerGraphene (v p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![v * p₁, v * p₂, 0]

theorem monolayerGraphene_def (v p₁ p₂ : ℝ) :
    monolayerGraphene v p₁ p₂ = TauCeti.pauli ![v * p₁, v * p₂, 0] := by rfl
@[simp] theorem monolayerGraphene_apply (v p₁ p₂ : ℝ) (i j : Fin 2) :
    monolayerGraphene v p₁ p₂ i j = TauCeti.pauli ![v * p₁, v * p₂, 0] i j := by rfl

/-- Explicit `2 × 2` matrix entry form of `monolayerGraphene`. -/
theorem monolayerGraphene_eq (v p₁ p₂ : ℝ) :
    monolayerGraphene v p₁ p₂ =
      !![(0 : ℂ), (v : ℂ) * ((p₁ : ℂ) - I * p₂); (v : ℂ) * ((p₁ : ℂ) + I * p₂), 0] := by
  rw [monolayerGraphene_def, TauCeti.pauli_apply]
  ext i j; (fin_cases i <;> fin_cases j <;> simp) <;> ring

theorem monolayerGraphene_eq_smul_sigma (v p₁ p₂ : ℝ) :
    monolayerGraphene v p₁ p₂ = ((v * p₁ : ℝ) : ℂ) • sigma1 + ((v * p₂ : ℝ) : ℂ) • sigma2 := by
  rw [monolayerGraphene_def, pauli_eq_smul_sigma]; simp
theorem isHermitian_monolayerGraphene (v p₁ p₂ : ℝ) :
    (monolayerGraphene v p₁ p₂).IsHermitian := TauCeti.isHermitian_pauli _

/-- Monolayer Haldane Hamiltonian `H₁^H = h₁ σ₁ + h₂ σ₂ + h₃ σ₃`. -/
def monolayerHaldane (h₁ h₂ h₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![h₁, h₂, h₃]

theorem monolayerHaldane_def (h₁ h₂ h₃ : ℝ) :
    monolayerHaldane h₁ h₂ h₃ = TauCeti.pauli ![h₁, h₂, h₃] := by rfl
@[simp] theorem monolayerHaldane_apply (h₁ h₂ h₃ : ℝ) (i j : Fin 2) :
    monolayerHaldane h₁ h₂ h₃ i j = TauCeti.pauli ![h₁, h₂, h₃] i j := by rfl

/-- Explicit `2 × 2` matrix entry form of `monolayerHaldane`. -/
theorem monolayerHaldane_eq (h₁ h₂ h₃ : ℝ) :
    monolayerHaldane h₁ h₂ h₃ =
      !![(h₃ : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I; (h₁ : ℂ) + (h₂ : ℂ) * I, -(h₃ : ℂ)] := by
  rw [monolayerHaldane_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem monolayerHaldane_eq_smul_sigma (h₁ h₂ h₃ : ℝ) :
    monolayerHaldane h₁ h₂ h₃ = (h₁ : ℂ) • sigma1 + (h₂ : ℂ) • sigma2 + (h₃ : ℂ) • sigma3 :=
  pauli_eq_smul_sigma h₁ h₂ h₃
theorem monolayerHaldane_zero_eq_graphene (v p₁ p₂ : ℝ) :
    monolayerHaldane (v * p₁) (v * p₂) 0 = monolayerGraphene v p₁ p₂ := by rfl
theorem isHermitian_monolayerHaldane (h₁ h₂ h₃ : ℝ) :
    (monolayerHaldane h₁ h₂ h₃).IsHermitian := TauCeti.isHermitian_pauli _

/-- Off-diagonal chiral interlayer hopping matrix `!![0, u; v, 0]`. -/
def interlayerHopping (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, u; v, 0]

theorem interlayerHopping_def (u v : ℂ) : interlayerHopping u v = !![0, u; v, 0] := by rfl
@[simp] theorem interlayerHopping_apply (u v : ℂ) (i j : Fin 2) :
    interlayerHopping u v i j = !![0, u; v, 0] i j := by rfl
@[simp] theorem transpose_interlayerHopping (u v : ℂ) :
    (interlayerHopping u v)ᵀ = interlayerHopping v u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem conjTranspose_interlayerHopping (u v : ℂ) :
    (interlayerHopping u v)ᴴ = interlayerHopping (star v) (star u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Nearest-layer chiral stacking hopping matrix: `!![0, t; 0, 0]` (`isAB = true`) or
`!![0, 0; t, 0]` (`isAB = false`). -/
def stackingHopping (isAB : Bool) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if isAB then interlayerHopping t 0 else interlayerHopping 0 t

theorem stackingHopping_def (isAB : Bool) (t : ℂ) :
    stackingHopping isAB t = if isAB then interlayerHopping t 0 else interlayerHopping 0 t := by rfl
@[simp] theorem stackingHopping_apply (isAB : Bool) (t : ℂ) (i j : Fin 2) :
    stackingHopping isAB t i j =
      (if isAB then interlayerHopping t 0 else interlayerHopping 0 t) i j := by rfl

/-- Exact Pauli expansion `(t / 2) • (σ₁ + i σ₂)` for `αβ` interlayer stacking (`isAB = true`). -/
theorem stackingHopping_true_eq (t : ℂ) :
    stackingHopping true t = (t / 2) • (sigma1 + I • sigma2) := by
  rw [stackingHopping_def]; ext i j; (fin_cases i <;> fin_cases j <;> simp); ring
/-- Exact Pauli expansion `(t / 2) • (σ₁ - i σ₂)` for `βα` interlayer stacking (`isAB = false`). -/
theorem stackingHopping_false_eq (t : ℂ) :
    stackingHopping false t = (t / 2) • (sigma1 - I • sigma2) := by
  rw [stackingHopping_def]; ext i j; (fin_cases i <;> fin_cases j <;> simp); ring

theorem conjTranspose_stackingHopping_real (isAB : Bool) (t : ℝ) :
    (stackingHopping isAB (t : ℂ))ᴴ = (stackingHopping isAB (t : ℂ))ᵀ := by
  cases isAB <;> simp [stackingHopping_def]
theorem interlayerHopping_mul_sigma3_add (u v : ℂ) :
    interlayerHopping u v * sigma3 + sigma3 * interlayerHopping u v = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem transpose_interlayerHopping_mul_sigma3_add (u v : ℂ) :
    (interlayerHopping u v)ᵀ * sigma3 + sigma3 * (interlayerHopping u v)ᵀ = 0 := by
  rw [transpose_interlayerHopping]; exact interlayerHopping_mul_sigma3_add v u
theorem stackingHopping_mul_sigma3_add (isAB : Bool) (t : ℂ) :
    stackingHopping isAB t * sigma3 + sigma3 * stackingHopping isAB t = 0 := by
  cases isAB <;> [exact interlayerHopping_mul_sigma3_add 0 t;
    exact interlayerHopping_mul_sigma3_add t 0]
theorem transpose_stackingHopping_mul_sigma3_add (isAB : Bool) (t : ℂ) :
    (stackingHopping isAB t)ᵀ * sigma3 + sigma3 * (stackingHopping isAB t)ᵀ = 0 := by
  cases isAB <;> [exact transpose_interlayerHopping_mul_sigma3_add 0 t;
    exact transpose_interlayerHopping_mul_sigma3_add t 0]

/-! ### 3. Block-Diagonal and Tridiagonal Multilayer Hamiltonians -/

/-- Block-diagonal matrix on `Fin n × Fin 2` placing `diagBlocks i` in layer `i`. -/
def blockDiagLayers {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.of fun (i, a) (j, b) ↦ if i = j then diagBlocks i a b else 0

theorem blockDiagLayers_def {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers diagBlocks =
      Matrix.of fun (i, a) (j, b) ↦ if i = j then diagBlocks i a b else 0 := by rfl
@[simp] theorem blockDiagLayers_apply {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin n × Fin 2) :
    blockDiagLayers diagBlocks p q = if p.1 = q.1 then diagBlocks p.1 p.2 q.2 else 0 := by rfl

theorem blockDiagLayers_add {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers (fun i ↦ A i + B i) = blockDiagLayers A + blockDiagLayers B := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
theorem blockDiagLayers_smul {n : ℕ} (c : ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers (fun i ↦ c • A i) = c • blockDiagLayers A := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
theorem blockDiagLayers_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers A * blockDiagLayers B = blockDiagLayers (fun i ↦ A i * B i) := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst h; simp [Finset.sum_ite_eq', Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h, Finset.sum_eq_zero]
theorem blockDiagLayers_const {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers (fun _ : Fin n ↦ A) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h]
theorem blockDiagLayers_eq_reindex_blockDiagonal {n : ℕ}
    (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagLayers diagBlocks =
      Matrix.reindex (Equiv.prodComm (Fin 2) (Fin n)) (Equiv.prodComm (Fin 2) (Fin n))
        (Matrix.blockDiagonal diagBlocks) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j <;> simp [h, blockDiagonal_apply]
theorem isHermitian_blockDiagLayers {n : ℕ} {diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ i, (diagBlocks i).IsHermitian) : (blockDiagLayers diagBlocks).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i = j
  · subst h; simpa [conjTranspose_apply] using congrFun (congrFun (hD i).eq a) b
  · simp [conjTranspose_apply, h, Ne.symm h]

/-- Nearest-neighbor interlayer hopping matrix `T` on `Fin n × Fin 2` placing `t i` at block
`(i + 1, i)` and `(t i)ᵀ` at block `(i, i + 1)`. -/
def tridiagHoppingMatrix {n : ℕ} (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.of fun (i, a) (j, b) ↦
    if h₁ : (j : ℕ) + 1 = (i : ℕ) then t ⟨j, (Nat.lt_sub_iff_add_lt).mpr (h₁ ▸ i.isLt)⟩ a b
    else if h₂ : (i : ℕ) + 1 = (j : ℕ) then (t ⟨i, (Nat.lt_sub_iff_add_lt).mpr (h₂ ▸ j.isLt)⟩)ᵀ a b
    else 0

theorem tridiagHoppingMatrix_def {n : ℕ} (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    tridiagHoppingMatrix t = Matrix.of fun (i, a) (j, b) ↦
      if h₁ : (j : ℕ) + 1 = (i : ℕ) then t ⟨j, (Nat.lt_sub_iff_add_lt).mpr (h₁ ▸ i.isLt)⟩ a b
      else if h₂ : (i : ℕ) + 1 = (j : ℕ) then
        (t ⟨i, (Nat.lt_sub_iff_add_lt).mpr (h₂ ▸ j.isLt)⟩)ᵀ a b
      else 0 := by rfl
@[simp] theorem tridiagHoppingMatrix_apply {n : ℕ} (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin n × Fin 2) :
    tridiagHoppingMatrix t p q =
      if h₁ : (q.1 : ℕ) + 1 = (p.1 : ℕ) then
        t ⟨q.1, (Nat.lt_sub_iff_add_lt).mpr (h₁ ▸ p.1.isLt)⟩ p.2 q.2
      else if h₂ : (p.1 : ℕ) + 1 = (q.1 : ℕ) then
        (t ⟨p.1, (Nat.lt_sub_iff_add_lt).mpr (h₂ ▸ q.1.isLt)⟩)ᵀ p.2 q.2
      else 0 := by rfl
@[simp] theorem tridiagHoppingMatrix_zero {n : ℕ} :
    tridiagHoppingMatrix (0 : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [tridiagHoppingMatrix_apply]; split_ifs <;> simp

theorem tridiagHoppingMatrix_const_one (n : ℕ) (t : ℂ) :
    tridiagHoppingMatrix (fun _ : Fin (n - 1) ↦ t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (t • tridiagUnit ℂ n) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [tridiagHoppingMatrix_apply, kronecker_apply, transpose_smul, transpose_one]
  by_cases h₁ : (j : ℕ) + 1 = (i : ℕ)
  · have h₂ : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
    simp [h₁, h₂]
  · by_cases h₂ : (i : ℕ) + 1 = (j : ℕ) <;> simp [h₁, h₂]

theorem isHermitian_tridiagHoppingMatrix {n : ℕ} {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) : (tridiagHoppingMatrix t).IsHermitian := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [conjTranspose_apply, tridiagHoppingMatrix_apply]
  by_cases h₁ : (j : ℕ) + 1 = (i : ℕ)
  · have h₂ : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
    simp only [h₁, ↓reduceDIte, h₂]
    simpa [conjTranspose_apply, transpose_apply] using
      congrFun (congrFun (ht ⟨j, (Nat.lt_sub_iff_add_lt).mpr (h₁ ▸ i.isLt)⟩) b) a
  · by_cases h₂ : (i : ℕ) + 1 = (j : ℕ)
    · simp only [h₁, ↓reduceDIte, h₂]
      simpa [conjTranspose_apply, transpose_apply] using
        congrFun (congrFun (ht ⟨i, (Nat.lt_sub_iff_add_lt).mpr (h₂ ▸ j.isLt)⟩) a) b
    · simp [h₁, h₂]

/-- General block-tridiagonal multilayer Hamiltonian `blockDiagLayers diagBlocks + T`. -/
def multilayerBlockHam {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  blockDiagLayers diagBlocks + tridiagHoppingMatrix t

theorem multilayerBlockHam_def {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerBlockHam diagBlocks t = blockDiagLayers diagBlocks + tridiagHoppingMatrix t := by rfl
@[simp] theorem multilayerBlockHam_apply {n : ℕ} (diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin n × Fin 2) :
    multilayerBlockHam diagBlocks t p q =
      blockDiagLayers diagBlocks p q + tridiagHoppingMatrix t p q := by rfl

theorem isHermitian_multilayerBlockHam {n : ℕ} {diagBlocks : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ i, (diagBlocks i).IsHermitian) (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) :
    (multilayerBlockHam diagBlocks t).IsHermitian :=
  (isHermitian_blockDiagLayers hD).add (isHermitian_tridiagHoppingMatrix ht)

/-- Layer-dependent `n`-layer graphene Hamiltonian `ℍ^G_n` with per-layer parameters `h₁, h₂`. -/
def multilayerGrapheneGen (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerBlockHam (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) t

/-- Layer-dependent `n`-layer Haldane Hamiltonian `ℍ^H_n` with shared staggered mass `h₃`. -/
def multilayerHaldaneGen (n : ℕ) (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerBlockHam (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) h₃) t

/-- Uniform `n`-layer graphene Hamiltonian `ℍ^G_n`. -/
def multilayerGraphene (n : ℕ) (h₁ h₂ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerGrapheneGen n (fun _ ↦ h₁) (fun _ ↦ h₂) t

/-- Uniform `n`-layer Haldane Hamiltonian `ℍ^H_n`. -/
def multilayerHaldane (n : ℕ) (h₁ h₂ h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerHaldaneGen n (fun _ ↦ h₁) (fun _ ↦ h₂) h₃ t

theorem multilayerGrapheneGen_def (n : ℕ) (h₁ h₂ : Fin n → ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerGrapheneGen n h₁ h₂ t =
      multilayerBlockHam (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) t := by rfl
theorem multilayerHaldaneGen_def (n : ℕ) (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldaneGen n h₁ h₂ h₃ t =
      multilayerBlockHam (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) h₃) t := by rfl
theorem multilayerGraphene_def (n : ℕ) (h₁ h₂ : ℝ) (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerGraphene n h₁ h₂ t = multilayerGrapheneGen n (fun _ ↦ h₁) (fun _ ↦ h₂) t := by rfl
theorem multilayerHaldane_def (n : ℕ) (h₁ h₂ h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldane n h₁ h₂ h₃ t =
      multilayerHaldaneGen n (fun _ ↦ h₁) (fun _ ↦ h₂) h₃ t := by rfl

/-- Decomposition `ℍ^H_n = h₃ (1_n ⊗ₖ σ₃) + ℍ^G_n` for layer-dependent `(h₁, h₂)`. -/
theorem multilayerHaldaneGen_eq_h3_add_graphene (n : ℕ) (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldaneGen n h₁ h₂ h₃ t =
      (h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) + multilayerGrapheneGen n h₁ h₂ t := by
  rw [multilayerHaldaneGen_def, multilayerGrapheneGen_def, multilayerBlockHam_def,
    multilayerBlockHam_def, ← blockDiagLayers_const, ← blockDiagLayers_smul]
  have hblk : (fun i : Fin n ↦ monolayerHaldane (h₁ i) (h₂ i) h₃) =
      fun i : Fin n ↦ (h₃ : ℂ) • sigma3 + monolayerHaldane (h₁ i) (h₂ i) 0 := by
    funext i; rw [monolayerHaldane_eq_smul_sigma, monolayerHaldane_eq_smul_sigma]
    simp only [Complex.ofReal_zero, zero_smul, add_zero]; abel
  rw [hblk, blockDiagLayers_add, add_assoc]

/-- Pauli-block decomposition of `multilayerHaldaneGen`. -/
theorem multilayerHaldaneGen_eq_sum_sigma_add (n : ℕ) (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldaneGen n h₁ h₂ h₃ t =
      blockDiagLayers (fun i ↦ (h₁ i : ℂ) • sigma1) +
        blockDiagLayers (fun i ↦ (h₂ i : ℂ) • sigma2) +
        (h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) + tridiagHoppingMatrix t := by
  rw [multilayerHaldaneGen_def, multilayerBlockHam_def, ← blockDiagLayers_const,
    ← blockDiagLayers_smul]
  have hblk : (fun i : Fin n ↦ monolayerHaldane (h₁ i) (h₂ i) h₃) =
      fun i : Fin n ↦ ((h₁ i : ℂ) • sigma1 + (h₂ i : ℂ) • sigma2) + (h₃ : ℂ) • sigma3 :=
    funext fun i ↦ monolayerHaldane_eq_smul_sigma (h₁ i) (h₂ i) h₃
  rw [hblk, blockDiagLayers_add, blockDiagLayers_add]

/-- Decomposition `ℍ^H_n = h₃ (1_n ⊗ₖ σ₃) + ℍ^G_n` for uniform multilayer Haldane models. -/
theorem multilayerHaldane_eq_h3_add_graphene (n : ℕ) (h₁ h₂ h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldane n h₁ h₂ h₃ t =
      (h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) + multilayerGraphene n h₁ h₂ t :=
  multilayerHaldaneGen_eq_h3_add_graphene n (fun _ ↦ h₁) (fun _ ↦ h₂) h₃ t

/-- Pauli Kronecker decomposition `ℍ^H_n = ∑_i h_i (1_n ⊗ₖ σ_i) + T` for uniform Haldane models. -/
theorem multilayerHaldane_eq_sum_sigma_add (n : ℕ) (h₁ h₂ h₃ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    multilayerHaldane n h₁ h₂ h₃ t =
      (h₁ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma1) +
        (h₂ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma2) +
        (h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) + tridiagHoppingMatrix t := by
  rw [multilayerHaldane_def, multilayerHaldaneGen_eq_sum_sigma_add, blockDiagLayers_smul,
    blockDiagLayers_smul, blockDiagLayers_const, blockDiagLayers_const]

theorem isHermitian_multilayerGrapheneGen {n : ℕ} (h₁ h₂ : Fin n → ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) :
    (multilayerGrapheneGen n h₁ h₂ t).IsHermitian :=
  isHermitian_multilayerBlockHam (fun i ↦ isHermitian_monolayerHaldane (h₁ i) (h₂ i) 0) ht
theorem isHermitian_multilayerHaldaneGen {n : ℕ} (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) :
    (multilayerHaldaneGen n h₁ h₂ h₃ t).IsHermitian :=
  isHermitian_multilayerBlockHam (fun i ↦ isHermitian_monolayerHaldane (h₁ i) (h₂ i) h₃) ht
theorem isHermitian_multilayerGraphene {n : ℕ} (h₁ h₂ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) :
    (multilayerGraphene n h₁ h₂ t).IsHermitian := isHermitian_multilayerGrapheneGen _ _ ht
theorem isHermitian_multilayerHaldane {n : ℕ} (h₁ h₂ h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, (t i)ᴴ = (t i)ᵀ) :
    (multilayerHaldane n h₁ h₂ h₃ t).IsHermitian := isHermitian_multilayerHaldaneGen _ _ _ ht

/-- AA-stacked `n`-layer graphene Hamiltonian with interlayer blocks `t • 1_2`. -/
def aaMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerGraphene n (v * p₁) (v * p₂) (fun _ ↦ (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- ABAB-stacked (Bernal) `n`-layer graphene Hamiltonian with alternating `αβ`/`βα` blocks. -/
def ababMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerGraphene n (v * p₁) (v * p₂) (fun i ↦ stackingHopping (decide (Even (i : ℕ))) (t : ℂ))

/-- ABC-stacked (rhombohedral) `n`-layer graphene Hamiltonian with uniform `αβ` blocks. -/
def abcMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  multilayerGraphene n (v * p₁) (v * p₂) (fun _ ↦ stackingHopping true (t : ℂ))

theorem aaMultilayerGraphene_def (n : ℕ) (v p₁ p₂ t : ℝ) :
    aaMultilayerGraphene n v p₁ p₂ t = multilayerGraphene n (v * p₁) (v * p₂)
      (fun _ ↦ (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl
theorem ababMultilayerGraphene_def (n : ℕ) (v p₁ p₂ t : ℝ) :
    ababMultilayerGraphene n v p₁ p₂ t = multilayerGraphene n (v * p₁) (v * p₂)
      (fun i ↦ stackingHopping (decide (Even (i : ℕ))) (t : ℂ)) := by rfl
theorem abcMultilayerGraphene_def (n : ℕ) (v p₁ p₂ t : ℝ) :
    abcMultilayerGraphene n v p₁ p₂ t =
      multilayerGraphene n (v * p₁) (v * p₂) (fun _ ↦ stackingHopping true (t : ℂ)) := by rfl

theorem isHermitian_aaMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) :
    (aaMultilayerGraphene n v p₁ p₂ t).IsHermitian := by
  refine isHermitian_multilayerGraphene _ _ fun _ ↦ ?_
  ext a b; fin_cases a <;> fin_cases b <;> simp
theorem isHermitian_ababMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) :
    (ababMultilayerGraphene n v p₁ p₂ t).IsHermitian :=
  isHermitian_multilayerGraphene _ _ fun i ↦
    conjTranspose_stackingHopping_real (decide (Even (i : ℕ))) t
theorem isHermitian_abcMultilayerGraphene (n : ℕ) (v p₁ p₂ t : ℝ) :
    (abcMultilayerGraphene n v p₁ p₂ t).IsHermitian :=
  isHermitian_multilayerGraphene _ _ fun _ ↦ conjTranspose_stackingHopping_real true t

/-! ### 4. Anticommutation Relations -/

@[simp] theorem one_kronecker_sigma3_sq (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) = 1 := by
  rw [← Matrix.mul_kronecker_mul, one_mul, sigma3_mul_sigma3, Matrix.one_kronecker_one]

/-- Square identity `(h₃ • (1_n ⊗ₖ σ₃)) ^ 2 = h₃^2 • 1`. -/
theorem smul_one_kronecker_sigma3_sq (n : ℕ) (h₃ : ℝ) :
    ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) *
      ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) =
      ((h₃ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
  rw [smul_mul_smul_comm, one_kronecker_sigma3_sq, ← sq]; norm_cast

private lemma block_anticomm_sigma3_transpose {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B * sigma3 + sigma3 * B = 0) : Bᵀ * sigma3 + sigma3 * Bᵀ = 0 := by
  simpa [transpose_add, transpose_mul, sigma3_transpose, add_comm] using
    congrArg Matrix.transpose hB

/-- `(1_n ⊗ₖ σ₃) * T = -(T * (1_n ⊗ₖ σ₃))` whenever every interlayer block anticommutes with `σ₃`.
-/
theorem one_kronecker_sigma3_mul_tridiagHoppingMatrix {n : ℕ}
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, t i * sigma3 + sigma3 * t i = 0) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3) * tridiagHoppingMatrix t =
      -(tridiagHoppingMatrix t * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) := by
  rw [← blockDiagLayers_const]; ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagLayers_apply]
  have hl : (∑ x : Fin n, ∑ y : Fin 2,
      (if i = x then sigma3 a y else 0) * tridiagHoppingMatrix t (x, y) (j, b)) =
      ∑ y : Fin 2, sigma3 a y * tridiagHoppingMatrix t (i, y) (j, b) := by
    rw [Finset.sum_eq_single i] <;> [simp; (intro x _ hxi; simp [Ne.symm hxi]);
      (intro hi; exact absurd (Finset.mem_univ i) hi)]
  have hr : (∑ x : Fin n, ∑ y : Fin 2,
      tridiagHoppingMatrix t (i, a) (x, y) * (if x = j then sigma3 y b else 0)) =
      ∑ y : Fin 2, tridiagHoppingMatrix t (i, a) (j, y) * sigma3 y b := by
    rw [Finset.sum_eq_single j] <;> [simp; (intro x _ hxj; simp [hxj]);
      (intro hj; exact absurd (Finset.mem_univ j) hj)]
  rw [hl, hr, ← add_eq_zero_iff_eq_neg]; simp only [tridiagHoppingMatrix_apply]
  by_cases h₁ : (j : ℕ) + 1 = (i : ℕ)
  · simp only [h₁, ↓reduceDIte]
    have hidx := congrFun (congrFun (ht ⟨j, (Nat.lt_sub_iff_add_lt).mpr (h₁ ▸ i.isLt)⟩) a) b
    rwa [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply, add_comm] at hidx
  · by_cases h₂ : (i : ℕ) + 1 = (j : ℕ)
    · simp only [h₁, ↓reduceDIte, h₂]
      have hidx := congrFun (congrFun
        (block_anticomm_sigma3_transpose (ht ⟨i, (Nat.lt_sub_iff_add_lt).mpr (h₂ ▸ j.isLt)⟩)) a) b
      rwa [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply, add_comm]
        at hidx
    · simp [h₁, h₂]

/-- `{T, h₃ • (1_n ⊗ₖ σ₃)} = 0` whenever `{t_i, σ₃} = 0` for all `i`. -/
theorem h3_anticomm_tridiagHoppingMatrix {n : ℕ} (h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, t i * sigma3 + sigma3 * t i = 0) :
    tridiagHoppingMatrix t * ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) +
      ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) * tridiagHoppingMatrix t = 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, one_kronecker_sigma3_mul_tridiagHoppingMatrix ht,
    smul_neg, add_neg_cancel]

/-- `{h₃ • (1_n ⊗ₖ σ₃), ℍ^G_n} = 0` for layer-dependent `(h₁, h₂)` and chiral hoppings `{t_i, σ₃} =
0`. -/
theorem h3_anticomm_multilayerGrapheneGen {n : ℕ} (h₁ h₂ : Fin n → ℝ) (h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, t i * sigma3 + sigma3 * t i = 0) :
    ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) * multilayerGrapheneGen n h₁ h₂ t +
      multilayerGrapheneGen n h₁ h₂ t *
        ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) = 0 := by
  rw [multilayerGrapheneGen_def, multilayerBlockHam_def, Matrix.mul_add, Matrix.add_mul]
  have hdiag : ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) *
      blockDiagLayers (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) +
      blockDiagLayers (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) *
        ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) = 0 := by
    rw [← blockDiagLayers_const, ← blockDiagLayers_smul, blockDiagLayers_mul, blockDiagLayers_mul,
      ← blockDiagLayers_add]
    have hzero : (fun i : Fin n ↦ ((h₃ : ℂ) • sigma3) * monolayerHaldane (h₁ i) (h₂ i) 0 +
        monolayerHaldane (h₁ i) (h₂ i) 0 * ((h₃ : ℂ) • sigma3)) = fun _ ↦ 0 := by
      funext i; rw [monolayerHaldane_eq_smul_sigma]
      simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_add, Matrix.add_mul]
      rw [eq_neg_of_add_eq_zero_right sigma1_mul_sigma3_add,
        eq_neg_of_add_eq_zero_right sigma2_mul_sigma3_add]
      simp only [smul_neg, smul_smul, smul_add]
      rw [mul_comm (h₃ : ℂ) (h₁ i : ℂ), mul_comm (h₃ : ℂ) (h₂ i : ℂ)]; module
    rw [hzero]; ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]
  calc
    _ = (((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) *
          blockDiagLayers (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) +
        blockDiagLayers (fun i ↦ monolayerHaldane (h₁ i) (h₂ i) 0) *
          ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3))) +
        (tridiagHoppingMatrix t * ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) +
          ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) * tridiagHoppingMatrix t) := by
      abel
    _ = 0 := by rw [hdiag, h3_anticomm_tridiagHoppingMatrix h₃ ht, add_zero]

/-- `{h₃ • (1_n ⊗ₖ σ₃), ℍ^G_n} = 0` for uniform multilayer graphene with `{t_i, σ₃} = 0`. -/
theorem h3_anticomm_multilayerGraphene {n : ℕ} (h₁ h₂ h₃ : ℝ)
    {t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (ht : ∀ i, t i * sigma3 + sigma3 * t i = 0) :
    ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) * multilayerGraphene n h₁ h₂ t +
      multilayerGraphene n h₁ h₂ t *
        ((h₃ : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sigma3)) = 0 :=
  h3_anticomm_multilayerGrapheneGen (fun _ ↦ h₁) (fun _ ↦ h₂) h₃ ht

/-! ### 5. Exact AA and ABAB Graphene Characteristic Polynomials and Spectra -/

/-- Real spectrum membership for complex matrices via determinant vanishing. -/
theorem mem_spectrum_real_iff_det_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (E : ℝ) :
    E ∈ spectrum ℝ A ↔ (A - (E : ℂ) • (1 : Matrix ι ι ℂ)).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
  have halg : algebraMap ℝ (Matrix ι ι ℂ) E = (E : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h]
  rw [halg, ← neg_sub A ((E : ℂ) • 1), Matrix.det_neg, mul_eq_zero]; simp

private lemma charpoly_tridiagUnit_real (n : ℕ) :
    (tridiagUnit ℝ n).charpoly =
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (tridiagEigenvalue n r)) := by
  have hdvd : (∏ r : Fin n, (Polynomial.X - Polynomial.C (tridiagEigenvalue n r))) ∣
      (tridiagUnit ℝ n).charpoly := by
    have hmap : Multiset.map (fun r : Fin n ↦ Polynomial.X - Polynomial.C (tridiagEigenvalue n r))
        Finset.univ.val = (Finset.univ.val.map (fun r : Fin n ↦ tridiagEigenvalue n r)).map
          (fun x : ℝ ↦ Polynomial.X - Polynomial.C x) := by rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, hmap,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (Matrix.charpoly_monic _).ne_zero,
      Multiset.le_iff_subset (Finset.univ.nodup.map (Matrix.tridiagEigenvalue_injective n))]
    intro x hx; rw [Multiset.mem_map] at hx; rcases hx with ⟨r, _, rfl⟩
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot,
      Matrix.charpoly_tridiagUnit]
    exact Matrix.chebyshevS_eval_tridiagEigenvalue r.isLt
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_X_sub_C _ _) (Matrix.charpoly_monic _) hdvd ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp

private lemma det_smul_one_sub_smul_tridiagUnit_complex (n : ℕ) (a b : ℂ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℂ) - b • tridiagUnit ℂ n).det =
      ∏ r : Fin n, (a - b * (tridiagEigenvalue n r : ℂ)) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hchar : (tridiagUnit ℂ n).charpoly =
        ∏ r : Fin n, (Polynomial.X - Polynomial.C (tridiagEigenvalue n r : ℂ)) := by
      have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (charpoly_tridiagUnit_real n)
      rw [← Matrix.charpoly_map, Matrix.map_tridiagUnit, Polynomial.map_prod] at hmap
      simpa using hmap
    have hev := congrArg (Polynomial.eval (a / b)) hchar
    rw [Matrix.eval_charpoly, Polynomial.eval_prod] at hev
    have hmat : Matrix.scalar (Fin n) (a / b) - tridiagUnit ℂ n =
        b⁻¹ • (a • (1 : Matrix (Fin n) (Fin n) ℂ) - b • tridiagUnit ℂ n) := by
      ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul, hb]
    rw [hmat, Matrix.det_smul, Fintype.card_fin] at hev
    have hbn : b ^ n = ∏ _ : Fin n, b := by simp
    calc
      (a • (1 : Matrix (Fin n) (Fin n) ℂ) - b • tridiagUnit ℂ n).det
          = b ^ n * ((b⁻¹) ^ n * (a • (1 : Matrix (Fin n) (Fin n) ℂ) - b • tridiagUnit ℂ n).det) :=
        by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
      _ = b ^ n *
            ∏ r : Fin n, (Polynomial.X - Polynomial.C (tridiagEigenvalue n r : ℂ)).eval (a / b) :=
        congrArg (b ^ n * ·) hev
      _ = ∏ r : Fin n, (b * (a / b - (tridiagEigenvalue n r : ℂ))) := by
        rw [hbn, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
      _ = ∏ r : Fin n, (a - b * (tridiagEigenvalue n r : ℂ)) :=
        Finset.prod_congr rfl fun _ _ ↦ by field_simp [hb]

/-- Exact characteristic polynomial of AA-stacked `n`-layer graphene. -/
theorem det_aaMultilayerGraphene_sub_smul_one (n : ℕ) (v p₁ p₂ t E : ℝ) :
    (aaMultilayerGraphene n v p₁ p₂ t - (E : ℂ) • 1).det =
      ∏ r : Fin n, (((E - 2 * t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) ^ 2 -
        v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) : ℝ) : ℂ) := by
  have hkron : aaMultilayerGraphene n v p₁ p₂ t - (E : ℂ) • 1 =
      Matrix.kroneckerSum ((t : ℂ) • tridiagUnit ℂ n)
        (monolayerGraphene v p₁ p₂ - (E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [aaMultilayerGraphene_def, multilayerGraphene_def, multilayerGrapheneGen_def,
      multilayerBlockHam_def, tridiagHoppingMatrix_const_one, blockDiagLayers_const,
      Matrix.kroneckerSum_def]
    ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
    · subst hij; by_cases hab : a = b <;> simp [hab, sub_eq_add_neg]
    · simp [hij]
  have hcharA : (((t : ℂ) • tridiagUnit ℂ n).map Polynomial.C - (Polynomial.X : ℂ[X]) • 1).det =
      ∏ r : Fin n, (Polynomial.C ((t : ℂ) * (tridiagEigenvalue n r : ℂ)) - Polynomial.X) := by
    refine Polynomial.funext fun z ↦ ?_
    rw [Matrix.eval_det_map_C_sub_X_smul_one, Polynomial.eval_prod]
    have hneg : ((t : ℂ) • tridiagUnit ℂ n - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
        (-1 : ℂ) ^ n * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (t : ℂ) • tridiagUnit ℂ n).det := by
      rw [← neg_sub (z • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • tridiagUnit ℂ n),
        Matrix.det_neg, Fintype.card_fin]
    have hneg1 : (-1 : ℂ) ^ n = ∏ _ : Fin n, (-1 : ℂ) := by simp
    rw [hneg, det_smul_one_sub_smul_tridiagUnit_complex, hneg1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hkron, Matrix.det_kroneckerSum_eq_prod_det_add _ hcharA]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [monolayerGraphene_eq, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
    smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.tridiagEigenvalue_def]
  push_cast; linear_combination ((v : ℂ) ^ 2 * (p₂ : ℂ) ^ 2) * Complex.I_sq

/-- Exact real spectrum `E_r^± = ± |v| |p| + 2 t cos(r π / (n + 1))` of AA-stacked `n`-layer
graphene (and equivalently `± v |p| + 2 t cos(r π / (n + 1))` since `{± v |p|} = {± |v| |p|}`). -/
theorem mem_spectrum_real_aaMultilayerGraphene_iff (n : ℕ) (v p₁ p₂ t E : ℝ) :
    E ∈ spectrum ℝ (aaMultilayerGraphene n v p₁ p₂ t) ↔
      ∃ r : Fin n,
        E = v * Real.sqrt (p₁ ^ 2 + p₂ ^ 2) +
            2 * t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ∨
          E = -(v * Real.sqrt (p₁ ^ 2 + p₂ ^ 2)) +
            2 * t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero, det_aaMultilayerGraphene_sub_smul_one,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Complex.ofReal_eq_zero, sub_eq_zero]
  refine exists_congr fun r ↦ ?_
  have hsq : v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) = (v * Real.sqrt (p₁ ^ 2 + p₂ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)

private def ababPerm (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Fin 2 where
  toFun
    | Sum.inl i => (i, if Even (i : ℕ) then 1 else 0)
    | Sum.inr i => (i, if Even (i : ℕ) then 0 else 1)
  invFun p := if p.2 = (if Even (p.1 : ℕ) then 1 else 0) then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by
    rcases x with i | i
    · simp
    · by_cases he : Even (i : ℕ) <;> simp [he]
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases a <;> by_cases he : Even (i : ℕ) <;> simp [he]

private lemma ababHopping_eq_tridiag {n : ℕ} (t : ℝ) (i j : Fin n) :
    tridiagHoppingMatrix (fun k ↦ stackingHopping (decide (Even (k : ℕ))) (t : ℂ))
      (i, if Even (i : ℕ) then 1 else 0) (j, if Even (j : ℕ) then 1 else 0) =
      (t : ℂ) * tridiagUnit ℂ n i j := by
  simp only [tridiagHoppingMatrix_apply, Matrix.tridiagUnit_apply]
  by_cases h₁ : (j : ℕ) + 1 = (i : ℕ)
  · have he_iff : Even (i : ℕ) ↔ ¬ Even (j : ℕ) := by rw [← h₁, Nat.even_add_one]
    by_cases he : Even (j : ℕ) <;> simp [h₁, he, he_iff.mpr, he_iff]
  · by_cases h₂ : (i : ℕ) + 1 = (j : ℕ)
    · have he_iff : Even (j : ℕ) ↔ ¬ Even (i : ℕ) := by rw [← h₂, Nat.even_add_one]
      by_cases he : Even (i : ℕ) <;> simp [h₁, h₂, he, he_iff.mpr, he_iff]
    · simp [h₁, h₂]

private lemma ababHopping_eq_zero {n : ℕ} (t : ℝ) (i j : Fin n) {a b : Fin 2}
    (ha : a = (if Even (i : ℕ) then 0 else 1) ∨ b = (if Even (j : ℕ) then 0 else 1)) :
    tridiagHoppingMatrix (fun k ↦ stackingHopping (decide (Even (k : ℕ))) (t : ℂ))
      (i, a) (j, b) = 0 := by
  simp only [tridiagHoppingMatrix_apply]
  by_cases h₁ : (j : ℕ) + 1 = (i : ℕ)
  · have he_iff : Even (i : ℕ) ↔ ¬ Even (j : ℕ) := by rw [← h₁, Nat.even_add_one]
    rcases ha with rfl | rfl
    · by_cases he : Even (j : ℕ) <;> fin_cases b <;>
        [simp [h₁, he, he_iff]; simp [h₁, he, he_iff];
         simp [h₁, he, he_iff.mpr]; simp [h₁, he, he_iff.mpr]]
    · by_cases he : Even (j : ℕ) <;> fin_cases a <;> simp [h₁, he]
  · by_cases h₂ : (i : ℕ) + 1 = (j : ℕ)
    · have he_iff : Even (j : ℕ) ↔ ¬ Even (i : ℕ) := by rw [← h₂, Nat.even_add_one]
      rcases ha with rfl | rfl
      · by_cases he : Even (i : ℕ) <;> fin_cases b <;> simp [h₁, h₂, he]
      · by_cases he : Even (i : ℕ) <;> fin_cases a <;>
          [simp [h₁, h₂, he, he_iff]; simp [h₁, h₂, he, he_iff];
           simp [h₁, h₂, he, he_iff.mpr]; simp [h₁, h₂, he, he_iff.mpr]]
    · simp [h₁, h₂]

/-- Exact characteristic polynomial of ABAB-stacked (Bernal) `n`-layer graphene. -/
theorem det_ababMultilayerGraphene_sub_smul_one (n : ℕ) (v p₁ p₂ t E : ℝ) :
    (ababMultilayerGraphene n v p₁ p₂ t - (E : ℂ) • 1).det =
      ∏ r : Fin n, (((E ^ 2 - 2 * t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) * E -
        v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) : ℝ) : ℂ)) := by
  let M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
    ababMultilayerGraphene n v p₁ p₂ t - (E : ℂ) • 1
  let A : Matrix (Fin n) (Fin n) ℂ := -(E : ℂ) • 1 + (t : ℂ) • tridiagUnit ℂ n
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦
    if Even (i : ℕ) then (v : ℂ) * ((p₁ : ℂ) + I * p₂) else (v : ℂ) * ((p₁ : ℂ) - I * p₂)
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦
    if Even (i : ℕ) then (v : ℂ) * ((p₁ : ℂ) - I * p₂) else (v : ℂ) * ((p₁ : ℂ) + I * p₂)
  let D : Matrix (Fin n) (Fin n) ℂ := -(E : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hblocks : M.submatrix (ababPerm n) (ababPerm n) = Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.submatrix_apply, ababPerm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        M, A, B, C, D, Matrix.sub_apply, ababMultilayerGraphene_def, multilayerGraphene_def,
        multilayerGrapheneGen_def, multilayerBlockHam_apply, blockDiagLayers_apply,
        ababHopping_eq_tridiag, ababHopping_eq_zero t i j (Or.inl rfl),
        ababHopping_eq_zero t i j (Or.inr rfl), Matrix.diagonal_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
      by_cases hij : i = j
    all_goals
      first
      | (simp [hij]; done)
      | (subst hij; rw [monolayerHaldane_eq]; by_cases he : Even (i : ℕ) <;> simp [he] <;> ring)
  have hBD : Commute B D := (Commute.one_right B).smul_right (-(E : ℂ))
  have hschur : D * A - B * C =
      (((E ^ 2 - v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) : ℝ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (((E * t : ℝ) : ℂ)) • tridiagUnit ℂ n := by
    ext i j; by_cases hij : i = j
    · subst hij
      by_cases he : Even (i : ℕ) <;>
        (simp [A, B, C, D, he]; linear_combination ((v : ℂ) ^ 2 * (p₂ : ℂ) ^ 2) * Complex.I_sq)
    · simp [A, B, C, D, hij]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (ababPerm n) M, hblocks,
    Matrix.det_fromBlocks_of_commute_right hBD, hschur, det_smul_one_sub_smul_tridiagUnit_complex]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Matrix.tridiagEigenvalue_def]; push_cast; ring

/-- Exact real spectrum `E_r^± = ± √(v^2 |p|^2 + t^2 cos^2(r π / (n + 1))) + t cos(r π / (n + 1))`
of ABAB-stacked (Bernal) `n`-layer graphene. -/
theorem mem_spectrum_real_ababMultilayerGraphene_iff (n : ℕ) (v p₁ p₂ t E : ℝ) :
    E ∈ spectrum ℝ (ababMultilayerGraphene n v p₁ p₂ t) ↔
      ∃ r : Fin n,
        let c := t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
        E = Real.sqrt (v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) + c ^ 2) + c ∨
          E = -Real.sqrt (v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) + c ^ 2) + c := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero, det_ababMultilayerGraphene_sub_smul_one,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Complex.ofReal_eq_zero, sub_eq_zero]
  refine exists_congr fun r ↦ ?_
  set c : ℝ := t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hquad : E ^ 2 - 2 * c * E = v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) ↔
      (E - c) ^ 2 = (Real.sqrt (v ^ 2 * (p₁ ^ 2 + p₂ ^ 2) + c ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; constructor <;> intro h <;> linarith
  have h2c : 2 * t * Real.cos (((r : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) * E = 2 * c * E := by
    dsimp [c]; ring
  rw [h2c, hquad, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)

/-! ### 6. Chiral Decomposition of Irregular Stacking Sequences -/

private def countLead (b : Bool) : List Bool → ℕ × List Bool
  | [] => (0, [])
  | c :: cs => if c == b then ((countLead b cs).1 + 1, (countLead b cs).2) else (0, c :: cs)

private lemma countLead_sum_length (b : Bool) :
    ∀ bs : List Bool, (countLead b bs).1 + (countLead b bs).2.length = bs.length
  | [] => rfl
  | c :: cs => by
    simp only [countLead, List.length_cons]
    split_ifs
    · have ih := countLead_sum_length b cs; simp only at ih ⊢; omega
    · simp

private def longestRun : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | b :: bs =>
    let p := countLead b bs
    let sub := longestRun p.2
    if sub.2 ≤ p.1 + 1 then (0, p.1 + 1) else (p.1 + 1 + sub.1, sub.2)
termination_by s => s.length
decreasing_by have _ := countLead_sum_length b bs; simp only [List.length_cons]; omega

private lemma longestRun_spec :
    ∀ s : List Bool, s ≠ [] → 1 ≤ (longestRun s).2 ∧ (longestRun s).1 + (longestRun s).2 ≤ s.length
  | [], h => absurd rfl h
  | b :: bs, _ => by
    have _ := countLead_sum_length b bs
    rw [longestRun]; split_ifs with hle
    · simp only [List.length_cons]; omega
    · have hne : (countLead b bs).2 ≠ [] := by intro hemp; simp [hemp, longestRun] at hle
      have _ := longestRun_spec (countLead b bs).2 hne
      simp only [List.length_cons]; omega
termination_by s => s.length
decreasing_by have _ := countLead_sum_length b bs; simp only [List.length_cons]; omega

/-- Chiral decomposition of a nearest-neighbor stacking sequence `s` of length `n - 1` (for `n`
layers) into maximal contiguous constant-sign chains `J₁, ..., J_D` by iteratively extracting a
longest constant-sign chain together with its incident layers. -/
def chiralDecomposition : List Bool → List ℕ
  | [] => [1]
  | b :: bs =>
    ((longestRun (b :: bs)).2 + 1) ::
      ((if (longestRun (b :: bs)).1 = 0 then []
        else chiralDecomposition ((b :: bs).take ((longestRun (b :: bs)).1 - 1))) ++
       (if (longestRun (b :: bs)).1 + (longestRun (b :: bs)).2 = (b :: bs).length then []
        else chiralDecomposition
          ((b :: bs).drop ((longestRun (b :: bs)).1 + (longestRun (b :: bs)).2 + 1))))
termination_by s => s.length
decreasing_by
  all_goals
    have _ := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    simp only [List.length_take, List.length_drop, List.length_cons] at *; omega

@[simp] theorem chiralDecomposition_nil : chiralDecomposition [] = [1] := by
  simp [chiralDecomposition]

/-- Every chain size in `chiralDecomposition s` is at least `1`. -/
theorem one_le_mem_chiralDecomposition :
    ∀ s : List Bool, ∀ J ∈ chiralDecomposition s, 1 ≤ J
  | [], J, hJ => by simp at hJ; omega
  | b :: bs, J, hJ => by
    have _ := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    rw [chiralDecomposition] at hJ; simp only [List.mem_cons, List.mem_append] at hJ
    rcases hJ with rfl | hleft | hright
    · omega
    · split_ifs at hleft <;> [simp at hleft; exact one_le_mem_chiralDecomposition _ J hleft]
    · split_ifs at hright <;> [simp at hright; exact one_le_mem_chiralDecomposition _ J hright]
termination_by s => s.length
decreasing_by
  all_goals
    have _ := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    simp only [List.length_take, List.length_drop, List.length_cons] at *; omega

/-- The chiral chain sizes sum to the total number of layers `s.length + 1 = n`. -/
theorem chiralDecomposition_sum :
    ∀ s : List Bool, (chiralDecomposition s).sum = s.length + 1
  | [] => by simp
  | b :: bs => by
    have hspec := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    rw [chiralDecomposition]; simp only [List.sum_cons, List.sum_append]
    have hleft : (if (longestRun (b :: bs)).1 = 0 then ([] : List ℕ)
        else chiralDecomposition ((b :: bs).take ((longestRun (b :: bs)).1 - 1))).sum =
        (longestRun (b :: bs)).1 := by
      split_ifs with h0
      · simp [h0]
      · rw [chiralDecomposition_sum]; simp only [List.length_take, List.length_cons] at *; omega
    have hright : (if (longestRun (b :: bs)).1 + (longestRun (b :: bs)).2 = (b :: bs).length then
          ([] : List ℕ)
        else chiralDecomposition ((b :: bs).drop
          ((longestRun (b :: bs)).1 + (longestRun (b :: bs)).2 + 1))).sum =
        (b :: bs).length - ((longestRun (b :: bs)).1 + (longestRun (b :: bs)).2) := by
      split_ifs with hend
      · simp [hend]
      · rw [chiralDecomposition_sum]; simp only [List.length_drop, List.length_cons] at *; omega
    rw [hleft, hright]; simp only [List.length_cons] at *; omega
termination_by s => s.length
decreasing_by
  all_goals
    have _ := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    simp only [List.length_take, List.length_drop, List.length_cons] at *; omega

/-- For any multilayer system with `n ≥ 2` layers (`1 ≤ s.length`), at least one chiral chain has
size `J ≥ 2`. -/
theorem exists_two_le_mem_chiralDecomposition {s : List Bool} (hs : 1 ≤ s.length) :
    ∃ J ∈ chiralDecomposition s, 2 ≤ J := by
  cases s with
  | nil => simp at hs
  | cons b bs =>
    have _ := longestRun_spec (b :: bs) (List.cons_ne_nil b bs)
    refine ⟨(longestRun (b :: bs)).2 + 1, ?_, by omega⟩
    rw [chiralDecomposition]; exact List.mem_cons_self

end Papers.arxiv_2302_00307
