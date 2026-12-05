module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Andrzej Sitarz,
   "Spectral interactions between strings in the Higgs background", arXiv:2304.14758v1,
   https://arxiv.org/abs/2304.14758, DOI: https://doi.org/10.1140/epjs/s11734-023-00832-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivative-Free Doubled Dirac Symbol Calculus in Dimension Two

This module formalizes the pseudodifferential symbol calculus for the derivative-free doubled
Dirac operator on two two-dimensional Riemannian worldsheets coupled by a constant Higgs scalar
field `Φ` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.14758».pauliMatrix`, `Papers.«arxiv-2304.14758».pauliThird`, and
  `Papers.«arxiv-2304.14758».chiralGamma`: the two-dimensional Pauli generators `σᵃ` (`a ∈ Fin 2`)
  and chiral grading element `σ = χ σ³` built from `TauCeti.pauli`.
* `Papers.«arxiv-2304.14758».vecNormSq` and `Papers.«arxiv-2304.14758».frameNormSq`: the squared
  Euclidean norms `‖M *ᵥ ξ‖²` and `‖Mᵀ *ᵥ ξ‖² = ξ ⬝ᵥ ((M * Mᵀ) *ᵥ ξ)` together with their
  transpose bridge and non-normal zweibein counterexample.
* `Papers.«arxiv-2304.14758».sheetDiracSymbol` and `Papers.«arxiv-2304.14758».diracSymbol`:
  single-sheet and doubled derivative-free Dirac operator symbols under `∂_μ ↦ i ξ_μ`, with block
  matrix entries and sheet anticommutation with `chiralGamma`.
* `Papers.«arxiv-2304.14758».diracSymbol_sq_eq`: homogeneous decomposition
  `diracSymbol² = symbolA2 + symbolA1 + symbolA0`.
* `Papers.«arxiv-2304.14758».parametrix_expansion`: derivative-free parametrix identity for
  `symbolB0 = (symbolA2 + 1)⁻¹`, `symbolB1 = -symbolB0 * symbolA1 * symbolB0`, and
  `symbolB2 = -symbolB0 * symbolA0 * symbolB0 +
    symbolB0 * symbolA1 * symbolB0 * symbolA1 * symbolB0`.
* `Papers.«arxiv-2304.14758».trace_symbolB0_sq`,
  `Papers.«arxiv-2304.14758».trace_neg_symbolB0_symbolA0_symbolB0`,
  `Papers.«arxiv-2304.14758».trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0`, and
  `Papers.«arxiv-2304.14758».trace_symbolB2`: exact sheet-and-Clifford traces yielding the
  spectral action integrands.

## Source correspondence

* Section 1 (`sn-article.tex:57–63`): block structure of the doubled Dirac operator and chiral
  anticommutation (`diracSymbol_block_zero_zero`, `diracSymbol_block_zero_one`,
  `diracSymbol_block_one_zero`, `diracSymbol_block_one_one`,
  `chiralGamma_anticomm_sheetDiracSymbol`).
* Section 2 (`sn-article.tex:79–129, 139–173`): Pauli algebra, derivative-free doubled Dirac
  symbol, squared-operator symbols `𝔞₂, 𝔞₁, 𝔞₀`, parametrix symbols `𝔟₀, 𝔟₂`, and traces over
  discrete and Clifford degrees of freedom.
-/

public section

namespace Papers.arxiv_2304_14758

open Matrix Complex
open scoped Kronecker

/-! ### Pauli and chiral matrices on the two-dimensional spinor factor -/

/-- The `a`-th two-dimensional Pauli matrix `σᵃ` (`a ∈ Fin 2`), realized via `TauCeti.pauli`
evaluated on the first two standard basis vectors of `ℝ³`. -/
noncomputable def pauliMatrix (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a.castSucc 1)

theorem pauliMatrix_def (a : Fin 2) :
    pauliMatrix a = TauCeti.pauli (Pi.single a.castSucc 1) := by
  rfl

/-- The third Pauli matrix `σ³ = diag(1, -1)` realized via `TauCeti.pauli`. -/
noncomputable def pauliThird : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 2 1)

theorem pauliThird_def : pauliThird = TauCeti.pauli (Pi.single 2 1) := by
  rfl

/-- The chiral Clifford element `σ = χ σ³` satisfying `σ² = χ² I₂` and anticommuting with
`pauliMatrix 0` and `pauliMatrix 1`. -/
noncomputable def chiralGamma (χ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  χ • pauliThird

theorem chiralGamma_def (χ : ℂ) : chiralGamma χ = χ • pauliThird := by
  rfl

@[simp]
theorem pauliMatrix_zero : pauliMatrix 0 = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, TauCeti.pauli_apply]

@[simp]
theorem pauliMatrix_one : pauliMatrix 1 = Matrix.of ![![(0 : ℂ), -I], ![I, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, TauCeti.pauli_apply]

@[simp]
theorem pauliThird_eq : pauliThird = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliThird, TauCeti.pauli_apply]

/-- Anticommutation relation `{σᵃ, σᵇ} = 2 δ^{ab} I₂` for the two-dimensional Pauli matrices. -/
theorem pauliMatrix_anticomm (a b : Fin 2) :
    pauliMatrix a * pauliMatrix b + pauliMatrix b * pauliMatrix a =
      (if a = b then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := TauCeti.pauli_mul_pauli (Pi.single a.castSucc (1 : ℝ)) (Pi.single b.castSucc (1 : ℝ))
  have h' := TauCeti.pauli_mul_pauli (Pi.single b.castSucc (1 : ℝ)) (Pi.single a.castSucc (1 : ℝ))
  have hsum :
      pauliMatrix a * pauliMatrix b + pauliMatrix b * pauliMatrix a =
        (((Pi.single a.castSucc (1 : ℝ) ⬝ᵥ Pi.single b.castSucc (1 : ℝ) : ℝ) : ℂ) +
          ((Pi.single b.castSucc (1 : ℝ) ⬝ᵥ Pi.single a.castSucc (1 : ℝ) : ℝ) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [pauliMatrix]
    rw [h, h', ← cross_anticomm, map_neg, smul_neg]
    module
  rw [hsum]
  congr 1
  fin_cases a <;> fin_cases b <;> simp [dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Square of the chiral grading element: `σ² = χ² I₂`. -/
theorem chiralGamma_sq (χ : ℂ) :
    chiralGamma χ * chiralGamma χ = (χ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h3 : pauliThird * pauliThird = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [pauliThird, dotProduct, Fin.sum_univ_three] using
      TauCeti.pauli_mul_self (Pi.single 2 (1 : ℝ))
  calc
    chiralGamma χ * chiralGamma χ = (χ * χ) • (pauliThird * pauliThird) := by
      simp [chiralGamma]
    _ = (χ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [h3, sq]

/-- The chiral element `σ = χ σ³` anticommutes with `pauliMatrix a` for `a ∈ Fin 2`. -/
theorem chiralGamma_anticomm_pauliMatrix (χ : ℂ) (a : Fin 2) :
    chiralGamma χ * pauliMatrix a + pauliMatrix a * chiralGamma χ = 0 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chiralGamma, pauliThird_eq, pauliMatrix_zero, pauliMatrix_one] <;> ring

/-- Clifford trace `Tr_{Cl}(σᵃ σᵇ) = 2 δ^{ab}`. -/
theorem trace_pauliMatrix_mul_pauliMatrix (a b : Fin 2) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then (2 : ℂ) else 0 := by
  have h := congrArg Matrix.trace (pauliMatrix_anticomm a b)
  rw [trace_add, trace_mul_comm (pauliMatrix b) (pauliMatrix a), ← two_mul,
    trace_smul, trace_one, Fintype.card_fin] at h
  simp only [Nat.cast_ofNat, smul_eq_mul, mul_comm _ (2 : ℂ)] at h
  exact mul_left_cancel₀ (two_ne_zero' ℂ) h

/-- Clifford trace identity `Tr_{Cl}(σᵃ σ σᵇ σ) = -2 χ² δ^{ab}`. -/
theorem trace_chiralGamma_pauli_product (χ : ℂ) (a b : Fin 2) :
    (pauliMatrix a * chiralGamma χ * (pauliMatrix b * chiralGamma χ)).trace =
      -(χ ^ 2) * (if a = b then (2 : ℂ) else 0) := by
  have hanti : chiralGamma χ * pauliMatrix b = -(pauliMatrix b * chiralGamma χ) :=
    eq_neg_of_add_eq_zero_left (chiralGamma_anticomm_pauliMatrix χ b)
  have hprod :
      pauliMatrix a * chiralGamma χ * (pauliMatrix b * chiralGamma χ) =
        -(χ ^ 2) • (pauliMatrix a * pauliMatrix b) := by
    calc
      pauliMatrix a * chiralGamma χ * (pauliMatrix b * chiralGamma χ)
          = pauliMatrix a * (chiralGamma χ * pauliMatrix b) * chiralGamma χ := by
              simp only [Matrix.mul_assoc]
      _ = pauliMatrix a * (-(pauliMatrix b * chiralGamma χ)) * chiralGamma χ := by
              rw [hanti]
      _ = -(pauliMatrix a * pauliMatrix b * (chiralGamma χ * chiralGamma χ)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(pauliMatrix a * pauliMatrix b * ((χ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
              rw [chiralGamma_sq]
      _ = -(χ ^ 2) • (pauliMatrix a * pauliMatrix b) := by
              rw [Matrix.mul_smul, Matrix.mul_one, neg_smul]
  rw [hprod, trace_smul, trace_pauliMatrix_mul_pauliMatrix, smul_eq_mul]

/-! ### Matrix-vector and zweibein-covector squared norms on `ℝ²` -/

/-- Squared Euclidean norm `‖M *ᵥ ξ‖² = ∑_a ((M *ᵥ ξ) a)²` of a `2 × 2` real matrix acting by
ordinary matrix-vector multiplication on `ξ : Fin 2 → ℝ`. -/
def vecNormSq (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  ∑ a : Fin 2, (M *ᵥ ξ) a ^ 2

theorem vecNormSq_def (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    vecNormSq M ξ = ∑ a : Fin 2, (M *ᵥ ξ) a ^ 2 := by
  rfl

/-- Explicit sum expansion of `vecNormSq M ξ`. -/
theorem vecNormSq_eq_sum (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    vecNormSq M ξ = ∑ a : Fin 2, (∑ μ : Fin 2, M a μ * ξ μ) ^ 2 := by
  simp [vecNormSq, mulVec, dotProduct]

/-- Quadratic-form representation `vecNormSq M ξ = ξ ⬝ᵥ ((Mᵀ * M) *ᵥ ξ)`. -/
theorem vecNormSq_eq_quadForm (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    vecNormSq M ξ = ξ ⬝ᵥ ((Mᵀ * M) *ᵥ ξ) := by
  simp [vecNormSq, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- Nonnegativity of `vecNormSq M ξ`. -/
theorem vecNormSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    0 ≤ vecNormSq M ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Strict positivity of `vecNormSq M ξ + 1`. -/
theorem vecNormSq_add_one_pos (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    0 < vecNormSq M ξ + 1 := by
  linarith [vecNormSq_nonneg M ξ]

/-- Nonvanishing of `vecNormSq M ξ + 1` in `ℝ`. -/
theorem vecNormSq_add_one_ne_zero_real (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    vecNormSq M ξ + 1 ≠ 0 :=
  ne_of_gt (vecNormSq_add_one_pos M ξ)

/-- Squared covector norm `∑_a (∑_μ M_{μ a} ξ_μ)² = ‖Mᵀ *ᵥ ξ‖²` induced by a zweibein matrix
`M^μ_a = e^μ_a` contracting with covector components `ξ_μ`. -/
def frameNormSq (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  ∑ a : Fin 2, (∑ μ : Fin 2, M μ a * ξ μ) ^ 2

theorem frameNormSq_def (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    frameNormSq M ξ = ∑ a : Fin 2, (∑ μ : Fin 2, M μ a * ξ μ) ^ 2 := by
  rfl

/-- Exact bridge `frameNormSq M ξ = vecNormSq Mᵀ ξ`. -/
@[simp]
theorem frameNormSq_eq_vecNormSq_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    frameNormSq M ξ = vecNormSq Mᵀ ξ := by
  simp [frameNormSq, vecNormSq, mulVec, dotProduct]

/-- Inverse-metric quadratic-form representation `frameNormSq M ξ = ξ ⬝ᵥ ((M * Mᵀ) *ᵥ ξ)`. -/
theorem frameNormSq_eq_quadForm (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    frameNormSq M ξ = ξ ⬝ᵥ ((M * Mᵀ) *ᵥ ξ) := by
  rw [frameNormSq_eq_vecNormSq_transpose, vecNormSq_eq_quadForm, transpose_transpose]

/-- For a symmetric `2 × 2` matrix `M`, `frameNormSq M ξ` and `vecNormSq M ξ` coincide. -/
theorem frameNormSq_eq_vecNormSq_of_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (ξ : Fin 2 → ℝ) : frameNormSq M ξ = vecNormSq M ξ := by
  rw [frameNormSq_eq_vecNormSq_transpose, hM.eq]

/-- Nonnegativity of `frameNormSq M ξ`. -/
theorem frameNormSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    0 ≤ frameNormSq M ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Strict positivity of `frameNormSq M ξ + 1`. -/
theorem frameNormSq_add_one_pos (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    0 < frameNormSq M ξ + 1 := by
  linarith [frameNormSq_nonneg M ξ]

/-- Nonvanishing of `((frameNormSq M ξ + 1 : ℝ) : ℂ)`. -/
theorem frameNormSq_add_one_ne_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    ((frameNormSq M ξ + 1 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt (frameNormSq_add_one_pos M ξ)

/-- Genuine positively-oriented invertible zweibein `K = !![1, 2; 0, 1]` (`det K = 1 > 0`) for
which the matrix-vector norm `vecNormSq K ξ = ‖K *ᵥ ξ‖²` and the inverse-metric covector norm
`frameNormSq K ξ = ξ ⬝ᵥ ((K * Kᵀ) *ᵥ ξ)` differ. -/
theorem exists_zweibein_vecNormSq_ne_frameNormSq :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ),
      0 < K.det ∧ vecNormSq K ξ ≠ frameNormSq K ξ := by
  refine ⟨Matrix.of ![![1, 2], ![0, 1]], ![1, 0], ?_, ?_⟩
  · simp [det_fin_two]
  · simp [vecNormSq, frameNormSq, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Single-sheet and doubled Dirac operator symbols -/

/-- Derivative-free single-sheet Dirac symbol `-∑_{μ,a} M_{μ a} ξ_μ σᵃ` associated with a
two-dimensional zweibein matrix `M` under `∂_μ ↦ i ξ_μ`. -/
noncomputable def sheetDiracSymbol (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(∑ μ : Fin 2, ∑ a : Fin 2, ((ξ μ : ℝ) : ℂ) • (((M μ a : ℝ) : ℂ) • pauliMatrix a))

theorem sheetDiracSymbol_def (M : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    sheetDiracSymbol M ξ =
      -(∑ μ : Fin 2, ∑ a : Fin 2, ((ξ μ : ℝ) : ℂ) • (((M μ a : ℝ) : ℂ) • pauliMatrix a)) := by
  rfl

/-- Diagonal sheet matrix `A^μ_a = diag(K^μ_a, L^μ_a)` acting on the two worldsheet copies. -/
noncomputable def sheetFrameMatrix (K L : Matrix (Fin 2) (Fin 2) ℝ) (μ a : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![((K μ a : ℝ) : ℂ), ((L μ a : ℝ) : ℂ)]

theorem sheetFrameMatrix_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (μ a : Fin 2) :
    sheetFrameMatrix K L μ a = diagonal ![((K μ a : ℝ) : ℂ), ((L μ a : ℝ) : ℂ)] := by
  rfl

/-- Off-diagonal Higgs matrix `F = !![0, Φ; conj Φ, 0]` coupling the two worldsheets. -/
def higgsMatrix (Φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, Φ], ![star Φ, 0]]

theorem higgsMatrix_def (Φ : ℂ) :
    higgsMatrix Φ = Matrix.of ![![0, Φ], ![star Φ, 0]] := by
  rfl

/-- Symbol `𝒟(ξ) = -∑_{μ,a} (A^μ_a ξ_μ) ⊗ σᵃ + F ⊗ σ` of the derivative-free doubled Dirac
operator `𝒟 = i σᵃ A^μ_a ∂_μ + σ F` under `∂_μ ↦ i ξ_μ`. -/
noncomputable def diracSymbol (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(∑ μ : Fin 2, ∑ a : Fin 2,
      ((ξ μ : ℝ) : ℂ) • (sheetFrameMatrix K L μ a ⊗ₖ pauliMatrix a)) +
    (higgsMatrix Φ ⊗ₖ chiralGamma χ)

theorem diracSymbol_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    diracSymbol K L Φ χ ξ =
      -(∑ μ : Fin 2, ∑ a : Fin 2,
          ((ξ μ : ℝ) : ℂ) • (sheetFrameMatrix K L μ a ⊗ₖ pauliMatrix a)) +
        (higgsMatrix Φ ⊗ₖ chiralGamma χ) := by
  rfl

/-- The chiral grading matrix `chiralGamma χ` anticommutes with the single-sheet Dirac symbol on
each worldsheet. -/
theorem chiralGamma_anticomm_sheetDiracSymbol (χ : ℂ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) :
    chiralGamma χ * sheetDiracSymbol M ξ + sheetDiracSymbol M ξ * chiralGamma χ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetDiracSymbol, chiralGamma, pauliThird_eq, pauliMatrix_zero, pauliMatrix_one,
      Fin.sum_univ_two] <;>
    ring

/-- Upper-left sheet block `(0, 0)` of `diracSymbol` equals `sheetDiracSymbol K ξ`. -/
theorem diracSymbol_block_zero_zero (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ)
    (ξ : Fin 2 → ℝ) (r s : Fin 2) :
    diracSymbol K L Φ χ ξ (0, r) (0, s) = sheetDiracSymbol K ξ r s := by
  fin_cases r <;> fin_cases s <;>
    simp [diracSymbol, sheetDiracSymbol, sheetFrameMatrix, higgsMatrix, Fin.sum_univ_two]

/-- Upper-right sheet block `(0, 1)` of `diracSymbol` equals `(Φ • chiralGamma χ)`. -/
theorem diracSymbol_block_zero_one (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ)
    (ξ : Fin 2 → ℝ) (r s : Fin 2) :
    diracSymbol K L Φ χ ξ (0, r) (1, s) = (Φ • chiralGamma χ) r s := by
  simp [diracSymbol, sheetFrameMatrix, higgsMatrix]

/-- Lower-left sheet block `(1, 0)` of `diracSymbol` equals `(star Φ • chiralGamma χ)`. -/
theorem diracSymbol_block_one_zero (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ)
    (ξ : Fin 2 → ℝ) (r s : Fin 2) :
    diracSymbol K L Φ χ ξ (1, r) (0, s) = (star Φ • chiralGamma χ) r s := by
  simp [diracSymbol, sheetFrameMatrix, higgsMatrix]

/-- Lower-right sheet block `(1, 1)` of `diracSymbol` equals `sheetDiracSymbol L ξ`. -/
theorem diracSymbol_block_one_one (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ)
    (ξ : Fin 2 → ℝ) (r s : Fin 2) :
    diracSymbol K L Φ χ ξ (1, r) (1, s) = sheetDiracSymbol L ξ r s := by
  fin_cases r <;> fin_cases s <;>
    simp [diracSymbol, sheetDiracSymbol, sheetFrameMatrix, higgsMatrix, Fin.sum_univ_two]

/-- Degree-2 homogeneous symbol `𝔞₂(ξ) = diag(frameNormSq K ξ, frameNormSq L ξ) ⊗ I₂` of `𝒟²`. -/
noncomputable def symbolA2 (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal ![((frameNormSq K ξ : ℝ) : ℂ), ((frameNormSq L ξ : ℝ) : ℂ)] ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem symbolA2_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    symbolA2 K L ξ =
      diagonal ![((frameNormSq K ξ : ℝ) : ℂ), ((frameNormSq L ξ : ℝ) : ℂ)] ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- Degree-1 homogeneous symbol `𝔞₁(ξ) = ∑_{μ,a} [F, A^μ_a] ξ_μ ⊗ (σᵃ σ)` of `𝒟²`. -/
noncomputable def symbolA1 (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ μ : Fin 2, ∑ a : Fin 2,
    ((ξ μ : ℝ) : ℂ) •
      ((higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ) ⊗ₖ
        (pauliMatrix a * chiralGamma χ))

theorem symbolA1_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    symbolA1 K L Φ χ ξ =
      ∑ μ : Fin 2, ∑ a : Fin 2,
        ((ξ μ : ℝ) : ℂ) •
          ((higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ) ⊗ₖ
            (pauliMatrix a * chiralGamma χ)) := by
  rfl

/-- Degree-0 homogeneous symbol `𝔞₀ = κ F² ⊗ I₂` of `𝒟²`. -/
noncomputable def symbolA0 (Φ κ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (κ • (higgsMatrix Φ * higgsMatrix Φ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem symbolA0_def (Φ κ : ℂ) :
    symbolA0 Φ κ = (κ • (higgsMatrix Φ * higgsMatrix Φ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

private lemma sum_sheetFrame_mul_pauli_sq (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (∑ μ : Fin 2, ∑ a : Fin 2, ((ξ μ : ℝ) : ℂ) • (sheetFrameMatrix K L μ a ⊗ₖ pauliMatrix a)) *
      (∑ ν : Fin 2, ∑ b : Fin 2, ((ξ ν : ℝ) : ℂ) • (sheetFrameMatrix K L ν b ⊗ₖ pauliMatrix b)) =
      symbolA2 K L ξ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [symbolA2, sheetFrameMatrix, frameNormSq, pauliMatrix_zero, pauliMatrix_one,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Exact symbol identity `𝒟(ξ)² = 𝔞₂(ξ) + 𝔞₁(ξ) + 𝔞₀` for the derivative-free doubled Dirac
operator when `χ² = κ`. -/
theorem diracSymbol_sq_eq (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ)
    (hχ : χ ^ 2 = κ) (ξ : Fin 2 → ℝ) :
    diracSymbol K L Φ χ ξ * diracSymbol K L Φ χ ξ =
      symbolA2 K L ξ + symbolA1 K L Φ χ ξ + symbolA0 Φ κ := by
  let D1 := ∑ μ : Fin 2, ∑ a : Fin 2,
    ((ξ μ : ℝ) : ℂ) • (sheetFrameMatrix K L μ a ⊗ₖ pauliMatrix a)
  let D0 := higgsMatrix Φ ⊗ₖ chiralGamma χ
  have hD1_sq : D1 * D1 = symbolA2 K L ξ := sum_sheetFrame_mul_pauli_sq K L ξ
  have hD0_sq : D0 * D0 = symbolA0 Φ κ := by
    dsimp [D0, symbolA0]
    rw [← mul_kronecker_mul, chiralGamma_sq, hχ, kronecker_smul, smul_kronecker]
  have hcross : -(D1 * D0) + -(D0 * D1) = symbolA1 K L Φ χ ξ := by
    have h1 :
        D1 * D0 = ∑ μ : Fin 2, ∑ a : Fin 2,
          ((ξ μ : ℝ) : ℂ) • ((sheetFrameMatrix K L μ a * higgsMatrix Φ) ⊗ₖ
            (pauliMatrix a * chiralGamma χ)) := by
      dsimp [D1, D0]
      simp only [Finset.sum_mul, smul_mul_assoc, ← mul_kronecker_mul]
    have h2 :
        D0 * D1 = ∑ μ : Fin 2, ∑ a : Fin 2,
          ((ξ μ : ℝ) : ℂ) • ((higgsMatrix Φ * sheetFrameMatrix K L μ a) ⊗ₖ
            (chiralGamma χ * pauliMatrix a)) := by
      dsimp [D1, D0]
      simp only [Finset.mul_sum, mul_smul_comm, ← mul_kronecker_mul]
    rw [h1, h2]
    dsimp [symbolA1]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hanti : chiralGamma χ * pauliMatrix a = -(pauliMatrix a * chiralGamma χ) :=
      eq_neg_of_add_eq_zero_left (chiralGamma_anticomm_pauliMatrix χ a)
    have hkneg :
        (higgsMatrix Φ * sheetFrameMatrix K L μ a) ⊗ₖ (-(pauliMatrix a * chiralGamma χ)) =
          -((higgsMatrix Φ * sheetFrameMatrix K L μ a) ⊗ₖ (pauliMatrix a * chiralGamma χ)) := by
      ext; simp
    have hsubk :
        (higgsMatrix Φ * sheetFrameMatrix K L μ a) ⊗ₖ (pauliMatrix a * chiralGamma χ) -
          (sheetFrameMatrix K L μ a * higgsMatrix Φ) ⊗ₖ (pauliMatrix a * chiralGamma χ) =
        (higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ) ⊗ₖ
          (pauliMatrix a * chiralGamma χ) := by
      ext; simp [sub_mul]
    rw [hanti, hkneg, smul_neg, neg_neg, add_comm, ← sub_eq_add_neg, ← smul_sub, hsubk]
  calc
    diracSymbol K L Φ χ ξ * diracSymbol K L Φ χ ξ
        = (-D1 + D0) * (-D1 + D0) := rfl
    _ = D1 * D1 + (-(D1 * D0) + -(D0 * D1)) + D0 * D0 := by
          rw [add_mul, mul_add, mul_add, neg_mul_neg, neg_mul, mul_neg]
          abel
    _ = symbolA2 K L ξ + symbolA1 K L Φ χ ξ + symbolA0 Φ κ := by
          rw [hD1_sq, hcross, hD0_sq]

/-! ### Parametrix symbols `𝔟₀`, `𝔟₁`, `𝔟₂` and trace reductions -/

/-- Sheet-space diagonal matrix
`B₀(ξ) = diag((frameNormSq K ξ + 1)⁻¹, (frameNormSq L ξ + 1)⁻¹)`. -/
noncomputable def sheetB0 (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(((frameNormSq K ξ + 1 : ℝ) : ℂ))⁻¹, (((frameNormSq L ξ + 1 : ℝ) : ℂ))⁻¹]

theorem sheetB0_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    sheetB0 K L ξ =
      diagonal ![(((frameNormSq K ξ + 1 : ℝ) : ℂ))⁻¹, (((frameNormSq L ξ + 1 : ℝ) : ℂ))⁻¹] := by
  rfl

/-- Leading parametrix symbol `𝔟₀(ξ) = (𝔞₂(ξ) + 1)⁻¹ = B₀(ξ) ⊗ I₂`. -/
noncomputable def symbolB0 (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  sheetB0 K L ξ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem symbolB0_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    symbolB0 K L ξ = sheetB0 K L ξ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- Subleading parametrix symbol `𝔟₁ = -𝔟₀ 𝔞₁ 𝔟₀`. -/
noncomputable def symbolB1 (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ)

theorem symbolB1_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ : ℂ) (ξ : Fin 2 → ℝ) :
    symbolB1 K L Φ χ ξ = -(symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ) := by
  rfl

/-- Second-order parametrix symbol `𝔟₂ = -𝔟₀ 𝔞₀ 𝔟₀ + 𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀`. -/
noncomputable def symbolB2 (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  -(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ) +
    symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ

theorem symbolB2_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (ξ : Fin 2 → ℝ) :
    symbolB2 K L Φ χ κ ξ =
      -(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ) +
        symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
          symbolA1 K L Φ χ ξ * symbolB0 K L ξ := by
  rfl

/-- Exact point-wise inverse identity `(𝔞₂(ξ) + 1) * 𝔟₀(ξ) = 1`. -/
theorem symbolA2_add_one_mul_symbolB0 (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (symbolA2 K L ξ + 1) * symbolB0 K L ξ = 1 := by
  have hK : ((frameNormSq K ξ : ℝ) : ℂ) + 1 ≠ 0 := by
    simpa using frameNormSq_add_one_ne_zero K ξ
  have hL : ((frameNormSq L ξ : ℝ) : ℂ) + 1 ≠ 0 := by
    simpa using frameNormSq_add_one_ne_zero L ξ
  have hsheet :
      (diagonal ![((frameNormSq K ξ : ℝ) : ℂ), ((frameNormSq L ξ : ℝ) : ℂ)] + 1) *
        sheetB0 K L ξ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices (((frameNormSq K ξ : ℝ) : ℂ) + 1) * (((frameNormSq K ξ : ℝ) : ℂ) + 1)⁻¹ = 1 by
        simpa [sheetB0]
      exact mul_inv_cancel₀ hK
    · simp [sheetB0]
    · simp [sheetB0]
    · suffices (((frameNormSq L ξ : ℝ) : ℂ) + 1) * (((frameNormSq L ξ : ℝ) : ℂ) + 1)⁻¹ = 1 by
        simpa [sheetB0]
      exact mul_inv_cancel₀ hL
  calc
    (symbolA2 K L ξ + 1) * symbolB0 K L ξ
        = ((diagonal ![((frameNormSq K ξ : ℝ) : ℂ), ((frameNormSq L ξ : ℝ) : ℂ)] + 1) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (sheetB0 K L ξ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          dsimp [symbolA2, symbolB0]
          rw [← one_kronecker_one, ← add_kronecker]
    _ = ((diagonal ![((frameNormSq K ξ : ℝ) : ℂ), ((frameNormSq L ξ : ℝ) : ℂ)] + 1) *
            sheetB0 K L ξ) ⊗ₖ
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) := by
          rw [mul_kronecker_mul]
    _ = 1 := by
          rw [hsheet, Matrix.mul_one, one_kronecker_one]

/-- Homogeneous parametrix expansion `(𝔞₂ + 1 + 𝔞₁ + 𝔞₀)(𝔟₀ + 𝔟₁ + 𝔟₂) = 1 + R_{≤ -3}`, where the
degree `-2`, `-3`, and `-4` remainder terms vanish identically. -/
theorem parametrix_expansion (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (ξ : Fin 2 → ℝ) :
    (symbolA2 K L ξ + 1 + symbolA1 K L Φ χ ξ + symbolA0 Φ κ) *
        (symbolB0 K L ξ + symbolB1 K L Φ χ ξ + symbolB2 K L Φ χ κ ξ) =
      1 + (symbolA1 K L Φ χ ξ * symbolB2 K L Φ χ κ ξ +
        symbolA0 Φ κ * symbolB1 K L Φ χ ξ + symbolA0 Φ κ * symbolB2 K L Φ χ κ ξ) := by
  have hb0 := symbolA2_add_one_mul_symbolB0 K L ξ
  have h1 :
      (symbolA2 K L ξ + 1) * symbolB1 K L Φ χ ξ + symbolA1 K L Φ χ ξ * symbolB0 K L ξ = 0 := by
    dsimp [symbolB1]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb0, Matrix.one_mul, neg_add_cancel]
  have h2a :
      (symbolA2 K L ξ + 1) * (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)) =
        -(symbolA0 Φ κ * symbolB0 K L ξ) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb0, Matrix.one_mul]
  have h2b :
      (symbolA2 K L ξ + 1) *
          (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
            symbolA1 K L Φ χ ξ * symbolB0 K L ξ) =
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ := by
    calc
      (symbolA2 K L ξ + 1) *
          (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
            symbolA1 K L Φ χ ξ * symbolB0 K L ξ)
          = ((symbolA2 K L ξ + 1) * symbolB0 K L ξ) * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
              symbolA1 K L Φ χ ξ * symbolB0 K L ξ := by
            simp only [Matrix.mul_assoc]
      _ = symbolA1 K L Φ χ ξ * symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ := by
            rw [hb0, Matrix.one_mul]
  have h2c :
      symbolA1 K L Φ χ ξ * symbolB1 K L Φ χ ξ =
        -(symbolA1 K L Φ χ ξ * symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ) := by
    dsimp [symbolB1]
    rw [Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  have h2 :
      (symbolA2 K L ξ + 1) * symbolB2 K L Φ χ κ ξ + symbolA1 K L Φ χ ξ * symbolB1 K L Φ χ ξ +
        symbolA0 Φ κ * symbolB0 K L ξ = 0 := by
    rw [symbolB2_def, Matrix.mul_add, h2a, h2b, h2c]
    abel
  calc
    (symbolA2 K L ξ + 1 + symbolA1 K L Φ χ ξ + symbolA0 Φ κ) *
        (symbolB0 K L ξ + symbolB1 K L Φ χ ξ + symbolB2 K L Φ χ κ ξ)
        = (symbolA2 K L ξ + 1) * symbolB0 K L ξ +
            ((symbolA2 K L ξ + 1) * symbolB1 K L Φ χ ξ + symbolA1 K L Φ χ ξ * symbolB0 K L ξ) +
            ((symbolA2 K L ξ + 1) * symbolB2 K L Φ χ κ ξ +
              symbolA1 K L Φ χ ξ * symbolB1 K L Φ χ ξ + symbolA0 Φ κ * symbolB0 K L ξ) +
            (symbolA1 K L Φ χ ξ * symbolB2 K L Φ χ κ ξ +
              symbolA0 Φ κ * symbolB1 K L Φ χ ξ + symbolA0 Φ κ * symbolB2 K L Φ χ κ ξ) := by
          simp only [Matrix.add_mul, Matrix.mul_add]
          abel
    _ = 1 + (symbolA1 K L Φ χ ξ * symbolB2 K L Φ χ κ ξ +
          symbolA0 Φ κ * symbolB1 K L Φ χ ξ + symbolA0 Φ κ * symbolB2 K L Φ χ κ ξ) := by
          rw [hb0, h1, h2, add_zero, add_zero]

/-- Trace of `𝔟₀²` over sheet and Clifford degrees of freedom:
`Tr(𝔟₀²) = 2 * ((frameNormSq K ξ + 1)⁻² + (frameNormSq L ξ + 1)⁻²)`. -/
theorem trace_symbolB0_sq (K L : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (symbolB0 K L ξ * symbolB0 K L ξ).trace =
      2 * ((((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ +
        (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹) := by
  dsimp [symbolB0]
  rw [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, trace_one, Fintype.card_fin]
  simp only [Nat.cast_ofNat, mul_comm _ (2 : ℂ)]
  congr 1
  simp [sheetB0, sq]

/-- Trace of `-𝔟₀ 𝔞₀ 𝔟₀` over sheet and Clifford degrees of freedom:
`Tr(-𝔟₀ 𝔞₀ 𝔟₀) = -2 κ |Φ|² ((frameNormSq K ξ + 1)⁻² + (frameNormSq L ξ + 1)⁻²)`. -/
theorem trace_neg_symbolB0_symbolA0_symbolB0 (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ)
    (ξ : Fin 2 → ℝ) :
    (-(symbolB0 K L ξ * symbolA0 Φ κ * symbolB0 K L ξ)).trace =
      -2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) *
        ((((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ +
          (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹) := by
  have hF2 : higgsMatrix Φ * higgsMatrix Φ =
      ((Complex.normSq Φ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [higgsMatrix, mul_comm (starRingEnd ℂ Φ) Φ, Complex.mul_conj]
  dsimp [symbolB0, symbolA0]
  rw [hF2, smul_smul, smul_kronecker, Matrix.mul_smul, smul_mul_assoc,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    trace_neg, trace_smul, trace_kronecker, Matrix.mul_one, trace_one, Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  have htr : (sheetB0 K L ξ * sheetB0 K L ξ).trace =
      (((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ + (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ := by
    simp [sheetB0, sq]
  rw [htr]
  ring

/-- Intermediate Clifford-traced representation of `Tr(𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀)` when `χ² = κ`:
`Tr(𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀) = -2 κ ∑_{μ,ν,a} ξ_μ ξ_ν Tr(B₀ [F, A^μ_a] B₀ [F, A^ν_a] B₀)`. -/
theorem trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0_step1
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (hχ : χ ^ 2 = κ) (ξ : Fin 2 → ℝ) :
    (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace =
      -2 * κ * ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ a : Fin 2,
        ((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ) *
          (sheetB0 K L ξ *
            (higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ) *
            sheetB0 K L ξ *
            (higgsMatrix Φ * sheetFrameMatrix K L ν a - sheetFrameMatrix K L ν a * higgsMatrix Φ) *
            sheetB0 K L ξ).trace := by
  let C (μ a : Fin 2) :=
    higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ
  have hleft :
      symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ =
        ∑ μ : Fin 2, ∑ a : Fin 2,
          ((ξ μ : ℝ) : ℂ) •
            ((sheetB0 K L ξ * C μ a * sheetB0 K L ξ) ⊗ₖ (pauliMatrix a * chiralGamma χ)) := by
    dsimp [symbolB0, symbolA1, C]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hright :
      symbolA1 K L Φ χ ξ * symbolB0 K L ξ =
        ∑ ν : Fin 2, ∑ b : Fin 2,
          ((ξ ν : ℝ) : ℂ) •
            ((C ν b * sheetB0 K L ξ) ⊗ₖ (pauliMatrix b * chiralGamma χ)) := by
    dsimp [symbolB0, symbolA1, C]
    simp only [Finset.sum_mul, smul_mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  have hexpand :
      symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
          symbolA1 K L Φ χ ξ * symbolB0 K L ξ =
        ∑ μ : Fin 2, ∑ a : Fin 2, ∑ ν : Fin 2, ∑ b : Fin 2,
          (((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ)) •
            ((sheetB0 K L ξ * C μ a * sheetB0 K L ξ * C ν b * sheetB0 K L ξ) ⊗ₖ
              (pauliMatrix a * chiralGamma χ * (pauliMatrix b * chiralGamma χ))) := by
    calc
      symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
          symbolA1 K L Φ χ ξ * symbolB0 K L ξ
          = (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ) *
              (symbolA1 K L Φ χ ξ * symbolB0 K L ξ) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ μ : Fin 2, ∑ a : Fin 2, ∑ ν : Fin 2, ∑ b : Fin 2,
            (((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ)) •
              ((sheetB0 K L ξ * C μ a * sheetB0 K L ξ * C ν b * sheetB0 K L ξ) ⊗ₖ
                (pauliMatrix a * chiralGamma χ * (pauliMatrix b * chiralGamma χ))) := by
            rw [hleft, hright, Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
  rw [hexpand]
  simp only [trace_sum, trace_smul, trace_kronecker, trace_chiralGamma_pauli_product, hχ,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => ?_
  fin_cases a <;> simp <;> ring

private lemma trace_diagonal_higgs_comm (b₁ b₂ k₁ l₁ k₂ l₂ Φ : ℂ) :
    (diagonal ![b₁, b₂] *
        (higgsMatrix Φ * diagonal ![k₁, l₁] - diagonal ![k₁, l₁] * higgsMatrix Φ) *
        diagonal ![b₁, b₂] *
        (higgsMatrix Φ * diagonal ![k₂, l₂] - diagonal ![k₂, l₂] * higgsMatrix Φ) *
        diagonal ![b₁, b₂]).trace =
      -((Complex.normSq Φ : ℝ) : ℂ) * (k₁ - l₁) * (k₂ - l₂) *
        (diagonal ![b₁, b₂]).det * (diagonal ![b₁, b₂]).trace := by
  have hΦ : Φ * starRingEnd ℂ Φ = ((Complex.normSq Φ : ℝ) : ℂ) := Complex.mul_conj Φ
  rw [← hΦ]
  simp only [higgsMatrix, trace_fin_two, det_diagonal, Fin.prod_univ_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    diagonal_apply_eq, diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    Fin.sum_univ_two, star_def]
  ring

/-- Sheet-determinant-and-trace form of `Tr(𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀)`:
`Tr(𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀) = 2 κ |Φ|² det(B₀) Tr(B₀) frameNormSq (K - L) ξ`. -/
theorem trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0_det_trace
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (hχ : χ ^ 2 = κ) (ξ : Fin 2 → ℝ) :
    (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace =
      2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) * (sheetB0 K L ξ).det * (sheetB0 K L ξ).trace *
        ((frameNormSq (K - L) ξ : ℝ) : ℂ) := by
  rw [trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0_step1 K L Φ χ κ hχ ξ]
  have hcomm_entry : ∀ μ ν a : Fin 2,
      (sheetB0 K L ξ *
        (higgsMatrix Φ * sheetFrameMatrix K L μ a - sheetFrameMatrix K L μ a * higgsMatrix Φ) *
        sheetB0 K L ξ *
        (higgsMatrix Φ * sheetFrameMatrix K L ν a - sheetFrameMatrix K L ν a * higgsMatrix Φ) *
        sheetB0 K L ξ).trace =
      -((Complex.normSq Φ : ℝ) : ℂ) * (((K - L) μ a : ℝ) : ℂ) * (((K - L) ν a : ℝ) : ℂ) *
        (sheetB0 K L ξ).det * (sheetB0 K L ξ).trace := by
    intro μ ν a
    simpa [sheetB0, sheetFrameMatrix, Matrix.sub_apply, Complex.ofReal_sub] using
      trace_diagonal_higgs_comm (((frameNormSq K ξ + 1 : ℝ) : ℂ))⁻¹
        (((frameNormSq L ξ + 1 : ℝ) : ℂ))⁻¹ (K μ a) (L μ a) (K ν a) (L ν a) Φ
  simp_rw [hcomm_entry]
  have hnorm :
      (∑ μ : Fin 2, ∑ ν : Fin 2, ∑ a : Fin 2,
        ((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ) *
          (((K - L) μ a : ℝ) : ℂ) * (((K - L) ν a : ℝ) : ℂ)) =
      ((frameNormSq (K - L) ξ : ℝ) : ℂ) := by
    simp [frameNormSq, Fin.sum_univ_two]
    ring
  calc
    -2 * κ * ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ a : Fin 2,
        ((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ) *
          (-((Complex.normSq Φ : ℝ) : ℂ) * (((K - L) μ a : ℝ) : ℂ) * (((K - L) ν a : ℝ) : ℂ) *
            (sheetB0 K L ξ).det * (sheetB0 K L ξ).trace)
        = 2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) * (sheetB0 K L ξ).det * (sheetB0 K L ξ).trace *
            (∑ μ : Fin 2, ∑ ν : Fin 2, ∑ a : Fin 2,
              ((ξ μ : ℝ) : ℂ) * ((ξ ν : ℝ) : ℂ) *
                (((K - L) μ a : ℝ) : ℂ) * (((K - L) ν a : ℝ) : ℂ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = 2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) * (sheetB0 K L ξ).det * (sheetB0 K L ξ).trace *
          ((frameNormSq (K - L) ξ : ℝ) : ℂ) := by
          rw [hnorm]

/-- Full rational-fraction expansion of `Tr(𝔟₀ 𝔞₁ 𝔟₀ 𝔞₁ 𝔟₀)` when `χ² = κ`. -/
theorem trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (hχ : χ ^ 2 = κ) (ξ : Fin 2 → ℝ) :
    (symbolB0 K L ξ * symbolA1 K L Φ χ ξ * symbolB0 K L ξ *
        symbolA1 K L Φ χ ξ * symbolB0 K L ξ).trace =
      2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) * ((frameNormSq (K - L) ξ : ℝ) : ℂ) *
        ((((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ * (((frameNormSq L ξ + 1 : ℝ) : ℂ))⁻¹ +
          (((frameNormSq K ξ + 1 : ℝ) : ℂ))⁻¹ * (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹) := by
  rw [trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0_det_trace K L Φ χ κ hχ ξ]
  simp [sheetB0, sq]
  ring

/-- Complete trace formula for the second-order parametrix symbol `𝔟₂` when `χ² = κ`. -/
theorem trace_symbolB2
    (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ χ κ : ℂ) (hχ : χ ^ 2 = κ) (ξ : Fin 2 → ℝ) :
    (symbolB2 K L Φ χ κ ξ).trace =
      -2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) *
        ((((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ +
          (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹) +
      2 * κ * ((Complex.normSq Φ : ℝ) : ℂ) * ((frameNormSq (K - L) ξ : ℝ) : ℂ) *
        ((((frameNormSq K ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹ * (((frameNormSq L ξ + 1 : ℝ) : ℂ))⁻¹ +
          (((frameNormSq K ξ + 1 : ℝ) : ℂ))⁻¹ * (((frameNormSq L ξ + 1 : ℝ) : ℂ) ^ 2)⁻¹) := by
  rw [symbolB2_def, trace_add, trace_neg_symbolB0_symbolA0_symbolB0,
    trace_symbolB0_symbolA1_symbolB0_symbolA1_symbolB0 K L Φ χ κ hχ ξ]

end Papers.arxiv_2304_14758
