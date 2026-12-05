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

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Symmetric Block Matrix Splitting and Convex–Concave Quadratic Minorization

This module formalizes the convex–concave decomposition and affine linearization of the bilinear
terms `β_kᵀ * Θ_k * θ` from Section 4 (, lines 162–199) of Josh A. Taylor and
Alejandro D. Domínguez-García, *Auxiliary Signal-Based Distance Protection in Inverter-Dominated
Power Systems* (`arXiv:2311.10880v1`):

1. **Symmetric block matrix `Ψ_k` and maximal eigenvalue `ψ_k`**: `ccpMatrix` forming the
   symmetric off-diagonal block matrix `[[0, Θ], [Θᵀ, 0]]`, `ccpMaxEigenvalue` as its largest
   eigenvalue (`isGreatest_spectrum_ccpMaxEigenvalue`, `ccpMaxEigenvalue_nonneg`), and exact
   matrix-vector quadratic identities (`dotProduct_ccpMatrix_mulVec`,
   `dotProduct_ccpMatrix_mulVec_neg_inr`, `trace_ccpMatrix_eq_zero`).
2. **Exact convex–concave splitting**: `ccpConcavePart` and `ccpConvexPart` splitting each
   bilinear term `β ⬝ᵥ (Θ *ᵥ θ)` into concave and convex quadratic forms
   (`ccpConcavePart_add_ccpConvexPart`), proved negative/positive semidefinite via the real
   spectral theorem and block sign-flip symmetry (`posSemidef_sub_ccpMatrix`,
   `posSemidef_ccpMatrix_add`), together with `ConcaveOn` and `ConvexOn` over `Set.univ`
   (`concaveOn_ccpConcavePart`, `convexOn_ccpConvexPart`).
3. **Affine minorant `J_k^z`**: `ccpLinearization` (`J_k^z(β_k, θ)`), exact quadratic remainder
   identity (`ccpConvexPart_sub_ccpLinearization`), tangent equality (`ccpLinearization_self`),
   and global minorization (`ccpLinearization_le_ccpConvexPart`).

## Main declarations

- `Papers.arxiv_2311_10880.ccpMatrix`, `ccpMaxEigenvalue`,
  `isHermitian_ccpMatrix`, `isGreatest_spectrum_ccpMaxEigenvalue`, `ccpMaxEigenvalue_nonneg`.
- `Papers.arxiv_2311_10880.ccpConcavePart`, `ccpConvexPart`,
  `ccpConcavePart_add_ccpConvexPart`, `posSemidef_sub_ccpMatrix`, `posSemidef_ccpMatrix_add`,
  `concaveOn_ccpConcavePart`, `convexOn_ccpConvexPart`.
- `Papers.arxiv_2311_10880.ccpLinearization`, `ccpLinearization_self`,
  `ccpConvexPart_sub_ccpLinearization`, `ccpLinearization_le_ccpConvexPart`.

## Source correspondence

Anchored to `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

- , lines 162–184 (`Ψ_k`, `ψ_k`, difference-of-quadratics decomposition):
  `ccpMatrix`, `ccpMaxEigenvalue`, `isGreatest_spectrum_ccpMaxEigenvalue`,
  `ccpConcavePart`, `ccpConvexPart`, `ccpConcavePart_add_ccpConvexPart`,
  `posSemidef_sub_ccpMatrix`, `posSemidef_ccpMatrix_add`,
  `concaveOn_ccpConcavePart`, `convexOn_ccpConvexPart`.
- Lines 185–199 (`J_k^z(β_k, θ)` linearization): `ccpLinearization`,
  `ccpLinearization_self`, `ccpConvexPart_sub_ccpLinearization`,
  `ccpLinearization_le_ccpConvexPart`.

## Formalization Notes

None in the splitting and linearization formulas themselves; the omission of `ccpConcavePart`
from the Step 1 constraint in line 207 is formalized and counterexampled in
`Papers.arxiv_2311_10880.CcpAlgorithm` (see `README.md#formalization-notes`, Section 2).
-/

@[expose] public section

namespace Papers.arxiv_2311_10880

open Matrix Set

/-! ### Block matrix `Ψ_k`, maximal eigenvalue `ψ_k`, and convex–concave splitting -/

section MatrixSplitting

variable {m d : Type*}

/-- Symmetric off-diagonal block matrix `Ψ_k = [[0, Θ_k], [Θ_kᵀ, 0]]` from Section 4
(`AuxiliarySignalsECC.tex`, lines 163–168). -/
def ccpMatrix (Θ : Matrix m d ℝ) : Matrix (m ⊕ d) (m ⊕ d) ℝ :=
  Matrix.fromBlocks 0 Θ Θᵀ 0

/-- Definitional unfolding of `ccpMatrix`. -/
lemma ccpMatrix_def (Θ : Matrix m d ℝ) :
    ccpMatrix Θ = Matrix.fromBlocks 0 Θ Θᵀ 0 := rfl

@[simp, grind =]
lemma ccpMatrix_apply₁₁ (Θ : Matrix m d ℝ) (i j : m) :
    ccpMatrix Θ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
lemma ccpMatrix_apply₁₂ (Θ : Matrix m d ℝ) (i : m) (j : d) :
    ccpMatrix Θ (Sum.inl i) (Sum.inr j) = Θ i j := rfl

@[simp, grind =]
lemma ccpMatrix_apply₂₁ (Θ : Matrix m d ℝ) (i : d) (j : m) :
    ccpMatrix Θ (Sum.inr i) (Sum.inl j) = Θ j i := rfl

@[simp, grind =]
lemma ccpMatrix_apply₂₂ (Θ : Matrix m d ℝ) (i j : d) :
    ccpMatrix Θ (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `ccpMatrix Θ` is Hermitian (real symmetric). -/
theorem isHermitian_ccpMatrix (Θ : Matrix m d ℝ) : (ccpMatrix Θ).IsHermitian := by
  rw [ccpMatrix_def]
  exact Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero

/-- `ccpMatrix Θ` is symmetric (`(ccpMatrix Θ)ᵀ = ccpMatrix Θ`). -/
theorem isSymm_ccpMatrix (Θ : Matrix m d ℝ) : (ccpMatrix Θ).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_ccpMatrix Θ)

/-- Action of `ccpMatrix Θ` on a block vector `Sum.elim u w`. -/
theorem ccpMatrix_mulVec [Fintype m] [Fintype d] (Θ : Matrix m d ℝ)
    (u : m → ℝ) (w : d → ℝ) :
    ccpMatrix Θ *ᵥ Sum.elim u w = Sum.elim (Θ *ᵥ w) (Θᵀ *ᵥ u) := by
  rw [ccpMatrix_def, fromBlocks_mulVec]
  ext i
  cases i with
  | inl i => simp [Function.comp_def]
  | inr j => simp [Function.comp_def]

/-- Exact bilinear identity:
`(Sum.elim u w) ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim u w) = 2 * (u ⬝ᵥ (Θ *ᵥ w))`. -/
theorem dotProduct_ccpMatrix_mulVec [Fintype m] [Fintype d] (Θ : Matrix m d ℝ)
    (u : m → ℝ) (w : d → ℝ) :
    Sum.elim u w ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim u w) = 2 * (u ⬝ᵥ (Θ *ᵥ w)) := by
  rw [ccpMatrix_mulVec, dotProduct_block]
  have hswap : w ⬝ᵥ (Θᵀ *ᵥ u) = u ⬝ᵥ (Θ *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, hswap]
  ring

/-- Sign-flip symmetry of `ccpMatrix Θ`: negating the `d`-block flips the sign of the
quadratic form `(Sum.elim u (-w)) ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim u (-w))`. -/
theorem dotProduct_ccpMatrix_mulVec_neg_inr [Fintype m] [Fintype d] (Θ : Matrix m d ℝ)
    (u : m → ℝ) (w : d → ℝ) :
    Sum.elim u (-w) ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim u (-w)) =
      -(Sum.elim u w ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim u w)) := by
  rw [dotProduct_ccpMatrix_mulVec, dotProduct_ccpMatrix_mulVec, mulVec_neg, dotProduct_neg]
  ring

/-- The trace of `ccpMatrix Θ` vanishes identically. -/
theorem trace_ccpMatrix_eq_zero [Fintype m] [Fintype d] (Θ : Matrix m d ℝ) :
    (ccpMatrix Θ).trace = 0 := by
  simp [trace, diag, Fintype.sum_sum_type]

section EigenvalueSection

variable [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Largest eigenvalue `ψ_k` of `Ψ_k = ccpMatrix Θ_k` (defaulting to `0` on the degenerate
empty-dimension `0 × 0` matrix, and equal to `max_{i} λ_i(Ψ_k)` whenever `Nonempty (m ⊕ d)`). -/
noncomputable def ccpMaxEigenvalue (Θ : Matrix m d ℝ) : ℝ :=
  if h : (Finset.univ : Finset (m ⊕ d)).Nonempty then
    Finset.univ.sup' h (isHermitian_ccpMatrix Θ).eigenvalues
  else 0

/-- Definitional unfolding of `ccpMaxEigenvalue`. -/
lemma ccpMaxEigenvalue_def (Θ : Matrix m d ℝ) :
    ccpMaxEigenvalue Θ =
      if h : (Finset.univ : Finset (m ⊕ d)).Nonempty then
        Finset.univ.sup' h (isHermitian_ccpMatrix Θ).eigenvalues
      else 0 := rfl

/-- Every eigenvalue of `ccpMatrix Θ` is at most `ccpMaxEigenvalue Θ`. -/
theorem eigenvalues_le_ccpMaxEigenvalue (Θ : Matrix m d ℝ) (i : m ⊕ d) :
    (isHermitian_ccpMatrix Θ).eigenvalues i ≤ ccpMaxEigenvalue Θ := by
  have hne : (Finset.univ : Finset (m ⊕ d)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [ccpMaxEigenvalue_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (isHermitian_ccpMatrix Θ).eigenvalues (Finset.mem_univ i)

/-- Whenever `m ⊕ d` is nonempty, `ccpMaxEigenvalue Θ` belongs to `spectrum ℝ (ccpMatrix Θ)`. -/
theorem ccpMaxEigenvalue_mem_spectrum [Nonempty (m ⊕ d)] (Θ : Matrix m d ℝ) :
    ccpMaxEigenvalue Θ ∈ spectrum ℝ (ccpMatrix Θ) := by
  have hne : (Finset.univ : Finset (m ⊕ d)).Nonempty := Finset.univ_nonempty
  rw [ccpMaxEigenvalue_def]
  simp only [hne, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (isHermitian_ccpMatrix Θ).eigenvalues
  rw [hi]
  exact (isHermitian_ccpMatrix Θ).eigenvalues_mem_spectrum_real i

/-- Whenever `m ⊕ d` is nonempty, `ccpMaxEigenvalue Θ` is the greatest element of
`spectrum ℝ (ccpMatrix Θ)` (`AuxiliarySignalsECC.tex`, line 169). -/
theorem isGreatest_spectrum_ccpMaxEigenvalue [Nonempty (m ⊕ d)] (Θ : Matrix m d ℝ) :
    IsGreatest (spectrum ℝ (ccpMatrix Θ)) (ccpMaxEigenvalue Θ) := by
  refine ⟨ccpMaxEigenvalue_mem_spectrum Θ, fun μ hμ ↦ ?_⟩
  rw [(isHermitian_ccpMatrix Θ).spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact eigenvalues_le_ccpMaxEigenvalue Θ i

/-- `ccpMaxEigenvalue Θ` is always nonnegative (`0 ≤ ψ_k`), since `trace (ccpMatrix Θ) = 0`. -/
theorem ccpMaxEigenvalue_nonneg (Θ : Matrix m d ℝ) : 0 ≤ ccpMaxEigenvalue Θ := by
  by_cases hne : (Finset.univ : Finset (m ⊕ d)).Nonempty
  · by_contra hlt
    push Not at hlt
    have hneg : ∀ i : m ⊕ d, (isHermitian_ccpMatrix Θ).eigenvalues i < 0 :=
      fun i ↦ (eigenvalues_le_ccpMaxEigenvalue Θ i).trans_lt hlt
    obtain ⟨i₀, hi₀⟩ := hne
    have hneg_pos : 0 < ∑ i : m ⊕ d, -(isHermitian_ccpMatrix Θ).eigenvalues i :=
      Finset.sum_pos' (fun i _ ↦ (neg_pos.mpr (hneg i)).le) ⟨i₀, hi₀, neg_pos.mpr (hneg i₀)⟩
    have hsum_zero : ∑ i : m ⊕ d, (isHermitian_ccpMatrix Θ).eigenvalues i = 0 := by
      simpa [trace_ccpMatrix_eq_zero Θ] using
        (isHermitian_ccpMatrix Θ).trace_eq_sum_eigenvalues.symm
    rw [Finset.sum_neg_distrib, hsum_zero, neg_zero] at hneg_pos
    exact lt_irrefl 0 hneg_pos
  · simp [ccpMaxEigenvalue_def, hne]

/-- The shifted matrix `ψ_k • I - Ψ_k` is positive semidefinite, so `Ψ_k - ψ_k • I ⪯ 0`. -/
theorem posSemidef_sub_ccpMatrix (Θ : Matrix m d ℝ) :
    (ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ) - ccpMatrix Θ).PosSemidef := by
  let hA := isHermitian_ccpMatrix Θ
  let U : Matrix (m ⊕ d) (m ⊕ d) ℝ := hA.eigenvectorUnitary
  let D : Matrix (m ⊕ d) (m ⊕ d) ℝ := diagonal fun i ↦ ccpMaxEigenvalue Θ - hA.eigenvalues i
  have hspec : ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ) - ccpMatrix Θ =
      U * D * Uᴴ := by
    have hA_eq : ccpMatrix Θ =
        Unitary.conjStarAlgAut ℝ (Matrix (m ⊕ d) (m ⊕ d) ℝ) hA.eigenvectorUnitary
          (diagonal hA.eigenvalues) := by
      simpa [Function.comp_def] using hA.spectral_theorem
    have hD_eq : D = ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ) -
        diagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    calc
      ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ) - ccpMatrix Θ
          = ccpMaxEigenvalue Θ •
              Unitary.conjStarAlgAut ℝ (Matrix (m ⊕ d) (m ⊕ d) ℝ) hA.eigenvectorUnitary 1 -
            Unitary.conjStarAlgAut ℝ (Matrix (m ⊕ d) (m ⊕ d) ℝ) hA.eigenvectorUnitary
              (diagonal hA.eigenvalues) := by
            conv_lhs => rhs; rw [hA_eq]
            rw [map_one]
      _ = Unitary.conjStarAlgAut ℝ (Matrix (m ⊕ d) (m ⊕ d) ℝ) hA.eigenvectorUnitary
            (ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ) -
              diagonal hA.eigenvalues) := by
            rw [← map_smul, ← map_sub]
      _ = U * D * Uᴴ := by
            rw [← hD_eq, Unitary.conjStarAlgAut_apply]
            simp [U, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have hD_psd : D.PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (eigenvalues_le_ccpMaxEigenvalue Θ i)
  rw [hspec]
  exact hD_psd.mul_mul_conjTranspose_same U

/-- The shifted matrix `Ψ_k + ψ_k • I` is positive semidefinite (established directly from
`posSemidef_sub_ccpMatrix` via block sign-flip symmetry). -/
theorem posSemidef_ccpMatrix_add (Θ : Matrix m d ℝ) :
    (ccpMatrix Θ + ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ)).PosSemidef := by
  have hHerm : (ccpMatrix Θ + ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ)).IsHermitian :=
    (isHermitian_ccpMatrix Θ).add (isHermitian_one.smul (IsSelfAdjoint.of_nonneg
      (ccpMaxEigenvalue_nonneg Θ)))
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let u : m → ℝ := v ∘ Sum.inl
  let w : d → ℝ := v ∘ Sum.inr
  have hv : v = Sum.elim u w := by
    ext i
    cases i <;> rfl
  let v' : m ⊕ d → ℝ := Sum.elim u (-w)
  have hquad_sub := (posSemidef_sub_ccpMatrix Θ).dotProduct_mulVec_nonneg v'
  have hsub_eq : star v' ⬝ᵥ ((ccpMaxEigenvalue Θ • 1 - ccpMatrix Θ) *ᵥ v') =
      ccpMaxEigenvalue Θ * (v' ⬝ᵥ v') - v' ⬝ᵥ (ccpMatrix Θ *ᵥ v') := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial]
  have hv'_dot : v' ⬝ᵥ v' = v ⬝ᵥ v := by
    simp only [dotProduct, Fintype.sum_sum_type, v', Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, neg_mul_neg, u, w, Function.comp_def]
  have hv'_mat : v' ⬝ᵥ (ccpMatrix Θ *ᵥ v') = -(v ⬝ᵥ (ccpMatrix Θ *ᵥ v)) := by
    rw [hv]
    exact dotProduct_ccpMatrix_mulVec_neg_inr Θ u w
  rw [hsub_eq, hv'_dot, hv'_mat, sub_neg_eq_add] at hquad_sub
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, add_comm]
  exact hquad_sub

/-- Concave part `(1/4) * [β; θ]ᵀ (Ψ_k - ψ_k I) [β; θ]` of the bilinear splitting
(`AuxiliarySignalsECC.tex`, lines 171–176). -/
noncomputable def ccpConcavePart (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ - ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ))

/-- Definitional unfolding of `ccpConcavePart`. -/
lemma ccpConcavePart_def (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) :
    ccpConcavePart Θ β θ =
      (1 / 4 : ℝ) *
        (Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ - ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ)) := rfl

/-- Convex part `(1/4) * [β; θ]ᵀ (Ψ_k + ψ_k I) [β; θ]` of the bilinear splitting
(`AuxiliarySignalsECC.tex`, lines 178–182). -/
noncomputable def ccpConvexPart (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ))

/-- Definitional unfolding of `ccpConvexPart`. -/
lemma ccpConvexPart_def (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) :
    ccpConvexPart Θ β θ =
      (1 / 4 : ℝ) *
        (Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ)) := rfl

/-- Exact splitting identity (`AuxiliarySignalsECC.tex`, lines 171–183):
`ccpConcavePart Θ β θ + ccpConvexPart Θ β θ = β ⬝ᵥ (Θ *ᵥ θ)`. -/
theorem ccpConcavePart_add_ccpConvexPart (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) :
    ccpConcavePart Θ β θ + ccpConvexPart Θ β θ = β ⬝ᵥ (Θ *ᵥ θ) := by
  rw [ccpConcavePart_def, ccpConvexPart_def]
  have h1 : Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ - ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ) =
      Sum.elim β θ ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim β θ) -
        ccpMaxEigenvalue Θ * (Sum.elim β θ ⬝ᵥ Sum.elim β θ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h2 : Sum.elim β θ ⬝ᵥ ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ) =
      Sum.elim β θ ⬝ᵥ (ccpMatrix Θ *ᵥ Sum.elim β θ) +
        ccpMaxEigenvalue Θ * (Sum.elim β θ ⬝ᵥ Sum.elim β θ) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1, h2, dotProduct_ccpMatrix_mulVec]
  ring

/-- `ccpConcavePart Θ β θ ≤ 0` everywhere. -/
theorem ccpConcavePart_nonpos (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) :
    ccpConcavePart Θ β θ ≤ 0 := by
  rw [ccpConcavePart_def]
  have hq := (posSemidef_sub_ccpMatrix Θ).dotProduct_mulVec_nonneg (Sum.elim β θ)
  have heq : (ccpMatrix Θ - ccpMaxEigenvalue Θ • 1) *ᵥ Sum.elim β θ =
      -((ccpMaxEigenvalue Θ • 1 - ccpMatrix Θ) *ᵥ Sum.elim β θ) := by
    rw [← neg_mulVec, neg_sub]
  rw [heq, dotProduct_neg]
  rw [star_trivial] at hq
  linarith

/-- `0 ≤ ccpConvexPart Θ β θ` everywhere. -/
theorem ccpConvexPart_nonneg (Θ : Matrix m d ℝ) (β : m → ℝ) (θ : d → ℝ) :
    0 ≤ ccpConvexPart Θ β θ := by
  rw [ccpConvexPart_def]
  have hq := (posSemidef_ccpMatrix_add Θ).dotProduct_mulVec_nonneg (Sum.elim β θ)
  rw [star_trivial] at hq
  linarith

private lemma quadratic_jensen_eq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) {a b : ℝ} (hab : a + b = 1) (x y : ι → ℝ) :
    a * (x ⬝ᵥ (P *ᵥ x)) + b * (y ⬝ᵥ (P *ᵥ y)) -
        ((a • x + b • y) ⬝ᵥ (P *ᵥ (a • x + b • y))) =
      (a * b) * ((x - y) ⬝ᵥ (P *ᵥ (x - y))) := by
  have hsymm : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
    have hPs := isHermitian_iff_isSymm.mp hP
    rw [dotProduct_mulVec, ← hPs.eq, vecMul_transpose, dotProduct_comm, hPs.eq]
  have hexpand : (a • x + b • y) ⬝ᵥ (P *ᵥ (a • x + b • y)) =
      a ^ 2 * (x ⬝ᵥ (P *ᵥ x)) + 2 * (a * b) * (x ⬝ᵥ (P *ᵥ y)) +
        b ^ 2 * (y ⬝ᵥ (P *ᵥ y)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hsymm]
    ring
  have hdiff : (x - y) ⬝ᵥ (P *ᵥ (x - y)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm]
    ring
  have ha_sq : a - a ^ 2 = a * b := by
    rw [show b = 1 - a from by linarith]
    ring
  have hb_sq : b - b ^ 2 = a * b := by
    rw [show a = 1 - b from by linarith]
    ring
  rw [hexpand, hdiff]
  calc
    a * (x ⬝ᵥ (P *ᵥ x)) + b * (y ⬝ᵥ (P *ᵥ y)) -
        (a ^ 2 * (x ⬝ᵥ (P *ᵥ x)) + 2 * (a * b) * (x ⬝ᵥ (P *ᵥ y)) +
          b ^ 2 * (y ⬝ᵥ (P *ᵥ y)))
        = (a - a ^ 2) * (x ⬝ᵥ (P *ᵥ x)) + (b - b ^ 2) * (y ⬝ᵥ (P *ᵥ y)) -
            2 * (a * b) * (x ⬝ᵥ (P *ᵥ y)) := by ring
    _ = (a * b) * (x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y)) := by
        rw [ha_sq, hb_sq]
        ring

omit [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d] in
private lemma sum_elim_smul_add {u₁ u₂ : m → ℝ} {w₁ w₂ : d → ℝ} (a b : ℝ) :
    Sum.elim (a • u₁ + b • u₂) (a • w₁ + b • w₂) =
      a • Sum.elim u₁ w₁ + b • Sum.elim u₂ w₂ := by
  ext i
  cases i <;> simp

/-- `ccpConvexPart Θ` is convex on `(m → ℝ) × (d → ℝ)` (`AuxiliarySignalsECC.tex`, line 184). -/
theorem convexOn_ccpConvexPart (Θ : Matrix m d ℝ) :
    ConvexOn ℝ Set.univ (fun p : (m → ℝ) × (d → ℝ) ↦ ccpConvexPart Θ p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [ccpConvexPart_def, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, sum_elim_smul_add]
  have hpsd := posSemidef_ccpMatrix_add Θ
  have hq := quadratic_jensen_eq hpsd.isHermitian hab (Sum.elim p₁.1 p₁.2) (Sum.elim p₂.1 p₂.2)
  have hnn : 0 ≤ (a * b) * ((Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2) ⬝ᵥ
      ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ
        (Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2))) := by
    have hdiff := hpsd.dotProduct_mulVec_nonneg (Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2)
    rw [star_trivial] at hdiff
    exact mul_nonneg (mul_nonneg ha hb) hdiff
  linarith

/-- `ccpConcavePart Θ` is concave on `(m → ℝ) × (d → ℝ)` (`AuxiliarySignalsECC.tex`, line 184). -/
theorem concaveOn_ccpConcavePart (Θ : Matrix m d ℝ) :
    ConcaveOn ℝ Set.univ (fun p : (m → ℝ) × (d → ℝ) ↦ ccpConcavePart Θ p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [ccpConcavePart_def, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, sum_elim_smul_add]
  have hpsd := posSemidef_sub_ccpMatrix Θ
  have hq := quadratic_jensen_eq hpsd.isHermitian hab (Sum.elim p₁.1 p₁.2) (Sum.elim p₂.1 p₂.2)
  have hnn : 0 ≤ (a * b) * ((Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2) ⬝ᵥ
      ((ccpMaxEigenvalue Θ • 1 - ccpMatrix Θ) *ᵥ
        (Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2))) := by
    have hdiff := hpsd.dotProduct_mulVec_nonneg (Sum.elim p₁.1 p₁.2 - Sum.elim p₂.1 p₂.2)
    rw [star_trivial] at hdiff
    exact mul_nonneg (mul_nonneg ha hb) hdiff
  have hflip (v : m ⊕ d → ℝ) :
      v ⬝ᵥ ((ccpMatrix Θ - ccpMaxEigenvalue Θ • 1) *ᵥ v) =
        -(v ⬝ᵥ ((ccpMaxEigenvalue Θ • 1 - ccpMatrix Θ) *ᵥ v)) := by
    rw [show ccpMatrix Θ - ccpMaxEigenvalue Θ • 1 = -(ccpMaxEigenvalue Θ • 1 - ccpMatrix Θ)
      from by rw [neg_sub], neg_mulVec, dotProduct_neg]
  rw [hflip, hflip, hflip]
  linarith

/-- Linearization `J_k^z(β_k, θ)` of `ccpConvexPart Θ_k` around basepoint `(β_k^z, θ^z)`
(`AuxiliarySignalsECC.tex`, lines 185–199). -/
noncomputable def ccpLinearization (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) : ℝ :=
  ccpConvexPart Θ βz θz +
    (1 / 2 : ℝ) * (Sum.elim βz θz ⬝ᵥ
      ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ (Sum.elim β θ - Sum.elim βz θz)))

/-- Definitional unfolding of `ccpLinearization`. -/
lemma ccpLinearization_def (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) :
    ccpLinearization Θ βz θz β θ =
      ccpConvexPart Θ βz θz +
        (1 / 2 : ℝ) * (Sum.elim βz θz ⬝ᵥ
          ((ccpMatrix Θ + ccpMaxEigenvalue Θ • 1) *ᵥ (Sum.elim β θ - Sum.elim βz θz))) := rfl

/-- At `(β, θ) = (βz, θz)`, the linearization `J_k^z` coincides with `ccpConvexPart`. -/
@[simp, grind =]
theorem ccpLinearization_self (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ) :
    ccpLinearization Θ βz θz βz θz = ccpConvexPart Θ βz θz := by
  simp [ccpLinearization_def]

/-- Exact quadratic difference identity between `ccpConvexPart` and `ccpLinearization`:
`ccpConvexPart Θ β θ - ccpLinearization Θ βz θz β θ = ccpConvexPart Θ (β - βz) (θ - θz)`. -/
theorem ccpConvexPart_sub_ccpLinearization (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) :
    ccpConvexPart Θ β θ - ccpLinearization Θ βz θz β θ =
      ccpConvexPart Θ (β - βz) (θ - θz) := by
  rw [ccpLinearization_def, ccpConvexPart_def, ccpConvexPart_def, ccpConvexPart_def]
  let P := ccpMatrix Θ + ccpMaxEigenvalue Θ • (1 : Matrix (m ⊕ d) (m ⊕ d) ℝ)
  let v := Sum.elim β θ
  let vz := Sum.elim βz θz
  have hdiff : Sum.elim (β - βz) (θ - θz) = v - vz := by
    ext i
    cases i <;> simp [v, vz]
  have hv_eq : v = vz + (v - vz) := by abel
  have hPsymm : P.IsSymm := (posSemidef_ccpMatrix_add Θ).isHermitian.isSymm
  have hsymm : vz ⬝ᵥ (P *ᵥ (v - vz)) = (v - vz) ⬝ᵥ (P *ᵥ vz) := by
    rw [dotProduct_mulVec, ← hPsymm.eq, vecMul_transpose, dotProduct_comm, hPsymm.eq]
  rw [hdiff]
  change (1 / 4 : ℝ) * (v ⬝ᵥ (P *ᵥ v)) -
      ((1 / 4 : ℝ) * (vz ⬝ᵥ (P *ᵥ vz)) + (1 / 2 : ℝ) * (vz ⬝ᵥ (P *ᵥ (v - vz)))) =
      (1 / 4 : ℝ) * ((v - vz) ⬝ᵥ (P *ᵥ (v - vz)))
  conv_lhs => lhs; rw [hv_eq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  rw [← hsymm]
  ring

/-- Global minorization of the convex quadratic term: `J_k^z(β_k, θ) ≤ ccpConvexPart Θ_k β_k θ`
for every `(β_k, θ)`. -/
theorem ccpLinearization_le_ccpConvexPart (Θ : Matrix m d ℝ) (βz : m → ℝ) (θz : d → ℝ)
    (β : m → ℝ) (θ : d → ℝ) :
    ccpLinearization Θ βz θz β θ ≤ ccpConvexPart Θ β θ := by
  have heq := ccpConvexPart_sub_ccpLinearization Θ βz θz β θ
  have hnn := ccpConvexPart_nonneg Θ (β - βz) (θ - θz)
  linarith

end EigenvalueSection

end MatrixSplitting

end Papers.arxiv_2311_10880
