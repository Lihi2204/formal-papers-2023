module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Zamiri, Ali Ghaffari, Marjan
   Sheibani, "New additive results on *-DMP elements in Banach algebras", arXiv:2307.09849 (v1),
   https://arxiv.org/abs/2307.09849. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Papers.arxiv_2307_09849.PeirceTriangular

import Mathlib.RingTheory.Nilpotent.Basic

/-!
# `⋆`-DMP Criteria for `2 × 2` Block Matrices and Complex `2n × 2n` Matrices

This module formalizes Section 4 of Fatemeh Zamiri, Ali Ghaffari, and Marjan Sheibani, *New
additive results on \*-DMP elements in Banach algebras* (`arXiv:2307.09849v1`), establishing
sufficient conditions for a `2 × 2` block matrix to be `⋆`-DMP both over arbitrary unital
`StarRing`s (`Matrix.fromBlocks A B C D : Matrix (ι ⊕ ι) (ι ⊕ ι) R`) and on concrete complex
`2n × 2n` matrices (`Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ`) via a canonical `⋆`-ring isomorphism.

## Main declarations

- `Papers.arxiv_2307_09849.blockMatrix2nEquiv`,
  `Papers.arxiv_2307_09849.blockMatrix2nStarRingEquiv`,
  `Papers.arxiv_2307_09849.blockMatrix2n`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_iff`: canonical
  index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`, `⋆`-ring isomorphism between
  `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ` and `Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ`, and
  `⋆`-DMP transfer.
- `Papers.arxiv_2307_09849.isDrazinInvertible_fromBlocks_diag_iff`,
  `Papers.arxiv_2307_09849.drazinInverse_fromBlocks_diag`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_diag_iff`,
  `Papers.arxiv_2307_09849.drazinInverse_fromBlocks_offDiag`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_offDiag`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_offDiag`,
  `Papers.arxiv_2307_09849.isUnit_fromBlocks_one_of_isNilpotent`,
  `Papers.arxiv_2307_09849.unitary_fromBlocks_swap`: block-diagonal and off-diagonal Drazin /
  `⋆`-DMP
  formulas, Schur-complement unit criterion, and block-swap unitary conjugation.
- `Papers.arxiv_2307_09849.drazinInverse_mul_intertwine`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_of_intertwine_nilpotent`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_of_intertwine_nilpotent`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_of_intertwine_nilpotent_symm`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_of_intertwine_nilpotent_symm`: Drazin
  intertwining and
  perturbation criteria via `1 + P^D Q` and unitary block swap.
- `Papers.arxiv_2307_09849.isUnit_one_add_drazinInverse_offDiag_mul_diag`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_of_nilpotent_offDiag_drazin`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_of_nilpotent_offDiag_drazin`: dual perturbation
  unit and
  `⋆`-DMP criteria via `1 + Q^D P`.
- `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_of_orth_and_intertwine`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_of_orth_and_intertwine`,
  `Papers.arxiv_2307_09849.isStarDMP_fromBlocks_of_orth_and_intertwine_symm`,
  `Papers.arxiv_2307_09849.isStarDMP_blockMatrix2n_of_orth_and_intertwine_symm`: upper-triangular
  plus
  nilpotent lower-left splitting criteria when `B * C = 0` and `C * B = 0`.
- `Papers.arxiv_2307_09849.thm42_blockMatrix2n_nonvacuity_witness`,
  `Papers.arxiv_2307_09849.thm46_blockMatrix2n_nonvacuity_witness`,
  `Papers.arxiv_2307_09849.thm46_blockMatrix2n_singular_nonvacuity_witness`: concrete
  non-degenerate
  complex `4 × 4` and `6 × 6` block-matrix witnesses with all four blocks nonzero.

## Source correspondence

- Section 4, `ℂ^{2n × 2n}` block-matrix setup (`main.tex`, lines 433–439):
  `blockMatrix2nEquiv`, `blockMatrix2nStarRingEquiv`, `blockMatrix2n`,
  `isStarDMP_blockMatrix2n_iff`.
- Section 4, Lemma 4.1 (`main.tex`, lines 441–459): `isStarDMP_fromBlocks_offDiag`,
  `isStarDMP_blockMatrix2n_offDiag`, `drazinInverse_fromBlocks_offDiag`.
- Section 4, Theorem 4.2 (`main.tex`, lines 461–493; generalized by omitting the redundant adjoint
  intertwining hypotheses `A^* B = B D^*` and `D^* C = C A^*`, which are unneeded under
  Zhuang–Chen commuting `⋆`-DMP perturbation): `isStarDMP_fromBlocks_of_intertwine_nilpotent`,
  `isStarDMP_blockMatrix2n_of_intertwine_nilpotent`.
- Section 4, Corollary 4.3 and Corollary 4.5 (`main.tex`, lines 497–519 and 594–601; generalized
  without adjoint intertwining hypotheses and stated with the swapped nilpotency condition
  `IsNilpotent (drazinInverse D * C * drazinInverse A * B)` matching the block-swap proof):
  `unitary_fromBlocks_swap`, `isStarDMP_fromBlocks_of_intertwine_nilpotent_symm`,
  `isStarDMP_blockMatrix2n_of_intertwine_nilpotent_symm`.
- Section 4, Theorem 4.4 (`main.tex`, lines 523–592; generalized by omitting `B^* A = D B^*`):
  `drazinInverse_mul_intertwine`, `isUnit_one_add_drazinInverse_offDiag_mul_diag`,
  `isStarDMP_fromBlocks_of_nilpotent_offDiag_drazin`,
  `isStarDMP_blockMatrix2n_of_nilpotent_offDiag_drazin`.
- Section 4, Theorem 4.6 (`main.tex`, lines 603–644; generalized by omitting `A C^* = C^* D`, with
  the standing Section 2 index bound `max (posDrazinIndex A) (posDrazinIndex D) ≤ m` explicit):
  `isStarDMP_fromBlocks_of_orth_and_intertwine`,
  `isStarDMP_blockMatrix2n_of_orth_and_intertwine`.
- Section 4, Corollary 4.7 (`main.tex`, lines 646–654; generalized by omitting `B^* A = D B^*`,
  with `max (posDrazinIndex A) (posDrazinIndex D) ≤ m` explicit):
  `isStarDMP_fromBlocks_of_orth_and_intertwine_symm`,
  `isStarDMP_blockMatrix2n_of_orth_and_intertwine_symm`.

## Formalization Notes

1. **Corollary 4.3 printed nilpotency expression (`main.tex`, line 497)**: the statement repeats
   `A^D B D^D C` verbatim from Theorem 4.2 instead of `D^D C A^D B` corresponding to applying
   Theorem 4.2 to the swapped block matrix `fromBlocks D C B A` in lines 498–519 (the two
   nilpotency conditions are algebraically equivalent by cyclic shift of nilpotent products).
2. **Theorem 4.4 proof steps (`main.tex`, lines 549–555 and 574–590)**: line 555 uses `C^* D =
   A C^*` (absent from the theorem statement) when checking `Q^* P = P Q^*`, lines 576–577 write
   `C^{\circled{D}}` and `B^{\circled{D}}` although only `B C` and `C B` are assumed `⋆`-DMP, and
   line 587 inserts an extra factor `A^{\circled{D}}` before returning to `1 + Q^D P` in line 592.
   Because `Q` is `⋆`-DMP (`Q^{\circled{D}} = Q^D`) with `Q^D` given by
   `drazinInverse_fromBlocks_offDiag` and `Commute Q P` requires no `⋆`-intertwining, `1 + Q^D * P`
   is indeed invertible (`isUnit_one_add_drazinInverse_offDiag_mul_diag`) and Theorem 4.4 holds.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

section ComplexBlockMatrix2nBridge

/-- Canonical index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` identifying a `2 × 2` block index
over `Fin n` with `Fin (2 * n)`. -/
def blockMatrix2nEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Definitional unfolding of `blockMatrix2nEquiv`. -/
theorem blockMatrix2nEquiv_def (n : ℕ) :
    blockMatrix2nEquiv n = finSumFinEquiv.trans (finCongr (two_mul n).symm) := rfl

/-- Canonical `⋆`-ring isomorphism between `2 × 2` block matrices over `Matrix (Fin n) (Fin n) ℂ`
and complex `2n × 2n` matrices `Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ`. -/
def blockMatrix2nStarRingEquiv (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ≃⋆+* Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  { Matrix.reindexRingEquiv ℂ (blockMatrix2nEquiv n) with
    map_star' _ := by ext i j; rfl }

/-- Definitional unfolding of `blockMatrix2nStarRingEquiv` as a reindexing `StarRingEquiv`. -/
theorem blockMatrix2nStarRingEquiv_def (n : ℕ) :
    blockMatrix2nStarRingEquiv n =
      { Matrix.reindexRingEquiv ℂ (blockMatrix2nEquiv n) with
        map_star' _ := by ext i j; rfl } := rfl

@[simp, grind =]
theorem blockMatrix2nStarRingEquiv_apply (n : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (i j : Fin (2 * n)) :
    blockMatrix2nStarRingEquiv n M i j =
      M ((blockMatrix2nEquiv n).symm i) ((blockMatrix2nEquiv n).symm j) := rfl

@[simp, grind =]
theorem blockMatrix2nStarRingEquiv_symm_apply (n : ℕ)
    (N : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (x y : Fin n ⊕ Fin n) :
    (blockMatrix2nStarRingEquiv n).symm N x y =
      N (blockMatrix2nEquiv n x) (blockMatrix2nEquiv n y) := rfl

/-- The `2n × 2n` complex matrix assembled from four `n × n` complex blocks `A, B, C, D`. -/
def blockMatrix2n {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  blockMatrix2nStarRingEquiv n (Matrix.fromBlocks A B C D)

/-- Definitional unfolding of `blockMatrix2n`. -/
theorem blockMatrix2n_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    blockMatrix2n A B C D = blockMatrix2nStarRingEquiv n (Matrix.fromBlocks A B C D) := rfl

/-- A complex `2n × 2n` block matrix `blockMatrix2n A B C D` is `⋆`-DMP if and only if
`Matrix.fromBlocks A B C D` is `⋆`-DMP. -/
@[simp, grind =]
theorem isStarDMP_blockMatrix2n_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) ↔
      StarRing.IsStarDMP (Matrix.fromBlocks A B C D) :=
  (blockMatrix2nStarRingEquiv n).isStarDMP_iff

end ComplexBlockMatrix2nBridge

section BlockDiagOffDiagAndSchurHelpers

section SemiringBlocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {R : Type*} [Semiring R]

private lemma isDrazinInverseOf_fromBlocks_diag {A X : Matrix ι ι R} {D Z : Matrix κ κ R} {k : ℕ}
    (hA : IsDrazinInverseOf A X k) (hD : IsDrazinInverseOf D Z k) :
    IsDrazinInverseOf (Matrix.fromBlocks A 0 0 D) (Matrix.fromBlocks X 0 0 Z) k := by
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · change Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks X 0 0 Z =
      Matrix.fromBlocks X 0 0 Z * Matrix.fromBlocks A 0 0 D
    simp [Matrix.fromBlocks_multiply, hA.commute.eq, hD.commute.eq]
  · simp [Matrix.fromBlocks_multiply, hA.mul_self, hD.mul_self]
  · rw [Matrix.fromBlocks_diagonal_pow]
    simp [Matrix.fromBlocks_multiply, hA.pow_mul_self, hD.pow_mul_self]

private lemma isDrazinInverseOf_diag_of_fromBlocks {A : Matrix ι ι R} {D : Matrix κ κ R}
    {Y : Matrix (ι ⊕ κ) (ι ⊕ κ) R} {k : ℕ}
    (hY : IsDrazinInverseOf (Matrix.fromBlocks A 0 0 D) Y k) :
    Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 ∧
      IsDrazinInverseOf A Y.toBlocks₁₁ k ∧ IsDrazinInverseOf D Y.toBlocks₂₂ k := by
  set P : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks 1 0 0 0
  have hMP : Commute (Matrix.fromBlocks A 0 0 D) P := by
    change Matrix.fromBlocks A 0 0 D * P = P * Matrix.fromBlocks A 0 0 D
    simp [P, Matrix.fromBlocks_multiply]
  have hYP : Y * P = P * Y := (hY.commute_of_commute hMP).eq
  rw [← Matrix.fromBlocks_toBlocks Y] at hYP
  simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, Matrix.fromBlocks_inj] at hYP
  obtain ⟨_, h12, h21, _⟩ := hYP
  have hY_eq : Y = Matrix.fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y]
    rw [← h12, h21]
  obtain ⟨hc, hmul, hpow⟩ := isDrazinInverseOf_iff.mp hY
  have hc' : Matrix.fromBlocks A 0 0 D * Y = Y * Matrix.fromBlocks A 0 0 D := hc.eq
  rw [hY_eq] at hc' hmul hpow
  rw [Matrix.fromBlocks_diagonal_pow] at hpow
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj] at hc' hmul hpow
  exact ⟨h12.symm, h21,
    isDrazinInverseOf_iff.mpr ⟨hc'.1, hmul.1, hpow.1⟩,
    isDrazinInverseOf_iff.mpr ⟨hc'.2.2.2, hmul.2.2.2, hpow.2.2.2⟩⟩

/-- A block-diagonal matrix `Matrix.fromBlocks A 0 0 D` is Drazin invertible if and only if both
diagonal blocks `A` and `D` are Drazin invertible. -/
theorem isDrazinInvertible_fromBlocks_diag_iff (A : Matrix ι ι R) (D : Matrix κ κ R) :
    IsDrazinInvertible (Matrix.fromBlocks A (0 : Matrix ι κ R) (0 : Matrix κ ι R) D) ↔
      IsDrazinInvertible A ∧ IsDrazinInvertible D :=
  ⟨fun ⟨_, k, hY⟩ ↦
    let ⟨_, _, hA, hD⟩ := isDrazinInverseOf_diag_of_fromBlocks hY
    ⟨⟨_, k, hA⟩, ⟨_, k, hD⟩⟩,
   fun ⟨⟨X, k₁, hX⟩, ⟨Z, k₂, hZ⟩⟩ ↦
    ⟨Matrix.fromBlocks X 0 0 Z, max k₁ k₂,
      isDrazinInverseOf_fromBlocks_diag (hX.mono (le_max_left k₁ k₂))
        (hZ.mono (le_max_right k₁ k₂))⟩⟩

/-- When both `A` and `D` are Drazin invertible, the Drazin inverse of `Matrix.fromBlocks A 0 0 D`
is `Matrix.fromBlocks (drazinInverse A) 0 0 (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_diag {A : Matrix ι ι R} {D : Matrix κ κ R}
    (ha : IsDrazinInvertible A) (hd : IsDrazinInvertible D) :
    drazinInverse (Matrix.fromBlocks A (0 : Matrix ι κ R) (0 : Matrix κ ι R) D) =
      Matrix.fromBlocks (drazinInverse A) 0 0 (drazinInverse D) := by
  set k := max (drazinIndex A) (drazinIndex D)
  exact (isDrazinInverseOf_fromBlocks_diag
    (ha.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _))
    (hd.isDrazinInverseOf_drazinInverse.mono (le_max_right _ _))).eq_drazinInverse.symm

private lemma drazinInverse_eq_mul_drazinInverse_sq {M : Type*} [MonoidWithZero M] (a : M) :
    drazinInverse a = a * drazinInverse (a ^ 2) := by
  rw [drazinInverse_pow]
  simpa only [pow_one] using eq_pow_mul_pow_succ_of_commute_of_mul_self
    (commute_drazinInverse a) (drazinInverse_mul_self a) 1

/-- Explicit Drazin inverse formula for an off-diagonal block matrix `Matrix.fromBlocks 0 B C 0`
when `B * C` and `C * B` are Drazin invertible. -/
theorem drazinInverse_fromBlocks_offDiag {B : Matrix ι κ R} {C : Matrix κ ι R}
    (hbc : IsDrazinInvertible (B * C)) (hcb : IsDrazinInvertible (C * B)) :
    drazinInverse (Matrix.fromBlocks (0 : Matrix ι ι R) B C (0 : Matrix κ κ R)) =
      Matrix.fromBlocks 0 (B * drazinInverse (C * B)) (C * drazinInverse (B * C)) 0 := by
  set Q : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks 0 B C 0
  have hQ2 : Q ^ 2 = Matrix.fromBlocks (B * C) 0 0 (C * B) := by
    simp [Q, sq, Matrix.fromBlocks_multiply]
  rw [drazinInverse_eq_mul_drazinInverse_sq Q, hQ2, drazinInverse_fromBlocks_diag hbc hcb]
  simp [Q, Matrix.fromBlocks_multiply]

end SemiringBlocks

section RingBlocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {R : Type*} [Ring R]

/-- Block Schur / LDU invertibility criterion: if `X * Y` is nilpotent, then
`Matrix.fromBlocks 1 X Y 1` is a unit in `Matrix (ι ⊕ κ) (ι ⊕ κ) R`. -/
theorem isUnit_fromBlocks_one_of_isNilpotent {X : Matrix ι κ R} {Y : Matrix κ ι R}
    (hnil : IsNilpotent (X * Y)) :
    IsUnit (Matrix.fromBlocks (1 : Matrix ι ι R) X Y (1 : Matrix κ κ R)) := by
  let u : (Matrix ι ι R)ˣ := hnil.isUnit_one_sub.unit
  have hu : (u : Matrix ι ι R) = 1 - X * Y := hnil.isUnit_one_sub.unit_spec
  let U₁ : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    { val := Matrix.fromBlocks 1 X 0 1
      inv := Matrix.fromBlocks 1 (-X) 0 1
      val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  let D₁ : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    { val := Matrix.fromBlocks (u : Matrix ι ι R) 0 0 1
      inv := Matrix.fromBlocks (↑u⁻¹ : Matrix ι ι R) 0 0 1
      val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  let L₁ : (Matrix (ι ⊕ κ) (ι ⊕ κ) R)ˣ :=
    { val := Matrix.fromBlocks 1 0 Y 1
      inv := Matrix.fromBlocks 1 0 (-Y) 1
      val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  have hfac : Matrix.fromBlocks (1 : Matrix ι ι R) X Y (1 : Matrix κ κ R) =
      (U₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) R) * (D₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) R) *
        (L₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) R) := by
    simp [U₁, D₁, L₁, hu, Matrix.fromBlocks_multiply]
  rw [hfac]
  exact (U₁.isUnit.mul D₁.isUnit).mul L₁.isUnit

end RingBlocks

section StarRingBlocks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {R : Type*} [Ring R] [StarRing R]

/-- A block-diagonal matrix `Matrix.fromBlocks A 0 0 D` is `⋆`-DMP if and only if both diagonal
blocks `A` and `D` are `⋆`-DMP. -/
@[simp, grind =]
theorem isStarDMP_fromBlocks_diag_iff (A : Matrix ι ι R) (D : Matrix κ κ R) :
    StarRing.IsStarDMP (Matrix.fromBlocks A (0 : Matrix ι κ R) (0 : Matrix κ ι R) D) ↔
      StarRing.IsStarDMP A ∧ StarRing.IsStarDMP D := by
  rw [StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    StarRing.isStarDMP_iff_isDrazinInvertible_and_isSelfAdjoint,
    isDrazinInvertible_fromBlocks_diag_iff]
  refine ⟨fun ⟨⟨ha, hd⟩, hsa⟩ ↦ ?_, fun ⟨⟨ha, hsaA⟩, ⟨hd, hsaD⟩⟩ ↦ ⟨⟨ha, hd⟩, ?_⟩⟩
  · rw [drazinInverse_fromBlocks_diag ha hd, isSelfAdjoint_iff] at hsa
    change Matrix.conjTranspose (Matrix.fromBlocks A 0 0 D *
      Matrix.fromBlocks (drazinInverse A) 0 0 (drazinInverse D)) = _ at hsa
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_inj] at hsa
    exact ⟨⟨ha, isSelfAdjoint_iff.mpr hsa.1⟩, ⟨hd, isSelfAdjoint_iff.mpr hsa.2.2.2⟩⟩
  · rw [drazinInverse_fromBlocks_diag ha hd, isSelfAdjoint_iff]
    change Matrix.conjTranspose (Matrix.fromBlocks A 0 0 D *
      Matrix.fromBlocks (drazinInverse A) 0 0 (drazinInverse D)) = _
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
    rw [show Matrix.conjTranspose (A * drazinInverse A) = A * drazinInverse A from hsaA.star_eq,
      show Matrix.conjTranspose (D * drazinInverse D) = D * drazinInverse D from hsaD.star_eq]

/-- If `B * C` and `C * B` are `⋆`-DMP, then the off-diagonal block matrix
`Matrix.fromBlocks 0 B C 0` is `⋆`-DMP. -/
theorem isStarDMP_fromBlocks_offDiag {B : Matrix ι κ R} {C : Matrix κ ι R}
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B)) :
    StarRing.IsStarDMP (Matrix.fromBlocks (0 : Matrix ι ι R) B C (0 : Matrix κ κ R)) := by
  set Q : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks 0 B C 0
  have hQ2 : Q ^ 2 = Matrix.fromBlocks (B * C) 0 0 (C * B) := by
    simp [Q, sq, Matrix.fromBlocks_multiply]
  refine (StarRing.isStarDMP_pow_iff (k := 2) (by omega)).mp ?_
  rw [hQ2]
  exact (isStarDMP_fromBlocks_diag_iff (B * C) (C * B)).mpr ⟨hbc, hcb⟩

/-- If `B * C` and `C * B` are `⋆`-DMP in `Matrix (Fin n) (Fin n) ℂ`, then the `2n × 2n`
off-diagonal complex block matrix `blockMatrix2n 0 B C 0` is `⋆`-DMP. -/
theorem isStarDMP_blockMatrix2n_offDiag {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℂ}
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B)) :
    StarRing.IsStarDMP (blockMatrix2n 0 B C 0) :=
  (isStarDMP_blockMatrix2n_iff 0 B C 0).mpr (isStarDMP_fromBlocks_offDiag hbc hcb)

/-- Unitary block-swap identities: `U = Matrix.fromBlocks 0 1 1 0` is unitary (`U * star U = 1`
and `star U * U = 1`) and conjugates `Matrix.fromBlocks D C B A` to
`Matrix.fromBlocks A B C D`. -/
theorem unitary_fromBlocks_swap (A B C D : Matrix ι ι R) :
    let U : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 1 1 0
    U * star U = 1 ∧ star U * U = 1 ∧
      U * Matrix.fromBlocks D C B A * star U = Matrix.fromBlocks A B C D := by
  intro U
  have hstar : star U = U := by
    change Matrix.conjTranspose U = U
    simp [U, Matrix.fromBlocks_conjTranspose]
  rw [hstar]
  refine ⟨?_, ?_, ?_⟩ <;> simp [U, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

end StarRingBlocks

end BlockDiagOffDiagAndSchurHelpers

section IntertwiningAndPerturbation

/-- Drazin intertwining law: in any monoid with zero, if `a` and `d` are Drazin invertible and
`a * b = b * d`, then `drazinInverse a * b = b * drazinInverse d`. -/
theorem drazinInverse_mul_intertwine {S : Type*} [MonoidWithZero S] {a b d : S}
    (ha : IsDrazinInvertible a) (hd : IsDrazinInvertible d) (hab : a * b = b * d) :
    drazinInverse a * b = b * drazinInverse d := by
  have hpow : ∀ n : ℕ, a ^ n * b = b * d ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' a n, mul_assoc, ih, ← mul_assoc, hab, mul_assoc, ← pow_succ' d n]
  set k := max (drazinIndex a) (drazinIndex d)
  have hx : IsDrazinInverseOf a (drazinInverse a) k :=
    ha.isDrazinInverseOf_drazinInverse.mono (le_max_left _ _)
  have hy : IsDrazinInverseOf d (drazinInverse d) k :=
    hd.isDrazinInverseOf_drazinInverse.mono (le_max_right _ _)
  calc drazinInverse a * b
      = drazinInverse a ^ (k + 1) * (a ^ k * b) := by
        rw [← mul_assoc, ← eq_pow_succ_mul_pow_of_commute_of_mul_self hx.commute hx.mul_self k]
    _ = drazinInverse a ^ (k + 1) * (b * (d ^ (k + (k + 1)) * drazinInverse d ^ (k + 1))) := by
        rw [hpow k, ← hy.pow_add_mul_pow_eq (k + 1)]
    _ = (drazinInverse a ^ (k + 1) * a ^ (k + (k + 1))) * b * drazinInverse d ^ (k + 1) := by
        rw [← mul_assoc b, ← hpow (k + (k + 1))]; simp only [mul_assoc]
    _ = b * (d ^ k * drazinInverse d ^ (k + 1)) := by
        rw [hx.pow_mul_pow_add_eq (k + 1), hpow k, mul_assoc]
    _ = b * drazinInverse d := by
        rw [← eq_pow_mul_pow_succ_of_commute_of_mul_self hy.commute hy.mul_self k]

private lemma isNilpotent_offDiag_drazin_of_intertwine_nilpotent {S : Type*} [Ring S]
    {a b c d : S} (ha : IsDrazinInvertible a) (hd : IsDrazinInvertible d)
    (hbc : IsDrazinInvertible (b * c)) (hcb : IsDrazinInvertible (c * b))
    (hab : a * b = b * d) (hdc : d * c = c * a)
    (hnil : IsNilpotent (drazinInverse a * b * drazinInverse d * c)) :
    IsNilpotent (b * drazinInverse (c * b) * d * c * drazinInverse (b * c) * a) := by
  have hdab : drazinInverse a * b = b * drazinInverse d := drazinInverse_mul_intertwine ha hd hab
  have hcline : drazinInverse (b * c) * b = b * drazinInverse (c * b) :=
    drazinInverse_mul_intertwine hbc hcb (mul_assoc b c b)
  have hc_a_bc : Commute a (b * c) := by
    change a * (b * c) = (b * c) * a
    rw [← mul_assoc a b c, hab, mul_assoc b d c, hdc, ← mul_assoc b c a]
  have hc_da_bc : Commute (drazinInverse a) (b * c) := ha.commute_drazinInverse_of_commute hc_a_bc
  have hc_dbc_a : Commute (drazinInverse (b * c)) a :=
    hbc.commute_drazinInverse_of_commute hc_a_bc.symm
  have hc_dbc_da : Commute (drazinInverse (b * c)) (drazinInverse a) :=
    hbc.commute_drazinInverse_of_commute hc_da_bc.symm
  have hN_eq : drazinInverse a * b * drazinInverse d * c = drazinInverse a ^ 2 * (b * c) := by
    rw [mul_assoc (drazinInverse a) b (drazinInverse d), ← hdab, sq]; simp only [mul_assoc]
  have hX_eq : b * drazinInverse (c * b) * d * c * drazinInverse (b * c) * a =
      drazinInverse (b * c) * a ^ 2 := by
    calc b * drazinInverse (c * b) * d * c * drazinInverse (b * c) * a
        = drazinInverse (b * c) * (b * c) * (a * drazinInverse (b * c)) * a := by
          rw [← hcline, mul_assoc _ d c, hdc]; simp only [mul_assoc]
      _ = (drazinInverse (b * c) * (b * c) * drazinInverse (b * c)) * (a * a) := by
          rw [hc_dbc_a.symm.eq]; simp only [mul_assoc]
      _ = drazinInverse (b * c) * a ^ 2 := by rw [drazinInverse_mul_self, sq]
  rw [hX_eq]
  rw [hN_eq] at hnil
  set e := (a * drazinInverse a) * ((b * c) * drazinInverse (b * c))
  have he_idem : IsIdempotentElem e := by
    have he1 : IsIdempotentElem (a * drazinInverse a) :=
      isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)
    have he2 : IsIdempotentElem ((b * c) * drazinInverse (b * c)) :=
      isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self (b * c))
    have hc_e12 : Commute (a * drazinInverse a) ((b * c) * drazinInverse (b * c)) :=
      (hc_a_bc.mul_right hc_dbc_a.symm).mul_left (hc_da_bc.mul_right hc_dbc_da.symm)
    rw [IsIdempotentElem]
    calc e * e
        = (a * drazinInverse a) * (((b * c) * drazinInverse (b * c)) * (a * drazinInverse a)) *
            ((b * c) * drazinInverse (b * c)) := by simp only [e, mul_assoc]
      _ = ((a * drazinInverse a) * (a * drazinInverse a)) *
            (((b * c) * drazinInverse (b * c)) * ((b * c) * drazinInverse (b * c))) := by
          rw [hc_e12.symm.eq]; simp only [mul_assoc]
      _ = e := by rw [he1.eq, he2.eq]
  have hXN : (drazinInverse (b * c) * a ^ 2) * (drazinInverse a ^ 2 * (b * c)) = e := by
    calc (drazinInverse (b * c) * a ^ 2) * (drazinInverse a ^ 2 * (b * c))
        = drazinInverse (b * c) * (a ^ 2 * drazinInverse a ^ 2) * (b * c) := by
          simp only [mul_assoc]
      _ = (a ^ 2 * drazinInverse a ^ 2) * (drazinInverse (b * c) * (b * c)) := by
          rw [((hc_dbc_a.pow_right 2).mul_right (hc_dbc_da.pow_right 2)).eq, mul_assoc]
      _ = e := by
          rw [pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
              (drazinInverse_mul_self a) (by omega),
            (commute_drazinInverse (b * c)).symm.eq]
  have hc_XN : Commute (drazinInverse (b * c) * a ^ 2) (drazinInverse a ^ 2 * (b * c)) :=
    (hc_dbc_da.pow_right 2 |>.mul_right (commute_drazinInverse (b * c)).symm).mul_left
      (((commute_drazinInverse a).pow_pow 2 2).mul_right (hc_a_bc.pow_left 2))
  obtain ⟨k, hk⟩ := hnil
  have he_pow : e ^ (k + 1) = 0 := by
    rw [← hXN, hc_XN.mul_pow, pow_succ (drazinInverse a ^ 2 * (b * c)) k, hk, zero_mul, mul_zero]
  have he_zero : e = 0 := by
    simpa only [he_idem.pow_succ_eq k] using he_pow
  have h_orth : drazinInverse (b * c) * (a * drazinInverse a) = 0 := by
    have h1 : (a * drazinInverse a) * drazinInverse (b * c) = 0 := by
      calc (a * drazinInverse a) * drazinInverse (b * c)
          = (a * drazinInverse a) *
              (((b * c) * drazinInverse (b * c)) * drazinInverse (b * c)) := by
            rw [(commute_drazinInverse (b * c)).eq, drazinInverse_mul_self]
        _ = e * drazinInverse (b * c) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [he_zero, zero_mul]
    exact (hc_dbc_a.mul_right hc_dbc_da).eq.trans h1
  set r := posDrazinIndex a
  have hr1 : 1 ≤ r := ha.one_le_posDrazinIndex
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr1)
  have har : a ^ r = (a * drazinInverse a) * a ^ r := by
    calc a ^ r = a ^ r * (drazinInverse a * a) := by
          rw [← mul_assoc, ha.isDrazinInverseOf_posDrazinIndex.pow_mul_self]
      _ = (a * drazinInverse a) * a ^ r := by
          rw [(commute_drazinInverse a).symm.eq,
            (((Commute.refl a).mul_right (commute_drazinInverse a)).pow_left r).eq]
  refine ⟨r, ?_⟩
  calc (drazinInverse (b * c) * a ^ 2) ^ r
      = (drazinInverse (b * c) ^ t * drazinInverse (b * c)) *
          ((a * drazinInverse a) * a ^ r * a ^ r) := by
        rw [(hc_dbc_a.pow_right 2).mul_pow r, ← pow_mul a 2 r, two_mul, pow_add a r r,
          ht, pow_succ (drazinInverse (b * c)) t, ← ht]
        conv_lhs => enter [2, 1]; rw [har]
    _ = drazinInverse (b * c) ^ t * (drazinInverse (b * c) * (a * drazinInverse a)) *
          (a ^ r * a ^ r) := by simp only [mul_assoc]
    _ = 0 := by rw [h_orth, mul_zero, zero_mul]

private lemma one_add_fromBlocks_offDiag {α : Type*} [DecidableEq α] {S : Type*}
    [AddZeroClass S] [One S] (X Y : Matrix α α S) :
    1 + Matrix.fromBlocks (0 : Matrix α α S) X Y 0 = Matrix.fromBlocks 1 X Y 1 := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

section RingDualPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]

/-- If `A, D, B * C, C * B` are Drazin invertible with `A * B = B * D`, `D * C = C * A`, and
`drazinInverse A * B * drazinInverse D * C` nilpotent, then
`1 + drazinInverse (Matrix.fromBlocks 0 B C 0) * Matrix.fromBlocks A 0 0 D` is a unit. -/
theorem isUnit_one_add_drazinInverse_offDiag_mul_diag {A B C D : Matrix ι ι R}
    (ha : IsDrazinInvertible A) (hd : IsDrazinInvertible D)
    (hbc : IsDrazinInvertible (B * C)) (hcb : IsDrazinInvertible (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (drazinInverse A * B * drazinInverse D * C)) :
    IsUnit (1 + drazinInverse (Matrix.fromBlocks (0 : Matrix ι ι R) B C 0) *
      Matrix.fromBlocks A 0 0 D) := by
  have hnil' := isNilpotent_offDiag_drazin_of_intertwine_nilpotent ha hd hbc hcb hab hdc hnil
  have heq : 1 + drazinInverse (Matrix.fromBlocks (0 : Matrix ι ι R) B C 0) *
      Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks 1 (B * drazinInverse (C * B) * D) (C * drazinInverse (B * C) * A) 1 := by
    rw [drazinInverse_fromBlocks_offDiag hbc hcb]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      one_add_fromBlocks_offDiag]
  rw [heq]
  exact isUnit_fromBlocks_one_of_isNilpotent (by simpa only [mul_assoc] using hnil')

end RingDualPerturbation

section StarRingPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [StarRing R]

/-- If `A, D, B * C, C * B` are `⋆`-DMP, `A * B = B * D`, `D * C = C * A`, and
`drazinInverse A * B * drazinInverse D * C` is nilpotent, then `Matrix.fromBlocks A B C D` is
`⋆`-DMP. -/
theorem isStarDMP_fromBlocks_of_intertwine_nilpotent {A B C D : Matrix ι ι R}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (drazinInverse A * B * drazinInverse D * C)) :
    StarRing.IsStarDMP (Matrix.fromBlocks A B C D) := by
  set P : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks A 0 0 D
  set Q : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 B C 0
  have hP : StarRing.IsStarDMP P := (isStarDMP_fromBlocks_diag_iff A D).mpr ⟨ha, hd⟩
  have hQ : StarRing.IsStarDMP Q := isStarDMP_fromBlocks_offDiag hbc hcb
  have hPQ : Commute P Q := by
    change P * Q = Q * P
    simp [P, Q, Matrix.fromBlocks_multiply, hab, hdc]
  have h1 : 1 + drazinInverse P * Q =
      Matrix.fromBlocks 1 (drazinInverse A * B) (drazinInverse D * C) 1 := by
    rw [drazinInverse_fromBlocks_diag ha.isDrazinInvertible hd.isDrazinInvertible]
    simp only [Q, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      one_add_fromBlocks_offDiag]
  have hu : IsUnit (1 + drazinInverse P * Q) := by
    rw [h1]
    exact isUnit_fromBlocks_one_of_isNilpotent (by simpa only [mul_assoc] using hnil)
  have hsum : P + Q = Matrix.fromBlocks A B C D := by simp [P, Q, Matrix.fromBlocks_add]
  rw [← hsum]
  exact (StarRing.isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute hP hQ hPQ).mpr
    hu.isStarDMP

/-- Complex `2n × 2n` block-matrix criterion: if `A, D, B * C, C * B` are `⋆`-DMP, `A * B = B * D`,
`D * C = C * A`, and `drazinInverse A * B * drazinInverse D * C` is nilpotent, then
`blockMatrix2n A B C D` is `⋆`-DMP. -/
theorem isStarDMP_blockMatrix2n_of_intertwine_nilpotent {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (drazinInverse A * B * drazinInverse D * C)) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) :=
  (isStarDMP_blockMatrix2n_iff A B C D).mpr
    (isStarDMP_fromBlocks_of_intertwine_nilpotent ha hd hbc hcb hab hdc hnil)

/-- Symmetric block-swap criterion: if `A, D, B * C, C * B` are `⋆`-DMP, `A * B = B * D`,
`D * C = C * A`, and `drazinInverse D * C * drazinInverse A * B` is nilpotent, then
`Matrix.fromBlocks A B C D` is `⋆`-DMP. -/
theorem isStarDMP_fromBlocks_of_intertwine_nilpotent_symm {A B C D : Matrix ι ι R}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (drazinInverse D * C * drazinInverse A * B)) :
    StarRing.IsStarDMP (Matrix.fromBlocks A B C D) := by
  obtain ⟨hu₁, hu₂, hconj⟩ := unitary_fromBlocks_swap A B C D
  rw [← hconj]
  exact (StarRing.isStarDMP_unitary_conj_iff hu₁ hu₂).mpr
    (isStarDMP_fromBlocks_of_intertwine_nilpotent hd ha hcb hbc hdc hab hnil)

/-- Symmetric `2n × 2n` complex block-matrix criterion when
`drazinInverse D * C * drazinInverse A * B` is nilpotent. -/
theorem isStarDMP_blockMatrix2n_of_intertwine_nilpotent_symm {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (drazinInverse D * C * drazinInverse A * B)) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) :=
  (isStarDMP_blockMatrix2n_iff A B C D).mpr
    (isStarDMP_fromBlocks_of_intertwine_nilpotent_symm ha hd hbc hcb hab hdc hnil)

/-- Dual perturbation `⋆`-DMP criterion via `1 + drazinInverse Q * P`: if `A, D, B * C, C * B` are
`⋆`-DMP, `A * B = B * D`, `D * C = C * A`, and
`B * drazinInverse (C * B) * D * C * drazinInverse (B * C) * A` is nilpotent, then
`Matrix.fromBlocks A B C D` is `⋆`-DMP. -/
theorem isStarDMP_fromBlocks_of_nilpotent_offDiag_drazin {A B C D : Matrix ι ι R}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (B * drazinInverse (C * B) * D * C * drazinInverse (B * C) * A)) :
    StarRing.IsStarDMP (Matrix.fromBlocks A B C D) := by
  set P : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks A 0 0 D
  set Q : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 B C 0
  have hP : StarRing.IsStarDMP P := (isStarDMP_fromBlocks_diag_iff A D).mpr ⟨ha, hd⟩
  have hQ : StarRing.IsStarDMP Q := isStarDMP_fromBlocks_offDiag hbc hcb
  have hQP : Commute Q P := by
    change Q * P = P * Q
    simp [P, Q, Matrix.fromBlocks_multiply, hab, hdc]
  have h1 : 1 + drazinInverse Q * P =
      Matrix.fromBlocks 1 (B * drazinInverse (C * B) * D) (C * drazinInverse (B * C) * A) 1 := by
    rw [drazinInverse_fromBlocks_offDiag hbc.isDrazinInvertible hcb.isDrazinInvertible]
    simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      one_add_fromBlocks_offDiag]
  have hu : IsUnit (1 + drazinInverse Q * P) := by
    rw [h1]
    exact isUnit_fromBlocks_one_of_isNilpotent (by simpa only [mul_assoc] using hnil)
  have hsum : Q + P = Matrix.fromBlocks A B C D := by simp [P, Q, Matrix.fromBlocks_add]
  rw [← hsum]
  exact (StarRing.isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute hQ hP hQP).mpr
    hu.isStarDMP

/-- Dual perturbation `2n × 2n` complex block-matrix criterion via `1 + drazinInverse Q * P`. -/
theorem isStarDMP_blockMatrix2n_of_nilpotent_offDiag_drazin {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : StarRing.IsStarDMP (B * C)) (hcb : StarRing.IsStarDMP (C * B))
    (hab : A * B = B * D) (hdc : D * C = C * A)
    (hnil : IsNilpotent (B * drazinInverse (C * B) * D * C * drazinInverse (B * C) * A)) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) :=
  (isStarDMP_blockMatrix2n_iff A B C D).mpr
    (isStarDMP_fromBlocks_of_nilpotent_offDiag_drazin ha hd hbc hcb hab hdc hnil)

end StarRingPerturbation

end IntertwiningAndPerturbation

section OrthogonalOffDiagAndTriangularSplitting

private lemma fromBlocks_upper_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]
    (A B D : Matrix ι ι R) {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.fromBlocks A B 0 D) ^ m =
      Matrix.fromBlocks (A ^ m)
        (∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * B * D ^ (m - i)) 0 (D ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction k with
  | zero =>
    rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, pow_one]
  | succ n ih =>
    have hSd : A ^ (n + 1) * B +
        (∑ i ∈ Finset.Icc 1 (n + 1), A ^ (i - 1) * B * D ^ (n + 1 - i)) * D =
        ∑ i ∈ Finset.Icc 1 (n + 2), A ^ (i - 1) * B * D ^ (n + 2 - i) := by
      have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show n + 2 - 1 = n + 1 by omega, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp hi).2
      rw [mul_assoc (A ^ (i - 1) * B), ← pow_succ, show n + 1 - i + 1 = n + 2 - i by omega]
    rw [pow_succ _ (n + 1), ih (Nat.succ_pos n), Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← pow_succ, hSd]

private lemma pow_mul_drazinSpectralIdempotent_eq_zero {S : Type*} [Ring S] {x : S}
    (hx : IsDrazinInvertible x) {k : ℕ} (hk : posDrazinIndex x ≤ k) :
    x ^ k * drazinSpectralIdempotent x = 0 := by
  have hd : IsDrazinInverseOf x (drazinInverse x) k :=
    hx.isDrazinInverseOf_posDrazinIndex.mono hk
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse x).eq,
    ← mul_assoc (x ^ k), hd.pow_mul_self, sub_self]

private lemma posDrazinIndex_pow_eq_one_of_le {S : Type*} [MonoidWithZero S] {x : S}
    (hx : IsDrazinInvertible x) {m : ℕ} (hm : posDrazinIndex x ≤ m) :
    posDrazinIndex (x ^ m) = 1 := by
  have hm1 : 1 ≤ m := le_trans hx.one_le_posDrazinIndex hm
  have hd : IsDrazinInverseOf x (drazinInverse x) m :=
    hx.isDrazinInverseOf_posDrazinIndex.mono hm
  have hd_pow : IsDrazinInverseOf (x ^ m) (drazinInverse x ^ m) 1 :=
    ⟨hd.commute.pow_pow m m, (hd.pow m).mul_self, by
      rw [pow_one, pow_mul_pow_eq_mul_of_commute_of_mul_self hd.commute hd.mul_self hm1,
        hd.commute.eq, mul_assoc, ← pow_succ', hd.mul_pow_succ_eq_pow le_rfl]⟩
  exact (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp ⟨_, hd_pow⟩).2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [StarRing R]

/-- Upper-triangular plus nilpotent lower-left splitting criterion: if `A` and `D` are `⋆`-DMP,
`B * C = 0`, `C * B = 0`, `C * A = D * C`, `max (posDrazinIndex A) (posDrazinIndex D) ≤ m`, and
the two spectral-idempotent weighted off-diagonal sums vanish, then `Matrix.fromBlocks A B C D` is
`⋆`-DMP. -/
theorem isStarDMP_fromBlocks_of_orth_and_intertwine {A B C D : Matrix ι ι R} {m : ℕ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : B * C = 0) (hcb : C * B = 0) (hca : C * A = D * C)
    (hm : max (posDrazinIndex A) (posDrazinIndex D) ≤ m)
    (hsum1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      A ^ (m - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0)
    (hsum2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (m - i)) = 0) :
    StarRing.IsStarDMP (Matrix.fromBlocks A B C D) := by
  have hmA : posDrazinIndex A ≤ m := le_trans (le_max_left _ _) hm
  have hmD : posDrazinIndex D ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := le_trans ha.isDrazinInvertible.one_le_posDrazinIndex hmA
  set Q : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks A B 0 D
  set Bm : Matrix ι ι R := ∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * B * D ^ (m - i)
  have hQm : Q ^ m = Matrix.fromBlocks (A ^ m) Bm 0 (D ^ m) := fromBlocks_upper_pow_eq A B D hm1
  have hBm_symm : Bm = ∑ i ∈ Finset.Icc 1 m, A ^ (m - i) * B * D ^ (i - 1) :=
    peirce_upper_offDiag_sum_symm A B D m
  have hBm_D : Bm * drazinSpectralIdempotent D = 0 := by
    rw [hBm_symm, Finset.sum_mul, ← hsum1]; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmD) fun i hi hni ↦ ?_
    have hiD : posDrazinIndex D ≤ i - 1 := by
      rw [Finset.mem_Icc] at hi hni; omega
    rw [mul_assoc (A ^ (m - i) * B), pow_mul_drazinSpectralIdempotent_eq_zero hd.isDrazinInvertible
      hiD, mul_zero]
  have hA_Bm : drazinSpectralIdempotent A * Bm = 0 := by
    have hmul : drazinSpectralIdempotent A * Bm =
        ∑ i ∈ Finset.Icc 1 m, A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (m - i) := by
      simp only [Bm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc,
        ((commute_drazinSpectralIdempotent A).pow_left (i - 1)).symm.eq]
    rw [hmul, ← hsum2]; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmA) fun i hi hni ↦ ?_
    have hiA : posDrazinIndex A ≤ i - 1 := by
      rw [Finset.mem_Icc] at hi hni; omega
    rw [pow_mul_drazinSpectralIdempotent_eq_zero ha.isDrazinInvertible hiA, zero_mul, zero_mul]
  have hQm_dmp : StarRing.IsStarDMP (Q ^ m) := by
    rw [hQm]
    refine ((isStarDMP_fromBlocks_upper_iff (A ^ m) Bm (D ^ m)).mpr
      ⟨(StarRing.isStarDMP_pow_iff hm1).mpr ha, (StarRing.isStarDMP_pow_iff hm1).mpr hd, ?_, ?_⟩).1
    · rw [posDrazinIndex_pow_eq_one_of_le hd.isDrazinInvertible hmD,
        show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      simp only [Nat.sub_self, pow_zero, pow_one, mul_one, drazinSpectralIdempotent_pow hm1]
      rw [mul_assoc, hBm_D, mul_zero]
    · rw [posDrazinIndex_pow_eq_one_of_le ha.isDrazinInvertible hmA,
        show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
      simp only [Nat.sub_self, pow_zero, pow_one, one_mul, drazinSpectralIdempotent_pow hm1]
      rw [hA_Bm, zero_mul]
  have hQ_dmp : StarRing.IsStarDMP Q := (StarRing.isStarDMP_pow_iff hm1).mp hQm_dmp
  set P : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 0 C 0
  have hP_nil : IsNilpotent P := ⟨2, by simp [P, sq, Matrix.fromBlocks_multiply]⟩
  have hPQ : Commute P Q := by
    change P * Q = Q * P
    simp [P, Q, Matrix.fromBlocks_multiply, hbc, hcb, hca]
  have h1 : 1 + drazinInverse P * Q = 1 := by
    rw [drazinInverse_of_isNilpotent hP_nil, zero_mul, add_zero]
  have hsum : P + Q = Matrix.fromBlocks A B C D := by simp [P, Q, Matrix.fromBlocks_add]
  rw [← hsum]
  refine (StarRing.isStarDMP_add_iff_one_add_drazinInverse_mul_of_commute
    hP_nil.isStarDMP hQ_dmp hPQ).mpr ?_
  rw [h1]
  exact StarRing.IsStarDMP.one

/-- Complex `2n × 2n` block-matrix version of `isStarDMP_fromBlocks_of_orth_and_intertwine`. -/
theorem isStarDMP_blockMatrix2n_of_orth_and_intertwine {n m : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : B * C = 0) (hcb : C * B = 0) (hca : C * A = D * C)
    (hm : max (posDrazinIndex A) (posDrazinIndex D) ≤ m)
    (hsum1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      A ^ (m - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0)
    (hsum2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (m - i)) = 0) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) :=
  (isStarDMP_blockMatrix2n_iff A B C D).mpr
    (isStarDMP_fromBlocks_of_orth_and_intertwine ha hd hbc hcb hca hm hsum1 hsum2)

/-- Lower-triangular plus nilpotent upper-right splitting criterion: if `A` and `D` are `⋆`-DMP,
`B * C = 0`, `C * B = 0`, `A * B = B * D`, `max (posDrazinIndex A) (posDrazinIndex D) ≤ m`, and
the two swapped spectral-idempotent weighted off-diagonal sums vanish, then
`Matrix.fromBlocks A B C D` is `⋆`-DMP. -/
theorem isStarDMP_fromBlocks_of_orth_and_intertwine_symm {A B C D : Matrix ι ι R} {m : ℕ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : B * C = 0) (hcb : C * B = 0) (hab : A * B = B * D)
    (hm : max (posDrazinIndex A) (posDrazinIndex D) ≤ m)
    (hsum1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      D ^ (m - i) * C * A ^ (i - 1) * drazinSpectralIdempotent A) = 0)
    (hsum2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      D ^ (i - 1) * drazinSpectralIdempotent D * C * A ^ (m - i)) = 0) :
    StarRing.IsStarDMP (Matrix.fromBlocks A B C D) := by
  obtain ⟨hu₁, hu₂, hconj⟩ := unitary_fromBlocks_swap A B C D
  rw [← hconj]
  exact (StarRing.isStarDMP_unitary_conj_iff hu₁ hu₂).mpr
    (isStarDMP_fromBlocks_of_orth_and_intertwine hd ha hcb hbc hab.symm
      (max_comm (posDrazinIndex D) (posDrazinIndex A) ▸ hm) hsum1 hsum2)

/-- Complex `2n × 2n` block-matrix version of
`isStarDMP_fromBlocks_of_orth_and_intertwine_symm`. -/
theorem isStarDMP_blockMatrix2n_of_orth_and_intertwine_symm {n m : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (ha : StarRing.IsStarDMP A) (hd : StarRing.IsStarDMP D)
    (hbc : B * C = 0) (hcb : C * B = 0) (hab : A * B = B * D)
    (hm : max (posDrazinIndex A) (posDrazinIndex D) ≤ m)
    (hsum1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      D ^ (m - i) * C * A ^ (i - 1) * drazinSpectralIdempotent A) = 0)
    (hsum2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      D ^ (i - 1) * drazinSpectralIdempotent D * C * A ^ (m - i)) = 0) :
    StarRing.IsStarDMP (blockMatrix2n A B C D) :=
  (isStarDMP_blockMatrix2n_iff A B C D).mpr
    (isStarDMP_fromBlocks_of_orth_and_intertwine_symm ha hd hbc hcb hab hm hsum1 hsum2)

end OrthogonalOffDiagAndTriangularSplitting

section ComplexBlockMatrixWitnesses

/-- Concrete non-degenerate `4 × 4` complex block-matrix witness (`n = 2`) with all four `2 × 2`
blocks nonzero (`A = D = !![0, 1; 0, 0]`, `B = C = 1`), positive Drazin index `2`, `¬ IsEP A`,
satisfying every intertwining, adjoint intertwining, and nilpotency hypothesis simultaneously and
yielding `StarRing.IsStarDMP (blockMatrix2n A B C D)`. -/
theorem thm42_blockMatrix2n_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ B * C ≠ 0 ∧ C * B ≠ 0 ∧
      StarRing.IsStarDMP A ∧ StarRing.IsStarDMP D ∧
      StarRing.IsStarDMP (B * C) ∧ StarRing.IsStarDMP (C * B) ∧
      posDrazinIndex A = 2 ∧ ¬ StarRing.IsEP A ∧
      A * B = B * D ∧ D * C = C * A ∧
      star A * B = B * star D ∧ star D * C = C * star A ∧ star B * A = D * star B ∧
      IsNilpotent (drazinInverse A * B * drazinInverse D * C) ∧
      IsUnit (1 + drazinInverse (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) B C 0) *
        Matrix.fromBlocks A 0 0 D) ∧
      StarRing.IsStarDMP (blockMatrix2n A B C D) := by
  intro A B C D
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    simpa using congrFun (congrFun h 0) 0
  have hA_sq : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_nil : IsNilpotent A := ⟨2, hA_sq⟩
  have hA_dmp : StarRing.IsStarDMP A := hA_nil.isStarDMP
  have hnot_ep : ¬ StarRing.IsEP A := fun hep ↦ by
    have hinner : A * drazinInverse A * A = A :=
      isInnerInverse_iff.mp hep.isGroupInvertible.isInnerInverse_drazinInverse
    rw [drazinInverse_of_isNilpotent hA_nil, mul_zero, zero_mul] at hinner
    exact hA_ne hinner.symm
  have hindA : posDrazinIndex A = 2 := by
    refine le_antisymm
      ((IsDrazinInverseOf.zero_of_pow_eq_zero hA_sq).posDrazinIndex_le (by omega)) ?_
    have h1 : 1 ≤ posDrazinIndex A := hA_dmp.isDrazinInvertible.one_le_posDrazinIndex
    by_contra! hlt
    have heq1 : posDrazinIndex A = 1 := by omega
    exact hnot_ep (StarRing.isEP_iff_isStarDMP_and_isGroupInvertible.mpr
      ⟨hA_dmp, isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr
        ⟨hA_dmp.isDrazinInvertible, heq1⟩⟩)
  have h1_dmp : StarRing.IsStarDMP (1 : Matrix (Fin 2) (Fin 2) ℂ) := StarRing.IsStarDMP.one
  have hab : A * B = B * D := by simp [B, D, A]
  have hdc : D * C = C * A := by simp [C, D, A]
  have hnil : IsNilpotent (drazinInverse A * B * drazinInverse D * C) := by
    rw [drazinInverse_of_isNilpotent hA_nil, zero_mul, zero_mul, zero_mul]
    exact IsNilpotent.zero
  refine ⟨hA_ne, h1_ne, h1_ne, hA_ne, by simp [B, C], by simp [B, C],
    hA_dmp, hA_dmp, by simpa [B, C] using h1_dmp, by simpa [B, C] using h1_dmp,
    hindA, hnot_ep, hab, hdc, by simp [A, B, D], by simp [A, C, D], by simp [A, B, D], hnil,
    isUnit_one_add_drazinInverse_offDiag_mul_diag hA_dmp.isDrazinInvertible
      hA_dmp.isDrazinInvertible (by simpa [B, C] using isDrazinInvertible_one)
      (by simpa [B, C] using isDrazinInvertible_one) hab hdc hnil,
    isStarDMP_blockMatrix2n_of_intertwine_nilpotent hA_dmp hA_dmp
      (by simpa [B, C] using h1_dmp) (by simpa [B, C] using h1_dmp) hab hdc hnil⟩

/-- Concrete non-degenerate `4 × 4` complex block-matrix witness (`n = 2`) with all four `2 × 2`
blocks nonzero (`A = D = 1`, `B = C = !![0, 1; 0, 0]`) satisfying all orthogonality, intertwining,
adjoint intertwining, and spectral-sum hypotheses simultaneously at `m = 1` and yielding
`StarRing.IsStarDMP (blockMatrix2n A B C D)`. -/
theorem thm46_blockMatrix2n_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℂ := 1
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
      StarRing.IsStarDMP A ∧ StarRing.IsStarDMP D ∧
      B * C = 0 ∧ C * B = 0 ∧ C * A = D * C ∧ A * B = B * D ∧
      A * star C = star C * D ∧ star B * A = D * star B ∧
      max (posDrazinIndex A) (posDrazinIndex D) ≤ 1 ∧
      (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
        A ^ (1 - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0 ∧
      (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
        A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (1 - i)) = 0 ∧
      StarRing.IsStarDMP (blockMatrix2n A B C D) := by
  intro A B C D
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by simp
  have hB_ne : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 0) 1
  have hBC : B * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hind1 : posDrazinIndex (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp isGroupInvertible_one).2
  have hmax : max (posDrazinIndex A) (posDrazinIndex D) ≤ 1 := by simp [A, D, hind1]
  have hs1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      A ^ (1 - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0 := by
    simp [D, drazinSpectralIdempotent_one]
  have hs2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (1 - i)) = 0 := by
    simp [A, drazinSpectralIdempotent_one]
  exact ⟨h1_ne, hB_ne, hB_ne, h1_ne, StarRing.IsStarDMP.one, StarRing.IsStarDMP.one,
    hBC, hBC, by simp [A, C, D], by simp [A, B, D], by simp [A, C, D], by simp [A, B, D],
    hmax, hs1, hs2,
    isStarDMP_blockMatrix2n_of_orth_and_intertwine StarRing.IsStarDMP.one StarRing.IsStarDMP.one
      hBC hBC (by simp [A, C, D]) hmax hs1 hs2⟩

/-- Concrete singular `6 × 6` complex block-matrix witness (`n = 3`, `m = 2`) where all four `3 × 3`
blocks are nonzero (`A = D = diag(1, 0, 0)`, `B = C = E_{2, 3}`), neither `A` nor `D` is a unit,
and all orthogonality, intertwining, adjoint intertwining, and spectral-sum hypotheses hold
simultaneously to yield `StarRing.IsStarDMP (blockMatrix2n A B C D)`. -/
theorem thm46_blockMatrix2n_singular_nonvacuity_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ ¬ IsUnit A ∧ ¬ IsUnit D ∧
      StarRing.IsStarDMP A ∧ StarRing.IsStarDMP D ∧
      B * C = 0 ∧ C * B = 0 ∧ C * A = D * C ∧ A * B = B * D ∧
      A * star C = star C * D ∧ star B * A = D * star B ∧
      max (posDrazinIndex A) (posDrazinIndex D) ≤ 2 ∧
      (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
        A ^ (2 - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0 ∧
      (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
        A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (2 - i)) = 0 ∧
      StarRing.IsStarDMP (blockMatrix2n A B C D) := by
  intro A B C D
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
  have hB_ne : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 1) 2
  have hA_proj : IsStarProjection A := ⟨by
      rw [IsIdempotentElem]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three],
    isSelfAdjoint_iff.mpr <| by
      change Matrix.conjTranspose A = A
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]⟩
  have hA_nu : ¬ IsUnit A := fun ⟨u, hu⟩ ↦ by
    have hmul : A * (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by rw [← hu, Units.mul_inv]
    have h11 := congrFun (congrFun hmul 1) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_three] at h11
  have hBC : B * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hAB : A * B = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hBA : B * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hAsB : A * star B = 0 := by
    change A * Matrix.conjTranspose B = 0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hsBA : star B * A = 0 := by
    change Matrix.conjTranspose B * A = 0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hindA : posDrazinIndex A = 1 :=
    (isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mp
      hA_proj.isIdempotentElem.isGroupInvertible).2
  have hmax : max (posDrazinIndex A) (posDrazinIndex D) ≤ 2 := by
    change max (posDrazinIndex A) (posDrazinIndex A) ≤ 2; rw [hindA]; omega
  have hs1 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex D),
      A ^ (2 - i) * B * D ^ (i - 1) * drazinSpectralIdempotent D) = 0 := by
    change (∑ i ∈ Finset.Icc 1 (posDrazinIndex A), _) = 0
    rw [hindA, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, show 2 - 1 = 1 from rfl]
    simp only [Nat.sub_self, pow_one, pow_zero, mul_one]
    rw [hAB, zero_mul]
  have hs2 : (∑ i ∈ Finset.Icc 1 (posDrazinIndex A),
      A ^ (i - 1) * drazinSpectralIdempotent A * B * D ^ (2 - i)) = 0 := by
    rw [hindA, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, show 2 - 1 = 1 from rfl]
    simp only [Nat.sub_self, pow_zero, pow_one, one_mul]
    rw [mul_assoc (drazinSpectralIdempotent A) B D, show B * D = B * A from rfl, hBA, mul_zero]
  have hCA : C * A = D * C := by change B * A = A * B; rw [hBA, hAB]
  have hABD : A * B = B * D := by change A * B = B * A; rw [hAB, hBA]
  exact ⟨hA_ne, hB_ne, hB_ne, hA_ne, hA_nu, hA_nu, hA_proj.isStarDMP, hA_proj.isStarDMP,
    hBC, hBC, hCA, hABD, by change A * star B = star B * A; rw [hAsB, hsBA],
    by change star B * A = A * star B; rw [hsBA, hAsB], hmax, hs1, hs2,
    isStarDMP_blockMatrix2n_of_orth_and_intertwine hA_proj.isStarDMP hA_proj.isStarDMP
      hBC hBC hCA hmax hs1 hs2⟩

end ComplexBlockMatrixWitnesses

end Papers.arxiv_2307_09849
