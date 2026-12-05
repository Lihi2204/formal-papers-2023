module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2303_05701.Model

import Mathlib.Analysis.Matrix.Order

/-!
# Proposition 1: Quadratic and Quartic Kronecker–Hadamard SNR Reformulations

This module formalizes Proposition 1 (`\label{St_Pro}`) of Esmaeilbeig, Eamaz, Mishra, and
Soltanalian, *Quantized Phase-Shift Design of Active IRS for Integrated Sensing and
Communications* (`arXiv:2303.05701v1`), recasting:
1. the communications SNR `SNR_c` as a homogeneous Hermitian quadratic form in the augmented
   IRS response vector `barVec v = [vᵀ, 1]ᵀ`, and separately in `barVec u` and `barVec b`;
2. the radar SNR `SNR_r` as a quartic Kronecker-quadratic form `vᴴ Q(v) v`, and separately
   as quadratic forms `uᴴ Q^{(1)}(v) u` and `bᴴ Q^{(2)}(v) b`.

## Main declarations

- `barVec`, `quadForm_hadamard_vecMulVec`: augmented response vector `[vᵀ, 1]ᵀ` and Hadamard
  splitting identity for matrix quadratic forms.
- `tildeF`, `tildeG`, `hatQ`, `diagSelMat`, `alphaVec`, `tildeQ`, `tildeOmega`,
  `tildeOmega1`, `tildeOmega2`: communications vectorization and block-quadratic matrices.
- `vec_commChannelMatrix`, `snrComm_eq_quadForm`, `snrComm_eq_separated_u`,
  `snrComm_eq_separated_b`: Proposition 1 communications identities (`\eqref{eq:tran}`,
  `\eqref{St10}`, `\eqref{St11}`).
- `omegaRadar`, `QRadar`, `QRadar1`, `QRadar2`: radar Kronecker-quartic matrices.
- `snrRadar_eq_quarticForm`, `snrRadar_eq_separated_u`, `snrRadar_eq_separated_b`:
  Proposition 1 radar identities (`\eqref{St8}`, `\eqref{St9}`).
- `tildeOmega_posSemidef`, `tildeOmega_isHermitian`, `tildeQ_posSemidef`, `QRadar_posSemidef`,
  `QRadar_isHermitian`, `QRadar1_posSemidef`, `QRadar2_posSemidef`: Hermiticity and positive
  semidefiniteness of the reformulated quadratic kernels.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2303.05701v1`):
  - Proposition 1 (`ICASSP_2023.tex:175-225`), Eqs. (7)–(11).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2303_05701

/-! ### 1. Augmented Vectors and Hadamard Quadratic-Form Splitting -/

/-- Augmented vector `barVec v = [vᵀ, 1]ᵀ` on `ι ⊕ Unit`. -/
def barVec {ι : Type*} (v : ι → ℂ) : ι ⊕ Unit → ℂ :=
  Sum.elim v (fun _ ↦ 1)

theorem barVec_def {ι : Type*} (v : ι → ℂ) :
    barVec v = Sum.elim v (fun _ ↦ 1) := by
  rfl

@[simp]
theorem barVec_inl {ι : Type*} (v : ι → ℂ) (i : ι) : barVec v (Sum.inl i) = v i := by
  rfl

@[simp]
theorem barVec_inr {ι : Type*} (v : ι → ℂ) (u : Unit) : barVec v (Sum.inr u) = 1 := by
  rfl

/-- Augmenting the Hadamard product `b * u` distributes entrywise over `barVec`. -/
theorem barVec_mul {ι : Type*} (b u : ι → ℂ) :
    barVec (b * u) = barVec b * barVec u := by
  ext x
  cases x with
  | inl i => simp [barVec_def]
  | inr _ => simp [barVec_def]

/-- Hadamard quadratic-form identity:
`star (x * y) ⬝ᵥ (M *ᵥ (x * y)) = star y ⬝ᵥ (((vecMulVec (star x) x) ⊙ M) *ᵥ y)`. -/
theorem quadForm_hadamard_vecMulVec {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (x y : α → ℂ) :
    star (x * y) ⬝ᵥ (M *ᵥ (x * y)) =
      star y ⬝ᵥ ((Matrix.vecMulVec (star x) x ⊙ M) *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.mul_apply, star_mul',
    Matrix.hadamard_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_vecMulVec_star_hadamard {α : Type*} [Finite α] {M : Matrix α α ℂ}
    (hM : M.PosSemidef) (x : α → ℂ) :
    (Matrix.vecMulVec (star x) x ⊙ M).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_star_self x).hadamard hM

private lemma star_mulVec_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-! ### 2. Communications Vectorization and Quadratic Form (`\eqref{St10}`, `\eqref{St11}`) -/

section CommModel

/-- Vectorized direct channel matrix `F̃ = vec(F)`. -/
def tildeF {κ ν : Type*} (F : Matrix κ ν ℂ) : ν × κ → ℂ :=
  F.vec

theorem tildeF_def {κ ν : Type*} (F : Matrix κ ν ℂ) : tildeF F = F.vec := by
  rfl

/-- Kronecker-lifted NLoS channel factor `G̃ = Gᵀ ⊗ H`. -/
def tildeG {ι κ ν : Type*} (G : Matrix ι ν ℂ) (H : Matrix κ ι ℂ) :
    Matrix (ν × κ) (ι × ι) ℂ :=
  Gᵀ ⊗ₖ H

theorem tildeG_def {ι κ ν : Type*} (G : Matrix ι ν ℂ) (H : Matrix κ ι ℂ) :
    tildeG G H = Gᵀ ⊗ₖ H := by
  rfl

/-- Precoder Gram Kronecker matrix `Q̂ = (Pᵀ ⊗ I_K)ᴴ * (Pᵀ ⊗ I_K)`. -/
def hatQ (κ : Type*) [Fintype κ] [DecidableEq κ] {ν μ : Type*} [Fintype μ]
    (P : Matrix ν μ ℂ) : Matrix (ν × κ) (ν × κ) ℂ :=
  (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ))

theorem hatQ_def (κ : Type*) [Fintype κ] [DecidableEq κ] {ν μ : Type*} [Fintype μ]
    (P : Matrix ν μ ℂ) :
    hatQ κ P = (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  rfl

/-- `hatQ κ P` is positive semidefinite. -/
theorem hatQ_posSemidef (κ : Type*) [Fintype κ] [DecidableEq κ] {ν μ : Type*}
    [Finite ν] [Fintype μ] (P : Matrix ν μ ℂ) : (hatQ κ P).PosSemidef := by
  rw [hatQ_def]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Diagonal-selection matrix `T = [vec(ℵ_1) | ... | vec(ℵ_L)]`, reusing
`Matrix.diagSelect`. -/
def diagSelMat (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) ι ℂ :=
  Matrix.diagSelect ℂ ι

theorem diagSelMat_def (ι : Type*) [DecidableEq ι] :
    diagSelMat ι = Matrix.diagSelect ℂ ι := by
  rfl

/-- Each column `l` of `diagSelMat ι` is the vectorization `vec(ℵ_l)` of the single-entry
diagonal basis matrix `Matrix.single l l 1`. -/
theorem diagSelMat_col_eq_vec_single {ι : Type*} [DecidableEq ι] (l : ι) :
    (fun p : ι × ι ↦ diagSelMat ι p l) = (Matrix.single l l (1 : ℂ)).vec := by
  ext ⟨i, j⟩
  rw [diagSelMat_def, Matrix.diagSelect_apply, Matrix.vec_single, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Prod.ext h1.1 h1.2)
  · exfalso; cases h2; exact h1 ⟨rfl, rfl⟩
  · rfl

/-- Vectorization of a diagonal IRS matrix equals `T *ᵥ v`: `vec(Diag(v)) = T *ᵥ v`. -/
theorem diagSelMat_mulVec_eq_vec_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    diagSelMat ι *ᵥ v = (Matrix.diagonal v).vec := by
  ext ⟨j, i⟩
  rw [Matrix.mulVec, dotProduct, diagSelMat_def]
  simp only [Matrix.diagSelect_apply, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair]
  by_cases hij : j = i
  · subst hij
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hkj), zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hij), zero_mul]

/-- Vectorization identity `vec(C) = F̃ + G̃ * T *ᵥ v` for `C = F + H * Φ * G`. -/
theorem vec_commChannelMatrix {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) :
    (commChannelMatrix F H G v).vec =
      tildeF F + tildeG G H *ᵥ (diagSelMat ι *ᵥ v) := by
  rw [commChannelMatrix_def, Matrix.vec_add, tildeF_def, tildeG_def, irsMatrix_def,
    diagSelMat_mulVec_eq_vec_diagonal, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Cross-term vector `α = Tᴴ * G̃ᴴ * Q̂ * F̃`. -/
def alphaVec {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) : ι → ℂ :=
  (diagSelMat ι)ᴴ *ᵥ ((tildeG G H)ᴴ *ᵥ (hatQ κ P *ᵥ tildeF F))

theorem alphaVec_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) :
    alphaVec F H G P = (diagSelMat ι)ᴴ *ᵥ ((tildeG G H)ᴴ *ᵥ (hatQ κ P *ᵥ tildeF F)) := by
  rfl

/-- Quadratic-term matrix `Q̃ = Tᴴ * G̃ᴴ * Q̂ * G̃ * T`. -/
def tildeQ {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    Matrix ι ι ℂ :=
  (diagSelMat ι)ᴴ * (tildeG G H)ᴴ * hatQ κ P * tildeG G H * diagSelMat ι

theorem tildeQ_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    tildeQ H G P = (diagSelMat ι)ᴴ * (tildeG G H)ᴴ * hatQ κ P * tildeG G H * diagSelMat ι := by
  rfl

/-- Augmented communications quadratic kernel `Ω̃` (`\eqref{St10}` with repaired `(2,2)`
entry `F̃ᴴ * Q̂ * F̃`). -/
def tildeOmega {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  (σcSq : ℂ)⁻¹ • Matrix.fromBlocks
    (tildeQ H G P)
    (Matrix.replicateCol Unit (alphaVec F H G P))
    (Matrix.replicateRow Unit (star (alphaVec F H G P)))
    (Matrix.of fun _ _ ↦ star (tildeF F) ⬝ᵥ (hatQ κ P *ᵥ tildeF F))

theorem tildeOmega_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    tildeOmega σcSq F H G P =
      (σcSq : ℂ)⁻¹ • Matrix.fromBlocks
        (tildeQ H G P)
        (Matrix.replicateCol Unit (alphaVec F H G P))
        (Matrix.replicateRow Unit (star (alphaVec F H G P)))
        (Matrix.of fun _ _ ↦ star (tildeF F) ⬝ᵥ (hatQ κ P *ᵥ tildeF F)) := by
  rfl

/-- Phase-separated communications kernel `Ω̃^{(1)} = (b̄* b̄ᵀ) ⊙ Ω̃`. -/
def tildeOmega1 {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.vecMulVec (star (barVec b)) (barVec b) ⊙ tildeOmega σcSq F H G P

theorem tildeOmega1_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ) :
    tildeOmega1 σcSq F H G P b =
      Matrix.vecMulVec (star (barVec b)) (barVec b) ⊙ tildeOmega σcSq F H G P := by
  rfl

/-- Gain-separated communications kernel `Ω̃^{(2)} = (ū* ūᵀ) ⊙ Ω̃`. -/
def tildeOmega2 {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (u : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.vecMulVec (star (barVec u)) (barVec u) ⊙ tildeOmega σcSq F H G P

theorem tildeOmega2_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (u : ι → ℂ) :
    tildeOmega2 σcSq F H G P u =
      Matrix.vecMulVec (star (barVec u)) (barVec u) ⊙ tildeOmega σcSq F H G P := by
  rfl

private def tildeOmegaFactor {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) : Matrix (μ × κ) (ι ⊕ Unit) ℂ :=
  let K := Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)
  Matrix.of fun p x ↦ Sum.elim (fun i ↦ (K * tildeG G H * diagSelMat ι) p i)
    (fun _ ↦ (K *ᵥ tildeF F) p) x

private lemma tildeOmega_block_eq_conjTranspose_mul {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    let M := tildeOmegaFactor F H G P
    Matrix.fromBlocks
      (tildeQ H G P)
      (Matrix.replicateCol Unit (alphaVec F H G P))
      (Matrix.replicateRow Unit (star (alphaVec F H G P)))
      (Matrix.of fun _ _ ↦ star (tildeF F) ⬝ᵥ (hatQ κ P *ᵥ tildeF F)) = Mᴴ * M := by
  intro M
  let K := Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)
  let A := K * tildeG G H * diagSelMat ι
  let y := K *ᵥ tildeF F
  have hA : Aᴴ * A = tildeQ H G P := by
    rw [tildeQ_def, hatQ_def]
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc, K]
  have hAy : Aᴴ *ᵥ y = alphaVec F H G P := by
    rw [alphaVec_def, hatQ_def]
    simp only [A, y, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, K]
  ext x₁ x₂
  rcases x₁ with i₁ | u₁ <;> rcases x₂ with i₂ | u₂
  · rw [Matrix.fromBlocks_apply₁₁, ← hA]
    rfl
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply, ← hAy]
    rfl
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, ← hAy, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
    rfl
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hatQ_def, ← star_mulVec_dotProduct_mulVec]
    rfl

private lemma tildeOmegaFactor_mulVec {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    tildeOmegaFactor F H G P *ᵥ barVec v =
      (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (commChannelMatrix F H G v).vec := by
  ext p
  rw [vec_commChannelMatrix, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  have hunit : (∑ u : Unit, tildeOmegaFactor F H G P p (Sum.inr u) * barVec v (Sum.inr u)) =
      ((Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ tildeF F) p := by
    simp [tildeOmegaFactor, barVec_inr]
  rw [hunit, add_comm]
  congr 1
  simp only [tildeOmegaFactor, Matrix.of_apply, barVec_inl, Sum.elim_inl,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- `tildeOmega` is positive semidefinite whenever `0 ≤ σ_c^2`. -/
theorem tildeOmega_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] {σcSq : ℝ} (hσ : 0 ≤ σcSq)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    (tildeOmega σcSq F H G P).PosSemidef := by
  rw [tildeOmega_def, tildeOmega_block_eq_conjTranspose_mul]
  have hnonneg : (0 : ℂ) ≤ ((σcSq⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_nonneg.mpr hσ
  simpa using (Matrix.posSemidef_conjTranspose_mul_self _).smul hnonneg

/-- `tildeOmega` is Hermitian for all real `σ_c^2`. -/
theorem tildeOmega_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) :
    (tildeOmega σcSq F H G P).IsHermitian := by
  rw [tildeOmega_def, tildeOmega_block_eq_conjTranspose_mul]
  have hH := (Matrix.posSemidef_conjTranspose_mul_self (tildeOmegaFactor F H G P)).isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, Complex.star_def,
    ← Complex.ofReal_inv, Complex.conj_ofReal]

/-- `tildeQ` is positive semidefinite. -/
theorem tildeQ_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (H : Matrix κ ι ℂ)
    (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) : (tildeQ H G P).PosSemidef := by
  rw [tildeQ_def]
  simpa [Matrix.mul_assoc] using (hatQ_posSemidef (κ := κ) P).conjTranspose_mul_mul_same
    (tildeG G H * diagSelMat ι)

private lemma snrComm_trace_eq_hatQ_quad {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    let C := commChannelMatrix F H G v
    (C * P * Pᴴ * Cᴴ).trace = star C.vec ⬝ᵥ (hatQ κ P *ᵥ C.vec) := by
  intro C
  have hmat : C * P * Pᴴ * Cᴴ = (C * P) * (C * P)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.trace_mul_comm (C * P) (C * P)ᴴ, ← Matrix.star_vec_dotProduct_vec]
  have hvec : (C * P).vec = (Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ C.vec := by
    simpa [Matrix.one_mul, Matrix.transpose_transpose] using
      (Matrix.kronecker_mulVec_vec (1 : Matrix κ κ ℂ) C Pᵀ).symm
  rw [hvec, hatQ_def, star_mulVec_dotProduct_mulVec]

/-- **Proposition 1 (`\eqref{St10}`, complex identity)**:
`(SNR_c : ℂ) = barVec vᴴ *ᵥ (tildeOmega *ᵥ barVec v)`. -/
theorem snrComm_eq_quadForm_complex {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    (snrComm σcSq (commChannelMatrix F H G v) P : ℂ) =
      star (barVec v) ⬝ᵥ (tildeOmega σcSq F H G P *ᵥ barVec v) := by
  have hsnr : (snrComm σcSq (commChannelMatrix F H G v) P : ℂ) =
      (σcSq : ℂ)⁻¹ * (star (commChannelMatrix F H G v).vec ⬝ᵥ
        (hatQ κ P *ᵥ (commChannelMatrix F H G v).vec)) := by
    rw [ofReal_snrComm, snrComm_trace_eq_hatQ_quad (ι := ι)]
  rw [hsnr, tildeOmega_def, tildeOmega_block_eq_conjTranspose_mul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1
  let K := Pᵀ ⊗ₖ (1 : Matrix κ κ ℂ)
  let M := tildeOmegaFactor F H G P
  calc star (commChannelMatrix F H G v).vec ⬝ᵥ (hatQ κ P *ᵥ (commChannelMatrix F H G v).vec)
      = star (K *ᵥ (commChannelMatrix F H G v).vec) ⬝ᵥ
          (K *ᵥ (commChannelMatrix F H G v).vec) := by
        rw [hatQ_def, ← star_mulVec_dotProduct_mulVec]
    _ = star (M *ᵥ barVec v) ⬝ᵥ (M *ᵥ barVec v) := by
        rw [tildeOmegaFactor_mulVec]
    _ = star (barVec v) ⬝ᵥ ((Mᴴ * M) *ᵥ barVec v) := by
        rw [star_mulVec_dotProduct_mulVec]

/-- **Proposition 1 (`\eqref{St10}`)**: real-valued quadratic form for `SNR_c`. -/
theorem snrComm_eq_quadForm {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    snrComm σcSq (commChannelMatrix F H G v) P =
      (star (barVec v) ⬝ᵥ (tildeOmega σcSq F H G P *ᵥ barVec v)).re := by
  have h := congrArg Complex.re (snrComm_eq_quadForm_complex σcSq F H G P v)
  simpa only [Complex.ofReal_re] using h

/-- **Proposition 1 (`\eqref{St11}`, phase form)**:
`SNR_c = Re(barVec uᴴ *ᵥ (tildeOmega1 *ᵥ barVec u))` for `v = b ⊙ u`. -/
theorem snrComm_eq_separated_u {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    snrComm σcSq (commChannelMatrix F H G (irsResponseVector b u)) P =
      (star (barVec u) ⬝ᵥ (tildeOmega1 σcSq F H G P b *ᵥ barVec u)).re := by
  have hv : irsResponseVector b u = b * u := by ext l; simp [irsResponseVector_apply]
  rw [hv, snrComm_eq_quadForm, barVec_mul, quadForm_hadamard_vecMulVec, tildeOmega1_def]

/-- **Proposition 1 (`\eqref{St11}`, gain form)**:
`SNR_c = Re(barVec bᴴ *ᵥ (tildeOmega2 *ᵥ barVec b))` for `v = b ⊙ u`. -/
theorem snrComm_eq_separated_b {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] (σcSq : ℝ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    snrComm σcSq (commChannelMatrix F H G (irsResponseVector b u)) P =
      (star (barVec b) ⬝ᵥ (tildeOmega2 σcSq F H G P u *ᵥ barVec b)).re := by
  have hv : irsResponseVector b u = u * b := by ext l; simp [irsResponseVector_apply, mul_comm]
  rw [hv, snrComm_eq_quadForm, barVec_mul, quadForm_hadamard_vecMulVec, tildeOmega2_def]

/-- `tildeOmega1` is positive semidefinite whenever `0 ≤ σ_c^2`. -/
theorem tildeOmega1_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] {σcSq : ℝ} (hσ : 0 ≤ σcSq)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b : ι → ℂ) :
    (tildeOmega1 σcSq F H G P b).PosSemidef := by
  rw [tildeOmega1_def]
  exact posSemidef_vecMulVec_star_hadamard (tildeOmega_posSemidef hσ F H G P) (barVec b)

/-- `tildeOmega2` is positive semidefinite whenever `0 ≤ σ_c^2`. -/
theorem tildeOmega2_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [Fintype μ] {σcSq : ℝ} (hσ : 0 ≤ σcSq)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (u : ι → ℂ) :
    (tildeOmega2 σcSq F H G P u).PosSemidef := by
  rw [tildeOmega2_def]
  exact posSemidef_vecMulVec_star_hadamard (tildeOmega_posSemidef hσ F H G P) (barVec u)

end CommModel

/-! ### 3. Radar Kronecker–Quartic Reformulation (`\eqref{St8}`, `\eqref{St9}`) -/

section RadarModel

/-- Radar effective channel matrix `Ω = Diag(a) * G`. -/
def omegaRadar {ι ν : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) (G : Matrix ι ν ℂ) :
    Matrix ι ν ℂ :=
  Matrix.diagonal a * G

theorem omegaRadar_def {ι ν : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (G : Matrix ι ν ℂ) : omegaRadar a G = Matrix.diagonal a * G := by
  rfl

/-- Radar quartic kernel
`Q(v) = (|α_T|^2 / σ_r^2) * ((vᴴ Ω*) ⊗ (Ω* P*)) * ((Ωᵀ v) ⊗ (Pᵀ Ωᵀ))`. -/
def QRadar {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    Matrix ι ι ℂ :=
  let Ω := omegaRadar a G
  let leftRow : Matrix Unit ν ℂ := Matrix.replicateRow Unit (star v) * Ω.map star
  let leftMat : Matrix ι μ ℂ := Ω.map star * P.map star
  let rightCol : Matrix ν Unit ℂ := Matrix.replicateCol Unit (Ωᵀ *ᵥ v)
  let rightMat : Matrix μ ι ℂ := Pᵀ * Ωᵀ
  ((Complex.normSq αT / σrSq : ℝ) : ℂ) •
    ((leftRow ⊗ₖ leftMat) * (rightCol ⊗ₖ rightMat)).reindex
      (Equiv.punitProd ι) (Equiv.punitProd ι)

theorem QRadar_def {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    QRadar αT σrSq a G P v =
      let Ω := omegaRadar a G
      let leftRow : Matrix Unit ν ℂ := Matrix.replicateRow Unit (star v) * Ω.map star
      let leftMat : Matrix ι μ ℂ := Ω.map star * P.map star
      let rightCol : Matrix ν Unit ℂ := Matrix.replicateCol Unit (Ωᵀ *ᵥ v)
      let rightMat : Matrix μ ι ℂ := Pᵀ * Ωᵀ
      ((Complex.normSq αT / σrSq : ℝ) : ℂ) •
        ((leftRow ⊗ₖ leftMat) * (rightCol ⊗ₖ rightMat)).reindex
          (Equiv.punitProd ι) (Equiv.punitProd ι) := by
  rfl

/-- Phase-separated radar kernel `Q^{(1)}(v) = (b* bᵀ) ⊙ Q(v)`. -/
def QRadar1 {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (star b) b ⊙ QRadar αT σrSq a G P (irsResponseVector b u)

theorem QRadar1_def {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    QRadar1 αT σrSq a G P b u =
      Matrix.vecMulVec (star b) b ⊙ QRadar αT σrSq a G P (irsResponseVector b u) := by
  rfl

/-- Gain-separated radar kernel `Q^{(2)}(v) = (u* uᵀ) ⊙ Q(v)`. -/
def QRadar2 {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (star u) u ⊙ QRadar αT σrSq a G P (irsResponseVector b u)

theorem QRadar2_def {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    QRadar2 αT σrSq a G P b u =
      Matrix.vecMulVec (star u) u ⊙ QRadar αT σrSq a G P (irsResponseVector b u) := by
  rfl

private lemma QRadar_eq_scalar_mul_gram {ι ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [Fintype μ] (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    let Ω := omegaRadar a G
    let w := Ωᵀ *ᵥ v
    QRadar αT σrSq a G P v =
      ((Complex.normSq αT / σrSq : ℝ) : ℂ) • ((star w ⬝ᵥ w) • ((Pᵀ * Ωᵀ)ᴴ * (Pᵀ * Ωᵀ))) := by
  intro Ω w
  rw [QRadar_def]
  dsimp only
  rw [← Matrix.mul_kronecker_mul]
  have h1 : Matrix.replicateRow Unit (star v) * Ω.map star * Matrix.replicateCol Unit (Ωᵀ *ᵥ v) =
      Matrix.of fun _ _ : Unit ↦ star w ⬝ᵥ w := by
    have hrow : Matrix.replicateRow Unit (star v) * Ω.map star =
        Matrix.replicateRow Unit (star (Ωᵀ *ᵥ v)) := by
      ext _ j
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.map_apply,
        Matrix.star_mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
        Matrix.transpose_apply]
    rw [hrow]
    ext _ _
    simp [Matrix.mul_apply, w, dotProduct]
  have h2 : (Ω.map star * P.map star) * (Pᵀ * Ωᵀ) = (Pᵀ * Ωᵀ)ᴴ * (Pᵀ * Ωᵀ) := by
    have hHerm : Ω.map star * P.map star = (Pᵀ * Ωᵀ)ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_sum, star_mul]
    rw [hHerm]
  rw [h1, h2]
  ext i j
  simp [Matrix.reindex_apply, smul_eq_mul]

private lemma omegaRadar_transpose_mulVec {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (G : Matrix ι ν ℂ) (v : ι → ℂ) :
    (omegaRadar a G)ᵀ *ᵥ v = Gᵀ *ᵥ (v * a) := by
  rw [omegaRadar_def, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  congr 1
  ext l
  rw [Matrix.mulVec_diagonal, mul_comm]
  rfl

/-- `QRadar` is positive semidefinite whenever `0 ≤ σ_r^2`. -/
theorem QRadar_posSemidef {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) {σrSq : ℝ} (hσ : 0 ≤ σrSq) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (v : ι → ℂ) : (QRadar αT σrSq a G P v).PosSemidef := by
  rw [QRadar_eq_scalar_mul_gram]
  let Ω := omegaRadar a G
  let w := Ωᵀ *ᵥ v
  have hw : star w ⬝ᵥ w = ((∑ j : ν, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_sum]
  have h1 : (0 : ℂ) ≤ ((∑ j : ν, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖w j‖ : (0 : ℝ) ≤ _)
  have h2 : (0 : ℂ) ≤ ((Complex.normSq αT / σrSq : ℝ) : ℂ) := by
    exact_mod_cast div_nonneg (Complex.normSq_nonneg αT) hσ
  rw [hw]
  exact ((Matrix.posSemidef_conjTranspose_mul_self (Pᵀ * Ωᵀ)).smul h1).smul h2

/-- `QRadar` is Hermitian for all real `σ_r^2`. -/
theorem QRadar_isHermitian {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    (QRadar αT σrSq a G P v).IsHermitian := by
  rw [QRadar_eq_scalar_mul_gram]
  let Ω := omegaRadar a G
  let w := Ωᵀ *ᵥ v
  have hw : star w ⬝ᵥ w = ((∑ j : ν, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_sum]
  have hH := (Matrix.posSemidef_conjTranspose_mul_self (Pᵀ * Ωᵀ)).isHermitian
  rw [hw, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    hH.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- **Proposition 1 (`\eqref{St8}`, complex identity)**:
`(SNR_r : ℂ) = vᴴ *ᵥ (Q(v) *ᵥ v)`. -/
theorem snrRadar_eq_quarticForm_complex {ι ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [Fintype μ] (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    (snrRadar σrSq (radarTargetMatrix αT a G v) P : ℂ) =
      star v ⬝ᵥ (QRadar αT σrSq a G P v *ᵥ v) := by
  let Ω := omegaRadar a G
  let w := Ωᵀ *ᵥ v
  have hw : w = Gᵀ *ᵥ (v * a) := omegaRadar_transpose_mulVec a G v
  have hR : radarTargetMatrix αT a G v = αT • Matrix.vecMulVec w w := by
    rw [radarTargetMatrix_def, ← hw]
  have hRP : radarTargetMatrix αT a G v * P = αT • Matrix.vecMulVec w (Pᵀ *ᵥ w) := by
    rw [hR]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htr : (radarTargetMatrix αT a G v * P * Pᴴ * (radarTargetMatrix αT a G v)ᴴ).trace =
      (Complex.normSq αT : ℂ) * (star w ⬝ᵥ w) * (star (Pᵀ *ᵥ w) ⬝ᵥ (Pᵀ *ᵥ w)) := by
    have hmat : radarTargetMatrix αT a G v * P * Pᴴ * (radarTargetMatrix αT a G v)ᴴ =
        (radarTargetMatrix αT a G v * P) * (radarTargetMatrix αT a G v * P)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat, Matrix.trace_mul_comm (radarTargetMatrix αT a G v * P),
      ← Matrix.star_vec_dotProduct_vec, hRP]
    simp only [dotProduct, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    have hnormSq : star αT * αT = (Complex.normSq αT : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc ∑ j : μ, ∑ i : ν, star (αT * (w i * (Pᵀ *ᵥ w) j)) * (αT * (w i * (Pᵀ *ᵥ w) j))
        = ∑ j : μ, ∑ i : ν, (star αT * αT) * (star (w i) * w i) *
            (star ((Pᵀ *ᵥ w) j) * (Pᵀ *ᵥ w) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [star_mul']
          ring
      _ = (star αT * αT) * (∑ i : ν, star (w i) * w i) *
            (∑ j : μ, star ((Pᵀ *ᵥ w) j) * (Pᵀ *ᵥ w) j) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = (Complex.normSq αT : ℂ) * (∑ i : ν, star (w i) * w i) *
            (∑ j : μ, star ((Pᵀ *ᵥ w) j) * (Pᵀ *ᵥ w) j) := by rw [hnormSq]
  have hRHS : star v ⬝ᵥ (QRadar αT σrSq a G P v *ᵥ v) =
      ((Complex.normSq αT / σrSq : ℝ) : ℂ) * (star w ⬝ᵥ w) *
        (star (Pᵀ *ᵥ w) ⬝ᵥ (Pᵀ *ᵥ w)) := by
    rw [QRadar_eq_scalar_mul_gram]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hquad : star v ⬝ᵥ (((Pᵀ * Ωᵀ)ᴴ * (Pᵀ * Ωᵀ)) *ᵥ v) =
        star (Pᵀ *ᵥ w) ⬝ᵥ (Pᵀ *ᵥ w) := by
      rw [← star_mulVec_dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [hquad]
    ring
  rw [ofReal_snrRadar, htr, hRHS]
  push_cast
  ring

/-- **Proposition 1 (`\eqref{St8}`)**: real-valued quartic reformulation of `SNR_r`. -/
theorem snrRadar_eq_quarticForm {ι ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [Fintype μ] (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    snrRadar σrSq (radarTargetMatrix αT a G v) P =
      (star v ⬝ᵥ (QRadar αT σrSq a G P v *ᵥ v)).re := by
  have h := congrArg Complex.re (snrRadar_eq_quarticForm_complex αT σrSq a G P v)
  simpa only [Complex.ofReal_re] using h

/-- **Proposition 1 (`\eqref{St9}`, phase form)**:
`SNR_r = Re(uᴴ *ᵥ (Q^{(1)}(v) *ᵥ u))` where `v = b ⊙ u`. -/
theorem snrRadar_eq_separated_u {ι ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [Fintype μ] (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    snrRadar σrSq (radarTargetMatrix αT a G (irsResponseVector b u)) P =
      (star u ⬝ᵥ (QRadar1 αT σrSq a G P b u *ᵥ u)).re := by
  have hv : irsResponseVector b u = b * u := by ext l; simp [irsResponseVector_apply]
  rw [QRadar1_def, hv, snrRadar_eq_quarticForm, quadForm_hadamard_vecMulVec]

/-- **Proposition 1 (`\eqref{St9}`, gain form)**:
`SNR_r = Re(bᴴ *ᵥ (Q^{(2)}(v) *ᵥ b))` where `v = b ⊙ u`. -/
theorem snrRadar_eq_separated_b {ι ν μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [Fintype μ] (αT : ℂ) (σrSq : ℝ) (a : ι → ℂ) (G : Matrix ι ν ℂ)
    (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    snrRadar σrSq (radarTargetMatrix αT a G (irsResponseVector b u)) P =
      (star b ⬝ᵥ (QRadar2 αT σrSq a G P b u *ᵥ b)).re := by
  have hv : irsResponseVector b u = u * b := by ext l; simp [irsResponseVector_apply, mul_comm]
  rw [QRadar2_def, hv, snrRadar_eq_quarticForm, quadForm_hadamard_vecMulVec]

/-- `QRadar1` is positive semidefinite whenever `0 ≤ σ_r^2`. -/
theorem QRadar1_posSemidef {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) {σrSq : ℝ} (hσ : 0 ≤ σrSq) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : (QRadar1 αT σrSq a G P b u).PosSemidef := by
  rw [QRadar1_def]
  exact posSemidef_vecMulVec_star_hadamard
    (QRadar_posSemidef αT hσ a G P (irsResponseVector b u)) b

/-- `QRadar2` is positive semidefinite whenever `0 ≤ σ_r^2`. -/
theorem QRadar2_posSemidef {ι ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [Fintype μ]
    (αT : ℂ) {σrSq : ℝ} (hσ : 0 ≤ σrSq) (a : ι → ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : (QRadar2 αT σrSq a G P b u).PosSemidef := by
  rw [QRadar2_def]
  exact posSemidef_vecMulVec_star_hadamard
    (QRadar_posSemidef αT hσ a G P (irsResponseVector b u)) u

end RadarModel

end Papers.arxiv_2303_05701
