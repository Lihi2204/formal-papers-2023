module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward Euler All-at-Once System and Sherman–Morrison–Woodbury ParaDiag Solver

Formalization of Sections 1–2 of Gander and Palitta (`arXiv:2304.12597`):
- All-at-once backward Euler system `(I + τ K) U - U Σ₁ᵀ = [u₀ + τ f₁, ..., τ f_ℓ]` (`beRhs`),
  circulant-plus-rank-one split `Σ₁ = C₁ - e₀ e_{ℓ-1}ᵀ`, and Fourier transform.
- Rank-one lift `rankOneBlockLift u n` (`u ⊗ I_n`) and Kronecker SMW operators `P, M, N, J_ℓ`.
- Algorithm 1 (`paradiagStepL`, `paradiagInnerRhs`, `paradiagStepW`, `paradiagReconU`): SMW
  exactness/uniqueness (`paradiag_smw_exact`), residual formula (`paradiag_smw_residual`), and
  `2 × 2` positive and sharpness witnesses.

## Main declarations

- `beRhs`, `subdiagShift_eq_twistedShift_sub_vecMulVec`, `beAllAtOnce_circulant_rankOne`,
  `beAllAtOnce_fourier_transform`
- `rankOneBlockLift`, `rankOneBlockLift_mul_transpose`, `transpose_rankOneBlockLift_mulVec_vec`,
  `rankOneBlockLift_mulVec`, `transpose_rankOneBlockLift_mul_blockDiagLeft_mul`
- `shiftedBlock`, `paradiagBlockP`, `paradiagM`, `paradiagN`, `innerOperator`,
  `paradiagBlockP_eq_blockDiagLeft`, `kronecker_beAllAtOnce_eq`, `paradiagN_transpose_inv_P_mul_M`
- `paradiagStepL`, `paradiagInnerRhs`, `paradiagStepW`, `paradiagReconU`, `paradiag_smw_exact`,
  `paradiag_smw_residual`

## Source correspondence

`paper_revisionI.tex`, Sections 1–2: `\label{eq:discrete_prob}`
(`beRhs`), `\label{eq:Sigma1_def}` (`subdiagShift_eq_twistedShift_sub_vecMulVec`),
`\label{eq:discrete_prob_II}` (`beAllAtOnce_circulant_rankOne`; displayed RHS omits `τ` on
`f_j`), `\label{eq:discrete_prob_III}` (`beAllAtOnce_mul_transpose_fourierMat`,
`beAllAtOnce_fourier_transform`), `\label{eq:SMW_U}`–`\label{eq:SMW_linearsystemII}`
(`shiftedBlock`, `paradiagBlockP`, `paradiagM`, `paradiagN`, `innerOperator`,
`kronecker_beAllAtOnce_eq`, `paradiagN_transpose_inv_P_mul_M`, `paradiag_smw_woodbury_vec`), and
`\label{alg:paradiag}` (`paradiagStepL`, `paradiagInnerRhs`, `paradiagStepW`, `paradiagReconU`,
`paradiag_smw_exact`, `paradiag_smw_exact_real`, `paradiag_smw_residual`).
-/

public section

namespace Papers.arxiv_2304_12597

open scoped BigOperators Matrix Kronecker

/-! ### 1. All-at-once backward Euler operator and circulant-plus-rank-one split -/

private lemma transpose_fourierMat_mul_transpose_inv (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)ᵀ * (fourierMat ℓ)⁻¹ᵀ = 1 := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one]

private lemma transpose_inv_fourierMat_mul_transpose (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)⁻¹ᵀ * (fourierMat ℓ)ᵀ = 1 := by
  have hdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]

private lemma cancel_right_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    {A B : Matrix (Fin n) (Fin ℓ) ℂ} (h : A * (fourierMat ℓ)ᵀ = B * (fourierMat ℓ)ᵀ) :
    A = B := by
  have hmul := congrArg (· * (fourierMat ℓ)⁻¹ᵀ) h
  simpa only [Matrix.mul_assoc, transpose_fourierMat_mul_transpose_inv, Matrix.mul_one] using hmul

private lemma map_ofReal_beOp {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin ℓ) ℝ) (τ : ℝ) :
    ((1 + τ • K) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ).map Complex.ofReal =
      (1 + (τ : ℂ) • K.map Complex.ofReal) * U.map Complex.ofReal -
        U.map Complex.ofReal * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ := by
  ext a j
  simp [Matrix.mul_apply, Matrix.one_apply, TauCeti.superdiagonalShift_apply,
    apply_ite Complex.ofReal]

/-- Right-hand side `[u₀ + τ f₁, τ f₂, ..., τ f_ℓ]` of the backward Euler all-at-once system. -/
def beRhs {n ℓ : ℕ} (u0 : Fin n → ℝ) (f : Fin ℓ → Fin n → ℝ) (τ : ℝ) :
    Matrix (Fin n) (Fin ℓ) ℝ :=
  Matrix.of fun (a : Fin n) (j : Fin ℓ) ↦
    if (j : ℕ) = 0 then u0 a + τ * f j a else τ * f j a

theorem beRhs_def {n ℓ : ℕ} (u0 : Fin n → ℝ) (f : Fin ℓ → Fin n → ℝ) (τ : ℝ) :
    beRhs u0 f τ = Matrix.of fun (a : Fin n) (j : Fin ℓ) ↦
      if (j : ℕ) = 0 then u0 a + τ * f j a else τ * f j a := by rfl

@[simp, grind =]
theorem beRhs_apply {n ℓ : ℕ} (u0 : Fin n → ℝ) (f : Fin ℓ → Fin n → ℝ) (τ : ℝ)
    (a : Fin n) (j : Fin ℓ) :
    beRhs u0 f τ a j = if (j : ℕ) = 0 then u0 a + τ * f j a else τ * f j a := by rfl

/-- Circulant-plus-rank-one decomposition `Σ₁ = C₁ - e₀ e_{ℓ-1}ᵀ` (`ℓ ≥ 1`). -/
theorem subdiagShift_eq_twistedShift_sub_vecMulVec {R : Type*} [Ring R] (ℓ : ℕ) [NeZero ℓ] :
    (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) R) =
      Matrix.twistedShift ℓ (1 : R) -
        Matrix.vecMulVec (Pi.single (0 : Fin ℓ) (1 : R))
          (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : R)) := by
  ext i j
  rw [Matrix.subdiagShift_apply, Matrix.sub_apply, Matrix.twistedShift_apply,
    Matrix.vecMulVec_apply]
  have hℓ : 1 ≤ ℓ := NeZero.pos ℓ
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hij
    simp [hij, hi0]
  · have hi_eq : (i : ℕ) = 0 ↔ i = 0 := ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
    have hj_eq : (j : ℕ) + 1 = ℓ ↔ j = ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩ :=
      ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
    by_cases hi0 : i = 0 <;> by_cases hj : j = ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩ <;>
      simp [hij, hi_eq, hj_eq, hi0, hj, Nat.sub_add_cancel hℓ, (NeZero.ne ℓ).symm]

/-- Circulant-plus-rank-one rewrite `(1 + τ • K) * U - U * Σ₁ᵀ = (1 + τ • K) * U - U * C₁ᵀ +
U * (e_{ℓ-1} e₀ᵀ)`. -/
theorem beAllAtOnce_circulant_rankOne {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) (Fin ℓ) R) (τ : R) :
    (1 + τ • K) * U - U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) R)ᵀ =
      (1 + τ • K) * U - U * (Matrix.twistedShift ℓ (1 : R))ᵀ +
        U * Matrix.vecMulVec
          (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : R))
          (Pi.single (0 : Fin ℓ) (1 : R)) := by
  rw [subdiagShift_eq_twistedShift_sub_vecMulVec (R := R) ℓ, Matrix.transpose_sub,
    Matrix.transpose_vecMulVec, Matrix.mul_sub]
  abel

/-- Postmultiplying `(I + τ K) U - U Σ₁ᵀ` by `Fᵀ` gives
`(I + τ K) Ũ - Ũ Π₁ + Ũ F⁻ᵀ e_{ℓ-1} e₀ᵀ Fᵀ` for `Ũ = U * Fᵀ`. -/
theorem beAllAtOnce_mul_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin ℓ) ℂ) (τ : ℝ) :
    ((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ) * (fourierMat ℓ)ᵀ =
      (1 + (τ : ℂ) • K.map Complex.ofReal) * (U * (fourierMat ℓ)ᵀ) -
        (U * (fourierMat ℓ)ᵀ) * Matrix.diagonal (paradiagEig ℓ) +
        (U * (fourierMat ℓ)ᵀ) * (fourierMat ℓ)⁻¹ᵀ *
          Matrix.vecMulVec
            (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
            (Pi.single (0 : Fin ℓ) (1 : ℂ)) * (fourierMat ℓ)ᵀ := by
  have hC : (Matrix.twistedShift ℓ (1 : ℂ))ᵀ =
      ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal)ᵀ := by
    congr 1; ext i j; simp only [Matrix.map_apply, Matrix.twistedShift_apply]; split_ifs <;> simp
  have hdiag : ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ =
      (fourierMat ℓ)ᵀ * Matrix.diagonal (paradiagEig ℓ) := by
    calc ((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ
        = ((fourierMat ℓ)ᵀ * (fourierMat ℓ)⁻¹ᵀ) *
            (((Matrix.twistedShift ℓ (1 : ℝ)).map Complex.ofReal)ᵀ * (fourierMat ℓ)ᵀ) := by
          rw [transpose_fourierMat_mul_transpose_inv, Matrix.one_mul]
      _ = (fourierMat ℓ)ᵀ * Matrix.diagonal (paradiagEig ℓ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (fourierMat ℓ)⁻¹ᵀ,
            inv_transpose_fourierMat_mul_twistedShift_one_transpose_mul_transpose]
  rw [beAllAtOnce_circulant_rankOne (K.map Complex.ofReal) U (τ : ℂ), Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_assoc ((1 + (τ : ℂ) • K.map Complex.ofReal)), Matrix.mul_assoc,
    hC, hdiag]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fourierMat ℓ)ᵀ (fourierMat ℓ)⁻¹ᵀ,
    transpose_fourierMat_mul_transpose_inv, Matrix.one_mul]

/-- Fourier equivalence for the real all-at-once system: `(I + τ K) U - U Σ₁ᵀ = R` iff
`(I + τ K) Ũ - Ũ Π₁ + Ũ F⁻ᵀ e_{ℓ-1} e₀ᵀ Fᵀ = R Fᵀ` for `Ũ = U * Fᵀ`. -/
theorem beAllAtOnce_fourier_transform {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (U R : Matrix (Fin n) (Fin ℓ) ℝ) (τ : ℝ) :
    (1 + τ • K) * U - U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R ↔
      let Utilde : Matrix (Fin n) (Fin ℓ) ℂ := U.map Complex.ofReal * (fourierMat ℓ)ᵀ
      (1 + (τ : ℂ) • K.map Complex.ofReal) * Utilde -
          Utilde * Matrix.diagonal (paradiagEig ℓ) +
          Utilde * (fourierMat ℓ)⁻¹ᵀ *
            Matrix.vecMulVec
              (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
              (Pi.single (0 : Fin ℓ) (1 : ℂ)) * (fourierMat ℓ)ᵀ =
        R.map Complex.ofReal * (fourierMat ℓ)ᵀ := by
  have hinj : ∀ A B : Matrix (Fin n) (Fin ℓ) ℝ,
      A.map Complex.ofReal = B.map Complex.ofReal ↔ A = B := fun A B ↦
    ⟨fun h ↦ Matrix.ext fun a j ↦ Complex.ofReal_inj.mp (congrFun (congrFun h a) j),
      fun h ↦ h ▸ rfl⟩
  rw [← hinj _ R, map_ofReal_beOp]
  constructor
  · intro h; dsimp only; rw [← beAllAtOnce_mul_transpose_fourierMat, h]
  · intro h; dsimp only at h; rw [← beAllAtOnce_mul_transpose_fourierMat] at h
    exact cancel_right_transpose_fourierMat h

/-! ### 2. Rank-one block lift `u ⊗ I_n` -/

/-- Tall block matrix `u ⊗ I_n : Matrix (Fin ℓ × Fin n) (Fin n) ℂ` with `i`-th block
`u i • I_n`. -/
def rankOneBlockLift {ℓ : ℕ} (u : Fin ℓ → ℂ) (n : ℕ) :
    Matrix (Fin ℓ × Fin n) (Fin n) ℂ :=
  Matrix.of fun p b ↦ if p.2 = b then u p.1 else 0

theorem rankOneBlockLift_def {ℓ : ℕ} (u : Fin ℓ → ℂ) (n : ℕ) :
    rankOneBlockLift u n = Matrix.of fun p b ↦ if p.2 = b then u p.1 else 0 := by rfl

@[simp, grind =]
theorem rankOneBlockLift_apply {ℓ : ℕ} (u : Fin ℓ → ℂ) (n : ℕ)
    (p : Fin ℓ × Fin n) (b : Fin n) :
    rankOneBlockLift u n p b = if p.2 = b then u p.1 else 0 := by rfl

/-- Outer product identity `(u ⊗ I_n) * (v ⊗ I_n)ᵀ = (u vᵀ) ⊗ I_n`. -/
theorem rankOneBlockLift_mul_transpose {ℓ : ℕ} (u v : Fin ℓ → ℂ) (n : ℕ) :
    rankOneBlockLift u n * (rankOneBlockLift v n)ᵀ =
      Matrix.vecMulVec u v ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Finset.sum_eq_single a]
  · simp only [Matrix.transpose_apply, rankOneBlockLift_apply, ↓reduceIte]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · intro c _ hc; simp [Ne.symm hc]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

/-- Left contraction `(v ⊗ I_n)ᵀ *ᵥ L.vec = L *ᵥ v`. -/
theorem transpose_rankOneBlockLift_mulVec_vec {n ℓ : ℕ} (v : Fin ℓ → ℂ)
    (L : Matrix (Fin n) (Fin ℓ) ℂ) : (rankOneBlockLift v n)ᵀ *ᵥ L.vec = L *ᵥ v := by
  ext a; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner (i : Fin ℓ) :
      (∑ b : Fin n, (rankOneBlockLift v n)ᵀ a (i, b) * L.vec (i, b)) = L a i * v i := by
    rw [Finset.sum_eq_single a]
    · simp [Matrix.vec, mul_comm]
    · intro b _ hb; simp [hb]
    · exact fun h ↦ absurd (Finset.mem_univ a) h
  simp_rw [hinner]; rfl

/-- Right action `rankOneBlockLift u n *ᵥ x = (Matrix.of fun a i ↦ x a * u i).vec`. -/
theorem rankOneBlockLift_mulVec {n ℓ : ℕ} (u : Fin ℓ → ℂ) (x : Fin n → ℂ) :
    rankOneBlockLift u n *ᵥ x = (Matrix.of fun a i ↦ x a * u i).vec := by
  ext ⟨i, a⟩; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
  · simp [Matrix.vec, mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · exact fun h ↦ absurd (Finset.mem_univ a) h

/-- Block-diagonal contraction `(v ⊗ I_n)ᵀ * blockDiagLeft B * (u ⊗ I_n) = ∑ i, (v i * u i) • B i`.
-/
theorem transpose_rankOneBlockLift_mul_blockDiagLeft_mul {n ℓ : ℕ}
    (v u : Fin ℓ → ℂ) (B : Fin ℓ → Matrix (Fin n) (Fin n) ℂ) :
    (rankOneBlockLift v n)ᵀ * Matrix.blockDiagLeft B * rankOneBlockLift u n =
      ∑ i : Fin ℓ, (v i * u i) • B i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.blockDiagLeft_apply,
    rankOneBlockLift_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single b]
  · have hinner (j : Fin ℓ) :
        (∑ c : Fin n, (if c = a then v j else 0) * (if j = i then B j c b else 0)) =
          if j = i then v i * B i a b else 0 := by
      by_cases hj : j = i
      · subst hj; rw [Finset.sum_eq_single a]; · simp
        · intro c _ hc; simp [hc]
        · exact fun h ↦ absurd (Finset.mem_univ a) h
      · simp [hj]
    simp_rw [hinner]; rw [Finset.sum_eq_single i]; · simp only [↓reduceIte]; ring
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · intro c _ hc; simp [hc]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

/-! ### 3. Kronecker SMW operators `P`, `M`, `N`, and inner operator `J_ℓ` -/

/-- Complex shifted block `(1 - π_i) I_n + τ K` on the diagonal of `paradiagBlockP`. -/
noncomputable def shiftedBlock {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (i : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - paradiagEig ℓ i) • (1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal

theorem shiftedBlock_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (i : Fin ℓ) :
    shiftedBlock K τ ℓ i = (1 - paradiagEig ℓ i) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (τ : ℂ) • K.map Complex.ofReal := by rfl

@[simp, grind =]
theorem shiftedBlock_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (i : Fin ℓ) (a b : Fin n) : shiftedBlock K τ ℓ i a b =
      (if a = b then 1 - paradiagEig ℓ i else 0) + (τ : ℂ) * (K a b : ℂ) := by
  simp [shiftedBlock_def, Matrix.one_apply]

/-- Block-diagonal Kronecker matrix `P = I_ℓ ⊗ (I_n + τ K) - Π₁ ⊗ I_n`. -/
noncomputable def paradiagBlockP {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℂ :=
  (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ
    ((1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal) -
    Matrix.diagonal (paradiagEig ℓ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)

theorem paradiagBlockP_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    paradiagBlockP K τ ℓ = (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ
        ((1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal) -
      Matrix.diagonal (paradiagEig ℓ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

/-- Block-diagonal identification `P = blockDiagLeft (shiftedBlock K τ ℓ)`. -/
theorem paradiagBlockP_eq_blockDiagLeft {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (ℓ : ℕ) : paradiagBlockP K τ ℓ = Matrix.blockDiagLeft (shiftedBlock K τ ℓ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [paradiagBlockP_def, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.blockDiagLeft_apply,
    shiftedBlock_apply, smul_eq_mul, Matrix.map_apply]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]; ring

/-- `paradiagBlockP K τ ℓ` is a unit iff every `shiftedBlock K τ ℓ i` is a unit. -/
theorem isUnit_paradiagBlockP_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    IsUnit (paradiagBlockP K τ ℓ) ↔ ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i) := by
  rw [paradiagBlockP_eq_blockDiagLeft, Matrix.isUnit_blockDiagLeft_iff]

/-- Block-diagonal inverse `(paradiagBlockP K τ ℓ)⁻¹ = blockDiagLeft (fun i ↦ (B i)⁻¹)`. -/
theorem inv_paradiagBlockP {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    (paradiagBlockP K τ ℓ)⁻¹ = Matrix.blockDiagLeft (fun i ↦ (shiftedBlock K τ ℓ i)⁻¹) := by
  rw [paradiagBlockP_eq_blockDiagLeft, Matrix.inv_blockDiagLeft hP]

/-- Left rank-`n` factor `M = (F e₀) ⊗ I_n` in the SMW splitting (`[NeZero ℓ]`). -/
noncomputable def paradiagM (ℓ n : ℕ) [NeZero ℓ] : Matrix (Fin ℓ × Fin n) (Fin n) ℂ :=
  rankOneBlockLift (fourierMat ℓ *ᵥ Pi.single (0 : Fin ℓ) (1 : ℂ)) n

theorem paradiagM_def (ℓ n : ℕ) [NeZero ℓ] :
    paradiagM ℓ n = rankOneBlockLift (fourierMat ℓ *ᵥ Pi.single (0 : Fin ℓ) (1 : ℂ)) n := by rfl

/-- `paradiagM ℓ n` equals `rankOneBlockLift (fun _ ↦ 1) n`. -/
theorem paradiagM_eq_rankOneBlockLift_ones (ℓ n : ℕ) [NeZero ℓ] :
    paradiagM ℓ n = rankOneBlockLift (fun _ : Fin ℓ ↦ (1 : ℂ)) n := by
  rw [paradiagM_def, fourierMat_mulVec_single_zero]

/-- Right rank-`n` factor `N = (F⁻ᵀ e_{ℓ-1}) ⊗ I_n` in the SMW splitting (`[NeZero ℓ]`). -/
noncomputable def paradiagN (ℓ n : ℕ) [NeZero ℓ] : Matrix (Fin ℓ × Fin n) (Fin n) ℂ :=
  rankOneBlockLift ((fourierMat ℓ)⁻¹ᵀ *ᵥ
    Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) n

theorem paradiagN_def (ℓ n : ℕ) [NeZero ℓ] : paradiagN ℓ n = rankOneBlockLift
    ((fourierMat ℓ)⁻¹ᵀ *ᵥ
      Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) n := by rfl

/-- `paradiagN ℓ n` equals `rankOneBlockLift (paradiagGamma ℓ) n`. -/
theorem paradiagN_eq_rankOneBlockLift_gamma (ℓ n : ℕ) [NeZero ℓ] :
    paradiagN ℓ n = rankOneBlockLift (paradiagGamma ℓ) n := by
  rw [paradiagN_def, inv_transpose_fourierMat_mulVec_single_last]

/-- Kronecker product identity `M * Nᵀ = (F e₀ e_{ℓ-1}ᵀ F⁻¹) ⊗ I_n`. -/
theorem paradiagM_mul_transpose_paradiagN (ℓ n : ℕ) [NeZero ℓ] :
    paradiagM ℓ n * (paradiagN ℓ n)ᵀ =
      (fourierMat ℓ * Matrix.vecMulVec (Pi.single (0 : Fin ℓ) (1 : ℂ))
          (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) *
        (fourierMat ℓ)⁻¹) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [paradiagM_def, paradiagN_def, rankOneBlockLift_mul_transpose]; congr 1
  have hvecMul :
      (fourierMat ℓ)⁻¹ᵀ *ᵥ
          Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ) =
        Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ) ᵥ*
          (fourierMat ℓ)⁻¹ := by
    simpa only [Matrix.transpose_transpose] using (Matrix.vecMul_transpose ((fourierMat ℓ)⁻¹ᵀ)
      (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))).symm
  rw [hvecMul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- Inner SMW capacitance matrix `J_ℓ = I_n + ∑ i, γ_i • ((1 - π_i) I_n + τ K)⁻¹`. -/
noncomputable def innerOperator {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ) +
    ∑ i : Fin ℓ, paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹

theorem innerOperator_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) :
    innerOperator K τ ℓ = (1 : Matrix (Fin n) (Fin n) ℂ) +
      ∑ i : Fin ℓ, paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹ := by rfl

private lemma kronecker_paradiag_mulVec {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (U : Matrix (Fin n) (Fin ℓ) ℂ) :
    (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ
        (U * (fourierMat ℓ)ᵀ).vec =
      (((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
          U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ) * (fourierMat ℓ)ᵀ).vec := by
  set Utilde : Matrix (Fin n) (Fin ℓ) ℂ := U * (fourierMat ℓ)ᵀ
  have hP : paradiagBlockP K τ ℓ *ᵥ Utilde.vec =
      ((1 + (τ : ℂ) • K.map Complex.ofReal) * Utilde -
        Utilde * Matrix.diagonal (paradiagEig ℓ)).vec := by
    rw [paradiagBlockP_def, Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.diagonal_transpose, Matrix.vec_sub]
  have hMN : (paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ Utilde.vec =
      (Utilde * (fourierMat ℓ)⁻¹ᵀ *
        Matrix.vecMulVec
          (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
          (Pi.single (0 : Fin ℓ) (1 : ℂ)) * (fourierMat ℓ)ᵀ).vec := by
    rw [paradiagM_mul_transpose_paradiagN, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_vecMulVec]
    simp only [Matrix.mul_assoc]
  rw [Matrix.add_mulVec, hP, hMN, ← Matrix.vec_add, ← beAllAtOnce_mul_transpose_fourierMat]

/-- Kronecker system equivalence: `(P + M Nᵀ) *ᵥ (U * Fᵀ).vec = (R * Fᵀ).vec` iff
`(I + τ K) U - U Σ₁ᵀ = R`. -/
theorem kronecker_beAllAtOnce_eq {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (U R : Matrix (Fin n) (Fin ℓ) ℂ) :
    (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ
        (U * (fourierMat ℓ)ᵀ).vec = (R * (fourierMat ℓ)ᵀ).vec ↔
      (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R := by
  rw [kronecker_paradiag_mulVec, Matrix.vec_inj]
  exact ⟨cancel_right_transpose_fourierMat, fun h ↦ by rw [h]⟩

/-- Real-matrix Kronecker system equivalence for `U, R : Matrix (Fin n) (Fin ℓ) ℝ`. -/
theorem kronecker_beAllAtOnce_real_eq {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (U R : Matrix (Fin n) (Fin ℓ) ℝ) :
    (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ
        (U.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec =
      (R.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec ↔
      (1 + τ • K) * U - U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R := by
  rw [kronecker_beAllAtOnce_eq, ← map_ofReal_beOp]
  exact ⟨fun h ↦ Matrix.ext fun a j ↦ Complex.ofReal_inj.mp (congrFun (congrFun h a) j),
    fun h ↦ h ▸ rfl⟩

/-- Capacitance reduction `Nᵀ * P⁻¹ * M = ∑ i, γ_i • ((1 - π_i) I_n + τ K)⁻¹`. -/
theorem paradiagN_transpose_inv_P_mul_M {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    (paradiagN ℓ n)ᵀ * (paradiagBlockP K τ ℓ)⁻¹ * paradiagM ℓ n =
      ∑ i : Fin ℓ, paradiagGamma ℓ i • (shiftedBlock K τ ℓ i)⁻¹ := by
  rw [paradiagN_eq_rankOneBlockLift_gamma, paradiagM_eq_rankOneBlockLift_ones,
    inv_paradiagBlockP K τ ℓ hP, transpose_rankOneBlockLift_mul_blockDiagLeft_mul]
  simp only [mul_one]

/-- `1 + Nᵀ * P⁻¹ * M = innerOperator K τ ℓ` under block invertibility. -/
theorem one_add_paradiagN_transpose_inv_P_mul_M {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    (1 : Matrix (Fin n) (Fin n) ℂ) +
        (paradiagN ℓ n)ᵀ * (paradiagBlockP K τ ℓ)⁻¹ * paradiagM ℓ n =
      innerOperator K τ ℓ := by
  rw [paradiagN_transpose_inv_P_mul_M K τ hP, innerOperator_def]

/-- Woodbury invertibility equivalence: `P + M Nᵀ` is a unit iff `J_ℓ` is a unit. -/
theorem isUnit_paradiagBlockP_add_mul_iff {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    IsUnit (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) ↔
      IsUnit (innerOperator K τ ℓ) := by
  rw [Matrix.isUnit_add_mul_iff (paradiagM ℓ n) (paradiagN ℓ n)ᵀ
      ((isUnit_paradiagBlockP_iff K τ ℓ).mpr hP),
    one_add_paradiagN_transpose_inv_P_mul_M K τ hP]

/-! ### 4. Algorithm 1, Woodbury exactness, and rank-one residual -/

/-- First parallel-in-time block solve: column `i` of `L` is `((1 - π_i) I_n + τ K)⁻¹ (R Fᵀ)_i`.
-/
noncomputable def paradiagStepL {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) : Matrix (Fin n) (Fin ℓ) ℂ :=
  Matrix.of fun a i ↦
    ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ fun b ↦ (R.map Complex.ofReal * (fourierMat ℓ)ᵀ) b i) a

theorem paradiagStepL_def {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) : paradiagStepL K τ R = Matrix.of fun a i ↦
      ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ fun b ↦ (R.map Complex.ofReal * (fourierMat ℓ)ᵀ) b i) a := by
  rfl

@[simp, grind =]
theorem paradiagStepL_apply {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) (a : Fin n) (i : Fin ℓ) : paradiagStepL K τ R a i =
      ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ fun b ↦ (R.map Complex.ofReal * fourierMat ℓ) b i) a := by
  rw [paradiagStepL_def, Matrix.of_apply, transpose_fourierMat]

/-- Inner right-hand side `b = L *ᵥ (F⁻ᵀ *ᵥ e_{ℓ-1})` in Algorithm 1 (`[NeZero ℓ]`). -/
noncomputable def paradiagInnerRhs {n ℓ : ℕ} [NeZero ℓ] (L : Matrix (Fin n) (Fin ℓ) ℂ) :
    Fin n → ℂ :=
  L *ᵥ ((fourierMat ℓ)⁻¹ᵀ *ᵥ
    Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))

theorem paradiagInnerRhs_def {n ℓ : ℕ} [NeZero ℓ] (L : Matrix (Fin n) (Fin ℓ) ℂ) :
    paradiagInnerRhs L = L *ᵥ ((fourierMat ℓ)⁻¹ᵀ *ᵥ
      Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) := by rfl

/-- `paradiagInnerRhs L` simplifies to `L *ᵥ paradiagGamma ℓ`. -/
theorem paradiagInnerRhs_eq_mulVec_paradiagGamma {n ℓ : ℕ} [NeZero ℓ]
    (L : Matrix (Fin n) (Fin ℓ) ℂ) : paradiagInnerRhs L = L *ᵥ paradiagGamma ℓ := by
  rw [paradiagInnerRhs_def, inv_transpose_fourierMat_mulVec_single_last]

/-- `paradiagInnerRhs L` equals `Nᵀ *ᵥ L.vec`. -/
theorem paradiagInnerRhs_eq_transpose_paradiagN_mulVec {n ℓ : ℕ} [NeZero ℓ]
    (L : Matrix (Fin n) (Fin ℓ) ℂ) : paradiagInnerRhs L = (paradiagN ℓ n)ᵀ *ᵥ L.vec := by
  rw [paradiagInnerRhs_eq_mulVec_paradiagGamma, paradiagN_eq_rankOneBlockLift_gamma,
    transpose_rankOneBlockLift_mulVec_vec]

/-- Second parallel-in-time block solve: column `i` of `W` is `((1 - π_i) I_n + τ K)⁻¹ *ᵥ x`. -/
noncomputable def paradiagStepW {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (x : Fin n → ℂ) : Matrix (Fin n) (Fin ℓ) ℂ :=
  Matrix.of fun a i ↦ ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ x) a

theorem paradiagStepW_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (x : Fin n → ℂ) :
    paradiagStepW K τ ℓ x = Matrix.of fun a i ↦ ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ x) a := by rfl

@[simp, grind =]
theorem paradiagStepW_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (x : Fin n → ℂ) (a : Fin n) (i : Fin ℓ) :
    paradiagStepW K τ ℓ x a i = ((shiftedBlock K τ ℓ i)⁻¹ *ᵥ x) a := by rfl

/-- Final inverse-DFT reconstruction `U = (L - W) * F⁻ᵀ` in Algorithm 1. -/
noncomputable def paradiagReconU {n ℓ : ℕ} (L W : Matrix (Fin n) (Fin ℓ) ℂ) :
    Matrix (Fin n) (Fin ℓ) ℂ := (L - W) * (fourierMat ℓ)⁻¹ᵀ

theorem paradiagReconU_def {n ℓ : ℕ} (L W : Matrix (Fin n) (Fin ℓ) ℂ) :
    paradiagReconU L W = (L - W) * (fourierMat ℓ)⁻¹ᵀ := by rfl

/-- Right multiplication of `paradiagReconU L W` by `Fᵀ` recovers `L - W`. -/
theorem paradiagReconU_mul_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    (L W : Matrix (Fin n) (Fin ℓ) ℂ) : paradiagReconU L W * (fourierMat ℓ)ᵀ = L - W := by
  rw [paradiagReconU_def, Matrix.mul_assoc, transpose_inv_fourierMat_mul_transpose, Matrix.mul_one]

private lemma blockDiagLeft_mulVec_vec {n ℓ : ℕ}
    (B : Fin ℓ → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin ℓ) ℂ) :
    Matrix.blockDiagLeft B *ᵥ X.vec =
      (Matrix.of fun a i ↦ (B i *ᵥ fun b ↦ X b i) a).vec := by
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagLeft_apply, ↓reduceIte, Matrix.vec, Matrix.of_apply]; rfl
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hj]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma paradiagBlockP_mulVec_stepL {n ℓ : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    paradiagBlockP K τ ℓ *ᵥ (paradiagStepL K τ R).vec =
      (R.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec := by
  rw [paradiagBlockP_eq_blockDiagLeft, blockDiagLeft_mulVec_vec, Matrix.vec_inj]; ext a i
  have hdet := (shiftedBlock K τ ℓ i).isUnit_iff_isUnit_det.mp (hP i)
  have hcol : (fun b ↦ paradiagStepL K τ R b i) =
      (shiftedBlock K τ ℓ i)⁻¹ *ᵥ fun b ↦ (R.map Complex.ofReal * (fourierMat ℓ)ᵀ) b i := rfl
  rw [Matrix.of_apply, hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

private lemma paradiagBlockP_mulVec_stepW {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (x : Fin n → ℂ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) :
    paradiagBlockP K τ ℓ *ᵥ (paradiagStepW K τ ℓ x).vec = paradiagM ℓ n *ᵥ x := by
  rw [paradiagBlockP_eq_blockDiagLeft, blockDiagLeft_mulVec_vec,
    paradiagM_eq_rankOneBlockLift_ones, rankOneBlockLift_mulVec, Matrix.vec_inj]; ext a i
  have hdet := (shiftedBlock K τ ℓ i).isUnit_iff_isUnit_det.mp (hP i)
  have hcol : (fun b ↦ paradiagStepW K τ ℓ x b i) = (shiftedBlock K τ ℓ i)⁻¹ *ᵥ x := rfl
  rw [Matrix.of_apply, Matrix.of_apply, mul_one, hcol, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma transpose_paradiagN_mulVec_stepW {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (x : Fin n → ℂ) :
    (paradiagN ℓ n)ᵀ *ᵥ (paradiagStepW K τ ℓ x).vec = innerOperator K τ ℓ *ᵥ x - x := by
  rw [paradiagN_eq_rankOneBlockLift_gamma, transpose_rankOneBlockLift_mulVec_vec]; ext a
  rw [Pi.sub_apply, innerOperator_def, Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec,
    add_sub_cancel_left, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, paradiagStepW_apply, mul_comm]

/-- Woodbury formula on the vectorized transformed system: when `P` and `J_ℓ` are invertible,
`(P + M Nᵀ)⁻¹ *ᵥ (R Fᵀ).vec = (L - W).vec` for `x = J_ℓ⁻¹ *ᵥ b`. -/
theorem paradiag_smw_woodbury_vec {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) (hJ : IsUnit (innerOperator K τ ℓ)) :
    let L := paradiagStepL K τ R
    let W := paradiagStepW K τ ℓ ((innerOperator K τ ℓ)⁻¹ *ᵥ paradiagInnerRhs L)
    (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ)⁻¹ *ᵥ
        (R.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec = (L - W).vec := by
  dsimp only
  set P := paradiagBlockP K τ ℓ; set M := paradiagM ℓ n; set N := paradiagN ℓ n
  set L := paradiagStepL K τ R; set b := paradiagInnerRhs L
  set W := paradiagStepW K τ ℓ ((innerOperator K τ ℓ)⁻¹ *ᵥ b)
  have hPunit : IsUnit P := (isUnit_paradiagBlockP_iff K τ ℓ).mpr hP
  have hPdet := P.isUnit_iff_isUnit_det.mp hPunit
  have hCunit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) + Nᵀ * P⁻¹ * M) := by
    rwa [one_add_paradiagN_transpose_inv_P_mul_M K τ hP]
  have hLvec : P⁻¹ *ᵥ (R.map Complex.ofReal * (fourierMat ℓ)ᵀ).vec = L.vec := by
    rw [← paradiagBlockP_mulVec_stepL K τ R hP, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
  have hWvec : P⁻¹ *ᵥ (M *ᵥ ((innerOperator K τ ℓ)⁻¹ *ᵥ b)) = W.vec := by
    rw [← paradiagBlockP_mulVec_stepW K τ ((innerOperator K τ ℓ)⁻¹ *ᵥ b) hP, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec]
  rw [Matrix.woodbury_inv_add_mul hPunit hCunit,
    one_add_paradiagN_transpose_inv_P_mul_M K τ hP, Matrix.sub_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [hLvec, ← paradiagInnerRhs_eq_transpose_paradiagN_mulVec, hWvec, Matrix.vec_sub]

/-- Exact all-at-once residual identity for Algorithm 1: for any `x_m` with `r_m = J_ℓ *ᵥ x_m - b`,
the reconstructed `U = (L - W) F⁻ᵀ` satisfies `(I + τ K) U - U Σ₁ᵀ - R = - r_m e₀ᵀ`. -/
theorem paradiag_smw_residual {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i)) (x_m : Fin n → ℂ) :
    let L := paradiagStepL K τ R
    let r_m := innerOperator K τ ℓ *ᵥ x_m - paradiagInnerRhs L
    let U := paradiagReconU L (paradiagStepW K τ ℓ x_m)
    (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ - R.map Complex.ofReal =
      - Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ)) := by
  dsimp only
  set L := paradiagStepL K τ R; set b := paradiagInnerRhs L
  set r_m := innerOperator K τ ℓ *ᵥ x_m - b; set W := paradiagStepW K τ ℓ x_m
  set U := paradiagReconU L W
  have hMr : paradiagM ℓ n *ᵥ r_m =
      (Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ)) * (fourierMat ℓ)ᵀ).vec := by
    rw [paradiagM_eq_rankOneBlockLift_ones, rankOneBlockLift_mulVec,
      Matrix.vecMulVec_mul, vecMul_single_zero_fourierMat_transpose]; rfl
  have hKron :
      (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ (U * (fourierMat ℓ)ᵀ).vec =
        ((R.map Complex.ofReal - Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ))) *
          (fourierMat ℓ)ᵀ).vec := by
    rw [paradiagReconU_mul_transpose_fourierMat, Matrix.sub_mul]
    simp only [Matrix.vec_sub]
    rw [← hMr, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, paradiagBlockP_mulVec_stepL K τ R hP,
      paradiagBlockP_mulVec_stepW K τ x_m hP, ← paradiagInnerRhs_eq_transpose_paradiagN_mulVec,
      transpose_paradiagN_mulVec_stepW]
    dsimp only [b, r_m]
    simp only [Matrix.mulVec_sub]
    abel
  have heq := (kronecker_beAllAtOnce_eq K τ U
    (R.map Complex.ofReal - Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ)))).mp hKron
  rw [heq]; abel

/-- Exactness and uniqueness of Algorithm 1 via Woodbury: under block invertibility and `J_ℓ`
invertibility, for `J_ℓ *ᵥ x = b`, `U = (L - W) F⁻ᵀ` is the unique solution to
`(I + τ K) U - U Σ₁ᵀ = R`. -/
theorem paradiag_smw_exact {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hJ : IsUnit (innerOperator K τ ℓ)) {x : Fin n → ℂ}
    (hx : innerOperator K τ ℓ *ᵥ x = paradiagInnerRhs (paradiagStepL K τ R)) :
    let U := paradiagReconU (paradiagStepL K τ R) (paradiagStepW K τ ℓ x)
    ((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal) ∧
      ∀ U' : Matrix (Fin n) (Fin ℓ) ℂ,
        (1 + (τ : ℂ) • K.map Complex.ofReal) * U' -
            U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal →
          U' = U := by
  dsimp only
  set L := paradiagStepL K τ R; set U := paradiagReconU L (paradiagStepW K τ ℓ x)
  have hres := paradiag_smw_residual K τ R hP x; dsimp only at hres
  have hr0 : innerOperator K τ ℓ *ᵥ x - paradiagInnerRhs L = 0 := sub_eq_zero.mpr hx
  rw [hr0, Matrix.zero_vecMulVec, neg_zero] at hres
  have hsol : (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
      U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal :=
    sub_eq_zero.mp hres
  refine ⟨hsol, fun U' hU' ↦ ?_⟩
  have hK : (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ
      (U' * (fourierMat ℓ)ᵀ).vec =
      (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ) *ᵥ
        (U * (fourierMat ℓ)ᵀ).vec := by
    rw [(kronecker_beAllAtOnce_eq K τ U' (R.map Complex.ofReal)).mpr hU',
      (kronecker_beAllAtOnce_eq K τ U (R.map Complex.ofReal)).mpr hsol]
  have hdet := (paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ).isUnit_iff_isUnit_det.mp
    ((isUnit_paradiagBlockP_add_mul_iff K τ hP).mpr hJ)
  have hvec : (U' * (fourierMat ℓ)ᵀ).vec = (U * (fourierMat ℓ)ᵀ).vec := by
    have hinv := congrArg ((paradiagBlockP K τ ℓ + paradiagM ℓ n * (paradiagN ℓ n)ᵀ)⁻¹ *ᵥ ·) hK
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using hinv
  exact cancel_right_transpose_fourierMat (Matrix.vec_inj.mp hvec)

/-- Real-valued solution corollary: under the hypotheses of `paradiag_smw_exact`, `U` has zero
imaginary part and `U.map Complex.re` is the unique real solution to `(1 + τ • K) U - U Σ₁ᵀ = R`.
-/
theorem paradiag_smw_exact_real {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (shiftedBlock K τ ℓ i))
    (hJ : IsUnit (innerOperator K τ ℓ)) {x : Fin n → ℂ}
    (hx : innerOperator K τ ℓ *ᵥ x = paradiagInnerRhs (paradiagStepL K τ R)) :
    let U := paradiagReconU (paradiagStepL K τ R) (paradiagStepW K τ ℓ x)
    let Ureal : Matrix (Fin n) (Fin ℓ) ℝ := U.map Complex.re
    U = Ureal.map Complex.ofReal ∧
      ((1 + τ • K) * Ureal - Ureal * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R) ∧
      ∀ U' : Matrix (Fin n) (Fin ℓ) ℝ,
        (1 + τ • K) * U' - U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R →
          U' = Ureal := by
  set U := paradiagReconU (paradiagStepL K τ R) (paradiagStepW K τ ℓ x)
  obtain ⟨hsol, huniq⟩ := paradiag_smw_exact K τ R hP hJ hx
  change (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
      U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal at hsol
  change ∀ U' : Matrix (Fin n) (Fin ℓ) ℂ, (1 + (τ : ℂ) • K.map Complex.ofReal) * U' -
      U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal →
    U' = U at huniq
  have hconj_sol :
      (1 + (τ : ℂ) • K.map Complex.ofReal) * U.map (starRingEnd ℂ) -
          U.map (starRingEnd ℂ) * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ =
        R.map Complex.ofReal := by
    ext a j
    have hij := congrArg star (congrFun (congrFun hsol a) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, TauCeti.superdiagonalShift_apply,
      apply_ite (starRingEnd ℂ)] using hij
  have hreal : U = (U.map Complex.re).map Complex.ofReal := by
    have hU_conj := huniq (U.map (starRingEnd ℂ)) hconj_sol
    ext a j; exact (Complex.conj_eq_iff_re.mp (congrFun (congrFun hU_conj a) j)).symm
  have hre_sol : (1 + τ • K) * U.map Complex.re -
      U.map Complex.re * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R := by
    rw [hreal] at hsol
    have hmap : ((1 + τ • K) * U.map Complex.re -
        U.map Complex.re * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ).map
        Complex.ofReal = R.map Complex.ofReal := by rw [map_ofReal_beOp, hsol]
    ext a j; exact Complex.ofReal_inj.mp (congrFun (congrFun hmap a) j)
  refine ⟨hreal, hre_sol, fun U' hU' ↦ ?_⟩
  have heq := huniq (U'.map Complex.ofReal) (by rw [← map_ofReal_beOp, hU'])
  rw [hreal] at heq; ext a j; exact Complex.ofReal_inj.mp (congrFun (congrFun heq a) j)

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive `n = 2, ℓ = 2` non-vacuity witness for `K = diag(1, 2)`, `τ = 1`, `u₀ = [1, 0]`,
and `f = [0, 1]`. -/
theorem paradiag_smw_fin_two_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
    let R := beRhs (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      (fun _ (j : Fin 2) ↦ if j = 1 then 1 else 0) 1
    (∀ i : Fin 2, IsUnit (shiftedBlock K 1 2 i)) ∧ IsUnit (innerOperator K 1 2) ∧
      ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 ∧
        (1 + (1 : ℝ) • K) * U - U * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = R := by
  dsimp only; set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
  set R := beRhs (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    (fun _ (j : Fin 2) ↦ if j = 1 then 1 else 0) 1
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def]
    simp only [Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hB0 : shiftedBlock K 1 2 0 = Matrix.diagonal (fun i : Fin 2 ↦ (i : ℂ) + 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hB1 : shiftedBlock K 1 2 1 = Matrix.diagonal (fun i : Fin 2 ↦ (i : ℂ) + 3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, hpi1] <;> norm_num
  have hB0_inv : (shiftedBlock K 1 2 0)⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ ((i : ℂ) + 1)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [hB0, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB1_inv : (shiftedBlock K 1 2 1)⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ ((i : ℂ) + 3)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [hB1, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hP0 : IsUnit (shiftedBlock K 1 2 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, hB0, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hP1 : IsUnit (shiftedBlock K 1 2 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, hB1, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hP : ∀ i : Fin 2, IsUnit (shiftedBlock K 1 2 i) := fun i ↦ by
    fin_cases i; exacts [hP0, hP1]
  have hJ : IsUnit (innerOperator K 1 2) := by
    have hJ_eq : innerOperator K 1 2 = Matrix.diagonal (fun i : Fin 2 ↦
        1 + (2 : ℂ)⁻¹ * ((i : ℂ) + 1)⁻¹ - (2 : ℂ)⁻¹ * ((i : ℂ) + 3)⁻¹) := by
      rw [innerOperator_def, Fin.sum_univ_two, paradiagGamma_def, paradiagGamma_def,
        paradiagEig_zero, hpi1, hB0_inv, hB1_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.isUnit_iff_isUnit_det, hJ_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hJdet := (innerOperator K 1 2).isUnit_iff_isUnit_det.mp hJ
  have hx : innerOperator K 1 2 *ᵥ ((innerOperator K 1 2)⁻¹ *ᵥ paradiagInnerRhs
      (paradiagStepL K 1 R)) = paradiagInnerRhs (paradiagStepL K 1 R) := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJdet]
  obtain ⟨_, hre, _⟩ := paradiag_smw_exact_real K 1 R hP hJ hx
  refine ⟨hP, hJ, _, fun h0 ↦ ?_, hre⟩
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hre
  have hR00 := congrFun (congrFun hre 0) 0; simp [R] at hR00

/-- Negative `n = 2, ℓ = 2` sharpness witness: for `K = -I₂` and `τ = 1`, every block
`shiftedBlock K 1 2 i` is invertible, yet `J₂ = 0` is singular and uniqueness fails. -/
theorem paradiag_smw_singular_innerOperator_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := -1
    (∀ i : Fin 2, IsUnit (shiftedBlock K 1 2 i)) ∧ innerOperator K 1 2 = 0 ∧
      ¬ IsUnit (innerOperator K 1 2) ∧ ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 ∧
        (1 + (1 : ℝ) • K) * U - U * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0 := by
  dsimp only; set K : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hB (i : Fin 2) :
      shiftedBlock K 1 2 i = (-paradiagEig 2 i) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    by_cases h : a = b
    · simp [K, h]; ring
    · simp [K, h]
  have hP : ∀ i : Fin 2, IsUnit (shiftedBlock K 1 2 i) := fun i ↦ by
    rw [hB i]; exact ⟨⟨(-paradiagEig 2 i) • 1, (-(paradiagEig 2 i)⁻¹) • 1,
      by simp [paradiagEig_ne_zero 2 i], by simp [paradiagEig_ne_zero 2 i]⟩, rfl⟩
  have hBinv (i : Fin 2) : (shiftedBlock K 1 2 i)⁻¹ =
      (-(paradiagEig 2 i)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_; rw [hB i]; simp [paradiagEig_ne_zero 2 i]
  have hJ0 : innerOperator K 1 2 = 0 := by
    rw [innerOperator_def]
    have hterm (i : Fin 2) : paradiagGamma 2 i • (shiftedBlock K 1 2 i)⁻¹ =
        (-(2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hBinv i, paradiagGamma_def, smul_smul, mul_neg]; simp [paradiagEig_ne_zero 2 i]
    simp_rw [hterm, Fin.sum_univ_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  refine ⟨hP, hJ0, by rw [hJ0]; exact not_isUnit_zero,
    Matrix.of fun a j ↦ if (j : ℕ) = 1 then 1 else 0, ?_, ?_⟩
  · intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01
  · ext a j; fin_cases a <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, TauCeti.superdiagonalShift_apply]

end Papers.arxiv_2304_12597
