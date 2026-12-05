module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arne Bouillon, Giovanni Samaey, and Karl Meerbergen, "On Generalized Preconditioners for
Time-Parallel Parabolic Optimal Control", arXiv:2302.06406, https://arxiv.org/abs/2302.06406
(published in SIAM J. Sci. Comput., 2024, https://doi.org/10.1137/23m1553194). Original paper
copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_06406/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2302_06406.TrackingRoots

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import Mathlib.Data.Matrix.Block

/-!
# Analytic Eigenvalues and Diagonalizability for Tracking-Type ParaDiag Preconditioners

This module formalizes the exact analytic spectrum, discrete Fourier cosine-sum identities, and
complex diagonalizability of the scalar `2n × 2n` tracking-type ParaDiag preconditioned systems
with parameter `α ∈ {1, -1}` and implicit-Euler time discretization under standard Lean axioms.

## Main declarations

- `trackC`, `trackScalarP`, `trackScalarR`, `trackG`, `trackH`, `trackC_def`, `trackScalarP_def`,
  `trackScalarR_def`, `trackG_def`, `trackH_def`, `trackScalarP_zero_eq_add_trackScalarR`,
  `posDef_trackG`, `isUnit_trackG`, `transpose_trackG`, `transpose_trackH`: scalar `n × n`
  α-circulant time-stepping block, normal Schur block `G = ψ² I + C(α) C(α)ᵀ` and scaled inverse
  `H = ψ G⁻¹`, and `2n × 2n` block preconditioner and perturbation matrices.
- `trackBetaAngle`, `trackCosDenom`, `trackCosDenom_pos`, `trackH00CosSum`, `trackH0EndCosSum`,
  `trackDFTUnitary`, `trackG_map_ofReal_diagonalization`, `trackH_map_ofReal_diagonalization`,
  `trackH_diag_eq_trackH00CosSum`, `trackH_zero_zero_eq_trackH00CosSum`,
  `trackH_last_last_eq_trackH00CosSum`, `trackH_zero_last_eq_trackH0EndCosSum`,
  `trackH_last_zero_eq_trackH0EndCosSum`, `im_trackH0EndCosSum_eq_zero`,
  `trackH_zero_last_eq_re_trackH0EndCosSum`, `trackH00CosSum_neg_one_eq`,
  `trackH0EndCosSum_neg_one_eq`, `trackH_neg_one_zero_zero_eq`, `trackH_neg_one_zero_last_eq`:
  radial DFT diagonalization of `G` and `H`, corner-entry cosine-sum identities, and `2n`
  frequency-interleaving doubling formulas.
- `isUnit_trackScalarP`, `charpoly_trackScalar_perturbation`,
  `spectrum_trackScalar_perturbation`, `inv_trackScalarP_mul_zero_eq_one_add`,
  `spectrum_trackScalar_preconditioned`: invertibility, characteristic polynomial factorization,
  and exact spectrum `{1, 1 + ω₁, 1 + ω₂}` for `α ∈ {1, -1}`, `φ ≠ 0`, `ψ ≠ 0`.
- `exists_diagonalization_trackScalar_preconditioned`: complex diagonalizability of
  `((trackScalarP n (-1) φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal` for `3 < n`,
  `0 < φ < 1`, and `ψ ≠ 0`.

## Source correspondence

Corresponds to `arXiv:2302.06406`:
- `src/pd-track/anal.tex`:
  `trackC`, `trackScalarP`, `trackScalarR`, `charpoly_trackScalar_perturbation`,
  `spectrum_trackScalar_perturbation`, `spectrum_trackScalar_preconditioned`.
- `src/apdx-pdte.tex`:
  `trackG`, `trackH`, `trackG_map_ofReal_diagonalization`, `trackH_map_ofReal_diagonalization`,
  `trackH_zero_zero_eq_trackH00CosSum`, `trackH_last_last_eq_trackH00CosSum`,
  `trackH_zero_last_eq_trackH0EndCosSum`, `trackH_last_zero_eq_trackH0EndCosSum`,
  `trackH00CosSum_neg_one_eq`, `trackH0EndCosSum_neg_one_eq`, `trackH_neg_one_zero_zero_eq`,
  `trackH_neg_one_zero_last_eq`, and `exists_diagonalization_trackScalar_preconditioned`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_06406

/-! ### Section 1: Scalar tracking-type ParaDiag matrices -/

/-- The scalar `n × n` α-circulant time-stepping block `C(α) = I - φ S_α`. -/
def trackC (n : ℕ) (α φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - φ • Matrix.twistedShift n α
theorem trackC_def (n : ℕ) (α φ : ℝ) :
    trackC n α φ = 1 - φ • Matrix.twistedShift n α := by rfl

/-- Entrywise formula for `trackC n α φ`. -/
@[simp, grind =]
theorem trackC_apply (n : ℕ) (α φ : ℝ) (i j : Fin n) :
    trackC n α φ i j = (if i = j then 1 else 0) -
      φ * (if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α else 0) := by
  simp [trackC_def, Matrix.one_apply]

/-- The scalar `2n × 2n` tracking-type ParaDiag preconditioner block matrix
`P(α) = [[C(α), ψ I], [-ψ I, C(α)ᵀ]]`. -/
def trackScalarP (n : ℕ) (α φ ψ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (trackC n α φ) (ψ • 1) (-(ψ • 1)) (trackC n α φ)ᵀ
theorem trackScalarP_def (n : ℕ) (α φ ψ : ℝ) : trackScalarP n α φ ψ =
    Matrix.fromBlocks (trackC n α φ) (ψ • 1) (-(ψ • 1)) (trackC n α φ)ᵀ := by rfl

/-- The scalar `2n × 2n` perturbation matrix `R = A - P(α)` with corner entries `α φ` in the
top-left and bottom-right blocks. -/
def trackScalarR (n : ℕ) (α φ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)) 0 0
    (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n))ᵀ
theorem trackScalarR_def (n : ℕ) (α φ : ℝ) : trackScalarR n α φ =
    Matrix.fromBlocks (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)) 0 0
      (φ • (Matrix.twistedShift n α - Matrix.subdiagShift n))ᵀ := by rfl

/-- Perturbation decomposition
`trackScalarP n 0 φ ψ = trackScalarP n α φ ψ + trackScalarR n α φ`. -/
theorem trackScalarP_zero_eq_add_trackScalarR (n : ℕ) (α φ ψ : ℝ) :
    trackScalarP n 0 φ ψ = trackScalarP n α φ ψ + trackScalarR n α φ := by
  rw [trackScalarP_def, trackScalarP_def, trackScalarR_def, Matrix.fromBlocks_add]
  congr 1
  · simp [trackC_def, smul_sub]
  · simp
  · simp
  · rw [← Matrix.transpose_add]; congr 1; simp [trackC_def, smul_sub]

/-- Symmetric α-circulant Schur-complement block `G = ψ² I + C(α) C(α)ᵀ`. -/
def trackG (n : ℕ) (α φ ψ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ψ ^ 2 • 1 + trackC n α φ * (trackC n α φ)ᵀ
theorem trackG_def (n : ℕ) (α φ ψ : ℝ) :
    trackG n α φ ψ = ψ ^ 2 • 1 + trackC n α φ * (trackC n α φ)ᵀ := by rfl

/-- Scaled inverse block `H = ψ G⁻¹ = ψ (ψ² I + C(α) C(α)ᵀ)⁻¹`. -/
noncomputable def trackH (n : ℕ) (α φ ψ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ψ • (trackG n α φ ψ)⁻¹
theorem trackH_def (n : ℕ) (α φ ψ : ℝ) : trackH n α φ ψ = ψ • (trackG n α φ ψ)⁻¹ := by rfl

/-- For `ψ ≠ 0`, the Schur-complement matrix `trackG n α φ ψ` is strictly positive definite. -/
theorem posDef_trackG (n : ℕ) (α φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    (trackG n α φ ψ).PosDef := by
  rw [trackG_def]
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have h2 : (trackC n α φ * (trackC n α φ)ᵀ).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (trackC n α φ)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.posDef_smul_add_of_posDef_of_posSemidef Matrix.PosDef.one h2 (sq_pos_of_ne_zero hψ)

/-- For `ψ ≠ 0`, `trackG n α φ ψ` is invertible. -/
theorem isUnit_trackG (n : ℕ) (α φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) : IsUnit (trackG n α φ ψ) :=
  (posDef_trackG n α φ hψ).isUnit

/-- Symmetry `(trackG n α φ ψ)ᵀ = trackG n α φ ψ`. -/
@[simp] theorem transpose_trackG (n : ℕ) (α φ ψ : ℝ) : (trackG n α φ ψ)ᵀ = trackG n α φ ψ := by
  simp [trackG_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Symmetry `(trackH n α φ ψ)ᵀ = trackH n α φ ψ`. -/
@[simp] theorem transpose_trackH (n : ℕ) (α φ ψ : ℝ) : (trackH n α φ ψ)ᵀ = trackH n α φ ψ := by
  rw [trackH_def, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, transpose_trackG]

/-! ### Section 2: Radial DFT diagonalization of `G, H` and cosine-sum doubling identities -/

/-- Spectral angle `β_j(α, n)`: `2 j π / n` for `α = 1`, and `2 (j + 1/2) π / n` otherwise. -/
noncomputable def trackBetaAngle (α : ℝ) (n j : ℕ) : ℝ :=
  if α = 1 then 2 * (j : ℝ) * Real.pi / (n : ℝ) else 2 * ((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)
theorem trackBetaAngle_def (α : ℝ) (n j : ℕ) : trackBetaAngle α n j =
    if α = 1 then 2 * (j : ℝ) * Real.pi / (n : ℝ)
    else 2 * ((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by rfl

/-- Spectral symbol `d(β) = 1 + φ² + ψ² - 2 φ cos β` of `trackG n α φ ψ`. -/
noncomputable def trackCosDenom (φ ψ β : ℝ) : ℝ := 1 + φ ^ 2 + ψ ^ 2 - 2 * φ * Real.cos β
theorem trackCosDenom_def (φ ψ β : ℝ) :
    trackCosDenom φ ψ β = 1 + φ ^ 2 + ψ ^ 2 - 2 * φ * Real.cos β := by rfl

/-- Strict positivity of the spectral symbol `trackCosDenom φ ψ β` whenever `ψ ≠ 0`. -/
theorem trackCosDenom_pos (φ : ℝ) {ψ : ℝ} (β : ℝ) (hψ : ψ ≠ 0) : 0 < trackCosDenom φ ψ β := by
  have hid : trackCosDenom φ ψ β =
      (1 - φ * Real.cos β) ^ 2 + φ ^ 2 * Real.sin β ^ 2 + ψ ^ 2 := by
    rw [trackCosDenom_def]; linear_combination -φ ^ 2 * Real.cos_sq_add_sin_sq β
  have hψ2 : 0 < ψ ^ 2 := sq_pos_of_ne_zero hψ
  rw [hid]; positivity

/-- Discrete Fourier cosine-sum expression `(ψ / n) ∑_{j=0}^{n-1} d(β_j(α, n))⁻¹` for the diagonal
entries of `trackH n α φ ψ`. -/
noncomputable def trackH00CosSum (α φ ψ : ℝ) (n : ℕ) : ℝ :=
  (ψ / (n : ℝ)) * ∑ j ∈ Finset.range n, (trackCosDenom φ ψ (trackBetaAngle α n j))⁻¹
theorem trackH00CosSum_def (α φ ψ : ℝ) (n : ℕ) : trackH00CosSum α φ ψ n =
    (ψ / (n : ℝ)) * ∑ j ∈ Finset.range n, (trackCosDenom φ ψ (trackBetaAngle α n j))⁻¹ := by rfl

/-- Discrete Fourier exponential-sum expression
`α (ψ / n) ∑_{j=0}^{n-1} exp(-i β_j(α, n)) d(β_j(α, n))⁻¹` for the off-diagonal corner entries of
`trackH n α φ ψ`. -/
noncomputable def trackH0EndCosSum (α φ ψ : ℝ) (n : ℕ) : ℂ :=
  ((α * ψ / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n,
    Complex.exp (-((trackBetaAngle α n j : ℂ) * Complex.I)) *
      ((trackCosDenom φ ψ (trackBetaAngle α n j) : ℂ))⁻¹
theorem trackH0EndCosSum_def (α φ ψ : ℝ) (n : ℕ) : trackH0EndCosSum α φ ψ n =
    ((α * ψ / (n : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range n,
      Complex.exp (-((trackBetaAngle α n j : ℂ) * Complex.I)) *
        ((trackCosDenom φ ψ (trackBetaAngle α n j) : ℂ))⁻¹ := by rfl

private noncomputable def trackTwistRoot (n : ℕ) (α : ℝ) : ℂ :=
  if α = 1 then 1 else Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Unitary twisted-DFT matrix `F_n Γ_α` diagonalizing `trackC`, `trackG`, and `trackH` for
`α ∈ {1, -1}`. -/
noncomputable def trackDFTUnitary (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.posDFTMatrix n * Matrix.diagonal (fun j : Fin n ↦ trackTwistRoot n α ^ (j : ℕ))
theorem trackDFTUnitary_def (n : ℕ) (α : ℝ) : trackDFTUnitary n α = Matrix.posDFTMatrix n *
    Matrix.diagonal (fun j : Fin n ↦
      (if α = 1 then 1 else Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) ^
        (j : ℕ)) := by rfl

private lemma star_mul_exp_ofReal_mul_I (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma star_mul_trackTwistRoot (n : ℕ) (α : ℝ) :
    star (trackTwistRoot n α) * trackTwistRoot n α = 1 := by
  dsimp [trackTwistRoot]; split_ifs; · simp
  · exact star_mul_exp_ofReal_mul_I _

private lemma trackTwistRoot_pow_self {n : ℕ} [NeZero n] {α : ℝ} (hα : α = 1 ∨ α = -1) :
    trackTwistRoot n α ^ n = (α : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rcases hα with rfl | rfl
  · simp [trackTwistRoot]
  · simp only [trackTwistRoot, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, ← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hnC], Complex.exp_pi_mul_I]; norm_num

private lemma trackTwistRoot_mul_exp {n : ℕ} {α : ℝ} (hα : α = 1 ∨ α = -1) (k : ℕ) :
    trackTwistRoot n α * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      Complex.exp ((trackBetaAngle α n k : ℂ) * Complex.I) := by
  rcases hα with rfl | rfl
  · simp only [trackTwistRoot, trackBetaAngle_def, ↓reduceIte, one_mul]; congr 1; push_cast; ring
  · simp only [trackTwistRoot, trackBetaAngle_def, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
      ← Complex.exp_add]; congr 1; push_cast; ring

private lemma trackDFTUnitary_conjTranspose_mul_self (n : ℕ) [NeZero n] (α : ℝ) :
    (trackDFTUnitary n α)ᴴ * trackDFTUnitary n α = 1 := by
  have hΓ : (Matrix.diagonal (fun j : Fin n ↦ trackTwistRoot n α ^ (j : ℕ)))ᴴ *
      Matrix.diagonal (fun j : Fin n ↦ trackTwistRoot n α ^ (j : ℕ)) = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply, star_pow, ← mul_pow,
      star_mul_trackTwistRoot, one_pow]
  rw [show trackDFTUnitary n α = Matrix.posDFTMatrix n *
      Matrix.diagonal (fun j : Fin n ↦ trackTwistRoot n α ^ (j : ℕ)) from rfl,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.posDFTMatrix n)ᴴ,
    Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul, hΓ]

private lemma trackDFTUnitary_mul_conjTranspose_self (n : ℕ) [NeZero n] (α : ℝ) :
    trackDFTUnitary n α * (trackDFTUnitary n α)ᴴ = 1 :=
  mul_eq_one_comm.mp (trackDFTUnitary_conjTranspose_mul_self n α)

private lemma trackDFTUnitary_mul_twistedShift {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α = 1 ∨ α = -1) :
    trackDFTUnitary n α * (Matrix.twistedShift n α).map Complex.ofReal =
      Matrix.diagonal (fun k : Fin n ↦ Complex.exp ((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)) *
        trackDFTUnitary n α := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext k j; rw [Matrix.mul_apply, Matrix.diagonal_mul]
  change ∑ m : Fin n,
      (Matrix.posDFTMatrix n * Matrix.diagonal (fun l : Fin n ↦ trackTwistRoot n α ^ (l : ℕ))) k m *
        ((Matrix.twistedShift n α).map Complex.ofReal) m j =
    Complex.exp ((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I) *
      (Matrix.posDFTMatrix n * Matrix.diagonal (fun l : Fin n ↦ trackTwistRoot n α ^ (l : ℕ))) k j
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.twistedShift_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [↓reduceIte, Complex.ofReal_one, mul_one, Matrix.posDFTMatrix_apply, pow_succ',
        ← trackTwistRoot_mul_exp hα (k : ℕ)]
      rw [show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    · intro m _ hm; simp only [show (m : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hm (Fin.ext h),
        show ¬((m : ℕ) = 0 ∧ (j : ℕ) + 1 = n) from fun h ↦ by omega,
        ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hjN : (j : ℕ) + 1 = n := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos n⟩]
    · simp only [hjN, (NeZero.ne n).symm, ↓reduceIte, Matrix.posDFTMatrix_apply, true_and,
        Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, pow_zero,
        ← trackTwistRoot_mul_exp hα (k : ℕ)]
      have hpow : trackTwistRoot n α * trackTwistRoot n α ^ (j : ℕ) = (α : ℂ) := by
        rw [← pow_succ', hjN, trackTwistRoot_pow_self hα]
      have hjC : (j : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hjN
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ)) = 1 := by
        rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hnC]; linear_combination (k : ℂ) * hjC, Complex.exp_nat_mul_two_pi_mul_I]
      rw [← hpow]; linear_combination ((Real.sqrt n : ℂ)⁻¹) * trackTwistRoot n α *
        trackTwistRoot n α ^ (j : ℕ) * hexp.symm
    · intro m _ hm; simp only [show (m : ℕ) ≠ (j : ℕ) + 1 by have := m.isLt; omega,
        show ¬((m : ℕ) = 0 ∧ (j : ℕ) + 1 = n) from fun h ↦ hm (Fin.ext h.1),
        ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Unitary radial DFT diagonalization of `(trackG n α φ ψ).map Complex.ofReal` for `n ≠ 0` and
`α ∈ {1, -1}`. -/
theorem trackG_map_ofReal_diagonalization {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α = 1 ∨ α = -1) (φ ψ : ℝ) :
    (trackG n α φ ψ).map Complex.ofReal = (trackDFTUnitary n α)ᴴ *
      Matrix.diagonal (fun k : Fin n ↦
        (trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ)) * trackDFTUnitary n α := by
  let U := trackDFTUnitary n α
  let ω : Fin n → ℂ := fun k ↦ Complex.exp ((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)
  let Cc := (trackC n α φ).map Complex.ofReal
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hU1 : Uᴴ * U = 1 := trackDFTUnitary_conjTranspose_mul_self n α
  have hU2 : U * Uᴴ = 1 := trackDFTUnitary_mul_conjTranspose_self n α
  have hUSUt : U * (Matrix.twistedShift n α).map Complex.ofReal * Uᴴ = Matrix.diagonal ω := by
    rw [trackDFTUnitary_mul_twistedShift hα, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have hCc_eq : Cc = 1 - (φ : ℂ) • (Matrix.twistedShift n α).map Complex.ofReal := by
    ext i j; simp only [Cc, trackC_def, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]; split_ifs <;> simp
  have hUCUt : U * Cc * Uᴴ = Matrix.diagonal (fun k ↦ 1 - (φ : ℂ) * ω k) := by
    rw [hCc_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU2, hUSUt]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hUCtUt : U * Ccᴴ * Uᴴ = Matrix.diagonal (fun k ↦ star (1 - (φ : ℂ) * ω k)) := by
    have h := congrArg Matrix.conjTranspose hUCUt
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose, Pi.star_def] using h
  have hGC : (trackG n α φ ψ).map Complex.ofReal = (ψ : ℂ) ^ 2 • 1 + Cc * Ccᴴ := by
    change f (trackG n α φ ψ) = (ψ : ℂ) ^ 2 • 1 + Cc * Ccᴴ; rw [trackG_def, map_add, map_mul]
    congr 1; · ext i j; by_cases hij : i = j <;> simp [f, hij]
    · congr 1; ext i j; simp [f, Cc, Matrix.conjTranspose_apply]
  have hUGUt : U * (trackG n α φ ψ).map Complex.ofReal * Uᴴ =
      Matrix.diagonal (fun k : Fin n ↦
        (trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ)) := by
    have hprod : (U * Cc * Uᴴ) * (U * Ccᴴ * Uᴴ) = U * (Cc * Ccᴴ) * Uᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    rw [hGC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU2, ← hprod, hUCUt, hUCtUt, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        ↓reduceIte, smul_eq_mul, mul_one]
      set β := trackBetaAngle α n (i : ℕ)
      have hω : ω i = (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I := by
        dsimp [ω, β]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsc : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq β
      rw [hω, RCLike.star_def]
      simp only [map_sub, map_one, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
        trackCosDenom_def, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf; rw [Complex.I_sq]; linear_combination (φ : ℂ) ^ 2 * hsc
    · simp [hij]
  rw [← hUGUt]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, Matrix.mul_one]

/-- Unitary radial DFT diagonalization of `(trackH n α φ ψ).map Complex.ofReal` for `n ≠ 0`,
`α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_map_ofReal_diagonalization {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α = 1 ∨ α = -1) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    (trackH n α φ ψ).map Complex.ofReal = (trackDFTUnitary n α)ᴴ *
      Matrix.diagonal (fun k : Fin n ↦
        (ψ : ℂ) * ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹) *
      trackDFTUnitary n α := by
  let U := trackDFTUnitary n α
  let d : Fin n → ℂ := fun k ↦ (trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ)
  let dinv : Fin n → ℂ := fun k ↦ (d k)⁻¹
  let G := trackG n α φ ψ
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hU1 : Uᴴ * U = 1 := trackDFTUnitary_conjTranspose_mul_self n α
  have hU2 : U * Uᴴ = 1 := trackDFTUnitary_mul_conjTranspose_self n α
  have hd_ne : ∀ k : Fin n, d k ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr (trackCosDenom_pos φ _ hψ).ne'
  have hleft : f G⁻¹ * f G = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp (isUnit_trackG n α φ hψ)),
      map_one]
  have hright : f G * (Uᴴ * Matrix.diagonal dinv * U) = 1 := by
    change G.map Complex.ofReal * (Uᴴ * Matrix.diagonal dinv * U) = 1
    rw [trackG_map_ofReal_diagonalization hα φ ψ]
    change (Uᴴ * Matrix.diagonal d * U) * (Uᴴ * Matrix.diagonal dinv * U) = 1
    have hdd : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [dinv, mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d), hdd, Matrix.one_mul, hU1]
  have hGinv : G⁻¹.map Complex.ofReal = Uᴴ * Matrix.diagonal dinv * U := by
    calc f G⁻¹ = f G⁻¹ * (f G * (Uᴴ * Matrix.diagonal dinv * U)) := by rw [hright, Matrix.mul_one]
      _ = Uᴴ * Matrix.diagonal dinv * U := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
  have hH : (trackH n α φ ψ).map Complex.ofReal = (ψ : ℂ) • G⁻¹.map Complex.ofReal := by
    ext i j; simp [trackH_def, G]
  rw [hH, hGinv, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2
  ext i j; by_cases hij : i = j <;> simp [hij, dinv, d]

private lemma star_trackDFTUnitary_mul_self {n : ℕ} (α : ℝ) (k i : Fin n) :
    star (trackDFTUnitary n α k i) * trackDFTUnitary n α k i = ((n : ℂ))⁻¹ := by
  set a : ℂ := ((Real.sqrt n : ℂ))⁻¹
  set b : ℂ := Complex.exp (((2 * Real.pi * (k : ℝ) * (i : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  set c : ℂ := trackTwistRoot n α ^ (i : ℕ)
  have hU : trackDFTUnitary n α k i = a * b * c := by
    change (Matrix.posDFTMatrix n *
      Matrix.diagonal (fun j : Fin n ↦ trackTwistRoot n α ^ (j : ℕ))) k i = a * b * c
    rw [Matrix.mul_diagonal, Matrix.posDFTMatrix_apply]
    dsimp only [a, b, c]; congr 2; congr 1; push_cast; ring
  have h1 : star a * a = ((n : ℂ))⁻¹ := by
    dsimp only [a]; rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have h2 : star b * b = 1 := star_mul_exp_ofReal_mul_I _
  have h3 : star c * c = 1 := by
    dsimp only [c]; rw [star_pow, ← mul_pow, star_mul_trackTwistRoot, one_pow]
  rw [hU, show star (a * b * c) * (a * b * c) = (star a * a) * (star b * b) * (star c * c) by
    simp only [star_mul]; ring, h1, h2, h3, mul_one, mul_one]

/-- Every diagonal entry `trackH n α φ ψ i i` of `H = ψ G⁻¹` equals `trackH00CosSum α φ ψ n`
for `n ≠ 0`, `α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_diag_eq_trackH00CosSum {n : ℕ} [NeZero n] {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) (i : Fin n) :
    trackH n α φ ψ i i = trackH00CosSum α φ ψ n := by
  apply Complex.ofReal_injective
  have hdiag := congrFun (congrFun (trackH_map_ofReal_diagonalization (n := n) hα φ hψ) i) i
  rw [Matrix.map_apply] at hdiag; rw [hdiag, Matrix.mul_apply, trackH00CosSum_def]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hterm : ∀ k : Fin n, star (trackDFTUnitary n α k i) *
      ((ψ : ℂ) * ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹) *
      trackDFTUnitary n α k i = ((ψ / (n : ℝ) : ℝ) : ℂ) *
      ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹ := fun k ↦ by
    set dk := ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹
    rw [show star (trackDFTUnitary n α k i) * ((ψ : ℂ) * dk) * trackDFTUnitary n α k i =
        (star (trackDFTUnitary n α k i) * trackDFTUnitary n α k i) * (ψ : ℂ) * dk by ring,
      star_trackDFTUnitary_mul_self α k i]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((trackCosDenom φ ψ (trackBetaAngle α n j) : ℂ))⁻¹) n]
  push_cast; rfl

/-- Top-left corner identity `H_{0,0}(α, n) = trackH00CosSum α φ ψ n` for `1 ≤ n`,
`α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_zero_zero_eq_trackH00CosSum {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) :
    trackH n α φ ψ ⟨0, hn⟩ ⟨0, hn⟩ = trackH00CosSum α φ ψ n := by
  have : NeZero n := ⟨by omega⟩
  exact trackH_diag_eq_trackH00CosSum hα hψ ⟨0, hn⟩

/-- Bottom-right corner identity `H_{n-1,n-1}(α, n) = trackH00CosSum α φ ψ n` for `1 ≤ n`,
`α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_last_last_eq_trackH00CosSum {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) :
    trackH n α φ ψ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = trackH00CosSum α φ ψ n := by
  have : NeZero n := ⟨by omega⟩
  exact trackH_diag_eq_trackH00CosSum hα hψ ⟨n - 1, by omega⟩

/-- Top-right corner identity `(H_{0,n-1}(α, n) : ℂ) = trackH0EndCosSum α φ ψ n` for `1 ≤ n`,
`α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_zero_last_eq_trackH0EndCosSum {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) :
    (trackH n α φ ψ ⟨0, hn⟩ ⟨n - 1, by omega⟩ : ℂ) = trackH0EndCosSum α φ ψ n := by
  have : NeZero n := ⟨by omega⟩
  let i0 : Fin n := ⟨0, hn⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have hcol : ∀ k : Fin n, trackDFTUnitary n α k iN =
      (α : ℂ) * Complex.exp (-((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)) *
        trackDFTUnitary n α k i0 := fun k ↦ by
    have hUS := congrFun (congrFun (trackDFTUnitary_mul_twistedShift (n := n) hα) k) iN
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at hUS
    have hiN : (iN : ℕ) + 1 = n := by dsimp [iN]; omega
    have hlhs : (∑ m : Fin n, trackDFTUnitary n α k m *
        ((Matrix.twistedShift n α).map Complex.ofReal) m iN) =
        trackDFTUnitary n α k i0 * (α : ℂ) := by
      rw [Finset.sum_eq_single i0]
      · simp [Matrix.twistedShift_apply, i0, hiN, (NeZero.ne n).symm]
      · intro m _ hm
        have hm1 : (m : ℕ) ≠ (iN : ℕ) + 1 := by have := m.isLt; omega
        have hm0 : (m : ℕ) ≠ 0 := fun h ↦ hm (Fin.ext h)
        rw [Matrix.map_apply, Matrix.twistedShift_apply]; simp [hm1, hm0]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hlhs] at hUS
    calc trackDFTUnitary n α k iN = Complex.exp (-((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)) *
            (Complex.exp ((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I) *
              trackDFTUnitary n α k iN) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = (α : ℂ) * Complex.exp (-((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)) *
            trackDFTUnitary n α k i0 := by rw [← hUS]; ring
  have h0N := congrFun (congrFun (trackH_map_ofReal_diagonalization (n := n) hα φ hψ) i0) iN
  rw [Matrix.map_apply] at h0N; rw [h0N, Matrix.mul_apply, trackH0EndCosSum_def]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hterm : ∀ k : Fin n, star (trackDFTUnitary n α k i0) *
      ((ψ : ℂ) * ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹) *
      trackDFTUnitary n α k iN = ((α * ψ / (n : ℝ) : ℝ) : ℂ) *
      (Complex.exp (-((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I)) *
        ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹) := fun k ↦ by
    set ek := Complex.exp (-((trackBetaAngle α n (k : ℕ) : ℂ) * Complex.I))
    set dk := ((trackCosDenom φ ψ (trackBetaAngle α n (k : ℕ)) : ℂ))⁻¹
    rw [hcol k, show star (trackDFTUnitary n α k i0) * ((ψ : ℂ) * dk) *
        ((α : ℂ) * ek * trackDFTUnitary n α k i0) =
        (star (trackDFTUnitary n α k i0) * trackDFTUnitary n α k i0) * (α : ℂ) * (ψ : ℂ) *
        (ek * dk) by ring, star_trackDFTUnitary_mul_self α k i0]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Complex.exp (-((trackBetaAngle α n j : ℂ) * Complex.I)) *
    ((trackCosDenom φ ψ (trackBetaAngle α n j) : ℂ))⁻¹) n]

/-- Bottom-left corner identity `(H_{n-1,0}(α, n) : ℂ) = trackH0EndCosSum α φ ψ n` for `1 ≤ n`,
`α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_last_zero_eq_trackH0EndCosSum {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) :
    (trackH n α φ ψ ⟨n - 1, by omega⟩ ⟨0, hn⟩ : ℂ) = trackH0EndCosSum α φ ψ n := by
  have hsymm := congrFun (congrFun (transpose_trackH n α φ ψ) ⟨0, hn⟩) ⟨n - 1, by omega⟩
  rw [Matrix.transpose_apply] at hsymm
  rw [hsymm, trackH_zero_last_eq_trackH0EndCosSum hn hα hψ]

/-- The exponential cosine sum `trackH0EndCosSum α φ ψ n` has zero imaginary part for
`α ∈ {1, -1}`. -/
theorem im_trackH0EndCosSum_eq_zero (n : ℕ) {α : ℝ} (hα : α = 1 ∨ α = -1) (φ ψ : ℝ) :
    (trackH0EndCosSum α φ ψ n).im = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trackH0EndCosSum_def]
  · by_cases hψ : ψ = 0
    · simp [trackH0EndCosSum_def, hψ]
    · rw [← trackH_zero_last_eq_trackH0EndCosSum hn hα hψ, Complex.ofReal_im]

/-- Real-valued top-right corner identity `H_{0,n-1}(α, n) = (trackH0EndCosSum α φ ψ n).re` for
`1 ≤ n`, `α ∈ {1, -1}`, and `ψ ≠ 0`. -/
theorem trackH_zero_last_eq_re_trackH0EndCosSum {n : ℕ} (hn : 1 ≤ n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hψ : ψ ≠ 0) :
    trackH n α φ ψ ⟨0, hn⟩ ⟨n - 1, by omega⟩ = (trackH0EndCosSum α φ ψ n).re := by
  rw [← trackH_zero_last_eq_trackH0EndCosSum hn hα hψ, Complex.ofReal_re]

private lemma sum_range_two_mul_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k =
      (∑ j ∈ Finset.range n, f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]; abel

/-- Even-index spectral angle interleaving identity `β_{2j}(1, 2n) = β_j(1, n)`. -/
theorem trackBetaAngle_one_two_mul_even {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    trackBetaAngle 1 (2 * n) (2 * j) = trackBetaAngle 1 n j := by
  simp only [trackBetaAngle_def, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- Odd-index spectral angle interleaving identity `β_{2j+1}(1, 2n) = β_j(-1, n)`. -/
theorem trackBetaAngle_one_two_mul_odd {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    trackBetaAngle 1 (2 * n) (2 * j + 1) = trackBetaAngle (-1) n j := by
  simp only [trackBetaAngle_def, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr hn]

/-- Frequency-doubling identity `h_{0,0}(-1, n) = 2 h_{0,0}(1, 2n) - h_{0,0}(1, n)` derived from
the even/odd interleaving of `β_j(±1, n)` inside `β_k(1, 2n)`. -/
theorem trackH00CosSum_neg_one_eq {n : ℕ} (hn : n ≠ 0) (φ ψ : ℝ) :
    trackH00CosSum (-1) φ ψ n = 2 * trackH00CosSum 1 φ ψ (2 * n) - trackH00CosSum 1 φ ψ n := by
  rw [trackH00CosSum_def, trackH00CosSum_def, trackH00CosSum_def,
    sum_range_two_mul_even_odd (fun k ↦ (trackCosDenom φ ψ (trackBetaAngle 1 (2 * n) k))⁻¹) n]
  simp_rw [trackBetaAngle_one_two_mul_even hn, trackBetaAngle_one_two_mul_odd hn]
  push_cast; field_simp [Nat.cast_ne_zero.mpr hn]; ring

/-- Frequency-doubling identity `h_{0,end}(-1, n) = h_{0,end}(1, n) - 2 h_{0,end}(1, 2n)` derived
from the even/odd interleaving of `β_j(±1, n)` inside `β_k(1, 2n)`. -/
theorem trackH0EndCosSum_neg_one_eq {n : ℕ} (hn : n ≠ 0) (φ ψ : ℝ) :
    trackH0EndCosSum (-1) φ ψ n =
      trackH0EndCosSum 1 φ ψ n - 2 * trackH0EndCosSum 1 φ ψ (2 * n) := by
  rw [trackH0EndCosSum_def, trackH0EndCosSum_def, trackH0EndCosSum_def,
    sum_range_two_mul_even_odd
      (fun k ↦ Complex.exp (-((trackBetaAngle 1 (2 * n) k : ℂ) * Complex.I)) *
        ((trackCosDenom φ ψ (trackBetaAngle 1 (2 * n) k) : ℂ))⁻¹) n]
  simp_rw [trackBetaAngle_one_two_mul_even hn, trackBetaAngle_one_two_mul_odd hn]
  generalize
    (∑ j ∈ Finset.range n, Complex.exp (-((trackBetaAngle 1 n j : ℂ) * Complex.I)) *
      ((trackCosDenom φ ψ (trackBetaAngle 1 n j) : ℂ))⁻¹) = S₁,
    (∑ j ∈ Finset.range n, Complex.exp (-((trackBetaAngle (-1) n j : ℂ) * Complex.I)) *
      ((trackCosDenom φ ψ (trackBetaAngle (-1) n j) : ℂ))⁻¹) = S₂
  push_cast; field_simp [(Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0)]; ring

/-- Matrix-entry frequency-doubling identity `H_{0,0}(-1, n) = 2 H_{0,0}(1, 2n) - H_{0,0}(1, n)`
on `trackH` for `1 ≤ n` and `ψ ≠ 0`. -/
theorem trackH_neg_one_zero_zero_eq {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    trackH n (-1) φ ψ ⟨0, hn⟩ ⟨0, hn⟩ =
      2 * trackH (2 * n) 1 φ ψ ⟨0, by omega⟩ ⟨0, by omega⟩ - trackH n 1 φ ψ ⟨0, hn⟩ ⟨0, hn⟩ := by
  rw [trackH_zero_zero_eq_trackH00CosSum hn (Or.inr rfl) hψ,
    trackH_zero_zero_eq_trackH00CosSum (by omega) (Or.inl rfl) hψ,
    trackH_zero_zero_eq_trackH00CosSum hn (Or.inl rfl) hψ, trackH00CosSum_neg_one_eq (by omega)]

/-- Matrix-entry frequency-doubling identity
`H_{0,n-1}(-1, n) = H_{0,n-1}(1, n) - 2 H_{0,2n-1}(1, 2n)` on `trackH` for `1 ≤ n` and `ψ ≠ 0`. -/
theorem trackH_neg_one_zero_last_eq {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    trackH n (-1) φ ψ ⟨0, hn⟩ ⟨n - 1, by omega⟩ =
      trackH n 1 φ ψ ⟨0, hn⟩ ⟨n - 1, by omega⟩ -
        2 * trackH (2 * n) 1 φ ψ ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ := by
  apply Complex.ofReal_injective; push_cast
  rw [trackH_zero_last_eq_trackH0EndCosSum hn (Or.inr rfl) hψ,
    trackH_zero_last_eq_trackH0EndCosSum hn (Or.inl rfl) hψ,
    trackH_zero_last_eq_trackH0EndCosSum (by omega) (Or.inl rfl) hψ,
    trackH0EndCosSum_neg_one_eq (by omega)]

/-! ### Section 3: Direct algebraic inversion of `G = ψ² I + C(α) C(α)ᵀ` and block inversion -/

private lemma twistedShift_mul_transpose_of_sq_eq_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ^ 2 = 1) : Matrix.twistedShift n α * (Matrix.twistedShift n α)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : (i : ℕ) = 0
  · have hk0_apply (r : Fin n) :
        Matrix.twistedShift n α r ⟨n - 1, by omega⟩ = if (r : ℕ) = 0 then α else 0 := by
      have hrn : (r : ℕ) ≠ n := ne_of_lt r.isLt
      have hn1 : (n - 1 : ℕ) + 1 = n := by omega
      simp [Matrix.twistedShift_apply, hrn, hn1]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [Matrix.transpose_apply, hk0_apply i, hk0_apply j]
      by_cases hj0 : (j : ℕ) = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hj0, hij, ↓reduceIte]; linear_combination hα
      · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0); simp [hi0, hj0, hij]
    · intro k _ hk; have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [Matrix.twistedShift_apply, hi0, hkn]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hki_apply (r : Fin n) :
        Matrix.twistedShift n α r ⟨(i : ℕ) - 1, by omega⟩ = if r = i then 1 else 0 := by
      have hi1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      have hin : (i : ℕ) ≠ n := ne_of_lt i.isLt
      simp [Matrix.twistedShift_apply, hi1, hin, Fin.ext_iff]
    rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · rw [Matrix.transpose_apply, hki_apply i, hki_apply j]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk; have hki : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [Matrix.twistedShift_apply, hi0, hki]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma transpose_mul_twistedShift_of_sq_eq_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ^ 2 = 1) : (Matrix.twistedShift n α)ᵀ * Matrix.twistedShift n α = 1 :=
  mul_eq_one_comm.mp (twistedShift_mul_transpose_of_sq_eq_one hn hα)

private lemma trackC_mul_transpose_eq_transpose_mul {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ^ 2 = 1) (φ : ℝ) : trackC n α φ * (trackC n α φ)ᵀ = (trackC n α φ)ᵀ * trackC n α φ := by
  have h1 := twistedShift_mul_transpose_of_sq_eq_one hn hα
  have h2 := transpose_mul_twistedShift_of_sq_eq_one hn hα
  simp only [trackC_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h1, h2]
  ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma trackG_eq_linear_comb {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ^ 2 = 1) (φ ψ : ℝ) :
    ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + trackC n α φ * (trackC n α φ)ᵀ =
      (1 + φ ^ 2 + ψ ^ 2) • 1 - φ • Matrix.twistedShift n α -
        φ • (Matrix.twistedShift n α)ᵀ := by
  have h1 := twistedShift_mul_transpose_of_sq_eq_one hn hα
  simp only [trackC_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h1]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma twistedShift_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (Matrix.twistedShift n α *ᵥ x) i =
      if (i : ℕ) = 0 then α * x ⟨n - 1, by omega⟩ else x ⟨(i : ℕ) - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi0
  · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · have hn0 : (0 : ℕ) ≠ n := by omega
      have hn1 : (n - 1 : ℕ) + 1 = n := by omega
      simp [Matrix.twistedShift_apply, hi0, hn0, hn1]
    · intro k _ hk; have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [Matrix.twistedShift_apply, hi0, hkn]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · rw [Matrix.twistedShift_apply]; have h1 : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, one_mul]
    · intro k _ hk; have hki : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [Matrix.twistedShift_apply, hi0, hki]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma transpose_twistedShift_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ((Matrix.twistedShift n α)ᵀ *ᵥ x) i =
      if h : (i : ℕ) + 1 < n then x ⟨(i : ℕ) + 1, h⟩ else α * x ⟨0, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hi
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
    · simp [Matrix.transpose_apply, Matrix.twistedShift_apply]
    · intro k _ hk; have hki : (k : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
      have hin : (i : ℕ) + 1 ≠ n := by omega
      simp [Matrix.transpose_apply, Matrix.twistedShift_apply, hki, hin]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hin : (i : ℕ) + 1 = n := by have := i.isLt; omega
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have hn0 : (0 : ℕ) ≠ n := by omega
      simp [Matrix.transpose_apply, Matrix.twistedShift_apply, hin, hn0]
    · intro k _ hk; have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hki : (k : ℕ) ≠ (i : ℕ) + 1 := by have := k.isLt; omega
      simp [Matrix.transpose_apply, Matrix.twistedShift_apply, hk0, hki]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def trackU (n : ℕ) (α φ ψ : ℝ) (k : Fin n) : ℝ :=
  (1 / (φ * (trackZ₂ φ ψ - trackZ₁ φ ψ))) *
    (trackZ₁ φ ψ ^ (k : ℕ) / (1 - α * trackZ₁ φ ψ ^ n) -
      trackZ₂ φ ψ ^ (k : ℕ) / (1 - α * trackZ₂ φ ψ ^ n))

private lemma trackG_mulVec_trackU {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    (ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + trackC n α φ * (trackC n α φ)ᵀ) *ᵥ
        trackU n α φ ψ = Pi.single ⟨0, by omega⟩ 1 := by
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hG := trackG_eq_linear_comb (by omega : 2 ≤ n) hα2 φ ψ
  set z₁ := trackZ₁ φ ψ; set z₂ := trackZ₂ φ ψ
  have hz12 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (trackZ₁_ne_trackZ₂ hφ hψ).symm
  have hd1 : 1 - α * z₁ ^ n ≠ 0 := one_sub_mul_trackZ₁_pow_ne_zero (by omega) hα hφ hψ
  have hd2 : 1 - α * z₂ ^ n ≠ 0 := one_sub_mul_trackZ₂_pow_ne_zero (by omega) hα hφ hψ
  have hq1 : φ * z₁ ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * z₁ + φ = 0 := trackZ₁_quad hφ ψ
  have hq2 : φ * z₂ ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * z₂ + φ = 0 := trackZ₂_quad hφ ψ
  have hmul : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ ψ
  have hrec (z : ℝ) (hq : φ * z ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * z + φ = 0) (k : ℕ) :
      (1 + φ ^ 2 + ψ ^ 2) * z ^ (k + 1) - φ * z ^ k - φ * z ^ (k + 2) = 0 := by
    have : (1 + φ ^ 2 + ψ ^ 2) * z ^ (k + 1) - φ * z ^ k - φ * z ^ (k + 2) =
        -z ^ k * (φ * z ^ 2 - (1 + φ ^ 2 + ψ ^ 2) * z + φ) := by ring
    rw [this, hq, mul_zero]
  ext i
  rw [hG, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, twistedShift_mulVec_apply (by omega : 2 ≤ n),
    transpose_twistedShift_mulVec_apply (by omega : 2 ≤ n)]
  by_cases hi0 : (i : ℕ) = 0
  · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]
    have h0lt : (0 : ℕ) + 1 < n := by omega
    simp only [↓reduceIte, h0lt, ↓reduceDIte, Pi.single_eq_same, trackU]
    have hpow1 : z₁ ^ n = z₁ * z₁ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow2 : z₂ ^ n = z₂ * z₂ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hsum : φ * (z₁ + z₂) = 1 + φ ^ 2 + ψ ^ 2 := by
      rw [trackZ₁_add_trackZ₂ hφ ψ]; exact mul_div_cancel₀ _ hφ
    have hterm1 : (1 + φ ^ 2 + ψ ^ 2) * (1 / (1 - α * z₁ ^ n)) -
        φ * (α * (z₁ ^ (n - 1) / (1 - α * z₁ ^ n))) - φ * (z₁ / (1 - α * z₁ ^ n)) = φ * z₂ := by
      field_simp [hd1]
      have hstep : z₁ ^ (n - 1) = z₂ * z₁ ^ n := by
        rw [hpow1]
        linear_combination z₁ ^ (n - 1) * (by linear_combination -hmul : 1 - z₂ * z₁ = 0)
      rw [hstep]; linarith
    have hterm2 : (1 + φ ^ 2 + ψ ^ 2) * (1 / (1 - α * z₂ ^ n)) -
        φ * (α * (z₂ ^ (n - 1) / (1 - α * z₂ ^ n))) - φ * (z₂ / (1 - α * z₂ ^ n)) = φ * z₁ := by
      field_simp [hd2]
      have hstep : z₂ ^ (n - 1) = z₁ * z₂ ^ n := by
        rw [hpow2]
        linear_combination z₂ ^ (n - 1) * (by linear_combination -hmul : 1 - z₁ * z₂ = 0)
      rw [hstep]; linarith
    have hcomb :
        (1 + φ ^ 2 + ψ ^ 2) *
            ((1 / (φ * (z₂ - z₁))) * (z₁ ^ 0 / (1 - α * z₁ ^ n) - z₂ ^ 0 / (1 - α * z₂ ^ n))) -
          φ * (α * ((1 / (φ * (z₂ - z₁))) *
            (z₁ ^ (n - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1) / (1 - α * z₂ ^ n)))) -
          φ * ((1 / (φ * (z₂ - z₁))) * (z₁ ^ 1 / (1 - α * z₁ ^ n) - z₂ ^ 1 / (1 - α * z₂ ^ n))) =
        (1 / (φ * (z₂ - z₁))) *
          (((1 + φ ^ 2 + ψ ^ 2) * (1 / (1 - α * z₁ ^ n)) -
              φ * (α * (z₁ ^ (n - 1) / (1 - α * z₁ ^ n))) - φ * (z₁ / (1 - α * z₁ ^ n))) -
            ((1 + φ ^ 2 + ψ ^ 2) * (1 / (1 - α * z₂ ^ n)) -
              φ * (α * (z₂ ^ (n - 1) / (1 - α * z₂ ^ n))) - φ * (z₂ / (1 - α * z₂ ^ n)))) := by
      simp only [pow_zero, pow_one]; ring
    rw [hcomb, hterm1, hterm2]; field_simp [hφ, hz12]
  · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hi_ne]; simp only [hi0, ↓reduceIte]
    by_cases hilt : (i : ℕ) + 1 < n
    · simp only [hilt, ↓reduceDIte, trackU]; set k : ℕ := (i : ℕ) - 1
      have hi1 : (i : ℕ) = k + 1 := by omega
      have hi2 : (i : ℕ) + 1 = k + 2 := by omega
      rw [hi2, hi1]
      have hcomb :
          (1 + φ ^ 2 + ψ ^ 2) *
              ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ (k + 1) / (1 - α * z₁ ^ n) - z₂ ^ (k + 1) / (1 - α * z₂ ^ n))) -
            φ * ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ k / (1 - α * z₁ ^ n) - z₂ ^ k / (1 - α * z₂ ^ n))) -
            φ * ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ (k + 2) / (1 - α * z₁ ^ n) - z₂ ^ (k + 2) / (1 - α * z₂ ^ n))) =
          (1 / (φ * (z₂ - z₁))) *
            (((1 + φ ^ 2 + ψ ^ 2) * z₁ ^ (k + 1) - φ * z₁ ^ k - φ * z₁ ^ (k + 2)) /
                (1 - α * z₁ ^ n) -
              ((1 + φ ^ 2 + ψ ^ 2) * z₂ ^ (k + 1) - φ * z₂ ^ k - φ * z₂ ^ (k + 2)) /
                (1 - α * z₂ ^ n)) := by ring
      rw [hcomb, hrec z₁ hq1 k, hrec z₂ hq2 k]; ring
    · have hin : (i : ℕ) = n - 1 := by have := i.isLt; omega
      simp only [hilt, ↓reduceDIte]; simp only [trackU, hin]; set k : ℕ := n - 2
      have hk1 : n - 1 = k + 1 := by omega
      have hk2 : n = k + 2 := by omega
      have hterm1 : (1 + φ ^ 2 + ψ ^ 2) * (z₁ ^ (n - 1) / (1 - α * z₁ ^ n)) -
          φ * (z₁ ^ (n - 1 - 1) / (1 - α * z₁ ^ n)) - φ * (α * (1 / (1 - α * z₁ ^ n))) =
          -φ * α := by
        rw [show n - 1 - 1 = k by omega, hk1, hk2]
        have hd1' : 1 - α * z₁ ^ (k + 2) ≠ 0 := hk2 ▸ hd1
        field_simp [hd1']; linear_combination hrec z₁ hq1 k - φ * z₁ ^ (k + 2) * hα2
      have hterm2 : (1 + φ ^ 2 + ψ ^ 2) * (z₂ ^ (n - 1) / (1 - α * z₂ ^ n)) -
          φ * (z₂ ^ (n - 1 - 1) / (1 - α * z₂ ^ n)) - φ * (α * (1 / (1 - α * z₂ ^ n))) =
          -φ * α := by
        rw [show n - 1 - 1 = k by omega, hk1, hk2]
        have hd2' : 1 - α * z₂ ^ (k + 2) ≠ 0 := hk2 ▸ hd2
        field_simp [hd2']; linear_combination hrec z₂ hq2 k - φ * z₂ ^ (k + 2) * hα2
      have hcomb :
          (1 + φ ^ 2 + ψ ^ 2) *
              ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ (n - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1) / (1 - α * z₂ ^ n))) -
            φ * ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ (n - 1 - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1 - 1) / (1 - α * z₂ ^ n))) -
            φ * (α * ((1 / (φ * (z₂ - z₁))) *
                (z₁ ^ 0 / (1 - α * z₁ ^ n) - z₂ ^ 0 / (1 - α * z₂ ^ n)))) =
          (1 / (φ * (z₂ - z₁))) *
            (((1 + φ ^ 2 + ψ ^ 2) * (z₁ ^ (n - 1) / (1 - α * z₁ ^ n)) -
                φ * (z₁ ^ (n - 1 - 1) / (1 - α * z₁ ^ n)) - φ * (α * (1 / (1 - α * z₁ ^ n)))) -
              ((1 + φ ^ 2 + ψ ^ 2) * (z₂ ^ (n - 1) / (1 - α * z₂ ^ n)) -
                φ * (z₂ ^ (n - 1 - 1) / (1 - α * z₂ ^ n)) -
                φ * (α * (1 / (1 - α * z₂ ^ n))))) := by simp only [pow_zero]; ring
      change (1 + φ ^ 2 + ψ ^ 2) *
            ((1 / (φ * (z₂ - z₁))) *
              (z₁ ^ (n - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1) / (1 - α * z₂ ^ n))) -
          φ * ((1 / (φ * (z₂ - z₁))) *
              (z₁ ^ (n - 1 - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1 - 1) / (1 - α * z₂ ^ n))) -
          φ * (α * ((1 / (φ * (z₂ - z₁))) *
              (z₁ ^ 0 / (1 - α * z₁ ^ n) - z₂ ^ 0 / (1 - α * z₂ ^ n)))) = 0
      rw [hcomb, hterm1, hterm2]; ring

private lemma trackG_mulVec_rev_trackU {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    let v : Fin n → ℝ := fun k ↦ trackU n α φ ψ ⟨n - 1 - (k : ℕ), by omega⟩
    (ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + trackC n α φ * (trackC n α φ)ᵀ) *ᵥ v =
      Pi.single ⟨n - 1, by omega⟩ 1 := by
  intro v; have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hG := trackG_eq_linear_comb (by omega : 2 ≤ n) hα2 φ ψ
  have hu := trackG_mulVec_trackU hn hα hφ hψ
  ext i; let j : Fin n := ⟨n - 1 - (i : ℕ), by omega⟩; have huj := congrFun hu j
  rw [hG, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at huj ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, twistedShift_mulVec_apply (by omega : 2 ≤ n),
    transpose_twistedShift_mulVec_apply (by omega : 2 ≤ n)] at huj ⊢
  have hrhs : (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) i =
      (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) j := by
    by_cases hi : (i : ℕ) = n - 1
    · rw [(Fin.ext hi : i = ⟨n - 1, by omega⟩),
        show j = ⟨0, by omega⟩ from Fin.ext (by dsimp [j]; omega),
        Pi.single_eq_same, Pi.single_eq_same]
    · have hi' : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      have hj' : j ≠ ⟨0, by omega⟩ :=
        fun h ↦ hi (by have := congrArg Fin.val h; dsimp [j] at this; omega)
      rw [Pi.single_eq_of_ne hi', Pi.single_eq_of_ne hj']
  rw [hrhs, ← huj]
  have hv_self : v i = trackU n α φ ψ j := rfl
  have hterm1 : (if (i : ℕ) = 0 then α * v ⟨n - 1, by omega⟩ else v ⟨(i : ℕ) - 1, by omega⟩) =
      if h : (j : ℕ) + 1 < n then trackU n α φ ψ ⟨(j : ℕ) + 1, h⟩
      else α * trackU n α φ ψ ⟨0, by omega⟩ := by
    by_cases hi0 : (i : ℕ) = 0
    · have hj_not : ¬ ((j : ℕ) + 1 < n) := by dsimp [j]; omega
      simp only [hi0, ↓reduceIte, hj_not, ↓reduceDIte, v]; congr 2; exact Fin.ext (by dsimp; omega)
    · have hj_lt : (j : ℕ) + 1 < n := by dsimp [j]; omega
      simp only [hi0, ↓reduceIte, hj_lt, ↓reduceDIte, v]
      congr 1; exact Fin.ext (by dsimp [j]; omega)
  have hterm2 : (if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else α * v ⟨0, by omega⟩) =
      if (j : ℕ) = 0 then α * trackU n α φ ψ ⟨n - 1, by omega⟩
      else trackU n α φ ψ ⟨(j : ℕ) - 1, by omega⟩ := by
    by_cases hilt : (i : ℕ) + 1 < n
    · have hj0 : (j : ℕ) ≠ 0 := by dsimp [j]; omega
      simp only [hilt, ↓reduceDIte, hj0, ↓reduceIte, v]; rfl
    · have hj0 : (j : ℕ) = 0 := by have := i.isLt; dsimp [j]; omega
      simp only [hilt, ↓reduceDIte, hj0, ↓reduceIte, v]; rfl
  rw [hv_self, hterm1, hterm2]; ring

private lemma trackG_inv_corner_entries {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    let G := ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + trackC n α φ * (trackC n α φ)ᵀ
    let i0 : Fin n := ⟨0, by omega⟩; let iN : Fin n := ⟨n - 1, by omega⟩
    G⁻¹ i0 i0 = trackU n α φ ψ i0 ∧ G⁻¹ iN iN = trackU n α φ ψ i0 ∧
      G⁻¹ iN i0 = trackU n α φ ψ iN ∧ G⁻¹ i0 iN = trackU n α φ ψ iN := by
  intro G i0 iN
  have hGinvG : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp (isUnit_trackG n α φ hψ))
  have hcol0 : G⁻¹ *ᵥ (Pi.single i0 (1 : ℝ) : Fin n → ℝ) = trackU n α φ ψ := by
    rw [← trackG_mulVec_trackU hn hα hφ hψ, Matrix.mulVec_mulVec, hGinvG, Matrix.one_mulVec]
  have hcolN : G⁻¹ *ᵥ (Pi.single iN (1 : ℝ) : Fin n → ℝ) =
      fun k : Fin n ↦ trackU n α φ ψ ⟨n - 1 - (k : ℕ), by omega⟩ := by
    rw [← trackG_mulVec_rev_trackU hn hα hφ hψ, Matrix.mulVec_mulVec, hGinvG, Matrix.one_mulVec]
  have heval (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
      (A *ᵥ (Pi.single c (1 : ℝ) : Fin n → ℝ)) r = A r c := by simp [Matrix.mulVec_single]
  refine ⟨by rw [← heval G⁻¹ i0 i0, hcol0], ?_, by rw [← heval G⁻¹ iN i0, hcol0],
    by rw [← heval G⁻¹ i0 iN, hcolN]; rfl⟩
  rw [← heval G⁻¹ iN iN, hcolN]; exact congrArg (trackU n α φ ψ) (Fin.ext (Nat.sub_self (n - 1)))

private lemma trackScalarP_mul_blockInv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α = 1 ∨ α = -1)
    (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    let C := trackC n α φ
    let G := ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + C * Cᵀ
    trackScalarP n α φ ψ * Matrix.fromBlocks (Cᵀ * G⁻¹) (-(ψ • G⁻¹)) (ψ • G⁻¹) (C * G⁻¹) = 1 := by
  intro C G; have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp (isUnit_trackG n α φ hψ))
  have hcomm : C * Cᵀ = Cᵀ * C := trackC_mul_transpose_eq_transpose_mul hn hα2 φ
  rw [trackScalarP_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have h11 : C * (Cᵀ * G⁻¹) + (ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ψ • G⁻¹) = 1 := by
    calc C * (Cᵀ * G⁻¹) + (ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ψ • G⁻¹)
        = (C * Cᵀ) * G⁻¹ + (ψ ^ 2 • 1) * G⁻¹ := by
          rw [← Matrix.mul_assoc]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
      _ = G * G⁻¹ := by rw [← Matrix.add_mul, add_comm]
      _ = 1 := hGGinv
  have h12 : C * -(ψ • G⁻¹) + (ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (C * G⁻¹) = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]; abel
  have h21 : -(ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (Cᵀ * G⁻¹) + Cᵀ * (ψ • G⁻¹) = 0 := by
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]; abel
  have h22 : -(ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * -(ψ • G⁻¹) + Cᵀ * (C * G⁻¹) = 1 := by
    calc -(ψ • (1 : Matrix (Fin n) (Fin n) ℝ)) * -(ψ • G⁻¹) + Cᵀ * (C * G⁻¹)
        = (ψ ^ 2 • 1) * G⁻¹ + (C * Cᵀ) * G⁻¹ := by
          rw [neg_mul_neg, ← Matrix.mul_assoc, ← hcomm]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
      _ = G * G⁻¹ := by rw [← Matrix.add_mul]
      _ = 1 := hGGinv
  rw [h11, h12, h21, h22]

/-- For `n ≥ 2`, `α ∈ {1, -1}`, and `ψ ≠ 0`, the scalar preconditioner `trackScalarP n α φ ψ` is
invertible. -/
theorem isUnit_trackScalarP {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α = 1 ∨ α = -1) (φ : ℝ)
    {ψ : ℝ} (hψ : ψ ≠ 0) : IsUnit (trackScalarP n α φ ψ) :=
  IsUnit.of_mul_eq_one _ (trackScalarP_mul_blockInv hn hα φ hψ)

private lemma trackScalarP_inv_eq {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α = 1 ∨ α = -1)
    (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    let C := trackC n α φ
    let G := ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + C * Cᵀ
    (trackScalarP n α φ ψ)⁻¹ =
      Matrix.fromBlocks (G⁻¹ * Cᵀ) (-(ψ • G⁻¹)) (ψ • G⁻¹) (G⁻¹ * C) := by
  intro C G; have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hGdet := (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_trackG n α φ hψ)
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGdet
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGdet
  have hcomm : C * Cᵀ = Cᵀ * C := trackC_mul_transpose_eq_transpose_mul hn hα2 φ
  have hCG : C * G = G * C := by
    simp only [G, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc C Cᵀ C, ← hcomm, ← Matrix.mul_assoc]
  have hCGinv : C * G⁻¹ = G⁻¹ * C := by
    calc C * G⁻¹ = (G⁻¹ * G) * (C * G⁻¹) := by rw [hGinvG, Matrix.one_mul]
      _ = G⁻¹ * ((G * C) * G⁻¹) := by simp [Matrix.mul_assoc]
      _ = G⁻¹ * ((C * G) * G⁻¹) := by rw [← hCG]
      _ = G⁻¹ * C := by rw [Matrix.mul_assoc C G G⁻¹, hGGinv, Matrix.mul_one]
  have hCtGinv : Cᵀ * G⁻¹ = G⁻¹ * Cᵀ := by
    have h := congrArg Matrix.transpose hCGinv; simp only [Matrix.transpose_mul] at h
    have hsymm : Gᵀ = G := transpose_trackG n α φ ψ
    rw [Matrix.transpose_nonsing_inv G, hsymm] at h; exact h.symm
  rw [← hCtGinv, ← hCGinv]; exact Matrix.inv_eq_right_inv (trackScalarP_mul_blockInv hn hα φ hψ)

/-! ### Section 4: Perturbation structure, exact spectrum, and diagonalizability -/

private lemma trackScalarR_apply_eq (n : ℕ) (α φ : ℝ) :
    let E : Matrix (Fin n) (Fin n) ℝ := φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)
    ∀ i j : Fin n, E i j = if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α * φ else 0 := by
  intro E i j; simp only [E, Matrix.smul_apply, Matrix.sub_apply, Matrix.twistedShift_apply,
    Matrix.subdiagShift_apply, smul_eq_mul]
  by_cases h1 : (i : ℕ) = (j : ℕ) + 1
  · simp [h1]
  · simp only [h1, ↓reduceIte, sub_zero]; split_ifs <;> ring

private lemma trackScalarM_zero_col {n : ℕ} (hn : 3 < n) (α φ ψ : ℝ)
    (i j : Fin n ⊕ Fin n) (hj1 : j ≠ Sum.inl ⟨n - 1, by omega⟩)
    (hj2 : j ≠ Sum.inr ⟨0, by omega⟩) :
    ((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ) i j = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hR : trackScalarR n α φ k j = 0 := by
    rw [trackScalarR_def]
    cases k <;> cases j
    · simp only [Matrix.fromBlocks_apply₁₁]; rw [trackScalarR_apply_eq n α φ]
      rename_i j'
      have hj' : (j' : ℕ) + 1 ≠ n := fun h ↦ hj1 (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
      simp [hj']
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply]
      rw [trackScalarR_apply_eq n α φ]
      rename_i j'; have hj' : (j' : ℕ) ≠ 0 := fun h ↦ hj2 (congrArg Sum.inr (Fin.ext h)); simp [hj']
  rw [hR, mul_zero]

private lemma sum_univ_pair {α β : Type*} [Fintype α] [AddCommMonoid β]
    {a b : α} (hab : a ≠ b) (f : α → β) (hz : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : α, f k = f a + f b := by
  classical
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hz k hk.1 hk.2),
    Finset.sum_pair hab]

private lemma trackScalarM_middle_block {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    let M := (trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ
    let i0 : Fin n := ⟨0, by omega⟩; let iN : Fin n := ⟨n - 1, by omega⟩
    let bR := α * ((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
      (ψ / (1 - α * trackZ₁ φ ψ ^ n) - ψ / (1 - α * trackZ₂ φ ψ ^ n)))
    M (Sum.inl iN) (Sum.inl iN) = (trackOmegaPlus n α φ ψ).re ∧
      M (Sum.inr i0) (Sum.inr i0) = (trackOmegaPlus n α φ ψ).re ∧
      M (Sum.inl iN) (Sum.inr i0) = -bR ∧ M (Sum.inr i0) (Sum.inl iN) = bR := by
  intro M i0 iN bR; have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  set C := trackC n α φ; set G := ψ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + C * Cᵀ
  have hPinv := trackScalarP_inv_eq (by omega : 2 ≤ n) hα φ hψ
  set E := φ • (Matrix.twistedShift n α - Matrix.subdiagShift n)
  have hM : M = Matrix.fromBlocks ((G⁻¹ * Cᵀ) * E) ((-(ψ • G⁻¹)) * Eᵀ)
      ((ψ • G⁻¹) * E) ((G⁻¹ * C) * Eᵀ) := by
    simp only [M, hPinv, trackScalarR_def, E, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      add_zero, zero_add]; rfl
  have hE (i j : Fin n) : E i j = if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then α * φ else 0 :=
    trackScalarR_apply_eq n α φ i j
  have hmulE (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) : (A * E) r iN = A r i0 * (α * φ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · rw [hE i0 iN]; have : (i0 : ℕ) = 0 ∧ (iN : ℕ) + 1 = n := ⟨rfl, by dsimp [iN]; omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd this h]
    · intro k _ hk; rw [hE k iN]; have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hmulEt (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n) : (A * Eᵀ) r i0 = A r iN * (α * φ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single iN]
    · rw [Matrix.transpose_apply, hE i0 iN]
      have : (i0 : ℕ) = 0 ∧ (iN : ℕ) + 1 = n := ⟨rfl, by dsimp [iN]; omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd this h]
    · intro k _ hk; rw [Matrix.transpose_apply, hE i0 k]
      have hkn : (k : ℕ) + 1 ≠ n := fun h ↦ hk (Fin.ext (by dsimp [iN]; omega)); simp [hkn]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hne0N : i0 ≠ iN := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, iN] at this; omega
  have hGCt (r : Fin n) : (G⁻¹ * Cᵀ) r i0 = G⁻¹ r i0 - φ * α * G⁻¹ r iN := by
    rw [Matrix.mul_apply]
    have hCt (k : Fin n) : Cᵀ k i0 = if k = i0 then 1 else if k = iN then -(φ * α) else 0 := by
      rw [Matrix.transpose_apply]; dsimp only [C]; rw [trackC_apply]
      by_cases hk0 : k = i0
      · subst hk0; have h2 : ¬ ((i0 : ℕ) = 0 ∧ (i0 : ℕ) + 1 = n) := by dsimp [i0]; omega
        simp [h2]
      · by_cases hkN : k = iN
        · subst hkN; have hn0 : (0 : ℕ) ≠ n := by omega
          have h2 : (i0 : ℕ) = 0 ∧ (iN : ℕ) + 1 = n := ⟨rfl, by dsimp [iN]; omega⟩
          simp [hne0N, hk0, h2, hn0]
        · have h1 : ¬ ((i0 : ℕ) = (k : ℕ) + 1) := by dsimp [i0]; omega
          have h2 : ¬ ((i0 : ℕ) = 0 ∧ (k : ℕ) + 1 = n) :=
            fun h ↦ hkN (Fin.ext (by dsimp [iN]; omega))
          simp [hk0, Ne.symm hk0, hkN, h1, h2]
    simp_rw [hCt]; rw [sum_univ_pair hne0N _ (fun k hk0 hkN ↦ by simp [hk0, hkN])]
    simp [hne0N.symm]; ring
  have hGC (r : Fin n) : (G⁻¹ * C) r iN = G⁻¹ r iN - φ * α * G⁻¹ r i0 := by
    rw [Matrix.mul_apply]
    have hC (k : Fin n) : C k iN = if k = iN then 1 else if k = i0 then -(φ * α) else 0 := by
      dsimp only [C]; rw [trackC_apply]
      by_cases hkN : k = iN
      · subst hkN; have h2 : ¬ ((iN : ℕ) = 0 ∧ (iN : ℕ) + 1 = n) := by dsimp [iN]; omega
        simp [h2]
      · by_cases hk0 : k = i0
        · subst hk0; have hn0 : (0 : ℕ) ≠ n := by omega
          have h2 : (i0 : ℕ) = 0 ∧ (iN : ℕ) + 1 = n := ⟨rfl, by dsimp [iN]; omega⟩
          simp [hkN, h2, hn0]
        · have h1 : ¬ ((k : ℕ) = (iN : ℕ) + 1) := by have := k.isLt; dsimp [iN]; omega
          have h2 : ¬ ((k : ℕ) = 0 ∧ (iN : ℕ) + 1 = n) := fun h ↦ hk0 (Fin.ext h.1)
          simp [hkN, hk0, h1, h2]
    simp_rw [hC]; rw [sum_univ_pair hne0N.symm _ (fun k hkN hk0 ↦ by simp [hkN, hk0])]
    simp [hne0N]; ring
  obtain ⟨hG00, hGNN, hGN0, hG0N⟩ := trackG_inv_corner_entries hn hα hφ hψ
  set z₁ := trackZ₁ φ ψ; set z₂ := trackZ₂ φ ψ
  have hz12 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (trackZ₁_ne_trackZ₂ hφ hψ).symm
  have hd1 : 1 - α * z₁ ^ n ≠ 0 := one_sub_mul_trackZ₁_pow_ne_zero (by omega) hα hφ hψ
  have hd2 : 1 - α * z₂ ^ n ≠ 0 := one_sub_mul_trackZ₂_pow_ne_zero (by omega) hα hφ hψ
  have hmulz : z₁ * z₂ = 1 := trackZ₁_mul_trackZ₂ hφ ψ
  have hpow1 : z₁ ^ n = z₁ * z₁ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow2 : z₂ ^ n = z₂ * z₂ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hre_id : (α * φ) * trackU n α φ ψ iN - φ ^ 2 * trackU n α φ ψ i0 =
      (trackOmegaPlus n α φ ψ).re := by
    rw [re_trackOmegaPlus]; simp only [trackU, i0, iN, pow_zero]
    change (α * φ) * ((1 / (φ * (z₂ - z₁))) *
          (z₁ ^ (n - 1) / (1 - α * z₁ ^ n) - z₂ ^ (n - 1) / (1 - α * z₂ ^ n))) -
        φ ^ 2 * ((1 / (φ * (z₂ - z₁))) * (1 / (1 - α * z₁ ^ n) - 1 / (1 - α * z₂ ^ n))) =
      (1 / (z₂ - z₁)) * ((z₁ - φ) / (1 - α * z₁ ^ n) - (z₂ - φ) / (1 - α * z₂ ^ n))
    have hstep1 : z₁ ^ (n - 1) = z₂ * z₁ ^ n := by
      rw [hpow1]; linear_combination z₁ ^ (n - 1) * (by linear_combination -hmulz : 1 - z₂ * z₁ = 0)
    have hstep2 : z₂ ^ (n - 1) = z₁ * z₂ ^ n := by
      rw [hpow2]; linear_combination z₂ ^ (n - 1) * (by linear_combination -hmulz : 1 - z₁ * z₂ = 0)
    have hfrac :
        (α * z₂ * z₁ ^ n - φ) / (1 - α * z₁ ^ n) - (α * z₁ * z₂ ^ n - φ) / (1 - α * z₂ ^ n) =
          (z₁ - φ) / (1 - α * z₁ ^ n) - (z₂ - φ) / (1 - α * z₂ ^ n) := by
      have hαz : α ^ 2 * (z₁ ^ n * z₂ ^ n) = 1 := by rw [hα2, ← mul_pow, hmulz, one_pow, mul_one]
      rw [div_sub_div _ _ hd1 hd2, div_sub_div _ _ hd1 hd2]; congr 1
      linear_combination (z₁ - z₂) * hαz
    have hlhs :
        (α * φ) * ((1 / (φ * (z₂ - z₁))) *
            (z₂ * z₁ ^ n / (1 - α * z₁ ^ n) - z₁ * z₂ ^ n / (1 - α * z₂ ^ n))) -
          φ ^ 2 * ((1 / (φ * (z₂ - z₁))) * (1 / (1 - α * z₁ ^ n) - 1 / (1 - α * z₂ ^ n))) =
        (1 / (z₂ - z₁)) * ((α * z₂ * z₁ ^ n - φ) / (1 - α * z₁ ^ n) -
          (α * z₁ * z₂ ^ n - φ) / (1 - α * z₂ ^ n)) := by field_simp [hφ, hz12, hd1, hd2]; ring
    rw [hstep1, hstep2, hlhs, hfrac]
  have him_prod : φ * trackU n α φ ψ i0 * ψ =
      (1 / (z₂ - z₁)) * (ψ / (1 - α * z₁ ^ n) - ψ / (1 - α * z₂ ^ n)) := by
    simp only [trackU, i0, pow_zero]
    change φ * ((1 / (φ * (z₂ - z₁))) * (1 / (1 - α * z₁ ^ n) - 1 / (1 - α * z₂ ^ n))) * ψ =
      (1 / (z₂ - z₁)) * (ψ / (1 - α * z₁ ^ n) - ψ / (1 - α * z₂ ^ n))
    field_simp [hφ, hz12, hd1, hd2]
  have hdiag_eq : (trackU n α φ ψ iN - φ * α * trackU n α φ ψ i0) * (α * φ) =
      (trackOmegaPlus n α φ ψ).re := by
    rw [show (trackU n α φ ψ iN - φ * α * trackU n α φ ψ i0) * (α * φ) =
        (α * φ) * trackU n α φ ψ iN - φ ^ 2 * α ^ 2 * trackU n α φ ψ i0 by ring, hα2, mul_one]
    exact hre_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM, Matrix.fromBlocks_apply₁₁, hmulE (G⁻¹ * Cᵀ) iN, hGCt iN, hGN0, hGNN]; exact hdiag_eq
  · rw [hM, Matrix.fromBlocks_apply₂₂, hmulEt (G⁻¹ * C) i0, hGC i0, hG0N, hG00]; exact hdiag_eq
  · rw [hM, Matrix.fromBlocks_apply₁₂, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, hmulEt G⁻¹ iN]
    change -(ψ * (G⁻¹ iN iN * (α * φ))) = -bR; rw [hGNN]; dsimp [bR]; rw [← him_prod]; ring
  · rw [hM, Matrix.fromBlocks_apply₂₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      hmulE G⁻¹ i0, hG00]; dsimp [bR]; rw [← him_prod]; ring

private def trackMiddleEmb {n : ℕ} (hn : 1 ≤ n) : Fin 2 ↪ Fin n ⊕ Fin n where
  toFun i := if i = 0 then Sum.inl ⟨n - 1, by omega⟩ else Sum.inr ⟨0, by omega⟩
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma trackMiddleEmb_zero {n : ℕ} (hn : 1 ≤ n) :
    trackMiddleEmb hn 0 = Sum.inl ⟨n - 1, by omega⟩ := rfl
private lemma trackMiddleEmb_one {n : ℕ} (hn : 1 ≤ n) :
    trackMiddleEmb hn 1 = Sum.inr ⟨0, by omega⟩ := rfl

/-- Exact characteristic polynomial of the complexified perturbation matrix
`((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal` for `3 < n`, `α ∈ {1, -1}`,
`φ ≠ 0`, and `ψ ≠ 0`. -/
theorem charpoly_trackScalar_perturbation {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    (((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal).charpoly =
      Polynomial.X ^ (2 * n - 2) * (Polynomial.X - Polynomial.C (trackOmegaPlus n α φ ψ)) *
        (Polynomial.X - Polynomial.C (trackOmegaMinus n α φ ψ)) := by
  have hn1 : 1 ≤ n := by omega
  set M := (trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ; set Mc := M.map Complex.ofReal
  let U : Matrix (Fin n ⊕ Fin n) (Fin 2) ℂ := Matrix.of fun i k ↦ Mc i (trackMiddleEmb hn1 k)
  let V : Matrix (Fin 2) (Fin n ⊕ Fin n) ℂ :=
    Matrix.of fun k j ↦ if j = trackMiddleEmb hn1 k then 1 else 0
  have hUV : Mc = U * V := by
    ext i j; symm; rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U, V, Matrix.of_apply, Fin.isValue, trackMiddleEmb_zero, trackMiddleEmb_one]
    by_cases hj0 : j = Sum.inl ⟨n - 1, by omega⟩
    · subst hj0; simp
    · by_cases hj1 : j = Sum.inr ⟨0, by omega⟩
      · subst hj1; simp
      · simp only [hj0, hj1, ↓reduceIte, mul_zero, add_zero]; dsimp only [Mc, M]
        rw [Matrix.map_apply, trackScalarM_zero_col hn α φ ψ i j hj0 hj1, Complex.ofReal_zero]
  let M2 : Matrix (Fin 2) (Fin 2) ℂ := V * U
  have hM2_apply (r c : Fin 2) : M2 r c = Mc (trackMiddleEmb hn1 r) (trackMiddleEmb hn1 c) := by
    dsimp only [M2]; rw [Matrix.mul_apply, Finset.sum_eq_single (trackMiddleEmb hn1 r)]
    · simp [U, V]
    · intro j _ hj; simp [V, hj]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  have hle : Fintype.card (Fin 2) ≤ Fintype.card (Fin n ⊕ Fin n) := by
    rw [Fintype.card_fin, hcard]; omega
  rw [hUV, Matrix.charpoly_mul_comm_of_le U V hle, Fintype.card_fin, hcard]
  change Polynomial.X ^ (2 * n - 2) * M2.charpoly = _; rw [Matrix.charpoly_fin_two]
  obtain ⟨ha00, ha11, ha01, ha10⟩ := trackScalarM_middle_block hn hα hφ hψ
  set reω := (trackOmegaPlus n α φ ψ).re; set imω := (trackOmegaPlus n α φ ψ).im
  set bR := α * ((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
    (ψ / (1 - α * trackZ₁ φ ψ ^ n) - ψ / (1 - α * trackZ₂ φ ψ ^ n)))
  have hbR_sq : bR ^ 2 = imω ^ 2 := by
    have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
    dsimp [imω, bR]; rw [im_trackOmegaPlus]
    linear_combination ((1 / (trackZ₂ φ ψ - trackZ₁ φ ψ)) *
      (ψ / (1 - α * trackZ₁ φ ψ ^ n) - ψ / (1 - α * trackZ₂ φ ψ ^ n))) ^ 2 * hα2
  have hM00 : M2 0 0 = (reω : ℂ) := by
    rw [hM2_apply, trackMiddleEmb_zero]; dsimp only [Mc, M]; rw [Matrix.map_apply]
    exact congrArg Complex.ofReal ha00
  have hM11 : M2 1 1 = (reω : ℂ) := by
    rw [hM2_apply, trackMiddleEmb_one]; dsimp only [Mc, M]; rw [Matrix.map_apply]
    exact congrArg Complex.ofReal ha11
  have hM01 : M2 0 1 = -(bR : ℂ) := by
    rw [hM2_apply, trackMiddleEmb_zero, trackMiddleEmb_one]; dsimp only [Mc, M]
    rw [Matrix.map_apply, ha01, Complex.ofReal_neg]
  have hM10 : M2 1 0 = (bR : ℂ) := by
    rw [hM2_apply, trackMiddleEmb_one, trackMiddleEmb_zero]; dsimp only [Mc, M]
    rw [Matrix.map_apply, ha10]
  have htr : Matrix.trace M2 = 2 * (reω : ℂ) := by rw [Matrix.trace_fin_two, hM00, hM11]; ring
  have hdet : Matrix.det M2 = (reω : ℂ) ^ 2 + (imω : ℂ) ^ 2 := by
    rw [Matrix.det_fin_two, hM00, hM11, hM01, hM10]
    linear_combination (by exact_mod_cast hbR_sq : (bR : ℂ) ^ 2 = (imω : ℂ) ^ 2)
  have hωp : trackOmegaPlus n α φ ψ = (reω : ℂ) + (imω : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  have hωm : trackOmegaMinus n α φ ψ = (reω : ℂ) - (imω : ℂ) * Complex.I := by
    calc trackOmegaMinus n α φ ψ =
          ((trackOmegaMinus n α φ ψ).re : ℂ) + ((trackOmegaMinus n α φ ψ).im : ℂ) * Complex.I :=
          (Complex.re_add_im _).symm
      _ = (reω : ℂ) - (imω : ℂ) * Complex.I := by
          rw [← re_trackOmegaPlus_eq_re_trackOmegaMinus, show (trackOmegaMinus n α φ ψ).im = -imω
            by linarith [im_trackOmegaPlus_eq_neg_im_trackOmegaMinus n α φ ψ]]; push_cast; ring
  have hsum_ω : trackOmegaPlus n α φ ψ + trackOmegaMinus n α φ ψ = 2 * (reω : ℂ) := by
    rw [hωp, hωm]; ring
  have hprod_ω : trackOmegaPlus n α φ ψ * trackOmegaMinus n α φ ψ =
      (reω : ℂ) ^ 2 + (imω : ℂ) ^ 2 := by
    rw [hωp, hωm]; ring_nf; rw [Complex.I_sq]; ring
  rw [htr, hdet, ← hsum_ω, ← hprod_ω, map_add, map_mul]; ring

/-- Exact spectrum of the complexified scalar perturbation matrix
`((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal` for `3 < n`, `α ∈ {1, -1}`,
`φ ≠ 0`, and `ψ ≠ 0`. -/
theorem spectrum_trackScalar_perturbation {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    spectrum ℂ (((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal) =
      {0, trackOmegaPlus n α φ ψ, trackOmegaMinus n α φ ψ} := by
  ext μ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_trackScalar_perturbation hn hα hφ hψ]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by omega : 2 * n - 2 ≠ 0),
    sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Preconditioned decomposition `(P(α))⁻¹ P(0) = I + (P(α))⁻¹ R` for `2 ≤ n`, `α ∈ {1, -1}`,
and `ψ ≠ 0`. -/
theorem inv_trackScalarP_mul_zero_eq_one_add {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α = 1 ∨ α = -1) (φ : ℝ) {ψ : ℝ} (hψ : ψ ≠ 0) :
    (trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ =
      1 + (trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ := by
  have hunit := isUnit_trackScalarP hn hα φ hψ
  rw [trackScalarP_zero_eq_add_trackScalarR n α φ ψ, Matrix.mul_add,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- Exact spectrum of the complexified scalar preconditioned system matrix
`((trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal` for `3 < n`, `α ∈ {1, -1}`,
`φ ≠ 0`, and `ψ ≠ 0`. -/
theorem spectrum_trackScalar_preconditioned {n : ℕ} (hn : 3 < n) {α φ ψ : ℝ}
    (hα : α = 1 ∨ α = -1) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    spectrum ℂ (((trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal) =
      {1, 1 + trackOmegaPlus n α φ ψ, 1 + trackOmegaMinus n α φ ψ} := by
  set M := ((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal
  have hmap : ((trackScalarP n α φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal = 1 + M := by
    rw [inv_trackScalarP_mul_zero_eq_one_add (by omega) hα φ hψ]
    ext r c; by_cases hrc : r = c <;> simp [M, hrc]
  rw [hmap]; ext θ
  have hshift : θ ∈ spectrum ℂ (1 + M) ↔ θ - 1 ∈ spectrum ℂ M := by
    simp only [spectrum.mem_iff, map_sub, map_one]
    exact not_congr <| Iff.of_eq <| congrArg IsUnit (by abel)
  rw [hshift, show M = ((trackScalarP n α φ ψ)⁻¹ * trackScalarR n α φ).map Complex.ofReal from rfl,
    spectrum_trackScalar_perturbation hn hα hφ hψ]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero]
  exact ⟨by rintro (rfl | h | h); · exact Or.inl rfl
            · exact Or.inr (Or.inl (by linear_combination h))
            · exact Or.inr (Or.inr (by linear_combination h)),
    by rintro (rfl | rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (Or.inl (by ring));
      exact Or.inr (Or.inr (by ring))]⟩

private def isMiddleIdx (n : ℕ) : Fin n ⊕ Fin n → Bool
  | Sum.inl i => decide ((i : ℕ) = n - 1)
  | Sum.inr i => decide ((i : ℕ) = 0)

/-- Diagonalizability over `ℂ` of the scalar tracking preconditioned matrix
`((trackScalarP n (-1) φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal` when `3 < n`,
`0 < φ < 1`, and `ψ ≠ 0`. -/
theorem exists_diagonalization_trackScalar_preconditioned {n : ℕ} (hn : 3 < n) {φ ψ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hψ : ψ ≠ 0) :
    ∃ (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (d : (Fin n ⊕ Fin n) → ℂ),
      IsUnit V ∧
      ((trackScalarP n (-1) φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal =
        V * Matrix.diagonal d * V⁻¹ ∧
      ∀ i, d i ∈ ({1, 1 + trackOmegaPlus n (-1) φ ψ, 1 + trackOmegaMinus n (-1) φ ψ} : Set ℂ) := by
  classical
  have hα : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  set M := (trackScalarP n (-1) φ ψ)⁻¹ * trackScalarR n (-1) φ; set Mc := M.map Complex.ofReal
  set ω₁ := trackOmegaPlus n (-1) φ ψ; set ω₂ := trackOmegaMinus n (-1) φ ψ
  have hω₁_ne : ω₁ ≠ 0 := trackOmegaPlus_ne_zero n hφ0 hφ1 ψ
  have hω₂_ne : ω₂ ≠ 0 := trackOmegaMinus_ne_zero n hφ0 hφ1 ψ
  let p : Fin n ⊕ Fin n → Prop := fun x ↦ isMiddleIdx n x = true
  let x0 : {x // p x} := ⟨Sum.inl ⟨n - 1, by omega⟩, by simp [p, isMiddleIdx]⟩
  let x1 : {x // p x} := ⟨Sum.inr ⟨0, by omega⟩, by simp [p, isMiddleIdx]⟩
  let e2 : Fin 2 ≃ {x // p x} := {
    toFun := fun k ↦ if k = 0 then x0 else x1
    invFun := fun x ↦ match x.1 with | Sum.inl _ => 0 | Sum.inr _ => 1
    left_inv := fun k ↦ by fin_cases k <;> rfl
    right_inv := fun ⟨x, hx⟩ ↦ by
      cases x <;> simp only [p, isMiddleIdx, decide_eq_true_eq] at hx
      · exact Subtype.ext (congrArg Sum.inl (Fin.ext hx.symm))
      · exact Subtype.ext (congrArg Sum.inr (Fin.ext hx.symm)) }
  let e : ({x // ¬ p x} ⊕ Fin 2) ≃ (Fin n ⊕ Fin n) :=
    (Equiv.sumCongr (Equiv.refl _) e2).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl p))
  let B12 : Matrix {x // ¬ p x} (Fin 2) ℂ := fun r c ↦ Mc r.1 (e2 c).1
  let B22 : Matrix (Fin 2) (Fin 2) ℂ := fun r c ↦ Mc (e2 r).1 (e2 c).1
  have hMc_reidx : Matrix.reindex e.symm e.symm Mc = Matrix.fromBlocks 0 B12 0 B22 := by
    ext r c; cases r with
    | inl r' => cases c with
      | inl c' =>
        change Mc r'.1 c'.1 = 0
        have hj1 : c'.1 ≠ Sum.inl ⟨n - 1, by omega⟩ :=
          fun h ↦ c'.2 (by rw [h]; simp [p, isMiddleIdx])
        have hj2 : c'.1 ≠ Sum.inr ⟨0, by omega⟩ := fun h ↦ c'.2 (by rw [h]; simp [p, isMiddleIdx])
        simp [Mc, M, trackScalarM_zero_col hn (-1) φ ψ r'.1 c'.1 hj1 hj2]
      | inr _ => rfl
    | inr r' => cases c with
      | inl c' =>
        change Mc (e2 r').1 c'.1 = 0
        have hj1 : c'.1 ≠ Sum.inl ⟨n - 1, by omega⟩ :=
          fun h ↦ c'.2 (by rw [h]; simp [p, isMiddleIdx])
        have hj2 : c'.1 ≠ Sum.inr ⟨0, by omega⟩ := fun h ↦ c'.2 (by rw [h]; simp [p, isMiddleIdx])
        simp [Mc, M, trackScalarM_zero_col hn (-1) φ ψ (e2 r').1 c'.1 hj1 hj2]
      | inr _ => rfl
  obtain ⟨ha00, ha11, ha01, ha10⟩ := trackScalarM_middle_block hn hα hφ0.ne' hψ
  set a : ℂ := ((trackOmegaPlus n (-1) φ ψ).re : ℂ)
  set b : ℂ := ((trackOmegaPlus n (-1) φ ψ).im : ℂ)
  have he2_0 : (e2 0).1 = Sum.inl ⟨n - 1, by omega⟩ := rfl
  have he2_1 : (e2 1).1 = Sum.inr ⟨0, by omega⟩ := rfl
  have hB00 : B22 0 0 = a := by
    dsimp only [B22, Mc, M]; rw [he2_0, Matrix.map_apply]; exact congrArg Complex.ofReal ha00
  have hB11 : B22 1 1 = a := by
    dsimp only [B22, Mc, M]; rw [he2_1, Matrix.map_apply]; exact congrArg Complex.ofReal ha11
  have hB01 : B22 0 1 = b := by
    dsimp only [B22, Mc, M]; rw [he2_0, he2_1, Matrix.map_apply, ha01]; dsimp [b]
    rw [im_trackOmegaPlus]; push_cast; ring
  have hB10 : B22 1 0 = -b := by
    dsimp only [B22, Mc, M]; rw [he2_1, he2_0, Matrix.map_apply, ha10]; dsimp [b]
    rw [im_trackOmegaPlus]; push_cast; ring
  have hω₁_ab : ω₁ = a + b * Complex.I := (Complex.re_add_im _).symm
  have hω₂_ab : ω₂ = a - b * Complex.I := by
    calc ω₂ = (ω₂.re : ℂ) + (ω₂.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
      _ = a - b * Complex.I := by
        rw [← re_trackOmegaPlus_eq_re_trackOmegaMinus, show ω₂.im = -(trackOmegaPlus n (-1) φ ψ).im
          by linarith [im_trackOmegaPlus_eq_neg_im_trackOmegaMinus n (-1) φ ψ]]; push_cast; ring
  let S2 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦ if r = 0 then 1 else if c = 0 then Complex.I else -Complex.I
  let S2inv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦ (2 : ℂ)⁻¹ * (if c = 0 then 1 else if r = 0 then -Complex.I else Complex.I)
  have hS2_mul : S2 * S2inv = 1 := by
    ext r c; fin_cases r <;> fin_cases c
    · simp [S2, S2inv, Matrix.mul_apply]
    · simp [S2, S2inv, Matrix.mul_apply]
    · simp [S2, S2inv, Matrix.mul_apply]
    · simp [S2, S2inv, Matrix.mul_apply]; ring_nf; rw [Complex.I_sq]; norm_num
  have hB22_S2 : B22 * S2 = S2 * Matrix.diagonal ![ω₁, ω₂] := by
    ext r c; fin_cases r <;> fin_cases c
    · simp only [Fin.zero_eta, S2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Fin.isValue, ↓reduceIte, one_ne_zero,
        hB00, hB01, hω₁_ab]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, S2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, hB00, hB01, hω₂_ab]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, S2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Fin.isValue, ↓reduceIte, one_ne_zero,
        hB10, hB11, hω₁_ab]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [Fin.mk_one, S2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, hB10, hB11, hω₂_ab]; ring_nf; rw [Complex.I_sq]; ring
  let d2 : Fin 2 → ℂ := ![ω₁, ω₂]; let d2inv : Fin 2 → ℂ := ![ω₁⁻¹, ω₂⁻¹]
  have hd2_mul : Matrix.diagonal d2inv * Matrix.diagonal d2 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext r c
    fin_cases r <;> fin_cases c <;> simp [d2, d2inv, inv_mul_cancel₀ hω₁_ne, inv_mul_cancel₀ hω₂_ne]
  let X : Matrix {x // ¬ p x} (Fin 2) ℂ := B12 * S2 * Matrix.diagonal d2inv
  let W : Matrix ({x // ¬ p x} ⊕ Fin 2) ({x // ¬ p x} ⊕ Fin 2) ℂ := Matrix.fromBlocks 1 X 0 S2
  let Winv : Matrix ({x // ¬ p x} ⊕ Fin 2) ({x // ¬ p x} ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks 1 (-X * S2inv) 0 S2inv
  have hW_mul : W * Winv = 1 := by
    simp only [W, Winv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hS2_mul, Matrix.neg_mul,
      ← Matrix.fromBlocks_one]; congr 1; abel
  let d0 : ({x // ¬ p x} ⊕ Fin 2) → ℂ := Sum.elim (fun _ ↦ 0) d2
  have hdiag_d0 : Matrix.diagonal d0 = Matrix.fromBlocks 0 0 0 (Matrix.diagonal d2) := by
    ext r c; cases r <;> cases c <;> simp [d0, Matrix.diagonal_apply]
  have hblock_intertwine : Matrix.fromBlocks 0 B12 0 B22 * W = W * Matrix.diagonal d0 := by
    rw [hdiag_d0]; simp only [W, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, d2, hB22_S2]; congr 1
    simp only [X, d2, Matrix.mul_assoc, hd2_mul, Matrix.mul_one]
  let d1 : ({x // ¬ p x} ⊕ Fin 2) → ℂ := fun k ↦ 1 + d0 k
  have hshift_diag : 1 + Matrix.fromBlocks 0 B12 0 B22 = W * Matrix.diagonal d1 * Winv := by
    have hd1_eq : Matrix.diagonal d1 = 1 + Matrix.diagonal d0 := by
      ext r c; by_cases h : r = c <;> simp [d1, h]
    rw [hd1_eq, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hW_mul, ← hblock_intertwine,
      Matrix.mul_assoc, hW_mul, Matrix.mul_one]
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  let V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := f W
  let Vinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := f Winv
  let d : (Fin n ⊕ Fin n) → ℂ := fun i ↦ d1 (e.symm i)
  have hV_mul : V * Vinv = 1 := by dsimp only [V, Vinv]; rw [← map_mul, hW_mul, map_one]
  have hVunit : IsUnit V := IsUnit.of_mul_eq_one Vinv hV_mul
  have hVinv_eq : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hV_mul
  have hdiag_reidx : f (Matrix.diagonal d1) = Matrix.diagonal d := by
    ext r c; simp [f, Matrix.reindex_apply, Matrix.diagonal_apply, d, Equiv.eq_symm_apply]
  have hPre_eq : ((trackScalarP n (-1) φ ψ)⁻¹ * trackScalarP n 0 φ ψ).map Complex.ofReal =
      1 + Mc := by
    rw [inv_trackScalarP_mul_zero_eq_one_add (by omega) hα φ hψ]
    ext r c; by_cases hrc : r = c <;> simp [Mc, M, hrc]
  have hMc_back : 1 + Mc = f (1 + Matrix.fromBlocks 0 B12 0 B22) := by
    rw [← hMc_reidx, map_add, map_one]; congr 1
    exact (f.apply_symm_apply Mc).symm
  refine ⟨V, d, hVunit, ?_, ?_⟩
  · rw [hPre_eq, hMc_back, hshift_diag, hVinv_eq]; dsimp only [V, Vinv]
    rw [map_mul, map_mul, hdiag_reidx]
  · intro i; dsimp [d, d1, d0]
    cases hsymm : e.symm i with
    | inl _ => simp
    | inr k => fin_cases k <;> simp [d2]

end Papers.arxiv_2302_06406
