module

/- Source paper attribution (adapted work):
   Adapted from: Xueyi Bu and Brian Plancher, "Symmetric Stair Preconditioning of Linear Systems
   for Parallel Trajectory Optimization", arXiv:2309.06427 (2023-09-12),
   https://arxiv.org/abs/2309.06427. Copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2309_06427.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Analysis of Left, Right, and Additive Stair Preconditioners

Formalization of the spectral and eigenpair results for left, right, and additive stair
preconditioners (`tex/4_stair.tex`):

1. **Right-stair even/odd block projections**:
   `Papers.«arxiv-2309.06427».oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit`,
   `Papers.«arxiv-2309.06427».evenBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit`,
   `Papers.«arxiv-2309.06427».evenBlockVec_inv_blockDiagPart_mul_stairRightSplit`, and
   `Papers.«arxiv-2309.06427».oddBlockVec_inv_blockDiagPart_mul_stairRightSplit`.
2. **Lemma 3.1 (`\label{lemma}`, first)**: characteristic-polynomial and spectrum equality
   `Papers.«arxiv-2309.06427».charpoly_stairLeftIter_eq_stairRightIter`,
   `Papers.«arxiv-2309.06427».spectrum_stairLeftIter_eq_stairRightIter`, singularity
   `Papers.«arxiv-2309.06427».not_isUnit_stairRightSplit`, and `0` in the spectrum
   `Papers.«arxiv-2309.06427».zero_mem_spectrum_stairLeftIter`.
3. **Lemma 3.2 (`\label{lemma}`, second)**: left/right splitting equations
   `Papers.«arxiv-2309.06427».inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq`,
   `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairLeftSplit_eq`,
   `Papers.«arxiv-2309.06427».inv_stairRightMatrix_sub_mul_stairRightSplit_eq`,
   `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairRightSplit_eq`,
   `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».stairRightIter_mulVec_oddBlockVec`, and nonzero-eigenpair
   correspondence `Papers.«arxiv-2309.06427».IsEigenpair.stairRightIter_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.stairLeftIter_of_stairRightIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.evenBlockVec_ne_zero_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.oddBlockVec_ne_zero_of_stairLeftIter`, and
   `IsEigenpair.evenBlockVec_ne_zero_and_oddBlockVec_ne_zero_of_stairRightIter`
   (in `Papers.«arxiv-2309.06427»`; note: `tex/4_stair.tex:189` misprints "Lemma 4.1" when
   referring to Lemma 3.1 inside the proof of Lemma 3.2).
4. **Subsection 3.1 zero-eigenvalue counting**: exact kernel characterization and rank/nullity
   formulas `Papers.«arxiv-2309.06427».ker_stairLeftIter_eq_evenBlockVec_eq_zero`,
   `Papers.«arxiv-2309.06427».finrank_ker_stairLeftIter`,
   `Papers.«arxiv-2309.06427».rank_stairLeftIter`, and for odd `n` type-2 null vectors of
   `stairRightSplit S`
   (`Papers.«arxiv-2309.06427».evenBlockVecLinearMap`,
   `Papers.«arxiv-2309.06427».oddRightNullLinearMap`,
   `Papers.«arxiv-2309.06427».oddRightNullLinearMap_mem_ker_stairRightSplit`,
   `Papers.«arxiv-2309.06427».finrank_oddBlockVec_ker_stairRightIter_ge_of_odd`).
5. **Theorem 3.3 (`\label{thm}`)**: unit eigenvalues of `\Phi_{add}^{-1} S` from type-2 zero
   eigenvectors
   (`Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_stairLeftIter_zero`,
   `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_stairRightIter_zero`).
6. **Theorem 3.4 (`\label{thm3.4}`)**: closed-form eigenpairs
   `(1 - (\lambda \pm r)/2, v_e \pm r v_o)` of `\Phi_{add}^{-1} S` over any field with `2 ≠ 0`
   and specialized to `ℝ` and `ℂ`
   (`Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_sq`,
   `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_real_sqrt`,
   `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_complex_sqrt`).
7. **Theorem 3.5 (`\label{thm3.5}`)**: positive definiteness of `\Psi_l + \Psi_r`,
   `\Phi_{add}^{-1}`, and positivity and reality of all eigenvalues of `\Phi_{add}^{-1} S`
   for symmetric positive-definite block-tridiagonal `S`
   (`Papers.«arxiv-2309.06427».posDef_block_of_posDef`,
   `Papers.«arxiv-2309.06427».posDef_blockDiagPart_of_posDef`,
   `Papers.«arxiv-2309.06427».posDef_stairLeftMatrix_add_stairRightMatrix`,
   `Papers.«arxiv-2309.06427».posDef_addStairPrecondInv`,
   `Papers.«arxiv-2309.06427».isReal_and_pos_of_isEigenpair_addStairPrecondInv_mul`,
   `Papers.«arxiv-2309.06427».pos_of_real_isEigenpair_addStairPrecondInv_mul`).

## Main declarations

- `Papers.«arxiv-2309.06427».oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit`,
  `Papers.«arxiv-2309.06427».evenBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit`,
  `Papers.«arxiv-2309.06427».evenBlockVec_inv_blockDiagPart_mul_stairRightSplit`,
  `Papers.«arxiv-2309.06427».oddBlockVec_inv_blockDiagPart_mul_stairRightSplit`,
  `Papers.«arxiv-2309.06427».charpoly_stairLeftIter_eq_stairRightIter`,
  `Papers.«arxiv-2309.06427».spectrum_stairLeftIter_eq_stairRightIter`,
  `Papers.«arxiv-2309.06427».not_isUnit_stairRightSplit`,
  `Papers.«arxiv-2309.06427».zero_mem_spectrum_stairLeftIter`,
  `Papers.«arxiv-2309.06427».inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq`,
  `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairLeftSplit_eq`,
  `Papers.«arxiv-2309.06427».inv_stairRightMatrix_sub_mul_stairRightSplit_eq`,
  `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairRightSplit_eq`,
  `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».stairRightIter_mulVec_oddBlockVec`,
  `Papers.«arxiv-2309.06427».IsEigenpair.stairRightIter_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.stairLeftIter_of_stairRightIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.evenBlockVec_ne_zero_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.oddBlockVec_ne_zero_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».ker_stairLeftIter_eq_evenBlockVec_eq_zero`,
  `Papers.«arxiv-2309.06427».finrank_ker_stairLeftIter`,
  `Papers.«arxiv-2309.06427».rank_stairLeftIter`,
  `Papers.«arxiv-2309.06427».evenBlockVecLinearMap`,
  `Papers.«arxiv-2309.06427».oddRightNullLinearMap`,
  `Papers.«arxiv-2309.06427».oddRightNullLinearMap_mem_ker_stairRightSplit`,
  `Papers.«arxiv-2309.06427».finrank_oddBlockVec_ker_stairRightIter_ge_of_odd`,
  `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_stairLeftIter_zero`,
  `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_stairRightIter_zero`,
  `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_of_sq`,
  `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_real_sqrt`,
  `Papers.«arxiv-2309.06427».IsEigenpair.addStairPrecondInv_mul_complex_sqrt`,
  `Papers.«arxiv-2309.06427».posDef_block_of_posDef`,
  `Papers.«arxiv-2309.06427».posDef_blockDiagPart_of_posDef`,
  `Papers.«arxiv-2309.06427».posDef_stairLeftMatrix_add_stairRightMatrix`,
  `Papers.«arxiv-2309.06427».posDef_addStairPrecondInv`,
  `Papers.«arxiv-2309.06427».isReal_and_pos_of_isEigenpair_addStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».pos_of_real_isEigenpair_addStairPrecondInv_mul`.

## Source correspondence

- `tex/4_stair.tex` (Lemmas 3.1–3.2, `\eqref{eq:split_1}`–
  `\eqref{eq:rve}`, Subsection 3.1 zero-eigenvalue multiplicity analysis, Theorems 3.3, 3.4, and
  3.5; `tex/4_stair.tex:189` misprints "Lemma 4.1" for Lemma 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2309_06427

open scoped Matrix ComplexOrder MatrixOrder


/-! ### 1. Right-stair even/odd projections -/

section RightProjections
variable {n m : ℕ} {R : Type*}

private lemma inv_stairRightMatrix_sub_block_apply [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {i j : Fin n} (hi : Odd i.1) :
    block ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) i j = 0 := by
  have hsub := inv_stairRightMatrix_sub_inv_blockDiagPart hD hT
  have hrow : ∀ k : Fin n, block (stairLeftSplit S) i k = 0 := fun k ↦ by
    rw [block_stairLeftSplit, block_stairLeftMatrix]
    by_cases heq : i = k
    · subst heq; simp
    · by_cases hadj : Int.natAbs ((i : ℤ) - k) = 1
      · simp [heq, hi, hadj]
      · have hgt : 1 < Int.natAbs ((i : ℤ) - k) := by
          have : i.1 ≠ k.1 := fun h ↦ heq (Fin.ext h); omega
        simp [heq, hadj, hT i k hgt]
  rw [hsub, block_mul, Finset.sum_eq_zero]
  intro k _; rw [block_mul, Finset.sum_eq_single i _ (by simp)]
  · rw [hrow k, Matrix.mul_zero, Matrix.zero_mul]
  · intro l _ hli; rw [block_inv_blockDiagPart hD i l, ite_eq_right hli.symm, Matrix.zero_mul]

/-- The vector `((\Psi_r^{-1} - D^{-1}) P_r) *ᵥ v` is supported on 1-based odd blocks. -/
theorem oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    oddBlockVec ((((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v) =
      (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_; rw [blockVec_oddBlockVec]
  rcases Nat.even_or_odd i.1 with he | ho
  · rw [ite_eq_left he]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), blockVec_mulVec]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [block_mul, Finset.sum_eq_zero fun k _ ↦ by
      rw [inv_stairRightMatrix_sub_block_apply hD hT ho, Matrix.zero_mul], Matrix.zero_mulVec]

/-- The 1-based even block projection of `((\Psi_r^{-1} - D^{-1}) P_r) *ᵥ v` vanishes. -/
theorem evenBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    evenBlockVec ((((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v) =
      0 := by
  rw [← oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit hD hT v, evenBlockVec_oddBlockVec]

/-- The vector `(D^{-1} P_r) *ᵥ v` is supported on 1-based even blocks. -/
theorem evenBlockVec_inv_blockDiagPart_mul_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    evenBlockVec (((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v) =
      ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_; rw [blockVec_evenBlockVec]
  rcases Nat.even_or_odd i.1 with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), blockVec_mulVec]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    have hrow : ∀ k : Fin n, block (stairRightSplit S) i k = 0 := fun k ↦ by
      rw [block_stairRightSplit, block_stairRightMatrix]
      by_cases heq : i = k
      · subst heq; simp
      · by_cases hadj : Int.natAbs ((i : ℤ) - k) = 1
        · simp [heq, he, hadj]
        · have hgt : 1 < Int.natAbs ((i : ℤ) - k) := by
            have : i.1 ≠ k.1 := fun h ↦ heq (Fin.ext h); omega
          simp [heq, hadj, hT i k hgt]
    rw [block_mul, Finset.sum_eq_single i _ (by simp), block_inv_blockDiagPart hD, ite_eq_left rfl,
      hrow j, Matrix.mul_zero, Matrix.zero_mulVec]
    intro k _ hki; rw [block_inv_blockDiagPart hD i k, ite_eq_right hki.symm, Matrix.zero_mul]
  · rw [ite_eq_left ho]

/-- The 1-based odd block projection of `(D^{-1} P_r) *ᵥ v` vanishes. -/
theorem oddBlockVec_inv_blockDiagPart_mul_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    oddBlockVec (((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v) = 0 := by
  rw [← evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT v, oddBlockVec_evenBlockVec]

end RightProjections

/-! ### 2. Spectrum equality of `\Psi_l^{-1} P_l` and `\Psi_r^{-1} P_r` (Lemma 3.1) -/

section Lemma31
variable {n m : ℕ}

/-- Characteristic-polynomial identity for the left and right stair iteration matrices: for any
symmetric matrix `S`, `\Psi_l^{-1} P_l` and `\Psi_r^{-1} P_r` have the same characteristic
polynomial. -/
theorem charpoly_stairLeftIter_eq_stairRightIter {R : Type*} [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : S.IsSymm) :
    (stairLeftIter S).charpoly = (stairRightIter S).charpoly := by
  rw [← Matrix.charpoly_transpose (stairLeftIter S), stairLeftIter_transpose hS,
    Matrix.charpoly_mul_comm, ← stairRightIter_def]

/-- Spectrum equality over a field `K`: for symmetric `S`, `\Psi_l^{-1} P_l` and
`\Psi_r^{-1} P_r` have the same spectrum. -/
theorem spectrum_stairLeftIter_eq_stairRightIter {K : Type*} [Field K]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hS : S.IsSymm) :
    spectrum K (stairLeftIter S) = spectrum K (stairRightIter S) := by
  ext lam
  simp [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_stairLeftIter_eq_stairRightIter hS]

/-- When `0 < n` and `0 < m`, `P_r` is singular because its first block row vanishes. -/
theorem not_isUnit_stairRightSplit {K : Type*} [Field K] (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hT : IsBlockTridiagonal S) :
    ¬ IsUnit (stairRightSplit S) := by
  intro hu
  let i0 : Fin n := ⟨0, hn⟩
  let a0 : Fin m := ⟨0, hm⟩
  have hrow : ∀ j : Fin n, block (stairRightSplit S) i0 j = 0 := fun j ↦ by
    rw [block_stairRightSplit, block_stairRightMatrix]
    by_cases hij : i0 = j
    · subst hij; simp
    · by_cases hadj : Int.natAbs ((i0 : ℤ) - j) = 1
      · rw [ite_eq_left (Or.inr ⟨by simp [i0], hadj⟩), sub_self]
      · have hgt : 1 < Int.natAbs ((i0 : ℤ) - j) := by
          have : i0.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
        rw [ite_eq_right (fun h ↦ by
          rcases h with rfl | ⟨_, h'⟩
          · exact hij rfl
          · exact hadj h'), zero_sub, hT i0 j hgt, neg_zero]
  have hdet0 : (stairRightSplit S).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero (i0, a0) fun ⟨j, b⟩ ↦ ?_
    rw [← block_apply (stairRightSplit S) i0 j a0 b, hrow j, Matrix.zero_apply]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet0

/-- When `0 < n` and `0 < m`, `0` belongs to the spectrum of `\Psi_l^{-1} P_l`
(and of `\Psi_r^{-1} P_r`). -/
theorem zero_mem_spectrum_stairLeftIter {K : Type*} [Field K] (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hS : S.IsSymm) (hT : IsBlockTridiagonal S) :
    (0 : K) ∈ spectrum K (stairLeftIter S) := by
  rw [spectrum_stairLeftIter_eq_stairRightIter hS, spectrum.zero_mem_iff,
    Matrix.isUnit_iff_isUnit_det, stairRightIter_def, Matrix.det_mul, isUnit_iff_ne_zero,
    not_ne_iff, mul_eq_zero]
  refine Or.inr ?_
  rw [← not_ne_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact not_isUnit_stairRightSplit hn hm hT

end Lemma31

/-! ### 3. Nonzero eigenpair transfer between `\Psi_l^{-1} P_l` and `\Psi_r^{-1} P_r`
(Lemma 3.2) -/

section Lemma32
variable {n m : ℕ} {K : Type*} [Field K]

/-- Even-block splitting identity for a left-stair eigenpair: for an eigenpair `(\lambda, v)` of
`\Psi_l^{-1} P_l`, `(\Psi_l^{-1} - D^{-1}) P_l v = \lambda v_e`. -/
theorem inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} {v : Fin n × Fin m → K} (h : IsEigenpair (stairLeftIter S) lam v) :
    (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v =
      lam • evenBlockVec v := by
  have hdecomp : stairLeftIter S =
      ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S +
        (blockDiagPart S)⁻¹ * stairLeftSplit S := by
    rw [stairLeftIter_def, ← Matrix.add_mul, sub_add_cancel]
  have hsum : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v +
      ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v =
        lam • evenBlockVec v + lam • oddBlockVec v := by
    calc (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v +
          ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v
        = stairLeftIter S *ᵥ v := by rw [hdecomp, Matrix.add_mulVec]
      _ = lam • v := h.mulVec_eq
      _ = lam • (evenBlockVec v + oddBlockVec v) := by rw [evenBlockVec_add_oddBlockVec]
      _ = lam • evenBlockVec v + lam • oddBlockVec v := smul_add _ _ _
  have heven := congrArg evenBlockVec hsum
  simp only [evenBlockVec_add, evenBlockVec_smul, evenBlockVec_evenBlockVec,
    evenBlockVec_oddBlockVec, smul_zero, add_zero,
    evenBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit hD,
    evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT] at heven
  exact heven

/-- Odd-block splitting identity for a left-stair eigenpair: for an eigenpair `(\lambda, v)` of
`\Psi_l^{-1} P_l`, `D^{-1} P_l v = \lambda v_o`. -/
theorem inv_blockDiagPart_mul_stairLeftSplit_eq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} {v : Fin n × Fin m → K} (h : IsEigenpair (stairLeftIter S) lam v) :
    ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v = lam • oddBlockVec v := by
  have hdecomp : stairLeftIter S =
      ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S +
        (blockDiagPart S)⁻¹ * stairLeftSplit S := by
    rw [stairLeftIter_def, ← Matrix.add_mul, sub_add_cancel]
  have hsum : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v +
      ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v =
        lam • evenBlockVec v + lam • oddBlockVec v := by
    calc (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v +
          ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v
        = stairLeftIter S *ᵥ v := by rw [hdecomp, Matrix.add_mulVec]
      _ = lam • v := h.mulVec_eq
      _ = lam • (evenBlockVec v + oddBlockVec v) := by rw [evenBlockVec_add_oddBlockVec]
      _ = lam • evenBlockVec v + lam • oddBlockVec v := smul_add _ _ _
  have hodd := congrArg oddBlockVec hsum
  simp only [oddBlockVec_add, oddBlockVec_smul, oddBlockVec_evenBlockVec, oddBlockVec_oddBlockVec,
    smul_zero, zero_add, oddBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit hD,
    oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT] at hodd
  exact hodd

/-- Odd-block splitting identity for a right-stair eigenpair: for an eigenpair `(\lambda, u)` of
`\Psi_r^{-1} P_r`, `(\Psi_r^{-1} - D^{-1}) P_r u = \lambda u_o`. -/
theorem inv_stairRightMatrix_sub_mul_stairRightSplit_eq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} {u : Fin n × Fin m → K} (h : IsEigenpair (stairRightIter S) lam u) :
    (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u =
      lam • oddBlockVec u := by
  have hdecomp : stairRightIter S =
      ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S +
        (blockDiagPart S)⁻¹ * stairRightSplit S := by
    rw [stairRightIter_def, ← Matrix.add_mul, sub_add_cancel]
  have hsum : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u +
      ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u =
        lam • evenBlockVec u + lam • oddBlockVec u := by
    calc (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u +
          ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u
        = stairRightIter S *ᵥ u := by rw [hdecomp, Matrix.add_mulVec]
      _ = lam • u := h.mulVec_eq
      _ = lam • (evenBlockVec u + oddBlockVec u) := by rw [evenBlockVec_add_oddBlockVec]
      _ = lam • evenBlockVec u + lam • oddBlockVec u := smul_add _ _ _
  have hodd := congrArg oddBlockVec hsum
  simp only [oddBlockVec_add, oddBlockVec_smul, oddBlockVec_evenBlockVec, oddBlockVec_oddBlockVec,
    smul_zero, zero_add, add_zero, oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit hD hT,
    oddBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT] at hodd
  exact hodd

/-- Even-block splitting identity for a right-stair eigenpair: for an eigenpair `(\lambda, u)` of
`\Psi_r^{-1} P_r`, `D^{-1} P_r u = \lambda u_e`. -/
theorem inv_blockDiagPart_mul_stairRightSplit_eq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} {u : Fin n × Fin m → K} (h : IsEigenpair (stairRightIter S) lam u) :
    ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u = lam • evenBlockVec u := by
  have hdecomp : stairRightIter S =
      ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S +
        (blockDiagPart S)⁻¹ * stairRightSplit S := by
    rw [stairRightIter_def, ← Matrix.add_mul, sub_add_cancel]
  have hsum : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u +
      ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u =
        lam • evenBlockVec u + lam • oddBlockVec u := by
    calc (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u +
          ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u
        = stairRightIter S *ᵥ u := by rw [hdecomp, Matrix.add_mulVec]
      _ = lam • u := h.mulVec_eq
      _ = lam • (evenBlockVec u + oddBlockVec u) := by rw [evenBlockVec_add_oddBlockVec]
      _ = lam • evenBlockVec u + lam • oddBlockVec u := smul_add _ _ _
  have heven := congrArg evenBlockVec hsum
  simp only [evenBlockVec_add, evenBlockVec_smul, evenBlockVec_evenBlockVec,
    evenBlockVec_oddBlockVec, smul_zero, zero_add, add_zero,
    evenBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit hD hT,
    evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT] at heven
  exact heven

/-- Action of `D^{-1} P_r` on a nonzero left-stair eigenpair: if `(\lambda, v)` is an eigenpair
of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `D^{-1} P_r v = v_e`. -/
theorem inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v = evenBlockVec v := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  calc ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v
      = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ v := by
          rw [inv_blockDiagPart_mul_stairRightSplit hD hT]
    _ = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ
          (lam⁻¹ • (stairLeftIter S *ᵥ v)) := by
          rw [h.mulVec_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    _ = lam⁻¹ • ((((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S *
          ((stairLeftMatrix S)⁻¹ * stairLeftSplit S)) *ᵥ v) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, stairLeftIter_def, Matrix.mul_assoc]
    _ = lam⁻¹ • ((((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v) := by
          rw [Matrix.mul_assoc ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) (stairLeftMatrix S),
            ← Matrix.mul_assoc (stairLeftMatrix S), Matrix.mul_nonsing_inv _ hdetΨl, Matrix.one_mul]
    _ = lam⁻¹ • (lam • evenBlockVec v) := by
          rw [inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq hD hT h]
    _ = evenBlockVec v := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- Action of `\Psi_r^{-1} P_r` on `v_o`: if `(\lambda, v)` is an eigenpair of
`\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `\Psi_r^{-1} P_r v_o = v_e + \lambda v_o`. -/
theorem stairRightIter_mulVec_oddBlockVec
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    stairRightIter S *ᵥ oddBlockVec v = evenBlockVec v + lam • oddBlockVec v := by
  have he : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v =
      lam • oddBlockVec v := by
    calc (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v
        = ((blockDiagPart S)⁻¹ * stairLeftSplit S * ((blockDiagPart S)⁻¹ * stairRightSplit S)) *ᵥ
            v := by
          rw [inv_stairRightMatrix_sub_inv_blockDiagPart hD hT]
          simp only [Matrix.mul_assoc]
      _ = ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec v := by
          rw [← Matrix.mulVec_mulVec,
            inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter hD hT hlam h]
      _ = ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v := by
          conv_rhs => rw [← evenBlockVec_add_oddBlockVec v]
          rw [Matrix.mulVec_add]; nth_rw 3 [← Matrix.mulVec_mulVec]
          rw [stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero, add_zero]
      _ = lam • oddBlockVec v := inv_blockDiagPart_mul_stairLeftSplit_eq hD hT h
  have hdecomp : stairRightIter S =
      (blockDiagPart S)⁻¹ * stairRightSplit S +
        ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S := by
    rw [stairRightIter_def, ← Matrix.add_mul, add_sub_cancel]
  calc stairRightIter S *ᵥ oddBlockVec v
      = stairRightIter S *ᵥ (evenBlockVec v + oddBlockVec v) := by
          rw [Matrix.mulVec_add, stairRightIter_mulVec_evenBlockVec hT, zero_add]
    _ = stairRightIter S *ᵥ v := by rw [evenBlockVec_add_oddBlockVec]
    _ = ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v +
          (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ v := by
          rw [hdecomp, Matrix.add_mulVec]
    _ = evenBlockVec v + lam • oddBlockVec v := by
          rw [inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter hD hT hlam h, he]

/-- Symmetric partner of `inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter`:
if `(\lambda, u)` is an eigenpair of `\Psi_r^{-1} P_r` with `\lambda \neq 0`, then
`D^{-1} P_l u = u_o`. -/
theorem inv_blockDiagPart_mul_stairLeftSplit_mulVec_of_stairRightIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {u : Fin n × Fin m → K}
    (h : IsEigenpair (stairRightIter S) lam u) :
    ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ u = oddBlockVec u := by
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  calc ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ u
      = (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ u := by
          rw [inv_blockDiagPart_mul_stairLeftSplit hD hT]
    _ = (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ
          (lam⁻¹ • (stairRightIter S *ᵥ u)) := by
          rw [h.mulVec_eq, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    _ = lam⁻¹ • ((((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S *
          ((stairRightMatrix S)⁻¹ * stairRightSplit S)) *ᵥ u) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, stairRightIter_def, Matrix.mul_assoc]
    _ = lam⁻¹ • ((((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ u) := by
          rw [Matrix.mul_assoc ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) (stairRightMatrix S),
            ← Matrix.mul_assoc (stairRightMatrix S), Matrix.mul_nonsing_inv _ hdetΨr,
            Matrix.one_mul]
    _ = lam⁻¹ • (lam • oddBlockVec u) := by
          rw [inv_stairRightMatrix_sub_mul_stairRightSplit_eq hD hT h]
    _ = oddBlockVec u := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]

private lemma inv_stairLeftMatrix_sub_inv_blockDiagPart
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹ =
      (blockDiagPart S)⁻¹ * stairRightSplit S * (blockDiagPart S)⁻¹ := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  rw [inv_stairLeftMatrix hD, show 2 • blockDiagPart S - stairLeftMatrix S =
      blockDiagPart S + (blockDiagPart S - stairLeftMatrix S) by rw [two_smul]; abel,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetD,
    Matrix.mul_one, add_sub_cancel_left, blockDiagPart_sub_stairLeftMatrix hT]

/-- For an eigenpair `(\lambda, u)` of `\Psi_r^{-1} P_r` with `\lambda \neq 0`,
`\Psi_l^{-1} P_l u_e = \lambda u_e + u_o`. -/
theorem stairLeftIter_mulVec_evenBlockVec_of_stairRightIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {u : Fin n × Fin m → K}
    (h : IsEigenpair (stairRightIter S) lam u) :
    stairLeftIter S *ᵥ evenBlockVec u = lam • evenBlockVec u + oddBlockVec u := by
  have he : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ u =
      lam • evenBlockVec u := by
    calc (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ u
        = ((blockDiagPart S)⁻¹ * stairRightSplit S * ((blockDiagPart S)⁻¹ * stairLeftSplit S)) *ᵥ
            u := by
          rw [inv_stairLeftMatrix_sub_inv_blockDiagPart hD hT]
          simp only [Matrix.mul_assoc]
      _ = ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec u := by
          rw [← Matrix.mulVec_mulVec,
            inv_blockDiagPart_mul_stairLeftSplit_mulVec_of_stairRightIter hD hT hlam h]
      _ = ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ u := by
          conv_rhs => rw [← evenBlockVec_add_oddBlockVec u]
          rw [Matrix.mulVec_add]; nth_rw 2 [← Matrix.mulVec_mulVec]
          rw [stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero, zero_add]
      _ = lam • evenBlockVec u := inv_blockDiagPart_mul_stairRightSplit_eq hD hT h
  have hdecomp : stairLeftIter S =
      (blockDiagPart S)⁻¹ * stairLeftSplit S +
        ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S := by
    rw [stairLeftIter_def, ← Matrix.add_mul, add_sub_cancel]
  calc stairLeftIter S *ᵥ evenBlockVec u
      = stairLeftIter S *ᵥ (evenBlockVec u + oddBlockVec u) := by
          rw [Matrix.mulVec_add, stairLeftIter_mulVec_oddBlockVec hT, add_zero]
    _ = stairLeftIter S *ᵥ u := by rw [evenBlockVec_add_oddBlockVec]
    _ = ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ u +
          (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ u := by
          rw [hdecomp, Matrix.add_mulVec]
    _ = lam • evenBlockVec u + oddBlockVec u := by
          rw [inv_blockDiagPart_mul_stairLeftSplit_mulVec_of_stairRightIter hD hT hlam h, he,
            add_comm]

/-- If `(\lambda, v)` is an eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then
`v_e \neq 0`. -/
theorem IsEigenpair.evenBlockVec_ne_zero_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) : evenBlockVec v ≠ 0 := by
  intro he0
  have hmul : lam • v = 0 := by
    calc lam • v = stairLeftIter S *ᵥ v := h.mulVec_eq.symm
      _ = stairLeftIter S *ᵥ evenBlockVec v := (stairLeftIter_mulVec_evenBlockVec hT v).symm
      _ = 0 := by rw [he0, Matrix.mulVec_zero]
  exact h.ne_zero ((smul_eq_zero.mp hmul).resolve_left hlam)

/-- If `(\lambda, v)` is an eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then
`v_o \neq 0`. -/
theorem IsEigenpair.oddBlockVec_ne_zero_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) : oddBlockVec v ≠ 0 := by
  intro ho0
  have heq := inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter hD hT hlam h
  conv_lhs at heq => rw [← evenBlockVec_add_oddBlockVec v, ho0, add_zero]
  rw [← Matrix.mulVec_mulVec, stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero] at heq
  exact h.evenBlockVec_ne_zero_of_stairLeftIter hT hlam heq.symm

/-- If `(\lambda, u)` is an eigenpair of `\Psi_r^{-1} P_r` with `\lambda \neq 0`, then
`u_e \neq 0` and `u_o \neq 0`. -/
theorem IsEigenpair.evenBlockVec_ne_zero_and_oddBlockVec_ne_zero_of_stairRightIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {u : Fin n × Fin m → K}
    (h : IsEigenpair (stairRightIter S) lam u) :
    evenBlockVec u ≠ 0 ∧ oddBlockVec u ≠ 0 := by
  refine ⟨fun he0 ↦ ?_, fun ho0 ↦ h.ne_zero ?_⟩
  · have heq := inv_blockDiagPart_mul_stairLeftSplit_mulVec_of_stairRightIter hD hT hlam h
    conv_lhs at heq => rw [← evenBlockVec_add_oddBlockVec u, he0, zero_add]
    rw [← Matrix.mulVec_mulVec, stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero] at heq
    have hmul : lam • u = 0 := by
      calc lam • u = stairRightIter S *ᵥ u := h.mulVec_eq.symm
        _ = stairRightIter S *ᵥ (evenBlockVec u + oddBlockVec u) := by
            rw [evenBlockVec_add_oddBlockVec]
        _ = stairRightIter S *ᵥ oddBlockVec u := by
            rw [Matrix.mulVec_add, stairRightIter_mulVec_evenBlockVec hT, zero_add]
        _ = 0 := by rw [heq.symm, Matrix.mulVec_zero]
    exact h.ne_zero ((smul_eq_zero.mp hmul).resolve_left hlam)
  · have hmul : lam • u = 0 := by
      calc lam • u = stairRightIter S *ᵥ u := h.mulVec_eq.symm
        _ = stairRightIter S *ᵥ (evenBlockVec u + oddBlockVec u) := by
            rw [evenBlockVec_add_oddBlockVec]
        _ = stairRightIter S *ᵥ evenBlockVec u + stairRightIter S *ᵥ oddBlockVec u :=
            Matrix.mulVec_add _ _ _
        _ = 0 := by rw [stairRightIter_mulVec_evenBlockVec hT, ho0, Matrix.mulVec_zero, add_zero]
    exact (smul_eq_zero.mp hmul).resolve_left hlam

/-- Transporting a nonzero eigenpair from left to right stair iteration: if `(\lambda, v)` is
an eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `(\lambda, v_e + \lambda v_o)` is
an eigenpair of `\Psi_r^{-1} P_r`. -/
theorem IsEigenpair.stairRightIter_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (stairRightIter S) lam (evenBlockVec v + lam • oddBlockVec v) := by
  refine ⟨fun hu0 ↦ ?_, ?_⟩
  · have he := congrArg evenBlockVec hu0
    simp only [evenBlockVec_add, evenBlockVec_smul, evenBlockVec_evenBlockVec,
      evenBlockVec_oddBlockVec, smul_zero, add_zero, evenBlockVec_zero] at he
    exact h.evenBlockVec_ne_zero_of_stairLeftIter hT hlam he
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, stairRightIter_mulVec_evenBlockVec hT, zero_add,
      stairRightIter_mulVec_oddBlockVec hD hT hlam h, smul_add]

/-- Transporting a nonzero eigenpair from right to left stair iteration: if `(\lambda, u)` is
an eigenpair of `\Psi_r^{-1} P_r` with `\lambda \neq 0`, then `(\lambda, \lambda u_e + u_o)` is
an eigenpair of `\Psi_l^{-1} P_l`. -/
theorem IsEigenpair.stairLeftIter_of_stairRightIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {u : Fin n × Fin m → K}
    (h : IsEigenpair (stairRightIter S) lam u) :
    IsEigenpair (stairLeftIter S) lam (lam • evenBlockVec u + oddBlockVec u) := by
  refine ⟨fun hv0 ↦ ?_, ?_⟩
  · have ho := congrArg oddBlockVec hv0
    simp only [oddBlockVec_add, oddBlockVec_smul, oddBlockVec_evenBlockVec, oddBlockVec_oddBlockVec,
      smul_zero, zero_add, oddBlockVec_zero] at ho
    exact (h.evenBlockVec_ne_zero_and_oddBlockVec_ne_zero_of_stairRightIter hD hT hlam).2 ho
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, stairLeftIter_mulVec_oddBlockVec hT, add_zero,
      stairLeftIter_mulVec_evenBlockVec_of_stairRightIter hD hT hlam h, smul_add]

end Lemma32

/-! ### 4. Zero-eigenvalue multiplicity counting (Subsection 3.1) -/

section ZeroMultiplicity
variable {n m : ℕ} {K : Type*} [Field K]

private lemma inv_stairLeftMatrix_mul_stairLeftSplit_even_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (hO : ∀ k : Fin (n - 1), IsUnit (block S ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩))
    {v : Fin n × Fin m → K} (hv : stairLeftIter S *ᵥ v = 0) :
    evenBlockVec v = 0 := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hPl : stairLeftSplit S *ᵥ evenBlockVec v = 0 := by
    have hmul : stairLeftIter S *ᵥ evenBlockVec v = 0 := by
      rw [stairLeftIter_mulVec_evenBlockVec hT, hv]
    rw [stairLeftIter_def, ← Matrix.mulVec_mulVec] at hmul
    have hinv := congrArg (stairLeftMatrix S *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetΨl, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hve_step : ∀ t : ℕ, (ht : 2 * t + 1 < n) →
      blockVec (evenBlockVec v) ⟨2 * t + 1, ht⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 : blockVec (stairLeftSplit S *ᵥ evenBlockVec v) ⟨0, by omega⟩ = 0 := by
        rw [hPl, blockVec_zero]
      rw [blockVec_mulVec] at h0
      rw [Finset.sum_eq_single ⟨1, ht⟩] at h0
      · have hblk : block (stairLeftSplit S) ⟨0, by omega⟩ ⟨1, ht⟩ =
            -block S ⟨0, by omega⟩ ⟨1, ht⟩ := by
          rw [block_stairLeftSplit, block_stairLeftMatrix]
          simp [Fin.ext_iff]
        have hu : IsUnit (block S ⟨0, by omega⟩ ⟨1, ht⟩) :=
          hO ⟨0, by omega⟩
        rw [hblk, Matrix.neg_mulVec, neg_eq_zero] at h0
        exact Matrix.mulVec_injective_of_isUnit hu (h0.trans (Matrix.mulVec_zero _).symm)
      · intro j _ hj1
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp [block_stairLeftSplit, block_stairLeftMatrix]
        · have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hne1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          have hgt : 1 < Int.natAbs (((⟨0, by omega⟩ : Fin n) : ℤ) - j) := by simp; omega
          have hblk0 : block (stairLeftSplit S) ⟨0, by omega⟩ j = 0 := by
            rw [block_stairLeftSplit, block_stairLeftMatrix,
              ite_eq_right (fun h ↦ by simp [Fin.ext_iff] at h; omega), zero_sub, hT _ _ hgt,
              neg_zero]
          rw [hblk0, Matrix.zero_mulVec]
      · simp
    | succ t ih =>
      intro ht
      have ht_prev : 2 * t + 1 < n := by omega
      have hih : blockVec (evenBlockVec v) ⟨2 * t + 1, ht_prev⟩ = 0 := ih ht_prev
      have hrow_lt : 2 * t + 2 < n := by omega
      have h0 : blockVec (stairLeftSplit S *ᵥ evenBlockVec v) ⟨2 * t + 2, hrow_lt⟩ = 0 := by
        rw [hPl, blockVec_zero]
      rw [blockVec_mulVec] at h0
      rw [Finset.sum_eq_single ⟨2 * t + 3, ht⟩] at h0
      · have hblk : block (stairLeftSplit S) ⟨2 * t + 2, hrow_lt⟩ ⟨2 * t + 3, ht⟩ =
            -block S ⟨2 * t + 2, hrow_lt⟩ ⟨2 * t + 3, ht⟩ := by
          rw [block_stairLeftSplit, block_stairLeftMatrix]
          have hev : ¬ Odd (2 * t + 2) := Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
          simp [Fin.ext_iff, hev]
        have hu : IsUnit (block S ⟨2 * t + 2, hrow_lt⟩ ⟨2 * t + 3, ht⟩) :=
          hO ⟨2 * t + 2, by omega⟩
        rw [hblk, Matrix.neg_mulVec, neg_eq_zero] at h0
        simpa [show 2 * (t + 1) + 1 = 2 * t + 3 by omega] using
          Matrix.mulVec_injective_of_isUnit hu (h0.trans (Matrix.mulVec_zero _).symm)
      · intro j _ hj3
        by_cases hj1 : j = ⟨2 * t + 1, ht_prev⟩
        · rw [hj1, hih, Matrix.mulVec_zero]
        · by_cases hjeq : j = ⟨2 * t + 2, hrow_lt⟩
          · subst hjeq; simp [block_stairLeftSplit, block_stairLeftMatrix]
          · have h1 : j.1 ≠ 2 * t + 1 := fun h ↦ hj1 (Fin.ext h)
            have h2 : j.1 ≠ 2 * t + 2 := fun h ↦ hjeq (Fin.ext h)
            have h3 : j.1 ≠ 2 * t + 3 := fun h ↦ hj3 (Fin.ext (by simpa using h))
            have hgt : 1 < Int.natAbs (((⟨2 * t + 2, hrow_lt⟩ : Fin n) : ℤ) - j) := by
              change 1 < Int.natAbs (((2 * t + 2 : ℕ) : ℤ) - (j.1 : ℤ))
              omega
            have hev : ¬ Odd (2 * t + 2) := Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
            have hblk0 : block (stairLeftSplit S) ⟨2 * t + 2, hrow_lt⟩ j = 0 := by
              rw [block_stairLeftSplit, block_stairLeftMatrix,
                ite_eq_right (fun h ↦ by simp [Fin.ext_iff, hev] at h; omega),
                zero_sub, hT _ _ hgt, neg_zero]
            rw [hblk0, Matrix.zero_mulVec]
      · simp
  refine blockVec_ext_iff.mpr fun i ↦ ?_
  rw [blockVec_evenBlockVec, blockVec_zero]
  rcases Nat.even_or_odd i.1 with he | ho
  · simp [Nat.not_odd_iff_even.mpr he]
  · rw [ite_eq_left ho]
    obtain ⟨t, ht⟩ := ho
    have hidx : i = ⟨2 * t + 1, by have := i.isLt; omega⟩ := Fin.ext ht
    have hstep := hve_step t (by have := i.isLt; omega)
    rw [blockVec_evenBlockVec, ite_eq_left (by simp)] at hstep
    simpa [hidx] using hstep

/-- Kernel of `\Psi_l^{-1} P_l` equals `{v | evenBlockVec v = 0}` whenever all diagonal blocks
and superdiagonal blocks of block-tridiagonal `S` are units. -/
theorem ker_stairLeftIter_eq_evenBlockVec_eq_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (hO : ∀ k : Fin (n - 1), IsUnit (block S ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)) :
    (LinearMap.ker (stairLeftIter S).mulVecLin : Set (Fin n × Fin m → K)) =
      {v : Fin n × Fin m → K | evenBlockVec v = 0} := by
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Set.mem_ofPred_eq]
  constructor
  · exact inv_stairLeftMatrix_mul_stairLeftSplit_even_zero hD hT hO
  · intro he0
    rw [← stairLeftIter_mulVec_evenBlockVec hT v, he0, Matrix.mulVec_zero]

/-- Nullity of `\Psi_l^{-1} P_l` is `m * ((n + 1) / 2)` (i.e. `m * ⌈n / 2⌉`). -/
theorem finrank_ker_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (hO : ∀ k : Fin (n - 1), IsUnit (block S ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)) :
    Module.finrank K (LinearMap.ker (stairLeftIter S).mulVecLin) = m * ((n + 1) / 2) := by
  let Ksub : Submodule K (Fin n × Fin m → K) := LinearMap.ker (stairLeftIter S).mulVecLin
  have hmem : ∀ v : Fin n × Fin m → K, v ∈ Ksub ↔ evenBlockVec v = 0 := fun v ↦ by
    change v ∈ (LinearMap.ker (stairLeftIter S).mulVecLin : Set (Fin n × Fin m → K)) ↔ _
    rw [ker_stairLeftIter_eq_evenBlockVec_eq_zero hD hT hO]
    rfl
  let equivKer : Ksub ≃ₗ[K] ({i : Fin n // Even i.1} × Fin m → K) :=
    { toFun := fun ⟨v, _⟩ ⟨i, a⟩ ↦ v (i.1, a)
      invFun := fun u ↦ ⟨fun ⟨i, a⟩ ↦ if h : Even i.1 then u (⟨i, h⟩, a) else 0, by
        rw [hmem]; ext ⟨i, a⟩; by_cases h : Even i.1 <;>
          simp [evenBlockVec_apply, Nat.not_odd_iff_even.mpr, h]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext ⟨i, a⟩
        have he0 := (hmem v).mp hv
        by_cases h : Even i.1
        · simp [h]
        · have ho : Odd i.1 := Nat.not_even_iff_odd.mp h
          have h0 := congrFun he0 (i, a)
          simp only [evenBlockVec_apply, ho, ↓reduceIte, Pi.zero_apply] at h0
          simp [h, h0]
      right_inv := fun u ↦ by ext ⟨⟨i, hi⟩, a⟩; simp [hi]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [equivKer.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, mul_comm]
  congr 1
  rw [Fintype.card_subtype]
  rw [Finset.card_bij (t := Finset.range ((n + 1) / 2)) (fun i _ ↦ i.1 / 2)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]; obtain ⟨k, hk⟩ := hi; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      obtain ⟨k₁, hk₁⟩ := hi₁; obtain ⟨k₂, hk₂⟩ := hi₂
      exact Fin.ext (by omega))
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      refine ⟨⟨2 * k, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨k, by ring⟩)]
  exact Finset.card_range _

/-- Rank of `\Psi_l^{-1} P_l` is `m * (n / 2)` (i.e. `m * ⌊n / 2⌋`). -/
theorem rank_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (hO : ∀ k : Fin (n - 1), IsUnit (block S ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)) :
    (stairLeftIter S).rank = m * (n / 2) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (stairLeftIter S).mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    finrank_ker_stairLeftIter hD hT hO] at hrn
  rw [Matrix.rank]
  have : n / 2 + (n + 1) / 2 = n := by omega
  nlinarith

/-- Linear projection `v ↦ evenBlockVec v` on `Fin n × Fin m → K`. -/
def evenBlockVecLinearMap : (Fin n × Fin m → K) →ₗ[K] (Fin n × Fin m → K) where
  toFun := evenBlockVec
  map_add' := evenBlockVec_add
  map_smul' := evenBlockVec_smul

theorem evenBlockVecLinearMap_def :
    (evenBlockVecLinearMap (n := n) (m := m) (K := K)) =
      { toFun := evenBlockVec, map_add' := evenBlockVec_add, map_smul' := evenBlockVec_smul } :=
  rfl

@[simp, grind =] theorem evenBlockVecLinearMap_apply (v : Fin n × Fin m → K) :
    evenBlockVecLinearMap v = evenBlockVec v := rfl

/-- Backward recurrence solving `P_r u_o = 0` from the last 1-based odd block `n - 1`. -/
noncomputable def oddRightNullSolveDown (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (w : Fin m → K) : ℕ → Fin m → K
  | 0 => w
  | s + 1 =>
    let idxNext := (n - 1) - 2 * s
    let idxCur := (n - 1) - 2 * (s + 1)
    if _h : 2 * (s + 1) ≤ n - 1 then
      let Oprev : Matrix (Fin m) (Fin m) K :=
        block S ⟨idxCur + 1, by omega⟩ ⟨idxCur, by omega⟩;
      let Onext : Matrix (Fin m) (Fin m) K :=
        block S ⟨idxCur + 1, by omega⟩ ⟨idxNext, by omega⟩;
      -(Oprev⁻¹ *ᵥ (Onext *ᵥ oddRightNullSolveDown S w s))
    else 0

theorem oddRightNullSolveDown_def (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (w : Fin m → K) (k : ℕ) :
    oddRightNullSolveDown S w k = match k with
      | 0 => w
      | s + 1 =>
        let idxNext := (n - 1) - 2 * s;
        let idxCur := (n - 1) - 2 * (s + 1);
        if _h : 2 * (s + 1) ≤ n - 1 then
          let Oprev : Matrix (Fin m) (Fin m) K :=
            block S ⟨idxCur + 1, by omega⟩ ⟨idxCur, by omega⟩;
          let Onext : Matrix (Fin m) (Fin m) K :=
            block S ⟨idxCur + 1, by omega⟩ ⟨idxNext, by omega⟩;
          -(Oprev⁻¹ *ᵥ (Onext *ᵥ oddRightNullSolveDown S w s))
        else 0 := by
  cases k <;> rfl

@[simp, grind =] theorem oddRightNullSolveDown_zero
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (w : Fin m → K) :
    oddRightNullSolveDown S w 0 = w := rfl

private lemma oddRightNullSolveDown_add (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (w₁ w₂ : Fin m → K) (s : ℕ) :
    oddRightNullSolveDown S (w₁ + w₂) s =
      oddRightNullSolveDown S w₁ s + oddRightNullSolveDown S w₂ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [oddRightNullSolveDown]; split_ifs
    · rw [ih, Matrix.mulVec_add, Matrix.mulVec_add, neg_add]
    · simp

private lemma oddRightNullSolveDown_smul (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (c : K) (w : Fin m → K) (s : ℕ) :
    oddRightNullSolveDown S (c • w) s = c • oddRightNullSolveDown S w s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [oddRightNullSolveDown]; split_ifs
    · rw [ih, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_neg]
    · simp

/-- Linear embedding of `Fin m → K` into the type-2 nullspace `{u_o | P_r u_o = 0}` when
`Odd n`. -/
noncomputable def oddRightNullLinearMap (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    (Fin m → K) →ₗ[K] (Fin n × Fin m → K) where
  toFun w := fromBlockVec fun i : Fin n ↦
    if Even i.1 then oddRightNullSolveDown S w ((n - 1 - i.1) / 2) else 0
  map_add' w₁ w₂ := blockVec_ext_iff.mpr fun i ↦ by
    simp only [blockVec_fromBlockVec, blockVec_add]
    split_ifs <;> simp [oddRightNullSolveDown_add]
  map_smul' c w := blockVec_ext_iff.mpr fun i ↦ by
    simp only [RingHom.id_apply, blockVec_fromBlockVec, blockVec_smul]
    split_ifs <;> simp [oddRightNullSolveDown_smul]

theorem oddRightNullLinearMap_def (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    oddRightNullLinearMap S =
      { toFun := fun w ↦ fromBlockVec fun i : Fin n ↦
          if Even i.1 then oddRightNullSolveDown S w ((n - 1 - i.1) / 2) else 0
        map_add' := fun w₁ w₂ ↦ blockVec_ext_iff.mpr fun i ↦ by
          simp only [blockVec_fromBlockVec, blockVec_add]
          split_ifs <;> simp [oddRightNullSolveDown_add]
        map_smul' := fun c w ↦ blockVec_ext_iff.mpr fun i ↦ by
          simp only [RingHom.id_apply, blockVec_fromBlockVec, blockVec_smul]
          split_ifs <;> simp [oddRightNullSolveDown_smul] } := rfl

@[simp, grind =] theorem oddRightNullLinearMap_apply
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (w : Fin m → K) (p : Fin n × Fin m) :
    oddRightNullLinearMap S w p =
      if Even p.1.1 then oddRightNullSolveDown S w ((n - 1 - p.1.1) / 2) p.2 else 0 := by
  change (fromBlockVec fun i : Fin n ↦
    if Even i.1 then oddRightNullSolveDown S w ((n - 1 - i.1) / 2) else 0) p = _
  simp only [fromBlockVec_apply]
  split_ifs <;> rfl

@[simp, grind =] theorem blockVec_oddRightNullLinearMap
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) (w : Fin m → K) (i : Fin n) :
    blockVec (oddRightNullLinearMap S w) i =
      if Even i.1 then oddRightNullSolveDown S w ((n - 1 - i.1) / 2) else 0 := by
  ext a
  simp only [blockVec_apply, oddRightNullLinearMap_apply]
  split_ifs <;> rfl

/-- Every output of `oddRightNullLinearMap S` is supported on 1-based odd blocks. -/
theorem oddRightNullLinearMap_oddBlockVec (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (w : Fin m → K) : oddBlockVec (oddRightNullLinearMap S w) = oddRightNullLinearMap S w := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_
  rw [blockVec_oddBlockVec, blockVec_oddRightNullLinearMap]
  by_cases he : Even i.1 <;> simp [he]

/-- `oddRightNullLinearMap S` is injective whenever `Odd n`. -/
theorem oddRightNullLinearMap_injective (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K)
    (hn : Odd n) : Function.Injective (oddRightNullLinearMap S) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hev : Even (n - 1) := by
    obtain ⟨t, rfl⟩ := hn; exact ⟨t, by omega⟩
  have hlast := blockVec_ext_iff.mp hw ⟨n - 1, by omega⟩
  simpa [hev] using hlast

/-- For odd `n`, every vector constructed by `oddRightNullLinearMap S` lies in `ker P_r`
when odd-indexed subdiagonal blocks `S_{k, k-1}` (`Odd k`) are units. -/
theorem oddRightNullLinearMap_mem_ker_stairRightSplit
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hT : IsBlockTridiagonal S) (hn : Odd n)
    (hO : ∀ k : Fin n, Odd k.1 → 0 < k.1 →
      IsUnit (block S k ⟨k.1 - 1, by omega⟩))
    (w : Fin m → K) :
    stairRightSplit S *ᵥ oddRightNullLinearMap S w = 0 := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_
  rw [blockVec_mulVec, blockVec_zero]
  rcases Nat.even_or_odd i.1 with he | ho
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hblk0 : block (stairRightSplit S) i j = 0 := by
      rw [block_stairRightSplit, block_stairRightMatrix]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
        · simp [hij, he, hadj]
        · have hgt : 1 < Int.natAbs ((i : ℤ) - j) := by
            have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
          simp [hij, hadj, hT i j hgt]
    rw [hblk0, Matrix.zero_mulVec]
  · have hi_lt : i.1 + 1 < n := by
      obtain ⟨t, ht⟩ := hn; obtain ⟨r, hr⟩ := ho
      have : i.1 < n := i.isLt; omega
    have hi_pos : 0 < i.1 := by
      obtain ⟨s, hs⟩ := ho; omega
    let iPrev : Fin n := ⟨i.1 - 1, by omega⟩
    let iNext : Fin n := ⟨i.1 + 1, hi_lt⟩
    have hi_ne : iPrev ≠ iNext := fun h ↦ by simp [iPrev, iNext, Fin.ext_iff] at h
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ iNext),
      ← Finset.add_sum_erase (Finset.univ.erase iNext) _
        (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ iPrev⟩)]
    have hother : ∑ j ∈ (Finset.univ.erase iNext).erase iPrev,
        block (stairRightSplit S) i j *ᵥ blockVec (oddRightNullLinearMap S w) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjP : j ≠ iPrev := (Finset.mem_erase.mp hj).1
      have hjN : j ≠ iNext := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      by_cases heq : j = i
      · subst heq
        simp [block_stairRightSplit, block_stairRightMatrix]
      · have h1 : j.1 ≠ i.1 - 1 := fun h ↦ hjP (Fin.ext h)
        have h2 : j.1 ≠ i.1 + 1 := fun h ↦ hjN (Fin.ext h)
        have h3 : j.1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
        have hgt : 1 < Int.natAbs ((i : ℤ) - j) := by omega
        have hblk0 : block (stairRightSplit S) i j = 0 := by
          rw [block_stairRightSplit, block_stairRightMatrix,
            ite_eq_right (fun h ↦ by rcases h with rfl | ⟨_, h'⟩ <;> [exact heq rfl; omega]),
            zero_sub, hT i j hgt, neg_zero]
        rw [hblk0, Matrix.zero_mulVec]
    rw [hother, add_zero]
    have hev_prev : Even iPrev.1 := by
      obtain ⟨s, hs⟩ := ho; exact ⟨s, by simp [iPrev]; omega⟩
    have hev_next : Even iNext.1 := by
      obtain ⟨s, hs⟩ := ho; exact ⟨s + 1, by simp [iNext]; omega⟩
    let s : ℕ := (n - 1 - iNext.1) / 2
    have hs_bound : 2 * (s + 1) ≤ n - 1 := by
      obtain ⟨t, ht⟩ := hn; obtain ⟨r, hr⟩ := ho
      have : iNext.1 = 2 * r + 2 := by simp [iNext]; omega
      have : s = t - r - 1 := by simp only [s, ht, this]; omega
      omega
    have hidxNext : (n - 1) - 2 * s = iNext.1 := by
      obtain ⟨t, ht⟩ := hn; obtain ⟨r, hr⟩ := ho
      have : iNext.1 = 2 * r + 2 := by simp [iNext]; omega
      have : s = t - r - 1 := by simp only [s, ht, this]; omega
      omega
    have hidxCur : (n - 1) - 2 * (s + 1) = iPrev.1 := by
      have : iNext.1 = iPrev.1 + 2 := by simp [iPrev, iNext]; omega
      omega
    have hs_prev : (n - 1 - iPrev.1) / 2 = s + 1 := by
      have : iNext.1 = iPrev.1 + 2 := by simp [iPrev, iNext]; omega
      omega
    have hvPrev : blockVec (oddRightNullLinearMap S w) iPrev =
        oddRightNullSolveDown S w (s + 1) := by
      simp [hev_prev, hs_prev]
    have hvNext : blockVec (oddRightNullLinearMap S w) iNext =
        oddRightNullSolveDown S w s := by
      simp [hev_next, s]
    have hblkPrev : block (stairRightSplit S) i iPrev = -block S i iPrev := by
      rw [block_stairRightSplit, block_stairRightMatrix]
      have hne : i ≠ iPrev := fun h ↦ by simp [iPrev, Fin.ext_iff] at h; omega
      have hnot : ¬ Even i.1 := Nat.not_even_iff_odd.mpr ho
      simp [hne, hnot]
    have hblkNext : block (stairRightSplit S) i iNext = -block S i iNext := by
      rw [block_stairRightSplit, block_stairRightMatrix]
      have hne : i ≠ iNext := fun h ↦ by simp [iNext, Fin.ext_iff] at h
      have hnot : ¬ Even i.1 := Nat.not_even_iff_odd.mpr ho
      simp [hne, hnot]
    have hu : IsUnit (block S i iPrev) := hO i ho hi_pos
    have hsolve : oddRightNullSolveDown S w (s + 1) =
        -((block S i iPrev)⁻¹ *ᵥ (block S i iNext *ᵥ oddRightNullSolveDown S w s)) := by
      have hi_cur1 : (⟨(n - 1 - 2 * (s + 1)) + 1, by omega⟩ : Fin n) = i :=
        Fin.ext (by simp [hidxCur, iPrev]; omega)
      have hi_cur0 : (⟨(n - 1 - 2 * (s + 1)), by omega⟩ : Fin n) = iPrev :=
        Fin.ext (by simp [hidxCur])
      have hi_nxt : (⟨(n - 1 - 2 * s), by omega⟩ : Fin n) = iNext :=
        Fin.ext (by simp [hidxNext])
      change oddRightNullSolveDown S w (s + 1) = _
      dsimp only [oddRightNullSolveDown]
      split_ifs
      rw [hi_cur1, hi_cur0, hi_nxt]
    rw [hvPrev, hvNext, hblkPrev, hblkNext, hsolve, Matrix.neg_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec,
      add_neg_cancel]

/-- For odd `n`, the type-2 nullspace `{u | u_o = u ∧ \Psi_r^{-1} P_r u = 0}` has dimension at
least `m` whenever the odd-indexed subdiagonal blocks `S_{k, k-1}` (`Odd k`) are units. -/
theorem finrank_oddBlockVec_ker_stairRightIter_ge_of_odd
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hT : IsBlockTridiagonal S) (hn : Odd n)
    (hO : ∀ k : Fin n, Odd k.1 → 0 < k.1 →
      IsUnit (block S k ⟨k.1 - 1, by omega⟩)) :
    m ≤ Module.finrank K
      (↥(LinearMap.ker (stairRightIter S).mulVecLin ⊓
        LinearMap.ker (evenBlockVecLinearMap (n := n) (m := m) (K := K)))) := by
  have hle : LinearMap.range (oddRightNullLinearMap S) ≤
      LinearMap.ker (stairRightIter S).mulVecLin ⊓
        LinearMap.ker (evenBlockVecLinearMap (n := n) (m := m) (K := K)) := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVecLin_apply, stairRightIter_def, ← Matrix.mulVec_mulVec,
        oddRightNullLinearMap_mem_ker_stairRightSplit hT hn hO w, Matrix.mulVec_zero]
    · change evenBlockVec (oddRightNullLinearMap S w) = 0
      rw [← oddRightNullLinearMap_oddBlockVec S w, evenBlockVec_oddBlockVec]
  calc m = Module.finrank K (Fin m → K) := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    _ = Module.finrank K (LinearMap.range (oddRightNullLinearMap S)) :=
        (LinearMap.finrank_range_of_inj (oddRightNullLinearMap_injective S hn)).symm
    _ ≤ Module.finrank K (↥(LinearMap.ker (stairRightIter S).mulVecLin ⊓
          LinearMap.ker (evenBlockVecLinearMap (n := n) (m := m) (K := K)))) :=
        Submodule.finrank_mono hle

end ZeroMultiplicity

/-! ### 5. Eigenpairs and spectrum of `\Phi_{add}^{-1} S` (Theorems 3.3–3.5) -/

section AdditiveEigenpairs
variable {n m : ℕ} {K : Type*} [Field K]

/-- Left type-2 zero eigenpair for the additive stair preconditioner: if `(0, v_e)` is an
eigenpair of `\Psi_l^{-1} P_l`, then `(1, v_e)` is an eigenpair of `\Phi_{add}^{-1} S`. -/
theorem IsEigenpair.addStairPrecondInv_mul_of_stairLeftIter_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) (h2 : (2 : K) ≠ 0)
    {v : Fin n × Fin m → K} (h : IsEigenpair (stairLeftIter S) 0 (evenBlockVec v)) :
    IsEigenpair (addStairPrecondInv S * S) 1 (evenBlockVec v) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  have hL : ((stairLeftMatrix S)⁻¹ * S) *ᵥ evenBlockVec v = evenBlockVec v := by
    calc ((stairLeftMatrix S)⁻¹ * S) *ᵥ evenBlockVec v
        = ((stairLeftMatrix S)⁻¹ * (stairLeftMatrix S - stairLeftSplit S)) *ᵥ evenBlockVec v := by
            rw [stairLeftMatrix_sub_stairLeftSplit]
      _ = (1 - stairLeftIter S) *ᵥ evenBlockVec v := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def]
      _ = evenBlockVec v := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, h.mulVec_eq, zero_smul, sub_zero]
  have hR : ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v = evenBlockVec v := by
    calc ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v
        = ((stairRightMatrix S)⁻¹ * (stairRightMatrix S - stairRightSplit S)) *ᵥ
            evenBlockVec v := by
            rw [stairRightMatrix_sub_stairRightSplit]
      _ = (1 - stairRightIter S) *ᵥ evenBlockVec v := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]
      _ = evenBlockVec v := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairRightIter_mulVec_evenBlockVec hT,
              sub_zero]
  refine ⟨h.ne_zero, ?_⟩
  rw [addStairPrecondInv_def, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec,
    Matrix.add_mulVec, hL, hR, ← two_smul K (evenBlockVec v), smul_smul,
    inv_mul_cancel₀ h2, one_smul]

/-- Right type-2 zero eigenpair for the additive stair preconditioner: if `(0, u_o)` is an
eigenpair of `\Psi_r^{-1} P_r`, then `(1, u_o)` is an eigenpair of `\Phi_{add}^{-1} S`. -/
theorem IsEigenpair.addStairPrecondInv_mul_of_stairRightIter_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) (h2 : (2 : K) ≠ 0)
    {u : Fin n × Fin m → K} (h : IsEigenpair (stairRightIter S) 0 (oddBlockVec u)) :
    IsEigenpair (addStairPrecondInv S * S) 1 (oddBlockVec u) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  have hL : ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec u = oddBlockVec u := by
    calc ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec u
        = ((stairLeftMatrix S)⁻¹ * (stairLeftMatrix S - stairLeftSplit S)) *ᵥ oddBlockVec u := by
            rw [stairLeftMatrix_sub_stairLeftSplit]
      _ = (1 - stairLeftIter S) *ᵥ oddBlockVec u := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def]
      _ = oddBlockVec u := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairLeftIter_mulVec_oddBlockVec hT, sub_zero]
  have hR : ((stairRightMatrix S)⁻¹ * S) *ᵥ oddBlockVec u = oddBlockVec u := by
    calc ((stairRightMatrix S)⁻¹ * S) *ᵥ oddBlockVec u
        = ((stairRightMatrix S)⁻¹ * (stairRightMatrix S - stairRightSplit S)) *ᵥ oddBlockVec u := by
            rw [stairRightMatrix_sub_stairRightSplit]
      _ = (1 - stairRightIter S) *ᵥ oddBlockVec u := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]
      _ = oddBlockVec u := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, h.mulVec_eq, zero_smul, sub_zero]
  refine ⟨h.ne_zero, ?_⟩
  rw [addStairPrecondInv_def, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec,
    Matrix.add_mulVec, hL, hR, ← two_smul K (oddBlockVec u), smul_smul,
    inv_mul_cancel₀ h2, one_smul]

/-- Closed-form eigenpair transport to `\Phi_{add}^{-1} S` over a field `K`: if `(\lambda, v)`
is an eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, `r^2 = \lambda`, and `2 \neq 0`,
then `(1 - (\lambda + r)/2, v_e + r v_o)` is an eigenpair of `\Phi_{add}^{-1} S`. -/
theorem IsEigenpair.addStairPrecondInv_mul_of_sq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) (h2 : (2 : K) ≠ 0)
    {lam r : K} (hlam : lam ≠ 0) (hr : r ^ 2 = lam) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (addStairPrecondInv S * S) (1 - (2 : K)⁻¹ * (lam + r))
      (evenBlockVec v + r • oddBlockVec v) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  let u : Fin n × Fin m → K := evenBlockVec v + r • oddBlockVec v
  have hu_ne : u ≠ 0 := by
    intro hu0
    have he := congrArg evenBlockVec hu0
    simp only [u, evenBlockVec_add, evenBlockVec_smul, evenBlockVec_evenBlockVec,
      evenBlockVec_oddBlockVec, smul_zero, add_zero, evenBlockVec_zero] at he
    exact h.evenBlockVec_ne_zero_of_stairLeftIter hT hlam he
  refine ⟨hu_ne, ?_⟩
  have hLu : stairLeftIter S *ᵥ u = lam • evenBlockVec v + lam • oddBlockVec v := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, stairLeftIter_mulVec_oddBlockVec hT, smul_zero,
      add_zero, stairLeftIter_mulVec_evenBlockVec hT, h.mulVec_eq]
    conv_lhs => rw [← evenBlockVec_add_oddBlockVec v, smul_add]
  have hRu : stairRightIter S *ᵥ u = r • evenBlockVec v + (r * lam) • oddBlockVec v := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, stairRightIter_mulVec_evenBlockVec hT, zero_add,
      stairRightIter_mulVec_oddBlockVec hD hT hlam h, smul_add, smul_smul]
  have hadd_eq : addStairPrecondInv S * S =
      1 - (2 : K)⁻¹ • (stairLeftIter S + stairRightIter S) := by
    rw [addStairPrecondInv_def, Matrix.smul_mul, Matrix.add_mul,
      show (stairLeftMatrix S)⁻¹ * S = 1 - stairLeftIter S by
        conv_lhs => arg 2; rw [← stairLeftMatrix_sub_stairLeftSplit S]
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def],
      show (stairRightMatrix S)⁻¹ * S = 1 - stairRightIter S by
        conv_lhs => arg 2; rw [← stairRightMatrix_sub_stairRightSplit S]
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul]
    field_simp [h2]; ring
  rw [hadd_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, hLu,
    hRu, sub_smul, one_smul]
  congr 1
  ext p
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hr2 : r * r = lam := by simpa [sq] using hr
  calc (2 : K)⁻¹ * ((lam * evenBlockVec v p + lam * oddBlockVec v p) +
        (r * evenBlockVec v p + r * lam * oddBlockVec v p))
      = (2 : K)⁻¹ * ((lam + r) * evenBlockVec v p + (lam + r) * (r * oddBlockVec v p)) := by
          congr 1
          calc lam * evenBlockVec v p + lam * oddBlockVec v p +
                (r * evenBlockVec v p + r * lam * oddBlockVec v p)
              = (lam + r) * evenBlockVec v p + (r * r + r * (r * r)) * oddBlockVec v p := by
                  rw [hr2]; ring
            _ = (lam + r) * evenBlockVec v p + (r * r + r) * (r * oddBlockVec v p) := by ring
            _ = (lam + r) * evenBlockVec v p + (lam + r) * (r * oddBlockVec v p) := by
                  rw [hr2]
    _ = (2 : K)⁻¹ * (lam + r) * (evenBlockVec v p + r * oddBlockVec v p) := by ring

/-- Real square-root specialization: for positive real eigenvalue `\lambda > 0` of
`\Psi_l^{-1} P_l`, both `(1 - (\lambda + \sqrt{\lambda})/2, v_e + \sqrt{\lambda} v_o)` and
`(1 - (\lambda - \sqrt{\lambda})/2, v_e - \sqrt{\lambda} v_o)` are eigenpairs of
`\Phi_{add}^{-1} S`. -/
theorem IsEigenpair.addStairPrecondInv_mul_real_sqrt
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : ℝ} (hlam : 0 < lam) {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (addStairPrecondInv S * S) (1 - (2 : ℝ)⁻¹ * (lam + Real.sqrt lam))
        (evenBlockVec v + Real.sqrt lam • oddBlockVec v) ∧
      IsEigenpair (addStairPrecondInv S * S) (1 - (2 : ℝ)⁻¹ * (lam - Real.sqrt lam))
        (evenBlockVec v - Real.sqrt lam • oddBlockVec v) := by
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  refine ⟨h.addStairPrecondInv_mul_of_sq hD hT two_ne_zero hlam.ne' hsq, ?_⟩
  have hneg := h.addStairPrecondInv_mul_of_sq hD hT two_ne_zero hlam.ne'
    (r := -Real.sqrt lam) (by rw [neg_sq, hsq])
  simpa [sub_eq_add_neg, neg_smul] using hneg

/-- Complex square-root specialization: for any nonzero complex eigenvalue `\lambda` of
`\Psi_l^{-1} P_l` and any square root `r` with `r^2 = \lambda`, both
`(1 - (\lambda \pm r)/2, v_e \pm r v_o)` are eigenpairs of `\Phi_{add}^{-1} S`. -/
theorem IsEigenpair.addStairPrecondInv_mul_complex_sqrt
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam r : ℂ} (hlam : lam ≠ 0) (hr : r ^ 2 = lam) {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (addStairPrecondInv S * S) (1 - (2 : ℂ)⁻¹ * (lam + r))
        (evenBlockVec v + r • oddBlockVec v) ∧
      IsEigenpair (addStairPrecondInv S * S) (1 - (2 : ℂ)⁻¹ * (lam - r))
        (evenBlockVec v - r • oddBlockVec v) := by
  refine ⟨h.addStairPrecondInv_mul_of_sq hD hT two_ne_zero hlam hr, ?_⟩
  have hneg := h.addStairPrecondInv_mul_of_sq hD hT two_ne_zero hlam (r := -r) (by rw [neg_sq, hr])
  simpa [sub_eq_add_neg, neg_smul] using hneg

end AdditiveEigenpairs

/-! ### 6. Positive definiteness of `\Phi_{add}^{-1}` and positive real spectrum (Theorem 3.5) -/

section Theorem35
variable {n m : ℕ}

/-- Every diagonal block of a positive-definite block matrix is positive definite. -/
theorem posDef_block_of_posDef {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (i : Fin n) : (block S i i).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_block_diag hS.isHermitian.isSymm i)) fun z hz ↦ ?_
  let y : Fin n × Fin m → ℝ := fromBlockVec fun j ↦ if j = i then z else 0
  have hy : y ≠ 0 := by
    intro hy0; apply hz
    have := blockVec_ext_iff.mp hy0 i
    simpa [y] using this
  have hquad : y ⬝ᵥ (S *ᵥ y) = z ⬝ᵥ (block S i i *ᵥ z) := by
    rw [dotProduct_eq_sum_blockVec, Finset.sum_eq_single i]
    · rw [blockVec_mulVec, Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hji; simp [y, hji]
      · simp
    · intro j _ hji; simp [y, hji]
    · simp
  rw [star_trivial, ← hquad]
  simpa [star_trivial] using hS.dotProduct_mulVec_pos hy

/-- The block-diagonal part `D = \mathrm{block\text{-}diag}(S)` of a positive-definite block
matrix `S` is positive definite. -/
theorem posDef_blockDiagPart_of_posDef {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) : (blockDiagPart S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockDiagPart hS.isHermitian.isSymm)) fun x hx ↦ ?_
  have hquad : x ⬝ᵥ (blockDiagPart S *ᵥ x) =
      ∑ i : Fin n, blockVec x i ⬝ᵥ (block S i i *ᵥ blockVec x i) := by
    rw [dotProduct_eq_sum_blockVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [blockVec_mulVec, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · simp
  rw [star_trivial, hquad]
  have hne : ∃ i : Fin n, blockVec x i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (blockVec_ext_iff.mpr fun i ↦ by simpa using hall i)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ by
      simpa [star_trivial] using
        (posDef_block_of_posDef hS i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, Finset.mem_univ i₀,
      by simpa [star_trivial] using (posDef_block_of_posDef hS i₀).dotProduct_mulVec_pos hi₀⟩

/-- For symmetric positive-definite block-tridiagonal `S`, `v^T \Psi_l v > 0` and
`v^T \Psi_r v > 0` for all `v ≠ 0`, and `(\Psi_l + \Psi_r)` is positive definite. -/
theorem posDef_stairLeftMatrix_add_stairRightMatrix
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (stairLeftMatrix S + stairRightMatrix S).PosDef ∧
      (∀ v : Fin n × Fin m → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (stairLeftMatrix S *ᵥ v)) ∧
      (∀ v : Fin n × Fin m → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (stairRightMatrix S *ᵥ v)) := by
  have hSsymm : S.IsSymm := hS.isHermitian.isSymm
  have hDpd : (blockDiagPart S).PosDef := posDef_blockDiagPart_of_posDef hS
  have heq : stairLeftMatrix S + stairRightMatrix S = S + blockDiagPart S := by
    conv_rhs => arg 1; rw [← stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart hT]
    abel
  have hsum_pd : (stairLeftMatrix S + stairRightMatrix S).PosDef :=
    heq ▸ hS.add hDpd
  have hquad_eq : ∀ v : Fin n × Fin m → ℝ,
      v ⬝ᵥ ((stairLeftMatrix S + stairRightMatrix S) *ᵥ v) =
        2 * (v ⬝ᵥ (stairLeftMatrix S *ᵥ v)) := fun v ↦ by
    have hT_eq : v ⬝ᵥ (stairRightMatrix S *ᵥ v) = v ⬝ᵥ (stairLeftMatrix S *ᵥ v) := by
      rw [← stairLeftMatrix_transpose hSsymm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, hT_eq, two_mul]
  refine ⟨hsum_pd, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hpos : 0 < v ⬝ᵥ ((stairLeftMatrix S + stairRightMatrix S) *ᵥ v) := by
      simpa [star_trivial] using hsum_pd.dotProduct_mulVec_pos hv
    rw [hquad_eq v] at hpos; linarith
  · have hpos : 0 < v ⬝ᵥ ((stairLeftMatrix S + stairRightMatrix S) *ᵥ v) := by
      simpa [star_trivial] using hsum_pd.dotProduct_mulVec_pos hv
    have hT_eq : v ⬝ᵥ (stairRightMatrix S *ᵥ v) = v ⬝ᵥ (stairLeftMatrix S *ᵥ v) := by
      rw [← stairLeftMatrix_transpose hSsymm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [hquad_eq v, ← hT_eq] at hpos; linarith

/-- Positive definiteness of `\Phi_{add}^{-1}`: if `S` is symmetric block-tridiagonal and
positive definite, then `addStairPrecondInv S` is positive definite. -/
theorem posDef_addStairPrecondInv {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) : (addStairPrecondInv S).PosDef := by
  have hSsymm : S.IsSymm := hS.isHermitian.isSymm
  have hD : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  have hΨl : IsUnit (stairLeftMatrix S) := (isUnit_stairLeftMatrix_iff S).mpr hD
  have hΨr : IsUnit (stairRightMatrix S) := (isUnit_stairRightMatrix_iff S).mpr hD
  have hdetL := (Matrix.isUnit_iff_isUnit_det _).mp hΨl
  have hdetR := (Matrix.isUnit_iff_isUnit_det _).mp hΨr
  have ⟨_, hLpos, hRpos⟩ := posDef_stairLeftMatrix_add_stairRightMatrix hS hT
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_addStairPrecondInv hSsymm)) fun w hw ↦ ?_
  have hLinv : 0 < w ⬝ᵥ ((stairLeftMatrix S)⁻¹ *ᵥ w) := by
    let u := (stairLeftMatrix S)⁻¹ *ᵥ w
    have hu : u ≠ 0 := fun hu0 ↦ hw (by
      have := congrArg (stairLeftMatrix S *ᵥ ·) hu0
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this)
    have hwu : w = stairLeftMatrix S *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mulVec]
    have hdot : w ⬝ᵥ u = u ⬝ᵥ (stairLeftMatrix S *ᵥ u) := by
      rw [hwu, dotProduct_comm]
    change 0 < w ⬝ᵥ u; rw [hdot]; exact hLpos u hu
  have hRinv : 0 < w ⬝ᵥ ((stairRightMatrix S)⁻¹ *ᵥ w) := by
    let u := (stairRightMatrix S)⁻¹ *ᵥ w
    have hu : u ≠ 0 := fun hu0 ↦ hw (by
      have := congrArg (stairRightMatrix S *ᵥ ·) hu0
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetR, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this)
    have hwu : w = stairRightMatrix S *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetR, Matrix.one_mulVec]
    have hdot : w ⬝ᵥ u = u ⬝ᵥ (stairRightMatrix S *ᵥ u) := by
      rw [hwu, dotProduct_comm]
    change 0 < w ⬝ᵥ u; rw [hdot]; exact hRpos u hu
  rw [star_trivial, addStairPrecondInv_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  positivity

/-- Reality and strict positivity of complex eigenvalues of `\Phi_{add}^{-1} S`: for symmetric
positive-definite block-tridiagonal `S`, every complex eigenpair `(\mu, v)` of
`(\Phi_{add}^{-1} S).map Complex.ofReal` satisfies `\mu.im = 0` and `0 < \mu.re`. -/
theorem isReal_and_pos_of_isEigenpair_addStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℂ} {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair ((addStairPrecondInv S * S).map Complex.ofReal) μ v) :
    μ.im = 0 ∧ 0 < μ.re := by
  have hP : (addStairPrecondInv S).PosDef := posDef_addStairPrecondInv hS hT
  let C : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := CFC.sqrt (addStairPrecondInv S)
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (addStairPrecondInv S))).isHermitian
  have hC_unit : IsUnit C := hP.isStrictlyPositive.isUnit_cfcSqrt (addStairPrecondInv S)
  have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  have hC_sq : C * C = addStairPrecondInv S :=
    CFC.sqrt_mul_sqrt_self (addStairPrecondInv S) hP.posSemidef.nonneg
  let M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := C * S * C
  have hM_pd : M.PosDef := by
    have hstar : star C = C := by rw [Matrix.star_eq_conjTranspose, hC_herm.eq]
    simpa [M, hstar] using (Matrix.IsUnit.posDef_star_left_conjugate_iff hC_unit).mpr hS
  have hsim : addStairPrecondInv S * S = C * M * C⁻¹ := by
    calc addStairPrecondInv S * S = (C * C) * S * (C * C⁻¹) := by
          rw [hC_sq, Matrix.mul_nonsing_inv C hC_det, Matrix.mul_one]
      _ = C * M * C⁻¹ := by simp only [M, Matrix.mul_assoc]
  let CC : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := C.map Complex.ofReal
  let MC : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := M.map Complex.ofReal
  have hCC_unit : IsUnit CC := Matrix.isUnit_map_ofReal_iff.mpr hC_unit
  have hCC_inv : (C⁻¹).map Complex.ofReal = CC⁻¹ := (Matrix.inv_map_ofReal hC_unit).symm
  have hsimC : (addStairPrecondInv S * S).map Complex.ofReal = CC * MC * CC⁻¹ := by
    rw [hsim]
    change Complex.ofRealHom.mapMatrix (C * M * C⁻¹) = CC * MC * CC⁻¹
    rw [map_mul, map_mul]
    change C.map Complex.ofReal * M.map Complex.ofReal * (C⁻¹).map Complex.ofReal = _
    rw [hCC_inv]
  let w : Fin n × Fin m → ℂ := CC⁻¹ *ᵥ v
  have hw : IsEigenpair MC μ w := by
    have h' := h
    rw [hsimC] at h'
    have hconj := h'.inv_conj_isUnit hCC_unit
    let _ := hCC_unit.invertible
    simpa [w, Matrix.mul_assoc] using hconj
  have hdot : star w ⬝ᵥ (MC *ᵥ w) = μ * star w ⬝ᵥ w := by
    rw [hw.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
    hM_pd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal w] at hdot
  have hnorm_pos : 0 < Matrix.complexNormSq w :=
    Matrix.complexNormSq_pos_iff.mpr hw.ne_zero
  have hquad_pos : 0 < Matrix.complexQuadForm M w :=
    hM_pd.complexQuadForm_pos hw.ne_zero
  have him : μ.im * Matrix.complexNormSq w = 0 := by
    have := congrArg Complex.im hdot
    simpa using this.symm
  have hre : μ.re * Matrix.complexNormSq w = Matrix.complexQuadForm M w := by
    have := congrArg Complex.re hdot
    simpa using this.symm
  exact ⟨(mul_eq_zero.mp him).resolve_right hnorm_pos.ne',
    by rw [← hre] at hquad_pos; exact (mul_pos_iff_of_pos_right hnorm_pos).mp hquad_pos⟩

/-- Strict positivity of real eigenvalues of `\Phi_{add}^{-1} S`: for symmetric positive-definite
block-tridiagonal `S`, every real eigenvalue `\mu` of `\Phi_{add}^{-1} S` is strictly positive. -/
theorem pos_of_real_isEigenpair_addStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (addStairPrecondInv S * S) μ v) : 0 < μ := by
  let vC : Fin n × Fin m → ℂ := Complex.ofReal ∘ v
  have hvC : vC ≠ 0 := fun h0 ↦ h.ne_zero (funext fun p ↦
    Complex.ofReal_injective (congrFun h0 p))
  have hC : IsEigenpair ((addStairPrecondInv S * S).map Complex.ofReal) (μ : ℂ) vC := by
    refine ⟨hvC, ?_⟩
    ext p
    have hmul := (Complex.ofRealHom.map_mulVec (addStairPrecondInv S * S) v p).symm
    change ((addStairPrecondInv S * S).map ⇑Complex.ofRealHom *ᵥ
      (⇑Complex.ofRealHom ∘ v)) p = ((μ : ℂ) • vC) p
    rw [hmul, h.mulVec_eq]
    simp [vC, Complex.ofRealHom_eq_coe]
  simpa using (isReal_and_pos_of_isEigenpair_addStairPrecondInv_mul hS hT hC).2

end Theorem35

end Papers.arxiv_2309_06427
