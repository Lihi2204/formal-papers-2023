module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.LaplacianSpectrum
public import Papers.arxiv_2311_07939.SystemMatrix
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Orthogonal Consensus–Disagreement Factorization of `charpoly(M(α))`

Proves the orthogonal consensus–disagreement reduction of the continuous-time system matrix
`M(α)` and establishes that for every `α > 0`, strongly connected weight-balanced `W, A`, and
positive definite local Hessians `H_i`, the zero eigenvalue of `M(α)` has algebraic multiplicity
equal to `Fintype.card M`.

## Main declarations

* `Papers.«arxiv-2311.07939».avgHessian_posDef`,
  `Papers.«arxiv-2311.07939».re_neg_of_det_add_posDef_eq_zero`: positive definiteness of the
  network-averaged Hessian `(1 / n) ∑ i, H_i` and strict negativity of real parts of eigenvalues
  of `-H̄`.
* `Papers.«arxiv-2311.07939».consensusOrthoMatrix`,
  `Papers.«arxiv-2311.07939».consensusOrthoMatrix_transpose_mul_self`,
  `Papers.«arxiv-2311.07939».consensusOrthoMatrix_conj_negOutLaplacian`,
  `Papers.«arxiv-2311.07939».reducedNegOutLaplacian_eigenvalue_re_neg`: orthogonal block matrix
  `Q = [r, B]` separating consensus and disagreement subspaces and strict LHP localization of
  `Bᵀ W̄ B`.
* `Papers.«arxiv-2311.07939».reducedSystemDetMatrix`,
  `Papers.«arxiv-2311.07939».eval_charpoly_systemMatrix_eq_pow_mul_det_reduced`,
  `Papers.«arxiv-2311.07939».reducedLaplacianProd_det_ne_zero`,
  `Papers.«arxiv-2311.07939».systemMatrix_zero_rootMultiplicity_eq_card`: exact polynomial
  factorization `charpoly(M(α))(z) = z ^ card M * det(R(z, α))` and exact zero multiplicity
  `rootMultiplicity 0 = card M` for all `α > 0`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Theorem 1 (`\label{thm_zeroeig}`) & Section III.C Eq. (19) (`\label{eq_m=1}`):
    `reducedSystemDetMatrix`, `eval_charpoly_systemMatrix_eq_pow_mul_det_reduced`,
    `systemMatrix_zero_rootMultiplicity_eq_card`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Kronecker Matrix

namespace Papers.arxiv_2311_07939

section ConsensusDisagreementReduction

variable {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]

omit [DecidableEq V] [Fintype M] [DecidableEq M] in
/-- Positive definite local Hessians `H_i` imply that the network-averaged Hessian
`H̄ = (card V)⁻¹ • ∑ i, H_i` is positive definite. -/
theorem avgHessian_posDef [Nonempty V] {H : V → Matrix M M ℝ}
    (hH : ∀ i, (H i).PosDef) :
    ((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).PosDef := by
  classical
  have hsum : ∀ s : Finset V, s.Nonempty → (∑ i ∈ s, H i).PosDef := by
    intro s hs
    exact hs.cons_induction (fun i ↦ by simpa using hH i)
      (fun i s hi _ ih ↦ by rw [Finset.sum_cons]; exact (hH i).add ih)
  exact (hsum Finset.univ Finset.univ_nonempty).smul
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Every complex root `z` of `det(z I + Hbar) = 0` for real positive definite `Hbar` has
strictly negative real part `z.re < 0`. -/
theorem re_neg_of_det_add_posDef_eq_zero {Hbar : Matrix M M ℝ} (hH : Hbar.PosDef) {z : ℂ}
    (hdet : (z • (1 : Matrix M M ℂ) + Hbar.map Complex.ofReal).det = 0) : z.re < 0 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad : star v ⬝ᵥ ((z • 1 + Hbar.map Complex.ofReal) *ᵥ v) = 0 := by
    rw [hv_eq, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hquad
  have hH_re_pos : 0 < (star v ⬝ᵥ (Hbar.map Complex.ofReal) *ᵥ v).re := by
    set u : M → ℝ := fun i ↦ (v i).re
    set y : M → ℝ := fun i ↦ (v i).im
    have hre_quad : (star v ⬝ᵥ (Hbar.map Complex.ofReal) *ᵥ v).re =
        u ⬝ᵥ Hbar *ᵥ u + y ⬝ᵥ Hbar *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Matrix.map_apply, Pi.star_apply,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Finset.mul_sum, zero_mul, sub_zero, neg_mul,
        sub_neg_eq_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u, y]; simp
    rw [hre_quad]
    have hne_or : u ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv_ne
      ext i
      exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
    rcases hne_or with hu | hy
    · have h1 : 0 < u ⬝ᵥ Hbar *ᵥ u := by simpa using hH.dotProduct_mulVec_pos hu
      have h2 : 0 ≤ y ⬝ᵥ Hbar *ᵥ y := by simpa using hH.posSemidef.dotProduct_mulVec_nonneg y
      linarith
    · have h1 : 0 ≤ u ⬝ᵥ Hbar *ᵥ u := by simpa using hH.posSemidef.dotProduct_mulVec_nonneg u
      have h2 : 0 < y ⬝ᵥ Hbar *ᵥ y := by simpa using hH.dotProduct_mulVec_pos hy
      linarith
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq]
    rw [hre]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hpos0 : 0 < (v i₀).re ^ 2 + (v i₀).im ^ 2 := by
      by_contra hle
      push Not at hle
      have hre0 : (v i₀).re = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      have him0 : (v i₀).im = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
      exact hi₀ (Complex.ext hre0 him0)
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (f := fun i ↦ (v i).re ^ 2 + (v i).im ^ 2)
        (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  have hnorm_im : (star v ⬝ᵥ v).im = 0 := by
    simp [dotProduct, Complex.im_sum, mul_comm]
  have hre0 := congrArg Complex.re hquad
  simp only [Complex.add_re, Complex.mul_re, hnorm_im, mul_zero, sub_zero, Complex.zero_re] at hre0
  nlinarith

/-- Orthogonal basis matrix `Q = [r, B]` on `V` formed from the consensus unit vector
`r = consensusUnitVec V` and a disagreement basis `B : Matrix V (Fin k) ℝ`. -/
noncomputable def consensusOrthoMatrix
    {k : ℕ} (B : Matrix V (Fin k) ℝ) : Matrix V (Unit ⊕ Fin k) ℝ :=
  Matrix.of fun i j ↦ match j with
    | Sum.inl () => Matrix.consensusUnitVec V i
    | Sum.inr idx => B i idx

/-- For an orthonormal disagreement basis `B`, `Qᵀ * Q = 1` where `Q = consensusOrthoMatrix B`. -/
theorem consensusOrthoMatrix_transpose_mul_self [Nonempty V] {k : ℕ}
    {B : Matrix V (Fin k) ℝ} (hB : Matrix.IsDisagreementBasis B) :
    (consensusOrthoMatrix B)ᵀ * consensusOrthoMatrix B = 1 := by
  ext (⟨⟩ | a) (⟨⟩ | b)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix, Matrix.of_apply,
      Matrix.one_apply_eq]
    exact Matrix.consensusUnitVec_dotProduct_self
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix, Matrix.of_apply,
      Matrix.one_apply_ne Sum.inl_ne_inr]
    exact hB.dotProduct_consensusUnitVec_col b
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix, Matrix.of_apply,
      Matrix.one_apply_ne Sum.inr_ne_inl]
    have h := hB.dotProduct_consensusUnitVec_col a
    simpa [dotProduct, mul_comm] using h
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix, Matrix.of_apply,
      Matrix.one_apply, Sum.inr.injEq]
    have h := congrFun₂ hB.transpose_mul_self a b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

/-- For a weight-balanced matrix `W` and any disagreement basis `B`, `Qᵀ * W̄ * Q` is block-diagonal
with `(1,1)` block `0` and `(2,2)` block `Bᵀ * W̄ * B`. -/
theorem consensusOrthoMatrix_conj_negOutLaplacian [Nonempty V] {k : ℕ}
    (B : Matrix V (Fin k) ℝ) {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) :
    (consensusOrthoMatrix B)ᵀ * negOutLaplacian W * consensusOrthoMatrix B =
      Matrix.fromBlocks 0 0 0 (Bᵀ * negOutLaplacian W * B) := by
  have hWr : negOutLaplacian W *ᵥ Matrix.consensusUnitVec V = 0 :=
    (negOutLaplacian_right_left_zero_eigenvector hbal).1
  have hrW : Matrix.consensusUnitVec V ᵥ* negOutLaplacian W = 0 :=
    (negOutLaplacian_right_left_zero_eigenvector hbal).2.1
  ext (⟨⟩ | a) (⟨⟩ | b)
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix,
      Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (congrFun hWr i)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (congrFun hrW j) _
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix,
      Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (congrFun hWr i)
  · simp [Matrix.mul_apply, Matrix.transpose_apply, consensusOrthoMatrix,
      Matrix.fromBlocks_apply₂₂]

/-- Reduced negative out-Laplacian `Bᵀ * W̄ * B` on the disagreement subspace has strictly
negative real parts for all complex eigenvalues when `W` is nonnegative, weight-balanced, and
strongly connected. -/
theorem reducedNegOutLaplacian_eigenvalue_re_neg [Nonempty V]
    {W : Matrix V V ℝ} (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced)
    (hW_conn : W.IsStronglyConnected)
    {B : Matrix V (Fin (Fintype.card V - 1)) ℝ} (hB : Matrix.IsDisagreementBasis B)
    {z : ℂ} (hdet : (z • 1 - (Bᵀ * negOutLaplacian W * B).map Complex.ofReal).det = 0) :
    z.re < 0 := by
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set BC : Matrix V (Fin (Fintype.card V - 1)) ℂ := B.map Complex.ofReal
  set WC : Matrix V V ℂ := (negOutLaplacian W).map Complex.ofReal
  set v : V → ℂ := BC *ᵥ w
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hBtB : BCᵀ * BC = 1 := by
      ext i j
      have h := congrFun₂ hB.transpose_mul_self i j
      have hC := congrArg Complex.ofReal h
      simpa [BC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Complex.ofReal_sum, apply_ite Complex.ofReal] using hC
    have hw0 : w = 0 := by
      calc w = (1 : Matrix _ _ ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (BCᵀ * BC) *ᵥ w := by rw [hBtB]
        _ = BCᵀ *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    exact hw_ne hw0
  have hBBtW : BC * BCᵀ * WC = WC := by
    have hreal : B * Bᵀ * negOutLaplacian W = negOutLaplacian W := by
      rw [hB.mul_transpose, Matrix.consensusProjMatrix_eq_one_sub_vecMulVec, Matrix.sub_mul,
        Matrix.one_mul]
      have h0 : Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) *
          negOutLaplacian W = 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
          Matrix.zero_apply]
        have hrW := congrFun (negOutLaplacian_right_left_zero_eigenvector hW_bal).2.1 j
        exact mul_eq_zero_of_right _ (by simpa [Matrix.vecMul, dotProduct] using hrW)
      rw [h0, sub_zero]
    have hmap : (B * Bᵀ * negOutLaplacian W).map Complex.ofReal = WC :=
      congrArg (Matrix.map · Complex.ofReal) hreal
    have hmul : (B * Bᵀ * negOutLaplacian W).map Complex.ofReal = BC * BCᵀ * WC := by
      ext a b
      simp only [BC, WC, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
      push_cast; rfl
    rw [← hmul, hmap]
  have heig : WC *ᵥ v = z • v := by
    have hsub : (BCᵀ * WC * BC) *ᵥ w = z • w := by
      have hmap : (Bᵀ * negOutLaplacian W * B).map Complex.ofReal = BCᵀ * WC * BC := by
        ext a b
        simp only [BC, WC, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
        push_cast; rfl
      rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_eq
      exact hw_eq.symm
    calc WC *ᵥ v = (BC * BCᵀ * WC) *ᵥ (BC *ᵥ w) := by rw [hBBtW]
      _ = BC *ᵥ ((BCᵀ * WC * BC) *ᵥ w) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = BC *ᵥ (z • w) := by rw [hsub]
      _ = z • v := Matrix.mulVec_smul BC z w
  have hz_root : WC.charpoly.IsRoot z := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hsc : Matrix.scalar V z = z • (1 : Matrix V V ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_smul] at heig
    have hv_re_const : ∀ i j, (v i).re = (v j).re := by
      have hre : W.outLaplacian *ᵥ (fun i ↦ (v i).re) = 0 := by
        ext i
        have hi := congrArg Complex.re (congrFun heig i)
        simp only [WC, Matrix.mulVec, dotProduct, Complex.re_sum, Matrix.map_apply,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hi
        have hneg : (negOutLaplacian W *ᵥ fun j ↦ (v j).re) i = 0 := by
          simpa [Matrix.mulVec, dotProduct] using hi
        simpa [negOutLaplacian_def, Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero] using hneg
      exact (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_conn).mp hre
    have hv_im_const : ∀ i j, (v i).im = (v j).im := by
      have him : W.outLaplacian *ᵥ (fun i ↦ (v i).im) = 0 := by
        ext i
        have hi := congrArg Complex.im (congrFun heig i)
        simp only [WC, Matrix.mulVec, dotProduct, Complex.im_sum, Matrix.map_apply,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi
        have hneg : (negOutLaplacian W *ᵥ fun j ↦ (v j).im) i = 0 := by
          simpa [Matrix.mulVec, dotProduct] using hi
        simpa [negOutLaplacian_def, Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero] using hneg
      exact (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_conn).mp him
    have hv_const : ∀ i j, v i = v j := fun i j ↦
      Complex.ext (hv_re_const i j) (hv_im_const i j)
    have hv_sum : ∑ i : V, v i = 0 := by
      simp only [v, BC, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      have hcol : ∑ i : V, B i j = 0 := hB.col_sum_eq_zero j
      have hcolC : ∑ i : V, (B i j : ℂ) = 0 := by
        rw [← Complex.ofReal_sum, hcol, Complex.ofReal_zero]
      rw [hcolC, zero_mul]
    obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
    have hconst_zero : (Fintype.card V : ℂ) * v i₀ = 0 := by
      simpa [hv_const _ i₀, Finset.sum_const, nsmul_eq_mul] using hv_sum
    have hvi0 : v i₀ = 0 :=
      (mul_eq_zero.mp hconst_zero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact hv_ne (funext fun i ↦ (hv_const i i₀).trans hvi0)
  exact (negOutLaplacian_eigenvalue_re_nonpos hW_nn hz_root).2 hz_ne

/-- Block-orthogonal reduced determinant matrix `R(z, α)` on `(Unit × M) ⊕ (Fin (n-1) × M)`
satisfying `charpoly(M(α))(z) = z ^ card M * det(R(z, α))`. -/
noncomputable def reducedSystemDetMatrix
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ)
    (B : Matrix V (Fin (Fintype.card V - 1)) ℝ) (α z : ℂ) :
    Matrix ((Unit × M) ⊕ (Fin (Fintype.card V - 1) × M))
      ((Unit × M) ⊕ (Fin (Fintype.card V - 1) × M)) ℂ :=
  let n : ℕ := Fintype.card V - 1
  let Q1 : Matrix V Unit ℂ := Matrix.of fun i _ ↦ (Matrix.consensusUnitVec V i : ℂ)
  let Q2 : Matrix V (Fin n) ℂ := B.map Complex.ofReal
  let HC : Matrix (V × M) (V × M) ℂ := (hessianBlockDiag H).map Complex.ofReal
  let H11 : Matrix (Unit × M) (Unit × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
  let H12 : Matrix (Unit × M) (Fin n × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
  let H21 : Matrix (Fin n × M) (Unit × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
  let H22 : Matrix (Fin n × M) (Fin n × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
  let Wred : Matrix (Fin n × M) (Fin n × M) ℂ :=
    ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
  let Ared : Matrix (Fin n × M) (Fin n × M) ℂ :=
    ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
  Matrix.fromBlocks
    (z • 1 + α • H11)
    (α • H12)
    ((α * z) • H21)
    ((z • 1 - Ared) * (z • 1 - Wred) + (α * z) • H22)

theorem reducedSystemDetMatrix_def
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ)
    (B : Matrix V (Fin (Fintype.card V - 1)) ℝ) (α z : ℂ) :
    reducedSystemDetMatrix W A H B α z =
      let n : ℕ := Fintype.card V - 1
      let Q1 : Matrix V Unit ℂ := Matrix.of fun i _ ↦ (Matrix.consensusUnitVec V i : ℂ)
      let Q2 : Matrix V (Fin n) ℂ := B.map Complex.ofReal
      let HC : Matrix (V × M) (V × M) ℂ := (hessianBlockDiag H).map Complex.ofReal
      let H11 : Matrix (Unit × M) (Unit × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
      let H12 : Matrix (Unit × M) (Fin n × M) ℂ := (Q1ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
      let H21 : Matrix (Fin n × M) (Unit × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q1 ⊗ₖ 1)
      let H22 : Matrix (Fin n × M) (Fin n × M) ℂ := (Q2ᵀ ⊗ₖ 1) * HC * (Q2 ⊗ₖ 1)
      let Wred : Matrix (Fin n × M) (Fin n × M) ℂ :=
        ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
      let Ared : Matrix (Fin n × M) (Fin n × M) ℂ :=
        ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)
      Matrix.fromBlocks
        (z • 1 + α • H11)
        (α • H12)
        ((α * z) • H21)
        ((z • 1 - Ared) * (z • 1 - Wred) + (α * z) • H22) := rfl

theorem reducedSystemDetMatrix_zero_hessian_eq
    (W A : Matrix V V ℝ) (B : Matrix V (Fin (Fintype.card V - 1)) ℝ) (α z : ℂ) :
    reducedSystemDetMatrix W A (fun _ : V ↦ (0 : Matrix M M ℝ)) B α z =
      Matrix.fromBlocks (z • 1) 0 0
        ((z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
          (z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ))) := by
  have hH0 : hessianBlockDiag (fun _ : V ↦ (0 : Matrix M M ℝ)) = 0 := by
    ext a b; simp [hessianBlockDiag_apply]
  ext (a | a) (b | b) <;> simp [reducedSystemDetMatrix_def, hH0]

/-- The `(1,1)` block `H11` of `reducedSystemDetMatrix` is `((Fintype.card V : ℝ)⁻¹ • ∑ i, H i)`
reindexed along `Unit × M ≃ M`. -/
theorem reducedSystemDetMatrix_H11_eq
    (H : V → Matrix M M ℝ) (p q : Unit × M) :
    (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
        (1 : Matrix M M ℂ)) *
      (hessianBlockDiag H).map Complex.ofReal *
      ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
        (1 : Matrix M M ℂ))) p q =
      (((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i) p.2 q.2 : ℂ) := by
  have hcard : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply, Matrix.map_apply, hessianBlockDiag_apply,
    Fintype.sum_prod_type, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hinner : ∀ (u : V),
      (∑ a : V, ∑ b : M,
        (↑(Matrix.consensusUnitVec V a) * if p.2 = b then (1 : ℂ) else 0) *
          (if a = u then ↑(H a b q.2) else 0)) =
        ↑(Matrix.consensusUnitVec V u) * ↑(H u p.2 q.2) := by
    intro u
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single p.2]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    · intro a _ hau; simp [hau]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have houter : ∀ (u : V),
      (∑ c : M,
        (∑ a : V, ∑ b : M,
          (↑(Matrix.consensusUnitVec V a) * if p.2 = b then (1 : ℂ) else 0) *
            (if a = u then ↑(H a b c) else 0)) *
          (↑(Matrix.consensusUnitVec V u) * if c = q.2 then (1 : ℂ) else 0)) =
        (↑(Matrix.consensusUnitVec V u) * ↑(Matrix.consensusUnitVec V u)) * ↑(H u p.2 q.2) := by
    intro u
    rw [Finset.sum_eq_single q.2]
    · simp only [↓reduceIte, mul_one]; rw [hinner u]; ring
    · intro c _ hcq; simp [hcq]
    · intro hq; exact absurd (Finset.mem_univ q.2) hq
  simp_rw [houter]
  have hcu : ∀ u : V, (Matrix.consensusUnitVec V u : ℂ) * (Matrix.consensusUnitVec V u : ℂ) =
      ((Fintype.card V : ℝ)⁻¹ : ℂ) := by
    intro u
    rw [← Complex.ofReal_mul, Matrix.consensusUnitVec_apply, ← mul_inv, Real.mul_self_sqrt hcard]
    push_cast; rfl
  simp_rw [hcu, ← Finset.mul_sum]
  simp [Matrix.smul_apply, Matrix.sum_apply, Complex.ofReal_sum]

/-- Exact characteristic polynomial factorization:
`charpoly(M(α))(z) = z ^ card M * det(reducedSystemDetMatrix W A H B α z)`. -/
theorem eval_charpoly_systemMatrix_eq_pow_mul_det_reduced [Nonempty V]
    {W A : Matrix V V ℝ} (hW_bal : W.IsWeightBalanced) (hA_bal : A.IsWeightBalanced)
    (H : V → Matrix M M ℝ)
    {B : Matrix V (Fin (Fintype.card V - 1)) ℝ} (hB : Matrix.IsDisagreementBasis B)
    (α : ℝ) (z : ℂ) :
    ((systemMatrix W A H α).map Complex.ofReal).charpoly.eval z =
      z ^ Fintype.card M * (reducedSystemDetMatrix W A H B (α : ℂ) z).det := by
  rw [eval_charpoly_systemMatrix]
  let n : ℕ := Fintype.card V - 1
  set Q : Matrix V (Unit ⊕ Fin n) ℝ := consensusOrthoMatrix B
  set QC : Matrix V (Unit ⊕ Fin n) ℂ := Q.map Complex.ofReal
  set e : (Unit ⊕ Fin n) × M ≃ (Unit × M) ⊕ (Fin n × M) := Equiv.sumProdDistrib Unit (Fin n) M
  set P : Matrix (V × M) ((Unit × M) ⊕ (Fin n × M)) ℂ :=
    (QC ⊗ₖ (1 : Matrix M M ℂ)).submatrix id e.symm
  have hQtQ : QCᵀ * QC = 1 := by
    ext i j
    have h := congrFun₂ (consensusOrthoMatrix_transpose_mul_self hB) i j
    have hC := congrArg Complex.ofReal h
    simpa [QC, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Complex.ofReal_sum, apply_ite Complex.ofReal] using hC
  have hPtP : Pᵀ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hq := congrFun₂ hQtQ (e.symm i).1 (e.symm j).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hq
    trans (∑ v : V, QC v (e.symm i).1 * QC v (e.symm j).1) *
        if (e.symm i).2 = (e.symm j).2 then (1 : ℂ) else 0
    · simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single (e.symm i).2]
      · by_cases hij2 : (e.symm i).2 = (e.symm j).2 <;> simp [hij2]
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [hq]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
        by_cases h1 : (e.symm i).1 = (e.symm j).1
        · have h2 : (e.symm i).2 ≠ (e.symm j).2 := fun h2 ↦ hne (Prod.ext h1 h2)
          simp [hij, h1, h2]
        · simp [hij, h1]
  have hcard_eq : Fintype.card (V × M) = Fintype.card ((Unit × M) ⊕ (Fin n × M)) := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, n, one_mul]
    rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  set σ : (V × M) ≃ (Unit × M) ⊕ (Fin n × M) := Fintype.equivOfCardEq hcard_eq
  have hdet_conj : ∀ X : Matrix (V × M) (V × M) ℂ, (Pᵀ * X * P).det = X.det := by
    intro X
    set P' : Matrix (V × M) (V × M) ℂ := P.submatrix id σ
    have hP'tP' : P'ᵀ * P' = 1 := by
      ext a b
      have h := congrFun₂ hPtP (σ a) (σ b)
      simpa [P', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.one_apply, σ.injective.eq_iff] using h
    have hdetP'2 : P'.det * P'.det = 1 := by
      nth_rw 1 [← Matrix.det_transpose P']
      rw [← Matrix.det_mul, hP'tP', Matrix.det_one]
    have hsub : (Pᵀ * X * P).submatrix σ σ = P'ᵀ * X * P' := by
      ext a b
      simp [P', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    calc (Pᵀ * X * P).det = ((Pᵀ * X * P).submatrix σ σ).det :=
          (Matrix.det_submatrix_equiv_self σ _).symm
      _ = (P'ᵀ * X * P').det := by rw [hsub]
      _ = P'.det * X.det * P'.det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      _ = (P'.det * P'.det) * X.det := by ring
      _ = X.det := by rw [hdetP'2, one_mul]
  set WC : Matrix (V × M) (V × M) ℂ := (negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal
  set AC : Matrix (V × M) (V × M) ℂ := (negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal
  set HC : Matrix (V × M) (V × M) ℂ := (hessianBlockDiag H).map Complex.ofReal
  rw [← hdet_conj ((z • 1 - AC) * (z • 1 - WC) + ((α : ℂ) * z) • HC)]
  have hPPt : P * Pᵀ = 1 := by
    set P' : Matrix (V × M) (V × M) ℂ := P.submatrix id σ
    have hP'tP' : P'ᵀ * P' = 1 := by
      ext a b
      have h := congrFun₂ hPtP (σ a) (σ b)
      simpa [P', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.one_apply, σ.injective.eq_iff] using h
    have hP'P't : P' * P'ᵀ = 1 := mul_eq_one_comm.mp hP'tP'
    ext a b
    have h := congrFun₂ hP'P't a b
    simpa [P', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply] using
      (show (∑ x, P a x * P b x) = ∑ y, P a (σ y) * P b (σ y) from
        (Equiv.sum_comp σ fun x ↦ P a x * P b x).symm).trans h
  have hconj_expand :
      Pᵀ * ((z • 1 - AC) * (z • 1 - WC) + ((α : ℂ) * z) • HC) * P =
        (z • 1 - Pᵀ * AC * P) * (z • 1 - Pᵀ * WC * P) + ((α : ℂ) * z) • (Pᵀ * HC * P) := by
    have h1 : Pᵀ * (z • 1 - AC) * P = z • 1 - Pᵀ * AC * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPtP]
    have h2 : Pᵀ * (z • 1 - WC) * P = z • 1 - Pᵀ * WC * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPtP]
    calc Pᵀ * ((z • 1 - AC) * (z • 1 - WC) + ((α : ℂ) * z) • HC) * P
        = Pᵀ * ((z • 1 - AC) * (z • 1 - WC)) * P +
            Pᵀ * (((α : ℂ) * z) • HC) * P := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = Pᵀ * (z • 1 - AC) * (P * Pᵀ) * (z • 1 - WC) * P +
            ((α : ℂ) * z) • (Pᵀ * HC * P) := by
          rw [hPPt, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (z • 1 - AC) * P) * (Pᵀ * (z • 1 - WC) * P) +
            ((α : ℂ) * z) • (Pᵀ * HC * P) := by
          simp only [Matrix.mul_assoc]
      _ = (z • 1 - Pᵀ * AC * P) * (z • 1 - Pᵀ * WC * P) +
            ((α : ℂ) * z) • (Pᵀ * HC * P) := by rw [h1, h2]
  rw [hconj_expand]
  have hP_lap : ∀ L : Matrix V V ℝ, L.IsWeightBalanced →
      Pᵀ * ((negOutLaplacian L ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal) * P =
        Matrix.fromBlocks 0 0 0
          (((Bᵀ * negOutLaplacian L * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) := by
    intro L hL_bal
    have hQ := consensusOrthoMatrix_conj_negOutLaplacian B hL_bal
    have hQC : QCᵀ * (negOutLaplacian L).map Complex.ofReal * QC =
        (Matrix.fromBlocks 0 0 0 (Bᵀ * negOutLaplacian L * B)).map Complex.ofReal := by
      rw [← hQ]
      ext i j
      simp only [QC, Q, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply]
      push_cast; rfl
    ext a b
    have hcalc : (Pᵀ * ((negOutLaplacian L ⊗ₖ (1 : Matrix M M ℝ)).map Complex.ofReal) * P) a b =
        (QCᵀ * (negOutLaplacian L).map Complex.ofReal * QC) (e.symm a).1 (e.symm b).1 *
          if (e.symm a).2 = (e.symm b).2 then (1 : ℂ) else 0 := by
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have hL1 : ∀ u : V,
          (∑ x : V, ∑ y : M,
            (QC x (e.symm a).1 * if y = (e.symm a).2 then (1 : ℂ) else 0) *
              ↑(negOutLaplacian L x u * if y = (e.symm b).2 then 1 else 0)) =
            (∑ x : V, QC x (e.symm a).1 * ↑(negOutLaplacian L x u)) *
              if (e.symm a).2 = (e.symm b).2 then (1 : ℂ) else 0 := by
        intro u
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (e.symm a).2]
        · by_cases hab : (e.symm a).2 = (e.symm b).2 <;> simp [hab]
        · intro y _ hy; simp [hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      trans ∑ u : V,
          (∑ x : V, QC x (e.symm a).1 * ↑(negOutLaplacian L x u)) *
            (if (e.symm a).2 = (e.symm b).2 then (1 : ℂ) else 0) * QC u (e.symm b).1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single (e.symm b).2]
        · simp only [↓reduceIte, mul_one]; exact congrArg (· * QC u (e.symm b).1) (hL1 u)
        · intro c _ hc; simp [hc]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
    rw [hcalc, hQC]
    cases a with
    | inl pa =>
      cases b with
      | inl pb => simp [e]
      | inr pb => simp [e]
    | inr pa =>
      cases b with
      | inl pb => simp [e]
      | inr pb =>
        by_cases hab : pa.2 = pb.2 <;> simp [e, Matrix.kroneckerMap_apply, Matrix.one_apply, hab]
  rw [hP_lap W hW_bal, hP_lap A hA_bal]
  have hP_inl : ∀ (u : V × M) (p : Unit × M),
      P u (Sum.inl p) =
        ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
          (1 : Matrix M M ℂ)) u p := by
    intro ⟨v, k⟩ ⟨⟨⟩, m⟩
    simp [P, QC, Q, consensusOrthoMatrix, e, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hP_inr : ∀ (u : V × M) (p : Fin n × M),
      P u (Sum.inr p) =
        (B.map Complex.ofReal ⊗ₖ (1 : Matrix M M ℂ)) u p := by
    intro ⟨v, k⟩ ⟨idx, m⟩
    simp [P, QC, Q, consensusOrthoMatrix, e, Matrix.kroneckerMap_apply, Matrix.one_apply]
  set Q1C : Matrix V Unit ℂ := Matrix.of fun i _ ↦ (Matrix.consensusUnitVec V i : ℂ)
  set Q2C : Matrix V (Fin n) ℂ := B.map Complex.ofReal
  have hP_inl_t : ∀ (u : V × M) (p : Unit × M),
      P u (Sum.inl p) = (Q1Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) p u := fun u p ↦ by
    rw [hP_inl]
    simp [Q1C, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  have hP_inr_t : ∀ (u : V × M) (p : Fin n × M),
      P u (Sum.inr p) = (Q2Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) p u := fun u p ↦ by
    rw [hP_inr]
    simp [Q2C, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  have hPHC₁₁ : ∀ pa pb, (Pᵀ * HC * P) (Sum.inl pa) (Sum.inl pb) =
      ((Q1Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) * HC * (Q1C ⊗ₖ (1 : Matrix M M ℂ))) pa pb :=
    fun pa pb ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hP_inl u pb]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * HC x u) (hP_inl_t x pa)
  have hPHC₁₂ : ∀ pa pb, (Pᵀ * HC * P) (Sum.inl pa) (Sum.inr pb) =
      ((Q1Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) * HC * (Q2C ⊗ₖ (1 : Matrix M M ℂ))) pa pb :=
    fun pa pb ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hP_inr u pb]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * HC x u) (hP_inl_t x pa)
  have hPHC₂₁ : ∀ pa pb, (Pᵀ * HC * P) (Sum.inr pa) (Sum.inl pb) =
      ((Q2Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) * HC * (Q1C ⊗ₖ (1 : Matrix M M ℂ))) pa pb :=
    fun pa pb ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hP_inl u pb]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * HC x u) (hP_inr_t x pa)
  have hPHC₂₂ : ∀ pa pb, (Pᵀ * HC * P) (Sum.inr pa) (Sum.inr pb) =
      ((Q2Cᵀ ⊗ₖ (1 : Matrix M M ℂ)) * HC * (Q2C ⊗ₖ (1 : Matrix M M ℂ))) pa pb :=
    fun pa pb ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hP_inr u pb]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * HC x u) (hP_inr_t x pa)
  dsimp only [Q1C, Q2C, HC] at hPHC₁₁ hPHC₁₂ hPHC₂₁ hPHC₂₂
  have hfactor :
      (z • (1 : Matrix ((Unit × M) ⊕ (Fin n × M)) ((Unit × M) ⊕ (Fin n × M)) ℂ) -
          Matrix.fromBlocks 0 0 0
            (((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ 1)) *
        (z • 1 - Matrix.fromBlocks 0 0 0
            (((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ 1)) +
        ((α : ℂ) * z) • (Pᵀ * HC * P) =
      Matrix.fromBlocks (z • (1 : Matrix (Unit × M) (Unit × M) ℂ)) 0 0 1 *
        reducedSystemDetMatrix W A H B (α : ℂ) z := by
    have hP_blocks : Pᵀ * HC * P = Matrix.fromBlocks
        (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal *
          ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ 1))
        (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1))
        (((B.map Complex.ofReal)ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal *
          ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ 1))
        (((B.map Complex.ofReal)ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1)) := by
      ext (pa | pa) (pb | pb)
      · exact hPHC₁₁ pa pb
      · exact hPHC₁₂ pa pb
      · exact hPHC₂₁ pa pb
      · exact hPHC₂₂ pa pb
    rw [hP_blocks]
    have h1_blocks : (1 : Matrix ((Unit × M) ⊕ (Fin n × M)) ((Unit × M) ⊕ (Fin n × M)) ℂ) =
        Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
    rw [h1_blocks]
    dsimp only [reducedSystemDetMatrix]
    have hsm1 : ∀ (X₁₁ : Matrix (Unit × M) (Unit × M) ℂ) (X₁₂ : Matrix (Unit × M) (Fin n × M) ℂ)
        (X₂₁ : Matrix (Fin n × M) (Unit × M) ℂ) (X₂₂ : Matrix (Fin n × M) (Fin n × M) ℂ) (c : ℂ),
        c • Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ =
          Matrix.fromBlocks (c • X₁₁) (c • X₁₂) (c • X₂₁) (c • X₂₂) := fun _ _ _ _ _ ↦ by
      ext (p | p) (q | q) <;> simp
    have hsub1 : ∀ (X₁₁ Y₁₁ : Matrix (Unit × M) (Unit × M) ℂ)
        (X₁₂ Y₁₂ : Matrix (Unit × M) (Fin n × M) ℂ)
        (X₂₁ Y₂₁ : Matrix (Fin n × M) (Unit × M) ℂ)
        (X₂₂ Y₂₂ : Matrix (Fin n × M) (Fin n × M) ℂ),
        Matrix.fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ - Matrix.fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂ =
          Matrix.fromBlocks (X₁₁ - Y₁₁) (X₁₂ - Y₁₂) (X₂₁ - Y₂₁) (X₂₂ - Y₂₂) :=
      fun _ _ _ _ _ _ _ _ ↦ by ext (p | p) (q | q) <;> simp
    simp only [hsm1, hsub1, smul_zero, sub_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hfactor, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
    Matrix.det_one, mul_one, mul_one, Fintype.card_prod, Fintype.card_unit, one_mul]

/-- The reduced block matrix `(z I - Ared)(z I - Wred)` is invertible whenever `z.re ≥ 0`,
for strongly connected weight-balanced nonnegative `W, A`. -/
theorem reducedLaplacianProd_det_ne_zero [Nonempty V]
    {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced) (hW_conn : W.IsStronglyConnected)
    (hA_nn : A.IsNonnegWeightMatrix) (hA_bal : A.IsWeightBalanced) (hA_conn : A.IsStronglyConnected)
    {B : Matrix V (Fin (Fintype.card V - 1)) ℝ} (hB : Matrix.IsDisagreementBasis B)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ((z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
      (z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
        (1 : Matrix M M ℂ))).det ≠ 0 := by
  have hsingle : ∀ L : Matrix V V ℝ, L.IsNonnegWeightMatrix → L.IsWeightBalanced →
      L.IsStronglyConnected →
      (z • 1 - ((Bᵀ * negOutLaplacian L * B).map Complex.ofReal) ⊗ₖ
        (1 : Matrix M M ℂ)).det ≠ 0 := by
    intro L hL_nn hL_bal hL_conn hdet0
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨⟨idx₀, k₀⟩, hk₀⟩ := Function.ne_iff.mp hv_ne
    set w : Fin (Fintype.card V - 1) → ℂ := fun i ↦ v (i, k₀)
    have hw_ne : w ≠ 0 := fun h0 ↦ hk₀ (congrFun h0 idx₀)
    have hw_eq : (z • 1 - (Bᵀ * negOutLaplacian L * B).map Complex.ofReal) *ᵥ w = 0 := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_eq ⊢
      have hi := congrFun hv_eq (i, k₀)
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type] at hi ⊢
      have hcollapse : ∀ a : Fin (Fintype.card V - 1),
          (∑ b : M, (Bᵀ * negOutLaplacian L * B).map Complex.ofReal i a *
            (if k₀ = b then (1 : ℂ) else 0) * v (a, b)) =
            (Bᵀ * negOutLaplacian L * B).map Complex.ofReal i a * w a := fun a ↦ by
        rw [Finset.sum_eq_single k₀]
        · simp [w]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      simpa only [hcollapse] using hi
    have hdetL : (z • 1 - (Bᵀ * negOutLaplacian L * B).map Complex.ofReal).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_eq⟩
    exact (reducedNegOutLaplacian_eigenvalue_re_neg hL_nn hL_bal hL_conn hB hdetL).not_ge hz
  rw [Matrix.det_mul]
  exact mul_ne_zero (hsingle A hA_nn hA_bal hA_conn) (hsingle W hW_nn hW_bal hW_conn)

private noncomputable def reducedSystemDetPoly
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ)
    (B : Matrix V (Fin (Fintype.card V - 1)) ℝ) (α : ℝ) : ℂ[X] :=
  let n : ℕ := Fintype.card V - 1
  let Q1 : Matrix V Unit ℂ[X] :=
    (Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)).map C
  let Q2 : Matrix V (Fin n) ℂ[X] := (B.map Complex.ofReal).map C
  let HC : Matrix (V × M) (V × M) ℂ[X] := ((hessianBlockDiag H).map Complex.ofReal).map C
  let I_M : Matrix M M ℂ[X] := (1 : Matrix M M ℂ[X])
  let H11 : Matrix (Unit × M) (Unit × M) ℂ[X] := (Q1ᵀ ⊗ₖ I_M) * HC * (Q1 ⊗ₖ I_M)
  let H12 : Matrix (Unit × M) (Fin n × M) ℂ[X] := (Q1ᵀ ⊗ₖ I_M) * HC * (Q2 ⊗ₖ I_M)
  let H21 : Matrix (Fin n × M) (Unit × M) ℂ[X] := (Q2ᵀ ⊗ₖ I_M) * HC * (Q1 ⊗ₖ I_M)
  let H22 : Matrix (Fin n × M) (Fin n × M) ℂ[X] := (Q2ᵀ ⊗ₖ I_M) * HC * (Q2 ⊗ₖ I_M)
  let Wred : Matrix (Fin n × M) (Fin n × M) ℂ[X] :=
    (((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map C
  let Ared : Matrix (Fin n × M) (Fin n × M) ℂ[X] :=
    (((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map C
  (Matrix.fromBlocks
    ((X : ℂ[X]) • (1 : Matrix (Unit × M) (Unit × M) ℂ[X]) + C (α : ℂ) • H11)
    (C (α : ℂ) • H12)
    ((C (α : ℂ) * X) • H21)
    (((X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Ared) *
      ((X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) - Wred) +
      (C (α : ℂ) * X) • H22)).det

private lemma eval_reducedSystemDetPoly
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ)
    (B : Matrix V (Fin (Fintype.card V - 1)) ℝ) (α : ℝ) (z : ℂ) :
    (reducedSystemDetPoly W A H B α).eval z = (reducedSystemDetMatrix W A H B (α : ℂ) z).det := by
  dsimp only [reducedSystemDetPoly]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  let n : ℕ := Fintype.card V - 1
  set ev := Polynomial.evalRingHom z
  set Q1 : Matrix V Unit ℂ[X] :=
    (Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)).map C
  set Q2 : Matrix V (Fin n) ℂ[X] := (B.map Complex.ofReal).map C
  set HC : Matrix (V × M) (V × M) ℂ[X] := ((hessianBlockDiag H).map Complex.ofReal).map C
  set I_M : Matrix M M ℂ[X] := (1 : Matrix M M ℂ[X])
  have hmap_Q1 : (Q1 ⊗ₖ I_M).map ev =
      (Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
        (1 : Matrix M M ℂ) := by
    ext a b; simp [Q1, I_M, ev, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_Q1t : (Q1ᵀ ⊗ₖ I_M).map ev =
      (Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
        (1 : Matrix M M ℂ) := by
    ext a b; simp [Q1, I_M, ev, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_Q2 : (Q2 ⊗ₖ I_M).map ev = B.map Complex.ofReal ⊗ₖ (1 : Matrix M M ℂ) := by
    ext a b; simp [Q2, I_M, ev, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_Q2t : (Q2ᵀ ⊗ₖ I_M).map ev = (B.map Complex.ofReal)ᵀ ⊗ₖ (1 : Matrix M M ℂ) := by
    ext a b; simp [Q2, I_M, ev, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_HC : HC.map ev = (hessianBlockDiag H).map Complex.ofReal := by
    ext a b; simp [HC, ev]
  have hmap_smul_u : ∀ (c : ℂ[X]) (M₀ : Matrix (Unit × M) (Unit × M) ℂ[X]),
      (c • M₀).map ev = ev c • M₀.map ev := fun c M₀ ↦ by
    ext a b; simp [Matrix.smul_apply, smul_eq_mul]
  have hmap_smul_un : ∀ (c : ℂ[X]) (M₀ : Matrix (Unit × M) (Fin n × M) ℂ[X]),
      (c • M₀).map ev = ev c • M₀.map ev := fun c M₀ ↦ by
    ext a b; simp [Matrix.smul_apply, smul_eq_mul]
  have hmap_smul_nu : ∀ (c : ℂ[X]) (M₀ : Matrix (Fin n × M) (Unit × M) ℂ[X]),
      (c • M₀).map ev = ev c • M₀.map ev := fun c M₀ ↦ by
    ext a b; simp [Matrix.smul_apply, smul_eq_mul]
  have hmap_smul_n : ∀ (c : ℂ[X]) (M₀ : Matrix (Fin n × M) (Fin n × M) ℂ[X]),
      (c • M₀).map ev = ev c • M₀.map ev := fun c M₀ ↦ by
    ext a b; simp [Matrix.smul_apply, smul_eq_mul]
  have hmap_add_u : ∀ (M₁ M₂ : Matrix (Unit × M) (Unit × M) ℂ[X]),
      (M₁ + M₂).map ev = M₁.map ev + M₂.map ev := fun M₁ M₂ ↦ by
    ext a b; simp [Matrix.add_apply]
  have hmap_add_n : ∀ (M₁ M₂ : Matrix (Fin n × M) (Fin n × M) ℂ[X]),
      (M₁ + M₂).map ev = M₁.map ev + M₂.map ev := fun M₁ M₂ ↦ by
    ext a b; simp [Matrix.add_apply]
  have hmap_sub_n : ∀ (M₁ M₂ : Matrix (Fin n × M) (Fin n × M) ℂ[X]),
      (M₁ - M₂).map ev = M₁.map ev - M₂.map ev := fun M₁ M₂ ↦ by
    ext a b; simp [Matrix.sub_apply]
  have hmap_1u : (1 : Matrix (Unit × M) (Unit × M) ℂ[X]).map ev = 1 := by
    ext a b; simp [Matrix.one_apply, apply_ite]
  have hmap_1n : (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]).map ev = 1 := by
    ext a b; simp [Matrix.one_apply, apply_ite]
  have h11 : ((X : ℂ[X]) • (1 : Matrix (Unit × M) (Unit × M) ℂ[X]) +
      C (α : ℂ) • ((Q1ᵀ ⊗ₖ I_M) * HC * (Q1 ⊗ₖ I_M))).map ev =
      z • 1 + (α : ℂ) •
        (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal *
          ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ 1)) := by
    rw [hmap_add_u, hmap_smul_u, hmap_smul_u, hmap_1u, Matrix.map_mul, Matrix.map_mul,
      hmap_Q1t, hmap_HC, hmap_Q1]
    simp [ev]
  have h12 : (C (α : ℂ) • ((Q1ᵀ ⊗ₖ I_M) * HC * (Q2 ⊗ₖ I_M))).map ev =
      (α : ℂ) • (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ 1) *
        (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1)) := by
    rw [hmap_smul_un, Matrix.map_mul, Matrix.map_mul, hmap_Q1t, hmap_HC, hmap_Q2]
    simp [ev]
  have h21 : ((C (α : ℂ) * X) • ((Q2ᵀ ⊗ₖ I_M) * HC * (Q1 ⊗ₖ I_M))).map ev =
      ((α : ℂ) * z) • (((B.map Complex.ofReal)ᵀ ⊗ₖ 1) *
        (hessianBlockDiag H).map Complex.ofReal *
        ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ 1)) := by
    rw [hmap_smul_nu, Matrix.map_mul, Matrix.map_mul, hmap_Q2t, hmap_HC, hmap_Q1]
    simp [ev]
  have hWred : ((((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ
      (1 : Matrix M M ℂ)).map C).map ev =
      ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
    ext x y; simp [ev]
  have hAred : ((((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ
      (1 : Matrix M M ℂ)).map C).map ev =
      ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ) := by
    ext x y; simp [ev]
  have h22 : (((X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) -
        (((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map C) *
      ((X : ℂ[X]) • (1 : Matrix (Fin n × M) (Fin n × M) ℂ[X]) -
        (((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)).map C) +
      (C (α : ℂ) * X) • ((Q2ᵀ ⊗ₖ I_M) * HC * (Q2 ⊗ₖ I_M))).map ev =
      (z • 1 - ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
        (z • 1 - ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) +
        ((α : ℂ) * z) • (((B.map Complex.ofReal)ᵀ ⊗ₖ 1) *
          (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1)) := by
    rw [hmap_add_n, Matrix.map_mul, hmap_sub_n, hmap_sub_n, hmap_smul_n, hmap_smul_n, hmap_1n,
      hWred, hAred, Matrix.map_mul, Matrix.map_mul, hmap_Q2t, hmap_HC, hmap_Q2]
    simp [ev]
  rw [reducedSystemDetMatrix_def]
  ext (a | a) (b | b)
  · exact congrFun₂ h11 a b
  · exact congrFun₂ h12 a b
  · exact congrFun₂ h21 a b
  · exact congrFun₂ h22 a b

/-- **Algebraic multiplicity of `0` in `M(α)` is exact `card M` for every `α > 0`**:
under strongly connected weight-balanced `W, A` and positive definite local Hessians `H_i`,
the zero eigenvalue of `M(α)` has algebraic multiplicity `Fintype.card M`. -/
theorem systemMatrix_zero_rootMultiplicity_eq_card [Nonempty V]
    {W A : Matrix V V ℝ}
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced) (hW_conn : W.IsStronglyConnected)
    (hA_nn : A.IsNonnegWeightMatrix) (hA_bal : A.IsWeightBalanced) (hA_conn : A.IsStronglyConnected)
    {H : V → Matrix M M ℝ} (hH : ∀ i, (H i).PosDef)
    {α : ℝ} (hα : 0 < α) :
    ((systemMatrix W A H α).map Complex.ofReal).charpoly.rootMultiplicity 0 = Fintype.card M := by
  obtain ⟨B, hB⟩ := Matrix.exists_isDisagreementBasis (ι := V)
  set p : ℂ[X] := ((systemMatrix W A H α).map Complex.ofReal).charpoly
  have hQ0_ne : (reducedSystemDetMatrix W A H B (α : ℂ) 0).det ≠ 0 := by
    have h0_eq : reducedSystemDetMatrix W A H B (α : ℂ) 0 =
        Matrix.fromBlocks
          ((α : ℂ) • (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
              (1 : Matrix M M ℂ)) *
            (hessianBlockDiag H).map Complex.ofReal *
            ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
              (1 : Matrix M M ℂ))))
          ((α : ℂ) • (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
              (1 : Matrix M M ℂ)) *
            (hessianBlockDiag H).map Complex.ofReal * (B.map Complex.ofReal ⊗ₖ 1)))
          0
          (((0 : ℂ) • 1 -
              ((Bᵀ * negOutLaplacian A * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ)) *
            ((0 : ℂ) • 1 -
              ((Bᵀ * negOutLaplacian W * B).map Complex.ofReal) ⊗ₖ (1 : Matrix M M ℂ))) := by
      simp [reducedSystemDetMatrix_def]
    rw [h0_eq, Matrix.det_fromBlocks_zero₂₁]
    have hdet22 := reducedLaplacianProd_det_ne_zero (M := M) hW_nn hW_bal hW_conn
      hA_nn hA_bal hA_conn hB (z := (0 : ℂ)) (by simp)
    have hdet11 : ((α : ℂ) •
        (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
            (1 : Matrix M M ℂ)) *
          (hessianBlockDiag H).map Complex.ofReal *
          ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
            (1 : Matrix M M ℂ)))).det ≠ 0 := by
      let he : Unit × M ≃ M := Equiv.punitProd M
      have hhe : ∀ x : Unit × M, he x = x.2 := fun _ ↦ rfl
      have hsmul : ((α : ℂ) •
          (((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ))ᵀ ⊗ₖ
              (1 : Matrix M M ℂ)) *
            (hessianBlockDiag H).map Complex.ofReal *
            ((Matrix.of fun i (_ : Unit) ↦ (Matrix.consensusUnitVec V i : ℂ)) ⊗ₖ
              (1 : Matrix M M ℂ)))) =
          (α : ℂ) • ((((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal).submatrix
            he he) := by
        ext p q
        simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.map_apply, smul_eq_mul, hhe]
        rw [reducedSystemDetMatrix_H11_eq H p q, Matrix.smul_apply, smul_eq_mul]
      rw [hsmul, Matrix.det_smul, Matrix.det_submatrix_equiv_self he]
      have hα_pow : (α : ℂ) ^ Fintype.card (Unit × M) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα.ne')
      have hHbar_ne : (((Fintype.card V : ℝ)⁻¹ • ∑ i : V, H i).map Complex.ofReal).det ≠ 0 := by
        intro h0
        have hlt := re_neg_of_det_add_posDef_eq_zero (avgHessian_posDef hH)
          (z := 0) (by simpa using h0)
        simp at hlt
      exact mul_ne_zero hα_pow hHbar_ne
    exact mul_ne_zero hdet11 hdet22
  set Rpoly : ℂ[X] := reducedSystemDetPoly W A H B α
  have hp_eq : p = X ^ Fintype.card M * Rpoly := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_reducedSystemDetPoly]
    exact eval_charpoly_systemMatrix_eq_pow_mul_det_reduced hW_bal hA_bal H hB α z
  have hR0 : Rpoly.eval 0 ≠ 0 := by rw [eval_reducedSystemDetPoly]; exact hQ0_ne
  rw [hp_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (fun h0 ↦ hR0 (by simp [h0])))]
  have hrmX : (X ^ Fintype.card M : ℂ[X]).rootMultiplicity 0 = Fintype.card M := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (n := Fintype.card M) (a := (0 : ℂ))
  have hrmR : Rpoly.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero hR0
  rw [hrmX, hrmR, add_zero]

end ConsensusDisagreementReduction

end Papers.arxiv_2311_07939
