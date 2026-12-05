module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Gao, Yunfei Qu, Chunfeng Cui, Deren
   Han, "Improving the generalization via coupled tensor norm regularization", arXiv:2302.11780
   (v1), https://arxiv.org/abs/2302.11780v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2302_11780.CoupledNorm
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt
import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# SPD Square-Root Calculus and Full-Row-Rank Smoothness of Concatenation Nuclear Norm

This module establishes positive-definite matrix square-root calculus, Löwner–Heinz square-root
and inverse square-root monotonicity, regularized Gram spectral bounds, and the exact full-row-rank
smoothness characterization of the horizontal matrix concatenation nuclear-norm function
`concatNuclearFun` from Section 3 of Ying Gao, Yunfei Qu, Chunfeng Cui, and Deren Han,
*"Improving the generalization via coupled tensor norm regularization"*, `arXiv:2302.11780v1`.
All declarations in this module are proved in Lean with standard Lean axioms.

## Main declarations

- **SPD square-root calculus and Löwner–Heinz monotonicity**:
  `nuclearNorm_eq_trace_psdSqrt_mul_transpose`, `posDef_mul_transpose_of_rank_eq`,
  `posDef_inv_le_inv`, `posDef_le_of_sq_le_sq`, `posDef_inv_cfcSqrt_le_inv_cfcSqrt`,
  `contDiffOn_psdSqrt_frob`, `hasFDerivAt_trace_cfcSqrt_selfAdjoint`,
  `transpose_mul_inv_cfcSqrt_add_mul_le`.
- **Full-row-rank `C^∞` smoothness and exact concatenation differentiability**:
  `fromCols_mul_transpose`, `contDiff_mul_transpose_frob`, `contDiff_concatNuclearFun_of_rank_eq`,
  `hasGradientAt_concatNuclearFun_of_rank_eq`, `differentiable_concatNuclearFun_iff`,
  `contDiff_concatNuclearFun_iff`, `erratum_thm31_counterexample`.

## Source correspondence

- **Section 3, Theorem 3.1**:
  `contDiff_concatNuclearFun_of_rank_eq`, `hasGradientAt_concatNuclearFun_of_rank_eq`,
  `differentiable_concatNuclearFun_iff`, `contDiff_concatNuclearFun_iff`,
  `erratum_thm31_counterexample`.
- **Subsection 3.1, Lemma 3.1 spectral & Löwner prerequisites**:
  `posDef_inv_cfcSqrt_le_inv_cfcSqrt`, `transpose_mul_inv_cfcSqrt_add_mul_le`.

## Formalization Notes

- **Section 3, Theorem 3.1 (`arXiv:2302.11780v1`, `Manuscript.tex`, line 386)**:
  Theorem 3.1 asserts unconditionally that the concatenation nuclear-norm function
  $g(\xi) = \|X, \xi\|_*$ is nonsmooth in $\xi$. When $X \in \mathbb{R}^{n \times m}$ has full
  row rank ($\mathrm{rank}(X) = n$), $X X^\top$ is strictly positive definite, so
  $g(\xi) = \mathrm{tr}\bigl((X X^\top + \xi \xi^\top)^{1/2}\bigr)$ is globally $C^\infty$
  (`contDiff_concatNuclearFun_of_rank_eq`), yielding the exact characterization
  `differentiable_concatNuclearFun_iff` and the $2 \times 3$ counterexample
  `erratum_thm31_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11780

open Filter Matrix Set Topology
open scoped MatrixOrder ContDiff InnerProductSpace

/-! ### 1. SPD Square-Root Calculus and Löwner–Heinz Monotonicity -/

section MatrixSqrtCalculus

noncomputable section

variable {n m c : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- Positive-semidefinite square root `CFC.sqrt` on real `n × n` matrices without requiring a
decidable equality hypothesis on `n`. -/
def psdSqrt (P : Matrix n n ℝ) : Matrix n n ℝ :=
  let _ : DecidableEq n := Classical.decEq n
  CFC.sqrt P

/-- Definitional expansion of `psdSqrt`. -/
theorem psdSqrt_def (P : Matrix n n ℝ) :
    psdSqrt P = (let _ : DecidableEq n := Classical.decEq n; CFC.sqrt P) := rfl

/-- Square-root characterization `psdSqrt P * psdSqrt P = P` for positive-semidefinite `P`. -/
theorem psdSqrt_mul_self {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    psdSqrt P * psdSqrt P = P := by
  classical
  have heq : psdSqrt P = CFC.sqrt P := by unfold psdSqrt; congr!
  rw [heq]
  exact CFC.sqrt_mul_sqrt_self P hP.nonneg

/-- Nonnegativity `(psdSqrt P).PosSemidef` for every `P : Matrix n n ℝ`. -/
theorem posSemidef_psdSqrt (P : Matrix n n ℝ) :
    (psdSqrt P).PosSemidef := by
  classical
  have heq : psdSqrt P = CFC.sqrt P := by unfold psdSqrt; congr!
  rw [heq]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)

/-- For any real matrix `A`, `Matrix.nuclearNorm A = (psdSqrt (A * Aᵀ)).trace`. -/
theorem nuclearNorm_eq_trace_psdSqrt_mul_transpose (A : Matrix n m ℝ) :
    Matrix.nuclearNorm A = (psdSqrt (A * Aᵀ)).trace := by
  classical
  have heq : psdSqrt (A * Aᵀ) = CFC.sqrt (A * Aᵀ) := by unfold psdSqrt; congr!
  rw [heq]
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos A
  have hAAt : A * Aᵀ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
    conv_lhs => rw [hSVD]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc (U * Matrix.diagonal σ * Vᵀ) * (V * (Matrix.diagonal σ * Uᵀ))
        = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by
          rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i; simp only [Matrix.diagonal_apply]
          split_ifs <;> [ring; rfl]
  have hS : CFC.sqrt (A * Aᵀ) = U * Matrix.diagonal σ * Uᵀ := by
    apply CFC.sqrt_unique
    · rw [hAAt]
      calc (U * Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Uᵀ)
          = U * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp only [Matrix.diagonal_apply]
            split_ifs <;> [ring; rfl]
    · rw [Matrix.nonneg_iff_posSemidef]
      have hsq : U * Matrix.diagonal σ * Uᵀ =
          (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i))) *
          (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        have hd : Matrix.diagonal σ =
            Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) *
              Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          exact (Real.mul_self_sqrt (hσ i).le).symm
        rw [hd]; simp only [Matrix.mul_assoc]
      rw [hsq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose _
  rw [hS, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  conv_lhs => rw [hSVD]
  exact Matrix.nuclearNorm_of_svd hU hV (fun i ↦ (hσ i).le)

omit [DecidableEq m] in
/-- A matrix `X : Matrix n m ℝ` of full row rank `X.rank = Fintype.card n` satisfies
`(X * Xᵀ).PosDef`. -/
theorem posDef_mul_transpose_of_rank_eq {X : Matrix n m ℝ} (hrank : X.rank = Fintype.card n) :
    (X * Xᵀ).PosDef := by
  have hpsd : (X * Xᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose X
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have hdot : star x ⬝ᵥ (X * Xᵀ) *ᵥ x = (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hdot]
  have hnn : 0 ≤ (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ hx ?_
  have hXtx : Xᵀ *ᵥ x = 0 := by
    ext j
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg ((Xᵀ *ᵥ x) i))).mp
      h0.symm j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hsq
  have hsurj : Function.Surjective X.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    change X.rank = Module.finrank ℝ (n → ℝ)
    rw [hrank, Module.finrank_pi_fintype]
    simp
  obtain ⟨y, hy⟩ := hsurj x
  have hnorm : x ⬝ᵥ x = 0 := by
    calc x ⬝ᵥ x = x ⬝ᵥ (X *ᵥ y) := by rw [← Matrix.mulVecLin_apply, hy]
      _ = (Xᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = 0 := by rw [hXtx, zero_dotProduct]
  ext i
  have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).mp
    hnorm i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hsq

/-- Positive-definite Loewner inversion antitonicity: `A.PosDef → A ≤ B → B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_le_inv [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  let SB := CFC.sqrt B
  let SA := CFC.sqrt A
  have hSB_pd : SB.PosDef := by
    have hpsd : SB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) ▸ hB.isUnit)).1
  have hSA_pd : SA.PosDef := by
    have hpsd : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg) ▸ hA.isUnit)).1
  have hSB_symm : SBᵀ = SB := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSB_pd.isHermitian.eq
  have hSA_symm : SAᵀ = SA := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSA_pd.isHermitian.eq
  have hconj1 : 0 ≤ 1 - SB⁻¹ * A * SB⁻¹ := by
    have hle : SB⁻¹ * A * SB⁻¹ ≤ SB⁻¹ * B * SB⁻¹ := by
      rw [Matrix.le_iff] at hab ⊢
      have hsub : SB⁻¹ * B * SB⁻¹ - SB⁻¹ * A * SB⁻¹ = (SB⁻¹)ᴴ * (B - A) * SB⁻¹ := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSB_symm]
        simp only [Matrix.sub_mul, Matrix.mul_sub]
      exact hsub ▸ hab.conjTranspose_mul_mul_same SB⁻¹
    have h1 : SB⁻¹ * B * SB⁻¹ = 1 := by
      have hsq : B = SB * SB := (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg).symm
      rw [hsq, ← Matrix.mul_assoc SB⁻¹ SB SB,
        Matrix.nonsing_inv_mul _ hSB_pd.det_pos.ne'.isUnit, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hSB_pd.det_pos.ne'.isUnit]
    rw [Matrix.le_iff, sub_zero]; exact Matrix.le_iff.mp (h1 ▸ hle)
  have hnorm_le : ∀ v : n → ℝ, ((SA * SB⁻¹) *ᵥ v) ⬝ᵥ ((SA * SB⁻¹) *ᵥ v) ≤ v ⬝ᵥ v := fun v ↦ by
    have hquad : ((SA * SB⁻¹) *ᵥ v) ⬝ᵥ ((SA * SB⁻¹) *ᵥ v) = v ⬝ᵥ (SB⁻¹ * A * SB⁻¹) *ᵥ v := by
      have hsqA : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
      have hinv_symm : SB⁻¹ᵀ = SB⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSB_symm]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hSA_symm, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hinv_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsqA, dotProduct_comm]
    rw [hquad]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hconj1)).2 v
    rw [star_trivial, sub_zero, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hpsd
    linarith
  have hnorm_t : ∀ w : n → ℝ, ((SA * SB⁻¹)ᵀ *ᵥ w) ⬝ᵥ ((SA * SB⁻¹)ᵀ *ᵥ w) ≤ w ⬝ᵥ w := by
    have hop1 : ‖SA * SB⁻¹‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖(SA * SB⁻¹).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
      have h1 : ‖(SA * SB⁻¹).toEuclideanLin x‖ ^ 2 =
          ((SA * SB⁻¹) *ᵥ x.ofLp) ⬝ᵥ ((SA * SB⁻¹) *ᵥ x.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, dotProduct, sq]
        exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
      have h2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, dotProduct, sq]
        exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
      rw [h1, h2]; exact hnorm_le x.ofLp
    have hop2 : ‖(SA * SB⁻¹)ᵀ‖ ≤ 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (SA * SB⁻¹)).trans_le hop1
    intro w
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 w
    have hle : ‖(SA * SB⁻¹)ᵀ.toEuclideanLin x‖ ≤ ‖(SA * SB⁻¹)ᵀ‖ * ‖x‖ :=
      (SA * SB⁻¹)ᵀ.l2_opNorm_mulVec x
    have hx : ‖x‖ ^ 2 = w ⬝ᵥ w := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [x, Real.norm_eq_abs, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
    have hmx : ‖(SA * SB⁻¹)ᵀ.toEuclideanLin x‖ ^ 2 =
        ((SA * SB⁻¹)ᵀ *ᵥ w) ⬝ᵥ ((SA * SB⁻¹)ᵀ *ᵥ w) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, x, Real.norm_eq_abs, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
    rw [← hmx, ← hx]
    have hle' : ‖(SA * SB⁻¹)ᵀ.toEuclideanLin x‖ ≤ 1 * ‖x‖ :=
      hle.trans (mul_le_mul_of_nonneg_right hop2 (norm_nonneg x))
    rw [one_mul] at hle'
    exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
  have hconj2 : SA * B⁻¹ * SA ≤ 1 := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hSA_symm,
        transpose_nonsing_inv]
      have hBt : Bᵀ = B := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
      rw [hBt, Matrix.mul_assoc]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
      have hquad2 : ((SA * SB⁻¹)ᵀ *ᵥ w) ⬝ᵥ ((SA * SB⁻¹)ᵀ *ᵥ w) =
          w ⬝ᵥ (SA * B⁻¹ * SA) *ᵥ w := by
        have htr : (SA * SB⁻¹)ᵀ = SB⁻¹ * SA := by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSB_symm, hSA_symm]
        have hbinv : SB⁻¹ * SB⁻¹ = B⁻¹ := by
          have hsq : B = SB * SB := (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg).symm
          rw [hsq, Matrix.mul_inv_rev]
        have hinv_symm : SB⁻¹ᵀ = SB⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSB_symm]
        rw [htr, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hinv_symm, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hSA_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hbinv, dotProduct_comm]
      exact hquad2 ▸ hnorm_t w
  rw [Matrix.le_iff] at hconj2 ⊢
  have hsub : A⁻¹ - B⁻¹ = (SA⁻¹)ᴴ * (1 - SA * B⁻¹ * SA) * SA⁻¹ := by
    have hainv : SA⁻¹ * SA⁻¹ = A⁻¹ := by
      have hsq : A = SA * SA := (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg).symm
      rw [hsq, Matrix.mul_inv_rev]
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSA_symm]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hainv]
    have hmid : SA⁻¹ * (SA * B⁻¹ * SA) * SA⁻¹ = B⁻¹ := by
      calc SA⁻¹ * (SA * B⁻¹ * SA) * SA⁻¹
          = (SA⁻¹ * SA) * B⁻¹ * (SA * SA⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hSA_pd.det_pos.ne'.isUnit, Matrix.one_mul,
              Matrix.mul_nonsing_inv _ hSA_pd.det_pos.ne'.isUnit, Matrix.mul_one]
    rw [hmid]
  exact hsub ▸ hconj2.conjTranspose_mul_mul_same SA⁻¹

/-- Löwner–Heinz square-root monotonicity on positive definite matrices:
`X.PosDef → Y.PosDef → X * X ≤ Y * Y → X ≤ Y`. -/
theorem posDef_le_of_sq_le_sq {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hsq : X * X ≤ Y * Y) : X ≤ Y := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let SY := CFC.sqrt Y
  have hSY_pd : SY.PosDef := by
    have hpsd : SY.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg) ▸ hY.isUnit)).1
  have hSY_symm : SYᵀ = SY := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hSY_pd.isHermitian.eq
  have hX_symm : Xᵀ = X := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have hY_symm : Yᵀ = Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hY.isHermitian.eq
  have hnorm_op : ‖X * Y⁻¹‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(X * Y⁻¹).toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2
    have h1 : ‖(X * Y⁻¹).toEuclideanLin u‖ ^ 2 =
        ((X * Y⁻¹) *ᵥ u.ofLp) ⬝ᵥ ((X * Y⁻¹) *ᵥ u.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
    have h2 : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self _
    rw [h1, h2]
    let v : n → ℝ := Y⁻¹ *ᵥ u.ofLp
    have hXv : ((X * Y⁻¹) *ᵥ u.ofLp) ⬝ᵥ ((X * Y⁻¹) *ᵥ u.ofLp) = v ⬝ᵥ (X * X) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hX_symm, Matrix.mulVec_mulVec, dotProduct_comm]
    have hYv : u.ofLp ⬝ᵥ u.ofLp = v ⬝ᵥ (Y * Y) *ᵥ v := by
      have hu : u.ofLp = Y *ᵥ v := by
        dsimp [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY.det_pos.ne'.isUnit, Matrix.one_mulVec]
      conv_lhs => rw [hu]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hY_symm, Matrix.mulVec_mulVec,
        dotProduct_comm]
    rw [hXv, hYv]
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hsq)).2 v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hpsd
    linarith
  let S : Matrix n n ℝ := SY⁻¹ * X * SY⁻¹
  have hS_herm : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSY_symm, hX_symm,
      Matrix.mul_assoc]
  have heig_le : ∀ i : n, hS_herm.eigenvalues i ≤ 1 := fun i ↦ by
    let v : n → ℝ := (hS_herm.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv1 := hS_herm.eigenvectorBasis.orthonormal.norm_eq_one i
      have hnv : ‖hS_herm.eigenvectorBasis i‖ = 0 := by
        rw [EuclideanSpace.norm_eq]; simp only [v] at h0; simp [h0]
      linarith
    have hv_eig : S *ᵥ v = hS_herm.eigenvalues i • v := hS_herm.mulVec_eigenvectorBasis i
    let w : n → ℝ := SY *ᵥ v
    have hw_ne : w ≠ 0 := fun hw ↦ hv_ne <| by
      have h := congrArg (SY⁻¹ *ᵥ ·) hw
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hSY_pd.det_pos.ne'.isUnit, Matrix.one_mulVec] at h
      exact h
    have hYinv_SY : Y⁻¹ * SY = SY⁻¹ := by
      have hsqY : Y = SY * SY := (CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg).symm
      rw [hsqY, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hSY_pd.det_pos.ne'.isUnit, Matrix.mul_one]
    have hXY_w : (X * Y⁻¹) *ᵥ w = hS_herm.eigenvalues i • w := by
      calc (X * Y⁻¹) *ᵥ (SY *ᵥ v) = (X * (Y⁻¹ * SY)) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (X * SY⁻¹) *ᵥ v := by rw [hYinv_SY]
        _ = (SY * (SY⁻¹ * X * SY⁻¹)) *ᵥ v := by
            congr 1
            rw [← Matrix.mul_assoc SY (SY⁻¹ * X), ← Matrix.mul_assoc SY SY⁻¹,
              Matrix.mul_nonsing_inv _ hSY_pd.det_pos.ne'.isUnit, Matrix.one_mul]
        _ = SY *ᵥ (S *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        _ = SY *ᵥ (hS_herm.eigenvalues i • v) := by rw [hv_eig]
        _ = hS_herm.eigenvalues i • w := by rw [Matrix.mulVec_smul]
    let wE : EuclideanSpace ℝ n := WithLp.toLp 2 w
    have hwE_ne : wE ≠ 0 := fun h ↦ hw_ne (congrArg WithLp.ofLp h)
    have hwE_pos : 0 < ‖wE‖ := norm_pos_iff.mpr hwE_ne
    have hact : ‖(X * Y⁻¹).toEuclideanLin wE‖ = |hS_herm.eigenvalues i| * ‖wE‖ := by
      have heq : (X * Y⁻¹).toEuclideanLin wE = hS_herm.eigenvalues i • wE := by
        ext k; exact congrFun hXY_w k
      rw [heq, norm_smul, Real.norm_eq_abs]
    have hbound : ‖(X * Y⁻¹).toEuclideanLin wE‖ ≤ ‖X * Y⁻¹‖ * ‖wE‖ :=
      (X * Y⁻¹).l2_opNorm_mulVec wE
    rw [hact] at hbound
    have hle1 : |hS_herm.eigenvalues i| * ‖wE‖ ≤ 1 * ‖wE‖ :=
      hbound.trans (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg wE))
    have habs : |hS_herm.eigenvalues i| ≤ 1 :=
      (mul_le_mul_iff_left₀ hwE_pos).mp (by simpa only [mul_comm] using hle1)
    exact (le_abs_self _).trans habs
  have h1S : 0 ≤ 1 - S := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hsp : 1 - S = cfc (fun t : ℝ ↦ 1 - t) S := by
      rw [cfc_sub (fun _ : ℝ ↦ 1) (fun t : ℝ ↦ t) S continuousOn_const continuousOn_id,
        cfc_const 1 S hS_herm.isSelfAdjoint, cfc_id' ℝ S hS_herm.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one, one_smul]
    rw [hsp, hS_herm.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag : (Matrix.diagonal (fun i : n ↦ (1 - hS_herm.eigenvalues i : ℝ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      simpa using sub_nonneg.mpr (heig_le i)
    exact hdiag.mul_mul_conjTranspose_same (hS_herm.eigenvectorUnitary : Matrix n n ℝ)
  rw [Matrix.le_iff]
  have hsub : Y - X = SYᴴ * (1 - S) * SY := by
    have hsqY : SY * SY = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
    rw [conjTranspose_eq_transpose_of_trivial, hSY_symm]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hsqY, S]
    rw [← Matrix.mul_assoc SY (SY⁻¹ * X), ← Matrix.mul_assoc SY SY⁻¹,
      Matrix.mul_nonsing_inv _ hSY_pd.det_pos.ne'.isUnit, Matrix.one_mul,
      Matrix.mul_assoc X SY⁻¹ SY, Matrix.nonsing_inv_mul _ hSY_pd.det_pos.ne'.isUnit,
      Matrix.mul_one]
  exact hsub ▸ (Matrix.nonneg_iff_posSemidef.mp h1S).conjTranspose_mul_mul_same SY

/-- Inverse square-root Loewner antitonicity: `A.PosDef → A ≤ B → (CFC.sqrt B)⁻¹ ≤ (CFC.sqrt A)⁻¹`.
-/
theorem posDef_inv_cfcSqrt_le_inv_cfcSqrt [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hab : A ≤ B) : (CFC.sqrt B)⁻¹ ≤ (CFC.sqrt A)⁻¹ := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  have hSA_pd : (CFC.sqrt A).PosDef := by
    have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg) ▸ hA.isUnit)).1
  have hSB_pd : (CFC.sqrt B).PosDef := by
    have hpsd : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg) ▸ hB.isUnit)).1
  have hsqA : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
    have h : A = CFC.sqrt A * CFC.sqrt A := (CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg).symm
    conv_rhs => rw [h]
    rw [Matrix.mul_inv_rev]
  have hsqB : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
    have h : B = CFC.sqrt B * CFC.sqrt B := (CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg).symm
    conv_rhs => rw [h]
    rw [Matrix.mul_inv_rev]
  refine posDef_le_of_sq_le_sq hSB_pd.inv hSA_pd.inv ?_
  rw [hsqA, hsqB]
  exact posDef_inv_le_inv hA hab

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `psdSqrt` on `{P : Matrix n n ℝ | P.PosDef}` under the
Frobenius norm. -/
theorem contDiffOn_psdSqrt_frob :
    open scoped Matrix.Norms.Frobenius in
    ContDiffOn ℝ (⊤ : ℕ∞) (psdSqrt : Matrix n n ℝ → Matrix n n ℝ) {P | P.PosDef} := by
  classical
  have heq : (psdSqrt : Matrix n n ℝ → Matrix n n ℝ) = CFC.sqrt :=
    funext fun P ↦ by unfold psdSqrt; congr!
  rw [heq]
  have hsqrt :
      open scoped Matrix.Norms.L2Operator in
      ContDiffOn ℝ (⊤ : ℕ∞) (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ) {P | P.PosDef} :=
    Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ)
  let N_l2 : NormedAddCommGroup (Matrix n n ℝ) := Matrix.instL2OpNormedAddCommGroup
  let S_l2 : @NormedSpace ℝ (Matrix n n ℝ) _ N_l2.toSeminormedAddCommGroup :=
    Matrix.instL2OpNormedSpace
  let N_frob : NormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let S_frob : @NormedSpace ℝ (Matrix n n ℝ) _ N_frob.toSeminormedAddCommGroup :=
    Matrix.frobeniusNormedSpace
  let L₁ : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, cont := continuous_id }
  have hL₁ := @ContinuousLinearMap.contDiff ℝ (Matrix n n ℝ) (Matrix n n ℝ) _
    N_frob S_frob N_l2 S_l2 (⊤ : ℕ∞) L₁
  have hL₂ := @ContinuousLinearMap.contDiff ℝ (Matrix n n ℝ) (Matrix n n ℝ) _
    N_l2 S_l2 N_frob S_frob (⊤ : ℕ∞) L₁
  have hL₁_on := @ContDiff.contDiffOn ℝ _ (Matrix n n ℝ) N_frob S_frob (Matrix n n ℝ) N_l2 S_l2
    {P : Matrix n n ℝ | P.PosDef} L₁ (⊤ : ℕ∞) hL₁
  have h1 := @ContDiffOn.comp ℝ (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ) _
    N_frob S_frob N_l2 S_l2 N_l2 S_l2 (⊤ : ℕ∞) {P | P.PosDef} {P | P.PosDef}
    CFC.sqrt L₁ hsqrt hL₁_on (fun _ h ↦ h)
  exact @ContDiff.comp_contDiffOn ℝ (Matrix n n ℝ) (Matrix n n ℝ) (Matrix n n ℝ) _
    N_frob S_frob N_l2 S_l2 N_frob S_frob (⊤ : ℕ∞) {P | P.PosDef}
    L₁ (CFC.sqrt ∘ L₁) hL₂ h1

/-- Exact Fréchet derivative of `P ↦ (CFC.sqrt P).trace` on `selfAdjoint (Matrix n n ℝ)` at any
positive definite `P₀`: `H ↦ (1 / 2) * ((CFC.sqrt P₀)⁻¹ * H).trace`. -/
theorem hasFDerivAt_trace_cfcSqrt_selfAdjoint [DecidableEq n] (P₀ : selfAdjoint (Matrix n n ℝ))
    (hP₀ : (P₀ : Matrix n n ℝ).PosDef) :
    HasFDerivAt (fun P : selfAdjoint (Matrix n n ℝ) ↦ (CFC.sqrt (P : Matrix n n ℝ)).trace)
      ({ toFun := fun H ↦
           (1 / 2 : ℝ) * ((CFC.sqrt (P₀ : Matrix n n ℝ))⁻¹ * (H : Matrix n n ℝ)).trace
         map_add' := fun H₁ H₂ ↦ by simp [mul_add, trace_add]
         map_smul' := fun r H ↦ by
           have : ((r • H : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
               r • (H : Matrix n n ℝ) := rfl
           simp [this]; ring
         cont := by unfold Matrix.trace; fun_prop } : selfAdjoint (Matrix n n ℝ) →L[ℝ] ℝ) P₀ := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let valCLM : selfAdjoint (Matrix n n ℝ) →L[ℝ] Matrix n n ℝ :=
    (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtypeL
  have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun P : selfAdjoint (Matrix n n ℝ) ↦ CFC.sqrt (P : Matrix n n ℝ))
      {P : selfAdjoint (Matrix n n ℝ) | (P : Matrix n n ℝ).PosDef} :=
    (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ)).comp valCLM.contDiff.contDiffOn fun _ h ↦ h
  have hopen : IsOpen {P : selfAdjoint (Matrix n n ℝ) | (P : Matrix n n ℝ).PosDef} :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hdiff : DifferentiableAt ℝ
      (fun P : selfAdjoint (Matrix n n ℝ) ↦ CFC.sqrt (P : Matrix n n ℝ)) P₀ :=
    (hcd_on.contDiffAt (hopen.mem_nhds hP₀)).differentiableAt (by decide)
  let L := fderiv ℝ (fun P : selfAdjoint (Matrix n n ℝ) ↦ CFC.sqrt (P : Matrix n n ℝ)) P₀
  let S₀ : Matrix n n ℝ := CFC.sqrt (P₀ : Matrix n n ℝ)
  let mulBil : Matrix n n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix n n ℝ)
  have hev : (fun P : selfAdjoint (Matrix n n ℝ) ↦
        CFC.sqrt (P : Matrix n n ℝ) * CFC.sqrt (P : Matrix n n ℝ)) =ᶠ[nhds P₀]
      valCLM := by
    filter_upwards [hopen.mem_nhds hP₀] with P hP
    exact CFC.sqrt_mul_sqrt_self (P : Matrix n n ℝ) hP.posSemidef.nonneg
  have hL_eq : ((mulBil S₀).comp L + (mulBil.flip S₀).comp L) = valCLM :=
    ((hdiff.hasFDerivAt.mul' hdiff.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
      valCLM.hasFDerivAt
  have hS₀_posDef : S₀.PosDef := by
    have hpsd : S₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self (P₀ : Matrix n n ℝ)
      hP₀.posSemidef.nonneg) ▸ hP₀.isUnit)).1
  have hS₀_det : IsUnit S₀.det := hS₀_posDef.det_pos.ne'.isUnit
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := Matrix.trace, map_add' := trace_add,
      map_smul' := fun r M ↦ by simp [trace_smul],
      cont := by unfold Matrix.trace; fun_prop }
  refine (trCLM.hasFDerivAt.comp P₀ hdiff.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hlyap : S₀ * L H + L H * S₀ = (H : Matrix n n ℝ) := by
    change ((mulBil S₀).comp L + (mulBil.flip S₀).comp L) H = valCLM H; rw [hL_eq]
  have hmul : S₀⁻¹ * (S₀ * L H + L H * S₀) = S₀⁻¹ * (H : Matrix n n ℝ) := by rw [hlyap]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS₀_det, Matrix.one_mul]
    at hmul
  have htr_eq := congrArg Matrix.trace hmul
  rw [trace_add, ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_nonsing_inv _ hS₀_det,
    Matrix.one_mul] at htr_eq
  change (L H).trace = (1 / 2 : ℝ) * (S₀⁻¹ * (H : Matrix n n ℝ)).trace
  linarith

/-- Spectral Loewner bound for the regularized Gram square-root inverse: for any `X : Matrix n m ℝ`
and `ε > 0`, `Xᵀ * (CFC.sqrt (ε • 1 + X * Xᵀ))⁻¹ * X ≤ ‖X‖₂ • 1`. -/
theorem transpose_mul_inv_cfcSqrt_add_mul_le [DecidableEq n] (X : Matrix n m ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    open scoped Matrix.Norms.L2Operator in
    Xᵀ * (CFC.sqrt (ε • (1 : Matrix n n ℝ) + X * Xᵀ))⁻¹ * X ≤ ‖X‖ • (1 : Matrix m m ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let A : Matrix n n ℝ := ε • (1 : Matrix n n ℝ) + X * Xᵀ
  have hA_pd : A.PosDef := by
    have h1 : (ε • (1 : Matrix n n ℝ)).PosDef := Matrix.PosDef.one.smul hε
    have h2 : (X * Xᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_self_mul_conjTranspose X
    exact h1.add_posSemidef h2
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_compactSVD_pos X
  let B : Matrix (Fin X.rank) (Fin X.rank) ℝ := Matrix.diagonal (fun k ↦ ε + σ k ^ 2)
  have hB_herm : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hAB : A * U = U * B := by
    have hXXt : X * Xᵀ = U * Matrix.diagonal (fun k ↦ σ k ^ 2) * Uᵀ := by
      conv_lhs => rw [hSVD]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc (U * Matrix.diagonal σ * Vᵀ) * (V * (Matrix.diagonal σ * Uᵀ))
          = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ σ k ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext k; simp only [Matrix.diagonal_apply]
            split_ifs <;> [ring; rfl]
    dsimp [A, B]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hXXt,
      Matrix.mul_assoc (U * Matrix.diagonal (fun k ↦ σ k ^ 2)) Uᵀ U, hU, Matrix.mul_one]
    ext i k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  have hcfc_A : (CFC.sqrt A)⁻¹ = cfc f A := by
    apply Matrix.inv_eq_right_inv
    rw [CFC.sqrt_eq_real_sqrt A hA_pd.posSemidef.nonneg, cfcₙ_eq_cfc,
      ← cfc_mul Real.sqrt f A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
    have h1 : cfc (fun t ↦ Real.sqrt t * f t) A = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
      refine cfc_congr fun t ht ↦ ?_
      have ht_pos : 0 < t := hA_pd.isStrictlyPositive.spectrum_pos ht
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
    rw [h1, cfc_const 1 A hA_pd.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      one_smul]
  have hcfc_B : cfc f B = Matrix.diagonal (fun k ↦ (Real.sqrt (ε + σ k ^ 2))⁻¹) := by
    have hB_pd : B.PosDef := by rw [Matrix.posDef_diagonal_iff]; intro k; positivity
    have hcfc_sq : CFC.sqrt B = Matrix.diagonal (fun k ↦ Real.sqrt (ε + σ k ^ 2)) := by
      apply CFC.sqrt_unique
      · rw [Matrix.diagonal_mul_diagonal]; ext i j
        simp only [B, Matrix.diagonal_apply]
        split_ifs with h
        · rw [Real.mul_self_sqrt (by positivity)]
        · rfl
      · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]; intro k; positivity
    have hinv : (CFC.sqrt B)⁻¹ = cfc f B := by
      apply Matrix.inv_eq_right_inv
      rw [CFC.sqrt_eq_real_sqrt B hB_pd.posSemidef.nonneg, cfcₙ_eq_cfc,
        ← cfc_mul Real.sqrt f B (B.finite_real_spectrum.continuousOn _)
          (B.finite_real_spectrum.continuousOn _)]
      have h1 : cfc (fun t ↦ Real.sqrt t * f t) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B :=
        cfc_congr fun t ht ↦
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hB_pd.isStrictlyPositive.spectrum_pos ht)).ne'
      rw [h1, cfc_const 1 B hB_pd.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
        one_smul]
    rw [← hinv, hcfc_sq]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    · rfl
  have hinter : (CFC.sqrt A)⁻¹ * U =
      U * Matrix.diagonal (fun k ↦ (Real.sqrt (ε + σ k ^ 2))⁻¹) := by
    rw [hcfc_A, ← hcfc_B]
    exact hA_pd.isHermitian.cfc_mul_eq_mul_cfc hB_herm hAB f
  have hprod : Xᵀ * (CFC.sqrt A)⁻¹ * X =
      V * Matrix.diagonal (fun k ↦ σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)) * Vᵀ := by
    have hXt : Xᵀ = V * Matrix.diagonal σ * Uᵀ := by
      conv_lhs => rw [hSVD]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hS : Xᵀ * (CFC.sqrt A)⁻¹ * X =
        (V * Matrix.diagonal σ * Uᵀ) * ((CFC.sqrt A)⁻¹ * U * Matrix.diagonal σ * Vᵀ) := by
      rw [hXt]
      conv_lhs => rhs; rw [hSVD]
      simp only [Matrix.mul_assoc]
    rw [hS, hinter]
    calc (V * Matrix.diagonal σ * Uᵀ) *
          (U * Matrix.diagonal (fun k ↦ (Real.sqrt (ε + σ k ^ 2))⁻¹) * Matrix.diagonal σ * Vᵀ)
        = V * (Matrix.diagonal σ * (Uᵀ * U) *
            (Matrix.diagonal (fun k ↦ (Real.sqrt (ε + σ k ^ 2))⁻¹) * Matrix.diagonal σ)) *
          Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k ↦ σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)) * Vᵀ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 2; ext k; simp only [Matrix.diagonal_apply]; split_ifs with h
            · rw [div_eq_mul_inv]; ring
            · rfl
  have hσ_le : ∀ k : Fin X.rank, σ k ≤ ‖X‖ := fun k ↦ by
    let vk : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ V j k)
    let uk : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ U i k)
    have hvk_norm : ‖vk‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      have hkk := congrFun (congrFun hV k) k
      simpa [vk, Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
    have huk_norm : ‖uk‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      have hkk := congrFun (congrFun hU k) k
      simpa [uk, Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
    have hXvk : X.toEuclideanLin vk = σ k • uk := by
      ext i
      change (X *ᵥ (fun j ↦ V j k)) i = σ k * U i k
      have hXV : X * V = U * Matrix.diagonal σ := by
        conv_lhs => arg 1; rw [hSVD]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
      have hi := congrFun (congrFun hXV i) k
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have hle := X.l2_opNorm_mulVec vk
    change ‖X.toEuclideanLin vk‖ ≤ ‖X‖ * ‖vk‖ at hle
    rw [hXvk, norm_smul, huk_norm, hvk_norm, mul_one, mul_one, Real.norm_of_nonneg (hσ k).le]
      at hle
    exact hle
  have hd_le : ∀ k : Fin X.rank, σ k ^ 2 / Real.sqrt (ε + σ k ^ 2) ≤ ‖X‖ := fun k ↦ by
    have hden : σ k ≤ Real.sqrt (ε + σ k ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (hσ k).le]
      exact Real.sqrt_le_sqrt (by linarith)
    calc σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)
        ≤ σ k ^ 2 / σ k := div_le_div_of_nonneg_left (sq_nonneg _) (hσ k) hden
      _ = σ k := by rw [sq, mul_div_cancel_right₀ _ (hσ k).ne']
      _ ≤ ‖X‖ := hσ_le k
  rw [hprod, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hquad : w ⬝ᵥ (V * Matrix.diagonal (fun k ↦ σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)) * Vᵀ) *ᵥ
        w = ∑ k : Fin X.rank, (σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)) * ((Vᵀ *ᵥ w) k) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnorm_vtw : ∑ k : Fin X.rank, ((Vᵀ *ᵥ w) k) ^ 2 ≤ w ⬝ᵥ w := by
      let wE : EuclideanSpace ℝ m := WithLp.toLp 2 w
      have hVt_le : ‖Vᵀ‖ ≤ 1 := by
        have hV_le : ‖V‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
          rw [one_mul]
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          change ‖V.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
          have h1 : ‖V.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ (Vᵀ * V) *ᵥ x.ofLp := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum : ∑ i : m, ‖(V.toEuclideanLin x).ofLp i‖ ^ 2 =
                (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ x.ofLp) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq]
            rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              dotProduct_comm]
          rw [h1, hV, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
          simp [dotProduct, sq]
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.l2_opNorm_conjTranspose V).trans_le hV_le
      have hle : ‖Vᵀ.toEuclideanLin wE‖ ≤ ‖Vᵀ‖ * ‖wE‖ := Vᵀ.l2_opNorm_mulVec wE
      have h1 : ‖Vᵀ.toEuclideanLin wE‖ ^ 2 = ∑ k : Fin X.rank, ((Vᵀ *ᵥ w) k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, wE, sq]
      have h2 : ‖wE‖ ^ 2 = w ⬝ᵥ w := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [wE, dotProduct, sq]
      rw [← h1, ← h2]
      have hle' : ‖Vᵀ.toEuclideanLin wE‖ ≤ 1 * ‖wE‖ :=
        hle.trans (mul_le_mul_of_nonneg_right hVt_le (norm_nonneg wE))
      rw [one_mul] at hle'
      exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
    rw [hquad]
    calc ∑ k : Fin X.rank, (σ k ^ 2 / Real.sqrt (ε + σ k ^ 2)) * ((Vᵀ *ᵥ w) k) ^ 2
        ≤ ∑ k : Fin X.rank, ‖X‖ * ((Vᵀ *ᵥ w) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hd_le k) (sq_nonneg _)
      _ = ‖X‖ * ∑ k : Fin X.rank, ((Vᵀ *ᵥ w) k) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ ‖X‖ * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hnorm_vtw (norm_nonneg _)

end

end MatrixSqrtCalculus

/-! ### 2. Full-Row-Rank `C^∞` Smoothness and Exact Theorem 3.1 Characterization -/

section FullRowRankSmoothness

noncomputable section

/-- Gram identity for horizontal block concatenation:
`fromCols A B * (fromCols A B)ᵀ = A * Aᵀ + B * Bᵀ`. -/
theorem fromCols_mul_transpose {p q₁ q₂ : Type*} [Fintype q₁] [Fintype q₂]
    (A : Matrix p q₁ ℝ) (B : Matrix p q₂ ℝ) :
    Matrix.fromCols A B * (Matrix.fromCols A B)ᵀ = A * Aᵀ + B * Bᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.add_apply]

/-- Smoothness (`ContDiff ℝ ⊤`) of `A ↦ A * Aᵀ` under the Frobenius norm. -/
theorem contDiff_mul_transpose_frob {n c : Type*} [Fintype n] [Fintype c] :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix n c ℝ ↦ A * Aᵀ) := by
  open scoped Matrix.Norms.Frobenius in
  let toFrob : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i) }
  let proj : n → c → Matrix n c ℝ →L[ℝ] ℝ := fun i k ↦
    { toFun := fun A ↦ A i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply k).comp (continuous_apply i) }
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix n c ℝ ↦ fun i j : n ↦ (A * Aᵀ) i j) := by
    refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ ↦ (proj i k).contDiff.mul (proj j k).contDiff
  exact toFrob.contDiff.comp hpi

private def mulTransposeDerivCLM {n c : Type*} [Fintype n] [Fintype c] (A₀ : Matrix n c ℝ) :
    Matrix n c ℝ →L[ℝ] selfAdjoint (Matrix n n ℝ) :=
  { toFun := fun Δ ↦ ⟨A₀ * Δᵀ + Δ * A₀ᵀ, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]⟩
    map_add' := fun Δ₁ Δ₂ ↦ Subtype.ext <| by
      change A₀ * (Δ₁ + Δ₂)ᵀ + (Δ₁ + Δ₂) * A₀ᵀ = (A₀ * Δ₁ᵀ + Δ₁ * A₀ᵀ) + (A₀ * Δ₂ᵀ + Δ₂ * A₀ᵀ)
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
    map_smul' := fun r Δ ↦ Subtype.ext <| by
      change A₀ * (r • Δ)ᵀ + (r • Δ) * A₀ᵀ = r • (A₀ * Δᵀ + Δ * A₀ᵀ)
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    cont := Continuous.subtype_mk
      ((continuous_const.matrix_mul continuous_id.matrix_transpose).add
        (continuous_id.matrix_mul continuous_const)) _ }

private lemma hasFDerivAt_mul_transpose_selfAdjoint {n c : Type*} [Fintype n] [Fintype c]
    (A₀ : Matrix n c ℝ) :
    HasFDerivAt
      (fun A : Matrix n c ℝ ↦ (⟨A * Aᵀ, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]⟩ : selfAdjoint (Matrix n n ℝ)))
      (mulTransposeDerivCLM A₀) A₀ := by
  open scoped Matrix.Norms.Frobenius in
  refine (@hasFDerivAt_iff_isLittleO_nhds_zero ℝ _ (Matrix n c ℝ) _
    Matrix.frobeniusNormedSpace (selfAdjoint (Matrix n n ℝ)) _ _ _ _ _).mpr ?_
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hnorm_tr : ∀ Δ : Matrix n c ℝ, ‖Δᵀ‖ = ‖Δ‖ := fun Δ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [Matrix.frobeniusBilin_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix n c ℝ) hε] with Δ hΔ
  have hΔ_lt : ‖Δ‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hΔ
  have halg : (A₀ + Δ) * (A₀ + Δ)ᵀ - A₀ * A₀ᵀ - (A₀ * Δᵀ + Δ * A₀ᵀ) = Δ * Δᵀ := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  change ‖(A₀ + Δ) * (A₀ + Δ)ᵀ - A₀ * A₀ᵀ - (A₀ * Δᵀ + Δ * A₀ᵀ)‖ ≤ ε * ‖Δ‖
  rw [halg]
  calc ‖Δ * Δᵀ‖ ≤ ‖Δ‖ * ‖Δᵀ‖ := Matrix.frobenius_norm_mul Δ Δᵀ
    _ = ‖Δ‖ * ‖Δ‖ := by rw [hnorm_tr]
    _ ≤ ε * ‖Δ‖ := mul_le_mul_of_nonneg_right hΔ_lt.le (norm_nonneg Δ)

/-- When `X : Matrix n m ℝ` has full row rank `X.rank = Fintype.card n`, the horizontal
concatenation nuclear-norm function `concatNuclearFun X : Matrix n c ℝ → ℝ` is `C^∞` smooth
everywhere under the Frobenius norm. -/
theorem contDiff_concatNuclearFun_of_rank_eq {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] {X : Matrix n m ℝ}
    (hrank : X.rank = Fintype.card n) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ (⊤ : ℕ∞) (concatNuclearFun (c := c) X) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hXpd : (X * Xᵀ).PosDef := posDef_mul_transpose_of_rank_eq hrank
  have hfn : concatNuclearFun (c := c) X =
      fun ξ : Matrix n c ℝ ↦ (psdSqrt (X * Xᵀ + ξ * ξᵀ)).trace := by
    ext ξ
    rw [concatNuclearFun_def, nuclearNorm_eq_trace_psdSqrt_mul_transpose, fromCols_mul_transpose]
  rw [hfn]
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := Matrix.trace, map_add' := trace_add,
      map_smul' := fun r M ↦ by simp [trace_smul],
      cont := by unfold Matrix.trace; fun_prop }
  have hgram : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Matrix n c ℝ ↦ X * Xᵀ + ξ * ξᵀ) :=
    contDiff_const.add contDiff_mul_transpose_frob
  have hmem : ∀ ξ : Matrix n c ℝ, X * Xᵀ + ξ * ξᵀ ∈ {P : Matrix n n ℝ | P.PosDef} := fun ξ ↦ by
    refine hXpd.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose ξ
  exact trCLM.contDiff.comp (contDiffOn_psdSqrt_frob.comp_contDiff hgram hmem)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_hasFDerivAt_iff_hasGradientAt {p q : Type*} [Fintype p] [Fintype q]
    (R : Matrix p q ℝ → ℝ) (G₀ X : Matrix p q ℝ) :
    HasFDerivAt R
        { toFun := Matrix.frobeniusBilin p q G₀
          map_add' := (Matrix.frobeniusBilin p q G₀).map_add
          map_smul' := (Matrix.frobeniusBilin p q G₀).map_smul
          cont := by
            change Continuous (fun M : Matrix p q ℝ ↦ ∑ i : p, ∑ j : q, G₀ i j * M i j)
            fun_prop }
        X ↔
      HasGradientAt R G₀ X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := @hasFDerivAt_iff_isLittleO ℝ _ (Matrix p q ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ R
    ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) X
  have heq : ∀ M : Matrix p q ℝ, R M - R X - Matrix.frobeniusBilin p q G₀ (M - X) =
      R M - R X - ((InnerProductSpace.toDual ℝ (Matrix p q ℝ)) G₀) (M - X) := fun M ↦ by
    simp only [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobeniusBilin_apply]
  exact ⟨fun h ↦ h2.mpr (h.isLittleO.congr_left heq),
    fun h ↦ hasFDerivAt_iff_isLittleO.mpr ((h2.mp h).congr_left fun M ↦ (heq M).symm)⟩

/-- Explicit Frobenius gradient of `concatNuclearFun X` at every `ξ : Matrix n c ℝ` when
`X.rank = Fintype.card n`: `∇ (concatNuclearFun X)(ξ) = (CFC.sqrt (X * Xᵀ + ξ * ξᵀ))⁻¹ * ξ`. -/
theorem hasGradientAt_concatNuclearFun_of_rank_eq {n m c : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c] {X : Matrix n m ℝ}
    (hrank : X.rank = Fintype.card n) (ξ : Matrix n c ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasGradientAt (concatNuclearFun (c := c) X)
      ((CFC.sqrt (X * Xᵀ + ξ * ξᵀ))⁻¹ * ξ) ξ := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_hasFDerivAt_iff_hasGradientAt]
  have hXpd : (X * Xᵀ).PosDef := posDef_mul_transpose_of_rank_eq hrank
  have hfn : concatNuclearFun (c := c) X =
      fun Y : Matrix n c ℝ ↦ (CFC.sqrt (X * Xᵀ + Y * Yᵀ)).trace := by
    ext Y
    have heq : psdSqrt (X * Xᵀ + Y * Yᵀ) = CFC.sqrt (X * Xᵀ + Y * Yᵀ) := by
      unfold psdSqrt; congr!
    rw [concatNuclearFun_def, nuclearNorm_eq_trace_psdSqrt_mul_transpose,
      fromCols_mul_transpose, heq]
  rw [hfn]
  let Xsa : selfAdjoint (Matrix n n ℝ) :=
    ⟨X * Xᵀ, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]⟩
  let P : Matrix n c ℝ → selfAdjoint (Matrix n n ℝ) := fun Y ↦
    Xsa + ⟨Y * Yᵀ, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]⟩
  have hP_posDef : ((P ξ : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ).PosDef := by
    change (X * Xᵀ + ξ * ξᵀ).PosDef
    refine hXpd.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose ξ
  have hP_deriv : HasFDerivAt P (mulTransposeDerivCLM ξ) ξ :=
    (hasFDerivAt_mul_transpose_selfAdjoint ξ).const_add Xsa
  have hcomp := (hasFDerivAt_trace_cfcSqrt_selfAdjoint (P ξ) hP_posDef).comp ξ hP_deriv
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  let S₀ : Matrix n n ℝ := CFC.sqrt (X * Xᵀ + ξ * ξᵀ)
  have hQ_pd : (X * Xᵀ + ξ * ξᵀ).PosDef := hP_posDef
  have hS₀_pd : S₀.PosDef := by
    have hpsd : S₀.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hpsd.posDef_iff_isUnit]
    exact (IsUnit.mul_iff.mp ((CFC.sqrt_mul_sqrt_self (X * Xᵀ + ξ * ξᵀ)
      hQ_pd.posSemidef.nonneg) ▸ hQ_pd.isUnit)).1
  have hS₀_inv_symm : S₀⁻¹ᵀ = S₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS₀_pd.isHermitian.eq
  change (1 / 2 : ℝ) * (S₀⁻¹ * (ξ * Δᵀ + Δ * ξᵀ)).trace =
    Matrix.frobeniusBilin n c (S₀⁻¹ * ξ) Δ
  have htr1 : (S₀⁻¹ * (ξ * Δᵀ)).trace = ((S₀⁻¹ * ξ)ᵀ * Δ).trace := by
    calc (S₀⁻¹ * (ξ * Δᵀ)).trace = ((S₀⁻¹ * (ξ * Δᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Δ * (S₀⁻¹ * ξ)ᵀ).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((S₀⁻¹ * ξ)ᵀ * Δ).trace := Matrix.trace_mul_comm _ _
  have htr2 : (S₀⁻¹ * (Δ * ξᵀ)).trace = ((S₀⁻¹ * ξ)ᵀ * Δ).trace := by
    calc (S₀⁻¹ * (Δ * ξᵀ)).trace = ((S₀⁻¹ * Δ) * ξᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (ξᵀ * (S₀⁻¹ * Δ)).trace := Matrix.trace_mul_comm _ _
      _ = ((S₀⁻¹ * ξ)ᵀ * Δ).trace := by
          rw [Matrix.transpose_mul, hS₀_inv_symm, Matrix.mul_assoc]
  have hdual : Matrix.frobeniusBilin n c (S₀⁻¹ * ξ) Δ = ((S₀⁻¹ * ξ)ᵀ * Δ).trace := by
    simp only [Matrix.frobeniusBilin_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [Matrix.mul_add, Matrix.trace_add, htr1, htr2, hdual]
  ring

/-- Exact characterization of global Fréchet differentiability of `concatNuclearFun X` for
nonempty `c`: `concatNuclearFun X` is differentiable everywhere on `Matrix n c ℝ` if and only if
`X` has full row rank `X.rank = Fintype.card n`. -/
theorem differentiable_concatNuclearFun_iff {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    Differentiable ℝ (concatNuclearFun (c := c) X) ↔ X.rank = Fintype.card n := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun hdiff ↦ ?_, fun hrank ↦
    (contDiff_concatNuclearFun_of_rank_eq (c := c) hrank).differentiable (by decide)⟩
  rcases lt_or_eq_of_le X.rank_le_card_height with hlt | heq
  · exact False.elim
      (not_differentiableAt_concatNuclearFun_zero_of_rank_lt (c := c) X hlt (hdiff 0))
  · exact heq

/-- Exact characterization of `C^∞` smoothness of `concatNuclearFun X` for nonempty `c`:
`ContDiff ℝ ⊤ (concatNuclearFun X) ↔ X.rank = Fintype.card n`. -/
theorem contDiff_concatNuclearFun_iff {n m c : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype c] [DecidableEq c] [Nonempty c] (X : Matrix n m ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ContDiff ℝ (⊤ : ℕ∞) (concatNuclearFun (c := c) X) ↔ X.rank = Fintype.card n := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun hcd ↦ (differentiable_concatNuclearFun_iff (c := c) X).mp
    (hcd.differentiable (by decide)), contDiff_concatNuclearFun_of_rank_eq⟩

/-- Explicit `2 × 3` counterexample to the unqualified nonsmoothness assertion on
`concatNuclearFun X`: for `X = ![![1, 0, 0], ![0, 1, 0]]`, `X` has full row rank `2`, so
`concatNuclearFun X : Matrix (Fin 2) (Fin 2) ℝ → ℝ` is `C^∞` smooth and everywhere differentiable.
-/
theorem erratum_thm31_counterexample :
    open scoped Matrix.Norms.Frobenius in
    let X₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    X₀.rank = 2 ∧ ContDiff ℝ (⊤ : ℕ∞) (concatNuclearFun (c := Fin 2) X₀) ∧
      Differentiable ℝ (concatNuclearFun (c := Fin 2) X₀) := by
  open scoped Matrix.Norms.Frobenius in
  intro X₀
  have hrank : X₀.rank = 2 := by
    apply le_antisymm
    · exact X₀.rank_le_card_height.trans_eq (Fintype.card_fin 2)
    · have hmul : X₀ * X₀ᵀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, Matrix.mul_apply, Fin.sum_univ_three]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by simp
      calc 2 = (X₀ * X₀ᵀ).rank := by rw [hmul, h1]
        _ ≤ X₀.rank := Matrix.rank_mul_le_left X₀ X₀ᵀ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (concatNuclearFun (c := Fin 2) X₀) :=
    contDiff_concatNuclearFun_of_rank_eq (hrank.trans (Fintype.card_fin 2).symm)
  exact ⟨hrank, hcd, hcd.differentiable (by decide)⟩

end

end FullRowRankSmoothness

end Papers.arxiv_2302_11780
