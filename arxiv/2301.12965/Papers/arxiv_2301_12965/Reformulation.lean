module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12965.Objectives

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Frobenius

/-!
# QMF Reformulation, Row-Space Projector Optimality, and Proposition 1

Column-separable objective, row-space projector least-squares optimality, affine lifting
invariance (Proposition 1), compactness and nonemptiness of `IsFeasiblePhi`, and equivalence
between constrained and unconstrained QMF for Zhai, Chen, and Sun, *Quadratic Matrix Factorization
with Applications to Manifold Learning* (`arXiv:2301.12965v1`), proved under standard Lean
axioms.

## Main declarations

* `qmfLoss_eq_sum_projObj`, `isMin_qmfLoss_iff_forall_col`: column-separable QMF reformulation.
* `qmfBestR_mul_liftT`, `qmfLoss_eq_add_frobNormSq`, `qmfLoss_qmfBestR_le`, `iInf_qmfLoss_eq`:
  closed-form least-squares update `R̃ = X T(Φ)ᵀ (T(Φ) T(Φ)ᵀ)^†` and Pythagorean decomposition.
* `liftAffineMat`, `liftT_affine`, `proposition_1`: affine equivariance (Proposition 1).
* `isCompact_isFeasiblePhi`, `nonempty_isFeasiblePhi_iff`, `exists_feasiblePhi_qmfLoss_eq`,
  `iInf_constrained_eq_iInf_qmfLoss`: compactness/nonemptiness of `G` and constrained/unconstrained
  equivalence.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{model}` (`\eqref{equ:5}`, `\eqref{equ:9}`,
  `\eqref{equ:13}`, Proposition `\ref{prop:1}`, `\eqref{equ:16}`, and `\eqref{equ:18}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix
open scoped InnerProductSpace

/-! ### 1. Point-Wise vs Matrix QMF Objective and Column Separability -/

/-- Matrix QMF loss splits as the sum of column-wise squared `ℓ_2` projection residuals. -/
theorem qmfLoss_eq_sum_vecL2NormSq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X R Φ =
      ∑ col : Fin m, vecL2NormSq ((fun k ↦ X k col) - R *ᵥ xi (fun i ↦ Φ i col)) := by
  rw [qmfLoss_def, frobNormSq_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [vecL2NormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [congr_fun (mul_liftT_col R Φ col) k]

/-- Equivalence between matrix QMF objective `\eqref{equ:9}` and point-wise sum `\eqref{equ:5}`. -/
theorem qmfLoss_eq_sum_projObj {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X R Φ = ∑ col : Fin m,
      projObj (fun k ↦ X k col) (unpackC R) (unpackA R) (unpackB R) (fun i ↦ Φ i col) := by
  rw [qmfLoss_eq_sum_vecL2NormSq]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  simp [projObj_def, mulVec_xi_eq_quadMap, quadMap_def, sub_add_eq_sub_sub]

/-- Specialization of `qmfLoss_eq_sum_projObj` to packed parameters `[c, A, Q(B)]`. -/
theorem qmfLoss_packR_eq_sum_projObj {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X (packR c A (tensorToQuadMat B)) Φ =
      ∑ col : Fin m, projObj (fun k ↦ X k col) c A B (fun i ↦ Φ i col) := by
  rw [qmfLoss_eq_sum_projObj, unpackC_packR, unpackA_packR, unpackB_packR,
    quadMatToTensor_tensorToQuadMat hB]

/-- Column separability `\eqref{equ:18}`: minimizing `qmfLoss X R ·` over `Φ` is equivalent to
minimizing each column projection problem `‖x_col - R ξ(τ)‖_2^2` independently. -/
theorem isMin_qmfLoss_iff_forall_col {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ, qmfLoss X R Φtilde ≤ qmfLoss X R Ψ') ↔
      ∀ col : Fin m, ∀ tau : Fin d → ℝ,
        vecL2NormSq ((fun k ↦ X k col) - R *ᵥ xi (fun i ↦ Φtilde i col)) ≤
          vecL2NormSq ((fun k ↦ X k col) - R *ᵥ xi tau) := by
  constructor
  · intro hmin col tau
    let Ψ' : Matrix (Fin d) (Fin m) ℝ :=
      Matrix.of fun i c ↦ if c = col then tau i else Φtilde i c
    have hdiff := sub_nonneg.mpr (hmin Ψ')
    rw [qmfLoss_eq_sum_vecL2NormSq, qmfLoss_eq_sum_vecL2NormSq, ← Finset.sum_sub_distrib] at hdiff
    rw [Finset.sum_eq_single col] at hdiff
    · have hcol : (fun i ↦ Ψ' i col) = tau := by ext i; simp [Ψ']
      rw [hcol] at hdiff; linarith
    · intro c _ hc
      have hc' : (fun i ↦ Ψ' i c) = (fun i ↦ Φtilde i c) := by ext i; simp [Ψ', hc]
      rw [hc', sub_self]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ col))
  · intro hcol Ψ'
    rw [qmfLoss_eq_sum_vecL2NormSq, qmfLoss_eq_sum_vecL2NormSq]
    exact Finset.sum_le_sum fun col _ ↦ hcol col (fun i ↦ Ψ' i col)

/-! ### 2. Row-Space Projector and Least-Squares `R`-Update -/

/-- Matrix Pythagoras identity: if `A * Bᵀ = 0`, then `‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2`. -/
theorem frobNormSq_add_of_mul_transpose_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix ι κ ℝ} (hAB : A * Bᵀ = 0) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B := by
  have hBA : B * Aᵀ = 0 := by
    rw [← transpose_transpose (B * Aᵀ), transpose_mul, transpose_transpose, hAB, transpose_zero]
  simp only [frobNormSq_eq_trace_mul_transpose, transpose_add, Matrix.add_mul, Matrix.mul_add,
    hAB, hBA, trace_add, add_zero, zero_add]

/-- A real matrix `E` with `E * Eᵀ = 0` must be zero. -/
theorem eq_zero_of_mul_transpose_eq_zero {ι κ : Type*} [Fintype κ]
    {E : Matrix ι κ ℝ} (hE : E * Eᵀ = 0) : E = 0 := by
  ext i j
  have hii : ∑ k : κ, E i k ^ 2 = 0 := by
    have h0 := congrFun (congrFun hE i) i
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply, ← sq] using h0
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (E i k)).mp hii
    j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp hij

/-- Symmetry of the row-space orthogonal projector `P_M = Mᵀ (M Mᵀ)^† M`. -/
theorem isSymm_rowSpaceProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : (rowSpaceProj M).IsSymm := by
  rw [rowSpaceProj_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose]
  have hsym : ((M * Mᵀ).covariancePseudoInverse)ᵀ = (M * Mᵀ).covariancePseudoInverse := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_covariancePseudoInverse (M * Mᵀ)).isHermitian.eq
  rw [hsym, ← Matrix.mul_assoc]

/-- Idempotency `P_M * P_M = P_M` of the row-space projector. -/
theorem rowSpaceProj_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : rowSpaceProj M * rowSpaceProj M = rowSpaceProj M := by
  rw [rowSpaceProj_def]
  calc (Mᵀ * (M * Mᵀ).covariancePseudoInverse * M) *
        (Mᵀ * (M * Mᵀ).covariancePseudoInverse * M)
      = Mᵀ * ((M * Mᵀ).covariancePseudoInverse * (M * Mᵀ) *
          (M * Mᵀ).covariancePseudoInverse) * M := by simp only [Matrix.mul_assoc]
    _ = Mᵀ * (M * Mᵀ).covariancePseudoInverse * M := by
        rw [covariancePseudoInverse_mul_self_mul]

/-- Row-space invariance `M * P_M = M`. -/
theorem mul_rowSpaceProj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : M * rowSpaceProj M = M := by
  have hS : (M * Mᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  have hMPM : M * rowSpaceProj M * Mᵀ = M * Mᵀ := by
    rw [rowSpaceProj_def]
    calc M * (Mᵀ * (M * Mᵀ).covariancePseudoInverse * M) * Mᵀ
        = (M * Mᵀ) * (M * Mᵀ).covariancePseudoInverse * (M * Mᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = M * Mᵀ := mul_covariancePseudoInverse_mul hS
  have hP := (isSymm_rowSpaceProj M).eq
  have hDD : (M - M * rowSpaceProj M) * (M - M * rowSpaceProj M)ᵀ = 0 := by
    rw [transpose_sub, transpose_mul, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : M * (rowSpaceProj M * Mᵀ) = M * Mᵀ := by
      have := congrArg (·ᵀ) hMPM
      simpa only [transpose_mul, hP, transpose_transpose, Matrix.mul_assoc] using this
    have h2 : M * rowSpaceProj M * (rowSpaceProj M * Mᵀ) = M * Mᵀ := by
      calc M * rowSpaceProj M * (rowSpaceProj M * Mᵀ)
          = M * (rowSpaceProj M * rowSpaceProj M) * Mᵀ := by simp only [Matrix.mul_assoc]
        _ = M * Mᵀ := by rw [rowSpaceProj_mul_self M, hMPM]
    rw [h1, h2, hMPM]; abel
  exact (sub_eq_zero.mp (eq_zero_of_mul_transpose_eq_zero hDD)).symm

/-- Transpose identity `P_M * Mᵀ = Mᵀ`. -/
theorem rowSpaceProj_mul_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : rowSpaceProj M * Mᵀ = Mᵀ := by
  have h := congrArg (·ᵀ) (mul_rowSpaceProj M)
  simpa [transpose_mul, (isSymm_rowSpaceProj M).eq] using h

/-- Closed-form product identity `\eqref{equ:13}`: `R̃ T(Φ) = X P_{T(Φ)}`. -/
theorem qmfBestR_mul_liftT {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfBestR X Φ * liftT Φ = X * rowSpaceProj (liftT Φ) := by
  rw [qmfBestR_def, rowSpaceProj_def]
  simp only [Matrix.mul_assoc]

/-- Exact Pythagorean decomposition of `qmfLoss X R Φ` around `qmfBestR X Φ`. -/
theorem qmfLoss_eq_add_frobNormSq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X R Φ = frobNormSq (X - X * rowSpaceProj (liftT Φ)) +
      frobNormSq ((qmfBestR X Φ - R) * liftT Φ) := by
  rw [qmfLoss_def]
  have hsplit : X - R * liftT Φ =
      (X - X * rowSpaceProj (liftT Φ)) + (qmfBestR X Φ - R) * liftT Φ := by
    rw [Matrix.sub_mul, qmfBestR_mul_liftT]; abel
  have horth : (X - X * rowSpaceProj (liftT Φ)) * ((qmfBestR X Φ - R) * liftT Φ)ᵀ = 0 := by
    calc (X - X * rowSpaceProj (liftT Φ)) * ((qmfBestR X Φ - R) * liftT Φ)ᵀ
        = (X - X * rowSpaceProj (liftT Φ)) * (liftT Φ)ᵀ * (qmfBestR X Φ - R)ᵀ := by
            rw [transpose_mul, Matrix.mul_assoc]
      _ = (X * (liftT Φ)ᵀ - X * (rowSpaceProj (liftT Φ) * (liftT Φ)ᵀ)) *
            (qmfBestR X Φ - R)ᵀ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc X (rowSpaceProj (liftT Φ))]
      _ = 0 := by rw [rowSpaceProj_mul_transpose, sub_self, Matrix.zero_mul]
  rw [hsplit]
  exact frobNormSq_add_of_mul_transpose_eq_zero horth

/-- Global optimality of `qmfBestR X Φ` in `R` for fixed `Φ`. -/
theorem qmfLoss_qmfBestR_le {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X (qmfBestR X Φ) Φ ≤ qmfLoss X R Φ := by
  rw [qmfLoss_eq_add_frobNormSq X (qmfBestR X Φ) Φ, qmfLoss_eq_add_frobNormSq X R Φ,
    sub_self, Matrix.zero_mul, frobNormSq_zero, add_zero]
  exact le_add_of_nonneg_right (frobNormSq_nonneg _)

/-- Optimal QMF loss value `ℓ(R̃, Φ) = ‖X - X P_{T(Φ)}‖_F^2`. -/
theorem qmfLoss_qmfBestR_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    qmfLoss X (qmfBestR X Φ) Φ = frobNormSq (X - X * rowSpaceProj (liftT Φ)) := by
  rw [qmfLoss_eq_add_frobNormSq, sub_self, Matrix.zero_mul, frobNormSq_zero, add_zero]

/-- Lower boundedness of `R ↦ qmfLoss X R Φ`. -/
theorem bddBelow_qmfLoss_R {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) : BddBelow (Set.range fun R ↦ qmfLoss X R Φ) :=
  ⟨0, fun _ ⟨R, hR⟩ ↦ hR ▸ qmfLoss_nonneg X R Φ⟩

/-- Infimum formula `inf_R ℓ(R, Φ) = ‖X - X P_{T(Φ)}‖_F^2`. -/
theorem iInf_qmfLoss_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    (⨅ R, qmfLoss X R Φ) = frobNormSq (X - X * rowSpaceProj (liftT Φ)) :=
  le_antisymm
    (le_trans (ciInf_le (bddBelow_qmfLoss_R X Φ) (qmfBestR X Φ)) (qmfLoss_qmfBestR_eq X Φ).le)
    (le_ciInf fun R ↦ (qmfLoss_qmfBestR_eq X Φ).symm.trans_le (qmfLoss_qmfBestR_le X R Φ))

/-- Row-space invariance: equal `P_{T(Φ)}` yields equal minimal QMF loss. -/
theorem qmfLoss_qmfBestR_eq_of_rowSpaceProj_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin d) (Fin m) ℝ}
    (hP : rowSpaceProj (liftT Φ₁) = rowSpaceProj (liftT Φ₂)) :
    qmfLoss X (qmfBestR X Φ₁) Φ₁ = qmfLoss X (qmfBestR X Φ₂) Φ₂ := by
  rw [qmfLoss_qmfBestR_eq, qmfLoss_qmfBestR_eq, hP]

/-- Row-space invariance in terms of `⨅ R, qmfLoss X R ·`. -/
theorem iInf_qmfLoss_eq_of_rowSpaceProj_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin d) (Fin m) ℝ}
    (hP : rowSpaceProj (liftT Φ₁) = rowSpaceProj (liftT Φ₂)) :
    (⨅ R, qmfLoss X R Φ₁) = (⨅ R, qmfLoss X R Φ₂) := by
  rw [iInf_qmfLoss_eq, iInf_qmfLoss_eq, hP]

/-! ### 3. Affine Lifting, Proposition 1, and Constrained Equivalence -/

/-- Pack a single quadratic functional `τ ↦ c₀ + a₀ ⬝ᵥ τ + τᵀ B₀ τ` as a row of `R`. -/
def quadRow {d : ℕ} (c0 : ℝ) (a0 : Fin d → ℝ) (B0 : Matrix (Fin d) (Fin d) ℝ) :
    FeatureIdx d → ℝ :=
  packR (fun _ : Fin 1 ↦ c0) (Matrix.of fun _ j ↦ a0 j)
    (tensorToQuadMat (fun _ : Fin 1 ↦ B0)) 0

private lemma quadRow_dotProduct_xi {d : ℕ} (c0 : ℝ) (a0 : Fin d → ℝ)
    {B0 : Matrix (Fin d) (Fin d) ℝ} (hB0 : B0.IsSymm) (tau : Fin d → ℝ) :
    quadRow c0 a0 B0 ⬝ᵥ xi tau = c0 + a0 ⬝ᵥ tau + tau ⬝ᵥ (B0 *ᵥ tau) := by
  have hsym : IsSymTensor (fun _ : Fin 1 ↦ B0) := (isSymTensor_iff _).mpr fun _ ↦ hB0
  have h0 := congr_fun (quadMap_eq_mulVec (fun _ : Fin 1 ↦ c0)
    (Matrix.of fun _ j ↦ a0 j) hsym tau) 0
  simpa [quadRow, quadMap_apply, tensorEval_apply, mulVec] using h0.symm

/-- Linear lifting matrix `M(Z, u)` satisfying `ξ(Z τ + u) = M(Z, u) ξ(τ)` for all `τ`. -/
def liftAffineMat {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    Matrix (FeatureIdx d) (FeatureIdx d) ℝ :=
  Matrix.of fun idx ↦ match idx with
    | Sum.inl _ => quadRow 1 0 0
    | Sum.inr (Sum.inl i) => quadRow (u i) (Z i) 0
    | Sum.inr (Sum.inr ij) =>
      let a := ij.1.1
      let b := ij.1.2
      quadRow (u a * u b) (u a • Z b + u b • Z a)
        ((1 / 2 : ℝ) • (Matrix.vecMulVec (Z a) (Z b) + Matrix.vecMulVec (Z b) (Z a)))

/-- Definitional expansion of `liftAffineMat`. -/
theorem liftAffineMat_def {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    liftAffineMat Z u = Matrix.of fun idx ↦ match idx with
      | Sum.inl _ => quadRow 1 0 0
      | Sum.inr (Sum.inl i) => quadRow (u i) (Z i) 0
      | Sum.inr (Sum.inr ij) =>
        let a := ij.1.1
        let b := ij.1.2
        quadRow (u a * u b) (u a • Z b + u b • Z a)
          ((1 / 2 : ℝ) • (Matrix.vecMulVec (Z a) (Z b) + Matrix.vecMulVec (Z b) (Z a))) := by
  rfl

private lemma liftAffineMat_row_inl {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (x : Fin 1) : (liftAffineMat Z u).row (Sum.inl x) = quadRow 1 0 0 := rfl

private lemma liftAffineMat_row_inr_inl {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (i : Fin d) : (liftAffineMat Z u).row (Sum.inr (Sum.inl i)) = quadRow (u i) (Z i) 0 := rfl

private lemma liftAffineMat_row_inr_inr {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (ij : QuadIdx d) :
    (liftAffineMat Z u).row (Sum.inr (Sum.inr ij)) =
      quadRow (u ij.1.1 * u ij.1.2) (u ij.1.1 • Z ij.1.2 + u ij.1.2 • Z ij.1.1)
        ((1 / 2 : ℝ) •
          (Matrix.vecMulVec (Z ij.1.1) (Z ij.1.2) + Matrix.vecMulVec (Z ij.1.2) (Z ij.1.1))) :=
  rfl

/-- Vector affine equivariance `ξ(Z τ + u) = M(Z, u) ξ(τ)` for arbitrary `Z` and `u`. -/
theorem liftAffineMat_mulVec_xi {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (tau : Fin d → ℝ) : xi (Z *ᵥ tau + u) = liftAffineMat Z u *ᵥ xi tau := by
  ext idx
  rcases idx with x | i | ij
  · rw [xi_inl, mulVec_apply, liftAffineMat_row_inl, quadRow_dotProduct_xi _ _ isSymm_zero]
    simp
  · rw [xi_inr_inl, Pi.add_apply]
    have hrhs : (liftAffineMat Z u *ᵥ xi tau) (Sum.inr (Sum.inl i)) =
        quadRow (u i) (Z.row i) 0 ⬝ᵥ xi tau := rfl
    rw [hrhs, quadRow_dotProduct_xi _ _ isSymm_zero, zero_mulVec, dotProduct_zero, add_zero]
    change Z.row i ⬝ᵥ tau + u i = u i + Z.row i ⬝ᵥ tau
    ring
  · rw [xi_inr_inr, psi_apply, Pi.add_apply, Pi.add_apply]
    have hrhs : (liftAffineMat Z u *ᵥ xi tau) (Sum.inr (Sum.inr ij)) =
        quadRow (u ij.1.1 * u ij.1.2) (u ij.1.1 • Z.row ij.1.2 + u ij.1.2 • Z.row ij.1.1)
          ((1 / 2 : ℝ) • (Matrix.vecMulVec (Z.row ij.1.1) (Z.row ij.1.2) +
            Matrix.vecMulVec (Z.row ij.1.2) (Z.row ij.1.1))) ⬝ᵥ xi tau := rfl
    rw [hrhs]
    let B0 : Matrix (Fin d) (Fin d) ℝ :=
      (1 / 2 : ℝ) • (vecMulVec (Z.row ij.1.1) (Z.row ij.1.2) +
        vecMulVec (Z.row ij.1.2) (Z.row ij.1.1))
    have hsym : B0.IsSymm := by
      ext r s; simp [B0, vecMulVec_apply]; ring
    rw [quadRow_dotProduct_xi _ _ hsym]
    have hquad : tau ⬝ᵥ (B0 *ᵥ tau) = (Z *ᵥ tau) ij.1.1 * (Z *ᵥ tau) ij.1.2 := by
      have hterm : ∀ r s, tau r * (B0 r s * tau s) =
          (1 / 2 : ℝ) * ((Z.row ij.1.1 r * tau r) * (Z.row ij.1.2 s * tau s) +
            (Z.row ij.1.2 r * tau r) * (Z.row ij.1.1 s * tau s)) := fun r s ↦ by
        simp [B0, vecMulVec_apply]; ring
      calc tau ⬝ᵥ (B0 *ᵥ tau)
          = ∑ r : Fin d, ∑ s : Fin d, tau r * (B0 r s * tau s) := by
              simp only [dotProduct, mulVec, Finset.mul_sum]
        _ = (1 / 2 : ℝ) * ((∑ r : Fin d, Z.row ij.1.1 r * tau r) *
                (∑ s : Fin d, Z.row ij.1.2 s * tau s) +
              (∑ r : Fin d, Z.row ij.1.2 r * tau r) * (∑ s : Fin d, Z.row ij.1.1 s * tau s)) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hterm r s]
        _ = (Z *ᵥ tau) ij.1.1 * (Z *ᵥ tau) ij.1.2 := by
              change (1 / 2 : ℝ) * ((Z *ᵥ tau) ij.1.1 * (Z *ᵥ tau) ij.1.2 +
                (Z *ᵥ tau) ij.1.2 * (Z *ᵥ tau) ij.1.1) = _
              ring
    rw [hquad]
    have hdot : (u ij.1.1 • Z.row ij.1.2 + u ij.1.2 • Z.row ij.1.1) ⬝ᵥ tau =
        u ij.1.1 * (Z *ᵥ tau) ij.1.2 + u ij.1.2 * (Z *ᵥ tau) ij.1.1 := by
      change (∑ r, (u ij.1.1 * Z.row ij.1.2 r + u ij.1.2 * Z.row ij.1.1 r) * tau r) =
        u ij.1.1 * (∑ r, Z.row ij.1.2 r * tau r) + u ij.1.2 * (∑ r, Z.row ij.1.1 r * tau r)
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hdot]; ring

/-- Matrix affine lifting `T(Z Φ + u 1_mᵀ) = M(Z, u) T(Φ)` for arbitrary `Z` and `u`. -/
theorem liftT_affine {d m : ℕ} (Z : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    liftT (Z * Φ + Matrix.replicateCol (Fin m) u) = liftAffineMat Z u * liftT Φ := by
  ext row col
  have hcol : (fun i ↦ (Z * Φ + Matrix.replicateCol (Fin m) u) i col) =
      Z *ᵥ (fun i ↦ Φ i col) + u := by
    ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [liftT_def, of_apply, hcol, liftAffineMat_mulVec_xi]
  simp [Matrix.mul_apply, mulVec, dotProduct, liftT_def]

/-- Factoring `T(Φ₂) = M T(Φ₁)` yields `inf_R ℓ(R, Φ₁) ≤ inf_R ℓ(R, Φ₂)`. -/
theorem iInf_qmfLoss_le_of_liftT_factor {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin d) (Fin m) ℝ} {M : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hT : liftT Φ₂ = M * liftT Φ₁) :
    (⨅ R, qmfLoss X R Φ₁) ≤ ⨅ R, qmfLoss X R Φ₂ := by
  refine le_ciInf fun R ↦ ?_
  have hloss : qmfLoss X (R * M) Φ₁ = qmfLoss X R Φ₂ := by
    rw [qmfLoss_def, qmfLoss_def, Matrix.mul_assoc, ← hT]
  exact hloss ▸ ciInf_le (bddBelow_qmfLoss_R X Φ₁) (R * M)

/-- **Proposition 1**: invertible affine transformations `Φ' = Z Φ + u 1_mᵀ`
preserve the range of `R ↦ ℓ(R, Φ)` and the minimal QMF loss `min_R ℓ(R, Φ)`. -/
theorem proposition_1 {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : IsUnit Z) (u : Fin d → ℝ)
    {Φ Φ' : Matrix (Fin d) (Fin m) ℝ}
    (hΦ' : Φ' = Z * Φ + Matrix.replicateCol (Fin m) u) :
    (∀ R : Matrix (Fin D) (FeatureIdx d) ℝ,
      ∃ R' : Matrix (Fin D) (FeatureIdx d) ℝ, qmfLoss X R' Φ' = qmfLoss X R Φ) ∧
    qmfLoss X (qmfBestR X Φ') Φ' = qmfLoss X (qmfBestR X Φ) Φ ∧
    (⨅ R, qmfLoss X R Φ') = (⨅ R, qmfLoss X R Φ) := by
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hZZinv : Z⁻¹ * Z = 1 := nonsing_inv_mul Z hdet
  have hΦ : Φ = Z⁻¹ * Φ' + Matrix.replicateCol (Fin m) (-(Z⁻¹ *ᵥ u)) := by
    rw [hΦ', Matrix.mul_add, ← Matrix.mul_assoc, hZZinv, Matrix.one_mul, add_assoc]
    have hrep : Z⁻¹ * Matrix.replicateCol (Fin m) u +
        Matrix.replicateCol (Fin m) (-(Z⁻¹ *ᵥ u)) = 0 := by
      ext i j; simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hrep, add_zero]
  have hT_fwd : liftT Φ' = liftAffineMat Z u * liftT Φ := by rw [hΦ', liftT_affine]
  have hT_bwd : liftT Φ = liftAffineMat Z⁻¹ (-(Z⁻¹ *ᵥ u)) * liftT Φ' := by
    conv_lhs => rw [hΦ, liftT_affine]
  have h1 : ∀ R : Matrix (Fin D) (FeatureIdx d) ℝ,
      ∃ R' : Matrix (Fin D) (FeatureIdx d) ℝ, qmfLoss X R' Φ' = qmfLoss X R Φ := fun R ↦
    ⟨R * liftAffineMat Z⁻¹ (-(Z⁻¹ *ᵥ u)), by
      rw [qmfLoss_def, qmfLoss_def, Matrix.mul_assoc, ← hT_bwd]⟩
  have hinf : (⨅ R, qmfLoss X R Φ') = (⨅ R, qmfLoss X R Φ) :=
    le_antisymm (iInf_qmfLoss_le_of_liftT_factor X hT_bwd)
      (iInf_qmfLoss_le_of_liftT_factor X hT_fwd)
  have hbest : qmfLoss X (qmfBestR X Φ') Φ' = qmfLoss X (qmfBestR X Φ) Φ := by
    rw [qmfLoss_qmfBestR_eq, ← iInf_qmfLoss_eq, hinf, iInf_qmfLoss_eq, qmfLoss_qmfBestR_eq]
  exact ⟨h1, hbest, hinf⟩

/-- Compactness of the Stiefel-centered feasible set `G = {Φ | Φ Φᵀ = I_d, Φ 1_m = 0}`. -/
theorem isCompact_isFeasiblePhi (d m : ℕ) :
    IsCompact {Φ : Matrix (Fin d) (Fin m) ℝ | IsFeasiblePhi Φ} := by
  have hclosed : IsClosed {Φ : Matrix (Fin d) (Fin m) ℝ | IsFeasiblePhi Φ} := by
    have hset : {Φ : Matrix (Fin d) (Fin m) ℝ | IsFeasiblePhi Φ} =
        {Φ | Φ * Φᵀ = 1} ∩ {Φ | Φ *ᵥ (fun _ ↦ 1) = 0} := by
      ext Φ; exact isFeasiblePhi_iff Φ
    rw [hset]
    refine IsClosed.inter
      (isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose))
      (isClosed_singleton.preimage (continuous_id.matrix_mulVec continuous_const))
  have hsub : {Φ : Matrix (Fin d) (Fin m) ℝ | IsFeasiblePhi Φ} ⊆
      Set.pi Set.univ fun _ : Fin d ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1 := by
    intro Φ hΦ i _ j _
    change IsFeasiblePhi Φ at hΦ
    rw [isFeasiblePhi_iff] at hΦ
    have hsq : (Φ i j) ^ 2 ≤ 1 := by
      have hdiag : (Φ * Φᵀ) i i = 1 := by rw [hΦ.1, Matrix.one_apply_eq]
      calc (Φ i j) ^ 2 = Φ i j * Φ i j := sq (Φ i j)
        _ ≤ ∑ c : Fin m, Φ i c * Φ i c :=
            Finset.single_le_sum (fun c _ ↦ mul_self_nonneg (Φ i c)) (Finset.mem_univ j)
        _ = (Φ * Φᵀ) i i := by simp [Matrix.mul_apply]
        _ = 1 := hdiag
    exact Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private noncomputable def zeroSumSubspace (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ker (∑ j : Fin m, EuclideanSpace.projₗ j)

private lemma mem_zeroSumSubspace_iff {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ zeroSumSubspace m ↔ ∑ j : Fin m, x j = 0 := by
  simp [zeroSumSubspace, LinearMap.sum_apply]

private lemma finrank_zeroSumSubspace {m : ℕ} (hm : 0 < m) :
    Module.finrank ℝ (zeroSumSubspace m) = m - 1 := by
  let f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := ∑ j : Fin m, EuclideanSpace.projₗ j
  have hf : Function.Surjective f := fun r ↦ ⟨EuclideanSpace.single ⟨0, hm⟩ r, by
    simp [f, LinearMap.sum_apply]⟩
  have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (zeroSumSubspace m) = m at h
  omega

private lemma isFeasiblePhi_of_orthonormal {d m : ℕ}
    (b : Fin d → zeroSumSubspace m) (hb : Orthonormal ℝ b) :
    IsFeasiblePhi (Matrix.of fun i j ↦ (b i : EuclideanSpace ℝ (Fin m)) j) := by
  rw [isFeasiblePhi_iff]
  refine ⟨?_, ?_⟩
  · ext i r
    have hir : ⟪b i, b r⟫_ℝ = if i = r then 1 else 0 := (orthonormal_iff_ite.mp hb) i r
    simpa [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Matrix.one_apply, mul_comm] using hir
  · ext i
    simpa [mulVec, dotProduct] using (mem_zeroSumSubspace_iff _).mp (b i).2

/-- The feasible set `G` is nonempty if and only if `d = 0` or `d + 1 ≤ m`. -/
theorem nonempty_isFeasiblePhi_iff (d m : ℕ) :
    (∃ Φ : Matrix (Fin d) (Fin m) ℝ, IsFeasiblePhi Φ) ↔ d = 0 ∨ d + 1 ≤ m := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    rw [isFeasiblePhi_iff] at hΦ
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hm : 0 < m := by
        by_contra hm0
        rw [Nat.not_lt, Nat.le_zero] at hm0; subst hm0
        have h00 := congrFun (congrFun hΦ.1 ⟨0, hdpos⟩) ⟨0, hdpos⟩
        simp at h00
      let rows : Fin d → zeroSumSubspace m := fun i ↦
        ⟨WithLp.toLp 2 (Φ i), (mem_zeroSumSubspace_iff _).mpr
          (by simpa [mulVec, dotProduct] using congr_fun hΦ.2 i)⟩
      have horth : Orthonormal ℝ rows := by
        rw [orthonormal_iff_ite]
        intro i j
        have hij := congrFun (congrFun hΦ.1 i) j
        simpa [rows, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply, dotProduct,
          Matrix.one_apply, mul_comm] using hij
      have hle := horth.linearIndependent.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_zeroSumSubspace hm] at hle
      omega
  · intro hdm
    rcases hdm with rfl | hdm
    · exact ⟨Matrix.of fun i _ ↦ Fin.elim0 i, (isFeasiblePhi_iff _).mpr
        ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩⟩
    · have hm : 0 < m := by omega
      let b : OrthonormalBasis (Fin (m - 1)) ℝ (zeroSumSubspace m) :=
        (stdOrthonormalBasis ℝ (zeroSumSubspace m)).reindex (finCongr (finrank_zeroSumSubspace hm))
      refine ⟨_, isFeasiblePhi_of_orthonormal (fun i ↦ b ⟨i.1, by omega⟩) ?_⟩
      exact b.orthonormal.comp _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)

/-- Right multiplication by `centerMat m` subtracts the row-wise mean across columns. -/
theorem mul_centerMat_eq_sub_mean {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    Φ * centerMat m =
      Φ - Matrix.replicateCol (Fin m) (fun i ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Φ i j) := by
  by_cases hm : m = 0
  · subst hm; ext i j; exact Fin.elim0 j
  ext i j
  simp only [centerMat_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.replicateCol_apply]
  rw [← Finset.sum_mul, mul_comm]

/-- Every `(R, Φ)` attains the same QMF loss at some feasible `(R', Φ')` with `IsFeasiblePhi Φ'`,
even when `Φ` is rank-deficient, provided `d = 0 ∨ d + 1 ≤ m`. -/
theorem exists_feasiblePhi_qmfLoss_eq {D d m : ℕ} (hdm : d = 0 ∨ d + 1 ≤ m)
    (X : Matrix (Fin D) (Fin m) ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    ∃ R' : Matrix (Fin D) (FeatureIdx d) ℝ, ∃ Φ' : Matrix (Fin d) (Fin m) ℝ,
      IsFeasiblePhi Φ' ∧ qmfLoss X R' Φ' = qmfLoss X R Φ := by
  rcases hdm with rfl | hdm
  · exact ⟨R, Φ, (isFeasiblePhi_iff Φ).mpr
      ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩, rfl⟩
  · have hm : 0 < m := by omega
    let u : Fin d → ℝ := fun i ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Φ i j
    let Φc : Matrix (Fin d) (Fin m) ℝ := Φ * centerMat m
    have hΦ_eq : Φ = Φc + Matrix.replicateCol (Fin m) u := by
      ext i j
      have h1 := congrFun (congrFun (mul_centerMat_eq_sub_mean Φ) i) j
      simp only [Matrix.sub_apply, Matrix.replicateCol_apply] at h1
      change Φ i j = Φc i j + u i
      linarith [h1]
    let rows : Fin d → zeroSumSubspace m := fun i ↦
      ⟨WithLp.toLp 2 (Φc i), (mem_zeroSumSubspace_iff _).mpr (by
        have hmul := congr_fun (by
          rw [← mulVec_mulVec, centerMat_mulVec_ones, mulVec_zero] :
          Φc *ᵥ (fun _ ↦ (1 : ℝ)) = 0) i
        simpa [mulVec, dotProduct] using hmul)⟩
    let W := Submodule.span ℝ (Set.range rows)
    let k := Module.finrank ℝ W
    have hk_le_d : k ≤ d := by
      have hle : Module.finrank ℝ W ≤ Fintype.card (Fin d) := finrank_range_le_card rows
      simpa [k, Fintype.card_fin] using hle
    have hfinV := finrank_zeroSumSubspace hm
    let bW := stdOrthonormalBasis ℝ W
    let s : Set (Fin (m - 1)) := {j | j.1 < k}
    let v : Fin (m - 1) → zeroSumSubspace m :=
      fun j ↦ if hj : j.1 < k then (bW ⟨j.1, hj⟩ : zeroSumSubspace m) else 0
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
      change ⟪v j₁, v j₂⟫_ℝ = if (⟨j₁, hj₁⟩ : s) = ⟨j₂, hj₂⟩ then 1 else 0
      have hv1 : v j₁ = (bW ⟨j₁.1, hj₁⟩ : zeroSumSubspace m) := by
        dsimp only [v]; exact dite_eq_left_of_eq_true (eq_true (show j₁.1 < k from hj₁))
      have hv2 : v j₂ = (bW ⟨j₂.1, hj₂⟩ : zeroSumSubspace m) := by
        dsimp only [v]; exact dite_eq_left_of_eq_true (eq_true (show j₂.1 < k from hj₂))
      rw [hv1, hv2]
      change ⟪bW ⟨j₁.1, hj₁⟩, bW ⟨j₂.1, hj₂⟩⟫_ℝ = _
      rw [(orthonormal_iff_ite.mp bW.orthonormal) ⟨j₁.1, hj₁⟩ ⟨j₂.1, hj₂⟩]
      simp only [Subtype.mk.injEq, Fin.ext_iff]
    obtain ⟨bV, hbV⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hfinV])
    let Φ' : Matrix (Fin d) (Fin m) ℝ :=
      Matrix.of fun l j ↦ (bV ⟨l.1, by omega⟩ : EuclideanSpace ℝ (Fin m)) j
    have hΦ'_feas : IsFeasiblePhi Φ' := isFeasiblePhi_of_orthonormal
      (fun l ↦ bV ⟨l.1, by omega⟩) (bV.orthonormal.comp _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
    let Z0 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i l ↦
      if hl : l.1 < k then ⟪(bW ⟨l.1, hl⟩ : zeroSumSubspace m), rows i⟫_ℝ else 0
    have hZ0 : Φc = Z0 * Φ' := by
      ext i j
      let wi : W := ⟨rows i, Submodule.subset_span ⟨i, rfl⟩⟩
      let proj : W →ₗ[ℝ] ℝ :=
        (EuclideanSpace.projₗ j).comp ((zeroSumSubspace m).subtype.comp W.subtype)
      have hcoord : (∑ a : Fin k, ⟪bW a, wi⟫_ℝ * (bW a : EuclideanSpace ℝ (Fin m)) j) = Φc i j := by
        have hp := congrArg proj (bW.sum_repr' wi)
        rw [map_sum] at hp
        simp_rw [map_smul, smul_eq_mul] at hp
        exact hp
      have hZmul : (Z0 * Φ') i j =
          ∑ l : Fin d, if hl : l.1 < k then ⟪bW ⟨l.1, hl⟩, wi⟫_ℝ *
            (bW ⟨l.1, hl⟩ : EuclideanSpace ℝ (Fin m)) j else 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl : l.1 < k
        · have hbV_eq := hbV ⟨l.1, by omega⟩ hl
          have hv_eq : v ⟨l.1, by omega⟩ = (bW ⟨l.1, hl⟩ : zeroSumSubspace m) := by
            dsimp only [v]; exact dite_eq_left_of_eq_true (eq_true hl)
          have hΦ'eq : Φ' l j = (bW ⟨l.1, hl⟩ : EuclideanSpace ℝ (Fin m)) j := by
            change (bV ⟨l.1, by omega⟩ : EuclideanSpace ℝ (Fin m)) j = _
            rw [hbV_eq, hv_eq]
          have hZ_eq : Z0 i l = ⟪bW ⟨l.1, hl⟩, wi⟫_ℝ := by
            change (if hl' : l.1 < k then
              ⟪(bW ⟨l.1, hl'⟩ : zeroSumSubspace m), rows i⟫_ℝ else 0) = _
            rw [dite_eq_left_of_eq_true (eq_true hl)]
            rfl
          rw [dite_eq_left_of_eq_true (eq_true hl), hZ_eq, hΦ'eq]
        · simp [Z0, hl]
      rw [hZmul, ← hcoord,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin d ↦ l.1 < k)]
      have hzero : (∑ l ∈ Finset.univ.filter (fun l : Fin d ↦ ¬ l.1 < k),
          if hl : l.1 < k then ⟪bW ⟨l.1, hl⟩, wi⟫_ℝ *
            (bW ⟨l.1, hl⟩ : EuclideanSpace ℝ (Fin m)) j else 0) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hnl : ¬ l.1 < k := (Finset.mem_filter.mp hl).2
          simp [hnl]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun a _ ↦ ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
        (fun l hl ↦ ?_)
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hl).2)]
    have hT : liftT Φ = liftAffineMat Z0 u * liftT Φ' := by rw [hΦ_eq, hZ0, liftT_affine]
    exact ⟨R * liftAffineMat Z0 u, Φ', hΦ'_feas, by
      rw [qmfLoss_def, qmfLoss_def, Matrix.mul_assoc, ← hT]⟩

/-- Equality of constrained `\eqref{equ:16}` and unconstrained `\eqref{equ:9}` QMF infima. -/
theorem iInf_constrained_eq_iInf_qmfLoss {D d m : ℕ} (hdm : d = 0 ∨ d + 1 ≤ m)
    (X : Matrix (Fin D) (Fin m) ℝ) :
    (⨅ Φ : {Φ : Matrix (Fin d) (Fin m) ℝ // IsFeasiblePhi Φ}, ⨅ R, qmfLoss X R Φ.1) =
      ⨅ Φ : Matrix (Fin d) (Fin m) ℝ, ⨅ R, qmfLoss X R Φ := by
  have hb1 : BddBelow (Set.range fun Φ : {Φ : Matrix (Fin d) (Fin m) ℝ // IsFeasiblePhi Φ} ↦
      ⨅ R, qmfLoss X R Φ.1) := ⟨0, fun _ ⟨Φ, hΦ⟩ ↦ by
    dsimp only at hΦ; rw [← hΦ, iInf_qmfLoss_eq]; exact frobNormSq_nonneg _⟩
  have hb2 : BddBelow (Set.range fun Φ : Matrix (Fin d) (Fin m) ℝ ↦ ⨅ R, qmfLoss X R Φ) :=
    ⟨0, fun _ ⟨Φ, hΦ⟩ ↦ by dsimp only at hΦ; rw [← hΦ, iInf_qmfLoss_eq]; exact frobNormSq_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun Φ ↦ ?_
    obtain ⟨R', Φ', hΦ', hloss⟩ := exists_feasiblePhi_qmfLoss_eq hdm X (qmfBestR X Φ) Φ
    have hle : (⨅ R, qmfLoss X R Φ') ≤ qmfLoss X (qmfBestR X Φ) Φ := by
      rw [← hloss]; exact ciInf_le (bddBelow_qmfLoss_R X Φ') R'
    rw [qmfLoss_qmfBestR_eq, ← iInf_qmfLoss_eq] at hle
    exact le_trans (ciInf_le hb1 ⟨Φ', hΦ'⟩) hle
  · obtain ⟨Φ0, hΦ0⟩ := (nonempty_isFeasiblePhi_iff d m).mpr hdm
    have : Nonempty {Φ : Matrix (Fin d) (Fin m) ℝ // IsFeasiblePhi Φ} := ⟨⟨Φ0, hΦ0⟩⟩
    exact le_ciInf fun ⟨Φ, _⟩ ↦ ciInf_le hb2 Φ

end Papers.arxiv_2301_12965
