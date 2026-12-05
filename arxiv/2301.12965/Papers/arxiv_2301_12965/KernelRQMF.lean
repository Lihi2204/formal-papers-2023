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

public import Papers.arxiv_2301_12965.Tuning

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Kernel-Weighted RQMF and Adaptive Local-Chart Tuning

Kernel-weighted regularized quadratic matrix factorization (RQMF-K, `\eqref{equ:62}`),
equivalence to weighted Frobenius ridge regression, positive definiteness of the weighted Gram
matrix under global positive weights or feasible local subcharts, closed-form ridge optimality,
sensitivity monotonicity and adaptive tuning `λ = s_{y,h}'^{-1}(-δ)`, and an explicit shared-`δ`
multi-weight non-vacuity witness for Zhai, Chen, and Sun, *Quadratic Matrix Factorization with
Applications to Manifold Learning* (`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `krqmfWeightMat`, `krqmfGram`, `krqmfBestR`, `krqmfSensitivity`,
  `krqmfLoss_eq_trace_weighted`: kernel weight matrix `W = diag(w)`, weighted Gram matrix
  `T(Φ) W T(Φ)ᵀ + λ J Jᵀ`, closed-form weighted ridge update `\eqref{equ:62}`, sensitivity
  `s_{y,h}(λ)`, and weighted trace loss equivalence.
* `krqmfGram_posDef_of_ker`, `krqmfGram_posDef_of_pos`, `krqmfGram_posDef_of_feasible_subchart`,
  `argMin_krqmfLoss_phi_iff`, `krqmfLoss_sub_krqmfBestR`, `krqmfBestR_le`,
  `krqmfBestR_unique_min`: positive definiteness of `krqmfGram` (including local indicator
  charts), separability in `Φ`, and unique closed-form weighted ridge optimality.
* `vecL2NormSq_weighted_cross_mulVec_le`, `krqmfSensitivity_deriv`,
  `existsUnique_krqmf_tuning_param_of_pos`, `existsUnique_krqmf_tuning_param_of_zero_posDef`,
  `krqmf_nonvacuity_witness`: row-space decay bound, sensitivity derivative signs, unique adaptive
  tuning parameter `λ = s_{y,h}'^{-1}(-δ) > 0`, and explicit shared-`δ` witness with `λ₁ ≠ λ₂`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{application}`, `\eqref{equ:62}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix Filter Topology

/-! ### 1. Kernel-Weighted Matrix Ridge Definitions and Equivalence to `\eqref{equ:62}` -/

/-- Diagonal kernel weight matrix `W = diag(w)`. -/
def krqmfWeightMat {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal w

/-- Definitional expansion of `krqmfWeightMat`. -/
theorem krqmfWeightMat_def {m : ℕ} (w : Fin m → ℝ) :
    krqmfWeightMat w = Matrix.diagonal w := by rfl

/-- Entry formula for `krqmfWeightMat`. -/
@[simp]
theorem krqmfWeightMat_apply {m : ℕ} (w : Fin m → ℝ) (i j : Fin m) :
    krqmfWeightMat w i j = if i = j then w i else 0 := by
  rw [krqmfWeightMat_def, Matrix.diagonal_apply]

/-- Symmetry of the diagonal kernel weight matrix `krqmfWeightMat w`. -/
theorem isSymm_krqmfWeightMat {m : ℕ} (w : Fin m → ℝ) : (krqmfWeightMat w).IsSymm := by
  rw [krqmfWeightMat_def, IsSymm, diagonal_transpose]

/-- Hermitian property of `krqmfWeightMat w`. -/
theorem isHermitian_krqmfWeightMat {m : ℕ} (w : Fin m → ℝ) :
    (krqmfWeightMat w).IsHermitian :=
  isSymm_krqmfWeightMat w

/-- Positive semidefiniteness of `krqmfWeightMat w` for nonnegative kernel weights `w ≥ 0`. -/
theorem krqmfWeightMat_posSemidef_of_nonneg {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) : (krqmfWeightMat w).PosSemidef := by
  rw [krqmfWeightMat_def]
  exact PosSemidef.diagonal hw

private lemma diagonal_sqrt_mul_self {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) =
      Matrix.diagonal w := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hw i)

/-- Weighted trace equivalence of `krqmfLoss` `\eqref{equ:62}` for nonnegative weights `w ≥ 0`. -/
theorem krqmfLoss_eq_trace_weighted {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfLoss X w lam R Φ =
      ((X - R * liftT Φ) * Matrix.diagonal w * (X - R * liftT Φ)ᵀ).trace +
        lam * frobNormSq (R * regJ d) := by
  rw [krqmfLoss_def, frobNormSq_eq_trace_mul_transpose, transpose_mul, diagonal_transpose,
    ← Matrix.mul_assoc ((X - R * liftT Φ) * _), Matrix.mul_assoc (X - R * liftT Φ),
    diagonal_sqrt_mul_self hw]

/-- Nonnegativity of `krqmfLoss` when `0 ≤ lam`. -/
theorem krqmfLoss_nonneg {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ krqmfLoss X w lam R Φ := by
  rw [krqmfLoss_def]
  exact add_nonneg (frobNormSq_nonneg _) (mul_nonneg hlam (frobNormSq_nonneg _))

/-- Consistency: unit weights `w = 1` recover the unweighted RQMF loss. -/
theorem krqmfLoss_ones {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfLoss X (fun _ ↦ 1) lam R Φ = rqmfLoss X lam R Φ := by
  simp [krqmfLoss_def, rqmfLoss_def, qmfLoss_def]

/-- Kernel-weighted regularized Gram matrix `T(Φ) W T(Φ)ᵀ + λ J Jᵀ`. -/
def krqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ) :
    Matrix (FeatureIdx d) (FeatureIdx d) ℝ :=
  genGram (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) lam

/-- Definitional expansion of `krqmfGram`. -/
theorem krqmfGram_def {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ) :
    krqmfGram Φ w lam = genGram (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) lam := by rfl

/-- Expanded matrix sum form of `krqmfGram`. -/
theorem krqmfGram_eq_add {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ) :
    krqmfGram Φ w lam =
      liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ) := by
  rw [krqmfGram_def, genGram_def]

/-- Consistency: unit weights `w = 1` recover `rqmfGram`. -/
theorem krqmfGram_ones {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    krqmfGram Φ (fun _ ↦ 1) lam = rqmfGram Φ lam := by
  simp [krqmfGram_eq_add, rqmfGram_def]

private lemma isSymm_weighted_liftT_gram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ)
    (w : Fin m → ℝ) : (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

/-- Symmetry of `krqmfGram Φ w lam`. -/
theorem isSymm_krqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ) :
    (krqmfGram Φ w lam).IsSymm :=
  isSymm_genGram (isSymm_weighted_liftT_gram Φ w) lam

/-- Hermitian property of `krqmfGram Φ w lam`. -/
theorem isHermitian_krqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ)
    (lam : ℝ) : (krqmfGram Φ w lam).IsHermitian :=
  isSymm_krqmfGram Φ w lam

/-- Quadratic form of `krqmfGram Φ w lam`. -/
theorem dotProduct_krqmfGram_mulVec {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (w : Fin m → ℝ)
    (lam : ℝ) (v : FeatureIdx d → ℝ) :
    v ⬝ᵥ (krqmfGram Φ w lam *ᵥ v) =
      (∑ i : Fin m, w i * (((liftT Φ)ᵀ *ᵥ v) i) ^ 2) +
        lam * vecL2NormSq ((regJ d)ᵀ *ᵥ v) := by
  rw [krqmfGram_def, dotProduct_genGram_mulVec]
  congr 1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weighted_liftT_gram_posSemidef {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) :
    (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_weighted_liftT_gram Φ w) fun v ↦ ?_
  have h := dotProduct_krqmfGram_mulVec Φ w 0 v
  rw [krqmfGram_def, genGram_def, zero_smul, add_zero, zero_mul, add_zero] at h
  rw [star_trivial, h]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Positive semidefiniteness of `krqmfGram Φ w lam` for `w ≥ 0` and `λ ≥ 0`. -/
theorem krqmfGram_posSemidef {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) {lam : ℝ} (hlam : 0 ≤ lam) :
    (krqmfGram Φ w lam).PosSemidef :=
  genGram_posSemidef (weighted_liftT_gram_posSemidef Φ hw) hlam

/-- Closed-form kernel-weighted ridge update
`R̃_{y,h}(λ) = X W T(Φ)ᵀ (T(Φ) W T(Φ)ᵀ + λ J Jᵀ)⁻¹`. -/
def krqmfBestR {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin D) (FeatureIdx d) ℝ :=
  X * Matrix.diagonal w * (liftT Φ)ᵀ * (krqmfGram Φ w lam)⁻¹

/-- Definitional expansion of `krqmfBestR`. -/
theorem krqmfBestR_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfBestR X w lam Φ =
      X * Matrix.diagonal w * (liftT Φ)ᵀ * (krqmfGram Φ w lam)⁻¹ := by rfl

/-- Consistency: unit weights `w = 1` recover `rqmfBestR`. -/
theorem krqmfBestR_ones {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfBestR X (fun _ ↦ 1) lam Φ = rqmfBestR X lam Φ := by
  rw [krqmfBestR_def, krqmfGram_ones, rqmfBestR_eq_mul_rqmfGram_inv]
  simp

/-- Kernel-weighted sensitivity function `s_{y,h}(λ) = ‖R̃_{y,h}(λ) J‖_F^2`. -/
def krqmfSensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  frobNormSq (krqmfBestR X w lam Φ * regJ d)

/-- Definitional expansion of `krqmfSensitivity`. -/
theorem krqmfSensitivity_def {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    krqmfSensitivity X w Φ lam = frobNormSq (krqmfBestR X w lam Φ * regJ d) := by rfl

/-- Nonnegativity of `krqmfSensitivity`. -/
theorem krqmfSensitivity_nonneg {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) : 0 ≤ krqmfSensitivity X w Φ lam :=
  frobNormSq_nonneg _

/-- Specialization `krqmfSensitivity` = `genSensitivity` with `A = X W T(Φ)ᵀ` and
`G₀ = T(Φ) W T(Φ)ᵀ`. -/
theorem krqmfSensitivity_eq_genSensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    krqmfSensitivity X w Φ lam =
      genSensitivity (X * Matrix.diagonal w * (liftT Φ)ᵀ)
        (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) lam := by
  rw [krqmfSensitivity_def, krqmfBestR_def, krqmfGram_def, genSensitivity_def]

/-- Consistency: unit weights `w = 1` recover `sensitivity`. -/
theorem krqmfSensitivity_ones {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    krqmfSensitivity X (fun _ ↦ 1) Φ lam = sensitivity X Φ lam := by
  rw [krqmfSensitivity_def, krqmfBestR_ones, sensitivity_def]

/-! ### 2. Positive Definiteness of `krqmfGram` and Weighted Ridge Optimality -/

/-- Positive definiteness of `krqmfGram` from trivial joint kernel on the support of `w` and
`regJ d`. -/
theorem krqmfGram_posDef_of_ker {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) {lam : ℝ} (hlam : 0 < lam)
    (hker : ∀ v : FeatureIdx d → ℝ,
      (∀ i : Fin m, w i ≠ 0 → ((liftT Φ)ᵀ *ᵥ v) i = 0) →
      (regJ d)ᵀ *ᵥ v = 0 → v = 0) :
    (krqmfGram Φ w lam).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_krqmfGram Φ w lam) fun v hv ↦ ?_
  rw [star_trivial]
  refine lt_of_le_of_ne ?_ fun h0 ↦ hv ?_
  · rw [dotProduct_krqmfGram_mulVec]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
      (mul_nonneg hlam.le (vecL2NormSq_nonneg _))
  · have hsum0 : (∑ i : Fin m, w i * (((liftT Φ)ᵀ *ᵥ v) i) ^ 2) +
        lam * vecL2NormSq ((regJ d)ᵀ *ᵥ v) = 0 := by
      rw [← dotProduct_krqmfGram_mulVec]; exact h0.symm
    have hs_nn : ∀ i : Fin m, 0 ≤ w i * (((liftT Φ)ᵀ *ᵥ v) i) ^ 2 := fun i ↦
      mul_nonneg (hw i) (sq_nonneg _)
    have h1 : ∑ i : Fin m, w i * (((liftT Φ)ᵀ *ᵥ v) i) ^ 2 = 0 := by
      have ha : (0 : ℝ) ≤ ∑ i : Fin m, w i * (((liftT Φ)ᵀ *ᵥ v) i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ hs_nn i
      have hb := mul_nonneg hlam.le (vecL2NormSq_nonneg ((regJ d)ᵀ *ᵥ v))
      linarith
    have h2 : lam * vecL2NormSq ((regJ d)ᵀ *ᵥ v) = 0 := by linarith
    refine hker v (fun i hwi ↦ ?_)
      ((vecL2NormSq_eq_zero_iff _).mp ((mul_eq_zero.mp h2).resolve_left hlam.ne'))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hs_nn j).mp h1 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left hwi)

/-- Positive definiteness of `krqmfGram` for strictly positive weights (`0 < w i`, e.g. Gaussian
kernel), feasible `Φ`, `0 < m`, and `0 < lam`. -/
theorem krqmfGram_posDef_of_pos {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ)
    (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i) {lam : ℝ} (hlam : 0 < lam) :
    (krqmfGram Φ w lam).PosDef := by
  refine krqmfGram_posDef_of_ker Φ (fun i ↦ (hw i).le) hlam fun v hT hJ ↦ ?_
  have hM := rqmfGram_posDef hΦ hm hlam
  by_contra hv
  have hpos := hM.dotProduct_mulVec_pos hv
  have hT0 : (liftT Φ)ᵀ *ᵥ v = 0 := funext fun i ↦ hT i (hw i).ne'
  simp only [star_trivial, dotProduct_rqmfGram_mulVec, hT0, hJ, vecL2NormSq_zero, mul_zero,
    add_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Dimension-positive variant of `krqmfGram_posDef_of_pos`, replacing `0 < m` with `0 < d`. -/
theorem krqmfGram_posDef_of_pos_dim {d m : ℕ} (hd : 0 < d) {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 < w i) {lam : ℝ}
    (hlam : 0 < lam) : (krqmfGram Φ w lam).PosDef :=
  krqmfGram_posDef_of_pos hΦ (pos_of_isFeasiblePhi_of_pos hd hΦ) hw hlam

/-- Positive definiteness of `krqmfGram` for nonnegative weights that are strictly positive on a
nonempty local chart `S` whose restricted coordinates `Φ_S` satisfy `Φ_S Φ_Sᵀ = I` and `Φ_S 1 = 0`
(covering indicator kernels `K_h(x, y) = 1_{‖x - y‖ ≤ a}`). -/
theorem krqmfGram_posDef_of_feasible_subchart {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw_nonneg : ∀ i : Fin m, 0 ≤ w i) (S : Finset (Fin m))
    (hS : S.Nonempty) (hw_S : ∀ i ∈ S, 0 < w i)
    (h_orth : (Matrix.of fun i (s : S) ↦ Φ i s.1) *
      (Matrix.of fun i (s : S) ↦ Φ i s.1)ᵀ = 1)
    (h_center : (Matrix.of fun i (s : S) ↦ Φ i s.1) *ᵥ (fun _ ↦ 1) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (krqmfGram Φ w lam).PosDef := by
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let Φ_sub : Matrix (Fin d) (Fin S.card) ℝ := Matrix.of fun i k ↦ Φ i (e.symm k).1
  have hfeas : IsFeasiblePhi Φ_sub := by
    rw [isFeasiblePhi_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun h_orth i) j
      simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply] at hij ⊢
      rw [← hij]; exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
    · ext i
      have hi := congrFun h_center i
      simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at hi ⊢
      rw [← hi]; exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
  have hM := rqmfGram_posDef hfeas hS.card_pos hlam
  refine krqmfGram_posDef_of_ker Φ hw_nonneg hlam fun v hT hJ ↦ ?_
  have hT_sub : (liftT Φ_sub)ᵀ *ᵥ v = 0 := by
    ext k
    have hs : ((liftT Φ)ᵀ *ᵥ v) (e.symm k).1 = 0 :=
      hT (e.symm k).1 (hw_S (e.symm k).1 (e.symm k).2).ne'
    simpa [mulVec, dotProduct, transpose_apply, liftT_def, Φ_sub] using hs
  by_contra hv
  have hpos := hM.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct_rqmfGram_mulVec, hT_sub, hJ, vecL2NormSq_zero, mul_zero,
    add_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Separability: minimizing `krqmfLoss X w lam R ·` in `Φ` is equivalent to minimizing the
weighted squared Frobenius reconstruction error. -/
theorem argMin_krqmfLoss_phi_iff {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (w : Fin m → ℝ)
    (lam : ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      krqmfLoss X w lam R Φtilde ≤ krqmfLoss X w lam R Ψ') ↔
      ∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
        frobNormSq ((X - R * liftT Φtilde) * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) ≤
          frobNormSq ((X - R * liftT Ψ') * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) := by
  simp only [krqmfLoss_def, add_le_add_iff_right]

/-- Exact quadratic completion identity around `krqmfBestR` for `w ≥ 0`. -/
theorem krqmfLoss_sub_krqmfBestR {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) (lam : ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (hunit : IsUnit (krqmfGram Φ w lam)) :
    krqmfLoss X w lam R Φ - krqmfLoss X w lam (krqmfBestR X w lam Φ) Φ =
      ((R - krqmfBestR X w lam Φ) * krqmfGram Φ w lam *
        (R - krqmfBestR X w lam Φ)ᵀ).trace := by
  have h := weighted_ridge_sub_opt X (liftT Φ) (Matrix.diagonal w)
    (by simpa only [krqmfWeightMat_def] using isSymm_krqmfWeightMat w) lam R
    (by simpa [krqmfGram_eq_add] using hunit)
  simpa [krqmfLoss_eq_trace_weighted X hw, krqmfGram_eq_add, krqmfBestR_def] using h

/-- Closed-form optimality for `\eqref{equ:62}`: `krqmfBestR X w lam Φ` minimizes
`R ↦ krqmfLoss X w lam R Φ` whenever `w ≥ 0` and `(krqmfGram Φ w lam).PosDef`. -/
theorem krqmfBestR_le {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) (lam : ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (hM : (krqmfGram Φ w lam).PosDef) :
    krqmfLoss X w lam (krqmfBestR X w lam Φ) Φ ≤ krqmfLoss X w lam R Φ := by
  have hdiff := krqmfLoss_sub_krqmfBestR X hw lam R Φ hM.isUnit
  have hnn := trace_mul_posDef_mul_transpose_nonneg (R - krqmfBestR X w lam Φ) hM
  linarith

/-- Uniqueness of the closed-form weighted ridge minimizer `krqmfBestR`. -/
theorem krqmfBestR_unique_min {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i : Fin m, 0 ≤ w i) (lam : ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (hM : (krqmfGram Φ w lam).PosDef) :
    krqmfLoss X w lam R Φ = krqmfLoss X w lam (krqmfBestR X w lam Φ) Φ ↔
      R = krqmfBestR X w lam Φ := by
  have hdiff := krqmfLoss_sub_krqmfBestR X hw lam R Φ hM.isUnit
  constructor
  · intro heq
    by_contra hne
    have hpos := (trace_mul_posDef_mul_transpose_pos_iff (R - krqmfBestR X w lam Φ) hM).mpr
      (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl; rfl

/-! ### 3. Sensitivity Monotonicity, Adaptive Tuning, and Non-Vacuity Witness -/

/-- Row-space decay bound for weighted Gram matrices when `w ≥ 0`:
`‖(X W T(Φ)ᵀ) u‖_2^2 ≤ ‖X W^{1/2}‖_F^2 (uᵀ (T(Φ) W T(Φ)ᵀ) u)`. -/
theorem vecL2NormSq_weighted_cross_mulVec_le {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (u : FeatureIdx d → ℝ) :
    vecL2NormSq ((X * Matrix.diagonal w * (liftT Φ)ᵀ) *ᵥ u) ≤
      frobNormSq (X * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) *
        (u ⬝ᵥ ((liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) *ᵥ u)) := by
  let S := Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  let B := X * S
  let E := liftT Φ * S
  have hD : S * Sᵀ = Matrix.diagonal w := by
    simp only [S, diagonal_transpose]; exact diagonal_sqrt_mul_self hw
  have hBE : B * Eᵀ = X * Matrix.diagonal w * (liftT Φ)ᵀ := by
    simp only [B, E, transpose_mul]
    rw [Matrix.mul_assoc X, ← Matrix.mul_assoc S, hD, ← Matrix.mul_assoc]
  have hEE : E * Eᵀ = liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ := by
    simp only [E, transpose_mul]
    rw [Matrix.mul_assoc (liftT Φ), ← Matrix.mul_assoc S, hD, ← Matrix.mul_assoc]
  rw [← hBE, ← hEE, ← mulVec_mulVec u B Eᵀ, ← mulVec_mulVec u E Eᵀ, dotProduct_mulVec,
    ← mulVec_transpose, ← vecL2NormSq_eq_dotProduct]
  exact vecL2NormSq_mulVec_le B (Eᵀ *ᵥ u)

/-- Existential form of the weighted row-space decay bound for `w ≥ 0`. -/
theorem exists_bound_vecL2NormSq_weighted_mul_transpose {D d m : ℕ}
    (X : Matrix (Fin D) (Fin m) ℝ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : FeatureIdx d → ℝ,
        vecL2NormSq ((X * Matrix.diagonal w * (liftT Φ)ᵀ) *ᵥ u) ≤
          C * (u ⬝ᵥ ((liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) *ᵥ u)) :=
  ⟨_, frobNormSq_nonneg _, fun u ↦ vecL2NormSq_weighted_cross_mulVec_le X hw Φ u⟩

private lemma krqmfSensitivity_eq_fun {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    krqmfSensitivity X w Φ =
      genSensitivity (X * Matrix.diagonal w * (liftT Φ)ᵀ)
        (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) :=
  funext fun lam ↦ krqmfSensitivity_eq_genSensitivity X w Φ lam

/-- First derivative formula for `krqmfSensitivity X w Φ` on the positive-definite locus. -/
theorem hasDerivAt_krqmfSensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) {Φ : Matrix (Fin d) (Fin m) ℝ} {lam₀ : ℝ}
    (hM₀ : (krqmfGram Φ w lam₀).PosDef) :
    let Y := krqmfBestR X w lam₀ Φ * regJ d
    let P := (regJ d)ᵀ * (krqmfGram Φ w lam₀)⁻¹ * regJ d
    HasDerivAt (krqmfSensitivity X w Φ) (-2 * (Y * P * Yᵀ).trace) lam₀ := by
  intro Y P
  rw [krqmfSensitivity_eq_fun]
  exact hasDerivAt_genSensitivity (X * Matrix.diagonal w * (liftT Φ)ᵀ)
    (by rwa [← krqmfGram_def])

/-- Second derivative formula for `krqmfSensitivity X w Φ` on the positive-definite locus. -/
theorem hasDerivAt_deriv_krqmfSensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) {Φ : Matrix (Fin d) (Fin m) ℝ} {lam₀ : ℝ}
    (hM₀ : (krqmfGram Φ w lam₀).PosDef) :
    let Y := krqmfBestR X w lam₀ Φ * regJ d
    let P := (regJ d)ᵀ * (krqmfGram Φ w lam₀)⁻¹ * regJ d
    HasDerivAt (deriv (krqmfSensitivity X w Φ)) (6 * (Y * (P * P) * Yᵀ).trace) lam₀ := by
  intro Y P
  rw [krqmfSensitivity_eq_fun]
  exact hasDerivAt_deriv_genSensitivity (X * Matrix.diagonal w * (liftT Φ)ᵀ)
    (by rwa [← krqmfGram_def])

/-- First and second derivative signs of `krqmfSensitivity X w Φ` whenever
`(krqmfGram Φ w lam).PosDef`, with strict signs when `0 < krqmfSensitivity X w Φ lam`. -/
theorem krqmfSensitivity_deriv {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) {Φ : Matrix (Fin d) (Fin m) ℝ} {lam : ℝ}
    (hM : (krqmfGram Φ w lam).PosDef) :
    deriv (krqmfSensitivity X w Φ) lam ≤ 0 ∧
    0 ≤ deriv (deriv (krqmfSensitivity X w Φ)) lam ∧
    (0 < krqmfSensitivity X w Φ lam →
      deriv (krqmfSensitivity X w Φ) lam < 0 ∧
      0 < deriv (deriv (krqmfSensitivity X w Φ)) lam) := by
  rw [krqmfSensitivity_eq_fun]
  have hM' : (genGram (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) lam).PosDef := by
    rwa [← krqmfGram_def]
  exact ⟨deriv_genSensitivity_nonpos _ hM', deriv_deriv_genSensitivity_nonneg _ hM', fun hs ↦
    ⟨deriv_genSensitivity_neg_of_pos _ hM' hs, deriv_deriv_genSensitivity_pos_of_pos _ hM' hs⟩⟩

/-- Strict monotonicity of `s'_{y,h}` on `(0, +∞)` when `krqmfGram` is positive definite on
`(0, +∞)` and `s_{y,h}(λ₀) > 0` at some `λ₀ > 0`. -/
theorem strictMonoOn_deriv_krqmfSensitivity_Ioi {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (w : Fin m → ℝ) {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hM : ∀ lam > 0, (krqmfGram Φ w lam).PosDef) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hs : 0 < krqmfSensitivity X w Φ lam₀) :
    StrictMonoOn (deriv (krqmfSensitivity X w Φ)) (Set.Ioi 0) := by
  rw [krqmfSensitivity_eq_fun]
  rw [krqmfSensitivity_eq_genSensitivity] at hs
  exact strictMonoOn_deriv_genSensitivity_Ioi _
    (fun lam hlam ↦ by rw [← krqmfGram_def]; exact hM lam hlam) ⟨lam₀, hlam₀, hs⟩

/-- Asymptotic decay `s'_{y,h}(λ) → 0` as `λ → +∞` when `w ≥ 0` and `krqmfGram` is eventually
positive definite. -/
theorem tendsto_deriv_krqmfSensitivity_atTop {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (hM : ∀ᶠ lam in atTop, (krqmfGram Φ w lam).PosDef) :
    Tendsto (deriv (krqmfSensitivity X w Φ)) atTop (𝓝 0) := by
  rw [krqmfSensitivity_eq_fun]
  exact tendsto_deriv_genSensitivity_atTop _ (weighted_liftT_gram_posSemidef Φ hw)
    (exists_bound_vecL2NormSq_weighted_mul_transpose X hw Φ)
    (by filter_upwards [hM] with lam hlam; rwa [← krqmfGram_def])

/-- Unique adaptive tuning root `λ = s_{y,h}'⁻¹(-δ) > 0` for any `δ ∈ (0, -s'_{y,h}(λ₀))`. -/
theorem existsUnique_krqmf_tuning_param_of_pos {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i) {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hM : ∀ lam > 0, (krqmfGram Φ w lam).PosDef) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hs : 0 < krqmfSensitivity X w Φ lam₀)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w Φ) lam₀)) :
    ∃! lam ∈ Set.Ioi 0, deriv (krqmfSensitivity X w Φ) lam = -delta := by
  rw [krqmfSensitivity_eq_fun] at hdelta ⊢
  rw [krqmfSensitivity_eq_genSensitivity] at hs
  exact existsUnique_tuning_param_of_genGram _ (weighted_liftT_gram_posSemidef Φ hw)
    (exists_bound_vecL2NormSq_weighted_mul_transpose X hw Φ)
    (fun lam hlam ↦ by rw [← krqmfGram_def]; exact hM lam hlam) hlam₀ hs hdelta

/-- Unique adaptive tuning root `λ = s_{y,h}'⁻¹(-δ) > 0` for every `δ ∈ (0, -s'_{y,h}(0))`
when `krqmfGram Φ w 0` is positive definite and `s_{y,h}(0) > 0`. -/
theorem existsUnique_krqmf_tuning_param_of_zero_posDef {D d m : ℕ}
    (X : Matrix (Fin D) (Fin m) ℝ) {w : Fin m → ℝ} (hw : ∀ i : Fin m, 0 ≤ w i)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hM0 : (krqmfGram Φ w 0).PosDef)
    (hs : 0 < krqmfSensitivity X w Φ 0) :
    deriv (krqmfSensitivity X w Φ) 0 < 0 ∧
    ∀ delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w Φ) 0),
      ∃! lam ∈ Set.Ioi 0, deriv (krqmfSensitivity X w Φ) lam = -delta := by
  have hs' : 0 < genSensitivity (X * Matrix.diagonal w * (liftT Φ)ᵀ)
      (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) 0 := by
    rwa [← krqmfSensitivity_eq_genSensitivity]
  have hM0' : (genGram (liftT Φ * Matrix.diagonal w * (liftT Φ)ᵀ) 0).PosDef := by
    rwa [← krqmfGram_def]
  refine ⟨?_, fun delta hdelta ↦ ?_⟩
  · rw [krqmfSensitivity_eq_fun]
    exact deriv_genSensitivity_neg_of_pos _ hM0' hs'
  · rw [krqmfSensitivity_eq_fun] at hdelta ⊢
    exact existsUnique_tuning_param_of_genGram_posDef _ (weighted_liftT_gram_posSemidef Φ hw)
      (exists_bound_vecL2NormSq_weighted_mul_transpose X hw Φ) hM0' hs' hdelta

private noncomputable def witnessPhi0 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![1 / 10, -(1 / 10), 7 / 10, -(7 / 10)]]

private noncomputable def witnessX0 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![-1, -1, 1, 1]]

private lemma witness_isFeasiblePhi : IsFeasiblePhi witnessPhi0 := by
  rw [isFeasiblePhi_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [witnessPhi0, Matrix.transpose_apply]; norm_num
  · ext i; fin_cases i
    simp [witnessPhi0, mulVec, dotProduct, Fin.sum_univ_four]

private lemma witness_liftT_ker_eq_zero (v : FeatureIdx 1 → ℝ)
    (hv : (liftT witnessPhi0)ᵀ *ᵥ v = 0) : v = 0 := by
  let q0 : QuadIdx 1 := ⟨(0, 0), le_rfl⟩
  have hq_uniq : ∀ q : QuadIdx 1, q = q0 := fun ⟨⟨a, b⟩, _⟩ ↦
    Subtype.ext (Prod.ext (Fin.eq_zero a) (Fin.eq_zero b))
  have hc : ∀ j : Fin 4, v (Sum.inl 0) + witnessPhi0 0 j * v (Sum.inr (Sum.inl 0)) +
      (witnessPhi0 0 j * witnessPhi0 0 j) * v (Sum.inr (Sum.inr q0)) = 0 := fun j ↦ by
    have h := congrFun hv j
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      liftT_inl, one_mul, liftT_inr_inl, liftT_inr_inr, Pi.zero_apply] at h
    rw [show (∑ q : QuadIdx 1, Psi witnessPhi0 q j * v (Sum.inr (Sum.inr q))) =
        (witnessPhi0 0 j * witnessPhi0 0 j) * v (Sum.inr (Sum.inr q0)) by
      rw [Finset.sum_eq_single q0 (fun q _ hq ↦ absurd (hq_uniq q) hq)
        (fun hm ↦ absurd (Finset.mem_univ q0) hm)]; simp [q0, Psi_apply]] at h
    linarith
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  rw [show witnessPhi0 0 0 = 1 / 10 from rfl] at hc0
  rw [show witnessPhi0 0 1 = -(1 / 10) from rfl] at hc1
  rw [show witnessPhi0 0 2 = 7 / 10 from rfl] at hc2
  ext idx
  rcases idx with i | i | q
  · rw [Fin.eq_zero i]; change v (Sum.inl 0) = 0; linarith
  · rw [Fin.eq_zero i]; change v (Sum.inr (Sum.inl 0)) = 0; linarith
  · rw [hq_uniq q]; change v (Sum.inr (Sum.inr q0)) = 0; linarith

private lemma witness_krqmfGram_zero_posDef {c : ℝ} (hc : 0 < c) :
    (krqmfGram witnessPhi0 (fun _ ↦ c) 0).PosDef := by
  refine (krqmfGram_posSemidef witnessPhi0 (fun _ ↦ hc.le) le_rfl).posDef_iff_mulVec_injective.mpr
    fun u v huv ↦ ?_
  let z : FeatureIdx 1 → ℝ := u - v
  have hzq : z ⬝ᵥ (krqmfGram witnessPhi0 (fun _ ↦ c) 0 *ᵥ z) = 0 := by
    rw [show krqmfGram witnessPhi0 (fun _ ↦ c) 0 *ᵥ z = 0 by rw [mulVec_sub, huv, sub_self],
      dotProduct_zero]
  rw [dotProduct_krqmfGram_mulVec, zero_mul, add_zero, ← Finset.mul_sum,
    ← vecL2NormSq_def] at hzq
  have hz0 : (liftT witnessPhi0)ᵀ *ᵥ z = 0 :=
    (vecL2NormSq_eq_zero_iff _).mp ((mul_eq_zero.mp hzq).resolve_left hc.ne')
  exact sub_eq_zero.mp (witness_liftT_ker_eq_zero z hz0)

private lemma witness_krqmfSensitivity_eq {c lam : ℝ} (hc : 0 < c)
    (hden : 0 < 144 * c / 625 + lam) :
    krqmfSensitivity witnessX0 (fun _ ↦ c) witnessPhi0 lam =
      ((24 * c / 25) / (144 * c / 625 + lam)) ^ 2 := by
  let i0 : FeatureIdx 1 := Sum.inl 0
  let i1 : FeatureIdx 1 := Sum.inr (Sum.inl 0)
  let q0 : QuadIdx 1 := ⟨(0, 0), le_rfl⟩
  let i2 : FeatureIdx 1 := Sum.inr (Sum.inr q0)
  let den : ℝ := 144 * c / 625 + lam
  have hden' : den ≠ 0 := hden.ne'
  let G : Matrix (FeatureIdx 1) (FeatureIdx 1) ℝ := krqmfGram witnessPhi0 (fun _ ↦ c) lam
  let Minv : Matrix (FeatureIdx 1) (FeatureIdx 1) ℝ := Matrix.of fun a b ↦
    if a = i0 ∧ b = i0 then (den + c / 4) / (4 * c * den)
    else if (a = i0 ∧ b = i2) ∨ (a = i2 ∧ b = i0) then -(1 / (4 * den))
    else if a = i1 ∧ b = i1 then 1 / c
    else if a = i2 ∧ b = i2 then 1 / den
    else 0
  have hq_uniq : ∀ q : QuadIdx 1, q = q0 := fun ⟨⟨a, b⟩, _⟩ ↦
    Subtype.ext (Prod.ext (Fin.eq_zero a) (Fin.eq_zero b))
  have hsum_feat : ∀ f : FeatureIdx 1 → ℝ,
      (∑ x : FeatureIdx 1, f x) = f i0 + f i1 + f i2 := fun f ↦ by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single q0 (fun q _ hne ↦ absurd (hq_uniq q) hne)
      (fun hm ↦ absurd (Finset.mem_univ q0) hm), add_assoc]
  have hdiag : Matrix.diagonal (fun _ : Fin 4 ↦ c) = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hG_def : G = c • (liftT witnessPhi0 * (liftT witnessPhi0)ᵀ) +
      lam • (regJ 1 * (regJ 1)ᵀ) := by
    simp only [G, krqmfGram_eq_add, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hp : witnessPhi0 0 0 = 1 / 10 ∧ witnessPhi0 0 1 = -(1 / 10) ∧
      witnessPhi0 0 2 = 7 / 10 ∧ witnessPhi0 0 3 = -(7 / 10) := ⟨rfl, rfl, rfl, rfl⟩
  have hx : witnessX0 0 0 = -1 ∧ witnessX0 0 1 = -1 ∧
      witnessX0 0 2 = 1 ∧ witnessX0 0 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hne01 : i0 ≠ i1 := by decide
  have hne02 : i0 ≠ i2 := by decide
  have hne12 : i1 ≠ i2 := by decide
  have hJ_ent : ∀ a b : FeatureIdx 1,
      (regJ 1 * (regJ 1)ᵀ) a b = if a = i2 ∧ b = i2 then 1 else 0 := fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single q0 (fun q _ hne ↦ absurd (hq_uniq q) hne)
      (fun hm ↦ absurd (Finset.mem_univ q0) hm)]
    rcases a with ia | ia | qa <;> rcases b with ib | ib | qb <;>
      simp [i2, q0, Fin.eq_zero, hq_uniq]
  have hG_ent : G i0 i0 = 4 * c ∧ G i0 i1 = 0 ∧ G i0 i2 = c ∧
      G i1 i1 = c ∧ G i1 i2 = 0 ∧ G i2 i2 = den + c / 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hG_def]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ_ent, Matrix.mul_apply,
          Fin.sum_univ_four, transpose_apply, liftT_inl, liftT_inr_inl, liftT_inr_inr, Psi_apply,
          hne02, hne12, false_and, and_self, ↓reduceIte, i0, i1, i2, q0,
          hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, den]
        ring
  have hG_symm : ∀ a b : FeatureIdx 1, G b a = G a b := fun a b ↦
    (isSymm_krqmfGram witnessPhi0 (fun _ ↦ c) lam).apply a b
  have hGM : G * Minv = 1 := by
    ext a b
    rw [Matrix.mul_apply, hsum_feat]
    have hidx : ∀ x : FeatureIdx 1, x = i0 ∨ x = i1 ∨ x = i2 := fun x ↦ by
      rcases x with ix | ix | qx
      · exact Or.inl (congrArg Sum.inl (Fin.eq_zero ix))
      · exact Or.inr (Or.inl (congrArg (Sum.inr ∘ Sum.inl) (Fin.eq_zero ix)))
      · exact Or.inr (Or.inr (congrArg (Sum.inr ∘ Sum.inr) (hq_uniq qx)))
    rcases hidx a with rfl | rfl | rfl <;> rcases hidx b with rfl | rfl | rfl
    all_goals
      simp [Minv, of_apply, hne01, hne01.symm, hne02, hne02.symm, hne12, hne12.symm,
        hG_symm i0 i1, hG_symm i0 i2, hG_symm i1 i2, hG_ent.1, hG_ent.2.1, hG_ent.2.2.1,
        hG_ent.2.2.2.1, hG_ent.2.2.2.2.1, hG_ent.2.2.2.2.2]
    all_goals field_simp [hc.ne', hden']
    all_goals ring
  let A := witnessX0 * Matrix.diagonal (fun _ ↦ c) * (liftT witnessPhi0)ᵀ
  have hA0 : A 0 i0 = 0 ∧ A 0 i1 = 0 ∧ A 0 i2 = 24 * c / 25 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [A, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, liftT_inl,
          liftT_inr_inl, liftT_inr_inr, Psi_apply, i0, i1, i2, q0, hx.1, hx.2.1, hx.2.2.1,
          hx.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
        ring
  have hR0q : (krqmfBestR witnessX0 (fun _ ↦ c) lam witnessPhi0 * regJ 1) 0 q0 =
      (24 * c / 25) / den := by
    rw [krqmfBestR_def, show krqmfGram witnessPhi0 (fun _ ↦ c) lam = G from rfl,
      inv_eq_right_inv hGM]
    change (A * Minv * regJ 1) 0 q0 = (24 * c / 25) / den
    rw [Matrix.mul_apply, hsum_feat]
    simp only [i0, i1, i2, regJ_inl, regJ_inr_inl, regJ_inr_inr, Matrix.one_apply_eq,
      mul_zero, zero_add, mul_one]
    rw [Matrix.mul_apply, hsum_feat, show (Sum.inr (Sum.inr q0) : FeatureIdx 1) = i2 from rfl,
      hA0.1, hA0.2.1, hA0.2.2]
    simp [Minv, of_apply, hne02.symm, hne12.symm]
    ring
  rw [krqmfSensitivity_def, frobNormSq_def, Fin.sum_univ_one,
    Finset.sum_eq_single q0 (fun q _ hne ↦ absurd (hq_uniq q) hne)
      (fun hm ↦ absurd (Finset.mem_univ q0) hm), hR0q]

private lemma witness_deriv_eq {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) :
    deriv (krqmfSensitivity witnessX0 (fun _ ↦ c) witnessPhi0) lam =
      -2 * (24 * c / 25) ^ 2 / (144 * c / 625 + lam) ^ 3 := by
  have hopen : IsOpen {t : ℝ | 0 < 144 * c / 625 + t} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hmem : 0 < 144 * c / 625 + lam := by linarith
  have hev : krqmfSensitivity witnessX0 (fun _ ↦ c) witnessPhi0 =ᶠ[𝓝 lam]
      fun t ↦ ((24 * c / 25) / (144 * c / 625 + t)) ^ 2 := by
    filter_upwards [hopen.mem_nhds hmem] with t ht
    exact witness_krqmfSensitivity_eq hc ht
  have hd_lin : HasDerivAt (fun t ↦ 144 * c / 625 + t) 1 lam := by
    simpa using (hasDerivAt_id lam).const_add (144 * c / 625)
  have hd_frac := (hasDerivAt_const lam (24 * c / 25)).div hd_lin hmem.ne'
  rw [((hd_frac.pow 2).congr_of_eventuallyEq hev).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.div_apply]
  field_simp [hmem.ne']
  ring

/-- Explicit concrete non-vacuity witness (`D = 1, d = 1, m = 4`) with curved dataset `X`,
feasible embedding `Φ₀`, two distinct strictly positive kernel weight vectors `w₁ ≡ 1`, `w₂ ≡ 8`,
and shared sensitivity slope threshold `δ = -s'_{w₁}(0) / 10`, yielding distinct unique adaptive
tuning parameters `λ₁ ≠ λ₂` in `(0, +∞)` solving `s'_{w_k}(λ_k) = -δ`. -/
theorem krqmf_nonvacuity_witness :
    let Φ₀ : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of ![![1 / 10, -(1 / 10), 7 / 10, -(7 / 10)]]
    let X : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![-1, -1, 1, 1]]
    let w₁ : Fin 4 → ℝ := fun _ ↦ 1
    let w₂ : Fin 4 → ℝ := fun _ ↦ 8
    let delta : ℝ := (-deriv (krqmfSensitivity X w₁ Φ₀) 0) / 10
    IsFeasiblePhi Φ₀ ∧ (∀ i : Fin 4, 0 < w₁ i) ∧ (∀ i : Fin 4, 0 < w₂ i) ∧
    (krqmfGram Φ₀ w₁ 0).PosDef ∧ (krqmfGram Φ₀ w₂ 0).PosDef ∧
    0 < krqmfSensitivity X w₁ Φ₀ 0 ∧ 0 < krqmfSensitivity X w₂ Φ₀ 0 ∧
    delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w₁ Φ₀) 0) ∧
    delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w₂ Φ₀) 0) ∧
    ∃ lam₁ ∈ Set.Ioi 0, ∃ lam₂ ∈ Set.Ioi 0, lam₁ ≠ lam₂ ∧
      (deriv (krqmfSensitivity X w₁ Φ₀) lam₁ = -delta ∧
        ∀ lam' ∈ Set.Ioi 0, deriv (krqmfSensitivity X w₁ Φ₀) lam' = -delta → lam' = lam₁) ∧
      (deriv (krqmfSensitivity X w₂ Φ₀) lam₂ = -delta ∧
        ∀ lam' ∈ Set.Ioi 0, deriv (krqmfSensitivity X w₂ Φ₀) lam' = -delta → lam' = lam₂) := by
  intro Φ₀ X w₁ w₂ delta
  have hΦ : Φ₀ = witnessPhi0 := rfl
  have hX : X = witnessX0 := rfl
  have hw1 : ∀ i : Fin 4, 0 < w₁ i := fun _ ↦ zero_lt_one
  have hw2 : ∀ i : Fin 4, 0 < w₂ i := fun _ ↦ by norm_num
  have hM1 : (krqmfGram Φ₀ w₁ 0).PosDef := witness_krqmfGram_zero_posDef zero_lt_one
  have hM2 : (krqmfGram Φ₀ w₂ 0).PosDef := witness_krqmfGram_zero_posDef (by norm_num)
  have hs1 : 0 < krqmfSensitivity X w₁ Φ₀ 0 := by
    rw [hX, hΦ, show w₁ = fun _ ↦ (1 : ℝ) from rfl,
      witness_krqmfSensitivity_eq zero_lt_one (by norm_num)]
    norm_num
  have hs2 : 0 < krqmfSensitivity X w₂ Φ₀ 0 := by
    rw [hX, hΦ, show w₂ = fun _ ↦ (8 : ℝ) from rfl,
      witness_krqmfSensitivity_eq (by norm_num) (by norm_num)]
    norm_num
  have hd1_0 : deriv (krqmfSensitivity X w₁ Φ₀) 0 =
      -2 * (24 / 25 : ℝ) ^ 2 / (144 / 625 : ℝ) ^ 3 := by
    rw [hX, hΦ, show w₁ = fun _ ↦ (1 : ℝ) from rfl, witness_deriv_eq zero_lt_one le_rfl]
    norm_num
  have hd2_0 : deriv (krqmfSensitivity X w₂ Φ₀) 0 =
      (1 / 8 : ℝ) * deriv (krqmfSensitivity X w₁ Φ₀) 0 := by
    rw [hd1_0, hX, hΦ, show w₂ = fun _ ↦ (8 : ℝ) from rfl,
      witness_deriv_eq (by norm_num) le_rfl]
    norm_num
  have hneg1 : 0 < -deriv (krqmfSensitivity X w₁ Φ₀) 0 := by rw [hd1_0]; norm_num
  have hdelta1 : delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w₁ Φ₀) 0) :=
    ⟨by dsimp only [delta]; linarith, by dsimp only [delta]; linarith⟩
  have hdelta2 : delta ∈ Set.Ioo 0 (-deriv (krqmfSensitivity X w₂ Φ₀) 0) :=
    ⟨hdelta1.1, by dsimp only [delta]; rw [hd2_0]; linarith⟩
  obtain ⟨lam₁, ⟨hlam1_gt, hlam1_eq⟩, hlam1_uniq⟩ :=
    (existsUnique_krqmf_tuning_param_of_zero_posDef X (fun i ↦ (hw1 i).le) hM1 hs1).2
      delta hdelta1
  obtain ⟨lam₂, ⟨hlam2_gt, hlam2_eq⟩, hlam2_uniq⟩ :=
    (existsUnique_krqmf_tuning_param_of_zero_posDef X (fun i ↦ (hw2 i).le) hM2 hs2).2
      delta hdelta2
  have hne : lam₁ ≠ lam₂ := by
    intro heq
    subst heq
    have hlam1_pos : 0 < lam₁ := Set.mem_Ioi.mp hlam1_gt
    let a : ℝ := 144 / 625
    have ha : (0 : ℝ) < a := by norm_num [a]
    have hd_eq : -2 * (24 / 25 : ℝ) ^ 2 / (a + lam₁) ^ 3 =
        -2 * (24 * 8 / 25 : ℝ) ^ 2 / (8 * a + lam₁) ^ 3 := by
      have h1 := hlam1_eq.trans hlam2_eq.symm
      rw [hX, hΦ, show w₁ = fun _ ↦ (1 : ℝ) from rfl, show w₂ = fun _ ↦ (8 : ℝ) from rfl,
        witness_deriv_eq zero_lt_one hlam1_pos.le,
        witness_deriv_eq (by norm_num) hlam1_pos.le] at h1
      simpa only [mul_one, show (144 * 1 / 625 : ℝ) = a by norm_num [a],
        show (144 * 8 / 625 : ℝ) = 8 * a by norm_num [a]] using h1
    have hcube : (8 * a + lam₁) ^ 3 = (4 * a + 4 * lam₁) ^ 3 := by
      field_simp [(by positivity : (a + lam₁) ^ 3 ≠ 0),
        (by positivity : (8 * a + lam₁) ^ 3 ≠ 0)] at hd_eq
      linear_combination -hd_eq
    have hlin : 8 * a + lam₁ = 4 * a + 4 * lam₁ :=
      (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hcube
    have hlam_val : lam₁ = 4 / 3 * a := by linear_combination -hlin / 3
    have h1 := hlam1_eq
    dsimp only [delta] at h1
    rw [hd1_0, hX, hΦ, show w₁ = fun _ ↦ (1 : ℝ) from rfl,
      witness_deriv_eq zero_lt_one hlam1_pos.le,
      show (144 * 1 / 625 : ℝ) = a by norm_num [a],
      show (144 / 625 : ℝ) = a by norm_num [a], hlam_val] at h1
    have hpos3 : (0 : ℝ) < a ^ 3 := pow_pos ha 3
    have ha7 : (a + 4 / 3 * a) ^ 3 ≠ 0 := by positivity
    field_simp [ha.ne', ha7] at h1
    nlinarith
  exact ⟨witness_isFeasiblePhi, hw1, hw2, hM1, hM2, hs1, hs2, hdelta1, hdelta2,
    lam₁, hlam1_gt, lam₂, hlam2_gt, hne,
    ⟨hlam1_eq, fun lam' hgt heq ↦ hlam1_uniq lam' ⟨hgt, heq⟩⟩,
    ⟨hlam2_eq, fun lam' hgt heq ↦ hlam2_uniq lam' ⟨hgt, heq⟩⟩⟩

end Papers.arxiv_2301_12965
