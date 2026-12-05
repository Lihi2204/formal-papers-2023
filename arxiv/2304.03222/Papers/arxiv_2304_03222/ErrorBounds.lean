module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import Papers.arxiv_2304_03222.QuadraticInterpolation
public import Papers.arxiv_2304_03222.Relations

import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Error Bounds for the Generalized Simplex Hessian and Transpose Symmetry

Formalization of Hare, Jarry-Bolduc, and Planiden, *A matrix algebra approach to approximate
Hessians* (`arXiv:2304.03222`, Section 4, lines 588–833):
- **Proposition 4.1**: projection invariance of GSH and
  GCSH (`projSubspacePair_simplexHessian`, `projSubspacePair_centeredSimplexHessian`,
  `projSubspacePairUnif_simplexHessianUnif`, `projSubspacePairUnif_centeredSimplexHessianUnif`).
- **Notation** (lines 664–673): `maxTRadius`, `maxRadius`, `minRadius`, `maxNormNormalizedPinv`,
  `maxColCount`, and shared `p ≥ 2` matrix-norm error reductions.
- **Theorem 4.2** & order-1 accuracy:
  `norm_simplexHessian_sub_projSubspacePair_le`,
  `norm_projSubspacePair_simplexHessian_sub_eq_and_le`,
  `norm_simplexHessianUnif_sub_projSubspacePairUnif_le`,
  `norm_projSubspacePairUnif_simplexHessianUnif_sub_eq_and_le`,
  `simplexHessian_order_one_scaling`, `providesOrderOneAccuracy_simplexHessian_full`,
  `providesOrderOneAccuracy_simplexHessianUnif_self`.
- **Proposition 4.4**: `simplexHessianUnif_transpose`,
  `centeredSimplexHessianUnif_transpose`, `isSymm_simplexHessianUnif_self`,
  `isSymm_centeredSimplexHessianUnif_self`.

## Formalization Notes
None.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_03222

/-! ### 1. Projection invariance of GSH and GCSH (Proposition 4.1) -/

section ProjectionInvariance

variable {n m k₀ : ℕ} {k : Fin m → ℕ}
variable (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
variable {S : Matrix (Fin n) (Fin m) ℝ} {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ}

private lemma sum_mul_single_one_mul_eb {p : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    ∑ i : Fin m, A * Matrix.single i i (1 : ℝ) * B = A * B := by
  ext r c; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]

private lemma single_one_mul_apply_eb (i : Fin m)
    (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (c : Fin n) :
    (Matrix.single i i (1 : ℝ) * M) r c = if r = i then M i c else 0 := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm]

private lemma projSubspacePair_pinv_mul_of_rank_eq_cols (hS : S.rank = m)
    (M : Matrix (Fin m) (Fin n) ℝ) (hrow : ∀ i : Fin m, (M i) ᵥ* (T i * (T i).pinv) = M i) :
    projSubspacePair S T (Sᵀ.pinv * M) = Sᵀ.pinv * M := by
  have hST : Sᵀ * Sᵀ.pinv = 1 :=
    mul_pinv_eq_one_of_rank_eq_card (by rwa [Matrix.rank_transpose])
  have hfix : ∀ i : Fin m,
      Matrix.single i i (1 : ℝ) * M * (T i * (T i).pinv) = Matrix.single i i (1 : ℝ) * M := by
    intro i; ext r c; rw [Matrix.mul_apply, single_one_mul_apply_eb]
    simp_rw [single_one_mul_apply_eb]; split_ifs with hr
    · simpa [Matrix.vecMul, dotProduct] using congrFun (hrow i) c
    · simp
  rw [projSubspacePair_def, Finset.sum_congr rfl fun i _ ↦ by
    calc Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ * (Sᵀ.pinv * M) * T i * (T i).pinv
        = Sᵀ.pinv * (Matrix.single i i (1 : ℝ) * (Sᵀ * Sᵀ.pinv) * M * (T i * (T i).pinv)) := by
          simp only [Matrix.mul_assoc]
      _ = Sᵀ.pinv * Matrix.single i i (1 : ℝ) * M := by
          rw [hST, Matrix.mul_one, hfix i, Matrix.mul_assoc], sum_mul_single_one_mul_eb]

private lemma projSubspacePair_pinv_mul_of_forall_rank_eq_rows
    (hT : ∀ i : Fin m, (T i).rank = n) (M : Matrix (Fin m) (Fin n) ℝ) :
    projSubspacePair S T (Sᵀ.pinv * M) = Sᵀ.pinv * M := by
  rw [projSubspacePair_def, Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_assoc _ (T i) (T i).pinv, mul_pinv_eq_one_of_rank_eq_card (hT i),
      Matrix.mul_one, Matrix.mul_assoc],
    sum_mul_single_one_mul_eb, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_mul_pinv]

/-- Projection invariance of the GSH when `S` has full column rank (`S.rank = m`). -/
theorem projSubspacePair_simplexHessian_of_rank_eq_cols
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (hS : S.rank = m) :
    projSubspacePair S T (simplexHessian f x₀ S T) = simplexHessian f x₀ S T := by
  rw [simplexHessian_def]
  exact projSubspacePair_pinv_mul_of_rank_eq_cols hS (simplexHessianDiff f x₀ S T) fun i ↦ by
    rw [show simplexHessianDiff f x₀ S T i =
        (simplexDiff f (x₀ + colVec S i) (T i) - simplexDiff f x₀ (T i)).ofLp ᵥ* (T i).pinv from
      funext fun p ↦ simplexHessianDiff_apply_eq_vecMul_pinv f x₀ S T i p,
      Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

/-- Projection invariance of the GSH when every `T i` has full row rank. -/
theorem projSubspacePair_simplexHessian_of_forall_rank_eq_rows
    (S : Matrix (Fin n) (Fin m) ℝ) (hT : ∀ i : Fin m, (T i).rank = n) :
    projSubspacePair S T (simplexHessian f x₀ S T) = simplexHessian f x₀ S T := by
  rw [simplexHessian_def]
  exact projSubspacePair_pinv_mul_of_forall_rank_eq_rows hT (simplexHessianDiff f x₀ S T)

/-- **Projection invariance of the GSH**: if `S` has full column rank or every `T i` has full row
rank, then `projSubspacePair S T` fixes `simplexHessian f x₀ S T`. -/
theorem projSubspacePair_simplexHessian (hcase : S.rank = m ∨ ∀ i : Fin m, (T i).rank = n) :
    projSubspacePair S T (simplexHessian f x₀ S T) = simplexHessian f x₀ S T :=
  hcase.elim (projSubspacePair_simplexHessian_of_rank_eq_cols f x₀ T)
    (projSubspacePair_simplexHessian_of_forall_rank_eq_rows f x₀ S)

/-- Projection invariance of the GCSH when `S` has full column rank (`S.rank = m`). -/
theorem projSubspacePair_centeredSimplexHessian_of_rank_eq_cols
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (hS : S.rank = m) :
    projSubspacePair S T (centeredSimplexHessian f x₀ S T) = centeredSimplexHessian f x₀ S T := by
  rw [centeredSimplexHessian_eq_pinv_mul]
  exact projSubspacePair_pinv_mul_of_rank_eq_cols hS (centeredSimplexHessianDiff f x₀ S T)
    fun i ↦ by
      rw [show centeredSimplexHessianDiff f x₀ S T i =
          (centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp ᵥ* (T i).pinv from
        funext fun p ↦ centeredSimplexHessianDiff_apply f x₀ S T i p,
        Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

/-- Projection invariance of the GCSH when every `T i` has full row rank. -/
theorem projSubspacePair_centeredSimplexHessian_of_forall_rank_eq_rows
    (S : Matrix (Fin n) (Fin m) ℝ) (hT : ∀ i : Fin m, (T i).rank = n) :
    projSubspacePair S T (centeredSimplexHessian f x₀ S T) = centeredSimplexHessian f x₀ S T := by
  rw [centeredSimplexHessian_eq_pinv_mul]
  exact projSubspacePair_pinv_mul_of_forall_rank_eq_rows hT (centeredSimplexHessianDiff f x₀ S T)

/-- **Projection invariance of the GCSH**: if `S` has full column rank or every `T i` has full row
rank, then `projSubspacePair S T` fixes `centeredSimplexHessian f x₀ S T`. -/
theorem projSubspacePair_centeredSimplexHessian
    (hcase : S.rank = m ∨ ∀ i : Fin m, (T i).rank = n) :
    projSubspacePair S T (centeredSimplexHessian f x₀ S T) = centeredSimplexHessian f x₀ S T :=
  hcase.elim (projSubspacePair_centeredSimplexHessian_of_rank_eq_cols f x₀ T)
    (projSubspacePair_centeredSimplexHessian_of_forall_rank_eq_rows f x₀ S)

private lemma projSubspacePairUnif_pinv_mul_pinv (S : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin k₀) ℝ) (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    projSubspacePairUnif S Tbar (Sᵀ.pinv * D * Tbar.pinv) = Sᵀ.pinv * D * Tbar.pinv := by
  rw [projSubspacePairUnif_def,
    show Sᵀ.pinv * Sᵀ * (Sᵀ.pinv * D * Tbar.pinv) * Tbar * Tbar.pinv =
      (Sᵀ.pinv * Sᵀ * Sᵀ.pinv) * D * (Tbar.pinv * Tbar * Tbar.pinv) by simp only [Matrix.mul_assoc],
    Matrix.pinv_mul_self_mul_pinv, Matrix.pinv_mul_self_mul_pinv]

/-- **Unconditional projection invariance of the uniform GSH**: `projSubspacePairUnif S Tbar` fixes
`simplexHessianUnif f x₀ S Tbar` for arbitrary direction matrices `S` and `Tbar`. -/
@[simp]
theorem projSubspacePairUnif_simplexHessianUnif (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    projSubspacePairUnif S Tbar (simplexHessianUnif f x₀ S Tbar) =
      simplexHessianUnif f x₀ S Tbar := by
  rw [simplexHessianUnif_eq_pinv_mul_pinv]; exact projSubspacePairUnif_pinv_mul_pinv S _ Tbar

/-- **Unconditional projection invariance of the uniform GCSH**: `projSubspacePairUnif S Tbar` fixes
`centeredSimplexHessianUnif f x₀ S Tbar` for arbitrary direction matrices `S` and `Tbar`. -/
@[simp]
theorem projSubspacePairUnif_centeredSimplexHessianUnif (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    projSubspacePairUnif S Tbar (centeredSimplexHessianUnif f x₀ S Tbar) =
      centeredSimplexHessianUnif f x₀ S Tbar := by
  rw [centeredSimplexHessianUnif_eq_pinv_mul_pinv]
  exact projSubspacePairUnif_pinv_mul_pinv S _ Tbar

end ProjectionInvariance

/-! ### 2. Transpose symmetry of uniform GSH and GCSH -/

section TransposeSymmetry

variable {n m k₀ : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))

/-- **Transpose duality for the uniform GSH**: transposing `simplexHessianUnif f x₀ S Tbar` swaps
the direction matrices `S` and `Tbar`. -/
theorem simplexHessianUnif_transpose (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    (simplexHessianUnif f x₀ S Tbar)ᵀ = simplexHessianUnif f x₀ Tbar S := by
  rw [simplexHessianUnif_eq_pinv_mul_pinv, simplexHessianUnif_eq_pinv_mul_pinv,
    Matrix.transpose_mul, Matrix.transpose_mul, ← pinv_transpose, ← pinv_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]; congr 2; ext j i
  simp only [Matrix.transpose_apply, Matrix.of_apply,
    add_right_comm x₀ (colVec S i) (colVec Tbar j)]; ring

/-- **Transpose duality for the uniform GCSH**: transposing `centeredSimplexHessianUnif f x₀ S Tbar`
swaps the direction matrices `S` and `Tbar`. -/
theorem centeredSimplexHessianUnif_transpose (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    (centeredSimplexHessianUnif f x₀ S Tbar)ᵀ = centeredSimplexHessianUnif f x₀ Tbar S := by
  rw [centeredSimplexHessianUnif_eq_pinv_mul_pinv, centeredSimplexHessianUnif_eq_pinv_mul_pinv,
    Matrix.transpose_mul, Matrix.transpose_mul, ← pinv_transpose, ← pinv_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]; congr 2; ext j i
  simpa only [Matrix.transpose_apply, Matrix.of_apply] using
    centeredSimplexRowDiff_colVec_comm f x₀ S Tbar i j

/-- When `Tbar = S`, the uniform generalized simplex Hessian is symmetric. -/
theorem isSymm_simplexHessianUnif_self (S : Matrix (Fin n) (Fin m) ℝ) :
    (simplexHessianUnif f x₀ S S).IsSymm := simplexHessianUnif_transpose f x₀ S S

/-- When `Tbar = S`, the uniform generalized centered simplex Hessian is symmetric. -/
theorem isSymm_centeredSimplexHessianUnif_self (S : Matrix (Fin n) (Fin m) ℝ) :
    (centeredSimplexHessianUnif f x₀ S S).IsSymm := centeredSimplexHessianUnif_transpose f x₀ S S

end TransposeSymmetry

/-! ### 3. Radius, conditioning, column-count, and matrix-norm reduction API -/

section RadiusDefs

open scoped Matrix.Norms.L2Operator

variable {n m k₀ : ℕ} {k : Fin m → ℕ}

private noncomputable def finSupZero (g : Fin m → ℝ) : ℝ :=
  @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
    (fun hm ↦ Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ hm) g) (fun _ ↦ 0)

private lemma finSupZero_nonneg {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i) : 0 ≤ finSupZero g := by
  unfold finSupZero; split_ifs with hm
  · exact (hg hm.some).trans (Finset.le_sup' g (Finset.mem_univ hm.some))
  · exact le_rfl

private lemma le_finSupZero (g : Fin m → ℝ) (i : Fin m) : g i ≤ finSupZero g := by
  unfold finSupZero; rw [dite_eq_left_of_eq_true (eq_true ⟨i⟩)]
  exact Finset.le_sup' g (Finset.mem_univ i)

private lemma finSupZero_smul_pos {c : ℝ} (hc : 0 < c) (g : Fin m → ℝ) :
    finSupZero (fun i ↦ c * g i) = c * finSupZero g := by
  unfold finSupZero; split_ifs with hm
  · refine le_antisymm (by
      rw [Finset.sup'_le_iff]; intro i _
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ i)) hc.le) ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (Fin m) _ hm) g
    rw [hi]; exact Finset.le_sup' (fun j ↦ c * g j) (Finset.mem_univ i)
  · simp

/-- Positive radius `0 < matrixRadius A` forces `Nonempty (Fin m)`. -/
theorem nonempty_fin_of_matrixRadius_pos {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : 0 < matrixRadius A) : Nonempty (Fin m) := by
  by_contra h
  rw [matrixRadius_def, dite_eq_right_of_eq_false (eq_false h)] at hA; exact lt_irrefl 0 hA

section ExplicitMatrices

variable (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)

/-- Maximum second-stage radius `Δ_T = max {Δ_{T₁}, ..., Δ_{Tₘ}}` (`0` when `m = 0`). -/
noncomputable def maxTRadius : ℝ := finSupZero (fun i ↦ matrixRadius (T i))

/-- Definitional unfolding of `maxTRadius`. -/
theorem maxTRadius_def : maxTRadius T = @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
    (fun hm ↦ Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ hm)
      (fun i ↦ matrixRadius (T i))) (fun _ ↦ 0) := by rfl

/-- `matrixRadius (T i) ≤ maxTRadius T` for every `i : Fin m`. -/
theorem matrixRadius_le_maxTRadius (i : Fin m) : matrixRadius (T i) ≤ maxTRadius T :=
  le_finSupZero (fun j ↦ matrixRadius (T j)) i

/-- For uniform `Tbar` with `Nonempty (Fin m)`, `maxTRadius (fun _ ↦ Tbar) = matrixRadius Tbar`. -/
theorem maxTRadius_const [hm : Nonempty (Fin m)] (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    maxTRadius (fun _ : Fin m ↦ Tbar) = matrixRadius Tbar := by
  rw [maxTRadius_def, dite_eq_left_of_eq_true (eq_true hm),
    Finset.sup'_const (@Finset.univ_nonempty (Fin m) _ hm)]

/-- Positive homogeneity of `maxTRadius`. -/
theorem maxTRadius_smul_pos {c : ℝ} (hc : 0 < c) :
    maxTRadius (fun i ↦ c • T i) = c * maxTRadius T := by
  simpa only [maxTRadius, matrixRadius_smul, abs_of_pos hc] using
    finSupZero_smul_pos hc (fun i ↦ matrixRadius (T i))

/-- Upper radius `Δ_u = max {Δ_S, Δ_{T₁}, ..., Δ_{Tₘ}}`. -/
noncomputable def maxRadius : ℝ := max (matrixRadius S) (maxTRadius T)

/-- Definitional unfolding of `maxRadius`. -/
theorem maxRadius_def : maxRadius S T = max (matrixRadius S) (maxTRadius T) := by rfl

/-- `maxRadius S T` is nonnegative. -/
theorem maxRadius_nonneg : 0 ≤ maxRadius S T := (matrixRadius_nonneg S).trans (le_max_left _ _)

/-- `matrixRadius S ≤ maxRadius S T`. -/
theorem matrixRadius_left_le_maxRadius : matrixRadius S ≤ maxRadius S T := le_max_left _ _

/-- `matrixRadius (T i) ≤ maxRadius S T` for every `i : Fin m`. -/
theorem matrixRadius_right_le_maxRadius (i : Fin m) : matrixRadius (T i) ≤ maxRadius S T :=
  (matrixRadius_le_maxTRadius T i).trans (le_max_right _ _)

/-- For uniform `Tbar`, `maxRadius S (fun _ ↦ Tbar) = max (matrixRadius S) (matrixRadius Tbar)`. -/
theorem maxRadius_const [Nonempty (Fin m)] (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    maxRadius S (fun _ ↦ Tbar) = max (matrixRadius S) (matrixRadius Tbar) := by
  rw [maxRadius_def, maxTRadius_const]

/-- Positive homogeneity of `maxRadius`. -/
theorem maxRadius_smul_pos {c : ℝ} (hc : 0 < c) :
    maxRadius (c • S) (fun i ↦ c • T i) = c * maxRadius S T := by
  rw [maxRadius_def, maxRadius_def, matrixRadius_smul, abs_of_pos hc, maxTRadius_smul_pos T hc,
    mul_max_of_nonneg _ _ hc.le]

/-- Lower radius `Δ_l = min {Δ_S, Δ_{T₁}, ..., Δ_{Tₘ}}` (`matrixRadius S` when `m = 0`). -/
noncomputable def minRadius : ℝ := @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
  (fun hm ↦ min (matrixRadius S)
    (Finset.univ.inf' (@Finset.univ_nonempty (Fin m) _ hm) (fun i ↦ matrixRadius (T i))))
  (fun _ ↦ matrixRadius S)

/-- Definitional unfolding of `minRadius`. -/
theorem minRadius_def : minRadius S T = @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
    (fun hm ↦ min (matrixRadius S)
      (Finset.univ.inf' (@Finset.univ_nonempty (Fin m) _ hm) (fun i ↦ matrixRadius (T i))))
    (fun _ ↦ matrixRadius S) := by rfl

/-- `minRadius S T ≤ matrixRadius S`. -/
theorem minRadius_le_matrixRadius_left : minRadius S T ≤ matrixRadius S := by
  rw [minRadius_def]; split_ifs; exacts [min_le_left _ _, le_rfl]

/-- `minRadius S T ≤ matrixRadius (T i)` for every `i : Fin m`. -/
theorem minRadius_le_matrixRadius_right (i : Fin m) : minRadius S T ≤ matrixRadius (T i) := by
  rw [minRadius_def, dite_eq_left_of_eq_true (eq_true ⟨i⟩)]
  exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ matrixRadius (T j)) (Finset.mem_univ i))

/-- For uniform `Tbar`, `minRadius S (fun _ ↦ Tbar) = min (matrixRadius S) (matrixRadius Tbar)`. -/
theorem minRadius_const [hm : Nonempty (Fin m)] (Tbar : Matrix (Fin n) (Fin k₀) ℝ) :
    minRadius S (fun _ ↦ Tbar) = min (matrixRadius S) (matrixRadius Tbar) := by
  rw [minRadius_def, dite_eq_left_of_eq_true (eq_true hm),
    Finset.inf'_const (@Finset.univ_nonempty (Fin m) _ hm)]

/-- Positive homogeneity of `minRadius`. -/
theorem minRadius_smul_pos {c : ℝ} (hc : 0 < c) :
    minRadius (c • S) (fun i ↦ c • T i) = c * minRadius S T := by
  rw [minRadius_def, minRadius_def]; split_ifs with hm
  · rw [matrixRadius_smul, abs_of_pos hc, mul_min_of_nonneg _ _ hc.le]; congr 1
    refine le_antisymm ?_ (by
      rw [Finset.le_inf'_iff]; intro i _; rw [matrixRadius_smul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun j ↦ matrixRadius (T j)) (Finset.mem_univ i)) hc.le)
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (@Finset.univ_nonempty (Fin m) _ hm)
      (fun j ↦ matrixRadius (T j))
    exact (Finset.inf'_le (fun j ↦ matrixRadius (c • T j)) (Finset.mem_univ i)).trans_eq
      (by rw [matrixRadius_smul, abs_of_pos hc, hi])
  · rw [matrixRadius_smul, abs_of_pos hc]

/-- Maximum operator norm `max_i ‖(normalizedMatrix (T i)).pinv‖` (`0` when `m = 0`). -/
noncomputable def maxNormNormalizedPinv : ℝ := finSupZero (fun i ↦ ‖(normalizedMatrix (T i)).pinv‖)

/-- Definitional unfolding of `maxNormNormalizedPinv`. -/
theorem maxNormNormalizedPinv_def : maxNormNormalizedPinv T =
    @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
      (fun hm ↦ Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ hm)
        (fun i ↦ ‖(normalizedMatrix (T i)).pinv‖)) (fun _ ↦ 0) := by rfl

/-- `maxNormNormalizedPinv T` is nonnegative. -/
theorem maxNormNormalizedPinv_nonneg : 0 ≤ maxNormNormalizedPinv T :=
  finSupZero_nonneg fun _ ↦ norm_nonneg _

/-- `‖(normalizedMatrix (T i)).pinv‖ ≤ maxNormNormalizedPinv T` for every `i : Fin m`. -/
theorem norm_normalizedMatrix_pinv_le_maxNormNormalizedPinv (i : Fin m) :
    ‖(normalizedMatrix (T i)).pinv‖ ≤ maxNormNormalizedPinv T :=
  le_finSupZero (fun j ↦ ‖(normalizedMatrix (T j)).pinv‖) i

/-- When `Fin m` is nonempty, `maxNormNormalizedPinv T` is attained by some `i₀ : Fin m`,
matching the paper's selection of `\widehat{T}`. -/
theorem exists_norm_normalizedMatrix_pinv_eq [hm : Nonempty (Fin m)] :
    ∃ i₀ : Fin m, ‖(normalizedMatrix (T i₀)).pinv‖ = maxNormNormalizedPinv T := by
  rw [maxNormNormalizedPinv_def, dite_eq_left_of_eq_true (eq_true hm)]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (Fin m) _ hm)
    (fun i ↦ ‖(normalizedMatrix (T i)).pinv‖)
  exact ⟨i₀, hi₀.symm⟩

/-- Nonzero scaling invariance of `projSubspacePair`. -/
theorem projSubspacePair_smul {c : ℝ} (hc : c ≠ 0) (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePair (c • S) (fun i ↦ c • T i) H = projSubspacePair S T H := by
  rw [projSubspacePair_def, projSubspacePair_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, pinv_smul_real, pinv_smul_real]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show c⁻¹ * (c * (c * c⁻¹)) = 1 by field_simp [hc], one_smul]

end ExplicitMatrices

/-- `0 < minRadius S T` when `0 < matrixRadius S` and `∀ i, 0 < matrixRadius (T i)`. -/
theorem minRadius_pos {S : Matrix (Fin n) (Fin m) ℝ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ}
    (hS : 0 < matrixRadius S) (hT : ∀ i : Fin m, 0 < matrixRadius (T i)) : 0 < minRadius S T := by
  rw [minRadius_def]; split_ifs
  exacts [lt_min hS ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hT i), hS]

/-- Normalization is invariant under positive scaling. -/
theorem normalizedMatrix_smul_pos {c : ℝ} (hc : 0 < c) (A : Matrix (Fin n) (Fin m) ℝ) :
    normalizedMatrix (c • A) = normalizedMatrix A := by
  rw [normalizedMatrix_def, normalizedMatrix_def, matrixRadius_smul, abs_of_pos hc, mul_inv,
    smul_smul]; congr 1; field_simp [hc.ne']

/-- Positive scaling invariance of `maxNormNormalizedPinv`. -/
theorem maxNormNormalizedPinv_smul_pos {c : ℝ} (hc : 0 < c)
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    maxNormNormalizedPinv (fun i ↦ c • T i) = maxNormNormalizedPinv T := by
  simp_rw [maxNormNormalizedPinv_def, normalizedMatrix_smul_pos hc]

/-- Maximum second-stage column count `k_max = max {k₁, ..., kₘ}` (`0` when `m = 0`). -/
def maxColCount (k : Fin m → ℕ) : ℕ := Finset.univ.sup k

/-- Definitional unfolding of `maxColCount`. -/
theorem maxColCount_def (k : Fin m → ℕ) : maxColCount k = Finset.univ.sup k := by rfl

/-- `k i ≤ maxColCount k` for every `i : Fin m`. -/
theorem le_maxColCount (k : Fin m → ℕ) (i : Fin m) : k i ≤ maxColCount k :=
  Finset.le_sup (f := k) (Finset.mem_univ i)

/-- Symmetrizing an approximation `H` does not increase its error against a symmetric `P`. -/
theorem norm_sub_symmetrize_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (H : Matrix (Fin n) (Fin n) ℝ) : ‖P - (1 / 2 : ℝ) • (H + Hᵀ)‖ ≤ ‖H - P‖ := by
  rw [show P - (1 / 2 : ℝ) • (H + Hᵀ) = (1 / 2 : ℝ) • ((P - H) + (P - H)ᵀ) by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, hP.apply i j]; ring,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htr : ‖(P - H)ᵀ‖ = ‖P - H‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (P - H)
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq
    (by rw [htr, norm_sub_rev]; ring)

/-- Coordinate entry `(Sᵀ * H * T) i j` equals `(colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec T j).ofLp)`. -/
theorem dotProduct_hessianMatrix_eq_mul (S : Matrix (Fin n) (Fin m) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (T : Matrix (Fin n) (Fin k₀) ℝ) (i : Fin m) (j : Fin k₀) :
    (colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec T j).ofLp) = (Sᵀ * H * T) i j := by
  simp only [dotProduct, Matrix.mulVec, ofLp_colVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma l2_opNorm_singleRow_le {a b : ℕ} (i : Fin a) (v : Fin b → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) :
    ‖Matrix.of fun r j ↦ if r = i then v j else 0‖ ≤ Real.sqrt b * B := by
  refine (TauCeti.l2_opNorm_le_frobenius_norm _).trans ?_
  have hsum : ∑ r : Fin a, ∑ j : Fin b, ((if r = i then v j else 0) ^ 2) =
      ∑ j : Fin b, (v j) ^ 2 := by
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have hle : ∑ j : Fin b, (v j) ^ 2 ≤ (b : ℝ) * B ^ 2 := by
    simpa [sq_abs] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      pow_le_pow_left₀ (abs_nonneg (v j)) (hv j) 2
  simpa only [Matrix.of_apply, hsum] using (Real.sqrt_le_sqrt hle).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg b), Real.sqrt_sq hB])

private lemma l2_opNorm_le_sqrt_mul_of_abs_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) : ‖M‖ ≤ Real.sqrt (a * b : ℝ) * B := by
  refine (TauCeti.l2_opNorm_le_frobenius_norm M).trans ?_
  have hle : ∑ i : Fin a, ∑ j : Fin b, (M i j) ^ 2 ≤ ((a : ℝ) * (b : ℝ)) * B ^ 2 := by
    simpa [sq_abs, mul_assoc] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (by rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)), Real.sqrt_sq hB])

/-- General matrix-algebra error-bound reduction for row-wise pseudoinverse approximations
`Sᵀ.pinv * M` against `projSubspacePair S T H` with entry error `C * (Δ_S + Δ_{Tᵢ}) ^ p`
(`p ≥ 2`). -/
theorem norm_pinv_mul_sub_projSubspacePair_le {S : Matrix (Fin n) (Fin m) ℝ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ} {r : ∀ i : Fin m, Fin (k i) → ℝ} {C : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hS : 0 < matrixRadius S)
    (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hM : ∀ (i : Fin m) (q : Fin n), M i q = (r i ᵥ* (T i).pinv) q)
    (hr : ∀ (i : Fin m) (j : Fin (k i)),
      |r i j - (colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec (T i) j).ofLp)| ≤
        C * (matrixRadius S + matrixRadius (T i)) ^ p) :
    ‖Sᵀ.pinv * M - projSubspacePair S T H‖ ≤
      (2 : ℝ) ^ p * (m : ℝ) * Real.sqrt (maxColCount k) * C *
        ‖(normalizedMatrix S)ᵀ.pinv‖ * maxNormNormalizedPinv T *
        (maxRadius S T / minRadius S T) ^ 2 * (maxRadius S T) ^ (p - 2) := by
  let R : ∀ i : Fin m, Matrix (Fin m) (Fin (k i)) ℝ := fun i ↦ Matrix.of fun a j ↦
    if a = i then r i j - (colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec (T i) j).ofLp) else 0
  have hdiff_eq : Sᵀ.pinv * M - projSubspacePair S T H = Sᵀ.pinv * ∑ i, R i * (T i).pinv := by
    rw [projSubspacePair_def, Matrix.mul_sum]
    conv_lhs =>
      rw [show M = ∑ i : Fin m, Matrix.single i i (1 : ℝ) * M by
        simpa only [Matrix.one_mul] using
          (sum_mul_single_one_mul_eb (1 : Matrix (Fin m) (Fin m) ℝ) M).symm,
        Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show R i * (T i).pinv = Matrix.single i i (1 : ℝ) * M -
        Matrix.single i i (1 : ℝ) * Sᵀ * H * T i * (T i).pinv by
      ext a q; rw [Matrix.sub_apply, Matrix.mul_apply, single_one_mul_apply_eb,
        show (Matrix.single i i (1 : ℝ) * Sᵀ * H * T i * (T i).pinv) a q =
          if a = i then ((Sᵀ * H * T i) * (T i).pinv) i q else 0 by
            simp only [Matrix.mul_assoc, single_one_mul_apply_eb]]
      by_cases ha : a = i
      · subst ha; simp only [R, Matrix.of_apply, ↓reduceIte]
        rw [hM, Matrix.vecMul, dotProduct, Matrix.mul_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← sub_mul, ← dotProduct_hessianMatrix_eq_mul S H (T a) a j]
      · simp [R, ha], Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  have hΔl_pos := minRadius_pos hS hT
  have hpow : (maxRadius S T) ^ p = (maxRadius S T) ^ 2 * (maxRadius S T) ^ (p - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hp]
  have hterm : ∀ i : Fin m, ‖Sᵀ.pinv‖ * ‖R i * (T i).pinv‖ ≤
      (2 : ℝ) ^ p * Real.sqrt (maxColCount k) * C * ‖(normalizedMatrix S)ᵀ.pinv‖ *
        maxNormNormalizedPinv T * (maxRadius S T / minRadius S T) ^ 2 *
        (maxRadius S T) ^ (p - 2) := fun i ↦ by
    have hTi_pos := hT i
    have hRi_le : ‖R i‖ ≤ Real.sqrt (maxColCount k) * (C * (2 * maxRadius S T) ^ p) := by
      have hsum : matrixRadius S + matrixRadius (T i) ≤ 2 * maxRadius S T := by
        linarith [matrixRadius_left_le_maxRadius S T, matrixRadius_right_le_maxRadius S T i]
      have hle_k : (k i : ℝ) ≤ (maxColCount k : ℝ) := Nat.cast_le.mpr (le_maxColCount k i)
      exact (l2_opNorm_singleRow_le i _ (by positivity) (hr i)).trans (by gcongr)
    calc ‖Sᵀ.pinv‖ * ‖R i * (T i).pinv‖
        ≤ ‖Sᵀ.pinv‖ * (‖R i‖ * ‖(T i).pinv‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ((matrixRadius S)⁻¹ * (matrixRadius (T i))⁻¹) * ‖(normalizedMatrix S)ᵀ.pinv‖ *
            ‖(normalizedMatrix (T i)).pinv‖ * ‖R i‖ := by
          rw [transpose_pinv_eq_inv_matrixRadius_smul S, pinv_eq_inv_matrixRadius_smul (T i),
            norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le),
            Real.norm_of_nonneg (inv_nonneg.mpr hTi_pos.le)]; ring
      _ ≤ ((minRadius S T)⁻¹ * (minRadius S T)⁻¹) * ‖(normalizedMatrix S)ᵀ.pinv‖ *
            maxNormNormalizedPinv T * (Real.sqrt (maxColCount k) *
              (C * (2 * maxRadius S T) ^ p)) := by
          have := maxNormNormalizedPinv_nonneg T; have := maxRadius_nonneg S T
          gcongr; exacts [minRadius_le_matrixRadius_left S T, minRadius_le_matrixRadius_right S T i,
            norm_normalizedMatrix_pinv_le_maxNormNormalizedPinv T i]
      _ = _ := by rw [mul_pow, hpow, div_eq_mul_inv]; ring
  rw [hdiff_eq]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans <| by
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- General matrix-algebra error-bound reduction for uniform two-sided pseudoinverse
approximations `Sᵀ.pinv * D * Tbar.pinv` against `projSubspacePairUnif S Tbar H` with entry error
`C * (Δ_S + Δ_T) ^ p` (`p ≥ 2`). -/
theorem norm_pinv_mul_pinv_sub_projSubspacePairUnif_le {S : Matrix (Fin n) (Fin m) ℝ}
    {Tbar : Matrix (Fin n) (Fin k₀) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin m) (Fin k₀) ℝ} {C : ℝ} {p : ℕ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hS : 0 < matrixRadius S) (hTbar : 0 < matrixRadius Tbar)
    (hD : ∀ (i : Fin m) (j : Fin k₀),
      |D i j - (colVec S i).ofLp ⬝ᵥ (H *ᵥ (colVec Tbar j).ofLp)| ≤
        C * (matrixRadius S + matrixRadius Tbar) ^ p) :
    ‖Sᵀ.pinv * D * Tbar.pinv - projSubspacePairUnif S Tbar H‖ ≤
      (2 : ℝ) ^ p * Real.sqrt (m * k₀ : ℝ) * C *
        (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
        ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
        (max (matrixRadius S) (matrixRadius Tbar)) ^ (p - 2) := by
  let Δu := max (matrixRadius S) (matrixRadius Tbar)
  let Δl := min (matrixRadius S) (matrixRadius Tbar)
  have hΔu_pos : 0 < Δu := lt_of_lt_of_le hS (le_max_left _ _)
  have hΔl_pos : 0 < Δl := lt_min hS hTbar
  have hprod : matrixRadius S * matrixRadius Tbar = Δu * Δl := by
    dsimp [Δu, Δl]; rcases le_total (matrixRadius S) (matrixRadius Tbar) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hsum_le : matrixRadius S + matrixRadius Tbar ≤ 2 * Δu := by
    dsimp [Δu]; linarith [le_max_left (matrixRadius S) (matrixRadius Tbar),
      le_max_right (matrixRadius S) (matrixRadius Tbar)]
  have hpow : Δu ^ p = Δu ^ 2 * Δu ^ (p - 2) := by rw [← pow_add, Nat.add_sub_of_le hp]
  have hD_norm : ‖D - Sᵀ * H * Tbar‖ ≤ Real.sqrt (m * k₀ : ℝ) * (C * (2 * Δu) ^ p) :=
    (l2_opNorm_le_sqrt_mul_of_abs_le (D - Sᵀ * H * Tbar)
      (B := C * (matrixRadius S + matrixRadius Tbar) ^ p) (by positivity) fun i j ↦ by
        rw [Matrix.sub_apply, ← dotProduct_hessianMatrix_eq_mul S H Tbar i j]; exact hD i j).trans
      (by gcongr)
  rw [show Sᵀ.pinv * D * Tbar.pinv - projSubspacePairUnif S Tbar H =
      Sᵀ.pinv * (D - Sᵀ * H * Tbar) * Tbar.pinv by
    rw [projSubspacePairUnif_def, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]]
  calc ‖Sᵀ.pinv * (D - Sᵀ * H * Tbar) * Tbar.pinv‖
      ≤ (‖Sᵀ.pinv‖ * ‖D - Sᵀ * H * Tbar‖) * ‖Tbar.pinv‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ((matrixRadius S * matrixRadius Tbar)⁻¹) * ‖(normalizedMatrix S)ᵀ.pinv‖ *
          ‖(normalizedMatrix Tbar).pinv‖ * ‖D - Sᵀ * H * Tbar‖ := by
        rw [transpose_pinv_eq_inv_matrixRadius_smul S, pinv_eq_inv_matrixRadius_smul Tbar,
          norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hTbar.le), mul_inv]; ring
    _ ≤ ((matrixRadius S * matrixRadius Tbar)⁻¹) * ‖(normalizedMatrix S)ᵀ.pinv‖ *
        ‖(normalizedMatrix Tbar).pinv‖ * (Real.sqrt (m * k₀ : ℝ) * (C * (2 * Δu) ^ p)) := by gcongr
    _ = _ := by
        rw [hprod, mul_pow, hpow]; dsimp only [Δu, Δl]; field_simp [hΔu_pos.ne', hΔl_pos.ne']

end RadiusDefs

/-! ### 4. Error bounds for the GSH (Theorem 4.2) and order-1 accuracy -/
section GSHErrorBounds
open scoped Matrix.Norms.L2Operator
variable {n m k₀ : ℕ} {k : Fin m → ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {x₀ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin m) ℝ}
variable {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} {Tbar : Matrix (Fin n) (Fin k₀) ℝ}
variable {Δbar Δ₀ L : ℝ}

private lemma closedBall_subset_of_ball_subset {x y : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 < r) (hsub : Metric.ball x r ⊆ Metric.ball y R) :
    Metric.closedBall x r ⊆ Metric.closedBall y R := by
  rw [← closure_ball x hr.ne']
  exact closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

private lemma mem_closedBall_add_colVec {x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {A : Matrix (Fin n) (Fin k₀) ℝ}
    (hsub : Metric.closedBall x (matrixRadius A) ⊆ Metric.closedBall y R) (j : Fin k₀) :
    x + colVec A j ∈ Metric.closedBall y R :=
  hsub (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
           exact norm_colVec_le_matrixRadius A j)

private lemma abs_secondDiff_sub_hessian_le {s t : EuclideanSpace ℝ (Fin n)} {rS rT : ℝ}
    (hΔbar : 0 < Δbar) (hs_norm : ‖s‖ ≤ rS) (ht_norm : ‖t‖ ≤ rT)
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hs_mem : x₀ + s ∈ Metric.closedBall x₀ Δbar) (ht_mem : x₀ + t ∈ Metric.closedBall x₀ Δbar)
    (hst_mem : x₀ + s + t ∈ Metric.closedBall x₀ Δbar) :
    |f (x₀ + s + t) - f (x₀ + s) - f (x₀ + t) + f x₀ -
        s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ t.ofLp)| ≤ (1 / 2 : ℝ) * L * (rS + rT) ^ 3 := by
  have hconv := convex_closedBall x₀ Δbar
  have huniq : UniqueDiffOn ℝ (Metric.closedBall x₀ Δbar) :=
    uniqueDiffOn_convex hconv ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ Δbar,
      Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self hΔbar⟩⟩
  have hnhds : Metric.closedBall x₀ Δbar ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hΔbar
  have hsymm := isSymm_hessianMatrix_of_contDiffAt (hLip.contDiffOn.contDiffAt hnhds)
  let Hclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x₀)
  let R2 : EuclideanSpace ℝ (Fin n) → ℝ := fun d ↦
    f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ - (1 / 2 : ℝ) * ⟪Hclm d, d⟫_ℝ
  have hR2 : ∀ d, x₀ + d ∈ Metric.closedBall x₀ Δbar → |R2 d| ≤ (L / 6) * ‖d‖ ^ 3 := fun d hd ↦ by
    simpa only [R2, Hclm, gradientWithin, gradient, fderivWithin_of_mem_nhds hnhds,
      TauCeti.hessianOperatorWithin_eq_hessianOperator_of_mem_nhds hnhds,
      toEuclideanCLM_hessianMatrix_eq, add_sub_cancel_left] using
      hLip.abs_sub_taylor2Within_le hconv huniq (Metric.mem_closedBall_self hΔbar.le) hd
  rw [show f (x₀ + s + t) - f (x₀ + s) - f (x₀ + t) + f x₀ -
      s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ t.ofLp) = R2 (s + t) - R2 s - R2 t by
    have hsym_inner : ⟪Hclm s, t⟫_ℝ = ⟪Hclm t, s⟫_ℝ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, hsymm.dotProduct_mulVec_comm,
        ← Matrix.inner_toEuclideanCLM, real_inner_comm]
    simp only [R2, ← add_assoc, inner_add_right, map_add, inner_add_left, hsym_inner,
      ← inner_hessianMatrix_mulVec f x₀ s t]; ring]
  have hL6 : 0 ≤ L / 6 := div_nonneg hLip.nonneg (by norm_num)
  calc |R2 (s + t) - R2 s - R2 t|
      ≤ (|R2 (s + t)| + |R2 s|) + |R2 t| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ ((L / 6) * ‖s + t‖ ^ 3 + (L / 6) * ‖s‖ ^ 3) + (L / 6) * ‖t‖ ^ 3 :=
        add_le_add (add_le_add (hR2 (s + t) (by rwa [← add_assoc])) (hR2 s hs_mem)) (hR2 t ht_mem)
    _ ≤ ((L / 6) * (rS + rT) ^ 3 + (L / 6) * (rS + rT) ^ 3) + (L / 6) * (rS + rT) ^ 3 := by
        gcongr; exacts [(norm_add_le s t).trans (add_le_add hs_norm ht_norm),
          hs_norm.trans (le_add_of_nonneg_right ((norm_nonneg t).trans ht_norm)),
          ht_norm.trans (le_add_of_nonneg_left ((norm_nonneg s).trans hs_norm))]
    _ = (1 / 2 : ℝ) * L * (rS + rT) ^ 3 := by ring

/-- **Core error bound for the generalized simplex Hessian**: without any rank condition on `S` or
`T`, if `f` has an `L`-Lipschitz Hessian on `Metric.closedBall x₀ Δbar` and the open balls
`Metric.ball x₀ (matrixRadius (T i))` and `Metric.ball (x₀ + colVec S i) (matrixRadius (T i))` lie
inside `Metric.ball x₀ Δbar`, then `‖simplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix
f x₀)‖` is bounded by `4 m √k L ‖(Ŝᵀ)†‖ (max_i ‖T̂_i†‖) (Δ_u / Δ_l)² Δ_u`. -/
theorem norm_simplexHessian_sub_projSubspacePair_le (hΔbar : 0 < Δbar) (hS : 0 < matrixRadius S)
    (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hball₀ : ∀ i : Fin m, Metric.ball x₀ (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar)
    (hball₁ : ∀ i : Fin m, Metric.ball (x₀ + colVec S i) (matrixRadius (T i)) ⊆
      Metric.ball x₀ Δbar) :
    ‖simplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ≤
      4 * (m : ℝ) * Real.sqrt (maxColCount k) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ *
        maxNormNormalizedPinv T * (maxRadius S T / minRadius S T) ^ 2 * maxRadius S T := by
  rw [simplexHessian_def]
  exact (norm_pinv_mul_sub_projSubspacePair_le (S := S) (T := T) (H := hessianMatrix f x₀)
    (M := simplexHessianDiff f x₀ S T) (C := (1 / 2 : ℝ) * L) (p := 3)
    (r := fun i ↦ (simplexDiff f (x₀ + colVec S i) (T i) - simplexDiff f x₀ (T i)).ofLp)
    (by norm_num) (mul_nonneg (by norm_num) hLip.nonneg) hS hT
    (fun i q ↦ simplexHessianDiff_apply_eq_vecMul_pinv f x₀ S T i q) fun i j ↦ by
      have hcb₀ := closedBall_subset_of_ball_subset (hT i) (hball₀ i)
      have hcb₁ := closedBall_subset_of_ball_subset (hT i) (hball₁ i)
      rw [show (simplexDiff f (x₀ + colVec S i) (T i) - simplexDiff f x₀ (T i)).ofLp j =
          f (x₀ + colVec S i + colVec (T i) j) - f (x₀ + colVec S i) -
            f (x₀ + colVec (T i) j) + f x₀ by
        change simplexDiff f (x₀ + colVec S i) (T i) j - simplexDiff f x₀ (T i) j = _
        rw [simplexDiff_apply, simplexDiff_apply]; ring]
      exact abs_secondDiff_sub_hessian_le hΔbar (norm_colVec_le_matrixRadius S i)
        (norm_colVec_le_matrixRadius (T i) j) hLip (hcb₁ (Metric.mem_closedBall_self (hT i).le))
        (mem_closedBall_add_colVec hcb₀ j) (mem_closedBall_add_colVec hcb₁ j)).trans_eq
    (by simp only [show 3 - 2 = 1 from rfl, pow_one]; ring)

/-- **Error bound and projection equality for the GSH**: when `S` has full column rank or every
`T i` has full row rank, projecting the GSH onto `(S, T)` leaves the approximation error unchanged
and satisfies the order-1 error bound. -/
theorem norm_projSubspacePair_simplexHessian_sub_eq_and_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hball₀ : ∀ i : Fin m, Metric.ball x₀ (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar)
    (hball₁ : ∀ i : Fin m, Metric.ball (x₀ + colVec S i) (matrixRadius (T i)) ⊆
      Metric.ball x₀ Δbar) (hcase : S.rank = m ∨ ∀ i : Fin m, (T i).rank = n) :
    ‖projSubspacePair S T (simplexHessian f x₀ S T) - projSubspacePair S T (hessianMatrix f x₀)‖ =
        ‖simplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ∧
      ‖simplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ≤
        4 * (m : ℝ) * Real.sqrt (maxColCount k) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ *
          maxNormNormalizedPinv T * (maxRadius S T / minRadius S T) ^ 2 * maxRadius S T :=
  ⟨by rw [projSubspacePair_simplexHessian f x₀ hcase],
    norm_simplexHessian_sub_projSubspacePair_le hΔbar hS hT hLip hball₀ hball₁⟩

/-- **Error bound for the uniform GSH**: for a uniform second-stage direction matrix `Tbar`
(without any rank condition), the uniform GSH error satisfies the sharper `4 √(mk)` bound. -/
theorem norm_simplexHessianUnif_sub_projSubspacePairUnif_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hTbar : 0 < matrixRadius Tbar)
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hball₀ : Metric.ball x₀ (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar)
    (hball₁ : ∀ i : Fin m, Metric.ball (x₀ + colVec S i) (matrixRadius Tbar) ⊆
      Metric.ball x₀ Δbar) :
    ‖simplexHessianUnif f x₀ S Tbar - projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ≤
      4 * Real.sqrt (m * k₀ : ℝ) * L *
        (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
        ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
        max (matrixRadius S) (matrixRadius Tbar) := by
  rw [simplexHessianUnif_eq_pinv_mul_pinv]
  have hcb₀ := closedBall_subset_of_ball_subset hTbar hball₀
  exact (norm_pinv_mul_pinv_sub_projSubspacePairUnif_le (S := S) (Tbar := Tbar)
    (H := hessianMatrix f x₀) (C := (1 / 2 : ℝ) * L) (p := 3)
    (D := Matrix.of fun i j ↦ f (x₀ + colVec S i + colVec Tbar j) - f (x₀ + colVec S i) -
      f (x₀ + colVec Tbar j) + f x₀) (by norm_num) (mul_nonneg (by norm_num) hLip.nonneg)
    hS hTbar fun i j ↦ by
      have hcb₁ := closedBall_subset_of_ball_subset hTbar (hball₁ i)
      rw [Matrix.of_apply]
      exact abs_secondDiff_sub_hessian_le hΔbar (norm_colVec_le_matrixRadius S i)
        (norm_colVec_le_matrixRadius Tbar j) hLip (hcb₁ (Metric.mem_closedBall_self hTbar.le))
        (mem_closedBall_add_colVec hcb₀ j) (mem_closedBall_add_colVec hcb₁ j)).trans_eq
    (by simp only [show 3 - 2 = 1 from rfl, pow_one]; ring)

/-- **Combined projection equality and order-1 error bound for the uniform GSH**. -/
theorem norm_projSubspacePairUnif_simplexHessianUnif_sub_eq_and_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hTbar : 0 < matrixRadius Tbar)
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hball₀ : Metric.ball x₀ (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar)
    (hball₁ : ∀ i : Fin m, Metric.ball (x₀ + colVec S i) (matrixRadius Tbar) ⊆
      Metric.ball x₀ Δbar) :
    ‖projSubspacePairUnif S Tbar (simplexHessianUnif f x₀ S Tbar) -
          projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ =
        ‖simplexHessianUnif f x₀ S Tbar - projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ∧
      ‖simplexHessianUnif f x₀ S Tbar - projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ≤
        4 * Real.sqrt (m * k₀ : ℝ) * L *
          (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
          ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
          max (matrixRadius S) (matrixRadius Tbar) :=
  ⟨by rw [projSubspacePairUnif_simplexHessianUnif],
    norm_simplexHessianUnif_sub_projSubspacePairUnif_le hΔbar hS hTbar hLip hball₀ hball₁⟩

/-- **Order-1 scaling bound for the GSH** under uniform positive scaling `Δ ↦ (Δ • S, Δ • T)`. -/
theorem simplexHessian_order_one_scaling (hΔbar : 0 < Δbar) (hS : 0 < matrixRadius S)
    (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hbound : Δ₀ * (matrixRadius S + maxTRadius T) ≤ Δbar) :
    ∃ κ : ℝ, ∀ Δ ∈ Set.Ioc 0 Δ₀, ‖simplexHessian f x₀ (Δ • S) (fun i ↦ Δ • T i) -
      projSubspacePair S T (hessianMatrix f x₀)‖ ≤ κ * Δ := by
  refine ⟨4 * (m : ℝ) * Real.sqrt (maxColCount k) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ *
    maxNormNormalizedPinv T * (maxRadius S T / minRadius S T) ^ 2 * maxRadius S T, fun Δ hΔ ↦ ?_⟩
  have hΔ_pos := hΔ.1
  have hrad_le : ∀ i : Fin m, Δ * (matrixRadius S + matrixRadius (T i)) ≤ Δbar := fun i ↦
    (mul_le_mul hΔ.2 (add_le_add le_rfl (matrixRadius_le_maxTRadius T i))
      (add_nonneg hS.le (hT i).le) (hΔ_pos.le.trans hΔ.2)).trans hbound
  have hmain := norm_simplexHessian_sub_projSubspacePair_le hΔbar
    (by rw [matrixRadius_smul, abs_of_pos hΔ_pos]; exact mul_pos hΔ_pos hS)
    (fun i ↦ by rw [matrixRadius_smul, abs_of_pos hΔ_pos]; exact mul_pos hΔ_pos (hT i)) hLip
    (fun i y hy ↦ by
      rw [Metric.mem_ball, matrixRadius_smul, abs_of_pos hΔ_pos] at hy
      exact hy.trans_le ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS.le)
        hΔ_pos.le).trans (hrad_le i)))
    (fun i y hy ↦ by
      rw [Metric.mem_ball, matrixRadius_smul, abs_of_pos hΔ_pos] at hy
      have hd : dist (x₀ + colVec (Δ • S) i) x₀ ≤ Δ * matrixRadius S := by
        rw [dist_eq_norm, add_sub_cancel_left, colVec_smul, norm_smul,
          Real.norm_of_nonneg hΔ_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_colVec_le_matrixRadius S i) hΔ_pos.le
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_lt_of_le hy hd).trans_le
        (by linarith [hrad_le i])))
  rw [projSubspacePair_smul S T hΔ_pos.ne', normalizedMatrix_smul_pos hΔ_pos,
    maxNormNormalizedPinv_smul_pos hΔ_pos, maxRadius_smul_pos S T hΔ_pos,
    minRadius_smul_pos S T hΔ_pos, mul_div_mul_left _ _ hΔ_pos.ne'] at hmain
  exact hmain.trans_eq (by ring)

/-- **Order-1 accuracy of the full Hessian via the GSH** when `S` and every `T i` have full row
rank `n`. -/
theorem providesOrderOneAccuracy_simplexHessian_full (hΔbar : 0 < Δbar) (hS : 0 < matrixRadius S)
    (hT : ∀ i : Fin m, 0 < matrixRadius (T i)) (hS_rank : S.rank = n)
    (hT_rank : ∀ i : Fin m, (T i).rank = n)
    (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hbound : Δ₀ * (matrixRadius S + maxTRadius T) ≤ Δbar) :
    ProvidesOrderNAccuracy 1 (hessianMatrix f x₀) x₀ Δ₀
      (fun Δ ↦ quadraticEval 0 0 (simplexHessian f x₀ (Δ • S) (fun i ↦ Δ • T i))) := by
  rw [providesOrderNAccuracy_iff]
  obtain ⟨κ, hκ⟩ := simplexHessian_order_one_scaling hΔbar hS hT hLip hbound
  have hsymm := isSymm_hessianMatrix_of_contDiffAt
    (hLip.contDiffOn.contDiffAt (Metric.closedBall_mem_nhds x₀ hΔbar))
  refine ⟨κ, fun Δ hΔ ↦ ?_⟩
  rw [show hessianMatrix (quadraticEval 0 0 _) x₀ = _ from
      (hessianMatrix_def _ _).trans (hessianMatrixWithin_univ_quadraticEval _ _ _ _), pow_one]
  exact (norm_sub_symmetrize_le hsymm _).trans
    (by simpa only [projSubspacePair_eq_self_of_rank_eq hS_rank hT_rank] using hκ Δ hΔ)

/-- **Order-1 accuracy of the partial Hessian via the symmetric uniform GSH** for nonzero `S`. -/
theorem providesOrderOneAccuracy_simplexHessianUnif_self (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hLip : TauCeti.HasLipschitzHessianOn L f (Metric.closedBall x₀ Δbar))
    (hbound : Δ₀ * (2 * matrixRadius S) ≤ Δbar) :
    ProvidesOrderNAccuracy 1 (projSubspacePairUnif S S (hessianMatrix f x₀)) x₀ Δ₀
      (fun Δ ↦ quadraticEval 0 0 (simplexHessianUnif f x₀ (Δ • S) (Δ • S))) := by
  rw [providesOrderNAccuracy_iff]
  obtain ⟨κ, hκ⟩ := simplexHessian_order_one_scaling hΔbar hS (fun _ : Fin m ↦ hS) hLip (by
    rw [@maxTRadius_const n m m (nonempty_fin_of_matrixRadius_pos hS) S]
    simpa [two_mul] using hbound)
  refine ⟨κ, fun Δ hΔ ↦ ?_⟩
  rw [show hessianMatrix (quadraticEval 0 0 _) x₀ = _ from (hessianMatrix_def _ _).trans
      (hessianMatrixWithin_univ_quadraticEval_of_isSymm (isSymm_simplexHessianUnif_self f x₀ _) x₀),
    pow_one, norm_sub_rev]
  simpa only [simplexHessian_const, projSubspacePair_const] using hκ Δ hΔ

end GSHErrorBounds
end Papers.arxiv_2304_03222
