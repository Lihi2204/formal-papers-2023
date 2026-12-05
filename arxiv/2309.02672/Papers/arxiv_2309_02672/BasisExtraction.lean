module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v1),
   https://arxiv.org/abs/2309.02672v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic

/-!
# Iterative Principal Subspace Approximation and Basis Completion (Algorithm 4)

This module formalizes Appendix I, Algorithm 4 (`\label{alg:basis}`, `appen3_exp.tex:42-66`) of
`arXiv:2309.02672v1` under standard Lean axioms:

* `Papers.arxiv_2309_02672.matrixCol`,
  `Papers.arxiv_2309_02672.transpose_mul_self_eq_one_iff_orthonormal`, and
  `Papers.arxiv_2309_02672.linearIndependent_matrixCol_mul_transpose_iff`: column extraction,
  characterization of column orthonormality via $U^T U = I$, and equivalence of column linear
  independence for $(M M^T) U$ and $M^T U$.
* `Papers.arxiv_2309_02672.approxEigenStep`, `Papers.arxiv_2309_02672.approxEigen`,
  `Papers.arxiv_2309_02672.approxEigenStep_linearIndependent_transpose_mul`,
  `Papers.arxiv_2309_02672.approxEigen_linearIndependent_transpose_mul`, and
  `Papers.arxiv_2309_02672.approxEigen_transpose_mul_self`: the `Approx-Eigen(M, r, t)`
  power-iteration and Gram–Schmidt orthonormalization subroutine, preservation of column linear
  independence of $M^T U$, and column orthonormality for every $t \ge 1$ under the sharp rank
  condition that $M^T U_0$ has linearly independent columns (valid in the $k < d$ and deflated
  regimes where $M M^T$ is rank-deficient).
* `Papers.arxiv_2309_02672.deflateMatrix`, `Papers.arxiv_2309_02672.mul_transpose_idem`,
  `Papers.arxiv_2309_02672.transpose_mul_deflateMatrix`,
  `Papers.arxiv_2309_02672.transpose_mul_approxEigenStep_eq_zero`,
  `Papers.arxiv_2309_02672.transpose_mul_approxEigen_eq_zero`,
  `Papers.arxiv_2309_02672.transpose_mul_approxEigenStep_deflateMatrix`, and
  `Papers.arxiv_2309_02672.transpose_mul_approxEigen_deflateMatrix`: orthogonal deflation
  $Y \leftarrow Y - U U^T Y$, residual orthogonality, and exact mutual orthogonality between
  extracted subspace blocks and previously extracted bases.
* `Papers.arxiv_2309_02672.generatingBasisResidual`,
  `Papers.arxiv_2309_02672.generatingBasisBlock`,
  `Papers.arxiv_2309_02672.generatingBasisMatrix`,
  `Papers.arxiv_2309_02672.generatingBasisBlock_transpose_mul_self`,
  `Papers.arxiv_2309_02672.generatingBasisBlock_transpose_mul_of_ne`,
  `Papers.arxiv_2309_02672.generatingBasisMatrix_transpose_mul_self`,
  `Papers.arxiv_2309_02672.exists_orthonormalBasis_completion`,
  `Papers.arxiv_2309_02672.exists_orthonormalBasis_generatingBasis`, and
  `Papers.arxiv_2309_02672.exists_generatingBasis_nondegenerate_k_lt_d`: the full outer
  `Generating-Basis` iterative deflation loop, combined block orthonormality, completion to a full
  `OrthonormalBasis` of $\mathbb{R}^d$, and an explicit $k < d$ non-vacuity witness.

## Source correspondence

* Appendix I, Algorithm 4 (`\label{alg:basis}`, `appen3_exp.tex:42-66`) ->
  `approxEigenStep`, `approxEigen`, `linearIndependent_matrixCol_mul_transpose_iff`,
  `approxEigen_transpose_mul_self`, `deflateMatrix`, `transpose_mul_deflateMatrix`,
  `transpose_mul_approxEigen_eq_zero`, `transpose_mul_approxEigenStep_deflateMatrix`,
  `transpose_mul_approxEigen_deflateMatrix`, `generatingBasisResidual`, `generatingBasisBlock`,
  `generatingBasisMatrix`, `generatingBasisBlock_transpose_mul_self`,
  `generatingBasisBlock_transpose_mul_of_ne`, `generatingBasisMatrix_transpose_mul_self`,
  `exists_orthonormalBasis_completion`, `exists_orthonormalBasis_generatingBasis`,
  `exists_generatingBasis_nondegenerate_k_lt_d`.
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix

namespace Papers.arxiv_2309_02672

section BasisExtraction

/-- Extract the `j`-th column of a `d × r` real matrix as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def matrixCol {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ U i j)

@[simp]
theorem matrixCol_apply {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) (i : Fin d) :
    matrixCol U j i = U i j := by rfl

/-- `Uᵀ * U = 1` characterizes orthonormality of the columns of `U : Matrix (Fin d) (Fin r) ℝ`. -/
theorem transpose_mul_self_eq_one_iff_orthonormal {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    Uᵀ * U = 1 ↔ Orthonormal ℝ (matrixCol U) := by
  have hext : Uᵀ * U = 1 ↔
      ∀ j k : Fin r, (Uᵀ * U) j k = (1 : Matrix (Fin r) (Fin r) ℝ) j k :=
    ⟨fun h j k ↦ congrArg (fun M ↦ M j k) h, fun h ↦ by ext j k; exact h j k⟩
  rw [hext, orthonormal_iff_ite]
  refine forall₂_congr fun j k ↦ ?_
  have hdot : (Uᵀ * U) j k = ⟪matrixCol U j, matrixCol U k⟫ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [matrixCol_apply, mul_comm]
  rw [hdot, Matrix.one_apply, eq_comm]

private theorem linearIndependent_matrixCol_iff_mulVec_eq_zero {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) :
    LinearIndependent ℝ (matrixCol A) ↔ ∀ c : Fin r → ℝ, A *ᵥ c = 0 → c = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    ext j
    apply h c
    ext i
    have hi : (A *ᵥ c) i = 0 := congrFun hc i
    simpa [Matrix.mulVec, dotProduct, matrixCol_apply, mul_comm] using hi
  · intro h c hc j
    have hmul : A *ᵥ c = 0 := by
      ext i
      have hi : (∑ l : Fin r, c l • matrixCol A l) i = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hc
      simpa [Matrix.mulVec, dotProduct, matrixCol_apply, mul_comm] using hi
    exact congrFun (h c hmul) j

private theorem dotProduct_self_eq_zero_iff {k : ℕ} (w : Fin k → ℝ) :
    w ⬝ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro hw
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w i * w i :=
      fun i _ ↦ mul_self_nonneg (w i)
    have hsum : ∑ i : Fin k, w i * w i = 0 := hw
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    ext i
    exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
  · rintro rfl; simp

private theorem mul_transpose_mulVec_eq_zero_iff {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (v : Fin d → ℝ) : (M * Mᵀ) *ᵥ v = 0 ↔ Mᵀ *ᵥ v = 0 := by
  constructor
  · intro h
    have hdot : (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = 0 := by
      calc (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v)
          = (v ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v M (Mᵀ *ᵥ v)).symm
        _ = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h, dotProduct_zero]
    exact (dotProduct_self_eq_zero_iff _).mp hdot
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- Column linear independence of `(M * Mᵀ) * U` is equivalent to column linear independence of
`Mᵀ * U`. -/
theorem linearIndependent_matrixCol_mul_transpose_iff {d r k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    LinearIndependent ℝ (matrixCol ((M * Mᵀ) * U)) ↔ LinearIndependent ℝ (matrixCol (Mᵀ * U)) := by
  rw [linearIndependent_matrixCol_iff_mulVec_eq_zero,
    linearIndependent_matrixCol_iff_mulVec_eq_zero]
  refine forall_congr' fun c ↦ ?_
  rw [← Matrix.mulVec_mulVec c (M * Mᵀ) U, ← Matrix.mulVec_mulVec c Mᵀ U,
    mul_transpose_mulVec_eq_zero_iff]

/-- Single iteration of the `Approx-Eigen` power + Gram–Schmidt subroutine: multiply `U` on the
left by `M * Mᵀ` and orthonormalize its columns with `InnerProductSpace.gramSchmidtNormed`. -/
noncomputable def approxEigenStep {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  let gs := InnerProductSpace.gramSchmidtNormed ℝ (matrixCol ((M * Mᵀ) * U))
  Matrix.of fun i j ↦ gs j i

theorem matrixCol_approxEigenStep {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) :
    matrixCol (approxEigenStep M U) =
      InnerProductSpace.gramSchmidtNormed ℝ (matrixCol ((M * Mᵀ) * U)) := by
  ext j i; rfl

theorem approxEigenStep_orthonormal {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ)
    (hli : LinearIndependent ℝ (matrixCol ((M * Mᵀ) * U))) :
    Orthonormal ℝ (matrixCol (approxEigenStep M U)) := by
  rw [matrixCol_approxEigenStep]; exact InnerProductSpace.gramSchmidtNormed_orthonormal hli

theorem approxEigenStep_linearIndependent {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ)
    (hli : LinearIndependent ℝ (matrixCol ((M * Mᵀ) * U))) :
    LinearIndependent ℝ (matrixCol (approxEigenStep M U)) := by
  rw [matrixCol_approxEigenStep]; exact InnerProductSpace.gramSchmidtNormed_linearIndependent hli

private theorem matrixCol_approxEigenStep_mem_span {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    matrixCol (approxEigenStep M U) j ∈
      Submodule.span ℝ (Set.range (matrixCol ((M * Mᵀ) * U))) := by
  rw [matrixCol_approxEigenStep]
  have hs := InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ) (matrixCol ((M * Mᵀ) * U))
  rw [InnerProductSpace.span_gramSchmidt ℝ] at hs
  rw [← hs]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- `approxEigenStep M` preserves column linear independence of `Mᵀ * U`. -/
theorem approxEigenStep_linearIndependent_transpose_mul {d r k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℝ) {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : LinearIndependent ℝ (matrixCol (Mᵀ * U))) :
    LinearIndependent ℝ (matrixCol (Mᵀ * approxEigenStep M U)) := by
  have hMMU : LinearIndependent ℝ (matrixCol ((M * Mᵀ) * U)) :=
    (linearIndependent_matrixCol_mul_transpose_iff M U).mpr hU
  have hU'_li : LinearIndependent ℝ (matrixCol (approxEigenStep M U)) :=
    approxEigenStep_linearIndependent M U hMMU
  have hspan_range : ∀ v ∈ Submodule.span ℝ (Set.range (matrixCol ((M * Mᵀ) * U))),
      ∃ w : Fin d → ℝ, (fun i ↦ v i) = (M * Mᵀ) *ᵥ w := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      refine ⟨fun l ↦ U l j, ?_⟩
      ext i
      simp [matrixCol_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    | zero => exact ⟨0, by ext i; simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨wx, hwx⟩
      rcases hy with ⟨wy, hwy⟩
      refine ⟨wx + wy, ?_⟩
      rw [Matrix.mulVec_add, ← hwx, ← hwy]
      rfl
    | smul a x _ hx =>
      rcases hx with ⟨wx, hwx⟩
      refine ⟨a • wx, ?_⟩
      rw [Matrix.mulVec_smul, ← hwx]
      rfl
  rw [linearIndependent_matrixCol_iff_mulVec_eq_zero]
  intro c hc
  set U' := approxEigenStep M U
  set v : EuclideanSpace ℝ (Fin d) := ∑ j : Fin r, c j • matrixCol U' j
  have hv_mem : v ∈ Submodule.span ℝ (Set.range (matrixCol ((M * Mᵀ) * U))) :=
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (matrixCol_approxEigenStep_mem_span M U j)
  obtain ⟨w, hw⟩ := hspan_range v hv_mem
  have hv_eq : (fun i ↦ v i) = U' *ᵥ c := by
    ext i
    simp [v, Matrix.mulVec, dotProduct, matrixCol_apply, mul_comm]
  have hUc_eq : U' *ᵥ c = M *ᵥ (Mᵀ *ᵥ w) := by
    rw [← hv_eq, hw, Matrix.mulVec_mulVec]
  have hMT_Uc : Mᵀ *ᵥ (U' *ᵥ c) = 0 := by
    simpa [Matrix.mulVec_mulVec] using hc
  have hdot : (U' *ᵥ c) ⬝ᵥ (U' *ᵥ c) = 0 := by
    calc (U' *ᵥ c) ⬝ᵥ (U' *ᵥ c)
        = (M *ᵥ (Mᵀ *ᵥ w)) ⬝ᵥ (U' *ᵥ c) := by rw [hUc_eq]
      _ = ((Mᵀ *ᵥ w) ᵥ* Mᵀ) ⬝ᵥ (U' *ᵥ c) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (Mᵀ *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ (U' *ᵥ c)) :=
          (Matrix.dotProduct_mulVec (Mᵀ *ᵥ w) Mᵀ (U' *ᵥ c)).symm
      _ = 0 := by rw [hMT_Uc, dotProduct_zero]
  have hUc_zero : U' *ᵥ c = 0 := (dotProduct_self_eq_zero_iff _).mp hdot
  exact (linearIndependent_matrixCol_iff_mulVec_eq_zero U').mp hU'_li c hUc_zero

/-- `t`-step **`Approx-Eigen(M, r, t)`** power-iteration + Gram–Schmidt subroutine. -/
noncomputable def approxEigen {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) (t : ℕ)
    (U₀ : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Nat.iterate (approxEigenStep M) t U₀

theorem approxEigen_succ {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) (t : ℕ)
    (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    approxEigen M (t + 1) U₀ = approxEigenStep M (approxEigen M t U₀) :=
  Function.iterate_succ_apply' (approxEigenStep M) t U₀

/-- `approxEigen M t` preserves column linear independence of `Mᵀ * U₀` for every `t : ℕ`. -/
theorem approxEigen_linearIndependent_transpose_mul {d r k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℝ) (t : ℕ) {U₀ : Matrix (Fin d) (Fin r) ℝ}
    (hU₀ : LinearIndependent ℝ (matrixCol (Mᵀ * U₀))) :
    LinearIndependent ℝ (matrixCol (Mᵀ * approxEigen M t U₀)) := by
  induction t with
  | zero => simpa [approxEigen] using hU₀
  | succ s ih =>
    rw [approxEigen_succ]
    exact approxEigenStep_linearIndependent_transpose_mul M ih

/-- If `Mᵀ * U₀` has linearly independent columns, then for every `t ≥ 1`, `approxEigen M t U₀`
has orthonormal columns `(approxEigen M t U₀)ᵀ * approxEigen M t U₀ = 1`. -/
theorem approxEigen_transpose_mul_self {d r k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ)
    {t : ℕ} (ht : 1 ≤ t) {U₀ : Matrix (Fin d) (Fin r) ℝ}
    (hU₀ : LinearIndependent ℝ (matrixCol (Mᵀ * U₀))) :
    (approxEigen M t U₀)ᵀ * approxEigen M t U₀ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [approxEigen_succ, transpose_mul_self_eq_one_iff_orthonormal]
  exact approxEigenStep_orthonormal M _
    ((linearIndependent_matrixCol_mul_transpose_iff M _).mpr
      (approxEigen_linearIndependent_transpose_mul M m hU₀))

/-- Orthogonal deflation update $Y \leftarrow Y - U U^T Y$ in `Generating-Basis`. -/
noncomputable def deflateMatrix {d r k : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (Y : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin k) ℝ :=
  Y - U * Uᵀ * Y

theorem deflateMatrix_def {d r k : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (Y : Matrix (Fin d) (Fin k) ℝ) : deflateMatrix U Y = Y - U * Uᵀ * Y := by rfl

/-- When `Uᵀ * U = 1`, `U * Uᵀ` is a symmetric idempotent orthogonal projector. -/
theorem mul_transpose_idem {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hU, Matrix.mul_one]

/-- Every deflated residual column after `deflateMatrix U Y` is orthogonal to `U` when
`Uᵀ * U = 1`. -/
theorem transpose_mul_deflateMatrix {d r k : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Y : Matrix (Fin d) (Fin k) ℝ) : Uᵀ * deflateMatrix U Y = 0 := by
  rw [deflateMatrix_def, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hU,
    Matrix.one_mul, sub_self]

/-- If `Uᵀ * M = 0`, then every column extracted by `approxEigenStep M V` is orthogonal to `U`. -/
theorem transpose_mul_approxEigenStep_eq_zero {d r₁ r₂ k : ℕ}
    {U : Matrix (Fin d) (Fin r₁) ℝ} {M : Matrix (Fin d) (Fin k) ℝ}
    (hUM : Uᵀ * M = 0) (V : Matrix (Fin d) (Fin r₂) ℝ) :
    Uᵀ * approxEigenStep M V = 0 := by
  have hW : ∀ j : Fin r₂, ∀ i₁ : Fin r₁, ⟪matrixCol U i₁, matrixCol ((M * Mᵀ) * V) j⟫ = 0 := by
    intro j i₁
    have hij : ⟪matrixCol U i₁, matrixCol ((M * Mᵀ) * V) j⟫ =
        (Uᵀ * (M * Mᵀ * V)) i₁ j := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [matrixCol_apply, mul_comm]
    rw [hij, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hUM, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_apply]
  have hspan : ∀ w ∈ Submodule.span ℝ (Set.range (matrixCol ((M * Mᵀ) * V))),
      ∀ i₁ : Fin r₁, ⟪matrixCol U i₁, w⟫ = 0 := by
    intro w hw i₁
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨j, rfl⟩; exact hW j i₁
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  ext i₁ j
  have hij : (Uᵀ * approxEigenStep M V) i₁ j =
      ⟪matrixCol U i₁, matrixCol (approxEigenStep M V) j⟫ := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [matrixCol_apply, mul_comm]
  rw [hij, hspan _ (matrixCol_approxEigenStep_mem_span M V j) i₁, Matrix.zero_apply]

/-- If `Uᵀ * M = 0` and `1 ≤ t`, then every column extracted by `approxEigen M t V` is orthogonal
to `U`. -/
theorem transpose_mul_approxEigen_eq_zero {d r₁ r₂ k : ℕ}
    {U : Matrix (Fin d) (Fin r₁) ℝ} {M : Matrix (Fin d) (Fin k) ℝ}
    (hUM : Uᵀ * M = 0) {t : ℕ} (ht : 1 ≤ t) (V : Matrix (Fin d) (Fin r₂) ℝ) :
    Uᵀ * approxEigen M t V = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [approxEigen_succ]
  exact transpose_mul_approxEigenStep_eq_zero hUM _

/-- Every subspace basis extracted by `approxEigenStep` from the deflated matrix
`deflateMatrix U Y` is strictly orthogonal to `U` whenever `Uᵀ * U = 1`. -/
theorem transpose_mul_approxEigenStep_deflateMatrix {d r₁ r₂ k : ℕ}
    {U : Matrix (Fin d) (Fin r₁) ℝ} (hU : Uᵀ * U = 1) (Y : Matrix (Fin d) (Fin k) ℝ)
    (V : Matrix (Fin d) (Fin r₂) ℝ) :
    Uᵀ * approxEigenStep (deflateMatrix U Y) V = 0 :=
  transpose_mul_approxEigenStep_eq_zero (transpose_mul_deflateMatrix hU Y) V

/-- Every subspace basis extracted by `approxEigen` (`1 ≤ t`) from `deflateMatrix U Y` is strictly
orthogonal to `U` whenever `Uᵀ * U = 1`. -/
theorem transpose_mul_approxEigen_deflateMatrix {d r₁ r₂ k : ℕ}
    {U : Matrix (Fin d) (Fin r₁) ℝ} (hU : Uᵀ * U = 1) (Y : Matrix (Fin d) (Fin k) ℝ)
    {t : ℕ} (ht : 1 ≤ t) (V : Matrix (Fin d) (Fin r₂) ℝ) :
    Uᵀ * approxEigen (deflateMatrix U Y) t V = 0 :=
  transpose_mul_approxEigen_eq_zero (transpose_mul_deflateMatrix hU Y) ht V

/-- Orthonormal basis completion: any orthonormal collection of $k \le d$ vectors in
$\mathbb{R}^d$ (encoded as columns of `U : Matrix (Fin d) (Fin k) ℝ` with `Uᵀ * U = 1`) extends to
an `OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_orthonormalBasis_completion {d k : ℕ} (hkd : k ≤ d)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    ∃ W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin k, W ⟨j.1, lt_of_lt_of_le j.2 hkd⟩ = matrixCol U j := by
  have hU_orth : Orthonormal ℝ (matrixCol U) :=
    (transpose_mul_self_eq_one_iff_orthonormal U).mp hU
  let s : Set (Fin d) := { i : Fin d | i.1 < k }
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.1 < k then matrixCol U ⟨i.1, h⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : i.1.1 < k := i.2
      change ‖v i.1‖ = 1
      simp only [v, hi, ↓reduceDIte]
      exact hU_orth.1 ⟨i.1.1, hi⟩
    · have hi : i.1.1 < k := i.2
      have hj : j.1.1 < k := j.2
      change ⟪v i.1, v j.1⟫ = 0
      simp only [v, hi, hj, ↓reduceDIte]
      have hne : (⟨i.1.1, hi⟩ : Fin k) ≠ ⟨j.1.1, hj⟩ := fun h ↦ by
        apply hij; ext1; exact Fin.ext (congrArg (Fin.val (n := k)) h)
      exact hU_orth.2 hne
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    simp
  obtain ⟨W, hW⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨W, fun j ↦ ?_⟩
  have hj_mem : (⟨j.1, lt_of_lt_of_le j.2 hkd⟩ : Fin d) ∈ s := j.2
  have hWj := hW ⟨j.1, lt_of_lt_of_le j.2 hkd⟩ hj_mem
  simpa [v, j.2] using hWj

/-- Iterative residual matrices `Y_0, Y_1, ..., Y_n` produced by the outer `Generating-Basis`
deflation loop, starting from `Y_0 = Y` and updating
`Y_{i+1} = deflateMatrix (approxEigen Y_i t (U₀ i)) Y_i`. -/
noncomputable def generatingBasisResidual {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ) :
    Fin (n + 1) → Matrix (Fin d) (Fin k) ℝ :=
  Fin.induction Y (fun i Yi ↦ deflateMatrix (approxEigen Yi t (U₀ i)) Yi)

/-- Extracted `i`-th basis block `U_i = approxEigen Y_i t (U₀ i)` in `Generating-Basis`. -/
noncomputable def generatingBasisBlock {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (i : Fin n) : Matrix (Fin d) (Fin (r i)) ℝ :=
  approxEigen (generatingBasisResidual Y r t U₀ i.castSucc) t (U₀ i)

theorem generatingBasisBlock_def {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (i : Fin n) :
    generatingBasisBlock Y r t U₀ i =
      approxEigen (generatingBasisResidual Y r t U₀ i.castSucc) t (U₀ i) := by rfl

@[simp]
theorem generatingBasisResidual_zero {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ) :
    generatingBasisResidual Y r t U₀ 0 = Y :=
  Fin.induction_zero ..

@[simp]
theorem generatingBasisResidual_succ {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ) (i : Fin n) :
    generatingBasisResidual Y r t U₀ i.succ =
      deflateMatrix (generatingBasisBlock Y r t U₀ i)
        (generatingBasisResidual Y r t U₀ i.castSucc) :=
  Fin.induction_succ ..

/-- Horizontally concatenated matrix `(U_0, ..., U_{n-1})` of the blocks extracted by
`Generating-Basis`, indexed across blocks via `finSigmaFinEquiv`. -/
noncomputable def generatingBasisMatrix {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ) :
    Matrix (Fin d) (Fin (∑ i, r i)) ℝ :=
  Matrix.of fun row col ↦
    let p := finSigmaFinEquiv.symm col
    generatingBasisBlock Y r t U₀ p.1 row p.2

@[simp]
theorem generatingBasisMatrix_apply {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (t : ℕ) (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (row : Fin d) (col : Fin (∑ i, r i)) :
    generatingBasisMatrix Y r t U₀ row col =
      generatingBasisBlock Y r t U₀ (finSigmaFinEquiv.symm col).1 row
        (finSigmaFinEquiv.symm col).2 := by rfl

theorem matrixCol_generatingBasisMatrix_finSigmaFinEquiv {d k n : ℕ}
    (Y : Matrix (Fin d) (Fin k) ℝ) (r : Fin n → ℕ) (t : ℕ)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (i : Fin n) (a : Fin (r i)) :
    matrixCol (generatingBasisMatrix Y r t U₀) (finSigmaFinEquiv ⟨i, a⟩) =
      matrixCol (generatingBasisBlock Y r t U₀ i) a := by
  ext row
  simp only [matrixCol_apply, generatingBasisMatrix_apply]
  generalize hp : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, a⟩) = p
  rw [Equiv.symm_apply_apply] at hp
  subst hp
  rfl

/-- Each extracted block `U_i` of `Generating-Basis` has orthonormal columns when `1 ≤ t` and
every residual-initializer product `Y_iᵀ * U₀ i` has linearly independent columns. -/
theorem generatingBasisBlock_transpose_mul_self {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n,
      LinearIndependent ℝ (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i)))
    (i : Fin n) :
    (generatingBasisBlock Y r t U₀ i)ᵀ * generatingBasisBlock Y r t U₀ i = 1 :=
  approxEigen_transpose_mul_self _ ht (hinit i)

/-- Every extracted block `U_i` is orthogonal to every subsequent deflated residual `Y_j`
(`i < j`). -/
theorem generatingBasisBlock_transpose_mul_residual_of_lt {d k n : ℕ}
    (Y : Matrix (Fin d) (Fin k) ℝ) (r : Fin n → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n,
      LinearIndependent ℝ (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i)))
    (i : Fin n) (j : Fin (n + 1)) (hij : i.1 < j.1) :
    (generatingBasisBlock Y r t U₀ i)ᵀ * generatingBasisResidual Y r t U₀ j = 0 := by
  induction j using Fin.induction with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j' ih =>
    rw [generatingBasisResidual_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
    · have hprev :
          (generatingBasisBlock Y r t U₀ i)ᵀ *
            generatingBasisResidual Y r t U₀ j'.castSucc = 0 := ih hlt
      have horth :
          (generatingBasisBlock Y r t U₀ i)ᵀ * generatingBasisBlock Y r t U₀ j' = 0 :=
        transpose_mul_approxEigen_eq_zero hprev ht (U₀ j')
      rw [deflateMatrix_def, Matrix.mul_sub, hprev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        horth, Matrix.zero_mul, Matrix.zero_mul, sub_self]
    · have hi : i = j' := Fin.ext heq
      subst hi
      exact transpose_mul_deflateMatrix
        (generatingBasisBlock_transpose_mul_self Y r ht U₀ hinit i) _

/-- Distinct blocks `U_i` and `U_j` (`i ≠ j`) extracted by `Generating-Basis` are mutually
orthogonal: `U_iᵀ * U_j = 0`. -/
theorem generatingBasisBlock_transpose_mul_of_ne {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n,
      LinearIndependent ℝ (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i)))
    {i j : Fin n} (hij : i ≠ j) :
    (generatingBasisBlock Y r t U₀ i)ᵀ * generatingBasisBlock Y r t U₀ j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hres :
        (generatingBasisBlock Y r t U₀ i)ᵀ *
          generatingBasisResidual Y r t U₀ j.castSucc = 0 :=
      generatingBasisBlock_transpose_mul_residual_of_lt Y r ht U₀ hinit i j.castSucc hlt
    exact transpose_mul_approxEigen_eq_zero hres ht (U₀ j)
  · have hres :
        (generatingBasisBlock Y r t U₀ j)ᵀ *
          generatingBasisResidual Y r t U₀ i.castSucc = 0 :=
      generatingBasisBlock_transpose_mul_residual_of_lt Y r ht U₀ hinit j i.castSucc hgt
    have hji : (generatingBasisBlock Y r t U₀ j)ᵀ * generatingBasisBlock Y r t U₀ i = 0 :=
      transpose_mul_approxEigen_eq_zero hres ht (U₀ i)
    have htr := congrArg Matrix.transpose hji
    simpa [Matrix.transpose_mul] using htr

/-- The horizontally concatenated matrix `(U_0, ..., U_{n-1})` output by the `Generating-Basis`
loop has orthonormal columns. -/
theorem generatingBasisMatrix_transpose_mul_self {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n,
      LinearIndependent ℝ (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i))) :
    (generatingBasisMatrix Y r t U₀)ᵀ * generatingBasisMatrix Y r t U₀ = 1 := by
  ext col₁ col₂
  have hentry :
      ((generatingBasisMatrix Y r t U₀)ᵀ * generatingBasisMatrix Y r t U₀) col₁ col₂ =
        ((generatingBasisBlock Y r t U₀ (finSigmaFinEquiv.symm col₁).1)ᵀ *
          generatingBasisBlock Y r t U₀ (finSigmaFinEquiv.symm col₂).1)
          (finSigmaFinEquiv.symm col₁).2 (finSigmaFinEquiv.symm col₂).2 := by
    simp [Matrix.mul_apply, generatingBasisMatrix_apply]
  rw [hentry]
  generalize hp₁ : finSigmaFinEquiv.symm col₁ = p₁
  generalize hp₂ : finSigmaFinEquiv.symm col₂ = p₂
  rcases p₁ with ⟨i₁, a₁⟩
  rcases p₂ with ⟨i₂, a₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    rw [generatingBasisBlock_transpose_mul_self Y r ht U₀ hinit i₁, Matrix.one_apply,
      Matrix.one_apply]
    have hiff : col₁ = col₂ ↔ a₁ = a₂ := by
      constructor
      · intro hcol
        have hp : (⟨i₁, a₁⟩ : (i : Fin n) × Fin (r i)) = ⟨i₁, a₂⟩ := by
          rw [← hp₁, ← hp₂, hcol]
        exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      · intro ha
        subst ha
        exact finSigmaFinEquiv.symm.injective (hp₁.trans hp₂.symm)
    simp [hiff]
  · rw [generatingBasisBlock_transpose_mul_of_ne Y r ht U₀ hinit hi, Matrix.zero_apply]
    have hne : col₁ ≠ col₂ := fun hcol ↦ by
      have hp : (⟨i₁, a₁⟩ : (i : Fin n) × Fin (r i)) = ⟨i₂, a₂⟩ := by
        rw [← hp₁, ← hp₂, hcol]
      exact hi (congrArg Sigma.fst hp)
    simp [hne]

/-- Full basis completion for `Generating-Basis`: when `∑ i, r i ≤ d`, `1 ≤ t`, and every step's
residual-initializer product has linearly independent columns, the blocks extracted by
`Generating-Basis` extend to an `OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_orthonormalBasis_generatingBasis {d k n : ℕ} (Y : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin n → ℕ) (hrd : ∑ i, r i ≤ d) {t : ℕ} (ht : 1 ≤ t)
    (U₀ : (i : Fin n) → Matrix (Fin d) (Fin (r i)) ℝ)
    (hinit : ∀ i : Fin n,
      LinearIndependent ℝ (matrixCol ((generatingBasisResidual Y r t U₀ i.castSucc)ᵀ * U₀ i))) :
    ∃ W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin (∑ i, r i),
        W ⟨j.1, lt_of_lt_of_le j.2 hrd⟩ = matrixCol (generatingBasisMatrix Y r t U₀) j :=
  exists_orthonormalBasis_completion hrd
    (generatingBasisMatrix_transpose_mul_self Y r ht U₀ hinit)

/-- Non-vacuity witness in the intended `k < d` regime (`d = 4`, `k = 2`, `n = 2`, `r = ![1, 1]`,
`t = 1`): there exist `Y` and `U₀` such that `Y * Yᵀ` is not positive definite, the per-step rank
hypotheses of `Generating-Basis` hold, and the extracted basis matrix has orthonormal columns. -/
theorem exists_generatingBasis_nondegenerate_k_lt_d :
    ∃ (Y : Matrix (Fin 4) (Fin 2) ℝ)
      (U₀ : (i : Fin 2) → Matrix (Fin 4) (Fin ((![1, 1] : Fin 2 → ℕ) i)) ℝ),
      ¬ (Y * Yᵀ).PosDef ∧
      (∀ i : Fin 2,
        LinearIndependent ℝ
          (matrixCol ((generatingBasisResidual Y ![1, 1] 1 U₀ i.castSucc)ᵀ * U₀ i))) ∧
      (generatingBasisMatrix Y ![1, 1] 1 U₀)ᵀ * generatingBasisMatrix Y ![1, 1] 1 U₀ = 1 := by
  let r : Fin 2 → ℕ := ![1, 1]
  let Y : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun row col ↦ if row.1 = col.1 then 1 else 0
  let U₀ : (i : Fin 2) → Matrix (Fin 4) (Fin (r i)) ℝ := fun i ↦
    Matrix.of fun row _ ↦ if row.1 = i.1 then 1 else 0
  have hYYT : ∀ a b : Fin 4,
      (Y * Yᵀ) a b = if a.1 = b.1 ∧ a.1 < 2 then (1 : ℝ) else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotPosDef : ¬ (Y * Yᵀ).PosDef := fun hpd ↦ by
    have hpos : 0 < (Y * Yᵀ) 2 2 := hpd.diag_pos
    simp [hYYT] at hpos
  have hli_of_ne_zero : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) (idx : Fin m),
      A idx 0 ≠ 0 → LinearIndependent ℝ (matrixCol A) := by
    intro m A idx hidx
    rw [linearIndependent_matrixCol_iff_mulVec_eq_zero]
    intro c hc
    have h0 : A idx 0 * c 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using congrFun hc idx
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_left hidx
    ext j
    fin_cases j
    exact hc0
  have hinit0 :
      LinearIndependent ℝ
        (matrixCol ((generatingBasisResidual Y r 1 U₀ (0 : Fin 2).castSucc)ᵀ * U₀ 0)) := by
    apply hli_of_ne_zero (A := (generatingBasisResidual Y r 1 U₀ (0 : Fin 2).castSucc)ᵀ * U₀ 0)
      (0 : Fin 2)
    rw [Fin.castSucc_zero, generatingBasisResidual_zero]
    change (∑ x : Fin 4, (if (x : ℕ) = 0 then (1 : ℝ) else 0) *
      (if (x : ℕ) = 0 then (1 : ℝ) else 0)) ≠ 0
    simp
  have hblock0_orth_U1 : (generatingBasisBlock Y r 1 U₀ 0)ᵀ * U₀ 1 = 0 := by
    have hMMU : (Y * Yᵀ) * U₀ 0 = U₀ 0 := by
      ext row col
      fin_cases row <;> fin_cases col <;>
        simp [U₀, Matrix.mul_apply, hYYT]
    have hrow1 : ∀ j : Fin (r 0), generatingBasisBlock Y r 1 U₀ 0 (1 : Fin 4) j = 0 := by
      intro j
      have hstep : generatingBasisBlock Y r 1 U₀ 0 = approxEigenStep Y (U₀ 0) := by
        rw [generatingBasisBlock_def, Fin.castSucc_zero, generatingBasisResidual_zero]
        exact approxEigen_succ Y 0 (U₀ 0)
      rw [hstep]
      have hmem : matrixCol (approxEigenStep Y (U₀ 0)) j ∈
          Submodule.span ℝ (Set.range (matrixCol (U₀ 0))) := by
        simpa [hMMU] using matrixCol_approxEigenStep_mem_span Y (U₀ 0) j
      have hspan : ∀ v ∈ Submodule.span ℝ (Set.range (matrixCol (U₀ 0))), v (1 : Fin 4) = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨l, rfl⟩
          simp [matrixCol_apply, U₀]
        | zero => rfl
        | add x y _ _ hx hy =>
          change x (1 : Fin 4) + y (1 : Fin 4) = 0
          rw [hx, hy, add_zero]
        | smul a x _ hx =>
          change a * x (1 : Fin 4) = 0
          rw [hx, mul_zero]
      exact hspan _ hmem
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
    have ha := hrow1 a
    simp [U₀, ha]
  have hinit1 :
      LinearIndependent ℝ
        (matrixCol ((generatingBasisResidual Y r 1 U₀ (1 : Fin 2).castSucc)ᵀ * U₀ 1)) := by
    apply hli_of_ne_zero (A := (generatingBasisResidual Y r 1 U₀ (1 : Fin 2).castSucc)ᵀ * U₀ 1)
      (1 : Fin 2)
    have hres1 :
        generatingBasisResidual Y r 1 U₀ (1 : Fin 2).castSucc =
          deflateMatrix (generatingBasisBlock Y r 1 U₀ 0) Y := by
      change generatingBasisResidual Y r 1 U₀ (0 : Fin 2).succ = _
      rw [generatingBasisResidual_succ, Fin.castSucc_zero, generatingBasisResidual_zero]
    have hmul1 : (generatingBasisResidual Y r 1 U₀ (1 : Fin 2).castSucc)ᵀ * U₀ 1 = Yᵀ * U₀ 1 := by
      rw [hres1, deflateMatrix_def, Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc Yᵀ,
        Matrix.mul_assoc (generatingBasisBlock Y r 1 U₀ 0), hblock0_orth_U1, Matrix.mul_zero,
        Matrix.mul_zero, sub_zero]
    rw [hmul1]
    change (∑ x : Fin 4, (if (x : ℕ) = 1 then (1 : ℝ) else 0) *
      (if (x : ℕ) = 1 then (1 : ℝ) else 0)) ≠ 0
    simp [Fin.sum_univ_four]
  have hinit : ∀ i : Fin 2,
      LinearIndependent ℝ
        (matrixCol ((generatingBasisResidual Y r 1 U₀ i.castSucc)ᵀ * U₀ i)) := by
    intro i
    fin_cases i
    · exact hinit0
    · exact hinit1
  exact ⟨Y, U₀, hnotPosDef, hinit,
    generatingBasisMatrix_transpose_mul_self Y r le_rfl U₀ hinit⟩

end BasisExtraction

end Papers.arxiv_2309_02672
