module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2312_11253.ClassicalIPM

/-!
# Orthogonal Subspaces System and Kronecker Vectorization

Formalizes the Orthogonal Subspaces System `(OSS)` and Kronecker
vectorization operators from Section 5.1 (`sn-article.tex`, lines 756–826) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing
Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean axioms.

## Main declarations

- **Constraint matrix and nullspace basis**: `sdoConstraintMatrix`,
  `sdoConstraintMatrix_mulVec_svec`, `transpose_sdoConstraintMatrix_mulVec`,
  `IsSdoNullspaceBasis`, `exists_orthonormal_isSdoNullspaceBasis`.
- **Line 775 Kronecker operators and OSS linear system**: `ossMatrixE`, `ossMatrixF`, `ossRhs`,
  `isSymm_ossRhs`, `ossMatrixE_mulVec_add_ossMatrixF_mulVec`, `ossSystemMatrix`, `ossMatrixM`,
  `IsOssSolution`, `isOssSolution_iff_ossSystemMatrix_mulVec`, `IsInexactOssStep`,
  `zhangTransform_of_isInexactOssStep`, `sdoVecKroneckerE`, `sdoVecKroneckerF`,
  `sdoElimMatrix_mul_sdoVecKroneckerE_mul_transpose`,
  `sdoElimMatrix_mul_sdoVecKroneckerF_mul_transpose`, `sdoLiteralKroneckerE`,
  `sdoLiteralKroneckerF`, `sdoVecKroneckerE_mulVec_add_sdoVecKroneckerF_mulVec`,
  `exists_sdoLiteralKronecker_ne_fin_two`.

## Source correspondence

`sn-article.tex`, Section 5.1:
- Line 775: vectorized Kronecker operators `sdoVecKroneckerE`, `sdoVecKroneckerF`, literal
  `sdoLiteralKroneckerE`, `sdoLiteralKroneckerF`, and `exists_sdoLiteralKronecker_ne_fin_two`.
- Lines 797–825: `sdoConstraintMatrix`,
  `IsSdoNullspaceBasis`, `ossMatrixE`, `ossMatrixF`, `ossSystemMatrix`, `ossMatrixM`,
  `IsOssSolution`, `IsInexactOssStep`, `zhangTransform_of_isInexactOssStep`.

## Formalization Notes

1. **Line 775 vectorized Kronecker operators**: writes
   $\mathcal{E} = P \otimes S P^{-1} + P^{-1} S \otimes P$ and
   $\mathcal{F} = P X \otimes P^{-1} + P^{-1} \otimes X P$, missing the factor $1/2$, placing $S$
   and $P$ in the wrong Kronecker order, and using $P^{-1}$ instead of $P^{-\top}$
   (`exists_sdoLiteralKronecker_ne_fin_two`, failing even for symmetric $P$ by the $1/2$ factor).
   The repaired definitions `sdoVecKroneckerE` and `sdoVecKroneckerF` factor through
   `sdoElimMatrix` onto `ossMatrixE` and `ossMatrixF`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Orthogonal Subspaces System (OSS) Formulation -/

section OssFormulation

/-- Symmetric constraint matrix $\mathcal{A}_s$ whose rows are $\mathrm{svec}(A_i)^\top$. -/
noncomputable def sdoConstraintMatrix {n : ℕ} {m : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) : Matrix m (UpperTriIdx n) ℝ :=
  Matrix.of fun i u ↦ (A i).svec u

lemma sdoConstraintMatrix_def {n : ℕ} {m : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) :
    sdoConstraintMatrix A = Matrix.of fun i u ↦ (A i).svec u := by rfl

@[simp, grind =] lemma sdoConstraintMatrix_apply {n : ℕ} {m : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (i : m) (u : UpperTriIdx n) :
    sdoConstraintMatrix A i u = (A i).svec u := by rfl

/-- Action of `sdoConstraintMatrix A` on `X.svec` recovers the primal trace inner products
`(A i * X).trace` when `A i` and `X` are symmetric. -/
theorem sdoConstraintMatrix_mulVec_svec {n : ℕ} {m : Type*}
    {A : m → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (i : m) (hAi : (A i).IsSymm) (hX : X.IsSymm) :
    (sdoConstraintMatrix A *ᵥ X.svec) i = (A i * X).trace := by
  change (fun u ↦ (A i).svec u) ⬝ᵥ X.svec = (A i * X).trace
  exact dotProduct_svec_eq_trace_mul hAi hX

/-- Action of `(sdoConstraintMatrix A)ᵀ` on dual multipliers `y` equals
`(∑ i, y i • A i).svec`. -/
theorem transpose_sdoConstraintMatrix_mulVec {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (y : m → ℝ) :
    (sdoConstraintMatrix A)ᵀ *ᵥ y = (∑ i : m, y i • A i).svec := by
  rw [svec_sum]
  ext u
  simp only [mulVec, dotProduct, transpose_apply, sdoConstraintMatrix_apply, Finset.sum_apply,
    svec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Predicate asserting that the columns of `Q₂` form a basis of the nullspace of
`sdoConstraintMatrix A`. -/
def IsSdoNullspaceBasis {n : ℕ} {m k : Type*} [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ) : Prop :=
  sdoConstraintMatrix A * Q₂ = 0 ∧ Function.Injective Q₂.mulVec ∧
    ∀ v : UpperTriIdx n → ℝ, sdoConstraintMatrix A *ᵥ v = 0 → ∃ lam : k → ℝ, Q₂ *ᵥ lam = v

lemma isSdoNullspaceBasis_def {n : ℕ} {m k : Type*} [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ) :
    IsSdoNullspaceBasis A Q₂ =
      (sdoConstraintMatrix A * Q₂ = 0 ∧ Function.Injective Q₂.mulVec ∧
        ∀ v : UpperTriIdx n → ℝ, sdoConstraintMatrix A *ᵥ v = 0 →
          ∃ lam : k → ℝ, Q₂ *ᵥ lam = v) := by rfl

@[simp, grind =] lemma isSdoNullspaceBasis_iff {n : ℕ} {m k : Type*} [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ} :
    IsSdoNullspaceBasis A Q₂ ↔
      sdoConstraintMatrix A * Q₂ = 0 ∧ Function.Injective Q₂.mulVec ∧
        ∀ v : UpperTriIdx n → ℝ, sdoConstraintMatrix A *ᵥ v = 0 →
          ∃ lam : k → ℝ, Q₂ *ᵥ lam = v := by rfl

/-- Every constraint family `A` admits a finite column-orthonormal nullspace basis `Q₂`
satisfying `Q₂ᵀ * Q₂ = 1` and `IsSdoNullspaceBasis A Q₂`. -/
theorem exists_orthonormal_isSdoNullspaceBasis {n : ℕ} {m : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) :
    ∃ (d : ℕ) (Q₂ : Matrix (UpperTriIdx n) (Fin d) ℝ),
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ := by
  let L : EuclideanSpace ℝ (UpperTriIdx n) →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun x ↦ sdoConstraintMatrix A *ᵥ x.ofLp
      map_add' := fun x y ↦ by simp [mulVec_add]
      map_smul' := fun c x ↦ by simp [mulVec_smul] }
  let K : Submodule ℝ (EuclideanSpace ℝ (UpperTriIdx n)) := LinearMap.ker L
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K) :=
    ⟨stdOrthonormalBasis ℝ K⟩
  let Q₂ : Matrix (UpperTriIdx n) (Fin (Module.finrank ℝ K)) ℝ :=
    Matrix.of fun u j ↦ ((b j : K) : EuclideanSpace ℝ (UpperTriIdx n)).ofLp u
  have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
    have hb_orth := orthonormal_iff_ite.mp b.orthonormal
    ext i j
    have hij := hb_orth i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct] at hij
    simp only [Q₂, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
    convert hij using 1
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  refine ⟨Module.finrank ℝ K, Q₂, hQ₂_orth, isSdoNullspaceBasis_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · ext i j
    have hbj : sdoConstraintMatrix A *ᵥ ((b j : K) : EuclideanSpace ℝ _).ofLp = 0 := (b j).2
    simpa [Q₂, Matrix.mul_apply, mulVec, dotProduct] using congrFun hbj i
  · intro x y hxy
    have h1 := congrArg (Q₂ᵀ *ᵥ ·) hxy
    rwa [mulVec_mulVec, mulVec_mulVec, hQ₂_orth, one_mulVec, one_mulVec] at h1
  · intro v hv
    let vK : K := ⟨WithLp.toLp 2 v, hv⟩
    refine ⟨fun j ↦ (b.repr vK).ofLp j, ?_⟩
    ext u
    have hu := congrArg (fun z : K ↦ (K.subtype z).ofLp u) (b.sum_repr vK)
    rw [map_sum] at hu
    simp only [Submodule.subtype_apply, SetLike.val_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, vK, WithLp.ofLp_toLp] at hu
    simp only [Q₂, mulVec, dotProduct, of_apply]
    rw [← hu]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Symmetric Kronecker primal operator $\mathcal{E}_s = P \otimes_s P^{-\top} S$. -/
noncomputable def ossMatrixE {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ :=
  symmKronecker P (P⁻¹ᵀ * S)

lemma ossMatrixE_def {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    ossMatrixE P S = symmKronecker P (P⁻¹ᵀ * S) := by rfl

@[simp, grind =] lemma ossMatrixE_apply {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ)
    (u v : UpperTriIdx n) :
    ossMatrixE P S u v = symmKronecker P (P⁻¹ᵀ * S) u v := by rfl

/-- Symmetric Kronecker dual operator $\mathcal{F}_s = P X \otimes_s P^{-\top}$. -/
noncomputable def ossMatrixF {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ :=
  symmKronecker (P * X) P⁻¹ᵀ

lemma ossMatrixF_def {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    ossMatrixF P X = symmKronecker (P * X) P⁻¹ᵀ := by rfl

@[simp, grind =] lemma ossMatrixF_apply {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ)
    (u v : UpperTriIdx n) :
    ossMatrixF P X u v = symmKronecker (P * X) P⁻¹ᵀ u v := by rfl

/-- Symmetrized complementarity right-hand side $R^c = \sigma \mu I - H_P(X S)$. -/
noncomputable def ossRhs {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S)

lemma ossRhs_def {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ) :
    ossRhs P X S σ μ =
      (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) := by rfl

@[simp, grind =] lemma ossRhs_apply {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ)
    (i j : Fin n) :
    ossRhs P X S σ μ i j =
      ((σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S)) i j := by rfl

/-- `ossRhs P X S σ μ` is unconditionally symmetric. -/
theorem isSymm_ossRhs {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ) :
    (ossRhs P X S σ μ).IsSymm := by
  rw [ossRhs_def]
  exact (isSymm_one.smul (σ * μ)).sub (isSymm_zhangTransform P (X * S))

/-- **Symmetric Kronecker–Zhang bridge**: for symmetric `X`, `S`, `ΔX`, and `ΔS`,
`ossMatrixE P S *ᵥ ΔX.svec + ossMatrixF P X *ᵥ ΔS.svec =
  (zhangTransform P (X * ΔS + ΔX * S)).svec`. -/
theorem ossMatrixE_mulVec_add_ossMatrixF_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hS : S.IsSymm) (hΔX : ΔX.IsSymm) (hΔS : ΔS.IsSymm) :
    ossMatrixE P S *ᵥ ΔX.svec + ossMatrixF P X *ᵥ ΔS.svec =
      (zhangTransform P (X * ΔS + ΔX * S)).svec := by
  have hE : ossMatrixE P S *ᵥ ΔX.svec = (zhangTransform P (ΔX * S)).svec := by
    rw [ossMatrixE_def, symmKronecker_mulVec_svec _ _ hΔX, zhangTransform_def]
    congr 2
    have t1 : P * ΔX * (P⁻¹ᵀ * S)ᵀ = P * (ΔX * S) * P⁻¹ := by
      rw [transpose_mul, transpose_transpose, hS.eq]; simp only [Matrix.mul_assoc]
    have t2 : P⁻¹ᵀ * S * ΔX * Pᵀ = P⁻¹ᵀ * (ΔX * S)ᵀ * Pᵀ := by
      rw [transpose_mul, hS.eq, hΔX.eq]; simp only [Matrix.mul_assoc]
    rw [t1, t2]
  have hF : ossMatrixF P X *ᵥ ΔS.svec = (zhangTransform P (X * ΔS)).svec := by
    rw [ossMatrixF_def, symmKronecker_mulVec_svec _ _ hΔS, zhangTransform_def]
    congr 2
    have t1 : P * X * ΔS * P⁻¹ᵀᵀ = P * (X * ΔS) * P⁻¹ := by
      rw [transpose_transpose]; simp only [Matrix.mul_assoc]
    have t2 : P⁻¹ᵀ * ΔS * (P * X)ᵀ = P⁻¹ᵀ * (X * ΔS)ᵀ * Pᵀ := by
      rw [transpose_mul, transpose_mul, hX.eq, hΔS.eq]; simp only [Matrix.mul_assoc]
    rw [t1, t2]
  rw [hE, hF, ← svec_add, ← zhangTransform_add, add_comm (ΔX * S) (X * ΔS)]

/-- Block OSS coefficient matrix $[\mathcal{E}_s Q_2 \;\; -\mathcal{F}_s \mathcal{A}_s^\top]$
acting on `(lam, Δy) : k ⊕ m → ℝ`. -/
noncomputable def ossSystemMatrix {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (k ⊕ m) ℝ :=
  Matrix.fromCols (ossMatrixE P S * Q₂) (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ))

lemma ossSystemMatrix_def {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossSystemMatrix A Q₂ P X S =
      Matrix.fromCols (ossMatrixE P S * Q₂) (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ)) := by
  rfl

@[simp, grind =] lemma ossSystemMatrix_apply {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (u : UpperTriIdx n) (j : k ⊕ m) :
    ossSystemMatrix A Q₂ P X S u j =
      Matrix.fromCols (ossMatrixE P S * Q₂)
        (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ)) u j := by rfl

/-- Column-permuted OSS matrix
$M^{(k)} = [-\mathcal{F}_s \mathcal{A}_s^\top \;\; \mathcal{E}_s Q_2]$ acting on `m ⊕ k → ℝ`. -/
noncomputable def ossMatrixM {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (m ⊕ k) ℝ :=
  Matrix.fromCols (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ)) (ossMatrixE P S * Q₂)

lemma ossMatrixM_def {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossMatrixM A Q₂ P X S =
      Matrix.fromCols (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ)) (ossMatrixE P S * Q₂) := by
  rfl

@[simp, grind =] lemma ossMatrixM_apply {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (u : UpperTriIdx n) (j : m ⊕ k) :
    ossMatrixM A Q₂ P X S u j =
      Matrix.fromCols (-(ossMatrixF P X * (sdoConstraintMatrix A)ᵀ))
        (ossMatrixE P S * Q₂) u j := by rfl

/-- Exact solution `(lam, Δy)` of the Orthogonal Subspaces System `(OSS)`. -/
def IsOssSolution {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ)
    (lam : k → ℝ) (Δy : m → ℝ) : Prop :=
  ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
    (ossRhs P X S σ μ).svec

lemma isOssSolution_def {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ : ℝ)
    (lam : k → ℝ) (Δy : m → ℝ) :
    IsOssSolution A Q₂ P X S σ μ lam Δy =
      (ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
        (ossRhs P X S σ μ).svec) := by rfl

@[simp, grind =] lemma isOssSolution_iff {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} :
    IsOssSolution A Q₂ P X S σ μ lam Δy ↔
      ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
        (ossRhs P X S σ μ).svec := by rfl

/-- Characterization of `IsOssSolution` via `ossSystemMatrix`. -/
theorem isOssSolution_iff_ossSystemMatrix_mulVec {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ} {lam : k → ℝ} {Δy : m → ℝ} :
    IsOssSolution A Q₂ P X S σ μ lam Δy ↔
      ossSystemMatrix A Q₂ P X S *ᵥ Sum.elim lam Δy = (ossRhs P X S σ μ).svec := by
  rw [isOssSolution_iff, ossSystemMatrix_def, fromCols_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, neg_mulVec, mulVec_mulVec, mulVec_mulVec, sub_eq_add_neg]

/-- Inexact-feasible OSS Newton step `(lam, Δy, ΔX, ΔS)` with symmetric residual `rc` satisfying
`matrixFrobNorm rc ≤ β * μ`. -/
def IsInexactOssStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ β : ℝ)
    (lam : k → ℝ) (Δy : m → ℝ) (ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  rc.IsSymm ∧ matrixFrobNorm rc ≤ β * μ ∧
    ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
      (ossRhs P X S σ μ + rc).svec ∧
    ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i : m, Δy i • A i

lemma isInexactOssStep_def {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) (σ μ β : ℝ)
    (lam : k → ℝ) (Δy : m → ℝ) (ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ) :
    IsInexactOssStep A Q₂ P X S σ μ β lam Δy ΔX ΔS rc =
      (rc.IsSymm ∧ matrixFrobNorm rc ≤ β * μ ∧
        ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
          (ossRhs P X S σ μ + rc).svec ∧
        ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i : m, Δy i • A i) := by rfl

@[simp, grind =] lemma isInexactOssStep_iff {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ β : ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ} :
    IsInexactOssStep A Q₂ P X S σ μ β lam Δy ΔX ΔS rc ↔
      rc.IsSymm ∧ matrixFrobNorm rc ≤ β * μ ∧
        ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) - ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) =
          (ossRhs P X S σ μ + rc).svec ∧
        ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i : m, Δy i • A i := by rfl

private lemma isSymm_neg_sum_smul {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (y : m → ℝ) :
    (-∑ i : m, y i • A i).IsSymm := by
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]

/-- Matrix-space complementarity identity for an inexact OSS step:
`zhangTransform P (X * ΔS + ΔX * S) = ossRhs P X S σ μ + rc`. -/
theorem zhangTransform_of_isInexactOssStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ β : ℝ}
    {lam : k → ℝ} {Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hstep : IsInexactOssStep A Q₂ P X S σ μ β lam Δy ΔX ΔS rc) :
    zhangTransform P (X * ΔS + ΔX * S) = ossRhs P X S σ μ + rc := by
  rcases isInexactOssStep_iff.mp hstep with ⟨hrc, _, heq, rfl, rfl⟩
  apply svec_injective_of_isSymm (isSymm_zhangTransform _ _) ((isSymm_ossRhs P X S σ μ).add hrc)
  rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS (isSymm_svecInv _)
    (isSymm_neg_sum_smul hA Δy), svec_svecInv, svec_neg,
    ← transpose_sdoConstraintMatrix_mulVec A Δy, mulVec_neg, ← sub_eq_add_neg, heq]

end OssFormulation

/-! ### 2. Line 775 Vectorized Kronecker Operators and Erratum Counterexample -/

section KroneckerVectorization

/-- Row-major flat vectorization `M ↦ ((i, j) ↦ M i j)`. -/
def rowVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n × Fin n → ℝ :=
  fun q ↦ M q.1 q.2

lemma rowVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    rowVec M = fun q ↦ M q.1 q.2 := by rfl

@[simp, grind =] lemma rowVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n × Fin n) : rowVec M q = M q.1 q.2 := by rfl

/-- Column-major flat vectorization `M ↦ ((i, j) ↦ M j i)`. -/
def colVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n × Fin n → ℝ :=
  fun q ↦ M q.2 q.1

lemma colVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    colVec M = fun q ↦ M q.2 q.1 := by rfl

@[simp, grind =] lemma colVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n × Fin n) : colVec M q = M q.2 q.1 := by rfl

/-- Repaired $n^2 \times n^2$ primal Kronecker operator
$\mathcal{E} = \frac{1}{2}(P \otimes P^{-\top} S + P^{-\top} S \otimes P)$. -/
noncomputable def sdoVecKroneckerE {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 / 2 : ℝ) •
    (kroneckerMap (· * ·) P (P⁻¹ᵀ * S) + kroneckerMap (· * ·) (P⁻¹ᵀ * S) P)

lemma sdoVecKroneckerE_def {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    sdoVecKroneckerE P S =
      (1 / 2 : ℝ) •
        (kroneckerMap (· * ·) P (P⁻¹ᵀ * S) + kroneckerMap (· * ·) (P⁻¹ᵀ * S) P) := by rfl

/-- Repaired $n^2 \times n^2$ dual Kronecker operator
$\mathcal{F} = \frac{1}{2}(P X \otimes P^{-\top} + P^{-\top} \otimes P X)$. -/
noncomputable def sdoVecKroneckerF {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 / 2 : ℝ) •
    (kroneckerMap (· * ·) (P * X) P⁻¹ᵀ + kroneckerMap (· * ·) P⁻¹ᵀ (P * X))

lemma sdoVecKroneckerF_def {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    sdoVecKroneckerF P X =
      (1 / 2 : ℝ) •
        (kroneckerMap (· * ·) (P * X) P⁻¹ᵀ + kroneckerMap (· * ·) P⁻¹ᵀ (P * X)) := by rfl

/-- Literal $n^2 \times n^2$ primal Kronecker operator from `sn-article.tex` line 775:
$\mathcal{E}_{\mathrm{lit}} = P \otimes S P^{-1} + P^{-1} S \otimes P$. -/
noncomputable def sdoLiteralKroneckerE {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  kroneckerMap (· * ·) P (S * P⁻¹) + kroneckerMap (· * ·) (P⁻¹ * S) P

lemma sdoLiteralKroneckerE_def {n : ℕ} (P S : Matrix (Fin n) (Fin n) ℝ) :
    sdoLiteralKroneckerE P S =
      kroneckerMap (· * ·) P (S * P⁻¹) + kroneckerMap (· * ·) (P⁻¹ * S) P := by rfl

/-- Literal $n^2 \times n^2$ dual Kronecker operator from `sn-article.tex` line 775:
$\mathcal{F}_{\mathrm{lit}} = P X \otimes P^{-1} + P^{-1} \otimes X P$. -/
noncomputable def sdoLiteralKroneckerF {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  kroneckerMap (· * ·) (P * X) P⁻¹ + kroneckerMap (· * ·) P⁻¹ (X * P)

lemma sdoLiteralKroneckerF_def {n : ℕ} (P X : Matrix (Fin n) (Fin n) ℝ) :
    sdoLiteralKroneckerF P X =
      kroneckerMap (· * ·) (P * X) P⁻¹ + kroneckerMap (· * ·) P⁻¹ (X * P) := by rfl

private lemma kroneckerMap_mulVec_rowVec {n : ℕ} (G K M : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerMap (· * ·) G K *ᵥ rowVec M = rowVec (G * M * Kᵀ) := by
  ext ⟨i, j⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, rowVec_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Elimination-matrix projection of `sdoVecKroneckerE` recovers `ossMatrixE`. -/
theorem sdoElimMatrix_mul_sdoVecKroneckerE_mul_transpose {n : ℕ}
    (P S : Matrix (Fin n) (Fin n) ℝ) :
    sdoElimMatrix n * sdoVecKroneckerE P S * (sdoElimMatrix n)ᵀ = ossMatrixE P S := by
  rw [sdoVecKroneckerE_def, Matrix.mul_smul, Matrix.smul_mul,
    half_sdoElimMatrix_kronecker_eq_symmKronecker, ossMatrixE_def]

/-- Elimination-matrix projection of `sdoVecKroneckerF` recovers `ossMatrixF`. -/
theorem sdoElimMatrix_mul_sdoVecKroneckerF_mul_transpose {n : ℕ}
    (P X : Matrix (Fin n) (Fin n) ℝ) :
    sdoElimMatrix n * sdoVecKroneckerF P X * (sdoElimMatrix n)ᵀ = ossMatrixF P X := by
  rw [sdoVecKroneckerF_def, Matrix.mul_smul, Matrix.smul_mul,
    half_sdoElimMatrix_kronecker_eq_symmKronecker, ossMatrixF_def]

/-- Repaired vectorized Kronecker–Zhang bridge under `rowVec`:
`sdoVecKroneckerE P S *ᵥ rowVec ΔX + sdoVecKroneckerF P X *ᵥ rowVec ΔS =
  rowVec (zhangTransform P (X * ΔS + ΔX * S))`. -/
theorem sdoVecKroneckerE_mulVec_add_sdoVecKroneckerF_mulVec {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hS : S.IsSymm) (hΔX : ΔX.IsSymm) (hΔS : ΔS.IsSymm) :
    sdoVecKroneckerE P S *ᵥ rowVec ΔX + sdoVecKroneckerF P X *ᵥ rowVec ΔS =
      rowVec (zhangTransform P (X * ΔS + ΔX * S)) := by
  have hE : sdoVecKroneckerE P S *ᵥ rowVec ΔX = rowVec (zhangTransform P (ΔX * S)) := by
    rw [sdoVecKroneckerE_def, smul_mulVec, add_mulVec, kroneckerMap_mulVec_rowVec,
      kroneckerMap_mulVec_rowVec, zhangTransform_def]
    ext ⟨i, j⟩
    have t1 : P * ΔX * (P⁻¹ᵀ * S)ᵀ = P * (ΔX * S) * P⁻¹ := by
      rw [transpose_mul, transpose_transpose, hS.eq]; simp only [Matrix.mul_assoc]
    have t2 : P⁻¹ᵀ * S * ΔX * Pᵀ = P⁻¹ᵀ * (ΔX * S)ᵀ * Pᵀ := by
      rw [transpose_mul, hS.eq, hΔX.eq]; simp only [Matrix.mul_assoc]
    simp only [Pi.smul_apply, Pi.add_apply, rowVec_apply, Matrix.smul_apply, Matrix.add_apply,
      t1, t2]
  have hF : sdoVecKroneckerF P X *ᵥ rowVec ΔS = rowVec (zhangTransform P (X * ΔS)) := by
    rw [sdoVecKroneckerF_def, smul_mulVec, add_mulVec, kroneckerMap_mulVec_rowVec,
      kroneckerMap_mulVec_rowVec, zhangTransform_def]
    ext ⟨i, j⟩
    have t1 : P * X * ΔS * P⁻¹ᵀᵀ = P * (X * ΔS) * P⁻¹ := by
      rw [transpose_transpose]; simp only [Matrix.mul_assoc]
    have t2 : P⁻¹ᵀ * ΔS * (P * X)ᵀ = P⁻¹ᵀ * (X * ΔS)ᵀ * Pᵀ := by
      rw [transpose_mul, transpose_mul, hX.eq, hΔS.eq]; simp only [Matrix.mul_assoc]
    simp only [Pi.smul_apply, Pi.add_apply, rowVec_apply, Matrix.smul_apply, Matrix.add_apply,
      t1, t2]
  rw [hE, hF, add_comm (X * ΔS) (ΔX * S), zhangTransform_add]
  ext ⟨i, j⟩; rfl

/-- **Counterexample to line 775 Kronecker operators**: for nonsingular $2 \times 2$ $P$ and
`S.PosDef`, `sdoLiteralKroneckerE P S *ᵥ rowVec 1` (and `colVec 1`, even with `1 / 2` scaling)
disagrees with `zhangTransform P S`. -/
theorem exists_sdoLiteralKronecker_ne_fin_two :
    ∃ (P X S ΔX ΔS : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit P ∧ X.PosDef ∧ S.PosDef ∧ ΔX.IsSymm ∧ ΔS.IsSymm ∧
      sdoLiteralKroneckerE P S *ᵥ rowVec ΔX + sdoLiteralKroneckerF P X *ᵥ rowVec ΔS ≠
        rowVec (zhangTransform P (X * ΔS + ΔX * S)) ∧
      (1 / 2 : ℝ) •
          (sdoLiteralKroneckerE P S *ᵥ rowVec ΔX + sdoLiteralKroneckerF P X *ᵥ rowVec ΔS) ≠
        rowVec (zhangTransform P (X * ΔS + ΔX * S)) ∧
      sdoLiteralKroneckerE P S *ᵥ colVec ΔX + sdoLiteralKroneckerF P X *ᵥ colVec ΔS ≠
        colVec (zhangTransform P (X * ΔS + ΔX * S)) ∧
      (1 / 2 : ℝ) •
          (sdoLiteralKroneckerE P S *ᵥ colVec ΔX + sdoLiteralKroneckerF P X *ᵥ colVec ΔS) ≠
        colVec (zhangTransform P (X * ΔS + ΔX * S)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 3]
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then 1 else 2
  have hP_det : P.det = 6 := by simp [P, det_fin_two]; norm_num
  have hP_unit : IsUnit P :=
    (isUnit_iff_isUnit_det P).mpr (by rw [hP_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP_inv : P⁻¹ = !![(1 : ℝ) / 2, -1 / 6; 0, 1 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hS_pd : S.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have h1_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hr_eq : colVec (1 : Matrix (Fin 2) (Fin 2) ℝ) = rowVec 1 := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have h00_lit :
      (sdoLiteralKroneckerE P S *ᵥ rowVec 1 + sdoLiteralKroneckerF P 1 *ᵥ rowVec 0) (0, 0) =
        3 / 2 := by
    have hz : rowVec (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := rfl
    rw [hz, mulVec_zero, add_zero, sdoLiteralKroneckerE_def, add_mulVec, kroneckerMap_mulVec_rowVec,
      kroneckerMap_mulVec_rowVec]
    simp only [Pi.add_apply, rowVec_apply, Matrix.mul_one, hP_inv]
    simp [P, S, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have h00_rhs : (zhangTransform P (1 * 0 + 1 * S)) 0 0 = 1 := by
    rw [Matrix.mul_zero, zero_add, Matrix.one_mul, zhangTransform_def, hP_inv]
    simp [P, S, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨P, 1, S, 1, 0, hP_unit, h1_pd, hS_pd, isSymm_one, isSymm_zero,
    ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h (0, 0)
    simp only [rowVec_apply] at h0; rw [h00_lit, h00_rhs] at h0; norm_num at h0
  · intro h; have h0 := congrFun h (0, 0)
    simp only [Pi.smul_apply, smul_eq_mul, rowVec_apply] at h0
    rw [h00_lit, h00_rhs] at h0; norm_num at h0
  · rw [hr_eq, (by rfl : colVec (0 : Matrix (Fin 2) (Fin 2) ℝ) = rowVec 0)]
    intro h; have h0 := congrFun h (0, 0)
    simp only [colVec_apply] at h0
    rw [h00_lit, h00_rhs] at h0; norm_num at h0
  · rw [hr_eq, (by rfl : colVec (0 : Matrix (Fin 2) (Fin 2) ℝ) = rowVec 0)]
    intro h; have h0 := congrFun h (0, 0)
    simp only [Pi.smul_apply, smul_eq_mul, colVec_apply] at h0
    rw [h00_lit, h00_rhs] at h0; norm_num at h0

end KroneckerVectorization

end Papers.arxiv_2312_11253
