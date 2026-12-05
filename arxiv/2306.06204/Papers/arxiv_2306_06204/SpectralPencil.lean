module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Papers.arxiv_2306_06204.Defs

/-!
# Eigenbasis Submatrices, Spectral Matrix Pencil, and Upper-Triangular Coordinates

This module develops the affine matrix-pencil parametrization of $k$-isospectral symmetric matrices
and upper-triangular coordinate equivalences in `Papers.«arxiv-2306.06204»` under standard Lean
axioms:

1. **Eigenbasis submatrices and spectral pencil**: $\Phi_k$ (`lowEigenMatrix`), $\Phi_{>k}$
   (`highEigenMatrix`), $\Lambda_k$ (`lowEigenDiag`), fixed matrix
   $F = \Phi_k \Lambda_k \Phi_k^\top + \lambda_k \Phi_{>k} \Phi_{>k}^\top$
   (`isospectralFixedMatrix`), pencil evaluation (`isospectralPencilEval`), parameter recovery
   (`isospectralPencilRecover`, `isospectralSymmRecover`), and symmetrized sensitivity pairings
   (`isospectralSymmPair`).
2. **Orthonormality, left-inverse, and spectral action identities**: submatrix orthogonality,
   resolution of the identity, injectivity of `isospectralPencilEval`, and action of
   `isospectralFixedMatrix` on ordered eigenbases.
3. **Upper-triangular coordinates on symmetric matrices**: linear equivalence
   $\mathbb{S}^m \simeq_{\mathbb{R}} \mathbb{R}^{\binom{m+1}{2}}$ (`symmFrobeniusUpperTriEquiv`,
   `card_upperTriIndex`).

## Main declarations

- `lowEigenMatrix`, `highEigenMatrix`, `lowEigenDiag`, `isospectralSymmPair`
- `isospectralFixedMatrix`, `isospectralPencilEval`, `isospectralPencilRecover`,
  `isospectralSymmRecover`
- `isospectralPencilEval_apply_eq_add_dotProduct`, `isospectralPencilEval_apply_eq_add_trace`,
  `isospectralPencilEval_toMatrix_apply_eq_add_inner`
- `IsOrderedEigenbasis.isospectralPencilRecover_eval`,
  `IsOrderedEigenbasis.isospectralSymmRecover_eval`,
  `IsOrderedEigenbasis.isospectralPencilEval_injective`
- `symmFrobeniusUpperTriEquiv`, `card_upperTriIndex`

## Source correspondence

`main.tex`:
- `\label{subsec:geometry of sparsifiers}` (`main.tex:509–524`):
  `symmFrobeniusUpperTriEquiv`, `card_upperTriIndex`,
  `isospectralPencilEval_apply_eq_add_dotProduct`, `isospectralPencilEval_apply_eq_add_trace`,
  `isospectralPencilEval_toMatrix_apply_eq_add_inner`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

section MatrixPencilHelpers

private def finSplitEquiv {n k : ℕ} (hkn : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n where
  toFun | .inl j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ | .inr r => ⟨k + r.1, by omega⟩
  invFun i := if hi : i.1 < k then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - k, by omega⟩
  left_inv x := by
    rcases x with j | r
    · simp [j.2]
    · simp [show ¬(k + r.1 < k) by omega]
  right_inv i := by
    by_cases hi : i.1 < k
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; exact Fin.ext (by simp; omega)

/-- Splits a `Fin n` sum at cutoff `k ≤ n` into a `Fin k` prefix sum and a `Fin (n - k)` suffix
sum. -/
theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n k : ℕ} (hkn : k ≤ n) (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ j : Fin k, f ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩) +
      (∑ r : Fin (n - k), f ⟨k + r.1, by omega⟩) := by
  rw [← (finSplitEquiv hkn).sum_comp f, Fintype.sum_sum_type]; rfl

/-- Adjointness `x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y` of matrix-vector multiplication for real
matrices. -/
theorem dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_transpose_mul_vecMulVec {β : Type*} [Fintype β]
    (Y : Matrix β β ℝ) (u v : β → ℝ) : (Yᵀ * vecMulVec u v).trace = u ⬝ᵥ (Y *ᵥ v) := by
  simp only [dotProduct, mulVec, trace, diag_apply, Matrix.mul_apply, transpose_apply,
    vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_vecMulVec_mulVec {V : Type*} [Fintype V] {ι : Type} [Fintype ι]
    (c : ι → ℝ) (u : ι → V → ℝ) (x : V → ℝ) :
    (∑ a : ι, c a • vecMulVec (u a) (u a)) *ᵥ x = ∑ a : ι, (c a * (u a ⬝ᵥ x)) • u a := by
  ext v
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc ∑ w : V, c a * (u a v * u a w) * x w
      = ∑ w : V, (c a * u a v) * (u a w * x w) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (c a * u a v) * ∑ w : V, u a w * x w := (Finset.mul_sum _ _ _).symm
    _ = (c a * ∑ w : V, u a w * x w) * u a v := by ring

/-- Congruence `A * Y * Aᵀ` preserves positive semidefiniteness of real matrices. -/
theorem posSemidef_conj_transpose {α β : Type*} [Finite α] [Fintype β]
    (A : Matrix α β ℝ) {Y : Matrix β β ℝ} (hY : Y.PosSemidef) : (A * Y * Aᵀ).PosSemidef := by
  cases nonempty_fintype α
  have hYSymm : Y.IsSymm := isHermitian_iff_isSymm.mp hY.isHermitian
  have hSymm : (A * Y * Aᵀ).IsSymm := by
    ext i j; simp only [transpose_apply, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [hYSymm.apply s r]; ring
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  rw [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec_eq, ← mulVec_mulVec]
  simpa only [star_trivial] using hY.dotProduct_mulVec_nonneg (Aᵀ *ᵥ x)

/-- Two finite-dimensional real matrices with identical `mulVec` actions are equal. -/
theorem matrix_eq_of_mulVec_eq {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (h : ∀ x : V → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  classical
  ext u v; have hv := congrFun (h (Pi.single v 1)) u
  simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using hv

end MatrixPencilHelpers

/-! ### Eigenbasis Submatrices, Fixed Matrix $F$, and Affine Spectral Pencil -/

section EigenSubmatrices

/-- Low-frequency `V × Fin k` matrix $\Phi_k = [\phi_1 \;\cdots\; \phi_k]$ (`k ≤ n`). -/
def lowEigenMatrix {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) (hk : k ≤ n) :
    Matrix V (Fin k) ℝ := Matrix.of fun v j ↦ phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ v

/-- Definitional expansion of `lowEigenMatrix`. -/
theorem lowEigenMatrix_def {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) (hk : k ≤ n) :
    lowEigenMatrix phi k hk = Matrix.of fun v j ↦ phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ v := rfl

@[simp, grind =] theorem lowEigenMatrix_apply {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ)
    (k : ℕ) (hk : k ≤ n) (v : V) (j : Fin k) :
    lowEigenMatrix phi k hk v j = phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ v := rfl

/-- High-frequency `V × Fin (n - k)` matrix $\Phi_{>k} = [\phi_{k+1} \;\cdots\; \phi_n]$. -/
def highEigenMatrix {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) :
    Matrix V (Fin (n - k)) ℝ := Matrix.of fun v j ↦ phi ⟨k + j.1, by omega⟩ v

/-- Definitional expansion of `highEigenMatrix`. -/
theorem highEigenMatrix_def {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) :
    highEigenMatrix phi k = Matrix.of fun v j ↦ phi ⟨k + j.1, by omega⟩ v := rfl

@[simp, grind =] theorem highEigenMatrix_apply {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ)
    (k : ℕ) (v : V) (j : Fin (n - k)) :
    highEigenMatrix phi k v j = phi ⟨k + j.1, by omega⟩ v := rfl

/-- Low-frequency diagonal matrix $\Lambda_k = \mathrm{Diag}(\lambda_1, \dots, \lambda_k)$. -/
noncomputable def lowEigenDiag {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

/-- Definitional expansion of `lowEigenDiag`. -/
theorem lowEigenDiag_def {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    lowEigenDiag lam k hk = Matrix.diagonal fun j ↦ lam ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := rfl

@[simp, grind =] theorem lowEigenDiag_apply_same {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    (j : Fin k) : lowEigenDiag lam k hk j j = lam ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by
  rw [lowEigenDiag_def, diagonal_apply_eq]

/-- Off-diagonal entries of `lowEigenDiag` vanish. -/
theorem lowEigenDiag_apply_of_ne {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) (hk : k ≤ n)
    {i j : Fin k} (hij : i ≠ j) : lowEigenDiag lam k hk i j = 0 := by
  rw [lowEigenDiag_def, diagonal_apply_ne _ hij]

/-- `lowEigenDiag` is symmetric. -/
theorem isSymm_lowEigenDiag {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (lowEigenDiag lam k hk).IsSymm := by rw [lowEigenDiag_def]; exact isSymm_diagonal _

/-- Symmetrized sensitivity matrix $\frac{1}{2}(c_s c_t^\top + c_t c_s^\top) \in \mathbb{S}^{n-k}$
representing the linear functional $Y \mapsto c_s^\top Y c_t$ on `SymmFrobenius (Fin (n - k))`. -/
noncomputable def isospectralSymmPair {V : Type*} {n : ℕ}
    (phi : Fin n → V → ℝ) (k : ℕ) (s t : V) : SymmFrobenius (Fin (n - k)) :=
  SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (vecMulVec (fun j ↦ highEigenMatrix phi k s j)
      (fun j ↦ highEigenMatrix phi k t j) + vecMulVec (fun j ↦ highEigenMatrix phi k t j)
      (fun j ↦ highEigenMatrix phi k s j)))
    (by ext i j; simp only [transpose_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
      smul_eq_mul]; ring)

/-- Definitional expansion of `(isospectralSymmPair phi k s t).toMatrix`. -/
theorem isospectralSymmPair_def {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) (s t : V) :
    (isospectralSymmPair phi k s t).toMatrix =
      (1 / 2 : ℝ) • (vecMulVec (fun j ↦ highEigenMatrix phi k s j)
          (fun j ↦ highEigenMatrix phi k t j) +
        vecMulVec (fun j ↦ highEigenMatrix phi k t j) (fun j ↦ highEigenMatrix phi k s j)) := rfl

@[simp, grind =] theorem toMatrix_isospectralSymmPair_apply {V : Type*} {n : ℕ}
    (phi : Fin n → V → ℝ) (k : ℕ) (s t : V) (i j : Fin (n - k)) :
    (isospectralSymmPair phi k s t).toMatrix i j =
      (1 / 2 : ℝ) * (highEigenMatrix phi k s i * highEigenMatrix phi k t j +
        highEigenMatrix phi k t i * highEigenMatrix phi k s j) := by
  rw [isospectralSymmPair_def]; simp [vecMulVec_apply, smul_eq_mul]

/-- Symmetry `isospectralSymmPair phi k s t = isospectralSymmPair phi k t s` in the vertex pair. -/
theorem isospectralSymmPair_comm {V : Type*} {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ) (s t : V) :
    isospectralSymmPair phi k s t = isospectralSymmPair phi k t s := by
  ext i j; simp only [toMatrix_isospectralSymmPair_apply]; ring

variable {V : Type*} {n : ℕ}

/-- Fixed matrix $F = \Phi_k \Lambda_k \Phi_k^\top + \lambda_k \Phi_{>k} \Phi_{>k}^\top$ in the
spectral pencil parametrization of $k$-isospectral Laplacians (`1 ≤ k`, `k ≤ n`). -/
noncomputable def isospectralFixedMatrix (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Matrix V V ℝ :=
  lowEigenMatrix phi k hkn * lowEigenDiag lam k hkn * (lowEigenMatrix phi k hkn)ᵀ +
    lam ⟨k - 1, by omega⟩ • (highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ)

/-- Definitional expansion of `isospectralFixedMatrix`. -/
theorem isospectralFixedMatrix_def (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    isospectralFixedMatrix lam phi k hk1 hkn =
      lowEigenMatrix phi k hkn * lowEigenDiag lam k hkn * (lowEigenMatrix phi k hkn)ᵀ +
        lam ⟨k - 1, by omega⟩ • (highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ) := rfl

@[simp, grind =] theorem isospectralFixedMatrix_apply (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (s t : V) :
    isospectralFixedMatrix lam phi k hk1 hkn s t =
      (lowEigenMatrix phi k hkn * lowEigenDiag lam k hkn * (lowEigenMatrix phi k hkn)ᵀ) s t +
        lam ⟨k - 1, by omega⟩ * (highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ) s t := rfl

/-- Evaluation $L(Y) = F + \Phi_{>k} Y \Phi_{>k}^\top$ of the $k$-isospectral affine pencil. -/
noncomputable def isospectralPencilEval (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : Matrix V V ℝ :=
  isospectralFixedMatrix lam phi k hk1 hkn + highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ

/-- Definitional expansion of `isospectralPencilEval`. -/
theorem isospectralPencilEval_def (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    isospectralPencilEval lam phi k hk1 hkn Y = isospectralFixedMatrix lam phi k hk1 hkn +
      highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ := rfl

@[simp, grind =] theorem isospectralPencilEval_apply (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (s t : V) :
    isospectralPencilEval lam phi k hk1 hkn Y s t = isospectralFixedMatrix lam phi k hk1 hkn s t +
      (highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ) s t := rfl

/-- Evaluating `isospectralPencilEval` at `0` recovers `isospectralFixedMatrix`. -/
theorem isospectralPencilEval_zero (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    isospectralPencilEval lam phi k hk1 hkn 0 = isospectralFixedMatrix lam phi k hk1 hkn := by
  rw [isospectralPencilEval_def, Matrix.mul_zero, Matrix.zero_mul, add_zero]

end EigenSubmatrices

section EigenRecovery
variable {V : Type*} [Fintype V] {n : ℕ}

/-- Recovery map $L \mapsto \Phi_{>k}^\top (L - F) \Phi_{>k}$ inverting `isospectralPencilEval`. -/
noncomputable def isospectralPencilRecover (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : Matrix V V ℝ) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  (highEigenMatrix phi k)ᵀ * (L - isospectralFixedMatrix lam phi k hk1 hkn) * highEigenMatrix phi k

/-- Definitional expansion of `isospectralPencilRecover`. -/
theorem isospectralPencilRecover_def (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : Matrix V V ℝ) :
    isospectralPencilRecover lam phi k hk1 hkn L =
      (highEigenMatrix phi k)ᵀ * (L - isospectralFixedMatrix lam phi k hk1 hkn) *
        highEigenMatrix phi k := rfl

@[simp, grind =] theorem isospectralPencilRecover_apply (lam : Fin n → ℝ)
    (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (L : Matrix V V ℝ) (i j : Fin (n - k)) :
    isospectralPencilRecover lam phi k hk1 hkn L i j =
      ((highEigenMatrix phi k)ᵀ * (L - isospectralFixedMatrix lam phi k hk1 hkn) *
        highEigenMatrix phi k) i j := rfl

/-- Symmetrized parameter recovery bundling $\frac{1}{2}(R + R^\top)$ in
`SymmFrobenius (Fin (n - k))`; agrees with `isospectralPencilRecover` when `L.IsSymm`. -/
noncomputable def isospectralSymmRecover (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : Matrix V V ℝ) : SymmFrobenius (Fin (n - k)) :=
  SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (isospectralPencilRecover lam phi k hk1 hkn L +
      (isospectralPencilRecover lam phi k hk1 hkn L)ᵀ))
    (by
      ext i j
      simp only [transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring)

/-- Definitional expansion of `(isospectralSymmRecover ... L).toMatrix`. -/
theorem isospectralSymmRecover_def (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (L : Matrix V V ℝ) :
    (isospectralSymmRecover lam phi k hk1 hkn L).toMatrix =
      (1 / 2 : ℝ) • (isospectralPencilRecover lam phi k hk1 hkn L +
        (isospectralPencilRecover lam phi k hk1 hkn L)ᵀ) := rfl

@[simp, grind =] theorem toMatrix_isospectralSymmRecover_apply (lam : Fin n → ℝ)
    (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (L : Matrix V V ℝ) (i j : Fin (n - k)) :
    (isospectralSymmRecover lam phi k hk1 hkn L).toMatrix i j =
      (1 / 2 : ℝ) * (isospectralPencilRecover lam phi k hk1 hkn L i j +
        isospectralPencilRecover lam phi k hk1 hkn L j i) := by
  rw [isospectralSymmRecover_def]; simp [smul_eq_mul]

end EigenRecovery

section SubmatrixIdentities
variable {V : Type*} {n : ℕ}

/-- Outer-product expansion $\Phi_k \Phi_k^\top = \sum_{j < k} \phi_j \phi_j^\top$. -/
theorem lowEigenMatrix_mul_transpose (phi : Fin n → V → ℝ) (k : ℕ) (hkn : k ≤ n) :
    lowEigenMatrix phi k hkn * (lowEigenMatrix phi k hkn)ᵀ =
      ∑ j : Fin k, vecMulVec (phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩)
        (phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩) := by
  ext s t; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Outer-product expansion $\Phi_{>k} \Phi_{>k}^\top = \sum_{j \ge k} \phi_j \phi_j^\top$. -/
theorem highEigenMatrix_mul_transpose (phi : Fin n → V → ℝ) (k : ℕ) :
    highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ =
      ∑ r : Fin (n - k), vecMulVec (phi ⟨k + r.1, by omega⟩) (phi ⟨k + r.1, by omega⟩) := by
  ext s t; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Outer-product sum $\Phi_k \Lambda_k \Phi_k^\top = \sum_{j < k} \lambda_j \phi_j \phi_j^\top$. -/
theorem lowEigenMatrix_mul_lowEigenDiag_mul_transpose
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (hkn : k ≤ n) :
    lowEigenMatrix phi k hkn * lowEigenDiag lam k hkn * (lowEigenMatrix phi k hkn)ᵀ =
      ∑ j : Fin k, lam ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ •
        vecMulVec (phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩)
          (phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩) := by
  ext s t
  simp only [lowEigenDiag_def, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, transpose_apply, lowEigenMatrix_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Outer-product expansion of $\Phi_{>k} \mathrm{Diag}(d) \Phi_{>k}^\top$. -/
theorem highEigenMatrix_mul_diagonal_mul_transpose
    (phi : Fin n → V → ℝ) (k : ℕ) (d : Fin (n - k) → ℝ) :
    highEigenMatrix phi k * Matrix.diagonal d * (highEigenMatrix phi k)ᵀ =
      ∑ r : Fin (n - k), d r • vecMulVec (phi ⟨k + r.1, by omega⟩) (phi ⟨k + r.1, by omega⟩) := by
  ext s t
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    transpose_apply, highEigenMatrix_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entry `(s, t)` of $\Phi_{>k} Y \Phi_{>k}^\top$ equals $c_s^\top Y c_t$. -/
theorem highEigenMatrix_mul_mul_transpose_apply (phi : Fin n → V → ℝ) (k : ℕ)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (s t : V) :
    (highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ) s t =
      (fun j ↦ highEigenMatrix phi k s j) ⬝ᵥ (Y *ᵥ fun j ↦ highEigenMatrix phi k t j) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pairing `isospectralSymmPair phi k s t` against `Y : SymmFrobenius (Fin (n - k))` computes
$c_s^\top Y c_t$. -/
theorem inner_isospectralSymmPair_right (phi : Fin n → V → ℝ) (k : ℕ) (s t : V)
    (Y : SymmFrobenius (Fin (n - k))) :
    ⟪isospectralSymmPair phi k s t, Y⟫_ℝ =
      (fun j ↦ highEigenMatrix phi k s j) ⬝ᵥ (Y.toMatrix *ᵥ fun j ↦ highEigenMatrix phi k t j) := by
  have hswap : ((fun j ↦ highEigenMatrix phi k t j) ⬝ᵥ
      (Y.toMatrix *ᵥ fun j ↦ highEigenMatrix phi k s j)) =
      (fun j ↦ highEigenMatrix phi k s j) ⬝ᵥ (Y.toMatrix *ᵥ fun j ↦ highEigenMatrix phi k t j) := by
    rw [dotProduct_mulVec_eq, Y.transpose_toMatrix, dotProduct_comm]
  rw [SymmFrobenius.inner_eq_trace_mul, Matrix.trace_mul_comm, ← Y.transpose_toMatrix,
    isospectralSymmPair_def, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add,
    trace_transpose_mul_vecMulVec, trace_transpose_mul_vecMulVec, hswap, Y.transpose_toMatrix,
    smul_eq_mul]
  ring

/-- Congruence $\Phi_{>k} Y \Phi_{>k}^\top$ preserves positive semidefiniteness. -/
theorem posSemidef_highEigenMatrix_mul_mul_transpose [Finite V] (phi : Fin n → V → ℝ) (k : ℕ)
    {Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hY : Y.PosSemidef) :
    (highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ).PosSemidef :=
  posSemidef_conj_transpose (highEigenMatrix phi k) hY

/-- Diagonal-parameter evaluation formula for `isospectralPencilEval`. -/
theorem isospectralPencilEval_diagonal (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (d : Fin (n - k) → ℝ) :
    isospectralPencilEval lam phi k hk1 hkn (Matrix.diagonal d) =
      isospectralFixedMatrix lam phi k hk1 hkn +
        ∑ r : Fin (n - k), d r • vecMulVec (phi ⟨k + r.1, by omega⟩) (phi ⟨k + r.1, by omega⟩) := by
  rw [isospectralPencilEval_def, highEigenMatrix_mul_diagonal_mul_transpose]

/-- `isospectralFixedMatrix` is symmetric for any `lam` and `phi`. -/
theorem isSymm_isospectralFixedMatrix (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (isospectralFixedMatrix lam phi k hk1 hkn).IsSymm := by
  rw [isospectralFixedMatrix_def, lowEigenMatrix_mul_lowEigenDiag_mul_transpose,
    highEigenMatrix_mul_transpose]
  ext s t; simp [Matrix.sum_apply, vecMulVec_apply, mul_comm (phi _ t)]

/-- `isospectralPencilEval` preserves matrix symmetry. -/
theorem isSymm_isospectralPencilEval {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    {k : ℕ} {hk1 : 1 ≤ k} {hkn : k ≤ n} {Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hY : Y.IsSymm) : (isospectralPencilEval lam phi k hk1 hkn Y).IsSymm := by
  rw [isospectralPencilEval_def]
  refine (isSymm_isospectralFixedMatrix lam phi k hk1 hkn).add ?_
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]

/-- `isospectralPencilRecover` preserves matrix symmetry. -/
theorem isSymm_isospectralPencilRecover [Fintype V] {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    {k : ℕ} {hk1 : 1 ≤ k} {hkn : k ≤ n} {L : Matrix V V ℝ} (hL : L.IsSymm) :
    (isospectralPencilRecover lam phi k hk1 hkn L).IsSymm := by
  rw [isospectralPencilRecover_def]
  have hsub := hL.sub (isSymm_isospectralFixedMatrix lam phi k hk1 hkn)
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hsub.eq, Matrix.mul_assoc]

/-- On symmetric matrices `L`, `(isospectralSymmRecover ... L).toMatrix` equals
`isospectralPencilRecover ... L`. -/
theorem toMatrix_isospectralSymmRecover_of_isSymm [Fintype V]
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    {k : ℕ} {hk1 : 1 ≤ k} {hkn : k ≤ n} {L : Matrix V V ℝ} (hL : L.IsSymm) :
    (isospectralSymmRecover lam phi k hk1 hkn L).toMatrix =
      isospectralPencilRecover lam phi k hk1 hkn L := by
  rw [isospectralSymmRecover_def, (isSymm_isospectralPencilRecover hL).eq]; module

/-- Affine combination preservation for `isospectralPencilEval` when `a + b = 1`. -/
theorem isospectralPencilEval_affine_combo (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) {Y₁ Y₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    {a b : ℝ} (hab : a + b = 1) :
    isospectralPencilEval lam phi k hk1 hkn (a • Y₁ + b • Y₂) =
      a • isospectralPencilEval lam phi k hk1 hkn Y₁ +
        b • isospectralPencilEval lam phi k hk1 hkn Y₂ := by
  rw [isospectralPencilEval_def, isospectralPencilEval_def, isospectralPencilEval_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_add]
  have hF : isospectralFixedMatrix lam phi k hk1 hkn =
      a • isospectralFixedMatrix lam phi k hk1 hkn +
        b • isospectralFixedMatrix lam phi k hk1 hkn := by rw [← add_smul, hab, one_smul]
  conv_lhs => enter [1]; rw [hF]
  abel

/-- Entrywise column formula $L_{st} = F_{st} + c_s^\top Y c_t$ for `isospectralPencilEval`. -/
theorem isospectralPencilEval_apply_eq_add_dotProduct
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (s t : V) :
    isospectralPencilEval lam phi k hk1 hkn Y s t = isospectralFixedMatrix lam phi k hk1 hkn s t +
      (fun j ↦ highEigenMatrix phi k s j) ⬝ᵥ (Y *ᵥ fun j ↦ highEigenMatrix phi k t j) := by
  rw [isospectralPencilEval_apply, highEigenMatrix_mul_mul_transpose_apply]

/-- Frobenius trace pairing formula $L_{st} = F_{st} + \mathrm{tr}(Y^\top c_s c_t^\top)$ for
`isospectralPencilEval`. -/
theorem isospectralPencilEval_apply_eq_add_trace
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) (s t : V) :
    isospectralPencilEval lam phi k hk1 hkn Y s t = isospectralFixedMatrix lam phi k hk1 hkn s t +
      (Yᵀ * vecMulVec (fun j ↦ highEigenMatrix phi k s j)
        (fun j ↦ highEigenMatrix phi k t j)).trace := by
  rw [isospectralPencilEval_apply_eq_add_dotProduct, trace_transpose_mul_vecMulVec]

/-- Frobenius inner-product entry formula $L(Y)_{st} = F_{st} + \langle A_{st}, Y \rangle$ on
`SymmFrobenius (Fin (n - k))`. -/
theorem isospectralPencilEval_toMatrix_apply_eq_add_inner
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : SymmFrobenius (Fin (n - k))) (s t : V) :
    isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t =
      isospectralFixedMatrix lam phi k hk1 hkn s t + ⟪isospectralSymmPair phi k s t, Y⟫_ℝ := by
  rw [isospectralPencilEval_apply_eq_add_dotProduct, inner_isospectralSymmPair_right]

end SubmatrixIdentities

section OrderedBasisIdentities
variable {V : Type*} [Fintype V] {n : ℕ}
  {L₀ : Matrix V V ℝ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}

/-- Orthonormality $\Phi_k^\top \Phi_k = I_k$ of the low-frequency submatrix. -/
theorem IsOrderedEigenbasis.transpose_lowEigenMatrix_mul_self
    (h : IsOrderedEigenbasis L₀ lam phi) (k : ℕ) (hkn : k ≤ n) :
    (lowEigenMatrix phi k hkn)ᵀ * lowEigenMatrix phi k hkn = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [dotProduct, Fin.ext_iff] using h.dotProduct_phi ⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩
    ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩

/-- Orthonormality $\Phi_{>k}^\top \Phi_{>k} = I_{n-k}$ of the high-frequency submatrix. -/
theorem IsOrderedEigenbasis.transpose_highEigenMatrix_mul_self
    (h : IsOrderedEigenbasis L₀ lam phi) (k : ℕ) :
    (highEigenMatrix phi k)ᵀ * highEigenMatrix phi k = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [dotProduct, Fin.ext_iff] using h.dotProduct_phi ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩

/-- Mutual orthogonality $\Phi_k^\top \Phi_{>k} = 0$ between low- and high-frequency submatrices. -/
theorem IsOrderedEigenbasis.transpose_lowEigenMatrix_mul_highEigenMatrix
    (h : IsOrderedEigenbasis L₀ lam phi) (k : ℕ) (hkn : k ≤ n) :
    (lowEigenMatrix phi k hkn)ᵀ * highEigenMatrix phi k = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 hkn⟩ : Fin n) ≠ ⟨k + j.1, by omega⟩ := by
    intro heq; have := Fin.ext_iff.mp heq; simp only at this; omega
  simpa [dotProduct] using h.dotProduct_phi_of_ne hne

/-- Transposed mutual orthogonality $\Phi_{>k}^\top \Phi_k = 0$. -/
theorem IsOrderedEigenbasis.transpose_highEigenMatrix_mul_lowEigenMatrix
    (h : IsOrderedEigenbasis L₀ lam phi) (k : ℕ) (hkn : k ≤ n) :
    (highEigenMatrix phi k)ᵀ * lowEigenMatrix phi k hkn = 0 := by
  rw [← transpose_zero, ← h.transpose_lowEigenMatrix_mul_highEigenMatrix k hkn, transpose_mul,
    transpose_transpose]

/-- Resolution of the identity $\Phi_k \Phi_k^\top + \Phi_{>k} \Phi_{>k}^\top = I_V$. -/
theorem IsOrderedEigenbasis.lowEigenMatrix_mul_transpose_add_highEigenMatrix_mul_transpose
    [DecidableEq V] (h : IsOrderedEigenbasis L₀ lam phi) (k : ℕ) (hkn : k ≤ n) :
    lowEigenMatrix phi k hkn * (lowEigenMatrix phi k hkn)ᵀ +
      highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ = 1 := by
  rw [lowEigenMatrix_mul_transpose, highEigenMatrix_mul_transpose,
    ← sum_fin_split hkn (fun i ↦ vecMulVec (phi i) (phi i)), h.sum_vecMulVec_phi_eq_one]

/-- Left-inverse identity $\Phi_{>k}^\top (L(Y) - F) \Phi_{>k} = Y$. -/
theorem IsOrderedEigenbasis.isospectralPencilRecover_eval
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    isospectralPencilRecover lam phi k hk1 hkn (isospectralPencilEval lam phi k hk1 hkn Y) = Y := by
  rw [isospectralPencilRecover_def, isospectralPencilEval_def, add_sub_cancel_left]
  have h1 := h.transpose_highEigenMatrix_mul_self k
  calc (highEigenMatrix phi k)ᵀ * (highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ) *
        highEigenMatrix phi k
      = ((highEigenMatrix phi k)ᵀ * highEigenMatrix phi k) * Y *
          ((highEigenMatrix phi k)ᵀ * highEigenMatrix phi k) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Left-inverse identity for `isospectralSymmRecover` on `SymmFrobenius`. -/
theorem IsOrderedEigenbasis.isospectralSymmRecover_eval
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : SymmFrobenius (Fin (n - k))) :
    isospectralSymmRecover lam phi k hk1 hkn
        (isospectralPencilEval lam phi k hk1 hkn Y.toMatrix) = Y :=
  SymmFrobenius.toMatrix_injective <|
    (toMatrix_isospectralSymmRecover_of_isSymm
      (isSymm_isospectralPencilEval Y.isSymm_toMatrix)).trans
      (h.isospectralPencilRecover_eval hk1 hkn Y.toMatrix)

/-- Injectivity of `Y ↦ isospectralPencilEval lam phi k hk1 hkn Y` under an ordered eigenbasis. -/
theorem IsOrderedEigenbasis.isospectralPencilEval_injective
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Function.Injective (isospectralPencilEval lam phi k hk1 hkn) :=
  Function.LeftInverse.injective (h.isospectralPencilRecover_eval hk1 hkn)

/-- Spectral decomposition of `L₀` itself as `isospectralPencilEval` at
$\mathrm{Diag}(\lambda_{k+1} - \lambda_k, \dots, \lambda_n - \lambda_k)$. -/
theorem IsOrderedEigenbasis.eq_isospectralPencilEval_diagonal
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    L₀ = isospectralPencilEval lam phi k hk1 hkn
      (Matrix.diagonal fun r : Fin (n - k) ↦ lam ⟨k + r.1, by omega⟩ - lam ⟨k - 1, by omega⟩) := by
  rw [isospectralPencilEval_diagonal, isospectralFixedMatrix_def,
    lowEigenMatrix_mul_lowEigenDiag_mul_transpose, highEigenMatrix_mul_transpose, Finset.smul_sum,
    add_assoc, ← Finset.sum_add_distrib]
  conv_lhs => rw [h.spectral_decomp, sum_fin_split hkn]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [sub_smul, add_sub_cancel])

private lemma isospectralFixedMatrix_mulVec_phi_aux
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (m : Fin n) :
    isospectralFixedMatrix lam phi k hk1 hkn *ᵥ phi m =
      (if m.1 < k then lam m else lam ⟨k - 1, by omega⟩) • phi m := by
  have heq_F : isospectralFixedMatrix lam phi k hk1 hkn =
      ∑ i : Fin n, (if i.1 < k then lam i else lam ⟨k - 1, by omega⟩) •
        vecMulVec (phi i) (phi i) := by
    rw [isospectralFixedMatrix_def, lowEigenMatrix_mul_lowEigenDiag_mul_transpose,
      highEigenMatrix_mul_transpose, Finset.smul_sum, sum_fin_split hkn]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [j.2])
      (Finset.sum_congr rfl fun r _ ↦ by simp [show ¬(k + r.1 < k) by omega])
  rw [heq_F, sum_vecMulVec_mulVec, Finset.sum_eq_single m]
  · rw [h.dotProduct_phi_self, mul_one]
  · intro i _ him; rw [h.dotProduct_phi_of_ne him, mul_zero, zero_smul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ m))

/-- Action of `isospectralFixedMatrix` on a low-frequency basis vector `phi i` (`i.1 < k`). -/
theorem IsOrderedEigenbasis.isospectralFixedMatrix_mulVec_phi_of_lt
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {i : Fin n} (hi : i.1 < k) :
    isospectralFixedMatrix lam phi k hk1 hkn *ᵥ phi i = lam i • phi i := by
  rw [isospectralFixedMatrix_mulVec_phi_aux h hk1 hkn i]; simp [hi]

/-- Action of `isospectralFixedMatrix` on a high-frequency basis vector `phi m` (`k ≤ m.1`). -/
theorem IsOrderedEigenbasis.isospectralFixedMatrix_mulVec_phi_of_le
    (h : IsOrderedEigenbasis L₀ lam phi) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {m : Fin n} (hm : k ≤ m.1) :
    isospectralFixedMatrix lam phi k hk1 hkn *ᵥ phi m = lam ⟨k - 1, by omega⟩ • phi m := by
  rw [isospectralFixedMatrix_mulVec_phi_aux h hk1 hkn m]; simp [not_lt.mpr hm]

/-- When `L₀` is positive semidefinite, `isospectralFixedMatrix` is positive semidefinite. -/
theorem IsOrderedEigenbasis.posSemidef_isospectralFixedMatrix
    (hL₀ : L₀.PosSemidef) (h : IsOrderedEigenbasis L₀ lam phi)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (isospectralFixedMatrix lam phi k hk1 hkn).PosSemidef := by
  have hnn := h.posSemidef_iff_lam_nonneg.mp hL₀
  have hv : ∀ i : Fin n, (vecMulVec (phi i) (phi i)).PosSemidef := fun i ↦ by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (phi i)
  rw [isospectralFixedMatrix_def, lowEigenMatrix_mul_lowEigenDiag_mul_transpose,
    highEigenMatrix_mul_transpose]
  exact (Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero fun _ _ ↦ (hv _).smul (hnn _)).add
    ((Finset.sum_induction _ (fun M : Matrix V V ℝ ↦ M.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero fun _ _ ↦ hv _).smul (hnn _))

/-- When `L₀` and `Y` are positive semidefinite, `isospectralPencilEval ... Y` is PSD. -/
theorem IsOrderedEigenbasis.posSemidef_isospectralPencilEval
    (hL₀ : L₀.PosSemidef) (h : IsOrderedEigenbasis L₀ lam phi)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hY : Y.PosSemidef) :
    (isospectralPencilEval lam phi k hk1 hkn Y).PosSemidef := by
  rw [isospectralPencilEval_def]
  exact (h.posSemidef_isospectralFixedMatrix hL₀ hk1 hkn).add
    (posSemidef_highEigenMatrix_mul_mul_transpose phi k hY)

end OrderedBasisIdentities

/-! ### Upper-Triangular Coordinate Equivalence for Symmetric Matrices -/

section UpperTriangularCoordinates

/-- Linear equivalence $\mathbb{S}^m \simeq_{\mathbb{R}} \mathbb{R}^{\{(i,j) \in [m]^2 : i \le j\}}$
identifying a symmetric `m × m` matrix with its upper-triangular entries (including diagonal). -/
def symmFrobeniusUpperTriEquiv (m : ℕ) :
    SymmFrobenius (Fin m) ≃ₗ[ℝ] ({p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) where
  toFun X p := X.toMatrix p.1.1 p.1.2
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp
  invFun u := SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩)
    (by
      ext i j; simp only [transpose_apply, of_apply]
      by_cases hij : j ≤ i
      · by_cases hji : i ≤ j
        · have heq : i = j := le_antisymm hji hij; subst heq; simp
        · simp [hij, hji]
      · simp [hij, le_of_not_ge hij])
  left_inv X := by
    ext i j; simp only [SymmFrobenius.toMatrix_ofIsSymm, of_apply]
    split_ifs with h
    · rfl
    · exact X.toMatrix_apply_comm j i
  right_inv u := by ext ⟨⟨_, _⟩, hij⟩; simp [hij]

/-- Definitional expansion of `symmFrobeniusUpperTriEquiv`. -/
theorem symmFrobeniusUpperTriEquiv_def (m : ℕ) (X : SymmFrobenius (Fin m)) :
    symmFrobeniusUpperTriEquiv m X = fun p ↦ X.toMatrix p.1.1 p.1.2 := rfl

@[simp, grind =] theorem symmFrobeniusUpperTriEquiv_apply (m : ℕ) (X : SymmFrobenius (Fin m))
    (p : {p : Fin m × Fin m // p.1 ≤ p.2}) :
    symmFrobeniusUpperTriEquiv m X p = X.toMatrix p.1.1 p.1.2 := rfl

@[simp, grind =] theorem toMatrix_symmFrobeniusUpperTriEquiv_symm_apply_of_le {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) {i j : Fin m} (hij : i ≤ j) :
    ((symmFrobeniusUpperTriEquiv m).symm u).toMatrix i j = u ⟨(i, j), hij⟩ := by
  change (if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩) = u ⟨(i, j), hij⟩
  simp [hij]

/-- Lower-triangular entry (`j ≤ i`) of `(symmFrobeniusUpperTriEquiv m).symm u`. -/
theorem toMatrix_symmFrobeniusUpperTriEquiv_symm_apply_of_ge {m : ℕ}
    (u : {p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) {i j : Fin m} (hji : j ≤ i) :
    ((symmFrobeniusUpperTriEquiv m).symm u).toMatrix i j = u ⟨(j, i), hji⟩ := by
  rw [SymmFrobenius.toMatrix_apply_comm, toMatrix_symmFrobeniusUpperTriEquiv_symm_apply_of_le u hji]

private def upperTriStepEquiv (m : ℕ) :
    {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} ≃
      {p : Fin m × Fin m // p.1 ≤ p.2} ⊕ Fin (m + 1) where
  toFun p := if hj : p.1.2.1 < m then
      .inl ⟨(⟨p.1.1.1, Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp p.2) hj⟩, ⟨p.1.2.1, hj⟩),
        Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp p.2)⟩
    else .inr p.1.1
  invFun
    | .inl q => ⟨(⟨q.1.1.1, by omega⟩, ⟨q.1.2.1, by omega⟩),
        Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp q.2)⟩
    | .inr i => ⟨(i, ⟨m, Nat.lt_succ_self m⟩), Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.2)⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩; by_cases hj : j.1 < m
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]; exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp; omega)))
  right_inv x := by
    rcases x with ⟨⟨_, j⟩, _⟩ | _
    · simp only [j.2, ↓reduceDIte]
    · simp

/-- The upper-triangular index set `{(i, j) ∈ Fin m × Fin m | i ≤ j}` has cardinality
$\binom{m + 1}{2}$. -/
theorem card_upperTriIndex (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = (m + 1).choose 2 := by
  induction m with
  | zero => have : IsEmpty {p : Fin 0 × Fin 0 // p.1 ≤ p.2} := ⟨fun p ↦ Fin.elim0 p.1.1⟩; simp
  | succ m ih =>
    rw [Fintype.card_congr (upperTriStepEquiv m), Fintype.card_sum, ih, Fintype.card_fin,
      show (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 from
        Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

end UpperTriangularCoordinates

end Papers.arxiv_2306_06204
