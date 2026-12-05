module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2311_11943.EncodingAndMDS
public import Papers.arxiv_2311_11943.InNodeStorage
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Low-Cost Post-Orthogonalization and Semi-Random MDS Checksum Generators

This module formalizes the sparse post-orthogonalization transform recovering exact `Q`-factor
orthogonality, post-orthogonalized QR linear system solving, Kronecker post-orthogonalization
equivalence, and the out-of-node and in-node semi-random `Unif(0, 1)` checksum-generator
constructions and almost-sure Maximum Distance Separable (`TauCeti.IsMDS`) theorems from Quang
Minh Nguyen, Iain Weissburg, and Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR
Decomposition"* (`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.finSplitEquiv`, `vertGenBlocks`, `vertGenMatrix`, `vertGenLeft`,
  `vertGenRight`, `postOrthoBlocks`, `postOrthoMatrix`: index-split equivalence, vertical
  generator block decompositions, and sparse post-orthogonalization matrices.
* `Papers.arxiv_2311_11943.obs_G0_relation_blocks`, `obs_G0_relation`, `obs_det_fromBlocks_inv`,
  `posDef_one_add_half_mul_transpose`, `det_postOrthoMatrix`, `thm_G0`: Gram relation
  `G₀ᵀ * G₀ = I + Gᵀ * G`, Schur-complement determinant formula, positive definiteness of
  `I + (1/2) V Vᵀ`, and orthogonality/invertibility of post-orthogonalization.
* `Papers.arxiv_2311_11943.postOrtho_qr_factorization`, `postOrtho_linear_system_iff`,
  `postOrtho_unique_solution`: valid QR factorization of `G₀ * A` and equivalence of solving
  `A x = b` via triangular solve `R x = (G₀ Q₁)ᵀ (G₀ b)`.
* `Papers.arxiv_2311_11943.lem_postOrtho_kronecker_iff`, `semiRandomNodeGen`,
  `semiRandomKroneckerGen`, `iidUniformMeasure`, `semiRandomNodeGenPoly`,
  `coeff_principal_monomial_semiRandomDet`, `det_submatrix_semiRandomNodeGenPoly_ne_zero`:
  Kronecker post-orthogonalization equivalence, semi-random generator matrices, i.i.d.
  `Unif(0, 1)` product law, and polynomial determinant non-vanishing.
* `Papers.arxiv_2311_11943.thm_prob_det`, `thm_prob_det_isMDS`, `thm_prob_det_1`,
  `thm_prob_det_1_inNodeQR`, `det_firstCols_semiRandomNodeGen_eq_zero_of_lt`,
  `thm_prob_det_1_counterexample_24000_6_6_2`: almost-sure full-rank / MDS theorems for
  out-of-node and in-node semi-random generators under `2 * K ≤ p_r`, necessity of `2 * K ≤ p_r`,
  and an explicit `(n, p_r, p_c, f) = (24000, 6, 6, 2)` counterexample when `p_r < 2 * K`.

## Source correspondence

* Section 5.1 (`q_factor_protection.tex:85-135`, `\eqref{G0_formula1}`,
  `\eqref{eq:restrictionG}`, `\eqref{eq:A'}`, `\eqref{linearsolve1}`--`\eqref{linearsolve3}`):
  `vertGenBlocks`, `vertGenMatrix`, `postOrthoBlocks`, `postOrthoMatrix`, `thm_G0`,
  `postOrtho_qr_factorization`, `postOrtho_linear_system_iff`, `postOrtho_unique_solution`.
* Appendix D.3 (`app_in_node.tex:77-153`):
  `obs_G0_relation_blocks`, `obs_G0_relation`, `obs_det_fromBlocks_inv`,
  `posDef_one_add_half_mul_transpose`, `det_postOrthoMatrix`.
* Section 5.2 (`q_factor_protection.tex:151-208`, Lemma 5.2,
  `\eqref{generator_mat1}`, `\eqref{checksum_overhead1}`) and Appendix D.4
  (`app_in_node.tex:155-197`): `lem_postOrtho_kronecker_iff`, `semiRandomNodeGen`,
  `semiRandomKroneckerGen`, `block2D_semiRandom_kronecker_mul`, `semiRandomNodeGenPoly`,
  `coeff_principal_monomial_semiRandomDet`, `det_submatrix_semiRandomNodeGenPoly_ne_zero`,
  `thm_prob_det`, `thm_prob_det_isMDS`.
* Section 5.3 (`q_factor_protection.tex:326-334`): `thm_prob_det_1`, `thm_prob_det_1_inNodeQR`,
  `det_firstCols_semiRandomNodeGen_eq_zero_of_lt`,
  `thm_prob_det_1_counterexample_24000_6_6_2`.

## Formalization Notes

1. In Section 5.3 (`q_factor_protection.tex:331-333`, Theorem 5.6), the
   statement asserts that every square submatrix of the `K × p_r` matrix `G̃ = [G̃₁ | Ṽ]` from
   Construction 5.5 (`\label{const:in_node_qr}`, where `K = f + f ⌈f / (p_r - f)⌉` and
   `G̃₁ = -(1/2) Ṽ Ṽᵀ` has dimension `K × K`; note `q_factor_protection.tex:329` also has a minor
   copy-paste prose typo writing "`f × f`" for the `K × K` product `Ṽ Ṽᵀ`) is full rank with
   probability `1`, without assuming `2 * K ≤ p_r`. Whenever `1 ≤ K ≤ p_r` and `p_r < 2 * K`, the
   leading `K × K` submatrix `G̃₁ = -(1/2) Ṽ Ṽᵀ` has rank at most `p_r - K < K` for every
   realization of `Ṽ`, so its determinant vanishes deterministically
   (`det_firstCols_semiRandomNodeGen_eq_zero_of_lt`). On `(n, p_r, p_c, f) = (24000, 6, 6, 2)`,
   which satisfies all standing assumptions (`p_r = p_c`, `p_r ∣ n`, `p_r * p_c ≤ n`, `1 ≤ f`,
   and `2 * f ≤ min p_r p_c`), one has `K = inNodeQRChecksums 6 2 = 4 ≤ 6` while `2 * K = 8 > 6`,
   and `thm_prob_det_1_counterexample_24000_6_6_2` proves that the full-rank probability is `0`
   rather than `1`. Adding the sharp condition `2 * K ≤ p_r` restores probability `1`
   (`thm_prob_det_1`, `thm_prob_det_1_inNodeQR`).
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix Kronecker

/-! ### 1. Low-Cost Post-Orthogonalization and Linear System Solving -/

section PostOrthogonalization

/-- Equivalence `Fin c ⊕ Fin (n - c) ≃ Fin n` splitting `Fin n` at `c ≤ n`. -/
def finSplitEquiv {c n : ℕ} (hc : c ≤ n) : Fin c ⊕ Fin (n - c) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hc))

theorem finSplitEquiv_def {c n : ℕ} (hc : c ≤ n) :
    finSplitEquiv hc = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hc)) := by rfl

@[simp] theorem finSplitEquiv_inl_val {c n : ℕ} (hc : c ≤ n) (i : Fin c) :
    (finSplitEquiv hc (Sum.inl i)).1 = i.1 := by
  simp [finSplitEquiv]

@[simp] theorem finSplitEquiv_inr_val {c n : ℕ} (hc : c ≤ n) (j : Fin (n - c)) :
    (finSplitEquiv hc (Sum.inr j)).1 = c + j.1 := by
  simp [finSplitEquiv]

@[simp] theorem finSplitEquiv_comp_inl_eq_castLE {c n : ℕ} (hc : c ≤ n) :
    finSplitEquiv hc ∘ Sum.inl = Fin.castLE hc := by
  ext i; simp

theorem finSplitEquiv_symm_of_lt {c n : ℕ} (hc : c ≤ n) {k : Fin n} (hk : k.1 < c) :
    (finSplitEquiv hc).symm k = Sum.inl ⟨k.1, hk⟩ :=
  (finSplitEquiv hc).injective (by ext; simp)

theorem finSplitEquiv_symm_of_ge {c n : ℕ} (hc : c ≤ n) {k : Fin n} (hk : c ≤ k.1) :
    (finSplitEquiv hc).symm k = Sum.inr ⟨k.1 - c, by omega⟩ :=
  (finSplitEquiv hc).injective (by ext; simp; omega)

/-- Block-column vertical checksum generator `[G₁ | V]` indexed by `Fin c ⊕ Fin m`. -/
def vertGenBlocks {R : Type*} {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin m) R) : Matrix (Fin c) (Fin c ⊕ Fin m) R :=
  Matrix.fromCols G₁ V

theorem vertGenBlocks_def {R : Type*} {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin m) R) : vertGenBlocks G₁ V = Matrix.fromCols G₁ V := by rfl

@[simp] theorem vertGenBlocks_apply_inl {R : Type*} {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin m) R) (i j : Fin c) :
    vertGenBlocks G₁ V i (Sum.inl j) = G₁ i j := by rfl

@[simp] theorem vertGenBlocks_apply_inr {R : Type*} {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin m) R) (i : Fin c) (j : Fin m) :
    vertGenBlocks G₁ V i (Sum.inr j) = V i j := by rfl

/-- Vertical checksum generator `[G₁ | V]` of size `c × n` (`c ≤ n`) reindexed along
`finSplitEquiv hc`. -/
def vertGenMatrix {R : Type*} {c n : ℕ} (hc : c ≤ n) (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin (n - c)) R) : Matrix (Fin c) (Fin n) R :=
  (vertGenBlocks G₁ V).reindex (Equiv.refl (Fin c)) (finSplitEquiv hc)

theorem vertGenMatrix_def {R : Type*} {c n : ℕ} (hc : c ≤ n) (G₁ : Matrix (Fin c) (Fin c) R)
    (V : Matrix (Fin c) (Fin (n - c)) R) :
    vertGenMatrix hc G₁ V =
      (vertGenBlocks G₁ V).reindex (Equiv.refl (Fin c)) (finSplitEquiv hc) := by rfl

@[simp] theorem vertGenMatrix_apply_inl {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R) (i j : Fin c) :
    vertGenMatrix hc G₁ V i (finSplitEquiv hc (Sum.inl j)) = G₁ i j := by
  simp [vertGenMatrix]

@[simp] theorem vertGenMatrix_apply_inr {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R)
    (i : Fin c) (j : Fin (n - c)) :
    vertGenMatrix hc G₁ V i (finSplitEquiv hc (Sum.inr j)) = V i j := by
  simp [vertGenMatrix]

theorem vertGenMatrix_apply {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R)
    (i : Fin c) (k : Fin n) :
    vertGenMatrix hc G₁ V i k =
      if hk : k.1 < c then G₁ i ⟨k.1, hk⟩ else V i ⟨k.1 - c, by omega⟩ := by
  by_cases hk : k.1 < c
  · simp [vertGenMatrix, finSplitEquiv_symm_of_lt hc hk, hk]
  · simp [vertGenMatrix, finSplitEquiv_symm_of_ge hc (Nat.le_of_not_lt hk), hk]

/-- Leading `c × c` submatrix `G₁` of a `c × n` vertical checksum generator `G` (`c ≤ n`). -/
def vertGenLeft {R : Type*} {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) R) :
    Matrix (Fin c) (Fin c) R :=
  G.submatrix id (finSplitEquiv hc ∘ Sum.inl)

theorem vertGenLeft_def {R : Type*} {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) R) :
    vertGenLeft hc G = G.submatrix id (finSplitEquiv hc ∘ Sum.inl) := by rfl

@[simp] theorem vertGenLeft_apply {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G : Matrix (Fin c) (Fin n) R) (i j : Fin c) :
    vertGenLeft hc G i j = G i (finSplitEquiv hc (Sum.inl j)) := by rfl

/-- Trailing `c × (n - c)` submatrix `V` of a `c × n` vertical checksum generator `G` (`c ≤ n`). -/
def vertGenRight {R : Type*} {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) R) :
    Matrix (Fin c) (Fin (n - c)) R :=
  G.submatrix id (finSplitEquiv hc ∘ Sum.inr)

theorem vertGenRight_def {R : Type*} {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) R) :
    vertGenRight hc G = G.submatrix id (finSplitEquiv hc ∘ Sum.inr) := by rfl

@[simp] theorem vertGenRight_apply {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G : Matrix (Fin c) (Fin n) R) (i : Fin c) (j : Fin (n - c)) :
    vertGenRight hc G i j = G i (finSplitEquiv hc (Sum.inr j)) := by rfl

@[simp] theorem vertGenLeft_vertGenMatrix {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R) :
    vertGenLeft hc (vertGenMatrix hc G₁ V) = G₁ := by
  ext i j; simp

@[simp] theorem vertGenRight_vertGenMatrix {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R) :
    vertGenRight hc (vertGenMatrix hc G₁ V) = V := by
  ext i j; simp

@[simp] theorem vertGenMatrix_vertGenLeft_vertGenRight {R : Type*} {c n : ℕ} (hc : c ≤ n)
    (G : Matrix (Fin c) (Fin n) R) :
    vertGenMatrix hc (vertGenLeft hc G) (vertGenRight hc G) = G := by
  ext i k
  obtain ⟨x, rfl⟩ := (finSplitEquiv hc).surjective k
  rcases x with j | j <;> simp

/-- Block post-orthogonalization matrix `[I_c + G₁, V; Vᵀ, -I_m]` on `Fin c ⊕ Fin m`. -/
def postOrthoBlocks {R : Type*} [Add R] [Neg R] [Zero R] [One R] {c m : ℕ}
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R) :
    Matrix (Fin c ⊕ Fin m) (Fin c ⊕ Fin m) R :=
  Matrix.fromBlocks (1 + G₁) V Vᵀ (-1)

theorem postOrthoBlocks_def {R : Type*} [Add R] [Neg R] [Zero R] [One R] {c m : ℕ}
    (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R) :
    postOrthoBlocks G₁ V = Matrix.fromBlocks (1 + G₁) V Vᵀ (-1) := by rfl

@[simp] theorem postOrthoBlocks_apply_inl_inl {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R) (i j : Fin c) :
    postOrthoBlocks G₁ V (Sum.inl i) (Sum.inl j) = (1 + G₁) i j := by rfl

@[simp] theorem postOrthoBlocks_apply_inl_inr {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R)
    (i : Fin c) (j : Fin m) :
    postOrthoBlocks G₁ V (Sum.inl i) (Sum.inr j) = V i j := by rfl

@[simp] theorem postOrthoBlocks_apply_inr_inl {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R)
    (i : Fin m) (j : Fin c) :
    postOrthoBlocks G₁ V (Sum.inr i) (Sum.inl j) = V j i := by rfl

@[simp] theorem postOrthoBlocks_apply_inr_inr {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin m) R) (i j : Fin m) :
    postOrthoBlocks G₁ V (Sum.inr i) (Sum.inr j) = (-1 : Matrix (Fin m) (Fin m) R) i j := by rfl

/-- Sparse `n × n` post-orthogonalization matrix `G₀` built from the `c × c` and `c × (n - c)`
blocks of `G : Matrix (Fin c) (Fin n) R` (`c ≤ n`). -/
def postOrthoMatrix {R : Type*} [Add R] [Neg R] [Zero R] [One R] {c n : ℕ} (hc : c ≤ n)
    (G : Matrix (Fin c) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G)).reindex
    (finSplitEquiv hc) (finSplitEquiv hc)

theorem postOrthoMatrix_def {R : Type*} [Add R] [Neg R] [Zero R] [One R] {c n : ℕ} (hc : c ≤ n)
    (G : Matrix (Fin c) (Fin n) R) :
    postOrthoMatrix hc G =
      (postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G)).reindex
        (finSplitEquiv hc) (finSplitEquiv hc) := by rfl

@[simp] theorem postOrthoMatrix_apply_split {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) R) (x y : Fin c ⊕ Fin (n - c)) :
    postOrthoMatrix hc G (finSplitEquiv hc x) (finSplitEquiv hc y) =
      postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G) x y := by
  simp [postOrthoMatrix]

@[simp] theorem postOrthoMatrix_vertGenMatrix {R : Type*} [Add R] [Neg R] [Zero R] [One R]
    {c n : ℕ} (hc : c ≤ n) (G₁ : Matrix (Fin c) (Fin c) R) (V : Matrix (Fin c) (Fin (n - c)) R) :
    postOrthoMatrix hc (vertGenMatrix hc G₁ V) =
      (postOrthoBlocks G₁ V).reindex (finSplitEquiv hc) (finSplitEquiv hc) := by
  simp [postOrthoMatrix]

/-- Block-form Gram identity: when `G₁ = -(1/2) • (V * Vᵀ)`, `G₁` and `postOrthoBlocks G₁ V` are
symmetric and `(postOrthoBlocks G₁ V)ᵀ * postOrthoBlocks G₁ V = 1 + [G₁ | V]ᵀ * [G₁ | V]`. -/
theorem obs_G0_relation_blocks {c m : ℕ} (G₁ : Matrix (Fin c) (Fin c) ℝ)
    (V : Matrix (Fin c) (Fin m) ℝ) (hG₁ : G₁ = -(1 / 2 : ℝ) • (V * Vᵀ)) :
    G₁ᵀ = G₁ ∧
      (postOrthoBlocks G₁ V)ᵀ = postOrthoBlocks G₁ V ∧
      (postOrthoBlocks G₁ V)ᵀ * postOrthoBlocks G₁ V =
        1 + (vertGenBlocks G₁ V)ᵀ * vertGenBlocks G₁ V := by
  have hsymm : G₁ᵀ = G₁ := by
    rw [hG₁, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG0_symm : (postOrthoBlocks G₁ V)ᵀ = postOrthoBlocks G₁ V := by
    rw [postOrthoBlocks_def, Matrix.fromBlocks_transpose, Matrix.transpose_add,
      Matrix.transpose_one, hsymm, Matrix.transpose_transpose, Matrix.transpose_neg,
      Matrix.transpose_one]
  refine ⟨hsymm, hG0_symm, ?_⟩
  have hcols_gram : (vertGenBlocks G₁ V)ᵀ * vertGenBlocks G₁ V =
      Matrix.fromBlocks (G₁ᵀ * G₁) (G₁ᵀ * V) (Vᵀ * G₁) (Vᵀ * V) := by
    have htr : (vertGenBlocks G₁ V)ᵀ = Matrix.fromRows G₁ᵀ Vᵀ := by
      ext x i; rcases x with j | j <;> rfl
    rw [htr, vertGenBlocks_def, Matrix.fromRows_mul_fromCols]
  rw [hG0_symm, postOrthoBlocks_def, Matrix.fromBlocks_multiply, hcols_gram,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  have hcancel : G₁ + G₁ + V * Vᵀ = 0 := by
    ext i j
    simp only [hG₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring
  have h11 : (1 + G₁) * (1 + G₁) + V * Vᵀ = 1 + G₁ᵀ * G₁ := by
    calc (1 + G₁) * (1 + G₁) + V * Vᵀ
        = 1 + (G₁ + G₁ + V * Vᵀ) + G₁ * G₁ := by noncomm_ring
      _ = 1 + G₁ᵀ * G₁ := by rw [hcancel, add_zero, hsymm]
  have h12 : (1 + G₁) * V + V * (-1 : Matrix (Fin m) (Fin m) ℝ) = 0 + G₁ᵀ * V := by
    rw [hsymm, Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]
    abel
  have h21 : Vᵀ * (1 + G₁) + (-1 : Matrix (Fin m) (Fin m) ℝ) * Vᵀ = 0 + Vᵀ * G₁ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
    abel
  have h22 : Vᵀ * V + (-1 : Matrix (Fin m) (Fin m) ℝ) * (-1) = 1 + Vᵀ * V := by
    noncomm_ring
  rw [h11, h12, h21, h22]

/-- Matrix Gram identity: under `vertGenLeft hc G = -(1/2) • (vertGenRight hc G * (vertGenRight
hc G)ᵀ)`, `postOrthoMatrix hc G` is symmetric and `(postOrthoMatrix hc G)ᵀ * postOrthoMatrix hc G =
1 + Gᵀ * G`. -/
theorem obs_G0_relation {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ)
    (hG : vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ)) :
    (vertGenLeft hc G)ᵀ = vertGenLeft hc G ∧
      (postOrthoMatrix hc G)ᵀ = postOrthoMatrix hc G ∧
      (postOrthoMatrix hc G)ᵀ * postOrthoMatrix hc G = 1 + Gᵀ * G := by
  obtain ⟨hG1_symm, hB_symm, hB_gram⟩ :=
    obs_G0_relation_blocks (vertGenLeft hc G) (vertGenRight hc G) hG
  let e := (finSplitEquiv hc).symm
  have hG0_sub : postOrthoMatrix hc G =
      (postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix e e := rfl
  have hG0_symm : (postOrthoMatrix hc G)ᵀ = postOrthoMatrix hc G := by
    rw [hG0_sub, Matrix.transpose_submatrix, hB_symm]
  refine ⟨hG1_symm, hG0_symm, ?_⟩
  have hmul_G0 : (postOrthoMatrix hc G)ᵀ * postOrthoMatrix hc G =
      ((postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G))ᵀ *
        postOrthoBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix e e := by
    rw [hG0_symm, hB_symm, hG0_sub]
    exact Matrix.submatrix_mul_equiv _ _ e e e
  have hG_eq : G = (vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix id e := by
    conv_lhs => rw [← vertGenMatrix_vertGenLeft_vertGenRight hc G]
    rfl
  have hmul_G : Gᵀ * G =
      ((vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G))ᵀ *
        vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix e e := by
    conv_lhs => rw [hG_eq]
    rw [Matrix.transpose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ e (Equiv.refl (Fin c)) e
  calc (postOrthoMatrix hc G)ᵀ * postOrthoMatrix hc G
      = (1 + (vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G))ᵀ *
          vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix e e := by
          rw [hmul_G0, hB_gram]
    _ = (1 : Matrix (Fin c ⊕ Fin (n - c)) (Fin c ⊕ Fin (n - c)) ℝ).submatrix e e +
          ((vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G))ᵀ *
            vertGenBlocks (vertGenLeft hc G) (vertGenRight hc G)).submatrix e e := rfl
    _ = 1 + Gᵀ * G := by rw [Matrix.submatrix_one_equiv, hmul_G]

/-- Schur-complement determinant formula for a `2 × 2` block matrix with invertible bottom-right
block `D`. -/
theorem obs_det_fromBlocks_inv {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin m) (Fin m) R) (hD : IsUnit D.det) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let _ : Invertible D := Matrix.invertibleOfIsUnitDet D hD
  rw [Matrix.det_fromBlocks₂₂ A B C D, Matrix.invOf_eq_nonsing_inv]

/-- Positive definiteness of `I_c + (1/2) • (V * Vᵀ)` for every real `c × m` matrix `V`. -/
theorem posDef_one_add_half_mul_transpose {c m : ℕ} (V : Matrix (Fin c) (Fin m) ℝ) :
    ((1 : Matrix (Fin c) (Fin c) ℝ) + (1 / 2 : ℝ) • (V * Vᵀ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · simp only [star_trivial]
    have hexpand : z ⬝ᵥ ((1 + (1 / 2 : ℝ) • (V * Vᵀ)) *ᵥ z) =
        z ⬝ᵥ z + (1 / 2 : ℝ) * ((Vᵀ *ᵥ z) ⬝ᵥ (Vᵀ *ᵥ z)) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hexpand]
    have hVz_nonneg : 0 ≤ (1 / 2 : ℝ) * ((Vᵀ *ᵥ z) ⬝ᵥ (Vᵀ *ᵥ z)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i : Fin c, z i ≠ 0 := Function.ne_iff.mp hz
    have hz_pos : 0 < z ⬝ᵥ z :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith

/-- Determinant identity for `postOrthoMatrix hc G`, together with evaluation and non-vanishing
under `vertGenLeft hc G = -(1/2) • (vertGenRight hc G * (vertGenRight hc G)ᵀ)`. -/
theorem det_postOrthoMatrix {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ) :
    (postOrthoMatrix hc G).det =
      (-1 : ℝ) ^ (n - c) *
        (1 + vertGenLeft hc G + vertGenRight hc G * (vertGenRight hc G)ᵀ).det ∧
      (vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ) →
        (postOrthoMatrix hc G).det =
          (-1 : ℝ) ^ (n - c) *
            (1 + (1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ)).det ∧
          (postOrthoMatrix hc G).det ≠ 0) := by
  let G₁ := vertGenLeft hc G
  let V := vertGenRight hc G
  let D : Matrix (Fin (n - c)) (Fin (n - c)) ℝ := -1
  have hD_det : D.det = (-1 : ℝ) ^ (n - c) := by
    simp [D, Matrix.det_neg, Fintype.card_fin]
  have hD_unit : IsUnit D.det := by
    rw [hD_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  have hD_inv : D⁻¹ = -1 := by
    have hsq : (-1 : Matrix (Fin (n - c)) (Fin (n - c)) ℝ) * D = 1 := by simp [D]
    have hmul : -1 = D⁻¹ := by
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD_unit] using congrArg (· * D⁻¹) hsq
    exact hmul.symm
  have hdet : (postOrthoMatrix hc G).det = (-1 : ℝ) ^ (n - c) * (1 + G₁ + V * Vᵀ).det := by
    rw [postOrthoMatrix_def, Matrix.det_reindex_self, postOrthoBlocks_def,
      obs_det_fromBlocks_inv (1 + G₁) V Vᵀ D hD_unit, hD_det, hD_inv]
    congr 2
    simp [sub_eq_add_neg, add_assoc]
  refine ⟨hdet, fun hG₁ ↦ ?_⟩
  have hsimp : 1 + G₁ + V * Vᵀ = 1 + (1 / 2 : ℝ) • (V * Vᵀ) := by
    ext i j
    simp only [G₁, hG₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdet, hsimp]
  refine ⟨rfl, mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_⟩
  exact (posDef_one_add_half_mul_transpose V).det_pos.ne'

/-- Post-orthogonalization theorem: if `G` satisfies the restriction
`vertGenLeft hc G = -(1/2) • (vertGenRight hc G * (vertGenRight hc G)ᵀ)` and the vertically
encoded factor `vertEncodedMatrix Q₁ G` has orthonormal columns, then `postOrthoMatrix hc G * Q₁`
has orthonormal columns and `postOrthoMatrix hc G` is invertible. -/
theorem thm_G0 {c n k : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ)
    (hG : vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ))
    (Q₁ : Matrix (Fin n) (Fin k) ℝ) (hQ : (vertEncodedMatrix Q₁ G).IsUnitaryCols) :
    ((postOrthoMatrix hc G * Q₁).IsUnitaryCols ∧
      (postOrthoMatrix hc G * Q₁)ᵀ * (postOrthoMatrix hc G * Q₁) = 1) ∧
      IsUnit (postOrthoMatrix hc G).det ∧ IsUnit (postOrthoMatrix hc G) := by
  have hQ_gram : (vertEncodedMatrix Q₁ G)ᵀ * vertEncodedMatrix Q₁ G = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hG0_rel := (obs_G0_relation hc G hG).2.2
  have northo : (postOrthoMatrix hc G * Q₁)ᵀ * (postOrthoMatrix hc G * Q₁) = 1 := by
    calc (postOrthoMatrix hc G * Q₁)ᵀ * (postOrthoMatrix hc G * Q₁)
        = Q₁ᵀ * ((postOrthoMatrix hc G)ᵀ * postOrthoMatrix hc G) * Q₁ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₁ᵀ * (1 + Gᵀ * G) * Q₁ := by rw [hG0_rel]
      _ = (vertEncodedMatrix Q₁ G)ᵀ * vertEncodedMatrix Q₁ G :=
            (vertEncodedMatrix_transpose_mul_self Q₁ G).symm
      _ = 1 := hQ_gram
  have hunitary : (postOrthoMatrix hc G * Q₁).IsUnitaryCols := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using northo
  have hdet_ne : (postOrthoMatrix hc G).det ≠ 0 := ((det_postOrthoMatrix hc G).2 hG).2
  have hdet_unit : IsUnit (postOrthoMatrix hc G).det := isUnit_iff_ne_zero.mpr hdet_ne
  exact ⟨⟨hunitary, northo⟩, hdet_unit, (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit⟩

/-- Valid QR factorization `(G₀ * Q₁) * R` of the transformed matrix `A' = G₀ * A`. -/
theorem postOrtho_qr_factorization {c n k : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ)
    (hG : vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ))
    {A Q₁ : Matrix (Fin n) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hA : A = Q₁ * R) (hQ : (vertEncodedMatrix Q₁ G).IsUnitaryCols)
    (hR : R.IsUpperTriangular) :
    let G₀ := postOrthoMatrix hc G
    G₀ * A = (G₀ * Q₁) * R ∧ (G₀ * Q₁).IsUnitaryCols ∧ R.IsUpperTriangular := by
  intro G₀
  exact ⟨by rw [hA, Matrix.mul_assoc], (thm_G0 hc G hG Q₁ hQ).1.1, hR⟩

/-- Equivalence of the square linear system `A *ᵥ x = b` with the post-orthogonalized triangular
system `R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)`. -/
theorem postOrtho_linear_system_iff {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ)
    (hG : vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ))
    {A Q₁ R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q₁ * R)
    (hQ : (vertEncodedMatrix Q₁ G).IsUnitaryCols) (x b : Fin n → ℝ) :
    let G₀ := postOrthoMatrix hc G
    (A *ᵥ x = b ↔ (G₀ * A) *ᵥ x = G₀ *ᵥ b) ∧
      ((G₀ * A) *ᵥ x = G₀ *ᵥ b ↔ ((G₀ * Q₁) * R) *ᵥ x = G₀ *ᵥ b) ∧
      (((G₀ * Q₁) * R) *ᵥ x = G₀ *ᵥ b ↔
        (G₀ * Q₁)ᵀ *ᵥ (((G₀ * Q₁) * R) *ᵥ x) = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)) ∧
      (A *ᵥ x = b ↔ R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)) := by
  intro G₀
  obtain ⟨⟨_, hQ_left⟩, hdetG₀, _⟩ := thm_G0 hc G hG Q₁ hQ
  have hQ_right : (G₀ * Q₁) * (G₀ * Q₁)ᵀ = 1 := mul_eq_one_comm.mp hQ_left
  have hG₀_inv : G₀⁻¹ * G₀ = 1 := Matrix.nonsing_inv_mul G₀ hdetG₀
  have h1 : A *ᵥ x = b ↔ (G₀ * A) *ᵥ x = G₀ *ᵥ b := by
    rw [← Matrix.mulVec_mulVec]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h' := congrArg (G₀⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, hG₀_inv, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hG₀_inv, Matrix.one_mulVec] at h'
  have h2 : (G₀ * A) *ᵥ x = G₀ *ᵥ b ↔ ((G₀ * Q₁) * R) *ᵥ x = G₀ *ᵥ b := by
    rw [hA, Matrix.mul_assoc]
  have h3 : ((G₀ * Q₁) * R) *ᵥ x = G₀ *ᵥ b ↔
      (G₀ * Q₁)ᵀ *ᵥ (((G₀ * Q₁) * R) *ᵥ x) = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b) := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h' := congrArg ((G₀ * Q₁) *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, hQ_right, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hQ_right, Matrix.one_mulVec] at h'
  have hsimp_lhs : (G₀ * Q₁)ᵀ *ᵥ (((G₀ * Q₁) * R) *ᵥ x) = R *ᵥ x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ_left, Matrix.one_mul]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3, hsimp_lhs]

/-- Unique solution formula `x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b))` when `R` is invertible. -/
theorem postOrtho_unique_solution {c n : ℕ} (hc : c ≤ n) (G : Matrix (Fin c) (Fin n) ℝ)
    (hG : vertGenLeft hc G = -(1 / 2 : ℝ) • (vertGenRight hc G * (vertGenRight hc G)ᵀ))
    {A Q₁ R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q₁ * R)
    (hQ : (vertEncodedMatrix Q₁ G).IsUnitaryCols) (hR : IsUnit R.det) (x b : Fin n → ℝ) :
    let G₀ := postOrthoMatrix hc G
    A *ᵥ x = b ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)) := by
  intro G₀
  rw [(postOrtho_linear_system_iff hc G hG hA hQ x b).2.2.2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (R⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR, Matrix.one_mulVec] at h'
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR, Matrix.one_mulVec]

end PostOrthogonalization

/-! ### 2. Kronecker Equivalence and Semi-Random Code Constructions -/

section SemiRandomCode

/-- Equivalence of the post-orthogonalization restriction between a Kronecker-lifted vertical
generator `[G̃₁ ⊗ₖ I_b | Ṽ ⊗ₖ I_b]` (`0 < b`) and its node-level template `[G̃₁ | Ṽ]`. -/
theorem lem_postOrtho_kronecker_iff {m_r k b : ℕ} (hb : 0 < b)
    (G₁Tilde : Matrix (Fin m_r) (Fin m_r) ℝ) (VTilde : Matrix (Fin m_r) (Fin k) ℝ) :
    G₁Tilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ) =
      -(1 / 2 : ℝ) •
        ((VTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ)) *
          (VTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))ᵀ) ↔
      G₁Tilde = -(1 / 2 : ℝ) • (VTilde * VTildeᵀ) := by
  have hrhs :
      -(1 / 2 : ℝ) •
          ((VTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ)) *
            (VTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ))ᵀ) =
        (-(1 / 2 : ℝ) • (VTilde * VTildeᵀ)) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ) := by
    rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul, mul_one,
      Matrix.smul_kronecker]
  rw [hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (· ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ)) h⟩
  ext i j
  let u₀ : Fin b := ⟨0, hb⟩
  have heval := congrFun (congrFun h (i, u₀)) (j, u₀)
  simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using heval

/-- Semi-random `K × p_r` node-level vertical checksum generator `[-(1/2) • (Ṽ * Ṽᵀ) | Ṽ]`. -/
noncomputable def semiRandomNodeGen {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) : Matrix (Fin K) (Fin p_r) ℝ :=
  vertGenMatrix hf (-(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ)) Vtilde

theorem semiRandomNodeGen_def {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) :
    semiRandomNodeGen hf Vtilde =
      vertGenMatrix hf (-(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ)) Vtilde := by rfl

@[simp] theorem vertGenLeft_semiRandomNodeGen {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) :
    vertGenLeft hf (semiRandomNodeGen hf Vtilde) = -(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ) := by
  simp [semiRandomNodeGen]

@[simp] theorem vertGenRight_semiRandomNodeGen {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) :
    vertGenRight hf (semiRandomNodeGen hf Vtilde) = Vtilde := by
  simp [semiRandomNodeGen]

/-- Every `semiRandomNodeGen hf Vtilde` satisfies the post-orthogonalization restriction. -/
theorem semiRandomNodeGen_postOrtho {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) :
    vertGenLeft hf (semiRandomNodeGen hf Vtilde) =
      -(1 / 2 : ℝ) •
        (vertGenRight hf (semiRandomNodeGen hf Vtilde) *
          (vertGenRight hf (semiRandomNodeGen hf Vtilde))ᵀ) := by
  simp

/-- Flattened `(K * b) × (p_r * b)` Kronecker vertical checksum generator `G = G̃ ⊗ I_b`
reindexed along `finProdFinEquiv`. -/
noncomputable def semiRandomKroneckerGen {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) (b : ℕ) :
    Matrix (Fin (K * b)) (Fin (p_r * b)) ℝ :=
  (kroneckerVertGen (semiRandomNodeGen hf Vtilde) b).reindex finProdFinEquiv finProdFinEquiv

theorem semiRandomKroneckerGen_def {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) (b : ℕ) :
    semiRandomKroneckerGen hf Vtilde b =
      (kroneckerVertGen (semiRandomNodeGen hf Vtilde) b).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

@[simp] theorem semiRandomKroneckerGen_apply_prod {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) (b : ℕ)
    (i : Fin K) (u : Fin b) (t : Fin p_r) (v : Fin b) :
    semiRandomKroneckerGen hf Vtilde b (finProdFinEquiv (i, u)) (finProdFinEquiv (t, v)) =
      if u = v then semiRandomNodeGen hf Vtilde i t else 0 := by
  simp [semiRandomKroneckerGen]

/-- Flattened `(K * b) × (p_r * b)` semi-random Kronecker generator satisfies the full-dimension
post-orthogonalization condition for `thm_G0`. -/
theorem semiRandomKroneckerGen_postOrtho {K p_r : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) (b : ℕ) :
    let hKb : K * b ≤ p_r * b := Nat.mul_le_mul_right b hf
    vertGenLeft hKb (semiRandomKroneckerGen hf Vtilde b) =
      -(1 / 2 : ℝ) •
        (vertGenRight hKb (semiRandomKroneckerGen hf Vtilde b) *
          (vertGenRight hKb (semiRandomKroneckerGen hf Vtilde b))ᵀ) := by
  intro hKb
  let eR : Fin ((p_r - K) * b) ≃ Fin (p_r * b - K * b) :=
    finCongr (Nat.sub_mul p_r K b)
  let G₁K : Matrix (Fin K × Fin b) (Fin K × Fin b) ℝ :=
    (-(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ)) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ)
  let VK : Matrix (Fin K × Fin b) (Fin (p_r - K) × Fin b) ℝ :=
    Vtilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℝ)
  have hleft : ∀ (i j : Fin K) (u v : Fin b),
      vertGenLeft hKb (semiRandomKroneckerGen hf Vtilde b)
          (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
        G₁K (i, u) (j, v) := by
    intro i j u v
    have hidx : finSplitEquiv hKb (Sum.inl (finProdFinEquiv (j, v))) =
        finProdFinEquiv (finSplitEquiv hf (Sum.inl j), v) := by
      ext; simp [finProdFinEquiv]
    rw [vertGenLeft_apply, hidx, semiRandomKroneckerGen_apply_prod,
      semiRandomNodeGen_def, vertGenMatrix_apply_inl]
    simp [G₁K, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hright : ∀ (i : Fin K) (u : Fin b) (s : Fin (p_r - K)) (w : Fin b),
      vertGenRight hKb (semiRandomKroneckerGen hf Vtilde b)
          (finProdFinEquiv (i, u)) (eR (finProdFinEquiv (s, w))) =
        VK (i, u) (s, w) := by
    intro i u s w
    have hidx : finSplitEquiv hKb (Sum.inr (eR (finProdFinEquiv (s, w)))) =
        finProdFinEquiv (finSplitEquiv hf (Sum.inr s), w) := by
      ext
      simp only [finSplitEquiv_inr_val, eR, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    rw [vertGenRight_apply, hidx, semiRandomKroneckerGen_apply_prod,
      semiRandomNodeGen_def, vertGenMatrix_apply_inr]
    simp [VK, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hgram : G₁K = -(1 / 2 : ℝ) • (VK * VKᵀ) := by
    simp only [G₁K, VK]
    rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul, mul_one,
      Matrix.smul_kronecker]
  ext x y
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [hleft, hgram, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← (finProdFinEquiv.trans eR).sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun ⟨s, w⟩ _ ↦ ?_
  simp only [Equiv.trans_apply, Matrix.transpose_apply]
  rw [hright, hright]

/-- Block-level vertical checksum linear combination for `semiRandomNodeGen` on a 2D processor
grid. -/
theorem block2D_semiRandom_kronecker_mul {K p_r p_c b_r b_c : ℕ} (hf : K ≤ p_r)
    (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ)
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) ℝ) (i : Fin K) (j : Fin p_c) :
    block2D (kroneckerVertGen (semiRandomNodeGen hf Vtilde) b_r * A) i j =
      ∑ t : Fin p_r, semiRandomNodeGen hf Vtilde i t • block2D A t j :=
  block2D_kroneckerVertGen_mul (semiRandomNodeGen hf Vtilde) A i j

/-! ### 3. Canonical i.i.d. Uniform(0, 1) Product Measure and Polynomial Determinant -/

/-- The uniform measure on `(0, 1]` (or any `(a, b]`) assigns measure zero to every singleton. -/
theorem nullSingletonClass_uniformMeasure (a b : ℝ) :
    MeasureTheory.NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : ({x} ∩ Set.Ioc a b : Set ℝ) ⊆ {x} := Set.inter_subset_left
  have hvol : MeasureTheory.volume ({x} ∩ Set.Ioc a b : Set ℝ) = 0 :=
    MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton x)
  simp [hvol]

/-- Product probability measure on `Fin K × Fin M → ℝ` with i.i.d. `Unif(0, 1)` entries. -/
noncomputable def iidUniformMeasure (K M : ℕ) : MeasureTheory.Measure (Fin K × Fin M → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin K × Fin M ↦ TauCeti.Probability.uniformMeasure 0 1

theorem iidUniformMeasure_def (K M : ℕ) :
    iidUniformMeasure K M =
      MeasureTheory.Measure.pi fun _ : Fin K × Fin M ↦
        TauCeti.Probability.uniformMeasure 0 1 := by rfl

instance instIsProbabilityMeasureIidUniformMeasure (K M : ℕ) :
    MeasureTheory.IsProbabilityMeasure (iidUniformMeasure K M) := by
  rw [iidUniformMeasure_def]
  infer_instance

/-- Every coordinate `(i, j)` under `iidUniformMeasure K M` has marginal law
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_eval_iidUniformMeasure {K M : ℕ} (ij : Fin K × Fin M) :
    (iidUniformMeasure K M).map (Function.eval ij) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [iidUniformMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin K × Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) ij).map_eq

/-- All `K × M` coordinates `(fun v ↦ v ij)` are mutually independent under
`iidUniformMeasure K M`. -/
theorem iIndepFun_eval_iidUniformMeasure (K M : ℕ) :
    ProbabilityTheory.iIndepFun (fun (ij : Fin K × Fin M) (v : Fin K × Fin M → ℝ) ↦ v ij)
      (iidUniformMeasure K M) := by
  rw [iidUniformMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Generic `K × M` matrix of polynomial indeterminates `X (i, j)`. -/
noncomputable def semiRandomVPoly (K M : ℕ) :
    Matrix (Fin K) (Fin M) (MvPolynomial (Fin K × Fin M) ℝ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

theorem semiRandomVPoly_def (K M : ℕ) :
    semiRandomVPoly K M = Matrix.of fun i j ↦ MvPolynomial.X (i, j) := by rfl

@[simp] theorem semiRandomVPoly_apply (K M : ℕ) (i : Fin K) (j : Fin M) :
    semiRandomVPoly K M i j = MvPolynomial.X (i, j) := by rfl

/-- Polynomial `K × p_r` vertical checksum generator `[-(1/2) • (V_poly * V_polyᵀ) | V_poly]` in
the indeterminates `Fin K × Fin (p_r - K)`. -/
noncomputable def semiRandomNodeGenPoly {K p_r : ℕ} (hf : K ≤ p_r) :
    Matrix (Fin K) (Fin p_r) (MvPolynomial (Fin K × Fin (p_r - K)) ℝ) :=
  let Vp := semiRandomVPoly K (p_r - K)
  vertGenMatrix hf ((-(1 / 2 : ℝ)) • (Vp * Vpᵀ)) Vp

theorem semiRandomNodeGenPoly_def {K p_r : ℕ} (hf : K ≤ p_r) :
    semiRandomNodeGenPoly hf =
      vertGenMatrix hf
        ((-(1 / 2 : ℝ)) •
          (semiRandomVPoly K (p_r - K) * (semiRandomVPoly K (p_r - K))ᵀ))
        (semiRandomVPoly K (p_r - K)) := by rfl

/-- Entrywise evaluation of `semiRandomNodeGenPoly hf` at `v : Fin K × Fin (p_r - K) → ℝ` yields
`semiRandomNodeGen hf (Matrix.of (Function.curry v))`. -/
theorem map_eval_semiRandomNodeGenPoly {K p_r : ℕ} (hf : K ≤ p_r)
    (v : Fin K × Fin (p_r - K) → ℝ) :
    (semiRandomNodeGenPoly hf).map (MvPolynomial.eval v) =
      semiRandomNodeGen hf (Matrix.of (Function.curry v)) := by
  ext i k
  obtain ⟨x, rfl⟩ := (finSplitEquiv hf).surjective k
  rcases x with j | j
  · simp only [semiRandomNodeGenPoly_def, semiRandomNodeGen_def, Matrix.map_apply,
      vertGenMatrix_apply_inl, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      semiRandomVPoly_apply, Matrix.of_apply, Function.curry_apply]
    simp [Algebra.smul_def]
  · simp [semiRandomNodeGenPoly_def, semiRandomNodeGen_def, Function.curry_apply]

/-- Evaluating the polynomial determinant of any `k × k` submatrix of `semiRandomNodeGenPoly hf` at
`v` equals the real determinant of the corresponding submatrix of `semiRandomNodeGen`. -/
theorem eval_det_submatrix_semiRandomNodeGenPoly {K p_r k : ℕ} (hf : K ≤ p_r)
    (r : Fin k → Fin K) (c : Fin k → Fin p_r) (v : Fin K × Fin (p_r - K) → ℝ) :
    MvPolynomial.eval v (((semiRandomNodeGenPoly hf).submatrix r c).det) =
      ((semiRandomNodeGen hf (Matrix.of (Function.curry v))).submatrix r c).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hsub : ((semiRandomNodeGenPoly hf).submatrix r c).map (MvPolynomial.eval v) =
      ((semiRandomNodeGenPoly hf).map (MvPolynomial.eval v)).submatrix r c := rfl
  rw [hsub, map_eval_semiRandomNodeGenPoly]

/-! ### 4. Principal Monomial Coefficient and General Submatrix Non-Vanishing -/

private lemma prod_monomial_finset {σ : Type*} {α : Type*} (s : Finset α)
    (d : α → σ →₀ ℕ) (c : α → ℝ) :
    ∏ x ∈ s, MvPolynomial.monomial (d x) (c x) =
      MvPolynomial.monomial (∑ x ∈ s, d x) (∏ x ∈ s, c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha,
        Finset.prod_insert ha]

/-- Column embedding selecting the first `t` columns of `G̃₁` and the first `n_s - t` columns of
`Ṽ` inside a `K × p_r` generator (`t ≤ n_s ≤ K`, `2 * K ≤ p_r`). -/
def principalSubmatrixCols {K p_r n_s t : ℕ} (h2K : 2 * K ≤ p_r) (hns : n_s ≤ K)
    (ht : t ≤ n_s) : Fin n_s ↪ Fin p_r :=
  (finSplitEquiv ht).symm.toEmbedding.trans <|
    (Function.Embedding.sumMap (Fin.castLEEmb (ht.trans hns))
      (Fin.castLEEmb (by omega : n_s - t ≤ p_r - K))).trans
      (finSplitEquiv (by omega : K ≤ p_r)).toEmbedding

theorem principalSubmatrixCols_def {K p_r n_s t : ℕ} (h2K : 2 * K ≤ p_r) (hns : n_s ≤ K)
    (ht : t ≤ n_s) :
    principalSubmatrixCols h2K hns ht =
      (finSplitEquiv ht).symm.toEmbedding.trans
        ((Function.Embedding.sumMap (Fin.castLEEmb (ht.trans hns))
          (Fin.castLEEmb (by omega : n_s - t ≤ p_r - K))).trans
          (finSplitEquiv (by omega : K ≤ p_r)).toEmbedding) := by rfl

/-- Target monomial `ψ = (∏_{i < t} X_{i, M - 1 - i}^2) * (∏_{l < n_s - t} X_{t + l, l})` in the
Leibniz expansion of a principal `n_s × n_s` submatrix with `t` columns from `G̃₁` and `n_s - t`
columns from `Ṽ`. -/
noncomputable def principalMonomial {K p_r n_s t : ℕ} (h2K : 2 * K ≤ p_r) (hns : n_s ≤ K)
    (ht : t ≤ n_s) : (Fin K × Fin (p_r - K)) →₀ ℕ :=
  (∑ i : Fin t,
    Finsupp.single (⟨i.1, by omega⟩, ⟨p_r - K - 1 - i.1, by omega⟩) 2) +
  (∑ l : Fin (n_s - t),
    Finsupp.single (⟨t + l.1, by omega⟩, ⟨l.1, by omega⟩) 1)

theorem principalMonomial_def {K p_r n_s t : ℕ} (h2K : 2 * K ≤ p_r) (hns : n_s ≤ K)
    (ht : t ≤ n_s) :
    principalMonomial h2K hns ht =
      (∑ i : Fin t,
        Finsupp.single (⟨i.1, by omega⟩, ⟨p_r - K - 1 - i.1, by omega⟩) 2) +
      (∑ l : Fin (n_s - t),
        Finsupp.single (⟨t + l.1, by omega⟩, ⟨l.1, by omega⟩) 1) := by rfl

private lemma finsupp_finset_sum_apply {α β : Type*} (s : Finset α) (f : α → β →₀ ℕ) (b : β) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- In the Leibniz determinant expansion of the `n_s × n_s` submatrix with `t` columns from `G̃₁`
and `n_s - t` columns from `Ṽ`, the monomial `principalMonomial h2K hns ht` appears uniquely in
the identity permutation term with coefficient `(-1 / 2 : ℝ) ^ t`. -/
theorem coeff_principal_monomial_semiRandomDet {K p_r n_s t : ℕ} (h2K : 2 * K ≤ p_r)
    (hns : n_s ≤ K) (ht : t ≤ n_s) :
    (((semiRandomNodeGenPoly (by omega : K ≤ p_r)).submatrix (Fin.castLEEmb hns)
      (principalSubmatrixCols h2K hns ht)).det).coeff (principalMonomial h2K hns ht) =
      (-1 / 2 : ℝ) ^ t := by
  let hf : K ≤ p_r := by omega
  let e := finSplitEquiv ht
  let S := (semiRandomNodeGenPoly hf).submatrix (Fin.castLEEmb hns)
    (principalSubmatrixCols h2K hns ht)
  let B := S.reindex e.symm e.symm
  have hdet_eq : S.det = B.det := (Matrix.det_reindex_self e.symm S).symm
  let rowOf : Fin t ⊕ Fin (n_s - t) → Fin K := Fin.castLE hns ∘ e
  have hrow_inj : Function.Injective rowOf := (Fin.castLEEmb hns).injective.comp e.injective
  have hrow_inl : ∀ i : Fin t, rowOf (Sum.inl i) = ⟨i.1, by omega⟩ := fun i ↦ by
    ext; simp [rowOf, e]
  have hrow_inr : ∀ l : Fin (n_s - t), rowOf (Sum.inr l) = ⟨t + l.1, by omega⟩ := fun l ↦ by
    ext; simp [rowOf, e]
  let jRev : Fin t → Fin (p_r - K) := fun i ↦ ⟨p_r - K - 1 - i.1, by omega⟩
  let jLow : Fin (n_s - t) → Fin (p_r - K) := fun l ↦ ⟨l.1, by omega⟩
  have hB_inl : ∀ (x : Fin t ⊕ Fin (n_s - t)) (i : Fin t),
      B x (Sum.inl i) =
        ∑ j : Fin (p_r - K),
          MvPolynomial.monomial
            (Finsupp.single (rowOf x, j) 1 + Finsupp.single (rowOf (Sum.inl i), j) 1)
            (-1 / 2 : ℝ) := by
    intro x i
    have hc_inl : principalSubmatrixCols h2K hns ht (e (Sum.inl i)) =
        finSplitEquiv hf (Sum.inl (rowOf (Sum.inl i))) := by
      ext; simp [principalSubmatrixCols, e, rowOf]
    change semiRandomNodeGenPoly hf (rowOf x)
      (principalSubmatrixCols h2K hns ht (e (Sum.inl i))) = _
    rw [hc_inl, semiRandomNodeGenPoly_def, vertGenMatrix_apply_inl]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, semiRandomVPoly_apply,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, Finset.mul_sum, MvPolynomial.C_mul_monomial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  have hB_inr : ∀ (x : Fin t ⊕ Fin (n_s - t)) (l : Fin (n_s - t)),
      B x (Sum.inr l) = MvPolynomial.monomial (Finsupp.single (rowOf x, jLow l) 1) 1 := by
    intro x l
    have hc_inr : principalSubmatrixCols h2K hns ht (e (Sum.inr l)) =
        finSplitEquiv hf (Sum.inr (jLow l)) := by
      ext; simp [principalSubmatrixCols, e, jLow]
    change semiRandomNodeGenPoly hf (rowOf x)
      (principalSubmatrixCols h2K hns ht (e (Sum.inr l))) = _
    rw [hc_inr, semiRandomNodeGenPoly_def, vertGenMatrix_apply_inr, semiRandomVPoly_apply,
      MvPolynomial.X]
  let degOf : Equiv.Perm (Fin t ⊕ Fin (n_s - t)) → (Fin t → Fin (p_r - K)) →
      (Fin K × Fin (p_r - K)) →₀ ℕ := fun σ J ↦
    (∑ i : Fin t,
      (Finsupp.single (rowOf (σ (Sum.inl i)), J i) 1 +
        Finsupp.single (rowOf (Sum.inl i), J i) 1)) +
    (∑ l : Fin (n_s - t), Finsupp.single (rowOf (σ (Sum.inr l)), jLow l) 1)
  have hterm : ∀ σ : Equiv.Perm (Fin t ⊕ Fin (n_s - t)),
      (∏ x : Fin t ⊕ Fin (n_s - t), B (σ x) x) =
        ∑ J : Fin t → Fin (p_r - K),
          MvPolynomial.monomial (degOf σ J) ((-1 / 2 : ℝ) ^ t) := by
    intro σ
    rw [Fintype.prod_sum_type]
    simp_rw [hB_inl, hB_inr]
    rw [Fintype.prod_sum, prod_monomial_finset, Finset.prod_const_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [prod_monomial_finset, MvPolynomial.monomial_mul_monomial, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let ψ := principalMonomial h2K hns ht
  have hψ_eval : ∀ (r' : Fin K) (j' : Fin (p_r - K)),
      ψ (r', j') =
        (∑ i : Fin t, if r' = rowOf (Sum.inl i) ∧ j' = jRev i then 2 else 0) +
        (∑ l : Fin (n_s - t), if r' = rowOf (Sum.inr l) ∧ j' = jLow l then 1 else 0) := by
    intro r' j'
    simp only [ψ, principalMonomial_def, Finsupp.add_apply, finsupp_finset_sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hrow_inl i, Finsupp.single_apply]
      simp [Prod.mk.injEq, eq_comm, jRev]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hrow_inr l, Finsupp.single_apply]
      simp [Prod.mk.injEq, eq_comm, jLow]
  have hdeg_pos_inl1 : ∀ σ J (i : Fin t), 1 ≤ degOf σ J (rowOf (Sum.inl i), J i) := by
    intro σ J i
    let f : Fin t → (Fin K × Fin (p_r - K)) →₀ ℕ := fun i' ↦
      Finsupp.single (rowOf (σ (Sum.inl i')), J i') 1 +
        Finsupp.single (rowOf (Sum.inl i'), J i') 1
    have hle : f i (rowOf (Sum.inl i), J i) ≤ (∑ i' : Fin t, f i') (rowOf (Sum.inl i), J i) := by
      rw [finsupp_finset_sum_apply]
      exact Finset.single_le_sum (f := fun i' ↦ f i' (rowOf (Sum.inl i), J i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h1 : 1 ≤ f i (rowOf (Sum.inl i), J i) := by
      simp [f, Finsupp.single_apply]
    have hadd : (∑ i' : Fin t, f i') (rowOf (Sum.inl i), J i) ≤
        degOf σ J (rowOf (Sum.inl i), J i) := Nat.le_add_right _ _
    exact h1.trans (hle.trans hadd)
  have hdeg_pos_inl2 : ∀ σ J (i : Fin t), 1 ≤ degOf σ J (rowOf (σ (Sum.inl i)), J i) := by
    intro σ J i
    let f : Fin t → (Fin K × Fin (p_r - K)) →₀ ℕ := fun i' ↦
      Finsupp.single (rowOf (σ (Sum.inl i')), J i') 1 +
        Finsupp.single (rowOf (Sum.inl i'), J i') 1
    have hle : f i (rowOf (σ (Sum.inl i)), J i) ≤
        (∑ i' : Fin t, f i') (rowOf (σ (Sum.inl i)), J i) := by
      rw [finsupp_finset_sum_apply]
      exact Finset.single_le_sum (f := fun i' ↦ f i' (rowOf (σ (Sum.inl i)), J i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h1 : 1 ≤ f i (rowOf (σ (Sum.inl i)), J i) := by
      simp [f, Finsupp.single_apply]
    have hadd : (∑ i' : Fin t, f i') (rowOf (σ (Sum.inl i)), J i) ≤
        degOf σ J (rowOf (σ (Sum.inl i)), J i) := Nat.le_add_right _ _
    exact h1.trans (hle.trans hadd)
  have hdeg_pos_inr : ∀ σ J (l : Fin (n_s - t)),
      1 ≤ degOf σ J (rowOf (σ (Sum.inr l)), jLow l) := by
    intro σ J l
    let g : Fin (n_s - t) → (Fin K × Fin (p_r - K)) →₀ ℕ := fun l' ↦
      Finsupp.single (rowOf (σ (Sum.inr l')), jLow l') 1
    have hle : g l (rowOf (σ (Sum.inr l)), jLow l) ≤
        (∑ l' : Fin (n_s - t), g l') (rowOf (σ (Sum.inr l)), jLow l) := by
      rw [finsupp_finset_sum_apply]
      exact Finset.single_le_sum (f := fun l' ↦ g l' (rowOf (σ (Sum.inr l)), jLow l))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
    have h1 : 1 ≤ g l (rowOf (σ (Sum.inr l)), jLow l) := by simp [g]
    have hadd : (∑ l' : Fin (n_s - t), g l') (rowOf (σ (Sum.inr l)), jLow l) ≤
        degOf σ J (rowOf (σ (Sum.inr l)), jLow l) := Nat.le_add_left _ _
    exact h1.trans (hle.trans hadd)
  have hunique : ∀ σ J, degOf σ J = ψ ↔ σ = 1 ∧ J = jRev := by
    intro σ J
    constructor
    · intro hEq
      have hJ : J = jRev := by
        funext i
        have hpos : 1 ≤ ψ (rowOf (Sum.inl i), J i) := hEq ▸ hdeg_pos_inl1 σ J i
        rw [hψ_eval] at hpos
        have hsum2 : (∑ l : Fin (n_s - t),
            if rowOf (Sum.inl i) = rowOf (Sum.inr l) ∧ J i = jLow l then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [hrow_inj.eq_iff]
        rw [hsum2, add_zero, Finset.sum_eq_single i] at hpos
        · by_contra hne
          simp [hne] at hpos
        · intro i' _ hi'
          simp [hrow_inj.eq_iff, hi'.symm]
        · simp
      have hσ_inl : ∀ i : Fin t, σ (Sum.inl i) = Sum.inl i := by
        intro i
        have hpos : 1 ≤ ψ (rowOf (σ (Sum.inl i)), jRev i) := by
          have := hEq ▸ hdeg_pos_inl2 σ J i
          rwa [hJ] at this
        rw [hψ_eval] at hpos
        have hsum2 : (∑ l : Fin (n_s - t),
            if rowOf (σ (Sum.inl i)) = rowOf (Sum.inr l) ∧ jRev i = jLow l then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by
            have hne : jRev i ≠ jLow l := by
              intro h; have hv := congrArg Fin.val h; dsimp [jRev, jLow] at hv; omega
            simp [hne]
        rw [hsum2, add_zero, Finset.sum_eq_single i] at hpos
        · by_contra hne
          have hrow_ne : rowOf (σ (Sum.inl i)) ≠ rowOf (Sum.inl i) := mt hrow_inj.eq_iff.mp hne
          simp [hrow_ne] at hpos
        · intro i' _ hi'
          have hne : jRev i ≠ jRev i' := by
            intro h; apply hi'; ext; have hv := congrArg Fin.val h; dsimp [jRev] at hv; omega
          simp [hne]
        · simp
      have hσ_inr : ∀ l : Fin (n_s - t), σ (Sum.inr l) = Sum.inr l := by
        intro l
        have hpos : 1 ≤ ψ (rowOf (σ (Sum.inr l)), jLow l) := hEq ▸ hdeg_pos_inr σ J l
        rw [hψ_eval] at hpos
        have hsum1 : (∑ i : Fin t,
            if rowOf (σ (Sum.inr l)) = rowOf (Sum.inl i) ∧ jLow l = jRev i then 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hne : jLow l ≠ jRev i := by
              intro h; have hv := congrArg Fin.val h; dsimp [jRev, jLow] at hv; omega
            simp [hne]
        rw [hsum1, zero_add, Finset.sum_eq_single l] at hpos
        · by_contra hne
          have hrow_ne : rowOf (σ (Sum.inr l)) ≠ rowOf (Sum.inr l) := mt hrow_inj.eq_iff.mp hne
          simp [hrow_ne] at hpos
        · intro l' _ hl'
          have hne : jLow l ≠ jLow l' := by
            intro h; apply hl'; ext; exact (congrArg Fin.val h).symm
          simp [hne]
        · simp
      refine ⟨?_, hJ⟩
      ext x; rcases x with i | l
      · exact hσ_inl i
      · exact hσ_inr l
    · rintro ⟨rfl, rfl⟩
      simp only [degOf, ψ, principalMonomial_def, Equiv.Perm.coe_one, id_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finsupp.single_add, hrow_inl i]
  rw [hdet_eq, Matrix.det_apply, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin t ⊕ Fin (n_s - t)))]
  · rw [Equiv.Perm.sign_one, one_smul, hterm 1, MvPolynomial.coeff_sum,
      Finset.sum_eq_single jRev]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd ((hunique 1 jRev).mpr
        ⟨rfl, rfl⟩) h]
    · intro J _ hJ
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
      intro hEq
      exact absurd ((hunique 1 J).mp hEq).2 hJ
    · simp
  · intro σ _ hσ
    have h0 : (∑ J : Fin t → Fin (p_r - K),
        (MvPolynomial.monomial (degOf σ J) ((-1 / 2 : ℝ) ^ t)).coeff ψ) = 0 :=
      Finset.sum_eq_zero fun J _ ↦ by
        rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun hEq ↦ absurd ((hunique σ J).mp hEq).1 hσ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul, hterm σ, MvPolynomial.coeff_sum, h0]
    · rw [hs, Units.neg_smul, one_smul, MvPolynomial.coeff_neg, hterm σ,
        MvPolynomial.coeff_sum, h0, neg_zero]
  · simp

/-- General polynomial submatrix non-vanishing: whenever `2 * K ≤ p_r`, every `k × k` embedded
submatrix of `semiRandomNodeGenPoly` has non-zero polynomial determinant. -/
theorem det_submatrix_semiRandomNodeGenPoly_ne_zero {K p_r k : ℕ} (h2K : 2 * K ≤ p_r)
    (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r) :
    ((semiRandomNodeGenPoly (by omega : K ≤ p_r)).submatrix r c).det ≠ 0 := by
  classical
  let hf : K ≤ p_r := by omega
  have hkK : k ≤ K := by simpa using Fintype.card_le_of_embedding r
  let L := {u : Fin k // (c u).1 < K}
  let Rsub := {u : Fin k // ¬ (c u).1 < K}
  let t := Fintype.card L
  let tR := Fintype.card Rsub
  let eSplit : L ⊕ Rsub ≃ Fin k := Equiv.sumCompl (fun u : Fin k ↦ (c u).1 < K)
  have hcards : t + tR = k := by
    simpa [t, tR, Fintype.card_sum] using Fintype.card_congr eSplit
  let eA : Fin t ≃ L := (Fintype.equivFin L).symm
  let eB : Fin tR ≃ Rsub := (Fintype.equivFin Rsub).symm
  let eAB : Fin t ⊕ Fin tR ≃ Fin k := (Equiv.sumCongr eA eB).trans eSplit
  let c₂ : Rsub ↪ Fin (p_r - K) :=
    ⟨fun b ↦ ⟨(c b.1).1 - K, by have := b.2; have := (c b.1).2; omega⟩, fun b₁ b₂ h ↦ by
      have hv := congrArg Fin.val h
      dsimp at hv
      have hb₁ : K ≤ (c b₁.1).1 := Nat.le_of_not_lt b₁.2
      have hb₂ : K ≤ (c b₂.1).1 := Nat.le_of_not_lt b₂.2
      exact Subtype.ext (c.injective (Fin.ext (by omega)))⟩
  have hc₂_val : ∀ b : Rsub, (c₂ b).1 = (c b.1).1 - K := fun _ ↦ rfl
  let img_c₂ : Finset (Fin (p_r - K)) := Finset.univ.map c₂
  have hcard_compl : t ≤ Fintype.card ↥(img_c₂ᶜ) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_univ]
    change t ≤ (p_r - K) - tR
    omega
  let ellSub : Fin t ↪ ↥(img_c₂ᶜ) :=
    (Fin.castLEEmb hcard_compl).trans (Fintype.equivFin ↥(img_c₂ᶜ)).symm.toEmbedding
  let ell : Fin t ↪ Fin (p_r - K) := ellSub.trans (Function.Embedding.subtype _)
  have hell_not_c₂ : ∀ (s : Fin t) (b : Rsub), c₂ b ≠ ell s := by
    intro s b h
    have hmem : ell s ∈ img_c₂ := by simp [img_c₂, ← h]
    exact (Finset.mem_compl.mp (ellSub s).2) hmem
  let V₀ : Matrix (Fin K) (Fin (p_r - K)) ℝ := Matrix.of fun i j ↦
    if hj : ∃ b : Rsub, c₂ b = j then
      if i = r (Classical.choose hj).1 then 1 else 0
    else if hs : ∃ s : Fin t, ell s = j then
      ((i.1 : ℝ) + 1) ^ (Classical.choose hs).1
    else 0
  have hV₀_c₂ : ∀ (i : Fin K) (b : Rsub), V₀ i (c₂ b) = if i = r b.1 then 1 else 0 := by
    intro i b
    have hj : ∃ b' : Rsub, c₂ b' = c₂ b := ⟨b, rfl⟩
    have hchoose : Classical.choose hj = b := c₂.injective (Classical.choose_spec hj)
    dsimp [V₀]
    rw [dite_eq_left_of_eq_true (eq_true hj), hchoose]
  have hV₀_ell : ∀ (i : Fin K) (s : Fin t), V₀ i (ell s) = ((i.1 : ℝ) + 1) ^ s.1 := by
    intro i s
    have hno : ¬ ∃ b : Rsub, c₂ b = ell s := fun ⟨b, hb⟩ ↦ hell_not_c₂ s b hb
    have hs : ∃ s' : Fin t, ell s' = ell s := ⟨s, rfl⟩
    have hchoose : Classical.choose hs = s := ell.injective (Classical.choose_spec hs)
    dsimp [V₀]
    rw [dite_eq_right_of_eq_false (eq_false hno), dite_eq_left_of_eq_true (eq_true hs), hchoose]
  let M : Matrix (Fin k) (Fin k) ℝ := (semiRandomNodeGen hf V₀).submatrix r c
  suffices hM : M.det ≠ 0 by
    intro hzero
    have heval := eval_det_submatrix_semiRandomNodeGenPoly hf r c (Function.uncurry V₀)
    have hV_eq : Matrix.of (Function.curry (Function.uncurry V₀)) = V₀ := by
      ext i j; rfl
    rw [hzero, map_zero, hV_eq] at heval
    exact hM heval.symm
  let x : Fin t → ℝ := fun u ↦ ((r (eA u).1).1 : ℝ) + 1
  let y : Fin t → ℝ := fun w ↦ ((c (eA w).1).1 : ℝ) + 1
  let A_blk : Matrix (Fin t) (Fin t) ℝ :=
    (-1 / 2 : ℝ) • (Matrix.vandermonde x * (Matrix.vandermonde y)ᵀ)
  let C_blk : Matrix (Fin tR) (Fin t) ℝ :=
    Matrix.of fun b u ↦ M (eAB (Sum.inr b)) (eAB (Sum.inl u))
  have hreidx : M.reindex eAB.symm eAB.symm = Matrix.fromBlocks A_blk 0 C_blk 1 := by
    ext p q
    rcases p with u | b₁ <;> rcases q with w | b₂
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₁]
      have hc_lt : (c (eA w).1).1 < K := (eA w).2
      have hc_eq : c (eA w).1 = finSplitEquiv hf (Sum.inl ⟨(c (eA w).1).1, hc_lt⟩) := by
        ext; simp
      change semiRandomNodeGen hf V₀ (r (eA u).1) (c (eA w).1) = A_blk u w
      rw [hc_eq, semiRandomNodeGen_def, vertGenMatrix_apply_inl]
      have hsum_eq :
          (∑ j : Fin (p_r - K), V₀ (r (eA u).1) j * V₀ ⟨(c (eA w).1).1, hc_lt⟩ j) =
            ∑ s : Fin t, x u ^ s.1 * y w ^ s.1 := by
        have hsub_sum :
            (∑ j ∈ Finset.univ.map ell, V₀ (r (eA u).1) j * V₀ ⟨(c (eA w).1).1, hc_lt⟩ j) =
              ∑ j : Fin (p_r - K), V₀ (r (eA u).1) j * V₀ ⟨(c (eA w).1).1, hc_lt⟩ j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
          by_cases hjb : ∃ b : Rsub, c₂ b = j
          · obtain ⟨b, rfl⟩ := hjb
            have hne_u : (eA u).1 ≠ b.1 := fun hEq ↦ b.2 (hEq ▸ (eA u).2)
            have hne_r : r (eA u).1 ≠ r b.1 := mt r.injective.eq_iff.mp hne_u
            rw [hV₀_c₂ (r (eA u).1) b, ite_eq_right_iff.mpr fun h ↦ absurd h hne_r, zero_mul]
          · have hno_s : ¬ ∃ s : Fin t, ell s = j := fun ⟨s, hs⟩ ↦
              hj_not (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, hs⟩)
            have h0 : V₀ (r (eA u).1) j = 0 := by
              dsimp [V₀]
              rw [dite_eq_right_of_eq_false (eq_false hjb),
                dite_eq_right_of_eq_false (eq_false hno_s)]
            rw [h0, zero_mul]
        rw [← hsub_sum, Finset.sum_map Finset.univ ell
          (fun j ↦ V₀ (r (eA u).1) j * V₀ ⟨(c (eA w).1).1, hc_lt⟩ j)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hV₀_ell, hV₀_ell]
      simp only [A_blk, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.vandermonde_apply, smul_eq_mul]
      rw [hsum_eq]
      ring
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hc_eq : c (eB b₂).1 = finSplitEquiv hf (Sum.inr (c₂ (eB b₂))) := by
        ext
        have hb₂ : K ≤ (c (eB b₂).1).1 := Nat.le_of_not_lt (eB b₂).2
        simp only [finSplitEquiv_inr_val, hc₂_val]; omega
      change semiRandomNodeGen hf V₀ (r (eA u).1) (c (eB b₂).1) = 0
      rw [hc_eq, semiRandomNodeGen_def, vertGenMatrix_apply_inr, hV₀_c₂]
      have hne_u : (eA u).1 ≠ (eB b₂).1 := fun hEq ↦ (eB b₂).2 (hEq ▸ (eA u).2)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (mt r.injective.eq_iff.mp hne_u)
    · rfl
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply]
      have hc_eq : c (eB b₂).1 = finSplitEquiv hf (Sum.inr (c₂ (eB b₂))) := by
        ext
        have hb₂ : K ≤ (c (eB b₂).1).1 := Nat.le_of_not_lt (eB b₂).2
        simp only [finSplitEquiv_inr_val, hc₂_val]; omega
      change semiRandomNodeGen hf V₀ (r (eB b₁).1) (c (eB b₂).1) = if b₁ = b₂ then 1 else 0
      rw [hc_eq, semiRandomNodeGen_def, vertGenMatrix_apply_inr, hV₀_c₂]
      have hinj : r (eB b₁).1 = r (eB b₂).1 ↔ b₁ = b₂ := by
        rw [r.injective.eq_iff, Subtype.ext_iff.symm, eB.injective.eq_iff]
      simp [hinj]
  have hdet_M : M.det = A_blk.det := by
    rw [← Matrix.det_reindex_self eAB.symm M, hreidx, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
  rw [hdet_M]
  have hx_inj : Function.Injective x := fun u₁ u₂ h ↦ by
    have hnat : (r (eA u₁).1).1 = (r (eA u₂).1).1 :=
      Nat.cast_injective (add_right_cancel h)
    exact eA.injective (Subtype.ext (r.injective (Fin.ext hnat)))
  have hy_inj : Function.Injective y := fun w₁ w₂ h ↦ by
    have hnat : (c (eA w₁).1).1 = (c (eA w₂).1).1 :=
      Nat.cast_injective (add_right_cancel h)
    exact eA.injective (Subtype.ext (c.injective (Fin.ext hnat)))
  dsimp only [A_blk]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (pow_ne_zero t (by norm_num : (-1 / 2 : ℝ) ≠ 0))
    (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hy_inj))

/-! ### 5. Almost-Sure Full Rank, MDS Property, Necessity, and In-Node Counterexample -/

private lemma prob_eq_one_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] {S : Set Ω}
    (h : P Sᶜ = 0) : P S = 1 := by
  apply le_antisymm MeasureTheory.prob_le_one
  calc (1 : ENNReal) = P Set.univ := MeasureTheory.measure_univ.symm
    _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P S + P Sᶜ := MeasureTheory.measure_union_le S Sᶜ
    _ = P S := by rw [h, add_zero]

/-- General semi-random full-rank theorem: when `2 * K ≤ p_r`, the `K × p_r` generator
`semiRandomNodeGen` drawn with i.i.d. `Unif(0, 1)` entries in `Ṽ` is totally nonsingular and has
full rank on every square submatrix with probability `1`. -/
theorem thm_prob_det_1 {K p_r : ℕ} (h2K : 2 * K ≤ p_r) :
    let hf : K ≤ p_r := by omega
    let P := iidUniformMeasure K (p_r - K)
    P {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))} = 1 ∧
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hf (Matrix.of (Function.curry v))).submatrix r c).rank = k} = 1 := by
  intro hf P
  have hnull_inst : ∀ _ : Fin K × Fin (p_r - K),
      MeasureTheory.NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    fun _ ↦ nullSingletonClass_uniformMeasure 0 1
  let Idx := (k : Fin (K + 1)) × (Fin k.1 ↪ Fin K) × (Fin k.1 ↪ Fin p_r)
  let bad : Idx → Set (Fin K × Fin (p_r - K) → ℝ) := fun idx ↦
    {v | MvPolynomial.eval v
      (((semiRandomNodeGenPoly hf).submatrix idx.2.1 idx.2.2).det) = 0}
  have hbad_null : ∀ idx : Idx, P (bad idx) = 0 := fun idx ↦ by
    dsimp [P, bad]
    rw [iidUniformMeasure_def]
    exact @MvPolynomial.measure_pi_setOfPred_eval_eq_zero ℝ (Fin K × Fin (p_r - K)) _ _ _ _ _ _ _
      (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1) _ hnull_inst _
      (det_submatrix_semiRandomNodeGenPoly_ne_zero h2K idx.2.1 idx.2.2)
  have hunion_null : P (⋃ idx : Idx, bad idx) = 0 :=
    MeasureTheory.measure_iUnion_null hbad_null
  have hsub :
      {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))}ᶜ ⊆
        ⋃ idx : Idx, bad idx := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isTotallyNonsingular_iff] at hv
    push Not at hv
    obtain ⟨k, r, c, hdet0⟩ := hv
    have hk : k < K + 1 := Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_embedding r)
    refine Set.mem_iUnion.mpr ⟨⟨⟨k, hk⟩, r, c⟩, ?_⟩
    simp only [bad, Set.mem_ofPred_eq, eval_det_submatrix_semiRandomNodeGenPoly, hdet0]
  have hprob_tns :
      P {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))} = 1 :=
    prob_eq_one_of_compl_null P (MeasureTheory.measure_mono_null hsub hunion_null)
  have hset_eq :
      {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hf (Matrix.of (Function.curry v))).submatrix r c).rank = k} =
      {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))} := by
    ext v
    exact (isTotallyNonsingular_iff_forall_submatrix_rank_eq _).symm
  exact ⟨hprob_tns, hset_eq ▸ hprob_tns⟩

/-- Out-of-node semi-random full-rank theorem: when `2 * f ≤ p_r`, every square submatrix of the
`f × p_r` generator `semiRandomNodeGen` has full rank (equivalently, is totally nonsingular) with
probability `1`. -/
theorem thm_prob_det {f p_r : ℕ} (h2f : 2 * f ≤ p_r) :
    let hf : f ≤ p_r := by omega
    let P := iidUniformMeasure f (p_r - f)
    P {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))} = 1 ∧
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hf (Matrix.of (Function.curry v))).submatrix r c).rank = k} = 1 :=
  thm_prob_det_1 h2f

/-- Out-of-node semi-random MDS theorem: when `0 < p_r` and `2 * f ≤ p_r`, the systematic linear
code `verticalSystematicCode` of `semiRandomNodeGen` satisfies `TauCeti.IsMDS` with probability
`1`. -/
theorem thm_prob_det_isMDS {f p_r : ℕ} (hp : 0 < p_r) (h2f : 2 * f ≤ p_r) :
    let hf : f ≤ p_r := by omega
    let P := iidUniformMeasure f (p_r - f)
    P {v | @TauCeti.IsMDS ℝ (Fin (p_r + f)) _ (Classical.decEq ℝ) _
      (verticalSystematicCode (semiRandomNodeGen hf (Matrix.of (Function.curry v))))} = 1 := by
  intro hf P
  have hset :
      {v | @TauCeti.IsMDS ℝ (Fin (p_r + f)) _ (Classical.decEq ℝ) _
        (verticalSystematicCode (semiRandomNodeGen hf (Matrix.of (Function.curry v))))} =
      {v | IsTotallyNonsingular (semiRandomNodeGen hf (Matrix.of (Function.curry v)))} := by
    ext v
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    exact isMDS_verticalSystematicCode_iff_isTotallyNonsingular hp _
  rw [hset]
  exact (thm_prob_det h2f).1

/-- In-node `Q`-factor semi-random full-rank and fault-recovery theorem: for
`K = inNodeQRChecksums p_r f` satisfying `2 * inNodeQRChecksums p_r f ≤ p_r`, every square
submatrix of the `K × p_r` semi-random generator has full rank with probability `1` (and when
`0 < p_r` and `f < p_r`, achieves `f`-node in-node recovery with probability `1`). -/
theorem thm_prob_det_1_inNodeQR {p_r f : ℕ} (h2K : 2 * inNodeQRChecksums p_r f ≤ p_r) :
    let K := inNodeQRChecksums p_r f
    let hK : K ≤ p_r := by omega
    let P := iidUniformMeasure K (p_r - K)
    P {v | IsTotallyNonsingular (semiRandomNodeGen hK (Matrix.of (Function.curry v)))} = 1 ∧
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hK (Matrix.of (Function.curry v))).submatrix r c).rank = k} = 1 ∧
      (0 < p_r → f < p_r → ∀ (procD : Fin p_r → Fin p_r) (procC : Fin K → Fin p_r),
        IsBalancedDataDist procD → IsLoadBalancedChecksumDist procC →
        P {v | CanRecoverInNode procD procC
          (semiRandomNodeGen hK (Matrix.of (Function.curry v))) f} = 1) := by
  intro K hK P
  obtain ⟨htns, hrank⟩ := thm_prob_det_1 h2K
  refine ⟨htns, hrank, fun hp hf_lt procD procC hD hC ↦ ?_⟩
  apply le_antisymm MeasureTheory.prob_le_one
  rw [← htns]
  refine MeasureTheory.measure_mono fun v hMDS ↦ ?_
  exact rem_alt_in_node hp hf_lt hD hC hMDS (by rw [inNodeMinChecksums_self hp])

/-- Necessity of `2 * K ≤ p_r`: whenever `K ≤ p_r` and `p_r < 2 * K`, for every matrix
`Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ`, the leading `K × K` submatrix `G̃₁` of
`semiRandomNodeGen hKp Vtilde` has rank strictly less than `K` and determinant `0`, so
`semiRandomNodeGen hKp Vtilde` is never totally nonsingular. -/
theorem det_firstCols_semiRandomNodeGen_eq_zero_of_lt {K p_r : ℕ}
    (hKp : K ≤ p_r) (hlt : p_r < 2 * K) (Vtilde : Matrix (Fin K) (Fin (p_r - K)) ℝ) :
    ((semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
        (Fin.castLEEmb hKp)).rank < K ∧
      ((semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
        (Fin.castLEEmb hKp)).det = 0 ∧
      ¬ IsTotallyNonsingular (semiRandomNodeGen hKp Vtilde) := by
  have hsub_eq :
      (semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
          (Fin.castLEEmb hKp) =
        -(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ) := by
    rw [← vertGenLeft_semiRandomNodeGen hKp Vtilde, vertGenLeft_def,
      finSplitEquiv_comp_inl_eq_castLE]
    rfl
  have hrk_prod : (Vtilde * Vtildeᵀ).rank < K :=
    (Matrix.rank_mul_le_left Vtilde Vtildeᵀ).trans_lt
      ((Matrix.rank_le_width Vtilde).trans_lt (by omega))
  have hdet_prod : (Vtilde * Vtildeᵀ).det = 0 := by
    by_contra hne
    have hrk_eq := (rank_eq_iff_isUnit_det (Vtilde * Vtildeᵀ)).mpr (isUnit_iff_ne_zero.mpr hne)
    exact hrk_prod.ne hrk_eq
  have hdet_sub :
      ((semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
        (Fin.castLEEmb hKp)).det = 0 := by
    rw [hsub_eq, Matrix.det_smul, hdet_prod, mul_zero]
  have hrk_sub :
      ((semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
        (Fin.castLEEmb hKp)).rank < K := by
    have hle : ((semiRandomNodeGen hKp Vtilde).submatrix (Function.Embedding.refl (Fin K))
        (Fin.castLEEmb hKp)).rank ≤ K := Matrix.rank_le_width _
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hunit := (rank_eq_iff_isUnit_det _).mp hEq
    exact hunit.ne_zero hdet_sub
  refine ⟨hrk_sub, hdet_sub, fun htns ↦ ?_⟩
  exact (isTotallyNonsingular_iff.mp htns K (Function.Embedding.refl (Fin K))
    (Fin.castLEEmb hKp)) hdet_sub

/-- Concrete `(n, p_r, p_c, f) = (24000, 6, 6, 2)` counterexample under all standing paper
assumptions: `K = inNodeQRChecksums 6 2 = 4 ≤ 6 = p_r`, yet `2 * K = 8 > 6`, so every realization
of `semiRandomNodeGen` fails to be totally nonsingular and the probability of full submatrix rank
is `0` (`≠ 1`). -/
theorem thm_prob_det_1_counterexample_24000_6_6_2 :
    let n : ℕ := 24000
    let p_r : ℕ := 6
    let p_c : ℕ := 6
    let f : ℕ := 2
    let K : ℕ := inNodeQRChecksums p_r f
    let hK : K ≤ p_r := by dsimp [K, p_r, f]; rw [inNodeQRChecksums_def, natDivCeil_def]; norm_num
    let P := iidUniformMeasure K (p_r - K)
    p_r = p_c ∧ p_r ∣ n ∧ p_r * p_c ≤ n ∧ 1 ≤ f ∧ 2 * f ≤ min p_r p_c ∧
      K = 4 ∧ p_r < 2 * K ∧
      (∀ v : Fin K × Fin (p_r - K) → ℝ,
        ¬ IsTotallyNonsingular (semiRandomNodeGen hK (Matrix.of (Function.curry v)))) ∧
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hK (Matrix.of (Function.curry v))).submatrix r c).rank = k} = 0 ∧
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hK (Matrix.of (Function.curry v))).submatrix r c).rank = k} ≠ 1 := by
  intro n p_r p_c f K hK P
  have hK_eq : K = 4 := by dsimp [K, p_r, f]; rw [inNodeQRChecksums_def, natDivCeil_def]
  have hlt : p_r < 2 * K := by rw [hK_eq]; norm_num [p_r]
  have hnot_tns : ∀ v : Fin K × Fin (p_r - K) → ℝ,
      ¬ IsTotallyNonsingular (semiRandomNodeGen hK (Matrix.of (Function.curry v))) :=
    fun v ↦ (det_firstCols_semiRandomNodeGen_eq_zero_of_lt hK hlt _).2.2
  have hempty :
      {v : Fin K × Fin (p_r - K) → ℝ |
        ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
          ((semiRandomNodeGen hK (Matrix.of (Function.curry v))).submatrix r c).rank = k} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [← isTotallyNonsingular_iff_forall_submatrix_rank_eq]
    exact hnot_tns v
  have hprob0 :
      P {v | ∀ (k : ℕ) (r : Fin k ↪ Fin K) (c : Fin k ↪ Fin p_r),
        ((semiRandomNodeGen hK (Matrix.of (Function.curry v))).submatrix r c).rank = k} = 0 := by
    rw [hempty, MeasureTheory.measure_empty]
  have hdvd : p_r ∣ n := ⟨4000, by norm_num [p_r, n]⟩
  refine ⟨rfl, hdvd, by norm_num [p_r, p_c, n], by norm_num [f], by norm_num [f, p_r, p_c],
    hK_eq, hlt, hnot_tns, hprob0, ?_⟩
  rw [hprob0]
  exact zero_ne_one

end SemiRandomCode

end Papers.arxiv_2311_11943
