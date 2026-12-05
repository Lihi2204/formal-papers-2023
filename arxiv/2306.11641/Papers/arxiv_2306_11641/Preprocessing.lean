module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11641.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Lattice Preprocessing, Column Permutation Invariance, and Base-B Tokenization

Formalization of the algebraic, lattice-theoretic, and statistical properties of SALSA VERDE's
data preprocessing pipeline (`arXiv:2306.11641`, §2 `main.tex:229–241,294` and §5 `main.tex:529`).

## Main definitions

* `Papers.arxiv_2306_11641.picanteLatticeMatrix`, `Papers.arxiv_2306_11641.verdeLatticeMatrix`:
  the `2n × 2n` lattice reduction basis matrices `Λ_i` and `Λ'_i` (`main.tex:230–240`).
* `Papers.arxiv_2306_11641.blockSwapMatrix`: the unimodular block-row swap matrix relating
  PICANTE's `Λ_i` and SALSA VERDE's `Λ'_i`.
* `Papers.arxiv_2306_11641.rowBlockPair`: horizontal concatenation `[R | C]` of integer matrices.
* `Papers.arxiv_2306_11641.preprocessBatch`: lattice-reduced LWE batch
  `((R * A + q · C) mod q, R *ᵥ b mod q)`.
* `Papers.arxiv_2306_11641.permuteBatch`, `Papers.arxiv_2306_11641.permuteSecret`: the column
  permutation trick of §5 (`main.tex:529`).
* `Papers.arxiv_2306_11641.baseB`, `Papers.arxiv_2306_11641.baseTwoTokenEncode`,
  `Papers.arxiv_2306_11641.baseTwoTokenDecode`: two-token base-`B` representation
  (`main.tex:294`).

## Main results

* `Papers.arxiv_2306_11641.rowBlockPair_mul_picanteLatticeMatrix`,
  `Papers.arxiv_2306_11641.rowBlockPair_mul_verdeLatticeMatrix`: exact block products producing
  `[ω · R | R * A + q · C]` (`main.tex:234–240`).
* `Papers.arxiv_2306_11641.rowSpan_verdeLatticeMatrix_eq_picante`,
  `Papers.arxiv_2306_11641.abs_det_verdeLatticeMatrix_eq_picante`: row reordering preserves both
  the integer lattice and its covolume `|ω * q| ^ n`.
* `Papers.arxiv_2306_11641.preprocessBatch_satisfies`: preprocessing preserves the exact secret
  `s` while mapping the error vector `e` to `R *ᵥ e`.
* `Papers.arxiv_2306_11641.abs_preprocessedError_le_l2`,
  `Papers.arxiv_2306_11641.variance_preprocessedError`: smaller `R` row norms yield tighter error
  bounds and smaller error variance (`main.tex:241`).
* `Papers.arxiv_2306_11641.permuteBatch_satisfies_iff`,
  `Papers.arxiv_2306_11641.hammingNorm_permuteSecret`: column permutation preserves LWE validity,
  error, and Hamming weight (`main.tex:529`).
* `Papers.arxiv_2306_11641.baseTwoTokenEncode_bounds`: two-token base-`B` encoding bounds.
-/

public section

namespace Papers.arxiv_2306_11641

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Unimodular equivalence of PICANTE and SALSA VERDE lattice matrices -/

/-- PICANTE's `2n × 2n` lattice basis matrix
`Λ_i = [[ω · I_n, A_i], [0, q · I_n]]` (`main.tex:230–233`). -/
@[expose]
def picanteLatticeMatrix {n : ℕ} (ω q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks (ω • (1 : Matrix (Fin n) (Fin n) ℤ)) A 0 (q • (1 : Matrix (Fin n) (Fin n) ℤ))

/-- SALSA VERDE's row-reordered `2n × 2n` lattice basis matrix
`Λ'_i = [[0, q · I_n], [ω · I_n, A_i]]` (`main.tex:237–240`). -/
@[expose]
def verdeLatticeMatrix {n : ℕ} (ω q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks 0 (q • (1 : Matrix (Fin n) (Fin n) ℤ)) (ω • (1 : Matrix (Fin n) (Fin n) ℤ)) A

/-- The `2n × 2n` block-row swap matrix `[[0, I_n], [I_n, 0]]`. -/
@[expose]
def blockSwapMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks 0 1 1 0

/-- `blockSwapMatrix n` is an involution. -/
theorem blockSwapMatrix_mul_self (n : ℕ) :
    blockSwapMatrix n * blockSwapMatrix n = 1 := by
  rw [blockSwapMatrix, Matrix.fromBlocks_multiply]
  simp

/-- `blockSwapMatrix n` is the identity matrix with rows permuted by `Equiv.sumComm`. -/
theorem blockSwapMatrix_eq_submatrix_one (n : ℕ) :
    blockSwapMatrix n =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).submatrix
        (Equiv.sumComm (Fin n) (Fin n)) (Equiv.refl _) := by
  ext i j
  cases i <;> cases j <;> simp [blockSwapMatrix, Matrix.one_apply]

/-- `blockSwapMatrix n` is unimodular: `|det (blockSwapMatrix n)| = 1`. -/
theorem abs_det_blockSwapMatrix (n : ℕ) : |(blockSwapMatrix n).det| = 1 := by
  rw [blockSwapMatrix_eq_submatrix_one, Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_one]
  norm_num

/-- SALSA VERDE's `Λ'_i` is obtained from PICANTE's `Λ_i` by left multiplication with
`blockSwapMatrix n` (`main.tex:236–240`). -/
theorem verdeLatticeMatrix_eq_blockSwap_mul_picante {n : ℕ} (ω q : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    verdeLatticeMatrix ω q A = blockSwapMatrix n * picanteLatticeMatrix ω q A := by
  simp [verdeLatticeMatrix, blockSwapMatrix, picanteLatticeMatrix, Matrix.fromBlocks_multiply]

/-- Conversely, PICANTE's `Λ_i` is obtained from `Λ'_i` by left multiplication with
`blockSwapMatrix n`. -/
theorem picanteLatticeMatrix_eq_blockSwap_mul_verde {n : ℕ} (ω q : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    picanteLatticeMatrix ω q A = blockSwapMatrix n * verdeLatticeMatrix ω q A := by
  rw [verdeLatticeMatrix_eq_blockSwap_mul_picante, ← Matrix.mul_assoc,
    blockSwapMatrix_mul_self, Matrix.one_mul]

/-- The determinant of PICANTE's `2n × 2n` lattice basis matrix `Λ_i` is `(ω * q) ^ n`. -/
theorem det_picanteLatticeMatrix {n : ℕ} (ω q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    (picanteLatticeMatrix ω q A).det = (ω * q) ^ n := by
  rw [picanteLatticeMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin]
  ring

/-- SALSA VERDE's row reordering preserves the lattice covolume `|det Λ'_i| = |det Λ_i|`. -/
theorem abs_det_verdeLatticeMatrix_eq_picante {n : ℕ} (ω q : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    |(verdeLatticeMatrix ω q A).det| = |(picanteLatticeMatrix ω q A).det| := by
  rw [verdeLatticeMatrix_eq_blockSwap_mul_picante, Matrix.det_mul, abs_mul,
    abs_det_blockSwapMatrix, one_mul]

/-- The covolume of SALSA VERDE's `2n × 2n` lattice basis matrix `Λ'_i` is `|ω * q| ^ n`. -/
theorem abs_det_verdeLatticeMatrix {n : ℕ} (ω q : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    |(verdeLatticeMatrix ω q A).det| = |ω * q| ^ n := by
  rw [abs_det_verdeLatticeMatrix_eq_picante, det_picanteLatticeMatrix, abs_pow]

/-- SALSA VERDE's row-reordered basis `Λ'_i` generates the exact same `ℤ`-lattice (row span) as
PICANTE's `Λ_i` (`main.tex:236–240`). -/
theorem rowSpan_verdeLatticeMatrix_eq_picante {n : ℕ} (ω q : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    Submodule.span ℤ (Set.range (verdeLatticeMatrix ω q A)) =
      Submodule.span ℤ (Set.range (picanteLatticeMatrix ω q A)) := by
  have hrange :
      Set.range (verdeLatticeMatrix ω q A) = Set.range (picanteLatticeMatrix ω q A) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(Equiv.sumComm (Fin n) (Fin n)) i, ?_⟩
      funext j
      cases i <;> cases j <;> simp [verdeLatticeMatrix, picanteLatticeMatrix]
    · rintro ⟨i, rfl⟩
      refine ⟨(Equiv.sumComm (Fin n) (Fin n)) i, ?_⟩
      funext j
      cases i <;> cases j <;> simp [verdeLatticeMatrix, picanteLatticeMatrix]
  rw [hrange]

/-! ### Block reduction multiplication and secret preservation -/

/-- Horizontal concatenation `[R | C]` of two `m × n` integer matrices (`main.tex:234`). -/
@[expose]
def rowBlockPair {m n : ℕ} (R C : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n ⊕ Fin n) ℤ :=
  fun i ↦ Sum.elim (R i) (C i)

/-- PICANTE block-reduction identity `[R | C] * Λ_i = [ω · R | R * A + q · C]`
(`main.tex:235–236`). -/
theorem rowBlockPair_mul_picanteLatticeMatrix {m n : ℕ} (ω q : ℤ)
    (R C : Matrix (Fin m) (Fin n) ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    rowBlockPair R C * picanteLatticeMatrix ω q A =
      rowBlockPair (ω • R) (R * A + q • C) := by
  ext i j
  cases j with
  | inl j =>
    simp only [rowBlockPair, picanteLatticeMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_comm, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | inr j =>
    simp only [rowBlockPair, picanteLatticeMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, mul_comm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- SALSA VERDE block-reduction identity `[C | R] * Λ'_i = [ω · R | R * A + q · C]`
(`main.tex:236–240`). -/
theorem rowBlockPair_mul_verdeLatticeMatrix {m n : ℕ} (ω q : ℤ)
    (R C : Matrix (Fin m) (Fin n) ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    rowBlockPair C R * verdeLatticeMatrix ω q A =
      rowBlockPair (ω • R) (R * A + q • C) := by
  ext i j
  cases j with
  | inl j =>
    simp only [rowBlockPair, verdeLatticeMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_comm, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  | inr j =>
    simp only [rowBlockPair, verdeLatticeMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, mul_comm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_comm]

/-- Apply the integer lattice-reduction matrices `(R, C)` to an LWE batch `(A, b)` modulo `q`,
producing `((R * A + q · C) mod q, R *ᵥ b mod q)` (`main.tex:236`). -/
def preprocessBatch {m n q : ℕ} (R C : Matrix (Fin m) (Fin n) ℤ)
    (batch : LweBatch n n q) : LweBatch m n q where
  A := intMatToZMod q R * batch.A + intMatToZMod q ((q : ℤ) • C)
  b := intMatToZMod q R *ᵥ batch.b

/-- The `+ q · C` lattice shift vanishes modulo `q`, so the reduced public matrix equals
`R * A` modulo `q`. -/
theorem preprocessBatch_A_eq {m n q : ℕ} (R C : Matrix (Fin m) (Fin n) ℤ)
    (batch : LweBatch n n q) :
    (preprocessBatch R C batch).A = intMatToZMod q R * batch.A := by
  have hzero : intMatToZMod q ((q : ℤ) • C) = 0 := by
    ext i j
    simp
  change intMatToZMod q R * batch.A + intMatToZMod q ((q : ℤ) • C) = intMatToZMod q R * batch.A
  rw [hzero, add_zero]

/-- Lattice preprocessing preserves the LWE secret `s` identically while linearly transforming the
error vector `e` to `R *ᵥ e` (`main.tex:227,236,241`). -/
theorem preprocessBatch_satisfies {m n q : ℕ} (R C : Matrix (Fin m) (Fin n) ℤ)
    {batch : LweBatch n n q} {s e : Fin n → ℤ} (h : batch.Satisfies s e) :
    (preprocessBatch R C batch).Satisfies s (R *ᵥ e) := by
  rw [LweBatch.satisfies_iff] at h ⊢
  rw [preprocessBatch_A_eq]
  change intMatToZMod q R *ᵥ batch.b =
    (intMatToZMod q R * batch.A) *ᵥ intVecToZMod q s + intVecToZMod q (R *ᵥ e)
  have hRe : intVecToZMod q (R *ᵥ e) = intMatToZMod q R *ᵥ intVecToZMod q e := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [h, Matrix.mulVec_add, Matrix.mulVec_mulVec, hRe]

/-- Cauchy–Schwarz bound on the `k`-th preprocessed error coordinate `(R *ᵥ e) k`: smaller `ℓ²`
row norm of `R` yields a tighter error bound (`main.tex:241`). -/
theorem abs_preprocessedError_le_l2 {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℤ)
    (e : Fin n → ℤ) (k : Fin m) :
    |((R *ᵥ e) k : ℝ)| ≤
      Real.sqrt (∑ j : Fin n, (R k j : ℝ) ^ 2) *
        Real.sqrt (∑ j : Fin n, (e j : ℝ) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j ↦ (R k j : ℝ)) (fun j ↦ (e j : ℝ))
  have hcast : ((R *ᵥ e) k : ℝ) = ∑ j : Fin n, (R k j : ℝ) * (e j : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  have hsq :
      |∑ j : Fin n, (R k j : ℝ) * (e j : ℝ)| ^ 2 ≤
        (Real.sqrt (∑ j : Fin n, (R k j : ℝ) ^ 2) *
          Real.sqrt (∑ j : Fin n, (e j : ℝ) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    exact hcs
  have hnn :
      0 ≤ Real.sqrt (∑ j : Fin n, (R k j : ℝ) ^ 2) *
        Real.sqrt (∑ j : Fin n, (e j : ℝ) ^ 2) := by positivity
  nlinarith [sq_abs (∑ j : Fin n, (R k j : ℝ) * (e j : ℝ)),
    abs_nonneg (∑ j : Fin n, (R k j : ℝ) * (e j : ℝ))]

/-- Variance of the `k`-th preprocessed error coordinate `∑ j, R_{kj} * E_j` for pairwise
uncorrelated error coordinates `E_j` of common variance `σ_e ^ 2` (`main.tex:241`). -/
theorem variance_preprocessedError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℤ) (k : Fin m)
    {E : Fin n → Ω → ℝ} {σ_e : ℝ}
    (hMem : ∀ j, MemLp (E j) 2 μ)
    (hUncorr : ∀ i j, i ≠ j → cov[E i, E j; μ] = 0)
    (hVar : ∀ j, Var[E j; μ] = σ_e ^ 2) :
    Var[fun ω ↦ ∑ j : Fin n, (R k j : ℝ) * E j ω; μ] =
      (∑ j : Fin n, (R k j : ℝ) ^ 2) * σ_e ^ 2 := by
  have hMemScaled : ∀ j, MemLp (fun ω ↦ (R k j : ℝ) * E j ω) 2 μ :=
    fun j ↦ (hMem j).const_mul (R k j : ℝ)
  rw [variance_fun_sum hMemScaled]
  have hcov : ∀ i j : Fin n,
      cov[fun ω ↦ (R k i : ℝ) * E i ω, fun ω ↦ (R k j : ℝ) * E j ω; μ] =
        if i = j then (R k i : ℝ) ^ 2 * σ_e ^ 2 else 0 := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, covariance_self (hMem i).aestronglyMeasurable.aemeasurable, hVar i]
      ring
    · simp only [hij, ↓reduceIte, hUncorr i j hij]
      ring
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]

/-! ### Column permutation trick (§5, `main.tex:529`) -/

/-- Permute the columns of `batch.A` by `σ : Equiv.Perm (Fin n)` while keeping `batch.b`
unchanged (`main.tex:529`). -/
def permuteBatch {m n q : ℕ} (σ : Equiv.Perm (Fin n)) (batch : LweBatch m n q) :
    LweBatch m n q where
  A := batch.A.submatrix id σ
  b := batch.b

/-- Permute the coordinates of a secret vector `s` by `σ : Equiv.Perm (Fin n)` (`main.tex:529`). -/
@[expose]
def permuteSecret {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ) : Fin n → ℤ :=
  s ∘ σ

/-- Applying `σ⁻¹` to `permuteSecret σ s` restores the original secret `s` (`main.tex:529`). -/
theorem permuteSecret_inv_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    permuteSecret σ⁻¹ (permuteSecret σ s) = s := by
  funext i
  simp [permuteSecret]

/-- Permuting the columns of `A` and the coordinates of `s` by the same permutation `σ` preserves
the LWE relation with identical `b` and error `e` (`main.tex:529`). -/
theorem permuteBatch_satisfies_iff {m n q : ℕ} (σ : Equiv.Perm (Fin n))
    (batch : LweBatch m n q) (s : Fin n → ℤ) (e : Fin m → ℤ) :
    (permuteBatch σ batch).Satisfies (permuteSecret σ s) e ↔ batch.Satisfies s e := by
  rw [LweBatch.satisfies_iff, LweBatch.satisfies_iff]
  have hmul :
      (permuteBatch σ batch).A *ᵥ intVecToZMod q (permuteSecret σ s) =
        batch.A *ᵥ intVecToZMod q s := by
    ext i
    simp only [permuteBatch, permuteSecret, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      id_eq, intVecToZMod_apply, Function.comp_apply]
    exact Equiv.sum_comp σ (fun j ↦ batch.A i j * (s j : ZMod q))
  rw [hmul]
  rfl

/-- Column permutation preserves the number of nonzero entries `hammingNorm s` (`main.tex:529`). -/
theorem hammingNorm_permuteSecret {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    hammingNorm (permuteSecret σ s) = hammingNorm s :=
  Equiv.hammingNorm_comp σ s

/-- Column permutation preserves binary secrets. -/
theorem isBinarySecret_permuteSecret_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    IsBinarySecret (permuteSecret σ s) ↔ IsBinarySecret s := by
  rw [isBinarySecret_iff, isBinarySecret_iff]
  constructor
  · intro h i
    simpa [permuteSecret] using h (σ⁻¹ i)
  · intro h i
    exact h (σ i)

/-- Column permutation preserves ternary secrets. -/
theorem isTernarySecret_permuteSecret_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    IsTernarySecret (permuteSecret σ s) ↔ IsTernarySecret s := by
  rw [isTernarySecret_iff, isTernarySecret_iff]
  constructor
  · intro h i
    simpa [permuteSecret] using h (σ⁻¹ i)
  · intro h i
    exact h (σ i)

/-! ### Base-`B` two-token integer representation (§2, `main.tex:294`) -/

/-- Ceiling quotient `B = ⌈q / d⌉` used for base-`B` two-token encoding (`d = 8` or `16`,
`main.tex:294`). -/
def baseB (q d : ℕ) : ℕ :=
  (q + d - 1) / d

/-- Encode an integer `x` in base `B` as a pair of tokens `(⌊x / B⌋, x mod B)` (`main.tex:294`). -/
def baseTwoTokenEncode (B x : ℕ) : ℕ × ℕ :=
  (x / B, x % B)

/-- Decode a two-token base-`B` pair `(hi, lo)` back to `hi * B + lo`. -/
def baseTwoTokenDecode (B : ℕ) (tok : ℕ × ℕ) : ℕ :=
  tok.1 * B + tok.2

/-- Decoding inverts two-token base-`B` encoding for every integer `x`. -/
theorem baseTwoTokenDecode_encode (B x : ℕ) :
    baseTwoTokenDecode B (baseTwoTokenEncode B x) = x := by
  unfold baseTwoTokenDecode baseTwoTokenEncode
  simpa [mul_comm] using Nat.div_add_mod x B

/-- Every residue `x ∈ [0, q)` has a two-token representation in base `B = ⌈q / d⌉` with high token
`< d` and low token `< B` (`main.tex:294`). -/
theorem baseTwoTokenEncode_bounds {q d x : ℕ} (hd : 0 < d) (hq : 0 < q) (hx : x < q) :
    (baseTwoTokenEncode (baseB q d) x).1 < d ∧
      (baseTwoTokenEncode (baseB q d) x).2 < baseB q d := by
  have hBpos : 0 < baseB q d := by
    unfold baseB
    exact Nat.div_pos (by omega) hd
  have hqle : q ≤ d * baseB q d := by
    unfold baseB
    have hmod := Nat.div_add_mod (q + d - 1) d
    have hrem : (q + d - 1) % d < d := Nat.mod_lt _ hd
    omega
  constructor
  · unfold baseTwoTokenEncode
    exact (Nat.div_lt_iff_lt_mul hBpos).mpr (lt_of_lt_of_le hx hqle)
  · unfold baseTwoTokenEncode
    exact Nat.mod_lt x hBpos

end Papers.arxiv_2306_11641
