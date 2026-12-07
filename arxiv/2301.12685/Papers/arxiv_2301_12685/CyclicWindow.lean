module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Block-Column Assembly, Worst-Case Task Recovery, and Cyclic Support Windows

This module formalizes the foundational block-matrix partitioning identities, encoding weight
definitions, worst-case linear task recovery threshold and partial-computation ratio `Q / Δ`, and
cyclic support window combinatorics from Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, and
Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight Encodings"*
(`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `assembleBlockCols`, `assembleBlockCols_transpose_mulVec`,
  `assembleBlockCols_transpose_mulVec_eq_iff`, `assembleBlockCols_transpose_mul`,
  `assembleBlockCols_transpose_mul_transpose`: block-column assembly and blockwise transposed
  matrix-vector and matrix-matrix product identities.
* `encodingWeight`, `HasUniformEncodingWeight`: per-worker and uniform encoding weights.
* `GuaranteesTaskRecovery`, `card_le_of_guaranteesTaskRecovery`,
  `guaranteesTaskRecovery_card_of_forall_isUnit_det`, `isLeast_guaranteesTaskRecovery`,
  `sequentialTaskSet`, `IsPrefixTaskSubset`, `GuaranteesSequentialTaskRecovery`,
  `guaranteesSequentialTaskRecovery_of_guaranteesTaskRecovery`,
  `card_le_of_guaranteesSequentialTaskRecovery`, `isLeast_guaranteesSequentialTaskRecovery`:
  worst-case arbitrary and sequential-order linear task recovery and exact threshold `|ι|`.
* `partialComputationRatio`, `one_le_partialComputationRatio_of_guarantees`,
  `partialComputationRatio_eq_one_of_isLeast`,
  `partialComputationRatio_eq_one_of_isLeast_sequential`: partial-computation metric `Q / Δ`,
  lower bound `1`, and optimal value `1`.
* `cyclicWindow`, `card_biUnion_cyclicWindow_ge`, `claim_cyclicA`,
  `biUnion_range_cyclicWindow_eq`, `isLeast_card_biUnion_cyclicWindow`: cyclic support windows,
  union lower bounds, contiguous union identity, and attainment of `min (ω + δ - 1) k`.

## Source correspondence

* Section II-A block-column partitioning -> `assembleBlockCols`,
  `assembleBlockCols_transpose_mulVec`, `assembleBlockCols_transpose_mulVec_eq_iff`,
  `assembleBlockCols_transpose_mul`, `assembleBlockCols_transpose_mul_transpose`
* `def:weight` (`Definition 1`, Section II-A) -> `encodingWeight`, `HasUniformEncodingWeight`
* Section II-B partial-computation metric `Q / Δ` -> `GuaranteesTaskRecovery`,
  `card_le_of_guaranteesTaskRecovery`, `guaranteesTaskRecovery_card_of_forall_isUnit_det`,
  `isLeast_guaranteesTaskRecovery`, `sequentialTaskSet`, `IsPrefixTaskSubset`,
  `GuaranteesSequentialTaskRecovery`, `guaranteesSequentialTaskRecovery_of_guaranteesTaskRecovery`,
  `card_le_of_guaranteesSequentialTaskRecovery`, `isLeast_guaranteesSequentialTaskRecovery`,
  `partialComputationRatio`, `one_le_partialComputationRatio_of_guarantees`,
  `partialComputationRatio_eq_one_of_isLeast`,
  `partialComputationRatio_eq_one_of_isLeast_sequential`
* `claim:cyclicA` (`Claim 1`, Section IV-A1) -> `cyclicWindow`,
  `card_add_one_le_card_union_image_cyclicShift1`, `card_biUnion_cyclicWindow_ge`, `claim_cyclicA`,
  `biUnion_range_cyclicWindow_eq`, `isLeast_card_biUnion_cyclicWindow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Section II-A: Block-Column Matrix Assembly -/

section BlockColumnAssembly

/-- Assemble `k` block-column matrices `A : Fin k → Matrix (Fin t) (Fin r) R` horizontally into a
single matrix of row index `Fin t` and product column index `Fin k × Fin r`. -/
def assembleBlockCols {R : Type*} {t k r : ℕ}
    (A : Fin k → Matrix (Fin t) (Fin r) R) : Matrix (Fin t) (Fin k × Fin r) R :=
  Matrix.of fun row p ↦ A p.1 row p.2

/-- Definitional expansion of `assembleBlockCols`. -/
theorem assembleBlockCols_def {R : Type*} {t k r : ℕ}
    (A : Fin k → Matrix (Fin t) (Fin r) R) :
    assembleBlockCols A = Matrix.of fun row p ↦ A p.1 row p.2 := by rfl

/-- Entrywise evaluation of `assembleBlockCols` at row `row` and block-column index `p`. -/
@[simp, grind =]
theorem assembleBlockCols_apply {R : Type*} {t k r : ℕ}
    (A : Fin k → Matrix (Fin t) (Fin r) R) (row : Fin t) (p : Fin k × Fin r) :
    assembleBlockCols A row p = A p.1 row p.2 := by rfl

/-- Entry `(q, col)` of the transposed matrix-vector product `(assembleBlockCols A)^T x` equals
entry `col` of the `q`-th block matrix-vector product `(A q)^T x`. -/
theorem assembleBlockCols_transpose_mulVec {R : Type*} [CommSemiring R] {t k r : ℕ}
    (A : Fin k → Matrix (Fin t) (Fin r) R) (x : Fin t → R) (q : Fin k) (col : Fin r) :
    ((assembleBlockCols A).transpose.mulVec x) (q, col) = ((A q).transpose.mulVec x) col := by
  simp [Matrix.mulVec, dotProduct]

/-- Extensional characterization of `(assembleBlockCols A)^T x`: a vector on `Fin k × Fin r` equals
the full transposed matrix-vector product if and only if each `q`-th slice equals `(A q)^T x`. -/
theorem assembleBlockCols_transpose_mulVec_eq_iff {R : Type*} [CommSemiring R] {t k r : ℕ}
    (A : Fin k → Matrix (Fin t) (Fin r) R) (x : Fin t → R) (y : Fin k × Fin r → R) :
    (assembleBlockCols A).transpose.mulVec x = y ↔
      ∀ q : Fin k, (A q).transpose.mulVec x = fun col ↦ y (q, col) := by
  constructor
  · intro h q
    ext col
    rw [← h, assembleBlockCols_transpose_mulVec]
  · intro h
    ext ⟨q, col⟩
    rw [assembleBlockCols_transpose_mulVec, h q]

/-- Entry `((u, row), (v, col))` of the transposed matrix-matrix product
`(assembleBlockCols A)^T * assembleBlockCols B` equals entry `(row, col)` of the pairwise block
product `(A u)^T * B v`. -/
theorem assembleBlockCols_transpose_mul {R : Type*} [CommSemiring R] {t k_A r k_B w : ℕ}
    (A : Fin k_A → Matrix (Fin t) (Fin r) R) (B : Fin k_B → Matrix (Fin t) (Fin w) R)
    (u : Fin k_A) (row : Fin r) (v : Fin k_B) (col : Fin w) :
    ((assembleBlockCols A).transpose * assembleBlockCols B) (u, row) (v, col) =
      ((A u).transpose * B v) row col := by
  simp [Matrix.mul_apply]

/-- Transpose symmetry `((assembleBlockCols A)^T * assembleBlockCols B)^T =
(assembleBlockCols B)^T * assembleBlockCols A`. -/
theorem assembleBlockCols_transpose_mul_transpose {R : Type*} [CommSemiring R] {t k_A r k_B w : ℕ}
    (A : Fin k_A → Matrix (Fin t) (Fin r) R) (B : Fin k_B → Matrix (Fin t) (Fin w) R) :
    ((assembleBlockCols A).transpose * assembleBlockCols B).transpose =
      (assembleBlockCols B).transpose * assembleBlockCols A := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

end BlockColumnAssembly

/-! ### Section II-A: Encoding Weights (`Definition 1`) -/

section EncodingWeights

/-- The encoding weight of worker `i` under a block support assignment
`support : Fin n → Finset (Fin k)`, given by the cardinality of `support i`. -/
def encodingWeight {n k : ℕ} (support : Fin n → Finset (Fin k)) (i : Fin n) : ℕ :=
  (support i).card

/-- Definitional expansion of `encodingWeight`. -/
theorem encodingWeight_def {n k : ℕ} (support : Fin n → Finset (Fin k)) (i : Fin n) :
    encodingWeight support i = (support i).card := by rfl

/-- Simplification rule evaluating `encodingWeight support i` to `(support i).card`. -/
@[simp, grind =]
theorem encodingWeight_apply {n k : ℕ} (support : Fin n → Finset (Fin k)) (i : Fin n) :
    encodingWeight support i = (support i).card := by rfl

/-- Uniform encoding weight predicate: every worker `i : Fin n` combines `ω` uncoded blocks. -/
def HasUniformEncodingWeight {n k : ℕ} (support : Fin n → Finset (Fin k)) (ω : ℕ) : Prop :=
  ∀ i : Fin n, (support i).card = ω

/-- Definitional expansion of `HasUniformEncodingWeight`. -/
theorem hasUniformEncodingWeight_def {n k : ℕ} (support : Fin n → Finset (Fin k)) (ω : ℕ) :
    HasUniformEncodingWeight support ω = (∀ i : Fin n, (support i).card = ω) := by rfl

/-- Characterization of `HasUniformEncodingWeight support ω` via uniform support cardinality. -/
@[simp, grind =]
theorem hasUniformEncodingWeight_iff {n k : ℕ} {support : Fin n → Finset (Fin k)} {ω : ℕ} :
    HasUniformEncodingWeight support ω ↔ ∀ i : Fin n, (support i).card = ω := by rfl

end EncodingWeights

/-! ### Section II-B: Worst-Case Task Recovery and Partial-Computation Ratio `Q / Δ` -/

section TaskRecoveryAndRatio

/-- Worst-case linear task recovery at threshold `q`: `q ≤ n` and for every `q`-element subset `S`
of the `n` encoded task rows of `M`, the evaluation map `u ↦ fun w : S ↦ (M.mulVec u) w.val` is
injective, ensuring unique linear recovery of `u : ι → K` from any `q` completed task outputs. -/
def GuaranteesTaskRecovery {K ι : Type*} [CommRing K] [Fintype ι] {n : ℕ}
    (M : Matrix (Fin n) ι K) (q : ℕ) : Prop :=
  q ≤ n ∧ ∀ S : Finset (Fin n), S.card = q →
    Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val)

/-- Definitional expansion of `GuaranteesTaskRecovery`. -/
theorem guaranteesTaskRecovery_def {K ι : Type*} [CommRing K] [Fintype ι] {n : ℕ}
    (M : Matrix (Fin n) ι K) (q : ℕ) :
    GuaranteesTaskRecovery M q =
      (q ≤ n ∧ ∀ S : Finset (Fin n), S.card = q →
        Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val)) := by rfl

/-- Characterization of `GuaranteesTaskRecovery M q` in terms of `q ≤ n` and injectivity on all
`q`-subsets of `Fin n`. -/
@[simp, grind =]
theorem guaranteesTaskRecovery_iff {K ι : Type*} [CommRing K] [Fintype ι] {n : ℕ}
    {M : Matrix (Fin n) ι K} {q : ℕ} :
    GuaranteesTaskRecovery M q ↔
      q ≤ n ∧ ∀ S : Finset (Fin n), S.card = q →
        Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val) := by rfl

/-- Linear-algebraic dimension lower bound on worst-case task recovery over a field: if `M`
guarantees linear recovery from any `q` task outputs, then the number of unknowns `Fintype.card ι`
is at most `q`. -/
theorem card_le_of_guaranteesTaskRecovery {K ι : Type*} [Field K] [Fintype ι] {n q : ℕ}
    {M : Matrix (Fin n) ι K} (h : GuaranteesTaskRecovery M q) :
    Fintype.card ι ≤ q := by
  have hcard : q ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using h.1
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
  let evalMap : (ι → K) →ₗ[K] (S → K) :=
    { toFun := fun u w ↦ (M.mulVec u) w.val
      map_add' := fun u v ↦ by
        ext w
        simp [Matrix.mulVec, dotProduct_add]
      map_smul' := fun c u ↦ by
        ext w
        simp [Matrix.mulVec, dotProduct_smul] }
  have hinj : Function.Injective evalMap := h.2 S hS
  have hfin : Module.finrank K (ι → K) ≤ Module.finrank K (S → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, hS] using hfin

/-- Nonsingular-minor sufficiency for worst-case task recovery: if `Fintype.card ι ≤ n` and every
square submatrix of `M` indexed by `e : ι ↪ Fin n` has unit determinant, then `M` guarantees task
recovery from any `Fintype.card ι` completed tasks. -/
theorem guaranteesTaskRecovery_card_of_forall_isUnit_det {K ι : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] {n : ℕ} {M : Matrix (Fin n) ι K}
    (hn : Fintype.card ι ≤ n)
    (hdet : ∀ e : ι ↪ Fin n, IsUnit (M.submatrix e id).det) :
    GuaranteesTaskRecovery M (Fintype.card ι) := by
  refine ⟨hn, fun S hS u₁ u₂ hu ↦ ?_⟩
  let b : ι ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS])
  let e : ι ↪ Fin n := b.toEmbedding.trans (Function.Embedding.subtype _)
  have hsub : (M.submatrix e id).mulVec u₁ = (M.submatrix e id).mulVec u₂ := by
    ext j
    simpa [Matrix.mulVec, dotProduct, e] using congr_fun hu (b j)
  have hinv := congr_arg (M.submatrix e id)⁻¹.mulVec hsub
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet e)] using hinv

/-- Over a field, when `Fintype.card ι ≤ n` and every `|ι| × |ι|` submatrix of `M` has unit
determinant, `Fintype.card ι` is the least threshold `q` guaranteeing worst-case task recovery. -/
theorem isLeast_guaranteesTaskRecovery {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ℕ} {M : Matrix (Fin n) ι K} (hn : Fintype.card ι ≤ n)
    (hdet : ∀ e : ι ↪ Fin n, IsUnit (M.submatrix e id).det) :
    IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (Fintype.card ι) :=
  ⟨guaranteesTaskRecovery_card_of_forall_isUnit_det hn hdet,
    fun _ hq ↦ card_le_of_guaranteesTaskRecovery hq⟩

/-- The partial-computation efficiency ratio `Q / Δ` over `ℚ`, comparing the worst-case number `Q`
of completed task outputs required for recovery against the number `Δ` of target unknown blocks. -/
def partialComputationRatio (Q Δ : ℕ) : ℚ :=
  (Q : ℚ) / (Δ : ℚ)

/-- Definitional expansion of `partialComputationRatio`. -/
theorem partialComputationRatio_def (Q Δ : ℕ) :
    partialComputationRatio Q Δ = (Q : ℚ) / (Δ : ℚ) := by rfl

/-- Whenever `0 < Δ` and `Δ ≤ Q`, the partial-computation ratio `Q / Δ` is at least `1`. -/
theorem one_le_partialComputationRatio {Q Δ : ℕ} (hΔ : 0 < Δ) (hle : Δ ≤ Q) :
    (1 : ℚ) ≤ partialComputationRatio Q Δ := by
  rw [partialComputationRatio_def, one_le_div (Nat.cast_pos.mpr hΔ)]
  exact Nat.cast_le.mpr hle

/-- Over a field with a nonempty index type `ι` of unknowns, any threshold `q` guaranteeing
worst-case task recovery satisfies `1 ≤ partialComputationRatio q (Fintype.card ι)`. -/
theorem one_le_partialComputationRatio_of_guarantees {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] {n q : ℕ} {M : Matrix (Fin n) ι K} (h : GuaranteesTaskRecovery M q) :
    (1 : ℚ) ≤ partialComputationRatio q (Fintype.card ι) :=
  one_le_partialComputationRatio Fintype.card_pos (card_le_of_guaranteesTaskRecovery h)

/-- Whenever `0 < Δ` and `Q = Δ`, the partial-computation ratio `Q / Δ` equals `1`. -/
theorem partialComputationRatio_eq_one {Q Δ : ℕ} (hΔ : 0 < Δ) (hQ : Q = Δ) :
    partialComputationRatio Q Δ = 1 := by
  subst hQ
  rw [partialComputationRatio_def]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hΔ))

/-- If `Q` is the minimum worst-case recovery threshold of `M` over a field, `ι` is nonempty with
`Fintype.card ι ≤ n`, and every `|ι| × |ι|` submatrix of `M` has unit determinant, then the
partial-computation ratio `Q / Fintype.card ι` equals `1`. -/
theorem partialComputationRatio_eq_one_of_isLeast {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {n Q : ℕ} {M : Matrix (Fin n) ι K}
    (hQ : IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q)
    (hdet : ∀ e : ι ↪ Fin n, IsUnit (M.submatrix e id).det)
    (hn : Fintype.card ι ≤ n) :
    partialComputationRatio Q (Fintype.card ι) = 1 := by
  have hLeast := isLeast_guaranteesTaskRecovery hn hdet
  exact partialComputationRatio_eq_one Fintype.card_pos
    (le_antisymm (hQ.2 hLeast.1) (hLeast.2 hQ.1))

/-- The prefix subset of sequential worker tasks `{(i, t) | t < r i}` completed when worker `i`
executes its first `r i` assigned tasks in computation order. -/
def sequentialTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ) (r : Fin n_bar → ℕ) :
    Finset ((i : Fin n_bar) × Fin (c i)) :=
  Finset.univ.filter fun p ↦ p.2.val < r p.1

/-- Definitional expansion of `sequentialTaskSet`. -/
theorem sequentialTaskSet_def {n_bar : ℕ} (c : Fin n_bar → ℕ) (r : Fin n_bar → ℕ) :
    sequentialTaskSet c r = Finset.univ.filter fun p ↦ p.2.val < r p.1 := by rfl

/-- Membership characterization for `sequentialTaskSet`. -/
@[simp, grind =]
theorem mem_sequentialTaskSet_iff {n_bar : ℕ} {c r : Fin n_bar → ℕ}
    {p : (i : Fin n_bar) × Fin (c i)} :
    p ∈ sequentialTaskSet c r ↔ p.2.val < r p.1 := by
  simp [sequentialTaskSet_def]

/-- Cardinality of `sequentialTaskSet c r` equals `∑ i, min (r i) (c i)`. -/
theorem card_sequentialTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ) (r : Fin n_bar → ℕ) :
    (sequentialTaskSet c r).card = ∑ i : Fin n_bar, min (r i) (c i) := by
  have hset : sequentialTaskSet c r =
      (Finset.univ : Finset (Fin n_bar)).sigma
        (fun i ↦ Finset.univ.filter fun t : Fin (c i) ↦ t.val < r i) := by
    ext ⟨i, t⟩
    simp [sequentialTaskSet_def]
  rw [hset, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_range (min (r i) (c i))]
  refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.mem_range.mpr (lt_min ht t.isLt)
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨k, lt_of_lt_of_le hk (min_le_right _ _)⟩, ?_, rfl⟩
    simp [lt_of_lt_of_le hk (min_le_left _ _)]

/-- When `∀ i, r i ≤ c i`, the cardinality of `sequentialTaskSet c r` equals `∑ i, r i`. -/
theorem card_sequentialTaskSet_of_le {n_bar : ℕ} {c r : Fin n_bar → ℕ} (hr : ∀ i, r i ≤ c i) :
    (sequentialTaskSet c r).card = ∑ i : Fin n_bar, r i := by
  rw [card_sequentialTaskSet]
  exact Finset.sum_congr rfl fun i _ ↦ min_eq_left (hr i)

/-- Prefix-closed subset predicate respecting each worker's sequential computation order: if
task `(i, b)` has completed and `a ≤ b`, then task `(i, a)` has also completed. -/
def IsPrefixTaskSubset {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (S : Finset ((i : Fin n_bar) × Fin (c i))) : Prop :=
  ∀ (i : Fin n_bar) (a b : Fin (c i)), a ≤ b → ⟨i, b⟩ ∈ S → ⟨i, a⟩ ∈ S

/-- Definitional expansion of `IsPrefixTaskSubset`. -/
theorem isPrefixTaskSubset_def {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (S : Finset ((i : Fin n_bar) × Fin (c i))) :
    IsPrefixTaskSubset c S =
      (∀ (i : Fin n_bar) (a b : Fin (c i)), a ≤ b → ⟨i, b⟩ ∈ S → ⟨i, a⟩ ∈ S) := by rfl

/-- Characterization of `IsPrefixTaskSubset`. -/
@[simp, grind =]
theorem isPrefixTaskSubset_iff {n_bar : ℕ} {c : Fin n_bar → ℕ}
    {S : Finset ((i : Fin n_bar) × Fin (c i))} :
    IsPrefixTaskSubset c S ↔
      ∀ (i : Fin n_bar) (a b : Fin (c i)), a ≤ b → ⟨i, b⟩ ∈ S → ⟨i, a⟩ ∈ S := by rfl

/-- Every `sequentialTaskSet c r` respects sequential computation order on every worker. -/
theorem isPrefixTaskSubset_sequentialTaskSet {n_bar : ℕ} (c r : Fin n_bar → ℕ) :
    IsPrefixTaskSubset c (sequentialTaskSet c r) := by
  intro i a b hab hb
  rw [mem_sequentialTaskSet_iff] at hb ⊢
  exact lt_of_le_of_lt hab hb

private lemma exists_prefix_profile_sum_eq :
    ∀ {n_bar : ℕ} (c : Fin n_bar → ℕ) {q : ℕ}, q ≤ ∑ i : Fin n_bar, c i →
      ∃ r : Fin n_bar → ℕ, (∀ i, r i ≤ c i) ∧ ∑ i : Fin n_bar, r i = q
  | 0, _, q, hq => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hq
    subst hq
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | n + 1, c, q, hq => by
    rw [Fin.sum_univ_succ] at hq
    by_cases h0 : q ≤ c 0
    · refine ⟨Fin.cons q (fun _ ↦ 0), fun i ↦ ?_, by simp⟩
      refine Fin.cases h0 (fun j ↦ Nat.zero_le _) i
    · have hq' : q - c 0 ≤ ∑ j : Fin n, c j.succ := by omega
      obtain ⟨r', hr'le, hr'sum⟩ := exists_prefix_profile_sum_eq (fun j ↦ c j.succ) hq'
      refine ⟨Fin.cons (c 0) r', fun i ↦ ?_, ?_⟩
      · exact Fin.cases le_rfl (fun j ↦ hr'le j) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hr'sum]
        omega

/-- Every `q ≤ ∑ i, c i` is realized as the cardinality of a prefix-closed task subset
`sequentialTaskSet c r` respecting sequential computation order. -/
theorem exists_isPrefixTaskSubset_card_eq {n_bar : ℕ} (c : Fin n_bar → ℕ) {q : ℕ}
    (hq : q ≤ ∑ i : Fin n_bar, c i) :
    ∃ S : Finset ((i : Fin n_bar) × Fin (c i)), IsPrefixTaskSubset c S ∧ S.card = q := by
  obtain ⟨r, hrle, hrsum⟩ := exists_prefix_profile_sum_eq c hq
  exact ⟨sequentialTaskSet c r, isPrefixTaskSubset_sequentialTaskSet c r,
    (card_sequentialTaskSet_of_le hrle).trans hrsum⟩

/-- Worst-case sequential-order task recovery threshold predicate (Section II-B): `q ≤ ∑ i, c i`
and for every prefix-closed `q`-element subset `S` of worker tasks (respecting sequential order
within each worker), the evaluation map `u ↦ fun w : S ↦ (M.mulVec u) w.val` is injective. -/
def GuaranteesSequentialTaskRecovery {K ι : Type*} [CommRing K] [Fintype ι] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (M : Matrix ((i : Fin n_bar) × Fin (c i)) ι K) (q : ℕ) : Prop :=
  q ≤ ∑ i : Fin n_bar, c i ∧
    ∀ S : Finset ((i : Fin n_bar) × Fin (c i)), IsPrefixTaskSubset c S → S.card = q →
      Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val)

/-- Definitional expansion of `GuaranteesSequentialTaskRecovery`. -/
theorem guaranteesSequentialTaskRecovery_def {K ι : Type*} [CommRing K] [Fintype ι] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (M : Matrix ((i : Fin n_bar) × Fin (c i)) ι K) (q : ℕ) :
    GuaranteesSequentialTaskRecovery c M q =
      (q ≤ ∑ i : Fin n_bar, c i ∧
        ∀ S : Finset ((i : Fin n_bar) × Fin (c i)), IsPrefixTaskSubset c S → S.card = q →
          Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val)) := by rfl

/-- Characterization of `GuaranteesSequentialTaskRecovery`. -/
@[simp, grind =]
theorem guaranteesSequentialTaskRecovery_iff {K ι : Type*} [CommRing K] [Fintype ι] {n_bar : ℕ}
    {c : Fin n_bar → ℕ} {M : Matrix ((i : Fin n_bar) × Fin (c i)) ι K} {q : ℕ} :
    GuaranteesSequentialTaskRecovery c M q ↔
      q ≤ ∑ i : Fin n_bar, c i ∧
        ∀ S : Finset ((i : Fin n_bar) × Fin (c i)), IsPrefixTaskSubset c S → S.card = q →
          Function.Injective (fun u : ι → K ↦ fun w : S ↦ (M.mulVec u) w.val) := by rfl

/-- Linear-algebraic dimension lower bound on sequential task recovery over a field: any threshold
`q` guaranteeing sequential-order task recovery satisfies `Fintype.card ι ≤ q`. -/
theorem card_le_of_guaranteesSequentialTaskRecovery {K ι : Type*} [Field K] [Fintype ι]
    {n_bar q : ℕ} {c : Fin n_bar → ℕ} {M : Matrix ((i : Fin n_bar) × Fin (c i)) ι K}
    (h : GuaranteesSequentialTaskRecovery c M q) :
    Fintype.card ι ≤ q := by
  obtain ⟨S, hS_pref, hS_card⟩ := exists_isPrefixTaskSubset_card_eq c h.1
  let evalMap : (ι → K) →ₗ[K] (S → K) :=
    { toFun := fun u w ↦ (M.mulVec u) w.val
      map_add' := fun u v ↦ by
        ext w
        simp [Matrix.mulVec, dotProduct_add]
      map_smul' := fun r u ↦ by
        ext w
        simp [Matrix.mulVec, dotProduct_smul] }
  have hinj : Function.Injective evalMap := h.2 S hS_pref hS_card
  have hfin : Module.finrank K (ι → K) ≤ Module.finrank K (S → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, hS_card] using hfin

/-- Arbitrary-subset task recovery for `M₀ : Matrix (Fin n) ι K` implies sequential-order task
recovery for `M₀.submatrix e id` across any task equivalence `e : ((i : Fin n_bar) × Fin (c i)) ≃
Fin n`. -/
theorem guaranteesSequentialTaskRecovery_of_guaranteesTaskRecovery {K ι : Type*} [CommRing K]
    [Fintype ι] {n_bar n q : ℕ} {c : Fin n_bar → ℕ} (e : ((i : Fin n_bar) × Fin (c i)) ≃ Fin n)
    {M₀ : Matrix (Fin n) ι K} (h : GuaranteesTaskRecovery M₀ q) :
    GuaranteesSequentialTaskRecovery c (M₀.submatrix e id) q := by
  have hcard_eq : ∑ i : Fin n_bar, c i = n := by
    simpa [Fintype.card_sigma] using Fintype.card_congr e
  refine ⟨hcard_eq ▸ h.1, fun S _ hS u₁ u₂ hu ↦ ?_⟩
  let S' : Finset (Fin n) := S.map e.toEmbedding
  have hS' : S'.card = q := by simpa [S'] using hS
  refine h.2 S' hS' ?_
  ext ⟨w, hw⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
  exact congr_fun hu ⟨p, hp⟩

/-- Exact least sequential-order recovery threshold `Fintype.card ι`: if every `|ι| × |ι|`
submatrix of `M₀ : Matrix (Fin n) ι K` has unit determinant and `e : ((i : Fin n_bar) × Fin (c i))
≃ Fin n`, then `Fintype.card ι` is the least threshold guaranteeing sequential-order recovery for
`M₀.submatrix e id`. -/
theorem isLeast_guaranteesSequentialTaskRecovery {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {n_bar n : ℕ} {c : Fin n_bar → ℕ} (e : ((i : Fin n_bar) × Fin (c i)) ≃ Fin n)
    {M₀ : Matrix (Fin n) ι K} (hn : Fintype.card ι ≤ n)
    (hdet : ∀ emb : ι ↪ Fin n, IsUnit (M₀.submatrix emb id).det) :
    IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M₀.submatrix e id) q} (Fintype.card ι) :=
  ⟨guaranteesSequentialTaskRecovery_of_guaranteesTaskRecovery e
      (guaranteesTaskRecovery_card_of_forall_isUnit_det hn hdet),
    fun _ hq ↦ card_le_of_guaranteesSequentialTaskRecovery hq⟩

/-- Optimal sequential partial-computation ratio `Q_seq / Δ = 1`: when `Q_seq` is the minimum
sequential-order recovery threshold of `M₀.submatrix e id`, `ι` is nonempty, `Fintype.card ι ≤ n`,
and every `|ι| × |ι|` submatrix of `M₀` has unit determinant, `partialComputationRatio Q_seq
(Fintype.card ι) = 1`. -/
theorem partialComputationRatio_eq_one_of_isLeast_sequential {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {n_bar n Q_seq : ℕ} {c : Fin n_bar → ℕ}
    (e : ((i : Fin n_bar) × Fin (c i)) ≃ Fin n) {M₀ : Matrix (Fin n) ι K}
    (hQ : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M₀.submatrix e id) q} Q_seq)
    (hdet : ∀ emb : ι ↪ Fin n, IsUnit (M₀.submatrix emb id).det)
    (hn : Fintype.card ι ≤ n) :
    partialComputationRatio Q_seq (Fintype.card ι) = 1 := by
  have hLeast := isLeast_guaranteesSequentialTaskRecovery e hn hdet
  exact partialComputationRatio_eq_one Fintype.card_pos
    (le_antisymm (hQ.2 hLeast.1) (hLeast.2 hQ.1))

end TaskRecoveryAndRatio

/-! ### Section IV-A1: Cyclic Support Windows and Claim 1 -/

section CyclicWindows

/-- The cyclic window `{i, i + 1, ..., i + ω - 1} mod k` of `ω` consecutive residues in `Fin k`
starting at `i : ℕ`. -/
def cyclicWindow (k ω i : ℕ) [NeZero k] : Finset (Fin k) :=
  (Finset.range ω).image (fun u ↦ ⟨(i + u) % k, Nat.mod_lt _ (NeZero.pos k)⟩)

/-- Definitional expansion of `cyclicWindow`. -/
theorem cyclicWindow_def (k ω i : ℕ) [NeZero k] :
    cyclicWindow k ω i =
      (Finset.range ω).image (fun u ↦ ⟨(i + u) % k, Nat.mod_lt _ (NeZero.pos k)⟩) := by rfl

/-- Membership characterization for `cyclicWindow k ω i`. -/
@[simp, grind =]
theorem mem_cyclicWindow_iff {k ω i : ℕ} [NeZero k] {x : Fin k} :
    x ∈ cyclicWindow k ω i ↔ ∃ u < ω, (i + u) % k = x.val := by
  rw [cyclicWindow_def, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, Finset.mem_range.mp hu, rfl⟩
  · rintro ⟨u, hu, hval⟩
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    ext
    exact hval

/-- Reducing the starting index `i` modulo `k` leaves `cyclicWindow k ω i` unchanged. -/
@[simp]
theorem cyclicWindow_mod_eq (k ω i : ℕ) [NeZero k] :
    cyclicWindow k ω (i % k) = cyclicWindow k ω i := by
  ext x
  simp only [mem_cyclicWindow_iff, Nat.mod_add_mod]

/-- A cyclic window of length `0` is empty. -/
@[simp]
theorem cyclicWindow_zero (k i : ℕ) [NeZero k] :
    cyclicWindow k 0 i = ∅ := by
  simp [cyclicWindow_def]

/-- A cyclic window of length `1` is the singleton `{i mod k}`. -/
@[simp]
theorem cyclicWindow_one (k i : ℕ) [NeZero k] :
    cyclicWindow k 1 i = {⟨i % k, Nat.mod_lt _ (NeZero.pos k)⟩} := by
  simp [cyclicWindow_def]

private lemma card_cyclicWindow_of_le {k ω i : ℕ} [NeZero k] (hω : ω ≤ k) :
    (cyclicWindow k ω i).card = ω := by
  rw [cyclicWindow_def, Finset.card_image_of_injOn, Finset.card_range]
  intro u₁ hu₁ u₂ hu₂ hEq
  rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
  have hmod : (i + u₁) % k = (i + u₂) % k := congr_arg Fin.val hEq
  have hmod' : u₁ % k = u₂ % k := Nat.ModEq.add_left_cancel' i hmod
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'

/-- The cardinality of `cyclicWindow k ω i` is `min ω k`. -/
@[simp]
theorem card_cyclicWindow (k ω i : ℕ) [NeZero k] :
    (cyclicWindow k ω i).card = min ω k := by
  rcases le_total ω k with hω | hω
  · rw [Nat.min_eq_left hω, card_cyclicWindow_of_le hω]
  · rw [Nat.min_eq_right hω]
    apply le_antisymm
    · simpa using Finset.card_le_univ (cyclicWindow k ω i)
    · calc
        k = (cyclicWindow k k i).card := (card_cyclicWindow_of_le le_rfl).symm
        _ ≤ (cyclicWindow k ω i).card := by
          apply Finset.card_le_card
          rw [cyclicWindow_def, cyclicWindow_def]
          exact Finset.image_subset_image (Finset.range_mono hω)

/-- The one-step cyclic shift `x ↦ (x + 1) mod k` on `Fin k`. -/
def cyclicShift1 (k : ℕ) [NeZero k] (x : Fin k) : Fin k :=
  ⟨(x.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Definitional expansion of `cyclicShift1`. -/
theorem cyclicShift1_def (k : ℕ) [NeZero k] (x : Fin k) :
    cyclicShift1 k x = ⟨(x.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by rfl

/-- Underlying natural-number residue of `cyclicShift1 k x`. -/
@[simp, grind =]
theorem val_cyclicShift1 (k : ℕ) [NeZero k] (x : Fin k) :
    (cyclicShift1 k x).val = (x.val + 1) % k := by rfl

private lemma mem_of_closed_cyclicShift1 {k : ℕ} [NeZero k] {U : Finset (Fin k)}
    (hclosed : ∀ x ∈ U, cyclicShift1 k x ∈ U) {x₀ : Fin k} (hx₀ : x₀ ∈ U) :
    ∀ d : ℕ, (⟨(x₀.val + d) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) ∈ U
  | 0 => by
    have h0 : (⟨(x₀.val + 0) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = x₀ := by
      ext
      simp [Nat.mod_eq_of_lt x₀.isLt]
    rwa [h0]
  | d + 1 => by
    have ih := mem_of_closed_cyclicShift1 hclosed hx₀ d
    have hstep := hclosed _ ih
    have heq :
        cyclicShift1 k ⟨(x₀.val + d) % k, Nat.mod_lt _ (NeZero.pos k)⟩ =
          ⟨(x₀.val + (d + 1)) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
      ext
      simp [cyclicShift1_def, Nat.add_assoc]
    rwa [heq] at hstep

/-- One-step cyclic shift growth on `Fin k`: any nonempty proper subset `U` of `Fin k` strictly
grows in cardinality when unioned with its image under `cyclicShift1 k`. -/
theorem card_add_one_le_card_union_image_cyclicShift1 {k : ℕ} [NeZero k]
    {U : Finset (Fin k)} (hU : U.Nonempty) (hcard : U.card < k) :
    U.card + 1 ≤ (U ∪ U.image (cyclicShift1 k)).card := by
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  by_contra hnot
  rcases hU with ⟨x₀, hx₀⟩
  have hclosed : ∀ x ∈ U, cyclicShift1 k x ∈ U := by
    intro x hx
    by_contra hx'
    apply hnot
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
    exact ⟨cyclicShift1 k x,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx), hx'⟩
  have hall : ∀ y : Fin k, y ∈ U := by
    intro y
    have hmem := mem_of_closed_cyclicShift1 hclosed hx₀ (y.val + k - x₀.val)
    have heq :
        (⟨(x₀.val + (y.val + k - x₀.val)) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = y := by
      apply Fin.ext
      dsimp only
      have hadd : x₀.val + (y.val + k - x₀.val) = y.val + k := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    rwa [heq] at hmem
  have huniv : U = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  exact lt_irrefl k hcard

/-- For `1 ≤ ω`, the cyclic window of length `ω + 1` equals the union of the cyclic window of
length `ω` with its image under `cyclicShift1 k`. -/
theorem cyclicWindow_succ_eq_union_image_cyclicShift1 {k ω : ℕ} [NeZero k]
    (hω : 1 ≤ ω) (i : ℕ) :
    cyclicWindow k (ω + 1) i =
      cyclicWindow k ω i ∪ (cyclicWindow k ω i).image (cyclicShift1 k) := by
  ext x
  simp only [Finset.mem_union, mem_cyclicWindow_iff, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, hval⟩
    rcases u with _ | v
    · left
      exact ⟨0, hω, hval⟩
    · right
      refine ⟨⟨(i + v) % k, Nat.mod_lt _ (NeZero.pos k)⟩, ⟨v, by omega, rfl⟩, ?_⟩
      ext
      simp only [val_cyclicShift1, Nat.mod_add_mod]
      rw [← hval, Nat.add_assoc]
  · rintro (⟨u, hu, hval⟩ | ⟨y, ⟨u, hu, hy⟩, rfl⟩)
    · exact ⟨u, by omega, hval⟩
    · refine ⟨u + 1, by omega, ?_⟩
      simp only [val_cyclicShift1, ← hy, Nat.mod_add_mod, Nat.add_assoc]

private lemma biUnion_cyclicWindow_one {k : ℕ} [NeZero k] (S : Finset (Fin k)) :
    S.biUnion (fun i ↦ cyclicWindow k 1 i.val) = S := by
  ext x
  simp only [Finset.mem_biUnion, cyclicWindow_one, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have heq : (⟨i.val % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = i := by
      ext
      exact Nat.mod_eq_of_lt i.isLt
    rwa [heq]
  · intro hx
    refine ⟨x, hx, ?_⟩
    ext
    exact (Nat.mod_eq_of_lt x.isLt).symm

private lemma biUnion_cyclicWindow_succ {k ω : ℕ} [NeZero k] (hω : 1 ≤ ω)
    (S : Finset (Fin k)) :
    S.biUnion (fun i ↦ cyclicWindow k (ω + 1) i.val) =
      S.biUnion (fun i ↦ cyclicWindow k ω i.val) ∪
        (S.biUnion (fun i ↦ cyclicWindow k ω i.val)).image (cyclicShift1 k) := by
  ext x
  simp only [cyclicWindow_succ_eq_union_image_cyclicShift1 hω, Finset.mem_biUnion,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, hx | ⟨y, hy, rfl⟩⟩
    · exact Or.inl ⟨i, hi, hx⟩
    · exact Or.inr ⟨y, ⟨i, hi, hy⟩, rfl⟩
  · rintro (⟨i, hi, hx⟩ | ⟨y, ⟨i, hi, hy⟩, rfl⟩)
    · exact ⟨i, hi, Or.inl hx⟩
    · exact ⟨i, hi, Or.inr ⟨y, hy, rfl⟩⟩

/-- For any nonempty set `S : Finset (Fin k)` of starting residues and window length `1 ≤ ω`, the
union of the cyclic windows of length `ω` starting at elements of `S` has cardinality at least
`min (ω + S.card - 1) k`. -/
theorem card_biUnion_cyclicWindow_ge {k ω : ℕ} [NeZero k] (hω : 1 ≤ ω)
    {S : Finset (Fin k)} (hS : S.Nonempty) :
    min (ω + S.card - 1) k ≤ (S.biUnion (fun i ↦ cyclicWindow k ω i.val)).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hω
  induction d with
  | zero =>
    simp only [Nat.add_zero, biUnion_cyclicWindow_one, Nat.add_sub_cancel_left]
    exact Nat.min_le_left S.card k
  | succ d ih =>
    have h1d : 1 ≤ 1 + d := by omega
    have ih' := ih h1d
    rw [← Nat.add_assoc, biUnion_cyclicWindow_succ h1d]
    set U := S.biUnion (fun i ↦ cyclicWindow k (1 + d) i.val)
    have hU_ne : U.Nonempty := by
      rcases hS with ⟨i₀, hi₀⟩
      refine ⟨i₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, ?_⟩⟩
      rw [mem_cyclicWindow_iff]
      exact ⟨0, h1d, by simp [Nat.mod_eq_of_lt i₀.isLt]⟩
    by_cases hU_lt : U.card < k
    · have hgrow := card_add_one_le_card_union_image_cyclicShift1 hU_ne hU_lt
      omega
    · have hsub : U.card ≤ (U ∪ U.image (cyclicShift1 k)).card :=
        Finset.card_le_card Finset.subset_union_left
      omega

/-- For `1 ≤ ω_A ≤ k_A` and any set `S : Finset (Fin k_A)` of `1 ≤ S.card ≤ k_A - ω_A + 1`
distinct starting indices, the union of the cyclic windows `cyclicWindow k_A ω_A i.val` over
`i ∈ S` has cardinality at least `ω_A + S.card - 1`. -/
theorem claim_cyclicA {k_A ω_A : ℕ} [NeZero k_A] (hω : 1 ≤ ω_A) (hωk : ω_A ≤ k_A)
    {S : Finset (Fin k_A)} (hq1 : 1 ≤ S.card) (hq : S.card ≤ k_A - ω_A + 1) :
    ω_A + S.card - 1 ≤ (S.biUnion (fun i ↦ cyclicWindow k_A ω_A i.val)).card := by
  have hS : S.Nonempty := Finset.card_pos.mp hq1
  have hmin : min (ω_A + S.card - 1) k_A = ω_A + S.card - 1 := by omega
  rw [← hmin]
  exact card_biUnion_cyclicWindow_ge hω hS

/-- Contiguous cyclic window union identity: the union of `δ ≥ 1` consecutive cyclic windows of
length `ω ≥ 1` starting at `q, q + 1, ..., q + δ - 1` equals the single cyclic window of length
`ω + δ - 1` starting at `q`. -/
theorem biUnion_range_cyclicWindow_eq {k ω δ : ℕ} [NeZero k] (hω : 1 ≤ ω) (hδ : 1 ≤ δ)
    (q : ℕ) :
    (Finset.range δ).biUnion (fun u ↦ cyclicWindow k ω (q + u)) =
      cyclicWindow k (ω + δ - 1) q := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_cyclicWindow_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hval⟩
    exact ⟨u + v, by omega, by rwa [← Nat.add_assoc]⟩
  · rintro ⟨w, hw, hval⟩
    by_cases hwω : w < ω
    · refine ⟨0, hδ, w, hwω, ?_⟩
      simpa using hval
    · refine ⟨w - (ω - 1), by omega, ω - 1, by omega, ?_⟩
      have hsum : q + (w - (ω - 1)) + (ω - 1) = q + w := by omega
      rwa [hsum]

/-- The union of `δ ≥ 1` consecutive cyclic windows of length `ω ≥ 1` in `Fin k` has cardinality
`min (ω + δ - 1) k`. -/
theorem card_biUnion_range_cyclicWindow {k ω δ : ℕ} [NeZero k] (hω : 1 ≤ ω) (hδ : 1 ≤ δ)
    (q : ℕ) :
    ((Finset.range δ).biUnion (fun u ↦ cyclicWindow k ω (q + u))).card =
      min (ω + δ - 1) k := by
  rw [biUnion_range_cyclicWindow_eq hω hδ q, card_cyclicWindow]

/-- Tightness of the cyclic window union lower bound: for `1 ≤ ω` and `1 ≤ δ ≤ k`,
`min (ω + δ - 1) k` is the least cardinality among all unions of `δ` distinct cyclic windows of
length `ω` in `Fin k`, attained by `S = cyclicWindow k δ 0`. -/
theorem isLeast_card_biUnion_cyclicWindow {k ω δ : ℕ} [NeZero k] (hω : 1 ≤ ω) (hδ : 1 ≤ δ)
    (hδk : δ ≤ k) :
    IsLeast {c : ℕ | ∃ S : Finset (Fin k), S.card = δ ∧
      (S.biUnion (fun i ↦ cyclicWindow k ω i.val)).card = c} (min (ω + δ - 1) k) := by
  constructor
  · refine ⟨cyclicWindow k δ 0, by rw [card_cyclicWindow, Nat.min_eq_left hδk], ?_⟩
    have hbi :
        (cyclicWindow k δ 0).biUnion (fun i ↦ cyclicWindow k ω i.val) =
          (Finset.range δ).biUnion (fun u ↦ cyclicWindow k ω (0 + u)) := by
      ext x
      simp only [Finset.mem_biUnion, mem_cyclicWindow_iff, Finset.mem_range]
      refine ⟨fun ⟨i, ⟨u, hu, hi⟩, v, hv, hx⟩ ↦ ?_, fun ⟨u, hu, v, hv, hx⟩ ↦ ?_⟩
      · exact ⟨u, hu, v, hv, by simpa [← hi, Nat.mod_add_mod] using hx⟩
      · exact ⟨⟨(0 + u) % k, Nat.mod_lt _ (NeZero.pos k)⟩, ⟨u, hu, rfl⟩, v, hv,
          by simpa [Nat.mod_add_mod] using hx⟩
    rw [hbi, card_biUnion_range_cyclicWindow hω hδ 0]
  · rintro c ⟨S, hScard, rfl⟩
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    simpa [hScard] using card_biUnion_cyclicWindow_ge hω hS

end CyclicWindows

end Papers.arxiv_2301_12685
