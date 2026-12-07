module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Matrix Notation, Directed Graphs, and O-D Demand Indicators

Formalization of the matrix notation, `UnitCommitment` sum/trace bridges, directed network
incidence matrices (using the canonical `DirectedMultigraph` carrier), and origin-destination (O-D)
demand indicators from Section 3.1 of Wei, Gao, Clarke, and Topcu (`arXiv:2306.05581v2`).

## Main declarations

- **Matrix notation and `UnitCommitment` bridges**: `Papers.arxiv_2306_05581.entryAbs`,
  `Papers.arxiv_2306_05581.onesVec`, `Papers.arxiv_2306_05581.onesMat`,
  `Papers.arxiv_2306_05581.basisVec`, `Papers.arxiv_2306_05581.padZeroRows`,
  `Papers.arxiv_2306_05581.entryAbs_nonneg`, `Papers.arxiv_2306_05581.entry_le_entryAbs`,
  `Papers.arxiv_2306_05581.mul_le_entryAbs_mul`,
  `Papers.arxiv_2306_05581.entryAbs_mul_nonneg`,
  `Papers.arxiv_2306_05581.rowSum_eq_mulVec_onesVec`,
  `Papers.arxiv_2306_05581.colSum_eq_transpose_mulVec_onesVec`,
  `Papers.arxiv_2306_05581.grandSum_eq_dotProduct_onesVec`,
  `Papers.arxiv_2306_05581.trace_transpose_mul_eq_grandSum_hadamard`,
  `Papers.arxiv_2306_05581.colSum_padZeroRows`,
  `Papers.arxiv_2306_05581.grandSum_padZeroRows`.
- **Directed graph and demand model**: `Papers.arxiv_2306_05581.isLoopless_iff_src_ne_tgt`,
  `Papers.arxiv_2306_05581.incidenceMatrix`,
  `Papers.arxiv_2306_05581.incidenceMatrix_apply_head`,
  `Papers.arxiv_2306_05581.incidenceMatrix_apply_tail`,
  `Papers.arxiv_2306_05581.entryAbs_incidenceMatrix_apply`,
  `Papers.arxiv_2306_05581.rowSum_entryAbs_incidenceMatrix_mul_eq`,
  `Papers.arxiv_2306_05581.colSum_incidenceMatrix_eq_zero`,
  `Papers.arxiv_2306_05581.DemandSet`, `Papers.arxiv_2306_05581.DemandSet.IsDistinct`,
  `Papers.arxiv_2306_05581.destIndicator`, `Papers.arxiv_2306_05581.destIndicator_nonneg`,
  `Papers.arxiv_2306_05581.colSum_destIndicator`, `Papers.arxiv_2306_05581.origIndicator`,
  `Papers.arxiv_2306_05581.origIndicator_nonpos`,
  `Papers.arxiv_2306_05581.colSum_origIndicator`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.1):

- `\label{sec:network}` (Notations): `entryAbs`, `onesVec`, `onesMat`, `basisVec`, `padZeroRows`.
- `\label{sec:original_model}`: `DirectedMultigraph`, `DirectedMultigraph.IsLoopless`,
  `isLoopless_iff_src_ne_tgt`.
- `\label{assum:flow}` (matrix foundations): `incidenceMatrix`,
  `entryAbs_incidenceMatrix_apply`, `rowSum_entryAbs_incidenceMatrix_mul_eq`,
  `colSum_incidenceMatrix_eq_zero`, `DemandSet`, `DemandSet.IsDistinct`, `destIndicator`,
  `origIndicator`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Matrix notation and `UnitCommitment` bridges -/

section MatrixNotation

/-- The entrywise absolute-value matrix `A_+` associated to `A : Matrix m n ℝ`, with
`(i, j)`-entry `|A i j|`. -/
def entryAbs {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ |A i j|

lemma entryAbs_def {m n : Type*} (A : Matrix m n ℝ) :
    entryAbs A = Matrix.of (fun i j ↦ |A i j|) := rfl

@[simp, grind =]
lemma entryAbs_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    entryAbs A i j = |A i j| := rfl

@[simp]
lemma entryAbs_zero {m n : Type*} : entryAbs (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

/-- Every entry of `entryAbs A` is nonnegative. -/
theorem entryAbs_nonneg {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ entryAbs A i j :=
  abs_nonneg (A i j)

/-- Every entry of `A` is bounded above by the corresponding entry of `entryAbs A`. -/
theorem entry_le_entryAbs {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    A i j ≤ entryAbs A i j :=
  le_abs_self (A i j)

/-- If `X` has nonnegative entries, then `(E * X) i ℓ ≤ (entryAbs E * X) i ℓ` entrywise. -/
theorem mul_le_entryAbs_mul {m n s : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : ∀ j ℓ, 0 ≤ X j ℓ) (i : Fin m) (ℓ : Fin s) :
    (E * X) i ℓ ≤ (entryAbs E * X) i ℓ := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (entry_le_entryAbs E i j) (hX j ℓ)

/-- If `X` has nonnegative entries, then `entryAbs E * X` has nonnegative entries. -/
theorem entryAbs_mul_nonneg {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin s) ℝ} (hX : ∀ j ℓ, 0 ≤ X j ℓ) (i : Fin m) (ℓ : Fin s) :
    0 ≤ (entryAbs E * X) i ℓ := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (entryAbs_nonneg E i j) (hX j ℓ)

/-- The all-ones vector `\mathbf{1}_k : Fin k → ℝ`. -/
def onesVec (k : ℕ) : Fin k → ℝ := fun _ ↦ 1

lemma onesVec_def (k : ℕ) : onesVec k = fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma onesVec_apply (k : ℕ) (i : Fin k) : onesVec k i = 1 := rfl

lemma onesVec_eq_one (k : ℕ) : onesVec k = (1 : Fin k → ℝ) := rfl

/-- The all-ones `m × n` matrix over `ℝ`. -/
def onesMat (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1

lemma onesMat_def (m n : ℕ) : onesMat m n = Matrix.of (fun _ _ ↦ (1 : ℝ)) := rfl

@[simp, grind =]
lemma onesMat_apply (m n : ℕ) (i : Fin m) (j : Fin n) : onesMat m n i j = 1 := rfl

/-- The `i`-th standard elementary vector `\vec{e}_k(i) : Fin k → ℝ`, equal to `1` at
coordinate `i` and `0` elsewhere. -/
def basisVec {k : ℕ} (i : Fin k) : Fin k → ℝ := fun j ↦ if j = i then 1 else 0

lemma basisVec_def {k : ℕ} (i : Fin k) :
    basisVec i = fun j ↦ if j = i then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma basisVec_apply {k : ℕ} (i j : Fin k) :
    basisVec i j = if j = i then 1 else 0 := rfl

/-- Vertically pad an `m₀ × s` matrix with `m₁` zero rows at the bottom. -/
def padZeroRows {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ) :
    Matrix (Fin (m₀ + m₁)) (Fin s) ℝ :=
  Matrix.of fun i ℓ ↦ if h : i.val < m₀ then A ⟨i.val, h⟩ ℓ else 0

lemma padZeroRows_def {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ) :
    padZeroRows m₁ A =
      Matrix.of (fun i ℓ ↦ if h : i.val < m₀ then A ⟨i.val, h⟩ ℓ else 0) := rfl

@[simp, grind =]
lemma padZeroRows_apply {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ)
    (i : Fin (m₀ + m₁)) (ℓ : Fin s) :
    padZeroRows m₁ A i ℓ = if h : i.val < m₀ then A ⟨i.val, h⟩ ℓ else 0 := rfl

@[simp]
lemma padZeroRows_zero {m₀ s : ℕ} (A : Matrix (Fin m₀) (Fin s) ℝ) :
    padZeroRows 0 A = A := by
  ext i ℓ; simp [padZeroRows_apply]

lemma padZeroRows_castAdd {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ)
    (i : Fin m₀) (ℓ : Fin s) :
    padZeroRows m₁ A (Fin.castAdd m₁ i) ℓ = A i ℓ := by
  simp [padZeroRows_apply]

lemma padZeroRows_natAdd {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ)
    (i : Fin m₁) (ℓ : Fin s) :
    padZeroRows m₁ A (Fin.natAdd m₀ i) ℓ = 0 := by
  simp [padZeroRows_apply]

/-- Row sums coincide with right multiplication by `onesVec n`. -/
theorem rowSum_eq_mulVec_onesVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    UnitCommitment.rowSum A = A *ᵥ onesVec n := by
  rw [onesVec_eq_one]; exact UnitCommitment.rowSum_eq_mulVec_one A

/-- Column sums coincide with right multiplication of `Aᵀ` by `onesVec m`. -/
theorem colSum_eq_transpose_mulVec_onesVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    UnitCommitment.colSum A = Aᵀ *ᵥ onesVec m := by
  ext j; simp [UnitCommitment.colSum_apply, Matrix.mulVec, dotProduct]

/-- The grand sum of `A` equals `\mathbf{1}_n^T A^T \mathbf{1}_m`. -/
theorem grandSum_eq_dotProduct_onesVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    UnitCommitment.grandSum A = dotProduct (onesVec n) (Aᵀ *ᵥ onesVec m) := by
  rw [← colSum_eq_transpose_mulVec_onesVec, onesVec_eq_one]
  simpa [dotProduct_comm] using UnitCommitment.grandSum_eq_dotProduct_colSum A

/-- The trace `(Aᵀ * B).trace` equals the grand sum of the Hadamard product `A ⊙ B`. -/
theorem trace_transpose_mul_eq_grandSum_hadamard {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = UnitCommitment.grandSum (A ⊙ B) :=
  (UnitCommitment.grandSum_hadamard_eq_trace A B).symm

/-- Column sums are unchanged under vertical zero padding. -/
theorem colSum_padZeroRows {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ) :
    UnitCommitment.colSum (padZeroRows m₁ A) = UnitCommitment.colSum A := by
  ext ℓ
  simp only [UnitCommitment.colSum_apply, padZeroRows_apply]
  rw [Fin.sum_univ_add]
  simp

/-- The grand sum is unchanged under vertical zero padding. -/
theorem grandSum_padZeroRows {m₀ s : ℕ} (m₁ : ℕ) (A : Matrix (Fin m₀) (Fin s) ℝ) :
    UnitCommitment.grandSum (padZeroRows m₁ A) = UnitCommitment.grandSum A := by
  rw [UnitCommitment.grandSum_eq_sum_colSum, UnitCommitment.grandSum_eq_sum_colSum,
    colSum_padZeroRows]

end MatrixNotation

/-! ### Directed graphs, incidence matrices, and demand indicators -/

section GraphAndDemands

/-- Rewriting lemma characterizing `G.IsLoopless` for finite directed multigraphs on
`Fin N_V` and `Fin N_E`. -/
lemma isLoopless_iff_src_ne_tgt {N_V N_E : ℕ} (G : DirectedMultigraph (Fin N_V) (Fin N_E)) :
    G.IsLoopless ↔ ∀ j, G.src j ≠ G.tgt j :=
  Iff.rfl

/-- The `N_V × N_E` node-link incidence matrix `E` of a directed multigraph `G`, with entry `1`
if `i` is the head (`G.tgt j`) of link `j`, `-1` if `i` is the tail (`G.src j`) of link `j`,
and `0` otherwise. -/
def incidenceMatrix {N_V N_E : ℕ} (G : DirectedMultigraph (Fin N_V) (Fin N_E)) :
    Matrix (Fin N_V) (Fin N_E) ℝ :=
  Matrix.of fun i j ↦ if G.tgt j = i then 1 else if G.src j = i then -1 else 0

lemma incidenceMatrix_def {N_V N_E : ℕ} (G : DirectedMultigraph (Fin N_V) (Fin N_E)) :
    incidenceMatrix G =
      Matrix.of (fun i j ↦ if G.tgt j = i then (1 : ℝ) else if G.src j = i then -1 else 0) :=
  rfl

@[simp, grind =]
lemma incidenceMatrix_apply {N_V N_E : ℕ} (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (i : Fin N_V) (j : Fin N_E) :
    incidenceMatrix G i j = if G.tgt j = i then 1 else if G.src j = i then -1 else 0 := rfl

/-- At the head node `G.tgt j` of link `j`, the incidence matrix entry is `1`. -/
lemma incidenceMatrix_apply_head {N_V N_E : ℕ} (G : DirectedMultigraph (Fin N_V) (Fin N_E))
    (j : Fin N_E) :
    incidenceMatrix G (G.tgt j) j = 1 := by simp

/-- Under `G.IsLoopless`, the incidence matrix entry at `G.src j` is `-1`. -/
lemma incidenceMatrix_apply_tail {N_V N_E : ℕ} {G : DirectedMultigraph (Fin N_V) (Fin N_E)}
    (hG : G.IsLoopless) (j : Fin N_E) :
    incidenceMatrix G (G.src j) j = -1 := by simp [(hG j).symm]

/-- Under `G.IsLoopless`, each entry of `entryAbs (incidenceMatrix G)` decomposes into the
sum of the head indicator and the tail indicator. -/
theorem entryAbs_incidenceMatrix_apply {N_V N_E : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)}
    (hG : G.IsLoopless) (i : Fin N_V) (j : Fin N_E) :
    entryAbs (incidenceMatrix G) i j =
      (if G.tgt j = i then 1 else 0) + (if G.src j = i then 1 else 0) := by
  by_cases hh : G.tgt j = i
  · have ht : G.src j ≠ i := fun hti ↦ hG j (hti.trans hh.symm)
    simp [hh, ht]
  · by_cases ht : G.src j = i <;> simp [hh, ht]

/-- Under `G.IsLoopless`, row `i` of `entryAbs (incidenceMatrix G) * X` equals the sum of
row sums of `X` over incoming links (`G.tgt j = i`) plus outgoing links (`G.src j = i`). -/
theorem rowSum_entryAbs_incidenceMatrix_mul_eq {N_V N_E N_S : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)}
    (hG : G.IsLoopless) (X : Matrix (Fin N_E) (Fin N_S) ℝ) (i : Fin N_V) :
    UnitCommitment.rowSum (entryAbs (incidenceMatrix G) * X) i =
      (∑ j : Fin N_E, if G.tgt j = i then UnitCommitment.rowSum X j else 0) +
        (∑ j : Fin N_E, if G.src j = i then UnitCommitment.rowSum X j else 0) := by
  simp only [UnitCommitment.rowSum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin N_E,
      (∑ ℓ : Fin N_S, entryAbs (incidenceMatrix G) i j * X j ℓ) =
        (if G.tgt j = i then ∑ ℓ : Fin N_S, X j ℓ else 0) +
          (if G.src j = i then ∑ ℓ : Fin N_S, X j ℓ else 0) := by
    intro j
    rw [← Finset.mul_sum, entryAbs_incidenceMatrix_apply hG i j]
    by_cases hh : G.tgt j = i
    · have ht : G.src j ≠ i := fun hti ↦ hG j (hti.trans hh.symm)
      simp [hh, ht]
    · by_cases ht : G.src j = i <;> simp [hh, ht]
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Under `G.IsLoopless`, every column of `incidenceMatrix G` sums to `0`. -/
theorem colSum_incidenceMatrix_eq_zero {N_V N_E : ℕ}
    {G : DirectedMultigraph (Fin N_V) (Fin N_E)}
    (hG : G.IsLoopless) :
    UnitCommitment.colSum (incidenceMatrix G) = 0 := by
  ext j
  simp only [UnitCommitment.colSum_apply, incidenceMatrix_apply, Pi.zero_apply]
  have hsplit : ∀ i : Fin N_V,
      (if G.tgt j = i then (1 : ℝ) else if G.src j = i then -1 else 0) =
        (if G.tgt j = i then 1 else 0) - (if G.src j = i then 1 else 0) := by
    intro i
    by_cases hh : G.tgt j = i
    · have ht : G.src j ≠ i := fun hti ↦ hG j (hti.trans hh.symm)
      simp [hh, ht]
    · by_cases ht : G.src j = i <;> simp [hh, ht]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  simp

/-- A finite collection of origin-destination (O-D) travel demand pairs
`S = \{(o_\ell, d_\ell)\}_{\ell=1}^{N_S}` on `N_V` nodes. -/
@[ext]
structure DemandSet (N_V N_S : ℕ) where
  /-- The origin node `o_\ell` of O-D pair `\ell`. -/
  origin : Fin N_S → Fin N_V
  /-- The destination node `d_\ell` of O-D pair `\ell`. -/
  dest : Fin N_S → Fin N_V

/-- A demand set has distinct origin-destination pairs if `origin ℓ ≠ dest ℓ` for every `ℓ`. -/
def DemandSet.IsDistinct {N_V N_S : ℕ} (D : DemandSet N_V N_S) : Prop :=
  ∀ ℓ, D.origin ℓ ≠ D.dest ℓ

lemma DemandSet.isDistinct_def {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    D.IsDistinct = (∀ ℓ, D.origin ℓ ≠ D.dest ℓ) := rfl

@[simp, grind =]
lemma DemandSet.isDistinct_iff {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    D.IsDistinct ↔ ∀ ℓ, D.origin ℓ ≠ D.dest ℓ := Iff.rfl

/-- The `N_V × N_S` destination indicating matrix `\Delta_1`, equal to `1` at `(D.dest ℓ, ℓ)`
and `0` elsewhere. -/
def destIndicator {N_V N_S : ℕ} (D : DemandSet N_V N_S) : Matrix (Fin N_V) (Fin N_S) ℝ :=
  Matrix.of fun i ℓ ↦ if D.dest ℓ = i then 1 else 0

lemma destIndicator_def {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    destIndicator D = Matrix.of (fun i ℓ ↦ if D.dest ℓ = i then (1 : ℝ) else 0) := rfl

@[simp, grind =]
lemma destIndicator_apply {N_V N_S : ℕ} (D : DemandSet N_V N_S) (i : Fin N_V) (ℓ : Fin N_S) :
    destIndicator D i ℓ = if D.dest ℓ = i then 1 else 0 := rfl

/-- Every entry of `destIndicator D` is nonnegative. -/
@[simp↓]
theorem destIndicator_nonneg {N_V N_S : ℕ} (D : DemandSet N_V N_S) (i : Fin N_V) (ℓ : Fin N_S) :
    0 ≤ destIndicator D i ℓ := by
  simp only [destIndicator_apply]; split_ifs <;> norm_num

/-- Every column of `destIndicator D` sums to `1`. -/
@[simp]
theorem colSum_destIndicator {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    UnitCommitment.colSum (destIndicator D) = onesVec N_S := by
  ext ℓ; simp [UnitCommitment.colSum_apply, destIndicator_apply, onesVec_apply]

/-- The `N_V × N_S` origin indicating matrix `\Delta_2`, equal to `-1` at `(D.origin ℓ, ℓ)`
and `0` elsewhere. -/
def origIndicator {N_V N_S : ℕ} (D : DemandSet N_V N_S) : Matrix (Fin N_V) (Fin N_S) ℝ :=
  Matrix.of fun i ℓ ↦ if D.origin ℓ = i then -1 else 0

lemma origIndicator_def {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    origIndicator D = Matrix.of (fun i ℓ ↦ if D.origin ℓ = i then (-1 : ℝ) else 0) := rfl

@[simp, grind =]
lemma origIndicator_apply {N_V N_S : ℕ} (D : DemandSet N_V N_S) (i : Fin N_V) (ℓ : Fin N_S) :
    origIndicator D i ℓ = if D.origin ℓ = i then -1 else 0 := rfl

/-- Every entry of `origIndicator D` is nonpositive. -/
@[simp↓]
theorem origIndicator_nonpos {N_V N_S : ℕ} (D : DemandSet N_V N_S) (i : Fin N_V) (ℓ : Fin N_S) :
    origIndicator D i ℓ ≤ 0 := by
  simp only [origIndicator_apply]; split_ifs <;> norm_num

/-- Every column of `origIndicator D` sums to `-1`. -/
@[simp]
theorem colSum_origIndicator {N_V N_S : ℕ} (D : DemandSet N_V N_S) :
    UnitCommitment.colSum (origIndicator D) = -onesVec N_S := by
  ext ℓ; simp [UnitCommitment.colSum_apply, origIndicator_apply, onesVec_apply]

end GraphAndDemands

end Papers.arxiv_2306_05581
