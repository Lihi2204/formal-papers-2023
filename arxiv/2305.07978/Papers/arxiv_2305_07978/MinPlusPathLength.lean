module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Algebra.Tropical.BigOperators

/-!
# Min-Plus Path Length Matrices, Tropical Powers, and Directed Walk Weights

This module formalizes the core min-plus path length matrix framework from Section 1 of Silvia
Noschese and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`):

1. **Simple weight matrices and unweighted simple matrices** (`IsSimpleWeightMatrix`,
   `IsUnweightedSimpleMatrix`): nonnegative zero-diagonal weight matrices and `{0, 1}`
   zero-diagonal adjacency matrices, including `SimpleGraph.adjMatrix ℝ`.
2. **Min-plus adjacency matrix and tropical powers** (`tropAdjMatrix`, `pathLengthMatrix`):
   encoding zero off-diagonal entries as `⊤` (`0` in `MinTropical (WithTop ℝ)`) and diagonal
   entries as `0` (`1` in `MinTropical (WithTop ℝ)`), computing `A^{k,\star}` via semiring matrix
   powers `(tropAdjMatrix A) ^ k`, recurrence, transposition, and symmetry preservation.
3. **Directed walk weight and shortest-path characterization** (`arrowWalkWeight`):
   cycle-shortcutting on `TauCeti.ArrowWalk A.supportDigraph.AdjHom`, lower/attainment bounds
   between `pathLengthMatrix A k` and simple-path weights, stabilization at `k ≥ |V| - 1`, the
   path-length triangle inequality, and stabilization thresholds for reachable weighted pairs.
4. **Reciprocal path length matrix** (`reciprocalPathLengthMatrix`): entrywise reciprocal
   `A^{k,\star,-1}` sending diagonal, `⊤`, and `0` entries to `0`, with nonnegativity and symmetry.

## Main declarations

- `IsSimpleWeightMatrix`, `IsUnweightedSimpleMatrix`, `isSimpleWeightMatrix_adjMatrix`,
  `isUnweightedSimpleMatrix_adjMatrix`
- `tropAdjMatrix`, `pathLengthMatrix`, `pathLengthMatrix_succ_apply`, `isSymm_pathLengthMatrix`
- `arrowWalkWeight`, `exists_isPath_arrowWalkWeight_le`, `pathLengthMatrix_diag_eq_zero`,
  `pathLengthMatrix_le_arrowWalkWeight`, `exists_isPath_arrowWalkWeight_eq_pathLengthMatrix`,
  `pathLengthMatrix_antitone_k`, `pathLengthMatrix_eq_card_sub_one_of_le`,
  `pathLengthMatrix_triangle`, `exists_stabilize_pathLengthMatrix_of_reachable`
- `reciprocalPathLengthMatrix`, `reciprocalPathLengthMatrix_nonneg`,
  `isSymm_reciprocalPathLengthMatrix`

## Source correspondence

- `main.tex` (`\label{s1}`, lines 65–255):
  - Simple/unweighted adjacency matrices (lines 87–102): `IsSimpleWeightMatrix`,
    `IsUnweightedSimpleMatrix`, `arrowWalkWeight`.
  - Min-plus multiplication and tropical powers `A^{k,\star}` (lines 108–126): `tropAdjMatrix`,
    `pathLengthMatrix`, `pathLengthMatrix_succ_apply`, `pathLengthMatrix_le_arrowWalkWeight`,
    `exists_isPath_arrowWalkWeight_eq_pathLengthMatrix`.
  - Stabilization and triangle inequality (lines 128–165): `pathLengthMatrix_eq_card_sub_one_of_le`,
    `pathLengthMatrix_triangle`, `exists_stabilize_pathLengthMatrix_of_reachable`.
  - Reciprocal path length matrix `A^{k,\star,-1}` (lines 235–250):
    `reciprocalPathLengthMatrix`, `reciprocalPathLengthMatrix_nonneg`,
    `isSymm_reciprocalPathLengthMatrix`.

## Formalization Notes

- Lines 156–161 omit the hypothesis that `v_j` is reachable from `v_i` and write
  `1 ≤ k̂ < n - 1` instead of `1 ≤ k̂ ≤ n - 1` (attained on path graphs of `n ≥ 2` vertices);
  `exists_stabilize_pathLengthMatrix_of_reachable` supplies reachability and `1 ≤ k̂ ≤ n - 1`.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### Simple weight matrices and unweighted simple matrices -/

section WeightMatrixPredicates

variable {V : Type*}

/-- A square real matrix `A` is a simple weight matrix if every entry is nonnegative and every
diagonal entry vanishes. -/
def IsSimpleWeightMatrix (A : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0)

/-- Definitional unfolding of `IsSimpleWeightMatrix`. -/
theorem isSimpleWeightMatrix_def (A : Matrix V V ℝ) :
    IsSimpleWeightMatrix A ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) := by rfl

/-- Characterization of `IsSimpleWeightMatrix`. -/
@[simp, grind =]
theorem isSimpleWeightMatrix_iff {A : Matrix V V ℝ} :
    IsSimpleWeightMatrix A ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) := by rfl

/-- Every entry of a simple weight matrix is nonnegative. -/
theorem IsSimpleWeightMatrix.nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i j : V) :
    0 ≤ A i j := (isSimpleWeightMatrix_iff.mp hA).1 i j

/-- Every diagonal entry of a simple weight matrix vanishes. -/
theorem IsSimpleWeightMatrix.diag {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i : V) :
    A i i = 0 := (isSimpleWeightMatrix_iff.mp hA).2 i

/-- Transposition preserves `IsSimpleWeightMatrix`. -/
theorem IsSimpleWeightMatrix.transpose {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) :
    IsSimpleWeightMatrix Aᵀ := isSimpleWeightMatrix_iff.mpr ⟨fun i j ↦ hA.nonneg j i, hA.diag⟩

/-- The real adjacency matrix of a simple graph is a simple weight matrix. -/
theorem isSimpleWeightMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSimpleWeightMatrix (G.adjMatrix ℝ) := by
  rw [isSimpleWeightMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · simp [SimpleGraph.adjMatrix_apply]

/-- A square real matrix `A` is an unweighted simple matrix if every entry is `0` or `1` and every
diagonal entry vanishes. -/
def IsUnweightedSimpleMatrix (A : Matrix V V ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0)

/-- Definitional unfolding of `IsUnweightedSimpleMatrix`. -/
theorem isUnweightedSimpleMatrix_def (A : Matrix V V ℝ) :
    IsUnweightedSimpleMatrix A ↔ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) := by rfl

/-- Characterization of `IsUnweightedSimpleMatrix`. -/
@[simp, grind =]
theorem isUnweightedSimpleMatrix_iff {A : Matrix V V ℝ} :
    IsUnweightedSimpleMatrix A ↔ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) := by rfl

/-- Every unweighted simple matrix is a simple weight matrix. -/
theorem IsUnweightedSimpleMatrix.isSimpleWeightMatrix {A : Matrix V V ℝ}
    (hA : IsUnweightedSimpleMatrix A) : IsSimpleWeightMatrix A := by
  rw [isUnweightedSimpleMatrix_iff] at hA
  rw [isSimpleWeightMatrix_iff]
  refine ⟨fun i j ↦ ?_, hA.2⟩
  rcases hA.1 i j with h | h <;> simp [h]

/-- Transposition preserves `IsUnweightedSimpleMatrix`. -/
theorem IsUnweightedSimpleMatrix.transpose {A : Matrix V V ℝ}
    (hA : IsUnweightedSimpleMatrix A) : IsUnweightedSimpleMatrix Aᵀ := by
  rw [isUnweightedSimpleMatrix_iff] at hA ⊢
  exact ⟨fun i j ↦ hA.1 j i, hA.2⟩

/-- The real adjacency matrix of a simple graph is an unweighted simple matrix. -/
theorem isUnweightedSimpleMatrix_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsUnweightedSimpleMatrix (G.adjMatrix ℝ) := by
  rw [isUnweightedSimpleMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  · simp [SimpleGraph.adjMatrix_apply]

end WeightMatrixPredicates

/-! ### Min-plus adjacency matrix and tropical powers -/

section TropAdjMatrix

variable {V : Type*} [DecidableEq V]

/-- The min-plus adjacency matrix `A^{1,\star}` over `MinTropical (WithTop ℝ)`: diagonal entries
are `1` (`0` in `WithTop ℝ`), vanishing off-diagonal entries are `0` (`⊤` in `WithTop ℝ`), and
nonzero off-diagonal entries `A i j` become `MinTropical.trop (A i j)`. -/
noncomputable def tropAdjMatrix (A : Matrix V V ℝ) : Matrix V V (MinTropical (WithTop ℝ)) :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if A i j = 0 then 0
    else MinTropical.trop (A i j : WithTop ℝ)

/-- Definitional unfolding of `tropAdjMatrix`. -/
theorem tropAdjMatrix_def (A : Matrix V V ℝ) :
    tropAdjMatrix A = Matrix.of fun i j ↦
      if i = j then 1
      else if A i j = 0 then 0
      else MinTropical.trop (A i j : WithTop ℝ) := by rfl

/-- Entrywise evaluation of `tropAdjMatrix`. -/
theorem tropAdjMatrix_apply (A : Matrix V V ℝ) (i j : V) :
    tropAdjMatrix A i j =
      if i = j then 1
      else if A i j = 0 then 0
      else MinTropical.trop (A i j : WithTop ℝ) := by rfl

/-- Diagonal entries of `tropAdjMatrix A` equal the tropical multiplicative identity `1`. -/
@[simp, grind =]
theorem tropAdjMatrix_apply_diag (A : Matrix V V ℝ) (i : V) : tropAdjMatrix A i i = 1 := by
  simp [tropAdjMatrix_apply]

/-- Off-diagonal entries of `tropAdjMatrix A` map `0` to `0` (`⊤`) and nonzero weights to
`MinTropical.trop (A i j)`. -/
theorem tropAdjMatrix_apply_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    tropAdjMatrix A i j =
      if A i j = 0 then 0 else MinTropical.trop (A i j : WithTop ℝ) := by
  simp [tropAdjMatrix_apply, hij]

/-- Transposing `A` commutes with taking `tropAdjMatrix`. -/
@[simp]
theorem tropAdjMatrix_transpose (A : Matrix V V ℝ) :
    tropAdjMatrix Aᵀ = (tropAdjMatrix A)ᵀ := by
  ext i j
  simp only [transpose_apply, tropAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h0 : A j i = 0 <;> simp [hij, Ne.symm hij, h0]

end TropAdjMatrix

section PathLengthMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-step min-plus path length matrix `A^{k,\star}` with entries in `WithTop ℝ`, obtained
by unwrapping `(tropAdjMatrix A) ^ k`. -/
noncomputable def pathLengthMatrix (A : Matrix V V ℝ) (k : ℕ) : Matrix V V (WithTop ℝ) :=
  Matrix.of fun i j ↦ MinTropical.untrop (((tropAdjMatrix A) ^ k) i j)

/-- Definitional unfolding of `pathLengthMatrix`. -/
theorem pathLengthMatrix_def (A : Matrix V V ℝ) (k : ℕ) :
    pathLengthMatrix A k =
      Matrix.of fun i j ↦ MinTropical.untrop (((tropAdjMatrix A) ^ k) i j) := by rfl

/-- Entrywise evaluation of `pathLengthMatrix`. -/
@[simp, grind =]
theorem pathLengthMatrix_apply (A : Matrix V V ℝ) (k : ℕ) (i j : V) :
    pathLengthMatrix A k i j = MinTropical.untrop (((tropAdjMatrix A) ^ k) i j) := by rfl

/-- At `k = 0`, `pathLengthMatrix A 0` has `0` on the diagonal and `⊤` off the diagonal. -/
theorem pathLengthMatrix_zero (A : Matrix V V ℝ) (i j : V) :
    pathLengthMatrix A 0 i j = if i = j then 0 else ⊤ := by
  rw [pathLengthMatrix_apply, pow_zero, Matrix.one_apply]
  split_ifs <;> simp

/-- Diagonal entries of `pathLengthMatrix A 1` vanish. -/
theorem pathLengthMatrix_one_diag (A : Matrix V V ℝ) (i : V) : pathLengthMatrix A 1 i i = 0 := by
  simp [pathLengthMatrix_apply, pow_one]

/-- Off-diagonal entries of `pathLengthMatrix A 1` are `⊤` when `A i j = 0` and
`(A i j : WithTop ℝ)` otherwise. -/
theorem pathLengthMatrix_one_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    pathLengthMatrix A 1 i j = if A i j = 0 then ⊤ else (A i j : WithTop ℝ) := by
  rw [pathLengthMatrix_apply, pow_one, tropAdjMatrix_apply_of_ne A hij]
  split_ifs <;> simp

/-- Tropical matrix multiplication formula for `pathLengthMatrix A (k₁ + k₂)`. -/
theorem pathLengthMatrix_add_apply (A : Matrix V V ℝ) (k₁ k₂ : ℕ) (i j : V) :
    pathLengthMatrix A (k₁ + k₂) i j =
      Finset.univ.inf fun h : V ↦ pathLengthMatrix A k₁ i h + pathLengthMatrix A k₂ h j := by
  rw [pathLengthMatrix_apply, pow_add, Matrix.mul_apply, MinTropical.Finset.untrop_sum']
  refine Finset.inf_congr rfl fun h _ ↦ ?_
  simp [pathLengthMatrix_apply]

/-- Dynamic-programming step formula for `pathLengthMatrix A (k + 1)`. -/
theorem pathLengthMatrix_succ_apply (A : Matrix V V ℝ) (k : ℕ) (i j : V) :
    pathLengthMatrix A (k + 1) i j =
      Finset.univ.inf fun h : V ↦ pathLengthMatrix A k i h + pathLengthMatrix A 1 h j :=
  pathLengthMatrix_add_apply A k 1 i j

private theorem transpose_pow_trop (M : Matrix V V (MinTropical (WithTop ℝ))) (k : ℕ) :
    Mᵀ ^ k = (M ^ k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ, ih, Matrix.transpose_mul]

/-- Transposing `A` commutes with taking `pathLengthMatrix A k`. -/
theorem pathLengthMatrix_transpose (A : Matrix V V ℝ) (k : ℕ) :
    pathLengthMatrix Aᵀ k = (pathLengthMatrix A k)ᵀ := by
  ext i j
  simp only [transpose_apply, pathLengthMatrix_apply, tropAdjMatrix_transpose, transpose_pow_trop]

/-- The path length matrix of a symmetric matrix is symmetric. -/
theorem isSymm_pathLengthMatrix {A : Matrix V V ℝ} (hA : A.IsSymm) (k : ℕ) :
    (pathLengthMatrix A k).IsSymm := by
  rw [Matrix.IsSymm, ← pathLengthMatrix_transpose, hA]

end PathLengthMatrix

/-! ### Directed walk weight and shortest-path characterization -/

section WalkWeight

variable {V : Type*}

/-- Total edge weight of a directed walk in `A.supportDigraph`. -/
def arrowWalkWeight (A : Matrix V V ℝ) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk A.supportDigraph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => arrowWalkWeight A p + A x y

/-- The empty directed walk has weight `0`. -/
@[simp, grind =]
theorem arrowWalkWeight_nil (A : Matrix V V ℝ) (u : V) :
    arrowWalkWeight A (TauCeti.ArrowWalk.nil u) = 0 := by rfl

/-- Extending a directed walk by one arc adds that arc's weight. -/
@[simp, grind =]
theorem arrowWalkWeight_cons (A : Matrix V V ℝ) {u x y : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u x) (e : A.supportDigraph.AdjHom x y) :
    arrowWalkWeight A (p.cons e) = arrowWalkWeight A p + A x y := by rfl

/-- Concatenating directed walks adds their weights. -/
theorem arrowWalkWeight_comp (A : Matrix V V ℝ) {u v w : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v)
    (q : TauCeti.ArrowWalk A.supportDigraph.AdjHom v w) :
    arrowWalkWeight A (p.comp q) = arrowWalkWeight A p + arrowWalkWeight A q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | @cons x y q e ih =>
    change arrowWalkWeight A (TauCeti.ArrowWalk.cons (p.comp q) e) =
      arrowWalkWeight A p + arrowWalkWeight A (TauCeti.ArrowWalk.cons q e)
    rw [arrowWalkWeight_cons, arrowWalkWeight_cons, ih, add_assoc]

/-- Every directed walk in a nonnegative matrix has nonnegative weight. -/
theorem arrowWalkWeight_nonneg {A : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y) {u v : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v) : 0 ≤ arrowWalkWeight A p := by
  induction p with
  | nil => simp
  | cons p e ih => rw [arrowWalkWeight_cons]; exact add_nonneg ih (hA _ _)

/-- In `G.adjMatrix ℝ`, the weight of any directed walk equals its combinatorial length. -/
theorem arrowWalkWeight_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : TauCeti.ArrowWalk (G.adjMatrix ℝ).supportDigraph.AdjHom u v) :
    arrowWalkWeight (G.adjMatrix ℝ) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    have hadj : G.Adj x y := by
      have hpos : 0 < (G.adjMatrix ℝ) x y := e.down
      rw [SimpleGraph.adjMatrix_apply] at hpos
      by_contra hnot
      simp [hnot] at hpos
    change arrowWalkWeight (G.adjMatrix ℝ) p + G.adjMatrix ℝ x y =
      ((TauCeti.ArrowWalk.length p + 1 : ℕ) : ℝ)
    rw [ih, SimpleGraph.adjMatrix_apply]
    simp [hadj]

/-- A simple directed path (`p.vertices.Nodup`) on a finite vertex type `V` has length at most
`Fintype.card V - 1`. -/
theorem arrowWalk_isPath_length_le_card_sub_one [Fintype V] {Q : V → V → Type*} {u v : V}
    {p : TauCeti.ArrowWalk Q u v} (hp : p.IsPath) : p.length ≤ Fintype.card V - 1 := by
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨Q⟩ u v p
  have hcard : p.vertices.length ≤ Fintype.card V :=
    ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
  omega

/-- **Cycle-shortcutting on directed walks**: for a nonnegative matrix `A`, every directed walk `p`
from `i` to `j` in `A.supportDigraph` reduces to a simple path `q` (`q.vertices.Nodup`) of length
at most `min p.length (Fintype.card V - 1)` and weight at most `arrowWalkWeight A p`. -/
theorem exists_isPath_arrowWalkWeight_le [Fintype V] {A : Matrix V V ℝ}
    (hA : ∀ x y, 0 ≤ A x y) {i j : V}
    (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j) :
    ∃ q : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j,
      q.IsPath ∧ q.length ≤ p.length ∧ q.length ≤ Fintype.card V - 1 ∧
        arrowWalkWeight A q ≤ arrowWalkWeight A p := by
  have hred : ∀ {t : V} (r : TauCeti.ArrowWalk A.supportDigraph.AdjHom i t),
      ∃ q : TauCeti.ArrowWalk A.supportDigraph.AdjHom i t,
        q.IsPath ∧ q.length ≤ r.length ∧ arrowWalkWeight A q ≤ arrowWalkWeight A r := by
    intro t r
    induction r with
    | nil => exact ⟨TauCeti.ArrowWalk.nil i, TauCeti.ArrowWalk.isPath_nil i, le_rfl, le_rfl⟩
    | @cons x y r e ih =>
      obtain ⟨q, hq, hlen, hwt⟩ := ih
      by_cases hy : y ∈ q.vertices
      · obtain ⟨q₁, q₂, hqeq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨A.supportDigraph.AdjHom⟩ _ _ q _ hy
        have hq' : q = TauCeti.ArrowWalk.comp q₁ q₂ := hqeq
        subst hq'
        have hqlen : (TauCeti.ArrowWalk.comp q₁ q₂).length =
            TauCeti.ArrowWalk.length q₁ + TauCeti.ArrowWalk.length q₂ :=
          @Quiver.Path.length_comp V ⟨A.supportDigraph.AdjHom⟩ _ _ q₁ _ q₂
        have hqwt : arrowWalkWeight A (TauCeti.ArrowWalk.comp q₁ q₂) =
            arrowWalkWeight A q₁ + arrowWalkWeight A q₂ := arrowWalkWeight_comp A q₁ q₂
        refine ⟨q₁, hq.of_comp_left, ?_, ?_⟩
        · change TauCeti.ArrowWalk.length q₁ ≤ TauCeti.ArrowWalk.length r + 1; omega
        · change arrowWalkWeight A q₁ ≤ arrowWalkWeight A r + A x y
          linarith [arrowWalkWeight_nonneg hA q₂, hA x y]
      · refine ⟨q.cons e, ?_, Nat.succ_le_succ hlen, ?_⟩
        · rw [TauCeti.ArrowWalk.isPath_def] at hq ⊢
          rw [TauCeti.ArrowWalk.vertices_cons]
          exact hq.concat hy
        · change arrowWalkWeight A q + A x y ≤ arrowWalkWeight A r + A x y; linarith
  obtain ⟨q, hq, hlen, hwt⟩ := hred p
  exact ⟨q, hq, hlen, arrowWalk_isPath_length_le_card_sub_one hq, hwt⟩

end WalkWeight

section PathLengthCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every entry of `pathLengthMatrix A k` is nonnegative when `A` has nonnegative entries. -/
theorem pathLengthMatrix_nonneg {A : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y) (k : ℕ) (i j : V) :
    (0 : WithTop ℝ) ≤ pathLengthMatrix A k i j := by
  induction k generalizing i j with
  | zero => rw [pathLengthMatrix_zero]; split_ifs <;> simp
  | succ k ih =>
    rw [pathLengthMatrix_succ_apply]
    refine Finset.le_inf fun h _ ↦ ?_
    have hk : (0 : WithTop ℝ) ≤ pathLengthMatrix A k i h := ih i h
    have h1 : (0 : WithTop ℝ) ≤ pathLengthMatrix A 1 h j := by
      by_cases hhj : h = j
      · subst hhj; rw [pathLengthMatrix_one_diag]
      · rw [pathLengthMatrix_one_of_ne A hhj]
        split_ifs
        · simp
        · exact WithTop.coe_le_coe.mpr (hA h j)
    simpa using add_le_add hk h1

/-- Diagonal entries of `pathLengthMatrix A k` vanish for any simple weight matrix `A`. -/
theorem pathLengthMatrix_diag_eq_zero {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (k : ℕ) (i : V) : pathLengthMatrix A k i i = 0 := by
  refine le_antisymm ?_ (pathLengthMatrix_nonneg hA.nonneg k i i)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pathLengthMatrix_succ_apply]
    exact (Finset.inf_le (Finset.mem_univ i)).trans (by simpa [pathLengthMatrix_one_diag] using ih)

/-- Antitonicity in the step bound `k`: larger `k` allows more walks and yields smaller or equal
entries in `pathLengthMatrix`. -/
theorem pathLengthMatrix_antitone_k (A : Matrix V V ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i j : V) :
    pathLengthMatrix A k₂ i j ≤ pathLengthMatrix A k₁ i j := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    rw [pathLengthMatrix_succ_apply]
    refine (Finset.inf_le (Finset.mem_univ j)).trans ?_
    rw [pathLengthMatrix_one_diag, add_zero]

/-- Upper bound by any directed walk of length at most `k`. -/
theorem pathLengthMatrix_le_arrowWalkWeight {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    {k : ℕ} {i j : V} (p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j) (hp : p.length ≤ k) :
    pathLengthMatrix A k i j ≤ (arrowWalkWeight A p : WithTop ℝ) := by
  have hexact : ∀ {t : V} (q : TauCeti.ArrowWalk A.supportDigraph.AdjHom i t),
      pathLengthMatrix A q.length i t ≤ (arrowWalkWeight A q : WithTop ℝ) := by
    intro t q
    induction q with
    | nil => simp
    | @cons x y q e ih =>
      change pathLengthMatrix A (TauCeti.ArrowWalk.length q + 1) i y ≤
        ((arrowWalkWeight A q + A x y : ℝ) : WithTop ℝ)
      rw [pathLengthMatrix_succ_apply]
      refine (Finset.inf_le (Finset.mem_univ x)).trans ?_
      have h1 : pathLengthMatrix A 1 x y ≤ (A x y : WithTop ℝ) := by
        by_cases hxy : x = y
        · subst hxy; rw [pathLengthMatrix_one_diag, hA.diag x]; rfl
        · have hne : A x y ≠ 0 := ne_of_gt e.down
          rw [pathLengthMatrix_one_of_ne A hxy]; simp [hne]
      rw [WithTop.coe_add]
      exact add_le_add ih h1
  exact (pathLengthMatrix_antitone_k A hp i j).trans (hexact p)

/-- Attainment by a simple directed path: whenever `pathLengthMatrix A k i j < ⊤`, some simple
directed path `p` of length at most `k` achieves
`arrowWalkWeight A p = pathLengthMatrix A k i j`. -/
theorem exists_isPath_arrowWalkWeight_eq_pathLengthMatrix {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) {k : ℕ} {i j : V}
    (hlt : pathLengthMatrix A k i j < ⊤) :
    ∃ p : TauCeti.ArrowWalk A.supportDigraph.AdjHom i j,
      p.IsPath ∧ p.length ≤ k ∧ (arrowWalkWeight A p : WithTop ℝ) = pathLengthMatrix A k i j := by
  have hwalk : ∀ (m : ℕ) (u v : V), pathLengthMatrix A m u v < ⊤ →
      ∃ r : TauCeti.ArrowWalk A.supportDigraph.AdjHom u v,
        r.length ≤ m ∧ (arrowWalkWeight A r : WithTop ℝ) = pathLengthMatrix A m u v := by
    intro m
    induction m with
    | zero =>
      intro u v hlt0
      rw [pathLengthMatrix_zero] at hlt0
      by_cases huv : u = v
      · subst huv; exact ⟨TauCeti.ArrowWalk.nil u, le_rfl, by simp⟩
      · simp [huv] at hlt0
    | succ m ih =>
      intro u v hlt1
      have hne_V : Nonempty V := ⟨u⟩
      obtain ⟨h, -, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun h : V ↦ pathLengthMatrix A m u h + pathLengthMatrix A 1 h v)
      have heq' : pathLengthMatrix A (m + 1) u v =
          pathLengthMatrix A m u h + pathLengthMatrix A 1 h v := by
        rw [pathLengthMatrix_succ_apply, ← Finset.inf'_eq_inf Finset.univ_nonempty]; exact heq
      have hsum_lt : pathLengthMatrix A m u h + pathLengthMatrix A 1 h v < ⊤ := heq' ▸ hlt1
      rw [WithTop.add_lt_top] at hsum_lt
      obtain ⟨r₁, hr₁len, hr₁wt⟩ := ih u h hsum_lt.1
      by_cases hhv : h = v
      · subst hhv
        exact ⟨r₁, Nat.le_succ_of_le hr₁len,
          by rw [heq', pathLengthMatrix_one_diag, add_zero, hr₁wt]⟩
      · have h1lt : pathLengthMatrix A 1 h v < ⊤ := hsum_lt.2
        rw [pathLengthMatrix_one_of_ne A hhv] at h1lt
        have hne0 : A h v ≠ 0 := fun h0 ↦ by simp [h0] at h1lt
        let e : A.supportDigraph.AdjHom h v := ⟨lt_of_le_of_ne (hA.nonneg h v) hne0.symm⟩
        refine ⟨r₁.cons e, Nat.succ_le_succ hr₁len, ?_⟩
        change ((arrowWalkWeight A r₁ + A h v : ℝ) : WithTop ℝ) = pathLengthMatrix A (m + 1) u v
        rw [WithTop.coe_add, hr₁wt, heq', pathLengthMatrix_one_of_ne A hhv]
        simp [hne0]
  obtain ⟨r, hrlen, hrwt⟩ := hwalk k i j hlt
  obtain ⟨q, hqpath, hqlen, -, hqwt⟩ := exists_isPath_arrowWalkWeight_le hA.nonneg r
  exact ⟨q, hqpath, hqlen.trans hrlen,
    le_antisymm ((WithTop.coe_le_coe.mpr hqwt).trans_eq hrwt)
      (pathLengthMatrix_le_arrowWalkWeight hA q (hqlen.trans hrlen))⟩

/-- Stabilization at `Fintype.card V - 1`: for any simple weight matrix `A` and any
`k ≥ Fintype.card V - 1`, `pathLengthMatrix A k = pathLengthMatrix A (Fintype.card V - 1)`. -/
theorem pathLengthMatrix_eq_card_sub_one_of_le {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    pathLengthMatrix A k = pathLengthMatrix A (Fintype.card V - 1) := by
  ext i j
  refine le_antisymm (pathLengthMatrix_antitone_k A hk i j) ?_
  by_cases htop : pathLengthMatrix A k i j = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨p, hp, -, hwt⟩ :=
      exists_isPath_arrowWalkWeight_eq_pathLengthMatrix hA (lt_top_iff_ne_top.mpr htop)
    rw [← hwt]
    exact pathLengthMatrix_le_arrowWalkWeight hA p (arrowWalk_isPath_length_le_card_sub_one hp)

/-- **Triangle inequality** for the full path length matrix
`pathLengthMatrix A (Fintype.card V - 1)`. -/
theorem pathLengthMatrix_triangle {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i h j : V) :
    pathLengthMatrix A (Fintype.card V - 1) i j ≤
      pathLengthMatrix A (Fintype.card V - 1) i h +
        pathLengthMatrix A (Fintype.card V - 1) h j := by
  let n := Fintype.card V - 1
  have hstab : pathLengthMatrix A (n + n) = pathLengthMatrix A n :=
    pathLengthMatrix_eq_card_sub_one_of_le hA (Nat.le_add_right n n)
  conv_lhs => rw [← hstab, pathLengthMatrix_add_apply]
  exact Finset.inf_le (f := fun x ↦ pathLengthMatrix A n i x + pathLengthMatrix A n x j)
    (Finset.mem_univ h)

/-- **Stabilization threshold for reachable pairs in a weighted graph**: for distinct vertices
`i ≠ j` such that `j` is reachable from `i` in `A.supportDigraph`, there exists
`1 ≤ kHat ≤ Fintype.card V - 1` such that `pathLengthMatrix A h i j = ⊤` for all `h < kHat`,
`pathLengthMatrix A m i j < ⊤` for all `m ≥ kHat`, and `pathLengthMatrix A m i j` is antitone on
`m ≥ kHat`. -/
theorem exists_stabilize_pathLengthMatrix_of_reachable {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) {i j : V} (hij : i ≠ j)
    (hreach : Relation.ReflTransGen A.supportDigraph.Adj i j) :
    ∃ kHat : ℕ, 1 ≤ kHat ∧ kHat ≤ Fintype.card V - 1 ∧
      pathLengthMatrix A kHat i j < ⊤ ∧
      (∀ m₁ m₂ : ℕ, kHat ≤ m₁ → m₁ ≤ m₂ →
        pathLengthMatrix A m₂ i j ≤ pathLengthMatrix A m₁ i j) ∧
      (∀ m : ℕ, kHat ≤ m → pathLengthMatrix A m i j < ⊤) ∧
      (∀ h : ℕ, h < kHat → pathLengthMatrix A h i j = ⊤) := by
  classical
  obtain ⟨r⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  obtain ⟨q, -, -, hqlen, -⟩ := exists_isPath_arrowWalkWeight_le hA.nonneg r
  have hfin : pathLengthMatrix A (Fintype.card V - 1) i j < ⊤ :=
    (pathLengthMatrix_le_arrowWalkWeight hA q hqlen).trans_lt (WithTop.coe_lt_top _)
  have hex : ∃ k : ℕ, pathLengthMatrix A k i j < ⊤ := ⟨Fintype.card V - 1, hfin⟩
  let kHat := Nat.find hex
  have hkHat_lt : pathLengthMatrix A kHat i j < ⊤ := Nat.find_spec hex
  have hkHat_pos : 1 ≤ kHat := by
    by_contra h0
    have hk0 : kHat = 0 := by omega
    rw [hk0, pathLengthMatrix_zero] at hkHat_lt
    simp [hij] at hkHat_lt
  have hkHat_le : kHat ≤ Fintype.card V - 1 := Nat.find_le hfin
  refine ⟨kHat, hkHat_pos, hkHat_le, hkHat_lt,
    fun _ _ _ hm ↦ pathLengthMatrix_antitone_k A hm i j,
    fun m hm ↦ (pathLengthMatrix_antitone_k A hm i j).trans_lt hkHat_lt, fun h hh ↦ ?_⟩
  have htop : (⊤ : WithTop ℝ) ≤ pathLengthMatrix A h i j := not_lt.mp (Nat.find_min hex hh)
  exact eq_top_iff.mpr htop

end PathLengthCharacterization

/-! ### Reciprocal path length matrix -/

section ReciprocalPathLengthMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reciprocal `k`-path length matrix `A^{k,\star,-1}`, defined entrywise as `0` on the
diagonal and wherever `pathLengthMatrix A k i j` equals `⊤` or `0`, and `r⁻¹` whenever
`i ≠ j` and `pathLengthMatrix A k i j = (r : WithTop ℝ)` with `r ≠ 0`. -/
noncomputable def reciprocalPathLengthMatrix (A : Matrix V V ℝ) (k : ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else match pathLengthMatrix A k i j with | ⊤ => 0 | (r : ℝ) => if r = 0 then 0 else r⁻¹

/-- Definitional unfolding of `reciprocalPathLengthMatrix`. -/
theorem reciprocalPathLengthMatrix_def (A : Matrix V V ℝ) (k : ℕ) :
    reciprocalPathLengthMatrix A k = Matrix.of fun i j ↦
      if i = j then 0
      else match pathLengthMatrix A k i j with | ⊤ => 0 | (r : ℝ) => if r = 0 then 0 else r⁻¹ := by
  rfl

/-- Diagonal entries of `reciprocalPathLengthMatrix A k` vanish. -/
@[simp]
theorem reciprocalPathLengthMatrix_diag (A : Matrix V V ℝ) (k : ℕ) (i : V) :
    reciprocalPathLengthMatrix A k i i = 0 := by simp [reciprocalPathLengthMatrix_def]

/-- Infinite path-length entries yield `0` in `reciprocalPathLengthMatrix`. -/
theorem reciprocalPathLengthMatrix_apply_of_top (A : Matrix V V ℝ) (k : ℕ) {i j : V}
    (h : pathLengthMatrix A k i j = ⊤) : reciprocalPathLengthMatrix A k i j = 0 := by
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, h]
  split_ifs <;> rfl

/-- Finite positive off-diagonal path-length entries invert in `reciprocalPathLengthMatrix`. -/
theorem reciprocalPathLengthMatrix_apply_of_coe_pos (A : Matrix V V ℝ) (k : ℕ) {i j : V}
    (hij : i ≠ j) {r : ℝ} (hr : 0 < r) (h : pathLengthMatrix A k i j = (r : WithTop ℝ)) :
    reciprocalPathLengthMatrix A k i j = r⁻¹ := by
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, h]
  simp [hij, hr.ne']

/-- Every entry of `reciprocalPathLengthMatrix A k` is nonnegative for a simple weight matrix
`A`. -/
theorem reciprocalPathLengthMatrix_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (k : ℕ) (i j : V) : 0 ≤ reciprocalPathLengthMatrix A k i j := by
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply]
  split_ifs
  · exact le_rfl
  · cases hval : pathLengthMatrix A k i j with
    | top => exact le_rfl
    | coe r =>
      have hr : 0 ≤ r := WithTop.coe_le_coe.mp (hval ▸ pathLengthMatrix_nonneg hA.nonneg k i j)
      dsimp only
      split_ifs
      · exact le_rfl
      · positivity

/-- Transposing `A` commutes with taking `reciprocalPathLengthMatrix A k`. -/
theorem reciprocalPathLengthMatrix_transpose (A : Matrix V V ℝ) (k : ℕ) :
    reciprocalPathLengthMatrix Aᵀ k = (reciprocalPathLengthMatrix A k)ᵀ := by
  ext i j
  simp only [transpose_apply, reciprocalPathLengthMatrix_def, Matrix.of_apply,
    pathLengthMatrix_transpose, eq_comm (a := i) (b := j)]

/-- The reciprocal path length matrix of a symmetric matrix is symmetric. -/
theorem isSymm_reciprocalPathLengthMatrix {A : Matrix V V ℝ} (hA : A.IsSymm) (k : ℕ) :
    (reciprocalPathLengthMatrix A k).IsSymm := by
  rw [Matrix.IsSymm, ← reciprocalPathLengthMatrix_transpose, hA]

end ReciprocalPathLengthMatrix

end Papers.arxiv_2305_07978
