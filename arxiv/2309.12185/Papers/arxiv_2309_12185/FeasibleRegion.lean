module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Mahdi Mollakazemiha,
   "Solving linear objective optimization problem subjected to novel max-min fuzzy relational
   equalities as a generalization of the vertex cover problem", arXiv:2309.12185,
   https://arxiv.org/abs/2309.12185v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Minimal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Feasible Region and Cell Decomposition for Novel Max-Min Fuzzy Relational Equalities

This module formalizes the constraint system, extreme vectors, and closed convex cell
decomposition of the feasible region for optimization subject to the max-min fuzzy relational
equality $\max_{j} \min(a_{ij}, x_i, x_j) = b_i$ on $[0, 1]^n$, under standard Lean axioms.

## Main declarations

* `rowMinMax`, `fuzzyMinMaxMul`: novel max-min composition $\mathbf{A} \otimes \mathbf{x}$.
* `rowFeasibleSet`, `feasibleSet`: row set $S(\mathbf{a}_i, b_i)$ and $S(\mathbf{A}, \mathbf{b})$.
* `colGtSet`, `colEqSet`, `colGeSet`, `rowGtSet`, `rowEqSet`, `rowLtSet`: index sets $J_i^1, J_i^2,
  J_i$ and $I_1, I_2, I_3$.
* `rowUpperVec1`, `rowUpperVec2`, `rowUpperBranch`, `rowLowerVec`, `rowLowerVecPair`: row extreme
  vectors $\overline{X}(i), \overline{X}(i, 1), \overline{X}(i, 2), \underline{X}(i),
  \underline{X}(i, j)$, with single-row box decompositions `rowFeasibleSet_eq_of_mem_rowGtSet`,
  `rowFeasibleSet_eq_of_mem_rowEqSet`, `rowFeasibleSet_eq_of_mem_rowLtSet` and
  `corollary2_counterexample`.
* `groupFeasibleSet1`, `groupFeasibleSet2`, `groupFeasibleSet3`, `UpperChoice2`, `UpperChoice3`,
  `LowerChoice3`, `xLower1`–`xUpper3`: grouped feasible sets $S_1, S_2, S_3$, branch spaces
  $E', E'', \underline{E}$, and group bound vectors.
* `sup_xLower1_xLower2_le_xUpper1`, `feasibleSet_eq_iUnion_Icc`, `feasibleSet_nonempty_iff`,
  `SelectionTriple`, `tripleLowerVec`, `tripleUpperVec`, `IsAdmissibleTriple`,
  `admissibleTripleSet`: necessary inequality, finite closed convex cell decomposition, feasibility
  criterion, and admissible selection triples $T$.

## Source correspondence

* Section 1 (`arXiv:2309.12185v1`), Problem (2), Relation (3), and zero-row padding (`m < n`):
  `rowMinMax`, `fuzzyMinMaxMul`, `rowMinMax_of_row_eq_zero`, `rowFeasibleSet_of_row_eq_zero`,
  `padRows_feasibleSet_eq`.
* Section 2, Definitions 1–3, Lemma 1, Corollary 1, and Lemma 2 (a)–(f): `rowFeasibleSet`,
  `feasibleSet`, `maximal_mem_iff_eq`, `minimal_mem_iff_eq`, `mem_rowFeasibleSet_iff_le_and_exists`,
  `colGtSet`, `colEqSet`, `colGeSet`, `colGeSet_nonempty_of_feasibleSet_nonempty`, `rowGtSet`,
  `rowEqSet`, `rowLtSet`, `le_of_mem_rowFeasibleSet`, `mem_rowFeasibleSet_iff_forall_ne_mem_Icc`,
  `exists_mem_colGeSet_ne_and_le_of_mem_rowLtSet`, `eq_of_mem_rowFeasibleSet_of_mem_rowGtSet`,
  `le_of_mem_rowFeasibleSet_of_lt_of_mem_colGtSet`,
  `exists_ne_colGtSet_eq_or_colEqSet_le_of_mem_rowLtSet`.
* Section 2, Definitions 4–6, Lemma 3 (a)–(c), and Corollary 2: `rowUpperVec1`, `rowUpperVec2`,
  `rowUpperBranch`, `rowLowerVec`, `rowLowerVecPair`, `rowFeasibleSet_eq_of_mem_rowGtSet`,
  `rowFeasibleSet_eq_of_mem_rowEqSet`, `rowFeasibleSet_eq_of_mem_rowLtSet`,
  `isGreatest_rowUpperVec1_of_mem_rowGtSet`, `isLeast_rowLowerVec_of_mem_rowGtSet`,
  `isLeast_rowLowerVec_of_mem_rowEqSet`, `maximal_rowUpperVec2_of_mem_rowEqSet`,
  `maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet`,
  `maximal_setOf_rowFeasibleSet_eq_of_mem_rowEqSet`, `minimal_rowLowerVecPair_of_mem_rowLtSet`,
  `minimal_setOf_rowFeasibleSet_eq_of_mem_rowLtSet`, `maximal_rowUpperVec2_of_mem_rowLtSet`,
  `maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet`,
  `maximal_setOf_rowFeasibleSet_eq_of_mem_rowLtSet`.
* Section 2, Definitions 7–9, Remark 1, Lemma 4 (a)–(c), Corollary 3 (a)–(c), Theorems 1–3, and
  Section 3, Definition 10: `groupFeasibleSet1`–`groupFeasibleSet3`, `UpperChoice2`,
  `UpperChoice3`, `LowerChoice3`, `card_upperChoice2`, `card_upperChoice3`, `card_lowerChoice3`,
  `isClosed_cell`, `convex_cell`, `groupFeasibleSet1_eq_Icc`, `groupFeasibleSet2_eq_iUnion`,
  `groupFeasibleSet3_eq_iUnion`, `groupFeasibleSet1_nonempty_iff`–`groupFeasibleSet3_nonempty_iff`,
  `sup_xLower1_xLower2_le_xUpper1`, `feasibleSet_eq_iUnion_Icc`, `feasibleSet_nonempty_iff`,
  `SelectionTriple`, `tripleLowerVec`, `tripleUpperVec`, `IsAdmissibleTriple`,
  `admissibleTripleSet`, `feasibleSet_eq_biUnion_admissibleTripleSet`,
  `feasibleSet_nonempty_iff_admissibleTripleSet_nonempty`.

## Formalization Notes

* In Section 2, Corollary 2 (`arXiv:2309.12185v1`), the text asserts unconditionally that for
  every $i \in I_2$ and every $i \in I_3$, $S(\mathbf{a}_i, b_i)$ has two maximal solutions
  $\overline{X}(i, 1)$ and $\overline{X}(i, 2)$. When $J_i^1 = \varnothing$ and $b_i < 1$,
  $\overline{X}(i, 2) = \mathbf{1} > \overline{X}(i, 1)$, so $\overline{X}(i, 1)$ is strictly
  dominated in $S(\mathbf{a}_i, b_i)$ and is not maximal (and for $J_i^1 = \varnothing, b_i = 1$,
  $\overline{X}(i, 1) = \overline{X}(i, 2) = \mathbf{1}$ coincide). See
  `corollary2_counterexample` and `maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet` /
  `maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet` ($J_i^1 \neq \varnothing$).
-/

public section

namespace Papers.arxiv_2309_12185

/-! ### Novel max-min composition and feasible sets -/

section CompositionAndFeasibleSets

/-- Characterization of maximal elements of a subset in a partial order:
$x \in S \wedge \forall y \in S,\, x \le y \to x = y$. -/
theorem maximal_mem_iff_eq {α : Type*} [PartialOrder α] {S : Set α} {x : α} :
    Maximal (· ∈ S) x ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y → x = y := maximal_mem_iff

/-- Characterization of minimal elements of a subset in a partial order:
$x \in S \wedge \forall y \in S,\, y \le x \to y = x$. -/
theorem minimal_mem_iff_eq {α : Type*} [PartialOrder α] {S : Set α} {x : α} :
    Minimal (· ∈ S) x ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x := by
  rw [minimal_mem_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy hle ↦ (h hy hle).symm⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy hle ↦ (h y hy hle).symm⟩⟩

variable {n : ℕ} [NeZero n]

/-- The $i$-th component $\max_j \min(A_{ij}, x_i, x_j)$ of the novel max-min fuzzy relational
product $\mathbf{A} \otimes \mathbf{x}$. -/
noncomputable def rowMinMax (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ min (A i j) (min (x i) (x j))
theorem rowMinMax_def (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    rowMinMax A x i =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ min (A i j) (min (x i) (x j)) := by rfl
@[simp, grind =]
theorem rowMinMax_le_iff {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {i : Fin n} {c : ℝ} :
    rowMinMax A x i ≤ c ↔ ∀ j, min (A i j) (min (x i) (x j)) ≤ c := by simp [rowMinMax]
@[simp, grind =]
theorem le_rowMinMax_iff {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {i : Fin n} {c : ℝ} :
    c ≤ rowMinMax A x i ↔ ∃ j, c ≤ min (A i j) (min (x i) (x j)) := by simp [rowMinMax]
theorem term_le_rowMinMax (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    min (A i j) (min (x i) (x j)) ≤ rowMinMax A x i := le_rowMinMax_iff.mpr ⟨j, le_rfl⟩
theorem rowMinMax_eq_iff {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {i : Fin n} {c : ℝ} :
    rowMinMax A x i = c ↔ (∀ j, min (A i j) (min (x i) (x j)) ≤ c) ∧
      ∃ j₀, min (A i j₀) (min (x i) (x j₀)) = c := by
  refine ⟨?_, fun ⟨hle, j₀, hj₀⟩ ↦ le_antisymm (rowMinMax_le_iff.mpr hle)
    (hj₀ ▸ term_le_rowMinMax A x i j₀)⟩
  rintro rfl
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n ↦ min (A i j) (min (x i) (x j)))
  exact ⟨fun j ↦ term_le_rowMinMax A x i j, j₀, hj₀.symm⟩

/-- The vector-valued novel max-min fuzzy relational product $\mathbf{A} \otimes \mathbf{x}$. -/
noncomputable def fuzzyMinMaxMul (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ rowMinMax A x i
theorem fuzzyMinMaxMul_def (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    fuzzyMinMaxMul A x = fun i ↦ rowMinMax A x i := by rfl
@[simp, grind =]
theorem fuzzyMinMaxMul_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    fuzzyMinMaxMul A x i = rowMinMax A x i := by rfl

/-- Adding a zero row to $\mathbf{A}$ yields $\max_j \min(0, x_i, x_j) = 0$ identically on
$[0, 1]^n$. -/
theorem rowMinMax_of_row_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {i : Fin n}
    (hA0 : ∀ j, A i j = 0) (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) : rowMinMax A x i = 0 := by
  rw [rowMinMax_eq_iff]
  have hterm : ∀ j, min (A i j) (min (x i) (x j)) = 0 := fun j ↦ by
    rw [hA0 j]; exact min_eq_left (le_min (hx.1 i : 0 ≤ x i) (hx.1 j : 0 ≤ x j))
  exact ⟨fun j ↦ (hterm j).le, 0, hterm 0⟩

/-- The feasible solution set $S(\mathbf{a}_i, b_i) = \{x \in [0, 1]^n \mid a_i \otimes x = b_i\}$
of the $i$-th fuzzy relational equation. -/
def rowFeasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    Set (Fin n → ℝ) := {x ∈ Set.Icc 0 1 | rowMinMax A x i = b i}
theorem rowFeasibleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    rowFeasibleSet A b i = {x ∈ Set.Icc 0 1 | rowMinMax A x i = b i} := by rfl
@[simp, grind =]
theorem mem_rowFeasibleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} {i : Fin n} :
    x ∈ rowFeasibleSet A b i ↔ x ∈ Set.Icc 0 1 ∧ rowMinMax A x i = b i := by rfl
theorem rowFeasibleSet_subset_Icc (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    rowFeasibleSet A b i ⊆ Set.Icc 0 1 := fun _ hx ↦ (mem_rowFeasibleSet_iff.mp hx).1

/-- A zero-coefficient row with zero right-hand side imposes no constraint beyond $x \in [0, 1]^n$.
-/
theorem rowFeasibleSet_of_row_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i : Fin n}
    (hA0 : ∀ j, A i j = 0) (hb0 : b i = 0) : rowFeasibleSet A b i = Set.Icc 0 1 := by
  ext x; simp only [mem_rowFeasibleSet_iff, hb0, and_iff_left_iff_imp]
  exact rowMinMax_of_row_eq_zero hA0

/-- The total feasible solution set
$S(\mathbf{A}, \mathbf{b}) = \{x \in [0, 1]^n \mid \mathbf{A} \otimes \mathbf{x} = \mathbf{b}\}$. -/
def feasibleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | fuzzyMinMaxMul A x = b}
theorem feasibleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    feasibleSet A b = {x ∈ Set.Icc 0 1 | fuzzyMinMaxMul A x = b} := by rfl
@[simp, grind =]
theorem mem_feasibleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} :
    x ∈ feasibleSet A b ↔ x ∈ Set.Icc 0 1 ∧ fuzzyMinMaxMul A x = b := by rfl
theorem feasibleSet_subset_Icc (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    feasibleSet A b ⊆ Set.Icc 0 1 := fun _ hx ↦ (mem_feasibleSet_iff.mp hx).1
theorem feasibleSet_eq_iInter (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    feasibleSet A b = ⋂ i : Fin n, rowFeasibleSet A b i := by
  ext x; simp only [mem_feasibleSet_iff, funext_iff, fuzzyMinMaxMul_apply, Set.mem_iInter,
    mem_rowFeasibleSet_iff]
  exact ⟨fun ⟨hx, heq⟩ i ↦ ⟨hx, heq i⟩, fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩⟩
theorem mem_feasibleSet_iff_forall_rowFeasibleSet {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} :
    x ∈ feasibleSet A b ↔ ∀ i, x ∈ rowFeasibleSet A b i := by
  rw [feasibleSet_eq_iInter, Set.mem_iInter]

/-- Padding an $m \times n$ max-min system ($m \le n$) with $n - m$ zero rows and zero right-hand
sides preserves the feasible set on $[0, 1]^n$. -/
theorem padRows_feasibleSet_eq {m : ℕ} (hmn : m ≤ n) (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (b₀ : Fin m → ℝ) :
    feasibleSet
      (Matrix.of fun (i j : Fin n) ↦ if hi : i.1 < m then A₀ ⟨i.1, hi⟩ j else 0)
      (fun i : Fin n ↦ if hi : i.1 < m then b₀ ⟨i.1, hi⟩ else 0) =
    {x ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∀ i : Fin m,
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        min (A₀ i j) (min (x ⟨i.1, i.2.trans_le hmn⟩) (x j))) = b₀ i} := by
  ext x; simp only [mem_feasibleSet_iff_forall_rowFeasibleSet, Set.mem_ofPred_eq]
  constructor
  · intro hx; refine ⟨(mem_rowFeasibleSet_iff.mp (hx 0)).1, fun i ↦ ?_⟩
    let i' : Fin n := ⟨i.1, i.2.trans_le hmn⟩
    have hi' := (mem_rowFeasibleSet_iff.mp (hx i')).2
    simp only [rowMinMax_def, Matrix.of_apply, i', i.2, dite_true] at hi'; exact hi'
  · rintro ⟨hxIcc, hrows⟩ i
    by_cases hi : i.1 < m
    · exact mem_rowFeasibleSet_iff.mpr ⟨hxIcc, by simpa [rowMinMax_def, hi] using hrows ⟨i.1, hi⟩⟩
    · have hrow0 : rowFeasibleSet
          (Matrix.of fun (r c : Fin n) ↦ if hr : r.1 < m then A₀ ⟨r.1, hr⟩ c else 0)
          (fun r : Fin n ↦ if hr : r.1 < m then b₀ ⟨r.1, hr⟩ else 0) i = Set.Icc 0 1 :=
        rowFeasibleSet_of_row_eq_zero (fun j ↦ by simp [hi]) (by simp [hi])
      rwa [hrow0]

/-- Necessary and sufficient componentwise characterization of $x \in S(\mathbf{a}_i, b_i)$. -/
theorem mem_rowFeasibleSet_iff_le_and_exists {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ}
    {i : Fin n} :
    x ∈ rowFeasibleSet A b i ↔ x ∈ Set.Icc 0 1 ∧ (∀ j, min (A i j) (min (x i) (x j)) ≤ b i) ∧
      (∃ j₀, min (A i j₀) (min (x i) (x j₀)) = b i) := by
  rw [mem_rowFeasibleSet_iff, rowMinMax_eq_iff]

/-- When $\mathbf{b} = \mathbf{0}$, feasibility reduces to $x \in [0, 1]^n$ and
$\min(A_{ij}, x_i, x_j) = 0$ for all $i, j$. -/
theorem mem_feasibleSet_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : Fin n → ℝ} :
    x ∈ feasibleSet A 0 ↔ x ∈ Set.Icc 0 1 ∧ ∀ i j, min (A i j) (min (x i) (x j)) = 0 := by
  rw [mem_feasibleSet_iff_forall_rowFeasibleSet]
  refine ⟨fun hx ↦ ?_, fun ⟨hxIcc, hzero⟩ i ↦
    mem_rowFeasibleSet_iff_le_and_exists.mpr ⟨hxIcc, fun j ↦ (hzero i j).le, 0, hzero i 0⟩⟩
  have hxIcc := (mem_rowFeasibleSet_iff.mp (hx 0)).1
  exact ⟨hxIcc, fun i j ↦ le_antisymm ((mem_rowFeasibleSet_iff_le_and_exists.mp (hx i)).2.1 j)
    (le_min (hA i j) (le_min (hxIcc.1 i) (hxIcc.1 j)))⟩

end CompositionAndFeasibleSets

/-! ### Column and row index sets -/

section IndexSets

variable {n : ℕ}

/-- The strict upper column index set $J_i^1 = \{j \mid A_{ij} > b_i\}$. -/
def colGtSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : Set (Fin n) :=
  {j | b i < A i j}
/-- The equality column index set $J_i^2 = \{j \mid A_{ij} = b_i\}$. -/
def colEqSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : Set (Fin n) :=
  {j | A i j = b i}
/-- The weak upper column index set $J_i = \{j \mid A_{ij} \ge b_i\}$. -/
def colGeSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) : Set (Fin n) :=
  {j | b i ≤ A i j}
/-- Row index set $I_1 = \{i \mid A_{ii} > b_i\}$. -/
def rowGtSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n) := {i | b i < A i i}
/-- Row index set $I_2 = \{i \mid A_{ii} = b_i\}$. -/
def rowEqSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n) := {i | A i i = b i}
/-- Row index set $I_3 = \{i \mid A_{ii} < b_i\}$. -/
def rowLtSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n) := {i | A i i < b i}

section IndexSetExplicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
theorem colGtSet_def (i : Fin n) : colGtSet A b i = {j | b i < A i j} := by rfl
theorem colEqSet_def (i : Fin n) : colEqSet A b i = {j | A i j = b i} := by rfl
theorem colGeSet_def (i : Fin n) : colGeSet A b i = {j | b i ≤ A i j} := by rfl
theorem rowGtSet_def : rowGtSet A b = {i | b i < A i i} := by rfl
theorem rowEqSet_def : rowEqSet A b = {i | A i i = b i} := by rfl
theorem rowLtSet_def : rowLtSet A b = {i | A i i < b i} := by rfl
end IndexSetExplicit

section IndexSetImplicit
variable {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i j : Fin n}
@[simp, grind =] theorem mem_colGtSet_iff : j ∈ colGtSet A b i ↔ b i < A i j := by rfl
@[simp, grind =] theorem mem_colEqSet_iff : j ∈ colEqSet A b i ↔ A i j = b i := by rfl
@[simp, grind =] theorem mem_colGeSet_iff : j ∈ colGeSet A b i ↔ b i ≤ A i j := by rfl
@[simp, grind =] theorem mem_rowGtSet_iff : i ∈ rowGtSet A b ↔ b i < A i i := by rfl
@[simp, grind =] theorem mem_rowEqSet_iff : i ∈ rowEqSet A b ↔ A i i = b i := by rfl
@[simp, grind =] theorem mem_rowLtSet_iff : i ∈ rowLtSet A b ↔ A i i < b i := by rfl
theorem ne_of_mem_rowLtSet_of_mem_colGeSet (hi : i ∈ rowLtSet A b) (hj : j ∈ colGeSet A b i) :
    j ≠ i := by
  rintro rfl; exact ((mem_rowLtSet_iff.mp hi).trans_le (mem_colGeSet_iff.mp hj)).false
end IndexSetImplicit

section IndexSetRelations
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
theorem colGeSet_eq_union (i : Fin n) : colGeSet A b i = colGtSet A b i ∪ colEqSet A b i := by
  ext j; simp [le_iff_lt_or_eq, eq_comm]
theorem colGtSet_subset_colGeSet (i : Fin n) : colGtSet A b i ⊆ colGeSet A b i :=
  fun _ hj ↦ mem_colGeSet_iff.mpr (mem_colGtSet_iff.mp hj).le
theorem colEqSet_subset_colGeSet (i : Fin n) : colEqSet A b i ⊆ colGeSet A b i :=
  fun _ hj ↦ mem_colGeSet_iff.mpr (mem_colEqSet_iff.mp hj).symm.le
theorem disjoint_colGtSet_colEqSet (i : Fin n) : Disjoint (colGtSet A b i) (colEqSet A b i) :=
  Set.disjoint_left.mpr fun _ hgt heq ↦ (mem_colGtSet_iff.mp hgt).ne' (mem_colEqSet_iff.mp heq)
theorem disjoint_rowGtSet_rowEqSet : Disjoint (rowGtSet A b) (rowEqSet A b) :=
  Set.disjoint_left.mpr fun _ hgt heq ↦ (mem_rowGtSet_iff.mp hgt).ne' (mem_rowEqSet_iff.mp heq)
theorem disjoint_rowGtSet_rowLtSet : Disjoint (rowGtSet A b) (rowLtSet A b) :=
  Set.disjoint_left.mpr fun _ hgt hlt ↦
    ((mem_rowGtSet_iff.mp hgt).trans (mem_rowLtSet_iff.mp hlt)).false
theorem disjoint_rowEqSet_rowLtSet : Disjoint (rowEqSet A b) (rowLtSet A b) :=
  Set.disjoint_left.mpr fun _ heq hlt ↦ (mem_rowLtSet_iff.mp hlt).ne (mem_rowEqSet_iff.mp heq)
theorem rowGtSet_union_rowEqSet_union_rowLtSet :
    rowGtSet A b ∪ rowEqSet A b ∪ rowLtSet A b = Set.univ := by
  ext i; simp only [Set.mem_union, mem_rowGtSet_iff, mem_rowEqSet_iff, mem_rowLtSet_iff,
    Set.mem_univ, iff_true]
  rcases lt_trichotomy (A i i) (b i) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl (Or.inr heq)
  · exact Or.inl (Or.inl hgt)
end IndexSetRelations

end IndexSets

/-! ### Necessary column condition and coordinate properties of row solutions -/

section RowProperties
variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ} {i j : Fin n}
/-- If the $i$-th equation is feasible, then $J_i \neq \varnothing$. -/
theorem colGeSet_nonempty_of_rowFeasibleSet_nonempty (hne : (rowFeasibleSet A b i).Nonempty) :
    (colGeSet A b i).Nonempty := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨-, -, j₀, hj₀⟩ := mem_rowFeasibleSet_iff_le_and_exists.mp hx
  exact ⟨j₀, mem_colGeSet_iff.mpr (hj₀ ▸ min_le_left _ _)⟩
/-- Necessary global feasibility condition: if $S(\mathbf{A}, \mathbf{b}) \neq \varnothing$, then
$J_i \neq \varnothing$ for every row $i$. -/
theorem colGeSet_nonempty_of_feasibleSet_nonempty (hne : (feasibleSet A b).Nonempty) (i : Fin n) :
    (colGeSet A b i).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact colGeSet_nonempty_of_rowFeasibleSet_nonempty
    ⟨x, (mem_feasibleSet_iff_forall_rowFeasibleSet.mp hx) i⟩
/-- Every solution of the $i$-th equation satisfies $x_i \ge b_i$. -/
theorem le_of_mem_rowFeasibleSet (hx : x ∈ rowFeasibleSet A b i) : b i ≤ x i := by
  obtain ⟨-, -, j₀, hj₀⟩ := mem_rowFeasibleSet_iff_le_and_exists.mp hx
  exact hj₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
/-- Every coordinate of a solution of the $i$-th equation belongs to $[0, 1]$. -/
theorem apply_mem_Icc_of_mem_rowFeasibleSet (hx : x ∈ rowFeasibleSet A b i) (j : Fin n) :
    x j ∈ Set.Icc 0 1 :=
  ⟨(mem_rowFeasibleSet_iff.mp hx).1.1 j, (mem_rowFeasibleSet_iff.mp hx).1.2 j⟩
/-- When $i \in I_1 \cup I_2$ and $x_i = b_i$, any vector $x \in [0, 1]^n$ satisfies the $i$-th
equation. -/
theorem mem_rowFeasibleSet_of_mem_rowGtSet_union_rowEqSet (hi : i ∈ rowGtSet A b ∪ rowEqSet A b)
    (hx : x ∈ Set.Icc 0 1) (hxi : x i = b i) : x ∈ rowFeasibleSet A b i := by
  have hii : b i ≤ A i i :=
    hi.elim (fun hgt ↦ (mem_rowGtSet_iff.mp hgt).le) (fun heq ↦ (mem_rowEqSet_iff.mp heq).symm.le)
  rw [mem_rowFeasibleSet_iff_le_and_exists]
  exact ⟨hx, fun j ↦ by rw [hxi]; exact (min_le_right _ _).trans (min_le_left _ _),
    i, by rw [hxi, min_self, min_eq_right hii]⟩
/-- When $i \in I_1 \cup I_2$, $b_i \in [0, 1]$, and $x_i = b_i$, the $i$-th equation holds if and
only if all off-diagonal coordinates $x_j$ ($j \neq i$) belong to $[0, 1]$. -/
theorem mem_rowFeasibleSet_iff_forall_ne_mem_Icc (hi : i ∈ rowGtSet A b ∪ rowEqSet A b)
    (hb : b i ∈ Set.Icc 0 1) (hxi : x i = b i) :
    x ∈ rowFeasibleSet A b i ↔ ∀ j ≠ i, x j ∈ Set.Icc 0 1 := by
  refine ⟨fun hx j _ ↦ apply_mem_Icc_of_mem_rowFeasibleSet hx j, fun hj ↦ ?_⟩
  refine mem_rowFeasibleSet_of_mem_rowGtSet_union_rowEqSet hi ⟨fun j ↦ ?_, fun j ↦ ?_⟩ hxi
  · by_cases hji : j = i
    · simpa [hji, hxi] using hb.1
    · exact (hj j hji).1
  · by_cases hji : j = i
    · simpa [hji, hxi] using hb.2
    · exact (hj j hji).2
/-- Every solution of the $i$-th equation admits $j_0 \in J_i$ with $x_{j_0} \ge b_i$. -/
theorem exists_mem_colGeSet_and_le_of_mem_rowFeasibleSet (hx : x ∈ rowFeasibleSet A b i) :
    ∃ j₀ ∈ colGeSet A b i, b i ≤ x j₀ := by
  obtain ⟨-, -, j₀, hj₀⟩ := mem_rowFeasibleSet_iff_le_and_exists.mp hx
  exact ⟨j₀, mem_colGeSet_iff.mpr (hj₀ ▸ min_le_left _ _),
    hj₀ ▸ (min_le_right _ _).trans (min_le_right _ _)⟩
/-- If $x \in S(\mathbf{a}_i, b_i)$ and $i \in I_3$, there exists $j_0 \in J_i$ ($j_0 \neq i$) such
that $x_{j_0} \ge b_i$. -/
theorem exists_mem_colGeSet_ne_and_le_of_mem_rowLtSet (hx : x ∈ rowFeasibleSet A b i)
    (hi : i ∈ rowLtSet A b) : ∃ j₀ ∈ colGeSet A b i, j₀ ≠ i ∧ b i ≤ x j₀ := by
  obtain ⟨j₀, hj₀, hle⟩ := exists_mem_colGeSet_and_le_of_mem_rowFeasibleSet hx
  exact ⟨j₀, hj₀, ne_of_mem_rowLtSet_of_mem_colGeSet hi hj₀, hle⟩
/-- For $i \in I_3$ and $x \in [0, 1]^n$ with $x_i = b_i$, membership in $S(\mathbf{a}_i, b_i)$ is
equivalent to the existence of $j_0 \in J_i$ ($j_0 \neq i$) with $x_{j_0} \ge b_i$. -/
theorem mem_rowFeasibleSet_iff_exists_colGeSet_le_of_mem_rowLtSet (hi : i ∈ rowLtSet A b)
    (hxIcc : x ∈ Set.Icc 0 1) (hxi : x i = b i) :
    x ∈ rowFeasibleSet A b i ↔ ∃ j₀ ∈ colGeSet A b i, j₀ ≠ i ∧ b i ≤ x j₀ := by
  refine ⟨fun hx ↦ exists_mem_colGeSet_ne_and_le_of_mem_rowLtSet hx hi, fun ⟨j₀, hj₀, _, hle⟩ ↦ ?_⟩
  rw [mem_rowFeasibleSet_iff_le_and_exists]
  exact ⟨hxIcc, fun j ↦ by rw [hxi]; exact (min_le_right _ _).trans (min_le_left _ _),
    j₀, by rw [hxi, min_eq_left hle, min_eq_right (mem_colGeSet_iff.mp hj₀)]⟩
/-- If $x \in S(\mathbf{a}_i, b_i)$ and $i \in I_1$, then $x_i = b_i$. -/
theorem eq_of_mem_rowFeasibleSet_of_mem_rowGtSet (hx : x ∈ rowFeasibleSet A b i)
    (hi : i ∈ rowGtSet A b) : x i = b i := by
  have hge : b i ≤ x i := le_of_mem_rowFeasibleSet hx
  have hdiag : min (A i i) (min (x i) (x i)) ≤ b i :=
    (mem_rowFeasibleSet_iff_le_and_exists.mp hx).2.1 i
  rw [min_self] at hdiag; by_contra hne
  exact (lt_min (mem_rowGtSet_iff.mp hi) (lt_of_le_of_ne hge (Ne.symm hne))).not_ge hdiag
/-- If $x \in S(\mathbf{a}_i, b_i)$ satisfies $x_i > b_i$, then $i \in I_2 \cup I_3$. -/
theorem mem_rowEqSet_union_rowLtSet_of_mem_rowFeasibleSet_of_lt (hx : x ∈ rowFeasibleSet A b i)
    (hxi : b i < x i) : i ∈ rowEqSet A b ∪ rowLtSet A b := by
  rcases lt_trichotomy (A i i) (b i) with hlt | heq | hgt
  · exact Or.inr (mem_rowLtSet_iff.mpr hlt)
  · exact Or.inl (mem_rowEqSet_iff.mpr heq)
  · exact absurd (eq_of_mem_rowFeasibleSet_of_mem_rowGtSet hx (mem_rowGtSet_iff.mpr hgt)) hxi.ne'
/-- If $x \in S(\mathbf{a}_i, b_i)$ and $x_i > b_i$, then $x_j \le b_i$ for every $j \in J_i^1$. -/
theorem le_of_mem_rowFeasibleSet_of_lt_of_mem_colGtSet (hx : x ∈ rowFeasibleSet A b i)
    (hxi : b i < x i) (hj : j ∈ colGtSet A b i) : x j ≤ b i := by
  have hle := (mem_rowFeasibleSet_iff_le_and_exists.mp hx).2.1 j; by_contra hnot
  exact (lt_min (mem_colGtSet_iff.mp hj) (lt_min hxi (lt_of_not_ge hnot))).not_ge hle
/-- If $x \in S(\mathbf{a}_i, b_i)$ and $x_i > b_i$, there exists $j_0 \in J_i$ such that either
$j_0 \in J_i^1$ and $x_{j_0} = b_i$, or $j_0 \in J_i^2$ and $x_{j_0} \ge b_i$. -/
theorem exists_colGtSet_eq_or_colEqSet_le_of_lt (hx : x ∈ rowFeasibleSet A b i) (hxi : b i < x i) :
    ∃ j₀ ∈ colGeSet A b i,
      (j₀ ∈ colGtSet A b i ∧ x j₀ = b i) ∨ (j₀ ∈ colEqSet A b i ∧ b i ≤ x j₀) := by
  obtain ⟨j₀, hj₀, hle⟩ := exists_mem_colGeSet_and_le_of_mem_rowFeasibleSet hx
  exact ⟨j₀, hj₀, (colGeSet_eq_union A b i ▸ hj₀).elim
    (fun hgt ↦ Or.inl ⟨hgt, le_antisymm
      (le_of_mem_rowFeasibleSet_of_lt_of_mem_colGtSet hx hxi hgt) hle⟩)
    (fun heq ↦ Or.inr ⟨heq, hle⟩)⟩
/-- If $x \in S(\mathbf{a}_i, b_i)$, $i \in I_3$, and $x_i > b_i$, there exists $j_0 \in J_i$
($j_0 \neq i$) such that either $j_0 \in J_i^1$ and $x_{j_0} = b_i$, or $j_0 \in J_i^2$ and
$x_{j_0} \ge b_i$. -/
theorem exists_ne_colGtSet_eq_or_colEqSet_le_of_mem_rowLtSet (hx : x ∈ rowFeasibleSet A b i)
    (hi : i ∈ rowLtSet A b) (hxi : b i < x i) :
    ∃ j₀ ∈ colGeSet A b i, j₀ ≠ i ∧
      ((j₀ ∈ colGtSet A b i ∧ x j₀ = b i) ∨ (j₀ ∈ colEqSet A b i ∧ b i ≤ x j₀)) := by
  obtain ⟨j₀, hj₀, hor⟩ := exists_colGtSet_eq_or_colEqSet_le_of_lt hx hxi
  exact ⟨j₀, hj₀, ne_of_mem_rowLtSet_of_mem_colGeSet hi hj₀, hor⟩
end RowProperties

/-! ### Row extreme vectors and single-row box decomposition -/

section RowExtremeVectors
variable {n : ℕ}

/-- Type-1 row upper bound vector $\overline{X}(i) = \overline{X}(i, 1)$, equal to $b_i$ at
coordinate $i$ and $1$ elsewhere. -/
def rowUpperVec1 (b : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := fun j ↦ if j = i then b i else 1
/-- Type-2 row upper bound vector $\overline{X}(i, 2)$, equal to $b_i$ when $A_{ij} > b_i$ and $1$
when $A_{ij} \le b_i$. -/
noncomputable def rowUpperVec2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    Fin n → ℝ := fun j ↦ @ite ℝ (b i < A i j) (Classical.propDecidable _) (b i) 1
/-- Indexed row upper bound branch: `t = 0` selects $\overline{X}(i, 1)$ and `t = 1` selects
$\overline{X}(i, 2)$. -/
noncomputable def rowUpperBranch (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n)
    (t : Fin 2) : Fin n → ℝ := if t = 0 then rowUpperVec1 b i else rowUpperVec2 A b i
/-- Single-coordinate row lower bound vector $\underline{X}(i)$, equal to $b_i$ at coordinate $i$
and $0$ elsewhere. -/
def rowLowerVec (b : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := fun j ↦ if j = i then b i else 0
/-- Two-coordinate row lower bound vector $\underline{X}(i, j)$, equal to $b_i$ at coordinates $i$
and $j$, and $0$ elsewhere. -/
def rowLowerVecPair (b : Fin n → ℝ) (i j : Fin n) : Fin n → ℝ :=
  fun k ↦ if k = i ∨ k = j then b i else 0

theorem rowUpperVec1_def (b : Fin n → ℝ) (i : Fin n) :
    rowUpperVec1 b i = fun j ↦ if j = i then b i else 1 := by rfl
@[simp, grind =] theorem rowUpperVec1_apply (b : Fin n → ℝ) (i j : Fin n) :
    rowUpperVec1 b i j = if j = i then b i else 1 := by rfl
theorem rowUpperVec1_self (b : Fin n → ℝ) (i : Fin n) : rowUpperVec1 b i i = b i := by simp
theorem rowUpperVec1_of_ne (b : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) :
    rowUpperVec1 b i j = 1 := by simp [h]
theorem rowUpperVec2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    rowUpperVec2 A b i =
      fun j ↦ @ite ℝ (b i < A i j) (Classical.propDecidable _) (b i) 1 := by rfl
@[simp, grind =]
theorem rowUpperVec2_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i j : Fin n) :
    rowUpperVec2 A b i j = @ite ℝ (b i < A i j) (Classical.propDecidable _) (b i) 1 := by rfl
theorem rowUpperVec2_eq_of_gt {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i j : Fin n}
    (h : b i < A i j) : rowUpperVec2 A b i j = b i := by simp [h]
theorem rowUpperVec2_eq_one_of_le {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i j : Fin n}
    (h : A i j ≤ b i) : rowUpperVec2 A b i j = 1 := by simp [not_lt.mpr h]
theorem rowUpperBranch_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n)
    (t : Fin 2) :
    rowUpperBranch A b i t = if t = 0 then rowUpperVec1 b i else rowUpperVec2 A b i := by rfl
@[simp, grind =]
theorem rowUpperBranch_zero (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    rowUpperBranch A b i 0 = rowUpperVec1 b i := by rfl
@[simp, grind =]
theorem rowUpperBranch_one (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    rowUpperBranch A b i 1 = rowUpperVec2 A b i := by simp [rowUpperBranch]
theorem rowLowerVec_def (b : Fin n → ℝ) (i : Fin n) :
    rowLowerVec b i = fun j ↦ if j = i then b i else 0 := by rfl
@[simp, grind =] theorem rowLowerVec_apply (b : Fin n → ℝ) (i j : Fin n) :
    rowLowerVec b i j = if j = i then b i else 0 := by rfl
theorem rowLowerVec_self (b : Fin n → ℝ) (i : Fin n) : rowLowerVec b i i = b i := by simp
theorem rowLowerVec_of_ne (b : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) :
    rowLowerVec b i j = 0 := by simp [h]
theorem rowLowerVecPair_def (b : Fin n → ℝ) (i j : Fin n) :
    rowLowerVecPair b i j = fun k ↦ if k = i ∨ k = j then b i else 0 := by rfl
@[simp, grind =] theorem rowLowerVecPair_apply (b : Fin n → ℝ) (i j k : Fin n) :
    rowLowerVecPair b i j k = if k = i ∨ k = j then b i else 0 := by rfl
theorem rowLowerVecPair_left (b : Fin n → ℝ) (i j : Fin n) :
    rowLowerVecPair b i j i = b i := by simp
theorem rowLowerVecPair_right (b : Fin n → ℝ) (i j : Fin n) :
    rowLowerVecPair b i j j = b i := by simp
theorem rowLowerVecPair_of_ne (b : Fin n → ℝ) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    rowLowerVecPair b i j k = 0 := by simp [hki, hkj]

theorem rowLowerVec_mem_Icc {b : Fin n → ℝ} {i : Fin n} (hb : b i ∈ Set.Icc 0 1) :
    rowLowerVec b i ∈ Set.Icc 0 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases h : j = i <;> simp [h, hb.1, hb.2]
theorem rowUpperVec1_mem_Icc {b : Fin n → ℝ} {i : Fin n} (hb : b i ∈ Set.Icc 0 1) :
    rowUpperVec1 b i ∈ Set.Icc 0 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases h : j = i <;> simp [h, hb.1, hb.2]
theorem rowUpperVec2_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} {i : Fin n}
    (hb : b i ∈ Set.Icc 0 1) : rowUpperVec2 A b i ∈ Set.Icc 0 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases h : b i < A i j <;> simp [h, hb.1, hb.2]
theorem rowUpperBranch_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} {i : Fin n}
    (hb : b i ∈ Set.Icc 0 1) (t : Fin 2) : rowUpperBranch A b i t ∈ Set.Icc 0 1 := by
  fin_cases t
  · exact rowUpperVec1_mem_Icc hb
  · exact rowUpperVec2_mem_Icc A hb
theorem rowLowerVecPair_mem_Icc {b : Fin n → ℝ} {i : Fin n} (hb : b i ∈ Set.Icc 0 1) (j : Fin n) :
    rowLowerVecPair b i j ∈ Set.Icc 0 1 := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases h : k = i ∨ k = j <;> simp [h, hb.1, hb.2]
theorem rowLowerVec_le_rowUpperVec1 (b : Fin n → ℝ) (i : Fin n) :
    rowLowerVec b i ≤ rowUpperVec1 b i := fun j ↦ by by_cases h : j = i <;> simp [h]
theorem rowLowerVec_le_rowUpperVec2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i : Fin n}
    (hi : A i i ≤ b i) (hb : b i ∈ Set.Icc 0 1) : rowLowerVec b i ≤ rowUpperVec2 A b i := by
  intro j; by_cases hji : j = i
  · subst hji; simp [not_lt.mpr hi, hb.2]
  · by_cases hgt : b i < A i j <;> simp [hji, hgt, hb.1]
end RowExtremeVectors

section SingleRowDecomposition
variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {i j : Fin n}

/-- For $i \in I_1$ and $b_i \in [0, 1]$, the $i$-th feasible set is the single box
$[\underline{X}(i), \overline{X}(i)]$. -/
theorem rowFeasibleSet_eq_of_mem_rowGtSet (hi : i ∈ rowGtSet A b) (hb : b i ∈ Set.Icc 0 1) :
    rowFeasibleSet A b i = Set.Icc (rowLowerVec b i) (rowUpperVec1 b i) := by
  ext x; constructor
  · intro hx; have hxIcc := (mem_rowFeasibleSet_iff.mp hx).1
    have hxi : x i = b i := eq_of_mem_rowFeasibleSet_of_mem_rowGtSet hx hi
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hki : k = i
    · simp [hki, hxi]
    · simpa [hki] using hxIcc.1 k
    · simp [hki, hxi]
    · simpa [hki] using hxIcc.2 k
  · rintro ⟨hlow, hupp⟩
    exact mem_rowFeasibleSet_of_mem_rowGtSet_union_rowEqSet (Or.inl hi)
      ⟨(rowLowerVec_mem_Icc hb).1.trans hlow, hupp.trans (rowUpperVec1_mem_Icc hb).2⟩
      (le_antisymm (by simpa using hupp i) (by simpa using hlow i))

/-- For $i \in I_2$ and $b_i \in [0, 1]$, the $i$-th feasible set is the union of the two boxes
$[\underline{X}(i), \overline{X}(i, 1)] \cup [\underline{X}(i), \overline{X}(i, 2)]$. -/
theorem rowFeasibleSet_eq_of_mem_rowEqSet (hi : i ∈ rowEqSet A b) (hb : b i ∈ Set.Icc 0 1) :
    rowFeasibleSet A b i =
      Set.Icc (rowLowerVec b i) (rowUpperVec1 b i) ∪
        Set.Icc (rowLowerVec b i) (rowUpperVec2 A b i) := by
  ext x; constructor
  · intro hx; have hxIcc := (mem_rowFeasibleSet_iff.mp hx).1
    have hge : b i ≤ x i := le_of_mem_rowFeasibleSet hx
    have hlow : rowLowerVec b i ≤ x := fun k ↦ by
      by_cases hki : k = i
      · simpa [hki] using hge
      · simpa [hki] using hxIcc.1 k
    rcases eq_or_lt_of_le hge with hxi | hlt
    · refine Or.inl ⟨hlow, fun k ↦ ?_⟩
      by_cases hki : k = i
      · simp [hki, hxi.symm]
      · simpa [hki] using hxIcc.2 k
    · refine Or.inr ⟨hlow, fun k ↦ ?_⟩
      by_cases hgt : b i < A i k
      · simpa [hgt] using
          le_of_mem_rowFeasibleSet_of_lt_of_mem_colGtSet hx hlt (mem_colGtSet_iff.mpr hgt)
      · simpa [hgt] using hxIcc.2 k
  · rintro (⟨hlow, hupp⟩ | ⟨hlow, hupp⟩)
    · exact mem_rowFeasibleSet_of_mem_rowGtSet_union_rowEqSet (Or.inr hi)
        ⟨(rowLowerVec_mem_Icc hb).1.trans hlow, hupp.trans (rowUpperVec1_mem_Icc hb).2⟩
        (le_antisymm (by simpa using hupp i) (by simpa using hlow i))
    · have hxi : b i ≤ x i := by simpa using hlow i
      rw [mem_rowFeasibleSet_iff_le_and_exists]
      refine ⟨⟨(rowLowerVec_mem_Icc hb).1.trans hlow, hupp.trans (rowUpperVec2_mem_Icc A hb).2⟩,
        fun k ↦ ?_, i, by rw [min_self, mem_rowEqSet_iff.mp hi, min_eq_left hxi]⟩
      by_cases hgt : b i < A i k
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simpa [hgt] using hupp k))
      · exact (min_le_left _ _).trans (not_lt.mp hgt)

/-- For $i \in I_3$ and $b_i \in [0, 1]$, the $i$-th feasible set decomposes as
$\bigl(\bigcup_{j \in J_i} [\underline{X}(i, j), \overline{X}(i, 1)]\bigr) \cup
\bigl(\bigcup_{j \in J_i} [\underline{X}(i, j), \overline{X}(i, 2)]\bigr)$. -/
theorem rowFeasibleSet_eq_of_mem_rowLtSet (hi : i ∈ rowLtSet A b) (hb : b i ∈ Set.Icc 0 1) :
    rowFeasibleSet A b i =
      (⋃ j ∈ colGeSet A b i, Set.Icc (rowLowerVecPair b i j) (rowUpperVec1 b i)) ∪
        (⋃ j ∈ colGeSet A b i, Set.Icc (rowLowerVecPair b i j) (rowUpperVec2 A b i)) := by
  ext x; constructor
  · intro hx; have hxIcc := (mem_rowFeasibleSet_iff.mp hx).1
    have hge : b i ≤ x i := le_of_mem_rowFeasibleSet hx
    have hpair : ∀ {j₀ : Fin n}, b i ≤ x j₀ → rowLowerVecPair b i j₀ ≤ x := fun {j₀} hxj₀ k ↦ by
      by_cases hk : k = i ∨ k = j₀
      · rcases hk with rfl | rfl <;> simp [hge, hxj₀]
      · simpa [hk] using hxIcc.1 k
    rcases eq_or_lt_of_le hge with hxi | hlt
    · obtain ⟨j₀, hj₀, -, hxj₀⟩ := exists_mem_colGeSet_ne_and_le_of_mem_rowLtSet hx hi
      refine Or.inl (Set.mem_biUnion hj₀ ⟨hpair hxj₀, fun k ↦ ?_⟩)
      by_cases hki : k = i
      · simp [hki, hxi.symm]
      · simpa [hki] using hxIcc.2 k
    · obtain ⟨j₀, hj₀, -, hor⟩ := exists_ne_colGtSet_eq_or_colEqSet_le_of_mem_rowLtSet hx hi hlt
      refine Or.inr (Set.mem_biUnion hj₀ ⟨hpair (hor.elim (fun h ↦ h.2.symm.le) And.right),
        fun k ↦ ?_⟩)
      by_cases hgt : b i < A i k
      · simpa [hgt] using
          le_of_mem_rowFeasibleSet_of_lt_of_mem_colGtSet hx hlt (mem_colGtSet_iff.mpr hgt)
      · simpa [hgt] using hxIcc.2 k
  · rintro (hx1 | hx2)
    · obtain ⟨j₀, hj₀, hlow, hupp⟩ := Set.mem_iUnion₂.mp hx1
      have hxi : x i = b i := le_antisymm (by simpa using hupp i) (by simpa using hlow i)
      have hxj₀ : b i ≤ x j₀ := by simpa using hlow j₀
      rw [mem_rowFeasibleSet_iff_le_and_exists]
      exact ⟨⟨(rowLowerVecPair_mem_Icc hb j₀).1.trans hlow, hupp.trans (rowUpperVec1_mem_Icc hb).2⟩,
        fun k ↦ by rw [hxi]; exact (min_le_right _ _).trans (min_le_left _ _),
        j₀, by rw [hxi, min_eq_left hxj₀, min_eq_right (mem_colGeSet_iff.mp hj₀)]⟩
    · obtain ⟨j₀, hj₀, hlow, hupp⟩ := Set.mem_iUnion₂.mp hx2
      have hxi : b i ≤ x i := by simpa using hlow i
      have hxj₀ : b i ≤ x j₀ := by simpa using hlow j₀
      rw [mem_rowFeasibleSet_iff_le_and_exists]
      refine ⟨⟨(rowLowerVecPair_mem_Icc hb j₀).1.trans hlow,
        hupp.trans (rowUpperVec2_mem_Icc A hb).2⟩, fun k ↦ ?_, j₀, ?_⟩
      · by_cases hgt : b i < A i k
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simpa [hgt] using hupp k))
        · exact (min_le_left _ _).trans (not_lt.mp hgt)
      · rcases (colGeSet_eq_union A b i ▸ hj₀) with hgt | heq
        · have hgt' : b i < A i j₀ := mem_colGtSet_iff.mp hgt
          rw [le_antisymm (by simpa [hgt'] using hupp j₀) hxj₀, min_eq_right hxi,
            min_eq_right hgt'.le]
        · rw [mem_colEqSet_iff.mp heq, min_eq_left (le_min hxi hxj₀)]

/-- For $i \in I_1$ with $b_i \in [0, 1]$, $\overline{X}(i)$ is the maximum solution of
$S(\mathbf{a}_i, b_i)$. -/
theorem isGreatest_rowUpperVec1_of_mem_rowGtSet (hi : i ∈ rowGtSet A b) (hb : b i ∈ Set.Icc 0 1) :
    IsGreatest (rowFeasibleSet A b i) (rowUpperVec1 b i) := by
  rw [rowFeasibleSet_eq_of_mem_rowGtSet hi hb]
  exact ⟨⟨rowLowerVec_le_rowUpperVec1 b i, le_rfl⟩, fun _ hx ↦ hx.2⟩

/-- For $i \in I_1$ with $b_i \in [0, 1]$, $\underline{X}(i)$ is the minimum solution of
$S(\mathbf{a}_i, b_i)$. -/
theorem isLeast_rowLowerVec_of_mem_rowGtSet (hi : i ∈ rowGtSet A b) (hb : b i ∈ Set.Icc 0 1) :
    IsLeast (rowFeasibleSet A b i) (rowLowerVec b i) := by
  rw [rowFeasibleSet_eq_of_mem_rowGtSet hi hb]
  exact ⟨⟨le_rfl, rowLowerVec_le_rowUpperVec1 b i⟩, fun _ hx ↦ hx.1⟩

/-- For $i \in I_2$ with $b_i \in [0, 1]$, $\underline{X}(i)$ is the unique minimum solution of
$S(\mathbf{a}_i, b_i)$. -/
theorem isLeast_rowLowerVec_of_mem_rowEqSet (hi : i ∈ rowEqSet A b) (hb : b i ∈ Set.Icc 0 1) :
    IsLeast (rowFeasibleSet A b i) (rowLowerVec b i) := by
  rw [rowFeasibleSet_eq_of_mem_rowEqSet hi hb]
  exact ⟨Or.inl ⟨le_rfl, rowLowerVec_le_rowUpperVec1 b i⟩, fun _ hx ↦ hx.elim And.left And.left⟩

/-- For $i \in I_2$ with $b_i \in [0, 1]$, $\overline{X}(i, 2)$ is unconditionally a maximal
solution of $S(\mathbf{a}_i, b_i)$. -/
theorem maximal_rowUpperVec2_of_mem_rowEqSet (hi : i ∈ rowEqSet A b) (hb : b i ∈ Set.Icc 0 1) :
    Maximal (· ∈ rowFeasibleSet A b i) (rowUpperVec2 A b i) := by
  have hii : A i i ≤ b i := (mem_rowEqSet_iff.mp hi).le
  rw [maximal_mem_iff_eq, rowFeasibleSet_eq_of_mem_rowEqSet hi hb]
  refine ⟨Or.inr ⟨rowLowerVec_le_rowUpperVec2 hii hb, le_rfl⟩, ?_⟩
  rintro y (⟨-, hy1⟩ | ⟨-, hy2⟩) hle
  · have hbi1 : b i = 1 := le_antisymm hb.2
      ((by simpa [not_lt.mpr hii] using hle i : (1 : ℝ) ≤ y i).trans (by simpa using hy1 i))
    have hu1 : rowUpperVec1 b i = 1 := by ext k; simp [hbi1]
    have hu2 : rowUpperVec2 A b i = 1 := by ext k; simp [hbi1]
    exact le_antisymm hle (hy1.trans (hu1.trans hu2.symm).le)
  · exact le_antisymm hle hy2

/-- Sharp characterization of when $\overline{X}(i, 1)$ is a second distinct maximal solution of
$S(\mathbf{a}_i, b_i)$ for $i \in I_2$: this holds if and only if $J_i^1 \neq \varnothing$. -/
theorem maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet (hi : i ∈ rowEqSet A b)
    (hA : ∀ j, A i j ∈ Set.Icc 0 1) (hb : b i ∈ Set.Icc 0 1) :
    (Maximal (· ∈ rowFeasibleSet A b i) (rowUpperVec1 b i) ∧
      rowUpperVec1 b i ≠ rowUpperVec2 A b i) ↔ (colGtSet A b i).Nonempty := by
  have hii : A i i = b i := mem_rowEqSet_iff.mp hi
  constructor
  · rintro ⟨hmax, hne⟩; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hu2 : rowUpperVec2 A b i = 1 := by
      ext k; have hk : ¬ b i < A i k :=
        fun h ↦ Set.eq_empty_iff_forall_notMem.mp hempty k (mem_colGtSet_iff.mpr h)
      simp [hk]
    exact hne (hmax.eq_of_le (maximal_rowUpperVec2_of_mem_rowEqSet hi hb).1
      (hu2 ▸ (rowUpperVec1_mem_Icc hb).2))
  · rintro ⟨j₀, hj₀⟩
    have hj₀' : b i < A i j₀ := mem_colGtSet_iff.mp hj₀
    have hj₀_ne : j₀ ≠ i := by rintro rfl; exact hj₀'.ne hii.symm
    have hbi_lt : b i < 1 := hj₀'.trans_le (hA j₀).2
    refine ⟨maximal_mem_iff_eq.mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · rw [rowFeasibleSet_eq_of_mem_rowEqSet hi hb]
      exact Or.inl ⟨rowLowerVec_le_rowUpperVec1 b i, le_rfl⟩
    · intro y hy hle; rw [rowFeasibleSet_eq_of_mem_rowEqSet hi hb] at hy
      rcases hy with ⟨-, hy1⟩ | ⟨-, hy2⟩
      · exact le_antisymm hle hy1
      · exact absurd ((by simpa [hj₀_ne] using hle j₀ : (1 : ℝ) ≤ y j₀).trans
          (by simpa [hj₀'] using hy2 j₀)) hbi_lt.not_ge
    · have hcongr := congr_fun heq i
      rw [rowUpperVec1_self, rowUpperVec2_eq_one_of_le hii.le] at hcongr
      exact hbi_lt.ne hcongr

/-- For $i \in I_2$ with $A_{ij}, b_i \in [0, 1]$ and $J_i^1 \neq \varnothing$, the set of maximal
solutions of $S(\mathbf{a}_i, b_i)$ is precisely $\{\overline{X}(i, 1), \overline{X}(i, 2)\}$. -/
theorem maximal_setOf_rowFeasibleSet_eq_of_mem_rowEqSet (hi : i ∈ rowEqSet A b)
    (hA : ∀ j, A i j ∈ Set.Icc 0 1) (hb : b i ∈ Set.Icc 0 1) (hGt : (colGtSet A b i).Nonempty) :
    {x | Maximal (· ∈ rowFeasibleSet A b i) x} = {rowUpperVec1 b i, rowUpperVec2 A b i} := by
  have hu1 := ((maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet hi hA hb).mpr hGt).1
  have hu2 := maximal_rowUpperVec2_of_mem_rowEqSet hi hb
  ext x; refine ⟨fun hmax ↦ ?_, by rintro (rfl | rfl); exacts [hu1, hu2]⟩
  rcases (rowFeasibleSet_eq_of_mem_rowEqSet hi hb ▸ hmax.1) with ⟨-, hx1⟩ | ⟨-, hx2⟩
  · exact Or.inl (hmax.eq_of_le hu1.1 hx1)
  · exact Or.inr (hmax.eq_of_le hu2.1 hx2)

/-- For $i \in I_3$, $b_i \in [0, 1]$, and $j \in J_i$, $\underline{X}(i, j)$ is a minimal solution
of $S(\mathbf{a}_i, b_i)$. -/
theorem minimal_rowLowerVecPair_of_mem_rowLtSet (hi : i ∈ rowLtSet A b) (hb : b i ∈ Set.Icc 0 1)
    (hj : j ∈ colGeSet A b i) : Minimal (· ∈ rowFeasibleSet A b i) (rowLowerVecPair b i j) := by
  have hj_ne : j ≠ i := ne_of_mem_rowLtSet_of_mem_colGeSet hi hj
  have hmem : rowLowerVecPair b i j ∈ rowFeasibleSet A b i := by
    rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb]
    refine Or.inl (Set.mem_biUnion hj ⟨le_rfl, fun k ↦ ?_⟩)
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · subst hkj; simp [hj_ne, hb.2]
      · simp [hki, hkj]
  rw [minimal_mem_iff_eq]; refine ⟨hmem, fun y hy hle ↦ ?_⟩
  obtain ⟨j', hj', hlow'⟩ : ∃ j' ∈ colGeSet A b i, rowLowerVecPair b i j' ≤ y := by
    rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb] at hy
    rcases hy with hy1 | hy2 <;>
      { obtain ⟨j', hj', h1, -⟩ := Set.mem_iUnion₂.mp ‹_›; exact ⟨j', hj', h1⟩ }
  have hj'_ne : j' ≠ i := ne_of_mem_rowLtSet_of_mem_colGeSet hi hj'
  by_cases hjj' : j' = j
  · subst hjj'; exact le_antisymm hle hlow'
  · have hbi0 : b i = 0 := le_antisymm
      ((by simpa using hlow' j' : b i ≤ y j').trans (by simpa [hj'_ne, hjj'] using hle j')) hb.1
    have hp1 : rowLowerVecPair b i j = 0 := by ext k; simp [hbi0]
    have hp2 : rowLowerVecPair b i j' = 0 := by ext k; simp [hbi0]
    exact le_antisymm (hp1 ▸ hle) (hp1 ▸ hp2 ▸ hlow')

/-- For $i \in I_3$ and $b_i \in [0, 1]$, the set of minimal solutions of $S(\mathbf{a}_i, b_i)$ is
precisely $\{\underline{X}(i, j) \mid j \in J_i\}$. -/
theorem minimal_setOf_rowFeasibleSet_eq_of_mem_rowLtSet (hi : i ∈ rowLtSet A b)
    (hb : b i ∈ Set.Icc 0 1) :
    {x | Minimal (· ∈ rowFeasibleSet A b i) x} = rowLowerVecPair b i '' colGeSet A b i := by
  ext x; refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hx := hmin.1; rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb] at hx
    obtain ⟨j, hj, hlow⟩ : ∃ j ∈ colGeSet A b i, rowLowerVecPair b i j ≤ x := by
      rcases hx with hx1 | hx2 <;>
        { obtain ⟨j, hj, h1, -⟩ := Set.mem_iUnion₂.mp ‹_›; exact ⟨j, hj, h1⟩ }
    exact ⟨j, hj, hmin.eq_of_le (minimal_rowLowerVecPair_of_mem_rowLtSet hi hb hj).1 hlow⟩
  · rintro ⟨j, hj, rfl⟩; exact minimal_rowLowerVecPair_of_mem_rowLtSet hi hb hj

/-- For $i \in I_3$ with $b_i \in [0, 1]$ and $J_i \neq \varnothing$, $\overline{X}(i, 2)$ is a
maximal solution of $S(\mathbf{a}_i, b_i)$. -/
theorem maximal_rowUpperVec2_of_mem_rowLtSet (hi : i ∈ rowLtSet A b) (hb : b i ∈ Set.Icc 0 1)
    (hGe : (colGeSet A b i).Nonempty) :
    Maximal (· ∈ rowFeasibleSet A b i) (rowUpperVec2 A b i) := by
  have hii : A i i ≤ b i := (mem_rowLtSet_iff.mp hi).le
  obtain ⟨j₀, hj₀⟩ := hGe
  have hu2_mem : rowUpperVec2 A b i ∈ rowFeasibleSet A b i := by
    rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb]
    refine Or.inr (Set.mem_biUnion hj₀ ⟨fun k ↦ ?_, le_rfl⟩)
    by_cases hgt : b i < A i k <;> by_cases hk : k = i ∨ k = j₀ <;> simp [hgt, hk, hb.1, hb.2]
  rw [maximal_mem_iff_eq]; refine ⟨hu2_mem, fun y hy hle ↦ ?_⟩
  rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb] at hy
  rcases hy with hy1 | hy2
  · obtain ⟨_, -, -, hy_upp⟩ := Set.mem_iUnion₂.mp hy1
    have hbi1 : b i = 1 := le_antisymm hb.2
      ((by simpa [not_lt.mpr hii] using hle i : (1 : ℝ) ≤ y i).trans (by simpa using hy_upp i))
    have hu1 : rowUpperVec1 b i = 1 := by ext k; simp [hbi1]
    have hu2 : rowUpperVec2 A b i = 1 := by ext k; simp [hbi1]
    exact le_antisymm hle (hy_upp.trans (hu1.trans hu2.symm).le)
  · obtain ⟨_, -, -, hy_upp⟩ := Set.mem_iUnion₂.mp hy2; exact le_antisymm hle hy_upp

/-- Sharp characterization of when $\overline{X}(i, 1)$ is a second distinct maximal solution of
$S(\mathbf{a}_i, b_i)$ for $i \in I_3$: under $A_{ij}, b_i \in [0, 1]$, this holds if and only if
$J_i^1 \neq \varnothing$. -/
theorem maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet (hi : i ∈ rowLtSet A b)
    (hA : ∀ j, A i j ∈ Set.Icc 0 1) (hb : b i ∈ Set.Icc 0 1) :
    (Maximal (· ∈ rowFeasibleSet A b i) (rowUpperVec1 b i) ∧
      rowUpperVec1 b i ≠ rowUpperVec2 A b i) ↔ (colGtSet A b i).Nonempty := by
  have hii : A i i ≤ b i := (mem_rowLtSet_iff.mp hi).le
  constructor
  · rintro ⟨hmax, hne⟩
    have hGe := colGeSet_nonempty_of_rowFeasibleSet_nonempty ⟨rowUpperVec1 b i, hmax.1⟩
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hu2 : rowUpperVec2 A b i = 1 := by
      ext k; have hk : ¬ b i < A i k :=
        fun h ↦ Set.eq_empty_iff_forall_notMem.mp hempty k (mem_colGtSet_iff.mpr h)
      simp [hk]
    exact hne (hmax.eq_of_le (maximal_rowUpperVec2_of_mem_rowLtSet hi hb hGe).1
      (hu2 ▸ (rowUpperVec1_mem_Icc hb).2))
  · rintro ⟨j₁, hj₁⟩
    have hj₁' : b i < A i j₁ := mem_colGtSet_iff.mp hj₁
    have hj₁_ge : j₁ ∈ colGeSet A b i := mem_colGeSet_iff.mpr hj₁'.le
    have hj₁_ne : j₁ ≠ i := ne_of_mem_rowLtSet_of_mem_colGeSet hi hj₁_ge
    have hbi_lt : b i < 1 := hj₁'.trans_le (hA j₁).2
    have hu1_mem : rowUpperVec1 b i ∈ rowFeasibleSet A b i := by
      rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb]
      refine Or.inl (Set.mem_biUnion hj₁_ge ⟨fun k ↦ ?_, le_rfl⟩)
      by_cases hki : k = i
      · simp [hki]
      · by_cases hkj₁ : k = j₁
        · subst hkj₁; simp [hj₁_ne, hb.2]
        · simp [hki, hkj₁]
    refine ⟨maximal_mem_iff_eq.mpr ⟨hu1_mem, fun y hy hle ↦ ?_⟩, fun heq ↦ ?_⟩
    · rw [rowFeasibleSet_eq_of_mem_rowLtSet hi hb] at hy
      rcases hy with hy1 | hy2
      · obtain ⟨_, -, -, hy_upp⟩ := Set.mem_iUnion₂.mp hy1; exact le_antisymm hle hy_upp
      · obtain ⟨_, -, -, hy_upp⟩ := Set.mem_iUnion₂.mp hy2
        exact absurd ((by simpa [hj₁_ne] using hle j₁ : (1 : ℝ) ≤ y j₁).trans
          (by simpa [hj₁'] using hy_upp j₁)) hbi_lt.not_ge
    · have hcongr := congr_fun heq i
      rw [rowUpperVec1_self, rowUpperVec2_eq_one_of_le hii] at hcongr
      exact hbi_lt.ne hcongr

/-- For $i \in I_3$ with $A_{ij}, b_i \in [0, 1]$ and $J_i^1 \neq \varnothing$, the set of maximal
solutions of $S(\mathbf{a}_i, b_i)$ is precisely $\{\overline{X}(i, 1), \overline{X}(i, 2)\}$. -/
theorem maximal_setOf_rowFeasibleSet_eq_of_mem_rowLtSet (hi : i ∈ rowLtSet A b)
    (hA : ∀ j, A i j ∈ Set.Icc 0 1) (hb : b i ∈ Set.Icc 0 1) (hGt : (colGtSet A b i).Nonempty) :
    {x | Maximal (· ∈ rowFeasibleSet A b i) x} = {rowUpperVec1 b i, rowUpperVec2 A b i} := by
  have hu1 := ((maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet hi hA hb).mpr hGt).1
  have hu2 := maximal_rowUpperVec2_of_mem_rowLtSet hi hb (hGt.mono (colGtSet_subset_colGeSet A b i))
  ext x; refine ⟨fun hmax ↦ ?_, by rintro (rfl | rfl); exacts [hu1, hu2]⟩
  rcases (rowFeasibleSet_eq_of_mem_rowLtSet hi hb ▸ hmax.1) with hx1 | hx2
  · obtain ⟨_, -, -, hy1⟩ := Set.mem_iUnion₂.mp hx1; exact Or.inl (hmax.eq_of_le hu1.1 hy1)
  · obtain ⟨_, -, -, hy2⟩ := Set.mem_iUnion₂.mp hx2; exact Or.inr (hmax.eq_of_le hu2.1 hy2)

/-- Explicit $2 \times 2$ counterexample with $A_{ij}, b_i \in [0, 1]$, nonempty feasible set
$S(\mathbf{A}, \mathbf{b})$, $0 \in I_2$, and $1 \in I_3$, for which $\overline{X}(0, 1)$ is not
maximal in $S(\mathbf{a}_0, b_0)$ and $\overline{X}(1, 1)$ is not maximal in $S(\mathbf{a}_1, b_1)$.
-/
theorem corollary2_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 2, 1 / 4]]
    let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ i j, A i j ∈ Set.Icc 0 1) ∧ (∀ i, b i ∈ Set.Icc 0 1) ∧
      (feasibleSet A b).Nonempty ∧ (∀ i, (colGeSet A b i).Nonempty) ∧
      (0 : Fin 2) ∈ rowEqSet A b ∧ (1 : Fin 2) ∈ rowLtSet A b ∧
      ¬ Maximal (· ∈ rowFeasibleSet A b 0) (rowUpperVec1 b 0) ∧
      ¬ Maximal (· ∈ rowFeasibleSet A b 1) (rowUpperVec1 b 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 2, 1 / 4]]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hA : ∀ i j, A i j ∈ Set.Icc 0 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hb : ∀ i, b i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [b] <;> norm_num
  have hone_mem : (1 : Fin 2 → ℝ) ∈ feasibleSet A b := by
    rw [mem_feasibleSet_iff_forall_rowFeasibleSet]; intro r
    rw [mem_rowFeasibleSet_iff_le_and_exists]
    refine ⟨⟨by simp, le_rfl⟩, fun c ↦ ?_, 0, ?_⟩
    · fin_cases r <;> fin_cases c <;> simp [A, b] <;> norm_num
    · fin_cases r <;> simp [A, b] <;> norm_num
  have hfeas : (feasibleSet A b).Nonempty := ⟨1, hone_mem⟩
  have hrow0 := (mem_feasibleSet_iff_forall_rowFeasibleSet.mp hone_mem) 0
  have hrow1 := (mem_feasibleSet_iff_forall_rowFeasibleSet.mp hone_mem) 1
  refine ⟨hA, hb, hfeas, colGeSet_nonempty_of_feasibleSet_nonempty hfeas,
    by simp [rowEqSet], by simp [rowLtSet]; norm_num, fun hmax0 ↦ ?_, fun hmax1 ↦ ?_⟩
  · have h0 := congr_fun (hmax0.eq_of_le hrow0 (rowUpperVec1_mem_Icc (hb 0)).2) 0; simp at h0
  · have h1 := congr_fun (hmax1.eq_of_le hrow1 (rowUpperVec1_mem_Icc (hb 1)).2) 1; simp at h1

end SingleRowDecomposition

/-! ### Selection spaces, group extreme bound vectors, and selection triples -/

section SelectionAndGroupVectors

variable {n : ℕ}

/-- Upper-branch selection functions $E' = (I_2 \to \{0, 1\})$ for $S_2(\mathbf{A}, \mathbf{b})$. -/
abbrev UpperChoice2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Type := rowEqSet A b → Fin 2
/-- Upper-branch selection functions $E'' = (I_3 \to \{0, 1\})$ for $S_3(\mathbf{A}, \mathbf{b})$.
-/
abbrev UpperChoice3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Type := rowLtSet A b → Fin 2
/-- Lower-branch column selection functions $\underline{E} = \prod_{i \in I_3} J_i$ for
$S_3(\mathbf{A}, \mathbf{b})$. -/
abbrev LowerChoice3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Type :=
  ∀ i : rowLtSet A b, colGeSet A b i.1

/-- Cardinality of $E'$: $|E'| = 2^{|I_2|}$. -/
theorem card_upperChoice2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Nat.card (UpperChoice2 A b) = 2 ^ (rowEqSet A b).ncard := by
  rw [Nat.card_fun, Nat.card_fin]; rfl

/-- Cardinality of $E''$: $|E''| = 2^{|I_3|}$. -/
theorem card_upperChoice3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Nat.card (UpperChoice3 A b) = 2 ^ (rowLtSet A b).ncard := by
  rw [Nat.card_fun, Nat.card_fin]; rfl

/-- Cardinality of $\underline{E}$: $|\underline{E}| = \prod_{i \in I_3} |J_i|$. -/
theorem card_lowerChoice3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Nat.card (LowerChoice3 A b) = ∏ᶠ i : rowLtSet A b, (colGeSet A b i.1).ncard := by
  classical
  let _ : Fintype (rowLtSet A b) := Fintype.ofFinite (rowLtSet A b)
  rw [Nat.card_pi, finprod_eq_prod_of_fintype]; rfl

/-- Lower bound vector $\underline{X}_1 = \sup_{i \in I_1} \underline{X}(i)$ on $[0, 1]^n$. -/
noncomputable def xLower1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ sSup (insert (0 : ℝ) ((fun i ↦ rowLowerVec b i j) '' rowGtSet A b))
/-- Upper bound vector $\overline{X}_1 = \inf_{i \in I_1} \overline{X}(i)$ on $[0, 1]^n$. -/
noncomputable def xUpper1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ sInf (insert (1 : ℝ) ((fun i ↦ rowUpperVec1 b i j) '' rowGtSet A b))
/-- Lower bound vector $\underline{X}_2 = \sup_{i \in I_2} \underline{X}(i)$ on $[0, 1]^n$. -/
noncomputable def xLower2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ sSup (insert (0 : ℝ) ((fun i ↦ rowLowerVec b i j) '' rowEqSet A b))
/-- Upper bound vector $\overline{X}_2(e') = \inf_{i \in I_2} \overline{X}(i, e'(i))$ on
$[0, 1]^n$. -/
noncomputable def xUpper2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e' : UpperChoice2 A b) : Fin n → ℝ :=
  fun j ↦ sInf (insert (1 : ℝ) (Set.range fun i : rowEqSet A b ↦ rowUpperBranch A b i.1 (e' i) j))
/-- Lower bound vector $\underline{X}_3(\underline{e}) =
\sup_{i \in I_3} \underline{X}(i, \underline{e}(i))$ on $[0, 1]^n$. -/
noncomputable def xLower3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (eLow : LowerChoice3 A b) : Fin n → ℝ :=
  fun j ↦
    sSup (insert (0 : ℝ) (Set.range fun i : rowLtSet A b ↦ rowLowerVecPair b i.1 (eLow i).1 j))
/-- Upper bound vector $\overline{X}_3(e'') = \inf_{i \in I_3} \overline{X}(i, e''(i))$ on
$[0, 1]^n$. -/
noncomputable def xUpper3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e'' : UpperChoice3 A b) : Fin n → ℝ :=
  fun j ↦ sInf (insert (1 : ℝ) (Set.range fun i : rowLtSet A b ↦ rowUpperBranch A b i.1 (e'' i) j))

section GroupVectorDefs
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
theorem xLower1_def :
    xLower1 A b =
      fun j ↦ sSup (insert (0 : ℝ) ((fun i ↦ rowLowerVec b i j) '' rowGtSet A b)) := by rfl
theorem xUpper1_def :
    xUpper1 A b =
      fun j ↦ sInf (insert (1 : ℝ) ((fun i ↦ rowUpperVec1 b i j) '' rowGtSet A b)) := by rfl
theorem xLower2_def :
    xLower2 A b =
      fun j ↦ sSup (insert (0 : ℝ) ((fun i ↦ rowLowerVec b i j) '' rowEqSet A b)) := by rfl
theorem xUpper2_def (e' : UpperChoice2 A b) :
    xUpper2 A b e' = fun j ↦ sInf (insert (1 : ℝ)
      (Set.range fun i : rowEqSet A b ↦ rowUpperBranch A b i.1 (e' i) j)) := by rfl
theorem xLower3_def (eLow : LowerChoice3 A b) :
    xLower3 A b eLow = fun j ↦ sSup (insert (0 : ℝ)
      (Set.range fun i : rowLtSet A b ↦ rowLowerVecPair b i.1 (eLow i).1 j)) := by rfl
theorem xUpper3_def (e'' : UpperChoice3 A b) :
    xUpper3 A b e'' = fun j ↦ sInf (insert (1 : ℝ)
      (Set.range fun i : rowLtSet A b ↦ rowUpperBranch A b i.1 (e'' i) j)) := by rfl
end GroupVectorDefs

private theorem sSup_insert_zero_le_iff {S : Set ℝ} (hfin : S.Finite) {c : ℝ} :
    sSup (insert (0 : ℝ) S) ≤ c ↔ 0 ≤ c ∧ ∀ y ∈ S, y ≤ c := by
  rw [csSup_le_iff (hfin.insert 0).bddAbove (Set.insert_nonempty 0 S)]; simp

private theorem le_sInf_insert_one_iff {S : Set ℝ} (hfin : S.Finite) {c : ℝ} :
    c ≤ sInf (insert (1 : ℝ) S) ↔ c ≤ 1 ∧ ∀ y ∈ S, c ≤ y := by
  rw [le_csInf_iff (hfin.insert 1).bddBelow (Set.insert_nonempty 1 S)]; simp

section GroupVectorIffs
variable {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ}
@[simp, grind =] theorem xLower1_apply_le_iff {j : Fin n} {c : ℝ} :
    xLower1 A b j ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ rowGtSet A b, rowLowerVec b i j ≤ c := by
  rw [xLower1_def, sSup_insert_zero_le_iff ((Set.toFinite _).image _)]; simp
theorem xLower1_le_iff : xLower1 A b ≤ x ↔ 0 ≤ x ∧ ∀ i ∈ rowGtSet A b, rowLowerVec b i ≤ x := by
  simp only [Pi.le_def, Pi.zero_apply, xLower1_apply_le_iff, forall_and]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun i hi j ↦ h j i hi⟩, fun ⟨h0, h⟩ ↦ ⟨h0, fun j i hi ↦ h i hi j⟩⟩
@[simp, grind =] theorem le_xUpper1_apply_iff {j : Fin n} {c : ℝ} :
    c ≤ xUpper1 A b j ↔ c ≤ 1 ∧ ∀ i ∈ rowGtSet A b, c ≤ rowUpperVec1 b i j := by
  rw [xUpper1_def, le_sInf_insert_one_iff ((Set.toFinite _).image _)]; simp
theorem le_xUpper1_iff : x ≤ xUpper1 A b ↔ x ≤ 1 ∧ ∀ i ∈ rowGtSet A b, x ≤ rowUpperVec1 b i := by
  simp only [Pi.le_def, Pi.one_apply, le_xUpper1_apply_iff, forall_and]
  exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, fun i hi j ↦ h j i hi⟩, fun ⟨h1, h⟩ ↦ ⟨h1, fun j i hi ↦ h i hi j⟩⟩
@[simp, grind =] theorem xLower2_apply_le_iff {j : Fin n} {c : ℝ} :
    xLower2 A b j ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ rowEqSet A b, rowLowerVec b i j ≤ c := by
  rw [xLower2_def, sSup_insert_zero_le_iff ((Set.toFinite _).image _)]; simp
theorem xLower2_le_iff : xLower2 A b ≤ x ↔ 0 ≤ x ∧ ∀ i ∈ rowEqSet A b, rowLowerVec b i ≤ x := by
  simp only [Pi.le_def, Pi.zero_apply, xLower2_apply_le_iff, forall_and]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun i hi j ↦ h j i hi⟩, fun ⟨h0, h⟩ ↦ ⟨h0, fun j i hi ↦ h i hi j⟩⟩
@[simp, grind =] theorem le_xUpper2_apply_iff {e' : UpperChoice2 A b} {j : Fin n} {c : ℝ} :
    c ≤ xUpper2 A b e' j ↔ c ≤ 1 ∧ ∀ i : rowEqSet A b, c ≤ rowUpperBranch A b i.1 (e' i) j := by
  rw [xUpper2_def, le_sInf_insert_one_iff (Set.finite_range _)]
  exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, fun i ↦ h _ ⟨i, rfl⟩⟩,
    fun ⟨h1, h⟩ ↦ ⟨h1, by rintro _ ⟨i, rfl⟩; exact h i⟩⟩
theorem le_xUpper2_iff {e' : UpperChoice2 A b} :
    x ≤ xUpper2 A b e' ↔ x ≤ 1 ∧ ∀ i : rowEqSet A b, x ≤ rowUpperBranch A b i.1 (e' i) := by
  simp only [Pi.le_def, Pi.one_apply, le_xUpper2_apply_iff, forall_and]
  exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, fun i j ↦ h j i⟩, fun ⟨h1, h⟩ ↦ ⟨h1, fun j i ↦ h i j⟩⟩
@[simp, grind =] theorem xLower3_apply_le_iff {eLow : LowerChoice3 A b} {j : Fin n} {c : ℝ} :
    xLower3 A b eLow j ≤ c ↔
      0 ≤ c ∧ ∀ i : rowLtSet A b, rowLowerVecPair b i.1 (eLow i).1 j ≤ c := by
  rw [xLower3_def, sSup_insert_zero_le_iff (Set.finite_range _)]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun i ↦ h _ ⟨i, rfl⟩⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, by rintro _ ⟨i, rfl⟩; exact h i⟩⟩
theorem xLower3_le_iff {eLow : LowerChoice3 A b} :
    xLower3 A b eLow ≤ x ↔
      0 ≤ x ∧ ∀ i : rowLtSet A b, rowLowerVecPair b i.1 (eLow i).1 ≤ x := by
  simp only [Pi.le_def, Pi.zero_apply, xLower3_apply_le_iff, forall_and]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun i j ↦ h j i⟩, fun ⟨h0, h⟩ ↦ ⟨h0, fun j i ↦ h i j⟩⟩
@[simp, grind =] theorem le_xUpper3_apply_iff {e'' : UpperChoice3 A b} {j : Fin n} {c : ℝ} :
    c ≤ xUpper3 A b e'' j ↔ c ≤ 1 ∧ ∀ i : rowLtSet A b, c ≤ rowUpperBranch A b i.1 (e'' i) j := by
  rw [xUpper3_def, le_sInf_insert_one_iff (Set.finite_range _)]
  exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, fun i ↦ h _ ⟨i, rfl⟩⟩,
    fun ⟨h1, h⟩ ↦ ⟨h1, by rintro _ ⟨i, rfl⟩; exact h i⟩⟩
theorem le_xUpper3_iff {e'' : UpperChoice3 A b} :
    x ≤ xUpper3 A b e'' ↔ x ≤ 1 ∧ ∀ i : rowLtSet A b, x ≤ rowUpperBranch A b i.1 (e'' i) := by
  simp only [Pi.le_def, Pi.one_apply, le_xUpper3_apply_iff, forall_and]
  exact ⟨fun ⟨h1, h⟩ ↦ ⟨h1, fun i j ↦ h j i⟩, fun ⟨h1, h⟩ ↦ ⟨h1, fun j i ↦ h i j⟩⟩
theorem rowLowerVec_le_xLower1 {i : Fin n} (hi : i ∈ rowGtSet A b) (j : Fin n) :
    rowLowerVec b i j ≤ xLower1 A b j := (xLower1_apply_le_iff.mp le_rfl).2 i hi
theorem xUpper1_le_rowUpperVec1 {i : Fin n} (hi : i ∈ rowGtSet A b) (j : Fin n) :
    xUpper1 A b j ≤ rowUpperVec1 b i j := (le_xUpper1_apply_iff.mp le_rfl).2 i hi
theorem rowLowerVec_le_xLower2 {i : Fin n} (hi : i ∈ rowEqSet A b) (j : Fin n) :
    rowLowerVec b i j ≤ xLower2 A b j := (xLower2_apply_le_iff.mp le_rfl).2 i hi
end GroupVectorIffs

section GroupVectorExplicitBounds
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
theorem xUpper2_le_rowUpperBranch (e' : UpperChoice2 A b) (i : rowEqSet A b) (j : Fin n) :
    xUpper2 A b e' j ≤ rowUpperBranch A b i.1 (e' i) j := (le_xUpper2_apply_iff.mp le_rfl).2 i
theorem rowLowerVecPair_le_xLower3 (eLow : LowerChoice3 A b) (i : rowLtSet A b) (j : Fin n) :
    rowLowerVecPair b i.1 (eLow i).1 j ≤ xLower3 A b eLow j := (xLower3_apply_le_iff.mp le_rfl).2 i
theorem xUpper3_le_rowUpperBranch (e'' : UpperChoice3 A b) (i : rowLtSet A b) (j : Fin n) :
    xUpper3 A b e'' j ≤ rowUpperBranch A b i.1 (e'' i) j := (le_xUpper3_apply_iff.mp le_rfl).2 i
theorem zero_le_xLower1 : 0 ≤ xLower1 A b := (xLower1_le_iff.mp le_rfl).1
theorem xUpper1_le_one : xUpper1 A b ≤ 1 := (le_xUpper1_iff.mp le_rfl).1
theorem zero_le_xLower2 : 0 ≤ xLower2 A b := (xLower2_le_iff.mp le_rfl).1
theorem xUpper2_le_one (e' : UpperChoice2 A b) : xUpper2 A b e' ≤ 1 := (le_xUpper2_iff.mp le_rfl).1
theorem zero_le_xLower3 (eLow : LowerChoice3 A b) : 0 ≤ xLower3 A b eLow :=
  (xLower3_le_iff.mp le_rfl).1
theorem xUpper3_le_one (e'' : UpperChoice3 A b) : xUpper3 A b e'' ≤ 1 :=
  (le_xUpper3_iff.mp le_rfl).1
end GroupVectorExplicitBounds

section GroupVectorClosedForms
section ExplicitA
variable (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
include hb
theorem xLower1_mem_Icc : xLower1 A b ∈ Set.Icc 0 1 :=
  ⟨zero_le_xLower1 A b, xLower1_le_iff.mpr ⟨zero_le_one, fun i _ ↦ (rowLowerVec_mem_Icc (hb i)).2⟩⟩
theorem xUpper1_mem_Icc : xUpper1 A b ∈ Set.Icc 0 1 :=
  ⟨le_xUpper1_iff.mpr ⟨zero_le_one, fun i _ ↦ (rowUpperVec1_mem_Icc (hb i)).1⟩, xUpper1_le_one A b⟩
theorem xLower2_mem_Icc : xLower2 A b ∈ Set.Icc 0 1 :=
  ⟨zero_le_xLower2 A b, xLower2_le_iff.mpr ⟨zero_le_one, fun i _ ↦ (rowLowerVec_mem_Icc (hb i)).2⟩⟩
theorem xUpper2_mem_Icc (e' : UpperChoice2 A b) : xUpper2 A b e' ∈ Set.Icc 0 1 :=
  ⟨le_xUpper2_iff.mpr ⟨zero_le_one, fun i ↦ (rowUpperBranch_mem_Icc A (hb i.1) (e' i)).1⟩,
    xUpper2_le_one A b e'⟩
theorem xLower3_mem_Icc (eLow : LowerChoice3 A b) : xLower3 A b eLow ∈ Set.Icc 0 1 :=
  ⟨zero_le_xLower3 A b eLow, xLower3_le_iff.mpr
    ⟨zero_le_one, fun i ↦ (rowLowerVecPair_mem_Icc (hb i.1) (eLow i).1).2⟩⟩
theorem xUpper3_mem_Icc (e'' : UpperChoice3 A b) : xUpper3 A b e'' ∈ Set.Icc 0 1 :=
  ⟨le_xUpper3_iff.mpr ⟨zero_le_one, fun i ↦ (rowUpperBranch_mem_Icc A (hb i.1) (e'' i)).1⟩,
    xUpper3_le_one A b e''⟩
end ExplicitA

variable {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
theorem xLower1_apply_of_notMem {j : Fin n} (hj : j ∉ rowGtSet A b) : xLower1 A b j = 0 := by
  refine le_antisymm ?_ (zero_le_xLower1 A b j); rw [xLower1_apply_le_iff]
  exact ⟨le_rfl, fun i hi ↦ by have hji : j ≠ i := fun h ↦ hj (h ▸ hi); simp [hji]⟩
theorem xLower1_apply_of_mem (hb : ∀ i, b i ∈ Set.Icc 0 1) {j : Fin n} (hj : j ∈ rowGtSet A b) :
    xLower1 A b j = b j := by
  refine le_antisymm ?_ (by simpa using rowLowerVec_le_xLower1 hj j); rw [xLower1_apply_le_iff]
  refine ⟨(hb j).1, fun i _ ↦ ?_⟩; by_cases hji : j = i <;> simp [hji, (hb j).1]
/-- Closed-form coordinate formula for $\underline{X}_1$: $(\underline{X}_1)_j = b_j$ if
$j \in I_1$, and $0$ otherwise. -/
theorem xLower1_apply_eq_ite (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (j : Fin n) :
    xLower1 A b j = @ite ℝ (j ∈ rowGtSet A b) (Classical.propDecidable _) (b j) 0 := by
  by_cases hj : j ∈ rowGtSet A b
  · simp [hj, xLower1_apply_of_mem hb hj]
  · simp [hj, xLower1_apply_of_notMem hj]
theorem xUpper1_apply_of_notMem {j : Fin n} (hj : j ∉ rowGtSet A b) : xUpper1 A b j = 1 := by
  refine le_antisymm (xUpper1_le_one A b j) ?_; rw [le_xUpper1_apply_iff]
  exact ⟨le_rfl, fun i hi ↦ by have hji : j ≠ i := fun h ↦ hj (h ▸ hi); simp [hji]⟩
theorem xUpper1_apply_of_mem (hb : ∀ i, b i ∈ Set.Icc 0 1) {j : Fin n} (hj : j ∈ rowGtSet A b) :
    xUpper1 A b j = b j := by
  refine le_antisymm (by simpa using xUpper1_le_rowUpperVec1 hj j) ?_; rw [le_xUpper1_apply_iff]
  refine ⟨(hb j).2, fun i _ ↦ ?_⟩; by_cases hji : j = i <;> simp [hji, (hb j).2]
/-- Closed-form coordinate formula for $\overline{X}_1$: $(\overline{X}_1)_j = b_j$ if
$j \in I_1$, and $1$ otherwise. -/
theorem xUpper1_apply_eq_ite (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (j : Fin n) :
    xUpper1 A b j = @ite ℝ (j ∈ rowGtSet A b) (Classical.propDecidable _) (b j) 1 := by
  by_cases hj : j ∈ rowGtSet A b
  · simp [hj, xUpper1_apply_of_mem hb hj]
  · simp [hj, xUpper1_apply_of_notMem hj]
theorem xLower2_apply_of_notMem {j : Fin n} (hj : j ∉ rowEqSet A b) : xLower2 A b j = 0 := by
  refine le_antisymm ?_ (zero_le_xLower2 A b j); rw [xLower2_apply_le_iff]
  exact ⟨le_rfl, fun i hi ↦ by have hji : j ≠ i := fun h ↦ hj (h ▸ hi); simp [hji]⟩
theorem xLower2_apply_of_mem (hb : ∀ i, b i ∈ Set.Icc 0 1) {j : Fin n} (hj : j ∈ rowEqSet A b) :
    xLower2 A b j = b j := by
  refine le_antisymm ?_ (by simpa using rowLowerVec_le_xLower2 hj j); rw [xLower2_apply_le_iff]
  refine ⟨(hb j).1, fun i _ ↦ ?_⟩; by_cases hji : j = i <;> simp [hji, (hb j).1]
/-- Closed-form coordinate formula for $\underline{X}_2$: $(\underline{X}_2)_j = b_j$ if
$j \in I_2$, and $0$ otherwise. -/
theorem xLower2_apply_eq_ite (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (j : Fin n) :
    xLower2 A b j = @ite ℝ (j ∈ rowEqSet A b) (Classical.propDecidable _) (b j) 0 := by
  by_cases hj : j ∈ rowEqSet A b
  · simp [hj, xLower2_apply_of_mem hb hj]
  · simp [hj, xLower2_apply_of_notMem hj]

theorem xLower1_of_rowGtSet_eq_empty (h : rowGtSet A b = ∅) : xLower1 A b = 0 := by
  ext j; exact xLower1_apply_of_notMem (by simp [h])
theorem xUpper1_of_rowGtSet_eq_empty (h : rowGtSet A b = ∅) : xUpper1 A b = 1 := by
  ext j; exact xUpper1_apply_of_notMem (by simp [h])
theorem xLower2_of_rowEqSet_eq_empty (h : rowEqSet A b = ∅) : xLower2 A b = 0 := by
  ext j; exact xLower2_apply_of_notMem (by simp [h])
theorem xUpper2_of_rowEqSet_eq_empty (h : rowEqSet A b = ∅) (e' : UpperChoice2 A b) :
    xUpper2 A b e' = 1 :=
  le_antisymm (xUpper2_le_one A b e') (le_xUpper2_iff.mpr
    ⟨le_rfl, fun i ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp h i.1 i.2)⟩)
theorem xLower3_of_rowLtSet_eq_empty (h : rowLtSet A b = ∅) (eLow : LowerChoice3 A b) :
    xLower3 A b eLow = 0 :=
  le_antisymm (xLower3_le_iff.mpr
    ⟨le_rfl, fun i ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp h i.1 i.2)⟩)
    (zero_le_xLower3 A b eLow)
theorem xUpper3_of_rowLtSet_eq_empty (h : rowLtSet A b = ∅) (e'' : UpperChoice3 A b) :
    xUpper3 A b e'' = 1 :=
  le_antisymm (xUpper3_le_one A b e'') (le_xUpper3_iff.mpr
    ⟨le_rfl, fun i ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp h i.1 i.2)⟩)

private theorem sSup_insert_zero_eq_sSup {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty)
    (h0 : ∀ y ∈ S, 0 ≤ y) : sSup (insert (0 : ℝ) S) = sSup S := by
  rcases hne with ⟨y₀, hy₀⟩
  rw [csSup_insert hfin.bddAbove ⟨y₀, hy₀⟩,
    max_eq_right ((h0 y₀ hy₀).trans (le_csSup hfin.bddAbove hy₀))]
private theorem sInf_insert_one_eq_sInf {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty)
    (h1 : ∀ y ∈ S, y ≤ 1) : sInf (insert (1 : ℝ) S) = sInf S := by
  rcases hne with ⟨y₀, hy₀⟩
  rw [csInf_insert hfin.bddBelow ⟨y₀, hy₀⟩,
    min_eq_right ((csInf_le hfin.bddBelow hy₀).trans (h1 y₀ hy₀))]

/-- When $I_1 \neq \varnothing$ and $b_i \in [0, 1]$, $(\underline{X}_1)_j =
\sup_{i \in I_1} \underline{X}(i)_j$. -/
theorem xLower1_eq_sSup_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowGtSet A b).Nonempty)
    (j : Fin n) : xLower1 A b j = sSup ((fun i ↦ rowLowerVec b i j) '' rowGtSet A b) := by
  refine sSup_insert_zero_eq_sSup ((Set.toFinite _).image _) (hne.image _) ?_
  rintro _ ⟨i, -, rfl⟩; exact (rowLowerVec_mem_Icc (hb i)).1 j
/-- When $I_1 \neq \varnothing$ and $b_i \in [0, 1]$, $(\overline{X}_1)_j =
\inf_{i \in I_1} \overline{X}(i)_j$. -/
theorem xUpper1_eq_sInf_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowGtSet A b).Nonempty)
    (j : Fin n) : xUpper1 A b j = sInf ((fun i ↦ rowUpperVec1 b i j) '' rowGtSet A b) := by
  refine sInf_insert_one_eq_sInf ((Set.toFinite _).image _) (hne.image _) ?_
  rintro _ ⟨i, -, rfl⟩; exact (rowUpperVec1_mem_Icc (hb i)).2 j
/-- When $I_2 \neq \varnothing$ and $b_i \in [0, 1]$, $(\underline{X}_2)_j =
\sup_{i \in I_2} \underline{X}(i)_j$. -/
theorem xLower2_eq_sSup_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowEqSet A b).Nonempty)
    (j : Fin n) : xLower2 A b j = sSup ((fun i ↦ rowLowerVec b i j) '' rowEqSet A b) := by
  refine sSup_insert_zero_eq_sSup ((Set.toFinite _).image _) (hne.image _) ?_
  rintro _ ⟨i, -, rfl⟩; exact (rowLowerVec_mem_Icc (hb i)).1 j
/-- When $I_2 \neq \varnothing$ and $b_i \in [0, 1]$, $(\overline{X}_2(e'))_j =
\inf_{i \in I_2} \overline{X}(i, e'(i))_j$. -/
theorem xUpper2_eq_sInf_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowEqSet A b).Nonempty)
    (e' : UpperChoice2 A b) (j : Fin n) :
    xUpper2 A b e' j =
      sInf (Set.range fun i : rowEqSet A b ↦ rowUpperBranch A b i.1 (e' i) j) := by
  have : Nonempty (rowEqSet A b) := hne.to_subtype
  refine sInf_insert_one_eq_sInf (Set.finite_range _) (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩; exact (rowUpperBranch_mem_Icc A (hb i.1) (e' i)).2 j
/-- When $I_3 \neq \varnothing$ and $b_i \in [0, 1]$, $(\underline{X}_3(\underline{e}))_j =
\sup_{i \in I_3} \underline{X}(i, \underline{e}(i))_j$. -/
theorem xLower3_eq_sSup_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowLtSet A b).Nonempty)
    (eLow : LowerChoice3 A b) (j : Fin n) :
    xLower3 A b eLow j =
      sSup (Set.range fun i : rowLtSet A b ↦ rowLowerVecPair b i.1 (eLow i).1 j) := by
  have : Nonempty (rowLtSet A b) := hne.to_subtype
  refine sSup_insert_zero_eq_sSup (Set.finite_range _) (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩; exact (rowLowerVecPair_mem_Icc (hb i.1) (eLow i).1).1 j
/-- When $I_3 \neq \varnothing$ and $b_i \in [0, 1]$, $(\overline{X}_3(e''))_j =
\inf_{i \in I_3} \overline{X}(i, e''(i))_j$. -/
theorem xUpper3_eq_sInf_of_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) (hne : (rowLtSet A b).Nonempty)
    (e'' : UpperChoice3 A b) (j : Fin n) :
    xUpper3 A b e'' j =
      sInf (Set.range fun i : rowLtSet A b ↦ rowUpperBranch A b i.1 (e'' i) j) := by
  have : Nonempty (rowLtSet A b) := hne.to_subtype
  refine sInf_insert_one_eq_sInf (Set.finite_range _) (Set.range_nonempty _) ?_
  rintro _ ⟨i, rfl⟩; exact (rowUpperBranch_mem_Icc A (hb i.1) (e'' i)).2 j
end GroupVectorClosedForms

/-- Every cell $[\boldsymbol{Y}, \boldsymbol{Z}]$ is closed in $\mathbb{R}^n$. -/
theorem isClosed_cell (Y Z : Fin n → ℝ) : IsClosed (Set.Icc Y Z) := isClosed_Icc
/-- Every cell $[\boldsymbol{Y}, \boldsymbol{Z}]$ is convex over $\mathbb{R}$. -/
theorem convex_cell (Y Z : Fin n → ℝ) : Convex ℝ (Set.Icc Y Z) := by
  rw [← Set.pi_univ_Icc]; exact convex_pi fun i _ ↦ convex_Icc (Y i) (Z i)
/-- Space of branch selection triples $(\underline{e}, e', e'') \in \underline{E} \times E' \times
E''$. -/
abbrev SelectionTriple (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Type :=
  LowerChoice3 A b × UpperChoice2 A b × UpperChoice3 A b
/-- Combined lower bound vector $\max\{\underline{X}_1, \underline{X}_2,
\underline{X}_3(\underline{e})\}$ associated with a selection triple $e = (\underline{e}, e', e'')$.
-/
noncomputable def tripleLowerVec (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e : SelectionTriple A b) : Fin n → ℝ := xLower1 A b ⊔ xLower2 A b ⊔ xLower3 A b e.1
/-- Combined upper bound vector $\min\{\overline{X}_1, \overline{X}_2(e'), \overline{X}_3(e'')\}$
associated with a selection triple $e = (\underline{e}, e', e'')$. -/
noncomputable def tripleUpperVec (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e : SelectionTriple A b) : Fin n → ℝ := xUpper1 A b ⊓ xUpper2 A b e.2.1 ⊓ xUpper3 A b e.2.2

section TripleBoundsExplicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (e : SelectionTriple A b)
theorem tripleLowerVec_def : tripleLowerVec A b e = xLower1 A b ⊔ xLower2 A b ⊔ xLower3 A b e.1 :=
  by rfl
@[simp, grind =] theorem tripleLowerVec_apply (j : Fin n) :
    tripleLowerVec A b e j = max (max (xLower1 A b j) (xLower2 A b j)) (xLower3 A b e.1 j) := by rfl
theorem tripleUpperVec_def :
    tripleUpperVec A b e = xUpper1 A b ⊓ xUpper2 A b e.2.1 ⊓ xUpper3 A b e.2.2 := by rfl
@[simp, grind =] theorem tripleUpperVec_apply (j : Fin n) :
    tripleUpperVec A b e j =
      min (min (xUpper1 A b j) (xUpper2 A b e.2.1 j)) (xUpper3 A b e.2.2 j) := by rfl
theorem xLower1_le_tripleLowerVec : xLower1 A b ≤ tripleLowerVec A b e := by
  rw [tripleLowerVec_def]; exact le_sup_of_le_left le_sup_left
theorem xLower2_le_tripleLowerVec : xLower2 A b ≤ tripleLowerVec A b e := by
  rw [tripleLowerVec_def]; exact le_sup_of_le_left le_sup_right
theorem sup_xLower1_xLower2_le_tripleLowerVec : xLower1 A b ⊔ xLower2 A b ≤ tripleLowerVec A b e :=
  by rw [tripleLowerVec_def]; exact le_sup_left
theorem xLower3_le_tripleLowerVec : xLower3 A b e.1 ≤ tripleLowerVec A b e := by
  rw [tripleLowerVec_def]; exact le_sup_right
theorem tripleUpperVec_le_xUpper1 : tripleUpperVec A b e ≤ xUpper1 A b := by
  rw [tripleUpperVec_def]; exact inf_le_of_left_le inf_le_left
theorem tripleUpperVec_le_xUpper2 : tripleUpperVec A b e ≤ xUpper2 A b e.2.1 := by
  rw [tripleUpperVec_def]; exact inf_le_of_left_le inf_le_right
theorem tripleUpperVec_le_xUpper3 : tripleUpperVec A b e ≤ xUpper3 A b e.2.2 := by
  rw [tripleUpperVec_def]; exact inf_le_right
end TripleBoundsExplicit

theorem tripleLowerVec_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (e : SelectionTriple A b) :
    tripleLowerVec A b e ∈ Set.Icc 0 1 := by
  rw [tripleLowerVec_def]
  exact ⟨le_sup_of_le_left (le_sup_of_le_left (zero_le_xLower1 A b)),
    sup_le (sup_le (xLower1_mem_Icc A hb).2 (xLower2_mem_Icc A hb).2)
      (xLower3_mem_Icc A hb e.1).2⟩

theorem tripleUpperVec_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ) {b : Fin n → ℝ}
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (e : SelectionTriple A b) :
    tripleUpperVec A b e ∈ Set.Icc 0 1 := by
  rw [tripleUpperVec_def]
  exact ⟨le_inf (le_inf (xUpper1_mem_Icc A hb).1 (xUpper2_mem_Icc A hb e.2.1).1)
    (xUpper3_mem_Icc A hb e.2.2).1,
    inf_le_of_left_le (inf_le_of_left_le (xUpper1_le_one A b))⟩

/-- A selection triple $e = (\underline{e}, e', e'')$ is admissible if its lower bound vector is
componentwise at most its upper bound vector, so its cell is nonempty. -/
def IsAdmissibleTriple (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (e : SelectionTriple A b) : Prop := tripleLowerVec A b e ≤ tripleUpperVec A b e
@[simp, grind =] theorem isAdmissibleTriple_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} :
    IsAdmissibleTriple A b e ↔ tripleLowerVec A b e ≤ tripleUpperVec A b e := by rfl

/-- The set $T$ of all admissible selection triples $(\underline{e}, e', e'')$. -/
def admissibleTripleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Set (SelectionTriple A b) := {e | IsAdmissibleTriple A b e}
theorem admissibleTripleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    admissibleTripleSet A b = {e | IsAdmissibleTriple A b e} := by rfl
@[simp, grind =] theorem mem_admissibleTripleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} :
    e ∈ admissibleTripleSet A b ↔ IsAdmissibleTriple A b e := by rfl
theorem admissibleTripleSet_finite (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (admissibleTripleSet A b).Finite := Set.toFinite _
end SelectionAndGroupVectors

/-! ### Group feasible sets and global cell decomposition -/

section CellDecomposition
private theorem fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> simp
variable {n : ℕ} [NeZero n]

/-- First constraint-group feasible set $S_1(\mathbf{A}, \mathbf{b})$ over $I_1$ inside
$[0, 1]^n$. -/
def groupFeasibleSet1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∀ i ∈ rowGtSet A b, x ∈ rowFeasibleSet A b i}
/-- Second constraint-group feasible set $S_2(\mathbf{A}, \mathbf{b})$ over $I_2$ inside
$[0, 1]^n$. -/
def groupFeasibleSet2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∀ i ∈ rowEqSet A b, x ∈ rowFeasibleSet A b i}
/-- Third constraint-group feasible set $S_3(\mathbf{A}, \mathbf{b})$ over $I_3$ inside
$[0, 1]^n$. -/
def groupFeasibleSet3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∀ i ∈ rowLtSet A b, x ∈ rowFeasibleSet A b i}

section GroupSetDefs
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
theorem groupFeasibleSet1_def :
    groupFeasibleSet1 A b =
      {x ∈ Set.Icc 0 1 | ∀ i ∈ rowGtSet A b, x ∈ rowFeasibleSet A b i} := by rfl
theorem groupFeasibleSet2_def :
    groupFeasibleSet2 A b =
      {x ∈ Set.Icc 0 1 | ∀ i ∈ rowEqSet A b, x ∈ rowFeasibleSet A b i} := by rfl
theorem groupFeasibleSet3_def :
    groupFeasibleSet3 A b =
      {x ∈ Set.Icc 0 1 | ∀ i ∈ rowLtSet A b, x ∈ rowFeasibleSet A b i} := by rfl
end GroupSetDefs

section GroupSetMemIffs
variable {A : Matrix (Fin n) (Fin n) ℝ} {b x : Fin n → ℝ}
@[simp, grind =] theorem mem_groupFeasibleSet1_iff :
    x ∈ groupFeasibleSet1 A b ↔
      x ∈ Set.Icc 0 1 ∧ ∀ i ∈ rowGtSet A b, x ∈ rowFeasibleSet A b i := by rfl
@[simp, grind =] theorem mem_groupFeasibleSet2_iff :
    x ∈ groupFeasibleSet2 A b ↔
      x ∈ Set.Icc 0 1 ∧ ∀ i ∈ rowEqSet A b, x ∈ rowFeasibleSet A b i := by rfl
@[simp, grind =] theorem mem_groupFeasibleSet3_iff :
    x ∈ groupFeasibleSet3 A b ↔
      x ∈ Set.Icc 0 1 ∧ ∀ i ∈ rowLtSet A b, x ∈ rowFeasibleSet A b i := by rfl
end GroupSetMemIffs

/-- The total feasible set is the intersection of the three row-group feasible sets:
$S(\mathbf{A}, \mathbf{b}) = S_1(\mathbf{A}, \mathbf{b}) \cap S_2(\mathbf{A}, \mathbf{b}) \cap
S_3(\mathbf{A}, \mathbf{b})$. -/
theorem feasibleSet_eq_inter_groups (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    feasibleSet A b =
      groupFeasibleSet1 A b ∩ groupFeasibleSet2 A b ∩ groupFeasibleSet3 A b := by
  ext x; simp only [mem_feasibleSet_iff_forall_rowFeasibleSet, Set.mem_inter_iff,
    mem_groupFeasibleSet1_iff, mem_groupFeasibleSet2_iff, mem_groupFeasibleSet3_iff]
  constructor
  · intro hx; have hxIcc := (mem_rowFeasibleSet_iff.mp (hx 0)).1
    exact ⟨⟨⟨hxIcc, fun i _ ↦ hx i⟩, ⟨hxIcc, fun i _ ↦ hx i⟩⟩, ⟨hxIcc, fun i _ ↦ hx i⟩⟩
  · rintro ⟨⟨⟨-, h1⟩, ⟨-, h2⟩⟩, ⟨-, h3⟩⟩ i
    rcases lt_trichotomy (A i i) (b i) with hlt | heq | hgt
    · exact h3 i (mem_rowLtSet_iff.mpr hlt)
    · exact h2 i (mem_rowEqSet_iff.mpr heq)
    · exact h1 i (mem_rowGtSet_iff.mpr hgt)

variable {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}

/-- First group decomposition: $S_1(\mathbf{A}, \mathbf{b}) = [\underline{X}_1, \overline{X}_1]$. -/
theorem groupFeasibleSet1_eq_Icc (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    groupFeasibleSet1 A b = Set.Icc (xLower1 A b) (xUpper1 A b) := by
  ext x; simp only [mem_groupFeasibleSet1_iff, Set.mem_Icc, xLower1_le_iff, le_xUpper1_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, hrows⟩ ↦ ⟨⟨h0, fun i hi ↦ ?_⟩, ⟨h1, fun i hi ↦ ?_⟩⟩,
    fun ⟨⟨h0, hlow⟩, ⟨h1, hupp⟩⟩ ↦ ⟨⟨h0, h1⟩, fun i hi ↦ ?_⟩⟩
  · exact ((rowFeasibleSet_eq_of_mem_rowGtSet hi (hb i)) ▸ hrows i hi).1
  · exact ((rowFeasibleSet_eq_of_mem_rowGtSet hi (hb i)) ▸ hrows i hi).2
  · rw [rowFeasibleSet_eq_of_mem_rowGtSet hi (hb i)]; exact ⟨hlow i hi, hupp i hi⟩

/-- Second group decomposition:
$S_2(\mathbf{A}, \mathbf{b}) = \bigcup_{e' \in E'} [\underline{X}_2, \overline{X}_2(e')]$. -/
theorem groupFeasibleSet2_eq_iUnion (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    groupFeasibleSet2 A b = ⋃ e' : UpperChoice2 A b, Set.Icc (xLower2 A b) (xUpper2 A b e') := by
  ext x; simp only [mem_groupFeasibleSet2_iff, Set.mem_iUnion, Set.mem_Icc, xLower2_le_iff,
    le_xUpper2_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hrows⟩
    have hbranch : ∀ i : rowEqSet A b,
        ∃ t : Fin 2, x ∈ Set.Icc (rowLowerVec b i.1) (rowUpperBranch A b i.1 t) := fun i ↦ by
      have hx := hrows i.1 i.2; rw [rowFeasibleSet_eq_of_mem_rowEqSet i.2 (hb i.1)] at hx
      exact hx.elim (fun hx0 ↦ ⟨0, by simpa using hx0⟩) (fun hx1 ↦ ⟨1, by simpa using hx1⟩)
    classical
    exact ⟨fun i ↦ (hbranch i).choose, ⟨h0, fun i hi ↦ (hbranch ⟨i, hi⟩).choose_spec.1⟩,
      ⟨h1, fun i ↦ (hbranch i).choose_spec.2⟩⟩
  · rintro ⟨e', ⟨h0, hlow⟩, ⟨h1, hupp⟩⟩
    refine ⟨⟨h0, h1⟩, fun i hi ↦ ?_⟩
    rw [rowFeasibleSet_eq_of_mem_rowEqSet hi (hb i)]; have hbr := hupp ⟨i, hi⟩
    rcases fin2_eq_zero_or_one (e' ⟨i, hi⟩) with h | h
    · exact Or.inl ⟨hlow i hi, by simpa [h] using hbr⟩
    · exact Or.inr ⟨hlow i hi, by simpa [h] using hbr⟩

/-- Third group decomposition:
$S_3(\mathbf{A}, \mathbf{b}) = \bigcup_{\underline{e} \in \underline{E}}
\bigcup_{e'' \in E''} [\underline{X}_3(\underline{e}), \overline{X}_3(e'')]$. -/
theorem groupFeasibleSet3_eq_iUnion (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    groupFeasibleSet3 A b =
      ⋃ (eLow : LowerChoice3 A b) (e'' : UpperChoice3 A b),
        Set.Icc (xLower3 A b eLow) (xUpper3 A b e'') := by
  ext x; simp only [mem_groupFeasibleSet3_iff, Set.mem_iUnion, Set.mem_Icc, xLower3_le_iff,
    le_xUpper3_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hrows⟩
    have hbranch : ∀ i : rowLtSet A b, ∃ (t : Fin 2) (j : colGeSet A b i.1),
        x ∈ Set.Icc (rowLowerVecPair b i.1 j.1) (rowUpperBranch A b i.1 t) := fun i ↦ by
      have hx := hrows i.1 i.2; rw [rowFeasibleSet_eq_of_mem_rowLtSet i.2 (hb i.1)] at hx
      rcases hx with hx0 | hx1
      · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hx0; exact ⟨0, ⟨j, hj⟩, by simpa using hmem⟩
      · obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hx1; exact ⟨1, ⟨j, hj⟩, by simpa using hmem⟩
    classical
    exact ⟨fun i ↦ (hbranch i).choose_spec.choose, fun i ↦ (hbranch i).choose,
      ⟨h0, fun i ↦ (hbranch i).choose_spec.choose_spec.1⟩,
      ⟨h1, fun i ↦ (hbranch i).choose_spec.choose_spec.2⟩⟩
  · rintro ⟨eLow, e'', ⟨h0, hlow⟩, ⟨h1, hupp⟩⟩
    refine ⟨⟨h0, h1⟩, fun i hi ↦ ?_⟩
    rw [rowFeasibleSet_eq_of_mem_rowLtSet hi (hb i)]; let idx : rowLtSet A b := ⟨i, hi⟩
    rcases fin2_eq_zero_or_one (e'' idx) with h | h
    · exact Or.inl (Set.mem_biUnion (eLow idx).2 ⟨hlow idx, by simpa [h] using hupp idx⟩)
    · exact Or.inr (Set.mem_biUnion (eLow idx).2 ⟨hlow idx, by simpa [h] using hupp idx⟩)

/-- Necessary and sufficient feasibility condition for $S_1(\mathbf{A}, \mathbf{b})$. -/
theorem groupFeasibleSet1_nonempty_iff (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (groupFeasibleSet1 A b).Nonempty ↔ xLower1 A b ≤ xUpper1 A b := by
  rw [groupFeasibleSet1_eq_Icc hb, Set.nonempty_Icc]

/-- Necessary and sufficient feasibility condition for $S_2(\mathbf{A}, \mathbf{b})$. -/
theorem groupFeasibleSet2_nonempty_iff (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (groupFeasibleSet2 A b).Nonempty ↔
      ∃ e' : UpperChoice2 A b, xLower2 A b ≤ xUpper2 A b e' := by
  simp [groupFeasibleSet2_eq_iUnion hb]

/-- Necessary and sufficient feasibility condition for $S_3(\mathbf{A}, \mathbf{b})$. -/
theorem groupFeasibleSet3_nonempty_iff (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (groupFeasibleSet3 A b).Nonempty ↔
      ∃ (eLow : LowerChoice3 A b) (e'' : UpperChoice3 A b),
        xLower3 A b eLow ≤ xUpper3 A b e'' := by
  simp [groupFeasibleSet3_eq_iUnion hb]

/-- Necessary feasibility condition: if $S(\mathbf{A}, \mathbf{b}) \neq \varnothing$, then
$\max\{\underline{X}_1, \underline{X}_2\} \le \overline{X}_1$. -/
theorem sup_xLower1_xLower2_le_xUpper1 (hne : (feasibleSet A b).Nonempty) :
    xLower1 A b ⊔ xLower2 A b ≤ xUpper1 A b := by
  obtain ⟨x, hx⟩ := hne
  have hxrows := mem_feasibleSet_iff_forall_rowFeasibleSet.mp hx
  have hxIcc : x ∈ Set.Icc 0 1 := (mem_feasibleSet_iff.mp hx).1
  have hl1 : xLower1 A b ≤ x := xLower1_le_iff.mpr ⟨hxIcc.1, fun i hi j ↦ by
    by_cases hji : j = i
    · simp [hji, (eq_of_mem_rowFeasibleSet_of_mem_rowGtSet (hxrows i) hi).symm]
    · simpa [hji] using hxIcc.1 j⟩
  have hl2 : xLower2 A b ≤ x := xLower2_le_iff.mpr ⟨hxIcc.1, fun i _ j ↦ by
    by_cases hji : j = i
    · simpa [hji] using le_of_mem_rowFeasibleSet (hxrows i)
    · simpa [hji] using hxIcc.1 j⟩
  have hu1 : x ≤ xUpper1 A b := le_xUpper1_iff.mpr ⟨hxIcc.2, fun i hi j ↦ by
    by_cases hji : j = i
    · simp [hji, eq_of_mem_rowFeasibleSet_of_mem_rowGtSet (hxrows i) hi]
    · simpa [hji] using hxIcc.2 j⟩
  exact (sup_le hl1 hl2).trans hu1

/-- Global finite closed convex cell decomposition of the feasible region:
$S(\mathbf{A}, \mathbf{b}) = \bigcup_{\underline{e} \in \underline{E}}
\bigcup_{e'' \in E''} \bigcup_{e' \in E'} [\max\{\underline{X}_1, \underline{X}_2,
\underline{X}_3(\underline{e})\}, \min\{\overline{X}_1, \overline{X}_2(e'),
\overline{X}_3(e'')\}]$. -/
theorem feasibleSet_eq_iUnion_Icc (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b =
      ⋃ (eLow : LowerChoice3 A b) (e'' : UpperChoice3 A b) (e' : UpperChoice2 A b),
        Set.Icc (xLower1 A b ⊔ xLower2 A b ⊔ xLower3 A b eLow)
          (xUpper1 A b ⊓ xUpper2 A b e' ⊓ xUpper3 A b e'') := by
  rw [feasibleSet_eq_inter_groups, groupFeasibleSet1_eq_Icc hb, groupFeasibleSet2_eq_iUnion hb,
    groupFeasibleSet3_eq_iUnion hb]
  simp_rw [Set.inter_iUnion, Set.iUnion_inter, Set.Icc_inter_Icc]

/-- Necessary and sufficient condition for global feasibility of $S(\mathbf{A}, \mathbf{b})$. -/
theorem feasibleSet_nonempty_iff (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (feasibleSet A b).Nonempty ↔
      ∃ (eLow : LowerChoice3 A b) (e' : UpperChoice2 A b) (e'' : UpperChoice3 A b),
        xLower1 A b ⊔ xLower2 A b ⊔ xLower3 A b eLow ≤
          xUpper1 A b ⊓ xUpper2 A b e' ⊓ xUpper3 A b e'' := by
  rw [feasibleSet_eq_iUnion_Icc hb]; simp only [Set.nonempty_iUnion, Set.nonempty_Icc]
  exact ⟨fun ⟨eLow, e'', e', h⟩ ↦ ⟨eLow, e', e'', h⟩,
    fun ⟨eLow, e', e'', h⟩ ↦ ⟨eLow, e'', e', h⟩⟩

/-- Every cell associated with a selection triple is contained in the feasible set
$S(\mathbf{A}, \mathbf{b})$. -/
theorem Icc_tripleLowerVec_tripleUpperVec_subset_feasibleSet (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (e : SelectionTriple A b) :
    Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) ⊆ feasibleSet A b := by
  intro x hx; rw [tripleLowerVec_def, tripleUpperVec_def] at hx; rw [feasibleSet_eq_iUnion_Icc hb]
  exact Set.mem_iUnion.mpr ⟨e.1, Set.mem_iUnion.mpr ⟨e.2.2, Set.mem_iUnion.mpr ⟨e.2.1, hx⟩⟩⟩

/-- Decomposition of the feasible region over admissible selection triples $T$ only:
$S(\mathbf{A}, \mathbf{b}) = \bigcup_{e \in T} [\underline{\boldsymbol{X}}(e),
\overline{\boldsymbol{X}}(e)]$. -/
theorem feasibleSet_eq_biUnion_admissibleTripleSet (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b =
      ⋃ e ∈ admissibleTripleSet A b, Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) := by
  ext x; rw [feasibleSet_eq_iUnion_Icc hb]
  simp only [Set.mem_iUnion, mem_admissibleTripleSet_iff, isAdmissibleTriple_iff,
    tripleLowerVec_def, tripleUpperVec_def]
  exact ⟨fun ⟨eLow, e'', e', hx⟩ ↦ ⟨(eLow, e', e''), hx.1.trans hx.2, hx⟩,
    fun ⟨⟨eLow, e', e''⟩, _, hx⟩ ↦ ⟨eLow, e'', e', hx⟩⟩

/-- Global feasibility is equivalent to nonemptiness of the admissible selection triple set $T$. -/
theorem feasibleSet_nonempty_iff_admissibleTripleSet_nonempty (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (feasibleSet A b).Nonempty ↔ (admissibleTripleSet A b).Nonempty := by
  rw [feasibleSet_nonempty_iff hb]
  constructor
  · rintro ⟨eLow, e', e'', hle⟩
    exact ⟨(eLow, e', e''),
      mem_admissibleTripleSet_iff.mpr (isAdmissibleTriple_iff.mpr (by
        rwa [tripleLowerVec_def, tripleUpperVec_def]))⟩
  · rintro ⟨⟨eLow, e', e''⟩, he⟩
    have hle := isAdmissibleTriple_iff.mp (mem_admissibleTripleSet_iff.mp he)
    rw [tripleLowerVec_def, tripleUpperVec_def] at hle
    exact ⟨eLow, e', e'', hle⟩

/-- Infeasibility of $S(\mathbf{A}, \mathbf{b})$ is equivalent to emptiness of the admissible
selection triple set $T$. -/
theorem feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b = ∅ ↔ admissibleTripleSet A b = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    feasibleSet_nonempty_iff_admissibleTripleSet_nonempty hb]

end CellDecomposition

attribute [nolint defsWithUnderscore] rowMinMax fuzzyMinMaxMul rowFeasibleSet feasibleSet
  colGtSet colEqSet colGeSet rowGtSet rowEqSet rowLtSet rowUpperVec1 rowUpperVec2 rowUpperBranch
  rowLowerVec rowLowerVecPair UpperChoice2 UpperChoice3 LowerChoice3 xLower1 xUpper1 xLower2
  xUpper2 xLower3 xUpper3 SelectionTriple tripleLowerVec tripleUpperVec IsAdmissibleTriple
  admissibleTripleSet groupFeasibleSet1 groupFeasibleSet2 groupFeasibleSet3

end Papers.arxiv_2309_12185
