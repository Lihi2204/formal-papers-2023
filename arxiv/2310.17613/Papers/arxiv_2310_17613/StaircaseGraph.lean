module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Staircase Ferrers Graphs, Anti-Diagonal Layers, and Edge-Missing Polynomials

This module formalizes under standard Lean axioms the combinatorial and graph-theoretic
foundations of staircase integer partitions and their Ferrers grid graphs:

1. **Triangular numbers and staircase partitions**: `triangularNumber`, `IsTriangularNumber`,
   `IsStaircase`, `staircasePartition`, self-conjugacy of staircase partitions, uniqueness and
   longest distinct-parts extremality of staircase partitions of positive integers, and both formal
   power series and complex analytic generating functions for triangular numbers.
2. **Ferrers grid graphs, anti-diagonal layers, and edge-missing polynomials**: the ambient grid
   graph `natGridGraph`, induced Ferrers graphs `ferrersGraph`, `ferrersSubgraph`, `partitionGraph`,
   and `staircaseGraph`, the anti-diagonal independent layers `diagonalLayer` with exact layer
   cardinalities and inter-layer edge counts, and the edge-missing polynomial `edgeMissingPoly`
   together with counterexamples to the printed univariate-denominator formula and the sharp
   repaired bivariate formal power series identities.

## Main declarations

- `Papers.«arxiv-2310.17613».card_cells_youngDiagram`,
  `Papers.«arxiv-2310.17613».triangularNumber`,
  `Papers.«arxiv-2310.17613».IsTriangularNumber`,
  `Papers.«arxiv-2310.17613».IsStaircase`,
  `Papers.«arxiv-2310.17613».staircasePartition`,
  `Papers.«arxiv-2310.17613».existsUnique_isStaircase_iff_isTriangularNumber`,
  `Papers.«arxiv-2310.17613».IsStaircase.card_parts_ge_of_nodup`,
  `Papers.«arxiv-2310.17613».one_sub_X_cubed_mul_triangularPowerSeries`,
  `Papers.«arxiv-2310.17613».hasSum_triangularNumber_mul_pow`.
- `Papers.«arxiv-2310.17613».natGridGraph`,
  `Papers.«arxiv-2310.17613».ferrersGraph`,
  `Papers.«arxiv-2310.17613».ferrersSubgraph`,
  `Papers.«arxiv-2310.17613».ferrersSubgraphCoeIso`,
  `Papers.«arxiv-2310.17613».partitionGraph`,
  `Papers.«arxiv-2310.17613».staircaseGraph`,
  `Papers.«arxiv-2310.17613».partitionGraphIsoStaircaseGraph`,
  `Papers.«arxiv-2310.17613».diagonalLayer`,
  `Papers.«arxiv-2310.17613».edgeMissingPoly`,
  `Papers.«arxiv-2310.17613».one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_one_le`,
  `Papers.«arxiv-2310.17613».one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_two_le`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, lines 125–163 and
283–332):

- Section 2, staircase partitions, Proposition 2.1, and Eq. (2.1) (lines 125–163):
  `triangularNumber`, `IsTriangularNumber`, `IsStaircase`, `staircasePartition`,
  `IsStaircase.isSelfConjugate`, `existsUnique_isStaircase_iff_isTriangularNumber`,
  `IsStaircase.card_parts_ge_of_nodup`, `IsStaircase.card_parts_eq_iff_of_nodup`,
  `one_sub_X_cubed_mul_triangularPowerSeries`, `hasSum_triangularNumber_mul_pow`.
- Section 2, Ferrers graphs $B_\lambda$, anti-diagonal layers Eq. (2.3), and edge-missing
  polynomials Eqs. (2.4)–(2.5) (lines 283–332):
  `natGridGraph`, `ferrersGraph`, `ferrersSubgraph`, `ferrersSubgraphCoeIso`, `partitionGraph`,
  `staircaseGraph`, `partitionGraphIsoStaircaseGraph`, `diagonalLayer`, `card_diagonalLayer`,
  `pairwiseDisjoint_diagonalLayer`, `biUnion_diagonalLayer`, `isIndepSet_diagonalLayer`,
  `staircaseGraph_adj_diagonalLayer`, `card_interLayerEdges_staircaseGraph`, `edgeMissingPoly`,
  `edgeMissingPoly_six`, `hasSum_edgeMissingPoly_eval_zero_one_third`,
  `not_hasSum_edgeMissingPoly_eval_zero_printed_rhs`,
  `edgeMissingPowerSeries_two_le_mul_ne_printed_rhs`,
  `one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_one_le`,
  `one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_two_le`.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2310_17613

/-- Scoped finite-type instance on the cells of any Young diagram `μ`, inherited from `μ.cells`. -/
scoped instance instFintypeYoungDiagramCells (μ : YoungDiagram) : Fintype μ :=
  Finset.fintypeCoeSort μ.cells

/-- The cell-type cardinality of any Young diagram `μ` equals `μ.card`. -/
theorem card_cells_youngDiagram (μ : YoungDiagram) : Fintype.card μ = μ.card :=
  Fintype.card_coe μ.cells

/-! ### 1. Triangular Numbers, Staircase Partitions, and Generating Functions -/

/-- The `r`-th triangular number $\binom{r + 1}{2} = 1 + 2 + \dots + r$. -/
def triangularNumber (r : ℕ) : ℕ :=
  (r + 1).choose 2

/-- Definitional formula for `triangularNumber`. -/
theorem triangularNumber_def (r : ℕ) :
    triangularNumber r = (r + 1).choose 2 :=
  rfl

/-- The zeroth triangular number is `0`. -/
@[simp, grind =]
theorem triangularNumber_zero : triangularNumber 0 = 0 := by
  simp [triangularNumber_def]

/-- The first triangular number is `1`. -/
@[grind =]
theorem triangularNumber_one : triangularNumber 1 = 1 := by
  decide

/-- Closed-form arithmetic formula `triangularNumber r = r * (r + 1) / 2`. -/
theorem triangularNumber_eq_mul_div (r : ℕ) :
    triangularNumber r = r * (r + 1) / 2 := by
  rw [triangularNumber_def, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Doubling `triangularNumber r` gives `r * (r + 1)`. -/
theorem two_mul_triangularNumber (r : ℕ) :
    2 * triangularNumber r = r * (r + 1) := by
  rw [triangularNumber_eq_mul_div]
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r
  omega

/-- Recurrence relation `triangularNumber (r + 1) = triangularNumber r + (r + 1)`. -/
@[simp, grind =]
theorem triangularNumber_succ (r : ℕ) :
    triangularNumber (r + 1) = triangularNumber r + (r + 1) := by
  have h1 := two_mul_triangularNumber (r + 1)
  have h2 := two_mul_triangularNumber r
  linarith

/-- Strict monotonicity of `triangularNumber` on all of `ℕ`. -/
theorem strictMono_triangularNumber : StrictMono triangularNumber := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [triangularNumber_succ]
  omega

/-- Injectivity of `triangularNumber` on `ℕ`. -/
theorem triangularNumber_injective : Function.Injective triangularNumber :=
  strictMono_triangularNumber.injective

/-- For `1 ≤ r`, `triangularNumber r` is strictly positive. -/
theorem triangularNumber_pos {r : ℕ} (hr : 1 ≤ r) : 0 < triangularNumber r := by
  calc
    0 = triangularNumber 0 := triangularNumber_zero.symm
    _ < triangularNumber r := strictMono_triangularNumber hr

/-- A natural number `n` is a positive triangular number if `n = triangularNumber r` for some
`r ≥ 1`. -/
def IsTriangularNumber (n : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ n = triangularNumber r

/-- Definitional formula for `IsTriangularNumber`. -/
theorem isTriangularNumber_def (n : ℕ) :
    IsTriangularNumber n ↔ ∃ r : ℕ, 1 ≤ r ∧ n = triangularNumber r :=
  Iff.rfl

/-- Characterization of `IsTriangularNumber`. -/
@[simp, grind =]
theorem isTriangularNumber_iff {n : ℕ} :
    IsTriangularNumber n ↔ ∃ r : ℕ, 1 ≤ r ∧ n = triangularNumber r :=
  Iff.rfl

/-- Every positive triangular number is strictly positive. -/
theorem IsTriangularNumber.pos {n : ℕ} (hn : IsTriangularNumber n) : 0 < n := by
  rcases hn with ⟨r, hr, rfl⟩
  exact triangularNumber_pos hr

/-- An integer partition `p : n.Partition` is a staircase partition if its Young diagram equals
`YoungDiagram.staircase r` for some `r ≥ 1`. -/
def IsStaircase {n : ℕ} (p : n.Partition) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ YoungDiagram.ofPartition p = YoungDiagram.staircase r

/-- Definitional formula for `IsStaircase`. -/
theorem isStaircase_def {n : ℕ} (p : n.Partition) :
    IsStaircase p ↔ ∃ r : ℕ, 1 ≤ r ∧ YoungDiagram.ofPartition p = YoungDiagram.staircase r :=
  Iff.rfl

/-- Characterization of `IsStaircase`. -/
@[simp, grind =]
theorem isStaircase_iff {n : ℕ} {p : n.Partition} :
    IsStaircase p ↔ ∃ r : ℕ, 1 ≤ r ∧ YoungDiagram.ofPartition p = YoungDiagram.staircase r :=
  Iff.rfl

/-- The canonical staircase partition `(r, r - 1, ..., 1)` of `triangularNumber r`. -/
def staircasePartition (r : ℕ) : (triangularNumber r).Partition :=
  (YoungDiagram.staircase r).toPartition (YoungDiagram.card_staircase r)

/-- Definitional formula for `staircasePartition`. -/
theorem staircasePartition_def (r : ℕ) :
    staircasePartition r =
      (YoungDiagram.staircase r).toPartition (YoungDiagram.card_staircase r) :=
  rfl

/-- The Young diagram of `staircasePartition r` is `YoungDiagram.staircase r`. -/
@[simp, grind =]
theorem ofPartition_staircasePartition (r : ℕ) :
    YoungDiagram.ofPartition (staircasePartition r) = YoungDiagram.staircase r :=
  YoungDiagram.ofPartition_toPartition (YoungDiagram.card_staircase r)

/-- The number of parts of `staircasePartition r` equals `r`. -/
@[simp, grind =]
theorem card_parts_staircasePartition (r : ℕ) :
    (staircasePartition r).parts.card = r := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ofPartition_staircasePartition,
    YoungDiagram.colLen_zero_staircase]

/-- For `1 ≤ r`, `staircasePartition r` is a staircase partition. -/
theorem isStaircase_staircasePartition {r : ℕ} (hr : 1 ≤ r) :
    IsStaircase (staircasePartition r) :=
  ⟨r, hr, ofPartition_staircasePartition r⟩

/-- Row lengths of `YoungDiagram.staircase r` are `r - i` for `i < r` and `0` otherwise. -/
@[scoped simp, scoped grind =]
theorem rowLen_staircase (r i : ℕ) :
    (YoungDiagram.staircase r).rowLen i = if i < r then r - i else 0 := by
  rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase, zero_add]

/-- The row-length list of `YoungDiagram.staircase r` equals
`(List.range r).reverse.map (· + 1)`. -/
theorem rowLens_staircase (r : ℕ) :
    (YoungDiagram.staircase r).rowLens = (List.range r).reverse.map (· + 1) := by
  refine List.ext_getElem ?_ fun i h₁ h₂ ↦ ?_
  · simp
  · rw [YoungDiagram.get_rowLens]
    have hi : i < r := by simpa using h₁
    simp [rowLen_staircase, hi]
    omega

/-- Decreasingly sorted parts of `staircasePartition r` equal `(r, r - 1, ..., 1)`. -/
theorem sort_parts_staircasePartition (r : ℕ) :
    (staircasePartition r).parts.sort (· ≥ ·) = (List.range r).reverse.map (· + 1) := by
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, ofPartition_staircasePartition,
    rowLens_staircase]

/-- A partition `p` is a staircase partition if and only if its decreasingly sorted parts have the
form `(r, r - 1, ..., 1)` for some `r ≥ 1`. -/
theorem isStaircase_iff_sort_parts {n : ℕ} {p : n.Partition} :
    IsStaircase p ↔
      ∃ r : ℕ, 1 ≤ r ∧ p.parts.sort (· ≥ ·) = (List.range r).reverse.map (· + 1) := by
  rw [isStaircase_iff]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, h, rowLens_staircase]
  · intro h
    have hrl : (YoungDiagram.ofPartition p).rowLens = (YoungDiagram.staircase r).rowLens := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, h, rowLens_staircase]
    exact YoungDiagram.equivListRowLens.injective (Subtype.ext hrl)

/-- If `p : n.Partition` is a staircase partition, then `1 ≤ p.parts.card`,
`YoungDiagram.ofPartition p = YoungDiagram.staircase p.parts.card`, and
`n = triangularNumber p.parts.card`. -/
theorem IsStaircase.eq_staircase_of_card_parts {n : ℕ} {p : n.Partition} (hp : IsStaircase p) :
    1 ≤ p.parts.card ∧
      YoungDiagram.ofPartition p = YoungDiagram.staircase p.parts.card ∧
      n = triangularNumber p.parts.card := by
  rcases hp with ⟨r, hr, hdiag⟩
  have hlen : p.parts.card = r := by
    rw [← YoungDiagram.colLen_zero_ofPartition, hdiag, YoungDiagram.colLen_zero_staircase]
  subst hlen
  refine ⟨hr, hdiag, ?_⟩
  have hc := YoungDiagram.card_ofPartition p
  rw [hdiag, YoungDiagram.card_staircase] at hc
  exact hc.symm

/-- Every staircase partition has distinct parts (`p.parts.Nodup`). -/
theorem IsStaircase.nodup_parts {n : ℕ} {p : n.Partition} (hp : IsStaircase p) :
    p.parts.Nodup := by
  rcases isStaircase_iff_sort_parts.mp hp with ⟨r, -, hsort⟩
  rw [← Multiset.sort_eq p.parts (· ≥ ·), hsort, Multiset.coe_nodup,
    List.nodup_map_iff (fun _ _ h ↦ by omega), List.nodup_reverse]
  exact List.nodup_range

/-- Every staircase partition is self-conjugate. -/
theorem IsStaircase.isSelfConjugate {n : ℕ} {p : n.Partition} (hp : IsStaircase p) :
    p.IsSelfConjugate := by
  rcases hp with ⟨r, -, hdiag⟩
  rw [Nat.Partition.isSelfConjugate_iff_ofPartition, hdiag]
  exact YoungDiagram.isSelfConjugate_staircase r

/-- Any distinct-parts partition `q : n.Partition` satisfies `triangularNumber q.parts.card ≤ n`. -/
private lemma triangularNumber_card_parts_le_of_nodup {n : ℕ} {q : n.Partition}
    (hq : q.parts.Nodup) : triangularNumber q.parts.card ≤ n := by
  set L := q.parts.sort (· ≤ ·)
  have hlen : L.length = q.parts.card := Multiset.length_sort _
  have hsum : L.sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
  have hnodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L] using hq)
  have hpairs : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort q.parts (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      have hle := List.pairwise_iff_getElem.mp hpairs i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq ↦
        hij.ne (congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega
  have hpos : ∀ i : ℕ, (hi : i < L.length) → i + 1 ≤ L[i] := by
    intro i hi
    induction i with
    | zero =>
      have hmem : L[0] ∈ q.parts :=
        (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
      exact q.parts_pos hmem
    | succ i ih =>
      have hi' : i < L.length := Nat.lt_of_succ_lt hi
      have hlt : L[i] < L[i + 1] := List.pairwise_iff_getElem.mp hsorted i (i + 1) hi' hi
        (Nat.lt_succ_self i)
      have hprev := ih hi'
      omega
  have hsum_ge : ∑ i ∈ Finset.range L.length, (i + 1) ≤ L.sum := by
    have hLsum : L.sum = ∑ i ∈ Finset.range L.length, L[i]?.getD 0 := by
      clear hlen hsum hnodup hpairs hsorted hpos
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ih]
        simp [add_comm]
    rw [hLsum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i < L.length := Finset.mem_range.mp hi
    simpa [List.getElem?_eq_getElem hi'] using hpos i hi'
  have htri : ∑ i ∈ Finset.range L.length, (i + 1) = triangularNumber L.length := by
    clear hlen hsum hnodup hpairs hsorted hpos hsum_ge
    induction L.length with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, triangularNumber_succ]
  rw [← hlen, ← htri, ← hsum]
  exact hsum_ge

/-- If a distinct-parts partition `q : n.Partition` achieves `n = triangularNumber q.parts.card`,
then `YoungDiagram.ofPartition q = YoungDiagram.staircase q.parts.card`. -/
private lemma ofPartition_eq_staircase_of_nodup_of_eq_triangularNumber {n : ℕ} {q : n.Partition}
    (hq : q.parts.Nodup) (hn : n = triangularNumber q.parts.card) :
    YoungDiagram.ofPartition q = YoungDiagram.staircase q.parts.card := by
  set k := q.parts.card
  set D := q.parts.sort (· ≥ ·)
  have hDlen : D.length = k := Multiset.length_sort _
  have hDsum : D.sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
  have hnodup : D.Nodup := Multiset.coe_nodup.mp (by simpa [D] using hq)
  have hpairs : D.Pairwise (· ≥ ·) := Multiset.pairwise_sort q.parts (· ≥ ·)
  have hgt : D.Pairwise (· > ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      have hge := List.pairwise_iff_getElem.mp hpairs i j hi hj hij
      have hne : D[i] ≠ D[j] := fun heq ↦
        hij.ne (congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      omega
  have hlow : ∀ i : ℕ, (hi : i < k) → k - i ≤ D[i]'(hDlen.symm ▸ hi) := by
    intro i hi
    suffices ∀ d : ℕ, ∀ j : ℕ, (hj : j < k) → k - 1 - j = d →
        k - j ≤ D[j]'(hDlen.symm ▸ hj) from this (k - 1 - i) i hi rfl
    intro d
    induction d with
    | zero =>
      intro j hj hdj
      have hmem : D[j]'(hDlen.symm ▸ hj) ∈ q.parts :=
        (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      have hpos := q.parts_pos hmem
      omega
    | succ d ih =>
      intro j hj hdj
      have hj1 : j + 1 < k := by omega
      have hprev := ih (j + 1) hj1 (by omega)
      have hlt : D[j + 1]'(hDlen.symm ▸ hj1) < D[j]'(hDlen.symm ▸ hj) :=
        List.pairwise_iff_getElem.mp hgt j (j + 1) (hDlen.symm ▸ hj) (hDlen.symm ▸ hj1)
          (Nat.lt_succ_self j)
      omega
  have hDsum_eq : D.sum = ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition q).rowLen i := by
    have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition q)
      (by rw [YoungDiagram.colLen_zero_ofPartition])
    rw [YoungDiagram.card_ofPartition] at hc
    exact hDsum.trans hc
  have hstair_sum : triangularNumber k = ∑ i ∈ Finset.range k, (k - i) := by
    have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.staircase k)
      (by rw [YoungDiagram.colLen_zero_staircase])
    rw [YoungDiagram.card_staircase, ← triangularNumber_def] at hc
    rw [hc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [rowLen_staircase, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
  have hrow_ge : ∀ i ∈ Finset.range k, k - i ≤ (YoungDiagram.ofPartition q).rowLen i := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    rw [YoungDiagram.rowLen_ofPartition]
    change k - i ≤ D.getD i 0
    rw [List.getD_eq_getElem _ _ (hDlen.symm ▸ hik)]
    exact hlow i hik
  have hrow_eq : ∀ i ∈ Finset.range k, (YoungDiagram.ofPartition q).rowLen i = k - i := by
    have heq_sum : ∑ i ∈ Finset.range k, (k - i) =
        ∑ i ∈ Finset.range k, (YoungDiagram.ofPartition q).rowLen i :=
      hstair_sum.symm.trans (hn.symm.trans (hDsum.symm.trans hDsum_eq))
    exact fun i hi ↦ ((Finset.sum_eq_sum_iff_of_le hrow_ge).mp heq_sum i hi).symm
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_staircase]
  split_ifs with hik
  · exact hrow_eq i (Finset.mem_range.mpr hik)
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      (by rw [YoungDiagram.colLen_zero_ofPartition]; exact Nat.not_lt.mp hik)

/-- A positive integer `n` admits a unique staircase partition if and only if `n` is a triangular
number. -/
theorem existsUnique_isStaircase_iff_isTriangularNumber {n : ℕ} (hn : 0 < n) :
    (∃! p : n.Partition, IsStaircase p) ↔ IsTriangularNumber n := by
  constructor
  · rintro ⟨p, hp, -⟩
    rcases hp.eq_staircase_of_card_parts with ⟨hr, -, htri⟩
    exact ⟨p.parts.card, hr, htri⟩
  · rintro ⟨r, -, hnr⟩
    have hr : 1 ≤ r := by
      by_contra! hr0
      interval_cases r
      simp [triangularNumber_zero] at hnr
      omega
    subst hnr
    refine ⟨staircasePartition r, isStaircase_staircasePartition hr, fun q hq ↦ ?_⟩
    rcases hq.eq_staircase_of_card_parts with ⟨-, hqdiag, hqtri⟩
    have hkr : q.parts.card = r := triangularNumber_injective hqtri.symm
    apply YoungDiagram.ofPartition_injective
    rw [hqdiag, hkr, ofPartition_staircasePartition]

/-- Among all distinct-parts partitions of `n`, a staircase partition `p : n.Partition` has the
maximum number of parts. -/
theorem IsStaircase.card_parts_ge_of_nodup {n : ℕ} {p q : n.Partition} (hp : IsStaircase p)
    (hq : q.parts.Nodup) : q.parts.card ≤ p.parts.card := by
  rcases hp.eq_staircase_of_card_parts with ⟨-, -, hntri⟩
  have hle : triangularNumber q.parts.card ≤ triangularNumber p.parts.card :=
    hntri ▸ triangularNumber_card_parts_le_of_nodup hq
  exact strictMono_triangularNumber.le_iff_le.mp hle

/-- A distinct-parts partition `q : n.Partition` has the same length as a staircase partition
`p : n.Partition` if and only if `q = p`. -/
theorem IsStaircase.card_parts_eq_iff_of_nodup {n : ℕ} {p q : n.Partition} (hp : IsStaircase p)
    (hq : q.parts.Nodup) : q.parts.card = p.parts.card ↔ q = p := by
  refine ⟨fun hlen ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases hp.eq_staircase_of_card_parts with ⟨-, hpdiag, hntri⟩
  have hqn : n = triangularNumber q.parts.card := by rwa [hlen]
  have hqdiag := ofPartition_eq_staircase_of_nodup_of_eq_triangularNumber hq hqn
  apply YoungDiagram.ofPartition_injective
  rw [hqdiag, hlen, hpdiag]

/-- Formal power series generating function for triangular numbers:
`(1 - X) ^ 3 * ∑_{r ≥ 0} triangularNumber r * X ^ r = X` over any commutative ring `R`. -/
theorem one_sub_X_cubed_mul_triangularPowerSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X : R⟦X⟧) ^ 3 * PowerSeries.mk (fun r ↦ (triangularNumber r : R)) =
      PowerSeries.X := by
  have hmul : ∀ f : R⟦X⟧, ∀ n : ℕ,
      PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
        PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
    intro f n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
  have hmul0 : ∀ f : R⟦X⟧,
      PowerSeries.coeff 0 ((1 - PowerSeries.X) * f) = PowerSeries.coeff 0 f := by
    intro f
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set F : R⟦X⟧ := PowerSeries.mk (fun r ↦ (triangularNumber r : R))
  have h1 : (1 - PowerSeries.X) * F = PowerSeries.mk (fun r ↦ (r : R)) := by
    ext n
    cases n with
    | zero =>
      rw [hmul0, PowerSeries.coeff_mk, PowerSeries.coeff_mk, triangularNumber_zero, Nat.cast_zero]
    | succ m =>
      rw [hmul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        triangularNumber_succ, Nat.cast_add, add_sub_cancel_left]
  have h2 : (1 - PowerSeries.X) * PowerSeries.mk (fun r ↦ (r : R)) =
      PowerSeries.mk (fun r ↦ if r = 0 then (0 : R) else 1) := by
    ext n
    cases n with
    | zero =>
      rw [hmul0, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp
    | succ m =>
      rw [hmul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp
  have h3 : (1 - PowerSeries.X) * PowerSeries.mk (fun r ↦ if r = 0 then (0 : R) else 1) =
      PowerSeries.X := by
    ext n
    cases n with
    | zero =>
      rw [hmul0, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X]
      simp
    | succ m =>
      rw [hmul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      cases m with
      | zero => simp
      | succ k => simp
  calc
    (1 - PowerSeries.X : R⟦X⟧) ^ 3 * F =
        (1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) * F)) := by ring
    _ = PowerSeries.X := by rw [h1, h2, h3]

/-- Analytic generating function for triangular numbers over `ℂ`: for `‖z‖ < 1`,
`∑_{r ≥ 0} triangularNumber r * z ^ r = z / (1 - z) ^ 3`. -/
theorem hasSum_triangularNumber_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun r : ℕ ↦ (triangularNumber r : ℂ) * z ^ r) (z / (1 - z) ^ 3) := by
  have hbase : HasSum (fun n : ℕ ↦ ((n + 2).choose 2 : ℂ) * z ^ n) (1 / (1 - z) ^ 3) :=
    hasSum_choose_mul_geometric_of_norm_lt_one 2 hz
  have hmul : HasSum (fun n : ℕ ↦ z * (((n + 2).choose 2 : ℂ) * z ^ n))
      (z * (1 / (1 - z) ^ 3)) := hbase.mul_left z
  have hshift : HasSum (fun r : ℕ ↦ (triangularNumber (r + 1) : ℂ) * z ^ (r + 1))
      (z / (1 - z) ^ 3) := by
    convert hmul using 1
    · ext r
      rw [triangularNumber_def]
      ring
    · ring
  rw [← hasSum_nat_add_iff' 1]
  simpa [triangularNumber_zero] using hshift

/-! ### 2. Ferrers Grid Graphs, Anti-Diagonal Layers, and Edge-Missing Polynomials -/

/-- The ambient planar square grid graph on `ℕ × ℕ`, pulled back from the canonical planar grid
`Combinatorics.Grid.gridGraphZ2` via `Prod.map Nat.cast Nat.cast`. -/
def natGridGraph : SimpleGraph (ℕ × ℕ) :=
  Combinatorics.Grid.gridGraphZ2.comap (Prod.map Nat.cast Nat.cast)

/-- Definitional formula for `natGridGraph`. -/
theorem natGridGraph_def :
    natGridGraph = Combinatorics.Grid.gridGraphZ2.comap (Prod.map Nat.cast Nat.cast) :=
  rfl

/-- Decidability of adjacency in `natGridGraph`. -/
instance instDecidableRelNatGridGraphAdj : DecidableRel natGridGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1))

/-- Characterization of adjacency in `natGridGraph`. -/
@[simp, grind =]
theorem natGridGraph_adj_iff {u v : ℕ × ℕ} :
    natGridGraph.Adj u v ↔ ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 :=
  Iff.rfl

/-- Explicit coordinate step characterization of `natGridGraph.Adj`. -/
theorem natGridGraph_adj_iff_step {u v : ℕ × ℕ} :
    natGridGraph.Adj u v ↔
      (u.2 = v.2 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
        (u.1 = v.1 ∧ (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2)) := by
  rw [natGridGraph_adj_iff]
  omega

/-- The Ferrers box graph on the cells of a Young diagram `μ`, induced from `natGridGraph`. -/
def ferrersGraph (μ : YoungDiagram) : SimpleGraph μ :=
  natGridGraph.comap Subtype.val

/-- Definitional formula for `ferrersGraph`. -/
theorem ferrersGraph_def (μ : YoungDiagram) :
    ferrersGraph μ = natGridGraph.comap Subtype.val :=
  rfl

/-- Decidability of adjacency in `ferrersGraph μ`. -/
instance instDecidableRelFerrersGraphAdj (μ : YoungDiagram) :
    DecidableRel (ferrersGraph μ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (natGridGraph.Adj u.1 v.1))

/-- Characterization of adjacency in `ferrersGraph μ`. -/
@[simp, grind =]
theorem ferrersGraph_adj_iff {μ : YoungDiagram} {u v : μ} :
    (ferrersGraph μ).Adj u v ↔
      ((u.1.1 : ℤ) - v.1.1).natAbs + ((u.1.2 : ℤ) - v.1.2).natAbs = 1 :=
  Iff.rfl

/-- `ferrersSubgraph μ` is the induced subgraph of `natGridGraph` on the cell set `(μ : Set _)`. -/
def ferrersSubgraph (μ : YoungDiagram) : natGridGraph.Subgraph :=
  (⊤ : natGridGraph.Subgraph).induce (μ : Set (ℕ × ℕ))

/-- Definitional formula for `ferrersSubgraph`. -/
theorem ferrersSubgraph_def (μ : YoungDiagram) :
    ferrersSubgraph μ = (⊤ : natGridGraph.Subgraph).induce (μ : Set (ℕ × ℕ)) :=
  rfl

/-- The vertex set of `ferrersSubgraph μ` is `(μ : Set (ℕ × ℕ))`. -/
@[simp, grind =]
theorem verts_ferrersSubgraph (μ : YoungDiagram) :
    (ferrersSubgraph μ).verts = (μ : Set (ℕ × ℕ)) :=
  rfl

/-- Adjacency in `ferrersSubgraph μ`. -/
@[simp, grind =]
theorem ferrersSubgraph_adj_iff {μ : YoungDiagram} {u v : ℕ × ℕ} :
    (ferrersSubgraph μ).Adj u v ↔ u ∈ μ ∧ v ∈ μ ∧ natGridGraph.Adj u v := by
  simp [ferrersSubgraph_def]

/-- `ferrersSubgraph μ` is an induced subgraph of `natGridGraph`. -/
theorem isInduced_ferrersSubgraph (μ : YoungDiagram) :
    (ferrersSubgraph μ).IsInduced := by
  intro u hu v hv hadj
  exact ferrersSubgraph_adj_iff.mpr ⟨hu, hv, hadj⟩

/-- Canonical graph isomorphism between `(ferrersSubgraph μ).coe` and `ferrersGraph μ`. -/
def ferrersSubgraphCoeIso (μ : YoungDiagram) :
    (ferrersSubgraph μ).coe ≃g ferrersGraph μ where
  toFun c := ⟨c.1, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    exact ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩

/-- Forward evaluation of `ferrersSubgraphCoeIso`. -/
@[grind =]
theorem ferrersSubgraphCoeIso_apply (μ : YoungDiagram) (c : (ferrersSubgraph μ).verts) :
    ((ferrersSubgraphCoeIso μ c : μ) : ℕ × ℕ) = c.1 :=
  rfl

/-- Inverse evaluation of `ferrersSubgraphCoeIso`. -/
@[grind =]
theorem ferrersSubgraphCoeIso_symm_apply (μ : YoungDiagram) (c : μ) :
    ((ferrersSubgraphCoeIso μ).symm c : ℕ × ℕ) = c.1 :=
  rfl

/-- Inclusion of `ferrersSubgraph` corresponds to containment of Young diagrams. -/
@[simp, grind =]
theorem ferrersSubgraph_le_iff {μ ν : YoungDiagram} :
    ferrersSubgraph μ ≤ ferrersSubgraph ν ↔ μ ≤ ν := by
  constructor
  · intro h c hc
    exact h.1 hc
  · intro h
    exact SimpleGraph.Subgraph.induce_mono_right h

/-- Injectivity of `ferrersSubgraph`. -/
theorem ferrersSubgraph_injective : Function.Injective ferrersSubgraph :=
  fun _ _ h ↦ le_antisymm (ferrersSubgraph_le_iff.mp h.le) (ferrersSubgraph_le_iff.mp h.ge)

/-- Strict inclusion of `ferrersSubgraph` corresponds to strict containment of Young diagrams. -/
@[simp, grind =]
theorem ferrersSubgraph_lt_iff {μ ν : YoungDiagram} :
    ferrersSubgraph μ < ferrersSubgraph ν ↔ μ < ν := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, ferrersSubgraph_le_iff, ferrersSubgraph_le_iff]

/-- The Ferrers box graph $B_p$ associated with an integer partition `p : n.Partition`. -/
abbrev partitionGraph {n : ℕ} (p : n.Partition) : SimpleGraph (YoungDiagram.ofPartition p) :=
  ferrersGraph (YoungDiagram.ofPartition p)

/-- Definitional formula for `partitionGraph`. -/
theorem partitionGraph_def {n : ℕ} (p : n.Partition) :
    partitionGraph p = ferrersGraph (YoungDiagram.ofPartition p) :=
  rfl

/-- The staircase Ferrers graph $B_{(ℓ, ℓ-1, \dots, 1)}$ on `YoungDiagram.staircase ℓ`. -/
abbrev staircaseGraph (ℓ : ℕ) : SimpleGraph (YoungDiagram.staircase ℓ) :=
  ferrersGraph (YoungDiagram.staircase ℓ)

/-- Definitional formula for `staircaseGraph`. -/
theorem staircaseGraph_def (ℓ : ℕ) :
    staircaseGraph ℓ = ferrersGraph (YoungDiagram.staircase ℓ) :=
  rfl

/-- Canonical graph isomorphism between `partitionGraph p` and `staircaseGraph ℓ` whenever
`YoungDiagram.ofPartition p = YoungDiagram.staircase ℓ`. -/
def partitionGraphIsoStaircaseGraph {n ℓ : ℕ} (p : n.Partition)
    (hp : YoungDiagram.ofPartition p = YoungDiagram.staircase ℓ) :
    partitionGraph p ≃g staircaseGraph ℓ where
  toFun c := ⟨c.1, hp ▸ c.2⟩
  invFun c := ⟨c.1, hp.symm ▸ c.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `partitionGraphIsoStaircaseGraph`. -/
@[simp, grind =]
theorem partitionGraphIsoStaircaseGraph_apply {n ℓ : ℕ} (p : n.Partition)
    (hp : YoungDiagram.ofPartition p = YoungDiagram.staircase ℓ) (c : YoungDiagram.ofPartition p) :
    ((partitionGraphIsoStaircaseGraph p hp c : YoungDiagram.staircase ℓ) : ℕ × ℕ) = c.1 :=
  rfl

/-- Cell membership in `YoungDiagram.staircase ℓ`: `(a, b) ∈ staircase ℓ ↔ a + b < ℓ`. -/
@[scoped simp, scoped grind =]
theorem mem_staircase_iff {ℓ a b : ℕ} :
    (a, b) ∈ YoungDiagram.staircase ℓ ↔ a + b < ℓ := by
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_staircase]
  split_ifs <;> omega

/-- The `i`-th anti-diagonal vertex subset $V_i$ (`1 ≤ i ≤ ℓ`) of `staircaseGraph ℓ`, consisting of
all cells `(a, b) ∈ YoungDiagram.staircase ℓ` with `a + b + i = ℓ` (`a + b = ℓ - i`). -/
def diagonalLayer (ℓ i : ℕ) : Finset (YoungDiagram.staircase ℓ) :=
  Finset.univ.filter fun c ↦ 1 ≤ i ∧ i ≤ ℓ ∧ c.1.1 + c.1.2 + i = ℓ

/-- Definitional formula for `diagonalLayer`. -/
theorem diagonalLayer_def (ℓ i : ℕ) :
    diagonalLayer ℓ i = Finset.univ.filter fun c ↦ 1 ≤ i ∧ i ≤ ℓ ∧ c.1.1 + c.1.2 + i = ℓ :=
  rfl

/-- Membership characterization for `diagonalLayer`. -/
@[simp, grind =]
theorem mem_diagonalLayer_iff {ℓ i : ℕ} {c : YoungDiagram.staircase ℓ} :
    c ∈ diagonalLayer ℓ i ↔ 1 ≤ i ∧ i ≤ ℓ ∧ c.1.1 + c.1.2 + i = ℓ := by
  simp [diagonalLayer_def]

/-- Outside `1 ≤ i ≤ ℓ`, `diagonalLayer ℓ i` is empty. -/
theorem diagonalLayer_eq_empty_of_not_mem {ℓ i : ℕ} (hi : ¬ (1 ≤ i ∧ i ≤ ℓ)) :
    diagonalLayer ℓ i = ∅ := by
  ext c
  rw [mem_diagonalLayer_iff]
  simp only [Finset.notMem_empty, iff_false]
  omega

/-- Exact cardinality of the `i`-th anti-diagonal layer: `|V_i| = ℓ + 1 - i` for `1 ≤ i ≤ ℓ`. -/
@[simp, grind =]
theorem card_diagonalLayer {ℓ i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
    (diagonalLayer ℓ i).card = ℓ + 1 - i := by
  rw [← Finset.card_range (ℓ + 1 - i)]
  refine Finset.card_nbij (fun c : YoungDiagram.staircase ℓ ↦ c.1.1)
    (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun a ha ↦ ?_)
  · simp only [Finset.mem_coe, mem_diagonalLayer_iff] at hc
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · simp only [Finset.mem_coe, mem_diagonalLayer_iff] at hc₁ hc₂
    apply Subtype.ext
    ext
    · exact heq
    · dsimp at heq; omega
  · simp only [Finset.coe_range, Set.mem_Iio] at ha
    have hmem : (a, ℓ - i - a) ∈ YoungDiagram.staircase ℓ := by
      rw [mem_staircase_iff]
      omega
    refine ⟨⟨(a, ℓ - i - a), hmem⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, mem_diagonalLayer_iff]
    exact ⟨hi1, hi2, by omega⟩

/-- Distinct anti-diagonal layers of `staircaseGraph ℓ` are disjoint. -/
theorem disjoint_diagonalLayer {ℓ i j : ℕ} (hij : i ≠ j) :
    Disjoint (diagonalLayer ℓ i) (diagonalLayer ℓ j) := by
  rw [Finset.disjoint_left]
  intro c hci hcj
  rw [mem_diagonalLayer_iff] at hci hcj
  omega

/-- Pairwise disjointness of the family `diagonalLayer ℓ`. -/
theorem pairwiseDisjoint_diagonalLayer (ℓ : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (diagonalLayer ℓ) :=
  fun _ _ _ _ hij ↦ disjoint_diagonalLayer hij

/-- The anti-diagonal layers `diagonalLayer ℓ i` for `1 ≤ i ≤ ℓ` partition the vertex set of
`staircaseGraph ℓ`. -/
@[simp]
theorem biUnion_diagonalLayer (ℓ : ℕ) :
    (Finset.Icc 1 ℓ).biUnion (diagonalLayer ℓ) = Finset.univ := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_diagonalLayer_iff, Finset.mem_univ, iff_true]
  have hc : c.1.1 + c.1.2 < ℓ := mem_staircase_iff.mp c.2
  exact ⟨ℓ - (c.1.1 + c.1.2), ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

/-- Every anti-diagonal layer `diagonalLayer ℓ i` is an independent set in `staircaseGraph ℓ`. -/
theorem isIndepSet_diagonalLayer (ℓ i : ℕ) :
    (staircaseGraph ℓ).IsIndepSet (diagonalLayer ℓ i : Set (YoungDiagram.staircase ℓ)) := by
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, mem_diagonalLayer_iff] at hu hv
  rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    at hadj
  rcases hadj with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega

/-- Every edge of `staircaseGraph ℓ` connects a vertex in `diagonalLayer ℓ i` to a vertex in
`diagonalLayer ℓ (i + 1)` (or vice versa) for some `1 ≤ i ≤ ℓ - 1`. -/
theorem staircaseGraph_adj_diagonalLayer {ℓ : ℕ} {u v : YoungDiagram.staircase ℓ}
    (hadj : (staircaseGraph ℓ).Adj u v) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ ℓ ∧
      ((u ∈ diagonalLayer ℓ i ∧ v ∈ diagonalLayer ℓ (i + 1)) ∨
        (v ∈ diagonalLayer ℓ i ∧ u ∈ diagonalLayer ℓ (i + 1))) := by
  have hu : u.1.1 + u.1.2 < ℓ := mem_staircase_iff.mp u.2
  have hv : v.1.1 + v.1.2 < ℓ := mem_staircase_iff.mp v.2
  rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
    at hadj
  rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · refine ⟨ℓ - (v.1.1 + v.1.2), by omega, by omega, Or.inr ⟨?_, ?_⟩⟩ <;>
      rw [mem_diagonalLayer_iff] <;> omega
  · refine ⟨ℓ - (u.1.1 + u.1.2), by omega, by omega, Or.inl ⟨?_, ?_⟩⟩ <;>
      rw [mem_diagonalLayer_iff] <;> omega
  · refine ⟨ℓ - (v.1.1 + v.1.2), by omega, by omega, Or.inr ⟨?_, ?_⟩⟩ <;>
      rw [mem_diagonalLayer_iff] <;> omega
  · refine ⟨ℓ - (u.1.1 + u.1.2), by omega, by omega, Or.inl ⟨?_, ?_⟩⟩ <;>
      rw [mem_diagonalLayer_iff] <;> omega

/-- The finite set of edges of `staircaseGraph ℓ` between `diagonalLayer ℓ i` and
`diagonalLayer ℓ (i + 1)`. -/
def interLayerEdges (ℓ i : ℕ) : Finset (Sym2 (YoungDiagram.staircase ℓ)) :=
  (((diagonalLayer ℓ i) ×ˢ (diagonalLayer ℓ (i + 1))).filter
    fun p ↦ (staircaseGraph ℓ).Adj p.1 p.2).image fun p ↦ s(p.1, p.2)

/-- Definitional formula for `interLayerEdges`. -/
theorem interLayerEdges_def (ℓ i : ℕ) :
    interLayerEdges ℓ i =
      (((diagonalLayer ℓ i) ×ˢ (diagonalLayer ℓ (i + 1))).filter
        fun p ↦ (staircaseGraph ℓ).Adj p.1 p.2).image fun p ↦ s(p.1, p.2) :=
  rfl

/-- Membership characterization for `interLayerEdges`. -/
@[simp, grind =]
theorem mem_interLayerEdges_iff {ℓ i : ℕ} {e : Sym2 (YoungDiagram.staircase ℓ)} :
    e ∈ interLayerEdges ℓ i ↔
      ∃ u ∈ diagonalLayer ℓ i, ∃ v ∈ diagonalLayer ℓ (i + 1),
        (staircaseGraph ℓ).Adj u v ∧ s(u, v) = e := by
  simp only [interLayerEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  tauto

/-- For `1 ≤ i` and `i + 1 ≤ ℓ`, there are `2 * (ℓ - i)` edges between `V_i` and `V_{i + 1}`. -/
theorem card_interLayerEdges_staircaseGraph {ℓ i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ ℓ) :
    (interLayerEdges ℓ i).card = 2 * (ℓ - i) := by
  have hinj : Set.InjOn (fun p : YoungDiagram.staircase ℓ × YoungDiagram.staircase ℓ ↦ s(p.1, p.2))
      (((diagonalLayer ℓ i ×ˢ diagonalLayer ℓ (i + 1)).filter
        fun p ↦ (staircaseGraph ℓ).Adj p.1 p.2) : Set _) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.coe_filter, Finset.mem_product, mem_diagonalLayer_iff, Set.mem_ofPred_eq]
      at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hu₁ : u₁.1.1 + u₁.1.2 + i = ℓ := h₁.1.1.2.2
      have hv₁ : u₁.1.1 + u₁.1.2 + (i + 1) = ℓ := h₂.1.2.2.2
      omega
  rw [interLayerEdges_def, Finset.card_image_of_injOn hinj,
    show 2 * (ℓ - i) = (Finset.range (ℓ - i) ×ˢ (Finset.univ : Finset Bool)).card by
      simp [mul_comm]]
  refine Finset.card_nbij
    (fun p : YoungDiagram.staircase ℓ × YoungDiagram.staircase ℓ ↦
      (p.2.1.1, decide (p.1.1.1 = p.2.1.1 + 1)))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun ⟨a, b⟩ hq ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_product, mem_diagonalLayer_iff, Set.mem_ofPred_eq]
      at hp
    simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
      Set.mem_univ, and_true]
    omega
  · simp only [Finset.coe_filter, Finset.mem_product, mem_diagonalLayer_iff, ferrersGraph_def,
      SimpleGraph.comap_adj, natGridGraph_adj_iff_step, Set.mem_ofPred_eq] at hp₁ hp₂
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hv1, hdir⟩
    rw [decide_eq_decide] at hdir
    have hv : p₁.2 = p₂.2 := Subtype.ext (Prod.ext hv1 (by omega))
    have hu1 : p₁.1.1.1 = p₂.1.1.1 := by
      rcases hp₁.2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
        rcases hp₂.2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
    exact Prod.ext (Subtype.ext (Prod.ext hu1 (by omega))) hv
  · simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
      Set.mem_univ, and_true] at hq
    let b_coord := ℓ - (i + 1) - a
    let v : YoungDiagram.staircase ℓ := ⟨(a, b_coord), mem_staircase_iff.mpr (by omega)⟩
    cases b with
    | false =>
      let u : YoungDiagram.staircase ℓ := ⟨(a, b_coord + 1), mem_staircase_iff.mpr (by omega)⟩
      refine ⟨(u, v), ?_, by simp [u, v]⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_diagonalLayer_iff,
        mem_diagonalLayer_iff]
      refine ⟨⟨⟨hi1, by omega, by dsimp [u, b_coord]; omega⟩,
        ⟨by omega, hi2, by dsimp [v, b_coord]; omega⟩⟩, ?_⟩
      rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    | true =>
      let u : YoungDiagram.staircase ℓ := ⟨(a + 1, b_coord), mem_staircase_iff.mpr (by omega)⟩
      refine ⟨(u, v), ?_, by simp [u, v]⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_diagonalLayer_iff,
        mem_diagonalLayer_iff]
      refine ⟨⟨⟨hi1, by omega, by dsimp [u, b_coord]; omega⟩,
        ⟨by omega, hi2, by dsimp [v, b_coord]; omega⟩⟩, ?_⟩
      rw [staircaseGraph_def, ferrersGraph_def, SimpleGraph.comap_adj, natGridGraph_adj_iff_step]
      exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- The edge set of `staircaseGraph ℓ` is the disjoint union of `interLayerEdges ℓ i` for
`1 ≤ i ≤ ℓ - 1`. -/
theorem biUnion_interLayerEdges_eq_edgeFinset (ℓ : ℕ) :
    (Finset.Icc 1 (ℓ - 1)).biUnion (interLayerEdges ℓ) = (staircaseGraph ℓ).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_interLayerEdges_iff,
      SimpleGraph.mem_edgeFinset]
    rw [SimpleGraph.mem_edgeSet]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨i, -, u', -, v', -, hadj, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · obtain ⟨i, hi1, hi2, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := staircaseGraph_adj_diagonalLayer hadj
      · exact ⟨i, ⟨hi1, by omega⟩, u, hu, v, hv, hadj, rfl⟩
      · exact ⟨i, ⟨hi1, by omega⟩, v, hv, u, hu, hadj.symm, Sym2.eq_swap⟩

/-- Distinct inter-layer edge sets `interLayerEdges ℓ i` are disjoint. -/
theorem disjoint_interLayerEdges {ℓ i j : ℕ} (hij : i ≠ j) :
    Disjoint (interLayerEdges ℓ i) (interLayerEdges ℓ j) := by
  rw [Finset.disjoint_left]
  intro e hei hej
  rcases mem_interLayerEdges_iff.mp hei with ⟨u₁, hu₁, v₁, hv₁, -, rfl⟩
  rcases mem_interLayerEdges_iff.mp hej with ⟨u₂, hu₂, v₂, hv₂, -, heq⟩
  rw [mem_diagonalLayer_iff] at hu₁ hv₁ hu₂ hv₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The edge-missing polynomial $P_\ell(e) = \sum_{k=1}^\ell (\ell + 1 - k) e^{\ell - k}$ in
`Polynomial ℤ`. -/
noncomputable def edgeMissingPoly (ℓ : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc 1 ℓ, Polynomial.C (ℓ + 1 - k : ℤ) * Polynomial.X ^ (ℓ - k)

/-- Definitional formula for `edgeMissingPoly`. -/
theorem edgeMissingPoly_def (ℓ : ℕ) :
    edgeMissingPoly ℓ =
      ∑ k ∈ Finset.Icc 1 ℓ, Polynomial.C (ℓ + 1 - k : ℤ) * Polynomial.X ^ (ℓ - k) :=
  rfl

/-- At `ℓ = 0`, `edgeMissingPoly 0 = 0`. -/
@[simp, grind =]
theorem edgeMissingPoly_zero : edgeMissingPoly 0 = 0 := by
  simp [edgeMissingPoly_def]

/-- Coefficient formula for `edgeMissingPoly ℓ`: the degree-`d` coefficient is `d + 1` if `d < ℓ`
and `0` otherwise. -/
@[simp, grind =]
theorem coeff_edgeMissingPoly {ℓ d : ℕ} :
    (edgeMissingPoly ℓ).coeff d = if d < ℓ then (d + 1 : ℤ) else 0 := by
  rw [edgeMissingPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · have hmem : ℓ - d ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (ℓ - d)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d = ℓ - (ℓ - d)) h]; omega
    · intro k hk hne; rw [Finset.mem_Icc] at hk
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (by omega))
    · intro hnot; exact False.elim (hnot hmem)
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hd (by omega))

/-- At `ℓ = 1`, `edgeMissingPoly 1 = 1`. -/
@[simp, grind =]
theorem edgeMissingPoly_one : edgeMissingPoly 1 = 1 := by
  ext d; rw [coeff_edgeMissingPoly, Polynomial.coeff_one]; rcases d with _ | d <;> simp

/-- Recurrence `edgeMissingPoly (ℓ + 1) = edgeMissingPoly ℓ + C (ℓ + 1) * X ^ ℓ`. -/
theorem edgeMissingPoly_succ (ℓ : ℕ) :
    edgeMissingPoly (ℓ + 1) =
      edgeMissingPoly ℓ + Polynomial.C (ℓ + 1 : ℤ) * Polynomial.X ^ ℓ := by
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_edgeMissingPoly,
    coeff_edgeMissingPoly]
  split_ifs <;> omega

/-- Benchmark check for `ℓ = 6`:
`edgeMissingPoly 6 = 6 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1`. -/
theorem edgeMissingPoly_six :
    edgeMissingPoly 6 =
      6 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  ext d
  simp only [coeff_edgeMissingPoly, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  rcases d with _ | _ | _ | _ | _ | _ | d <;> simp

/-- Evaluating `edgeMissingPoly ℓ` at `0` yields `1` for every `ℓ ≥ 1`. -/
@[simp]
theorem eval_zero_edgeMissingPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (edgeMissingPoly ℓ).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_edgeMissingPoly,
    ite_eq_left_iff.mpr fun h ↦ absurd hℓ (by omega)]
  simp

/-- Counterexample to the printed univariate-denominator formula at `e = 0, z = 1/3` over `ℚ`:
the series `∑_{ℓ ≥ 2} P_ℓ(0) * (1/3)^ℓ` converges to `1/6`. -/
theorem hasSum_edgeMissingPoly_eval_zero_one_third :
    HasSum
      (fun ℓ : ℕ ↦
        if 2 ≤ ℓ then (((edgeMissingPoly ℓ).eval 0 : ℤ) : ℚ) * (1 / 3 : ℚ) ^ ℓ else 0)
      (1 / 6 : ℚ) := by
  have hnorm : ‖(1 / 3 : ℚ)‖ < 1 := by
    rw [← Rat.norm_cast_real]; push_cast; rw [Real.norm_eq_abs]; norm_num
  have hmul := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (1 / 9 : ℚ)
  rw [← hasSum_nat_add_iff' 2]
  have hinit : ∑ i ∈ Finset.range 2,
      (if 2 ≤ i then (((edgeMissingPoly i).eval 0 : ℤ) : ℚ) * (1 / 3 : ℚ) ^ i else 0) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hinit, sub_zero]
  convert hmul using 1
  · ext n
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ n + 2) h,
      eval_zero_edgeMissingPoly (by omega)]
    push_cast; ring
  · norm_num

/-- At `e = 0, z = 1/3` over `ℚ`, the edge-missing polynomial series `∑_{ℓ ≥ 2} P_ℓ(e) z^ℓ` does
not sum to `z / ((1 - e) * (1 - e * z)^2) = 1/3`. -/
theorem not_hasSum_edgeMissingPoly_eval_zero_printed_rhs :
    ¬ HasSum
      (fun ℓ : ℕ ↦
        if 2 ≤ ℓ then (((edgeMissingPoly ℓ).eval 0 : ℤ) : ℚ) * (1 / 3 : ℚ) ^ ℓ else 0)
      ((1 / 3 : ℚ) / ((1 - 0) * (1 - 0 * (1 / 3 : ℚ)) ^ 2)) := by
  intro hbad
  have heq := hasSum_edgeMissingPoly_eval_zero_one_third.unique hbad
  norm_num at heq

/-- Over `Polynomial ℤ`, multiplying `∑_{ℓ ≥ 2} P_ℓ(e) z^ℓ` by `(1 - e)(1 - e z)^2` in
`(Polynomial ℤ)⟦X⟧` does not equal `z`. -/
theorem edgeMissingPowerSeries_two_le_mul_ne_printed_rhs :
    ((1 - PowerSeries.C (Polynomial.X : Polynomial ℤ)) *
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ 2 *
        PowerSeries.mk (fun ℓ ↦ if 2 ≤ ℓ then edgeMissingPoly ℓ else 0) :
          (Polynomial ℤ)⟦X⟧) ≠ PowerSeries.X := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  have hcoeff : PowerSeries.coeff 1
      (((1 - PowerSeries.C (Polynomial.X : Polynomial ℤ)) *
          (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ 2) *
        PowerSeries.mk (fun ℓ ↦ if 2 ≤ ℓ then edgeMissingPoly ℓ else 0)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    simp [PowerSeries.coeff_mk, show ¬ (2 ≤ p.2) by omega]
  rw [hcoeff, PowerSeries.coeff_one_X] at h1
  exact zero_ne_one h1

/-- Sharp repaired bivariate formal power series generating function starting at `ℓ = 1`:
`(1 - z) * (1 - e z)^2 * ∑_{ℓ ≥ 1} P_ℓ(e) z^ℓ = z` in `(Polynomial ℤ)⟦X⟧`, where `e = C X` is the
coefficient-ring variable and `z = X` is the formal power series variable. -/
theorem one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_one_le :
    ((1 - PowerSeries.X) *
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ 2 *
        PowerSeries.mk (fun ℓ ↦ if 1 ≤ ℓ then edgeMissingPoly ℓ else 0) :
          (Polynomial ℤ)⟦X⟧) = PowerSeries.X := by
  set F : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk (fun ℓ ↦ if 1 ≤ ℓ then edgeMissingPoly ℓ else 0)
  let Z : (Polynomial ℤ)⟦X⟧ := PowerSeries.X
  let E : Polynomial ℤ := Polynomial.X
  have h1X_zero : ∀ G : (Polynomial ℤ)⟦X⟧,
      PowerSeries.coeff 0 ((1 - Z) * G) = PowerSeries.coeff 0 G := fun G ↦ by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1X_succ : ∀ G : (Polynomial ℤ)⟦X⟧, ∀ n : ℕ,
      PowerSeries.coeff (n + 1) ((1 - Z) * G) =
        PowerSeries.coeff (n + 1) G - PowerSeries.coeff n G := fun G n ↦ by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
  have heX_zero : ∀ G : (Polynomial ℤ)⟦X⟧,
      PowerSeries.coeff 0 ((1 - PowerSeries.C E * Z) * G) = PowerSeries.coeff 0 G := fun G ↦ by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (Z * G), map_mul, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, sub_zero]
  have heX_succ : ∀ G : (Polynomial ℤ)⟦X⟧, ∀ n : ℕ,
      PowerSeries.coeff (n + 1) ((1 - PowerSeries.C E * Z) * G) =
        PowerSeries.coeff (n + 1) G - E * PowerSeries.coeff n G := fun G n ↦ by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hstep1 : (1 - Z) * F =
      PowerSeries.mk
        (fun ℓ ↦ if 1 ≤ ℓ then Polynomial.C (ℓ : ℤ) * E ^ (ℓ - 1) else 0) := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => rw [h1X_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp
    | succ m =>
      rw [h1X_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases m with _ | k
      · simp
      · simp only [show 1 ≤ k + 1 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
          Nat.add_sub_cancel, edgeMissingPoly_succ (k + 1), E]
        push_cast; ring
  have hstep2 : (1 - PowerSeries.C E * Z) *
      PowerSeries.mk
        (fun ℓ ↦ if 1 ≤ ℓ then Polynomial.C (ℓ : ℤ) * E ^ (ℓ - 1) else 0) =
      PowerSeries.mk (fun ℓ ↦ if 1 ≤ ℓ then E ^ (ℓ - 1) else 0) := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => rw [heX_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp
    | succ m =>
      rw [heX_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases m with _ | k
      · simp
      · simp only [show 1 ≤ k + 1 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
  have hstep3 : (1 - PowerSeries.C E * Z) *
      PowerSeries.mk (fun ℓ ↦ if 1 ≤ ℓ then E ^ (ℓ - 1) else 0) = Z := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => rw [heX_zero, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X]; simp
    | succ m =>
      rw [heX_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
      rcases m with _ | k
      · simp
      · simp only [show 1 ≤ k + 1 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
          Nat.add_sub_cancel, Nat.add_eq_right, Nat.succ_ne_zero]
        ring
  calc
    (1 - Z) * (1 - PowerSeries.C E * Z) ^ 2 * F =
        (1 - PowerSeries.C E * Z) * ((1 - PowerSeries.C E * Z) * ((1 - Z) * F)) := by ring
    _ = Z := by rw [hstep1, hstep2, hstep3]

/-- Sharp repaired bivariate formal power series generating function starting at `ℓ = 2`:
`(1 - z) * (1 - e z)^2 * ∑_{ℓ ≥ 2} P_ℓ(e) z^ℓ = z - (1 - z) * (1 - e z)^2 * z`. -/
theorem one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_two_le :
    ((1 - PowerSeries.X) *
        (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ 2 *
        PowerSeries.mk (fun ℓ ↦ if 2 ≤ ℓ then edgeMissingPoly ℓ else 0) :
          (Polynomial ℤ)⟦X⟧) =
      PowerSeries.X -
        (1 - PowerSeries.X) *
          (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) ^ 2 *
            PowerSeries.X := by
  have hsplit : (PowerSeries.mk (fun ℓ ↦ if 2 ≤ ℓ then edgeMissingPoly ℓ else 0) :
      (Polynomial ℤ)⟦X⟧) =
      PowerSeries.mk (fun ℓ ↦ if 1 ≤ ℓ then edgeMissingPoly ℓ else 0) - PowerSeries.X := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases n with _ | _ | k <;> simp [edgeMissingPoly_one]
  rw [hsplit, mul_sub, one_sub_X_mul_one_sub_C_X_mul_X_sq_mul_edgeMissingPowerSeries_one_le]

end Papers.arxiv_2310_17613

