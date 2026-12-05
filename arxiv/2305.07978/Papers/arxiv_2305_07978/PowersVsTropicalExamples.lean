module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.PowersVsTropical
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Papers.arxiv_2305_07978.BellmanFordAndGraphDist
import Mathlib.Tactic.FinCases

/-!
# Concrete Examples and Counterexamples for Powers versus Tropical Powers

This module formalizes Example 1, Remark 1, and Remark 2 from
Section 2 ("Powers versus tropical powers") of Silvia Noschese and Lothar Reichel,
*Network analysis with the aid of the path length matrix* (`arXiv:2305.07978v1`):

1. **Example 1 (`\label{ex1}`, Figures 1–2, Equation `\eqref{plm}`)**:
   - The 5-vertex graph `graphG1` (`K_{2,3}` with bipartition `{0, 1}` and `{2, 3, 4}`,
     isomorphic via `graphG1Iso` to `completeBipartiteGraph (Fin 2) (Fin 3)`) and its adjacency
     matrix `matrixA1`, together with the 3-vertex graph `graphG2` (`P_3` with center `2` and
     leaves `0, 1`, isomorphic via `graphG2Iso` to `pathGraph 3`) and its adjacency matrix
     `matrixA2`.
   - Exact formulas for `matrixA1 ^ 2`, `matrixA1 ^ 3`, `matrixA2 ^ 2`, the path length matrices
     `pathLengthMatrix matrixA1 4` and `pathLengthMatrix matrixA2 2`, shortest-path counts
     `graphG1_shortest_path_card` (three shortest paths of length `2`) and
     `graphG2_shortest_path_card` (unique shortest path of length `2`), and strict communicability
     comparison `modifiedExp_matrixA2_lt_matrixA1`.
2. **Remark 1**:
   - Witnesses `exists_adjMatrix_pow_pos_and_succ_eq_zero` (on `Fin 5` via `graphG1`) and
     `exists_adjMatrix_pow_pos_and_succ_eq_zero_fin3` (on `Fin 3` via `graphG2`) showing that
     `(G.adjMatrix ℝ ^ kHat) i j > 0` for `1 ≤ kHat < n - 1` does not prevent
     `(G.adjMatrix ℝ ^ (kHat + 1)) i j = 0`.
3. **Remark 2 (weighted graphs)**:
   - `exists_weighted_remark_nnz`: Remark 1 continues to hold for genuinely weighted symmetric
     simple weight matrices (witnessed by `(2 : ℝ) • matrixA1`).
   - `weightedCounterexampleA`, `weightedCounterexampleA_properties`, and
     `exists_weighted_counterexample_prop1`: a 3-vertex undirected weighted simple graph with edge
     weights `0 ↔ 1` equal to `10` and `0 ↔ 2`, `1 ↔ 2` equal to `1` refuting Proposition 1 in
     the weighted setting (`kHat = 1` gives `(A ^ 1) 0 1 = 10 > 0`, whereas
     `pathLengthMatrix A 2 0 1 = 2`).

## Main declarations

- `matrixA1`, `matrixA1_def`, `matrixA1_apply`, `matrixA2`, `matrixA2_def`, `matrixA2_apply`
- `matrixA1_sq`, `matrixA1_cube`, `matrixA2_sq`, `modifiedExp_matrixA2_lt_matrixA1`
- `graphG1`, `graphG1_def`, `graphG1_adj`, `graphG2`, `graphG2_def`, `graphG2_adj`
- `graphG1_adjMatrix`, `graphG2_adjMatrix`, `graphG1Iso`, `graphG1Iso_apply`,
  `graphG1Iso_symm_apply_inl`, `graphG1Iso_symm_apply_inr`, `graphG2Iso`, `graphG2Iso_apply`,
  `graphG2Iso_symm_apply`
- `pathLengthMatrix_matrixA1_four`, `pathLengthMatrix_matrixA2_two`,
  `graphG1_shortest_path_card`, `graphG2_shortest_path_card`
- `exists_adjMatrix_pow_pos_and_succ_eq_zero`, `exists_adjMatrix_pow_pos_and_succ_eq_zero_fin3`
- `exists_weighted_remark_nnz`, `weightedCounterexampleA`, `weightedCounterexampleA_def`,
  `weightedCounterexampleA_apply`, `weightedCounterexampleA_properties`,
  `exists_weighted_counterexample_prop1`

## Source correspondence

- `main.tex` (`\label{s2}`, lines 321–327 and 345–454):
  - Remark 1 `\label{nnz}` (lines 321–327): `exists_adjMatrix_pow_pos_and_succ_eq_zero`,
    `exists_adjMatrix_pow_pos_and_succ_eq_zero_fin3`.
  - Example 1 `\label{ex1}` and Figures 1–2 (lines 345–447): `matrixA1`, `matrixA2`,
    `matrixA1_sq`, `matrixA1_cube`, `matrixA2_sq`, `modifiedExp_matrixA2_lt_matrixA1`,
    `graphG1`, `graphG2`, `graphG1Iso`, `graphG2Iso`, `pathLengthMatrix_matrixA1_four`,
    `pathLengthMatrix_matrixA2_two`, `graphG1_shortest_path_card`, `graphG2_shortest_path_card`.
  - Remark 2 (lines 449–454): `exists_weighted_remark_nnz`, `weightedCounterexampleA`,
    `weightedCounterexampleA_properties`, `exists_weighted_counterexample_prop1`.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### Example 1 matrices and computations -/

section ExampleOneMatrices

/-- Adjacency matrix `A₁` of the 5-vertex graph `G₁` (`K_{2,3}`) from Example 1. -/
def matrixA1 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2) ≠ (j.val < 2) then 1 else 0

/-- Definitional unfolding of `matrixA1`. -/
theorem matrixA1_def :
    matrixA1 = Matrix.of fun i j : Fin 5 ↦ if (i.val < 2) ≠ (j.val < 2) then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `matrixA1`. -/
@[simp, grind =] theorem matrixA1_apply (i j : Fin 5) :
    matrixA1 i j = if (i.val < 2) ≠ (j.val < 2) then 1 else 0 := by rfl

/-- Adjacency matrix `A₂` of the 3-vertex graph `G₂` (`P_3`) from Example 1. -/
def matrixA2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2) ≠ (j.val < 2) then 1 else 0

/-- Definitional unfolding of `matrixA2`. -/
theorem matrixA2_def :
    matrixA2 = Matrix.of fun i j : Fin 3 ↦ if (i.val < 2) ≠ (j.val < 2) then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `matrixA2`. -/
@[simp, grind =] theorem matrixA2_apply (i j : Fin 3) :
    matrixA2 i j = if (i.val < 2) ≠ (j.val < 2) then 1 else 0 := by rfl

/-- Exact formula for `matrixA1 ^ 2` in Example 1. -/
theorem matrixA1_sq :
    matrixA1 ^ 2 =
      Matrix.of fun i j : Fin 5 ↦
        if i.val < 2 ∧ j.val < 2 then (3 : ℝ) else if 2 ≤ i.val ∧ 2 ≤ j.val then 2 else 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> norm_num [matrixA1_apply]

/-- Exact formula for `matrixA1 ^ 3` showing vanishing entries on same-part pairs. -/
theorem matrixA1_cube :
    matrixA1 ^ 3 =
      Matrix.of fun i j : Fin 5 ↦ if (i.val < 2) ≠ (j.val < 2) then (6 : ℝ) else 0 := by
  ext i j; rw [pow_succ, matrixA1_sq, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> norm_num [matrixA1_apply]

/-- Exact formula for `matrixA2 ^ 2` in Example 1. -/
theorem matrixA2_sq :
    matrixA2 ^ 2 =
      Matrix.of fun i j : Fin 3 ↦
        if i.val < 2 ∧ j.val < 2 then (1 : ℝ) else if i = 2 ∧ j = 2 then 2 else 0 := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [matrixA2_apply]

private lemma matrixA2_pow_le_matrixA1_pow (k : ℕ) (i j : Fin 3) :
    (matrixA2 ^ k) i j ≤
      (matrixA1 ^ k) (i.castLE (by decide : 3 ≤ 5)) (j.castLE (by decide : 3 ≤ 5)) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hnn1 : ∀ a b : Fin 5, 0 ≤ matrixA1 a b := fun a b ↦ by
      rw [matrixA1_apply]; split_ifs <;> norm_num
    have hle1 : ∑ l : Fin 3, (matrixA2 ^ k) i l * matrixA2 l j ≤
        ∑ l : Fin 3,
          (matrixA1 ^ k) (i.castLE (by decide : 3 ≤ 5)) (l.castLE (by decide : 3 ≤ 5)) *
            matrixA1 (l.castLE (by decide : 3 ≤ 5)) (j.castLE (by decide : 3 ≤ 5)) := by
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (ih i l) ?_ ?_
        (Matrix.pow_apply_nonneg hnn1 k (i.castLE (by decide : 3 ≤ 5))
          (l.castLE (by decide : 3 ≤ 5)))
      · fin_cases l <;> fin_cases j <;> simp [matrixA2_apply, matrixA1_apply]
      · rw [matrixA2_apply]; split_ifs <;> norm_num
    refine hle1.trans ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_five]
    have hnn : ∀ l : Fin 5,
        0 ≤ (matrixA1 ^ k) (i.castLE (by decide : 3 ≤ 5)) l *
          matrixA1 l (j.castLE (by decide : 3 ≤ 5)) :=
      fun l ↦ mul_nonneg
        (Matrix.pow_apply_nonneg hnn1 k (i.castLE (by decide : 3 ≤ 5)) l)
        (hnn1 l (j.castLE (by decide : 3 ≤ 5)))
    have h0 : (Fin.castLE (by decide : 3 ≤ 5) 0 : Fin 5) = 0 := rfl
    have h1 : (Fin.castLE (by decide : 3 ≤ 5) 1 : Fin 5) = 1 := rfl
    have h2 : (Fin.castLE (by decide : 3 ≤ 5) 2 : Fin 5) = 2 := rfl
    rw [h0, h1, h2]
    linarith [hnn 3, hnn 4]

/-- **Example 1 (`\label{ex1}`, lines 410–414)**: vertices `0` and `1` have strictly greater
communicability in `G₁` than in `G₂` (`modifiedExp matrixA2 0 1 < modifiedExp matrixA1 0 1`). -/
theorem modifiedExp_matrixA2_lt_matrixA1 :
    modifiedExp matrixA2 0 1 < modifiedExp matrixA1 0 1 := by
  rw [modifiedExp_apply_eq_tsum, modifiedExp_apply_eq_tsum]
  refine (summable_modifiedExp_apply matrixA2 0 1).tsum_lt_tsum (i := 1) (fun k ↦ ?_) ?_
    (summable_modifiedExp_apply matrixA1 0 1)
  · exact mul_le_mul_of_nonneg_left (matrixA2_pow_le_matrixA1_pow (k + 1) 0 1) (by positivity)
  · rw [show (1 + 1 : ℕ) = 2 by rfl, matrixA2_sq, matrixA1_sq]
    norm_num

end ExampleOneMatrices

/-! ### Example 1 graphs, isomorphisms, and Remark 1 -/

section ExampleOneGraphs

/-- The 5-vertex simple graph `G₁` from Example 1 (`K_{2,3}` with parts `{0, 1}` and
`{2, 3, 4}`). -/
def graphG1 : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2) ≠ (j.val < 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of `graphG1`. -/
theorem graphG1_def :
    graphG1 =
      { Adj := fun i j : Fin 5 ↦ (i.val < 2) ≠ (j.val < 2)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } := by rfl

/-- Definitional adjacency characterization for `graphG1`. -/
@[simp, grind =]
theorem graphG1_adj (i j : Fin 5) : graphG1.Adj i j ↔ (i.val < 2) ≠ (j.val < 2) := by rfl

/-- Decidable adjacency for `graphG1`. -/
instance : DecidableRel graphG1.Adj :=
  inferInstanceAs <| DecidableRel fun i j : Fin 5 ↦ (i.val < 2) ≠ (j.val < 2)

/-- The 3-vertex simple graph `G₂` from Example 1 (`P_3` with edges `0 ↔ 2` and `1 ↔ 2`). -/
def graphG2 : SimpleGraph (Fin 3) where
  Adj i j := (i.val < 2) ≠ (j.val < 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of `graphG2`. -/
theorem graphG2_def :
    graphG2 =
      { Adj := fun i j : Fin 3 ↦ (i.val < 2) ≠ (j.val < 2)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ } := by rfl

/-- Definitional adjacency characterization for `graphG2`. -/
@[simp, grind =]
theorem graphG2_adj (i j : Fin 3) : graphG2.Adj i j ↔ (i.val < 2) ≠ (j.val < 2) := by rfl

/-- Decidable adjacency for `graphG2`. -/
instance : DecidableRel graphG2.Adj :=
  inferInstanceAs <| DecidableRel fun i j : Fin 3 ↦ (i.val < 2) ≠ (j.val < 2)

/-- The real adjacency matrix of `graphG1` is `matrixA1`. -/
@[simp]
theorem graphG1_adjMatrix : graphG1.adjMatrix ℝ = matrixA1 := by
  ext i j; simp [SimpleGraph.adjMatrix_apply, matrixA1_apply]

/-- The real adjacency matrix of `graphG2` is `matrixA2`. -/
@[simp]
theorem graphG2_adjMatrix : graphG2.adjMatrix ℝ = matrixA2 := by
  ext i j; simp [SimpleGraph.adjMatrix_apply, matrixA2_apply]

/-- Graph isomorphism `graphG1 ≃g completeBipartiteGraph (Fin 2) (Fin 3)`. -/
def graphG1Iso : graphG1 ≃g completeBipartiteGraph (Fin 2) (Fin 3) where
  toFun i := if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨b.val + 2, by omega⟩
  left_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  right_inv x := by
    rcases x with a | b
    · simp [a.isLt]
    · have hb : ¬ (b.val + 2 < 2) := by omega
      simp [hb]
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp [completeBipartiteGraph_adj]

/-- Forward application formula for `graphG1Iso`. -/
@[simp] theorem graphG1Iso_apply (i : Fin 5) :
    graphG1Iso i =
      if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩ := by rfl

/-- Left-part inverse application formula for `graphG1Iso`. -/
@[simp] theorem graphG1Iso_symm_apply_inl (a : Fin 2) :
    graphG1Iso.symm (Sum.inl a) = ⟨a.val, by omega⟩ := by rfl

/-- Right-part inverse application formula for `graphG1Iso`. -/
@[simp] theorem graphG1Iso_symm_apply_inr (b : Fin 3) :
    graphG1Iso.symm (Sum.inr b) = ⟨b.val + 2, by omega⟩ := by rfl

/-- Graph isomorphism `graphG2 ≃g pathGraph 3` mapping center `2 ↦ 1` and leaves `0 ↦ 0`,
`1 ↦ 2`. -/
def graphG2Iso : graphG2 ≃g pathGraph 3 where
  toFun | 0 => 0 | 1 => 2 | 2 => 1
  invFun | 0 => 0 | 1 => 2 | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

/-- Forward application formula for `graphG2Iso`. -/
@[simp] theorem graphG2Iso_apply (i : Fin 3) :
    graphG2Iso i = match i with | 0 => 0 | 1 => 2 | 2 => 1 := by rfl

/-- Inverse application formula for `graphG2Iso`. -/
@[simp] theorem graphG2Iso_symm_apply (i : Fin 3) :
    graphG2Iso.symm i = match i with | 0 => 0 | 1 => 2 | 2 => 1 := by rfl

/-- Exact formula for the path length matrix `matrixA1^{4,\star}` in `\eqref{plm}`. -/
theorem pathLengthMatrix_matrixA1_four :
    pathLengthMatrix matrixA1 4 =
      Matrix.of fun i j : Fin 5 ↦
        if i = j then (0 : WithTop ℝ) else if (i.val < 2) ≠ (j.val < 2) then 1 else 2 := by
  ext i j
  rw [← graphG1_adjMatrix, pathLengthMatrix_adjMatrix_eq_edist graphG1 (by norm_num),
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    by_cases hadj : graphG1.Adj i j
    · have hed : graphG1.edist i j = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      have hne : (i.val < 2) ≠ (j.val < 2) := (graphG1_adj i j).mp hadj
      rw [hed, ite_eq_left_iff.mpr fun h ↦ (h hne).elim]; simp
    · have hne : ¬ ((i.val < 2) ≠ (j.val < 2)) := fun h ↦ hadj ((graphG1_adj i j).mpr h)
      have hed2 : graphG1.edist i j = 2 := by
        rw [SimpleGraph.edist_eq_two_iff]; refine ⟨hij, hadj, ?_⟩
        by_cases hi : i.val < 2
        · refine ⟨2, ?_⟩; rw [mem_commonNeighbors]; simp [hi, show j.val < 2 by tauto]
        · refine ⟨0, ?_⟩; rw [mem_commonNeighbors]; simp [hi, show ¬ j.val < 2 by tauto]
      rw [hed2, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

/-- Exact formula for the path length matrix `matrixA2^{2,\star}` in `\eqref{plm}`. -/
theorem pathLengthMatrix_matrixA2_two :
    pathLengthMatrix matrixA2 2 =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (0 : WithTop ℝ) else if (i.val < 2) ≠ (j.val < 2) then 1 else 2 := by
  ext i j
  rw [← graphG2_adjMatrix, pathLengthMatrix_adjMatrix_eq_edist graphG2 (by norm_num),
    Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    by_cases hadj : graphG2.Adj i j
    · have hed : graphG2.edist i j = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
      have hne : (i.val < 2) ≠ (j.val < 2) := (graphG2_adj i j).mp hadj
      rw [hed, ite_eq_left_iff.mpr fun h ↦ (h hne).elim]; simp
    · have hne : ¬ ((i.val < 2) ≠ (j.val < 2)) := fun h ↦ hadj ((graphG2_adj i j).mpr h)
      have hed2 : graphG2.edist i j = 2 := by
        rw [SimpleGraph.edist_eq_two_iff]; refine ⟨hij, hadj, 2, ?_⟩; rw [mem_commonNeighbors]
        have hi : i.val < 2 := by fin_cases i <;> fin_cases j <;> simp_all
        simp [hi, show j.val < 2 by tauto]
      rw [hed2, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp

/-- In `graphG1`, `(matrixA1 ^ 2) 0 1 = 3`, `graphG1.dist 0 1 = 2`, and there are exactly three
shortest paths connecting vertices `0` and `1`. -/
theorem graphG1_shortest_path_card :
    (matrixA1 ^ 2) 0 1 = 3 ∧
      graphG1.dist 0 1 = 2 ∧
      Fintype.card { q : graphG1.Walk 0 1 | q.IsPath ∧ q.length = 2 } = 3 := by
  have h2 : (graphG1.adjMatrix ℝ ^ 2) 0 1 = 3 := by rw [graphG1_adjMatrix, matrixA1_sq]; norm_num
  have hz : ∀ h : ℕ, 1 ≤ h → h < 2 → (graphG1.adjMatrix ℝ ^ h) 0 1 = 0 := fun h hh1 hh2 ↦ by
    have heq : h = 1 := by omega
    subst heq; simp [pow_one, graphG1_adjMatrix, matrixA1_apply]
  obtain ⟨_, _, _, _, hdist, hcard⟩ :=
    pathLengthMatrix_of_least_pos_adjMatrix_pow graphG1 (by decide : (0 : Fin 5) ≠ 1) hz h2
      (by norm_num)
  exact ⟨by simpa [graphG1_adjMatrix] using h2, hdist, by exact_mod_cast hcard.symm⟩

/-- In `graphG2`, `(matrixA2 ^ 2) 0 1 = 1`, `graphG2.dist 0 1 = 2`, and there is a unique shortest
path connecting vertices `0` and `1`. -/
theorem graphG2_shortest_path_card :
    (matrixA2 ^ 2) 0 1 = 1 ∧
      graphG2.dist 0 1 = 2 ∧
      Fintype.card { q : graphG2.Walk 0 1 | q.IsPath ∧ q.length = 2 } = 1 := by
  have h2 : (graphG2.adjMatrix ℝ ^ 2) 0 1 = 1 := by rw [graphG2_adjMatrix, matrixA2_sq]; norm_num
  have hz : ∀ h : ℕ, 1 ≤ h → h < 2 → (graphG2.adjMatrix ℝ ^ h) 0 1 = 0 := fun h hh1 hh2 ↦ by
    have heq : h = 1 := by omega
    subst heq; simp [pow_one, graphG2_adjMatrix, matrixA2_apply]
  obtain ⟨_, _, _, _, hdist, hcard⟩ :=
    pathLengthMatrix_of_least_pos_adjMatrix_pow graphG2 (by decide : (0 : Fin 3) ≠ 1) hz h2
      (by norm_num)
  exact ⟨by simpa [graphG2_adjMatrix] using h2, hdist, by exact_mod_cast hcard.symm⟩

/-- **Remark 1**: there exists an unweighted simple graph (`graphG1` on `Fin 5`)
with `1 ≤ kHat < 4` (`kHat = 2`), `0 < (G.adjMatrix ℝ ^ kHat) i j`, and
`(G.adjMatrix ℝ ^ (kHat + 1)) i j = 0`. -/
theorem exists_adjMatrix_pow_pos_and_succ_eq_zero :
    ∃ (G : SimpleGraph (Fin 5)) (hDec : DecidableRel G.Adj) (i j : Fin 5) (kHat : ℕ),
      1 ≤ kHat ∧ kHat < 4 ∧
        0 < (@SimpleGraph.adjMatrix ℝ (Fin 5) G hDec _ _ ^ kHat) i j ∧
        (@SimpleGraph.adjMatrix ℝ (Fin 5) G hDec _ _ ^ (kHat + 1)) i j = 0 := by
  refine ⟨graphG1, inferInstance, 0, 1, 2, by omega, by omega, ?_, ?_⟩
  · change 0 < (graphG1.adjMatrix ℝ ^ 2) 0 1; rw [graphG1_adjMatrix, matrixA1_sq]; norm_num
  · change (graphG1.adjMatrix ℝ ^ 3) 0 1 = 0; rw [graphG1_adjMatrix, matrixA1_cube]; norm_num

/-- Three-vertex witness for Remark 1, witnessed by `graphG2`, `i = 0`, `j = 2`,
and `kHat = 1` (`1 ≤ kHat < 2`). -/
theorem exists_adjMatrix_pow_pos_and_succ_eq_zero_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (hDec : DecidableRel G.Adj) (i j : Fin 3) (kHat : ℕ),
      1 ≤ kHat ∧ kHat < 2 ∧
        0 < (@SimpleGraph.adjMatrix ℝ (Fin 3) G hDec _ _ ^ kHat) i j ∧
        (@SimpleGraph.adjMatrix ℝ (Fin 3) G hDec _ _ ^ (kHat + 1)) i j = 0 := by
  refine ⟨graphG2, inferInstance, 0, 2, 1, by omega, by omega, ?_, ?_⟩
  · change 0 < (graphG2.adjMatrix ℝ ^ 1) 0 2; simp [pow_one, graphG2_adjMatrix, matrixA2_apply]
  · change (graphG2.adjMatrix ℝ ^ 2) 0 2 = 0; rw [graphG2_adjMatrix, matrixA2_sq]; norm_num

end ExampleOneGraphs

/-! ### Remark 2: weighted graphs (`\label{s2}`, lines 449–454) -/

section WeightedRemarks

/-- **Remark 2 (weighted Remark 1)**: there exists a genuinely weighted (non-unweighted) symmetric
simple weight matrix `A` on `Fin 5` with `1 ≤ kHat < 4`, `0 < (A ^ kHat) i j`, and
`(A ^ (kHat + 1)) i j = 0`. -/
theorem exists_weighted_remark_nnz :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) (kHat : ℕ),
      IsSimpleWeightMatrix A ∧ A.IsSymm ∧ ¬ IsUnweightedSimpleMatrix A ∧
        1 ≤ kHat ∧ kHat < 4 ∧ 0 < (A ^ kHat) i j ∧ (A ^ (kHat + 1)) i j = 0 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • matrixA1
  have hnn : ∀ x y, 0 ≤ A x y := fun x y ↦ by
    simp only [A, Matrix.smul_apply, smul_eq_mul, matrixA1_apply]; split_ifs <;> norm_num
  have hsymm : A.IsSymm := by
    ext x y; simp only [A, transpose_apply, Matrix.smul_apply, smul_eq_mul, matrixA1_apply, ne_comm]
  have hnot : ¬ IsUnweightedSimpleMatrix A := fun h ↦ by
    have h02 : A 0 2 = 0 ∨ A 0 2 = 1 := (isUnweightedSimpleMatrix_iff.mp h).1 0 2
    have hval : A 0 2 = 2 := by simp [A, matrixA1_apply]
    rcases h02 with h02 | h02 <;> linarith
  refine ⟨A, 0, 1, 2, isSimpleWeightMatrix_iff.mpr ⟨hnn, fun x ↦ by simp [A, matrixA1_apply]⟩,
    hsymm, hnot, by omega, by omega, ?_, ?_⟩
  · have hsq : A ^ 2 = (4 : ℝ) • (matrixA1 ^ 2) := by
      simp only [A, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [hsq, Matrix.smul_apply, matrixA1_sq]; norm_num
  · have hcube : A ^ 3 = (8 : ℝ) • (matrixA1 ^ 3) := by
      simp only [A, pow_succ, mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [hcube, Matrix.smul_apply, matrixA1_cube]; norm_num

/-- Concrete 3-vertex undirected weighted simple graph with edge weights `0 ↔ 1` equal to `10`,
`0 ↔ 2` equal to `1`, and `1 ↔ 2` equal to `1`, refuting Proposition 1 in the weighted case. -/
def weightedCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10 else 1

/-- Definitional unfolding of `weightedCounterexampleA`. -/
theorem weightedCounterexampleA_def :
    weightedCounterexampleA =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (0 : ℝ) else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10 else 1 := by
  rfl

/-- Entrywise evaluation of `weightedCounterexampleA`. -/
@[simp, grind =] theorem weightedCounterexampleA_apply (i j : Fin 3) :
    weightedCounterexampleA i j =
      if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10 else 1 := by rfl

/-- `weightedCounterexampleA` is a symmetric simple weight matrix whose `kHat = 1` power has
`(A ^ 1) 0 1 = 10 > 0`, yet `pathLengthMatrix weightedCounterexampleA 2 0 1 = 2`. -/
theorem weightedCounterexampleA_properties :
    IsSimpleWeightMatrix weightedCounterexampleA ∧
      weightedCounterexampleA.IsSymm ∧
      (weightedCounterexampleA ^ 1) 0 1 = 10 ∧
      pathLengthMatrix weightedCounterexampleA 2 0 1 = ((2 : ℝ) : WithTop ℝ) := by
  have hsimple : IsSimpleWeightMatrix weightedCounterexampleA :=
    isSimpleWeightMatrix_iff.mpr
      ⟨fun i j ↦ by simp only [weightedCounterexampleA_apply]; split_ifs <;> norm_num,
        fun _ ↦ by simp⟩
  refine ⟨hsimple, by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [pow_one], ?_⟩
  rw [pathLengthMatrix_succ_apply]
  have h01 : pathLengthMatrix weightedCounterexampleA 1 0 1 = ((10 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp
  have h02 : pathLengthMatrix weightedCounterexampleA 1 0 2 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp
  have h21 : pathLengthMatrix weightedCounterexampleA 1 2 1 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp
  refine le_antisymm
    ((Finset.inf_le (Finset.mem_univ (2 : Fin 3))).trans (by rw [h02, h21]; norm_num))
    (Finset.le_inf fun h _ ↦ ?_)
  rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1 ∨ h = 2) with rfl | rfl | rfl
  · rw [pathLengthMatrix_one_diag, h01, zero_add]; exact WithTop.coe_le_coe.mpr (by norm_num)
  · rw [h01, pathLengthMatrix_one_diag, add_zero]; exact WithTop.coe_le_coe.mpr (by norm_num)
  · rw [h02, h21]; norm_num

/-- **Remark 2 (weighted failure of Proposition 1)**: there exists a symmetric simple weight matrix
`A` on `Fin 3`, distinct vertices `i ≠ j`, and `kHat = 1` (`1 ≤ kHat < 3`) which is the least
positive power with `0 < (A ^ kHat) i j` (`= 10`), yet `pathLengthMatrix A 2 i j = 2` (`≠ 1` and
`≠ 10`). -/
theorem exists_weighted_counterexample_prop1 :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (kHat : ℕ),
      i ≠ j ∧ 1 ≤ kHat ∧ kHat < 3 ∧
        IsSimpleWeightMatrix A ∧ A.IsSymm ∧
        (∀ h : ℕ, 1 ≤ h → h < kHat → (A ^ h) i j = 0) ∧
        0 < (A ^ kHat) i j ∧
        pathLengthMatrix A 2 i j = ((2 : ℝ) : WithTop ℝ) ∧
        pathLengthMatrix A 2 i j ≠ ((kHat : ℝ) : WithTop ℝ) ∧
        pathLengthMatrix A 2 i j ≠ (((A ^ kHat) i j : ℝ) : WithTop ℝ) := by
  obtain ⟨hsimple, hsymm, hpow1, hplm2⟩ := weightedCounterexampleA_properties
  refine ⟨weightedCounterexampleA, 0, 1, 1, by decide, le_rfl, by omega, hsimple, hsymm,
    fun h hh1 hh2 ↦ by omega, by rw [hpow1]; norm_num, hplm2,
    by rw [hplm2]; norm_num, by rw [hplm2, hpow1]; norm_num⟩

end WeightedRemarks

end Papers.arxiv_2305_07978
