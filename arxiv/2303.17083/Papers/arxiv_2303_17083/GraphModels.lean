module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tadashi Wadayama and Ayano Nakai-Kasai, "Stochastic
Dynamics of Noisy Average Consensus: Analysis and Optimization",
arXiv:2303.17083v1 (2023-03-29), https://arxiv.org/abs/2303.17083.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_17083/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Concrete Graph Models: Cycle, Petersen, and House Graphs

This module formalizes the concrete finite simple graphs and unweighted graph Laplacian matrix
identities studied in the numerical trajectory and edge-weight optimization experiments for noisy
average consensus:

1. **House graph (`Fin 5`)**: the connected $5$-vertex irregular graph `houseGraph`
   with unordered edges $\{0, 1\}$, $\{0, 2\}$, $\{1, 3\}$, $\{2, 3\}$, $\{2, 4\}$, and $\{3, 4\}$,
   vertex degree profile $(2, 2, 3, 3, 2)$, explicit $5 \times 5$ adjacency and unweighted
   Laplacian matrices, and Laplacian trace (diagonal sum) equal to $12$.
2. **Petersen graph (`Fin 10`)**: the connected $3$-regular $10$-vertex graph
   `petersenGraph` formed by the outer pentagon $0\text{--}1\text{--}2\text{--}3
   \text{--}4\text{--}0$, the inner pentagram $5\text{--}7\text{--}9\text{--}6\text{--}8\text{--}5$,
   and the five spokes $0\text{--}5$, $1\text{--}6$, $2\text{--}7$, $3\text{--}8$, $4\text{--}9$,
   whose unweighted real Laplacian has constant diagonal $(3, 3, \dots, 3)$.
3. **$10$-cycle graph (`cycleGraph 10`)**: connectivity, $2$-regularity, and constant unweighted
   real Laplacian diagonal $(2, 2, \dots, 2)$ of `SimpleGraph.cycleGraph 10`.

## Main declarations

- **House graph (`Fin 5`)**: `houseGraph`, `houseGraph_def`,
  `houseGraph_adj_iff`, `instDecidableRelHouseGraphAdj`,
  `connected_houseGraph`, `houseGraph_degree`,
  `houseGraph_adjMatrix_eq`, `houseGraph_lapMatrix_eq`,
  `diag_houseGraph_lapMatrix`, `sum_diag_houseGraph_lapMatrix`,
  `trace_houseGraph_lapMatrix`.
- **Petersen graph (`Fin 10`)**: `petersenGraph`, `petersenGraph_def`,
  `petersenGraph_adj_iff`, `instDecidableRelPetersenGraphAdj`,
  `isRegularOfDegree_petersenGraph`, `connected_petersenGraph`,
  `diag_petersenGraph_lapMatrix`.
- **$10$-cycle graph (`Fin 10`)**: `connected_cycleGraph_ten`,
  `isRegularOfDegree_cycleGraph_ten`, `diag_cycleGraph_ten_lapMatrix`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2303.17083v1`):
- Section 3.3 (Figure 2): `connected_cycleGraph_ten`,
  `isRegularOfDegree_cycleGraph_ten`, `diag_cycleGraph_ten_lapMatrix`.
- Section 6.2 (Figure 6(b), Table I, Figure 8):
  `petersenGraph`, `petersenGraph_def`,
  `petersenGraph_adj_iff`, `instDecidableRelPetersenGraphAdj`,
  `isRegularOfDegree_petersenGraph`, `connected_petersenGraph`,
  `diag_petersenGraph_lapMatrix`.
- Section 6.4 (Figure 6(c), Figure 11): `houseGraph`,
  `houseGraph_def`, `houseGraph_adj_iff`,
  `instDecidableRelHouseGraphAdj`, `connected_houseGraph`,
  `houseGraph_degree`, `houseGraph_adjMatrix_eq`,
  `houseGraph_lapMatrix_eq`, `diag_houseGraph_lapMatrix`,
  `sum_diag_houseGraph_lapMatrix`, `trace_houseGraph_lapMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17083

open SimpleGraph

private lemma lapMatrix_apply_same {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [AddGroupWithOne R] (v : V) :
    G.lapMatrix R v v = (G.degree v : R) := by
  simp [lapMatrix, degMatrix]

/-! ### 1. The House Graph (`Fin 5`) -/

section HouseGraph

/-- The $5$-vertex house graph on `Fin 5` with unordered edges `{0, 1}`, `{0, 2}`, `{1, 3}`,
`{2, 3}`, `{2, 4}`, and `{3, 4}`. -/
def houseGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 2 ∨ v = 3))
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

/-- Definitional characterization of adjacency in `houseGraph`. -/
theorem houseGraph_def (u v : Fin 5) :
    houseGraph.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
       (u = 1 ∧ (v = 0 ∨ v = 3)) ∨
       (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
       (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
       (u = 4 ∧ (v = 2 ∨ v = 3))) :=
  rfl

/-- Equivalence characterization of adjacency in `houseGraph`. -/
@[simp, grind =]
theorem houseGraph_adj_iff (u v : Fin 5) :
    houseGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 3)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 4)) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
      (u = 4 ∧ (v = 2 ∨ v = 3)) :=
  Iff.rfl

/-- Decidable adjacency relation on `houseGraph`. -/
instance instDecidableRelHouseGraphAdj : DecidableRel houseGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (houseGraph_adj_iff u v).symm

/-- The $5$-vertex house graph `houseGraph` is connected. -/
theorem connected_houseGraph : houseGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : houseGraph.Adj 0 1)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : houseGraph.Adj 0 2)).trans (Adj.reachable (by decide))

/-- Vertex degrees of `houseGraph`: vertices `0, 1, 4` have degree `2` and vertices
`2, 3` have degree `3`. -/
theorem houseGraph_degree :
    ∀ v : Fin 5, houseGraph.degree v =
      match v with
      | 0 => 2
      | 1 => 2
      | 2 => 3
      | 3 => 3
      | 4 => 2 := by
  intro v
  fin_cases v <;> decide

/-- Explicit $5 \times 5$ adjacency matrix of `houseGraph`, equal to `1` on the six
unordered edges `{0, 1}`, `{0, 2}`, `{1, 3}`, `{2, 3}`, `{2, 4}`, `{3, 4}` and `0` elsewhere. -/
theorem houseGraph_adjMatrix_eq {R : Type*} [Zero R] [One R] :
    houseGraph.adjMatrix R = Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 1 | 0, 2
      | 1, 0 | 1, 3
      | 2, 0 | 2, 3 | 2, 4
      | 3, 1 | 3, 2 | 3, 4
      | 4, 2 | 4, 3 => 1
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $5 \times 5$ unweighted Laplacian matrix of `houseGraph`, with diagonal
`(2, 2, 3, 3, 2)`, entry `-1` on each edge, and `0` elsewhere. -/
theorem houseGraph_lapMatrix_eq {R : Type*} [AddGroupWithOne R] :
    houseGraph.lapMatrix R = Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 0 | 1, 1 | 4, 4 => 2
      | 2, 2 | 3, 3 => 3
      | 0, 1 | 0, 2
      | 1, 0 | 1, 3
      | 2, 0 | 2, 3 | 2, 4
      | 3, 1 | 3, 2 | 3, 4
      | 4, 2 | 4, 3 => -1
      | _, _ => 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [lapMatrix_apply_same, Matrix.of_apply]
    fin_cases i <;> rw [houseGraph_degree] <;> simp
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [lapMatrix, degMatrix]

/-- Diagonal vector `(2, 2, 3, 3, 2)` of the unweighted real Laplacian of
`houseGraph`. -/
theorem diag_houseGraph_lapMatrix :
    (houseGraph.lapMatrix ℝ).diag = fun v : Fin 5 ↦
      match v with
      | 0 => 2
      | 1 => 2
      | 2 => 3
      | 3 => 3
      | 4 => 2 := by
  ext v
  rw [Matrix.diag_apply, lapMatrix_apply_same, houseGraph_degree v]
  fin_cases v <;> norm_num

/-- The sum of the diagonal entries of the unweighted real Laplacian of `houseGraph`
equals `12`. -/
theorem sum_diag_houseGraph_lapMatrix : ∑ i : Fin 5, houseGraph.lapMatrix ℝ i i = 12 := by
  have hdiag : ∀ i : Fin 5, houseGraph.lapMatrix ℝ i i = (houseGraph.lapMatrix ℝ).diag i :=
    fun _ ↦ rfl
  simp_rw [hdiag, diag_houseGraph_lapMatrix, Fin.sum_univ_five]
  norm_num

/-- The trace of the unweighted real Laplacian matrix of `houseGraph` equals `12`. -/
theorem trace_houseGraph_lapMatrix : (houseGraph.lapMatrix ℝ).trace = 12 :=
  sum_diag_houseGraph_lapMatrix

end HouseGraph

/-! ### 2. The Petersen Graph (`Fin 10`) -/

section PetersenGraph

/-- The $10$-vertex Petersen graph on `Fin 10`, consisting of the outer pentagon
`0-1-2-3-4-0`, the inner pentagram `5-7-9-6-8-5`, and the five spokes
`0-5, 1-6, 2-7, 3-8, 4-9`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 6)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 7)) ∨
    (u = 3 ∧ (v = 2 ∨ v = 4 ∨ v = 8)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 3 ∨ v = 9)) ∨
    (u = 5 ∧ (v = 0 ∨ v = 7 ∨ v = 8)) ∨
    (u = 6 ∧ (v = 1 ∨ v = 8 ∨ v = 9)) ∨
    (u = 7 ∧ (v = 2 ∨ v = 5 ∨ v = 9)) ∨
    (u = 8 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨
    (u = 9 ∧ (v = 4 ∨ v = 6 ∨ v = 7))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> simp⟩

/-- Definitional characterization of adjacency in `petersenGraph`. -/
theorem petersenGraph_def (u v : Fin 10) :
    petersenGraph.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
       (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 6)) ∨
       (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 7)) ∨
       (u = 3 ∧ (v = 2 ∨ v = 4 ∨ v = 8)) ∨
       (u = 4 ∧ (v = 0 ∨ v = 3 ∨ v = 9)) ∨
       (u = 5 ∧ (v = 0 ∨ v = 7 ∨ v = 8)) ∨
       (u = 6 ∧ (v = 1 ∨ v = 8 ∨ v = 9)) ∨
       (u = 7 ∧ (v = 2 ∨ v = 5 ∨ v = 9)) ∨
       (u = 8 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨
       (u = 9 ∧ (v = 4 ∨ v = 6 ∨ v = 7))) :=
  rfl

/-- Equivalence characterization of adjacency in `petersenGraph`. -/
@[simp, grind =]
theorem petersenGraph_adj_iff (u v : Fin 10) :
    petersenGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 6)) ∨
      (u = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 7)) ∨
      (u = 3 ∧ (v = 2 ∨ v = 4 ∨ v = 8)) ∨
      (u = 4 ∧ (v = 0 ∨ v = 3 ∨ v = 9)) ∨
      (u = 5 ∧ (v = 0 ∨ v = 7 ∨ v = 8)) ∨
      (u = 6 ∧ (v = 1 ∨ v = 8 ∨ v = 9)) ∨
      (u = 7 ∧ (v = 2 ∨ v = 5 ∨ v = 9)) ∨
      (u = 8 ∧ (v = 3 ∨ v = 5 ∨ v = 6)) ∨
      (u = 9 ∧ (v = 4 ∨ v = 6 ∨ v = 7)) :=
  Iff.rfl

/-- Decidable adjacency relation on `petersenGraph`. -/
instance instDecidableRelPetersenGraphAdj : DecidableRel petersenGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (petersenGraph_adj_iff u v).symm

/-- The Petersen graph `petersenGraph` is $3$-regular. -/
theorem isRegularOfDegree_petersenGraph : petersenGraph.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The Petersen graph `petersenGraph` is connected. -/
theorem connected_petersenGraph : petersenGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 1)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 4)).trans (Adj.reachable (by decide))
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 1)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 5)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 5)).trans (Adj.reachable (by decide))
  · exact (Adj.reachable (by decide : petersenGraph.Adj 0 4)).trans (Adj.reachable (by decide))

/-- The diagonal of the unweighted real Laplacian matrix of `petersenGraph` is the
constant vector `(3, 3, ..., 3)`. -/
theorem diag_petersenGraph_lapMatrix :
    (petersenGraph.lapMatrix ℝ).diag = fun _ ↦ (3 : ℝ) := by
  ext v
  rw [Matrix.diag_apply, lapMatrix_apply_same, isRegularOfDegree_petersenGraph v]
  norm_num

end PetersenGraph

/-! ### 3. The $10$-Cycle Graph (`cycleGraph 10`) -/

section CycleGraphTen

/-- The $10$-vertex cycle graph `SimpleGraph.cycleGraph 10` is connected. -/
theorem connected_cycleGraph_ten : (cycleGraph 10).Connected :=
  connected_cycleGraph_add_one

/-- The $10$-vertex cycle graph `SimpleGraph.cycleGraph 10` is $2$-regular. -/
theorem isRegularOfDegree_cycleGraph_ten : (cycleGraph 10).IsRegularOfDegree 2 :=
  fun _ ↦ cycleGraph_degree_three_le

/-- The diagonal of the unweighted real Laplacian matrix of `SimpleGraph.cycleGraph 10` is the
constant vector `(2, 2, ..., 2)`. -/
theorem diag_cycleGraph_ten_lapMatrix :
    ((cycleGraph 10).lapMatrix ℝ).diag = fun _ ↦ (2 : ℝ) := by
  ext v
  rw [Matrix.diag_apply, lapMatrix_apply_same, isRegularOfDegree_cycleGraph_ten v]
  norm_num

end CycleGraphTen

end Papers.arxiv_2303_17083
