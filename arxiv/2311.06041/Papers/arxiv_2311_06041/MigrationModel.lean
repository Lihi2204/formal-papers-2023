module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Edgar van Boven, Ioannis
   Manolopoulos, Trivik Verma, Gert Buiten, Frank Pijpers, Hans van Hooff, Piet Van Mieghem,
   "Time Dynamics of the Dutch Municipality Network", arXiv:2311.06041 (v1),
   https://arxiv.org/abs/2311.06041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2311_06041.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inter-Municipal Migration Model

Formalization of the inter-municipal migration model of Jokić et al.,
*Time Dynamics of the Dutch Municipality Network* (`arXiv:2311.06041v1`), covering:
- directed adjacency decomposition `A = M + Mᵀ` and directed out/in-degrees
  `M u = d^+`, `Mᵀ u = d^-` (Section 4.2),
- node-level governing equation and net pairwise flow decomposition (Section 4.2 & Appendix H),
- Laplacian diffusion reduction when `α = δ`, both at the operator level (under distinct adjacent
  populations) and unconditionally at the state-update level (Section 4.2),
- Theorem 1: conservation of total population for constant and time-varying migration rates
  (Appendix H),
- Theorem 2: steady-state characterization, positivity of denominators, and invariance of
  iterated trajectories (Appendix H),
- non-vacuity on a connected 3-node path graph and a formal disproof of the reversed-inequality
  typo in the set-builder definitions of `N_i^+` and `N_i^-` in Appendix H.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2311_06041

public section

open scoped Matrix BigOperators

section AdjacencyDecomposition

variable {V : Type*}

/-- Under distinct populations on every adjacent pair of vertices, the directed migration matrix
and its transpose partition the undirected adjacency matrix: `M + Mᵀ = A`. -/
theorem migrationMatrix_add_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (h : ∀ i j, G.Adj i j → p i ≠ p j) :
    migrationMatrix G p + (migrationMatrix G p)ᵀ = G.adjMatrix ℝ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, migrationMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := (G.adj_comm i j).mp hadj
    rcases lt_or_gt_of_ne (h i j hadj) with hlt | hgt
    · have hnot : ¬ p j < p i := not_lt_of_gt hlt
      simp [hadj, hadj', hlt, hnot]
    · have hnot : ¬ p i < p j := not_lt_of_gt hgt
      simp [hadj, hadj', hgt, hnot]
  · have hadj' : ¬ G.Adj j i := fun hji => hadj ((G.adj_comm j i).mp hji)
    simp [hadj, hadj']

private theorem filter_largerNeighbors_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    Finset.univ.filter (fun j => G.Adj i j ∧ p i < p j) = largerNeighbors G p i := by
  ext j
  simp [mem_largerNeighbors]

private theorem filter_smallerNeighbors_eq (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    Finset.univ.filter (fun j => G.Adj j i ∧ p j < p i) = smallerNeighbors G p i := by
  ext j
  simp [mem_smallerNeighbors, G.adj_comm]

/-- The `i`-th row sum of the directed migration matrix equals the number of neighbors of `i`
with strictly larger population: `(M u)_i = d_i^+`. -/
theorem migrationMatrix_mulVec_one_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    (migrationMatrix G p *ᵥ 1) i = (largerDeg G p i : ℝ) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, migrationMatrix_apply]
  rw [Finset.sum_boole, filter_largerNeighbors_eq, largerDeg_def]

/-- The `i`-th row sum of the transposed migration matrix equals the number of neighbors of `i`
with strictly smaller population: `(Mᵀ u)_i = d_i^-`. -/
theorem migrationMatrix_transpose_mulVec_one_apply (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (p : V → ℝ) (i : V) :
    ((migrationMatrix G p)ᵀ *ᵥ 1) i = (smallerDeg G p i : ℝ) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.transpose_apply,
    migrationMatrix_apply]
  rw [Finset.sum_boole, filter_smallerNeighbors_eq, smallerDeg_def]

/-- When all neighbors of `i` have population distinct from `p i`, the larger and smaller
neighbor degrees sum to the full degree of `i`. -/
theorem largerDeg_add_smallerDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) (h : ∀ j, G.Adj i j → p i ≠ p j) :
    largerDeg G p i + smallerDeg G p i = G.degree i := by
  classical
  rw [largerDeg_def, smallerDeg_def, ← Finset.card_union_of_disjoint]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [Finset.mem_union, mem_largerNeighbors, mem_smallerNeighbors,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
    · intro hadj
      rcases lt_or_gt_of_ne (h j hadj) with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨hadj, hgt⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_largerNeighbors] at hj1
    rw [mem_smallerNeighbors] at hj2
    exact not_lt_of_gt hj1.2 hj2.2

end AdjacencyDecomposition

section NodeLevelDynamics

variable {V : Type*}

private theorem migrationMatrix_mulVec_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    (migrationMatrix G p *ᵥ p) i = ∑ j ∈ largerNeighbors G p i, p j := by
  classical
  simp only [Matrix.mulVec, dotProduct, migrationMatrix_apply]
  rw [← filter_largerNeighbors_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private theorem migrationMatrix_transpose_mulVec_apply (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (p : V → ℝ) (i : V) :
    ((migrationMatrix G p)ᵀ *ᵥ p) i = ∑ m ∈ smallerNeighbors G p i, p m := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, migrationMatrix_apply]
  rw [← filter_smallerNeighbors_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- Node-level governing equation of the inter-municipal migration model, decomposing arrivals
and departures over larger and smaller neighbors. -/
theorem migrationStep_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) (i : V) :
    migrationStep G α δ p i = p i
      + (∑ j ∈ largerNeighbors G p i, δ * p j)
      + (∑ m ∈ smallerNeighbors G p i, α * p m)
      - (∑ _ ∈ largerNeighbors G p i, α * p i)
      - (∑ _ ∈ smallerNeighbors G p i, δ * p i) := by
  rw [migrationStep_def, migrationOperator_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  rw [migrationMatrix_transpose_mulVec_apply, migrationMatrix_mulVec_apply,
    migrationMatrix_mulVec_one_apply, migrationMatrix_transpose_mulVec_one_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, largerDeg_def, smallerDeg_def]
  ring

/-- Net pairwise flow representation of a single migration step at node `i`: each larger
neighbor `j` contributes net inflow `δ p_j - α p_i` and each smaller neighbor `m` contributes
net inflow `α p_m - δ p_i`. -/
theorem migrationStep_apply_net_flow (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) (i : V) :
    migrationStep G α δ p i = p i
      + (∑ j ∈ largerNeighbors G p i, (δ * p j - α * p i))
      + (∑ m ∈ smallerNeighbors G p i, (α * p m - δ * p i)) := by
  rw [migrationStep_apply, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

end NodeLevelDynamics

section DiffusionLimit

variable {V : Type*}

/-- When forward and backward migration rates coincide (`α = δ`) and adjacent nodes have
distinct populations, the migration operator equals the graph Laplacian diffusion operator
`I - α Q`. -/
theorem migrationOperator_eq_sub_smul_lapMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : V → ℝ) (α : ℝ) (h : ∀ i j, G.Adj i j → p i ≠ p j) :
    migrationOperator G p α α = 1 - α • G.lapMatrix ℝ := by
  have hM : migrationMatrix G p + (migrationMatrix G p)ᵀ = G.adjMatrix ℝ :=
    migrationMatrix_add_transpose G p h
  have hD :
      Matrix.diagonal (migrationMatrix G p *ᵥ 1) +
        Matrix.diagonal ((migrationMatrix G p)ᵀ *ᵥ 1) = G.degMatrix ℝ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, SimpleGraph.degMatrix]
    split_ifs with hij
    · subst hij
      rw [migrationMatrix_mulVec_one_apply, migrationMatrix_transpose_mulVec_one_apply]
      exact_mod_cast largerDeg_add_smallerDeg G p i (h i)
    · simp
  rw [migrationOperator_def, SimpleGraph.lapMatrix]
  ext i j
  have hMij := congr_arg (fun A : Matrix V V ℝ => A i j) hM
  have hDij := congr_arg (fun A : Matrix V V ℝ => A i j) hD
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hMij hDij ⊢
  rw [← hMij, ← hDij]
  ring

/-- Unconditional diffusion reduction when `α = δ`: even without assuming distinct populations
on adjacent vertices, `migrationStep G α α p = (I - α Q) p` because equal-population neighbors
exchange zero net flow. -/
theorem migrationStep_eq_laplacian_diffusion (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α : ℝ) (p : V → ℝ) :
    migrationStep G α α p = (1 - α • G.lapMatrix ℝ) *ᵥ p := by
  classical
  ext i
  rw [migrationStep_apply_net_flow]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix_mulVec_apply]
  have hsplit :
      (∑ j ∈ G.neighborFinset i, (α * p j - α * p i)) =
        (∑ j ∈ largerNeighbors G p i, (α * p j - α * p i)) +
          (∑ m ∈ smallerNeighbors G p i, (α * p m - α * p i)) := by
    rw [← Finset.sum_union]
    · symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        simp only [Finset.mem_union, mem_largerNeighbors, mem_smallerNeighbors,
          SimpleGraph.mem_neighborFinset] at hj ⊢
        rcases hj with ⟨hadj, _⟩ | ⟨hadj, _⟩ <;> exact hadj
      · intro j hj hnot
        simp only [Finset.mem_union, mem_largerNeighbors, mem_smallerNeighbors,
          SimpleGraph.mem_neighborFinset, not_or, not_and, not_lt] at hj hnot
        have hle1 : p j ≤ p i := hnot.1 hj
        have hle2 : p i ≤ p j := hnot.2 hj
        have heq : p j = p i := le_antisymm hle1 hle2
        simp [heq]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_largerNeighbors] at hj1
      rw [mem_smallerNeighbors] at hj2
      exact not_lt_of_gt hj1.2 hj2.2
  rw [add_assoc, ← hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

end DiffusionLimit

section ConservationOfTotalPopulation

variable {V : Type*}

/-- Column-sum invariance of the migration operator: `uᵀ W = uᵀ`, following the cancellation
grouping of Theorem 1 in Appendix H. -/
theorem ones_vecMul_migrationOperator (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : V → ℝ) (α δ : ℝ) :
    (1 : V → ℝ) ᵥ* migrationOperator G p α δ = 1 := by
  rw [migrationOperator_def]
  simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul]
  have hdiag : ∀ v : V → ℝ, (1 : V → ℝ) ᵥ* Matrix.diagonal v = v := by
    intro v
    ext i
    simp [Matrix.vecMul_diagonal]
  have h1 : (1 : V → ℝ) ᵥ* (migrationMatrix G p)ᵀ = migrationMatrix G p *ᵥ 1 :=
    Matrix.vecMul_transpose (migrationMatrix G p) 1
  have h2 : (1 : V → ℝ) ᵥ* migrationMatrix G p = (migrationMatrix G p)ᵀ *ᵥ 1 := by
    simpa [Matrix.transpose_transpose] using
      Matrix.vecMul_transpose (migrationMatrix G p)ᵀ 1
  rw [h1, h2, hdiag, hdiag]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A single migration step conserves the total population across the network. -/
theorem totalPop_migrationStep (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) :
    totalPop (migrationStep G α δ p) = totalPop p := by
  rw [totalPop_eq_dotProduct, migrationStep_def, Matrix.dotProduct_mulVec,
    ones_vecMul_migrationOperator, ← totalPop_eq_dotProduct]

/-- Conservation of total population along the constant-rate migration trajectory:
`T[k] = T[0]` for all `k`. -/
theorem migration_totalPop_conserved (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p₀ : V → ℝ) :
    ∀ k : ℕ, totalPop (migrationIter G α δ p₀ k) = totalPop p₀
  | 0 => by rw [migrationIter_zero]
  | k + 1 => by
      rw [migrationIter_succ, totalPop_migrationStep,
        migration_totalPop_conserved G α δ p₀ k]

/-- Conservation of total population along the time-varying-rate migration trajectory:
`T[k] = T[0]` for all `k`. -/
theorem migrationVar_totalPop_conserved (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℕ → ℝ) (p₀ : V → ℝ) :
    ∀ k : ℕ, totalPop (migrationIterVar G α δ p₀ k) = totalPop p₀
  | 0 => by rw [migrationIterVar_zero]
  | k + 1 => by
      rw [migrationIterVar_succ, totalPop_migrationStep,
        migrationVar_totalPop_conserved G α δ p₀ k]

end ConservationOfTotalPopulation

section SteadyState

variable {V : Type*}

/-- Linear node-level balance equation equivalent to stationarity `p_i[k+1] = p_i[k]` at
municipality `i`. -/
theorem migrationStep_eq_self_iff_linear (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) (i : V) :
    migrationStep G α δ p i = p i ↔
      (α * (largerDeg G p i : ℝ) + δ * (smallerDeg G p i : ℝ)) * p i =
        (∑ j ∈ largerNeighbors G p i, δ * p j) +
          (∑ m ∈ smallerNeighbors G p i, α * p m) := by
  rw [migrationStep_apply]
  simp only [Finset.sum_const, nsmul_eq_mul, largerDeg_def, smallerDeg_def]
  constructor <;> intro h <;> linarith

/-- Steady-state fixed-point characterization under nonvanishing nodewise denominators:
`p` is a steady state of the migration model if and only if each `p_i` equals the weighted
average of its larger and smaller neighbors' populations. -/
theorem migration_steady_state_iff_div (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ)
    (hdenom : ∀ i, α * (largerDeg G p i : ℝ) + δ * (smallerDeg G p i : ℝ) ≠ 0) :
    migrationStep G α δ p = p ↔
      ∀ i, p i =
        ((∑ j ∈ largerNeighbors G p i, δ * p j) +
          (∑ m ∈ smallerNeighbors G p i, α * p m)) /
          (α * (largerDeg G p i : ℝ) + δ * (smallerDeg G p i : ℝ)) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [migrationStep_eq_self_iff_linear, eq_div_iff (hdenom i), mul_comm (p i)]

/-- Positivity of forward and backward rates together with at least one neighbor of distinct
population guarantees a nonzero steady-state denominator at node `i`. -/
theorem denom_ne_zero_of_pos_of_exists_ne (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (α δ : ℝ) (p : V → ℝ) (i : V) (hα : 0 < α) (hδ : 0 < δ)
    (h : ∃ j, G.Adj i j ∧ p i ≠ p j) :
    α * (largerDeg G p i : ℝ) + δ * (smallerDeg G p i : ℝ) ≠ 0 := by
  rcases h with ⟨j, hadj, hne⟩
  have h1 : 0 ≤ α * (largerDeg G p i : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
  have h2 : 0 ≤ δ * (smallerDeg G p i : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : j ∈ largerNeighbors G p i := (mem_largerNeighbors G p i j).2 ⟨hadj, hlt⟩
    have hpos : (0 : ℝ) < (largerDeg G p i : ℝ) := by
      rw [largerDeg_def]
      exact_mod_cast Finset.card_pos.2 ⟨j, hmem⟩
    exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hα hpos) h2)
  · have hmem : j ∈ smallerNeighbors G p i := (mem_smallerNeighbors G p i j).2 ⟨hadj, hgt⟩
    have hpos : (0 : ℝ) < (smallerDeg G p i : ℝ) := by
      rw [smallerDeg_def]
      exact_mod_cast Finset.card_pos.2 ⟨j, hmem⟩
    exact ne_of_gt (add_pos_of_nonneg_of_pos h1 (mul_pos hδ hpos))

/-- A steady-state population vector remains constant for all future iterations. -/
theorem migrationIter_eq_of_steady_state (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) (h : migrationStep G α δ p = p) :
    ∀ k : ℕ, migrationIter G α δ p k = p
  | 0 => migrationIter_zero G α δ p
  | k + 1 => by
      rw [migrationIter_succ, migrationIter_eq_of_steady_state G α δ p h k, h]

end SteadyState

section NonVacuityAndErratum

private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun i h => by fin_cases i <;> simp at h⟩

private instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := by
  intro i j
  dsimp [path3Graph]
  infer_instance

private theorem path3Graph_connected : path3Graph.Connected := by
  refine ⟨fun i j => ?_⟩
  have h01 : path3Graph.Reachable 0 1 :=
    SimpleGraph.Adj.reachable (by simp [path3Graph])
  have h12 : path3Graph.Reachable 1 2 :=
    SimpleGraph.Adj.reachable (by simp [path3Graph])
  fin_cases i <;> fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01
  · exact h01.trans h12
  · exact h01.symm
  · exact SimpleGraph.Reachable.refl _
  · exact h12
  · exact (h01.trans h12).symm
  · exact h12.symm
  · exact SimpleGraph.Reachable.refl _

/-- Non-vacuity of the migration steady-state theorem: there exists a connected 3-node path
graph, strictly positive rates `α, δ`, and a strictly positive, strictly increasing population
vector `p` with nonzero nodewise denominators that is a fixed point of `migrationStep`. -/
theorem exists_nontrivial_steady_state :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (α δ : ℝ) (p : Fin 3 → ℝ),
      G.Connected ∧ 0 < α ∧ 0 < δ ∧ (∀ i, 0 < p i) ∧ StrictMono p ∧
      (∀ i, α * (largerDeg G p i : ℝ) + δ * (smallerDeg G p i : ℝ) ≠ 0) ∧
      migrationStep G α δ p = p := by
  let p : Fin 3 → ℝ := ![1, 2, 4]
  refine ⟨path3Graph, instDecidableRelPath3GraphAdj, 2, 1, p, path3Graph_connected,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [p]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p] ; norm_num
  · intro i
    refine denom_ne_zero_of_pos_of_exists_ne path3Graph 2 1 p i (by norm_num) (by norm_num) ?_
    fin_cases i
    · exact ⟨1, by simp [path3Graph], by simp [p]⟩
    · exact ⟨2, by simp [path3Graph], by simp [p]⟩
    · exact ⟨1, by simp [path3Graph], by simp [p]⟩
  · ext i
    rw [migrationStep_apply_net_flow]
    have hL0 : largerNeighbors path3Graph p 0 = {1} := by
      ext j
      rw [mem_largerNeighbors]
      fin_cases j <;> simp [path3Graph, p]
    have hS0 : smallerNeighbors path3Graph p 0 = ∅ := by
      ext j
      rw [mem_smallerNeighbors]
      fin_cases j <;> simp [path3Graph, p]
    have hL1 : largerNeighbors path3Graph p 1 = {2} := by
      ext j
      rw [mem_largerNeighbors]
      fin_cases j <;> simp [path3Graph, p] ; norm_num
    have hS1 : smallerNeighbors path3Graph p 1 = {0} := by
      ext j
      rw [mem_smallerNeighbors]
      fin_cases j <;> simp [path3Graph, p] ; norm_num
    have hL2 : largerNeighbors path3Graph p 2 = ∅ := by
      ext j
      rw [mem_largerNeighbors]
      fin_cases j <;> simp [path3Graph, p] ; norm_num
    have hS2 : smallerNeighbors path3Graph p 2 = {1} := by
      ext j
      rw [mem_smallerNeighbors]
      fin_cases j <;> simp [path3Graph, p] ; norm_num
    fin_cases i
    · simp [hL0, hS0, p]
    · simp [hL1, hS1, p]; ring
    · simp [hL2, hS2, p]; norm_num

/-- Formal disproof of the reversed-inequality set-builder notation in the steady-state
statement: replacing `p_i < p_j` by `p_i > p_j` for `N_i^+` and `p_i > p_j` by `p_i < p_j` for
`N_i^-` fails on the connected 2-node graph with `α = 2`, `δ = 1`, and `p = ![1, 2]`, which is
a genuine steady state with nonzero denominators. -/
theorem erratum_steady_state_reversed_inequality :
    ¬ ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (α δ : ℝ) (p : Fin 2 → ℝ),
      G.Connected → 0 < α → 0 < δ → (∀ i, 0 < p i) → StrictMono p →
      migrationStep G α δ p = p →
      (∀ i,
        let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
        let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
        α * (nPos.card : ℝ) + δ * (nNeg.card : ℝ) ≠ 0) →
      ∀ i,
        let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
        let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
        p i =
          ((∑ j ∈ nPos, δ * p j) + (∑ m ∈ nNeg, α * p m)) /
            (α * (nPos.card : ℝ) + δ * (nNeg.card : ℝ)) := by
  intro hclaim
  let G : SimpleGraph (Fin 2) := ⊤
  let p : Fin 2 → ℝ := ![1, 2]
  have hconn : G.Connected := by
    refine ⟨fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl _
  have hpos : ∀ i, 0 < p i := by
    intro i; fin_cases i <;> simp [p]
  have hmono : StrictMono p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hL0 : largerNeighbors G p 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_largerNeighbors, G, p]
  have hS0 : smallerNeighbors G p 0 = ∅ := by
    ext j; fin_cases j <;> simp [mem_smallerNeighbors, G, p]
  have hL1 : largerNeighbors G p 1 = ∅ := by
    ext j; fin_cases j <;> simp [mem_largerNeighbors, G, p]
  have hS1 : smallerNeighbors G p 1 = {0} := by
    ext j; fin_cases j <;> simp [mem_smallerNeighbors, G, p]
  have hsteady : migrationStep G 2 1 p = p := by
    ext i
    rw [migrationStep_apply_net_flow]
    fin_cases i
    · simp [hL0, hS0, p]
    · simp [hL1, hS1, p]
  have hrevPos0 : (G.neighborFinset 0).filter (fun j => p 0 > p j) = ∅ := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevNeg0 : (G.neighborFinset 0).filter (fun j => p 0 < p j) = {1} := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevPos1 : (G.neighborFinset 1).filter (fun j => p 1 > p j) = {0} := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevNeg1 : (G.neighborFinset 1).filter (fun j => p 1 < p j) = ∅ := by
    ext j; fin_cases j <;> simp [G, p]
  have hdenom : ∀ i,
      let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
      let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
      (2 : ℝ) * (nPos.card : ℝ) + (1 : ℝ) * (nNeg.card : ℝ) ≠ 0 := by
    intro i
    fin_cases i
    · simp [hrevPos0, hrevNeg0]
    · simp [hrevPos1, hrevNeg1]
  have h0 := hclaim G 2 1 p hconn (by norm_num) (by norm_num) hpos hmono hsteady hdenom 0
  simp only [hrevPos0, hrevNeg0, Finset.sum_empty, Finset.sum_singleton, Finset.card_empty,
    Finset.card_singleton, Nat.cast_zero, Nat.cast_one] at h0
  simp [p] at h0
  norm_num at h0

/-- Formal disproof of the literal "if" direction of Theorem 2 (`Migration_Model_Steady_State`,
L1172–1178) under the reversed-inequality set-builder definitions `p_i > p_j` for `N_i^+` and
`p_i < p_j` for `N_i^-`: on the connected 2-node graph with `α = 1`, `δ = 2`, and `p = ![1, 2]`,
the reversed steady-state equation holds at every vertex with nonzero denominators, yet `p` is
not a steady state (`migrationStep G 1 2 p 0 = 4 ≠ 1`). -/
theorem erratum_steady_state_reversed_inequality_if :
    ¬ ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (α δ : ℝ) (p : Fin 2 → ℝ),
      G.Connected → 0 < α → 0 < δ → (∀ i, 0 < p i) → StrictMono p →
      (∀ i,
        let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
        let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
        α * (nPos.card : ℝ) + δ * (nNeg.card : ℝ) ≠ 0) →
      (∀ i,
        let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
        let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
        p i =
          ((∑ j ∈ nPos, δ * p j) + (∑ m ∈ nNeg, α * p m)) /
            (α * (nPos.card : ℝ) + δ * (nNeg.card : ℝ))) →
      migrationStep G α δ p = p := by
  intro hclaim
  let G : SimpleGraph (Fin 2) := ⊤
  let p : Fin 2 → ℝ := ![1, 2]
  have hconn : G.Connected := by
    refine ⟨fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl _
  have hpos : ∀ i, 0 < p i := by
    intro i; fin_cases i <;> simp [p]
  have hmono : StrictMono p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hrevPos0 : (G.neighborFinset 0).filter (fun j => p 0 > p j) = ∅ := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevNeg0 : (G.neighborFinset 0).filter (fun j => p 0 < p j) = {1} := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevPos1 : (G.neighborFinset 1).filter (fun j => p 1 > p j) = {0} := by
    ext j; fin_cases j <;> simp [G, p]
  have hrevNeg1 : (G.neighborFinset 1).filter (fun j => p 1 < p j) = ∅ := by
    ext j; fin_cases j <;> simp [G, p]
  have hdenom : ∀ i,
      let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
      let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
      (1 : ℝ) * (nPos.card : ℝ) + (2 : ℝ) * (nNeg.card : ℝ) ≠ 0 := by
    intro i
    fin_cases i
    · simp [hrevPos0, hrevNeg0]
    · simp [hrevPos1, hrevNeg1]
  have hcond : ∀ i,
      let nPos := (G.neighborFinset i).filter (fun j => p i > p j)
      let nNeg := (G.neighborFinset i).filter (fun j => p i < p j)
      p i =
        ((∑ j ∈ nPos, (2 : ℝ) * p j) + (∑ m ∈ nNeg, (1 : ℝ) * p m)) /
          ((1 : ℝ) * (nPos.card : ℝ) + (2 : ℝ) * (nNeg.card : ℝ)) := by
    intro i
    fin_cases i
    · dsimp only
      simp only [Fin.zero_eta, hrevPos0, hrevNeg0, Finset.sum_empty, Finset.sum_singleton,
        Finset.card_empty, Finset.card_singleton]
      simp [p]
    · dsimp only
      simp only [Fin.mk_one, hrevPos1, hrevNeg1, Finset.sum_empty, Finset.sum_singleton,
        Finset.card_empty, Finset.card_singleton]
      simp [p]
  have hsteady := hclaim G 1 2 p hconn (by norm_num) (by norm_num) hpos hmono hdenom hcond
  have h0 := congr_fun hsteady 0
  rw [migrationStep_apply_net_flow] at h0
  have hL0 : largerNeighbors G p 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_largerNeighbors, G, p]
  have hS0 : smallerNeighbors G p 0 = ∅ := by
    ext j; fin_cases j <;> simp [mem_smallerNeighbors, G, p]
  simp only [hL0, hS0, Finset.sum_singleton, Finset.sum_empty, add_zero] at h0
  simp [p] at h0
  norm_num at h0

end NonVacuityAndErratum

end

end Papers.arxiv_2311_06041
