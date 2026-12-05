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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Dutch Municipality Network (DMN)

Core definitions for Jokić et al., *Time Dynamics of the Dutch Municipality Network*
(`arXiv:2311.06041v1`), expressed directly on Mathlib's `SimpleGraph`, `Matrix`, and `Finset`
carriers:
- average degree `d_av[k] = 2 L[k] / N[k]` (Section 2.1),
- empirical vector mean, variance, total population, and logarithmic vector (Sections 2.2–2.3),
- larger/smaller neighbor sets `N_i^+[k]`, `N_i^-[k]` and degrees `d_i^+[k]`, `d_i^-[k]`
  (Appendix H & Table 1),
- directed migration matrix `M[k]`, linear migration operator, and iterated dynamics
  (Section 4.2, Eqs. (23)–(24)),
- abolishment likelihood index `x_i[k]` (Section 4.3, Eq. (25)),
- 2-node and 3-node simple-graph contractions for municipality mergers (Appendix D).
-/

namespace Papers.arxiv_2311_06041

public section

open scoped Matrix BigOperators

section GraphMetrics

variable {V : Type*} [Fintype V]

/-- Average degree `d_av = 2 L / N` of a finite simple graph `G` (Section 2.1, L176). -/
noncomputable def avgDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

theorem avgDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- Handshaking representation `d_av = (1 / N) ∑_j d_j` (Section 2.1, L176). -/
theorem avgDegree_eq_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ j : V, (G.degree j : ℝ)) / (Fintype.card V : ℝ) := by
  rw [avgDegree_def]
  congr 1
  have h := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast h.symm

end GraphMetrics

section VectorStats

variable {V : Type*} [Fintype V]

/-- Total population `T = ∑_i p_i` (Section 2.3, Eq. (4)). -/
def totalPop (p : V → ℝ) : ℝ := ∑ i : V, p i

theorem totalPop_def (p : V → ℝ) : totalPop p = ∑ i : V, p i := by
  rfl

/-- Vector-matrix representation `T = uᵀ p` with the all-ones vector `u = 1` (Section 2.3, L256). -/
theorem totalPop_eq_dotProduct (p : V → ℝ) :
    totalPop p = (1 : V → ℝ) ⬝ᵥ p := by
  simp [totalPop, dotProduct]

/-- Empirical mean `v_av = (1 / N) ∑_i v_i` (Section 2.2, Eq. (2)). -/
noncomputable def vecMean (v : V → ℝ) : ℝ := (∑ i : V, v i) / (Fintype.card V : ℝ)

theorem vecMean_def (v : V → ℝ) :
    vecMean v = (∑ i : V, v i) / (Fintype.card V : ℝ) := by
  rfl

/-- Vector-matrix representation `v_av = (1 / N) uᵀ v` (Section 2.2, Eq. (2)). -/
theorem vecMean_eq_dotProduct (v : V → ℝ) :
    vecMean v = ((1 : V → ℝ) ⬝ᵥ v) / (Fintype.card V : ℝ) := by
  simp [vecMean, dotProduct]

/-- Empirical variance `Var(v) = (1 / N) ∑_i (v_av - v_i)^2` (Section 2.3.1, L293). -/
noncomputable def vecVar (v : V → ℝ) : ℝ :=
  (∑ i : V, (vecMean v - v i) ^ 2) / (Fintype.card V : ℝ)

theorem vecVar_def (v : V → ℝ) :
    vecVar v = (∑ i : V, (vecMean v - v i) ^ 2) / (Fintype.card V : ℝ) := by
  rfl

theorem vecVar_nonneg (v : V → ℝ) : 0 ≤ vecVar v := by
  rw [vecVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Componentwise natural logarithm `y_i = log(v_i)` (Eqs. (3) and (5)). -/
noncomputable def logVec {W : Type*} (v : W → ℝ) : W → ℝ := fun i => Real.log (v i)

@[simp]
theorem logVec_apply {W : Type*} (v : W → ℝ) (i : W) :
    logVec v i = Real.log (v i) := by
  rfl

end VectorStats

section MigrationDefs

variable {V : Type*}

/-- Set of neighbors of municipality `i` with strictly larger population (`N_i^+[k]`,
Appendix H & Table 1). -/
noncomputable def largerNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) : Finset V :=
  (G.neighborFinset i).filter (fun j => p i < p j)

theorem largerNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    largerNeighbors G p i = (G.neighborFinset i).filter (fun j => p i < p j) := by
  rfl

@[simp]
theorem mem_largerNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i j : V) :
    j ∈ largerNeighbors G p i ↔ G.Adj i j ∧ p i < p j := by
  simp [largerNeighbors]

/-- Set of neighbors of municipality `i` with strictly smaller population (`N_i^-[k]`,
Appendix H & Table 1). -/
noncomputable def smallerNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) : Finset V :=
  (G.neighborFinset i).filter (fun j => p j < p i)

theorem smallerNeighbors_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    smallerNeighbors G p i = (G.neighborFinset i).filter (fun j => p j < p i) := by
  rfl

@[simp]
theorem mem_smallerNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i j : V) :
    j ∈ smallerNeighbors G p i ↔ G.Adj i j ∧ p j < p i := by
  simp [smallerNeighbors]

/-- Number of neighbors of `i` with strictly larger population (`d_i^+[k]`, Table 1). -/
noncomputable def largerDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) : ℕ :=
  (largerNeighbors G p i).card

theorem largerDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    largerDeg G p i = (largerNeighbors G p i).card := by
  rfl

/-- Number of neighbors of `i` with strictly smaller population (`d_i^-[k]`, Table 1). -/
noncomputable def smallerDeg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) : ℕ :=
  (smallerNeighbors G p i).card

theorem smallerDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p : V → ℝ) (i : V) :
    smallerDeg G p i = (smallerNeighbors G p i).card := by
  rfl

/-- Directed migration matrix `M` with entry `m_{ij} = a_{ij} 1_{p_i < p_j}`
(Section 4.2, Eq. (23)). -/
noncomputable def migrationMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if G.Adj i j ∧ p i < p j then 1 else 0

@[simp]
theorem migrationMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (i j : V) :
    migrationMatrix G p i j = if G.Adj i j ∧ p i < p j then 1 else 0 := by
  rfl

/-- Factorization `m_{ij} = a_{ij} 1_{p_i < p_j}` in terms of `G.adjMatrix ℝ`. -/
theorem migrationMatrix_eq_adjMatrix_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (i j : V) :
    migrationMatrix G p i j = G.adjMatrix ℝ i j * (if p i < p j then 1 else 0) := by
  by_cases hA : G.Adj i j <;> by_cases hp : p i < p j <;>
    simp [migrationMatrix, SimpleGraph.adjMatrix_apply, hA, hp]

/-- Linear migration operator
`W = I + α Mᵀ + δ M - α diag(M u) - δ diag(Mᵀ u)` (Section 4.2, Eq. (24)). -/
noncomputable def migrationOperator (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : V → ℝ) (α δ : ℝ) : Matrix V V ℝ :=
  let M := migrationMatrix G p
  1 + α • Mᵀ + δ • M - α • Matrix.diagonal (M *ᵥ 1) - δ • Matrix.diagonal (Mᵀ *ᵥ 1)

theorem migrationOperator_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : V → ℝ) (α δ : ℝ) :
    migrationOperator G p α δ =
      1 + α • (migrationMatrix G p)ᵀ + δ • migrationMatrix G p
        - α • Matrix.diagonal (migrationMatrix G p *ᵥ 1)
        - δ • Matrix.diagonal ((migrationMatrix G p)ᵀ *ᵥ 1) := by
  rfl

/-- Single-step update `p[k+1] = W(p[k]) p[k]` of the inter-municipal migration model
(Section 4.2, Eq. (24)). -/
noncomputable def migrationStep (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) : V → ℝ :=
  migrationOperator G p α δ *ᵥ p

theorem migrationStep_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p : V → ℝ) :
    migrationStep G α δ p = migrationOperator G p α δ *ᵥ p := by
  rfl

/-- Iterated migration trajectory `p[k]` with constant forward/backward rates `α, δ`
(Appendix H, Theorem 1). -/
noncomputable def migrationIter (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => p₀
  | k + 1 => migrationStep G α δ (migrationIter G α δ p₀ k)

@[simp]
theorem migrationIter_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p₀ : V → ℝ) :
    migrationIter G α δ p₀ 0 = p₀ := by
  rfl

@[simp]
theorem migrationIter_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℝ) (p₀ : V → ℝ) (k : ℕ) :
    migrationIter G α δ p₀ (k + 1) = migrationStep G α δ (migrationIter G α δ p₀ k) := by
  rfl

/-- Iterated migration trajectory `p[k]` with time-varying forward/backward rates `α[k], δ[k]`
(Section 4.4, Fig. 18). -/
noncomputable def migrationIterVar (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℕ → ℝ) (p₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => p₀
  | k + 1 => migrationStep G (α k) (δ k) (migrationIterVar G α δ p₀ k)

@[simp]
theorem migrationIterVar_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℕ → ℝ) (p₀ : V → ℝ) :
    migrationIterVar G α δ p₀ 0 = p₀ := by
  rfl

@[simp]
theorem migrationIterVar_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α δ : ℕ → ℝ) (p₀ : V → ℝ) (k : ℕ) :
    migrationIterVar G α δ p₀ (k + 1) =
      migrationStep G (α k) (δ k) (migrationIterVar G α δ p₀ k) := by
  rfl

/-- Abolishment Likelihood index
`x_i = (1 / (d_i p_i)) ∑_{j ∈ N_i} p_j + (1 / 3) (s_av / s_i)` (Section 4.3, Eq. (25)). -/
noncomputable def abolishmentIndex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p s : V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ G.neighborFinset i, p j) / ((G.degree i : ℝ) * p i) +
    (1 / 3 : ℝ) * (vecMean s / s i)

theorem abolishmentIndex_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (p s : V → ℝ) (i : V) :
    abolishmentIndex G p s i =
      (∑ j ∈ G.neighborFinset i, p j) / ((G.degree i : ℝ) * p i) +
        (1 / 3 : ℝ) * (vecMean s / s i) := by
  rfl

end MigrationDefs

section GraphContractionDefs

variable {V : Type*}

/-- Simple-graph contraction merging municipality `v` into municipality `u`:
the vertex set becomes `{w : V // w ≠ v}`, and the merged node `u` is adjacent to any
other surviving node that was adjacent to `u` or `v` in `G` (Appendix D, L797–807). -/
def mergeTwoNodes (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj x y :=
    x ≠ y ∧
      ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨
       (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1)) ∨
       (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨h3.2.1, h3.1, G.symm.symm _ _ h3.2.2⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mergeTwoNodes_adj (G : SimpleGraph V) (u v : V) (x y : {w : V // w ≠ v}) :
    (mergeTwoNodes G u v).Adj x y ↔
      x ≠ y ∧
        ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨
         (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1)) ∨
         (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1)) := by
  rfl

instance instDecidableRelMergeTwoNodesAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    DecidableRel (mergeTwoNodes G u v).Adj := by
  intro x y
  rw [mergeTwoNodes_adj]
  infer_instance

/-- Simple-graph contraction merging municipalities `v` and `w` into municipality `u`:
the vertex set becomes `{x : V // x ≠ v ∧ x ≠ w}`, and the merged node `u` is adjacent to any
other surviving node that was adjacent to `u`, `v`, or `w` in `G` (Appendix D, L808–828). -/
def mergeThreeNodes (G : SimpleGraph V) (u v w : V) :
    SimpleGraph {x : V // x ≠ v ∧ x ≠ w} where
  Adj x y :=
    x ≠ y ∧
      ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1 ∨ G.Adj w y.1)) ∨
       (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1)) ∨
       (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨h3.2.1, h3.1, G.symm.symm _ _ h3.2.2⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mergeThreeNodes_adj (G : SimpleGraph V) (u v w : V)
    (x y : {x : V // x ≠ v ∧ x ≠ w}) :
    (mergeThreeNodes G u v w).Adj x y ↔
      x ≠ y ∧
        ((x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1 ∨ G.Adj w y.1)) ∨
         (y.1 = u ∧ (G.Adj u x.1 ∨ G.Adj v x.1 ∨ G.Adj w x.1)) ∨
         (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1)) := by
  rfl

instance instDecidableRelMergeThreeNodesAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v w : V) : DecidableRel (mergeThreeNodes G u v w).Adj := by
  intro x y
  rw [mergeThreeNodes_adj]
  infer_instance

end GraphContractionDefs

end

end Papers.arxiv_2311_06041
