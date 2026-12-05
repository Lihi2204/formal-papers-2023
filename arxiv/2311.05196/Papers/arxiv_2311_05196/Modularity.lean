module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Kao, Jia-Le Liao, Hsiu-Chuan Hsu,
   "Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer", arXiv:2311.05196,
   https://arxiv.org/abs/2311.05196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2311_05196.IsingQubo

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Graph Modularity and QUBO Formulation (`arXiv:2311.05196`, Section II.B)

This module formalizes Section II.B (Equations (4)–(7)) of Yu-Ting Kao, Jia-Le Liao, and
Hsiu-Chuan Hsu, *Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer*
(`arXiv:2311.05196`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2311_05196.weightedDegree`, `Papers.arxiv_2311_05196.totalWeightSum`,
  `Papers.arxiv_2311_05196.totalEdgeWeight`: weighted degree $k_i = \sum_j A_{ij}$,
  total weight $2m = \sum_{i,j} A_{ij}$, and weighted edge count $m = \frac{1}{2}\sum_{i,j} A_{ij}$.
* `Papers.arxiv_2311_05196.modularityMatrix`: the modularity matrix
  $B_{ij} = \frac{1}{2m}(A_{ij} - \gamma \frac{k_i k_j}{2m})$.
* `Papers.arxiv_2311_05196.modularity`: Newman–Girvan / Arenas–Fernández–Gómez weighted
  modularity $Q = \frac{1}{2m}\sum_{i,j} (A_{ij} - \gamma \frac{k_i k_j}{2m})\delta(c_i, c_j)$
  (Equation (4)).
* `Papers.arxiv_2311_05196.SatisfiesOneHot`, `Papers.arxiv_2311_05196.SatisfiesNonemptyGroups`,
  `Papers.arxiv_2311_05196.oneHotEncode`: one-hot assignment constraint (Equation (6)),
  non-empty community constraint (Equation (7)), and canonical encoding.
* `Papers.arxiv_2311_05196.modularityQuboMatrix`,
  `Papers.arxiv_2311_05196.modularityQuboObj`: Kronecker-product QUBO matrix $B \otimes I_K$
  and objective $M = -X^T (B \otimes I_K) X$ (Equation (5)).
* `Papers.arxiv_2311_05196.oneHotPenalty`,
  `Papers.arxiv_2311_05196.penalizedModularityQubo`: quadratic penalty formulation of
  Equation (6).

## Main results

* `Papers.arxiv_2311_05196.modularity_eq_sum_communities`,
  `Papers.arxiv_2311_05196.modularity_eq_one_sub_inter_sub_null`: community-grouped and cut
  decompositions of modularity.
* `Papers.arxiv_2311_05196.modularity_le_one`,
  `Papers.arxiv_2311_05196.modularity_le_one_sub_div_card`,
  `Papers.arxiv_2311_05196.modularity_lt_one`,
  `Papers.arxiv_2311_05196.exists_modularity_gt_one_sub`: sharp upper bounds showing $Q < 1$
  for every finite graph with $m > 0$ and $\gamma > 0$, while $\sup Q = 1$ is approached by
  disjoint-edge matchings ($Q = 1 - 1/K$).
* `Papers.arxiv_2311_05196.neg_half_le_modularity_one`: sharp lower bound $Q \ge -1/2$ at
  $\gamma = 1$ (attained on $K_2$).
* `Papers.arxiv_2311_05196.isBinaryVector_and_satisfiesOneHot_iff`,
  `Papers.arxiv_2311_05196.satisfiesNonemptyGroups_oneHotEncode_iff`,
  `Papers.arxiv_2311_05196.exists_feasible_oneHot_nonempty_iff`: exact constraint
  characterizations for Equations (6)–(7).
* `Papers.arxiv_2311_05196.modularityQuboObj_oneHotEncode`,
  `Papers.arxiv_2311_05196.modularityQuboObj_min_iff_modularity_max`,
  `Papers.arxiv_2311_05196.modularityQuboObj_min_nonempty_iff_modularity_max_surj`:
  Equation (5) identity $M = -Q$ and constrained optimization equivalences.
* `Papers.arxiv_2311_05196.modularity_two_eq_neg_isingEnergy`:
  exact 2-community Ising model reduction ($K = 2, \gamma = 1$).
* `Papers.arxiv_2311_05196.satisfiesOneHot_of_penalizedModularityQubo_min`:
  exact penalty threshold $\lambda > K + \gamma - 1$ enforcing Equation (6) in unconstrained QUBO.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2311_05196

/-! ### 1. Weighted Degree, Edge Weight, and Modularity Matrix -/

section WeightedGraphBasics

variable {V : Type*} [Fintype V]

/-- Weighted degree $k_i = \sum_j A_{ij}$ of node $i$. -/
def weightedDegree (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j : V, A i j

/-- Total adjacency weight $\sum_{i,j} A_{ij} = 2m$. -/
def totalWeightSum (A : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, A i j

/-- Weighted total number of edges $m = \frac{1}{2} \sum_{i,j} A_{ij}$
(`arXiv:2311.05196`, §II.B). -/
noncomputable def totalEdgeWeight (A : Matrix V V ℝ) : ℝ :=
  totalWeightSum A / 2

/-- Identity `2 * totalEdgeWeight A = totalWeightSum A`. -/
theorem two_mul_totalEdgeWeight (A : Matrix V V ℝ) :
    2 * totalEdgeWeight A = totalWeightSum A := by
  rw [totalEdgeWeight]
  ring

/-- Sum characterization of `weightedDegree`. -/
theorem weightedDegree_eq_sum (A : Matrix V V ℝ) (i : V) :
    weightedDegree A i = ∑ j : V, A i j := by
  rw [weightedDegree]

/-- Double-sum characterization of `totalWeightSum`. -/
theorem totalWeightSum_eq_sum (A : Matrix V V ℝ) :
    totalWeightSum A = ∑ i : V, ∑ j : V, A i j := by
  rw [totalWeightSum]

/-- Half-sum characterization of `totalEdgeWeight`. -/
theorem totalEdgeWeight_eq_half_sum (A : Matrix V V ℝ) :
    totalEdgeWeight A = (∑ i : V, ∑ j : V, A i j) / 2 := by
  rw [totalEdgeWeight, totalWeightSum]

/-- Weighted handshaking identity $\sum_i k_i = 2m$. -/
theorem sum_weightedDegree (A : Matrix V V ℝ) :
    ∑ i : V, weightedDegree A i = 2 * totalEdgeWeight A := by
  rw [two_mul_totalEdgeWeight, totalWeightSum]
  rfl

/-- Nonnegative adjacency entries yield nonnegative weighted degrees. -/
theorem weightedDegree_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    0 ≤ weightedDegree A i :=
  Finset.sum_nonneg fun j _ ↦ hA i j

/-- Nonnegative adjacency entries yield nonnegative total edge weight. -/
theorem totalEdgeWeight_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ totalEdgeWeight A := by
  rw [totalEdgeWeight, totalWeightSum]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j) (by norm_num)

/-- Scaling an adjacency matrix by `t` scales weighted degrees by `t`. -/
theorem weightedDegree_smul (t : ℝ) (A : Matrix V V ℝ) (i : V) :
    weightedDegree (t • A) i = t * weightedDegree A i := by
  simp only [weightedDegree, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Scaling an adjacency matrix by `t` scales total edge weight by `t`. -/
theorem totalEdgeWeight_smul (t : ℝ) (A : Matrix V V ℝ) :
    totalEdgeWeight (t • A) = t * totalEdgeWeight A := by
  rw [totalEdgeWeight, totalEdgeWeight, totalWeightSum, totalWeightSum]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hrow : ∀ i : V, (∑ j : V, t * A i j) = t * ∑ j : V, A i j := fun i ↦
    (Finset.mul_sum _ _ _).symm
  simp_rw [hrow, ← Finset.mul_sum, mul_div_assoc]

/-- For a simple graph `G`, `weightedDegree (G.adjMatrix ℝ) i` equals the combinatorial degree
`(G.degree i : ℝ)`. -/
theorem weightedDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    weightedDegree (G.adjMatrix ℝ) i = (G.degree i : ℝ) := by
  classical
  rw [weightedDegree]
  have h1 : (∑ j : V, G.adjMatrix ℝ i j) =
      ∑ j : V, if G.Adj i j then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [SimpleGraph.adjMatrix_apply]
  rw [h1, Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  refine congrArg Finset.card ?_
  ext j
  simp [SimpleGraph.mem_neighborFinset]

/-- For a simple graph `G`, `totalEdgeWeight (G.adjMatrix ℝ)` equals the edge count
`(G.edgeFinset.card : ℝ)`. -/
theorem totalEdgeWeight_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalEdgeWeight (G.adjMatrix ℝ) = (G.edgeFinset.card : ℝ) := by
  have hsum : 2 * totalEdgeWeight (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    rw [← sum_weightedDegree]
    simp_rw [weightedDegree_adjMatrix]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith

/-- The modularity matrix $B_{ij} = \frac{1}{2m}(A_{ij} - \gamma \frac{k_i k_j}{2m})$
with resolution parameter $\gamma$. -/
noncomputable def modularityMatrix (A : Matrix V V ℝ) (γ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (1 / (2 * totalEdgeWeight A)) *
      (A i j - γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A)))

/-- Entrywise formula for `modularityMatrix`. -/
theorem modularityMatrix_apply (A : Matrix V V ℝ) (γ : ℝ) (i j : V) :
    modularityMatrix A γ i j =
      (1 / (2 * totalEdgeWeight A)) *
        (A i j - γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A))) := by
  rw [modularityMatrix, Matrix.of_apply]

/-- If `A` is symmetric, then `modularityMatrix A γ` is symmetric. -/
theorem isSymm_modularityMatrix {A : Matrix V V ℝ} (hSymm : A.IsSymm) (γ : ℝ) :
    (modularityMatrix A γ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, modularityMatrix_apply]
  have hAij : A j i = A i j := congrFun (congrFun hSymm i) j
  rw [hAij, mul_comm (weightedDegree A j) (weightedDegree A i)]

/-- At resolution $\gamma = 1$, every row sum of `modularityMatrix A 1` vanishes when $m > 0$. -/
theorem sum_modularityMatrix_row_one {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A) (i : V) :
    ∑ j : V, modularityMatrix A 1 i j = 0 := by
  have h2m : 2 * totalEdgeWeight A ≠ 0 := by linarith
  simp only [modularityMatrix_apply, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hdeg : (∑ j : V, A i j) = weightedDegree A i := rfl
  have hnull : (∑ j : V, weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A)) =
      weightedDegree A i := by
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_weightedDegree, mul_div_cancel_right₀ _ h2m]
  rw [hdeg, hnull, sub_self, mul_zero]

/-- At resolution $\gamma = 1$, every column sum of `modularityMatrix A 1` vanishes when `A` is
symmetric and $m > 0$. -/
theorem sum_modularityMatrix_col_one {A : Matrix V V ℝ} (hSymm : A.IsSymm)
    (hPos : 0 < totalEdgeWeight A) (j : V) :
    ∑ i : V, modularityMatrix A 1 i j = 0 := by
  have hsym := isSymm_modularityMatrix hSymm 1
  have hrew : ∀ i : V, modularityMatrix A 1 i j = modularityMatrix A 1 j i := fun i ↦
    hsym.apply j i
  simp_rw [hrew]
  exact sum_modularityMatrix_row_one hPos j

/-- At resolution $\gamma = 1$, the sum of all entries of `modularityMatrix A 1` vanishes when
$m > 0$. -/
theorem sum_modularityMatrix_one {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A) :
    ∑ i : V, ∑ j : V, modularityMatrix A 1 i j = 0 := by
  simp_rw [sum_modularityMatrix_row_one hPos]
  simp

/-- Positive uniform scaling of edge weights leaves `modularityMatrix` invariant. -/
theorem modularityMatrix_smul {t : ℝ} (ht : 0 < t) (A : Matrix V V ℝ) (γ : ℝ) :
    modularityMatrix (t • A) γ = modularityMatrix A γ := by
  ext i j
  simp only [modularityMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    weightedDegree_smul, totalEdgeWeight_smul]
  have ht0 : t ≠ 0 := ht.ne'
  by_cases hm : totalEdgeWeight A = 0
  · simp [hm]
  · field_simp [ht0, hm]

end WeightedGraphBasics

/-! ### 2. Weighted Modularity (Eq. (4)), Decompositions, and Sharp Bounds -/

section ModularityCore

variable {V : Type*} [Fintype V]

/-- Weighted modularity $Q = \frac{1}{2m}\sum_{i,j} (A_{ij} - \gamma \frac{k_i k_j}{2m})
\delta(c_i, c_j)$ (`arXiv:2311.05196`, Equation (4)). -/
noncomputable def modularity (A : Matrix V V ℝ) (γ : ℝ) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact (1 / (2 * totalEdgeWeight A)) *
    ∑ i : V, ∑ j : V,
      (A i j - γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A))) *
        if c i = c j then 1 else 0

/-- Expansion of `modularity` in terms of `modularityMatrix` with any decidable equality on `C`. -/
theorem modularity_eq_sum_modularityMatrix (A : Matrix V V ℝ) (γ : ℝ) {C : Type*}
    [DecidableEq C] (c : V → C) :
    modularity A γ c =
      ∑ i : V, ∑ j : V, modularityMatrix A γ i j * if c i = c j then 1 else 0 := by
  unfold modularity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [modularityMatrix_apply, mul_assoc]
  congr 2
  split_ifs <;> rfl

/-- Scaling edge weights by any `t > 0` leaves modularity invariant. -/
theorem modularity_smul {t : ℝ} (ht : 0 < t) (A : Matrix V V ℝ) (γ : ℝ) {C : Type*} (c : V → C) :
    modularity (t • A) γ c = modularity A γ c := by
  classical
  rw [modularity_eq_sum_modularityMatrix, modularity_eq_sum_modularityMatrix,
    modularityMatrix_smul ht]

/-- Relabeling communities along any bijection `e : C ≃ C'` leaves modularity invariant. -/
theorem modularity_comp_equiv (A : Matrix V V ℝ) (γ : ℝ) {C C' : Type*} (e : C ≃ C')
    (c : V → C) :
    modularity A γ (e ∘ c) = modularity A γ c := by
  classical
  rw [modularity_eq_sum_modularityMatrix, modularity_eq_sum_modularityMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Function.comp_apply, e.injective.eq_iff]

/-- Assigning all vertices to a single community yields modularity $1 - \gamma$. -/
theorem modularity_const {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A) (γ : ℝ)
    {C : Type*} {c : V → C} (hconst : ∀ i j : V, c i = c j) :
    modularity A γ c = 1 - γ := by
  classical
  rw [modularity_eq_sum_modularityMatrix]
  have h2m : 2 * totalEdgeWeight A ≠ 0 := by linarith
  have h1 : (∑ i : V, ∑ j : V, modularityMatrix A γ i j * if c i = c j then 1 else 0) =
      ∑ i : V, ∑ j : V, modularityMatrix A γ i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hconst i j]
  rw [h1]
  simp_rw [modularityMatrix_apply, ← Finset.mul_sum]
  have hsub : (∑ i : V, ∑ j : V,
      (A i j - γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A)))) =
      (∑ i : V, ∑ j : V, A i j) -
      ∑ i : V, ∑ j : V,
        γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsub]
  have hsumA : (∑ i : V, ∑ j : V, A i j) = 2 * totalEdgeWeight A := by
    rw [two_mul_totalEdgeWeight, totalWeightSum]
  have hsumK :
      (∑ i : V, ∑ j : V, γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A))) =
      γ * (2 * totalEdgeWeight A) := by
    have hinner : ∀ i : V,
        (∑ j : V, γ * (weightedDegree A i * weightedDegree A j / (2 * totalEdgeWeight A))) =
        γ * weightedDegree A i := by
      intro i
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, sum_weightedDegree,
        mul_div_cancel_right₀ _ h2m]
    simp_rw [hinner, ← Finset.mul_sum, sum_weightedDegree]
  rw [hsumA, hsumK]
  field_simp [h2m]

/-- At resolution $\gamma = 1$, placing all vertices in one community gives modularity $0$. -/
theorem modularity_const_one {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A)
    {C : Type*} {c : V → C} (hconst : ∀ i j : V, c i = c j) :
    modularity A 1 c = 0 := by
  rw [modularity_const hPos 1 hconst, sub_self]

/-- Total ordered edge weight lying inside community `r`. -/
noncomputable def communityInternalWeight (A : Matrix V V ℝ) {C : Type*} (c : V → C) (r : C) :
    ℝ := by
  classical
  exact ∑ i : V, ∑ j : V, if c i = r ∧ c j = r then A i j else 0

/-- Total weighted degree $\sum_{c_i = r} k_i$ of vertices in community `r`. -/
noncomputable def communityDegreeSum (A : Matrix V V ℝ) {C : Type*} (c : V → C) (r : C) : ℝ := by
  classical
  exact ∑ i : V, if c i = r then weightedDegree A i else 0

/-- Fraction of total edge weight lying inside communities (first term of Eq. (4)). -/
noncomputable def intraEdgeFraction (A : Matrix V V ℝ) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact (∑ i : V, ∑ j : V, if c i = c j then A i j else 0) / (2 * totalEdgeWeight A)

/-- Fraction of total edge weight crossing between distinct communities. -/
noncomputable def interEdgeFraction (A : Matrix V V ℝ) {C : Type*} (c : V → C) : ℝ := by
  classical
  exact (∑ i : V, ∑ j : V, if c i ≠ c j then A i j else 0) / (2 * totalEdgeWeight A)

/-- Sum formula for `communityInternalWeight` with decidable equality on `C`. -/
theorem communityInternalWeight_eq_sum (A : Matrix V V ℝ) {C : Type*} [DecidableEq C]
    (c : V → C) (r : C) :
    communityInternalWeight A c r =
      ∑ i : V, ∑ j : V, if c i = r ∧ c j = r then A i j else 0 := by
  unfold communityInternalWeight
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Sum formula for `communityDegreeSum` with decidable equality on `C`. -/
theorem communityDegreeSum_eq_sum (A : Matrix V V ℝ) {C : Type*} [DecidableEq C]
    (c : V → C) (r : C) :
    communityDegreeSum A c r = ∑ i : V, if c i = r then weightedDegree A i else 0 := by
  unfold communityDegreeSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- Ratio formula for `intraEdgeFraction` with decidable equality on `C`. -/
theorem intraEdgeFraction_eq_sum_div (A : Matrix V V ℝ) {C : Type*} [DecidableEq C]
    (c : V → C) :
    intraEdgeFraction A c =
      (∑ i : V, ∑ j : V, if c i = c j then A i j else 0) / (2 * totalEdgeWeight A) := by
  unfold intraEdgeFraction
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Intra-community and inter-community edge-weight fractions sum to `1` when $m > 0$. -/
theorem intraEdgeFraction_add_interEdgeFraction {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A)
    {C : Type*} (c : V → C) :
    intraEdgeFraction A c + interEdgeFraction A c = 1 := by
  classical
  unfold intraEdgeFraction interEdgeFraction
  rw [← add_div, ← Finset.sum_add_distrib]
  have hsum : (∑ i : V, ((∑ j : V, if c i = c j then A i j else 0) +
      ∑ j : V, if c i ≠ c j then A i j else 0)) = 2 * totalEdgeWeight A := by
    rw [two_mul_totalEdgeWeight, totalWeightSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : c i = c j <;> simp [h]
  have h2m : 2 * totalEdgeWeight A ≠ 0 := by linarith
  rw [hsum, div_self h2m]

private theorem sum_communityInternalWeight_over_finset (A : Matrix V V ℝ) {C : Type*}
    [DecidableEq C] (c : V → C) {S : Finset C} (hS : ∀ i : V, c i ∈ S) :
    ∑ r ∈ S, communityInternalWeight A c r = ∑ i : V, ∑ j : V, if c i = c j then A i j else 0 := by
  classical
  have hunfold : ∀ r : C, communityInternalWeight A c r =
      ∑ i : V, ∑ j : V, if c i = r ∧ c j = r then A i j else 0 := fun r ↦ by
    unfold communityInternalWeight
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  simp_rw [hunfold]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : c i = c j
  · have hite : ∀ r : C, (if c i = r ∧ c j = r then A i j else 0) =
        if r = c i then A i j else 0 := fun r ↦ by
      by_cases hr : r = c i
      · subst hr; simp [hij]
      · have hne : c i ≠ r := Ne.symm hr
        simp [hr, hne]
    simp_rw [hite]
    simp [hij, hS j]
  · have hzero : ∀ r : C, (if c i = r ∧ c j = r then A i j else 0) = 0 := fun r ↦ by
      have hne : ¬ (c i = r ∧ c j = r) := by
        rintro ⟨h1, h2⟩
        exact hij (h1.trans h2.symm)
      simp [hne]
    simp [hij, hzero]

private theorem sum_communityDegreeSum_over_finset (A : Matrix V V ℝ) {C : Type*}
    (c : V → C) {S : Finset C} (hS : ∀ i : V, c i ∈ S) :
    ∑ r ∈ S, communityDegreeSum A c r = 2 * totalEdgeWeight A := by
  classical
  have hunfold : ∀ r : C, communityDegreeSum A c r =
      ∑ i : V, if c i = r then weightedDegree A i else 0 := fun r ↦ by
    unfold communityDegreeSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  simp_rw [hunfold]
  rw [Finset.sum_comm, ← sum_weightedDegree]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hite : ∀ r : C, (if c i = r then weightedDegree A i else 0) =
      if r = c i then weightedDegree A i else 0 := fun r ↦ by
    by_cases hr : r = c i
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  simp_rw [hite]
  simp [hS i]

private theorem sum_communityDegreeSum_sq_over_finset (A : Matrix V V ℝ) {C : Type*}
    [DecidableEq C] (c : V → C) {S : Finset C} (hS : ∀ i : V, c i ∈ S) :
    ∑ r ∈ S, (communityDegreeSum A c r) ^ 2 =
      ∑ i : V, ∑ j : V, if c i = c j then weightedDegree A i * weightedDegree A j else 0 := by
  classical
  have hsq : ∀ r : C, (communityDegreeSum A c r) ^ 2 =
      ∑ i : V, ∑ j : V,
        if c i = r ∧ c j = r then weightedDegree A i * weightedDegree A j else 0 := fun r ↦ by
    have hunfold : communityDegreeSum A c r =
        ∑ i : V, if c i = r then weightedDegree A i else 0 := by
      unfold communityDegreeSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hunfold, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : c i = r <;> by_cases hj : c j = r <;> simp [hi, hj]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : c i = c j
  · have hite : ∀ r : C,
        (if c i = r ∧ c j = r then weightedDegree A i * weightedDegree A j else 0) =
        if r = c i then weightedDegree A i * weightedDegree A j else 0 := fun r ↦ by
      by_cases hr : r = c i
      · subst hr; simp [hij]
      · simp [hr, Ne.symm hr]
    simp_rw [hite]
    simp [hij, hS j]
  · have hzero : ∀ r : C,
        (if c i = r ∧ c j = r then weightedDegree A i * weightedDegree A j else 0) = 0 :=
      fun r ↦ by
        have hne : ¬ (c i = r ∧ c j = r) := by
          rintro ⟨h1, h2⟩
          exact hij (h1.trans h2.symm)
        simp [hne]
    simp [hij, hzero]

private theorem modularity_eq_finset_decomp (A : Matrix V V ℝ) (γ : ℝ) {C : Type*}
    (c : V → C) {S : Finset C} (hS : ∀ i : V, c i ∈ S) :
    modularity A γ c =
      (∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A)) -
      γ * ∑ r ∈ S, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
  classical
  rw [modularity_eq_sum_modularityMatrix]
  have hsplit : (∑ i : V, ∑ j : V, modularityMatrix A γ i j * if c i = c j then 1 else 0) =
      (∑ i : V, ∑ j : V, if c i = c j then A i j else 0) / (2 * totalEdgeWeight A) -
      γ * ((∑ i : V, ∑ j : V,
        if c i = c j then weightedDegree A i * weightedDegree A j else 0) /
        (2 * totalEdgeWeight A) ^ 2) := by
    have hterm : ∀ i j : V,
        modularityMatrix A γ i j * (if c i = c j then 1 else 0) =
          (if c i = c j then A i j else 0) / (2 * totalEdgeWeight A) -
          γ * ((if c i = c j then weightedDegree A i * weightedDegree A j else 0) /
            (2 * totalEdgeWeight A) ^ 2) := by
      intro i j
      rw [modularityMatrix_apply]
      by_cases hij : c i = c j
      · simp only [hij, ↓reduceIte, mul_one]
        ring
      · simp only [hij, ↓reduceIte, mul_zero, zero_div, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [hsplit, ← sum_communityInternalWeight_over_finset A c hS,
    ← sum_communityDegreeSum_sq_over_finset A c hS, Finset.sum_div, Finset.sum_div]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [div_pow]

/-- **Community-grouped modularity decomposition** (`arXiv:2311.05196`, §II.B, Eq. (4)):
$Q = \sum_r \left[\frac{w_{\mathrm{in}}(r)}{2m} -
  \gamma \left(\frac{\mathrm{vol}(r)}{2m}\right)^2\right]$. -/
theorem modularity_eq_sum_communities (A : Matrix V V ℝ) (γ : ℝ) {C : Type*} [Fintype C]
    (c : V → C) :
    modularity A γ c =
      ∑ r : C,
        (communityInternalWeight A c r / (2 * totalEdgeWeight A) -
          γ * (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2) := by
  classical
  rw [modularity_eq_finset_decomp A γ c (S := Finset.univ) (fun _ ↦ Finset.mem_univ _),
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Modularity equals intra-community edge fraction minus $\gamma$ times the null-model sum of
squared community degree fractions. -/
theorem modularity_eq_intra_sub_null (A : Matrix V V ℝ) (γ : ℝ) {C : Type*} [Fintype C]
    (c : V → C) :
    modularity A γ c =
      intraEdgeFraction A c -
        γ * ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
  classical
  rw [modularity_eq_finset_decomp A γ c (S := Finset.univ) (fun _ ↦ Finset.mem_univ _)]
  congr 1
  rw [← Finset.sum_div, sum_communityInternalWeight_over_finset A c (fun _ ↦ Finset.mem_univ _),
    ← intraEdgeFraction_eq_sum_div]

/-- Cut-rewritten modularity identity:
$Q = 1 - \text{interEdgeFraction} - \gamma \sum_r (\mathrm{vol}(r) / (2m))^2$. -/
theorem modularity_eq_one_sub_inter_sub_null {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A)
    (γ : ℝ) {C : Type*} [Fintype C] (c : V → C) :
    modularity A γ c =
      1 - interEdgeFraction A c -
        γ * ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
  rw [modularity_eq_intra_sub_null]
  linarith [intraEdgeFraction_add_interEdgeFraction hPos c]

/-- Weak upper bound: $Q \le 1$ for any nonnegative weighted graph with $m > 0$ and $\gamma \ge 0$
(`arXiv:2311.05196`, §II.B). -/
theorem modularity_le_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {γ : ℝ} (hγ : 0 ≤ γ) {C : Type*} (c : V → C) :
    modularity A γ c ≤ 1 := by
  classical
  let S : Finset C := Finset.univ.image c
  have hS : ∀ i : V, c i ∈ S := fun i ↦ Finset.mem_image_of_mem c (Finset.mem_univ i)
  rw [modularity_eq_finset_decomp A γ c hS]
  have h2m_pos : 0 < 2 * totalEdgeWeight A := by linarith
  have hfirst_le : (∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A)) ≤ 1 := by
    rw [← Finset.sum_div, sum_communityInternalWeight_over_finset A c hS, div_le_one h2m_pos,
      two_mul_totalEdgeWeight, totalWeightSum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hA i j
  have hnull_nonneg : 0 ≤ γ * ∑ r ∈ S, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 :=
    mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Cauchy–Schwarz upper bound**: with $|C| \ge 1$ community labels,
$Q \le 1 - \gamma / |C|$. -/
theorem modularity_le_one_sub_div_card {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {γ : ℝ} (hγ : 0 ≤ γ) {C : Type*} [Fintype C]
    (hC : 0 < Fintype.card C) (c : V → C) :
    modularity A γ c ≤ 1 - γ / (Fintype.card C : ℝ) := by
  classical
  rw [modularity_eq_intra_sub_null]
  have h2m_pos : 0 < 2 * totalEdgeWeight A := by linarith
  have h2m_ne : 2 * totalEdgeWeight A ≠ 0 := h2m_pos.ne'
  have hintra_le : intraEdgeFraction A c ≤ 1 := by
    unfold intraEdgeFraction
    rw [div_le_one h2m_pos, two_mul_totalEdgeWeight, totalWeightSum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hA i j
  have hsum_p : ∑ r : C, communityDegreeSum A c r / (2 * totalEdgeWeight A) = 1 := by
    rw [← Finset.sum_div, sum_communityDegreeSum_over_finset A c (fun _ ↦ Finset.mem_univ _),
      div_self h2m_ne]
  have hcs : (1 : ℝ) ≤ (Fintype.card C : ℝ) *
      ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
    have hraw := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset C))
      (f := fun r ↦ communityDegreeSum A c r / (2 * totalEdgeWeight A))
    rw [hsum_p, one_pow, Finset.card_univ] at hraw
    exact hraw
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr hC
  have hinv_le : 1 / (Fintype.card C : ℝ) ≤
      ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
    rw [div_le_iff₀ hC_pos]
    linarith
  have hmul : γ / (Fintype.card C : ℝ) ≤
      γ * ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 := by
    calc
      γ / (Fintype.card C : ℝ) = γ * (1 / (Fintype.card C : ℝ)) := by ring
      _ ≤ γ * ∑ r : C, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 :=
        mul_le_mul_of_nonneg_left hinv_le hγ
  linarith

/-- **Strict upper bound ($Q < 1$)**: for any finite nonnegative weighted graph with $m > 0$
and any resolution $\gamma > 0$, modularity is strictly less than $1$ (precision refinement of
the prose statement in `arXiv:2311.05196`, §II.B). -/
theorem modularity_lt_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {γ : ℝ} (hγ : 0 < γ) {C : Type*} (c : V → C) :
    modularity A γ c < 1 := by
  classical
  let S : Finset C := Finset.univ.image c
  have hS : ∀ i : V, c i ∈ S := fun i ↦ Finset.mem_image_of_mem c (Finset.mem_univ i)
  rw [modularity_eq_finset_decomp A γ c hS]
  have h2m_pos : 0 < 2 * totalEdgeWeight A := by linarith
  have hfirst_le : (∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A)) ≤ 1 := by
    rw [← Finset.sum_div, sum_communityInternalWeight_over_finset A c hS, div_le_one h2m_pos,
      two_mul_totalEdgeWeight, totalWeightSum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hA i j
  have hex : ∃ r₀ ∈ S, 0 < communityDegreeSum A c r₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ r ∈ S, communityDegreeSum A c r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ le_antisymm (hnone r hr) ?_
      unfold communityDegreeSum
      exact Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact weightedDegree_nonneg hA i
        · exact le_rfl
    rw [sum_communityDegreeSum_over_finset A c hS] at hzero
    linarith
  obtain ⟨r₀, hr₀, hdeg_pos⟩ := hex
  have hterm_pos : 0 < (communityDegreeSum A c r₀ / (2 * totalEdgeWeight A)) ^ 2 := by
    positivity
  have hsum_pos : 0 < ∑ r ∈ S, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun r ↦ (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hr₀)
  have hnull_pos : 0 < γ * ∑ r ∈ S, (communityDegreeSum A c r / (2 * totalEdgeWeight A)) ^ 2 :=
    mul_pos hγ hsum_pos
  linarith

/-- Modularity never attains `1` on any finite nonnegative weighted graph with $m > 0$ and
$\gamma > 0$. -/
theorem not_modularity_eq_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {γ : ℝ} (hγ : 0 < γ) {C : Type*} (c : V → C) :
    modularity A γ c ≠ 1 :=
  (modularity_lt_one hA hPos hγ c).ne

/-- **Sharp lower bound ($Q \ge -1/2$)**: for every symmetric nonnegative weighted graph with
$m > 0$, modularity at $\gamma = 1$ satisfies $Q \ge -1/2$. -/
theorem neg_half_le_modularity_one {A : Matrix V V ℝ} (hSymm : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {C : Type*} (c : V → C) :
    -(1 / 2 : ℝ) ≤ modularity A 1 c := by
  classical
  let S : Finset C := Finset.univ.image c
  have hS : ∀ i : V, c i ∈ S := fun i ↦ Finset.mem_image_of_mem c (Finset.mem_univ i)
  rw [modularity_eq_finset_decomp A 1 c hS, one_mul]
  have h2m_pos : 0 < 2 * totalEdgeWeight A := by linarith
  have h2m_ne : 2 * totalEdgeWeight A ≠ 0 := h2m_pos.ne'
  let p : C → ℝ := fun r ↦ communityDegreeSum A c r / (2 * totalEdgeWeight A)
  have hp_nonneg : ∀ r : C, 0 ≤ p r := fun r ↦ by
    refine div_nonneg ?_ h2m_pos.le
    unfold communityDegreeSum
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact weightedDegree_nonneg hA i
      · exact le_rfl
  have hp_sum : ∑ r ∈ S, p r = 1 := by
    simp only [p, ← Finset.sum_div, sum_communityDegreeSum_over_finset A c hS, div_self h2m_ne]
  have hint_nonneg : ∀ r : C, 0 ≤ communityInternalWeight A c r / (2 * totalEdgeWeight A) :=
    fun r ↦ by
      refine div_nonneg ?_ h2m_pos.le
      unfold communityInternalWeight
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact hA i j
        · exact le_rfl
  by_cases hbig : ∃ r₀ ∈ S, 1 / 2 < p r₀
  · obtain ⟨r₀, hr₀, hpr₀⟩ := hbig
    have hpr₀_le : p r₀ ≤ 1 := by
      have hsingle := Finset.single_le_sum (f := p) (fun r _ ↦ hp_nonneg r) hr₀
      linarith
    have hout_le : (∑ i : V, ∑ j : V, if c i = r₀ ∧ c j ≠ r₀ then A i j else 0) ≤
        2 * totalEdgeWeight A - communityDegreeSum A c r₀ := by
      have hle1 : (∑ i : V, ∑ j : V, if c i = r₀ ∧ c j ≠ r₀ then A i j else 0) ≤
          ∑ i : V, ∑ j : V, if c j ≠ r₀ then A i j else 0 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : c j ≠ r₀
        · by_cases hi : c i = r₀ <;> simp [hi, hj, hA i j]
        · simp [hj]
      have hcomp : (∑ i : V, ∑ j : V, if c j ≠ r₀ then A i j else 0) =
          2 * totalEdgeWeight A - communityDegreeSum A c r₀ := by
        rw [Finset.sum_comm]
        have hcol : ∀ j : V, (∑ i : V, if c j ≠ r₀ then A i j else 0) =
            if c j ≠ r₀ then weightedDegree A j else 0 := fun j ↦ by
          by_cases hj : c j ≠ r₀
          · have htrue : (c j ≠ r₀) = True := eq_true hj
            simp only [htrue, ↓reduceIte]
            rw [weightedDegree_eq_sum]
            refine Finset.sum_congr rfl fun i _ ↦ hSymm.apply j i
          · have hjeq : c j = r₀ := not_not.mp hj
            simp [hjeq]
        simp_rw [hcol]
        have hadd : (∑ j : V, if c j ≠ r₀ then weightedDegree A j else 0) +
            communityDegreeSum A c r₀ = 2 * totalEdgeWeight A := by
          have hunfold : communityDegreeSum A c r₀ =
              ∑ j : V, if c j = r₀ then weightedDegree A j else 0 := by
            unfold communityDegreeSum
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> rfl
          rw [hunfold, ← Finset.sum_add_distrib, ← sum_weightedDegree]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : c j = r₀ <;> simp [hj]
        linarith
      linarith
    have hsplit_deg : communityInternalWeight A c r₀ +
        (∑ i : V, ∑ j : V, if c i = r₀ ∧ c j ≠ r₀ then A i j else 0) =
        communityDegreeSum A c r₀ := by
      have hunf_in : communityInternalWeight A c r₀ =
          ∑ i : V, ∑ j : V, if c i = r₀ ∧ c j = r₀ then A i j else 0 := by
        unfold communityInternalWeight
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> rfl
      have hunf_deg : communityDegreeSum A c r₀ =
          ∑ i : V, if c i = r₀ then weightedDegree A i else 0 := by
        unfold communityDegreeSum
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> rfl
      rw [hunf_in, hunf_deg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      by_cases hi : c i = r₀
      · simp only [hi, true_and, ↓reduceIte, weightedDegree]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : c j = r₀ <;> simp [hj]
      · simp [hi]
    have hint_lb : 2 * p r₀ - 1 ≤ communityInternalWeight A c r₀ / (2 * totalEdgeWeight A) := by
      have hraw : 2 * communityDegreeSum A c r₀ - 2 * totalEdgeWeight A ≤
          communityInternalWeight A c r₀ := by linarith
      have hdiv := div_le_div_of_nonneg_right hraw h2m_pos.le
      have hrew : (2 * communityDegreeSum A c r₀ - 2 * totalEdgeWeight A) /
          (2 * totalEdgeWeight A) = 2 * p r₀ - 1 := by
        simp only [p]
        field_simp [h2m_ne]
      linarith
    have hsum_in_lb : 2 * p r₀ - 1 ≤
        ∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A) :=
      le_trans hint_lb
        (Finset.single_le_sum
          (f := fun r ↦ communityInternalWeight A c r / (2 * totalEdgeWeight A))
          (fun r _ ↦ hint_nonneg r) hr₀)
    have herase_sum : ∑ r ∈ S.erase r₀, p r = 1 - p r₀ := by
      have hadd := Finset.add_sum_erase S p hr₀
      linarith
    have hsq_ub : ∑ r ∈ S, (p r) ^ 2 ≤ (p r₀) ^ 2 + (1 - p r₀) ^ 2 := by
      rw [← Finset.add_sum_erase S (fun r ↦ (p r) ^ 2) hr₀]
      have herase_sq : ∑ r ∈ S.erase r₀, (p r) ^ 2 ≤ (1 - p r₀) ^ 2 := by
        have hpt : ∀ r ∈ S.erase r₀, (p r) ^ 2 ≤ (1 - p r₀) * p r := fun r hr ↦ by
          have hle : p r ≤ 1 - p r₀ := by
            rw [← herase_sum]
            exact Finset.single_le_sum (f := p) (fun t _ ↦ hp_nonneg t) hr
          rw [sq]
          exact mul_le_mul_of_nonneg_right hle (hp_nonneg r)
        calc
          ∑ r ∈ S.erase r₀, (p r) ^ 2 ≤ ∑ r ∈ S.erase r₀, (1 - p r₀) * p r :=
            Finset.sum_le_sum hpt
          _ = (1 - p r₀) * ∑ r ∈ S.erase r₀, p r := (Finset.mul_sum _ _ _).symm
          _ = (1 - p r₀) ^ 2 := by rw [herase_sum, sq]
      linarith
    have hquad : -(1 / 2 : ℝ) ≤ (2 * p r₀ - 1) - ((p r₀) ^ 2 + (1 - p r₀) ^ 2) := by
      nlinarith
    have hsub : (2 * p r₀ - 1) - ((p r₀) ^ 2 + (1 - p r₀) ^ 2) ≤
        (∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A)) -
          ∑ r ∈ S, (p r) ^ 2 := by
      linarith
    exact le_trans hquad hsub
  · push Not at hbig
    have hsum_in_nonneg : 0 ≤ ∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A) :=
      Finset.sum_nonneg fun r _ ↦ hint_nonneg r
    have hsq_le : ∑ r ∈ S, (p r) ^ 2 ≤ 1 / 2 := by
      calc
        ∑ r ∈ S, (p r) ^ 2 ≤ ∑ r ∈ S, (1 / 2 : ℝ) * p r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hbig r hr) (hp_nonneg r)
        _ = (1 / 2 : ℝ) * ∑ r ∈ S, p r := (Finset.mul_sum _ _ _).symm
        _ = 1 / 2 := by rw [hp_sum, mul_one]
    have hfinal : -(1 / 2 : ℝ) ≤
        (∑ r ∈ S, communityInternalWeight A c r / (2 * totalEdgeWeight A)) -
          ∑ r ∈ S, (p r) ^ 2 := by
      linarith
    exact hfinal

/-! ### 3. Asymptotic Sharpness ($\sup Q = 1$) and Lower-Bound Sharpness ($Q = -1/2$) -/

/-- Adjacency matrix of the `K`-edge matching graph ($K$ disjoint copies of $K_2$) on
`Fin K × Bool`. -/
def disjointEdgesAdj (K : ℕ) : Matrix (Fin K × Bool) (Fin K × Bool) ℝ :=
  Matrix.of fun u v ↦ if u.1 = v.1 ∧ u.2 ≠ v.2 then 1 else 0

/-- `disjointEdgesAdj K` is symmetric. -/
theorem isSymm_disjointEdgesAdj (K : ℕ) : (disjointEdgesAdj K).IsSymm := by
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  simp only [Matrix.transpose_apply, disjointEdgesAdj, Matrix.of_apply]
  by_cases h1 : r₁ = r₂
  · subst h1
    by_cases h2 : b₁ = b₂
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

/-- `disjointEdgesAdj K` has nonnegative entries. -/
theorem disjointEdgesAdj_nonneg (K : ℕ) (u v : Fin K × Bool) :
    0 ≤ disjointEdgesAdj K u v := by
  simp only [disjointEdgesAdj, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Every vertex of `disjointEdgesAdj K` has weighted degree `1`. -/
theorem weightedDegree_disjointEdgesAdj (K : ℕ) (u : Fin K × Bool) :
    weightedDegree (disjointEdgesAdj K) u = 1 := by
  rw [weightedDegree, Fintype.sum_prod_type]
  have h1 : ∀ r : Fin K, (∑ b : Bool, disjointEdgesAdj K u (r, b)) =
      if r = u.1 then 1 else 0 := fun r ↦ by
    by_cases hr : r = u.1
    · subst hr
      cases hu : u.2 <;> simp [disjointEdgesAdj, hu]
    · have hne : u.1 ≠ r := Ne.symm hr
      simp [disjointEdgesAdj, hr, hne]
  simp_rw [h1]
  simp

/-- The `K`-edge matching has total edge weight `K`. -/
theorem totalEdgeWeight_disjointEdgesAdj (K : ℕ) :
    totalEdgeWeight (disjointEdgesAdj K) = (K : ℝ) := by
  have h2m : 2 * totalEdgeWeight (disjointEdgesAdj K) = 2 * (K : ℝ) := by
    rw [← sum_weightedDegree]
    simp_rw [weightedDegree_disjointEdgesAdj]
    simp [Fintype.card_prod]
    ring
  linarith

/-- Partitioning the `K`-edge matching ($K \ge 1$) into its `K` edges achieves exact modularity
$1 - \gamma / K$. -/
theorem modularity_disjointEdgesAdj {K : ℕ} (hK : 1 ≤ K) (γ : ℝ) :
    modularity (disjointEdgesAdj K) γ Prod.fst = 1 - γ / (K : ℝ) := by
  rw [modularity_eq_sum_communities]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hm : totalEdgeWeight (disjointEdgesAdj K) = (K : ℝ) := totalEdgeWeight_disjointEdgesAdj K
  have hterm : ∀ r : Fin K,
      communityInternalWeight (disjointEdgesAdj K) Prod.fst r / (2 * (K : ℝ)) -
        γ * (communityDegreeSum (disjointEdgesAdj K) Prod.fst r / (2 * (K : ℝ))) ^ 2 =
      1 / (K : ℝ) - γ / (K : ℝ) ^ 2 := fun r ↦ by
    have hin : communityInternalWeight (disjointEdgesAdj K) Prod.fst r = 2 := by
      rw [communityInternalWeight_eq_sum, Fintype.sum_prod_type]
      have houter : ∀ r₁ : Fin K,
          (∑ b₁ : Bool, ∑ v : Fin K × Bool,
            if (r₁, b₁).1 = r ∧ v.1 = r then disjointEdgesAdj K (r₁, b₁) v else 0) =
          if r₁ = r then 2 else 0 := fun r₁ ↦ by
        by_cases hr₁ : r₁ = r
        · subst hr₁
          simp only [true_and, ↓reduceIte]
          have hinner : ∀ b₁ : Bool,
              (∑ v : Fin K × Bool,
                if v.1 = r₁ then disjointEdgesAdj K (r₁, b₁) v else 0) = 1 :=
            fun b₁ ↦ by
              rw [Fintype.sum_prod_type]
              refine (Finset.sum_congr rfl fun r₂ _ ↦ show
                (∑ b₂ : Bool,
                  if (r₂, b₂).1 = r₁ then
                    disjointEdgesAdj K (r₁, b₁) (r₂, b₂) else 0) =
                  if r₂ = r₁ then 1 else 0 by
                by_cases hr₂ : r₂ = r₁
                · subst hr₂; cases b₁ <;> simp [disjointEdgesAdj]
                · simp [hr₂]).trans (by simp)
          exact (Finset.sum_congr rfl fun b₁ _ ↦ hinner b₁).trans
            (show (∑ _b₁ : Bool, (1 : ℝ)) = 2 by rw [Fintype.sum_bool]; norm_num)
        · simp [hr₁]
      exact (Finset.sum_congr rfl fun r₁ _ ↦ houter r₁).trans (by simp)
    have hdeg : communityDegreeSum (disjointEdgesAdj K) Prod.fst r = 2 := by
      rw [communityDegreeSum_eq_sum, Fintype.sum_prod_type]
      have hcol : ∀ r₁ : Fin K,
          (∑ b₁ : Bool, if r₁ = r then weightedDegree (disjointEdgesAdj K) (r₁, b₁) else 0) =
          if r₁ = r then 2 else 0 := fun r₁ ↦ by
        by_cases hr₁ : r₁ = r
        · subst hr₁
          simp [weightedDegree_disjointEdgesAdj]
        · simp [hr₁]
      simp_rw [hcol]
      simp
    rw [hin, hdeg]
    field_simp [hKne]
  rw [hm]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKne]

/-- **Supremum equals 1**: for every $\varepsilon > 0$, there exists $K \ge 1$ whose $K$-edge
matching achieves modularity strictly between $1 - \varepsilon$ and $1$. -/
theorem exists_modularity_gt_one_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧
      1 - ε < modularity (disjointEdgesAdj K) 1 Prod.fst ∧
      modularity (disjointEdgesAdj K) 1 Prod.fst < 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let K : ℕ := max 1 N
  have hK1 : 1 ≤ K := le_max_left 1 N
  have hKN : (1 / ε : ℝ) < (K : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hinv_lt : 1 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKpos]
    have h1 : 1 < (K : ℝ) * ε := by
      have hmul := (div_lt_iff₀ hε).mp hKN
      linarith
    linarith
  refine ⟨K, hK1, ?_, ?_⟩
  · rw [modularity_disjointEdgesAdj hK1 1]
    linarith
  · rw [modularity_disjointEdgesAdj hK1 1]
    have hpos : 0 < 1 / (K : ℝ) := div_pos one_pos hKpos
    linarith

/-- **Lower-bound sharpness**: separating the two vertices of $K_2$ (`disjointEdgesAdj 1`) into
two singleton communities achieves exact modularity `-1/2`. -/
theorem modularity_disjointEdgesAdj_one_snd :
    modularity (disjointEdgesAdj 1) 1 Prod.snd = -(1 / 2 : ℝ) := by
  rw [modularity_eq_sum_communities, totalEdgeWeight_disjointEdgesAdj]
  have hterm : ∀ b : Bool,
      communityInternalWeight (disjointEdgesAdj 1) Prod.snd b / (2 * (1 : ℕ)) -
        1 * (communityDegreeSum (disjointEdgesAdj 1) Prod.snd b / (2 * (1 : ℕ))) ^ 2 =
      -(1 / 4 : ℝ) := fun b ↦ by
    have hin : communityInternalWeight (disjointEdgesAdj 1) Prod.snd b = 0 := by
      unfold communityInternalWeight
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases h : u.2 = b ∧ v.2 = b
      · simp [h, disjointEdgesAdj]
      · simp [h]
    have hdeg : communityDegreeSum (disjointEdgesAdj 1) Prod.snd b = 1 := by
      unfold communityDegreeSum
      rw [Fintype.sum_prod_type]
      simp [weightedDegree_disjointEdgesAdj]
    rw [hin, hdeg]
    norm_num
  simp_rw [hterm]
  simp only [Fintype.sum_bool]
  norm_num

end ModularityCore

/-! ### 4. One-Hot Binary QUBO Formulation (Eqs. (5)–(7)) and 2-Community Ising Form -/

section ModularityQuboBase

variable {V : Type*}

/-- **Equation (6)** (`arXiv:2311.05196`, §II.B): each vertex `i` is allocated to exactly one
community, $\sum_{k=0}^{K-1} x_{ik} = 1$. -/
def SatisfiesOneHot {K : ℕ} (X : V × Fin K → ℝ) : Prop :=
  ∀ i : V, ∑ k : Fin K, X (i, k) = 1

/-- One-hot binary indicator vector $x_{ik} = \delta(c_i, k)$ of a community assignment
`c : V → Fin K`. -/
def oneHotEncode {K : ℕ} (c : V → Fin K) : V × Fin K → ℝ :=
  fun ik ↦ if c ik.1 = ik.2 then 1 else 0

/-- Every one-hot encoding is a binary vector. -/
theorem isBinaryVector_oneHotEncode {K : ℕ} (c : V → Fin K) :
    IsBinaryVector (oneHotEncode c) := IsBinaryVector.of_forall fun ⟨i, k⟩ ↦ by
  simp only [oneHotEncode]
  split_ifs
  · right; rfl
  · left; rfl

/-- Every one-hot encoding satisfies the one-hot constraint Equation (6). -/
theorem satisfiesOneHot_oneHotEncode {K : ℕ} (c : V → Fin K) :
    SatisfiesOneHot (oneHotEncode c) := by
  intro i
  simp only [oneHotEncode, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `oneHotEncode` is injective on community assignments. -/
theorem oneHotEncode_injective {K : ℕ} : Function.Injective (oneHotEncode (V := V) (K := K)) := by
  intro c₁ c₂ hEq
  funext i
  have h := congrFun hEq (i, c₁ i)
  simp only [oneHotEncode, ↓reduceIte] at h
  by_contra hne
  have hne' : c₂ i ≠ c₁ i := Ne.symm hne
  simp only [hne', ↓reduceIte] at h
  norm_num at h

/-- **Exact characterization of Equation (6)**: a vector `X : V × Fin K → ℝ` is binary and
satisfies `SatisfiesOneHot X` if and only if `X = oneHotEncode c` for a (unique) community
assignment `c : V → Fin K`. -/
theorem isBinaryVector_and_satisfiesOneHot_iff {K : ℕ} (X : V × Fin K → ℝ) :
    (IsBinaryVector X ∧ SatisfiesOneHot X) ↔ ∃ c : V → Fin K, X = oneHotEncode c := by
  constructor
  · rintro ⟨hbin, hoh⟩
    have hex : ∀ i : V, ∃ k : Fin K, X (i, k) = 1 ∧ ∀ l : Fin K, l ≠ k → X (i, l) = 0 := by
      intro i
      have hsum : ∑ k : Fin K, X (i, k) = 1 := hoh i
      have hnonneg : ∀ k : Fin K, 0 ≤ X (i, k) := fun k ↦ by
        rcases hbin.eq_zero_or_one (i, k) with h0 | h1 <;> linarith
      have hex1 : ∃ k : Fin K, X (i, k) = 1 := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ k : Fin K, X (i, k) = 0 := fun k ↦
          (hbin.eq_zero_or_one (i, k)).resolve_right (hnone k)
        simp only [hall0, Finset.sum_const_zero] at hsum
        norm_num at hsum
      obtain ⟨k, hk1⟩ := hex1
      refine ⟨k, hk1, fun l hlk ↦ ?_⟩
      have herase : ∑ j ∈ Finset.univ.erase k, X (i, j) = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ X (i, j)) (Finset.mem_univ k)
        linarith
      have hmem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp herase l hmem
    choose c hc1 hc0 using hex
    refine ⟨c, funext fun ⟨i, k⟩ ↦ ?_⟩
    simp only [oneHotEncode]
    by_cases h : c i = k
    · subst h; simp [hc1 i]
    · simp [h, hc0 i k (Ne.symm h)]
  · rintro ⟨c, rfl⟩
    exact ⟨isBinaryVector_oneHotEncode c, satisfiesOneHot_oneHotEncode c⟩

end ModularityQuboBase

section ModularityQubo

variable {V : Type*} [Fintype V]

/-- **Equation (7)** (`arXiv:2311.05196`, §II.B): each community `k` contains at least one vertex,
$\sum_{i} x_{ik} \ge 1$. -/
def SatisfiesNonemptyGroups {K : ℕ} (X : V × Fin K → ℝ) : Prop :=
  ∀ k : Fin K, 1 ≤ ∑ i : V, X (i, k)

/-- **Exact characterization of Equation (7)**: a one-hot assignment `oneHotEncode c` satisfies
`SatisfiesNonemptyGroups` if and only if `c : V → Fin K` is surjective. -/
theorem satisfiesNonemptyGroups_oneHotEncode_iff {K : ℕ} (c : V → Fin K) :
    SatisfiesNonemptyGroups (oneHotEncode c) ↔ Function.Surjective c := by
  constructor
  · intro hne k
    have hge := hne k
    by_contra hmiss
    push Not at hmiss
    have hzero : ∑ i : V, oneHotEncode c (i, k) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [oneHotEncode, hmiss i]
    linarith
  · intro hsurj k
    obtain ⟨i₀, hi₀⟩ := hsurj k
    have hnonneg : ∀ i : V, 0 ≤ oneHotEncode c (i, k) := fun i ↦ by
      simp only [oneHotEncode]; split_ifs <;> norm_num
    have hsingle := Finset.single_le_sum (f := fun i ↦ oneHotEncode c (i, k))
      (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀)
    simpa [oneHotEncode, hi₀] using hsingle

/-- **Joint feasibility of Equations (6)–(7)**: on a nonempty finite vertex set `V`, a binary
vector satisfying both (6) and (7) exists if and only if `1 ≤ K ≤ |V|`. -/
theorem exists_feasible_oneHot_nonempty_iff [Nonempty V] {K : ℕ} :
    (∃ X : V × Fin K → ℝ,
      IsBinaryVector X ∧ SatisfiesOneHot X ∧ SatisfiesNonemptyGroups X) ↔
      1 ≤ K ∧ K ≤ Fintype.card V := by
  constructor
  · rintro ⟨X, hbin, hoh, hne⟩
    obtain ⟨c, rfl⟩ := (isBinaryVector_and_satisfiesOneHot_iff X).mp ⟨hbin, hoh⟩
    have hsurj : Function.Surjective c := (satisfiesNonemptyGroups_oneHotEncode_iff c).mp hne
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hK1 : 1 ≤ K := Nat.pos_of_ne_zero (by
      rintro rfl
      exact Fin.elim0 (c v₀))
    have hKcard : K ≤ Fintype.card V := by
      have hle := Fintype.card_le_of_surjective c hsurj
      simpa using hle
    exact ⟨hK1, hKcard⟩
  · rintro ⟨hK1, hKcard⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let c : V → Fin K := fun v ↦
      if h : (e v : ℕ) < K then ⟨e v, h⟩ else ⟨0, hK1⟩
    have hsurj : Function.Surjective c := fun k ↦ by
      have hk : (k : ℕ) < Fintype.card V := lt_of_lt_of_le k.isLt hKcard
      refine ⟨e.symm ⟨k, hk⟩, ?_⟩
      simp only [c, Equiv.apply_symm_apply, k.isLt, ↓reduceDIte, Fin.eta]
    exact ⟨oneHotEncode c, isBinaryVector_oneHotEncode c, satisfiesOneHot_oneHotEncode c,
      (satisfiesNonemptyGroups_oneHotEncode_iff c).mpr hsurj⟩

/-- The Kronecker-product modularity QUBO matrix $Q_{\mathrm{mat}} = B \otimes I_K$
indexing Equation (5) (`arXiv:2311.05196`, §II.B). -/
noncomputable def modularityQuboMatrix (A : Matrix V V ℝ) (γ : ℝ) (K : ℕ) :
    Matrix (V × Fin K) (V × Fin K) ℝ :=
  Matrix.kroneckerMap (· * ·) (modularityMatrix A γ) (1 : Matrix (Fin K) (Fin K) ℝ)

/-- Symmetry of `modularityQuboMatrix A γ K` for symmetric `A`. -/
theorem isSymm_modularityQuboMatrix {A : Matrix V V ℝ} (hSymm : A.IsSymm) (γ : ℝ) (K : ℕ) :
    (modularityQuboMatrix A γ K).IsSymm := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.transpose_apply, modularityQuboMatrix, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  have hB : modularityMatrix A γ j i = modularityMatrix A γ i j :=
    (isSymm_modularityMatrix hSymm γ).apply i j
  by_cases hkl : k = l
  · subst hkl; simp [hB]
  · simp [hkl, Ne.symm hkl]

/-- **Equation (5)** (`arXiv:2311.05196`, §II.B): the minimization objective
$M = -X^T Q_{\mathrm{mat}} X$ for Digital Annealer community detection. -/
noncomputable def modularityQuboObj (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ} (X : V × Fin K → ℝ) : ℝ :=
  -quboEnergy (modularityQuboMatrix A γ K) X

/-- Explicit community-summed expansion of `modularityQuboObj`:
$M(X) = -\sum_{k=0}^{K-1} \sum_{i,j} B_{ij} x_{ik} x_{jk}$. -/
theorem modularityQuboObj_eq_neg_sum (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ}
    (X : V × Fin K → ℝ) :
    modularityQuboObj A γ X =
      -∑ k : Fin K, ∑ i : V, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k) := by
  rw [modularityQuboObj, quboEnergy_eq_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : V,
      (∑ k : Fin K, ∑ jl : V × Fin K,
        modularityQuboMatrix A γ K (i, k) jl * X (i, k) * X jl) =
      ∑ k : Fin K, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k) := fun i ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : ∀ l : Fin K,
        modularityQuboMatrix A γ K (i, k) (j, l) * X (i, k) * X (j, l) =
          if l = k then modularityMatrix A γ i j * X (i, k) * X (j, k) else 0 := fun l ↦ by
      simp only [modularityQuboMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk, Ne.symm hlk]
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-- **Equation (5) Main Identity** (`arXiv:2311.05196`, §II.B):
on every one-hot encoding `oneHotEncode c`, $M(\mathrm{oneHot}(c)) = -Q(A, \gamma, c)$. -/
theorem modularityQuboObj_oneHotEncode (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ} (c : V → Fin K) :
    modularityQuboObj A γ (oneHotEncode c) = -modularity A γ c := by
  rw [modularityQuboObj_eq_neg_sum, modularity_eq_sum_modularityMatrix]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (∑ k : Fin K, modularityMatrix A γ i j *
      oneHotEncode c (i, k) * oneHotEncode c (j, k)) =
      modularityMatrix A γ i j * if c i = c j then 1 else 0 := by
    by_cases hij : c i = c j
    · have hite : ∀ k : Fin K,
          modularityMatrix A γ i j * oneHotEncode c (i, k) * oneHotEncode c (j, k) =
          if k = c i then modularityMatrix A γ i j else 0 := fun k ↦ by
        simp only [oneHotEncode]
        by_cases hk : k = c i
        · subst hk; simp [hij]
        · simp [hk, Ne.symm hk]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hij, mul_one]
    · have hzero : ∀ k : Fin K,
          modularityMatrix A γ i j * oneHotEncode c (i, k) * oneHotEncode c (j, k) = 0 :=
        fun k ↦ by
          simp only [oneHotEncode]
          by_cases h1 : c i = k
          · have h2 : c j ≠ k := fun h2 ↦ hij (h1.trans h2.symm)
            simp [h1, h2]
          · simp [h1]
      simp [hij, hzero]
  exact hprod

/-- **Modularity / QUBO optimization equivalence under Equation (6)**:
`oneHotEncode c` minimizes `modularityQuboObj A γ` over binary one-hot vectors if and only if
`c` maximizes `modularity A γ` over `V → Fin K`. -/
theorem modularityQuboObj_min_iff_modularity_max (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ}
    (c : V → Fin K) :
    (∀ X : V × Fin K → ℝ, IsBinaryVector X → SatisfiesOneHot X →
      modularityQuboObj A γ (oneHotEncode c) ≤ modularityQuboObj A γ X) ↔
      (∀ c' : V → Fin K, modularity A γ c' ≤ modularity A γ c) := by
  constructor
  · intro hmin c'
    have hle := hmin (oneHotEncode c') (isBinaryVector_oneHotEncode c')
      (satisfiesOneHot_oneHotEncode c')
    rw [modularityQuboObj_oneHotEncode, modularityQuboObj_oneHotEncode] at hle
    linarith
  · intro hmax X hbin hoh
    obtain ⟨c', rfl⟩ := (isBinaryVector_and_satisfiesOneHot_iff X).mp ⟨hbin, hoh⟩
    rw [modularityQuboObj_oneHotEncode, modularityQuboObj_oneHotEncode]
    linarith [hmax c']

/-- **Modularity / QUBO optimization equivalence under Equations (6) & (7)**:
`oneHotEncode c` is feasible for Equation (7) and minimizes `modularityQuboObj A γ` over binary
vectors satisfying both (6) and (7) if and only if `c` is surjective and maximizes
`modularity A γ` over all surjective `K`-community assignments. -/
theorem modularityQuboObj_min_nonempty_iff_modularity_max_surj (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ}
    (c : V → Fin K) :
    (SatisfiesNonemptyGroups (oneHotEncode c) ∧
      ∀ X : V × Fin K → ℝ, IsBinaryVector X → SatisfiesOneHot X → SatisfiesNonemptyGroups X →
        modularityQuboObj A γ (oneHotEncode c) ≤ modularityQuboObj A γ X) ↔
      (Function.Surjective c ∧
        ∀ c' : V → Fin K, Function.Surjective c' → modularity A γ c' ≤ modularity A γ c) := by
  constructor
  · rintro ⟨hne, hmin⟩
    refine ⟨(satisfiesNonemptyGroups_oneHotEncode_iff c).mp hne, fun c' hc' ↦ ?_⟩
    have hle := hmin (oneHotEncode c') (isBinaryVector_oneHotEncode c')
      (satisfiesOneHot_oneHotEncode c')
      ((satisfiesNonemptyGroups_oneHotEncode_iff c').mpr hc')
    rw [modularityQuboObj_oneHotEncode, modularityQuboObj_oneHotEncode] at hle
    linarith
  · rintro ⟨hc, hmax⟩
    refine ⟨(satisfiesNonemptyGroups_oneHotEncode_iff c).mpr hc, fun X hbin hoh hne ↦ ?_⟩
    obtain ⟨c', rfl⟩ := (isBinaryVector_and_satisfiesOneHot_iff X).mp ⟨hbin, hoh⟩
    have hc' : Function.Surjective c' := (satisfiesNonemptyGroups_oneHotEncode_iff c').mp hne
    rw [modularityQuboObj_oneHotEncode, modularityQuboObj_oneHotEncode]
    linarith [hmax c' hc']

/-- Permuting community labels by `σ : Equiv.Perm (Fin K)` preserves `modularityQuboObj`. -/
theorem modularityQuboObj_perm (A : Matrix V V ℝ) (γ : ℝ) {K : ℕ}
    (σ : Equiv.Perm (Fin K)) (X : V × Fin K → ℝ) :
    modularityQuboObj A γ (fun ik ↦ X (ik.1, σ.symm ik.2)) = modularityQuboObj A γ X := by
  rw [modularityQuboObj_eq_neg_sum, modularityQuboObj_eq_neg_sum]
  congr 1
  exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

/-- **Exact 2-community Ising model reduction ($K = 2, \gamma = 1$)** (`arXiv:2311.05196`, §II.B):
for any spin configuration $s \in \{-1, 1\}^V$ encoding two communities
$c_i = 0 \iff s_i = 1$, modularity equals the negated zero-field Ising Hamiltonian
with interaction matrix $w = \frac{1}{2} B$. -/
theorem modularity_two_eq_neg_isingEnergy {A : Matrix V V ℝ} (hPos : 0 < totalEdgeWeight A)
    {s : V → ℝ} (hs : IsSpinVector s) :
    modularity A 1 (fun i : V ↦ if s i = 1 then (0 : Fin 2) else 1) =
      -isingEnergy ((1 / 2 : ℝ) • modularityMatrix A 1) 0 s := by
  rw [modularity_eq_sum_modularityMatrix, isingEnergy_zero_field, neg_neg, quboEnergy_smul,
    quboEnergy_eq_sum]
  have hzero : ∑ i : V, ∑ j : V, modularityMatrix A 1 i j = 0 := sum_modularityMatrix_one hPos
  have hdelta : ∀ i j : V,
      (if (if s i = 1 then (0 : Fin 2) else 1) = (if s j = 1 then (0 : Fin 2) else 1)
        then (1 : ℝ) else 0) = (1 + s i * s j) / 2 := fun i j ↦ by
    rcases hs.eq_neg_one_or_one i with hi | hi <;> rcases hs.eq_neg_one_or_one j with hj | hj <;>
      simp only [hi, hj] <;> norm_num
  simp_rw [hdelta]
  have hsplit : (∑ i : V, ∑ j : V, modularityMatrix A 1 i j * ((1 + s i * s j) / 2)) =
      (1 / 2) * (∑ i : V, ∑ j : V, modularityMatrix A 1 i j) +
      (1 / 2) * (∑ i : V, ∑ j : V, modularityMatrix A 1 i j * s i * s j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hzero, mul_zero, zero_add]

/-! ### 5. Exact Quadratic Penalty Formulation of Equation (6) -/

/-- Quadratic penalty $\sum_i (\sum_k x_{ik} - 1)^2$ enforcing the one-hot constraint (Eq. (6)). -/
def oneHotPenalty {K : ℕ} (X : V × Fin K → ℝ) : ℝ :=
  ∑ i : V, ((∑ k : Fin K, X (i, k)) - 1) ^ 2

/-- QUBO matrix whose quadratic form equals `oneHotPenalty X - |V|` on binary vectors. -/
def oneHotPenaltyMatrix [DecidableEq V] (K : ℕ) : Matrix (V × Fin K) (V × Fin K) ℝ :=
  Matrix.of fun ik jl ↦
    if ik.1 = jl.1 then (if ik.2 = jl.2 then -1 else 1) else 0

/-- Penalized unconstrained modularity QUBO objective
$M(X) + \lambda \sum_i (\sum_k x_{ik} - 1)^2$. -/
noncomputable def penalizedModularityQubo (A : Matrix V V ℝ) (γ lam : ℝ) {K : ℕ}
    (X : V × Fin K → ℝ) : ℝ :=
  modularityQuboObj A γ X + lam * oneHotPenalty X

/-- `oneHotPenalty` is always nonnegative. -/
theorem oneHotPenalty_nonneg {K : ℕ} (X : V × Fin K → ℝ) : 0 ≤ oneHotPenalty X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `oneHotPenalty X = 0` if and only if `SatisfiesOneHot X`. -/
theorem oneHotPenalty_eq_zero_iff {K : ℕ} (X : V × Fin K → ℝ) :
    oneHotPenalty X = 0 ↔ SatisfiesOneHot X := by
  rw [oneHotPenalty, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i
    have hi := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · intro h i _
    rw [h i, sub_self, zero_pow (by norm_num)]

/-- Exact QUBO representation of `oneHotPenalty` on binary vectors:
$\sum_i (\sum_k x_{ik} - 1)^2 = X^T P X + |V|$. -/
theorem oneHotPenalty_eq_qubo_add_card [DecidableEq V] {K : ℕ} {X : V × Fin K → ℝ}
    (hbin : IsBinaryVector X) :
    oneHotPenalty X = quboEnergy (oneHotPenaltyMatrix (V := V) K) X + (Fintype.card V : ℝ) := by
  have hq : quboEnergy (oneHotPenaltyMatrix (V := V) K) X =
      ∑ i : V, (((∑ k : Fin K, X (i, k)) - 1) ^ 2 - 1) := by
    rw [quboEnergy_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ k : Fin K,
        (∑ jl : V × Fin K, oneHotPenaltyMatrix (V := V) K (i, k) jl * X (i, k) * X jl) =
        ∑ l : Fin K, (if k = l then (-1 : ℝ) else 1) * X (i, k) * X (i, l) := fun k ↦ by
      rw [Fintype.sum_prod_type]
      have hcol : ∀ j : V,
          (∑ l : Fin K, oneHotPenaltyMatrix (V := V) K (i, k) (j, l) * X (i, k) * X (j, l)) =
          if j = i then ∑ l : Fin K, (if k = l then (-1 : ℝ) else 1) * X (i, k) * X (i, l)
          else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [oneHotPenaltyMatrix]
        · have hij : i ≠ j := Ne.symm hji
          simp [oneHotPenaltyMatrix, hji, hij]
      simp only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner]
    have hsplit : ∀ k l : Fin K,
        (if k = l then (-1 : ℝ) else 1) * X (i, k) * X (i, l) =
          X (i, k) * X (i, l) - if k = l then 2 * (X (i, k) * X (i, k)) else 0 := fun k l ↦ by
      by_cases hkl : k = l
      · subst hkl; simp; ring
      · simp [hkl]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hfirst : (∑ k : Fin K, ∑ l : Fin K, X (i, k) * X (i, l)) =
        (∑ k : Fin K, X (i, k)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have hsecond : (∑ k : Fin K, ∑ l : Fin K, if k = l then 2 * (X (i, k) * X (i, k)) else 0) =
        2 * ∑ k : Fin K, X (i, k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hbin.mul_self (i, k)]
    rw [hfirst, hsecond]
    ring
  rw [hq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    oneHotPenalty]
  ring

private theorem modularityQuboObj_ge_neg_card {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hPos : 0 < totalEdgeWeight A) {γ : ℝ} (hγ : 0 ≤ γ) {K : ℕ}
    {X : V × Fin K → ℝ} (hbin : IsBinaryVector X) :
    -(K : ℝ) ≤ modularityQuboObj A γ X := by
  rw [modularityQuboObj_eq_neg_sum]
  have h2m_pos : 0 < 2 * totalEdgeWeight A := by linarith
  have hbound : ∀ k : Fin K,
      (∑ i : V, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k)) ≤ 1 := fun k ↦ by
    have hsplit : (∑ i : V, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k)) =
        (∑ i : V, ∑ j : V, A i j * X (i, k) * X (j, k)) / (2 * totalEdgeWeight A) -
        γ * ((∑ i : V, weightedDegree A i * X (i, k)) / (2 * totalEdgeWeight A)) ^ 2 := by
      have hterm : ∀ i j : V,
          modularityMatrix A γ i j * X (i, k) * X (j, k) =
            (A i j * X (i, k) * X (j, k)) / (2 * totalEdgeWeight A) -
            γ * (((weightedDegree A i * X (i, k)) * (weightedDegree A j * X (j, k))) /
              (2 * totalEdgeWeight A) ^ 2) := fun i j ↦ by
        rw [modularityMatrix_apply]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      congr 1
      rw [div_pow, sq (∑ i : V, weightedDegree A i * X (i, k)), Finset.sum_mul_sum]
    rw [hsplit]
    have h1 : (∑ i : V, ∑ j : V, A i j * X (i, k) * X (j, k)) / (2 * totalEdgeWeight A) ≤ 1 := by
      rw [div_le_one h2m_pos, two_mul_totalEdgeWeight, totalWeightSum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rcases hbin.eq_zero_or_one (i, k) with hi | hi <;>
        rcases hbin.eq_zero_or_one (j, k) with hj | hj
      · simp [hi, hA i j]
      · simp [hi, hA i j]
      · simp [hj, hA i j]
      · simp [hi, hj]
    have h2 : 0 ≤ γ * ((∑ i : V, weightedDegree A i * X (i, k)) / (2 * totalEdgeWeight A)) ^ 2 :=
      mul_nonneg hγ (sq_nonneg _)
    linarith
  have hsum_le : (∑ k : Fin K, ∑ i : V, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k)) ≤
      (K : ℝ) := by
    calc
      (∑ k : Fin K, ∑ i : V, ∑ j : V, modularityMatrix A γ i j * X (i, k) * X (j, k))
          ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hbound k
      _ = (K : ℝ) := by simp
  linarith

private theorem one_le_oneHotPenalty_of_not_satisfiesOneHot {K : ℕ} {X : V × Fin K → ℝ}
    (hbin : IsBinaryVector X) (hnot : ¬ SatisfiesOneHot X) :
    1 ≤ oneHotPenalty X := by
  unfold SatisfiesOneHot at hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨b, hb⟩ := exists_boolToBinary_eq hbin
  let n : ℕ := (Finset.univ.filter fun k : Fin K ↦ b (i₀, k) = true).card
  have hsum_nat : ∑ k : Fin K, X (i₀, k) = (n : ℝ) := by
    rw [← hb]
    simp_rw [boolToBinary_eq_ite]
    rw [Finset.sum_boole]
  have hn_ne : n ≠ 1 := by
    intro hn1
    apply hi₀
    rw [hsum_nat, hn1]
    norm_num
  have hsq_ge : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by
    cases hn : n with
    | zero => norm_num
    | succ m =>
      have hm0 : m ≠ 0 := by
        intro h0
        apply hn_ne
        rw [hn, h0]
      have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      push_cast
      nlinarith
  have hsingle := Finset.single_le_sum (f := fun i : V ↦ ((∑ k : Fin K, X (i, k)) - 1) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  rw [hsum_nat] at hsingle
  exact le_trans hsq_ge hsingle

/-- **Exact penalty threshold for Equation (6)**:
if $\lambda > K + \gamma - 1$ (in particular $\lambda > K$ at $\gamma = 1$), then every global
minimizer of `penalizedModularityQubo A γ lam` over unconstrained binary vectors automatically
satisfies `SatisfiesOneHot`. -/
theorem satisfiesOneHot_of_penalizedModularityQubo_min {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hPos : 0 < totalEdgeWeight A) {γ lam : ℝ} (hγ : 0 ≤ γ)
    {K : ℕ} (hK : 1 ≤ K) (hlam : (K : ℝ) + γ - 1 < lam)
    {X : V × Fin K → ℝ} (hbin : IsBinaryVector X)
    (hmin : ∀ Y : V × Fin K → ℝ, IsBinaryVector Y →
      penalizedModularityQubo A γ lam X ≤ penalizedModularityQubo A γ lam Y) :
    SatisfiesOneHot X := by
  by_contra hnot
  let c₀ : V → Fin K := fun _ ↦ ⟨0, hK⟩
  let X₀ : V × Fin K → ℝ := oneHotEncode c₀
  have hX₀_val : penalizedModularityQubo A γ lam X₀ = γ - 1 := by
    rw [penalizedModularityQubo, modularityQuboObj_oneHotEncode,
      modularity_const hPos γ (fun _ _ ↦ rfl),
      (oneHotPenalty_eq_zero_iff X₀).mpr (satisfiesOneHot_oneHotEncode c₀)]
    ring
  have hpen_ge : 1 ≤ oneHotPenalty X := one_le_oneHotPenalty_of_not_satisfiesOneHot hbin hnot
  have hlam_pos : 0 < lam := by
    have hK_ge : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  have hobj_ge : -(K : ℝ) ≤ modularityQuboObj A γ X := modularityQuboObj_ge_neg_card hA hPos hγ hbin
  have hX_ge : -(K : ℝ) + lam ≤ penalizedModularityQubo A γ lam X := by
    rw [penalizedModularityQubo]
    nlinarith
  have hle := hmin X₀ (isBinaryVector_oneHotEncode c₀)
  linarith

/-- Any unconstrained binary global minimizer of `penalizedModularityQubo A γ lam` with
$\lambda > K + \gamma - 1$ decodes to a global maximizer of `modularity A γ`. -/
theorem penalizedModularityQubo_min_maximizes_modularity {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hPos : 0 < totalEdgeWeight A) {γ lam : ℝ} (hγ : 0 ≤ γ)
    {K : ℕ} (hK : 1 ≤ K) (hlam : (K : ℝ) + γ - 1 < lam)
    {X : V × Fin K → ℝ} (hbin : IsBinaryVector X)
    (hmin : ∀ Y : V × Fin K → ℝ, IsBinaryVector Y →
      penalizedModularityQubo A γ lam X ≤ penalizedModularityQubo A γ lam Y) :
    ∃ c : V → Fin K, X = oneHotEncode c ∧
      ∀ c' : V → Fin K, modularity A γ c' ≤ modularity A γ c := by
  have hoh := satisfiesOneHot_of_penalizedModularityQubo_min hA hPos hγ hK hlam hbin hmin
  obtain ⟨c, rfl⟩ := (isBinaryVector_and_satisfiesOneHot_iff X).mp ⟨hbin, hoh⟩
  refine ⟨c, rfl, fun c' ↦ ?_⟩
  have hle := hmin (oneHotEncode c') (isBinaryVector_oneHotEncode c')
  rw [penalizedModularityQubo, penalizedModularityQubo,
    modularityQuboObj_oneHotEncode, modularityQuboObj_oneHotEncode,
    (oneHotPenalty_eq_zero_iff (oneHotEncode c)).mpr (satisfiesOneHot_oneHotEncode c),
    (oneHotPenalty_eq_zero_iff (oneHotEncode c')).mpr (satisfiesOneHot_oneHotEncode c')] at hle
  linarith

/-! ### 6. Concrete Non-Degenerate Witness -/

/-- Non-degenerate 2-community witness on the 2-edge matching `disjointEdgesAdj 2` (`4` vertices,
`2` communities): `Prod.fst` is surjective, achieves exact modularity `1/2`, and its one-hot
encoding satisfies Equations (5)–(7) and achieves `modularityQuboObj = -1/2`. -/
theorem witness_modularity_qubo_matching_two :
    let A := disjointEdgesAdj 2
    let c : Fin 2 × Bool → Fin 2 := Prod.fst
    let X := oneHotEncode c
    A.IsSymm ∧ (∀ u v, 0 ≤ A u v) ∧ 0 < totalEdgeWeight A ∧
      Function.Surjective c ∧
      IsBinaryVector X ∧ SatisfiesOneHot X ∧ SatisfiesNonemptyGroups X ∧
      modularity A 1 c = 1 / 2 ∧
      modularityQuboObj A 1 X = -(1 / 2) := by
  intro A c X
  have hPos : 0 < totalEdgeWeight A := by
    rw [totalEdgeWeight_disjointEdgesAdj]
    norm_num
  have hsurj : Function.Surjective c := fun k ↦ ⟨(k, false), rfl⟩
  have hmod : modularity A 1 c = 1 / 2 := by
    rw [modularity_disjointEdgesAdj (by norm_num) 1]
    norm_num
  have hobj : modularityQuboObj A 1 X = -(1 / 2) := by
    rw [modularityQuboObj_oneHotEncode, hmod]
  exact ⟨isSymm_disjointEdgesAdj 2, disjointEdgesAdj_nonneg 2, hPos, hsurj,
    isBinaryVector_oneHotEncode c, satisfiesOneHot_oneHotEncode c,
    (satisfiesNonemptyGroups_oneHotEncode_iff c).mpr hsurj, hmod, hobj⟩

end ModularityQubo

end Papers.arxiv_2311_05196
