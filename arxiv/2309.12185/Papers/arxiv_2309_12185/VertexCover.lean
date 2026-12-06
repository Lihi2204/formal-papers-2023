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

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2309_12185.Optimization
public import Papers.arxiv_2309_12185.Simplification

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End Solution Algorithm and Minimum Vertex Cover Reduction

This module formalizes the end-to-end soundness and optimality of the simplification-and-selection
algorithm for linear optimization subject to novel max-min fuzzy relational equalities
$\max_j \min(a_{ij}, x_i, x_j) = b_i$ on $[0, 1]^n$, together with the exact reduction of the
minimum vertex cover problem on undirected simple graphs to continuous max-min fuzzy relational
linear maximization and its structural optimality theory, under standard Lean axioms.

## Main declarations

* `reducedAdmissibleTripleSet`, `feasibleSet_eq_empty_and_not_exists_isGlobalMin_of_early_exit`,
  `isGlobalMin_of_mem_reducedAdmissibleTripleSet`, `exists_reducedAdmissibleTriple_isGlobalMin`:
  surviving admissible selection triples after matrix reduction, early-stopping infeasibility
  certificates, and discrete global optimality over the reduced search space.
* `vertexCoverIndicator`, `forall_rowMinMax_one_sub_eq_zero_iff_isVertexCover`,
  `one_sub_mem_feasibleSet_iff_isVertexCover`, `mem_feasibleSet_adjMatrix_iff_isIndepSet`,
  `mem_feasibleSet_adjMatrix_iff_isVertexCover`,
  `isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq`: equivalence between binary vertex cover
  formulations, independent sets, and continuous max-min fuzzy maximization over the adjacency
  matrix `G.adjMatrix ℝ`, establishing that every continuous global maximum is binary and yields a
  minimum vertex cover `{j | xStar j = 0}` of cardinality `G.vertexCoverNum`.
* `rowGtSet_adjMatrix_zero`, `rowLtSet_adjMatrix_zero`, `rowEqSet_adjMatrix_zero`,
  `groupFeasibleSet2_adjMatrix_zero`, `feasibleSet_adjMatrix_zero_eq_iUnion`,
  `upperMatM1_adjMatrix_zero`, `upperMatM2_adjMatrix_zero`: structural index-set, cell-union, and
  extended-real bound-matrix identities for `A = G.adjMatrix ℝ` and `b = 0`.
* `tripleUpperVec_adjMatrix_zero`, `maxCandidateVec_adjMatrix_zero_one`,
  `isGlobalMax_xUpper2_adjMatrix_iff`, `isGreatest_range_dotProduct_xUpper2_of_isGlobalMax`,
  `exists_eq_xUpper2_of_isGlobalMax`: candidate-vector collapse to $\overline{\mathbf{X}}_2(e')$
  and representation of every global maximum as $\overline{\mathbf{X}}_2(e^*)$ for some
  $e^* \in E'$.
* `xUpper2_adjMatrix_eq_zero_of_forall_eq_zero`, `xUpper2_adjMatrix_apply_eq_zero_of_eq_one`,
  `eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one`,
  `exists_eq_one_of_isGlobalMax_xUpper2`, `adjMatrix_eq_zero_of_isGlobalMax_xUpper2`: branch
  elimination along graph edges and pairwise non-adjacency of type-2 branch selections in optimal
  choices $e^*$.
* `exampleConnectedGraph`, `exampleConnectedGraph_connected`, `exampleSuboptimalCover`,
  `exampleMinCover`, `exampleConnectedGraph_vertexCoverNum`, `exampleOptChoice`,
  `isGlobalMax_exampleConnectedGraph`: concrete connected 4-vertex path graph witness verifying a
  non-minimum vertex cover of size $3$, a minimum vertex cover of size $2$, and an explicit optimal
  branch selection $e^*$.

## Source correspondence

* Section 4, Algorithm 1 (Steps 1–11): `reducedAdmissibleTripleSet`,
  `reducedAdmissibleTripleSet_eq`, `feasibleSet_eq_empty_of_early_exit`,
  `feasibleSet_eq_empty_and_not_exists_isGlobalMin_of_early_exit`,
  `isGlobalMin_of_mem_reducedAdmissibleTripleSet`,
  `isLeast_image_reducedAdmissibleTripleSet_iff`,
  `exists_reducedAdmissibleTriple_isGlobalMin`.
* Section 5, Figure 3, and Section 5.1, Formulations (14)–(16): `vertexCoverIndicator`,
  `forall_rowMinMax_one_sub_eq_zero_iff_isVertexCover`,
  `one_sub_mem_feasibleSet_iff_isVertexCover`, `one_dotProduct_eq_ncard_of_binary`,
  `isVertexCover_iff_one_sub_ite_mem_feasibleSet`,
  `mem_feasibleSet_adjMatrix_iff_isIndepSet`, `mem_feasibleSet_adjMatrix_iff_isVertexCover`,
  `sum_one_sub_eq_sub_dotProduct`, `sum_one_sub_eq_ncard_setOf_eq_zero`,
  `apply_eq_zero_or_one_of_isGlobalMax_adjMatrix`,
  `isGlobalMax_adjMatrix_iff_binary_min_one_sub`,
  `isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq`,
  `vertexCoverNum_eq_ncard_of_isGlobalMax_adjMatrix`,
  `ncard_setOf_eq_zero_eq_sub_dotProduct_of_isGlobalMax`, `exampleConnectedGraph`.
* Section 5.2, Equations (17)–(23), Corollaries 9–10, Lemmas 12–13, and Theorem 6:
  `rowGtSet_adjMatrix_zero`, `rowLtSet_adjMatrix_zero`, `rowEqSet_adjMatrix_zero`,
  `groupFeasibleSet2_adjMatrix_zero`, `feasibleSet_adjMatrix_zero_eq_iUnion_xLower2`,
  `setOf_xLower2_le_xUpper2_adjMatrix_zero`, `upperMatM1_adjMatrix_zero`,
  `upperMatM2_adjMatrix_zero`, `rowUpperVec1_adjMatrix_zero_apply`,
  `rowUpperVec2_adjMatrix_zero_apply`, `rowLowerVec_adjMatrix_zero`,
  `rowUpperBranch_adjMatrix_zero_eq_zero_or_one`, `xLower2_adjMatrix_zero`,
  `admissibleTripleSet_adjMatrix_zero`, `feasibleSet_adjMatrix_zero_eq_iUnion`,
  `tripleUpperVec_adjMatrix_zero`, `maxCandidateVec_adjMatrix_zero_one`,
  `isGlobalMax_xUpper2_adjMatrix_iff`, `isGreatest_range_dotProduct_xUpper2_of_isGlobalMax`,
  `exists_eq_xUpper2_of_isGlobalMax`, `xUpper2_adjMatrix_eq_zero_of_forall_eq_zero`,
  `xUpper2_adjMatrix_apply_eq_zero_of_eq_one`,
  `eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one`,
  `exists_eq_one_of_isGlobalMax_xUpper2`, `adjMatrix_eq_zero_of_isGlobalMax_xUpper2`,
  `upperMatM2_eq_one_of_isGlobalMax_xUpper2`.

Typographical and proof notes in `arXiv:2309.12185v1`: Algorithm 1 Step 3 prints `$\nless$` for
`$\not\le$`; the opening paragraph of Section 5 prints `$i \in V'$ and $j \in V'$` before
immediately clarifying `"every edge has at least one endpoint in $V'"`; Section 5.2 writes
`$\varnothing$` informally for vacuous empty-index constraint groups `$I_1 = I_3 = \varnothing$`
(whose ambient intersections in `$[0, 1]^n$` equal `$[0, 1]^n$`, yielding Equation (17)); and
Lemma 13(c) holds unconditionally (`eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one`) via a
strict objective-improving coordinate update at `$i_0$`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12185

private theorem fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

private theorem zero_rhs_mem_Icc {n : ℕ} (i : Fin n) : (0 : Fin n → ℝ) i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_rfl, zero_le_one⟩

/-! ### End-to-end correctness of the matrix-reduction and selection algorithm -/

section AlgorithmCorrectness

variable {n : ℕ}

/-- Set of admissible selection triples surviving the bound-matrix simplification rules. -/
noncomputable def reducedAdmissibleTripleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Set (SelectionTriple A b) :=
  {e ∈ reducedTripleSet A b | IsAdmissibleTriple A b e}

theorem reducedAdmissibleTripleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedAdmissibleTripleSet A b =
      {e ∈ reducedTripleSet A b | IsAdmissibleTriple A b e} := by rfl

@[simp, grind =]
theorem mem_reducedAdmissibleTripleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} :
    e ∈ reducedAdmissibleTripleSet A b ↔
      e ∈ reducedTripleSet A b ∧ IsAdmissibleTriple A b e := by rfl

/-- Filtering the reduced selection space by admissibility recovers the exact admissible selection
triple set $T$. -/
theorem reducedAdmissibleTripleSet_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedAdmissibleTripleSet A b = admissibleTripleSet A b := by
  rw [reducedAdmissibleTripleSet_def, reducedTripleSet_inter_isAdmissibleTriple_eq]

theorem reducedAdmissibleTripleSet_finite (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (reducedAdmissibleTripleSet A b).Finite :=
  Set.toFinite _

section AlgorithmFeasibilityAndOptimality

variable [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}

/-- Cell decomposition of the feasible region indexed by `reducedAdmissibleTripleSet A b`. -/
theorem feasibleSet_eq_biUnion_reducedAdmissibleTripleSet (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b =
      ⋃ e ∈ reducedAdmissibleTripleSet A b,
        Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) := by
  rw [reducedAdmissibleTripleSet_eq, feasibleSet_eq_biUnion_admissibleTripleSet hb]

/-- Global feasibility is equivalent to nonemptiness of `reducedAdmissibleTripleSet A b`. -/
theorem feasibleSet_nonempty_iff_reducedAdmissibleTripleSet_nonempty
    (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (feasibleSet A b).Nonempty ↔ (reducedAdmissibleTripleSet A b).Nonempty := by
  rw [reducedAdmissibleTripleSet_eq, feasibleSet_nonempty_iff_admissibleTripleSet_nonempty hb]

/-- Global infeasibility is equivalent to emptiness of `reducedAdmissibleTripleSet A b`. -/
theorem feasibleSet_eq_empty_iff_reducedAdmissibleTripleSet_eq_empty
    (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b = ∅ ↔ reducedAdmissibleTripleSet A b = ∅ := by
  rw [reducedAdmissibleTripleSet_eq, feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty hb]

/-- When the feasible set is empty, no global minimum exists for any linear objective. -/
theorem not_exists_isGlobalMin_of_feasibleSet_eq_empty (c : Fin n → ℝ)
    (hemp : feasibleSet A b = ∅) :
    ¬ ∃ xStar, IsGlobalMin A b c xStar := by
  rintro ⟨xStar, hopt⟩
  have hmem := hopt.mem_feasibleSet
  rw [hemp] at hmem
  exact hmem

/-- When the feasible set is empty, no global maximum exists for any linear objective. -/
theorem not_exists_isGlobalMax_of_feasibleSet_eq_empty (c : Fin n → ℝ)
    (hemp : feasibleSet A b = ∅) :
    ¬ ∃ xStar, IsGlobalMax A b c xStar := by
  rintro ⟨xStar, hopt⟩
  have hmem := hopt.mem_feasibleSet
  rw [hemp] at hmem
  exact hmem

/-- Soundness of the early-stopping infeasibility checks on column sets, group bounds, and reduced
matrices: if any early-exit condition holds, the feasible set $S(\mathbf{A}, \mathbf{b})$ is
empty. -/
theorem feasibleSet_eq_empty_of_early_exit (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (hstop :
      (∃ i, colGeSet A b i = ∅) ∨
      ¬ (xLower1 A b ⊔ xLower2 A b ≤ xUpper1 A b) ∨
      (∃ i', reducedMatM1Rule1 A b i' = (fun _ ↦ ⊤) ∧
        reducedMatM2Rule1 A b i' = (fun _ ↦ ⊤)) ∨
      (∃ i'', reducedMatN1Rule2 A b i'' = (fun _ ↦ ⊤) ∧
        reducedMatN2Rule2 A b i'' = (fun _ ↦ ⊤)) ∨
      (∃ i'', ∀ j ∈ colGeSet A b i''.1, reducedMatNLowRule3 A b i'' j = ⊥)) :
    feasibleSet A b = ∅ := by
  rcases hstop with h1 | h3 | h4 | h5 | h6
  · exact feasibleSet_eq_empty_of_colGeSet_eq_empty h1
  · exact feasibleSet_eq_empty_of_not_sup_le_xUpper1 h3
  · exact feasibleSet_eq_empty_of_rule1_both_top hb h4
  · exact feasibleSet_eq_empty_of_rule2_both_top hb h5
  · exact feasibleSet_eq_empty_of_rule3_all_bot hb h6

/-- End-to-end early-stopping soundness: if any early-exit condition triggers, the problem is
infeasible and admits no global minimum for any objective vector $\mathbf{c}$. -/
theorem feasibleSet_eq_empty_and_not_exists_isGlobalMin_of_early_exit
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ)
    (hstop :
      (∃ i, colGeSet A b i = ∅) ∨
      ¬ (xLower1 A b ⊔ xLower2 A b ≤ xUpper1 A b) ∨
      (∃ i', reducedMatM1Rule1 A b i' = (fun _ ↦ ⊤) ∧
        reducedMatM2Rule1 A b i' = (fun _ ↦ ⊤)) ∨
      (∃ i'', reducedMatN1Rule2 A b i'' = (fun _ ↦ ⊤) ∧
        reducedMatN2Rule2 A b i'' = (fun _ ↦ ⊤)) ∨
      (∃ i'', ∀ j ∈ colGeSet A b i''.1, reducedMatNLowRule3 A b i'' j = ⊥)) :
    feasibleSet A b = ∅ ∧ ¬ ∃ xStar, IsGlobalMin A b c xStar := by
  have hemp := feasibleSet_eq_empty_of_early_exit hb hstop
  exact ⟨hemp, not_exists_isGlobalMin_of_feasibleSet_eq_empty c hemp⟩

/-- Every minimization candidate generated from `reducedAdmissibleTripleSet A b` is feasible. -/
theorem minCandidateVec_mem_feasibleSet_of_mem_reducedAdmissibleTripleSet
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (c : Fin n → ℝ) {e : SelectionTriple A b}
    (he : e ∈ reducedAdmissibleTripleSet A b) :
    minCandidateVec A b c e ∈ feasibleSet A b := by
  rw [reducedAdmissibleTripleSet_eq] at he
  exact minCandidateVec_mem_feasibleSet hb c he

/-- Optimality of the discrete minimum over `reducedAdmissibleTripleSet A b`: if $e^*$ minimizes
$\mathbf{c}^T \mathbf{x}_e$ among all surviving admissible triples, then $\mathbf{x}_{e^*}$ is a
global minimum of $\mathbf{c}^T \mathbf{x}$ over $S(\mathbf{A}, \mathbf{b})$. -/
theorem isGlobalMin_of_mem_reducedAdmissibleTripleSet (hb : ∀ i, b i ∈ Set.Icc 0 1)
    {eStar : SelectionTriple A b} (heStar : eStar ∈ reducedAdmissibleTripleSet A b)
    (hmin : ∀ e ∈ reducedAdmissibleTripleSet A b,
      c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e) :
    IsGlobalMin A b c (minCandidateVec A b c eStar) := by
  rw [reducedAdmissibleTripleSet_eq] at heStar
  refine isGlobalMin_minCandidateVec hb heStar fun e he ↦ hmin e ?_
  rwa [reducedAdmissibleTripleSet_eq]

/-- Necessary and sufficient optimality condition for a candidate generated from
`reducedAdmissibleTripleSet A b`. -/
theorem isGlobalMin_of_mem_reducedAdmissibleTripleSet_iff (hb : ∀ i, b i ∈ Set.Icc 0 1)
    {eStar : SelectionTriple A b} (heStar : eStar ∈ reducedAdmissibleTripleSet A b) :
    IsGlobalMin A b c (minCandidateVec A b c eStar) ↔
      ∀ e ∈ reducedAdmissibleTripleSet A b,
        c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e := by
  simp only [reducedAdmissibleTripleSet_eq] at heStar ⊢
  exact isGlobalMin_minCandidateVec_iff hb heStar

/-- Equivalence between the minimum objective value over `reducedAdmissibleTripleSet A b` and the
global minimum objective value over $S(\mathbf{A}, \mathbf{b})$. -/
theorem isLeast_image_reducedAdmissibleTripleSet_iff (hb : ∀ i, b i ∈ Set.Icc 0 1) {v : ℝ} :
    IsLeast ((fun e ↦ c ⬝ᵥ minCandidateVec A b c e) '' reducedAdmissibleTripleSet A b) v ↔
      IsLeast ((c ⬝ᵥ ·) '' feasibleSet A b) v := by
  rw [reducedAdmissibleTripleSet_eq]
  exact isLeast_image_minCandidateVec_iff hb

/-- End-to-end existence and completeness of the solution algorithm: $S(\mathbf{A}, \mathbf{b})$
is nonempty if and only if `reducedAdmissibleTripleSet A b` contains a minimizer $e^*$ whose
candidate vector $\mathbf{x}_{e^*}$ is a global minimum over $S(\mathbf{A}, \mathbf{b})$. -/
theorem exists_reducedAdmissibleTriple_isGlobalMin (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (c : Fin n → ℝ) :
    (feasibleSet A b).Nonempty ↔
      ∃ eStar ∈ reducedAdmissibleTripleSet A b,
        (∀ e ∈ reducedAdmissibleTripleSet A b,
          c ⬝ᵥ minCandidateVec A b c eStar ≤ c ⬝ᵥ minCandidateVec A b c e) ∧
        IsGlobalMin A b c (minCandidateVec A b c eStar) := by
  simp only [reducedAdmissibleTripleSet_eq]
  refine ⟨exists_admissibleTriple_isGlobalMin hb c, ?_⟩
  rintro ⟨eStar, -, -, hopt⟩
  exact ⟨minCandidateVec A b c eStar, hopt.mem_feasibleSet⟩

/-- Maximization counterpart over `reducedAdmissibleTripleSet A b`. -/
theorem isGlobalMax_of_mem_reducedAdmissibleTripleSet (hb : ∀ i, b i ∈ Set.Icc 0 1)
    {eStar : SelectionTriple A b} (heStar : eStar ∈ reducedAdmissibleTripleSet A b)
    (hmax : ∀ e ∈ reducedAdmissibleTripleSet A b,
      c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar) :
    IsGlobalMax A b c (maxCandidateVec A b c eStar) := by
  rw [reducedAdmissibleTripleSet_eq] at heStar
  refine isGlobalMax_maxCandidateVec hb heStar fun e he ↦ hmax e ?_
  rwa [reducedAdmissibleTripleSet_eq]

/-- End-to-end maximization existence over `reducedAdmissibleTripleSet A b`. -/
theorem exists_reducedAdmissibleTriple_isGlobalMax (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (c : Fin n → ℝ) :
    (feasibleSet A b).Nonempty ↔
      ∃ eStar ∈ reducedAdmissibleTripleSet A b,
        (∀ e ∈ reducedAdmissibleTripleSet A b,
          c ⬝ᵥ maxCandidateVec A b c e ≤ c ⬝ᵥ maxCandidateVec A b c eStar) ∧
        IsGlobalMax A b c (maxCandidateVec A b c eStar) := by
  simp only [reducedAdmissibleTripleSet_eq]
  refine ⟨exists_admissibleTriple_isGlobalMax hb c, ?_⟩
  rintro ⟨eStar, -, -, hopt⟩
  exact ⟨maxCandidateVec A b c eStar, hopt.mem_feasibleSet⟩

end AlgorithmFeasibilityAndOptimality

end AlgorithmCorrectness

/-! ### Reduction of the minimum vertex cover problem to max-min fuzzy optimization -/

section VertexCoverReduction

private theorem binary_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> rcases hx j with h | h <;> simp [h]

private theorem one_sub_binary {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1)
    (j : Fin n) :
    (1 - x) j = 0 ∨ (1 - x) j = 1 := by
  rcases hx j with h0 | h1
  · right; simp [h0]
  · left; simp [h1]

private theorem min_three_binary_eq_zero_iff {a b d : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hd : d = 0 ∨ d = 1) :
    min a (min b d) = 0 ↔ a = 0 ∨ b = 0 ∨ d = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> simp

private theorem min_three_eq_zero_of_nonneg {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : a = 0 ∨ b = 0 ∨ d = 0) :
    min a (min b d) = 0 := by
  have hle : 0 ≤ min a (min b d) := le_min ha (le_min hb hd)
  rcases h with rfl | rfl | rfl
  · exact le_antisymm (min_le_left _ _) hle
  · exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) hle
  · exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) hle

private theorem update_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.Icc 0 1)
    (j₀ : Fin n) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    Function.update x j₀ v ∈ Set.Icc 0 1 := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> by_cases hk : k = j₀
  · rw [hk, Function.update_self]; exact hv.1
  · rw [Function.update_of_ne hk]; exact hx.1 k
  · rw [hk, Function.update_self]; exact hv.2
  · rw [Function.update_of_ne hk]; exact hx.2 k

private theorem dotProduct_update_one {n : ℕ} (x : Fin n → ℝ) (j₀ : Fin n) (v : ℝ) :
    (1 : Fin n → ℝ) ⬝ᵥ Function.update x j₀ v = (1 : Fin n → ℝ) ⬝ᵥ x + (v - x j₀) := by
  suffices h :
      (∑ j : Fin n, Function.update x j₀ v j) - (∑ j : Fin n, x j) = v - x j₀ by
    change (∑ j : Fin n, (1 : ℝ) * Function.update x j₀ v j) =
      (∑ j : Fin n, (1 : ℝ) * x j) + (v - x j₀)
    simp only [one_mul]
    linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

private theorem encard_eq_coe_ncard_fin {n : ℕ} (s : Set (Fin n)) :
    s.encard = (s.ncard : ℕ∞) :=
  ((Set.toFinite s).cast_ncard_eq).symm

/-- Binary `{0, 1}` indicator vector in $\mathbb{R}^n$ associated with a vertex subset
$V' \subseteq \mathrm{Fin}\,n$. -/
noncomputable def vertexCoverIndicator {n : ℕ} (V' : Set (Fin n)) : Fin n → ℝ :=
  fun j ↦ @ite ℝ (j ∈ V') (Classical.propDecidable _) 1 0

theorem vertexCoverIndicator_def {n : ℕ} (V' : Set (Fin n)) :
    vertexCoverIndicator V' =
      fun j ↦ @ite ℝ (j ∈ V') (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =]
theorem vertexCoverIndicator_apply {n : ℕ} (V' : Set (Fin n)) (j : Fin n) :
    vertexCoverIndicator V' j =
      @ite ℝ (j ∈ V') (Classical.propDecidable _) 1 0 := by rfl

/-- Every coordinate of `vertexCoverIndicator V'` takes values in $\{0, 1\}$. -/
theorem vertexCoverIndicator_eq_zero_or_one {n : ℕ} (V' : Set (Fin n)) (j : Fin n) :
    vertexCoverIndicator V' j = 0 ∨ vertexCoverIndicator V' j = 1 := by
  by_cases hj : j ∈ V' <;> simp [hj]

/-- Recovering the vertex subset $V'$ as the support $\{j \mid v'_j = 1\}$ of
`vertexCoverIndicator V'`. -/
theorem setOf_vertexCoverIndicator_eq_one {n : ℕ} (V' : Set (Fin n)) :
    {j : Fin n | vertexCoverIndicator V' j = 1} = V' := by
  ext j
  by_cases hj : j ∈ V' <;> simp [hj]

section BinaryCardinalityIdentities

variable {n : ℕ}

/-- For any binary vector $v' \in \{0, 1\}^n$, the inner product $\mathbf{1}^T v'$ equals the
cardinality of $\{j \mid v'_j = 1\}$. -/
theorem one_dotProduct_eq_ncard_of_binary {v' : Fin n → ℝ} (hv' : ∀ j, v' j = 0 ∨ v' j = 1) :
    (1 : Fin n → ℝ) ⬝ᵥ v' = (({j : Fin n | v' j = 1} : Set (Fin n)).ncard : ℝ) := by
  classical
  let S : Set (Fin n) := {j : Fin n | v' j = 1}
  have hv_ite : ∀ j : Fin n, v' j = if j ∈ S.toFinset then (1 : ℝ) else 0 := fun j ↦ by
    rcases hv' j with h | h <;> simp [S, h]
  have hfilter : Finset.univ.filter (· ∈ S.toFinset) = S.toFinset := by
    ext j; simp
  have hsum : (∑ j : Fin n, v' j) = (S.toFinset.card : ℝ) := by
    simp_rw [hv_ite]
    rw [Finset.sum_boole, hfilter]
  change (∑ j : Fin n, (1 : ℝ) * v' j) = (S.ncard : ℝ)
  simp only [one_mul, hsum, Set.ncard_eq_toFinset_card' S]

/-- Linear objective identity $\sum_{j} (1 - x_j) = n - \mathbf{1}^T \mathbf{x}$ for every
vector $x \in \mathbb{R}^n$. -/
theorem sum_one_sub_eq_sub_dotProduct (x : Fin n → ℝ) :
    (∑ j : Fin n, (1 - x j)) = (n : ℝ) - ((1 : Fin n → ℝ) ⬝ᵥ x) := by
  rw [Finset.sum_sub_distrib]
  have hone : (∑ _j : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  have hdot : (∑ j : Fin n, x j) = (1 : Fin n → ℝ) ⬝ᵥ x := by
    change (∑ j : Fin n, x j) = ∑ j : Fin n, (1 : ℝ) * x j
    simp
  rw [hone, hdot]

/-- For a binary vector $x \in \{0, 1\}^n$, $\sum_j (1 - x_j)$ equals the cardinality of the
zero-coordinate set $\{j \mid x_j = 0\}$. -/
theorem sum_one_sub_eq_ncard_setOf_eq_zero {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    (∑ j : Fin n, (1 - x j)) = (({j : Fin n | x j = 0} : Set (Fin n)).ncard : ℝ) := by
  have hdot : (∑ j : Fin n, (1 - x j)) = (1 : Fin n → ℝ) ⬝ᵥ (1 - x) := by
    change (∑ j : Fin n, (1 - x j)) = ∑ j : Fin n, (1 : ℝ) * (1 - x j)
    simp
  have hset : {j : Fin n | (1 - x) j = 1} = {j : Fin n | x j = 0} := by
    ext j
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.one_apply]
    constructor <;> intro h <;> linarith
  rw [hdot, one_dotProduct_eq_ncard_of_binary (one_sub_binary hx), hset]

/-- For any binary vector $x \in \{0, 1\}^n$, $\{j \mid x_j = 1\}$ is an independent set of $G$
if and only if $\{j \mid x_j = 0\}$ is a vertex cover of $G$. -/
theorem isIndepSet_setOf_eq_one_iff_isVertexCover_setOf_eq_zero (G : SimpleGraph (Fin n))
    {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    G.IsIndepSet {j : Fin n | x j = 1} ↔ G.IsVertexCover {j : Fin n | x j = 0} := by
  have hcompl : ({j : Fin n | x j = 0} : Set (Fin n))ᶜ = {j : Fin n | x j = 1} := by
    ext j
    rcases hx j with h | h <;> simp [h]
  rw [← hcompl, G.isIndepSet_compl_iff_isVertexCover]

end BinaryCardinalityIdentities

section AdjMatrixBasic

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem adjMatrix_apply_eq_zero_or_one (i j : Fin n) :
    (G.adjMatrix ℝ) i j = 0 ∨ (G.adjMatrix ℝ) i j = 1 :=
  (G.isAdjMatrix_adjMatrix ℝ).zero_or_one i j

theorem adjMatrix_nonneg (i j : Fin n) : 0 ≤ (G.adjMatrix ℝ) i j := by
  rcases adjMatrix_apply_eq_zero_or_one G i j with h0 | h1
  · exact h0.symm.le
  · exact h1 ▸ zero_le_one

theorem adjMatrix_apply_mem_Icc (i j : Fin n) : (G.adjMatrix ℝ) i j ∈ Set.Icc 0 1 := by
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

theorem adjMatrix_diag_eq_zero (i : Fin n) : (G.adjMatrix ℝ) i i = 0 :=
  (G.isAdjMatrix_adjMatrix ℝ).apply_diag i

theorem adjMatrix_eq_one_iff {i j : Fin n} : (G.adjMatrix ℝ) i j = 1 ↔ G.Adj i j := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

theorem adjMatrix_eq_zero_iff {i j : Fin n} : (G.adjMatrix ℝ) i j = 0 ↔ ¬ G.Adj i j := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

end AdjMatrixBasic

section Formulations14To16

variable {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- For any binary vector $v' \in \{0, 1\}^n$, $1 - v'$ belongs to $S(\mathbf{A}, \mathbf{0})$
for $\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ if and only if $\{j \mid v'_j = 1\}$ is a
vertex cover of $G$. -/
theorem one_sub_mem_feasibleSet_iff_isVertexCover {v' : Fin n → ℝ}
    (hv' : ∀ j, v' j = 0 ∨ v' j = 1) :
    (1 - v') ∈ feasibleSet (G.adjMatrix ℝ) 0 ↔ G.IsVertexCover {j : Fin n | v' j = 1} := by
  rw [mem_feasibleSet_zero_iff (adjMatrix_nonneg G),
    and_iff_right (binary_mem_Icc (one_sub_binary hv'))]
  constructor
  · intro hzero i j hadj
    have hmin := (min_three_binary_eq_zero_iff (adjMatrix_apply_eq_zero_or_one G i j)
      (one_sub_binary hv' i) (one_sub_binary hv' j)).mp (hzero i j)
    rcases hmin with hA0 | hi0 | hj0
    · exact absurd hadj ((adjMatrix_eq_zero_iff G).mp hA0)
    · left; change v' i = 1; simp only [Pi.sub_apply, Pi.one_apply] at hi0; linarith
    · right; change v' j = 1; simp only [Pi.sub_apply, Pi.one_apply] at hj0; linarith
  · intro hvc i j
    rw [min_three_binary_eq_zero_iff (adjMatrix_apply_eq_zero_or_one G i j)
      (one_sub_binary hv' i) (one_sub_binary hv' j)]
    by_cases hadj : G.Adj i j
    · rcases hvc hadj with hi1 | hj1
      · exact Or.inr (Or.inl (by simp [show v' i = 1 from hi1]))
      · exact Or.inr (Or.inr (by simp [show v' j = 1 from hj1]))
    · exact Or.inl ((adjMatrix_eq_zero_iff G).mpr hadj)

/-- Rowwise max-min characterization of binary vertex-cover indicator vectors: for any binary
$v' \in \{0, 1\}^n$, $\max_j \min(a_{ij}, 1 - v'_i, 1 - v'_j) = 0$ holds for all $i$ if and only
if $\{j \mid v'_j = 1\}$ is a vertex cover of $G$. -/
theorem forall_rowMinMax_one_sub_eq_zero_iff_isVertexCover {v' : Fin n → ℝ}
    (hv' : ∀ j, v' j = 0 ∨ v' j = 1) :
    (∀ i, rowMinMax (G.adjMatrix ℝ) (1 - v') i = 0) ↔
      G.IsVertexCover {j : Fin n | v' j = 1} := by
  rw [← one_sub_mem_feasibleSet_iff_isVertexCover G hv', mem_feasibleSet_iff,
    and_iff_right (binary_mem_Icc (one_sub_binary hv')), funext_iff]
  simp only [fuzzyMinMaxMul_apply, Pi.zero_apply]

/-- Converse subset-to-vector correspondence for vertex covers: any subset $V' \subseteq
\mathrm{Fin}\,n$ is a vertex cover of $G$ if and only if $1 - v'$ is feasible for its indicator
vector $v'_j = \mathbf{1}_{j \in V'}$, with objective value $\mathbf{1}^T v' = |V'|$. -/
theorem isVertexCover_iff_one_sub_ite_mem_feasibleSet (V' : Set (Fin n)) :
    (G.IsVertexCover V' ↔
      (1 - fun j ↦ @ite ℝ (j ∈ V') (Classical.propDecidable _) 1 0) ∈
        feasibleSet (G.adjMatrix ℝ) 0) ∧
    (1 : Fin n → ℝ) ⬝ᵥ (fun j ↦ @ite ℝ (j ∈ V') (Classical.propDecidable _) 1 0) =
      (V'.ncard : ℝ) := by
  rw [← vertexCoverIndicator_def V']
  have hbin := vertexCoverIndicator_eq_zero_or_one V'
  rw [one_sub_mem_feasibleSet_iff_isVertexCover G hbin, one_dotProduct_eq_ncard_of_binary hbin,
    setOf_vertexCoverIndicator_eq_one]
  exact ⟨Iff.rfl, rfl⟩

/-- Under `vertexCoverIndicator`, a vertex set $V'$ is a vertex cover if and only if
`1 - vertexCoverIndicator V'` belongs to `feasibleSet (G.adjMatrix ℝ) 0`. -/
theorem isVertexCover_iff_one_sub_vertexCoverIndicator_mem (V' : Set (Fin n)) :
    G.IsVertexCover V' ↔
      (1 - vertexCoverIndicator V') ∈ feasibleSet (G.adjMatrix ℝ) 0 :=
  (isVertexCover_iff_one_sub_ite_mem_feasibleSet G V').1

/-- Under the involution $x = 1 - v'$, a binary vector $x \in \{0, 1\}^n$ belongs to
$S(\mathbf{A}, \mathbf{0})$ if and only if $\{j \mid x_j = 0\}$ is a vertex cover of $G$. -/
theorem mem_feasibleSet_adjMatrix_iff_isVertexCover {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ feasibleSet (G.adjMatrix ℝ) 0 ↔ G.IsVertexCover {j : Fin n | x j = 0} := by
  have hx_eq : x = 1 - (1 - x) := by ext j; simp
  have hset : {j : Fin n | (1 - x) j = 1} = {j : Fin n | x j = 0} := by
    ext j
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.one_apply]
    constructor <;> intro h <;> linarith
  conv_lhs => rw [hx_eq]
  rw [one_sub_mem_feasibleSet_iff_isVertexCover G (one_sub_binary hx), hset]

/-- For a binary vector $x \in \{0, 1\}^n$, membership in $S(\mathbf{A}, \mathbf{0})$ is
equivalent to $\{j \mid x_j = 1\}$ being an independent set of $G$. -/
theorem mem_feasibleSet_adjMatrix_iff_isIndepSet {x : Fin n → ℝ}
    (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x ∈ feasibleSet (G.adjMatrix ℝ) 0 ↔ G.IsIndepSet {j : Fin n | x j = 1} := by
  rw [mem_feasibleSet_adjMatrix_iff_isVertexCover G hx,
    isIndepSet_setOf_eq_one_iff_isVertexCover_setOf_eq_zero G hx]

/-- Every global maximum $x^*$ of the continuous max-min fuzzy problem
$\max_{\mathbf{x} \in S(\mathbf{A}, \mathbf{0})} \mathbf{1}^T \mathbf{x}$ on the adjacency matrix
of $G$ is binary ($x^*_j \in \{0, 1\}$ for all $j$). -/
theorem apply_eq_zero_or_one_of_isGlobalMax_adjMatrix {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) (j : Fin n) :
    xStar j = 0 ∨ xStar j = 1 :=
  apply_eq_zero_or_one_of_isGlobalMax (adjMatrix_apply_eq_zero_or_one G)
    (fun _ ↦ one_ne_zero) hopt j

/-- Equivalence of optimal solution sets between the continuous relaxation
$\max_{\mathbf{x} \in S(\mathbf{A}, \mathbf{0})} \mathbf{1}^T \mathbf{x}$ and the binary
minimization $\min_{\mathbf{x} \in S(\mathbf{A}, \mathbf{0}) \cap \{0, 1\}^n} \sum_j (1 - x_j)$. -/
theorem isGlobalMax_adjMatrix_iff_binary_min_one_sub {xStar : Fin n → ℝ} :
    IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar ↔
      xStar ∈ feasibleSet (G.adjMatrix ℝ) 0 ∧
      (∀ j, xStar j = 0 ∨ xStar j = 1) ∧
      ∀ x ∈ feasibleSet (G.adjMatrix ℝ) 0, (∀ j, x j = 0 ∨ x j = 1) →
        (∑ j : Fin n, (1 - xStar j)) ≤ ∑ j : Fin n, (1 - x j) := by
  constructor
  · intro hopt
    refine ⟨hopt.mem_feasibleSet, apply_eq_zero_or_one_of_isGlobalMax_adjMatrix G hopt,
      fun x hx _ ↦ ?_⟩
    rw [sum_one_sub_eq_sub_dotProduct, sum_one_sub_eq_sub_dotProduct]
    linarith [hopt.le_dotProduct hx]
  · rintro ⟨hxStar_feas, _, hbin_min⟩
    obtain ⟨x₀, hopt₀, hx₀_bin⟩ :=
      exists_binary_isGlobalMax_zero (adjMatrix_apply_eq_zero_or_one G) 1
    have hle := hbin_min x₀ hopt₀.mem_feasibleSet hx₀_bin
    rw [sum_one_sub_eq_sub_dotProduct, sum_one_sub_eq_sub_dotProduct] at hle
    exact hopt₀.of_le_dotProduct hxStar_feas (by linarith)

/-- Exact reduction of the minimum vertex cover problem to continuous max-min fuzzy relational
optimization: a vector $x^* \in \mathbb{R}^n$ is a global maximum of $\mathbf{1}^T \mathbf{x}$
over $S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ if and only if $x^* \in \{0, 1\}^n$,
$\{j \mid x^*_j = 0\}$ is a vertex cover of $G$, and $|\{j \mid x^*_j = 0\}| =
\tau(G)$ (`G.vertexCoverNum`). -/
theorem isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq {xStar : Fin n → ℝ} :
    IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar ↔
      (∀ j, xStar j = 0 ∨ xStar j = 1) ∧
        G.IsVertexCover {j : Fin n | xStar j = 0} ∧
        ({j : Fin n | xStar j = 0} : Set (Fin n)).encard = G.vertexCoverNum := by
  have haux : ∀ {y : Fin n → ℝ}, IsGlobalMax (G.adjMatrix ℝ) 0 1 y →
      (∀ j, y j = 0 ∨ y j = 1) ∧
        G.IsVertexCover {j : Fin n | y j = 0} ∧
        ({j : Fin n | y j = 0} : Set (Fin n)).encard = G.vertexCoverNum := by
    intro y hy_opt
    have hy_bin := apply_eq_zero_or_one_of_isGlobalMax_adjMatrix G hy_opt
    have hy_vc := (mem_feasibleSet_adjMatrix_iff_isVertexCover G hy_bin).mp hy_opt.mem_feasibleSet
    refine ⟨hy_bin, hy_vc, le_antisymm ?_ hy_vc.vertexCoverNum_le⟩
    obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
    let x_s : Fin n → ℝ := 1 - vertexCoverIndicator s
    have hxs_bin : ∀ j, x_s j = 0 ∨ x_s j = 1 :=
      one_sub_binary (vertexCoverIndicator_eq_zero_or_one s)
    have hxs_feas : x_s ∈ feasibleSet (G.adjMatrix ℝ) 0 :=
      (isVertexCover_iff_one_sub_vertexCoverIndicator_mem G s).mp hs_vc
    have hxs_zero : {j : Fin n | x_s j = 0} = s := by
      ext j
      by_cases hj : j ∈ s <;> simp [x_s, hj]
    have hdot_le := hy_opt.le_dotProduct hxs_feas
    have hcard_real :
        (({j : Fin n | y j = 0} : Set (Fin n)).ncard : ℝ) ≤ (s.ncard : ℝ) := by
      have h1 := sum_one_sub_eq_ncard_setOf_eq_zero hy_bin
      have h2 := sum_one_sub_eq_ncard_setOf_eq_zero hxs_bin
      rw [hxs_zero] at h2
      rw [sum_one_sub_eq_sub_dotProduct] at h1 h2
      linarith
    have hncard_le : ({j : Fin n | y j = 0} : Set (Fin n)).ncard ≤ s.ncard :=
      Nat.cast_le.mp hcard_real
    rw [← hs_card, encard_eq_coe_ncard_fin, encard_eq_coe_ncard_fin]
    exact Nat.cast_le.mpr hncard_le
  refine ⟨haux, ?_⟩
  rintro ⟨hx_bin, hx_vc, hx_card⟩
  have hx_feas : xStar ∈ feasibleSet (G.adjMatrix ℝ) 0 :=
    (mem_feasibleSet_adjMatrix_iff_isVertexCover G hx_bin).mpr hx_vc
  obtain ⟨x₀, hopt₀, -⟩ :=
    exists_binary_isGlobalMax_zero (adjMatrix_apply_eq_zero_or_one G) 1
  obtain ⟨hx₀_bin, -, hx₀_card⟩ := haux hopt₀
  have hncard_eq :
      ({j : Fin n | x₀ j = 0} : Set (Fin n)).ncard =
        ({j : Fin n | xStar j = 0} : Set (Fin n)).ncard := by
    have henc :
        (({j : Fin n | x₀ j = 0} : Set (Fin n)).ncard : ℕ∞) =
          (({j : Fin n | xStar j = 0} : Set (Fin n)).ncard : ℕ∞) := by
      rw [← encard_eq_coe_ncard_fin, ← encard_eq_coe_ncard_fin, hx₀_card, hx_card]
    exact Nat.cast_injective henc
  have hdot_eq : (1 : Fin n → ℝ) ⬝ᵥ x₀ = (1 : Fin n → ℝ) ⬝ᵥ xStar := by
    have h1 := sum_one_sub_eq_ncard_setOf_eq_zero hx₀_bin
    have h2 := sum_one_sub_eq_ncard_setOf_eq_zero hx_bin
    rw [sum_one_sub_eq_sub_dotProduct] at h1 h2
    rw [hncard_eq] at h1
    linarith
  exact hopt₀.of_le_dotProduct hx_feas hdot_eq.le

/-- For any global maximum $x^*$ of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$, the vertex cover number of $G$ equals the
`ncard` of $\{j \mid x^*_j = 0\}$. -/
theorem vertexCoverNum_eq_ncard_of_isGlobalMax_adjMatrix {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) :
    G.vertexCoverNum = (({j : Fin n | xStar j = 0} : Set (Fin n)).ncard : ℕ∞) := by
  have h := ((isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq G).mp hopt).2.2
  rwa [encard_eq_coe_ncard_fin, eq_comm] at h

/-- For any global maximum $x^*$ of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$, the minimum vertex cover size equals
$n - \mathbf{1}^T x^*$. -/
theorem ncard_setOf_eq_zero_eq_sub_dotProduct_of_isGlobalMax {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) :
    ((({j : Fin n | xStar j = 0} : Set (Fin n)).ncard : ℕ) : ℝ) =
      (n : ℝ) - ((1 : Fin n → ℝ) ⬝ᵥ xStar) := by
  have hx_bin := apply_eq_zero_or_one_of_isGlobalMax_adjMatrix G hopt
  rw [← sum_one_sub_eq_ncard_setOf_eq_zero hx_bin, sum_one_sub_eq_sub_dotProduct]

end Formulations14To16

end VertexCoverReduction

/-! ### Structural properties, bound matrices, and branch optimality on simple graphs -/

section GraphProblemProperties

section ZeroRHSGenericVectors

variable {n : ℕ}

/-- Coordinate formula for $\overline{\mathbf{X}}(i, 1)$ when $\mathbf{b} = \mathbf{0}$: zero at
coordinate $i$ and one elsewhere. -/
theorem rowUpperVec1_adjMatrix_zero_apply (i j : Fin n) :
    rowUpperVec1 (0 : Fin n → ℝ) i j = if j = i then 0 else 1 := by
  rw [rowUpperVec1_apply]; simp

/-- Vanishing of every single-row lower bound vector $\underline{\mathbf{X}}(i) = \mathbf{0}$ when
$\mathbf{b} = \mathbf{0}$. -/
theorem rowLowerVec_adjMatrix_zero (i : Fin n) : rowLowerVec (0 : Fin n → ℝ) i = 0 :=
  rowLowerVec_zero i

/-- For $\mathbf{c} = \mathbf{1}$, the negative objective index set $J^-$ is empty and the
nonnegative objective index set $J^+$ is the full index set. -/
theorem signSets_one_eq :
    negObjSet (1 : Fin n → ℝ) = ∅ ∧ posObjSet (1 : Fin n → ℝ) = Set.univ :=
  ⟨negObjSet_of_nonneg fun _ ↦ zero_le_one, posObjSet_of_nonneg fun _ ↦ zero_le_one⟩

end ZeroRHSGenericVectors

section IndexAndMatrixIdentities

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Since $G$ is loopless ($A_{ii} = 0$), the strict-upper diagonal row set $I_1$ is empty. -/
@[simp, grind =]
theorem rowGtSet_adjMatrix_zero : rowGtSet (G.adjMatrix ℝ) 0 = ∅ := by
  ext i; simp

/-- Since $A_{ii} = 0$, the strict-lower diagonal row set $I_3$ is empty. -/
@[simp, grind =]
theorem rowLtSet_adjMatrix_zero : rowLtSet (G.adjMatrix ℝ) 0 = ∅ :=
  rowLtSet_zero_eq_empty fun i ↦ (adjMatrix_diag_eq_zero G i).ge

/-- Since $A_{ii} = 0 = b_i$ for every vertex $i$, the equality diagonal row set $I_2$ is the
entire vertex set. -/
@[simp, grind =]
theorem rowEqSet_adjMatrix_zero : rowEqSet (G.adjMatrix ℝ) 0 = Set.univ := by
  ext i; simp

/-- Membership witness placing every vertex $i \in \mathrm{Fin}\,n$ in
`rowEqSet (G.adjMatrix ℝ) 0`. -/
private abbrev toRowEqSet (i : Fin n) : rowEqSet (G.adjMatrix ℝ) 0 :=
  ⟨i, by rw [rowEqSet_adjMatrix_zero]; trivial⟩

/-- Every upper branch selection $e' \in E'$ satisfies
$\underline{\mathbf{X}}_2 \le \overline{\mathbf{X}}_2(e')$. -/
theorem setOf_xLower2_le_xUpper2_adjMatrix_zero :
    {e' : UpperChoice2 (G.adjMatrix ℝ) 0 |
      xLower2 (G.adjMatrix ℝ) 0 ≤ xUpper2 (G.adjMatrix ℝ) 0 e'} = Set.univ := by
  ext e'
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, xLower2_zero]
  exact (xUpper2_mem_Icc (G.adjMatrix ℝ) zero_rhs_mem_Icc e').1

/-- Explicit entry formula for $\overline{\mathbf{M}}^1 = \mathbf{1} - \mathbf{I}$ when
$\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ and $\mathbf{b} = \mathbf{0}$. -/
theorem upperMatM1_adjMatrix_zero (i : rowEqSet (G.adjMatrix ℝ) 0) (j : Fin n) :
    upperMatM1 (G.adjMatrix ℝ) 0 i j =
      ((1 - (1 : Matrix (Fin n) (Fin n) ℝ) i.1 j : ℝ) : EReal) := by
  rw [upperMatM1_apply, rowUpperVec1_apply]
  by_cases hji : j = i.1
  · subst hji; simp
  · have hij : i.1 ≠ j := Ne.symm hji
    simp [hji, hij]

/-- Explicit entry formula for $\overline{\mathbf{M}}^2 = \mathbf{1} - \mathbf{A}$ when
$\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ and $\mathbf{b} = \mathbf{0}$. -/
theorem upperMatM2_adjMatrix_zero (i : rowEqSet (G.adjMatrix ℝ) 0) (j : Fin n) :
    upperMatM2 (G.adjMatrix ℝ) 0 i j = ((1 - (G.adjMatrix ℝ) i.1 j : ℝ) : EReal) := by
  rw [upperMatM2_apply,
    rowUpperVec2_zero_apply_of_binary (adjMatrix_apply_eq_zero_or_one G i.1 j)]

/-- Coordinate formula for $\overline{\mathbf{X}}(i, 2)$ when $\mathbf{A} =
G.\mathrm{adjMatrix}\,\mathbb{R}$ and $\mathbf{b} = \mathbf{0}$: $\overline{\mathbf{X}}(i, 2)_j =
1 - A_{ij}$. -/
theorem rowUpperVec2_adjMatrix_zero_apply (i j : Fin n) :
    rowUpperVec2 (G.adjMatrix ℝ) 0 i j = 1 - (G.adjMatrix ℝ) i j :=
  rowUpperVec2_zero_apply_of_binary (adjMatrix_apply_eq_zero_or_one G i j)

/-- Vector formula $\overline{\mathbf{X}}(i, 2) = \mathbf{1} - \mathbf{a}_i$ when
$\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ and $\mathbf{b} = \mathbf{0}$. -/
theorem rowUpperVec2_adjMatrix_zero (i : Fin n) :
    rowUpperVec2 (G.adjMatrix ℝ) 0 i = 1 - (G.adjMatrix ℝ) i := by
  ext j; exact rowUpperVec2_adjMatrix_zero_apply G i j

/-- Binary coordinates of every selected row upper bound $\overline{\mathbf{X}}(i, e'(i))_j \in
\{0, 1\}$. -/
theorem rowUpperBranch_adjMatrix_zero_eq_zero_or_one
    (e' : UpperChoice2 (G.adjMatrix ℝ) 0) (i : rowEqSet (G.adjMatrix ℝ) 0) (j : Fin n) :
    rowUpperBranch (G.adjMatrix ℝ) 0 i.1 (e' i) j = 0 ∨
      rowUpperBranch (G.adjMatrix ℝ) 0 i.1 (e' i) j = 1 :=
  rowUpperBranch_zero_apply_eq_zero_or_one (G.adjMatrix ℝ) i.1 (e' i) j

/-- Vanishing of the group lower bound $\underline{\mathbf{X}}_2 = \mathbf{0}$ for
$\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ and $\mathbf{b} = \mathbf{0}$. -/
theorem xLower2_adjMatrix_zero : xLower2 (G.adjMatrix ℝ) 0 = 0 :=
  xLower2_zero (G.adjMatrix ℝ)

/-- Every selection triple is admissible when $\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$ and
$\mathbf{b} = \mathbf{0}$. -/
theorem admissibleTripleSet_adjMatrix_zero :
    admissibleTripleSet (G.adjMatrix ℝ) 0 = Set.univ :=
  admissibleTripleSet_zero (G.adjMatrix ℝ)

/-- Because $I_1 = I_3 = \varnothing$, the combined triple upper bound collapses to
$\overline{\mathbf{X}}_2(e')$. -/
theorem tripleUpperVec_adjMatrix_zero (e : SelectionTriple (G.adjMatrix ℝ) 0) :
    tripleUpperVec (G.adjMatrix ℝ) 0 e = xUpper2 (G.adjMatrix ℝ) 0 e.2.1 := by
  rw [tripleUpperVec_def, xUpper1_of_rowGtSet_eq_empty (rowGtSet_adjMatrix_zero G),
    xUpper3_of_rowLtSet_eq_empty (rowLtSet_adjMatrix_zero G),
    inf_of_le_right (xUpper2_le_one (G.adjMatrix ℝ) 0 e.2.1),
    inf_of_le_left (xUpper2_le_one (G.adjMatrix ℝ) 0 e.2.1)]

/-- For $\mathbf{A} = G.\mathrm{adjMatrix}\,\mathbb{R}$, $\mathbf{b} = \mathbf{0}$, and
$\mathbf{c} = \mathbf{1}$, the maximization candidate vector $\mathbf{x}_e$ equals
$\overline{\mathbf{X}}_2(e')$. -/
theorem maxCandidateVec_adjMatrix_zero_one (e : SelectionTriple (G.adjMatrix ℝ) 0) :
    maxCandidateVec (G.adjMatrix ℝ) 0 1 e = xUpper2 (G.adjMatrix ℝ) 0 e.2.1 := by
  rw [maxCandidateVec_one, tripleUpperVec_adjMatrix_zero G e]

/-- If $e'(i) = 0$ (type-1 branch) for every $i \in I_2$, then $\overline{\mathbf{X}}_2(e') =
\mathbf{0}$. -/
theorem xUpper2_adjMatrix_eq_zero_of_forall_eq_zero
    {e' : UpperChoice2 (G.adjMatrix ℝ) 0}
    (h0 : ∀ i : rowEqSet (G.adjMatrix ℝ) 0, e' i = 0) :
    xUpper2 (G.adjMatrix ℝ) 0 e' = 0 := by
  ext j
  have hle : xUpper2 (G.adjMatrix ℝ) 0 e' j ≤ 0 := by
    have hbr := xUpper2_le_rowUpperBranch (G.adjMatrix ℝ) 0 e' (toRowEqSet G j) j
    rw [h0 (toRowEqSet G j), rowUpperBranch_zero] at hbr
    simpa using hbr
  exact le_antisymm hle ((xUpper2_mem_Icc (G.adjMatrix ℝ) zero_rhs_mem_Icc e').1 j)

/-- Equivalence between $A_{i_0 j} = 1$, graph adjacency $G.\mathrm{Adj}\,i_0\,j$, and
$\overline{m}_{i_0 j}^2 = 0$. -/
theorem adjMatrix_eq_one_iff_upperMatM2_eq_zero (i₀ : rowEqSet (G.adjMatrix ℝ) 0) (j : Fin n) :
    (G.adjMatrix ℝ) i₀.1 j = 1 ↔ upperMatM2 (G.adjMatrix ℝ) 0 i₀ j = 0 := by
  rw [upperMatM2_adjMatrix_zero G i₀ j, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  constructor <;> intro h <;> linarith

/-- If $e'(i_0) = 1$ (type-2 branch) and $A_{i_0 j} = 1$, then
$\overline{\mathbf{X}}_2(e')_j = 0$. -/
theorem xUpper2_adjMatrix_apply_eq_zero_of_eq_one
    {e' : UpperChoice2 (G.adjMatrix ℝ) 0} {i₀ : rowEqSet (G.adjMatrix ℝ) 0} {j : Fin n}
    (he' : e' i₀ = 1) (hA : (G.adjMatrix ℝ) i₀.1 j = 1) :
    xUpper2 (G.adjMatrix ℝ) 0 e' j = 0 := by
  have hle : xUpper2 (G.adjMatrix ℝ) 0 e' j ≤ 0 := by
    have hbr := xUpper2_le_rowUpperBranch (G.adjMatrix ℝ) 0 e' i₀ j
    rw [he', rowUpperBranch_one, rowUpperVec2_adjMatrix_zero_apply G i₀.1 j, hA, sub_self] at hbr
    exact hbr
  exact le_antisymm hle ((xUpper2_mem_Icc (G.adjMatrix ℝ) zero_rhs_mem_Icc e').1 j)

/-- Graph-adjacency form: if $e'(i_0) = 1$ and $G.\mathrm{Adj}\,i_0\,j$, then
$\overline{\mathbf{X}}_2(e')_j = 0$. -/
theorem xUpper2_adjMatrix_apply_eq_zero_of_adj
    {e' : UpperChoice2 (G.adjMatrix ℝ) 0} {i₀ : rowEqSet (G.adjMatrix ℝ) 0} {j : Fin n}
    (he' : e' i₀ = 1) (hadj : G.Adj i₀.1 j) :
    xUpper2 (G.adjMatrix ℝ) 0 e' j = 0 :=
  xUpper2_adjMatrix_apply_eq_zero_of_eq_one G he' ((adjMatrix_eq_one_iff G).mpr hadj)

end IndexAndMatrixIdentities

section FeasibleCellsAndBranchOptimality

variable {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem groupFeasibleSet1_adjMatrix_zero :
    groupFeasibleSet1 (G.adjMatrix ℝ) 0 = Set.Icc 0 1 := by
  rw [groupFeasibleSet1_eq_Icc zero_rhs_mem_Icc, xLower1_zero,
    xUpper1_of_rowGtSet_eq_empty (rowGtSet_adjMatrix_zero G)]

theorem groupFeasibleSet3_adjMatrix_zero :
    groupFeasibleSet3 (G.adjMatrix ℝ) 0 = Set.Icc 0 1 := by
  ext x
  simp [rowLtSet_adjMatrix_zero G]

/-- Because $I_2 = I$, the second group feasible set $S_2(\mathbf{A}, \mathbf{0})$ equals the full
feasible set $S(\mathbf{A}, \mathbf{0})$. -/
theorem groupFeasibleSet2_adjMatrix_zero :
    groupFeasibleSet2 (G.adjMatrix ℝ) 0 = feasibleSet (G.adjMatrix ℝ) 0 := by
  ext x
  rw [mem_groupFeasibleSet2_iff, mem_feasibleSet_iff_forall_rowFeasibleSet]
  simp only [rowEqSet_adjMatrix_zero G, Set.mem_univ, forall_true_left]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(mem_rowFeasibleSet_iff.mp (h 0)).1, h⟩⟩

/-- Cell union representation of $S(\mathbf{A}, \mathbf{0})$ over $E'$ with lower bound
$\underline{\mathbf{X}}_2$. -/
theorem feasibleSet_adjMatrix_zero_eq_iUnion_xLower2 :
    feasibleSet (G.adjMatrix ℝ) 0 =
      ⋃ e' : UpperChoice2 (G.adjMatrix ℝ) 0,
        Set.Icc (xLower2 (G.adjMatrix ℝ) 0) (xUpper2 (G.adjMatrix ℝ) 0 e') := by
  rw [← groupFeasibleSet2_adjMatrix_zero G, groupFeasibleSet2_eq_iUnion zero_rhs_mem_Icc]

/-- Decomposition of the feasible set $S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ as the
union of boxes $[\mathbf{0}, \overline{\mathbf{X}}_2(e')]$ over all $e' \in E'$. -/
theorem feasibleSet_adjMatrix_zero_eq_iUnion :
    feasibleSet (G.adjMatrix ℝ) 0 =
      ⋃ e' : UpperChoice2 (G.adjMatrix ℝ) 0,
        Set.Icc 0 (xUpper2 (G.adjMatrix ℝ) 0 e') := by
  rw [feasibleSet_adjMatrix_zero_eq_iUnion_xLower2 G, xLower2_zero]

/-- Every upper bound vector $\overline{\mathbf{X}}_2(e')$ ($e' \in E'$) belongs to the feasible
set $S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$. -/
theorem xUpper2_mem_feasibleSet_adjMatrix_zero (e' : UpperChoice2 (G.adjMatrix ℝ) 0) :
    xUpper2 (G.adjMatrix ℝ) 0 e' ∈ feasibleSet (G.adjMatrix ℝ) 0 := by
  rw [feasibleSet_adjMatrix_zero_eq_iUnion G]
  exact Set.mem_iUnion.mpr ⟨e', (xUpper2_mem_Icc (G.adjMatrix ℝ) zero_rhs_mem_Icc e').1, le_rfl⟩

/-- Discrete characterization of optimal upper branch selections: for $e^* \in E'$,
$\overline{\mathbf{X}}_2(e^*)$ is a global maximum of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ if and only if $e^*$ maximizes
$\mathbf{1}^T \overline{\mathbf{X}}_2(e')$ over $E'$. -/
theorem isGlobalMax_xUpper2_adjMatrix_iff {eStar : UpperChoice2 (G.adjMatrix ℝ) 0} :
    IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar) ↔
      ∀ e' : UpperChoice2 (G.adjMatrix ℝ) 0,
        (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 e' ≤
          (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 eStar := by
  constructor
  · intro hopt e'
    exact hopt.le_dotProduct (xUpper2_mem_feasibleSet_adjMatrix_zero G e')
  · intro hmax
    rw [isGlobalMax_iff]
    refine ⟨xUpper2_mem_feasibleSet_adjMatrix_zero G eStar, fun x hx ↦ ?_⟩
    rw [feasibleSet_adjMatrix_zero_eq_iUnion G] at hx
    obtain ⟨e', _, hx_le⟩ := Set.mem_iUnion.mp hx
    have hdot_le : (1 : Fin n → ℝ) ⬝ᵥ x ≤ (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 e' := by
      change (∑ j : Fin n, (1 : ℝ) * x j) ≤ ∑ j : Fin n, (1 : ℝ) * xUpper2 (G.adjMatrix ℝ) 0 e' j
      exact Finset.sum_le_sum fun j _ ↦ by simpa using hx_le j
    exact hdot_le.trans (hmax e')

/-- Existence of an optimal upper branch selection $e^* \in E'$ achieving the global maximum of
$\mathbf{1}^T \mathbf{x}$ over $S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$. -/
theorem exists_upperChoice2_isGlobalMax_adjMatrix :
    ∃ eStar : UpperChoice2 (G.adjMatrix ℝ) 0,
      (∀ e' : UpperChoice2 (G.adjMatrix ℝ) 0,
        (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 e' ≤
          (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 eStar) ∧
      IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar) := by
  obtain ⟨eStar, -, -, hopt⟩ := exists_admissibleTriple_isGlobalMax
    (b := (0 : Fin n → ℝ)) zero_rhs_mem_Icc 1 (feasibleSet_zero_nonempty (adjMatrix_nonneg G))
  rw [maxCandidateVec_adjMatrix_zero_one G eStar] at hopt
  exact ⟨eStar.2.1, (isGlobalMax_xUpper2_adjMatrix_iff G).mp hopt, hopt⟩

/-- Every global maximum $x^*$ of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ achieves the greatest objective value in
$\{\mathbf{1}^T \overline{\mathbf{X}}_2(e') \mid e' \in E'\}$. -/
theorem isGreatest_range_dotProduct_xUpper2_of_isGlobalMax {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) :
    IsGreatest
      (Set.range fun e' : UpperChoice2 (G.adjMatrix ℝ) 0 ↦
        (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 e')
      ((1 : Fin n → ℝ) ⬝ᵥ xStar) := by
  have hx := hopt.mem_feasibleSet
  rw [feasibleSet_adjMatrix_zero_eq_iUnion G] at hx
  obtain ⟨eStar, _, hx_le⟩ := Set.mem_iUnion.mp hx
  have hle1 : (1 : Fin n → ℝ) ⬝ᵥ xStar ≤ (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 eStar := by
    change (∑ j : Fin n, (1 : ℝ) * xStar j) ≤
      ∑ j : Fin n, (1 : ℝ) * xUpper2 (G.adjMatrix ℝ) 0 eStar j
    exact Finset.sum_le_sum fun j _ ↦ by simpa using hx_le j
  have hle2 : (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 eStar ≤ (1 : Fin n → ℝ) ⬝ᵥ xStar :=
    hopt.le_dotProduct (xUpper2_mem_feasibleSet_adjMatrix_zero G eStar)
  refine ⟨⟨eStar, le_antisymm hle2 hle1⟩, ?_⟩
  rintro _ ⟨e', rfl⟩
  exact hopt.le_dotProduct (xUpper2_mem_feasibleSet_adjMatrix_zero G e')

/-- Every global maximum $x^*$ of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ has the exact form
$x^* = \overline{\mathbf{X}}_2(e^*)$ for some $e^* \in E'$. -/
theorem exists_eq_xUpper2_of_isGlobalMax {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) :
    ∃ eStar : UpperChoice2 (G.adjMatrix ℝ) 0,
      xStar = xUpper2 (G.adjMatrix ℝ) 0 eStar := by
  have hx := hopt.mem_feasibleSet
  rw [feasibleSet_adjMatrix_zero_eq_iUnion G] at hx
  obtain ⟨eStar, _, hx_le⟩ := Set.mem_iUnion.mp hx
  refine ⟨eStar, ?_⟩
  have hdot_le :
      (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 eStar ≤ (1 : Fin n → ℝ) ⬝ᵥ xStar :=
    hopt.le_dotProduct (xUpper2_mem_feasibleSet_adjMatrix_zero G eStar)
  have hnonneg : ∀ j : Fin n, 0 ≤ xUpper2 (G.adjMatrix ℝ) 0 eStar j - xStar j :=
    fun j ↦ sub_nonneg.mpr (hx_le j)
  have hsum_zero : ∑ j : Fin n, (xUpper2 (G.adjMatrix ℝ) 0 eStar j - xStar j) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ hnonneg j)
    rw [Finset.sum_sub_distrib]
    change (∑ j : Fin n, xUpper2 (G.adjMatrix ℝ) 0 eStar j) - (∑ j : Fin n, xStar j) ≤ 0
    have hdot' :
        (∑ j : Fin n, xUpper2 (G.adjMatrix ℝ) 0 eStar j) ≤ ∑ j : Fin n, xStar j := by
      simpa [dotProduct] using hdot_le
    linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnonneg j)).mp hsum_zero
  ext j
  linarith [hall_zero j (Finset.mem_univ j)]

/-- Combined structural characterization of global maxima $x^*$ on
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$: greatest objective value over $E'$, exact
realization as $\overline{\mathbf{X}}_2(e^*)$, and binary coordinates. -/
theorem isGlobalMax_adjMatrix_properties {xStar : Fin n → ℝ}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 xStar) :
    IsGreatest
      (Set.range fun e' : UpperChoice2 (G.adjMatrix ℝ) 0 ↦
        (1 : Fin n → ℝ) ⬝ᵥ xUpper2 (G.adjMatrix ℝ) 0 e')
      ((1 : Fin n → ℝ) ⬝ᵥ xStar) ∧
    (∃ eStar : UpperChoice2 (G.adjMatrix ℝ) 0, xStar = xUpper2 (G.adjMatrix ℝ) 0 eStar) ∧
    (∀ j, xStar j = 0 ∨ xStar j = 1) :=
  ⟨isGreatest_range_dotProduct_xUpper2_of_isGlobalMax G hopt,
    exists_eq_xUpper2_of_isGlobalMax G hopt,
    apply_eq_zero_or_one_of_isGlobalMax_adjMatrix G hopt⟩

/-- Neighbor branch-elimination property of optimal selections: if
$x^* = \overline{\mathbf{X}}_2(e^*)$ is a global maximum of $\mathbf{1}^T \mathbf{x}$ over
$S(G.\mathrm{adjMatrix}\,\mathbb{R}, \mathbf{0})$ and $e^*(i_0) = 1$, then for every
$i \in I_2$ with $A_{i_0 i} = 1$, one has $i \neq i_0$ and $e^*(i) = 0$. -/
theorem eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one
    {eStar : UpperChoice2 (G.adjMatrix ℝ) 0}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar))
    {i₀ i : rowEqSet (G.adjMatrix ℝ) 0} (he₀ : eStar i₀ = 1)
    (hA : (G.adjMatrix ℝ) i₀.1 i.1 = 1) :
    i ≠ i₀ ∧ eStar i = 0 := by
  have hadj : G.Adj i₀.1 i.1 := (adjMatrix_eq_one_iff G).mp hA
  have hne : i ≠ i₀ := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm
  refine ⟨hne, ?_⟩
  rcases fin2_eq_zero_or_one (eStar i) with hei0 | hei1
  · exact hei0
  · exfalso
    let xStar : Fin n → ℝ := xUpper2 (G.adjMatrix ℝ) 0 eStar
    have hxStar_i₀ : xStar i₀.1 = 0 :=
      xUpper2_adjMatrix_apply_eq_zero_of_adj G hei1 hadj.symm
    have hxStar_nbr : ∀ u : Fin n, G.Adj i₀.1 u → xStar u = 0 :=
      fun u hu ↦ xUpper2_adjMatrix_apply_eq_zero_of_adj G he₀ hu
    obtain ⟨hxIcc, hzero⟩ :=
      (mem_feasibleSet_zero_iff (adjMatrix_nonneg G)).mp hopt.mem_feasibleSet
    let y : Fin n → ℝ := Function.update xStar i₀.1 1
    have hyIcc : y ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
      update_mem_Icc hxIcc i₀.1 ⟨zero_le_one, le_rfl⟩
    have hy_feas : y ∈ feasibleSet (G.adjMatrix ℝ) 0 := by
      rw [mem_feasibleSet_zero_iff (adjMatrix_nonneg G)]
      refine ⟨hyIcc, fun r s ↦ ?_⟩
      by_cases hrs : G.Adj r s
      · by_cases hr : r = i₀.1
        · subst hr
          have hs_ne : s ≠ i₀.1 := (G.ne_of_adj hrs).symm
          have hys : y s = 0 := by
            change Function.update xStar i₀.1 1 s = 0
            rw [Function.update_of_ne hs_ne, hxStar_nbr s hrs]
          exact min_three_eq_zero_of_nonneg (adjMatrix_nonneg G i₀.1 s)
            (hyIcc.1 i₀.1) (hyIcc.1 s) (Or.inr (Or.inr hys))
        · by_cases hs : s = i₀.1
          · subst hs
            have hyr : y r = 0 := by
              change Function.update xStar i₀.1 1 r = 0
              rw [Function.update_of_ne hr, hxStar_nbr r hrs.symm]
            exact min_three_eq_zero_of_nonneg (adjMatrix_nonneg G r i₀.1)
              (hyIcc.1 r) (hyIcc.1 i₀.1) (Or.inr (Or.inl hyr))
          · have hyr : y r = xStar r := Function.update_of_ne hr 1 xStar
            have hys : y s = xStar s := Function.update_of_ne hs 1 xStar
            rw [hyr, hys]
            exact hzero r s
      · exact min_three_eq_zero_of_nonneg (adjMatrix_nonneg G r s)
          (hyIcc.1 r) (hyIcc.1 s) (Or.inl ((adjMatrix_eq_zero_iff G).mpr hrs))
    have hlt : (1 : Fin n → ℝ) ⬝ᵥ xStar < (1 : Fin n → ℝ) ⬝ᵥ y := by
      have hupd := dotProduct_update_one xStar i₀.1 1
      linarith [hxStar_i₀]
    exact hlt.not_ge (hopt.le_dotProduct hy_feas)

/-- Quantified off-diagonal neighbor form of branch elimination: if
$\overline{\mathbf{X}}_2(e^*)$ is globally optimal and $e^*(i_0) = 1$, then every $i \in I_2$
with $i \neq i_0$ and $A_{i_0 i} = 1$ satisfies $e^*(i) = 0$. -/
theorem forall_ne_eq_zero_of_isGlobalMax_xUpper2
    {eStar : UpperChoice2 (G.adjMatrix ℝ) 0}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar))
    {i₀ : rowEqSet (G.adjMatrix ℝ) 0} (he₀ : eStar i₀ = 1) :
    ∀ i : rowEqSet (G.adjMatrix ℝ) 0,
      i ≠ i₀ ∧ (G.adjMatrix ℝ) i₀.1 i.1 = 1 → eStar i = 0 :=
  fun _ ⟨_, hA⟩ ↦ (eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one G hopt he₀ hA).2

/-- Every optimal upper branch selection $e^* \in E'$ selects the type-2 branch ($e^*(i_0) = 1$)
at some vertex $i_0 \in I_2$. -/
theorem exists_eq_one_of_isGlobalMax_xUpper2
    {eStar : UpperChoice2 (G.adjMatrix ℝ) 0}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar)) :
    ∃ i₀ : rowEqSet (G.adjMatrix ℝ) 0, eStar i₀ = 1 := by
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ i : rowEqSet (G.adjMatrix ℝ) 0, eStar i = 0 := fun i ↦
    (fin2_eq_zero_or_one (eStar i)).resolve_right (hnone i)
  have hx0 : xUpper2 (G.adjMatrix ℝ) 0 eStar = 0 :=
    xUpper2_adjMatrix_eq_zero_of_forall_eq_zero G hall0
  let y : Fin n → ℝ := Function.update (0 : Fin n → ℝ) 0 1
  have hyIcc : y ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    update_mem_Icc ⟨le_rfl, fun _ ↦ zero_le_one⟩ 0 ⟨zero_le_one, le_rfl⟩
  have hy_feas : y ∈ feasibleSet (G.adjMatrix ℝ) 0 := by
    rw [mem_feasibleSet_zero_iff (adjMatrix_nonneg G)]
    refine ⟨hyIcc, fun r s ↦ min_three_eq_zero_of_nonneg (adjMatrix_nonneg G r s)
      (hyIcc.1 r) (hyIcc.1 s) ?_⟩
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · subst hr; subst hs
        exact Or.inl (adjMatrix_diag_eq_zero G 0)
      · exact Or.inr (Or.inr (Function.update_of_ne hs 1 (0 : Fin n → ℝ)))
    · exact Or.inr (Or.inl (Function.update_of_ne hr 1 (0 : Fin n → ℝ)))
  have hy_dot : (1 : Fin n → ℝ) ⬝ᵥ y = 1 := by
    have hupd := dotProduct_update_one (0 : Fin n → ℝ) 0 1
    simpa [y] using hupd
  have hle := hopt.le_dotProduct hy_feas
  rw [hx0, hy_dot, dotProduct_zero] at hle
  linarith

/-- Pairwise non-adjacency of type-2 branch selections in an optimal upper branch choice $e^*$:
if $e^*(i_1) = 1$ and $e^*(i_2) = 1$, then $A_{i_1 i_2} = 0$ and $A_{i_2 i_1} = 0$. -/
theorem adjMatrix_eq_zero_of_isGlobalMax_xUpper2
    {eStar : UpperChoice2 (G.adjMatrix ℝ) 0}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar))
    {i₁ i₂ : rowEqSet (G.adjMatrix ℝ) 0} (he₁ : eStar i₁ = 1) (he₂ : eStar i₂ = 1) :
    (G.adjMatrix ℝ) i₁.1 i₂.1 = 0 ∧ (G.adjMatrix ℝ) i₂.1 i₁.1 = 0 := by
  have haux : ∀ {a b : rowEqSet (G.adjMatrix ℝ) 0},
      eStar a = 1 → eStar b = 1 → (G.adjMatrix ℝ) a.1 b.1 = 0 := by
    intro a b ha hb
    rcases adjMatrix_apply_eq_zero_or_one G a.1 b.1 with h0 | h1
    · exact h0
    · have hb0 := (eq_zero_of_isGlobalMax_xUpper2_of_adjMatrix_eq_one G hopt ha h1).2
      exact absurd (hb0.symm.trans hb) zero_ne_one
  exact ⟨haux he₁ he₂, haux he₂ he₁⟩

/-- Extended-real matrix form of pairwise non-adjacency: if $\overline{\mathbf{X}}_2(e^*)$ is
globally optimal and $e^*(i_1) = e^*(i_2) = 1$, then $\overline{m}_{i_1 i_2}^2 = 1$ and
$\overline{m}_{i_2 i_1}^2 = 1$. -/
theorem upperMatM2_eq_one_of_isGlobalMax_xUpper2
    {eStar : UpperChoice2 (G.adjMatrix ℝ) 0}
    (hopt : IsGlobalMax (G.adjMatrix ℝ) 0 1 (xUpper2 (G.adjMatrix ℝ) 0 eStar))
    {i₁ i₂ : rowEqSet (G.adjMatrix ℝ) 0} (he₁ : eStar i₁ = 1) (he₂ : eStar i₂ = 1) :
    upperMatM2 (G.adjMatrix ℝ) 0 i₁ i₂.1 = 1 ∧
      upperMatM2 (G.adjMatrix ℝ) 0 i₂ i₁.1 = 1 := by
  obtain ⟨h12, h21⟩ := adjMatrix_eq_zero_of_isGlobalMax_xUpper2 G hopt he₁ he₂
  rw [upperMatM2_adjMatrix_zero G i₁ i₂.1, upperMatM2_adjMatrix_zero G i₂ i₁.1, h12, h21]
  simp

end FeasibleCellsAndBranchOptimality

end GraphProblemProperties

/-! ### Concrete connected simple graph witness ($P_4$) -/

section ConnectedGraphWitness

/-- Concrete connected 4-vertex simple graph (the path $0 - 1 - 2 - 3$) witnessing both a
suboptimal vertex cover $\{0, 1, 2\}$ of size $3$ and a minimum vertex cover $\{1, 2\}$ of size
$2$, together with its optimal branch selection $e^*$. -/
def exampleConnectedGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

theorem exampleConnectedGraph_def :
    exampleConnectedGraph =
      SimpleGraph.fromRel fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by rfl

@[simp, grind =]
theorem exampleConnectedGraph_adj_iff (u v : Fin 4) :
    exampleConnectedGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rw [exampleConnectedGraph_def, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Explicit decidability of adjacency for `exampleConnectedGraph`. -/
scoped instance instDecidableRelExampleConnectedGraphAdj :
    DecidableRel exampleConnectedGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (exampleConnectedGraph_adj_iff u v).symm

/-- The 4-vertex path graph `exampleConnectedGraph` is connected. -/
theorem exampleConnectedGraph_connected : exampleConnectedGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have h01 : exampleConnectedGraph.Adj 0 1 := by simp
  have h12 : exampleConnectedGraph.Adj 1 2 := by simp
  have h23 : exampleConnectedGraph.Adj 2 3 := by simp
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.rfl
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable

/-- Suboptimal vertex cover $\{0, 1, 2\}$ of size $3$ on `exampleConnectedGraph`. -/
def exampleSuboptimalCover : Set (Fin 4) := {0, 1, 2}

theorem exampleSuboptimalCover_def : exampleSuboptimalCover = ({0, 1, 2} : Set (Fin 4)) := by rfl

@[simp, grind =]
theorem mem_exampleSuboptimalCover_iff (v : Fin 4) :
    v ∈ exampleSuboptimalCover ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  simp [exampleSuboptimalCover_def]

/-- Minimum vertex cover $\{1, 2\}$ of size $2$ on `exampleConnectedGraph`. -/
def exampleMinCover : Set (Fin 4) := {1, 2}

theorem exampleMinCover_def : exampleMinCover = ({1, 2} : Set (Fin 4)) := by rfl

@[simp, grind =]
theorem mem_exampleMinCover_iff (v : Fin 4) :
    v ∈ exampleMinCover ↔ v = 1 ∨ v = 2 := by
  simp [exampleMinCover_def]

theorem exampleSuboptimalCover_isVertexCover :
    exampleConnectedGraph.IsVertexCover exampleSuboptimalCover := by
  intro u v hadj
  fin_cases u <;> fin_cases v <;> simp_all

theorem exampleSuboptimalCover_ncard : exampleSuboptimalCover.ncard = 3 := by
  rw [exampleSuboptimalCover_def, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton] <;> simp

theorem exampleMinCover_isVertexCover :
    exampleConnectedGraph.IsVertexCover exampleMinCover := by
  intro u v hadj
  fin_cases u <;> fin_cases v <;> simp_all

theorem exampleMinCover_ncard : exampleMinCover.ncard = 2 := by
  rw [exampleMinCover_def, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  simp

theorem exampleMinCover_encard : exampleMinCover.encard = 2 := by
  rw [encard_eq_coe_ncard_fin, exampleMinCover_ncard]
  rfl

/-- Exact vertex cover number of the 4-vertex path graph:
`exampleConnectedGraph.vertexCoverNum = 2`. -/
theorem exampleConnectedGraph_vertexCoverNum :
    exampleConnectedGraph.vertexCoverNum = 2 := by
  refine le_antisymm ?_ ?_
  · rw [← exampleMinCover_encard]
    exact exampleMinCover_isVertexCover.vertexCoverNum_le
  · obtain ⟨s, hs_card, hs_vc⟩ := exampleConnectedGraph.vertexCoverNum_exists
    rw [← hs_card]
    have h01 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s := hs_vc (by simp)
    have h23 : (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := hs_vc (by simp)
    obtain ⟨a, ha_mem, ha_val⟩ : ∃ a ∈ s, a = (0 : Fin 4) ∨ a = 1 :=
      h01.elim (fun h ↦ ⟨0, h, Or.inl rfl⟩) (fun h ↦ ⟨1, h, Or.inr rfl⟩)
    obtain ⟨b, hb_mem, hb_val⟩ : ∃ b ∈ s, b = (2 : Fin 4) ∨ b = 3 :=
      h23.elim (fun h ↦ ⟨2, h, Or.inl rfl⟩) (fun h ↦ ⟨3, h, Or.inr rfl⟩)
    have hab : a ≠ b := by
      rcases ha_val with rfl | rfl <;> rcases hb_val with rfl | rfl <;> norm_num
    have hsub : ({a, b} : Set (Fin 4)) ⊆ s := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    calc (2 : ℕ∞) = ({a, b} : Set (Fin 4)).encard := (Set.encard_pair hab).symm
      _ ≤ s.encard := Set.encard_le_encard hsub

/-- Optimal upper-branch selection $e^*$ on `exampleConnectedGraph`, selecting the type-2 branch
at the non-adjacent endpoints $0$ and $3$ and the type-1 branch at the interior vertices $1$ and
$2$. -/
def exampleOptChoice : UpperChoice2 (exampleConnectedGraph.adjMatrix ℝ) 0 :=
  fun i ↦ if i.1 = 0 ∨ i.1 = 3 then 1 else 0

theorem exampleOptChoice_def :
    exampleOptChoice =
      fun (i : rowEqSet (exampleConnectedGraph.adjMatrix ℝ) 0) ↦
        if i.1 = 0 ∨ i.1 = 3 then (1 : Fin 2) else 0 := by rfl

@[simp, grind =]
theorem exampleOptChoice_apply (i : rowEqSet (exampleConnectedGraph.adjMatrix ℝ) 0) :
    exampleOptChoice i = if i.1 = 0 ∨ i.1 = 3 then 1 else 0 := by rfl

/-- Evaluation of $\overline{\mathbf{X}}_2(e^*)$ on `exampleConnectedGraph`:
$\overline{\mathbf{X}}_2(e^*) = (1, 0, 0, 1)^T$. -/
theorem xUpper2_exampleOptChoice :
    xUpper2 (exampleConnectedGraph.adjMatrix ℝ) 0 exampleOptChoice = ![1, 0, 0, 1] := by
  have hmem := xUpper2_mem_Icc (exampleConnectedGraph.adjMatrix ℝ)
    zero_rhs_mem_Icc exampleOptChoice
  ext j
  fin_cases j
  · refine le_antisymm (hmem.2 0) ?_
    rw [le_xUpper2_apply_iff]
    refine ⟨le_rfl, fun i ↦ ?_⟩
    rcases i with ⟨v, hv⟩
    fin_cases v <;> simp
  · refine le_antisymm ?_ (hmem.1 1)
    have h0 : exampleOptChoice (toRowEqSet exampleConnectedGraph 0) = 1 := by simp
    have hval := xUpper2_adjMatrix_apply_eq_zero_of_adj exampleConnectedGraph h0
      (j := 1) (by simp)
    exact hval.le
  · refine le_antisymm ?_ (hmem.1 2)
    have h3 : exampleOptChoice (toRowEqSet exampleConnectedGraph 3) = 1 := by simp
    have hval := xUpper2_adjMatrix_apply_eq_zero_of_adj exampleConnectedGraph h3
      (j := 2) (by simp)
    exact hval.le
  · refine le_antisymm (hmem.2 3) ?_
    rw [le_xUpper2_apply_iff]
    refine ⟨le_rfl, fun i ↦ ?_⟩
    rcases i with ⟨v, hv⟩
    fin_cases v <;> simp

/-- The zero-coordinate locus of $\overline{\mathbf{X}}_2(e^*)$ on `exampleConnectedGraph` is the
minimum vertex cover `exampleMinCover = {1, 2}`. -/
theorem setOf_xUpper2_exampleOptChoice_eq_zero :
    {j : Fin 4 | xUpper2 (exampleConnectedGraph.adjMatrix ℝ) 0 exampleOptChoice j = 0} =
      exampleMinCover := by
  rw [xUpper2_exampleOptChoice]
  ext j
  fin_cases j <;> simp

/-- Verification of global optimality and branch non-adjacency on the connected graph witness
`exampleConnectedGraph`. -/
theorem isGlobalMax_exampleConnectedGraph :
    IsGlobalMax (exampleConnectedGraph.adjMatrix ℝ) 0 1
      (xUpper2 (exampleConnectedGraph.adjMatrix ℝ) 0 exampleOptChoice) ∧
    (∃ i₀ : rowEqSet (exampleConnectedGraph.adjMatrix ℝ) 0, exampleOptChoice i₀ = 1) ∧
    (∀ i₁ i₂ : rowEqSet (exampleConnectedGraph.adjMatrix ℝ) 0,
      exampleOptChoice i₁ = 1 → exampleOptChoice i₂ = 1 →
        (exampleConnectedGraph.adjMatrix ℝ) i₁.1 i₂.1 = 0 ∧
          (exampleConnectedGraph.adjMatrix ℝ) i₂.1 i₁.1 = 0) := by
  have hopt : IsGlobalMax (exampleConnectedGraph.adjMatrix ℝ) 0 1
      (xUpper2 (exampleConnectedGraph.adjMatrix ℝ) 0 exampleOptChoice) := by
    rw [isGlobalMax_adjMatrix_iff_isVertexCover_and_encard_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [xUpper2_exampleOptChoice]
      fin_cases j <;> simp
    · rw [setOf_xUpper2_exampleOptChoice_eq_zero]
      exact exampleMinCover_isVertexCover
    · rw [setOf_xUpper2_exampleOptChoice_eq_zero, exampleMinCover_encard,
        exampleConnectedGraph_vertexCoverNum]
  exact ⟨hopt, exists_eq_one_of_isGlobalMax_xUpper2 exampleConnectedGraph hopt,
    fun i₁ i₂ h₁ h₂ ↦
      adjMatrix_eq_zero_of_isGlobalMax_xUpper2 exampleConnectedGraph hopt h₁ h₂⟩

end ConnectedGraphWitness

attribute [nolint defsWithUnderscore]
  reducedAdmissibleTripleSet
  vertexCoverIndicator
  exampleConnectedGraph
  instDecidableRelExampleConnectedGraphAdj
  exampleSuboptimalCover
  exampleMinCover
  exampleOptChoice

end Papers.arxiv_2309_12185
