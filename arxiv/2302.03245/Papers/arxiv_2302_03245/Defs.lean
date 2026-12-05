module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Rongxia Tang, Zhengan Yao, Jun
   Liang, "Two Parallel PageRank Algorithms via Improving Forward Push", arXiv:2302.03245 (v1),
   https://arxiv.org/abs/2302.03245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.ColSubstochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Directed Graph Transition Matrices, Vertex Peeling, and Dangling-Free PageRank Reduction

Foundational definitions, iterative vertex-peeling hierarchy, Google-matrix stationary equations,
and the dangling-free Forward Push reduction for `arXiv:2302.03245v1`: `graphAdjMatrix`,
`probTransMatrix`, `IsDanglingVertex`, `IsUnreferencedVertex`, `peeledSources`, `peeledSinks`,
`uniformDist`, `danglingTransMatrix`, `googleMatrix`, `pageRankVec`, `pageRankNormFactor`,
scale invariance between `uniformDist V` and `1 : V → ℝ`, and `finThreeWitnessDigraph`.

All results are proved under standard Lean axioms. Source discrepancies in §2.1 and §3.1: None.
-/

public section

namespace Papers.arxiv_2302_03245

open Finset Relation
open scoped Matrix Topology

/-! ### 1. Column-oriented graph adjacency and probability transition matrices -/

section TransitionMatrix
variable {V : Type*}

/-- Column-oriented adjacency matrix of `D`, with entry `(i, j)` equal to `1` iff `D.Adj j i`. -/
noncomputable def graphAdjMatrix (D : Digraph V) : Matrix V V ℝ := (D.adjMatrix ℝ)ᵀ
theorem graphAdjMatrix_def (D : Digraph V) : graphAdjMatrix D = (D.adjMatrix ℝ)ᵀ := by rfl
@[simp, grind =] theorem graphAdjMatrix_apply (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    graphAdjMatrix D i j = if D.Adj j i then 1 else 0 := by
  rw [graphAdjMatrix_def, Matrix.transpose_apply, D.adjMatrix_apply]
theorem graphAdjMatrix_apply_of_adj {D : Digraph V} {i j : V} (h : D.Adj j i) :
    graphAdjMatrix D i j = 1 := by
  rw [graphAdjMatrix_def, Matrix.transpose_apply, D.adjMatrix_apply_of_adj h]
theorem graphAdjMatrix_apply_of_not_adj {D : Digraph V} {i j : V} (h : ¬ D.Adj j i) :
    graphAdjMatrix D i j = 0 := by
  rw [graphAdjMatrix_def, Matrix.transpose_apply, D.adjMatrix_apply_of_not_adj h]
theorem graphAdjMatrix_nonneg (D : Digraph V) (i j : V) : 0 ≤ graphAdjMatrix D i j := by
  classical rw [graphAdjMatrix_apply]; split_ifs <;> norm_num
@[simp] theorem sum_graphAdjMatrix_col [Fintype V] (D : Digraph V) (j : V) :
    ∑ i : V, graphAdjMatrix D i j = (D.outDegree j : ℝ) := by
  simpa [graphAdjMatrix_def] using D.sum_adjMatrix_row ℝ j

/-- Column-normalized random-walk probability transition matrix `P` of a finite digraph `D`. -/
noncomputable def probTransMatrix [Fintype V] (D : Digraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if D.outDegree j = 0 then 0 else graphAdjMatrix D i j / (D.outDegree j : ℝ)
theorem probTransMatrix_def [Fintype V] (D : Digraph V) :
    probTransMatrix D = Matrix.of fun i j ↦
      if D.outDegree j = 0 then 0 else graphAdjMatrix D i j / (D.outDegree j : ℝ) := by rfl
@[simp, grind =] theorem probTransMatrix_apply [Fintype V] (D : Digraph V) (i j : V) :
    probTransMatrix D i j =
      if D.outDegree j = 0 then 0 else graphAdjMatrix D i j / (D.outDegree j : ℝ) := by rfl
theorem probTransMatrix_apply_eq_div_colSum [Fintype V] (D : Digraph V) (i j : V) :
    probTransMatrix D i j = if ∑ k : V, graphAdjMatrix D k j = 0 then 0
      else graphAdjMatrix D i j / ∑ k : V, graphAdjMatrix D k j := by
  rw [probTransMatrix_apply, sum_graphAdjMatrix_col]; simp [Nat.cast_eq_zero]
theorem probTransMatrix_apply_of_adj [Fintype V] {D : Digraph V} {i j : V} (h : D.Adj j i) :
    probTransMatrix D i j = (D.outDegree j : ℝ)⁻¹ := by
  have hpos : 0 < D.outDegree j := D.outDegree_pos_iff.mpr ⟨i, h⟩
  rw [probTransMatrix_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'),
    graphAdjMatrix_apply_of_adj h, one_div]
theorem probTransMatrix_apply_of_not_adj [Fintype V] {D : Digraph V} {i j : V}
    (h : ¬ D.Adj j i) : probTransMatrix D i j = 0 := by
  rw [probTransMatrix_apply, graphAdjMatrix_apply_of_not_adj h, zero_div, ite_self]
theorem probTransMatrix_diag_of_isLoopless [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (v : V) : probTransMatrix D v v = 0 := probTransMatrix_apply_of_not_adj (hD.not_adj_self v)
theorem probTransMatrix_col_of_isSink [Fintype V] {D : Digraph V} {j : V} (hj : D.IsSink j)
    (i : V) : probTransMatrix D i j = 0 := by
  simp [probTransMatrix_apply, D.isSink_iff_outDegree_eq_zero.mp hj]
theorem probTransMatrix_nonneg [Fintype V] (D : Digraph V) (i j : V) :
    0 ≤ probTransMatrix D i j := by
  rw [probTransMatrix_apply]; split_ifs
  · exact le_rfl
  · exact div_nonneg (graphAdjMatrix_nonneg D i j) (Nat.cast_nonneg _)
theorem probTransMatrix_colSum_of_isSink [Fintype V] {D : Digraph V} {j : V} (hj : D.IsSink j) :
    ∑ i : V, probTransMatrix D i j = 0 := by simp_rw [probTransMatrix_col_of_isSink hj]; simp
theorem probTransMatrix_colSum_of_not_isSink [Fintype V] {D : Digraph V} {j : V}
    (hj : ¬ D.IsSink j) : ∑ i : V, probTransMatrix D i j = 1 := by
  have hdeg : D.outDegree j ≠ 0 := mt D.isSink_iff_outDegree_eq_zero.mpr hj
  simp_rw [probTransMatrix_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hdeg]
  rw [← Finset.sum_div, sum_graphAdjMatrix_col, div_self (Nat.cast_ne_zero.mpr hdeg)]
theorem probTransMatrix_isColSubstochastic [Fintype V] (D : Digraph V) :
    (probTransMatrix D).IsColSubstochastic := by
  rw [Matrix.isColSubstochastic_iff]; refine ⟨probTransMatrix_nonneg D, fun j ↦ ?_⟩
  by_cases hj : D.IsSink j
  · rw [probTransMatrix_colSum_of_isSink hj]; exact zero_le_one
  · rw [probTransMatrix_colSum_of_not_isSink hj]
theorem probTransMatrix_isStrictlyColSubstochastic_iff [Fintype V] {D : Digraph V} :
    (probTransMatrix D).IsStrictlyColSubstochastic ↔ ∃ v : V, D.IsSink v := by
  rw [Matrix.isStrictlyColSubstochastic_iff]
  refine ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨probTransMatrix_isColSubstochastic D, j, ?_⟩⟩
  · by_contra hns; exact hj.ne (probTransMatrix_colSum_of_not_isSink hns)
  · rw [probTransMatrix_colSum_of_isSink hj]; exact zero_lt_one
theorem sum_probTransMatrix_mulVec [Fintype V] (D : Digraph V) [DecidablePred D.IsSink]
    (x : V → ℝ) :
    ∑ i : V, (probTransMatrix D *ᵥ x) i = ∑ j ∈ univ.filter (fun v ↦ ¬ D.IsSink v), x j := by
  rw [Finset.sum_filter]
  calc
    ∑ i : V, (probTransMatrix D *ᵥ x) i = ∑ j : V, (∑ i : V, probTransMatrix D i j) * x j := by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ = ∑ j : V, if ¬ D.IsSink j then x j else 0 := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : D.IsSink j
      · rw [probTransMatrix_colSum_of_isSink hj]; simp [hj]
      · rw [probTransMatrix_colSum_of_not_isSink hj]; simp [hj]
end TransitionMatrix

/-! ### 2. Unreferenced/dangling vertices and iterative source/sink peeling -/

section VertexPeeling
variable {V : Type*}

/-- A vertex `v` is a dangling vertex if it has no outgoing arcs (`D.IsSink v`). -/
def IsDanglingVertex (D : Digraph V) (v : V) : Prop := D.IsSink v
theorem isDanglingVertex_def (D : Digraph V) (v : V) : IsDanglingVertex D v ↔ D.IsSink v := by rfl
@[simp, grind =] theorem isDanglingVertex_iff {D : Digraph V} {v : V} :
    IsDanglingVertex D v ↔ D.IsSink v := by rfl
theorem isDanglingVertex_iff_outDegree_eq_zero [Fintype V] {D : Digraph V} {v : V} :
    IsDanglingVertex D v ↔ D.outDegree v = 0 := by
  rw [isDanglingVertex_iff, D.isSink_iff_outDegree_eq_zero]

/-- A vertex `v` is an unreferenced vertex if it has no incoming arcs (`D.IsSource v`). -/
def IsUnreferencedVertex (D : Digraph V) (v : V) : Prop := D.IsSource v
theorem isUnreferencedVertex_def (D : Digraph V) (v : V) :
    IsUnreferencedVertex D v ↔ D.IsSource v := by rfl
@[simp, grind =] theorem isUnreferencedVertex_iff {D : Digraph V} {v : V} :
    IsUnreferencedVertex D v ↔ D.IsSource v := by rfl
theorem isUnreferencedVertex_iff_inDegree_eq_zero [Fintype V] {D : Digraph V} {v : V} :
    IsUnreferencedVertex D v ↔ D.inDegree v = 0 := by
  rw [isUnreferencedVertex_iff, D.isSource_iff_inDegree_eq_zero]

/-- Dangling-vertex indicator vector `d : V → ℝ` equal to `1` on sinks and `0` elsewhere. -/
noncomputable def danglingIndicator (D : Digraph V) : V → ℝ := by
  classical exact fun v ↦ if D.IsSink v then 1 else 0
theorem danglingIndicator_def (D : Digraph V) [DecidablePred D.IsSink] :
    danglingIndicator D = fun v ↦ if D.IsSink v then 1 else 0 := by
  ext v; rw [danglingIndicator]; congr
theorem danglingIndicator_apply_ite (D : Digraph V) [DecidablePred D.IsSink] (v : V) :
    danglingIndicator D v = if D.IsSink v then 1 else 0 := congr_fun (danglingIndicator_def D) v
@[simp] theorem danglingIndicator_of_isSink {D : Digraph V} {v : V} (h : D.IsSink v) :
    danglingIndicator D v = 1 := by
  classical rw [danglingIndicator_apply_ite, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
@[simp] theorem danglingIndicator_of_not_isSink {D : Digraph V} {v : V} (h : ¬ D.IsSink v) :
    danglingIndicator D v = 0 := by
  classical rw [danglingIndicator_apply_ite, ite_eq_right_iff.mpr (fun hs ↦ absurd hs h)]
theorem danglingIndicator_nonneg (D : Digraph V) (v : V) : 0 ≤ danglingIndicator D v := by
  by_cases h : D.IsSink v <;> simp [h]
theorem colSum_probTransMatrix_add_danglingIndicator [Fintype V] (D : Digraph V)
    (j : V) : (∑ i : V, probTransMatrix D i j) + danglingIndicator D j = 1 := by
  by_cases hj : D.IsSink j
  · rw [probTransMatrix_colSum_of_isSink hj, danglingIndicator_of_isSink hj, zero_add]
  · rw [probTransMatrix_colSum_of_not_isSink hj, danglingIndicator_of_not_isSink hj, add_zero]

/-- Cumulative set of vertices eliminated within `k` rounds of iterative source peeling. -/
def peeledSources (D : Digraph V) : ℕ → Set V
  | 0 => ∅
  | k + 1 => {v | ∀ u, D.Adj u v → u ∈ peeledSources D k}
@[simp, grind =] theorem peeledSources_zero (D : Digraph V) : peeledSources D 0 = ∅ := by rfl
@[simp, grind =] theorem mem_peeledSources_succ_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ peeledSources D (k + 1) ↔ ∀ u, D.Adj u v → u ∈ peeledSources D k := by rfl
theorem mem_peeledSources_one_iff {D : Digraph V} {v : V} :
    v ∈ peeledSources D 1 ↔ IsUnreferencedVertex D v := by simp [Digraph.isSource_iff]
theorem isSource_induce_compl_peeledSources_iff {D : Digraph V} {k : ℕ}
    (v : ↑(peeledSources D k)ᶜ) :
    (D.induce (peeledSources D k)ᶜ).IsSource v ↔ (v : V) ∈ peeledSources D (k + 1) := by
  simp only [Digraph.isSource_iff, Digraph.induce_adj, Subtype.forall, Set.mem_compl_iff,
    mem_peeledSources_succ_iff]
  exact ⟨fun h u huv ↦ by_contra fun hu ↦ h u hu huv, fun h u hu huv ↦ hu (h u huv)⟩
theorem peeledSources_subset_succ (D : Digraph V) :
    ∀ k : ℕ, peeledSources D k ⊆ peeledSources D (k + 1)
  | 0 => Set.empty_subset _
  | k + 1 => fun _ hv u huv ↦
      peeledSources_subset_succ D k (mem_peeledSources_succ_iff.mp hv u huv)
theorem peeledSources_mono (D : Digraph V) : Monotone (peeledSources D) :=
  monotone_nat_of_le_succ (peeledSources_subset_succ D)

/-- A vertex is iteratively unreferenced if eliminated at some finite source-peeling stage. -/
def IsIterativelyUnreferenced (D : Digraph V) (v : V) : Prop := ∃ k : ℕ, v ∈ peeledSources D k
theorem isIterativelyUnreferenced_def (D : Digraph V) (v : V) :
    IsIterativelyUnreferenced D v ↔ ∃ k : ℕ, v ∈ peeledSources D k := by rfl
@[simp, grind =] theorem isIterativelyUnreferenced_iff {D : Digraph V} {v : V} :
    IsIterativelyUnreferenced D v ↔ ∃ k : ℕ, v ∈ peeledSources D k := by rfl

/-- A vertex is weak unreferenced if it becomes unreferenced during iterative source deletion. -/
def IsWeakUnreferencedVertex (D : Digraph V) (v : V) : Prop :=
  IsIterativelyUnreferenced D v ∧ ¬ IsUnreferencedVertex D v
theorem isWeakUnreferencedVertex_def (D : Digraph V) (v : V) :
    IsWeakUnreferencedVertex D v ↔
      IsIterativelyUnreferenced D v ∧ ¬ IsUnreferencedVertex D v := by rfl
@[simp, grind =] theorem isWeakUnreferencedVertex_iff {D : Digraph V} {v : V} :
    IsWeakUnreferencedVertex D v ↔
      IsIterativelyUnreferenced D v ∧ ¬ IsUnreferencedVertex D v := by rfl
theorem isIterativelyUnreferenced_iff_unreferenced_or_weak {D : Digraph V} {v : V} :
    IsIterativelyUnreferenced D v ↔ IsUnreferencedVertex D v ∨ IsWeakUnreferencedVertex D v := by
  by_cases hu : D.IsSource v
  · exact ⟨fun _ ↦ Or.inl hu, fun _ ↦ ⟨1, mem_peeledSources_one_iff.mpr hu⟩⟩
  · simp [hu]

/-- Cumulative set of vertices eliminated within `k` rounds of iterative sink peeling. -/
def peeledSinks (D : Digraph V) : ℕ → Set V
  | 0 => ∅
  | k + 1 => {v | ∀ w, D.Adj v w → w ∈ peeledSinks D k}
@[simp, grind =] theorem peeledSinks_zero (D : Digraph V) : peeledSinks D 0 = ∅ := by rfl
@[simp, grind =] theorem mem_peeledSinks_succ_iff {D : Digraph V} {k : ℕ} {v : V} :
    v ∈ peeledSinks D (k + 1) ↔ ∀ w, D.Adj v w → w ∈ peeledSinks D k := by rfl
theorem peeledSinks_eq_peeledSources_reverse (D : Digraph V) :
    ∀ k : ℕ, peeledSinks D k = peeledSources D.reverse k
  | 0 => by simp
  | k + 1 => by ext v; simp [peeledSinks_eq_peeledSources_reverse D k]
theorem mem_peeledSinks_one_iff {D : Digraph V} {v : V} :
    v ∈ peeledSinks D 1 ↔ IsDanglingVertex D v := by simp [Digraph.isSink_iff]
theorem peeledSinks_mono (D : Digraph V) : Monotone (peeledSinks D) := fun _ _ hab ↦ by
  simpa only [peeledSinks_eq_peeledSources_reverse] using peeledSources_mono D.reverse hab

/-- A vertex is iteratively dangling if it is eliminated at some finite stage of sink peeling. -/
def IsIterativelyDangling (D : Digraph V) (v : V) : Prop := ∃ k : ℕ, v ∈ peeledSinks D k
theorem isIterativelyDangling_def (D : Digraph V) (v : V) :
    IsIterativelyDangling D v ↔ ∃ k : ℕ, v ∈ peeledSinks D k := by rfl
@[simp, grind =] theorem isIterativelyDangling_iff {D : Digraph V} {v : V} :
    IsIterativelyDangling D v ↔ ∃ k : ℕ, v ∈ peeledSinks D k := by rfl

/-- A vertex is weak dangling if it becomes dangling during iterative sink deletion. -/
def IsWeakDanglingVertex (D : Digraph V) (v : V) : Prop :=
  IsIterativelyDangling D v ∧ ¬ IsDanglingVertex D v
theorem isWeakDanglingVertex_def (D : Digraph V) (v : V) :
    IsWeakDanglingVertex D v ↔ IsIterativelyDangling D v ∧ ¬ IsDanglingVertex D v := by rfl
@[simp, grind =] theorem isWeakDanglingVertex_iff {D : Digraph V} {v : V} :
    IsWeakDanglingVertex D v ↔ IsIterativelyDangling D v ∧ ¬ IsDanglingVertex D v := by rfl

private lemma exists_lt_mem_peeledSources_of_transGen {D : Digraph V} {v u : V}
    (h : TransGen D.Adj v u) :
    ∀ {k : ℕ}, u ∈ peeledSources D k → ∃ j < k, v ∈ peeledSources D j := by
  induction h with
  | single hvu =>
    rintro (_ | m) hu; · simp at hu
    exact ⟨m, Nat.lt_succ_self m, mem_peeledSources_succ_iff.mp hu v hvu⟩
  | tail _ hwu ih =>
    rintro (_ | m) hu; · simp at hu
    obtain ⟨j, hj, hv⟩ := ih (mem_peeledSources_succ_iff.mp hu _ hwu)
    exact ⟨j, hj.trans (Nat.lt_succ_self m), hv⟩

theorem not_transGen_self_of_isIterativelyUnreferenced {D : Digraph V} {v₀ : V}
    (hv₀ : IsIterativelyUnreferenced D v₀) : ¬ TransGen D.Adj v₀ v₀ := by
  intro hcyc; obtain ⟨k, hk⟩ := isIterativelyUnreferenced_iff.mp hv₀
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨j, hjk, hj⟩ := exists_lt_mem_peeledSources_of_transGen hcyc hk; exact ih j hjk hj
theorem isAcyclic_iff_forall_isIterativelyUnreferenced [Finite V] {D : Digraph V} :
    D.IsAcyclic ↔ ∀ v : V, IsIterativelyUnreferenced D v := by
  have := Fintype.ofFinite V
  refine ⟨fun hD v ↦ ?_, fun hall ↦ Digraph.isAcyclic_iff.mpr fun v ↦
    not_transGen_self_of_isIterativelyUnreferenced (hall v)⟩
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  suffices ∀ n : ℕ, ∀ w : V, (σ w).val = n → w ∈ peeledSources D (n + 1) from
    isIterativelyUnreferenced_iff.mpr ⟨(σ v).val + 1, this (σ v).val v rfl⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro w rfl; rw [mem_peeledSources_succ_iff]; intro u huw
    exact peeledSources_mono D (Nat.succ_le_of_lt (hσ huw)) (ih (σ u).val (hσ huw) u rfl)
theorem isAcyclic_iff_forall_isIterativelyDangling [Finite V] {D : Digraph V} :
    D.IsAcyclic ↔ ∀ v : V, IsIterativelyDangling D v := by
  rw [← Digraph.isAcyclic_reverse_iff, isAcyclic_iff_forall_isIterativelyUnreferenced]
  simp [isIterativelyDangling_iff, isIterativelyUnreferenced_iff,
    peeledSinks_eq_peeledSources_reverse]
end VertexPeeling

/-! ### 3. Teleportation matrix, Google matrix, and PageRank stationary characterization -/

section GoogleMatrixAndPageRank

/-- Uniform probability distribution `v ↦ (Fintype.card V)⁻¹` on a finite vertex type `V`. -/
noncomputable def uniformDist (V : Type*) [Fintype V] : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
theorem uniformDist_def (V : Type*) [Fintype V] :
    uniformDist V = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem uniformDist_apply (V : Type*) [Fintype V] (v : V) :
    uniformDist V v = (Fintype.card V : ℝ)⁻¹ := by rfl
theorem uniformDist_eq_inv_card_smul_one (V : Type*) [Fintype V] :
    uniformDist V = (Fintype.card V : ℝ)⁻¹ • (1 : V → ℝ) := by ext; simp

variable {V : Type*} [Fintype V]

theorem uniformDist_pos [Nonempty V] (v : V) : 0 < uniformDist V v := by
  rw [uniformDist_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
theorem isProbVec_uniformDist [Nonempty V] : Matrix.IsProbVec (uniformDist V) := by
  rw [Matrix.isProbVec_iff]; refine ⟨fun v ↦ (uniformDist_pos v).le, ?_⟩
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Dangling-completed transition matrix `P' = P + p dᵀ`. -/
noncomputable def danglingTransMatrix (D : Digraph V) (p : V → ℝ) : Matrix V V ℝ :=
  probTransMatrix D + Matrix.vecMulVec p (danglingIndicator D)
theorem danglingTransMatrix_def (D : Digraph V) (p : V → ℝ) :
    danglingTransMatrix D p =
      probTransMatrix D + Matrix.vecMulVec p (danglingIndicator D) := by rfl
@[simp, grind =] theorem danglingTransMatrix_apply (D : Digraph V) (p : V → ℝ) (i j : V) :
    danglingTransMatrix D p i j = probTransMatrix D i j + p i * danglingIndicator D j := by
  rw [danglingTransMatrix_def, Matrix.add_apply, Matrix.vecMulVec_apply]
theorem danglingTransMatrix_col_of_isSink {D : Digraph V} {p : V → ℝ} {j : V} (hj : D.IsSink j)
    (i : V) : danglingTransMatrix D p i j = p i := by
  rw [danglingTransMatrix_apply, probTransMatrix_col_of_isSink hj,
    danglingIndicator_of_isSink hj, mul_one, zero_add]
theorem danglingTransMatrix_mulVec (D : Digraph V) (p x : V → ℝ) :
    danglingTransMatrix D p *ᵥ x = probTransMatrix D *ᵥ x + (danglingIndicator D ⬝ᵥ x) • p := by
  ext i; rw [danglingTransMatrix_def, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (p i)]
theorem danglingTransMatrix_mem_colStochastic [DecidableEq V] (D : Digraph V) {p : V → ℝ}
    (hp : Matrix.IsProbVec p) : danglingTransMatrix D p ∈ Matrix.colStochastic ℝ V := by
  rw [Matrix.mem_colStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [danglingTransMatrix_apply]
    exact add_nonneg (probTransMatrix_nonneg D i j)
      (mul_nonneg (hp.nonneg i) (danglingIndicator_nonneg D j))
  · simp only [danglingTransMatrix_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
      hp.sum_eq_one, one_mul, colSum_probTransMatrix_add_danglingIndicator]

/-- Google matrix `P'' = c • P' + (1 - c) • p 1ᵀ`. -/
noncomputable def googleMatrix (D : Digraph V) (c : ℝ) (p : V → ℝ) : Matrix V V ℝ :=
  c • danglingTransMatrix D p + (1 - c) • Matrix.vecMulVec p 1
theorem googleMatrix_def (D : Digraph V) (c : ℝ) (p : V → ℝ) :
    googleMatrix D c p = c • danglingTransMatrix D p + (1 - c) • Matrix.vecMulVec p 1 := by rfl
@[simp, grind =] theorem googleMatrix_apply (D : Digraph V) (c : ℝ) (p : V → ℝ) (i j : V) :
    googleMatrix D c p i j = c * danglingTransMatrix D p i j + (1 - c) * p i := by
  simp [googleMatrix_def]
theorem googleMatrix_eq_dampedGoogleMatrix (D : Digraph V) (c : ℝ) (p : V → ℝ) :
    googleMatrix D c p = Matrix.dampedGoogleMatrix c p (probTransMatrix D) := by
  ext i j; rw [googleMatrix_apply, danglingTransMatrix_apply, Matrix.dampedGoogleMatrix_apply]
  have hsub : ∑ k : V, probTransMatrix D k j = 1 - danglingIndicator D j := by
    linarith [colSum_probTransMatrix_add_danglingIndicator D j]
  rw [hsub]; ring
theorem googleMatrix_mem_colStochastic [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    googleMatrix D c p ∈ Matrix.colStochastic ℝ V := by
  rw [googleMatrix_eq_dampedGoogleMatrix]
  exact Matrix.dampedGoogleMatrix_mem_colStochastic (probTransMatrix_isColSubstochastic D)
    hc0 hc1 hp.nonneg hp.sum_eq_one
theorem googleMatrix_mulVec (D : Digraph V) (c : ℝ) (p x : V → ℝ) :
    googleMatrix D c p *ᵥ x =
      c • (danglingTransMatrix D p *ᵥ x) + ((1 - c) * ∑ j : V, x j) • p := by
  ext i; rw [googleMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.add_apply]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring
theorem googleMatrix_mulVec_of_sum_eq_one (D : Digraph V) (c : ℝ) (p : V → ℝ) {x : V → ℝ}
    (hx : ∑ j : V, x j = 1) :
    googleMatrix D c p *ᵥ x = c • (danglingTransMatrix D p *ᵥ x) + (1 - c) • p := by
  rw [googleMatrix_mulVec, hx, mul_one]

/-- Personalized PageRank stationary characterization `π = P'' *ᵥ π` with `IsProbVec π`. -/
def IsPersonalizedPageRank (D : Digraph V) (c : ℝ) (p π : V → ℝ) : Prop :=
  π = googleMatrix D c p *ᵥ π ∧ Matrix.IsProbVec π
theorem isPersonalizedPageRank_def (D : Digraph V) (c : ℝ) (p π : V → ℝ) :
    IsPersonalizedPageRank D c p π ↔ π = googleMatrix D c p *ᵥ π ∧ Matrix.IsProbVec π := by rfl
@[simp, grind =] theorem isPersonalizedPageRank_iff {D : Digraph V} {c : ℝ} {p π : V → ℝ} :
    IsPersonalizedPageRank D c p π ↔ π = googleMatrix D c p *ᵥ π ∧ Matrix.IsProbVec π := by rfl

/-- Strict-positivity PageRank equation `π = P'' *ᵥ π`, `∀ i, 0 < π i`, and `∑ i, π i = 1`. -/
def IsPageRankEq (D : Digraph V) (c : ℝ) (p π : V → ℝ) : Prop :=
  π = googleMatrix D c p *ᵥ π ∧ (∀ i : V, 0 < π i) ∧ ∑ i : V, π i = 1
theorem isPageRankEq_def (D : Digraph V) (c : ℝ) (p π : V → ℝ) :
    IsPageRankEq D c p π ↔
      π = googleMatrix D c p *ᵥ π ∧ (∀ i : V, 0 < π i) ∧ ∑ i : V, π i = 1 := by rfl
@[simp, grind =] theorem isPageRankEq_iff {D : Digraph V} {c : ℝ} {p π : V → ℝ} :
    IsPageRankEq D c p π ↔
      π = googleMatrix D c p *ᵥ π ∧ (∀ i : V, 0 < π i) ∧ ∑ i : V, π i = 1 := by rfl
theorem IsPageRankEq.isPersonalizedPageRank {D : Digraph V} {c : ℝ} {p π : V → ℝ}
    (hπ : IsPageRankEq D c p π) : IsPersonalizedPageRank D c p π := by
  rw [isPageRankEq_iff] at hπ
  exact isPersonalizedPageRank_iff.mpr
    ⟨hπ.1, Matrix.isProbVec_iff.mpr ⟨fun i ↦ (hπ.2.1 i).le, hπ.2.2⟩⟩
theorem isPersonalizedPageRank_iff_isDampedPageRankEigen (D : Digraph V) (c : ℝ) (p π : V → ℝ) :
    IsPersonalizedPageRank D c p π ↔
      Matrix.IsDampedPageRankEigen c p (probTransMatrix D) π := by
  rw [isPersonalizedPageRank_iff, Matrix.isDampedPageRankEigen_iff, Matrix.isProbVec_iff,
    googleMatrix_eq_dampedGoogleMatrix]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1.symm⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1.symm, h2, h3⟩⟩
theorem isPersonalizedPageRank_iff_isDampedStationary (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (π : V → ℝ) :
    IsPersonalizedPageRank D c p π ↔
      Matrix.IsDampedStationary (1 - c) p (danglingTransMatrix D p) π := by
  classical
  have hP' := danglingTransMatrix_mem_colStochastic D hp
  refine ⟨fun h ↦ ?_, fun hstat ↦ ?_⟩
  · obtain ⟨heq, hprob⟩ := isPersonalizedPageRank_iff.mp h
    rw [Matrix.isDampedStationary_iff, sub_sub_cancel, add_comm]
    rwa [googleMatrix_mulVec_of_sum_eq_one D c p hprob.sum_eq_one] at heq
  · have hπ := (Matrix.isDampedStationary_iff_eq_dampedStationaryDist (sub_pos.mpr hc1)
      (sub_le_self 1 hc0) hP' p π).mp hstat
    have hprob := hπ ▸ Matrix.isProbVec_dampedStationaryDist (sub_pos.mpr hc1)
      (sub_le_self 1 hc0) hP' hp
    refine isPersonalizedPageRank_iff.mpr ⟨?_, hprob⟩
    rw [googleMatrix_mulVec_of_sum_eq_one D c p hprob.sum_eq_one, add_comm]
    simpa only [sub_sub_cancel] using Matrix.isDampedStationary_iff.mp hstat

/-- The unique Personalized PageRank / PageRank vector for `(D, c, p)`. -/
noncomputable def pageRankVec [DecidableEq V] (D : Digraph V) (c : ℝ) (p : V → ℝ) : V → ℝ :=
  Matrix.dampedStationaryDist (1 - c) p (danglingTransMatrix D p)
theorem pageRankVec_def [DecidableEq V] (D : Digraph V) (c : ℝ) (p : V → ℝ) :
    pageRankVec D c p = Matrix.dampedStationaryDist (1 - c) p (danglingTransMatrix D p) := by rfl
theorem pageRankVec_eq_one_sub_smul_resolvent [DecidableEq V] (D : Digraph V) (c : ℝ)
    (p : V → ℝ) : pageRankVec D c p =
      (1 - c) • (((1 : Matrix V V ℝ) - c • danglingTransMatrix D p)⁻¹ *ᵥ p) := by
  rw [pageRankVec_def, Matrix.dampedStationaryDist_def, sub_sub_cancel]
theorem isProbVec_pageRankVec [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    Matrix.IsProbVec (pageRankVec D c p) := by
  rw [pageRankVec_def]; exact Matrix.isProbVec_dampedStationaryDist (sub_pos.mpr hc1)
    (sub_le_self 1 hc0) (danglingTransMatrix_mem_colStochastic D hp) hp
theorem isPersonalizedPageRank_iff_eq_pageRankVec [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (π : V → ℝ) :
    IsPersonalizedPageRank D c p π ↔ π = pageRankVec D c p := by
  rw [isPersonalizedPageRank_iff_isDampedStationary D hc0 hc1 hp, pageRankVec_def]
  exact Matrix.isDampedStationary_iff_eq_dampedStationaryDist (sub_pos.mpr hc1)
    (sub_le_self 1 hc0) (danglingTransMatrix_mem_colStochastic D hp) p π
theorem isPersonalizedPageRank_pageRankVec [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    IsPersonalizedPageRank D c p (pageRankVec D c p) :=
  (isPersonalizedPageRank_iff_eq_pageRankVec D hc0 hc1 hp _).mpr rfl
theorem pageRankVec_eq_smul_mulVec_add [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankVec D c p = c • (danglingTransMatrix D p *ᵥ pageRankVec D c p) + (1 - c) • p := by
  have hstat := (isPersonalizedPageRank_iff_isDampedStationary D hc0 hc1 hp
    (pageRankVec D c p)).mp (isPersonalizedPageRank_pageRankVec D hc0 hc1 hp)
  rwa [Matrix.isDampedStationary_iff, sub_sub_cancel, add_comm] at hstat
theorem existsUnique_isPersonalizedPageRank (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    ∃! π : V → ℝ, IsPersonalizedPageRank D c p π := by classical
  exact ⟨pageRankVec D c p, isPersonalizedPageRank_pageRankVec D hc0 hc1 hp,
    fun π hπ ↦ (isPersonalizedPageRank_iff_eq_pageRankVec D hc0 hc1 hp π).mp hπ⟩
theorem one_sub_mul_le_pageRankVec [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (i : V) :
    (1 - c) * p i ≤ pageRankVec D c p i := by
  have hfix := congr_fun (pageRankVec_eq_smul_mulVec_add D hc0 hc1 hp) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfix
  linarith [mul_nonneg hc0 (Matrix.nonneg_mulVec_of_mem_colStochastic
    (danglingTransMatrix_mem_colStochastic D hp) (isProbVec_pageRankVec D hc0 hc1 hp).nonneg i)]
theorem pageRankVec_pos_of_pos [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p)
    (hp_pos : ∀ i : V, 0 < p i) (i : V) : 0 < pageRankVec D c p i :=
  (mul_pos (sub_pos.mpr hc1) (hp_pos i)).trans_le (one_sub_mul_le_pageRankVec D hc0 hc1 hp i)
theorem isPageRankEq_iff_eq_pageRankVec_of_pos [DecidableEq V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p)
    (hp_pos : ∀ i : V, 0 < p i) (π : V → ℝ) :
    IsPageRankEq D c p π ↔ π = pageRankVec D c p := by
  refine ⟨fun h ↦ (isPersonalizedPageRank_iff_eq_pageRankVec D hc0 hc1 hp π).mp
    h.isPersonalizedPageRank, fun h ↦ ?_⟩
  rw [h]; obtain ⟨heq, hprob⟩ := isPersonalizedPageRank_iff.mp
    (isPersonalizedPageRank_pageRankVec D hc0 hc1 hp)
  exact isPageRankEq_iff.mpr ⟨heq, pageRankVec_pos_of_pos D hc0 hc1 hp hp_pos, hprob.sum_eq_one⟩
theorem existsUnique_isPageRankEq_of_pos (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p)
    (hp_pos : ∀ i : V, 0 < p i) : ∃! π : V → ℝ, IsPageRankEq D c p π := by classical
  exact ⟨pageRankVec D c p,
    (isPageRankEq_iff_eq_pageRankVec_of_pos D hc0 hc1 hp hp_pos _).mpr rfl,
    fun π hπ ↦ (isPageRankEq_iff_eq_pageRankVec_of_pos D hc0 hc1 hp hp_pos π).mp hπ⟩
theorem pageRankVec_uniformDist_pos [DecidableEq V] [Nonempty V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (i : V) : 0 < pageRankVec D c (uniformDist V) i :=
  pageRankVec_pos_of_pos D hc0 hc1 isProbVec_uniformDist uniformDist_pos i
theorem isPageRankEq_pageRankVec_uniformDist [DecidableEq V] [Nonempty V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsPageRankEq D c (uniformDist V) (pageRankVec D c (uniformDist V)) :=
  (isPageRankEq_iff_eq_pageRankVec_of_pos D hc0 hc1 isProbVec_uniformDist uniformDist_pos _).mpr
    rfl
theorem existsUnique_isPageRankEq_uniformDist [Nonempty V] (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) : ∃! π : V → ℝ, IsPageRankEq D c (uniformDist V) π :=
  existsUnique_isPageRankEq_of_pos D hc0 hc1 isProbVec_uniformDist uniformDist_pos
end GoogleMatrixAndPageRank

/-! ### 4. Dangling-free Forward Push reduction and scale invariance -/

section DanglingFreeReduction
variable {V : Type*} [Fintype V]

theorem perronRoot_smul_danglingTransMatrix_lt_one (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    Matrix.perronRoot (c • danglingTransMatrix D p) < 1 := by classical
  exact Matrix.perronRoot_lt_one_of_mem_colStochastic_smul
    (danglingTransMatrix_mem_colStochastic D hp) hc0 hc1
theorem perronRoot_smul_probTransMatrix_lt_one (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) : Matrix.perronRoot (c • probTransMatrix D) < 1 :=
  Matrix.perronRoot_smul_lt_one_of_isColSubstochastic (probTransMatrix_isColSubstochastic D)
    hc0 hc1

variable [DecidableEq V]

theorem one_sub_smul_danglingTransMatrix_mulVec_pageRankVec (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    ((1 : Matrix V V ℝ) - c • danglingTransMatrix D p) *ᵥ pageRankVec D c p = (1 - c) • p := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  exact sub_eq_of_eq_add ((pageRankVec_eq_smul_mulVec_add D hc0 hc1 hp).trans (add_comm _ _))
theorem one_sub_smul_danglingTransMatrix_mulVec_eq_iff (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (π : V → ℝ) :
    ((1 : Matrix V V ℝ) - c • danglingTransMatrix D p) *ᵥ π = (1 - c) • p ↔
      π = pageRankVec D c p := by
  have hsub :=
    Matrix.IsColSubstochastic.of_mem_colStochastic (danglingTransMatrix_mem_colStochastic D hp)
  rw [Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hsub hc0 hc1,
    Matrix.mulVec_smul, ← pageRankVec_eq_one_sub_smul_resolvent]
theorem inv_one_sub_smul_danglingTransMatrix_eq_tsum (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    ((1 : Matrix V V ℝ) - c • danglingTransMatrix D p)⁻¹ =
      ∑' r : ℕ, (c • danglingTransMatrix D p) ^ r :=
  Matrix.inv_one_sub_smul_eq_tsum_of_isColSubstochastic
    (Matrix.IsColSubstochastic.of_mem_colStochastic (danglingTransMatrix_mem_colStochastic D hp))
    hc0 hc1
theorem hasSum_pageRankVec_danglingTransMatrix (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    HasSum (fun r : ℕ ↦ (1 - c) • ((c • danglingTransMatrix D p) ^ r *ᵥ p))
      (pageRankVec D c p) := by
  rw [pageRankVec_eq_one_sub_smul_resolvent]
  exact (Matrix.hasSum_pow_smul_inv_one_sub_smul_mulVec
    (Matrix.IsColSubstochastic.of_mem_colStochastic (danglingTransMatrix_mem_colStochastic D hp))
    hc0 hc1 p).const_smul (1 - c)
theorem pageRankVec_eq_one_sub_smul_tsum_danglingTransMatrix (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankVec D c p = (1 - c) • ∑' r : ℕ, (c • danglingTransMatrix D p) ^ r *ᵥ p := by
  rw [pageRankVec_eq_one_sub_smul_resolvent,
    Matrix.inv_one_sub_smul_mulVec_eq_tsum_of_isColSubstochastic
      (Matrix.IsColSubstochastic.of_mem_colStochastic
        (danglingTransMatrix_mem_colStochastic D hp)) hc0 hc1 p]
theorem one_sub_smul_danglingTransMatrix_mulVec (D : Digraph V) (c : ℝ) (p x : V → ℝ) :
    ((1 : Matrix V V ℝ) - c • danglingTransMatrix D p) *ᵥ x =
      ((1 : Matrix V V ℝ) - c • probTransMatrix D) *ᵥ x -
        (c * (danglingIndicator D ⬝ᵥ x)) • p := by
  ext i; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    danglingTransMatrix_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem one_sub_smul_probTransMatrix_mulVec_pageRankVec (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    ((1 : Matrix V V ℝ) - c • probTransMatrix D) *ᵥ pageRankVec D c p =
      (c * (danglingIndicator D ⬝ᵥ pageRankVec D c p) + 1 - c) • p := by
  have h := one_sub_smul_danglingTransMatrix_mulVec_pageRankVec D hc0 hc1 hp
  rw [one_sub_smul_danglingTransMatrix_mulVec] at h; ext i; have hi := congr_fun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
theorem isUnit_one_sub_smul_probTransMatrix (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) : IsUnit ((1 : Matrix V V ℝ) - c • probTransMatrix D) :=
  Matrix.isUnit_one_sub_smul_of_isColSubstochastic (probTransMatrix_isColSubstochastic D) hc0 hc1
theorem inv_one_sub_smul_probTransMatrix_eq_tsum (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ = ∑' r : ℕ, (c • probTransMatrix D) ^ r :=
  Matrix.inv_one_sub_smul_eq_tsum_of_isColSubstochastic (probTransMatrix_isColSubstochastic D)
    hc0 hc1
theorem hasSum_pow_smul_probTransMatrix_mulVec (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (v : V → ℝ) :
    HasSum (fun r : ℕ ↦ (c • probTransMatrix D) ^ r *ᵥ v)
      (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v) :=
  Matrix.hasSum_pow_smul_inv_one_sub_smul_mulVec (probTransMatrix_isColSubstochastic D) hc0 hc1 v
theorem le_inv_one_sub_smul_probTransMatrix_mulVec (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {v : V → ℝ} (hv : ∀ i : V, 0 ≤ v i) (i : V) :
    v i ≤ (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v) i := by
  let y : V → ℝ := ((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v
  have hP := probTransMatrix_isColSubstochastic D
  have hy := (Matrix.one_sub_smul_mulVec_eq_iff_of_isColSubstochastic hP hc0 hc1 y v).mpr rfl
  have hi := congr_fun hy i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hi
  linarith [mul_nonneg hc0 (hP.mulVec_nonneg
    (Matrix.inv_one_sub_smul_mulVec_nonneg_of_isColSubstochastic hP hc0 hc1 hv) i)]
theorem sum_inv_one_sub_smul_probTransMatrix_mulVec_pos (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {v : V → ℝ} (hv_nn : ∀ i : V, 0 ≤ v i)
    (hv_pos : 0 < ∑ i : V, v i) :
    0 < ∑ i : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v) i :=
  hv_pos.trans_le <| Finset.sum_le_sum fun i _ ↦
    le_inv_one_sub_smul_probTransMatrix_mulVec D hc0 hc1 hv_nn i

/-- Normalization scalar `γ = c * (d ⬝ᵥ π) + 1 - c`. -/
noncomputable def pageRankNormFactor (D : Digraph V) (c : ℝ) (p : V → ℝ) : ℝ :=
  c * (danglingIndicator D ⬝ᵥ pageRankVec D c p) + 1 - c
theorem pageRankNormFactor_def (D : Digraph V) (c : ℝ) (p : V → ℝ) :
    pageRankNormFactor D c p = c * (danglingIndicator D ⬝ᵥ pageRankVec D c p) + 1 - c := by rfl
theorem pageRankVec_eq_normFactor_smul_resolvent (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankVec D c p =
      pageRankNormFactor D c p • (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p) := by
  have hsys := one_sub_smul_probTransMatrix_mulVec_pageRankVec D hc0 hc1 hp
  rw [← pageRankNormFactor_def] at hsys
  simpa only [Matrix.mulVec_smul] using
    Matrix.eq_inv_one_sub_smul_mulVec_of_isColSubstochastic (probTransMatrix_isColSubstochastic D)
      hc0 hc1 hsys
theorem pageRankNormFactor_mul_dotProduct_eq_one (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankNormFactor D c p *
      ((1 : V → ℝ) ⬝ᵥ (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p)) = 1 := by
  have hprob := (isProbVec_pageRankVec D hc0 hc1 hp).sum_eq_one
  rw [pageRankVec_eq_normFactor_smul_resolvent D hc0 hc1 hp] at hprob
  simpa [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hprob
theorem pageRankNormFactor_eq_inv_dotProduct (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankNormFactor D c p =
      ((1 : V → ℝ) ⬝ᵥ (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p))⁻¹ :=
  eq_inv_of_mul_eq_one_left (pageRankNormFactor_mul_dotProduct_eq_one D hc0 hc1 hp)
theorem pageRankNormFactor_eq_inv_sum (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankNormFactor D c p =
      (∑ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p) j)⁻¹ := by
  simpa [dotProduct] using pageRankNormFactor_eq_inv_dotProduct D hc0 hc1 hp
theorem pageRankVec_eq_inv_sum_smul_resolvent (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) :
    pageRankVec D c p =
      (∑ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p) j)⁻¹ •
        (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p) := by
  have heig := (isPersonalizedPageRank_iff_isDampedPageRankEigen D c p
    (pageRankVec D c p)).mp (isPersonalizedPageRank_pageRankVec D hc0 hc1 hp)
  exact (Matrix.isDampedPageRankEigen_iff_eq_normalized_resolvent
    (probTransMatrix_isColSubstochastic D) hc0 hc1 hp.nonneg hp.sum_eq_one _).mp heig
theorem pageRankVec_apply_eq_div_resolvent (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (i : V) :
    pageRankVec D c p i =
      (Pi.single i (1 : ℝ) ⬝ᵥ (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p)) /
        ((1 : V → ℝ) ⬝ᵥ (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p)) := by
  rw [pageRankVec_eq_inv_sum_smul_resolvent D hc0 hc1 hp, Pi.smul_apply, smul_eq_mul,
    single_dotProduct, one_mul, inv_mul_eq_div]; simp [dotProduct]
theorem pageRankVec_apply_eq_dotProduct_tsum_div (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (i : V) :
    pageRankVec D c p i =
      (Pi.single i (1 : ℝ) ⬝ᵥ ∑' r : ℕ, (c • probTransMatrix D) ^ r *ᵥ p) /
        ((1 : V → ℝ) ⬝ᵥ ∑' r : ℕ, (c • probTransMatrix D) ^ r *ᵥ p) := by
  rw [pageRankVec_apply_eq_div_resolvent D hc0 hc1 hp i,
    Matrix.inv_one_sub_smul_mulVec_eq_tsum_of_isColSubstochastic
      (probTransMatrix_isColSubstochastic D) hc0 hc1 p]
theorem pageRankVec_apply_eq_tsum_div_sum_tsum (D : Digraph V) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {p : V → ℝ} (hp : Matrix.IsProbVec p) (i : V) :
    pageRankVec D c p i =
      (∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ p) i) /
        ∑ j : V, ∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ p) j := by
  have htsum : ∀ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ p) j =
      ∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ p) j := fun j ↦
    (Pi.hasSum.mp (hasSum_pow_smul_probTransMatrix_mulVec D hc0 hc1 p) j).tsum_eq.symm
  rw [pageRankVec_eq_inv_sum_smul_resolvent D hc0 hc1 hp, Pi.smul_apply, smul_eq_mul,
    inv_mul_eq_div, htsum i]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ htsum j
theorem normalized_resolvent_smul_invariant (D : Digraph V) (c : ℝ) {α : ℝ} (hα : α ≠ 0)
    (v : V → ℝ) :
    (∑ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (α • v)) j)⁻¹ •
        (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (α • v)) =
      (∑ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v) j)⁻¹ •
        (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ v) := by
  ext i; simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hα]
theorem pageRankVec_uniformDist_eq_inv_sum_smul_resolvent_one [Nonempty V] (D : Digraph V)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    pageRankVec D c (uniformDist V) =
      (∑ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (1 : V → ℝ)) j)⁻¹ •
        (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (1 : V → ℝ)) := by
  have hcard : ((Fintype.card V : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [pageRankVec_eq_inv_sum_smul_resolvent D hc0 hc1 isProbVec_uniformDist,
    uniformDist_eq_inv_card_smul_one, normalized_resolvent_smul_invariant D c hcard]
theorem pageRankVec_uniformDist_apply_eq_tsum_one_div [Nonempty V] (D : Digraph V)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (i : V) :
    pageRankVec D c (uniformDist V) i =
      (∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ (1 : V → ℝ)) i) /
        ∑ j : V, ∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ (1 : V → ℝ)) j := by
  have htsum : ∀ j : V, (((1 : Matrix V V ℝ) - c • probTransMatrix D)⁻¹ *ᵥ (1 : V → ℝ)) j =
      ∑' r : ℕ, ((c • probTransMatrix D) ^ r *ᵥ (1 : V → ℝ)) j := fun j ↦
    (Pi.hasSum.mp (hasSum_pow_smul_probTransMatrix_mulVec D hc0 hc1 1) j).tsum_eq.symm
  rw [pageRankVec_uniformDist_eq_inv_sum_smul_resolvent_one D hc0 hc1, Pi.smul_apply,
    smul_eq_mul, inv_mul_eq_div, htsum i]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ htsum j
end DanglingFreeReduction

/-! ### 5. Concrete non-degenerate `Fin 3` digraph witness -/

section Witness

/-- Directed 3-vertex path `0 → 1 → 2` with unreferenced `0`, weak-unreferenced/weak-dangling `1`,
and dangling `2`. -/
def finThreeWitnessDigraph : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
theorem finThreeWitnessDigraph_def :
    finThreeWitnessDigraph = ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := by rfl
@[simp, grind =] theorem finThreeWitnessDigraph_adj (u v : Fin 3) :
    finThreeWitnessDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl

/-- Decidable adjacency instance for `finThreeWitnessDigraph`. -/
instance instDecidableRelFinThreeWitnessDigraph : DecidableRel finThreeWitnessDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

theorem finThreeWitnessDigraph_properties :
    finThreeWitnessDigraph.IsLoopless ∧ finThreeWitnessDigraph.IsAcyclic ∧
      IsUnreferencedVertex finThreeWitnessDigraph 0 ∧
      ¬ IsDanglingVertex finThreeWitnessDigraph 0 ∧
      IsWeakUnreferencedVertex finThreeWitnessDigraph 1 ∧
      IsWeakDanglingVertex finThreeWitnessDigraph 1 ∧
      IsDanglingVertex finThreeWitnessDigraph 2 ∧
      ¬ IsUnreferencedVertex finThreeWitnessDigraph 2 ∧
      (probTransMatrix finThreeWitnessDigraph).IsStrictlyColSubstochastic ∧
      pageRankVec finThreeWitnessDigraph (1 / 2) (uniformDist (Fin 3)) =
        ![(4 / 17 : ℝ), 6 / 17, 7 / 17] ∧
      IsPageRankEq finThreeWitnessDigraph (1 / 2) (uniformDist (Fin 3))
        ![(4 / 17 : ℝ), 6 / 17, 7 / 17] := by
  let G := finThreeWitnessDigraph
  have hloop : G.IsLoopless := G.isLoopless_iff.mpr fun v ↦ by fin_cases v <;> decide
  have hacyc : G.IsAcyclic := G.isAcyclic_iff_exists_equiv_fin.mpr
    ⟨Equiv.refl (Fin 3), fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hu0 : IsUnreferencedVertex G 0 :=
    isUnreferencedVertex_iff.mpr <| G.isSource_iff.mpr fun u ↦ by fin_cases u <;> decide
  have hnd0 : ¬ G.IsSink 0 := mt G.isSink_iff.mp (by push Not; exact ⟨1, by decide⟩)
  have hnu1 : ¬ IsUnreferencedVertex G 1 :=
    mt (isUnreferencedVertex_iff.trans G.isSource_iff).mp (by push Not; exact ⟨0, by decide⟩)
  have hnd1 : ¬ G.IsSink 1 := mt G.isSink_iff.mp (by push Not; exact ⟨2, by decide⟩)
  have hd2 : G.IsSink 2 := G.isSink_iff.mpr fun w ↦ by fin_cases w <;> decide
  have hnu2 : ¬ IsUnreferencedVertex G 2 :=
    mt (isUnreferencedVertex_iff.trans G.isSource_iff).mp (by push Not; exact ⟨1, by decide⟩)
  have hdeg : ∀ v : Fin 3, G.outDegree v = ![1, 1, 0] v := fun v ↦ by
    fin_cases v <;> rw [G.outDegree_eq_card_filter] <;> decide
  have hP : probTransMatrix G = Matrix.of ![![(0 : ℝ), 0, 0], ![1, 0, 0], ![0, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [probTransMatrix_apply, hdeg, graphAdjMatrix_apply, G]
  have heq1 : IsPageRankEq G (1 / 2) (uniformDist (Fin 3)) ![(4 / 17 : ℝ), 6 / 17, 7 / 17] := by
    rw [isPageRankEq_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
    ext i; simp only [Matrix.mulVec, dotProduct, googleMatrix_apply, danglingTransMatrix_apply,
      uniformDist_apply, Fintype.card_fin, hP, Fin.sum_univ_three, Fin.isValue,
      danglingIndicator_of_not_isSink hnd0, danglingIndicator_of_not_isSink hnd1,
      danglingIndicator_of_isSink hd2]; fin_cases i <;> norm_num
  have hvec : pageRankVec G (1 / 2) (uniformDist (Fin 3)) = ![(4 / 17 : ℝ), 6 / 17, 7 / 17] :=
    ((isPageRankEq_iff_eq_pageRankVec_of_pos G (by norm_num) (by norm_num)
      isProbVec_uniformDist uniformDist_pos _).mp heq1).symm
  exact ⟨hloop, hacyc, hu0, mt isDanglingVertex_iff.mp hnd0,
    isWeakUnreferencedVertex_iff.mpr ⟨isAcyclic_iff_forall_isIterativelyUnreferenced.mp hacyc 1,
      hnu1⟩,
    isWeakDanglingVertex_iff.mpr ⟨isAcyclic_iff_forall_isIterativelyDangling.mp hacyc 1,
      mt isDanglingVertex_iff.mp hnd1⟩,
    isDanglingVertex_iff.mpr hd2, hnu2,
    probTransMatrix_isStrictlyColSubstochastic_iff.mpr ⟨2, hd2⟩, hvec, heq1⟩
end Witness

end Papers.arxiv_2302_03245
