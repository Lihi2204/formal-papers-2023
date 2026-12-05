module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LocalComponentAsymptotics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Strictly Local Centrality Measures and PageRank Approximations

Centrality measures, PageRank power-iteration and finite-radius approximations, strictly local
centrality measures, and canonical lifts to `Graph.RootedMultigraphClass` from Remco van der
Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based vertex removal*
(`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `IsCentralityMeasure`, `rawDegreeCentrality`, `IsDegreeRankOrder`, `degreeRankCentrality`:
  vertex centrality measures and tie-broken normalized degree-rank centrality.
- `walkTransitionMatrix`, `pageRankVec`, `graphNormalizedPageRank`, `finiteRadiusPageRankRaw`,
  `graphNormalizedFiniteRadiusPageRank`: PageRank fixed-point existence and uniqueness, matrix
  resolvent, power-iteration series, and finite-radius truncations.
- `StrictlyLocalCentrality`, `constStrictlyLocalCentrality`, `degreeStrictlyLocalCentrality`,
  `finiteRadiusPageRankCentrality`, `StrictlyLocalCentrality.evalClass`: strictly local centrality
  functionals and canonical lifts to `Graph.RootedMultigraphClass`.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): lines 35--48 (centrality and
  degree centrality), `\label{page rank equation}`, `\label{page rank solution}`,
  `\label{power-iteration-PageRank}`, `\label{finite radius pagerank}` (lines 53--96), and
  lines 104--111 (strictly local centrality).
-/

public section

namespace Papers.arxiv_2303_16596

universe u v

open Filter Graph MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### Centrality Measures and Degree Centrality -/

/-- A vertex centrality measure on an undirected multigraph `G` is a real-valued function assigning
a nonnegative score to every vertex of `G`. -/
def IsCentralityMeasure {α : Type*} {β : Type*} (G : Graph α β) (R : α → ℝ) : Prop :=
  ∀ v ∈ V(G), 0 ≤ R v

theorem isCentralityMeasure_def {α : Type*} {β : Type*} (G : Graph α β) (R : α → ℝ) :
    IsCentralityMeasure G R ↔ ∀ v ∈ V(G), 0 ≤ R v := by rfl

@[simp]
theorem isCentralityMeasure_iff {α : Type*} {β : Type*} (G : Graph α β) (R : α → ℝ) :
    IsCentralityMeasure G R ↔ ∀ v ∈ V(G), 0 ≤ R v := by rfl

/-- Raw vertex degree viewed as a nonnegative real-valued centrality measure on `G`. -/
noncomputable def rawDegreeCentrality {α : Type*} {β : Type*} (G : Graph α β) (v : α) : ℝ :=
  (G.degree v : ℝ)

theorem rawDegreeCentrality_def {α : Type*} {β : Type*} (G : Graph α β) :
    rawDegreeCentrality G = fun v ↦ (G.degree v : ℝ) := by rfl

@[simp]
theorem rawDegreeCentrality_apply {α : Type*} {β : Type*} (G : Graph α β) (v : α) :
    rawDegreeCentrality G v = (G.degree v : ℝ) := by rfl

theorem isCentralityMeasure_rawDegreeCentrality {α : Type*} {β : Type*} (G : Graph α β) :
    IsCentralityMeasure G (rawDegreeCentrality G) :=
  fun v _ ↦ Nat.cast_nonneg (G.degree v)

/-- A bijection `V(G) ≃ Fin |V(G)|` is a valid tie-breaking degree-rank ordering if vertices of
strictly larger degree receive strictly larger rank. -/
def IsDegreeRankOrder {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    (rank : V(G) ≃ Fin (Fintype.card V(G))) : Prop :=
  ∀ u v : V(G), G.degree u.1 < G.degree v.1 → rank u < rank v

theorem isDegreeRankOrder_def {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    (rank : V(G) ≃ Fin (Fintype.card V(G))) :
    IsDegreeRankOrder G rank ↔
      ∀ u v : V(G), G.degree u.1 < G.degree v.1 → rank u < rank v := by rfl

@[simp]
theorem isDegreeRankOrder_iff {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    (rank : V(G) ≃ Fin (Fintype.card V(G))) :
    IsDegreeRankOrder G rank ↔
      ∀ u v : V(G), G.degree u.1 < G.degree v.1 → rank u < rank v := by rfl

/-- Every finite multigraph admits a tie-breaking degree-rank bijection `V(G) ≃ Fin |V(G)|`. -/
theorem exists_isDegreeRankOrder {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)] :
    ∃ rank : V(G) ≃ Fin (Fintype.card V(G)), IsDegreeRankOrder G rank := by
  let e₀ : Fin (Fintype.card V(G)) ≃ V(G) := (Fintype.equivFin V(G)).symm
  let d : Fin (Fintype.card V(G)) → ℕ := fun i ↦ G.degree (e₀ i).1
  let σ : Equiv.Perm (Fin (Fintype.card V(G))) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let ψ : Fin (Fintype.card V(G)) ≃ V(G) := σ.trans e₀
  refine ⟨ψ.symm, fun u v hdeg ↦ ?_⟩
  by_contra hnot
  have hle : ψ.symm v ≤ ψ.symm u := le_of_not_gt hnot
  have hd_le : d (σ (ψ.symm v)) ≤ d (σ (ψ.symm u)) := hmono hle
  have hu : e₀ (σ (ψ.symm u)) = u := ψ.apply_symm_apply u
  have hv : e₀ (σ (ψ.symm v)) = v := ψ.apply_symm_apply v
  dsimp [d] at hd_le
  rw [hu, hv] at hd_le
  exact not_lt_of_ge hd_le hdeg

/-- Tie-broken normalized degree-rank centrality `((rank v + 1) / |V(G)|)` on a finite multigraph
`G`, extended by `0` outside `V(G)`. -/
noncomputable def degreeRankCentrality {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) (v : α) : ℝ :=
  if hv : v ∈ V(G) then (((rank ⟨v, hv⟩ : ℕ) + 1 : ℝ) / (Fintype.card V(G) : ℝ)) else 0

theorem degreeRankCentrality_def {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) :
    degreeRankCentrality G rank = fun v ↦
      if hv : v ∈ V(G) then (((rank ⟨v, hv⟩ : ℕ) + 1 : ℝ) / (Fintype.card V(G) : ℝ)) else 0 := by
  rfl

@[simp]
theorem degreeRankCentrality_of_mem {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) {v : α}
    (hv : v ∈ V(G)) :
    degreeRankCentrality G rank v =
      (((rank ⟨v, hv⟩ : ℕ) + 1 : ℝ) / (Fintype.card V(G) : ℝ)) := by
  simp [degreeRankCentrality, hv]

@[simp]
theorem degreeRankCentrality_of_notMem {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) {v : α}
    (hv : v ∉ V(G)) :
    degreeRankCentrality G rank v = 0 := by
  simp [degreeRankCentrality, hv]

theorem isCentralityMeasure_degreeRankCentrality {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) :
    IsCentralityMeasure G (degreeRankCentrality G rank) := by
  intro v hv
  rw [degreeRankCentrality_of_mem G rank hv]
  positivity

theorem degreeRankCentrality_le_one {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidablePred (· ∈ V(G))] (rank : V(G) ≃ Fin (Fintype.card V(G))) (v : α) :
    degreeRankCentrality G rank v ≤ 1 := by
  by_cases hv : v ∈ V(G)
  · rw [degreeRankCentrality_of_mem G rank hv]
    have hlt : (rank ⟨v, hv⟩ : ℕ) < Fintype.card V(G) := (rank ⟨v, hv⟩).isLt
    have hpos : (0 : ℝ) < Fintype.card V(G) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlt)
    rw [div_le_one hpos]
    exact_mod_cast Nat.succ_le_of_lt hlt
  · rw [degreeRankCentrality_of_notMem G rank hv]
    exact zero_le_one

theorem degreeRankCentrality_lt_of_degree_lt {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidablePred (· ∈ V(G))] {rank : V(G) ≃ Fin (Fintype.card V(G))}
    (hrank : IsDegreeRankOrder G rank) {u v : V(G)} (hdeg : G.degree u.1 < G.degree v.1) :
    degreeRankCentrality G rank u.1 < degreeRankCentrality G rank v.1 := by
  rw [degreeRankCentrality_of_mem G rank u.2, degreeRankCentrality_of_mem G rank v.2]
  have hlt : (rank u : ℕ) < (rank v : ℕ) := hrank u v hdeg
  have hpos : (0 : ℝ) < Fintype.card V(G) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (rank v).isLt)
  refine div_lt_div_of_pos_right ?_ hpos
  exact_mod_cast Nat.add_lt_add_right hlt 1

/-! ### PageRank Centrality, Power-Iteration, and Finite-Radius PageRank -/

/-- Random-walk transition matrix `P_{u, v} = e_{u, v} / d_u` on `V(G)` (equal to `0` at isolated
vertices by real division by zero). -/
noncomputable def walkTransitionMatrix {α : Type*} {β : Type*} (G : Graph α β) :
    Matrix V(G) V(G) ℝ :=
  Matrix.of fun u v ↦ (G.edgeMultiplicity u.1 v.1 : ℝ) / (G.degree u.1 : ℝ)

theorem walkTransitionMatrix_def {α : Type*} {β : Type*} (G : Graph α β) :
    walkTransitionMatrix G =
      Matrix.of fun u v ↦ (G.edgeMultiplicity u.1 v.1 : ℝ) / (G.degree u.1 : ℝ) := by rfl

@[simp]
theorem walkTransitionMatrix_apply {α : Type*} {β : Type*} (G : Graph α β) (u v : V(G)) :
    walkTransitionMatrix G u v = (G.edgeMultiplicity u.1 v.1 : ℝ) / (G.degree u.1 : ℝ) := by rfl

theorem walkTransitionMatrix_nonneg {α : Type*} {β : Type*} (G : Graph α β) (u v : V(G)) :
    0 ≤ walkTransitionMatrix G u v := by
  rw [walkTransitionMatrix_apply]
  positivity

private theorem incidenceSet_eq_iUnion_linkEdgeSet {α : Type*} {β : Type*} (G : Graph α β)
    (u : V(G)) :
    G.incidenceSet u.1 = ⋃ v : V(G), G.linkEdgeSet u.1 v.1 := by
  ext e
  simp only [mem_incidenceSet, Set.mem_iUnion, mem_linkEdgeSet_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, hy.right_mem⟩, hy⟩, fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩⟩

private theorem ncard_incidenceSet_eq_sum_edgeMultiplicity {α : Type*} {β : Type*}
    (G : Graph α β) [Fintype V(G)] (hloc : G.IsLocallyFinite) (u : V(G)) :
    (G.incidenceSet u.1).ncard = ∑ v : V(G), G.edgeMultiplicity u.1 v.1 := by
  classical
  let f : V(G) → Finset β := fun v ↦ (hloc.finite_linkEdgeSet u.1 v.1).toFinset
  have hunion : (hloc.finite_incidenceSet u.1).toFinset = Finset.univ.biUnion f := by
    ext e
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, f]
    rw [incidenceSet_eq_iUnion_linkEdgeSet G u, Set.mem_iUnion]
  have hdisj : (↑(Finset.univ : Finset V(G)) : Set V(G)).PairwiseDisjoint f := by
    intro v₁ _ v₂ _ hne
    change Disjoint (f v₁) (f v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Set.Finite.mem_toFinset] at he₁ he₂
    exact Set.disjoint_left.mp
      (G.disjoint_linkEdgeSet_of_ne_right u.1 (Subtype.coe_ne_coe.mpr hne)) he₁ he₂
  have hcard : (G.incidenceSet u.1).ncard = (hloc.finite_incidenceSet u.1).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hcard, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [edgeMultiplicity_def, ← Set.ncard_coe_finset (f v), Set.Finite.coe_toFinset]

/-- On any finite locally finite multigraph, vertex degree equals the row sum of edge
multiplicities plus the self-loop multiplicity. -/
theorem degree_eq_sum_edgeMultiplicity_add_diag {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] (hloc : G.IsLocallyFinite) (u : V(G)) :
    G.degree u.1 = (∑ v : V(G), G.edgeMultiplicity u.1 v.1) + G.edgeMultiplicity u.1 u.1 := by
  have hloop : G.loopSet u.1 = G.linkEdgeSet u.1 u.1 := by
    ext e; simp [mem_linkEdgeSet_iff]
  rw [G.degree_eq_ncard_add_ncard (hloc.finite_incidenceSet u.1),
    ncard_incidenceSet_eq_sum_edgeMultiplicity G hloc u, hloop, edgeMultiplicity_def]

/-- On a loopless finite locally finite multigraph, the row sum of `edgeMultiplicity` equals
`G.degree`. -/
theorem sum_edgeMultiplicity_eq_degree {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [G.Loopless] (hloc : G.IsLocallyFinite) (u : V(G)) :
    ∑ v : V(G), G.edgeMultiplicity u.1 v.1 = G.degree u.1 := by
  have h0 : G.edgeMultiplicity u.1 u.1 = 0 := by
    rw [edgeMultiplicity_def]
    have hem : G.linkEdgeSet u.1 u.1 = ∅ := by
      ext e; simp [mem_linkEdgeSet_iff]
    simp [hem]
  linarith [degree_eq_sum_edgeMultiplicity_add_diag G hloc u]

/-- Row-substochasticity of `walkTransitionMatrix` on any finite locally finite multigraph (even
with self-loops or isolated vertices, since `∑_v e_{u,v} ≤ d_u`). -/
theorem sum_walkTransitionMatrix_row_le_one {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] (hloc : G.IsLocallyFinite) (u : V(G)) :
    ∑ v : V(G), walkTransitionMatrix G u v ≤ 1 := by
  simp only [walkTransitionMatrix_apply, ← Finset.sum_div]
  by_cases hdeg : G.degree u.1 = 0
  · simp [hdeg]
  · have hpos : (0 : ℝ) < G.degree u.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    rw [div_le_one hpos]
    have hle : ∑ v : V(G), G.edgeMultiplicity u.1 v.1 ≤ G.degree u.1 := by
      linarith [degree_eq_sum_edgeMultiplicity_add_diag G hloc u]
    exact_mod_cast hle

/-- Row-stochasticity of `walkTransitionMatrix` on a loopless finite multigraph at positive-degree
vertices. -/
theorem sum_walkTransitionMatrix_row {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [G.Loopless] (hloc : G.IsLocallyFinite) {u : V(G)}
    (hdeg : 0 < G.degree u.1) :
    ∑ v : V(G), walkTransitionMatrix G u v = 1 := by
  simp only [walkTransitionMatrix_apply, ← Finset.sum_div]
  have hsum : (∑ v : V(G), (G.edgeMultiplicity u.1 v.1 : ℝ)) = (G.degree u.1 : ℝ) := by
    exact_mod_cast sum_edgeMultiplicity_eq_degree G hloc u
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hdeg.ne')]

private theorem pow_nonneg_and_rowSum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hnonneg : ∀ u v, 0 ≤ P u v) (hsub : ∀ u, ∑ v, P u v ≤ 1) :
    ∀ k : ℕ, (∀ u v, 0 ≤ (P ^ k) u v) ∧ (∀ u, ∑ v, (P ^ k) u v ≤ 1)
  | 0 => ⟨fun u v ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num,
      fun u ↦ by simp [Matrix.one_apply]⟩
  | k + 1 => by
    obtain ⟨hkn, hks⟩ := pow_nonneg_and_rowSum_le_one hnonneg hsub k
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hkn u w) (hnonneg w v)
    · calc ∑ v, (P ^ (k + 1)) u v
        _ = ∑ v, ∑ w, (P ^ k) u w * P w v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [pow_succ, Matrix.mul_apply]
        _ = ∑ w, (P ^ k) u w * ∑ v, P w v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ w, (P ^ k) u w * 1 :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hsub w) (hkn u w)
        _ ≤ 1 := by simpa using hks u

private theorem pow_rowSum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hstoch : ∀ u, ∑ v, P u v = 1) :
    ∀ (k : ℕ) (u : ι), ∑ v, (P ^ k) u v = 1
  | 0, u => by simp [Matrix.one_apply]
  | k + 1, u => by
    calc ∑ v, (P ^ (k + 1)) u v
      _ = ∑ v, ∑ w, (P ^ k) u w * P w v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [pow_succ, Matrix.mul_apply]
      _ = ∑ w, (P ^ k) u w * ∑ v, P w v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ w, (P ^ k) u w := by simp [hstoch]
      _ = 1 := pow_rowSum_eq_one hstoch k u

private theorem summable_pow_entry_of_rowSubStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hnonneg : ∀ u v, 0 ≤ P u v) (hsub : ∀ u, ∑ v, P u v ≤ 1)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (u v : ι) :
    Summable (fun k : ℕ ↦ c ^ k * (P ^ k) u v) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_geometric_of_lt_one hc.1.le hc.2)
  · exact mul_nonneg (pow_nonneg hc.1.le k) ((pow_nonneg_and_rowSum_le_one hnonneg hsub k).1 u v)
  · have hpk := pow_nonneg_and_rowSum_le_one hnonneg hsub k
    have hle1 : (P ^ k) u v ≤ 1 :=
      (Finset.single_le_sum (fun w _ ↦ hpk.1 u w) (Finset.mem_univ v)).trans (hpk.2 u)
    simpa using mul_le_mul_of_nonneg_left hle1 (pow_nonneg hc.1.le k)

/-- Neumann-series inverse of `1 - c • P` for any row-substochastic matrix `P` and `c ∈ (0, 1)`. -/
theorem isUnit_and_inv_one_sub_smul_of_rowSubStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hnonneg : ∀ u v, 0 ≤ P u v) (hsub : ∀ u, ∑ v, P u v ≤ 1)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (1 - c • P) ∧
      (1 - c • P)⁻¹ = Matrix.of fun u v ↦ ∑' k : ℕ, c ^ k * (P ^ k) u v := by
  let M : Matrix ι ι ℝ := Matrix.of fun u v ↦ ∑' k : ℕ, c ^ k * (P ^ k) u v
  have hsum : ∀ u v, Summable (fun k : ℕ ↦ c ^ k * (P ^ k) u v) :=
    summable_pow_entry_of_rowSubStochastic hnonneg hsub hc
  have hleft : (1 - c • P) * M = 1 := by
    ext u v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    have hterm : ∀ w : ι, P u w * M w v = ∑' k : ℕ, P u w * (c ^ k * (P ^ k) w v) :=
      fun w ↦ (tsum_mul_left).symm
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (fun w _ ↦ (hsum w v).mul_left (P u w)), ← tsum_mul_left]
    have hshift : (fun k : ℕ ↦ c * ∑ w : ι, P u w * (c ^ k * (P ^ k) w v)) =
        fun k : ℕ ↦ c ^ (k + 1) * (P ^ (k + 1)) u v := by
      ext k
      rw [_root_.pow_succ' P k, Matrix.mul_apply, _root_.pow_succ' c k, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [hshift]
    have h0 := (hsum u v).tsum_eq_zero_add
    change M u v - ∑' k : ℕ, c ^ (k + 1) * (P ^ (k + 1)) u v = (1 : Matrix ι ι ℝ) u v
    dsimp [M]
    rw [h0]
    simp
  have hright : M * (1 - c • P) = 1 := by
    ext u v
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply]
    have hterm : ∀ w : ι, M u w * P w v = ∑' k : ℕ, (c ^ k * (P ^ k) u w) * P w v :=
      fun w ↦ (tsum_mul_right).symm
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum (fun w _ ↦ (hsum u w).mul_right (P w v)), ← tsum_mul_left]
    have hshift : (fun k : ℕ ↦ c * ∑ w : ι, (c ^ k * (P ^ k) u w) * P w v) =
        fun k : ℕ ↦ c ^ (k + 1) * (P ^ (k + 1)) u v := by
      ext k
      rw [_root_.pow_succ P k, Matrix.mul_apply, _root_.pow_succ c k, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [hshift]
    have h0 := (hsum u v).tsum_eq_zero_add
    change M u v - ∑' k : ℕ, c ^ (k + 1) * (P ^ (k + 1)) u v = (1 : Matrix ι ι ℝ) u v
    dsimp [M]
    rw [h0]
    simp
  have hisUnit : IsUnit (1 - c • P) := ⟨⟨1 - c • P, M, hleft, hright⟩, rfl⟩
  exact ⟨hisUnit, Matrix.inv_eq_right_inv hleft⟩

/-- PageRank vector `π_n = ((1 - c) / |V(G)|) • (1 ᵥ* (1 - c • P)⁻¹)` on `V(G)`. -/
noncomputable def pageRankVec {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidableEq V(G)] (c : ℝ) : V(G) → ℝ :=
  ((1 - c) / (Fintype.card V(G) : ℝ)) • ((1 : V(G) → ℝ) ᵥ* (1 - c • walkTransitionMatrix G)⁻¹)

theorem pageRankVec_def {α : Type*} {β : Type*} (G : Graph α β) [Fintype V(G)]
    [DecidableEq V(G)] (c : ℝ) :
    pageRankVec G c =
      ((1 - c) / (Fintype.card V(G) : ℝ)) •
        ((1 : V(G) → ℝ) ᵥ* (1 - c • walkTransitionMatrix G)⁻¹) := by rfl

/-- Power-iteration Neumann-series representation of `pageRankVec G c`. -/
theorem pageRankVec_power_iteration {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (hloc : G.IsLocallyFinite)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (i : V(G)) :
    pageRankVec G c i =
      ((1 - c) / (Fintype.card V(G) : ℝ)) *
        ∑' k : ℕ, c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i := by
  have hinv := (isUnit_and_inv_one_sub_smul_of_rowSubStochastic
    (walkTransitionMatrix_nonneg G) (sum_walkTransitionMatrix_row_le_one G hloc) hc).2
  rw [pageRankVec_def, Pi.smul_apply, smul_eq_mul, hinv, Matrix.vecMul, dotProduct]
  congr 1
  simp only [Pi.one_apply, Matrix.of_apply, one_mul]
  rw [← Summable.tsum_finsetSum (fun u _ ↦ summable_pow_entry_of_rowSubStochastic
    (walkTransitionMatrix_nonneg G) (sum_walkTransitionMatrix_row_le_one G hloc) hc u i)]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.mul_sum]

/-- Existence and uniqueness of the PageRank vector satisfying the PageRank linear system
`π i = c * ∑ j, P j i * π j + (1 - c) / |V(G)|`, together with matrix-resolvent invertibility. -/
theorem pageRankVec_eq_unique {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (hloc : G.IsLocallyFinite)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (1 - c • walkTransitionMatrix G) ∧
      (∀ i : V(G), pageRankVec G c i =
        c * (∑ j : V(G), walkTransitionMatrix G j i * pageRankVec G c j) +
          (1 - c) / (Fintype.card V(G) : ℝ)) ∧
      ∀ π : V(G) → ℝ,
        (∀ i : V(G), π i =
          c * (∑ j : V(G), walkTransitionMatrix G j i * π j) +
            (1 - c) / (Fintype.card V(G) : ℝ)) →
        π = pageRankVec G c := by
  let P := walkTransitionMatrix G
  have hunit : IsUnit (1 - c • P) :=
    (isUnit_and_inv_one_sub_smul_of_rowSubStochastic
      (walkTransitionMatrix_nonneg G) (sum_walkTransitionMatrix_row_le_one G hloc) hc).1
  have hdet : IsUnit (1 - c • P).det := (Matrix.isUnit_iff_isUnit_det (1 - c • P)).mp hunit
  have hmul_inv : (1 - c • P) * (1 - c • P)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - c • P) hdet
  have hinv_mul : (1 - c • P)⁻¹ * (1 - c • P) = 1 := Matrix.nonsing_inv_mul (1 - c • P) hdet
  refine ⟨hunit, ?_, ?_⟩
  · intro i
    have hvec : pageRankVec G c ᵥ* (1 - c • P) =
        ((1 - c) / (Fintype.card V(G) : ℝ)) • (1 : V(G) → ℝ) := by
      rw [pageRankVec_def, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hinv_mul, Matrix.vecMul_one]
    have hi := congrFun hvec i
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one] at hi
    have hsum : (pageRankVec G c ᵥ* P) i = ∑ j : V(G), P j i * pageRankVec G c j := by
      simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hsum] at hi
    linarith
  · intro π hπ
    have hvec : π ᵥ* (1 - c • P) = ((1 - c) / (Fintype.card V(G) : ℝ)) • (1 : V(G) → ℝ) := by
      ext i
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one]
      have hsum : (π ᵥ* P) i = ∑ j : V(G), P j i * π j := by
        simp [Matrix.vecMul, dotProduct, mul_comm]
      rw [hsum]
      linarith [hπ i]
    calc π = π ᵥ* 1 := (Matrix.vecMul_one π).symm
      _ = π ᵥ* ((1 - c • P) * (1 - c • P)⁻¹) := by rw [hmul_inv]
      _ = (π ᵥ* (1 - c • P)) ᵥ* (1 - c • P)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (((1 - c) / (Fintype.card V(G) : ℝ)) • (1 : V(G) → ℝ)) ᵥ* (1 - c • P)⁻¹ := by
          rw [hvec]
      _ = pageRankVec G c := by rw [Matrix.smul_vecMul, pageRankVec_def]

/-- `pageRankVec G c` is a probability vector (`0 ≤ π i` and `∑ i, π i = 1`) on every nonempty
loopless finite multigraph with positive vertex degrees. -/
theorem pageRankVec_nonneg_and_sum_eq_one {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [Nonempty V(G)] [G.Loopless] (hloc : G.IsLocallyFinite)
    (hdeg : ∀ u : V(G), 0 < G.degree u.1) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ i : V(G), 0 ≤ pageRankVec G c i) ∧ ∑ i : V(G), pageRankVec G c i = 1 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  have hn : (0 : ℝ) < Fintype.card V(G) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [pageRankVec_power_iteration G hloc hc i]
    refine mul_nonneg (div_nonneg h1c.le hn.le) (tsum_nonneg fun k ↦ mul_nonneg
      (pow_nonneg hc.1.le k) (Finset.sum_nonneg fun u _ ↦ ?_))
    exact (pow_nonneg_and_rowSum_le_one (walkTransitionMatrix_nonneg G)
      (sum_walkTransitionMatrix_row_le_one G hloc) k).1 u i
  · simp_rw [pageRankVec_power_iteration G hloc hc]
    rw [← Finset.mul_sum]
    have hsum_k : ∀ i : V(G), Summable (fun k : ℕ ↦
        c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i) := fun i ↦ by
      have hs := summable_sum (s := (Finset.univ : Finset V(G))) fun u _ ↦
        summable_pow_entry_of_rowSubStochastic (walkTransitionMatrix_nonneg G)
          (sum_walkTransitionMatrix_row_le_one G hloc) hc u i
      simpa [Finset.mul_sum] using hs
    rw [← Summable.tsum_finsetSum (fun i _ ↦ hsum_k i)]
    have hrow : ∀ k : ℕ, ∑ i : V(G), (c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i) =
        (Fintype.card V(G) : ℝ) * c ^ k := fun k ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ u : V(G), ∑ i : V(G), ((walkTransitionMatrix G) ^ k) u i = 1 :=
        pow_rowSum_eq_one (fun u ↦ sum_walkTransitionMatrix_row G hloc (hdeg u)) k
      simp [h1, mul_comm]
    simp_rw [hrow]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hc.1.le hc.2]
    field_simp [hn.ne', h1c.ne']

/-- Graph-normalized PageRank `R_n = |V(G)| • π_n` on `V(G)`. -/
noncomputable def graphNormalizedPageRank {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) : V(G) → ℝ :=
  (Fintype.card V(G) : ℝ) • pageRankVec G c

theorem graphNormalizedPageRank_def {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) :
    graphNormalizedPageRank G c = (Fintype.card V(G) : ℝ) • pageRankVec G c := by rfl

@[simp]
theorem graphNormalizedPageRank_apply {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (i : V(G)) :
    graphNormalizedPageRank G c i = (Fintype.card V(G) : ℝ) * pageRankVec G c i := by rfl

/-- On a nonempty loopless positive-degree finite multigraph, the vertex average of
`graphNormalizedPageRank` equals `1`. -/
theorem avg_graphNormalizedPageRank_eq_one {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [Nonempty V(G)] [G.Loopless] (hloc : G.IsLocallyFinite)
    (hdeg : ∀ u : V(G), 0 < G.degree u.1) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (Fintype.card V(G) : ℝ)) * ∑ j : V(G), graphNormalizedPageRank G c j = 1 := by
  have hn : (Fintype.card V(G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [graphNormalizedPageRank_apply, ← Finset.mul_sum]
  rw [(pageRankVec_nonneg_and_sum_eq_one G hloc hdeg hc).2]
  field_simp [hn]

/-- Unnormalized finite-radius PageRank `((1 - c) / |V(G)|) • 1 ᵥ* ∑_{k=0}^N c^k P^k`. -/
noncomputable def finiteRadiusPageRankRaw {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (N : ℕ) (i : V(G)) : ℝ :=
  ((1 - c) / (Fintype.card V(G) : ℝ)) *
    ∑ k ∈ Finset.range (N + 1), c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i

theorem finiteRadiusPageRankRaw_def {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (N : ℕ) :
    finiteRadiusPageRankRaw G c N = fun i ↦
      ((1 - c) / (Fintype.card V(G) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i := by
  rfl

/-- Graph-normalized finite-radius PageRank `(1 - c) * ∑_{k=0}^N c^k ∑_u (P^k)_{u, i}`. -/
noncomputable def graphNormalizedFiniteRadiusPageRank {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (N : ℕ) (i : V(G)) : ℝ :=
  (1 - c) * ∑ k ∈ Finset.range (N + 1), c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i

theorem graphNormalizedFiniteRadiusPageRank_def {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (N : ℕ) :
    graphNormalizedFiniteRadiusPageRank G c N = fun i ↦
      (1 - c) *
        ∑ k ∈ Finset.range (N + 1), c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i := by
  rfl

/-- As `N → ∞`, `finiteRadiusPageRankRaw G c N i` converges to `pageRankVec G c i`. -/
theorem tendsto_finiteRadiusPageRankRaw {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (hloc : G.IsLocallyFinite)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (i : V(G)) :
    Tendsto (fun N : ℕ ↦ finiteRadiusPageRankRaw G c N i) atTop (nhds (pageRankVec G c i)) := by
  rw [pageRankVec_power_iteration G hloc hc i]
  have hs : Summable (fun k : ℕ ↦ c ^ k * ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i) := by
    simpa [Finset.mul_sum] using (summable_sum (s := (Finset.univ : Finset V(G))) fun u _ ↦
      summable_pow_entry_of_rowSubStochastic (walkTransitionMatrix_nonneg G)
        (sum_walkTransitionMatrix_row_le_one G hloc) hc u i)
  have ht := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact ht.const_mul ((1 - c) / (Fintype.card V(G) : ℝ))

/-- As `N → ∞`, `graphNormalizedFiniteRadiusPageRank G c N i` converges to
`graphNormalizedPageRank G c i` on any nonempty finite locally finite multigraph. -/
theorem tendsto_graphNormalizedFiniteRadiusPageRank {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] [Nonempty V(G)] (hloc : G.IsLocallyFinite)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (i : V(G)) :
    Tendsto (fun N : ℕ ↦ graphNormalizedFiniteRadiusPageRank G c N i) atTop
      (nhds (graphNormalizedPageRank G c i)) := by
  have hn : (Fintype.card V(G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht := (tendsto_finiteRadiusPageRankRaw G hloc hc i).const_mul (Fintype.card V(G) : ℝ)
  refine (ht.congr fun N ↦ ?_)
  dsimp [finiteRadiusPageRankRaw, graphNormalizedFiniteRadiusPageRank]
  field_simp [hn]

/-! ### Strictly Local Centrality Measures and Lift to Rooted Multigraph Classes -/

/-- A universe-polymorphic strictly local centrality measure of radius `N : ℕ` assigns to every
locally finite multigraph `G` and vertex `v ∈ V(G)` a nonnegative score `eval G v` depending only
on the rooted isomorphism class of `(G.ballSubgraph v N, v)`. -/
structure StrictlyLocalCentrality (N : ℕ) : Type (max (u + 1) (v + 1)) where
  /-- Graph-level centrality functional. -/
  eval : ∀ {α : Type u} {β : Type v}, Graph α β → α → ℝ
  /-- Nonnegativity on vertices of locally finite multigraphs. -/
  eval_nonneg : ∀ {α : Type u} {β : Type v} (G : Graph α β) (v : α),
    G.IsLocallyFinite → v ∈ V(G) → 0 ≤ eval G v
  /-- Invariance under rooted multigraph isomorphism of `N`-balls. -/
  eval_eq_of_ball_iso : ∀ {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} {v₁ : α₁} {v₂ : α₂},
    G₁.IsLocallyFinite → G₂.IsLocallyFinite →
    IsRootedMultigraphIso (G₁.ballSubgraph v₁ N) v₁ (G₂.ballSubgraph v₂ N) v₂ →
    eval G₁ v₁ = eval G₂ v₂

theorem StrictlyLocalCentrality.isCentralityMeasure {N : ℕ}
    (R : StrictlyLocalCentrality.{u, v} N) {α : Type u} {β : Type v} (G : Graph α β)
    (hloc : G.IsLocallyFinite) :
    IsCentralityMeasure G (R.eval G) :=
  fun x hx ↦ R.eval_nonneg G x hloc hx

/-- Monotonicity of locality radius: a radius-`N` strictly local centrality is also strictly local
of any radius `M ≥ N`. -/
def StrictlyLocalCentrality.mono {N M : ℕ} (hNM : N ≤ M)
    (R : StrictlyLocalCentrality.{u, v} N) : StrictlyLocalCentrality.{u, v} M where
  eval := R.eval
  eval_nonneg := R.eval_nonneg
  eval_eq_of_ball_iso h₁ h₂ hiso := by
    have hisoN := hiso.ballSubgraph (ballSubgraph_isLocallyFinite h₁ _ M)
      (ballSubgraph_isLocallyFinite h₂ _ M) N
    rw [ballSubgraph_ballSubgraph_of_le _ _ hNM, ballSubgraph_ballSubgraph_of_le _ _ hNM] at hisoN
    exact R.eval_eq_of_ball_iso h₁ h₂ hisoN

/-- Constant nonnegative centrality `v ↦ c` is strictly local of radius `0`. -/
def constStrictlyLocalCentrality (c : ℝ) (hc : 0 ≤ c) : StrictlyLocalCentrality.{u, v} 0 where
  eval _ _ := c
  eval_nonneg _ _ _ _ := hc
  eval_eq_of_ball_iso _ _ _ := rfl

@[simp]
theorem constStrictlyLocalCentrality_eval (c : ℝ) (hc : 0 ≤ c) {α : Type u} {β : Type v}
    (G : Graph α β) (x : α) :
    (constStrictlyLocalCentrality.{u, v} c hc).eval G x = c := by rfl

private theorem mem_closedBallSet_succ_of_isLink {α : Type*} {β : Type*} {G : Graph α β}
    {o x y : α} {r : ℕ} (hx : x ∈ G.closedBallSet o r) {e : β} (hlink : G.IsLink e x y) :
    y ∈ G.closedBallSet o (r + 1) := by
  obtain ⟨ho, hxV, hd⟩ := mem_closedBallSet_iff.mp hx
  have hyV : y ∈ V(G) := hlink.right_mem
  by_cases hxy : x = y
  · exact hxy ▸ G.closedBallSet_mono o (Nat.le_succ r) hx
  · have hadj : G.toSimpleGraph.Adj ⟨x, hxV⟩ ⟨y, hyV⟩ :=
      ⟨fun h ↦ hxy (congrArg Subtype.val h), e, hlink⟩
    refine mem_closedBallSet_iff.mpr ⟨ho, hyV, ?_⟩
    calc G.toSimpleGraph.edist ⟨o, ho⟩ ⟨y, hyV⟩
      _ ≤ G.toSimpleGraph.edist ⟨o, ho⟩ ⟨x, hxV⟩ + G.toSimpleGraph.edist ⟨x, hxV⟩ ⟨y, hyV⟩ :=
          G.toSimpleGraph.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add hd (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
      _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private theorem ballSubgraph_degree_and_edgeMultiplicity_eq {α : Type*} {β : Type*}
    (G : Graph α β) {o x : α} {r M : ℕ} (hrM : r + 1 ≤ M) (hx : x ∈ G.closedBallSet o r) :
    (G.ballSubgraph o M).degree x = G.degree x ∧
      ∀ y : α, (G.ballSubgraph o M).edgeMultiplicity x y = G.edgeMultiplicity x y := by
  have hxM : x ∈ G.closedBallSet o M := G.closedBallSet_mono o (by omega) hx
  have hlink_eq : ∀ y : α, (G.ballSubgraph o M).linkEdgeSet x y = G.linkEdgeSet x y := fun y ↦ by
    ext e
    simp only [mem_linkEdgeSet_iff, ballSubgraph, induce_isLink]
    exact ⟨fun ⟨hl, _, _⟩ ↦ hl,
      fun hl ↦ ⟨hl, hxM, G.closedBallSet_mono o hrM (mem_closedBallSet_succ_of_isLink hx hl)⟩⟩
  have hinc : (G.ballSubgraph o M).incidenceSet x = G.incidenceSet x := by
    ext e
    simp only [mem_incidenceSet, ballSubgraph]
    exact ⟨fun ⟨y, hl, _, _⟩ ↦ ⟨y, hl⟩,
      fun ⟨y, hl⟩ ↦ ⟨y, hl, hxM, G.closedBallSet_mono o hrM
        (mem_closedBallSet_succ_of_isLink hx hl)⟩⟩
  have hloop : (G.ballSubgraph o M).loopSet x = G.loopSet x := by
    ext e
    simpa [mem_linkEdgeSet_iff] using
      Set.ext_iff.mp (hlink_eq x) e
  refine ⟨?_, fun y ↦ by rw [edgeMultiplicity_def, edgeMultiplicity_def, hlink_eq y]⟩
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hinc, hloop]

/-- Raw degree centrality `v ↦ (G.degree v : ℝ)` is strictly local of radius `1`. -/
noncomputable def degreeStrictlyLocalCentrality : StrictlyLocalCentrality.{u, v} 1 where
  eval G x := rawDegreeCentrality G x
  eval_nonneg _ x _ _ := Nat.cast_nonneg _
  eval_eq_of_ball_iso {α₁ β₁ α₂ β₂ G₁ G₂ v₁ v₂} h₁ h₂ hiso := by
    obtain ⟨hv₁B, hv₂B, _, _, _⟩ := (isRootedMultigraphIso_def _ _ _ _).mp hiso
    have hd1 := (ballSubgraph_degree_and_edgeMultiplicity_eq G₁ (le_refl 1)
      (G₁.self_mem_closedBallSet (G₁.closedBallSet_subset_vertexSet v₁ 1 hv₁B) 0)).1
    have hd2 := (ballSubgraph_degree_and_edgeMultiplicity_eq G₂ (le_refl 1)
      (G₂.self_mem_closedBallSet (G₂.closedBallSet_subset_vertexSet v₂ 1 hv₂B) 0)).1
    have heq := hiso.degree_root_eq (ballSubgraph_isLocallyFinite h₁ v₁ 1)
      (ballSubgraph_isLocallyFinite h₂ v₂ 1)
    rw [hd1, hd2] at heq
    simp [rawDegreeCentrality, heq]

@[simp]
theorem degreeStrictlyLocalCentrality_eval {α : Type u} {β : Type v} (G : Graph α β) (x : α) :
    degreeStrictlyLocalCentrality.{u, v}.eval G x = (G.degree x : ℝ) := by rfl

/-- `k`-step incoming random-walk weight at vertex `x` on an arbitrary multigraph `G`. -/
noncomputable def localWalkWeight {α : Type*} {β : Type*} (G : Graph α β) : ℕ → α → ℝ
  | 0, x => Set.indicator V(G) (fun _ ↦ 1) x
  | k + 1, x =>
      ∑' u : V(G), localWalkWeight G k u.1 *
        ((G.edgeMultiplicity u.1 x : ℝ) / (G.degree u.1 : ℝ))

private theorem localWalkWeight_nonneg {α : Type*} {β : Type*} (G : Graph α β) :
    ∀ (k : ℕ) (x : α), 0 ≤ localWalkWeight G k x
  | 0, x => by
      classical
      dsimp [localWalkWeight]
      by_cases hx : x ∈ V(G) <;> simp [hx]
  | k + 1, x => tsum_nonneg fun u ↦ mul_nonneg (localWalkWeight_nonneg G k u.1) (by positivity)

private theorem localWalkWeight_eq_sum_pow {α : Type*} {β : Type*} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] :
    ∀ (k : ℕ) (i : V(G)),
      localWalkWeight G k i.1 = ∑ u : V(G), ((walkTransitionMatrix G) ^ k) u i
  | 0, i => by simp [localWalkWeight, i.2, Matrix.one_apply]
  | k + 1, i => by
    dsimp [localWalkWeight]
    rw [tsum_fintype]
    calc ∑ w : V(G), localWalkWeight G k w.1 *
          ((G.edgeMultiplicity w.1 i.1 : ℝ) / (G.degree w.1 : ℝ))
      _ = ∑ w : V(G), (∑ u : V(G), ((walkTransitionMatrix G) ^ k) u w) *
            walkTransitionMatrix G w i := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [localWalkWeight_eq_sum_pow G k w, walkTransitionMatrix_apply]
      _ = ∑ u : V(G), ∑ w : V(G), ((walkTransitionMatrix G) ^ k) u w *
            walkTransitionMatrix G w i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ u : V(G), ((walkTransitionMatrix G) ^ (k + 1)) u i := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [pow_succ, Matrix.mul_apply]

private theorem localWalkWeight_congr_iso {α₁ : Type*} {β₁ : Type*} {α₂ : Type*} {β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (h₁ : G₁.IsLocallyFinite) (h₂ : G₂.IsLocallyFinite)
    (φ : V(G₁) ≃ V(G₂))
    (hφ : ∀ x y : V(G₁), G₁.edgeMultiplicity x.1 y.1 = G₂.edgeMultiplicity (φ x).1 (φ y).1) :
    ∀ (k : ℕ) (x : V(G₁)), localWalkWeight G₁ k x.1 = localWalkWeight G₂ k (φ x).1
  | 0, x => by simp [localWalkWeight, x.2, (φ x).2]
  | k + 1, x => by
    dsimp [localWalkWeight]
    rw [← φ.tsum_eq]
    refine tsum_congr fun u ↦ ?_
    have hiso : IsRootedMultigraphIso G₁ u.1 G₂ (φ u).1 :=
      (isRootedMultigraphIso_def _ _ _ _).mpr ⟨u.2, (φ u).2, φ, rfl, hφ⟩
    have hdeg : G₁.degree u.1 = G₂.degree (φ u).1 := hiso.degree_root_eq h₁ h₂
    rw [localWalkWeight_congr_iso h₁ h₂ φ hφ k u, hφ u x, hdeg]

private theorem localWalkWeight_ballSubgraph_eq {α : Type*} {β : Type*} (G : Graph α β) :
    ∀ {k r M : ℕ}, k + r + 1 ≤ M → ∀ {x o : α}, x ∈ G.closedBallSet o r →
      localWalkWeight (G.ballSubgraph o M) k x = localWalkWeight G k x
  | 0, r, M, hrM, x, o, hx => by
    have hxM : x ∈ V(G.ballSubgraph o M) :=
      (vertexSet_ballSubgraph G o M).symm ▸ G.closedBallSet_mono o (by omega) hx
    have hxV : x ∈ V(G) := G.closedBallSet_subset_vertexSet o r hx
    dsimp [localWalkWeight]
    rw [Set.indicator_of_mem hxM, Set.indicator_of_mem hxV]
  | k + 1, r, M, hrM, x, o, hx => by
    dsimp [localWalkWeight]
    let B := G.ballSubgraph o M
    let ι : V(B) → V(G) := fun u ↦ ⟨u.1, G.closedBallSet_subset_vertexSet o M u.2⟩
    have hι : Function.Injective ι := fun u₁ u₂ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hvanish : ∀ w : V(G), w ∉ Set.range ι →
        localWalkWeight G k w.1 * ((G.edgeMultiplicity w.1 x : ℝ) / (G.degree w.1 : ℝ)) = 0 := by
      intro w hw
      have hm0 : G.edgeMultiplicity w.1 x = 0 := by
        by_contra hne0
        rw [edgeMultiplicity_def] at hne0
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hne0
        have hl : G.IsLink e x w.1 := ((mem_linkEdgeSet_iff G w.1 x e).mp he).symm
        have hwB : w.1 ∈ V(B) :=
          G.closedBallSet_mono o (by omega) (mem_closedBallSet_succ_of_isLink hx hl)
        exact hw ⟨⟨w.1, hwB⟩, Subtype.ext rfl⟩
      simp [hm0]
    rw [← tsum_subtype_eq_of_support_subset (f := fun w : V(G) ↦
        localWalkWeight G k w.1 * ((G.edgeMultiplicity w.1 x : ℝ) / (G.degree w.1 : ℝ)))
        (s := Set.range ι) (fun w hw ↦ by
          by_contra hnot; exact hw (hvanish w hnot)),
      ← (Equiv.ofInjective ι hι).tsum_eq]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u.1 ∈ G.closedBallSet o (r + 1)
    · have ih := localWalkWeight_ballSubgraph_eq G (k := k) (r := r + 1) (M := M)
        (by omega) hu
      have hbd := ballSubgraph_degree_and_edgeMultiplicity_eq G (r := r + 1) (M := M)
        (by omega) hu
      change localWalkWeight B k u.1 * ((B.edgeMultiplicity u.1 x : ℝ) / (B.degree u.1 : ℝ)) =
        localWalkWeight G k u.1 * ((G.edgeMultiplicity u.1 x : ℝ) / (G.degree u.1 : ℝ))
      rw [ih, hbd.1, hbd.2 x]
    · have hmG0 : G.edgeMultiplicity u.1 x = 0 := by
        by_contra hne0
        rw [edgeMultiplicity_def] at hne0
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hne0
        exact hu (mem_closedBallSet_succ_of_isLink hx ((mem_linkEdgeSet_iff G u.1 x e).mp he).symm)
      have hmB0 : B.edgeMultiplicity u.1 x = 0 := by
        have hmG_em : G.linkEdgeSet u.1 x = ∅ := by
          ext e
          simp only [Set.mem_empty_iff_false, iff_false]
          intro he
          exact hu (mem_closedBallSet_succ_of_isLink hx
            ((mem_linkEdgeSet_iff G u.1 x e).mp he).symm)
        have hsub : B.linkEdgeSet u.1 x ⊆ G.linkEdgeSet u.1 x :=
          linkEdgeSet_mono (G.induce_le (G.closedBallSet_subset_vertexSet o M)) u.1 x
        rw [hmG_em, Set.subset_empty_iff] at hsub
        rw [edgeMultiplicity_def, hsub, Set.ncard_empty]
      change localWalkWeight B k u.1 * ((B.edgeMultiplicity u.1 x : ℝ) / (B.degree u.1 : ℝ)) =
        localWalkWeight G k u.1 * ((G.edgeMultiplicity u.1 x : ℝ) / (G.degree u.1 : ℝ))
      rw [hmB0, hmG0]
      simp

/-- Graph-normalized finite-radius PageRank `(1 - c) * ∑_{k=0}^N c^k localWalkWeight G k v` is a
strictly local centrality measure of radius `N + 1` for every `c ∈ (0, 1)`. -/
noncomputable def finiteRadiusPageRankCentrality (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    StrictlyLocalCentrality.{u, v} (N + 1) where
  eval G x := (1 - c) * ∑ k ∈ Finset.range (N + 1), c ^ k * localWalkWeight G k x
  eval_nonneg G x _ _ :=
    mul_nonneg (sub_nonneg.mpr hc.2.le) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_nonneg hc.1.le k) (localWalkWeight_nonneg G k x))
  eval_eq_of_ball_iso {α₁ β₁ α₂ β₂ G₁ G₂ v₁ v₂} h₁ h₂ hiso := by
    obtain ⟨hv₁B, hv₂B, φ, hroot, hφ⟩ := (isRootedMultigraphIso_def _ _ _ _).mp hiso
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hv₁V : v₁ ∈ V(G₁) := G₁.closedBallSet_subset_vertexSet v₁ (N + 1) hv₁B
    have hv₂V : v₂ ∈ V(G₂) := G₂.closedBallSet_subset_vertexSet v₂ (N + 1) hv₂B
    have h1 := localWalkWeight_ballSubgraph_eq G₁ (k := k) (r := 0) (M := N + 1)
      (by omega) (G₁.self_mem_closedBallSet hv₁V 0)
    have h2 := localWalkWeight_ballSubgraph_eq G₂ (k := k) (r := 0) (M := N + 1)
      (by omega) (G₂.self_mem_closedBallSet hv₂V 0)
    have hisoW := localWalkWeight_congr_iso (ballSubgraph_isLocallyFinite h₁ v₁ (N + 1))
      (ballSubgraph_isLocallyFinite h₂ v₂ (N + 1)) φ hφ k ⟨v₁, hv₁B⟩
    rw [hroot] at hisoW
    rw [← h1, ← h2, hisoW]

/-- On every finite locally finite multigraph, `finiteRadiusPageRankCentrality c hc N` agrees
with `graphNormalizedFiniteRadiusPageRank G c N` at every vertex of `G`. -/
theorem finiteRadiusPageRankCentrality_eval_eq {α : Type u} {β : Type v} (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ)
    (i : V(G)) :
    (finiteRadiusPageRankCentrality.{u, v} c hc N).eval G i.1 =
      graphNormalizedFiniteRadiusPageRank G c N i := by
  dsimp [finiteRadiusPageRankCentrality, graphNormalizedFiniteRadiusPageRank]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localWalkWeight_eq_sum_pow G k i]

private theorem exists_nat_rep (x : RootedMultigraphClass) :
    ∃ (G : Graph ℕ (Sym2 ℕ × ℕ)) (hloc : G.IsLocallyFinite) (o : ℕ) (ho : o ∈ V(G)),
      x = rootedComponentClass G hloc o ho := by
  obtain ⟨M, hM⟩ := RootedMultigraphClass.exists_rep x
  exact ⟨M.graph, M.locallyFinite, M.root, M.root_mem, hM⟩

/-- Canonical lift of a radius-`N` strictly local centrality measure on `Graph ℕ (Sym2 ℕ × ℕ)`
to the Polish space `Graph.RootedMultigraphClass`. -/
noncomputable def StrictlyLocalCentrality.evalClass {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) (x : RootedMultigraphClass) : ℝ :=
  let h := exists_nat_rep x
  let G := Classical.choose h
  let o := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  R.eval G o

theorem StrictlyLocalCentrality.evalClass_nonneg {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) (x : RootedMultigraphClass) :
    0 ≤ R.evalClass x := by
  dsimp [StrictlyLocalCentrality.evalClass]
  let h := exists_nat_rep x
  let G := Classical.choose h
  let hloc := Classical.choose (Classical.choose_spec h)
  let o := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let ho :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  exact R.eval_nonneg G o hloc ho

@[simp]
theorem StrictlyLocalCentrality.evalClass_rootedComponentClass {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) {α : Type} {β : Type} (G : Graph α β)
    (hloc : G.IsLocallyFinite) (o : α) (ho : o ∈ V(G)) :
    R.evalClass (rootedComponentClass G hloc o ho) = R.eval G o := by
  dsimp [StrictlyLocalCentrality.evalClass]
  let h := exists_nat_rep (rootedComponentClass G hloc o ho)
  let H := Classical.choose h
  let hHloc := Classical.choose (Classical.choose_spec h)
  let o' := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let ho' :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  have hx : rootedComponentClass G hloc o ho = rootedComponentClass H hHloc o' ho' :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  have hball := congrArg (RootedMultigraphClass.ball N) hx
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected (G.ballSubgraph_connected ho N)
      (H.ballSubgraph_connected ho' N)] at hball
  exact (R.eval_eq_of_ball_iso hloc hHloc hball).symm

theorem StrictlyLocalCentrality.evalClass_eq_of_ball_eq {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) {x y : RootedMultigraphClass}
    (hxy : RootedMultigraphClass.ball N x = RootedMultigraphClass.ball N y) :
    R.evalClass x = R.evalClass y := by
  obtain ⟨Mx, rfl⟩ := RootedMultigraphClass.exists_rep x
  obtain ⟨My, rfl⟩ := RootedMultigraphClass.exists_rep y
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected (Mx.graph.ballSubgraph_connected Mx.root_mem N)
      (My.graph.ballSubgraph_connected My.root_mem N)] at hxy
  rw [R.evalClass_rootedComponentClass, R.evalClass_rootedComponentClass]
  exact R.eval_eq_of_ball_iso Mx.locallyFinite My.locallyFinite hxy

theorem StrictlyLocalCentrality.continuous_evalClass {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) :
    Continuous R.evalClass := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
  have hball : RootedMultigraphClass.ball N x = RootedMultigraphClass.ball N y :=
    (RootedMultigraphClass.dist_le_one_div_add_one_iff x y N).mp
      (le_of_lt (by simpa [dist_comm] using hy))
  rw [Real.dist_eq, R.evalClass_eq_of_ball_eq hball, sub_self, abs_zero]
  exact hε

theorem StrictlyLocalCentrality.isClopen_evalClass_le {N : ℕ}
    (R : StrictlyLocalCentrality.{0, 0} N) (r : ℝ) :
    IsClopen {x : RootedMultigraphClass | R.evalClass x ≤ r} := by
  refine ⟨isClosed_le R.continuous_evalClass continuous_const, ?_⟩
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
  have hdist : dist x y < 1 / ((N : ℝ) + 1) := by simpa [Metric.mem_ball, dist_comm] using hy
  have hball : RootedMultigraphClass.ball N x = RootedMultigraphClass.ball N y :=
    (RootedMultigraphClass.dist_le_one_div_add_one_iff x y N).mp (le_of_lt hdist)
  change R.evalClass y ≤ r
  rw [← R.evalClass_eq_of_ball_eq hball]
  exact hx

end Papers.arxiv_2303_16596
