module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Combinatorial $k$-DCNDP, Edge-Squared Pairs, and Deletion Sets

Formalization of the combinatorial Distance-Based Critical Node Detection Problem ($k$-DCNDP),
1-hop and 2-hop pair characterizations in the residual graph $G[V \setminus D]$, the edge-squared
set $E^2$ and common-neighbor finsets, and binary deletion-vector extraction.

## Main declarations

- Combinatorial $k$-DCNDP: `residualGraph`, `edist_le_residualGraph_edist`, `sym2EdistLe`,
  `kHopConnectedPairs`, `IsWeightedDCNDPFeasible`, `weightedDCNDPObjective`,
  `IsWeightedDCNDPOptimal`, `IsDCNDPFeasible`, `dcndpObjective`, `IsDCNDPOptimal`,
  `isWeightedDCNDPOptimal_one_iff`.
- 1-hop and 2-hop characterizations and $E^2$: `mem_kHopConnectedPairs_one_mk`,
  `kHopConnectedPairs_one_eq`, `edgeSquaredSet`, `mem_edgeSquaredSet_iff_adj_or_commonNeighbor`,
  `edgeSet_subset_edgeSquaredSet`, `mem_edgeSquaredSet_sdiff_edgeSet_iff`,
  `commonNeighbors_nonempty_of_mem_sdiff`, `commonNeighborFinset`,
  `kHopConnectedPairs_two_subset_edgeSquaredSet`, `mem_kHopConnectedPairs_two_mk`.
- Binary deletion-vector helper: `deletedVerticesOfVec`, `mem_deletedVerticesOfVec_iff`,
  `notMem_deletedVerticesOfVec_iff`, `vec_eq_ite_deletedVerticesOfVec`,
  `sum_binary_vec_eq_card_deletedVerticesOfVec`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`, Section 2):
- Section 2 (combinatorial $k$-DCNDP): `residualGraph`, `sym2EdistLe`, `kHopConnectedPairs`,
  `IsWeightedDCNDPFeasible`, `weightedDCNDPObjective`, `IsWeightedDCNDPOptimal`,
  `IsDCNDPFeasible`, `dcndpObjective`, `IsDCNDPOptimal`.
- Section 2.1 (1-hop pairs and binary vertex deletion vector): `mem_kHopConnectedPairs_one_mk`,
  `kHopConnectedPairs_one_eq`, `deletedVerticesOfVec`,
  `sum_binary_vec_eq_card_deletedVerticesOfVec`.
- Section 2.2 ($E^2$, common neighbors, and 2-hop pairs): `edgeSquaredSet`,
  `commonNeighborFinset`, `kHopConnectedPairs_two_subset_edgeSquaredSet`,
  `mem_kHopConnectedPairs_two_mk`.
-/

@[expose] public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-! ### Combinatorial $k$-DCNDP -/

/-- The induced subgraph `G[V \ D]` on surviving vertices after deleting `D`. -/
def residualGraph {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    SimpleGraph {v : V // v ∉ D} :=
  G.induce {v : V | v ∉ D}

theorem residualGraph_def {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    residualGraph G D = G.induce {v : V | v ∉ D} := rfl

@[simp, grind =]
theorem residualGraph_adj {V : Type*} (G : SimpleGraph V) (D : Finset V)
    (u v : {v : V // v ∉ D}) :
    (residualGraph G D).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Deleting vertices cannot decrease hop distance between surviving vertices. -/
theorem edist_le_residualGraph_edist {V : Type*} (G : SimpleGraph V) (D : Finset V)
    (u v : {v : V // v ∉ D}) :
    G.edist u.1 v.1 ≤ (residualGraph G D).edist u v :=
  SimpleGraph.Hom.edist_le
    ({ toFun := Subtype.val, map_rel' := id } : residualGraph G D →g G) u v

/-- Predicate on unordered vertex pairs `s(u, v) : Sym2 V` asserting `G.edist u v ≤ k`. -/
def sym2EdistLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ G.edist u v ≤ k, fun u v ↦ by
    dsimp only
    rw [SimpleGraph.edist_comm]⟩

theorem sym2EdistLe_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    sym2EdistLe G k =
      Sym2.lift ⟨fun u v ↦ G.edist u v ≤ k, fun u v ↦ by
        dsimp only
        rw [SimpleGraph.edist_comm]⟩ := rfl

@[simp, grind =]
theorem sym2EdistLe_mk {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :
    sym2EdistLe G k s(u, v) ↔ G.edist u v ≤ k := Iff.rfl

/-- Unordered pairs of distinct surviving vertices `{u, v} ⊆ V \ D` within hop distance `k` in
the residual graph `G[V \ D]`. -/
def kHopConnectedPairs {V : Type*} (G : SimpleGraph V) (D : Finset V) (k : ℕ) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ ∃ (u v : V) (hu : u ∉ D) (hv : v ∉ D),
    e = s(u, v) ∧ (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k}

theorem kHopConnectedPairs_def {V : Type*} (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    kHopConnectedPairs G D k =
      {e : Sym2 V | ¬ e.IsDiag ∧ ∃ (u v : V) (hu : u ∉ D) (hv : v ∉ D),
        e = s(u, v) ∧ (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k} := rfl

@[simp]
theorem mem_kHopConnectedPairs_mk {V : Type*} (G : SimpleGraph V) (D : Finset V) (k : ℕ)
    (u v : V) :
    s(u, v) ∈ kHopConnectedPairs G D k ↔
      u ≠ v ∧ ∃ (hu : u ∉ D) (hv : v ∉ D), (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k := by
  simp only [kHopConnectedPairs, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  refine ⟨?_, fun ⟨hne, hu, hv, hdist⟩ ↦ ⟨hne, u, v, hu, hv, rfl, hdist⟩⟩
  rintro ⟨hne, u', v', hu', hv', heq, hdist⟩
  refine ⟨hne, ?_⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu', hv', hdist⟩
  · exact ⟨hv', hu', by rwa [SimpleGraph.edist_comm]⟩

theorem mem_kHopConnectedPairs_mk_of_notMem {V : Type*} (G : SimpleGraph V) (D : Finset V)
    (k : ℕ) {u v : V} (hu : u ∉ D) (hv : v ∉ D) :
    s(u, v) ∈ kHopConnectedPairs G D k ↔
      u ≠ v ∧ (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k := by
  rw [mem_kHopConnectedPairs_mk]
  exact ⟨fun ⟨hne, _, _, hd⟩ ↦ ⟨hne, hd⟩, fun ⟨hne, hd⟩ ↦ ⟨hne, hu, hv, hd⟩⟩

/-- Budget feasibility for weighted $k$-DCNDP: `∑ v ∈ D, a v ≤ b`. -/
def IsWeightedDCNDPFeasible {V : Type*} (a : V → ℝ) (b : ℝ) (D : Finset V) : Prop :=
  ∑ v ∈ D, a v ≤ b

theorem isWeightedDCNDPFeasible_def {V : Type*} (a : V → ℝ) (b : ℝ) (D : Finset V) :
    IsWeightedDCNDPFeasible a b D = (∑ v ∈ D, a v ≤ b) := rfl

@[simp, grind =]
theorem isWeightedDCNDPFeasible_iff {V : Type*} (a : V → ℝ) (b : ℝ) (D : Finset V) :
    IsWeightedDCNDPFeasible a b D ↔ ∑ v ∈ D, a v ≤ b := Iff.rfl

/-- Weighted $k$-DCNDP objective summing pairwise connection costs over `kHopConnectedPairs`. -/
noncomputable def weightedDCNDPObjective {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (k : ℕ) (D : Finset V) : ℝ :=
  ∑ e ∈ (Set.toFinite (kHopConnectedPairs G D k)).toFinset, c e

theorem weightedDCNDPObjective_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (k : ℕ) (D : Finset V) :
    weightedDCNDPObjective G c k D =
      ∑ e ∈ (Set.toFinite (kHopConnectedPairs G D k)).toFinset, c e := rfl

/-- Optimality of a vertex deletion set `D` for weighted $k$-DCNDP with deletion costs `a`,
budget `b`, and pair connection costs `c`. -/
def IsWeightedDCNDPOptimal {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℝ) (b : ℝ)
    (c : Sym2 V → ℝ) (k : ℕ) (D : Finset V) : Prop :=
  IsWeightedDCNDPFeasible a b D ∧
    ∀ D' : Finset V, IsWeightedDCNDPFeasible a b D' →
      weightedDCNDPObjective G c k D ≤ weightedDCNDPObjective G c k D'

theorem isWeightedDCNDPOptimal_def {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℝ)
    (b : ℝ) (c : Sym2 V → ℝ) (k : ℕ) (D : Finset V) :
    IsWeightedDCNDPOptimal G a b c k D =
      (IsWeightedDCNDPFeasible a b D ∧
        ∀ D' : Finset V, IsWeightedDCNDPFeasible a b D' →
          weightedDCNDPObjective G c k D ≤ weightedDCNDPObjective G c k D') := rfl

theorem isWeightedDCNDPOptimal_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℝ)
    (b : ℝ) (c : Sym2 V → ℝ) (k : ℕ) (D : Finset V) :
    IsWeightedDCNDPOptimal G a b c k D ↔
      IsWeightedDCNDPFeasible a b D ∧
        ∀ D' : Finset V, IsWeightedDCNDPFeasible a b D' →
          weightedDCNDPObjective G c k D ≤ weightedDCNDPObjective G c k D' := Iff.rfl

/-- Cardinality budget feasibility for unweighted $k$-DCNDP: `(D.card : ℝ) ≤ b`. -/
def IsDCNDPFeasible {V : Type*} (b : ℝ) (D : Finset V) : Prop :=
  (D.card : ℝ) ≤ b

theorem isDCNDPFeasible_def {V : Type*} (b : ℝ) (D : Finset V) :
    IsDCNDPFeasible b D = ((D.card : ℝ) ≤ b) := rfl

@[simp, grind =]
theorem isDCNDPFeasible_iff {V : Type*} (b : ℝ) (D : Finset V) :
    IsDCNDPFeasible b D ↔ (D.card : ℝ) ≤ b := Iff.rfl

theorem isWeightedDCNDPFeasible_one_iff {V : Type*} (b : ℝ) (D : Finset V) :
    IsWeightedDCNDPFeasible (fun _ ↦ (1 : ℝ)) b D ↔ IsDCNDPFeasible b D := by
  simp [IsWeightedDCNDPFeasible, IsDCNDPFeasible]

/-- Combinatorial $k$-DCNDP objective counting surviving vertex pairs within `k` hops. -/
noncomputable def dcndpObjective {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Finset V) : ℕ :=
  (kHopConnectedPairs G D k).ncard

theorem dcndpObjective_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    dcndpObjective G k D = (kHopConnectedPairs G D k).ncard := rfl

theorem weightedDCNDPObjective_one_eq_dcndpObjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    weightedDCNDPObjective G (fun _ ↦ (1 : ℝ)) k D = (dcndpObjective G k D : ℝ) := by
  rw [weightedDCNDPObjective_def, dcndpObjective_def, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_inj, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- Optimality of a vertex deletion set `D` for unweighted $k$-DCNDP with budget `b`. -/
def IsDCNDPOptimal {V : Type*} (G : SimpleGraph V) (b : ℝ) (k : ℕ)
    (D : Finset V) : Prop :=
  IsDCNDPFeasible b D ∧
    ∀ D' : Finset V, IsDCNDPFeasible b D' → dcndpObjective G k D ≤ dcndpObjective G k D'

theorem isDCNDPOptimal_def {V : Type*} (G : SimpleGraph V) (b : ℝ) (k : ℕ)
    (D : Finset V) :
    IsDCNDPOptimal G b k D =
      (IsDCNDPFeasible b D ∧
        ∀ D' : Finset V, IsDCNDPFeasible b D' → dcndpObjective G k D ≤ dcndpObjective G k D') :=
  rfl

theorem isDCNDPOptimal_iff {V : Type*} (G : SimpleGraph V) (b : ℝ) (k : ℕ)
    (D : Finset V) :
    IsDCNDPOptimal G b k D ↔
      IsDCNDPFeasible b D ∧
        ∀ D' : Finset V, IsDCNDPFeasible b D' → dcndpObjective G k D ≤ dcndpObjective G k D' :=
  Iff.rfl

theorem isWeightedDCNDPOptimal_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (b : ℝ) (k : ℕ) (D : Finset V) :
    IsWeightedDCNDPOptimal G (fun _ ↦ (1 : ℝ)) b (fun _ ↦ (1 : ℝ)) k D ↔
      IsDCNDPOptimal G b k D := by
  rw [isWeightedDCNDPOptimal_iff, isDCNDPOptimal_iff]
  simp_rw [isWeightedDCNDPFeasible_one_iff, weightedDCNDPObjective_one_eq_dcndpObjective,
    Nat.cast_le]

/-! ### 1-Hop Pairs, Edge Squared Set $E^2$, and 2-Hop Pairs -/

/-- Characterization of 1-hop surviving pairs in `G[V \ D]`. -/
theorem mem_kHopConnectedPairs_one_mk {V : Type*} (G : SimpleGraph V) (D : Finset V) (u v : V) :
    s(u, v) ∈ kHopConnectedPairs G D 1 ↔ G.Adj u v ∧ u ∉ D ∧ v ∉ D := by
  rw [mem_kHopConnectedPairs_mk]
  refine ⟨?_, fun ⟨hadj, hu, hv⟩ ↦ ⟨hadj.ne, hu, hv, ?_⟩⟩
  · rintro ⟨hne, hu, hv, hdist⟩
    simp only [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq, residualGraph_adj,
      Subtype.mk.injEq] at hdist
    exact ⟨hdist.resolve_right hne, hu, hv⟩
  · simp only [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq, residualGraph_adj]
    exact Or.inl hadj

/-- `kHopConnectedPairs G D 1` consists of all edges of `G` with neither endpoint in `D`. -/
theorem kHopConnectedPairs_one_eq {V : Type*} (G : SimpleGraph V) (D : Finset V) :
    kHopConnectedPairs G D 1 = {e ∈ G.edgeSet | ∀ v ∈ e, v ∉ D} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Set.mem_sep_iff, SimpleGraph.mem_edgeSet, mem_kHopConnectedPairs_one_mk,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- The edge squared set `E^2` of distinct vertex pairs at hop distance at most `2` in `G`. -/
def edgeSquaredSet {V : Type*} (G : SimpleGraph V) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ sym2EdistLe G 2 e}

theorem edgeSquaredSet_def {V : Type*} (G : SimpleGraph V) :
    edgeSquaredSet G = {e : Sym2 V | ¬ e.IsDiag ∧ sym2EdistLe G 2 e} := rfl

@[simp]
theorem mem_edgeSquaredSet_mk {V : Type*} (G : SimpleGraph V) (u v : V) :
    s(u, v) ∈ edgeSquaredSet G ↔ u ≠ v ∧ G.edist u v ≤ 2 := by
  simp [edgeSquaredSet_def]

/-- Pairs in `E^2` are either adjacent in `G` or distinct with a common neighbor. -/
theorem mem_edgeSquaredSet_iff_adj_or_commonNeighbor {V : Type*} (G : SimpleGraph V) (u v : V) :
    s(u, v) ∈ edgeSquaredSet G ↔ G.Adj u v ∨ (u ≠ v ∧ (G.commonNeighbors u v).Nonempty) := by
  rw [mem_edgeSquaredSet_mk]
  by_cases hadj : G.Adj u v
  · simp [hadj, hadj.ne,
      (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num : (1 : ℕ∞) ≤ 2)]
  · simp only [hadj, false_or]
    refine and_congr_right fun hne ↦ ⟨fun hd ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hd2 : G.edist u v = 2 := by
        rcases eq_or_lt_of_le hd with heq | hlt
        · exact heq
        · exfalso
          cases hval : G.edist u v using ENat.recTopCoe with
          | top => simp [hval] at hlt
          | coe n =>
            rw [hval] at hlt
            have hn : n < 2 := Nat.cast_lt.mp hlt
            interval_cases n
            · exact hne (SimpleGraph.edist_eq_zero_iff.mp hval)
            · exact hadj (SimpleGraph.edist_eq_one_iff_adj.mp hval)
      exact (SimpleGraph.edist_eq_two_iff.mp hd2).2.2
    · rw [SimpleGraph.mem_commonNeighbors] at hw
      exact (SimpleGraph.Walk.cons hw.1 (.cons hw.2.symm .nil)).edist_le

/-- Every edge of `G` belongs to `E^2`. -/
theorem edgeSet_subset_edgeSquaredSet {V : Type*} (G : SimpleGraph V) :
    G.edgeSet ⊆ edgeSquaredSet G := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact (mem_edgeSquaredSet_iff_adj_or_commonNeighbor G u v).mpr (Or.inl he)

/-- Characterization of non-edge 2-hop pairs `E^2 \ E`. -/
theorem mem_edgeSquaredSet_sdiff_edgeSet_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    s(u, v) ∈ edgeSquaredSet G \ G.edgeSet ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ (G.commonNeighbors u v).Nonempty := by
  rw [Set.mem_sdiff, mem_edgeSquaredSet_iff_adj_or_commonNeighbor, SimpleGraph.mem_edgeSet]
  tauto

/-- Every pair in `E^2 \ E` has at least one common neighbor in `G`. -/
theorem commonNeighbors_nonempty_of_mem_sdiff {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet) :
    (G.commonNeighbors u v).Nonempty :=
  ((mem_edgeSquaredSet_sdiff_edgeSet_iff G u v).mp h).2.2

/-- Finite set `N_G(u) ∩ N_G(v)` of common neighbors of `u` and `v`. -/
def commonNeighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Finset V :=
  Finset.univ.filter (fun w ↦ G.Adj u w ∧ G.Adj v w)

theorem commonNeighborFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    commonNeighborFinset G u v = Finset.univ.filter (fun w ↦ G.Adj u w ∧ G.Adj v w) := rfl

@[simp, grind =]
theorem mem_commonNeighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v w : V) :
    w ∈ commonNeighborFinset G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighborFinset]

theorem coe_commonNeighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (commonNeighborFinset G u v : Set V) = G.commonNeighbors u v := by
  ext w
  simp [SimpleGraph.mem_commonNeighbors]

theorem commonNeighborFinset_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    commonNeighborFinset G u v = commonNeighborFinset G v u := by
  ext w
  simp [and_comm]

theorem commonNeighborFinset_nonempty_of_mem_sdiff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet) :
    (commonNeighborFinset G u v).Nonempty := by
  obtain ⟨w, hw⟩ := commonNeighbors_nonempty_of_mem_sdiff h
  exact ⟨w, (mem_commonNeighborFinset G u v w).mpr (G.mem_commonNeighbors.mp hw)⟩

theorem commonNeighborFinset_card_pos_of_mem_sdiff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : s(u, v) ∈ edgeSquaredSet G \ G.edgeSet) :
    0 < (commonNeighborFinset G u v).card :=
  Finset.card_pos.mpr (commonNeighborFinset_nonempty_of_mem_sdiff h)

/-- Every 2-hop connected pair in `G[V \ D]` belongs to `E^2`. -/
theorem kHopConnectedPairs_two_subset_edgeSquaredSet {V : Type*} (G : SimpleGraph V)
    (D : Finset V) :
    kHopConnectedPairs G D 2 ⊆ edgeSquaredSet G := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_kHopConnectedPairs_mk] at he
    obtain ⟨hne, hu, hv, hdist⟩ := he
    exact (mem_edgeSquaredSet_mk G u v).mpr
      ⟨hne, (edist_le_residualGraph_edist G D ⟨u, hu⟩ ⟨v, hv⟩).trans hdist⟩

/-- Characterization of 2-hop surviving pairs in `G[V \ D]`. -/
theorem mem_kHopConnectedPairs_two_mk {V : Type*} (G : SimpleGraph V) (D : Finset V) (u v : V) :
    s(u, v) ∈ kHopConnectedPairs G D 2 ↔
      u ≠ v ∧ u ∉ D ∧ v ∉ D ∧ (G.Adj u v ∨ ∃ w ∉ D, G.Adj u w ∧ G.Adj v w) := by
  rw [mem_kHopConnectedPairs_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hu, hv, hdist⟩
    refine ⟨hne, hu, hv, ?_⟩
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    · refine Or.inr ?_
      have hne' : (⟨u, hu⟩ : {w : V // w ∉ D}) ≠ ⟨v, hv⟩ := by
        simpa [Subtype.mk.injEq] using hne
      have hadj' : ¬ (residualGraph G D).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      have hdist2 : (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ = 2 := by
        rcases eq_or_lt_of_le hdist with heq | hlt
        · exact heq
        · exfalso
          cases hval : (residualGraph G D).edist ⟨u, hu⟩ ⟨v, hv⟩ using ENat.recTopCoe with
          | top => simp [hval] at hlt
          | coe n =>
            rw [hval] at hlt
            have hn : n < 2 := Nat.cast_lt.mp hlt
            interval_cases n
            · exact hne' (SimpleGraph.edist_eq_zero_iff.mp hval)
            · exact hadj' (SimpleGraph.edist_eq_one_iff_adj.mp hval)
      obtain ⟨⟨w, hw⟩, hmem⟩ := (SimpleGraph.edist_eq_two_iff.mp hdist2).2.2
      rw [SimpleGraph.mem_commonNeighbors, residualGraph_adj, residualGraph_adj] at hmem
      exact ⟨w, hw, hmem.1, hmem.2⟩
  · rintro ⟨hne, hu, hv, hadj | ⟨w, hw, huw, hvw⟩⟩
    · refine ⟨hne, hu, hv, ?_⟩
      have hadj' : (residualGraph G D).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        (residualGraph_adj G D ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj
      exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj').le.trans
        (by norm_num : (1 : ℕ∞) ≤ ((2 : ℕ) : ℕ∞))
    · refine ⟨hne, hu, hv, ?_⟩
      have huw' : (residualGraph G D).Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
        (residualGraph_adj G D ⟨u, hu⟩ ⟨w, hw⟩).mpr huw
      have hvw' : (residualGraph G D).Adj ⟨w, hw⟩ ⟨v, hv⟩ :=
        ((residualGraph_adj G D ⟨v, hv⟩ ⟨w, hw⟩).mpr hvw).symm
      exact (SimpleGraph.Walk.cons huw' (.cons hvw' .nil)).edist_le

/-! ### Binary Deletion-Vector Helper -/

/-- Vertex deletion set extracted from a binary vertex vector `y : V → ℝ`. -/
noncomputable def deletedVerticesOfVec {V : Type*} [Fintype V] (y : V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ y v = 1) (Classical.decPred _) Finset.univ

theorem deletedVerticesOfVec_def {V : Type*} [Fintype V] (y : V → ℝ) :
    deletedVerticesOfVec y =
      @Finset.filter V (fun v ↦ y v = 1) (Classical.decPred _) Finset.univ := rfl

@[simp]
theorem mem_deletedVerticesOfVec_iff {V : Type*} [Fintype V] (y : V → ℝ) (v : V) :
    v ∈ deletedVerticesOfVec y ↔ y v = 1 := by
  rw [deletedVerticesOfVec_def]
  simp

theorem notMem_deletedVerticesOfVec_iff {V : Type*} [Fintype V] {y : V → ℝ}
    (hbin : ∀ v : V, y v = 0 ∨ y v = 1) (v : V) :
    v ∉ deletedVerticesOfVec y ↔ y v = 0 := by
  rw [mem_deletedVerticesOfVec_iff]
  rcases hbin v with h0 | h1
  · simp [h0]
  · simp [h1]

theorem vec_eq_ite_deletedVerticesOfVec {V : Type*} [Fintype V] {y : V → ℝ}
    (hbin : ∀ v : V, y v = 0 ∨ y v = 1) (v : V)
    [Decidable (v ∈ deletedVerticesOfVec y)] :
    y v = if v ∈ deletedVerticesOfVec y then 1 else 0 := by
  split_ifs with hv
  · exact (mem_deletedVerticesOfVec_iff y v).mp hv
  · exact (notMem_deletedVerticesOfVec_iff hbin v).mp hv

theorem sum_binary_vec_eq_card_deletedVerticesOfVec {V : Type*} [Fintype V] {y : V → ℝ}
    (hbin : ∀ v : V, y v = 0 ∨ y v = 1) :
    ∑ v : V, y v = ((deletedVerticesOfVec y).card : ℝ) := by
  classical
  calc
    ∑ v : V, y v = ∑ v : V, if v ∈ deletedVerticesOfVec y then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ vec_eq_ite_deletedVerticesOfVec hbin v
    _ = ((deletedVerticesOfVec y).card : ℝ) := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

end Papers.arxiv_2308_05204
