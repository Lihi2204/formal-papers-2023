module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, Nathaniel Harms,
   George B. Mertzios, Viktor Zamaraev, "Graphs with minimum fractional domatic number",
   arXiv:2302.11668, https://arxiv.org/abs/2302.11668. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.Domination.Independent
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Fractional Domatic Number, Configurations, and Binary Paths

Foundational definitions, linear-programming attainment, Ore's complement property, cycle and
disjoint-union formulas, `(x, y)`-nice configurations, binary paths, and the open gap conjecture for
the characterization of finite simple graphs with fractional domatic number equal to `2`, formalized
under standard Lean axioms.

## Main declarations

- **Configurations and fractional domatic number**:
  `Papers.arxiv_2302_11668.vertexCoverCount`, `Papers.arxiv_2302_11668.IsConfig`,
  `Papers.arxiv_2302_11668.AdmitsConfig`, `Papers.arxiv_2302_11668.fracDomaticNumber`,
  `Papers.arxiv_2302_11668.maxDomConfigCard`,
  `Papers.arxiv_2302_11668.exists_isConfig_fracDomaticNumber_eq`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_iSup_maxDomConfigCard`.
- **Invariance, degree bounds, and minimal dominating complements**:
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_of_iso`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_mono`,
  `Papers.arxiv_2302_11668.div_le_fracDomaticNumber_of_isConfig`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_le_degree_add_one`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_le_minDegree_add_one`,
  `Papers.arxiv_2302_11668.isDominatingSet_compl_of_minimal`,
  `Papers.arxiv_2302_11668.admitsConfig_two_one_of_forall_not_isIsolated`,
  `Papers.arxiv_2302_11668.two_le_fracDomaticNumber_of_forall_not_isIsolated`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_one_iff_exists_isIsolated`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_two_of_minDegree_eq_one`.
- **Cycles and disjoint unions**:
  `Papers.arxiv_2302_11668.fracDomaticNumber_cycleGraph`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_cycleGraph_four`,
  `Papers.arxiv_2302_11668.two_lt_fracDomaticNumber_cycleGraph`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_sum`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_sigmaGraph`,
  `Papers.arxiv_2302_11668.fracDomaticNumber_eq_inf'_connectedComponents`,
  `Papers.arxiv_2302_11668.lt_fracDomaticNumber_iff_forall_connectedComponent`.
- **Additivity, `(x, y)`-nice configurations, binary paths, and gap conjecture**:
  `Papers.arxiv_2302_11668.IsConfig.add`,
  `Papers.arxiv_2302_11668.IsConfig.nsmul_two_add_singleton`,
  `Papers.arxiv_2302_11668.exists_forall_admitsConfig_two_mul_add_one`,
  `Papers.arxiv_2302_11668.configOnlyLeft`, `Papers.arxiv_2302_11668.configOnlyRight`,
  `Papers.arxiv_2302_11668.configBoth`, `Papers.arxiv_2302_11668.configNeither`,
  `Papers.arxiv_2302_11668.IsXYNice`, `Papers.arxiv_2302_11668.AdmitsXYNice`,
  `Papers.arxiv_2302_11668.internalSupport`, `Papers.arxiv_2302_11668.IsBinaryPath`,
  `Papers.arxiv_2302_11668.FractionalDomaticGapConjecture`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 1 (Introduction): `maxDomConfigCard`, `fracDomaticNumber_eq_iSup_maxDomConfigCard`,
  `one_le_fracDomaticNumber`, `fracDomaticNumber_eq_one_of_exists_isIsolated`,
  `admitsConfig_two_one_of_forall_not_isIsolated`,
  `two_le_fracDomaticNumber_of_forall_not_isIsolated`.
- Section 2:
  - `\label{obs:domComp}`: `isDominatingSet_compl_of_minimal`.
  - `(k, s)`-configurations and `\fdn(G)`: `vertexCoverCount`, `IsConfig`, `AdmitsConfig`,
    `fracDomaticNumber`, `exists_isConfig_fracDomaticNumber_eq`.
  - `\label{obs:lowerFDN}`: `div_le_fracDomaticNumber_of_isConfig`,
    `AdmitsConfig.div_le_fracDomaticNumber`.
  - `\label{lem:FDCycles}`: `fracDomaticNumber_cycleGraph`, `fracDomaticNumber_cycleGraph_four`,
    `two_lt_fracDomaticNumber_cycleGraph`.
  - `\label{lem:FDDisjUnion}`: `fracDomaticNumber_sum`, `fracDomaticNumber_sigmaGraph`,
    `fracDomaticNumber_eq_inf'_connectedComponents`.
  - Binary paths: `internalSupport`, `IsBinaryPath`.
- Section 3:
  - `\label{obs:confAdditivity}`: `IsConfig.add`, `AdmitsConfig.add`.
  - `\label{obs:2FDN}`: `exists_forall_admitsConfig_two_mul_add_one`.
  - `(x, y)`-nice configurations: `configOnlyLeft`, `configOnlyRight`, `configBoth`,
    `configNeither`, `IsXYNice`, `AdmitsXYNice`.
  - `\label{obs:addDominatingSet}`: `IsConfig.nsmul_two_add_singleton`.
- Section 4: `FractionalDomaticGapConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11668

open SimpleGraph
open scoped Matrix

/-! ### 1. Vertex Cover Counts and `(k, s)`-Configurations -/

/-- Number of finsets in a multiset `D` that contain the vertex `v`. -/
noncomputable def vertexCoverCount {V : Type*} (D : Multiset (Finset V)) (v : V) : ℕ := by
  classical exact (D.filter fun S ↦ v ∈ S).card

lemma vertexCoverCount_def {V : Type*} [DecidableEq V] (D : Multiset (Finset V)) (v : V) :
    vertexCoverCount D v = (D.filter fun S ↦ v ∈ S).card := by
  classical rw [vertexCoverCount]; congr!

@[simp]
lemma vertexCoverCount_zero {V : Type*} (v : V) :
    vertexCoverCount (0 : Multiset (Finset V)) v = 0 := by
  classical simp [vertexCoverCount]

@[simp]
lemma vertexCoverCount_cons {V : Type*} [DecidableEq V] (S : Finset V) (D : Multiset (Finset V))
    (v : V) :
    vertexCoverCount (S ::ₘ D) v = (if v ∈ S then 1 else 0) + vertexCoverCount D v := by
  rw [vertexCoverCount_def, vertexCoverCount_def, Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

lemma vertexCoverCount_cons_of_mem {V : Type*} {S : Finset V} {D : Multiset (Finset V)} {v : V}
    (hv : v ∈ S) : vertexCoverCount (S ::ₘ D) v = vertexCoverCount D v + 1 := by
  classical simp [vertexCoverCount_cons, hv, Nat.add_comm]

lemma vertexCoverCount_cons_of_notMem {V : Type*} {S : Finset V} {D : Multiset (Finset V)} {v : V}
    (hv : v ∉ S) : vertexCoverCount (S ::ₘ D) v = vertexCoverCount D v := by
  classical simp [vertexCoverCount_cons, hv]

@[simp]
lemma vertexCoverCount_singleton {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    vertexCoverCount ({S} : Multiset (Finset V)) v = if v ∈ S then 1 else 0 := by
  rw [← Multiset.cons_zero, vertexCoverCount_cons, vertexCoverCount_zero, add_zero]

lemma vertexCoverCount_singleton_of_mem {V : Type*} {S : Finset V} {v : V} (hv : v ∈ S) :
    vertexCoverCount ({S} : Multiset (Finset V)) v = 1 := by
  classical simp [hv]

lemma vertexCoverCount_singleton_of_notMem {V : Type*} {S : Finset V} {v : V} (hv : v ∉ S) :
    vertexCoverCount ({S} : Multiset (Finset V)) v = 0 := by
  classical simp [hv]

@[simp]
lemma vertexCoverCount_add {V : Type*} (D₁ D₂ : Multiset (Finset V)) (v : V) :
    vertexCoverCount (D₁ + D₂) v = vertexCoverCount D₁ v + vertexCoverCount D₂ v := by
  classical simp [vertexCoverCount]

@[simp]
lemma vertexCoverCount_nsmul {V : Type*} (n : ℕ) (D : Multiset (Finset V)) (v : V) :
    vertexCoverCount (n • D) v = n * vertexCoverCount D v := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, vertexCoverCount_add, ih, Nat.succ_mul, Nat.add_comm]

@[simp]
lemma vertexCoverCount_replicate {V : Type*} [DecidableEq V] (n : ℕ) (S : Finset V) (v : V) :
    vertexCoverCount (Multiset.replicate n S) v = if v ∈ S then n else 0 := by
  rw [← Multiset.nsmul_singleton, vertexCoverCount_nsmul, vertexCoverCount_singleton]
  split_ifs <;> simp

lemma vertexCoverCount_sum {ι V : Type*} (s : Finset ι) (f : ι → Multiset (Finset V)) (v : V) :
    vertexCoverCount (∑ i ∈ s, f i) v = ∑ i ∈ s, vertexCoverCount (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma vertexCoverCount_le_card {V : Type*} (D : Multiset (Finset V)) (v : V) :
    vertexCoverCount D v ≤ D.card := by
  classical exact Multiset.card_le_card (Multiset.filter_le _ D)

lemma vertexCoverCount_mono {V : Type*} {D₁ D₂ : Multiset (Finset V)} (h : D₁ ≤ D₂) (v : V) :
    vertexCoverCount D₁ v ≤ vertexCoverCount D₂ v := by
  obtain ⟨D₃, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [vertexCoverCount_add]; exact Nat.le_add_right _ _

lemma vertexCoverCount_map_embedding {V W : Type*} (e : V ↪ W) (D : Multiset (Finset V)) (v : V) :
    vertexCoverCount (D.map fun S ↦ S.map e) (e v) = vertexCoverCount D v := by
  classical
  induction D using Multiset.induction_on with
  | empty => simp
  | cons S D ih => simp [ih]

lemma sum_vertexCoverCount_eq {V : Type*} [DecidableEq V] (A : Finset V)
    (D : Multiset (Finset V)) :
    ∑ v ∈ A, vertexCoverCount D v = (D.map fun S ↦ (A.filter (· ∈ S)).card).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons S D ih =>
    simp only [vertexCoverCount_cons, Finset.sum_add_distrib, ih, Multiset.map_cons,
      Multiset.sum_cons, Finset.sum_boole, Nat.cast_id]

lemma sum_univ_vertexCoverCount_eq {V : Type*} [Fintype V] (D : Multiset (Finset V)) :
    ∑ v : V, vertexCoverCount D v = (D.map Finset.card).sum := by
  classical
  rw [sum_vertexCoverCount_eq]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun S _ ↦ by simp)

/-- A multiset `D` of `k ≥ 1` finite vertex subsets is a `(k, s)`-configuration of `G` if every
member of `D` dominates `G` and every vertex of `G` belongs to at most `s` sets in `D`. -/
def IsConfig {V : Type*} (G : SimpleGraph V) (k s : ℕ) (D : Multiset (Finset V)) : Prop :=
  1 ≤ k ∧ D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧
    ∀ v : V, vertexCoverCount D v ≤ s

lemma isConfig_def {V : Type*} (G : SimpleGraph V) (k s : ℕ) (D : Multiset (Finset V)) :
    IsConfig G k s D = (1 ≤ k ∧ D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧
      ∀ v : V, vertexCoverCount D v ≤ s) := rfl

@[simp, grind =]
lemma isConfig_iff {V : Type*} (G : SimpleGraph V) (k s : ℕ) (D : Multiset (Finset V)) :
    IsConfig G k s D ↔ 1 ≤ k ∧ D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧
      ∀ v : V, vertexCoverCount D v ≤ s := Iff.rfl

lemma IsConfig.one_le {V : Type*} {G : SimpleGraph V} {k s : ℕ} {D : Multiset (Finset V)}
    (h : IsConfig G k s D) : 1 ≤ k := h.1

lemma IsConfig.card_eq {V : Type*} {G : SimpleGraph V} {k s : ℕ} {D : Multiset (Finset V)}
    (h : IsConfig G k s D) : D.card = k := h.2.1

lemma IsConfig.isDominatingSet {V : Type*} {G : SimpleGraph V} {k s : ℕ} {D : Multiset (Finset V)}
    (h : IsConfig G k s D) {S : Finset V} (hS : S ∈ D) : G.IsDominatingSet (S : Set V) :=
  h.2.2.1 S hS

lemma IsConfig.vertexCoverCount_le {V : Type*} {G : SimpleGraph V} {k s : ℕ}
    {D : Multiset (Finset V)} (h : IsConfig G k s D) (v : V) : vertexCoverCount D v ≤ s :=
  h.2.2.2 v

/-- On a nonempty graph, any `(k, s)`-configuration forces `1 ≤ s`. -/
lemma IsConfig.one_le_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k s : ℕ}
    {D : Multiset (Finset V)} (h : IsConfig G k s D) : 1 ≤ s := by
  classical
  have hk := h.one_le
  have hne : D ≠ 0 := fun h0 ↦ by have hc := h.card_eq; rw [h0, Multiset.card_zero] at hc; omega
  obtain ⟨S, hS⟩ := Multiset.exists_mem_of_ne_zero hne
  have hSdom := h.isDominatingSet hS
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.coe_empty, G.isDominatingSet_empty_iff] at hSdom
    exact not_isEmpty_of_nonempty V hSdom
  obtain ⟨v, hv⟩ := hSne
  have hv1 : 1 ≤ vertexCoverCount D v := by
    simpa [vertexCoverCount_singleton_of_mem hv] using
      vertexCoverCount_mono (Multiset.singleton_le.mpr hS) v
  exact hv1.trans (h.vertexCoverCount_le v)

lemma IsConfig.of_le {V : Type*} {G : SimpleGraph V} {k s : ℕ} {D D' : Multiset (Finset V)}
    (h : IsConfig G k s D) (hle : D' ≤ D) (hk' : 1 ≤ D'.card) : IsConfig G D'.card s D' :=
  ⟨hk', rfl, fun _ hS ↦ h.isDominatingSet (Multiset.mem_of_le hle hS),
    fun v ↦ (vertexCoverCount_mono hle v).trans (h.vertexCoverCount_le v)⟩

lemma IsConfig.mono_right {V : Type*} {G : SimpleGraph V} {k s s' : ℕ} {D : Multiset (Finset V)}
    (h : IsConfig G k s D) (hs : s ≤ s') : IsConfig G k s' D :=
  ⟨h.one_le, h.card_eq, fun _ hS ↦ h.isDominatingSet hS,
    fun v ↦ (h.vertexCoverCount_le v).trans hs⟩

lemma IsConfig.nsmul {V : Type*} {G : SimpleGraph V} {k s m : ℕ} {D : Multiset (Finset V)}
    (hm : 1 ≤ m) (h : IsConfig G k s D) : IsConfig G (m * k) (m * s) (m • D) :=
  ⟨Nat.mul_pos hm h.one_le, by simp [h.card_eq],
    fun _ hS ↦ h.isDominatingSet (Multiset.mem_of_mem_nsmul hS),
    fun v ↦ (vertexCoverCount_nsmul m D v).trans_le
      (Nat.mul_le_mul_left m (h.vertexCoverCount_le v))⟩

lemma exists_isConfig_of_le_left {V : Type*} {G : SimpleGraph V} {k k' s : ℕ}
    {D : Multiset (Finset V)} (h : IsConfig G k s D) (hk1 : 1 ≤ k') (hle : k' ≤ k) :
    ∃ D' ≤ D, IsConfig G k' s D' := by
  obtain ⟨L, rfl⟩ : ∃ L : List (Finset V), (L : Multiset (Finset V)) = D := Quot.exists_rep D
  have hlen : k' ≤ L.length := by have hc := h.card_eq; simp only [Multiset.coe_card] at hc; omega
  have hsub : (L.take k' : Multiset (Finset V)) ≤ (L : Multiset (Finset V)) :=
    Multiset.coe_le.mpr ((L.take_sublist k').subperm)
  have hcard : (L.take k' : Multiset (Finset V)).card = k' := by simp [List.length_take_of_le hlen]
  exact ⟨_, hsub, by simpa [hcard] using h.of_le hsub (hcard.symm ▸ hk1)⟩

/-- A graph `G` admits a `(k, s)`-configuration if there exists a multiset `D` satisfying
`IsConfig G k s D`. -/
def AdmitsConfig {V : Type*} (G : SimpleGraph V) (k s : ℕ) : Prop :=
  ∃ D : Multiset (Finset V), IsConfig G k s D

lemma admitsConfig_def {V : Type*} (G : SimpleGraph V) (k s : ℕ) :
    AdmitsConfig G k s = ∃ D : Multiset (Finset V), IsConfig G k s D := rfl

@[simp, grind =]
lemma admitsConfig_iff {V : Type*} (G : SimpleGraph V) (k s : ℕ) :
    AdmitsConfig G k s ↔ ∃ D : Multiset (Finset V), IsConfig G k s D := Iff.rfl

lemma AdmitsConfig.one_le {V : Type*} {G : SimpleGraph V} {k s : ℕ} (h : AdmitsConfig G k s) :
    1 ≤ k := let ⟨_, hD⟩ := h; hD.one_le

lemma AdmitsConfig.one_le_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k s : ℕ}
    (h : AdmitsConfig G k s) : 1 ≤ s := let ⟨_, hD⟩ := h; hD.one_le_of_nonempty

lemma AdmitsConfig.of_le_left {V : Type*} {G : SimpleGraph V} {k k' s : ℕ}
    (h : AdmitsConfig G k s) (hk1 : 1 ≤ k') (hle : k' ≤ k) : AdmitsConfig G k' s :=
  let ⟨_, hD⟩ := h; let ⟨D', _, hD'⟩ := exists_isConfig_of_le_left hD hk1 hle; ⟨D', hD'⟩

lemma AdmitsConfig.nsmul {V : Type*} {G : SimpleGraph V} {k s m : ℕ} (hm : 1 ≤ m)
    (h : AdmitsConfig G k s) : AdmitsConfig G (m * k) (m * s) :=
  let ⟨D, hD⟩ := h; ⟨m • D, hD.nsmul hm⟩

/-- Double-counting bound at `v`: every dominating set in `D` meets `G.closedNeighborFinset v`,
giving `k ≤ (|N(v)| + 1) * s`. -/
lemma IsConfig.card_le_ncard_neighborSet_add_one_mul {V : Type*} [Finite V] {G : SimpleGraph V}
    {k s : ℕ} {D : Multiset (Finset V)} (h : IsConfig G k s D) (v : V) :
    k ≤ ((G.neighborSet v).ncard + 1) * s := by
  classical
  cases nonempty_fintype V
  let _ : ∀ w, Fintype (G.neighborSet w) := G.neighborSetFintypeOfFinite
  have hdom_inter : ∀ S ∈ D, 1 ≤ ((G.closedNeighborFinset v).filter (· ∈ S)).card := by
    intro S hS
    refine Finset.card_pos.mpr ?_
    by_cases hvS : v ∈ S
    · exact ⟨v, Finset.mem_filter.mpr ⟨G.self_mem_closedNeighborFinset v, hvS⟩⟩
    · obtain ⟨u, huS, hadj⟩ := (G.isDominatingSet_iff _).mp (h.isDominatingSet hS) v hvS
      exact ⟨u, Finset.mem_filter.mpr ⟨(G.mem_closedNeighborFinset v u).mpr (Or.inr hadj), huS⟩⟩
  have h1 : D.card ≤ (D.map fun S ↦ ((G.closedNeighborFinset v).filter (· ∈ S)).card).sum := by
    have hconst : D.card = (D.map fun _ ↦ 1).sum := by simp
    rw [hconst]; exact Multiset.sum_map_le_sum_map _ _ hdom_inter
  have h2 : ∑ u ∈ G.closedNeighborFinset v, vertexCoverCount D u ≤
      (G.closedNeighborFinset v).card * s :=
    (Finset.sum_le_sum fun u _ ↦ h.vertexCoverCount_le u).trans_eq (by simp)
  have hcard : (G.closedNeighborFinset v).card = (G.neighborSet v).ncard + 1 := by
    rw [G.closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card']
  rw [h.card_eq, ← sum_vertexCoverCount_eq] at h1
  exact h1.trans (h2.trans_eq (by rw [hcard]))

lemma IsConfig.card_le_degree_add_one_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k s : ℕ} {D : Multiset (Finset V)} (h : IsConfig G k s D) (v : V) :
    k ≤ (G.degree v + 1) * s := by
  have hncard : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  exact hncard ▸ h.card_le_ncard_neighborSet_add_one_mul v

/-! ### 2. Fractional Domatic Number and Rational Polyhedron Attainment -/

/-- The fractional domatic number $\mathrm{FD}(G)$ of a simple graph `G`: the supremum of `k / s`
over all pairs `(k, s)` with `s ≥ 1` such that `G` admits a `(k, s)`-configuration. -/
noncomputable def fracDomaticNumber {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {x : ℝ | ∃ k s : ℕ, 1 ≤ s ∧ AdmitsConfig G k s ∧ (k : ℝ) / (s : ℝ) = x}

lemma fracDomaticNumber_def {V : Type*} (G : SimpleGraph V) :
    fracDomaticNumber G =
      sSup {x : ℝ | ∃ k s : ℕ, 1 ≤ s ∧ AdmitsConfig G k s ∧ (k : ℝ) / (s : ℝ) = x} := rfl

lemma fracDomaticNumber_eq_sSup_of_nonempty {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    fracDomaticNumber G =
      sSup {x : ℝ | ∃ k s : ℕ, AdmitsConfig G k s ∧ (k : ℝ) / (s : ℝ) = x} := by
  rw [fracDomaticNumber_def]; congr 1; ext x
  exact ⟨fun ⟨k, s, _, hD, hx⟩ ↦ ⟨k, s, hD, hx⟩,
    fun ⟨k, s, hD, hx⟩ ↦ ⟨k, s, hD.one_le_of_nonempty, hD, hx⟩⟩

lemma isConfig_singleton_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsConfig G 1 1 {Finset.univ} := by
  classical
  refine ⟨le_rfl, by simp, fun S hS ↦ ?_, fun v ↦ by simp⟩
  rw [Multiset.mem_singleton.mp hS]; simp

lemma admitsConfig_one_one {V : Type*} [Finite V] (G : SimpleGraph V) : AdmitsConfig G 1 1 := by
  cases nonempty_fintype V; exact ⟨{Finset.univ}, isConfig_singleton_univ G⟩

lemma bddAbove_fracDomaticNumber_set {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    BddAbove {x : ℝ | ∃ k s : ℕ, 1 ≤ s ∧ AdmitsConfig G k s ∧ (k : ℝ) / (s : ℝ) = x} := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨((G.neighborSet v₀).ncard : ℝ) + 1, ?_⟩
  rintro x ⟨k, s, hs, ⟨D, hD⟩, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hD.card_le_ncard_neighborSet_add_one_mul v₀

/-- Lower bound for `fracDomaticNumber`: any `(k, s)`-configuration on a nonempty finite graph
gives `(k : ℝ) / s ≤ fracDomaticNumber G`. -/
theorem div_le_fracDomaticNumber_of_isConfig {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k s : ℕ} {D : Multiset (Finset V)} (hD : IsConfig G k s D) :
    (k : ℝ) / (s : ℝ) ≤ fracDomaticNumber G :=
  le_csSup (bddAbove_fracDomaticNumber_set G) ⟨k, s, hD.one_le_of_nonempty, ⟨D, hD⟩, rfl⟩

lemma AdmitsConfig.div_le_fracDomaticNumber {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k s : ℕ} (h : AdmitsConfig G k s) :
    (k : ℝ) / (s : ℝ) ≤ fracDomaticNumber G :=
  let ⟨_, hD⟩ := h; div_le_fracDomaticNumber_of_isConfig hD

lemma fracDomaticNumber_le_iff {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {c : ℝ} :
    fracDomaticNumber G ≤ c ↔
      ∀ k s : ℕ, AdmitsConfig G k s → (k : ℝ) / (s : ℝ) ≤ c := by
  rw [fracDomaticNumber_eq_sSup_of_nonempty]
  have hne : {x : ℝ | ∃ k s : ℕ, AdmitsConfig G k s ∧ (k : ℝ) / (s : ℝ) = x}.Nonempty :=
    ⟨1, 1, 1, admitsConfig_one_one G, by norm_num⟩
  rw [csSup_le_iff (by
      obtain ⟨b, hb⟩ := bddAbove_fracDomaticNumber_set G
      exact ⟨b, fun x ⟨k, s, hD, hx⟩ ↦ hb ⟨k, s, hD.one_le_of_nonempty, hD, hx⟩⟩) hne]
  constructor
  · intro h k s hD
    exact h _ ⟨k, s, hD, rfl⟩
  · rintro h _ ⟨k, s, hD, rfl⟩
    exact h k s hD

private noncomputable def domaticPolytopeMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Matrix (G.dominatingFinsets ⊕ V) G.dominatingFinsets ℤ := by
  classical
  exact Matrix.of fun r S ↦
    Sum.elim (fun T ↦ if S = T then -1 else 0) (fun v ↦ if v ∈ S.1 then 1 else 0) r

private def domaticPolytopeRhs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.dominatingFinsets ⊕ V → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private def IsFractionalDomaticWeight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : G.dominatingFinsets → ℝ) : Prop :=
  (∀ S : G.dominatingFinsets, 0 ≤ w S) ∧
    ∀ v : V, ∑ S : G.dominatingFinsets, (if v ∈ S.1 then w S else 0) ≤ 1

private lemma domaticPolytopeMatrix_mulVec_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.dominatingFinsets → ℝ) (T : G.dominatingFinsets) :
    (((domaticPolytopeMatrix G).map (Int.cast : ℤ → ℝ)) *ᵥ w) (Sum.inl T) = -w T := by
  classical simp [domaticPolytopeMatrix, Matrix.mulVec, dotProduct]

private lemma domaticPolytopeMatrix_mulVec_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : G.dominatingFinsets → ℝ) (v : V) :
    (((domaticPolytopeMatrix G).map (Int.cast : ℤ → ℝ)) *ᵥ w) (Sum.inr v) =
      ∑ S : G.dominatingFinsets, (if v ∈ S.1 then w S else 0) := by
  classical simp [domaticPolytopeMatrix, Matrix.mulVec, dotProduct]

private lemma mem_domaticPolytope_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : G.dominatingFinsets → ℝ) :
    w ∈ ((domaticPolytopeMatrix G).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦ (domaticPolytopeRhs G r : ℝ)) ↔ IsFractionalDomaticWeight G w := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, IsFractionalDomaticWeight]
  simp only [Sum.forall, domaticPolytopeMatrix_mulVec_inl, domaticPolytopeMatrix_mulVec_inr,
    domaticPolytopeRhs, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_one, neg_nonpos]

private lemma exists_optimal_rat_fractionalDomaticWeight {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) :
    ∃ w : G.dominatingFinsets → ℝ,
      w ∈ ratPoints G.dominatingFinsets ∧ IsFractionalDomaticWeight G w ∧
      ∀ w' : G.dominatingFinsets → ℝ, IsFractionalDomaticWeight G w' →
        ∑ S : G.dominatingFinsets, w' S ≤ ∑ S : G.dominatingFinsets, w S := by
  let P : Set (G.dominatingFinsets → ℝ) :=
    ((domaticPolytopeMatrix G).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun r ↦ (domaticPolytopeRhs G r : ℝ))
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt G.dominatingFinsets) P :=
    isRationalPolyhedron_int_halfspacePolyhedron (domaticPolytopeMatrix G) (domaticPolytopeRhs G)
  have hP_ne : P.Nonempty := ⟨0, (mem_domaticPolytope_iff G 0).mpr
    ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩
  have hP_bdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : G.dominatingFinsets → ℝ)]
    refine ⟨1, fun w hw ↦ ?_⟩
    have hfw := (mem_domaticPolytope_iff G w).mp hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro S
    rw [Real.norm_eq_abs, abs_of_nonneg (hfw.1 S)]
    have hSdom := (G.mem_dominatingFinsets S.1).mp S.2
    have hSne : S.1.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.coe_empty, G.isDominatingSet_empty_iff] at hSdom
      exact not_isEmpty_of_nonempty V hSdom
    obtain ⟨v₀, hv₀⟩ := hSne
    have hle : w S ≤ ∑ T : G.dominatingFinsets, (if v₀ ∈ T.1 then w T else 0) :=
      Finset.single_le_sum (f := fun T : G.dominatingFinsets ↦ if v₀ ∈ T.1 then w T else 0)
        (fun T _ ↦ by split_ifs; exacts [hfw.1 T, le_rfl]) (Finset.mem_univ S) |>.trans_eq'
        (by simp [hv₀])
    exact hle.trans (hfw.2 v₀)
  obtain ⟨w, hw_ext, hw_rat, hw_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hP_rat hP_bdd hP_ne
      (fun _ : G.dominatingFinsets ↦ 1)
  exact ⟨w, hw_rat, (mem_domaticPolytope_iff G w).mp hw_ext.1, fun w' hw' ↦ by
    simpa [dotProduct] using hw_max ((mem_domaticPolytope_iff G w').mpr hw')⟩

private lemma sum_ite_multiset_map {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : Finset V → G.dominatingFinsets → ℝ) (v : V) (D : Multiset (Finset V)) :
    ∑ S : G.dominatingFinsets, (if v ∈ S.1 then (D.map fun T ↦ f T S).sum else 0) =
      (D.map fun T ↦ ∑ S : G.dominatingFinsets, if v ∈ S.1 then f T S else 0).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons T D' ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring

private lemma sum_multiset_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : Finset V → G.dominatingFinsets → ℝ) (D : Multiset (Finset V)) :
    ∑ S : G.dominatingFinsets, (D.map fun T ↦ f T S).sum =
      (D.map fun T ↦ ∑ S : G.dominatingFinsets, f T S).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons T D' ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih, ← Finset.sum_add_distrib]

private lemma sum_ite_div_eq_vertexCoverCount {V : Type*} [DecidableEq V] (s : ℕ) (v : V)
    (D : Multiset (Finset V)) :
    (D.map fun T ↦ if v ∈ T then (1 : ℝ) / (s : ℝ) else 0).sum =
      (vertexCoverCount D v : ℝ) / (s : ℝ) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons T D' ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, vertexCoverCount_cons]
    push_cast; split_ifs <;> ring

private lemma isFractionalDomaticWeight_of_isConfig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k s : ℕ} {D : Multiset (Finset V)} (hs : 1 ≤ s)
    (hD : IsConfig G k s D) :
    ∃ w : G.dominatingFinsets → ℝ,
      IsFractionalDomaticWeight G w ∧ ∑ S : G.dominatingFinsets, w S = (k : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  let f : Finset V → G.dominatingFinsets → ℝ :=
    fun T S ↦ if S.1 = T then (1 : ℝ) / (s : ℝ) else 0
  let w : G.dominatingFinsets → ℝ := fun S ↦ (D.map fun T ↦ f T S).sum
  refine ⟨w, ⟨fun S ↦ Multiset.sum_nonneg fun x hx ↦ ?_, fun v ↦ ?_⟩, ?_⟩
  · obtain ⟨T, _, rfl⟩ := Multiset.mem_map.mp hx
    dsimp [f]; split_ifs; exacts [by positivity, le_rfl]
  · have hterm : ∀ T ∈ D,
        (∑ S : G.dominatingFinsets, if v ∈ S.1 then f T S else 0) =
          if v ∈ T then (1 : ℝ) / (s : ℝ) else 0 := by
      intro T hT
      let T' : G.dominatingFinsets := ⟨T, (G.mem_dominatingFinsets T).mpr (hD.isDominatingSet hT)⟩
      rw [Finset.sum_eq_single T']
      · simp [T', f]
      · intro S _ hne
        have hne1 : S.1 ≠ T := fun h ↦ hne (Subtype.ext h)
        simp [f, hne1]
      · intro hnot; exact absurd (Finset.mem_univ T') hnot
    rw [sum_ite_multiset_map G f v D, Multiset.map_congr rfl hterm,
      sum_ite_div_eq_vertexCoverCount s v D, div_le_iff₀ hs_pos, one_mul]
    exact_mod_cast hD.vertexCoverCount_le v
  · have hterm : ∀ T ∈ D, (∑ S : G.dominatingFinsets, f T S) = (1 : ℝ) / (s : ℝ) := by
      intro T hT
      let T' : G.dominatingFinsets := ⟨T, (G.mem_dominatingFinsets T).mpr (hD.isDominatingSet hT)⟩
      rw [Finset.sum_eq_single T']
      · simp [T', f]
      · intro S _ hne
        have hne1 : S.1 ≠ T := fun h ↦ hne (Subtype.ext h)
        simp [f, hne1]
      · intro hnot; exact absurd (Finset.mem_univ T') hnot
    have hconst : (D.map fun _ ↦ (1 : ℝ) / (s : ℝ)).sum = (D.card : ℝ) * ((1 : ℝ) / (s : ℝ)) := by
      simp [nsmul_eq_mul]
    rw [sum_multiset_map G f D, Multiset.map_congr rfl hterm, hconst, hD.card_eq, mul_one_div]

/-- Rational linear-programming attainment: on every nonempty finite simple graph `G`, the supremum
defining `fracDomaticNumber G` is attained by an integer `(p, q)`-configuration (`q ≥ 1`). -/
theorem exists_isConfig_fracDomaticNumber_eq {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ p q : ℕ, 1 ≤ q ∧ AdmitsConfig G p q ∧ fracDomaticNumber G = (p : ℝ) / (q : ℝ) := by
  classical
  cases nonempty_fintype V
  obtain ⟨w, hw_rat, hw_fw, hw_max⟩ := exists_optimal_rat_fractionalDomaticWeight G
  choose r hr using mem_ratPoints_iff.mp hw_rat
  have hr_nonneg : ∀ S : G.dominatingFinsets, 0 ≤ r S := fun S ↦ by
    exact_mod_cast (hr S).symm ▸ hw_fw.1 S
  let q : ℕ := ∏ S : G.dominatingFinsets, (r S).den
  have hq1 : 1 ≤ q := Finset.prod_pos fun S _ ↦ (r S).den_pos
  have hden_dvd : ∀ S : G.dominatingFinsets, (r S).den ∣ q := fun S ↦
    Finset.dvd_prod_of_mem (fun T ↦ (r T).den) (Finset.mem_univ S)
  let m : G.dominatingFinsets → ℕ := fun S ↦ ((r S).num * (q / (r S).den : ℕ)).toNat
  have hm_cast : ∀ S : G.dominatingFinsets, (m S : ℝ) = (q : ℝ) * w S := by
    intro S
    have hprod_nonneg : 0 ≤ (r S).num * ((q / (r S).den : ℕ) : ℤ) :=
      mul_nonneg (Rat.num_nonneg.mpr (hr_nonneg S)) (Int.natCast_nonneg _)
    have hm_int : ((m S : ℤ) : ℝ) = ((r S).num : ℝ) * ((q / (r S).den : ℕ) : ℝ) := by
      have hz : (m S : ℤ) = (r S).num * ((q / (r S).den : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hprod_nonneg
      rw [hz, Int.cast_mul, Int.cast_natCast]
    have hdiv : ((q / (r S).den : ℕ) : ℝ) = (q : ℝ) / ((r S).den : ℝ) := by
      obtain ⟨c, hc⟩ := hden_dvd S
      have hden0 : (r S).den ≠ 0 := (r S).den_pos.ne'
      rw [hc, Nat.mul_div_cancel_left c (r S).den_pos]; push_cast; field_simp
    calc
      (m S : ℝ) = ((m S : ℤ) : ℝ) := by norm_cast
      _ = ((r S).num : ℝ) * ((q : ℝ) / ((r S).den : ℝ)) := by rw [hm_int, hdiv]
      _ = (q : ℝ) * (((r S).num : ℝ) / ((r S).den : ℝ)) := by ring
      _ = (q : ℝ) * w S := by rw [← hr S, Rat.cast_def]
  let U : G.dominatingFinsets := ⟨Finset.univ, G.univ_mem_dominatingFinsets⟩
  let w₁ : G.dominatingFinsets → ℝ := fun S ↦ if S = U then 1 else 0
  have hw₁ : IsFractionalDomaticWeight G w₁ := by
    refine ⟨fun S ↦ by dsimp [w₁]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [Finset.sum_eq_single U]
    · simp [U, w₁]
    · intro S _ hne; simp [w₁, hne]
    · intro hnot; exact absurd (Finset.mem_univ U) hnot
  have hsum_ge_one : (1 : ℝ) ≤ ∑ S : G.dominatingFinsets, w S := by simpa [w₁] using hw_max w₁ hw₁
  let p : ℕ := ∑ S : G.dominatingFinsets, m S
  have hp_cast : (p : ℝ) = (q : ℝ) * ∑ S : G.dominatingFinsets, w S := by
    rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ hm_cast S
  have hp1 : 1 ≤ p := hq1.trans <| by
    have hqr : (q : ℝ) ≤ (p : ℝ) :=
      hp_cast ▸ le_mul_of_one_le_right (by positivity) hsum_ge_one
    exact_mod_cast hqr
  let D : Multiset (Finset V) := ∑ S : G.dominatingFinsets, m S • ({S.1} : Multiset (Finset V))
  have hD_cfg : IsConfig G p q D := by
    refine ⟨hp1, by simp [D, p], fun T hT ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨S, _, hTS⟩ := Multiset.mem_sum.mp hT
      exact (Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hTS)) ▸
        (G.mem_dominatingFinsets S.1).mp S.2
    · have hvc : vertexCoverCount D v =
          ∑ S : G.dominatingFinsets, (if v ∈ S.1 then m S else 0) := by
        rw [vertexCoverCount_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [vertexCoverCount_nsmul, vertexCoverCount_singleton]; split_ifs <;> simp
      have hv_real : (vertexCoverCount D v : ℝ) ≤ (q : ℝ) := by
        rw [hvc, Nat.cast_sum]
        calc
          ∑ S : G.dominatingFinsets, ((if v ∈ S.1 then m S else 0 : ℕ) : ℝ)
              = ∑ S : G.dominatingFinsets, (if v ∈ S.1 then (q : ℝ) * w S else 0) :=
            Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [hm_cast S]
          _ = (q : ℝ) * ∑ S : G.dominatingFinsets, (if v ∈ S.1 then w S else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
          _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (hw_fw.2 v) (by positivity)
          _ = (q : ℝ) := mul_one _
      exact_mod_cast hv_real
  have hdiv_eq : (p : ℝ) / (q : ℝ) = ∑ S : G.dominatingFinsets, w S :=
    by rw [hp_cast, mul_div_cancel_left₀ _ (by positivity : (q : ℝ) ≠ 0)]
  refine ⟨p, q, hq1, ⟨D, hD_cfg⟩, le_antisymm ?_ (div_le_fracDomaticNumber_of_isConfig hD_cfg)⟩
  rw [fracDomaticNumber_le_iff]
  intro k s ⟨D', hD'⟩
  obtain ⟨w', hw'_fw, hw'_sum⟩ := isFractionalDomaticWeight_of_isConfig hD'.one_le_of_nonempty hD'
  rw [← hw'_sum, hdiv_eq]; exact hw_max w' hw'_fw

/-- Maximum cardinality $f(G, s)$ of a multiset of dominating sets in `G` covering every vertex at
most `s` times. -/
noncomputable def maxDomConfigCard {V : Type*} (G : SimpleGraph V) (s : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ D : Multiset (Finset V),
    D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧ ∀ v : V, vertexCoverCount D v ≤ s}

lemma maxDomConfigCard_def {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    maxDomConfigCard G s = sSup {k : ℕ | ∃ D : Multiset (Finset V),
      D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧
        ∀ v : V, vertexCoverCount D v ≤ s} := rfl

lemma bddAbove_maxDomConfigCard_set {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (s : ℕ) :
    BddAbove {k : ℕ | ∃ D : Multiset (Finset V),
      D.card = k ∧ (∀ S ∈ D, G.IsDominatingSet (S : Set V)) ∧
        ∀ v : V, vertexCoverCount D v ≤ s} := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨((G.neighborSet v₀).ncard + 1) * s, ?_⟩
  rintro k ⟨D, rfl, hdom, hcov⟩
  rcases Nat.eq_zero_or_pos D.card with h0 | hpos
  · omega
  · exact IsConfig.card_le_ncard_neighborSet_add_one_mul ⟨hpos, rfl, hdom, hcov⟩ v₀

/-- Equivalence with Suomela's schedule-length formulation $f(G, s) / s$ over $s \ge 1$. -/
theorem fracDomaticNumber_eq_iSup_maxDomConfigCard {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    fracDomaticNumber G =
      sSup {x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ (maxDomConfigCard G s : ℝ) / (s : ℝ) = x} := by
  cases nonempty_fintype V
  have hmem_max : ∀ {s : ℕ}, 1 ≤ s → AdmitsConfig G (maxDomConfigCard G s) s := by
    intro s hs
    let S_set := {k : ℕ | ∃ D : Multiset (Finset V),
      D.card = k ∧ (∀ T ∈ D, G.IsDominatingSet (T : Set V)) ∧ ∀ v : V, vertexCoverCount D v ≤ s}
    have h1_mem : 1 ∈ S_set :=
      ⟨{Finset.univ}, by simp, fun T hT ↦ (isConfig_singleton_univ G).isDominatingSet hT,
        fun v ↦ ((isConfig_singleton_univ G).vertexCoverCount_le v).trans hs⟩
    obtain ⟨D, hcard, hdom, hcov⟩ := Nat.sSup_mem ⟨1, h1_mem⟩ (bddAbove_maxDomConfigCard_set G s)
    exact ⟨D, le_csSup (bddAbove_maxDomConfigCard_set G s) h1_mem, hcard, hdom, hcov⟩
  refine le_antisymm ?_ ?_
  · rw [fracDomaticNumber_le_iff]
    intro k s ⟨D, hD⟩
    have hs1 : 1 ≤ s := hD.one_le_of_nonempty
    have hk_le : k ≤ maxDomConfigCard G s :=
      le_csSup (bddAbove_maxDomConfigCard_set G s) ⟨D, hD.card_eq, fun _ hT ↦ hD.isDominatingSet hT,
        hD.vertexCoverCount_le⟩
    refine (div_le_div_of_nonneg_right (by exact_mod_cast hk_le) (by positivity)).trans
      (le_csSup ?_ ⟨s, hs1, rfl⟩)
    obtain ⟨B, hB⟩ := bddAbove_fracDomaticNumber_set G
    exact ⟨B, fun x ⟨s', hs', hx⟩ ↦ hB ⟨maxDomConfigCard G s', s', hs', hmem_max hs', hx⟩⟩
  · refine csSup_le ⟨(maxDomConfigCard G 1 : ℝ) / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩; exact (hmem_max hs).div_le_fracDomaticNumber

/-! ### 3. Isomorphism Invariance, Monotonicity, Degree Bounds, and Ore's Complement Lemma -/

lemma isConfig_map_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k s : ℕ} {D : Multiset (Finset V)} (h : IsConfig G k s D) :
    IsConfig H k s (D.map fun S ↦ S.map e.toEquiv.toEmbedding) := by
  refine ⟨h.one_le, by simp [h.card_eq], ?_, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.mp hT
    simpa [Finset.coe_map] using
      (e.isDominatingSet_image_iff (S : Set V)).mpr (h.isDominatingSet hS)
  · intro w
    have hw : w = e.toEquiv.toEmbedding (e.symm w) := (e.apply_symm_apply w).symm
    rw [hw, vertexCoverCount_map_embedding e.toEquiv.toEmbedding]
    exact h.vertexCoverCount_le (e.symm w)

lemma admitsConfig_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k s : ℕ) : AdmitsConfig G k s ↔ AdmitsConfig H k s :=
  ⟨fun ⟨_, hD⟩ ↦ ⟨_, isConfig_map_of_iso e hD⟩, fun ⟨_, hD⟩ ↦ ⟨_, isConfig_map_of_iso e.symm hD⟩⟩

/-- Graph isomorphisms preserve the fractional domatic number. -/
theorem fracDomaticNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : fracDomaticNumber G = fracDomaticNumber H := by
  simp only [fracDomaticNumber_def, admitsConfig_iff_of_iso e]

lemma IsConfig.of_spanning_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {k s : ℕ}
    {D : Multiset (Finset V)} (h : IsConfig G k s D) : IsConfig H k s D :=
  ⟨h.one_le, h.card_eq, fun _ hS ↦ (h.isDominatingSet hS).of_le hle, h.vertexCoverCount_le⟩

lemma AdmitsConfig.of_spanning_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) {k s : ℕ}
    (h : AdmitsConfig G k s) : AdmitsConfig H k s :=
  let ⟨D, hD⟩ := h; ⟨D, hD.of_spanning_le hle⟩

/-- Monotonicity of `fracDomaticNumber` under spanning subgraphs (`G ≤ H`). -/
theorem fracDomaticNumber_mono {V : Type*} [Finite V] [Nonempty V] {G H : SimpleGraph V}
    (hle : G ≤ H) : fracDomaticNumber G ≤ fracDomaticNumber H := by
  rw [fracDomaticNumber_le_iff]
  exact fun _ _ hG ↦ (hG.of_spanning_le hle).div_le_fracDomaticNumber

/-- Every nonempty finite graph has fractional domatic number at least `1`. -/
theorem one_le_fracDomaticNumber {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fracDomaticNumber G := by
  simpa using (admitsConfig_one_one G).div_le_fracDomaticNumber

lemma fracDomaticNumber_le_ncard_neighborSet_add_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) : fracDomaticNumber G ≤ ((G.neighborSet v).ncard : ℝ) + 1 := by
  have : Nonempty V := ⟨v⟩
  rw [fracDomaticNumber_le_iff]
  intro k s ⟨D, hD⟩
  have hs : 1 ≤ s := hD.one_le_of_nonempty
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hD.card_le_ncard_neighborSet_add_one_mul v

/-- Degree upper bound: `fracDomaticNumber G ≤ G.degree v + 1` for every vertex `v`. -/
theorem fracDomaticNumber_le_degree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : fracDomaticNumber G ≤ (G.degree v : ℝ) + 1 := by
  have hncard : (G.neighborSet v).ncard = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  simpa [hncard] using fracDomaticNumber_le_ncard_neighborSet_add_one G v

/-- Minimum-degree upper bound: `fracDomaticNumber G ≤ G.minDegree + 1` on any nonempty graph. -/
theorem fracDomaticNumber_le_minDegree_add_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : fracDomaticNumber G ≤ (G.minDegree : ℝ) + 1 := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  exact hv ▸ fracDomaticNumber_le_degree_add_one G v

/-- If `G` has an isolated vertex, then `fracDomaticNumber G = 1`. -/
theorem fracDomaticNumber_eq_one_of_exists_isIsolated {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∃ v : V, G.IsIsolated v) : fracDomaticNumber G = 1 := by
  obtain ⟨v, hv⟩ := h
  have : Nonempty V := ⟨v⟩
  have hempty : G.neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hv w hw
  have hnc : (G.neighborSet v).ncard = 0 := by simp [hempty]
  refine le_antisymm ?_ (one_le_fracDomaticNumber G)
  simpa [hnc] using fracDomaticNumber_le_ncard_neighborSet_add_one G v

/-- Ore's complement property: in a graph without isolated vertices, the complement of any
inclusion-minimal dominating set is also a dominating set. -/
theorem isDominatingSet_compl_of_minimal {V : Type*} {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬G.IsIsolated v) {D : Set V} (hD : Minimal G.IsDominatingSet D) :
    G.IsDominatingSet Dᶜ := by
  rw [G.isDominatingSet_iff]
  intro u hu
  have huD : u ∈ D := Set.notMem_compl_iff.mp hu
  by_contra! hno
  have hnot_iso := hiso u
  simp only [SimpleGraph.IsIsolated, not_forall, not_not] at hnot_iso
  obtain ⟨w, huw⟩ := hnot_iso
  have hwD : w ∈ D \ {u} :=
    ⟨by_contra fun hw ↦ hno w (Set.mem_compl hw) huw,
      fun hwu ↦ G.ne_of_adj huw (Set.mem_singleton_iff.mp hwu).symm⟩
  have hdom' : G.IsDominatingSet (D \ {u}) := by
    rw [G.isDominatingSet_iff]; intro z hz
    by_cases hzu : z = u
    · subst hzu; exact ⟨w, hwD, huw⟩
    · have hz_notD : z ∉ D := fun hzD ↦ hz ⟨hzD, hzu⟩
      obtain ⟨y, hyD, hzy⟩ := (G.isDominatingSet_iff D).mp hD.prop z hz_notD
      exact ⟨y, ⟨hyD, fun hyu ↦ hno z (Set.mem_compl hz_notD) (hyu ▸ hzy.symm)⟩, hzy⟩
  exact (hD.le_of_le hdom' Set.sdiff_subset huD).2 rfl

lemma exists_minimal_isDominatingSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ D : Finset V, Minimal G.IsDominatingSet (D : Set V) := by
  cases nonempty_fintype V
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  refine ⟨D, hD, fun E hE hED ↦ ?_⟩
  classical
  let E' : Finset V := Finset.univ.filter (· ∈ E)
  have hE'_coe : (E' : Set V) = E := by ext x; simp [E']
  have hE'_sub : E' ⊆ D := by rw [← Finset.coe_subset, hE'_coe]; exact hED
  have hcard_le : D.card ≤ E'.card :=
    hcard ▸ G.dominationNumber_le_of_isDominatingSet (hE'_coe.symm ▸ hE)
  rw [← hE'_coe, Finset.eq_of_subset_of_card_le hE'_sub hcard_le]

/-- Every finite graph without isolated vertices admits a `(2, 1)`-configuration. -/
theorem admitsConfig_two_one_of_forall_not_isIsolated {V : Type*} [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬G.IsIsolated v) : AdmitsConfig G 2 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨S, hS⟩ := exists_minimal_isDominatingSet G
  have hSc : G.IsDominatingSet (Sᶜ : Finset V) :=
    Finset.coe_compl S ▸ isDominatingSet_compl_of_minimal hiso hS
  refine ⟨{S, Sᶜ}, by omega, by simp, fun T hT ↦ ?_, fun v ↦ ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hT
    rcases hT with rfl | rfl; exacts [hS.prop, hSc]
  · rw [Multiset.insert_eq_cons, vertexCoverCount_cons, vertexCoverCount_singleton]
    by_cases hv : v ∈ S <;> simp [hv]

/-- Every nonempty finite graph without isolated vertices satisfies `2 ≤ fracDomaticNumber G`. -/
theorem two_le_fracDomaticNumber_of_forall_not_isIsolated {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬G.IsIsolated v) : 2 ≤ fracDomaticNumber G := by
  simpa using (admitsConfig_two_one_of_forall_not_isIsolated hiso).div_le_fracDomaticNumber

/-- A nonempty finite graph has fractional domatic number `1` if and only if it contains an
isolated vertex. -/
theorem fracDomaticNumber_eq_one_iff_exists_isIsolated {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : fracDomaticNumber G = 1 ↔ ∃ v : V, G.IsIsolated v := by
  refine ⟨fun h1 ↦ ?_, fracDomaticNumber_eq_one_of_exists_isIsolated⟩
  by_contra! hiso
  linarith [two_le_fracDomaticNumber_of_forall_not_isIsolated hiso]

/-- A finite graph without isolated vertices that contains a vertex of degree `1` has fractional
domatic number `2`. -/
theorem fracDomaticNumber_eq_two_of_forall_not_isIsolated_of_exists_ncard_eq_one
    {V : Type*} [Finite V] {G : SimpleGraph V} (hiso : ∀ v : V, ¬G.IsIsolated v)
    (hdeg1 : ∃ v : V, (G.neighborSet v).ncard = 1) : fracDomaticNumber G = 2 := by
  obtain ⟨v, hv⟩ := hdeg1
  have : Nonempty V := ⟨v⟩
  refine le_antisymm ?_ (two_le_fracDomaticNumber_of_forall_not_isIsolated hiso)
  have hle := fracDomaticNumber_le_ncard_neighborSet_add_one G v
  rw [hv] at hle; norm_num at hle; exact hle

/-- If `G.minDegree = 1`, then `fracDomaticNumber G = 2`. -/
theorem fracDomaticNumber_eq_two_of_minDegree_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.minDegree = 1) :
    fracDomaticNumber G = 2 := by
  have hiso : ∀ v : V, ¬G.IsIsolated v := fun v hv ↦ by
    have h0 : G.minDegree = 0 := G.minDegree_eq_zero_iff.mpr ⟨v, hv⟩; omega
  refine le_antisymm ?_ (two_le_fracDomaticNumber_of_forall_not_isIsolated hiso)
  have hle := fracDomaticNumber_le_minDegree_add_one G
  rw [h, Nat.cast_one] at hle; linarith

/-! ### 4. Cycle Graphs and Disjoint Unions -/

private def cycleShiftIso (n : ℕ) [NeZero n] (t : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addLeft t
  map_rel_iff' := by
    rcases n with _ | _ | n
    · exact Fin.elim0 t
    · intro a b; simp [cycleGraph_one_adj]
    · intro a b; simp [cycleGraph_adj]

private lemma isDominatingSet_cycleBaseSet {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsDominatingSet
      ((Finset.univ.image fun j : Fin ((n + 2) / 3) ↦
        (⟨3 * j.1, by omega⟩ : Fin n)) : Set (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [isDominatingSet_iff]
  intro u hu
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu ⊢
  let q : Fin ((n + 2) / 3) := ⟨u.1 / 3, by omega⟩
  have hmod : u.1 % 3 = 0 ∨ u.1 % 3 = 1 ∨ u.1 % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact absurd ⟨q, Fin.ext (by dsimp [q]; omega)⟩ hu
  · let w0 : Fin n := ⟨3 * q.1, by dsimp [q]; omega⟩
    refine ⟨w0, ⟨q, rfl⟩, ?_⟩
    have hu_eq : w0 + 1 = u := by
      ext
      simp only [w0, q, Fin.val_add, Fin.val_one', h1mod]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact hu_eq ▸ (TauCeti.cycleGraph_adj_add_one hn w0).symm
  · by_cases hnext : 3 * q.1 + 3 < n
    · let q1 : Fin ((n + 2) / 3) := ⟨q.1 + 1, by dsimp [q] at hnext ⊢; omega⟩
      let w1 : Fin n := ⟨3 * q1.1, by dsimp [q1, q] at hnext ⊢; omega⟩
      refine ⟨w1, ⟨q1, rfl⟩, ?_⟩
      have hu_eq : u + 1 = w1 := by
        ext
        simp only [w1, q1, q, Fin.val_add, Fin.val_one', h1mod]
        rw [Nat.mod_eq_of_lt (by dsimp [q] at hnext; omega)]
        omega
      exact hu_eq ▸ TauCeti.cycleGraph_adj_add_one hn u
    · let w0 : Fin n := ⟨0, by omega⟩
      refine ⟨w0, ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
      have hwrap : u + 1 = w0 := by
        ext
        simp only [w0, Fin.val_add, Fin.val_one', h1mod]
        have hu_eq : u.1 + 1 = n := by dsimp [q] at hnext; omega
        simp [hu_eq]
      exact hwrap ▸ TauCeti.cycleGraph_adj_add_one hn u

/-- Exact fractional domatic number of a cycle graph `cycleGraph n` for `n ≥ 1`:
`3` if `n ≡ 0 (mod 3)`, `3n / (n + 2)` if `n ≡ 1 (mod 3)`, and `3n / (n + 1)` if `n ≡ 2 (mod 3)`. -/
theorem fracDomaticNumber_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    fracDomaticNumber (cycleGraph n) =
      if n % 3 = 0 then 3
      else if n % 3 = 1 then (3 * (n : ℝ)) / ((n : ℝ) + 2)
      else (3 * (n : ℝ)) / ((n : ℝ) + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [fracDomaticNumber_eq_one_of_exists_isIsolated ⟨0, fun _ hw ↦ cycleGraph_one_adj hw⟩]
    norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3'
    · have h2 : fracDomaticNumber (cycleGraph 2) = 2 := by
        refine fracDomaticNumber_eq_two_of_forall_not_isIsolated_of_exists_ncard_eq_one ?_ ?_
        · intro v hv
          fin_cases v
          · exact hv 1 (by decide)
          · exact hv 0 (by decide)
        · refine ⟨0, ?_⟩
          have hset : (cycleGraph 2).neighborSet 0 = {1} := by
            ext w; fin_cases w <;> decide
          simp [hset]
      rw [h2]; norm_num
    · have hn3 : 3 ≤ n := Nat.succ_le_of_lt hn3'
      obtain ⟨r0, rfl⟩ : ∃ r0, n = r0 + 3 := ⟨n - 3, by omega⟩
      have : NeZero (r0 + 3) := ⟨by omega⟩
      let m : ℕ := (r0 + 3 + 2) / 3
      have hm_pos : 1 ≤ m := by omega
      have hformula : (((r0 + 3 : ℕ) : ℝ) / (m : ℝ)) =
          if (r0 + 3) % 3 = 0 then 3
          else if (r0 + 3) % 3 = 1 then (3 * ((r0 + 3 : ℕ) : ℝ)) / (((r0 + 3 : ℕ) : ℝ) + 2)
          else (3 * ((r0 + 3 : ℕ) : ℝ)) / (((r0 + 3 : ℕ) : ℝ) + 1) := by
        split_ifs with h0 h1
        · have hm3 : 3 * m = r0 + 3 := by omega
          have hm_ne : (m : ℝ) ≠ 0 := by positivity
          have hn_eq : ((r0 + 3 : ℕ) : ℝ) = 3 * (m : ℝ) := by exact_mod_cast hm3.symm
          rw [hn_eq, mul_div_cancel_right₀ _ hm_ne]
        · have hm3 : 3 * m = (r0 + 3) + 2 := by omega
          have hm_eq : (m : ℝ) = (((r0 + 3 : ℕ) : ℝ) + 2) / 3 := by
            have : 3 * (m : ℝ) = ((r0 + 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hm3
            linarith
          rw [hm_eq]; field_simp
        · have hm3 : 3 * m = (r0 + 3) + 1 := by omega
          have hm_eq : (m : ℝ) = (((r0 + 3 : ℕ) : ℝ) + 1) / 3 := by
            have : 3 * (m : ℝ) = ((r0 + 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hm3
            linarith
          rw [hm_eq]; field_simp
      rw [← hformula]
      refine le_antisymm ?_ ?_
      · rw [fracDomaticNumber_le_iff]
        intro k s ⟨D, hD⟩
        have hs1 : 1 ≤ s := hD.one_le_of_nonempty
        have hcard_ge : ∀ S ∈ D, m ≤ S.card := by
          intro S hS
          have hdom := hD.isDominatingSet hS
          rw [isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ,
            finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset] at hdom
          have hn_le : r0 + 3 ≤ (S.biUnion (cycleGraph (r0 + 3)).closedNeighborFinset).card := by
            rw [hdom]; simp
          have hbi :
              (S.biUnion (cycleGraph (r0 + 3)).closedNeighborFinset).card ≤ 3 * S.card := by
            refine Finset.card_biUnion_le.trans ?_
            have hdeg3 :
                ∀ v : Fin (r0 + 3), ((cycleGraph (r0 + 3)).closedNeighborFinset v).card ≤ 3 :=
              fun v ↦ by
                rw [closedNeighborFinset_def,
                  Finset.card_insert_of_notMem ((cycleGraph (r0 + 3)).notMem_neighborFinset_self v),
                  card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
            exact (Finset.sum_le_sum fun v _ ↦ hdeg3 v).trans_eq (by simp [Nat.mul_comm])
          have : r0 + 3 ≤ 3 * S.card := hn_le.trans hbi
          omega
        have hsum_ge : k * m ≤ (D.map Finset.card).sum := by
          have hconst : k * m = (D.map fun _ ↦ m).sum := by simp [hD.card_eq]
          rw [hconst]; exact Multiset.sum_map_le_sum_map _ _ hcard_ge
        have hsum_le : (D.map Finset.card).sum ≤ (r0 + 3) * s := by
          rw [← sum_univ_vertexCoverCount_eq]
          exact (Finset.sum_le_sum fun v _ ↦ hD.vertexCoverCount_le v).trans_eq (by simp)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hsum_ge.trans hsum_le
      · let f0 : Fin m ↪ Fin (r0 + 3) := ⟨fun j ↦ ⟨3 * j.1, by omega⟩, fun a b hab ↦ by
          ext; have := congrArg Fin.val hab; dsimp at this; omega⟩
        let S₀ : Finset (Fin (r0 + 3)) := Finset.univ.map f0
        have hS₀_card : S₀.card = m := by simp [S₀]
        have hS₀_dom : (cycleGraph (r0 + 3)).IsDominatingSet (S₀ : Set (Fin (r0 + 3))) := by
          have heq : S₀ = Finset.univ.image fun j : Fin m ↦ (⟨3 * j.1, by omega⟩ : Fin (r0 + 3)) :=
            by ext x; simp [S₀, f0]; rfl
          exact heq ▸ isDominatingSet_cycleBaseSet (by omega : 3 ≤ r0 + 3)
        let shiftSet : Fin (r0 + 3) → Finset (Fin (r0 + 3)) :=
          fun t ↦ S₀.map (cycleShiftIso (r0 + 3) t).toEquiv.toEmbedding
        let D : Multiset (Finset (Fin (r0 + 3))) := Finset.univ.val.map shiftSet
        refine div_le_fracDomaticNumber_of_isConfig (D := D) ⟨by omega, by simp [D], ?_, ?_⟩
        · intro S hS
          obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hS
          simpa [shiftSet, Finset.coe_map] using
            ((cycleShiftIso (r0 + 3) t).isDominatingSet_image_iff _).mpr hS₀_dom
        · intro v
          rw [vertexCoverCount_def]
          have hflt : (D.filter fun S ↦ v ∈ S) =
              (Finset.univ.filter fun t : Fin (r0 + 3) ↦ v - t ∈ S₀).val.map shiftSet := by
            simp only [D, Multiset.filter_map, Finset.filter_val]
            congr 2; ext t
            simp only [Function.comp_apply, shiftSet, Finset.mem_map_equiv]
            have hsymm : (cycleShiftIso (r0 + 3) t).toEquiv.symm v = v - t := by
              change -t + v = v - t
              abel
            rw [hsymm]
          rw [hflt, Multiset.card_map, ← Finset.card_def]
          have hbij : (Finset.univ.filter fun t : Fin (r0 + 3) ↦ v - t ∈ S₀).card = S₀.card :=
            Finset.card_bij (fun t _ ↦ v - t) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h ↦ sub_right_inj.mp h)
              (fun s hs ↦ ⟨v - s,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sub_sub_cancel] using hs⟩,
                sub_sub_cancel v s⟩)
          rw [hbij, hS₀_card]

/-- The 4-cycle has fractional domatic number equal to `2`. -/
@[simp]
theorem fracDomaticNumber_cycleGraph_four : fracDomaticNumber (cycleGraph 4) = 2 := by
  rw [fracDomaticNumber_cycleGraph (by omega)]; norm_num

/-- Every cycle graph `cycleGraph n` with `n ≥ 3` and `n ≠ 4` has fractional domatic number
strictly greater than `2`. -/
theorem two_lt_fracDomaticNumber_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≠ 4) :
    2 < fracDomaticNumber (cycleGraph n) := by
  rw [fracDomaticNumber_cycleGraph (by omega)]
  split_ifs with h0 h1
  · norm_num
  · have hn7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 7 ≤ n)
    rw [lt_div_iff₀ (by positivity)]; linarith
  · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    rw [lt_div_iff₀ (by positivity)]; linarith

private lemma vertexCoverCount_zipWith_disjSum_inl {V W : Type*} (l₁ : List (Finset V)) :
    ∀ (l₂ : List (Finset W)), l₁.length = l₂.length → ∀ v : V,
      vertexCoverCount (List.zipWith Finset.disjSum l₁ l₂ : Multiset (Finset (V ⊕ W))) (.inl v) =
        vertexCoverCount (l₁ : Multiset (Finset V)) v := by
  classical
  induction l₁ with
  | nil => intro l₂ hl _; cases l₂ <;> simp at hl ⊢
  | cons s₁ l₁ ih =>
    intro l₂ hl v
    cases l₂ with
    | nil => simp at hl
    | cons s₂ l₂ =>
      simp only [List.length_cons, Nat.succ_inj] at hl
      rw [List.zipWith_cons_cons, ← Multiset.cons_coe, ← Multiset.cons_coe,
        vertexCoverCount_cons, vertexCoverCount_cons, ih l₂ hl v]
      simp

private lemma vertexCoverCount_zipWith_disjSum_inr {V W : Type*} (l₁ : List (Finset V)) :
    ∀ (l₂ : List (Finset W)), l₁.length = l₂.length → ∀ w : W,
      vertexCoverCount (List.zipWith Finset.disjSum l₁ l₂ : Multiset (Finset (V ⊕ W))) (.inr w) =
        vertexCoverCount (l₂ : Multiset (Finset W)) w := by
  classical
  induction l₁ with
  | nil => intro l₂ hl _; cases l₂ <;> simp at hl ⊢
  | cons s₁ l₁ ih =>
    intro l₂ hl w
    cases l₂ with
    | nil => simp at hl
    | cons s₂ l₂ =>
      simp only [List.length_cons, Nat.succ_inj] at hl
      rw [List.zipWith_cons_cons, ← Multiset.cons_coe, ← Multiset.cons_coe,
        vertexCoverCount_cons, vertexCoverCount_cons, ih l₂ hl w]
      simp

/-- Binary disjoint union formula: on nonempty finite graphs `G` and `H`,
`fracDomaticNumber (G ⊕g H) = min (fracDomaticNumber G) (fracDomaticNumber H)`. -/
theorem fracDomaticNumber_sum {V W : Type*} [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    fracDomaticNumber (G ⊕g H) = min (fracDomaticNumber G) (fracDomaticNumber H) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  refine le_antisymm ?_ ?_
  · rw [le_min_iff, fracDomaticNumber_le_iff, fracDomaticNumber_le_iff]
    refine ⟨fun k s ⟨D, hD⟩ ↦ ?_, fun k s ⟨D, hD⟩ ↦ ?_⟩
    · refine div_le_fracDomaticNumber_of_isConfig (D := D.map Finset.toLeft)
        ⟨hD.one_le, by simp [hD.card_eq], fun S hS ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS
        have heq : (T.toLeft : Set V) = Sum.inl ⁻¹' (T : Set (V ⊕ W)) := by ext; simp
        exact heq ▸ ((G.isDominatingSet_sum_iff H (T : Set (V ⊕ W))).mp (hD.isDominatingSet hT)).1
      · have hvc : vertexCoverCount (D.map Finset.toLeft) v = vertexCoverCount D (.inl v) := by
          rw [vertexCoverCount_def, vertexCoverCount_def, Multiset.filter_map, Multiset.card_map]
          congr 2; ext T; simp
        exact hvc ▸ hD.vertexCoverCount_le (.inl v)
    · refine div_le_fracDomaticNumber_of_isConfig (D := D.map Finset.toRight)
        ⟨hD.one_le, by simp [hD.card_eq], fun S hS ↦ ?_, fun w ↦ ?_⟩
      · obtain ⟨T, hT, rfl⟩ := Multiset.mem_map.mp hS
        have heq : (T.toRight : Set W) = Sum.inr ⁻¹' (T : Set (V ⊕ W)) := by ext; simp
        exact heq ▸ ((G.isDominatingSet_sum_iff H (T : Set (V ⊕ W))).mp (hD.isDominatingSet hT)).2
      · have hvc : vertexCoverCount (D.map Finset.toRight) w = vertexCoverCount D (.inr w) := by
          rw [vertexCoverCount_def, vertexCoverCount_def, Multiset.filter_map, Multiset.card_map]
          congr 2; ext T; simp
        exact hvc ▸ hD.vertexCoverCount_le (.inr w)
  · obtain ⟨p₁, q₁, hq₁, hG_adm, hG_eq⟩ := exists_isConfig_fracDomaticNumber_eq G
    obtain ⟨p₂, q₂, hq₂, hH_adm, hH_eq⟩ := exists_isConfig_fracDomaticNumber_eq H
    have hpair : ∀ {a b : ℕ}, 1 ≤ a → AdmitsConfig G a b → AdmitsConfig H a b →
        AdmitsConfig (G ⊕g H) a b := by
      intro a b ha ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩
      obtain ⟨L₁, rfl⟩ := Quot.exists_rep D₁
      obtain ⟨L₂, rfl⟩ := Quot.exists_rep D₂
      have hlen₁ : L₁.length = a := hD₁.card_eq
      have hlen₂ : L₂.length = a := hD₂.card_eq
      let L : List (Finset (V ⊕ W)) := List.zipWith Finset.disjSum L₁ L₂
      refine ⟨(L : Multiset (Finset (V ⊕ W))), ha, by simp [L, hlen₁, hlen₂], ?_, ?_⟩
      · intro S hS
        obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp hS)
        simp only [L, List.getElem_zipWith]
        exact (G.isDominatingSet_sum_disjSum_iff H _ _).mpr
          ⟨hD₁.isDominatingSet (Multiset.mem_coe.mpr (List.getElem_mem _)),
            hD₂.isDominatingSet (Multiset.mem_coe.mpr (List.getElem_mem _))⟩
      · rintro (v | w)
        · rw [vertexCoverCount_zipWith_disjSum_inl L₁ L₂ (hlen₁.trans hlen₂.symm) v]
          exact hD₁.vertexCoverCount_le v
        · rw [vertexCoverCount_zipWith_disjSum_inr L₁ L₂ (hlen₁.trans hlen₂.symm) w]
          exact hD₂.vertexCoverCount_le w
    rcases le_total (fracDomaticNumber G) (fracDomaticNumber H) with hGH | hHG
    · rw [min_eq_left hGH, hG_eq]
      have hle_mul : q₂ * p₁ ≤ q₁ * p₂ := by
        have hdiv : (p₁ : ℝ) / (q₁ : ℝ) ≤ (p₂ : ℝ) / (q₂ : ℝ) := hG_eq ▸ hH_eq ▸ hGH
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
        have : p₁ * q₂ ≤ p₂ * q₁ := by exact_mod_cast hdiv
        linarith
      have h2 : AdmitsConfig H (q₂ * p₁) (q₂ * q₁) :=
        Nat.mul_comm q₁ q₂ ▸ (hH_adm.nsmul hq₁).of_le_left (Nat.mul_pos hq₂ hG_adm.one_le) hle_mul
      have hle :=
        (hpair (Nat.mul_pos hq₂ hG_adm.one_le) (hG_adm.nsmul hq₂) h2).div_le_fracDomaticNumber
      simpa [Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (q₂ : ℝ) ≠ 0)] using hle
    · rw [min_eq_right hHG, hH_eq]
      have hle_mul : q₁ * p₂ ≤ q₂ * p₁ := by
        have hdiv : (p₂ : ℝ) / (q₂ : ℝ) ≤ (p₁ : ℝ) / (q₁ : ℝ) := hH_eq ▸ hG_eq ▸ hHG
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
        have : p₂ * q₁ ≤ p₁ * q₂ := by exact_mod_cast hdiv
        linarith
      have h1 : AdmitsConfig G (q₁ * p₂) (q₁ * q₂) :=
        Nat.mul_comm q₂ q₁ ▸ (hG_adm.nsmul hq₂).of_le_left (Nat.mul_pos hq₁ hH_adm.one_le) hle_mul
      have hle :=
        (hpair (Nat.mul_pos hq₁ hH_adm.one_le) h1 (hH_adm.nsmul hq₁)).div_le_fracDomaticNumber
      simpa [Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (q₁ : ℝ) ≠ 0)] using hle

/-- Indexed disjoint union formula: on a nonempty finite index type `ι` of nonempty finite graphs,
`fracDomaticNumber (sigmaGraph G)` equals the minimum of `fracDomaticNumber (G i)`. -/
theorem fracDomaticNumber_sigmaGraph {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (G : ∀ i, SimpleGraph (W i)) :
    fracDomaticNumber (SimpleGraph.sigmaGraph G) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ fracDomaticNumber (G i)) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (hα : Nonempty α) (U : α → Type _) [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
        (H : ∀ i, SimpleGraph (U i)),
        fracDomaticNumber (SimpleGraph.sigmaGraph H) =
          Finset.univ.inf' (@Finset.univ_nonempty α _ hα) (fun i ↦ fracDomaticNumber (H i)))
    ?_ ?_ ?_ ι ‹Nonempty ι› W G
  · intro α β _ e ih hβ U _ _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let ⟨b₀⟩ := hβ
    have hα : Nonempty α := ⟨e.symm b₀⟩
    have heq := fracDomaticNumber_eq_of_iso
      (SimpleGraph.sigmaGraphCongrIso e fun i ↦ (Iso.refl : H (e i) ≃g H (e i)))
    rw [← heq, ih hα (fun i ↦ U (e i)) (fun i ↦ H (e i))]
    refine le_antisymm (Finset.le_inf' _ _ fun b _ ↦ ?_) (Finset.le_inf' _ _ fun a _ ↦ ?_)
    · have hle := Finset.inf'_le (fun a : α ↦ fracDomaticNumber (H (e a)))
        (Finset.mem_univ (e.symm b))
      rwa [e.apply_symm_apply] at hle
    · exact Finset.inf'_le (fun b : β ↦ fracDomaticNumber (H b)) (Finset.mem_univ (e a))
  · intro hne; exact isEmptyElim (Classical.choice hne)
  · intro α _ ih _ U _ _ H
    rcases isEmpty_or_nonempty α with hE | hne
    · rw [fracDomaticNumber_eq_of_iso (SimpleGraph.sigmaGraphUniqueIso H)]
      refine le_antisymm (Finset.le_inf' _ _ fun x _ ↦ ?_)
        (Finset.inf'_le _ (Finset.mem_univ default))
      rw [Unique.eq_default x]
    · have : Nonempty (Σ i : α, U (some i)) :=
        let ⟨a⟩ := hne; let ⟨u⟩ := ‹∀ i, Nonempty (U i)› (some a); ⟨⟨a, u⟩⟩
      rw [fracDomaticNumber_eq_of_iso (SimpleGraph.sigmaGraphOptionIso H), fracDomaticNumber_sum,
        ih hne (fun i ↦ U (some i)) (fun i ↦ H (some i))]
      refine le_antisymm (Finset.le_inf' _ _ fun x _ ↦ ?_) ?_
      · cases x with
        | none => exact min_le_left _ _
        | some a =>
          exact (min_le_right _ _).trans
            (Finset.inf'_le (fun i : α ↦ fracDomaticNumber (H (some i))) (Finset.mem_univ a))
      · refine le_min (Finset.inf'_le _ (Finset.mem_univ none)) (Finset.le_inf' _ _ fun a _ ↦ ?_)
        exact Finset.inf'_le _ (Finset.mem_univ (some a))

/-- Connected-component minimum formula: the fractional domatic number of a nonempty finite graph
equals the minimum of the fractional domatic numbers of its connected components. -/
theorem fracDomaticNumber_eq_inf'_connectedComponents {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    fracDomaticNumber G =
      Finset.univ.inf' Finset.univ_nonempty
        (fun C : G.ConnectedComponent ↦ fracDomaticNumber C.toSimpleGraph) := by
  have : ∀ C : G.ConnectedComponent, Nonempty C := fun C ↦ C.nonempty_supp.to_subtype
  rw [fracDomaticNumber_eq_of_iso G.connectedComponentSigmaIso, fracDomaticNumber_sigmaGraph]

/-- On any nonempty finite graph `G`, `c < fracDomaticNumber G` holds if and only if
`c < fracDomaticNumber C.toSimpleGraph` for every connected component `C` of `G`. -/
theorem lt_fracDomaticNumber_iff_forall_connectedComponent {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {c : ℝ} :
    c < fracDomaticNumber G ↔
      ∀ C : G.ConnectedComponent, c < fracDomaticNumber C.toSimpleGraph := by
  classical
  cases nonempty_fintype V
  rw [fracDomaticNumber_eq_inf'_connectedComponents, Finset.lt_inf'_iff]; simp

/-! ### 5. Additivity, `(x, y)`-Nice Configurations, Binary Paths, and Gap Conjecture -/

/-- Disjoint union (multiset sum) of a `(k, s)`-configuration and a `(p, q)`-configuration is a
`(k + p, s + q)`-configuration. -/
theorem IsConfig.add {V : Type*} {G : SimpleGraph V} {k s p q : ℕ} {D₁ D₂ : Multiset (Finset V)}
    (h₁ : IsConfig G k s D₁) (h₂ : IsConfig G p q D₂) :
    IsConfig G (k + p) (s + q) (D₁ + D₂) := by
  refine ⟨by have := h₁.one_le; omega, by simp [h₁.card_eq, h₂.card_eq], fun S hS ↦ ?_, fun v ↦ ?_⟩
  · rcases Multiset.mem_add.mp hS with hS₁ | hS₂
    exacts [h₁.isDominatingSet hS₁, h₂.isDominatingSet hS₂]
  · rw [vertexCoverCount_add]
    exact Nat.add_le_add (h₁.vertexCoverCount_le v) (h₂.vertexCoverCount_le v)

lemma AdmitsConfig.add {V : Type*} {G : SimpleGraph V} {k s p q : ℕ}
    (h₁ : AdmitsConfig G k s) (h₂ : AdmitsConfig G p q) : AdmitsConfig G (k + p) (s + q) :=
  let ⟨D₁, hD₁⟩ := h₁; let ⟨D₂, hD₂⟩ := h₂; ⟨D₁ + D₂, hD₁.add hD₂⟩

/-- Duplicating every set in a `(2k + 1, k)`-configuration and adjoining one dominating finset `S`
produces a `(2(2k + 1) + 1, 2k + 1)`-configuration. -/
theorem IsConfig.nsmul_two_add_singleton {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {D : Multiset (Finset V)} (hD : IsConfig G (2 * k + 1) k D) {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) :
    IsConfig G (2 * (2 * k + 1) + 1) (2 * k + 1) (2 • D + {S}) := by
  refine ⟨by omega, by simp [hD.card_eq], fun T hT ↦ ?_, fun v ↦ ?_⟩
  · rcases Multiset.mem_add.mp hT with hT₁ | hT₂
    · exact hD.isDominatingSet (Multiset.mem_of_mem_nsmul hT₁)
    · exact (Multiset.mem_singleton.mp hT₂) ▸ hS
  · classical
    rw [vertexCoverCount_add, vertexCoverCount_nsmul, vertexCoverCount_singleton]
    have hv := hD.vertexCoverCount_le v
    split_ifs <;> omega

/-- If `fracDomaticNumber G > 2` on a nonempty finite graph `G`, then `G` admits a
`(2k + 1, k)`-configuration for every sufficiently large `k`. -/
theorem exists_forall_admitsConfig_two_mul_add_one {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (h : 2 < fracDomaticNumber G) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, AdmitsConfig G (2 * k + 1) k := by
  obtain ⟨p, q, hq1, h_adm, h_eq⟩ := exists_isConfig_fracDomaticNumber_eq G
  have hp_gt : 2 * q + 1 ≤ p := by
    rw [h_eq, lt_div_iff₀ (by positivity)] at h
    have : 2 * q < p := by exact_mod_cast h
    omega
  have hbase : AdmitsConfig G (2 * q + 1) q := h_adm.of_le_left (by omega) hp_gt
  have hiso : ∀ v : V, ¬G.IsIsolated v := fun v hv ↦ by
    linarith [fracDomaticNumber_eq_one_of_exists_isIsolated ⟨v, hv⟩]
  have htwo : AdmitsConfig G 2 1 := admitsConfig_two_one_of_forall_not_isIsolated hiso
  refine ⟨q, hq1, fun k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact hbase
  · convert hbase.add (htwo.nsmul (m := k - q) (by omega)) using 1 <;> omega

/-- Submultiset $\mathcal{D}_x = \{S \in D : x \in S \wedge y \notin S\}$. -/
noncomputable def configOnlyLeft {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    Multiset (Finset V) := by classical exact D.filter fun S ↦ x ∈ S ∧ y ∉ S

/-- Submultiset $\mathcal{D}_y = \{S \in D : x \notin S \wedge y \in S\}$. -/
noncomputable def configOnlyRight {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    Multiset (Finset V) := by classical exact D.filter fun S ↦ x ∉ S ∧ y ∈ S

/-- Submultiset $\mathcal{D}_{xy} = \{S \in D : x \in S \wedge y \in S\}$. -/
noncomputable def configBoth {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    Multiset (Finset V) := by classical exact D.filter fun S ↦ x ∈ S ∧ y ∈ S

/-- Submultiset $\mathcal{D}_{\overline{xy}} = \{S \in D : x \notin S \wedge y \notin S\}$. -/
noncomputable def configNeither {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    Multiset (Finset V) := by classical exact D.filter fun S ↦ x ∉ S ∧ y ∉ S

lemma configOnlyLeft_def {V : Type*} [DecidableEq V] (D : Multiset (Finset V)) (x y : V) :
    configOnlyLeft D x y = D.filter fun S ↦ x ∈ S ∧ y ∉ S := by
  classical rw [configOnlyLeft]; congr!

lemma configOnlyRight_def {V : Type*} [DecidableEq V] (D : Multiset (Finset V)) (x y : V) :
    configOnlyRight D x y = D.filter fun S ↦ x ∉ S ∧ y ∈ S := by
  classical rw [configOnlyRight]; congr!

lemma configBoth_def {V : Type*} [DecidableEq V] (D : Multiset (Finset V)) (x y : V) :
    configBoth D x y = D.filter fun S ↦ x ∈ S ∧ y ∈ S := by
  classical rw [configBoth]; congr!

lemma configNeither_def {V : Type*} [DecidableEq V] (D : Multiset (Finset V)) (x y : V) :
    configNeither D x y = D.filter fun S ↦ x ∉ S ∧ y ∉ S := by
  classical rw [configNeither]; congr!

@[simp]
lemma mem_configOnlyLeft {V : Type*} {D : Multiset (Finset V)} {x y : V} {S : Finset V} :
    S ∈ configOnlyLeft D x y ↔ S ∈ D ∧ x ∈ S ∧ y ∉ S := by classical simp [configOnlyLeft]

@[simp]
lemma mem_configOnlyRight {V : Type*} {D : Multiset (Finset V)} {x y : V} {S : Finset V} :
    S ∈ configOnlyRight D x y ↔ S ∈ D ∧ x ∉ S ∧ y ∈ S := by classical simp [configOnlyRight]

@[simp]
lemma mem_configBoth {V : Type*} {D : Multiset (Finset V)} {x y : V} {S : Finset V} :
    S ∈ configBoth D x y ↔ S ∈ D ∧ x ∈ S ∧ y ∈ S := by classical simp [configBoth]

@[simp]
lemma mem_configNeither {V : Type*} {D : Multiset (Finset V)} {x y : V} {S : Finset V} :
    S ∈ configNeither D x y ↔ S ∈ D ∧ x ∉ S ∧ y ∉ S := by classical simp [configNeither]

/-- Partition of a multiset `D` into the four membership classes with respect to `(x, y)`. -/
theorem eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither
    {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    D = configOnlyLeft D x y + configOnlyRight D x y + configBoth D x y + configNeither D x y := by
  classical
  ext S
  simp only [Multiset.count_add, configOnlyLeft_def, configOnlyRight_def, configBoth_def,
    configNeither_def, Multiset.count_filter]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

lemma card_eq_sum_configParts {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    D.card = (configOnlyLeft D x y).card + (configOnlyRight D x y).card +
      (configBoth D x y).card + (configNeither D x y).card := by
  conv_lhs => rw [eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither D x y]
  simp [Nat.add_assoc]

lemma vertexCoverCount_left_eq_card_configOnlyLeft_add_configBoth
    {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    vertexCoverCount D x = (configOnlyLeft D x y).card + (configBoth D x y).card := by
  classical
  conv_lhs => rw [eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither D x y]
  have h1 : vertexCoverCount (configOnlyLeft D x y) x = (configOnlyLeft D x y).card := by
    rw [vertexCoverCount_def, Multiset.filter_eq_self.mpr fun S hS ↦ (mem_configOnlyLeft.mp hS).2.1]
  have h2 : vertexCoverCount (configOnlyRight D x y) x = 0 := by
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun S hS ↦ (mem_configOnlyRight.mp hS).2.1
  have h3 : vertexCoverCount (configBoth D x y) x = (configBoth D x y).card := by
    rw [vertexCoverCount_def, Multiset.filter_eq_self.mpr fun S hS ↦ (mem_configBoth.mp hS).2.1]
  have h4 : vertexCoverCount (configNeither D x y) x = 0 := by
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun S hS ↦ (mem_configNeither.mp hS).2.1
  simp [h1, h2, h3, h4]

lemma vertexCoverCount_right_eq_card_configOnlyRight_add_configBoth
    {V : Type*} (D : Multiset (Finset V)) (x y : V) :
    vertexCoverCount D y = (configOnlyRight D x y).card + (configBoth D x y).card := by
  classical
  conv_lhs => rw [eq_configOnlyLeft_add_configOnlyRight_add_configBoth_add_configNeither D x y]
  have h1 : vertexCoverCount (configOnlyLeft D x y) y = 0 := by
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun S hS ↦ (mem_configOnlyLeft.mp hS).2.2
  have h2 : vertexCoverCount (configOnlyRight D x y) y = (configOnlyRight D x y).card := by
    rw [vertexCoverCount_def,
      Multiset.filter_eq_self.mpr fun S hS ↦ (mem_configOnlyRight.mp hS).2.2]
  have h3 : vertexCoverCount (configBoth D x y) y = (configBoth D x y).card := by
    rw [vertexCoverCount_def, Multiset.filter_eq_self.mpr fun S hS ↦ (mem_configBoth.mp hS).2.2]
  have h4 : vertexCoverCount (configNeither D x y) y = 0 := by
    rw [vertexCoverCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun S hS ↦ (mem_configNeither.mp hS).2.2
  simp [h1, h2, h3, h4]

/-- A `(2r + 1, r)`-configuration `D` of `G` is `(x, y)`-nice if `x ≠ y`, each of `x` and `y`
belongs to exactly `r` sets in `D`, and `configOnlyLeft D x y`, `configOnlyRight D x y`, and
`configBoth D x y` are all nonempty. -/
def IsXYNice {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) (D : Multiset (Finset V)) : Prop :=
  x ≠ y ∧ IsConfig G (2 * r + 1) r D ∧ vertexCoverCount D x = r ∧ vertexCoverCount D y = r ∧
    configOnlyLeft D x y ≠ 0 ∧ configOnlyRight D x y ≠ 0 ∧ configBoth D x y ≠ 0

lemma isXYNice_def {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) (D : Multiset (Finset V)) :
    IsXYNice G x y r D = (x ≠ y ∧ IsConfig G (2 * r + 1) r D ∧ vertexCoverCount D x = r ∧
      vertexCoverCount D y = r ∧ configOnlyLeft D x y ≠ 0 ∧ configOnlyRight D x y ≠ 0 ∧
      configBoth D x y ≠ 0) := rfl

@[simp, grind =]
lemma isXYNice_iff {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) (D : Multiset (Finset V)) :
    IsXYNice G x y r D ↔ x ≠ y ∧ IsConfig G (2 * r + 1) r D ∧ vertexCoverCount D x = r ∧
      vertexCoverCount D y = r ∧ configOnlyLeft D x y ≠ 0 ∧ configOnlyRight D x y ≠ 0 ∧
      configBoth D x y ≠ 0 := Iff.rfl

/-- `G` admits an `(x, y)`-nice `(2r + 1, r)`-configuration. -/
def AdmitsXYNice {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) : Prop :=
  ∃ D : Multiset (Finset V), IsXYNice G x y r D

lemma admitsXYNice_def {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) :
    AdmitsXYNice G x y r = ∃ D : Multiset (Finset V), IsXYNice G x y r D := rfl

@[simp, grind =]
lemma admitsXYNice_iff {V : Type*} (G : SimpleGraph V) (x y : V) (r : ℕ) :
    AdmitsXYNice G x y r ↔ ∃ D : Multiset (Finset V), IsXYNice G x y r D := Iff.rfl

/-- Set of internal vertices of a walk `p : G.Walk u v` (all vertices in `p.support` distinct from
both endpoints `u` and `v`). -/
def internalSupport {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Set V :=
  {w : V | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}

lemma internalSupport_def {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    internalSupport p = {w : V | w ∈ p.support ∧ w ≠ u ∧ w ≠ v} := rfl

@[simp, grind =]
lemma mem_internalSupport {V : Type*} {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) :
    w ∈ internalSupport p ↔ w ∈ p.support ∧ w ≠ u ∧ w ≠ v := Iff.rfl

lemma left_notMem_internalSupport {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    u ∉ internalSupport p := fun h ↦ h.2.1 rfl

lemma right_notMem_internalSupport {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    v ∉ internalSupport p := fun h ↦ h.2.2 rfl

@[simp]
lemma internalSupport_nil {V : Type*} {G : SimpleGraph V} (u : V) :
    internalSupport (Walk.nil : G.Walk u u) = ∅ := by
  ext w; simp

/-- A walk `p : G.Walk u v` is a binary path in `G` if `p` is a simple path and every internal
vertex of `p` has degree `2` in `G`. -/
def IsBinaryPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ w ∈ internalSupport p, (G.neighborSet w).ncard = 2

lemma isBinaryPath_def {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    IsBinaryPath G p = (p.IsPath ∧ ∀ w ∈ internalSupport p, (G.neighborSet w).ncard = 2) := rfl

@[simp, grind =]
lemma isBinaryPath_iff {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    IsBinaryPath G p ↔ p.IsPath ∧ ∀ w ∈ internalSupport p, (G.neighborSet w).ncard = 2 := Iff.rfl

lemma IsBinaryPath.isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsBinaryPath G p) : p.IsPath := hp.1

lemma IsBinaryPath.ncard_neighborSet_eq_two {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : IsBinaryPath G p) (hw : w ∈ internalSupport p) :
    (G.neighborSet w).ncard = 2 := hp.2 w hw

lemma isBinaryPath_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) :
    IsBinaryPath G p ↔ p.IsPath ∧ ∀ w ∈ internalSupport p, G.degree w = 2 := by
  have hdeg : ∀ w : V, (G.neighborSet w).ncard = G.degree w := fun w ↦ by
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def,
      Set.ncard_eq_toFinset_card']
  simp [isBinaryPath_iff, hdeg]

lemma IsBinaryPath.degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} {p : G.Walk u v} (hp : IsBinaryPath G p) (hw : w ∈ internalSupport p) :
    G.degree w = 2 := ((isBinaryPath_iff_degree G p).mp hp).2 w hw

lemma isBinaryPath_nil {V : Type*} (G : SimpleGraph V) (u : V) :
    IsBinaryPath G (Walk.nil : G.Walk u u) := by simp

lemma IsBinaryPath.reverse {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsBinaryPath G p) : IsBinaryPath G p.reverse := by
  refine ⟨hp.1.reverse, fun w hw ↦ hp.2 w ?_⟩
  simp only [mem_internalSupport, Walk.support_reverse, List.mem_reverse] at hw ⊢
  exact ⟨hw.1, hw.2.2, hw.2.1⟩

/-- Fractional domatic gap conjecture of Gadouleau, Harms, Mertzios, and Zamaraev
(`arXiv:2302.11668`): every nonempty finite simple graph whose fractional domatic number is
strictly greater than `2` has fractional domatic number at least `7 / 3`. -/
def FractionalDomaticGapConjecture : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    2 < fracDomaticNumber G → (7 : ℝ) / 3 ≤ fracDomaticNumber G

lemma fractionalDomaticGapConjecture_def :
    FractionalDomaticGapConjecture =
      ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
        2 < fracDomaticNumber G → (7 : ℝ) / 3 ≤ fracDomaticNumber G := rfl

@[simp, grind =]
lemma fractionalDomaticGapConjecture_iff :
    FractionalDomaticGapConjecture ↔
      ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
        2 < fracDomaticNumber G → (7 : ℝ) / 3 ≤ fracDomaticNumber G := Iff.rfl

end Papers.arxiv_2302_11668
