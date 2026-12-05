module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Basic Definitions and Probabilistic Infrastructure for Jaccard Indices of Random Graphs

This module establishes the foundational combinatorial quantities and finite-sample probabilistic
infrastructure for the Erdős–Rényi random graph `G(Fin n, p) := SimpleGraph.binomialRandom
(Fin n) p`, formalized under standard Lean axioms.

## Main declarations

- **Graph indicators and neighbor counts**: `edgeInd` ($I_{ij}$), `commonNeighborFinset`,
  `unionNeighborFinset`, `pairCommonCount` ($S_{ij}^{(n)}$), `pairUnionCount` ($T_{ij}^{(n)}$),
  matrix-indicator sum identities, inclusion and cardinality bounds, and permutation equivariance.
- **Pairwise and average Jaccard indices**: `pairJaccardIndex` ($J_{ij}^{(n)}$),
  `avgJaccardIndex` ($J_n$), `[0, 1]` bounds, symmetry, and permutation equivariance.
- **Centered pair contributions and subgraph counts**: `centeredPairContrib` ($V_{ij,k}$),
  `edgeCount` ($P_{1,n}$), `twoPathCount` ($P_{2,n}$), and linear-combination identities.
- **Probabilistic infrastructure under `G(Fin n, p)`**: measurability and integrability, pairwise
  identical distributions (`identDistrib_pairJaccardIndex`), disjoint edge-block independence
  (`iIndepFun_inter_edgeSet_binomialRandom`, `indepFun_inter_edgeSet_binomialRandom`,
  `iIndepFun_of_disjoint_edgeSet_blocks`), exact binomial laws (`hasLaw_pairCommonCount_binomial`,
  `hasLaw_pairUnionCount_binomial`), independent edge-pair and centered contribution families
  (`iIndepFun_edge_pair_binomialRandom`, `iIndepFun_centeredPairContrib_binomialRandom`) with mean
  `0` and variance `2 * p ^ 2 * (1 - p) * (2 - p)`, and i.i.d. upper-triangular edge indicators
  (`iIndepFun_edgeInd_upperPairs`).

## Source correspondence

`main.tex`:
- Section 2: `edgeInd`, `commonNeighborFinset`,
  `unionNeighborFinset`, `pairCommonCount`, `pairUnionCount`, `pairJaccardIndex`,
  `hasLaw_pairCommonCount_binomial`, `hasLaw_pairUnionCount_binomial`,
  `identDistrib_pairJaccardIndex`.
- Section 2.2: `centeredPairContrib`, `iIndepFun_edge_pair_binomialRandom`,
  `iIndepFun_centeredPairContrib_binomialRandom`, `integral_centeredPairContrib`,
  `variance_centeredPairContrib`.
- Section 3 (`\label{Jndef}` and `P_{1,n}`, `P_{2,n}`): `avgJaccardIndex`, `edgeCount`,
  `twoPathCount`, `iIndepFun_edgeInd_upperPairs`, `integral_edgeCount`, `variance_edgeCount`,
  `integral_twoPathCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

/-! ### 1. Edge indicators and neighbor counts -/

section Combinatorial

/-- The edge indicator $I_{ij}$ of vertices `i` and `j` in a simple graph `G` on `Fin n`, taking
value `1` when `G.Adj i j` and `0` otherwise. -/
noncomputable def edgeInd {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  let _ := Classical.propDecidable
  if G.Adj i j then 1 else 0

/-- Definitional unfolding of `edgeInd` with an explicit decidability instance. -/
theorem edgeInd_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n)
    [Decidable (G.Adj i j)] :
    edgeInd G i j = if G.Adj i j then 1 else 0 := by
  classical
  rw [edgeInd]
  by_cases h : G.Adj i j <;> simp [h]

@[simp]
theorem edgeInd_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} (h : G.Adj i j) :
    edgeInd G i j = 1 := by
  classical
  simp [edgeInd_def, h]

@[simp]
theorem edgeInd_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} (h : ¬ G.Adj i j) :
    edgeInd G i j = 0 := by
  classical
  simp [edgeInd_def, h]

theorem edgeInd_eq_one_iff {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} :
    edgeInd G i j = 1 ↔ G.Adj i j := by
  by_cases h : G.Adj i j <;> simp [h]

theorem edgeInd_eq_zero_iff {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} :
    edgeInd G i j = 0 ↔ ¬ G.Adj i j := by
  by_cases h : G.Adj i j <;> simp [h]

theorem edgeInd_eq_indicator {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j =
      ({G' : SimpleGraph (Fin n) | G'.Adj i j} : Set (SimpleGraph (Fin n))).indicator
        (fun _ ↦ (1 : ℝ)) G := by
  by_cases h : G.Adj i j <;> simp [h]

theorem edgeInd_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : edgeInd G i i = 0 :=
  edgeInd_of_not_adj (G.loopless.irrefl i)

theorem edgeInd_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j = edgeInd G j i := by
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
    simp [h, h']

@[simp] theorem edgeInd_sq {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j ^ 2 = edgeInd G i j := by by_cases h : G.Adj i j <;> simp [h]

@[simp] theorem edgeInd_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j * edgeInd G i j = edgeInd G i j := by
  simpa [sq] using edgeInd_sq G i j

@[simp] theorem edgeInd_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ edgeInd G i j := by by_cases h : G.Adj i j <;> simp [h]

@[simp] theorem edgeInd_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j ≤ 1 := by by_cases h : G.Adj i j <;> simp [h]

@[simp] theorem edgeInd_mem_zero_one {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j = 0 ∨ edgeInd G i j = 1 := by by_cases h : G.Adj i j <;> simp [h]

theorem edgeInd_comap {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m → Fin n) (i j : Fin m) :
    edgeInd (G.comap f) i j = edgeInd G (f i) (f j) := by
  by_cases h : G.Adj (f i) (f j) <;> simp [h]

theorem max_edgeInd_eq {n : ℕ} (G : SimpleGraph (Fin n)) (i j k : Fin n) :
    max (edgeInd G i k) (edgeInd G j k) =
      edgeInd G i k + edgeInd G j k - edgeInd G i k * edgeInd G j k := by
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]

theorem max_edgeInd_eq_one_iff {n : ℕ} {G : SimpleGraph (Fin n)} {i j k : Fin n} :
    max (edgeInd G i k) (edgeInd G j k) = 1 ↔ G.Adj i k ∨ G.Adj j k := by
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]

theorem max_edgeInd_eq_zero_iff {n : ℕ} {G : SimpleGraph (Fin n)} {i j k : Fin n} :
    max (edgeInd G i k) (edgeInd G j k) = 0 ↔ ¬ G.Adj i k ∧ ¬ G.Adj j k := by
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]

/-- The finset of common neighbors ${\cal N}_i \cap {\cal N}_j$ of `i` and `j` in `G`. -/
noncomputable def commonNeighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Finset (Fin n) :=
  let _ := Classical.decRel G.Adj
  G.neighborFinset i ∩ G.neighborFinset j

/-- Definitional unfolding of `commonNeighborFinset` for any `Fintype` neighbor instances. -/
theorem commonNeighborFinset_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    commonNeighborFinset G i j = G.neighborFinset i ∩ G.neighborFinset j := by
  classical
  ext k
  simp [commonNeighborFinset]

@[simp, grind =]
theorem mem_commonNeighborFinset {n : ℕ} {G : SimpleGraph (Fin n)} {i j k : Fin n} :
    k ∈ commonNeighborFinset G i j ↔ G.Adj i k ∧ G.Adj j k := by
  classical
  simp [commonNeighborFinset]

theorem coe_commonNeighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (commonNeighborFinset G i j : Set (Fin n)) = G.neighborSet i ∩ G.neighborSet j := by
  ext k
  simp

theorem commonNeighborFinset_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    commonNeighborFinset G i j = commonNeighborFinset G j i := by
  ext k
  simp [and_comm]

/-- The union neighborhood finset ${\cal N}_{ij}$ of vertices `k ≠ i, j` adjacent to at least
one of `i` or `j` in `G`. -/
noncomputable def unionNeighborFinset {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Finset (Fin n) :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j ∧ (G.Adj i k ∨ G.Adj j k)

/-- Definitional unfolding of `unionNeighborFinset` for any `DecidableRel G.Adj`. -/
theorem unionNeighborFinset_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n)
    [DecidableRel G.Adj] :
    unionNeighborFinset G i j =
      Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j ∧ (G.Adj i k ∨ G.Adj j k) := by
  classical
  ext k
  simp [unionNeighborFinset]

@[simp, grind =]
theorem mem_unionNeighborFinset {n : ℕ} {G : SimpleGraph (Fin n)} {i j k : Fin n} :
    k ∈ unionNeighborFinset G i j ↔ k ≠ i ∧ k ≠ j ∧ (G.Adj i k ∨ G.Adj j k) := by
  classical
  simp [unionNeighborFinset]

theorem unionNeighborFinset_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    unionNeighborFinset G i j = unionNeighborFinset G j i := by
  ext k
  simp only [mem_unionNeighborFinset]
  tauto

theorem commonNeighborFinset_subset_unionNeighborFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (i j : Fin n) :
    commonNeighborFinset G i j ⊆ unionNeighborFinset G i j := by
  intro k hk
  rw [mem_commonNeighborFinset] at hk
  exact mem_unionNeighborFinset.mpr
    ⟨(G.ne_of_adj hk.1).symm, (G.ne_of_adj hk.2).symm, Or.inl hk.1⟩

/-- The common-neighbor count $S_{ij}^{(n)} = |{\cal N}_i \cap {\cal N}_j|$. -/
noncomputable def pairCommonCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℕ :=
  (commonNeighborFinset G i j).card

theorem pairCommonCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairCommonCount G i j = (commonNeighborFinset G i j).card := rfl

theorem pairCommonCount_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairCommonCount G i j = (G.neighborSet i ∩ G.neighborSet j).ncard := by
  rw [pairCommonCount_def, ← Set.ncard_coe_finset, coe_commonNeighborFinset]

theorem pairCommonCount_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairCommonCount G i j = pairCommonCount G j i := by
  rw [pairCommonCount_def, commonNeighborFinset_comm, pairCommonCount_def]

theorem pairCommonCount_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    pairCommonCount (G.comap π) i j = pairCommonCount G (π i) (π j) := by
  refine Finset.card_bij (fun k _ ↦ π k) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
  · intro k hk
    rw [mem_commonNeighborFinset] at hk ⊢
    exact hk
  · intro w hw
    rw [mem_commonNeighborFinset] at hw
    refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
    rw [mem_commonNeighborFinset]
    simpa using hw

/-- The union-neighborhood count $T_{ij}^{(n)} = |{\cal N}_{ij}|$. -/
noncomputable def pairUnionCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℕ :=
  (unionNeighborFinset G i j).card

theorem pairUnionCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairUnionCount G i j = (unionNeighborFinset G i j).card := rfl

theorem pairUnionCount_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairUnionCount G i j = pairUnionCount G j i := by
  rw [pairUnionCount_def, unionNeighborFinset_comm, pairUnionCount_def]

theorem pairUnionCount_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    pairUnionCount (G.comap π) i j = pairUnionCount G (π i) (π j) := by
  refine Finset.card_bij (fun k _ ↦ π k) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
  · intro k hk
    rw [mem_unionNeighborFinset] at hk ⊢
    exact ⟨fun h ↦ hk.1 (π.injective h), fun h ↦ hk.2.1 (π.injective h), hk.2.2⟩
  · intro w hw
    rw [mem_unionNeighborFinset] at hw
    refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
    rw [mem_unionNeighborFinset]
    refine ⟨fun h ↦ hw.1 (by simpa using congrArg π h),
      fun h ↦ hw.2.1 (by simpa using congrArg π h), ?_⟩
    simpa using hw.2.2

theorem pairCommonCount_le_pairUnionCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairCommonCount G i j ≤ pairUnionCount G i j :=
  Finset.card_le_card (commonNeighborFinset_subset_unionNeighborFinset G i j)

private lemma filter_ne_ne_eq_erase_erase {n : ℕ} (i j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j) = (Finset.univ.erase i).erase j := by
  ext k
  simp [and_comm]

theorem card_filter_ne_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    #(Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j) = n - 2 := by
  rw [filter_ne_ne_eq_erase_erase]
  have hjU : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma card_subtype_ne_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {k : Fin n // k ≠ i ∧ k ≠ j} = n - 2 := by
  let e : {k : Fin n // k ≠ i ∧ k ≠ j} ≃
      {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_filter_ne_ne hij]

theorem pairUnionCount_le {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    pairUnionCount G i j ≤ n - 2 := by
  rw [pairUnionCount_def, ← card_filter_ne_ne hij]
  refine Finset.card_le_card fun k hk ↦ ?_
  rw [mem_unionNeighborFinset] at hk
  simp [hk.1, hk.2.1]

theorem cast_pairCommonCount_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (pairCommonCount G i j : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), edgeInd G i k * edgeInd G j k := by
  classical
  have hsub : commonNeighborFinset G i j =
      (Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j).filter (fun k ↦ G.Adj i k ∧ G.Adj j k) := by
    ext k
    simp only [mem_commonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨⟨(G.ne_of_adj h.1).symm, (G.ne_of_adj h.2).symm⟩, h⟩, fun h ↦ h.2⟩
  rw [pairCommonCount_def, hsub, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]

theorem cast_pairUnionCount_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (pairUnionCount G i j : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        max (edgeInd G i k) (edgeInd G j k) := by
  classical
  have hsub : unionNeighborFinset G i j =
      (Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j).filter (fun k ↦ G.Adj i k ∨ G.Adj j k) := by
    ext k
    simp [and_assoc]
  rw [pairUnionCount_def, hsub, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]

/-! ### 2. Pairwise and average Jaccard indices -/

private lemma two_sub_coe_pos (p : unitInterval) : 0 < 2 - (p : ℝ) := by
  linarith [p.2.2]

private lemma two_sub_coe_ne_zero (p : unitInterval) : 2 - (p : ℝ) ≠ 0 :=
  (two_sub_coe_pos p).ne'

private lemma coe_div_two_sub_nonneg (p : unitInterval) : 0 ≤ (p : ℝ) / (2 - (p : ℝ)) :=
  div_nonneg p.2.1 (two_sub_coe_pos p).le

private lemma coe_div_two_sub_le_one (p : unitInterval) : (p : ℝ) / (2 - (p : ℝ)) ≤ 1 := by
  rw [div_le_one (two_sub_coe_pos p)]
  linarith [p.2.2]

/-- The Jaccard index $J_{ij}^{(n)}$ of vertices `i` and `j` in `G` with fallback convention
`p / (2 - p)` when the union neighborhood is empty (`pairUnionCount G i j = 0`). -/
noncomputable def pairJaccardIndex {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : ℝ :=
  if pairUnionCount G i j = 0 then (p : ℝ) / (2 - (p : ℝ))
  else (pairCommonCount G i j : ℝ) / (pairUnionCount G i j : ℝ)

theorem pairJaccardIndex_def {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairJaccardIndex p G i j =
      if pairUnionCount G i j = 0 then (p : ℝ) / (2 - (p : ℝ))
      else (pairCommonCount G i j : ℝ) / (pairUnionCount G i j : ℝ) := rfl

@[simp]
theorem pairJaccardIndex_of_pairUnionCount_eq_zero {n : ℕ} (p : unitInterval)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (h : pairUnionCount G i j = 0) :
    pairJaccardIndex p G i j = (p : ℝ) / (2 - (p : ℝ)) := by
  rw [pairJaccardIndex_def, ite_eq_left h]

theorem pairJaccardIndex_of_pairUnionCount_ne_zero {n : ℕ} (p : unitInterval)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (h : pairUnionCount G i j ≠ 0) :
    pairJaccardIndex p G i j = (pairCommonCount G i j : ℝ) / (pairUnionCount G i j : ℝ) := by
  rw [pairJaccardIndex_def, ite_eq_right h]

theorem pairJaccardIndex_nonneg {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : 0 ≤ pairJaccardIndex p G i j := by
  rw [pairJaccardIndex_def]
  split_ifs
  · exact coe_div_two_sub_nonneg p
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pairJaccardIndex_le_one {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : pairJaccardIndex p G i j ≤ 1 := by
  rw [pairJaccardIndex_def]
  split_ifs with h
  · exact coe_div_two_sub_le_one p
  · have hpos : (0 : ℝ) < (pairUnionCount G i j : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast pairCommonCount_le_pairUnionCount G i j

theorem pairJaccardIndex_comm {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) :
    pairJaccardIndex p G i j = pairJaccardIndex p G j i := by
  simp [pairJaccardIndex_def, pairCommonCount_comm, pairUnionCount_comm]

theorem pairJaccardIndex_comap_perm {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairJaccardIndex p (G.comap π) i j = pairJaccardIndex p G (π i) (π j) := by
  simp [pairJaccardIndex_def, pairCommonCount_comap_perm, pairUnionCount_comap_perm]

theorem pairJaccardIndex_sub_eq {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) :
    pairJaccardIndex p G i j - (p : ℝ) / (2 - (p : ℝ)) =
      ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ)) /
        ((2 - (p : ℝ)) * (pairUnionCount G i j : ℝ)) := by
  by_cases h : pairUnionCount G i j = 0
  · have hs : pairCommonCount G i j = 0 :=
      Nat.eq_zero_of_le_zero (h ▸ pairCommonCount_le_pairUnionCount G i j)
    simp [h, hs]
  · rw [pairJaccardIndex_of_pairUnionCount_ne_zero p h]
    have hT : (pairUnionCount G i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    have hp2 : 2 - (p : ℝ) ≠ 0 := two_sub_coe_ne_zero p
    field_simp

/-- The average Jaccard index $J_n$ over all unordered pairs `i < j` of vertices in `Fin n`. -/
noncomputable def avgJaccardIndex (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) : ℝ :=
  (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j

theorem avgJaccardIndex_def (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    avgJaccardIndex n p G =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j := rfl

private def sym2MinMax {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  Sym2.lift ⟨fun a b ↦ (min a b, max a b), fun a b ↦ by simp [min_comm, max_comm]⟩ e

private lemma sym2MinMax_mk {n : ℕ} (a b : Fin n) :
    sym2MinMax s(a, b) = (min a b, max a b) := rfl

private def upperPairEquivNonDiag (n : ℕ) :
    {p : Fin n × Fin n // p.1 < p.2} ≃ {e : Sym2 (Fin n) // ¬ e.IsDiag} where
  toFun p := ⟨s(p.1.1, p.1.2), Sym2.mk_isDiag_iff.not.mpr p.2.ne⟩
  invFun e := ⟨sym2MinMax e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he
    rw [sym2MinMax_mk]
    exact min_lt_max.mpr hab⟩
  left_inv p := by
    ext
    · simp [sym2MinMax_mk, min_eq_left p.2.le]
    · simp [sym2MinMax_mk, max_eq_right p.2.le]
  right_inv e := by
    ext x
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    dsimp [sym2MinMax_mk]
    rcases le_total a b with hab | hba
    · simp [min_eq_left hab, max_eq_right hab]
    · simp [min_eq_right hba, max_eq_left hba, Sym2.eq_swap]

theorem card_upperPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_congr (upperPairEquivNonDiag n), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

theorem sum_lt_eq_sum_upperPairs {β : Type*} [AddCommMonoid β] {n : ℕ}
    (f : Fin n → Fin n → β) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∑ e : {p : Fin n × Fin n // p.1 < p.2}, f e.1.1 e.1.2 := by
  classical
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2 := by
    simp_rw [Finset.sum_filter]
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ if p.1 < p.2 then f p.1 p.2 else 0)]
  rw [h1, ← Finset.sum_coe_sort (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)]
  let e : {p : Fin n × Fin n // p.1 < p.2} ≃
      {p : Fin n × Fin n // p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)} :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

theorem choose_two_cast_eq (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact Nat.even_mul_pred_self n |>.two_dvd
    have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_sub hn] using hcast
    linarith

theorem avgJaccardIndex_nonneg (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    0 ≤ avgJaccardIndex n p G := by
  rw [avgJaccardIndex_def]
  refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    pairJaccardIndex_nonneg p G i j)
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity

theorem avgJaccardIndex_le_one (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    avgJaccardIndex n p G ≤ 1 := by
  rw [avgJaccardIndex_def]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub : 0 < (n : ℝ) - 1 := by linarith
    have hdenom : 0 < (n : ℝ) * ((n : ℝ) - 1) := by positivity
    have hsum : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j) ≤
        (n.choose 2 : ℝ) := by
      rw [sum_lt_eq_sum_upperPairs]
      calc ∑ e : {p : Fin n × Fin n // p.1 < p.2}, pairJaccardIndex p G e.1.1 e.1.2
          ≤ ∑ _e : {p : Fin n × Fin n // p.1 < p.2}, (1 : ℝ) :=
            Finset.sum_le_sum fun e _ ↦ pairJaccardIndex_le_one p G e.1.1 e.1.2
        _ = (n.choose 2 : ℝ) := by simp [card_upperPairs]
    calc (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j
        ≤ (2 / ((n : ℝ) * ((n : ℝ) - 1))) * (n.choose 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by
          rw [choose_two_cast_eq]
          have hne_n : (n : ℝ) ≠ 0 := by linarith
          field_simp [hne_n, hsub.ne']

/-! ### 3. Centered pair contributions and subgraph counts -/

/-- The centered vertex-pair contribution
$V_{ij,k} = (2 - p) I_{ik} I_{jk} - p (I_{ik} \vee I_{jk})$. -/
noncomputable def centeredPairContrib {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) : ℝ :=
  (2 - (p : ℝ)) * (edgeInd G i k * edgeInd G j k) -
    (p : ℝ) * max (edgeInd G i k) (edgeInd G j k)

theorem centeredPairContrib_def {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) :
    centeredPairContrib p G i j k =
      (2 - (p : ℝ)) * (edgeInd G i k * edgeInd G j k) -
        (p : ℝ) * max (edgeInd G i k) (edgeInd G j k) := rfl

theorem centeredPairContrib_comm {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) :
    centeredPairContrib p G i j k = centeredPairContrib p G j i k := by
  simp only [centeredPairContrib_def, mul_comm (edgeInd G i k), max_comm (edgeInd G i k)]

theorem centeredPairContrib_comap_perm {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (i j k : Fin n) :
    centeredPairContrib p (G.comap π) i j k = centeredPairContrib p G (π i) (π j) (π k) := by
  simp [centeredPairContrib_def, edgeInd_comap]

theorem centeredPairContrib_eq_two_mul_sub {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) :
    centeredPairContrib p G i j k =
      2 * (edgeInd G i k * edgeInd G j k) - (p : ℝ) * (edgeInd G i k + edgeInd G j k) := by
  rw [centeredPairContrib_def, max_edgeInd_eq]
  ring

theorem sum_centeredPairContrib {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), centeredPairContrib p G i j k =
      (2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
        (p : ℝ) * (pairUnionCount G i j : ℝ) := by
  simp_rw [centeredPairContrib_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← cast_pairCommonCount_eq_sum, ← cast_pairUnionCount_eq_sum]

theorem abs_centeredPairContrib_le {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j k : Fin n) : |centeredPairContrib p G i j k| ≤ 2 := by
  rw [centeredPairContrib_def]
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k
  · simp only [edgeInd_of_adj hik, edgeInd_of_adj hjk, mul_one, max_self]
    rw [show (2 - (p : ℝ)) - (p : ℝ) = 2 * (1 - (p : ℝ)) by ring,
      abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.2))]
    linarith [p.2.1]
  · simp only [edgeInd_of_adj hik, edgeInd_of_not_adj hjk, mul_zero,
      max_eq_left (zero_le_one' ℝ), zero_sub, abs_neg,
      abs_of_nonneg p.2.1, mul_one]
    linarith [p.2.2]
  · simp only [edgeInd_of_not_adj hik, edgeInd_of_adj hjk,
      max_eq_right (zero_le_one' ℝ), mul_zero, zero_sub, abs_neg,
      abs_of_nonneg p.2.1, mul_one]
    linarith [p.2.2]
  · simp [hik, hjk]

theorem adj_or_adj_of_centeredPairContrib_ne_zero {n : ℕ} {p : unitInterval}
    {G : SimpleGraph (Fin n)} {i j k : Fin n} (h : centeredPairContrib p G i j k ≠ 0) :
    G.Adj i k ∨ G.Adj j k := by
  by_contra hnot
  rw [not_or] at hnot
  apply h
  simp [centeredPairContrib_def, hnot.1, hnot.2]

theorem centeredPairContrib_ne_zero_iff {n : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {G : SimpleGraph (Fin n)} {i j k : Fin n} :
    centeredPairContrib p G i j k ≠ 0 ↔ G.Adj i k ∨ G.Adj j k := by
  refine ⟨adj_or_adj_of_centeredPairContrib_ne_zero, fun h ↦ ?_⟩
  rw [centeredPairContrib_def]
  by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k
  · rw [edgeInd_of_adj hik, edgeInd_of_adj hjk]; norm_num; exact sub_ne_zero.mpr (by linarith)
  · rw [edgeInd_of_adj hik, edgeInd_of_not_adj hjk]; norm_num; exact fun h0 ↦ hp0.ne' (by simp [h0])
  · rw [edgeInd_of_not_adj hik, edgeInd_of_adj hjk]; norm_num; exact fun h0 ↦ hp0.ne' (by simp [h0])
  · exact False.elim (h.elim hik hjk)

/-- The edge count $P_{1,n} = \sum_{1 \le i < j \le n} I_{ij}$ of a graph on `Fin n`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), edgeInd G i j

theorem edgeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), edgeInd G i j := rfl

theorem edgeCount_eq_sum_upperPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G = ∑ e : {p : Fin n × Fin n // p.1 < p.2}, edgeInd G e.1.1 e.1.2 :=
  sum_lt_eq_sum_upperPairs (fun i j ↦ edgeInd G i j)

theorem edgeCount_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    edgeCount G = (G.edgeFinset.card : ℝ) := by
  classical
  rw [edgeCount_eq_sum_upperPairs]
  have hsum : (∑ e : {p : Fin n × Fin n // p.1 < p.2}, edgeInd G e.1.1 e.1.2) =
      ((Finset.univ.filter fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        G.Adj p.1.1 p.1.2).card : ℝ) := by
    simp_rw [edgeInd_def]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun p _ ↦ s(p.1.1, p.1.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa [mem_edgeFinset] using hp
  · exact fun _ _ _ _ h ↦ (upperPairEquivNonDiag n).injective (Subtype.ext h)
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    refine ⟨⟨sym2MinMax s(a, b), by rw [sym2MinMax_mk]; exact min_lt_max.mpr (G.ne_of_adj he)⟩,
      ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sym2MinMax_mk]
      rcases le_total a b with h | h <;> simp [min_eq_left h, max_eq_right h,
        min_eq_right h, max_eq_left h, he, he.symm]
    · simp only [sym2MinMax_mk]
      rcases le_total a b with h | h <;> simp [min_eq_left h, max_eq_right h,
        min_eq_right h, max_eq_left h, Sym2.eq_swap]

theorem edgeCount_eq_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeCount G = (G.edgeSet.ncard : ℝ) := by
  classical
  rw [edgeCount_eq_card_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- The two-path count
$P_{2,n} = \sum_{1 \le i < j \le n} \sum_{k \neq i, j} I_{ik} I_{jk}
= \sum_{1 \le i < j \le n} S_{ij}^{(n)}$ of a graph on `Fin n`. -/
noncomputable def twoPathCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), edgeInd G i k * edgeInd G j k

theorem twoPathCount_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    twoPathCount G =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), edgeInd G i k * edgeInd G j k := rfl

theorem twoPathCount_eq_sum_pairCommonCount {n : ℕ} (G : SimpleGraph (Fin n)) :
    twoPathCount G =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), (pairCommonCount G i j : ℝ) := by
  rw [twoPathCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cast_pairCommonCount_eq_sum]

end Combinatorial

/-! ### 4. Measurability, integrability, and permutation invariance under `G(Fin n, p)` -/

section MeasurabilityAndSymmetry

@[fun_prop] theorem measurable_edgeInd {n : ℕ} (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ edgeInd G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_pairCommonCount {n : ℕ} (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_pairUnionCount {n : ℕ} (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ pairUnionCount G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_pairJaccardIndex {n : ℕ} (p : unitInterval) (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex p G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_avgJaccardIndex (n : ℕ) (p : unitInterval) :
    Measurable (avgJaccardIndex n p) := SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_centeredPairContrib {n : ℕ} (p : unitInterval) (i j k : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ centeredPairContrib p G i j k) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_edgeCount {n : ℕ} : Measurable (edgeCount (n := n)) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

@[fun_prop] theorem measurable_twoPathCount {n : ℕ} : Measurable (twoPathCount (n := n)) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

theorem integrable_binomialRandom_fun {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) → ℝ) : Integrable f G(Fin n, p) :=
  SimpleGraph.integrable_binomialRandom_of_finite f p

theorem memLp_two_binomialRandom_fun {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) → ℝ) : MemLp f 2 G(Fin n, p) :=
  (memLp_two_iff_integrable_sq
    (SimpleGraph.measurable_of_fintype_simpleGraph f).aestronglyMeasurable).2
    (SimpleGraph.integrable_binomialRandom_of_finite _ p)

private lemma exists_perm_pair_eq {α : Type*} {i j u v : α}
    (hij : i ≠ j) (huv : u ≠ v) : ∃ π : Equiv.Perm α, π i = u ∧ π j = v := by
  classical
  let π₁ : Equiv.Perm α := Equiv.swap i u
  have hπ₁_i : π₁ i = u := Equiv.swap_apply_left i u
  have hπ₁_j : π₁ j ≠ u := fun h ↦ hij (π₁.injective (hπ₁_i.trans h.symm))
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ j) v
  refine ⟨π₁.trans π₂, ?_, ?_⟩
  · change π₂ (π₁ i) = u
    rw [hπ₁_i]
    exact Equiv.swap_apply_of_ne_of_ne hπ₁_j.symm huv
  · exact Equiv.swap_apply_left (π₁ j) v

private lemma identDistrib_of_comap_perm {n : ℕ} {γ : Type*} [MeasurableSpace γ]
    (p : unitInterval) (π : Equiv.Perm (Fin n))
    {f g : SimpleGraph (Fin n) → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ G, f (G.comap π) = g G) :
    IdentDistrib f g G(Fin n, p) G(Fin n, p) := by
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  have hcomp : f ∘ (SimpleGraph.comap π) = g := funext hfg
  rw [← hcomp, ← Measure.map_map hf (SimpleGraph.measurable_comap π),
    SimpleGraph.map_comap_perm_binomialRandom π p]

/-- Vertex-pair permutation invariance: for any distinct `i ≠ j` and `u ≠ v` in `Fin n`,
`pairJaccardIndex p · i j` and `pairJaccardIndex p · u v` have the same law under `G(Fin n, p)`.
-/
theorem identDistrib_pairJaccardIndex {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    IdentDistrib (fun G ↦ pairJaccardIndex p G i j) (fun G ↦ pairJaccardIndex p G u v)
      G(Fin n, p) G(Fin n, p) := by
  obtain ⟨π, hπi, hπj⟩ := exists_perm_pair_eq hij huv
  exact identDistrib_of_comap_perm p π (measurable_pairJaccardIndex p i j)
    (measurable_pairJaccardIndex p u v) fun G ↦ by
      rw [pairJaccardIndex_comap_perm, hπi, hπj]

theorem identDistrib_pairCommonCount {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    IdentDistrib (fun G ↦ pairCommonCount G i j) (fun G ↦ pairCommonCount G u v)
      G(Fin n, p) G(Fin n, p) := by
  obtain ⟨π, hπi, hπj⟩ := exists_perm_pair_eq hij huv
  exact identDistrib_of_comap_perm p π (measurable_pairCommonCount i j)
    (measurable_pairCommonCount u v) fun G ↦ by
      rw [pairCommonCount_comap_perm, hπi, hπj]

theorem identDistrib_pairUnionCount {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    IdentDistrib (fun G ↦ pairUnionCount G i j) (fun G ↦ pairUnionCount G u v)
      G(Fin n, p) G(Fin n, p) := by
  obtain ⟨π, hπi, hπj⟩ := exists_perm_pair_eq hij huv
  exact identDistrib_of_comap_perm p π (measurable_pairUnionCount i j)
    (measurable_pairUnionCount u v) fun G ↦ by
      rw [pairUnionCount_comap_perm, hπi, hπj]

theorem identDistrib_edgeInd {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    IdentDistrib (fun G ↦ edgeInd G i j) (fun G ↦ edgeInd G u v)
      G(Fin n, p) G(Fin n, p) := by
  obtain ⟨π, hπi, hπj⟩ := exists_perm_pair_eq hij huv
  exact identDistrib_of_comap_perm p π (measurable_edgeInd i j)
    (measurable_edgeInd u v) fun G ↦ by
      rw [edgeInd_comap, hπi, hπj]

theorem identDistrib_edgeInd_upperPairs {n : ℕ} (p : unitInterval)
    (e₁ e₂ : {q : Fin n × Fin n // q.1 < q.2}) :
    IdentDistrib (fun G ↦ edgeInd G e₁.1.1 e₁.1.2) (fun G ↦ edgeInd G e₂.1.1 e₂.1.2)
      G(Fin n, p) G(Fin n, p) :=
  identDistrib_edgeInd p e₁.2.ne e₂.2.ne

end MeasurabilityAndSymmetry

/-! ### 5. Disjoint edge-block independence under `G(V, p)` -/

section DisjointEdgeBlocks

private lemma iIndepFun_mem_edgeSet_binomialRandom {V : Type*} [Countable V] (p : unitInterval) :
    iIndepFun (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) G(V, p) := by
  let ρ : Measure (Sym2 V → Prop) :=
    Measure.infinitePi fun e : Sym2 V ↦ Ber(e ∈ (Sym2.diagSetᶜ : Set (Sym2 V)), False, p)
  have hX : iIndepFun (fun (e : Sym2 V) (q : Sym2 V → Prop) ↦ q e ∧ ¬ e.IsDiag) ρ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun e : Sym2 V ↦ Ber(e ∈ (Sym2.diagSetᶜ : Set (Sym2 V)), False, p))).comp
      (fun e b ↦ b ∧ ¬ e.IsDiag) (fun _ ↦ Measurable.of_discrete)
  let ψ : (Sym2 V → Prop) → SimpleGraph V := fun q ↦ SimpleGraph.fromEdgeSet {e | q e}
  have hmψ : Measurable ψ :=
    SimpleGraph.measurable_fromEdgeSet.comp measurable_setOfPred
  have hmap : ρ.map ψ = G(V, p) := by
    rw [SimpleGraph.binomialRandom_eq_map, ProbabilityTheory.setBernoulli_eq_map,
      Measure.map_map SimpleGraph.measurable_fromEdgeSet measurable_setOfPred]
    rfl
  rw [← hmap, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmZ : ∀ e : Sym2 V, Measurable (fun G : SimpleGraph V ↦ e ∈ G.edgeSet) := fun e ↦
    (measurable_set_mem e).comp SimpleGraph.measurable_edgeSet
  have hpre : ∀ e ∈ S,
      MeasurableSet ((fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' sets e) := fun e he ↦
    hmZ e (hsets e he)
  rw [Measure.map_apply hmψ (S.measurableSet_biInter hpre)]
  have hcomp : ∀ e : Sym2 V,
      ψ ⁻¹' ((fun G : SimpleGraph V ↦ e ∈ G.edgeSet) ⁻¹' sets e) =
        (fun q : Sym2 V → Prop ↦ q e ∧ ¬ e.IsDiag) ⁻¹' sets e := fun e ↦ by
    ext q
    simp only [Set.mem_preimage, ψ]
    induction e using Sym2.ind with | _ u v =>
    simp [Sym2.mk_isDiag_iff]
  simp_rw [Set.preimage_iInter₂, hcomp]
  rw [hX.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [Measure.map_apply hmψ (hpre e he), hcomp]

private lemma iIndep_iSup_of_disjoint {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : ι → MeasurableSpace Ω} (hZ_le : ∀ i, Z i ≤ mΩ)
    (hZ : iIndep Z μ) {E : κ → Set ι} (hE : Pairwise fun a b ↦ Disjoint (E a) (E b)) :
    iIndep (fun k ↦ ⨆ i ∈ E k, Z i) μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [ProbabilityTheory.iIndep_iff]
  intro S
  induction S using Finset.induction with
  | empty =>
    intro f _
    simp
  | @insert k₀ S hk₀ ih =>
    intro f hf
    have hk₀_mem : k₀ ∈ insert k₀ S := Finset.mem_insert_self k₀ S
    have hf₀ : MeasurableSet[⨆ i ∈ E k₀, Z i] (f k₀) := hf k₀ hk₀_mem
    have hS_le : ∀ k ∈ S, (⨆ i ∈ E k, Z i) ≤ ⨆ i ∈ ⋃ j ∈ S, E j, Z i := fun k hk ↦
      iSup_le_iSup_of_subset (Set.subset_biUnion_of_mem (u := fun j ↦ E j) hk)
    have hfS : MeasurableSet[⨆ i ∈ ⋃ j ∈ S, E j, Z i] (⋂ k ∈ S, f k) :=
      S.measurableSet_biInter fun k hk ↦
        hS_le k hk _ (hf k (Finset.mem_insert_of_mem hk))
    have hdisj : Disjoint (E k₀) (⋃ j ∈ S, E j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hE (fun h ↦ hk₀ (h ▸ hj))
    have hind := ProbabilityTheory.indep_iSup_of_disjoint hZ_le hZ hdisj
    rw [Finset.set_biInter_insert, Finset.prod_insert hk₀,
      (ProbabilityTheory.Indep_iff _ _ _).mp hind _ _ hf₀ hfS]
    congr 1
    exact ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)

/-- **Disjoint edge-block independence for `G(V, p)` (set-valued form)**: for any pairwise
disjoint family of edge-slot sets `E : κ → Set (Sym2 V)` on a countable vertex type `V`, the
random edge-set intersections `G ↦ G.edgeSet ∩ E k` are mutually independent under `G(V, p)`. -/
theorem iIndepFun_inter_edgeSet_binomialRandom {V κ : Type*} [Countable V]
    {E : κ → Set (Sym2 V)} (hE : Pairwise fun a b ↦ Disjoint (E a) (E b)) (p : unitInterval) :
    iIndepFun (fun k (G : SimpleGraph V) ↦ G.edgeSet ∩ E k) G(V, p) := by
  let Z : Sym2 V → SimpleGraph V → Prop := fun e G ↦ e ∈ G.edgeSet
  have hZ : iIndepFun Z G(V, p) := iIndepFun_mem_edgeSet_binomialRandom p
  have hmZ : ∀ e : Sym2 V, Measurable (Z e) := fun e ↦
    (measurable_set_mem e).comp SimpleGraph.measurable_edgeSet
  have hblock : iIndep (fun k ↦ TauCeti.Probability.blockSigma Z (E k)) G(V, p) := by
    simp only [TauCeti.Probability.blockSigma_def]
    exact iIndep_iSup_of_disjoint (fun e ↦ (hmZ e).comap_le) hZ.iIndep hE
  refine ProbabilityTheory.iIndep_of_iIndep_of_le hblock fun k ↦ ?_
  have hm : Measurable[TauCeti.Probability.blockSigma Z (E k)]
      (fun G : SimpleGraph V ↦ G.edgeSet ∩ E k) := by
    rw [@measurable_set_iff _ _ (TauCeti.Probability.blockSigma Z (E k))]
    intro e
    by_cases he : e ∈ E k
    · have hmem : (fun G : SimpleGraph V ↦ e ∈ G.edgeSet ∩ E k) = Z e := by ext G; simp [Z, he]
      rw [hmem]
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) he
    · have hmem : (fun G : SimpleGraph V ↦ e ∈ G.edgeSet ∩ E k) = fun _ ↦ False := by
        ext G; simp [he]
      rw [hmem]
      intro s _
      by_cases hs : False ∈ s <;> simp [hs]
  exact hm.comap_le

/-- **Two-block disjoint edge-set independence for `G(V, p)`**: for any disjoint `S, T : Set
(Sym2 V)` on a countable vertex type `V`, `G ↦ G.edgeSet ∩ S` and `G ↦ G.edgeSet ∩ T` are
independent under `G(V, p)`. -/
theorem indepFun_inter_edgeSet_binomialRandom {V : Type*} [Countable V]
    {S T : Set (Sym2 V)} (hST : Disjoint S T) (p : unitInterval) :
    IndepFun (fun G : SimpleGraph V ↦ G.edgeSet ∩ S)
      (fun G : SimpleGraph V ↦ G.edgeSet ∩ T) G(V, p) := by
  let E : Bool → Set (Sym2 V) := fun b ↦ if b then S else T
  have hE : Pairwise fun a b ↦ Disjoint (E a) (E b) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [E, hST.symm]
  exact (iIndepFun_inter_edgeSet_binomialRandom hE p).indepFun (by decide : true ≠ false)

private lemma measurable_set_of_finite {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (g : Set ι → β) : Measurable g := by
  intro s _
  have heq : g ⁻¹' s = ⋃ A ∈ g ⁻¹' s, ({A} : Set (Set ι)) := by ext B; simp
  rw [heq]
  exact (Set.toFinite (g ⁻¹' s)).measurableSet_biUnion fun A _ ↦ measurableSet_singleton A

private lemma edgeSet_fromEdgeSet_inter_eq {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (SimpleGraph.fromEdgeSet (G.edgeSet ∩ S)).edgeSet ∩ S = G.edgeSet ∩ S := by
  have hdisj : Disjoint (G.edgeSet ∩ S) Sym2.diagSet :=
    Set.disjoint_right.mpr fun e he hmem ↦
      (Set.mem_compl_iff _ _).mp (G.edgeSet_subset_compl_diagSet hmem.1) he
  rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.inter_assoc, Set.inter_self]

/-- **Disjoint edge-block independence on finite vertex types**: if `E : κ → Set (Sym2 V)` is
pairwise disjoint on a finite vertex type `V` and each random variable `f k : SimpleGraph V → β k`
depends only on `G.edgeSet ∩ E k`, then `f` is mutually independent under `G(V, p)`. -/
theorem iIndepFun_of_disjoint_edgeSet_blocks {V κ : Type*} [Finite V] {β : κ → Type*}
    [∀ k, MeasurableSpace (β k)] {E : κ → Set (Sym2 V)}
    (hE : Pairwise fun a b ↦ Disjoint (E a) (E b)) (f : ∀ k, SimpleGraph V → β k)
    (hf : ∀ k G₁ G₂, G₁.edgeSet ∩ E k = G₂.edgeSet ∩ E k → f k G₁ = f k G₂)
    (p : unitInterval) :
    iIndepFun f G(V, p) := by
  let g : ∀ k, Set (Sym2 V) → β k := fun k A ↦ f k (SimpleGraph.fromEdgeSet A)
  have hg : ∀ k, Measurable (g k) := fun k ↦ measurable_set_of_finite (g k)
  have hcomp : f = fun k ↦ g k ∘ fun G : SimpleGraph V ↦ G.edgeSet ∩ E k := by
    ext k G; exact hf k _ _ (edgeSet_fromEdgeSet_inter_eq G (E k)).symm
  rw [hcomp]
  exact (iIndepFun_inter_edgeSet_binomialRandom hE p).comp g hg

/-- **Two-block disjoint edge-set independence on finite vertex types**: if `S, T : Set (Sym2 V)`
are disjoint on a finite vertex type `V`, and `f`, `g` depend only on `G.edgeSet ∩ S` and
`G.edgeSet ∩ T` respectively, then `f` and `g` are independent under `G(V, p)`. -/
theorem indepFun_of_disjoint_edgeSet_blocks {V β γ : Type*} [Finite V]
    [MeasurableSpace β] [MeasurableSpace γ] {S T : Set (Sym2 V)} (hST : Disjoint S T)
    {f : SimpleGraph V → β} {g : SimpleGraph V → γ}
    (hf : ∀ G₁ G₂, G₁.edgeSet ∩ S = G₂.edgeSet ∩ S → f G₁ = f G₂)
    (hg : ∀ G₁ G₂, G₁.edgeSet ∩ T = G₂.edgeSet ∩ T → g G₁ = g G₂)
    (p : unitInterval) :
    IndepFun f g G(V, p) := by
  let g₁ : Set (Sym2 V) → β := fun A ↦ f (SimpleGraph.fromEdgeSet A)
  let g₂ : Set (Sym2 V) → γ := fun A ↦ g (SimpleGraph.fromEdgeSet A)
  have hf_eq : f = g₁ ∘ fun G : SimpleGraph V ↦ G.edgeSet ∩ S := by
    ext G; exact hf _ _ (edgeSet_fromEdgeSet_inter_eq G S).symm
  have hg_eq : g = g₂ ∘ fun G : SimpleGraph V ↦ G.edgeSet ∩ T := by
    ext G; exact hg _ _ (edgeSet_fromEdgeSet_inter_eq G T).symm
  rw [hf_eq, hg_eq]
  exact (indepFun_inter_edgeSet_binomialRandom hST p).comp
    (measurable_set_of_finite g₁) (measurable_set_of_finite g₂)

end DisjointEdgeBlocks

/-! ### 6. Exact binomial laws, edge-pair independence, and moments under `G(Fin n, p)` -/

section LawsAndMoments

/-- Exact binomial law `Bin(n - 2, p ^ 2)` for `pairCommonCount G i j` under `G(Fin n, p)`. -/
theorem hasLaw_pairCommonCount_binomial {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j) Bin(n - 2, p ^ 2)
      G(Fin n, p) := by
  have hfun : (fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j) =
      fun G ↦ (G.neighborSet i ∩ G.neighborSet j).ncard := funext fun G ↦
    pairCommonCount_eq_ncard G i j
  rw [hfun]
  simpa [Fintype.card_fin] using
    SimpleGraph.hasLaw_ncard_inter_neighborSet_binomialRandom (V := Fin n) hij p

theorem hasLaw_cast_pairCommonCount_binomial {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (pairCommonCount G i j : ℝ))
      Bin(ℝ, n - 2, p ^ 2) G(Fin n, p) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n - 2, p ^ 2) Bin(n - 2, p ^ 2)).fun_comp
    (hasLaw_pairCommonCount_binomial p hij)

private lemma coe_sq_unitInterval (p : unitInterval) :
    ((p ^ 2 : unitInterval) : ℝ) = (p : ℝ) ^ 2 := by
  rw [sq, sq]; rfl

theorem integral_pairCommonCount {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), (pairCommonCount G i j : ℝ) ∂G(Fin n, p) =
      ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_pairCommonCount_binomial p hij),
    coe_sq_unitInterval, mul_comm]

theorem variance_pairCommonCount {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ (pairCommonCount G i j : ℝ); G(Fin n, p)] =
      (p : ℝ) ^ 2 * (1 - (p : ℝ) ^ 2) * ((n - 2 : ℕ) : ℝ) := by
  rw [TauCeti.Probability.variance_of_hasLaw_binomial
    (hasLaw_cast_pairCommonCount_binomial p hij), coe_sq_unitInterval]

/-- The union-neighborhood edge probability $p(2 - p) = 1 - (1 - p)^2$ in `unitInterval`. -/
noncomputable def pUnion (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * (2 - (p : ℝ)),
    mul_nonneg p.2.1 (by linarith [p.2.2]),
    by nlinarith [sq_nonneg (1 - (p : ℝ))]⟩

theorem pUnion_def (p : unitInterval) :
    (pUnion p : ℝ) = (p : ℝ) * (2 - (p : ℝ)) := rfl

@[simp, grind =]
theorem coe_pUnion (p : unitInterval) :
    ((pUnion p : unitInterval) : ℝ) = (p : ℝ) * (2 - (p : ℝ)) := rfl

theorem coe_pUnion_eq_one_sub (p : unitInterval) :
    ((pUnion p : unitInterval) : ℝ) = 1 - (1 - (p : ℝ)) ^ 2 := by
  rw [coe_pUnion]
  ring

theorem one_sub_coe_pUnion (p : unitInterval) :
    1 - ((pUnion p : unitInterval) : ℝ) = (1 - (p : ℝ)) ^ 2 := by
  rw [coe_pUnion]
  ring

private lemma disjoint_pair_cherry {n : ℕ} {i j : Fin n}
    {k₁ k₂ : {k : Fin n // k ≠ i ∧ k ≠ j}} (hne : k₁ ≠ k₂) :
    Disjoint ({s(i, k₁.1), s(j, k₁.1)} : Set (Sym2 (Fin n))) {s(i, k₂.1), s(j, k₂.1)} := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have hk : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
  rcases he₁ with rfl | rfl <;> rcases he₂ with h | h
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hk h2
    · exact k₂.2.1 h1.symm
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hk h2
    · exact k₁.2.2 h2
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hk h2
    · exact k₁.2.1 h2
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hk h2
    · exact k₂.2.2 h1.symm

/-- **Mutual independence of edge pairs `(G.Adj i k, G.Adj j k)`**: for fixed `i j : Fin n`, the
adjacency pairs `G ↦ (G.Adj i k.1, G.Adj j k.1)` indexed by `k : {k // k ≠ i ∧ k ≠ j}` are
mutually independent under `G(Fin n, p)`. -/
theorem iIndepFun_edge_pair_binomialRandom {n : ℕ} (p : unitInterval) (i j : Fin n) :
    iIndepFun
      (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (G : SimpleGraph (Fin n)) ↦
        (G.Adj i k.1, G.Adj j k.1))
      G(Fin n, p) := by
  refine iIndepFun_of_disjoint_edgeSet_blocks
    (E := fun k : {k : Fin n // k ≠ i ∧ k ≠ j} ↦ {s(i, k.1), s(j, k.1)})
    (fun _ _ hne ↦ disjoint_pair_cherry hne) _ (fun k G₁ G₂ h ↦ ?_) p
  have ha1 : G₁.Adj i k.1 ↔ G₂.Adj i k.1 := by
    have hmem : s(i, k.1) ∈ G₁.edgeSet ∩ {s(i, k.1), s(j, k.1)} ↔
        s(i, k.1) ∈ G₂.edgeSet ∩ {s(i, k.1), s(j, k.1)} := by rw [h]
    simpa [SimpleGraph.mem_edgeSet] using hmem
  have ha2 : G₁.Adj j k.1 ↔ G₂.Adj j k.1 := by
    have hmem : s(j, k.1) ∈ G₁.edgeSet ∩ {s(i, k.1), s(j, k.1)} ↔
        s(j, k.1) ∈ G₂.edgeSet ∩ {s(i, k.1), s(j, k.1)} := by rw [h]
    simpa [SimpleGraph.mem_edgeSet] using hmem
  exact Prod.ext (propext ha1) (propext ha2)

private lemma hasLaw_adj_bernoulli {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ G.Adj u v) Ber(True, False, p) G(Fin n, p) := by
  refine ⟨(SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable, ?_⟩
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(u, v)}
  have hdisj : Disjoint ({s(u, v)} : Set (Sym2 (Fin n))) Sym2.diagSet := by
    rw [Set.disjoint_singleton_left]
    exact Sym2.mk_isDiag_iff.not.mpr huv
  have hedge : H.edgeSet = {s(u, v)} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
  have hncard : H.edgeSet.ncard = 1 := by rw [hedge, Set.ncard_singleton]
  have hfin : H.edgeSet.Finite := Set.toFinite _
  have htrue : G(Fin n, p) ((fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {True}) =
      (unitInterval.toNNReal p : ℝ≥0∞) := by
    have hpre : ((fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {True}) = {G | H ≤ G} := by
      ext G
      simp [H, SimpleGraph.fromEdgeSet_le, hdisj.sdiff_eq_left]
    rw [hpre, SimpleGraph.binomialRandom_le p hfin, hncard, pow_one]
  have hfalse : G(Fin n, p) ((fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {False}) =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
    have hpre : ((fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {False}) = {G | Disjoint H G} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff, iff_false,
        ← SimpleGraph.disjoint_edgeSet, hedge, Set.disjoint_singleton_left, SimpleGraph.mem_edgeSet]
      rfl
    rw [hpre, SimpleGraph.binomialRandom_disjoint p hfin, hncard, pow_one]
  refine ProbabilityTheory.eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf
    have hs : s = Set.univ := by
      ext b; by_cases hb : b <;> simp [hb, ht, hf]
    simp [hs]
  · intro s _ ht hf
    have hs : s = {True} := by
      ext b; by_cases hb : b <;> simp [hb, ht, hf]
    rw [hs, Measure.map_apply (SimpleGraph.measurable_of_fintype_simpleGraph _)
      (measurableSet_singleton True), htrue]
  · intro s _ ht hf
    have hs : s = {False} := by
      ext b; by_cases hb : b <;> simp [hb, ht, hf]
    rw [hs, Measure.map_apply (SimpleGraph.measurable_of_fintype_simpleGraph _)
      (measurableSet_singleton False), hfalse]
  · intro s _ ht hf
    have hs : s = ∅ := by
      ext b; by_cases hb : b <;> simp [hb, ht, hf]
    simp [hs]

theorem hasLaw_edge_pair_binomialRandom {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) (k : {k : Fin n // k ≠ i ∧ k ≠ j}) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (G.Adj i k.1, G.Adj j k.1))
      (Ber(True, False, p).prod Ber(True, False, p)) G(Fin n, p) := by
  have hdisj : Disjoint ({s(i, k.1)} : Set (Sym2 (Fin n))) {s(j, k.1)} := by
    rw [Set.disjoint_singleton]
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hij h1
    · exact k.2.1 h1.symm
  have hind : IndepFun (fun G : SimpleGraph (Fin n) ↦ G.Adj i k.1)
      (fun G : SimpleGraph (Fin n) ↦ G.Adj j k.1) G(Fin n, p) := by
    refine indepFun_of_disjoint_edgeSet_blocks hdisj (fun G₁ G₂ h ↦ ?_) (fun G₁ G₂ h ↦ ?_) p
    · have hmem : s(i, k.1) ∈ G₁.edgeSet ∩ {s(i, k.1)} ↔
          s(i, k.1) ∈ G₂.edgeSet ∩ {s(i, k.1)} := by rw [h]
      simpa [SimpleGraph.mem_edgeSet] using hmem
    · have hmem : s(j, k.1) ∈ G₁.edgeSet ∩ {s(j, k.1)} ↔
          s(j, k.1) ∈ G₂.edgeSet ∩ {s(j, k.1)} := by rw [h]
      simpa [SimpleGraph.mem_edgeSet] using hmem
  exact (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_adj_bernoulli p k.2.1.symm) (hasLaw_adj_bernoulli p k.2.2.symm)).mp hind

private lemma measurable_of_prop_prod {α : Type*} [MeasurableSpace α] (g : Prop × Prop → α) :
    Measurable g := by
  intro s _
  have heq : g ⁻¹' s = ⋃ a ∈ g ⁻¹' s, ({a} : Set (Prop × Prop)) := by
    ext x; simp
  rw [heq]
  refine (Set.toFinite _).measurableSet_biUnion fun a _ ↦ ?_
  have hprod : ({a} : Set (Prop × Prop)) = {a.1} ×ˢ {a.2} := by ext ⟨u, v⟩; simp
  rw [hprod]
  exact (measurableSet_singleton a.1).prod (measurableSet_singleton a.2)

private lemma stronglyMeasurable_of_prop_prod {E : Type*} [NormedAddCommGroup E]
    (g : Prop × Prop → E) : StronglyMeasurable g := by
  classical
  have heq : g = fun x : Prop × Prop ↦
      if x.1 then (if x.2 then g (True, True) else g (True, False))
      else (if x.2 then g (False, True) else g (False, False)) := by
    ext ⟨a, b⟩
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  rw [heq]
  have hm1 : MeasurableSet {x : Prop × Prop | x.1} :=
    (show {x : Prop × Prop | x.1} = Prod.fst ⁻¹' {True} by ext ⟨a, b⟩; simp).symm ▸
      (measurableSet_singleton True).preimage measurable_fst
  have hm2 : MeasurableSet {x : Prop × Prop | x.2} :=
    (show {x : Prop × Prop | x.2} = Prod.snd ⁻¹' {True} by ext ⟨a, b⟩; simp).symm ▸
      (measurableSet_singleton True).preimage measurable_snd
  exact StronglyMeasurable.ite hm1
    (StronglyMeasurable.ite hm2 stronglyMeasurable_const stronglyMeasurable_const)
    (StronglyMeasurable.ite hm2 stronglyMeasurable_const stronglyMeasurable_const)

/-- **Mutual independence of centered pair contributions**: for fixed `i j : Fin n`, the centered
random variables `centeredPairContrib p · i j k.1` indexed by
`k : {k : Fin n // k ≠ i ∧ k ≠ j}` are mutually independent under `G(Fin n, p)`. -/
theorem iIndepFun_centeredPairContrib_binomialRandom {n : ℕ} (p : unitInterval) (i j : Fin n) :
    iIndepFun
      (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (G : SimpleGraph (Fin n)) ↦
        centeredPairContrib p G i j k.1)
      G(Fin n, p) := by
  classical
  let φ : Prop × Prop → ℝ := fun x ↦
    (2 - (p : ℝ)) * ((if x.1 then (1 : ℝ) else 0) * (if x.2 then (1 : ℝ) else 0)) -
      (p : ℝ) * max (if x.1 then (1 : ℝ) else 0) (if x.2 then (1 : ℝ) else 0)
  have hcomp : (fun (k : {k : Fin n // k ≠ i ∧ k ≠ j}) (G : SimpleGraph (Fin n)) ↦
      centeredPairContrib p G i j k.1) =
      fun k ↦ φ ∘ fun G ↦ (G.Adj i k.1, G.Adj j k.1) := by
    ext k G
    simp [φ, centeredPairContrib_def, edgeInd_def]
  rw [hcomp]
  exact (iIndepFun_edge_pair_binomialRandom p i j).comp (fun _ ↦ φ)
    (fun _ ↦ measurable_of_prop_prod φ)

theorem hasLaw_edgeInd_binomialRandom {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ edgeInd G i j) Ber((1 : ℝ), 0, p) G(Fin n, p) := by
  classical
  have hber : HasLaw (fun q : Prop ↦ if q then (1 : ℝ) else 0)
      Ber((1 : ℝ), 0, p) Ber(True, False, p) := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    rw [ProbabilityTheory.map_bernoulliMeasure' True False Measurable.of_discrete p]
    simp
  have hcomp : (fun G : SimpleGraph (Fin n) ↦ edgeInd G i j) =
      (fun q : Prop ↦ if q then (1 : ℝ) else 0) ∘ fun G : SimpleGraph (Fin n) ↦ G.Adj i j := by
    ext G; by_cases h : G.Adj i j <;> simp [h]
  rw [hcomp]
  exact hber.comp (hasLaw_adj_bernoulli p hij)

theorem integral_edgeInd {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), edgeInd G i j ∂G(Fin n, p) = (p : ℝ) :=
  TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hasLaw_edgeInd_binomialRandom p hij)

theorem variance_edgeInd {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ edgeInd G i j; G(Fin n, p)] =
      (p : ℝ) * (1 - (p : ℝ)) :=
  TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hasLaw_edgeInd_binomialRandom p hij)

theorem integral_pair_edgeInd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (p : unitInterval) {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (f : ℝ → ℝ → E) :
    ∫ G : SimpleGraph (Fin n), f (edgeInd G i k) (edgeInd G j k) ∂G(Fin n, p) =
      ((p : ℝ) * (p : ℝ)) • f 1 1 + ((p : ℝ) * (1 - (p : ℝ))) • f 1 0 +
        ((1 - (p : ℝ)) * (p : ℝ)) • f 0 1 + ((1 - (p : ℝ)) * (1 - (p : ℝ))) • f 0 0 := by
  classical
  let g : Prop × Prop → E := fun x ↦
    f (if x.1 then (1 : ℝ) else 0) (if x.2 then (1 : ℝ) else 0)
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_of_prop_prod g
  have hbound : ∀ x : Prop × Prop, ‖g x‖ ≤
      max (max ‖g (True, True)‖ ‖g (True, False)‖)
        (max ‖g (False, True)‖ ‖g (False, False)‖) := by
    intro ⟨a, b⟩; by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, le_max_iff]
  have hg_int : Integrable g (Ber(True, False, p).prod Ber(True, False, p)) :=
    Integrable.of_bound hg_sm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hcomp : (fun G : SimpleGraph (Fin n) ↦ f (edgeInd G i k) (edgeInd G j k)) =
      g ∘ fun G ↦ (G.Adj i k, G.Adj j k) := by
    ext G; by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [g, hik, hjk]
  have hlaw := hasLaw_edge_pair_binomialRandom p hij ⟨k, hki, hkj⟩
  rw [hcomp, hlaw.integral_comp hg_sm.aestronglyMeasurable, integral_prod _ hg_int,
    integral_bernoulliMeasure]
  simp_rw [integral_bernoulliMeasure]
  simp only [g, ite_true, ite_false, smul_add, smul_smul]
  abel

/-- Mean zero of each centered pair contribution: for pairwise distinct `i, j, k : Fin n`,
`∫ G, centeredPairContrib p G i j k ∂G(Fin n, p) = 0`. -/
theorem integral_centeredPairContrib {n : ℕ} (p : unitInterval) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∫ G : SimpleGraph (Fin n), centeredPairContrib p G i j k ∂G(Fin n, p) = 0 := by
  have h := integral_pair_edgeInd p hij hki hkj
    (fun a b : ℝ ↦ (2 - (p : ℝ)) * (a * b) - (p : ℝ) * max a b)
  simp only [centeredPairContrib_def]; rw [h]; norm_num; ring

theorem integral_sq_centeredPairContrib {n : ℕ} (p : unitInterval) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∫ G : SimpleGraph (Fin n), centeredPairContrib p G i j k ^ 2 ∂G(Fin n, p) =
      2 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) := by
  have h := integral_pair_edgeInd p hij hki hkj
    (fun a b : ℝ ↦ ((2 - (p : ℝ)) * (a * b) - (p : ℝ) * max a b) ^ 2)
  simp only [centeredPairContrib_def]; rw [h]; norm_num; ring

/-- Exact variance of each centered pair contribution: for pairwise distinct `i, j, k : Fin n`,
`Var[centeredPairContrib p · i j k; G(Fin n, p)] = 2 * p ^ 2 * (1 - p) * (2 - p)`. -/
theorem variance_centeredPairContrib {n : ℕ} (p : unitInterval) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ centeredPairContrib p G i j k; G(Fin n, p)] =
      2 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) := by
  rw [variance_of_integral_eq_zero (measurable_centeredPairContrib p i j k).aemeasurable
    (integral_centeredPairContrib p hij hki hkj)]
  exact integral_sq_centeredPairContrib p hij hki hkj

theorem variance_sum_centeredPairContrib {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦
        (2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ);
      G(Fin n, p)] =
      ((n - 2 : ℕ) : ℝ) * (2 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) * (2 - (p : ℝ))) := by
  let W := {k : Fin n // k ≠ i ∧ k ≠ j}
  have hfun : (fun G : SimpleGraph (Fin n) ↦
      (2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ)) =
      ∑ k : W, fun G : SimpleGraph (Fin n) ↦ centeredPairContrib p G i j k.1 := by
    ext G
    rw [← sum_centeredPairContrib, Finset.sum_apply,
      ← Finset.sum_coe_sort (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j)]
    let e : W ≃ {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
      { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rw [hfun, IndepFun.variance_sum]
  · have hterm : ∀ k : W,
        Var[fun G : SimpleGraph (Fin n) ↦ centeredPairContrib p G i j k.1; G(Fin n, p)] =
          2 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) := fun k ↦
      variance_centeredPairContrib p hij k.2.1 k.2.2
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_const, Finset.card_univ]
    dsimp only [W]
    rw [card_subtype_ne_ne hij, nsmul_eq_mul]
  · exact fun k _ ↦ memLp_two_binomialRandom_fun p _
  · exact fun k₁ _ k₂ _ hne ↦ (iIndepFun_centeredPairContrib_binomialRandom p i j).indepFun hne

/-- Exact binomial law `Bin(n - 2, pUnion p)` for `pairUnionCount G i j` under `G(Fin n, p)`. -/
theorem hasLaw_pairUnionCount_binomial {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ pairUnionCount G i j) Bin(n - 2, pUnion p)
      G(Fin n, p) := by
  classical
  let W := {k : Fin n // k ≠ i ∧ k ≠ j}
  let A : W → Set (SimpleGraph (Fin n)) := fun k ↦ {G | G.Adj i k.1 ∨ G.Adj j k.1}
  let X : W → SimpleGraph (Fin n) → ℕ := fun k G ↦ if G.Adj i k.1 ∨ G.Adj j k.1 then 1 else 0
  have hind : iIndepFun X G(Fin n, p) := by
    let φ : Prop × Prop → ℕ := fun x ↦ if x.1 ∨ x.2 then 1 else 0
    have hcomp : X = fun k ↦ φ ∘ fun G : SimpleGraph (Fin n) ↦ (G.Adj i k.1, G.Adj j k.1) := by
      ext k G; rfl
    rw [hcomp]
    exact (iIndepFun_edge_pair_binomialRandom p i j).comp (fun _ ↦ φ)
      (fun _ ↦ measurable_of_prop_prod φ)
  have hlaw : ∀ k : W, HasLaw (X k) Ber((1 : ℕ), 0, pUnion p) G(Fin n, p) := by
    intro k
    have hmA : MeasurableSet (A k) := (Set.toFinite _).measurableSet
    have hXind : X k = (A k).indicator (1 : SimpleGraph (Fin n) → ℕ) := by
      ext G; by_cases hG : G.Adj i k.1 ∨ G.Adj j k.1 <;> simp [X, A, hG]
    have hprob : (G(Fin n, p)).real (A k) = (pUnion p : ℝ) := by
      let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(i, k.1), s(j, k.1)}
      have hne_edge : s(i, k.1) ≠ s(j, k.1) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hij h1
        · exact k.2.1 h1.symm
      have hdisj : Disjoint ({s(i, k.1), s(j, k.1)} : Set (Sym2 (Fin n))) Sym2.diagSet := by
        rw [Set.disjoint_left]
        rintro e (rfl | rfl)
        · exact Sym2.mk_isDiag_iff.not.mpr k.2.1.symm
        · exact Sym2.mk_isDiag_iff.not.mpr k.2.2.symm
      have hedge : H.edgeSet = {s(i, k.1), s(j, k.1)} := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
      have hncard : H.edgeSet.ncard = 2 := by rw [hedge, Set.ncard_pair hne_edge]
      have hc : (A k)ᶜ = {G : SimpleGraph (Fin n) | Disjoint H G} := by
        ext G
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, ← SimpleGraph.disjoint_edgeSet,
          hedge, Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff, A]
        refine ⟨fun ⟨h1, h2⟩ e he heG ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
        · rcases he with rfl | rfl
          · exact h1 heG
          · exact h2 heG
        · exact h (Or.inl rfl)
        · exact h (Or.inr rfl)
      have hcompl := probReal_compl_eq_one_sub (μ := G(Fin n, p)) hmA
      rw [hc, SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite _), hncard] at hcompl
      rw [coe_pUnion_eq_one_sub]; linarith
    have hber := ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (P := G(Fin n, p)) hmA.nullMeasurableSet
    have hparam : (⟨(G(Fin n, p)).real (A k),
        ⟨measureReal_nonneg, hprob.le.trans (pUnion p).2.2⟩⟩ : unitInterval) = pUnion p :=
      Subtype.ext hprob
    rw [hparam] at hber
    rwa [hXind]
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hlaw
  rw [card_subtype_ne_ne hij] at hsum
  have hfun : (fun G : SimpleGraph (Fin n) ↦ ∑ k : W, X k G) =
      fun G ↦ pairUnionCount G i j := by
    ext G
    rw [pairUnionCount_def]
    have hfilt : unionNeighborFinset G i j =
        (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j).filter
          (fun k ↦ G.Adj i k ∨ G.Adj j k) := by
      ext k
      simp only [mem_unionNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hfilt, Finset.card_filter,
      ← Finset.sum_coe_sort (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j)]
    let e : W ≃ {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
      { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e (fun k : W ↦ X k G)
      (fun k ↦ if G.Adj i k.1 ∨ G.Adj j k.1 then 1 else 0) (fun _ ↦ rfl)
  rwa [hfun] at hsum

theorem hasLaw_cast_pairUnionCount_binomial {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (pairUnionCount G i j : ℝ))
      Bin(ℝ, n - 2, pUnion p) G(Fin n, p) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n - 2, pUnion p) Bin(n - 2, pUnion p)).fun_comp
    (hasLaw_pairUnionCount_binomial p hij)

theorem integral_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), (pairUnionCount G i j : ℝ) ∂G(Fin n, p) =
      ((n - 2 : ℕ) : ℝ) * (p : ℝ) * (2 - (p : ℝ)) := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_pairUnionCount_binomial p hij), coe_pUnion]; ring

theorem variance_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ (pairUnionCount G i j : ℝ); G(Fin n, p)] =
      (p : ℝ) * (2 - (p : ℝ)) * (1 - (p : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ) := by
  rw [TauCeti.Probability.variance_of_hasLaw_binomial
    (hasLaw_cast_pairUnionCount_binomial p hij), coe_pUnion]; ring

/-- **Mutual independence of upper-triangular edge indicators**: the edge indicators
`G ↦ edgeInd G e.1.1 e.1.2` indexed by `e : {p : Fin n × Fin n // p.1 < p.2}` are i.i.d. under
`G(Fin n, p)` with common law `Ber((1 : ℝ), 0, p)`. -/
theorem iIndepFun_edgeInd_upperPairs {n : ℕ} (p : unitInterval) :
    iIndepFun
      (fun (e : {q : Fin n × Fin n // q.1 < q.2}) (G : SimpleGraph (Fin n)) ↦
        edgeInd G e.1.1 e.1.2)
      G(Fin n, p) := by
  refine iIndepFun_of_disjoint_edgeSet_blocks
    (E := fun e : {q : Fin n × Fin n // q.1 < q.2} ↦ {s(e.1.1, e.1.2)})
    (fun e₁ e₂ hne ↦ ?_) _ (fun e G₁ G₂ h ↦ ?_) p
  · dsimp only
    rw [Set.disjoint_singleton]
    intro h
    exact hne ((upperPairEquivNonDiag n).injective (Subtype.ext h))
  · have hmem : G₁.Adj e.1.1 e.1.2 ↔ G₂.Adj e.1.1 e.1.2 := by
      have hm : s(e.1.1, e.1.2) ∈ G₁.edgeSet ∩ {s(e.1.1, e.1.2)} ↔
          s(e.1.1, e.1.2) ∈ G₂.edgeSet ∩ {s(e.1.1, e.1.2)} := by rw [h]
      simpa [SimpleGraph.mem_edgeSet] using hm
    by_cases h1 : G₁.Adj e.1.1 e.1.2
    · simp [h1, hmem.mp h1]
    · simp [h1, mt hmem.mpr h1]

/-- Exact expectation of the edge count `edgeCount G` under `G(Fin n, p)`:
`E[P_{1,n}] = (1 / 2) * n * (n - 1) * p`. -/
theorem integral_edgeCount {n : ℕ} (p : unitInterval) :
    ∫ G : SimpleGraph (Fin n), edgeCount G ∂G(Fin n, p) =
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) := by
  have hfun : (edgeCount (n := n)) =
      fun G ↦ ∑ e : {q : Fin n × Fin n // q.1 < q.2}, edgeInd G e.1.1 e.1.2 :=
    funext edgeCount_eq_sum_upperPairs
  rw [hfun, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
      ∫ G : SimpleGraph (Fin n), edgeInd G e.1.1 e.1.2 ∂G(Fin n, p) = (p : ℝ) := fun e ↦
    integral_edgeInd p e.2.ne
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, nsmul_eq_mul,
    choose_two_cast_eq]
  ring

/-- Exact variance of the edge count `edgeCount G` under `G(Fin n, p)`:
`Var[P_{1,n}] = (1 / 2) * n * (n - 1) * p * (1 - p)`. -/
theorem variance_edgeCount {n : ℕ} (p : unitInterval) :
    Var[edgeCount (n := n); G(Fin n, p)] =
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hfun : (edgeCount (n := n)) =
      ∑ e : {q : Fin n × Fin n // q.1 < q.2},
        fun G : SimpleGraph (Fin n) ↦ edgeInd G e.1.1 e.1.2 := by
    ext G
    rw [edgeCount_eq_sum_upperPairs, Finset.sum_apply]
  rw [hfun, IndepFun.variance_sum]
  · have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
        Var[fun G : SimpleGraph (Fin n) ↦ edgeInd G e.1.1 e.1.2; G(Fin n, p)] =
          (p : ℝ) * (1 - (p : ℝ)) := fun e ↦ variance_edgeInd p e.2.ne
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, nsmul_eq_mul,
      choose_two_cast_eq]
    ring
  · exact fun _ _ ↦ memLp_two_binomialRandom_fun p _
  · exact fun _ _ _ _ hne ↦ (iIndepFun_edgeInd_upperPairs p).indepFun hne

/-- Exact expectation of the two-path count `twoPathCount G` under `G(Fin n, p)`:
`E[P_{2,n}] = (1 / 2) * n * (n - 1) * (n - 2) * p ^ 2`. -/
theorem integral_twoPathCount {n : ℕ} (p : unitInterval) :
    ∫ G : SimpleGraph (Fin n), twoPathCount G ∂G(Fin n, p) =
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 2 := by
  have hfun : (twoPathCount (n := n)) =
      fun G ↦ ∑ e : {q : Fin n × Fin n // q.1 < q.2},
        (pairCommonCount G e.1.1 e.1.2 : ℝ) := by
    ext G
    rw [twoPathCount_eq_sum_pairCommonCount, sum_lt_eq_sum_upperPairs]
  rw [hfun, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  have hterm : ∀ e : {q : Fin n × Fin n // q.1 < q.2},
      ∫ G : SimpleGraph (Fin n), (pairCommonCount G e.1.1 e.1.2 : ℝ) ∂G(Fin n, p) =
        ((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := fun e ↦
    integral_pairCommonCount p e.2.ne
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_upperPairs, nsmul_eq_mul]
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [choose_two_cast_eq, Nat.cast_sub hn]
    norm_num
    ring

end LawsAndMoments

end Papers.arxiv_2311_09804
