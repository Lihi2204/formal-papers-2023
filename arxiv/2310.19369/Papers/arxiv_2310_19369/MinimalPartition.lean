module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2310_19369.ThreeRegimeCost
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Number of Bases, Uniqueness, and Refinement Enumeration

Formalization of the Basis-Oriented regime partition, exact refinement characterization of
zero-error clusterings, minimal cardinality (`|R| ≥ 3`) and uniqueness at `|R| = 3`, LP-level
uniqueness for the weighted centroid-aggregated Economic Dispatch problem `(2)`, and Stirling
second-kind refinement enumeration from Section II-B of David
Cardona-Vasquez, Thomas Klatzer, and Sonja Wogrin (`arXiv:2310.19369v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_19369.basisRegimePartition`,
  `Papers.arxiv_2310_19369.basisRegimePartition_def`,
  `Papers.arxiv_2310_19369.mem_part_basisRegimePartition_iff`,
  `Papers.arxiv_2310_19369.mem_parts_basisRegimePartition_iff`,
  `Papers.arxiv_2310_19369.le_basisRegimePartition_iff`,
  `Papers.arxiv_2310_19369.card_parts_basisRegimePartition_eq_three`.
- `Papers.arxiv_2310_19369.zero_aggregation_error_iff_le_basisRegimePartition`,
  `Papers.arxiv_2310_19369.three_le_card_parts_of_zero_error`,
  `Papers.arxiv_2310_19369.no_zero_error_of_card_parts_lt_three`,
  `Papers.arxiv_2310_19369.eq_basisRegimePartition_of_zero_error_of_card_eq_three`,
  `Papers.arxiv_2310_19369.existsUnique_zero_error_card_three`,
  `Papers.arxiv_2310_19369.existsUnique_edAggWeighted_zero_error_card_three`.
- `Papers.arxiv_2310_19369.refinementEquivPi`,
  `Papers.arxiv_2310_19369.card_parts_bind_eq_sum`,
  `Papers.arxiv_2310_19369.threePartRefinement_card_filter_eq`.

## Source correspondence

- `bare_jrnl.tex`, Section II-B (`\label{ssec:minimBasis}`,
  lines 688–696): Basis-Oriented partition, exact zero-error characterization via refinement,
  minimal cluster count `3`, uniqueness of the 3-cluster zero-error aggregation, LP-level bridge to
  `(1)`–`(2)`, and combinatorial enumeration of refinements via Stirling numbers of the second kind.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open Finset

/-! ### 1. Basis-Oriented partition, minimality (`|R| = 3`), and uniqueness -/

section BasisPartition
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The canonical Basis-Oriented partition of `Finset.univ : Finset K` induced by the fibers of
`threeRegimeIndex capT (wMax ·) (D ·)`. -/
noncomputable def basisRegimePartition (capT : ℝ) (wMax D : K → ℝ) :
    Finpartition (Finset.univ : Finset K) :=
  @Finpartition.ofSetoid K _ _
    (Setoid.ker (fun k : K ↦ threeRegimeIndex capT (wMax k) (D k)))
    (fun _ _ ↦ Classical.propDecidable _)

/-- Unfolding identity for `basisRegimePartition`. -/
theorem basisRegimePartition_def (capT : ℝ) (wMax D : K → ℝ) :
    basisRegimePartition capT wMax D =
      @Finpartition.ofSetoid K _ _
        (Setoid.ker (fun k : K ↦ threeRegimeIndex capT (wMax k) (D k)))
        (fun _ _ ↦ Classical.propDecidable _) :=
  rfl

/-- Two hours belong to the same part of `basisRegimePartition` if and only if they have the same
regime index. -/
@[simp, grind =]
theorem mem_part_basisRegimePartition_iff (capT : ℝ) (wMax D : K → ℝ) {k₁ k₂ : K} :
    k₂ ∈ (basisRegimePartition capT wMax D).part k₁ ↔
      threeRegimeIndex capT (wMax k₁) (D k₁) = threeRegimeIndex capT (wMax k₂) (D k₂) := by
  rw [basisRegimePartition_def]
  let _inst : DecidableRel (Setoid.ker (fun k : K ↦ threeRegimeIndex capT (wMax k) (D k))).r :=
    fun _ _ ↦ Classical.propDecidable _
  exact Finpartition.mem_part_ofSetoid_iff_rel
    (s := Setoid.ker (fun k : K ↦ threeRegimeIndex capT (wMax k) (D k))) (a := k₁) (b := k₂)

/-- A part `B` belongs to `basisRegimePartition` if and only if it is the fiber of
`threeRegimeIndex` through some hour `k : K`. -/
theorem mem_parts_basisRegimePartition_iff (capT : ℝ) (wMax D : K → ℝ) {B : Finset K} :
    B ∈ (basisRegimePartition capT wMax D).parts ↔
      ∃ k : K, B = Finset.univ.filter
        (fun j : K ↦ threeRegimeIndex capT (wMax k) (D k) =
          threeRegimeIndex capT (wMax j) (D j)) := by
  classical
  constructor
  · intro hB
    obtain ⟨k, hk⟩ := (basisRegimePartition capT wMax D).nonempty_of_mem_parts hB
    refine ⟨k, Finset.ext fun j ↦ ?_⟩
    rw [← (basisRegimePartition capT wMax D).part_eq_of_mem hB hk,
      mem_part_basisRegimePartition_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rintro ⟨k, rfl⟩
    have hpart : (basisRegimePartition capT wMax D).part k =
        Finset.univ.filter (fun j : K ↦ threeRegimeIndex capT (wMax k) (D k) =
          threeRegimeIndex capT (wMax j) (D j)) := by
      ext j
      rw [mem_part_basisRegimePartition_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hpart]
    exact (basisRegimePartition capT wMax D).part_mem.2 (Finset.mem_univ k)

/-- A partition `P` refines `basisRegimePartition` if and only if every cluster of `P` has constant
regime index. -/
theorem le_basisRegimePartition_iff (capT : ℝ) (wMax D : K → ℝ)
    (P : Finpartition (Finset.univ : Finset K)) :
    P ≤ basisRegimePartition capT wMax D ↔
      ∀ C ∈ P.parts, ∀ k₁ ∈ C, ∀ k₂ ∈ C,
        threeRegimeIndex capT (wMax k₁) (D k₁) = threeRegimeIndex capT (wMax k₂) (D k₂) := by
  constructor
  · intro hle C hC k₁ hk₁ k₂ hk₂
    obtain ⟨B, hB, hCB⟩ := hle hC
    obtain ⟨k₀, rfl⟩ := (mem_parts_basisRegimePartition_iff capT wMax D).1 hB
    have h1 := (Finset.mem_filter.1 (hCB hk₁)).2
    have h2 := (Finset.mem_filter.1 (hCB hk₂)).2
    exact h1.symm.trans h2
  · intro hconst C hC
    obtain ⟨k₀, hk₀⟩ := P.nonempty_of_mem_parts hC
    refine ⟨(basisRegimePartition capT wMax D).part k₀,
      (basisRegimePartition capT wMax D).part_mem.2 (Finset.mem_univ k₀), fun k hk ↦ ?_⟩
    rw [mem_part_basisRegimePartition_iff]
    exact hconst C hC k₀ hk₀ k hk

/-- When all three open regimes are realized, `basisRegimePartition` has exactly `3` parts. -/
theorem card_parts_basisRegimePartition_eq_three {capT : ℝ} {wMax D : K → ℝ}
    (hcap : 0 ≤ capT)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k) :
    #(basisRegimePartition capT wMax D).parts = 3 := by
  classical
  let f : K → Fin 3 := fun k ↦ threeRegimeIndex capT (wMax k) (D k)
  let fib : Fin 3 → Finset K := fun i ↦ Finset.univ.filter (fun k ↦ f k = i)
  have hfib_inj : Function.Injective fib := by
    intro i j hij
    have hex : ∀ m : Fin 3, ∃ k : K, f k = m := by
      intro m
      fin_cases m
      · obtain ⟨k, hk⟩ := hw0; exact ⟨k, (threeRegimeIndex_eq_zero_iff _ _ _).2 hk⟩
      · obtain ⟨k, hk1, hk2⟩ := hw1
        exact ⟨k, (threeRegimeIndex_eq_one_iff _ _ _).2 ⟨hk1.le, hk2⟩⟩
      · obtain ⟨k, hk⟩ := hw2
        exact ⟨k, (threeRegimeIndex_eq_two_iff hcap _ _).2 hk.le⟩
    obtain ⟨k, hk⟩ := hex i
    have hk' : k ∈ fib j := hij ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    exact hk.symm.trans (Finset.mem_filter.1 hk').2
  have hparts : (basisRegimePartition capT wMax D).parts = Finset.univ.image fib := by
    ext B
    rw [mem_parts_basisRegimePartition_iff, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨f k, Finset.mem_univ _, Finset.ext fun j ↦ ?_⟩
      simp [fib, f, eq_comm]
    · rintro ⟨i, -, rfl⟩
      have hex : ∃ k : K, f k = i := by
        fin_cases i
        · obtain ⟨k, hk⟩ := hw0; exact ⟨k, (threeRegimeIndex_eq_zero_iff _ _ _).2 hk⟩
        · obtain ⟨k, hk1, hk2⟩ := hw1
          exact ⟨k, (threeRegimeIndex_eq_one_iff _ _ _).2 ⟨hk1.le, hk2⟩⟩
        · obtain ⟨k, hk⟩ := hw2
          exact ⟨k, (threeRegimeIndex_eq_two_iff hcap _ _).2 hk.le⟩
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, Finset.ext fun j ↦ ?_⟩
      simp [fib, f, hk, eq_comm]
  rw [hparts, Finset.card_image_of_injective _ hfib_inj, Finset.card_univ, Fintype.card_fin]

/-- **Refinement Characterization Theorem**: under strict cost separation `cW < cT < cNsp`,
`0 < capT`, and strict open-cone inputs, a partition `P` achieves zero aggregation error if and
only if `P` refines the Basis-Oriented partition `basisRegimePartition`. -/
theorem zero_aggregation_error_iff_le_basisRegimePartition {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} (P : Finpartition (Finset.univ : Finset K))
    (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k) :
    aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
        fullThreeRegimeCost cW cT cNsp capT wMax D ↔
      P ≤ basisRegimePartition capT wMax D := by
  have hsum : fullThreeRegimeCost cW cT cNsp capT wMax D =
      ∑ C ∈ P.parts, ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
    rw [fullThreeRegimeCost_def]
    calc
      ∑ k : K, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k)
          = ∑ k ∈ P.parts.biUnion id, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := by
            rw [P.biUnion_parts]
      _ = ∑ C ∈ P.parts, ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) :=
            Finset.sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne ↦ P.disjoint hC₁ hC₂ hne)
  have hle : ∀ C ∈ P.parts,
      (C.card : ℝ) * threeRegimeHourlyCost cW cT cNsp capT (clusterAvg wMax C) (clusterAvg D C) ≤
        ∑ k ∈ C, threeRegimeHourlyCost cW cT cNsp capT (wMax k) (D k) := fun C hC ↦
    card_mul_threeRegimeHourlyCost_clusterAvg_le (P.nonempty_of_mem_parts hC)
      hcap.le hWT.le hTN.le
  rw [aggregatedThreeRegimeCost_def, hsum, Finset.sum_eq_sum_iff_of_le hle,
    le_basisRegimePartition_iff]
  refine forall₂_congr fun C hC ↦ ?_
  exact threeRegime_cluster_zero_error_iff_pairwise (P.nonempty_of_mem_parts hC)
    hcap hWT hTN (fun k _ ↦ hstrict k)

/-- **Minimal Cardinality Theorem**: whenever all three open regimes are realized, every
zero-error clustering `P` has at least `3` clusters. -/
theorem three_le_card_parts_of_zero_error {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} {P : Finpartition (Finset.univ : Finset K)}
    (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k)
    (hzero : aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
      fullThreeRegimeCost cW cT cNsp capT wMax D) :
    3 ≤ #P.parts := by
  have hle := (zero_aggregation_error_iff_le_basisRegimePartition P hcap hWT hTN hstrict).1 hzero
  have hcard := card_parts_basisRegimePartition_eq_three hcap.le hw0 hw1 hw2
  exact hcard ▸ Finpartition.card_mono hle

/-- No clustering with fewer than `3` clusters (`1` or `2` clusters) achieves zero aggregation
error when all three open regimes are realized. -/
theorem no_zero_error_of_card_parts_lt_three {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} {P : Finpartition (Finset.univ : Finset K)}
    (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k)
    (hlt : #P.parts < 3) :
    aggregatedThreeRegimeCost cW cT cNsp capT wMax D P <
      fullThreeRegimeCost cW cT cNsp capT wMax D := by
  refine lt_of_le_of_ne
    (aggregatedThreeRegimeCost_le_fullThreeRegimeCost P hcap.le hWT.le hTN.le) fun heq ↦ ?_
  have h3 := three_le_card_parts_of_zero_error hcap hWT hTN hstrict hw0 hw1 hw2 heq
  omega

/-- **Uniqueness at Minimal Cardinality Theorem**: any zero-error clustering `P` with `3` clusters
must coincide with `basisRegimePartition`. -/
theorem eq_basisRegimePartition_of_zero_error_of_card_eq_three {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} {P : Finpartition (Finset.univ : Finset K)}
    (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k)
    (hzero : aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
      fullThreeRegimeCost cW cT cNsp capT wMax D)
    (hcard : #P.parts = 3) :
    P = basisRegimePartition capT wMax D := by
  have hle := (zero_aggregation_error_iff_le_basisRegimePartition P hcap hWT hTN hstrict).1 hzero
  have hbcard := card_parts_basisRegimePartition_eq_three hcap.le hw0 hw1 hw2
  exact Finpartition.eq_of_le_of_card_parts_le hle (by omega)

/-- Existence and uniqueness of a 3-cluster zero-error aggregation when all three open regimes
are realized. -/
theorem existsUnique_zero_error_card_three {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k) :
    ∃! P : Finpartition (Finset.univ : Finset K),
      aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
        fullThreeRegimeCost cW cT cNsp capT wMax D ∧ #P.parts = 3 := by
  refine ⟨basisRegimePartition capT wMax D, ⟨?_, ?_⟩, fun P ⟨hzero, hcard⟩ ↦ ?_⟩
  · exact (zero_aggregation_error_iff_le_basisRegimePartition _ hcap hWT hTN hstrict).2 le_rfl
  · exact card_parts_basisRegimePartition_eq_three hcap.le hw0 hw1 hw2
  · exact eq_basisRegimePartition_of_zero_error_of_card_eq_three
      hcap hWT hTN hstrict hw0 hw1 hw2 hzero hcard

/-- **LP-Level Existence and Uniqueness at Minimal Cardinality**: for any optimal full-horizon
two-generator (`![cW, cT]`) Economic Dispatch solution `(pFull, nspFull)` under `0 ≤ D k`,
`0 ≤ wMax k`, `0 < capT`, `cW < cT < cNsp`, and strict open-cone inputs realizing all three
regimes, every partition `P` admits an optimal weighted centroid-aggregated dispatch `(pAgg,
nspAgg)`, and `basisRegimePartition capT wMax D` is the unique 3-cluster partition whose optimal
weighted centroid-aggregated objective equals `edFullObj ![cW, cT] cNsp pFull nspFull`. -/
theorem existsUnique_edAggWeighted_zero_error_card_three {cW cT cNsp capT : ℝ}
    {wMax D : K → ℝ} {pFull : Fin 2 → K → ℝ} {nspFull : K → ℝ}
    (hD : ∀ k : K, 0 ≤ D k) (hwMax : ∀ k : K, 0 ≤ wMax k)
    (hcap : 0 < capT) (hWT : cW < cT) (hTN : cT < cNsp)
    (hstrict : ∀ k : K,
      D k < wMax k ∨ (wMax k < D k ∧ D k < wMax k + capT) ∨ wMax k + capT < D k)
    (hw0 : ∃ k : K, D k < wMax k)
    (hw1 : ∃ k : K, wMax k < D k ∧ D k < wMax k + capT)
    (hw2 : ∃ k : K, wMax k + capT < D k)
    (hopt : IsEdFullOptimal ![cW, cT] cNsp D ![0, 0]
      (fun g k ↦ ![wMax k, capT] g) pFull nspFull) :
    (∀ P : Finpartition (Finset.univ : Finset K),
      ∃ (pAgg : Fin 2 → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
          (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg) ∧
    (∃! P : Finpartition (Finset.univ : Finset K),
      (∀ (pAgg : Fin 2 → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
          (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg →
        edAggWeightedObj ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
          edFullObj ![cW, cT] cNsp pFull nspFull) ∧
      P.parts.card = 3) ∧
    (∀ P : Finpartition (Finset.univ : Finset K),
      ((∀ (pAgg : Fin 2 → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
          (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg →
        edAggWeightedObj ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
          edFullObj ![cW, cT] cNsp pFull nspFull) ∧
        P.parts.card = 3 ↔ P = basisRegimePartition capT wMax D)) := by
  have hexOpt : ∀ P : Finpartition (Finset.univ : Finset K),
      ∃ (pAgg : Fin 2 → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
          (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg :=
    fun P ↦ exists_edAggWeightedOptimal_of_isEdFullFeasible P ![cW, cT] cNsp
      ⟨pFull, nspFull, hopt.isEdFullFeasible⟩
  have hFullEq : edFullObj ![cW, cT] cNsp pFull nspFull =
      fullThreeRegimeCost cW cT cNsp capT wMax D :=
    edFullObj_eq_fullThreeRegimeCost_of_isEdFullOptimal hD hwMax hcap.le hWT.le hTN.le hopt
  have hZeroIff : ∀ P : Finpartition (Finset.univ : Finset K),
      (∀ (pAgg : Fin 2 → P.parts → ℝ) (nspAgg : P.parts → ℝ),
        IsEdAggWeightedOptimal ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1)
          (fun cl : P.parts ↦ edClusterCentroid D cl.1) ![0, 0]
          (fun g cl ↦ edClusterCentroid (fun k ↦ ![wMax k, capT] g) cl.1) pAgg nspAgg →
        edAggWeightedObj ![cW, cT] cNsp (fun cl : P.parts ↦ edClusterWeight cl.1) pAgg nspAgg =
          edFullObj ![cW, cT] cNsp pFull nspFull) ↔
      aggregatedThreeRegimeCost cW cT cNsp capT wMax D P =
        fullThreeRegimeCost cW cT cNsp capT wMax D := by
    intro P
    constructor
    · intro hLP
      obtain ⟨pAgg, nspAgg, hpAgg⟩ := hexOpt P
      have hAggEq := edAggWeightedObj_eq_aggregatedThreeRegimeCost P hD hwMax hcap.le
        hWT.le hTN.le hpAgg
      exact hAggEq.symm.trans ((hLP pAgg nspAgg hpAgg).trans hFullEq)
    · intro hCost pAgg nspAgg hpAgg
      rw [edAggWeightedObj_eq_aggregatedThreeRegimeCost P hD hwMax hcap.le hWT.le hTN.le hpAgg,
        hFullEq, hCost]
  obtain ⟨P₀, ⟨hP₀_zero, hP₀_card⟩, hP₀_uniq⟩ :=
    existsUnique_zero_error_card_three hcap hWT hTN hstrict hw0 hw1 hw2
  have hP₀_eq : P₀ = basisRegimePartition capT wMax D :=
    eq_basisRegimePartition_of_zero_error_of_card_eq_three
      hcap hWT hTN hstrict hw0 hw1 hw2 hP₀_zero hP₀_card
  subst hP₀_eq
  refine ⟨hexOpt, ⟨basisRegimePartition capT wMax D,
    ⟨(hZeroIff _).mpr hP₀_zero, hP₀_card⟩,
    fun P ⟨hLP, hcard⟩ ↦ hP₀_uniq P ⟨(hZeroIff P).mp hLP, hcard⟩⟩, fun P ↦ ?_⟩
  exact ⟨fun ⟨hLP, hcard⟩ ↦ hP₀_uniq P ⟨(hZeroIff P).mp hLP, hcard⟩,
    fun hEq ↦ hEq ▸ ⟨(hZeroIff _).mpr hP₀_zero, hP₀_card⟩⟩

end BasisPartition

/-! ### 2. General refinement enumeration formula -/

section RefinementEnumeration
variable {α : Type*} [DecidableEq α]

/-- General combinatorial bijection between families of subpartitions `(Q : ∀ B ∈ P₀.parts,
Finpartition B)` on the blocks of `P₀ : Finpartition s` and refinements `{P : Finpartition s //
P ≤ P₀}`, given by `P₀.bind Q` and `P ↦ fun B hB ↦ P.1.restrict (P₀.le hB)`. -/
def refinementEquivPi {s : Finset α} (P₀ : Finpartition s) :
    (∀ B ∈ P₀.parts, Finpartition B) ≃ {P : Finpartition s // P ≤ P₀} where
  toFun Q := ⟨P₀.bind Q, P₀.bind_le Q⟩
  invFun P B hB := P.1.restrict (P₀.le hB)
  left_inv Q := by
    funext B hB
    exact P₀.restrict_bind hB
  right_inv P := Subtype.ext (Finpartition.bind_restrict P.2)

@[simp, grind =]
theorem refinementEquivPi_apply {s : Finset α} (P₀ : Finpartition s)
    (Q : ∀ B ∈ P₀.parts, Finpartition B) :
    (refinementEquivPi P₀ Q : Finpartition s) = P₀.bind Q :=
  rfl

@[simp, grind =]
theorem refinementEquivPi_symm_apply {s : Finset α} (P₀ : Finpartition s)
    (P : {P : Finpartition s // P ≤ P₀}) (B : Finset α) (hB : B ∈ P₀.parts) :
    (refinementEquivPi P₀).symm P B hB = P.1.restrict (P₀.le hB) :=
  rfl

/-- Total part count of `P₀.bind Q` equals the sum of part counts over the blocks of `P₀`. -/
theorem card_parts_bind_eq_sum {s : Finset α} (P₀ : Finpartition s)
    (Q : ∀ B ∈ P₀.parts, Finpartition B) :
    #(P₀.bind Q).parts = ∑ B : P₀.parts, #(Q B.1 B.2).parts := by
  simpa [Finset.univ_eq_attach] using P₀.card_bind Q

/-- Specialization of `refinementEquivPi` to a 3-part partition `P₀.parts = {B₁, B₂, B₃}`:
refinements `P ≤ P₀` correspond bijectively to triples `(Q₁, Q₂, Q₃)` of partitions of
`B₁, B₂, B₃`. -/
private def threePartRefinementEquiv {s B₁ B₂ B₃ : Finset α} (P₀ : Finpartition s)
    (hparts : P₀.parts = {B₁, B₂, B₃}) (h12 : B₁ ≠ B₂) (h13 : B₁ ≠ B₃) (h23 : B₂ ≠ B₃) :
    {P : Finpartition s // P ≤ P₀} ≃
      Finpartition B₁ × Finpartition B₂ × Finpartition B₃ :=
  (refinementEquivPi P₀).symm.trans
    { toFun := fun Q ↦
        (Q B₁ (by rw [hparts]; simp), Q B₂ (by rw [hparts]; simp), Q B₃ (by rw [hparts]; simp))
      invFun := fun q B hB ↦
        if h1 : B = B₁ then q.1.copy h1.symm
        else if h2 : B = B₂ then q.2.1.copy h2.symm
        else q.2.2.copy (by
          rw [hparts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
          · rfl)
      left_inv := fun Q ↦ by
        funext B hB
        have hB' := hB
        rw [hparts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB'
        rcases hB' with rfl | rfl | rfl
        · exact Finpartition.ext (by simp)
        · exact Finpartition.ext (by simp [h12.symm])
        · exact Finpartition.ext (by simp [h13.symm, h23.symm])
      right_inv := fun ⟨Q₁, Q₂, Q₃⟩ ↦ by
        ext1
        · exact Finpartition.ext (by simp)
        · ext1
          · exact Finpartition.ext (by simp [h12.symm])
          · exact Finpartition.ext (by simp [h13.symm, h23.symm]) }

private lemma card_parts_threePartRefinementEquiv {s B₁ B₂ B₃ : Finset α} (P₀ : Finpartition s)
    (hparts : P₀.parts = {B₁, B₂, B₃}) (h12 : B₁ ≠ B₂) (h13 : B₁ ≠ B₃) (h23 : B₂ ≠ B₃)
    (P : {P : Finpartition s // P ≤ P₀}) :
    #P.1.parts =
      #(threePartRefinementEquiv P₀ hparts h12 h13 h23 P).1.parts +
        #(threePartRefinementEquiv P₀ hparts h12 h13 h23 P).2.1.parts +
        #(threePartRefinementEquiv P₀ hparts h12 h13 h23 P).2.2.parts := by
  let Q := (refinementEquivPi P₀).symm P
  have hP : P.1 = P₀.bind Q := by
    have h := (refinementEquivPi P₀).apply_symm_apply P
    exact (congrArg Subtype.val h).symm
  rw [hP, card_parts_bind_eq_sum]
  have hsum : ∑ B : P₀.parts, #(Q B.1 B.2).parts = ∑ B ∈ P₀.parts.attach, #(Q B.1 B.2).parts :=
    rfl
  rw [hsum]
  have h1m : B₁ ∈ P₀.parts := by rw [hparts]; simp
  have h2m : B₂ ∈ P₀.parts := by rw [hparts]; simp
  have h3m : B₃ ∈ P₀.parts := by rw [hparts]; simp
  have hmem_attach : P₀.parts.attach =
      {⟨B₁, h1m⟩, ⟨B₂, h2m⟩, ⟨B₃, h3m⟩} := by
    ext ⟨B, hB⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    have hB' := hB
    rw [hparts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB'
    exact hB'
  rw [hmem_attach]
  have hne12 : (⟨B₁, h1m⟩ : P₀.parts) ∉ ({⟨B₂, h2m⟩, ⟨B₃, h3m⟩} : Finset P₀.parts) := by
    simp [h12, h13]
  have hne23 : (⟨B₂, h2m⟩ : P₀.parts) ∉ ({⟨B₃, h3m⟩} : Finset P₀.parts) := by
    simp [h23]
  rw [Finset.sum_insert hne12, Finset.sum_insert hne23, Finset.sum_singleton]
  have hQ1 : (threePartRefinementEquiv P₀ hparts h12 h13 h23 P).1 = Q B₁ h1m := rfl
  have hQ2 : (threePartRefinementEquiv P₀ hparts h12 h13 h23 P).2.1 = Q B₂ h2m := rfl
  have hQ3 : (threePartRefinementEquiv P₀ hparts h12 h13 h23 P).2.2 = Q B₃ h3m := rfl
  rw [hQ1, hQ2, hQ3, add_assoc]

/-- Exact refinement count formula for any 3-part partition `P₀` with block sizes
`(#B₁, 2, 1)` and `#B₁ ≥ 1`: the number of refinements `P ≤ P₀` with `r` parts is `0` for
`r < 3` and `(#B₁).stirlingSecond (r - 2) + (#B₁).stirlingSecond (r - 3)` for `3 ≤ r`. -/
theorem threePartRefinement_card_filter_eq {s B₁ B₂ B₃ : Finset α} (P₀ : Finpartition s)
    (hparts : P₀.parts = {B₁, B₂, B₃}) (h12 : B₁ ≠ B₂) (h13 : B₁ ≠ B₃) (h23 : B₂ ≠ B₃)
    (hc1 : 1 ≤ #B₁) (hc2 : #B₂ = 2) (hc3 : #B₃ = 1) (r : ℕ) :
    #{P : Finpartition s | P ≤ P₀ ∧ #P.parts = r} =
      if r < 3 then 0 else (#B₁).stirlingSecond (r - 2) + (#B₁).stirlingSecond (r - 3) := by
  classical
  have hB1_ne : B₁ ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hB2_ne : B₂ ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hB3_ne : B₃ ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  let e := threePartRefinementEquiv P₀ hparts h12 h13 h23
  have hcard_filter :
      #{P : Finpartition s | P ≤ P₀ ∧ #P.parts = r} =
        Fintype.card {q : Finpartition B₁ × Finpartition B₂ × Finpartition B₃ //
          #q.1.parts + #q.2.1.parts + #q.2.2.parts = r} := by
    rw [← Fintype.card_subtype]
    let eSub : {P : Finpartition s // P ≤ P₀ ∧ #P.parts = r} ≃
        {q : Finpartition B₁ × Finpartition B₂ × Finpartition B₃ //
          #q.1.parts + #q.2.1.parts + #q.2.2.parts = r} :=
      { toFun := fun P ↦ ⟨e ⟨P.1, P.2.1⟩, by
          have h := card_parts_threePartRefinementEquiv P₀ hparts h12 h13 h23 ⟨P.1, P.2.1⟩
          rw [← h]; exact P.2.2⟩
        invFun := fun q ↦ ⟨(e.symm q.1).1, (e.symm q.1).2, by
          have h := card_parts_threePartRefinementEquiv P₀ hparts h12 h13 h23 (e.symm q.1)
          rw [e.apply_symm_apply] at h
          exact h.trans q.2⟩
        left_inv := fun P ↦ Subtype.ext (by
          have h := e.symm_apply_apply ⟨P.1, P.2.1⟩
          change (e.symm (e ⟨P.1, P.2.1⟩)).1 = P.1
          exact congrArg Subtype.val h)
        right_inv := fun q ↦ Subtype.ext (e.apply_symm_apply q.1) }
    exact Fintype.card_congr eSub
  rw [hcard_filter]
  have hQ3_card : ∀ Q₃ : Finpartition B₃, #Q₃.parts = 1 := fun Q₃ ↦ by
    have hpos : 1 ≤ #Q₃.parts := Finset.card_pos.mpr (Q₃.parts_nonempty hB3_ne)
    have hle : #Q₃.parts ≤ #B₃ := Q₃.card_parts_le_card
    omega
  have hQ2_cases : ∀ Q₂ : Finpartition B₂, #Q₂.parts = 1 ∨ #Q₂.parts = 2 := fun Q₂ ↦ by
    have hpos : 1 ≤ #Q₂.parts := Finset.card_pos.mpr (Q₂.parts_nonempty hB2_ne)
    have hle : #Q₂.parts ≤ #B₂ := Q₂.card_parts_le_card
    omega
  split_ifs with hr
  · have : IsEmpty {q : Finpartition B₁ × Finpartition B₂ × Finpartition B₃ //
        #q.1.parts + #q.2.1.parts + #q.2.2.parts = r} := ⟨fun q ↦ by
      have h1 : 1 ≤ #q.1.1.parts := Finset.card_pos.mpr (q.1.1.parts_nonempty hB1_ne)
      have h2 : 1 ≤ #q.1.2.1.parts := Finset.card_pos.mpr (q.1.2.1.parts_nonempty hB2_ne)
      have h3 : #q.1.2.2.parts = 1 := hQ3_card q.1.2.2
      have hsum := q.2
      omega⟩
    exact Fintype.card_eq_zero
  · have hr3 : 3 ≤ r := not_lt.mp hr
    let eSum :
        {q : Finpartition B₁ × Finpartition B₂ × Finpartition B₃ //
          #q.1.parts + #q.2.1.parts + #q.2.2.parts = r} ≃
        ({Q₁ : Finpartition B₁ // #Q₁.parts = r - 2} ×
          {Q₂ : Finpartition B₂ // #Q₂.parts = 1} × Finpartition B₃) ⊕
        ({Q₁ : Finpartition B₁ // #Q₁.parts = r - 3} ×
          {Q₂ : Finpartition B₂ // #Q₂.parts = 2} × Finpartition B₃) :=
      { toFun := fun q ↦
          if h21 : #q.1.2.1.parts = 1 then
            Sum.inl (⟨q.1.1, by have := hQ3_card q.1.2.2; have := q.2; omega⟩,
              ⟨q.1.2.1, h21⟩, q.1.2.2)
          else
            Sum.inr (⟨q.1.1, by
              have h22 : #q.1.2.1.parts = 2 := (hQ2_cases q.1.2.1).resolve_left h21
              have := hQ3_card q.1.2.2; have := q.2; omega⟩,
              ⟨q.1.2.1, (hQ2_cases q.1.2.1).resolve_left h21⟩, q.1.2.2)
        invFun := Sum.elim
          (fun p ↦ ⟨(p.1.1, p.2.1.1, p.2.2), by
            have h1 := p.1.2; have h2 := p.2.1.2; have h3 := hQ3_card p.2.2; dsimp; omega⟩)
          (fun p ↦ ⟨(p.1.1, p.2.1.1, p.2.2), by
            have h1 := p.1.2; have h2 := p.2.1.2; have h3 := hQ3_card p.2.2; dsimp; omega⟩)
        left_inv := fun q ↦ by
          by_cases h21 : #q.1.2.1.parts = 1
          · simp [h21]
          · simp [h21]
        right_inv := by
          rintro (⟨Q₁, Q₂, Q₃⟩ | ⟨Q₁, Q₂, Q₃⟩)
          · simp [Q₂.2]
          · have hne : #Q₂.1.parts ≠ 1 := by rw [Q₂.2]; decide
            simp [hne] }
    rw [Fintype.card_congr eSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod]
    have hcardB3 : Fintype.card (Finpartition B₃) = 1 := by
      rw [Finpartition.card_finpartition, hc3, Nat.bell_one]
    have hcardB2_1 : Fintype.card {Q₂ : Finpartition B₂ // #Q₂.parts = 1} = 1 := by
      rw [Fintype.card_subtype, Finpartition.card_filter_card_parts_eq, hc2]
      decide
    have hcardB2_2 : Fintype.card {Q₂ : Finpartition B₂ // #Q₂.parts = 2} = 1 := by
      rw [Fintype.card_subtype, Finpartition.card_filter_card_parts_eq, hc2]
      decide
    have hcardB1_2 : Fintype.card {Q₁ : Finpartition B₁ // #Q₁.parts = r - 2} =
        (#B₁).stirlingSecond (r - 2) := by
      rw [Fintype.card_subtype, Finpartition.card_filter_card_parts_eq]
    have hcardB1_3 : Fintype.card {Q₁ : Finpartition B₁ // #Q₁.parts = r - 3} =
        (#B₁).stirlingSecond (r - 3) := by
      rw [Fintype.card_subtype, Finpartition.card_filter_card_parts_eq]
    rw [hcardB3, hcardB2_1, hcardB2_2, hcardB1_2, hcardB1_3]
    simp only [mul_one]

end RefinementEnumeration

end Papers.arxiv_2310_19369
