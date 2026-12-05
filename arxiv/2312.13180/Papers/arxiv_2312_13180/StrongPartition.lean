module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Roland, Alexandre Forel, Thibaut
   Vidal, "Adaptive Partitioning for Chance-Constrained Problems with Finite Support",
   arXiv:2312.13180, https://arxiv.org/abs/2312.13180. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2312_13180.Defs

/-!
# Strong Partitions, Big-$M$ Tightening, Single-Level Split Duality, and Primal Projection

Bound-strengthening and primal-recovery strategies for Adaptive Partitioning Methods (APMs) on
finite-support chance-constrained stochastic programs (CCSPs):
1. **Big-$M$ tightening (`exactScenarioBigM`, `partitionTightenedBigM`)**: guarded suprema, JCC and
   partition Big-$M$ validity/minimality, relaxation ordering, refinement tightening, and `⊥`.
2. **Minimal-size partitions, quantile bound, and round-robin initial partition**: closed-form cost
   on `#P.parts = ⌊τ * Fintype.card S⌋₊ + 1`, `equiprobableQuantileFin`, and `roundRobinPartition`.
3. **Bilevel split problem and single-level LP-dual reformulation**: `IsSplitAssignment`,
   `IsSplitLowerLPFeasible`, `splitLowerLPVal`, `IsRepairedSingleLevelSplitFeasible`,
   `IsPaperLiteralSingleLevelSplitFeasible`, weak-duality soundness, and exact LP duality.
4. **Projection heuristic and witnesses**: `#E ≥ Fintype.card S - ⌊τ * Fintype.card S⌋₊` primal
   recovery, superset existence, and `Fin 3` / `Fin 2 → ℝ` witnesses.

## Main declarations

In `Papers.arxiv_2312_13180.ChanceConstrained`: `exactScenarioBigM`, `partitionTightenedBigM`,
`isJCCBigMBound_exactScenarioBigM`, `exactScenarioBigM_le_of_isJCCBigMBound`,
`isPartitionBigMBound_partitionTightenedBigM`, `exactScenarioBigM_le_partitionTightenedBigM`,
`isJCCBigMBound_partitionTightenedBigM`, `partitionTightenedBigM_mono_of_le`,
`partitionTightenedBigM_bot`, `lowerPartitionVal_eq_inf_subsetMinCost_of_card_eq_floor_add_one`,
`equiprobableQuantileFin`, `val_equiprobableQuantileFin`,
`equiprobableQuantileFin_le_iff_tau_lt_sum`, `roundRobinPartition`,
`tau_lt_sum_uniformScenarioWeight_le_equiprobableQuantileFin`,
`subsetMinCost_equiprobableQuantile_le_weightedJCCVal`, `card_parts_roundRobinPartition`,
`exists_le_equiprobableQuantileFin_mem_of_mem_roundRobinPartition`,
`subsetMinCost_equiprobableQuantile_le_lowerPartitionVal_roundRobinPartition`, `IsSplitAssignment`,
`assignedSplitSubset`, `IsSplitLowerLPFeasible`, `splitLowerLPVal`,
`isSplitLowerLPFeasible_iff_mem_partFeasibleSet_assignedSplitSubset`,
`splitLowerLPVal_eq_subsetMinCost_assignedSplitSubset`, `IsRepairedSingleLevelSplitFeasible`,
`IsPaperLiteralSingleLevelSplitFeasible`, `IsPaperLiteralSingleLevelSplitFeasible.to_repaired`,
`IsRepairedSingleLevelSplitFeasible.coe_le_splitLowerLPVal`,
`IsRepairedSingleLevelSplitFeasible.coe_le_subsetMinCost`,
`isSplitAssignment_and_forall_le_dotProduct_iff_exists_repaired`,
`isSplitAssignment_and_le_splitLowerLPVal_iff_exists_repaired`,
`isSplitAssignment_and_le_min_splitLowerLPVal_iff_exists_repaired`,
`isWeightedJCCFeasible_of_mem_projectionSet`, `weightedJCCVal_le_subsetMinCost_projectionSet`,
`exists_projectionSet_superset_feasibleScenarios`,
`exists_projectionSet_of_not_isWeightedJCCFeasible`.

## Source correspondence
- `chapters/5-strong-part.tex`: `\label{sec:big-m-ideas}`,
  `\label{eq:exact-bigm}`, `\label{eq:bigm-part}` (§1); `\label{sec:init}`,
  `\label{prop:quantile-bound}`, `\label{prop:stronger-initial}` (§2);
  `\label{sec:accurate-split}`, `\label{eq:accurate-objective-increase}`,
  `\label{eq:subset-objective-increase}`, `\label{prop:single_level_acc_obj}` (§3);
  `\label{sec:projection}` (§4).
- `chapters/6-numerical-results.tex` (line 68):
  `lowerPartitionVal_eq_inf_subsetMinCost_of_card_eq_floor_add_one`.

-/
@[expose] public section
open scoped Finset Matrix
open ChanceConstrained
namespace Papers.arxiv_2312_13180
namespace ChanceConstrained
section WithTopHelpers
variable {X : Type*} {T : Set X} {f : X → ℝ}
private lemma sInf_coe_image_le (hbdd : BddBelow (f '' T)) {x : X} (hx : x ∈ T) :
    sInf ((fun y ↦ (f y : WithTop ℝ)) '' T) ≤ (f x : WithTop ℝ) :=
  let ⟨c, hc⟩ := hbdd
  (WithTop.isGLB_sInf' ⟨(c : WithTop ℝ), by
    rintro _ ⟨y, hy, rfl⟩; exact WithTop.coe_le_coe.mpr (hc ⟨y, hy, rfl⟩)⟩).1 ⟨x, hx, rfl⟩
private lemma le_sInf_coe_image_of_forall {v : WithTop ℝ} (h : ∀ x ∈ T, v ≤ (f x : WithTop ℝ)) :
    v ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
  cases v with
  | top =>
    have hempty : ((fun x ↦ (f x : WithTop ℝ)) '' T) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨x, hx, _⟩ ↦ WithTop.coe_ne_top (WithTop.top_le_iff.mp (h x hx))
    rw [hempty, WithTop.sInf_empty]
  | coe c =>
    exact (WithTop.isGLB_sInf' ⟨(c : WithTop ℝ), by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩).2
      (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
private lemma le_sInf_coe_image_iff (hbdd : BddBelow (f '' T)) {v : WithTop ℝ} :
    v ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T) ↔ ∀ x ∈ T, v ≤ (f x : WithTop ℝ) :=
  ⟨fun hv _ hy ↦ hv.trans (sInf_coe_image_le hbdd hy), le_sInf_coe_image_of_forall⟩
end WithTopHelpers
/-! ### 1. Big-$M$ tightening via scenario-partitioned relaxations -/
section BigMTightening
variable {S X : Type*} {κ : S → Type*} [Fintype S]
/-- Tightest scenario Big-$M$ parameter maximizing `G s x i` over weighted-JCC feasible `x`. -/
noncomputable def exactScenarioBigM (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (s : S) (i : κ s) : ℝ :=
  sSup ((fun x ↦ G s x i) '' {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x})
theorem exactScenarioBigM_def (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (s : S) (i : κ s) : exactScenarioBigM Xset G p τ s i =
      sSup ((fun x ↦ G s x i) '' {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x}) := rfl

section ExactScenarioBigMTheory
variable {Xset : Set X} {G : ∀ s : S, X → κ s → ℝ} {p : S → ℝ} {τ : ℝ}
private lemma le_exactScenarioBigM {s : S} {i : κ s} (hbdd : BddAbove ((fun x ↦ G s x i) ''
    {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x})) {x : X}
    (hx : IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x) :
    G s x i ≤ exactScenarioBigM Xset G p τ s i := le_csSup hbdd ⟨x, hx, rfl⟩
private lemma exactScenarioBigM_le {s : S} {i : κ s} {c : ℝ}
    (hfeas : ∃ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x)
    (h : ∀ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x → G s x i ≤ c) :
    exactScenarioBigM Xset G p τ s i ≤ c :=
  let ⟨x₀, hx₀⟩ := hfeas
  csSup_le ⟨G s x₀ i, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
/-- Under coordinatewise `BddAbove`, `exactScenarioBigM` is a valid `IsJCCBigMBound`. -/
theorem isJCCBigMBound_exactScenarioBigM (hbdd : ∀ s i, BddAbove ((fun x ↦ G s x i) ''
    {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x})) :
    IsJCCBigMBound Xset G p τ (exactScenarioBigM Xset G p τ) :=
  isJCCBigMBound_iff.mpr fun _ hx s i ↦ le_exactScenarioBigM (hbdd s i) hx
/-- Minimality of `exactScenarioBigM` among all valid `IsJCCBigMBound`s when JCC-feasible. -/
theorem exactScenarioBigM_le_of_isJCCBigMBound {M : ∀ s : S, κ s → ℝ}
    (hfeas : ∃ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x)
    (hM : IsJCCBigMBound Xset G p τ M) (s : S) (i : κ s) :
    exactScenarioBigM Xset G p τ s i ≤ M s i :=
  exactScenarioBigM_le hfeas fun x hx ↦ isJCCBigMBound_iff.mp hM x hx s i
/-- For `p ≥ 0` and valid `IsJCCBigMBound` `M₀`, `exactScenarioBigM` equals the supremum over
`IsScenarioBigMFeasible Xset G p τ M₀`. -/
theorem exactScenarioBigM_eq_sSup_isScenarioBigMFeasible {M₀ : ∀ s : S, κ s → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hM₀ : IsJCCBigMBound Xset G p τ M₀) (s : S) (i : κ s) :
    exactScenarioBigM Xset G p τ s i =
      sSup ((fun x ↦ G s x i) '' {x | IsScenarioBigMFeasible Xset G p τ M₀ x}) := by
  rw [exactScenarioBigM_def, show {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x} =
    {x | IsScenarioBigMFeasible Xset G p τ M₀ x} from
      Set.ext fun _ ↦ (isScenarioBigMFeasible_iff_isWeightedJCCFeasible hp hM₀).symm]
end ExactScenarioBigMTheory
variable [DecidableEq S]
/-- Partition-tightened Big-$M$ parameter maximizing `G s x i` over lower-partition feasible `x`. -/
noncomputable def partitionTightenedBigM (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ)
    (τ : ℝ) (P : Finpartition (Finset.univ : Finset S)) (s : S) (i : κ s) : ℝ :=
  sSup ((fun x ↦ G s x i) '' {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})
theorem partitionTightenedBigM_def (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (s : S) (i : κ s) :
    partitionTightenedBigM Xset G p τ P s i = sSup ((fun x ↦ G s x i) ''
      {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x}) := rfl
section PartitionTightenedBigMTheory
variable {Xset : Set X} {G : ∀ s : S, X → κ s → ℝ} {p : S → ℝ} {τ : ℝ}
  {P R : Finpartition (Finset.univ : Finset S)}
private lemma le_partitionTightenedBigM {s : S} {i : κ s} (hbdd : BddAbove ((fun x ↦ G s x i) ''
    {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})) {x : X}
    (hx : IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x) :
    G s x i ≤ partitionTightenedBigM Xset G p τ P s i := le_csSup hbdd ⟨x, hx, rfl⟩
private lemma partitionTightenedBigM_le {s : S} {i : κ s} {c : ℝ}
    (hfeas : ∃ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x)
    (h : ∀ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x → G s x i ≤ c) :
    partitionTightenedBigM Xset G p τ P s i ≤ c :=
  let ⟨x₀, hx₀⟩ := hfeas
  csSup_le ⟨G s x₀ i, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
/-- Under coordinatewise `BddAbove` on `P`, `partitionTightenedBigM` is a valid
`IsPartitionBigMBound`. -/
theorem isPartitionBigMBound_partitionTightenedBigM (hbdd : ∀ s i, BddAbove ((fun x ↦ G s x i) ''
    {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})) :
    IsPartitionBigMBound Xset G p τ P (partitionTightenedBigM Xset G p τ P) :=
  isPartitionBigMBound_iff.mpr fun _ hx s i ↦ le_partitionTightenedBigM (hbdd s i) hx
/-- Minimality of `partitionTightenedBigM` among all valid `IsPartitionBigMBound`s on `P`. -/
theorem partitionTightenedBigM_le_of_isPartitionBigMBound {M : ∀ s : S, κ s → ℝ}
    (hfeas : ∃ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x)
    (hM : IsPartitionBigMBound Xset G p τ P M) (s : S) (i : κ s) :
    partitionTightenedBigM Xset G p τ P s i ≤ M s i :=
  partitionTightenedBigM_le hfeas fun x hx ↦ isPartitionBigMBound_iff.mp hM x hx s i
/-- For `p ≥ 0` and valid `IsPartitionBigMBound` `M₀`, `partitionTightenedBigM` equals the supremum
over `IsPartitionBigMFeasible Xset G p τ P M₀`. -/
theorem partitionTightenedBigM_eq_sSup_isPartitionBigMFeasible {M₀ : ∀ s : S, κ s → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hM₀ : IsPartitionBigMBound Xset G p τ P M₀) (s : S) (i : κ s) :
    partitionTightenedBigM Xset G p τ P s i =
      sSup ((fun x ↦ G s x i) '' {x | IsPartitionBigMFeasible Xset G p τ P M₀ x}) := by
  rw [partitionTightenedBigM_def, show {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ
    P x} = {x | IsPartitionBigMFeasible Xset G p τ P M₀ x} from
      Set.ext fun _ ↦ (isPartitionBigMFeasible_iff_isLowerPartitionFeasible hp hM₀).symm]
/-- Relaxation bound `exactScenarioBigM ≤ partitionTightenedBigM` when `p ≥ 0` sums to `1`. -/
theorem exactScenarioBigM_le_partitionTightenedBigM (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    {s : S} {i : κ s} (hfeas : ∃ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x)
    (hbdd : BddAbove ((fun x ↦ G s x i) ''
      {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})) :
    exactScenarioBigM Xset G p τ s i ≤ partitionTightenedBigM Xset G p τ P s i :=
  exactScenarioBigM_le hfeas fun _ hx ↦
    le_partitionTightenedBigM hbdd (isLowerPartitionFeasible_of_isWeightedJCCFeasible hp hsum P hx)
/-- Any partition `P` with `BddAbove` residuals yields valid JCC Big-$M$ bounds when `p ≥ 0` sums
to `1`. -/
theorem isJCCBigMBound_partitionTightenedBigM (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (hbdd : ∀ s i, BddAbove ((fun x ↦ G s x i) ''
      {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})) :
    IsJCCBigMBound Xset G p τ (partitionTightenedBigM Xset G p τ P) :=
  isJCCBigMBound_iff.mpr fun _ hx s i ↦ le_partitionTightenedBigM (hbdd s i)
    (isLowerPartitionFeasible_of_isWeightedJCCFeasible hp hsum P hx)
/-- Refining `P` to `R ≤ P` tightens `partitionTightenedBigM` when `p ≥ 0`. -/
theorem partitionTightenedBigM_mono_of_le (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s) {s : S} {i : κ s}
    (hfeas : ∃ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ R x)
    (hbdd : BddAbove ((fun x ↦ G s x i) ''
      {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x})) :
    partitionTightenedBigM Xset G p τ R s i ≤ partitionTightenedBigM Xset G p τ P s i :=
  partitionTightenedBigM_le hfeas fun _ hx ↦
    le_partitionTightenedBigM hbdd (isLowerPartitionFeasible_of_le hRP hp hx)
/-- On `⊥`, `partitionTightenedBigM` equals `exactScenarioBigM` whenever `∑ s, p s = 1`. -/
theorem partitionTightenedBigM_bot (hsum : ∑ s, p s = 1) (s : S) (i : κ s) :
    partitionTightenedBigM Xset G p τ ⊥ s i = exactScenarioBigM Xset G p τ s i := by
  rw [partitionTightenedBigM_def, exactScenarioBigM_def, show {x | IsLowerPartitionFeasible Xset
    (ineqScenarioSet G) p τ ⊥ x} = {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x} from
      Set.ext fun _ ↦ isLowerPartitionFeasible_bot_iff hsum]
end PartitionTightenedBigMTheory
end BigMTightening
/-! ### 2. Minimal-size partitions, equiprobable quantile bound, and round-robin partition -/
section QuantileAndRoundRobin
variable {S X : Type*} [Fintype S]
private lemma card_filter_le_fin {N : ℕ} (k : Fin N) :
    #(Finset.univ.filter (· ≤ k) : Finset (Fin N)) = (k : ℕ) + 1 := by
  rw [← Finset.card_range ((k : ℕ) + 1)]
  refine Finset.card_bij (fun (i : Fin N) _ ↦ (i : ℕ)) (fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hi).2)))
    (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact ⟨⟨j, lt_of_le_of_lt hjk k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩

section MinimalSizePartition
variable [DecidableEq S] [Nonempty S] {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {τ : ℝ}
  {P : Finpartition (Finset.univ : Finset S)}
/-- When `#P.parts = ⌊τ * Fintype.card S⌋₊ + 1` and `0 ≤ τ`, equiprobable lower-partition
feasibility reduces to `x ∈ Xset` and satisfying at least one block `B ∈ P.parts`. -/
theorem isLowerPartitionFeasible_uniform_iff_exists_mem_parts_of_card_eq_floor_add_one
    (hτ : 0 ≤ τ) (hcard : #P.parts = ⌊τ * Fintype.card S⌋₊ + 1) {x : X} :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ ∃ B ∈ P.parts, x ∈ partFeasibleSet Xs B := by
  rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts hτ, hcard,
    Nat.add_sub_cancel_left, Finset.one_le_card]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨B, hBf⟩ ↦ let ⟨hBP, hxB⟩ := mem_feasibleParts_iff.mp hBf; ⟨B, hBP, hxB⟩,
      fun ⟨B, hBP, hxB⟩ ↦ ⟨B, mem_feasibleParts_iff.mpr ⟨hBP, hxB⟩⟩⟩
/-- **Minimal-size partition cost formula**: when `#P.parts = ⌊τ * Fintype.card S⌋₊ + 1` and
`0 ≤ τ`, under `BddBelow` on the lower-partition feasible set and on each block,
`lowerPartitionVal` equals `P.parts.inf (subsetMinCost Xset f Xs)`. -/
theorem lowerPartitionVal_eq_inf_subsetMinCost_of_card_eq_floor_add_one (hτ : 0 ≤ τ)
    (hcard : #P.parts = ⌊τ * Fintype.card S⌋₊ + 1)
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x}))
    (hbddB : ∀ B ∈ P.parts, BddBelow (f '' (Xset ∩ partFeasibleSet Xs B))) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P =
      P.parts.inf (subsetMinCost Xset f Xs) := by
  refine le_antisymm (Finset.le_inf fun B hB ↦ le_subsetMinCost fun x hxX hxB ↦ ?_)
    (le_lowerPartitionVal fun x hx ↦ ?_)
  · exact lowerPartitionVal_le_of_feasible hbdd
      ((isLowerPartitionFeasible_uniform_iff_exists_mem_parts_of_card_eq_floor_add_one hτ
        hcard).mpr ⟨hxX, B, hB, hxB⟩)
  · obtain ⟨hxX, B, hB, hxB⟩ :=
      (isLowerPartitionFeasible_uniform_iff_exists_mem_parts_of_card_eq_floor_add_one hτ
        hcard).mp hx
    exact (Finset.inf_le hB).trans (subsetMinCost_le_of_mem (hbddB B hB) hxX hxB)
end MinimalSizePartition

section EquiprobableQuantile
variable [Nonempty S]
/-- Zero-indexed equiprobable quantile index `⟨⌊τ * Fintype.card S⌋₊, _⟩ : Fin (Fintype.card S)`
for `0 ≤ τ < 1` on nonempty `S`. -/
noncomputable def equiprobableQuantileFin {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    Fin (Fintype.card S) :=
  ⟨⌊τ * Fintype.card S⌋₊, (Nat.floor_lt (mul_nonneg hτ0 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr Fintype.card_pos) hτ1)⟩
theorem equiprobableQuantileFin_def {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    equiprobableQuantileFin (S := S) hτ0 hτ1 =
      ⟨⌊τ * Fintype.card S⌋₊, (Nat.floor_lt (mul_nonneg hτ0 (Nat.cast_nonneg _))).mpr
        (mul_lt_of_lt_one_left (Nat.cast_pos.mpr Fintype.card_pos) hτ1)⟩ := rfl
@[simp, grind =] theorem val_equiprobableQuantileFin {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    (equiprobableQuantileFin (S := S) hτ0 hτ1 : ℕ) = ⌊τ * Fintype.card S⌋₊ := rfl
/-- Exact minimality characterization: cumulative equiprobable weight up to `k` strictly exceeds `τ`
iff `equiprobableQuantileFin hτ0 hτ1 ≤ k`. -/
theorem equiprobableQuantileFin_le_iff_tau_lt_sum (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {k : Fin (Fintype.card S)} :
    equiprobableQuantileFin hτ0 hτ1 ≤ k ↔
      τ < ∑ i ∈ Finset.univ.filter (· ≤ k), uniformScenarioWeight S (φ i) := by
  have hN : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  simp only [uniformScenarioWeight_apply, Finset.sum_const, card_filter_le_fin, nsmul_eq_mul,
    ← div_eq_mul_inv, lt_div_iff₀ hN]
  rw [Fin.le_def, val_equiprobableQuantileFin]
  refine ⟨fun hle ↦ (Nat.lt_floor_add_one (τ * Fintype.card S)).trans_le
    (by exact_mod_cast Nat.add_le_add_right hle 1), fun hlt ↦ ?_⟩
  by_contra hnot
  have hge : (k : ℕ) + 1 ≤ ⌊τ * Fintype.card S⌋₊ := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
  linarith [(Nat.le_floor_iff (mul_nonneg hτ0 hN.le)).mp hge]
/-- Cumulative equiprobable scenario weight up to `equiprobableQuantileFin hτ0 hτ1` exceeds `τ`. -/
theorem tau_lt_sum_uniformScenarioWeight_le_equiprobableQuantileFin
    (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    τ < ∑ i ∈ Finset.univ.filter (· ≤ equiprobableQuantileFin hτ0 hτ1),
      uniformScenarioWeight S (φ i) :=
  (equiprobableQuantileFin_le_iff_tau_lt_sum φ hτ0 hτ1).mp le_rfl
/-- **Equiprobable quantile lower bound**: when `φ` orders singleton `subsetMinCost` values
nonincreasingly and `f` is bounded below on the first `equiprobableQuantileFin hτ0 hτ1` singletons,
`subsetMinCost Xset f Xs {φ (equiprobableQuantileFin hτ0 hτ1)} ≤ weightedJCCVal`. -/
theorem subsetMinCost_equiprobableQuantile_le_weightedJCCVal {Xset : Set X} {f : X → ℝ}
    {Xs : S → Set X} (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hmono : ∀ i j, i ≤ j → subsetMinCost Xset f Xs {φ j} ≤ subsetMinCost Xset f Xs {φ i})
    (hbdd : ∀ i ≤ equiprobableQuantileFin hτ0 hτ1,
      BddBelow (f '' (Xset ∩ partFeasibleSet Xs {φ i}))) :
    subsetMinCost Xset f Xs {φ (equiprobableQuantileFin hτ0 hτ1)} ≤
      weightedJCCVal Xset f Xs (uniformScenarioWeight S) τ :=
  subsetMinCost_quantile_le_weightedJCCVal φ uniformScenarioWeight_nonneg sum_uniformScenarioWeight
    (tau_lt_sum_uniformScenarioWeight_le_equiprobableQuantileFin φ hτ0 hτ1) hmono hbdd
end EquiprobableQuantile
section RoundRobinPartition
variable [DecidableEq S] [Nonempty S]
/-- Sequential round-robin initial partition dispatching `φ i` to residue class
`i mod (⌊τ * Fintype.card S⌋₊ + 1)` via `Finpartition.ker`. -/
noncomputable def roundRobinPartition (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : Finpartition (Finset.univ : Finset S) :=
  Finpartition.ker fun s : S ↦
    (⟨(φ.symm s).1 % ((equiprobableQuantileFin (S := S) hτ0 hτ1 : ℕ) + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin ((equiprobableQuantileFin (S := S) hτ0 hτ1 : ℕ) + 1))
theorem roundRobinPartition_def (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : roundRobinPartition φ hτ0 hτ1 =
      Finpartition.ker (fun s : S ↦
        (⟨(φ.symm s).1 % (⌊τ * Fintype.card S⌋₊ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (⌊τ * Fintype.card S⌋₊ + 1))) := rfl
private lemma mem_part_roundRobinPartition_iff {φ : Fin (Fintype.card S) ≃ S} {τ : ℝ}
    {hτ0 : 0 ≤ τ} {hτ1 : τ < 1} {s t : S} : t ∈ (roundRobinPartition φ hτ0 hτ1).part s ↔
      (φ.symm s).1 % (⌊τ * Fintype.card S⌋₊ + 1) =
        (φ.symm t).1 % (⌊τ * Fintype.card S⌋₊ + 1) := by
  rw [roundRobinPartition_def, Finpartition.mem_part_ker_iff, Fin.ext_iff]
/-- Every block of `roundRobinPartition φ hτ0 hτ1` contains `φ j` for some
`j ≤ equiprobableQuantileFin hτ0 hτ1`. -/
theorem exists_le_equiprobableQuantileFin_mem_of_mem_roundRobinPartition
    (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {B : Finset S}
    (hB : B ∈ (roundRobinPartition φ hτ0 hτ1).parts) :
    ∃ j ≤ equiprobableQuantileFin hτ0 hτ1, φ j ∈ B := by
  obtain ⟨s, hs⟩ := (roundRobinPartition φ hτ0 hτ1).nonempty_of_mem_parts hB
  let q := equiprobableQuantileFin (S := S) hτ0 hτ1
  let r := (φ.symm s).1 % ((q : ℕ) + 1)
  have hr_lt : r < (q : ℕ) + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hr_le : r ≤ (q : ℕ) := Nat.lt_succ_iff.mp hr_lt
  let j : Fin (Fintype.card S) := ⟨r, lt_of_le_of_lt hr_le q.2⟩
  refine ⟨j, Fin.le_def.mpr hr_le, ?_⟩
  rw [← (roundRobinPartition φ hτ0 hτ1).part_eq_of_mem hB hs, mem_part_roundRobinPartition_iff]
  change r = (φ.symm (φ j)).1 % ((q : ℕ) + 1)
  rw [Equiv.symm_apply_apply]; exact (Nat.mod_eq_of_lt hr_lt).symm
/-- `roundRobinPartition φ hτ0 hτ1` has `⌊τ * Fintype.card S⌋₊ + 1` nonempty parts. -/
theorem card_parts_roundRobinPartition (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    #(roundRobinPartition φ hτ0 hτ1).parts = ⌊τ * Fintype.card S⌋₊ + 1 := by
  let q := equiprobableQuantileFin (S := S) hτ0 hτ1
  have hm_le : (q : ℕ) + 1 ≤ Fintype.card S := q.2
  symm; change (q : ℕ) + 1 = #(roundRobinPartition φ hτ0 hτ1).parts
  rw [← Fintype.card_fin ((q : ℕ) + 1), ← Finset.card_univ]
  refine Finset.card_bij (fun (r : Fin ((q : ℕ) + 1)) _ ↦
      (roundRobinPartition φ hτ0 hτ1).part (φ ⟨r.1, lt_of_lt_of_le r.2 hm_le⟩))
    (fun r _ ↦ (roundRobinPartition φ hτ0 hτ1).part_mem.mpr (Finset.mem_univ _))
    (fun r₁ _ r₂ _ heq ↦ ?_) fun B hB ↦ ?_
  · have hmem : φ ⟨r₂.1, lt_of_lt_of_le r₂.2 hm_le⟩ ∈
        (roundRobinPartition φ hτ0 hτ1).part (φ ⟨r₁.1, lt_of_lt_of_le r₁.2 hm_le⟩) := by
      rw [heq]; exact (roundRobinPartition φ hτ0 hτ1).mem_part (Finset.mem_univ _)
    rw [mem_part_roundRobinPartition_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hmem
    exact Fin.ext ((Nat.mod_eq_of_lt r₁.2).symm.trans (hmem.trans (Nat.mod_eq_of_lt r₂.2)))
  · obtain ⟨j, hjq, hjB⟩ := exists_le_equiprobableQuantileFin_mem_of_mem_roundRobinPartition φ
      hτ0 hτ1 hB
    exact ⟨⟨j.1, Nat.lt_succ_of_le (Fin.le_def.mp hjq)⟩, Finset.mem_univ _,
      (roundRobinPartition φ hτ0 hτ1).part_eq_of_mem hB hjB⟩
/-- **Strong initial round-robin partition bound**: when `φ` orders singleton `subsetMinCost`
nonincreasingly and `BddBelow (f '' Xset)`, `roundRobinPartition` dominates the quantile bound. -/
theorem subsetMinCost_equiprobableQuantile_le_lowerPartitionVal_roundRobinPartition
    {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} (φ : Fin (Fintype.card S) ≃ S) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hmono : ∀ i j, i ≤ j → subsetMinCost Xset f Xs {φ j} ≤ subsetMinCost Xset f Xs {φ i})
    (hbdd : BddBelow (f '' Xset)) :
    subsetMinCost Xset f Xs {φ (equiprobableQuantileFin hτ0 hτ1)} ≤
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (roundRobinPartition φ hτ0 hτ1) := by
  rw [lowerPartitionVal_eq_inf_subsetMinCost_of_card_eq_floor_add_one hτ0
    (card_parts_roundRobinPartition φ hτ0 hτ1) (hbdd.mono (Set.image_mono fun _ hx ↦ hx.1))
    (fun _ _ ↦ hbdd.mono (Set.image_mono Set.inter_subset_left))]
  refine Finset.le_inf fun B hB ↦ ?_
  obtain ⟨j, hjq, hjB⟩ := exists_le_equiprobableQuantileFin_mem_of_mem_roundRobinPartition φ hτ0
    hτ1 hB
  exact (hmono j (equiprobableQuantileFin hτ0 hτ1) hjq).trans
    (subsetMinCost_mono_of_subset (Finset.singleton_subset_iff.mpr hjB)
      (hbdd.mono (Set.image_mono Set.inter_subset_left)))
end RoundRobinPartition
end QuantileAndRoundRobin
/-! ### 3. Bilevel split problem and single-level LP-dual reformulation -/
section SplitAssignment
variable {S ι : Type*}
/-- Subset `{s ∈ R₁ | π s b = 1}` of scenarios in `R₁` assigned to branch `b : ι` by `π`. -/
noncomputable def assignedSplitSubset (R₁ : Finset S) (π : S → ι → ℝ) (b : ι) : Finset S :=
  R₁.filter fun s ↦ π s b = 1
theorem assignedSplitSubset_def (R₁ : Finset S) (π : S → ι → ℝ) (b : ι) :
    assignedSplitSubset R₁ π b = R₁.filter (fun s ↦ π s b = 1) := rfl
@[simp, grind =] theorem mem_assignedSplitSubset_iff {R₁ : Finset S} {π : S → ι → ℝ} {b : ι}
    {s : S} : s ∈ assignedSplitSubset R₁ π b ↔ s ∈ R₁ ∧ π s b = 1 := Finset.mem_filter
variable [DecidableEq S] [Fintype ι]
/-- Upper-level split-assignment feasibility of `π : S → ι → ℝ` on `R₁` relative to `infS`: `π` is
binary on `R₁`, partitions `R₁` across `ι`, and assigns `≥ 1` element of `R₁ ∩ infS` per branch. -/
def IsSplitAssignment (R₁ infS : Finset S) (π : S → ι → ℝ) : Prop :=
  (∀ s ∈ R₁, ∀ b, Optimization.IsBinary (π s b)) ∧
    (∀ s ∈ R₁, ∑ b : ι, π s b = 1) ∧ ∀ b : ι, 1 ≤ ∑ s ∈ R₁ ∩ infS, π s b
theorem isSplitAssignment_def (R₁ infS : Finset S) (π : S → ι → ℝ) :
    IsSplitAssignment R₁ infS π ↔ (∀ s ∈ R₁, ∀ b, Optimization.IsBinary (π s b)) ∧
      (∀ s ∈ R₁, ∑ b : ι, π s b = 1) ∧ ∀ b : ι, 1 ≤ ∑ s ∈ R₁ ∩ infS, π s b := Iff.rfl
@[simp, grind =] theorem isSplitAssignment_iff {R₁ infS : Finset S} {π : S → ι → ℝ} :
    IsSplitAssignment R₁ infS π ↔ (∀ s ∈ R₁, ∀ b, Optimization.IsBinary (π s b)) ∧
      (∀ s ∈ R₁, ∑ b : ι, π s b = 1) ∧ ∀ b : ι, 1 ≤ ∑ s ∈ R₁ ∩ infS, π s b := Iff.rfl
/-- Under `IsSplitAssignment R₁ infS π`, every branch receives a scenario from `R₁ ∩ infS`. -/
theorem IsSplitAssignment.assignedSplitSubset_inter_nonempty {R₁ infS : Finset S} {π : S → ι → ℝ}
    (hπ : IsSplitAssignment R₁ infS π) (b : ι) :
    (assignedSplitSubset R₁ π b ∩ infS).Nonempty := by
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
  have hzero : ∑ s ∈ R₁ ∩ infS, π s b = 0 := Finset.sum_eq_zero fun s hs ↦ by
    obtain ⟨hsR, hsi⟩ := Finset.mem_inter.mp hs
    refine (hπ.1 s hsR b).eq_zero_of_ne_one fun h1 ↦ ?_
    have hmem : s ∈ assignedSplitSubset R₁ π b ∩ infS :=
      Finset.mem_inter.mpr ⟨mem_assignedSplitSubset_iff.mpr ⟨hsR, h1⟩, hsi⟩
    rw [hnot] at hmem; exact Finset.notMem_empty s hmem
  linarith [hπ.2.2 b]
end SplitAssignment
section LowerLevelSplitLP
variable {S ι mX n : Type*} {κ : S → Type*} [Fintype n]
/-- Primal feasibility of `x : n → ℝ` for the lower-level LP of branch `b : ι` under `π`. -/
def IsSplitLowerLPFeasible (AX : Matrix mX n ℝ) (bX : mX → ℝ) (AS : ∀ s : S, Matrix (κ s) n ℝ)
    (bS : ∀ s : S, κ s → ℝ) (R₁ : Finset S) (π : S → ι → ℝ) (b : ι) (x : n → ℝ) : Prop :=
  LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x ∧
    ∀ s ∈ R₁, ∀ i, π s b * bS s i ≤ π s b * (AS s *ᵥ x) i
/-- Extended-real optimal value in `WithTop ℝ` of the lower-level LP for branch `b : ι`. -/
noncomputable def splitLowerLPVal (AX : Matrix mX n ℝ) (bX : mX → ℝ)
    (AS : ∀ s : S, Matrix (κ s) n ℝ) (bS : ∀ s : S, κ s → ℝ) (c : n → ℝ) (R₁ : Finset S)
    (π : S → ι → ℝ) (b : ι) : WithTop ℝ :=
  sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : WithTop ℝ)) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x})
variable {AX : Matrix mX n ℝ} {bX : mX → ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ}
  {bS : ∀ s : S, κ s → ℝ} {c : n → ℝ} {R₁ : Finset S} {π : S → ι → ℝ} {b : ι}
theorem isSplitLowerLPFeasible_def {x : n → ℝ} : IsSplitLowerLPFeasible AX bX AS bS R₁ π b x ↔
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x ∧
      ∀ s ∈ R₁, ∀ i, π s b * bS s i ≤ π s b * (AS s *ᵥ x) i := Iff.rfl
@[simp, grind =] theorem isSplitLowerLPFeasible_iff {x : n → ℝ} :
    IsSplitLowerLPFeasible AX bX AS bS R₁ π b x ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x ∧
        ∀ s ∈ R₁, ∀ i, π s b * bS s i ≤ π s b * (AS s *ᵥ x) i := Iff.rfl
theorem splitLowerLPVal_def : splitLowerLPVal AX bX AS bS c R₁ π b =
    sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : WithTop ℝ)) ''
      {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x}) := rfl
private lemma splitLowerLPVal_le_of_feasible
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x}))
    {x : n → ℝ} (hx : IsSplitLowerLPFeasible AX bX AS bS R₁ π b x) :
    splitLowerLPVal AX bX AS bS c R₁ π b ≤ ((c ⬝ᵥ x : ℝ) : WithTop ℝ) := sInf_coe_image_le hbdd hx
private lemma le_splitLowerLPVal {v : WithTop ℝ}
    (h : ∀ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x → v ≤ ((c ⬝ᵥ x : ℝ) : WithTop ℝ)) :
    v ≤ splitLowerLPVal AX bX AS bS c R₁ π b :=
  le_sInf_coe_image_of_forall (f := (c ⬝ᵥ ·))
    (T := {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x}) h
private lemma le_splitLowerLPVal_iff
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x}))
    {v : WithTop ℝ} : v ≤ splitLowerLPVal AX bX AS bS c R₁ π b ↔
      ∀ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x → v ≤ ((c ⬝ᵥ x : ℝ) : WithTop ℝ) :=
  le_sInf_coe_image_iff (f := (c ⬝ᵥ ·)) hbdd
/-- For binary `π · b` on `R₁`, `IsSplitLowerLPFeasible` coincides with base primal feasibility and
joint scenario feasibility over `assignedSplitSubset R₁ π b`. -/
theorem isSplitLowerLPFeasible_iff_mem_partFeasibleSet_assignedSplitSubset
    (hbin : ∀ s ∈ R₁, Optimization.IsBinary (π s b)) {x : n → ℝ} :
    IsSplitLowerLPFeasible AX bX AS bS R₁ π b x ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x ∧
        x ∈ partFeasibleSet
          (fun s ↦ {y | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (AS s) (bS s) y})
          (assignedSplitSubset R₁ π b) := by
  rw [isSplitLowerLPFeasible_iff, mem_partFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs ↦ ?_, fun h s hsR i ↦ ?_⟩
  · obtain ⟨hsR, h1⟩ := mem_assignedSplitSubset_iff.mp hs
    exact LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff.mpr fun i ↦ by
      simpa only [h1, one_mul] using h s hsR i
  · rcases (Optimization.isBinary_iff _).mp (hbin s hsR) with h0 | h1
    · simp only [h0, zero_mul, le_rfl]
    · simpa only [h1, one_mul] using LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff.mp
        (h s (mem_assignedSplitSubset_iff.mpr ⟨hsR, h1⟩)) i
/-- For binary `π · b` on `R₁`, `splitLowerLPVal` equals `subsetMinCost` on
`assignedSplitSubset R₁ π b` for continuous linear feasible sets. -/
theorem splitLowerLPVal_eq_subsetMinCost_assignedSplitSubset
    (hbin : ∀ s ∈ R₁, Optimization.IsBinary (π s b)) :
    splitLowerLPVal AX bX AS bS c R₁ π b =
      subsetMinCost {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x} (c ⬝ᵥ ·)
        (fun s ↦ {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (AS s) (bS s) x})
        (assignedSplitSubset R₁ π b) := by
  rw [splitLowerLPVal_def, subsetMinCost_def, show {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π
    b x} = {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x} ∩
      partFeasibleSet (fun s ↦ {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (AS s)
        (bS s) x}) (assignedSplitSubset R₁ π b) from
    Set.ext fun _ ↦ isSplitLowerLPFeasible_iff_mem_partFeasibleSet_assignedSplitSubset hbin]
end LowerLevelSplitLP
private lemma one_sub_le_ite_eq_zero_iff_eq_mul {p y : ℝ} (hp : Optimization.IsBinary p) :
    1 - p ≤ (if y = 0 then (1 : ℝ) else 0) ↔ y = p * y := by
  rcases (Optimization.isBinary_iff _).mp hp with rfl | rfl
  · split_ifs with hy <;> simp [hy]
  · split_ifs <;> norm_num
section SingleLevelSplitDefs
variable {S ι mX n : Type*} {κ : S → Type*}
  [DecidableEq S] [Fintype ι] [Fintype mX] [∀ s, Fintype (κ s)]
/-- **Repaired single-level split feasibility**: `π` is a valid split assignment and for each
branch `b : ι`, `(ηX b, ηS b)` is dual feasible with dual objective `≥ α` and indicator inequality
`1 - π s.1 b ≤ (if ηS b s i = 0 then 1 else 0)` forcing unassigned scenario duals to vanish. -/
def IsRepairedSingleLevelSplitFeasible (AX : Matrix mX n ℝ) (bX : mX → ℝ)
    (AS : ∀ s : S, Matrix (κ s) n ℝ) (bS : ∀ s : S, κ s → ℝ) (c : n → ℝ) (R₁ infS : Finset S)
    (π : S → ι → ℝ) (ηX : ι → mX → ℝ) (ηS : ι → ∀ s : R₁, κ s.1 → ℝ) (α : ℝ) : Prop :=
  IsSplitAssignment R₁ infS π ∧ ∀ b : ι,
    α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧ AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧
      (∀ i, 0 ≤ ηX b i) ∧ (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
      ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b ≤ (if ηS b s i = 0 then (1 : ℝ) else 0)
/-- **Paper-literal single-level split feasibility** using literal equality
`1 - π s.1 b = (if ηS b s i = 0 then 1 else 0)`. -/
def IsPaperLiteralSingleLevelSplitFeasible (AX : Matrix mX n ℝ) (bX : mX → ℝ)
    (AS : ∀ s : S, Matrix (κ s) n ℝ) (bS : ∀ s : S, κ s → ℝ) (c : n → ℝ) (R₁ infS : Finset S)
    (π : S → ι → ℝ) (ηX : ι → mX → ℝ) (ηS : ι → ∀ s : R₁, κ s.1 → ℝ) (α : ℝ) : Prop :=
  IsSplitAssignment R₁ infS π ∧ ∀ b : ι,
    α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧ AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧
      (∀ i, 0 ≤ ηX b i) ∧ (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
      ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b = (if ηS b s i = 0 then (1 : ℝ) else 0)
variable {AX : Matrix mX n ℝ} {bX : mX → ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ}
  {bS : ∀ s : S, κ s → ℝ} {c : n → ℝ} {R₁ infS : Finset S} {π : S → ι → ℝ}
  {ηX : ι → mX → ℝ} {ηS : ι → ∀ s : R₁, κ s.1 → ℝ} {α : ℝ}
theorem isRepairedSingleLevelSplitFeasible_def :
    IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α ↔
      IsSplitAssignment R₁ infS π ∧ ∀ b : ι, α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧
        AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧ (∀ i, 0 ≤ ηX b i) ∧
        (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
        ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b ≤ (if ηS b s i = 0 then (1 : ℝ) else 0) := Iff.rfl
@[simp, grind =] theorem isRepairedSingleLevelSplitFeasible_iff :
    IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α ↔
      IsSplitAssignment R₁ infS π ∧ ∀ b : ι, α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧
        AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧ (∀ i, 0 ≤ ηX b i) ∧
        (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
        ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b ≤ (if ηS b s i = 0 then (1 : ℝ) else 0) := Iff.rfl
theorem isPaperLiteralSingleLevelSplitFeasible_def :
    IsPaperLiteralSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α ↔
      IsSplitAssignment R₁ infS π ∧ ∀ b : ι, α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧
        AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧ (∀ i, 0 ≤ ηX b i) ∧
        (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
        ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b = (if ηS b s i = 0 then (1 : ℝ) else 0) := Iff.rfl
@[simp, grind =] theorem isPaperLiteralSingleLevelSplitFeasible_iff :
    IsPaperLiteralSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α ↔
      IsSplitAssignment R₁ infS π ∧ ∀ b : ι, α ≤ bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s ∧
        AXᵀ *ᵥ ηX b + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηS b s = c ∧ (∀ i, 0 ≤ ηX b i) ∧
        (∀ (s : R₁) (i : κ s.1), 0 ≤ ηS b s i) ∧
        ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b = (if ηS b s i = 0 then (1 : ℝ) else 0) := Iff.rfl
/-- Every paper-literal feasible single-level split solution is repaired-feasible. -/
theorem IsPaperLiteralSingleLevelSplitFeasible.to_repaired
    (h : IsPaperLiteralSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α) :
    IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α :=
  ⟨h.1, fun b ↦
    let ⟨hobj, heq, hnX, hnS, hind⟩ := h.2 b; ⟨hobj, heq, hnX, hnS, fun s i ↦ (hind s i).le⟩⟩
end SingleLevelSplitDefs
section StackedSplitHelpers
variable {S ι mX n : Type*} {κ : S → Type*}
private def splitStackedMatrix (AX : Matrix mX n ℝ) (AS : ∀ s : S, Matrix (κ s) n ℝ)
    (R₁ : Finset S) (π : S → ι → ℝ) (b : ι) : Matrix (mX ⊕ Σ s : R₁, κ s.1) n ℝ :=
  Matrix.fromRows AX (LinearProgramming.sigmaRowMatrix fun s : R₁ ↦ π s.1 b • AS s.1)
private def splitStackedRhs (bX : mX → ℝ) (bS : ∀ s : S, κ s → ℝ) (R₁ : Finset S)
    (π : S → ι → ℝ) (b : ι) : (mX ⊕ Σ s : R₁, κ s.1) → ℝ :=
  Sum.elim bX fun idx ↦ π idx.1.1 b * bS idx.1.1 idx.2
private lemma isUnrestrictedIneqPrimalFeasible_splitStacked_iff [Fintype n]
    {AX : Matrix mX n ℝ} {bX : mX → ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ}
    {bS : ∀ s : S, κ s → ℝ} {R₁ : Finset S} {π : S → ι → ℝ} {b : ι} {x : n → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (splitStackedMatrix AX AS R₁ π b) (splitStackedRhs bX bS R₁ π b) x ↔
      IsSplitLowerLPFeasible AX bX AS bS R₁ π b x := by
  rw [splitStackedMatrix, splitStackedRhs,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isSplitLowerLPFeasible_iff]
  refine and_congr_right fun _ ↦ ⟨fun h s hs i ↦ ?_, fun h idx ↦ ?_⟩
  · simpa only [LinearProgramming.sigmaRowMatrix_mulVec_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul] using h ⟨⟨s, hs⟩, i⟩
  · simpa only [LinearProgramming.sigmaRowMatrix_mulVec_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul] using h idx.1.1 idx.1.2 idx.2
private lemma splitStackedRhs_dotProduct_sumElim [Fintype mX] [∀ s, Fintype (κ s)]
    (bX : mX → ℝ) (bS : ∀ s : S, κ s → ℝ) (R₁ : Finset S) (π : S → ι → ℝ) (b : ι)
    (yX : mX → ℝ) (yS : (Σ s : R₁, κ s.1) → ℝ) :
    splitStackedRhs bX bS R₁ π b ⬝ᵥ Sum.elim yX yS =
      bX ⬝ᵥ yX + ∑ s : R₁, bS s.1 ⬝ᵥ (fun i ↦ π s.1 b * yS ⟨s, i⟩) := by
  rw [splitStackedRhs, sumElim_dotProduct_sumElim, LinearProgramming.sigma_dotProduct]
  refine congrArg (bX ⬝ᵥ yX + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isUnrestrictedIneqDualFeasible_splitStacked_iff [Fintype mX] [∀ s, Fintype (κ s)]
    {AX : Matrix mX n ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ} {c : n → ℝ} {R₁ : Finset S}
    {π : S → ι → ℝ} {b : ι} {yX : mX → ℝ} {yS : (Σ s : R₁, κ s.1) → ℝ} :
    LinearProgramming.IsUnrestrictedIneqDualFeasible
        (splitStackedMatrix AX AS R₁ π b) c (Sum.elim yX yS) ↔
      AXᵀ *ᵥ yX + ∑ s : R₁, (AS s.1)ᵀ *ᵥ (fun i ↦ π s.1 b * yS ⟨s, i⟩) = c ∧
        (∀ i, 0 ≤ yX i) ∧ ∀ (s : R₁) (i : κ s.1), 0 ≤ yS ⟨s, i⟩ := by
  rw [splitStackedMatrix, LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff,
    LinearProgramming.sigmaRowMatrix_transpose_mulVec, Sigma.forall]
  have hsum : (∑ s : R₁, (π s.1 b • AS s.1)ᵀ *ᵥ fun i ↦ yS ⟨s, i⟩) =
      ∑ s : R₁, (AS s.1)ᵀ *ᵥ fun i ↦ π s.1 b * yS ⟨s, i⟩ :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Matrix.transpose_smul, Matrix.smul_mulVec,
        ← Matrix.mulVec_smul (AS s.1)ᵀ (π s.1 b) (fun i ↦ yS ⟨s, i⟩)]; rfl
  rw [hsum]
end StackedSplitHelpers

section SingleLevelSplitDuality
variable {S ι mX n : Type*} {κ : S → Type*}
  [DecidableEq S] [Fintype ι] [Fintype mX] [Fintype n] [∀ s, Fintype (κ s)]
  {AX : Matrix mX n ℝ} {bX : mX → ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ}
  {bS : ∀ s : S, κ s → ℝ} {c : n → ℝ} {R₁ infS : Finset S} {π : S → ι → ℝ}
  {ηX : ι → mX → ℝ} {ηS : ι → ∀ s : R₁, κ s.1 → ℝ} {α : ℝ}
/-- Pointwise weak-duality soundness: any feasible single-level split solution satisfies
`α ≤ c ⬝ᵥ x` for every lower-level primal feasible `x` on every branch `b : ι`. -/
theorem IsRepairedSingleLevelSplitFeasible.le_dotProduct_of_isSplitLowerLPFeasible
    (h : IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α)
    (b : ι) {x : n → ℝ} (hx : IsSplitLowerLPFeasible AX bX AS bS R₁ π b x) : α ≤ c ⬝ᵥ x := by
  obtain ⟨hobj, heq, hnX, hnS, hind⟩ := h.2 b
  have hfun : ∀ s : R₁, (fun i ↦ π s.1 b * ηS b s i) = ηS b s := fun s ↦ funext fun i ↦
    ((one_sub_le_ite_eq_zero_iff_eq_mul (h.1.1 s.1 s.2 b)).mp (hind s i)).symm
  let y : (mX ⊕ Σ s : R₁, κ s.1) → ℝ := Sum.elim (ηX b) fun idx ↦ ηS b idx.1 idx.2
  have hy : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (splitStackedMatrix AX AS R₁ π b) c y :=
    isUnrestrictedIneqDualFeasible_splitStacked_iff.mpr ⟨by simpa only [hfun] using heq, hnX, hnS⟩
  have hrhs : splitStackedRhs bX bS R₁ π b ⬝ᵥ y = bX ⬝ᵥ ηX b + ∑ s : R₁, bS s.1 ⬝ᵥ ηS b s := by
    simpa only [y, hfun] using
      splitStackedRhs_dotProduct_sumElim bX bS R₁ π b (ηX b) (fun idx ↦ ηS b idx.1 idx.2)
  exact (hobj.trans_eq hrhs.symm).trans (LinearProgramming.unrestrictedIneq_weak_duality
    (isUnrestrictedIneqPrimalFeasible_splitStacked_iff.mpr hx) hy)
/-- **Unconditional extended-real weak-duality soundness**: `(α : WithTop ℝ) ≤ splitLowerLPVal` for
every branch `b : ι`. -/
theorem IsRepairedSingleLevelSplitFeasible.coe_le_splitLowerLPVal
    (h : IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α) (b : ι) :
    (α : WithTop ℝ) ≤ splitLowerLPVal AX bX AS bS c R₁ π b :=
  le_splitLowerLPVal fun _ hx ↦
    WithTop.coe_le_coe.mpr (h.le_dotProduct_of_isSplitLowerLPFeasible b hx)
/-- **Mixed-integer subset-cost soundness**: for any restriction `Xint` of the base LP domain, any
feasible single-level split solution bounds `subsetMinCost` on `assignedSplitSubset R₁ π b` below.
-/
theorem IsRepairedSingleLevelSplitFeasible.coe_le_subsetMinCost {Xint : Set (n → ℝ)}
    (h : IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α)
    (hXint : Xint ⊆ {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible AX bX x}) (b : ι) :
    (α : WithTop ℝ) ≤ subsetMinCost Xint (c ⬝ᵥ ·)
      (fun s ↦ {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (AS s) (bS s) x})
      (assignedSplitSubset R₁ π b) :=
  le_subsetMinCost fun _ hxX hxB ↦ WithTop.coe_le_coe.mpr
    (h.le_dotProduct_of_isSplitLowerLPFeasible b
      ((isSplitLowerLPFeasible_iff_mem_partFeasibleSet_assignedSplitSubset
        (fun s hs ↦ h.1.1 s hs b)).mpr ⟨hXint hxX, hxB⟩))
/-- **Exact bilevel-to-single-level LP duality (pointwise form)**: under branch primal feasibility,
`π` is a valid split assignment with all branch LPs bounded below by `α` iff dual multipliers
`(ηX, ηS)` exist satisfying `IsRepairedSingleLevelSplitFeasible`. -/
theorem isSplitAssignment_and_forall_le_dotProduct_iff_exists_repaired
    (hfeas : ∀ b : ι, ∃ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x) :
    (IsSplitAssignment R₁ infS π ∧
      ∀ (b : ι) (x : n → ℝ), IsSplitLowerLPFeasible AX bX AS bS R₁ π b x → α ≤ c ⬝ᵥ x) ↔
      ∃ ηX ηS, IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α := by
  refine ⟨fun ⟨hπ, hbound⟩ ↦ ?_, fun ⟨ηX, ηS, hrep⟩ ↦
    ⟨hrep.1, fun b _ hx ↦ hrep.le_dotProduct_of_isSplitLowerLPFeasible b hx⟩⟩
  have hbranch : ∀ b : ι, ∃ (ηXb : mX → ℝ) (ηSb : ∀ s : R₁, κ s.1 → ℝ),
      α ≤ bX ⬝ᵥ ηXb + ∑ s : R₁, bS s.1 ⬝ᵥ ηSb s ∧
        AXᵀ *ᵥ ηXb + ∑ s : R₁, (AS s.1)ᵀ *ᵥ ηSb s = c ∧
        (∀ i, 0 ≤ ηXb i) ∧ (∀ (s : R₁) (i : κ s.1), 0 ≤ ηSb s i) ∧
        ∀ (s : R₁) (i : κ s.1), 1 - π s.1 b ≤ (if ηSb s i = 0 then (1 : ℝ) else 0) := by
    intro b; obtain ⟨x₀, hx₀⟩ := hfeas b
    obtain ⟨y, hy, hαy⟩ :=
      (LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible
        ⟨x₀, isUnrestrictedIneqPrimalFeasible_splitStacked_iff.mpr hx₀⟩).mp
        fun x hx ↦ hbound b x (isUnrestrictedIneqPrimalFeasible_splitStacked_iff.mp hx)
    have hy_eq : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := (Sum.elim_comp_inl_inr y).symm
    rw [hy_eq, isUnrestrictedIneqDualFeasible_splitStacked_iff] at hy
    rw [hy_eq, splitStackedRhs_dotProduct_sumElim] at hαy
    obtain ⟨hc, hnX, hnS⟩ := hy
    refine ⟨y ∘ Sum.inl, fun s i ↦ π s.1 b * y (Sum.inr ⟨s, i⟩), hαy, hc, hnX,
      fun s i ↦ mul_nonneg (hπ.1 s.1 s.2 b).nonneg (hnS s i), fun s i ↦ ?_⟩
    rw [one_sub_le_ite_eq_zero_iff_eq_mul (hπ.1 s.1 s.2 b), ← mul_assoc,
      (hπ.1 s.1 s.2 b).mul_self]
  choose ηX ηS hη using hbranch; exact ⟨ηX, ηS, hπ, hη⟩
/-- **Repaired single-level split equivalence (`splitLowerLPVal` form)**: under branch primal
feasibility and `BddBelow`, `(α : WithTop ℝ) ≤ splitLowerLPVal` for all `b : ι` with
`IsSplitAssignment R₁ infS π` holds iff `∃ ηX ηS, IsRepairedSingleLevelSplitFeasible`. -/
theorem isSplitAssignment_and_le_splitLowerLPVal_iff_exists_repaired
    (hfeas : ∀ b : ι, ∃ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x)
    (hbdd : ∀ b : ι, BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x})) :
    (IsSplitAssignment R₁ infS π ∧
      ∀ b : ι, (α : WithTop ℝ) ≤ splitLowerLPVal AX bX AS bS c R₁ π b) ↔
      ∃ ηX ηS, IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α := by
  rw [← isSplitAssignment_and_forall_le_dotProduct_iff_exists_repaired hfeas]
  refine and_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
  rw [le_splitLowerLPVal_iff (hbdd b)]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ WithTop.coe_le_coe
end SingleLevelSplitDuality
section BoolSingleLevelSplitDuality
variable {S mX n : Type*} {κ : S → Type*}
  [DecidableEq S] [Fintype mX] [Fintype n] [∀ s, Fintype (κ s)]
/-- **Two-way `{R_left, R_right}` specialization (`ι = Bool`)**: under branch primal feasibility and
`BddBelow`, `(α : WithTop ℝ) ≤ min (splitLowerLPVal ... false) (splitLowerLPVal ... true)` with
`IsSplitAssignment R₁ infS π` holds iff `∃ ηX ηS, IsRepairedSingleLevelSplitFeasible`. -/
theorem isSplitAssignment_and_le_min_splitLowerLPVal_iff_exists_repaired
    {AX : Matrix mX n ℝ} {bX : mX → ℝ} {AS : ∀ s : S, Matrix (κ s) n ℝ} {bS : ∀ s : S, κ s → ℝ}
    {c : n → ℝ} {R₁ infS : Finset S} {π : S → Bool → ℝ} {α : ℝ}
    (hfeas : ∀ b : Bool, ∃ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x)
    (hbdd : ∀ b : Bool,
      BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x})) :
    (IsSplitAssignment R₁ infS π ∧
      (α : WithTop ℝ) ≤ min (splitLowerLPVal AX bX AS bS c R₁ π false)
        (splitLowerLPVal AX bX AS bS c R₁ π true)) ↔
      ∃ ηX ηS, IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α := by
  rw [← isSplitAssignment_and_le_splitLowerLPVal_iff_exists_repaired hfeas hbdd, le_min_iff,
    Bool.forall_bool]
end BoolSingleLevelSplitDuality
/-! ### 4. Projection heuristic for recovering feasible solutions -/
section ProjectionHeuristic
variable {S X : Type*} [Fintype S]
/-- **Projection heuristic soundness**: on nonempty `S` with `0 ≤ τ` and
`Fintype.card S - ⌊τ * Fintype.card S⌋₊ ≤ #E`, every `x_bar ∈ Xset ∩ partFeasibleSet Xs E` is
weighted-JCC feasible under equiprobable weights. -/
theorem isWeightedJCCFeasible_of_mem_projectionSet [Nonempty S] {Xset : Set X} {Xs : S → Set X}
    {τ : ℝ} (hτ : 0 ≤ τ) {E : Finset S} (hE : Fintype.card S - ⌊τ * Fintype.card S⌋₊ ≤ #E)
    {x_bar : X} (hxX : x_bar ∈ Xset) (hxE : x_bar ∈ partFeasibleSet Xs E) :
    IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x_bar := by
  rw [isWeightedJCCFeasible_uniform_iff hτ]
  have hcardE : #E ≤ #(feasibleScenarios Xs x_bar) := Finset.card_le_card fun s hs ↦
    mem_feasibleScenarios_iff.mpr (mem_partFeasibleSet_iff.mp hxE s hs)
  have htot := card_feasibleScenarios_add_card_infeasibleScenarios Xs x_bar
  exact ⟨hxX, by omega⟩
/-- **Projection heuristic upper bound**: `weightedJCCVal ≤ subsetMinCost Xset f Xs E` whenever
`Fintype.card S - ⌊τ * Fintype.card S⌋₊ ≤ #E`, `0 ≤ τ`, and the JCC feasible set is `BddBelow`. -/
theorem weightedJCCVal_le_subsetMinCost_projectionSet [Nonempty S] {Xset : Set X} {f : X → ℝ}
    {Xs : S → Set X} {τ : ℝ} (hτ : 0 ≤ τ) {E : Finset S}
    (hE : Fintype.card S - ⌊τ * Fintype.card S⌋₊ ≤ #E)
    (hbdd : BddBelow (f '' {x | IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x})) :
    weightedJCCVal Xset f Xs (uniformScenarioWeight S) τ ≤ subsetMinCost Xset f Xs E :=
  le_subsetMinCost fun _ hxX hxE ↦
    weightedJCCVal_le_of_feasible hbdd (isWeightedJCCFeasible_of_mem_projectionSet hτ hE hxX hxE)
/-- **Existence of projection supersets**: for any `x : X` and `τ : ℝ`, there exists `E ⊇
feasibleScenarios Xs x` of size `max #(feasibleScenarios Xs x) (Fintype.card S -
⌊τ * Fintype.card S⌋₊)`. -/
theorem exists_projectionSet_superset_feasibleScenarios (Xs : S → Set X) (τ : ℝ) (x : X) :
    ∃ E : Finset S, feasibleScenarios Xs x ⊆ E ∧
      #E = max #(feasibleScenarios Xs x) (Fintype.card S - ⌊τ * Fintype.card S⌋₊) ∧
      Fintype.card S - ⌊τ * Fintype.card S⌋₊ ≤ #E := by
  classical
  have hk : max #(feasibleScenarios Xs x) (Fintype.card S - ⌊τ * Fintype.card S⌋₊) ≤
      #(Finset.univ : Finset S) := by
    rw [Finset.card_univ]; exact max_le (Finset.card_le_univ _) (Nat.sub_le _ _)
  obtain ⟨E, hsub, -, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (feasibleScenarios Xs x)) (le_max_left _ _) hk
  exact ⟨E, hsub, hcard, (le_max_right _ _).trans_eq hcard.symm⟩
/-- For any JCC-infeasible `x ∈ Xset` (`0 ≤ τ`), there exists `E ⊇ feasibleScenarios Xs x` with
exact cardinality `#E = Fintype.card S - ⌊τ * Fintype.card S⌋₊`. -/
theorem exists_projectionSet_of_not_isWeightedJCCFeasible [Nonempty S] {Xset : Set X}
    {Xs : S → Set X} {τ : ℝ} (hτ : 0 ≤ τ) {x : X} (hxX : x ∈ Xset)
    (hnot : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x) :
    ∃ E : Finset S, feasibleScenarios Xs x ⊆ E ∧
      #E = Fintype.card S - ⌊τ * Fintype.card S⌋₊ := by
  obtain ⟨E, hsub, hcard, -⟩ := exists_projectionSet_superset_feasibleScenarios Xs τ x
  have hgt : ⌊τ * Fintype.card S⌋₊ < #(infeasibleScenarios Xs x) := by
    by_contra hle; exact hnot ((isWeightedJCCFeasible_uniform_iff hτ).mpr ⟨hxX, not_lt.mp hle⟩)
  have htot := card_feasibleScenarios_add_card_infeasibleScenarios Xs x
  exact ⟨E, hsub, hcard.trans (max_eq_right (by omega))⟩
end ProjectionHeuristic
/-! ### 5. Non-vacuity and non-tautology witnesses on `Fin 3` and `Fin 2 → ℝ` -/
section Witnesses
private def spBox : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4}
private def spCone : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
private def spObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1
private def spRes (s : Fin 3) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := (s : ℕ) + 1 - x i
private def spPart : Finpartition (Finset.univ : Finset (Fin 3)) :=
  Finpartition.ker fun s : Fin 3 ↦ decide (s = 0)
private lemma parts_spPart : spPart.parts = {{0}, {1, 2}} := by
  ext B; rw [spPart, Finpartition.mem_parts_ker_iff]; decide +revert
private lemma floor_one_third_three : ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ = 1 := by
  rw [show (1 / 3 : ℝ) * Fintype.card (Fin 3) = 1 by norm_num [Fintype.card_fin], Nat.floor_one]
private lemma floor_one_fourth_three : ⌊(1 / 4 : ℝ) * Fintype.card (Fin 3)⌋₊ = 0 :=
  Nat.floor_eq_zero.mpr (by norm_num [Fintype.card_fin])
private lemma mem_ineqScenarioSet_spRes_iff {s : Fin 3} {x : Fin 2 → ℝ} :
    x ∈ ineqScenarioSet spRes s ↔ ((s : ℕ) : ℝ) + 1 ≤ x 0 ∧ ((s : ℕ) : ℝ) + 1 ≤ x 1 := by
  rw [mem_ineqScenarioSet_iff]
  refine ⟨fun h ↦ ⟨by have h0 := h 0; dsimp [spRes] at h0; linarith,
    by have h1 := h 1; dsimp [spRes] at h1; linarith⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  fin_cases i <;> dsimp [spRes] <;> linarith
private lemma le_of_jcc_spBox {x : Fin 2 → ℝ} (hx : IsWeightedJCCFeasible spBox
    (ineqScenarioSet spRes) (uniformScenarioWeight (Fin 3)) (1 / 3) x) : 2 ≤ x 0 ∧ 2 ≤ x 1 := by
  obtain ⟨_, hcard⟩ := (isWeightedJCCFeasible_uniform_iff (by norm_num)).mp hx
  rw [floor_one_third_three] at hcard; by_contra hnot
  have h1 : (1 : Fin 3) ∈ infeasibleScenarios (ineqScenarioSet spRes) x := by
    rw [mem_infeasibleScenarios_iff, mem_ineqScenarioSet_spRes_iff]
    exact fun ⟨a, b⟩ ↦ hnot ⟨by norm_num at a; linarith, by norm_num at b; linarith⟩
  have h2 : (2 : Fin 3) ∈ infeasibleScenarios (ineqScenarioSet spRes) x := by
    rw [mem_infeasibleScenarios_iff, mem_ineqScenarioSet_spRes_iff]
    exact fun ⟨a, b⟩ ↦ hnot ⟨by norm_num at a; linarith, by norm_num at b; linarith⟩
  exact absurd (Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩) (by omega)
private lemma jcc_spBox_twos : IsWeightedJCCFeasible spBox (ineqScenarioSet spRes)
    (uniformScenarioWeight (Fin 3)) (1 / 3) (fun _ ↦ 2) := by
  rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_one_third_three]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    (Finset.card_le_card (t := {2}) fun u hu ↦ Finset.mem_singleton.mpr ?_).trans (by decide)⟩
  have hnu := mem_ineqScenarioSet_spRes_iff.not.mp (mem_infeasibleScenarios_iff.mp hu)
  fin_cases u <;> norm_num at hnu; rfl
private lemma le_of_lower_spBox {x : Fin 2 → ℝ} (hx : IsLowerPartitionFeasible spBox
    (ineqScenarioSet spRes) (uniformScenarioWeight (Fin 3)) (1 / 3) spPart x) :
    1 ≤ x 0 ∧ 1 ≤ x 1 := by
  obtain ⟨_, hcard⟩ := (isLowerPartitionFeasible_uniform_iff (by norm_num)).mp hx
  rw [floor_one_third_three] at hcard; by_contra hnot
  have h0 : ({0} : Finset (Fin 3)) ∈ infeasibleParts (ineqScenarioSet spRes) spPart x := by
    rw [mem_infeasibleParts_iff, parts_spPart]; refine ⟨by decide, fun hxP ↦ hnot ?_⟩
    simpa using mem_ineqScenarioSet_spRes_iff.mp (mem_partFeasibleSet_iff.mp hxP 0 (by decide))
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ infeasibleParts (ineqScenarioSet spRes) spPart x := by
    rw [mem_infeasibleParts_iff, parts_spPart]; refine ⟨by decide, fun hxP ↦ hnot ?_⟩
    obtain ⟨a, b⟩ := mem_ineqScenarioSet_spRes_iff.mp (mem_partFeasibleSet_iff.mp hxP 1 (by decide))
    norm_num at a b; exact ⟨by linarith, by linarith⟩
  exact absurd (Finset.one_lt_card.mpr ⟨{0}, h0, {1, 2}, h12, by decide⟩) (by omega)
private lemma lower_spBox_ones : IsLowerPartitionFeasible spBox (ineqScenarioSet spRes)
    (uniformScenarioWeight (Fin 3)) (1 / 3) spPart (fun _ ↦ 1) := by
  have hcard : #spPart.parts = ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ + 1 := by
    rw [parts_spPart, floor_one_third_three]; decide
  rw [isLowerPartitionFeasible_uniform_iff_exists_mem_parts_of_card_eq_floor_add_one
    (by norm_num) hcard]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, {0}, by rw [parts_spPart]; decide,
    by rw [partFeasibleSet_singleton, mem_ineqScenarioSet_spRes_iff]; norm_num⟩

/-- **Witnesses for `exactScenarioBigM`, `partitionTightenedBigM`, and projection recovery** on
`Fin 3` and `Fin 2 → ℝ`: `exactScenarioBigM = 1 < 2 = partitionTightenedBigM < 3` with
`IsJCCBigMBound` validity, and `E = {0, 1}` recovers JCC-feasible `(2, 2)` from `(1, 1)`. -/
theorem exists_bigM_tightening_and_projection_witness_fin_three :
    let u := uniformScenarioWeight (Fin 3)
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (x_lb x_ub : Fin 2 → ℝ)
      (E : Finset (Fin 3)),
      IsJCCBigMBound Xset G u (1 / 3) (partitionTightenedBigM Xset G u (1 / 3) P) ∧
      exactScenarioBigM Xset G u (1 / 3) 2 0 = 1 ∧
      partitionTightenedBigM Xset G u (1 / 3) P 2 0 = 2 ∧
      x_lb ∈ Xset ∧ ¬ IsWeightedJCCFeasible Xset (ineqScenarioSet G) u (1 / 3) x_lb ∧
      feasibleScenarios (ineqScenarioSet G) x_lb ⊆ E ∧
      #E = Fintype.card (Fin 3) - ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ ∧
      x_ub ∈ Xset ∧ x_ub ∈ partFeasibleSet (ineqScenarioSet G) E ∧
      IsWeightedJCCFeasible Xset (ineqScenarioSet G) u (1 / 3) x_ub := by
  have hbdd : ∀ (s : Fin 3) (i : Fin 2), BddAbove ((fun x ↦ spRes s x i) ''
      {x | IsLowerPartitionFeasible spBox (ineqScenarioSet spRes)
        (uniformScenarioWeight (Fin 3)) (1 / 3) spPart x}) := fun s i ↦
    ⟨(s : ℕ) + 1, by rintro _ ⟨x, hx, rfl⟩; obtain ⟨a, _, b, _⟩ := hx.1
                     fin_cases i <;> dsimp [spRes] <;> linarith⟩
  have hcardE : #({0, 1} : Finset (Fin 3)) =
      Fintype.card (Fin 3) - ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ := by
    rw [floor_one_third_three, Fintype.card_fin]; decide
  have hxub_E : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ partFeasibleSet (ineqScenarioSet spRes) {0, 1} := by
    rw [mem_partFeasibleSet_iff]; intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs1 <;>
      [skip; rw [Finset.mem_singleton.mp hs1]] <;> rw [mem_ineqScenarioSet_spRes_iff] <;> norm_num
  refine ⟨spBox, spRes, spPart, fun _ ↦ 1, fun _ ↦ 2, {0, 1},
    isJCCBigMBound_partitionTightenedBigM uniformScenarioWeight_nonneg sum_uniformScenarioWeight
      hbdd, ?_, ?_, lower_spBox_ones.1,
    fun hj ↦ by have h2 := (le_of_jcc_spBox hj).1; norm_num at h2, fun s hs ↦ ?_,
    hcardE, jcc_spBox_twos.1, hxub_E,
    isWeightedJCCFeasible_of_mem_projectionSet (by norm_num) hcardE.ge jcc_spBox_twos.1 hxub_E⟩
  · refine le_antisymm (exactScenarioBigM_le ⟨_, jcc_spBox_twos⟩ fun y hy ↦ ?_)
      (by simpa [spRes] using le_exactScenarioBigM (hbdd 2 0 |>.mono (Set.image_mono fun _ hx ↦
        isLowerPartitionFeasible_of_isWeightedJCCFeasible uniformScenarioWeight_nonneg
          sum_uniformScenarioWeight spPart hx)) jcc_spBox_twos)
    obtain ⟨hy0, _⟩ := le_of_jcc_spBox hy; dsimp [spRes]; linarith
  · refine le_antisymm (partitionTightenedBigM_le ⟨_, lower_spBox_ones⟩ fun y hy ↦ ?_)
      (by simpa [spRes] using le_partitionTightenedBigM (hbdd 2 0) lower_spBox_ones)
    obtain ⟨hy0, _⟩ := le_of_lower_spBox hy; dsimp [spRes]; linarith
  · have hs_le := (mem_ineqScenarioSet_spRes_iff.mp (mem_feasibleScenarios_iff.mp hs)).1
    fin_cases s <;> [decide; norm_num at hs_le; norm_num at hs_le]
private def rrScenarioSet : Fin 3 → Set (Fin 2 → ℝ)
  | 0 => {x | 3 ≤ x 0} | 1 => {x | 2 ≤ x 1} | 2 => {x | 1 ≤ x 0 + x 1}
private lemma subsetMinCost_rrScenarioSet (k : Fin 3) :
    subsetMinCost spCone spObj rrScenarioSet {k} = ((3 - (k : ℕ) : ℝ) : WithTop ℝ) := by
  let xk : Fin 2 → ℝ := match k with
    | 0 => fun i ↦ if i = 0 then 3 else 0 | 1 => fun i ↦ if i = 0 then 0 else 2
    | 2 => fun i ↦ if i = 0 then 1 else 0
  have hxX : xk ∈ spCone := by fin_cases k <;> dsimp [spCone, xk] <;> norm_num
  have hxS : xk ∈ partFeasibleSet rrScenarioSet {k} := by
    rw [partFeasibleSet_singleton]; fin_cases k <;> dsimp [rrScenarioSet, xk] <;> norm_num
  have hmin : ∀ y ∈ spCone, y ∈ partFeasibleSet rrScenarioSet {k} → spObj xk ≤ spObj y := by
    intro y hyX hyS; rw [partFeasibleSet_singleton] at hyS
    fin_cases k <;> dsimp [spCone, rrScenarioSet, spObj, xk] at hyX hyS ⊢ <;> linarith
  exact (subsetMinCost_eq_coe_of_isMin hxX hxS hmin).trans
    (WithTop.coe_eq_coe.mpr (by fin_cases k <;> dsimp [spObj, xk] <;> norm_num))
/-- **Witness for `roundRobinPartition` strictly beating the equiprobable quantile bound** on
`Fin 3` and `Fin 2 → ℝ`: with `0 < τ = 1 / 4 < 1` and singleton costs `(3, 2, 1)`, the quantile
bound is `3` whereas `lowerPartitionVal` on `roundRobinPartition` is `5 > 3`. -/
theorem exists_roundRobinPartition_strict_gt_quantile_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 3 → Set (Fin 2 → ℝ))
      (φ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1),
      0 < τ ∧ (∀ i j, i ≤ j → subsetMinCost Xset f Xs {φ j} ≤ subsetMinCost Xset f Xs {φ i}) ∧
      subsetMinCost Xset f Xs {φ (equiprobableQuantileFin hτ0 hτ1)} <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 3)) τ
          (roundRobinPartition φ hτ0 hτ1) := by
  let φ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hτ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hτ1 : (1 / 4 : ℝ) < 1 := by norm_num
  refine ⟨spCone, spObj, rrScenarioSet, φ, 1 / 4, hτ0, hτ1, by norm_num, fun i j hij ↦ by
    rw [subsetMinCost_rrScenarioSet (φ j), subsetMinCost_rrScenarioSet (φ i), WithTop.coe_le_coe]
    exact sub_le_sub_left (Nat.cast_le.mpr (Fin.le_def.mp hij)) 3, ?_⟩
  have hq0 : φ (equiprobableQuantileFin hτ0 hτ1) = 0 := by
    ext; change (equiprobableQuantileFin (S := Fin 3) hτ0 hτ1 : ℕ) = 0
    rw [val_equiprobableQuantileFin, floor_one_fourth_three]
  have hcard := card_parts_roundRobinPartition φ hτ0 hτ1
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp (by rw [hcard, floor_one_fourth_three])
  have hCuniv : C = Finset.univ := by
    have hsup := (roundRobinPartition φ hτ0 hτ1).sup_parts
    rw [hC, Finset.sup_singleton, id_eq] at hsup; exact hsup
  rw [hq0, subsetMinCost_rrScenarioSet 0,
    lowerPartitionVal_eq_inf_subsetMinCost_of_card_eq_floor_add_one hτ0 hcard
      ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact add_nonneg hy.1.1 hy.1.2⟩
      (fun _ _ ↦ ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact add_nonneg hy.1.1 hy.1.2⟩),
    hC, Finset.inf_singleton, hCuniv]
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 2
  have h5 : subsetMinCost spCone spObj rrScenarioSet Finset.univ = (spObj xStar : WithTop ℝ) :=
    subsetMinCost_eq_coe_of_isMin ⟨by dsimp [xStar]; norm_num, by dsimp [xStar]; norm_num⟩
      (mem_partFeasibleSet_iff.mpr fun s _ ↦ by
        fin_cases s <;> dsimp [rrScenarioSet, xStar] <;> norm_num)
      fun y _ hyB ↦ by
        have h0 : 3 ≤ y 0 := mem_partFeasibleSet_iff.mp hyB 0 (Finset.mem_univ 0)
        have h1 : 2 ≤ y 1 := mem_partFeasibleSet_iff.mp hyB 1 (Finset.mem_univ 1)
        dsimp [spObj, xStar]; linarith
  rw [h5]; exact WithTop.coe_lt_coe.mpr (by dsimp [spObj, xStar]; norm_num)
private def splitBS : Fin 3 → Fin 2 → ℝ
  | 0 => fun i ↦ if i = 0 then 1 else 0 | 1 => fun i ↦ if i = 0 then 0 else 2
  | 2 => fun i ↦ if i = 0 then 3 else 0
private def splitPi : Fin 3 → Bool → ℝ
  | 0, false => 1 | 0, true => 0 | 1, false => 1 | 1, true => 0 | 2, false => 0 | 2, true => 1
private def splitEtaX : Bool → Fin 2 → ℝ
  | false => fun _ ↦ 0 | true => fun i ↦ if i = 0 then 0 else 1
private def splitEtaS : Bool → ↥(Finset.univ : Finset (Fin 3)) → Fin 2 → ℝ
  | false, ⟨0, _⟩ => fun i ↦ if i = 0 then 1 else 0
  | false, ⟨1, _⟩ => fun i ↦ if i = 0 then 0 else 1 | false, ⟨2, _⟩ => fun _ ↦ 0
  | true, ⟨0, _⟩ => fun _ ↦ 0 | true, ⟨1, _⟩ => fun _ ↦ 0
  | true, ⟨2, _⟩ => fun i ↦ if i = 0 then 1 else 0
private lemma sum_univ_subtype_fin_three (f : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    ∑ s : ↥(Finset.univ : Finset (Fin 3)), f s =
      f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ + f ⟨2, Finset.mem_univ 2⟩ := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.univ : Finset (Fin 3))
    (fun x ↦ f ⟨x, Finset.mem_univ x⟩), Fin.sum_univ_three]
private lemma isSplitAssignment_splitPi :
    IsSplitAssignment (Finset.univ : Finset (Fin 3)) {1, 2} splitPi := by
  rw [isSplitAssignment_iff]
  refine ⟨fun s _ b ↦ by fin_cases s <;> cases b <;> simp [splitPi, Optimization.isBinary_iff],
    fun s _ ↦ by fin_cases s <;> simp [splitPi], fun b ↦ ?_⟩
  rw [Finset.univ_inter]; cases b <;> norm_num [splitPi]
private lemma isRepairedSingleLevelSplitFeasible_witness :
    IsRepairedSingleLevelSplitFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) splitBS (fun _ ↦ 1)
      (Finset.univ : Finset (Fin 3)) {1, 2} splitPi splitEtaX splitEtaS 3 := by
  refine ⟨isSplitAssignment_splitPi, fun b ↦ ?_⟩
  cases b <;> refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num [splitEtaX],
    fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [splitEtaS],
    fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [splitPi, splitEtaS]⟩
  · rw [sum_univ_subtype_fin_three]
    simp [dotProduct, Fin.sum_univ_two, splitBS, splitEtaX, splitEtaS]; norm_num
  · ext j; simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply]
    rw [sum_univ_subtype_fin_three]; fin_cases j <;> norm_num [splitEtaX, splitEtaS]
  · rw [sum_univ_subtype_fin_three]; simp [dotProduct, splitBS, splitEtaX, splitEtaS]
  · ext j; simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply]
    rw [sum_univ_subtype_fin_three]; fin_cases j <;> norm_num [splitEtaX, splitEtaS]
private lemma isSplitLowerLPFeasible_witness_false :
    IsSplitLowerLPFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) splitBS Finset.univ splitPi false
      (fun i ↦ if i = 0 then 1 else 2) := by
  rw [isSplitLowerLPFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun s _ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [splitPi, splitBS]⟩
/-- **Positive & negative witnesses for all single-level split predicates** on `Fin 3` and
`Fin 2 → ℝ`: `(splitPi, splitEtaX, splitEtaS, 3)` satisfies `IsRepairedSingleLevelSplitFeasible`,
attains `min = 3`, and refutes `IsPaperLiteralSingleLevelSplitFeasible`, alongside positive
`IsPaperLiteralSingleLevelSplitFeasible` and negative `IsSplitAssignment`,
`IsSplitLowerLPFeasible`, and `IsRepairedSingleLevelSplitFeasible` witnesses. -/
theorem exists_singleLevelSplit_witnesses_fin_three :
    let U : Finset (Fin 3) := Finset.univ
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let z : Fin 2 → ℝ := fun _ ↦ 0
    let o : Fin 2 → ℝ := fun _ ↦ 1
    (∃ bS π ηX ηS,
      IsRepairedSingleLevelSplitFeasible I₂ z (fun _ ↦ I₂) bS o U {1, 2} π ηX ηS 3 ∧
      ¬ IsPaperLiteralSingleLevelSplitFeasible I₂ z (fun _ ↦ I₂) bS o U {1, 2} π ηX ηS 3 ∧
      min (splitLowerLPVal I₂ z (fun _ ↦ I₂) bS o U π false)
        (splitLowerLPVal I₂ z (fun _ ↦ I₂) bS o U π true) = (3 : WithTop ℝ) ∧
      ¬ ∃ ηX' ηS', IsRepairedSingleLevelSplitFeasible I₂ z (fun _ ↦ I₂) bS o U {1, 2} π ηX' ηS' 4) ∧
    (∃ (π : Fin 3 → Bool → ℝ) (ηS : _), IsPaperLiteralSingleLevelSplitFeasible I₂ z (fun _ ↦ I₂)
      (fun _ ↦ o) o U {1, 2} π (fun _ ↦ z) ηS 2) ∧
    (∃ π : Fin 3 → Bool → ℝ, ¬ IsSplitAssignment U {1, 2} π) ∧
    ∃ bS π x, IsSplitAssignment U {1, 2} π ∧
      ¬ IsSplitLowerLPFeasible I₂ z (fun _ ↦ I₂) bS U π false x := by
  let ηS_pos : Bool → ↥(Finset.univ : Finset (Fin 3)) → Fin 2 → ℝ
    | false, ⟨0, _⟩ => fun _ ↦ 1 / 2 | false, ⟨1, _⟩ => fun _ ↦ 1 / 2 | false, ⟨2, _⟩ => fun _ ↦ 0
    | true, ⟨0, _⟩ => fun _ ↦ 0 | true, ⟨1, _⟩ => fun _ ↦ 0 | true, ⟨2, _⟩ => fun _ ↦ 1
  refine ⟨⟨splitBS, splitPi, splitEtaX, splitEtaS, isRepairedSingleLevelSplitFeasible_witness,
    fun h ↦ by have e := (h.2 false).2.2.2.2 ⟨0, by decide⟩ 1; norm_num [splitPi, splitEtaS] at e,
    ?_, fun ⟨_, _, h4⟩ ↦ by
      have e := h4.le_dotProduct_of_isSplitLowerLPFeasible _ isSplitLowerLPFeasible_witness_false
      simp [dotProduct, Fin.sum_univ_two] at e; linarith⟩,
    ⟨splitPi, ηS_pos, isSplitAssignment_splitPi, fun b ↦ ?_⟩,
    ⟨fun _ _ ↦ 0, fun h ↦ by have h0 := h.2.1 0 (Finset.mem_univ 0); norm_num at h0⟩,
    ⟨splitBS, splitPi, fun _ ↦ 0, isSplitAssignment_splitPi, fun h ↦ by
      have h0 := h.2 0 (Finset.mem_univ 0) 0; norm_num [splitPi, splitBS] at h0⟩⟩
  · refine le_antisymm ((min_le_left _ _).trans ?_) (le_min
      (isRepairedSingleLevelSplitFeasible_witness.coe_le_splitLowerLPVal false)
      (isRepairedSingleLevelSplitFeasible_witness.coe_le_splitLowerLPVal true))
    exact (splitLowerLPVal_le_of_feasible ⟨3, by rintro _ ⟨x, hx, rfl⟩; exact
      isRepairedSingleLevelSplitFeasible_witness.le_dotProduct_of_isSplitLowerLPFeasible false hx⟩
      isSplitLowerLPFeasible_witness_false).trans_eq
      (WithTop.coe_eq_coe.mpr (by simp [dotProduct, Fin.sum_univ_two]; norm_num))
  · cases b <;> refine ⟨?_, ?_, fun _ ↦ le_rfl,
      fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [ηS_pos],
      fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [splitPi, ηS_pos]⟩ <;>
    [ (rw [sum_univ_subtype_fin_three]; simp [dotProduct, ηS_pos]; norm_num);
      (ext j; simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply,
        zero_add]; rw [sum_univ_subtype_fin_three]; fin_cases j <;> norm_num [ηS_pos]);
      (rw [sum_univ_subtype_fin_three]; simp [dotProduct, ηS_pos]);
      (ext j; simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply,
        zero_add]; rw [sum_univ_subtype_fin_three]; fin_cases j <;> norm_num [ηS_pos]) ]
end Witnesses
end ChanceConstrained
end Papers.arxiv_2312_13180
