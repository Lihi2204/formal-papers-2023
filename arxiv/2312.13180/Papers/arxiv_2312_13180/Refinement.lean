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

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2312_13180.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Minimal-Size Scenario Partition Refinements and Strict Lower-Bound Improvement

Equiprobable binary-indicator reformulations, standalone reweighted CCSP representations of
partitioned lower-bound models, Big-$M$ validity inheritance under refinement, elementary two-way
block splits, violated-scenario pigeonhole counting, minimal-size solution-excluding refinements,
multi-split excess bounds, and strict lower-bound improvement under unique optimality over
`Finpartition (Finset.univ : Finset S)`.

## Main declarations

In namespace `Papers.arxiv_2312_13180.ChanceConstrained`:
- **Equiprobable binary characterization & trivial feasibility**:
  `isLowerPartitionFeasible_uniform_iff_exists_binary_floor`,
  `isLowerPartitionFeasible_uniform_iff_exists_binary_floor_relaxed`,
  `lowerPartitionVal_uniform_eq_sInf_Xset_of_card_parts_le`.
- **Standalone reweighted CCSP, refinement relaxation, & Big-$M$ inheritance**:
  `reweightedPartProb`, `sum_reweightedPartProb`, `reweightedPartRisk`,
  `isLowerPartitionFeasible_iff_reweightedJCC`, `lowerPartitionVal_eq_reweightedJCCVal`,
  `lowerPartitionVal_le_lowerPartitionVal_le_weightedJCCVal`, `IsPartitionBigMBound.of_le`,
  `partitionBigMModelVal_eq_lowerPartitionVal_of_le`.
- **Elementary block split & violated-scenario pigeonhole**:
  `splitPart`, `splitPart_le`, `card_parts_splitPart`, `feasibleParts_splitPart_eq`,
  `card_infeasibleParts_splitPart`, `singleViolatedParts`, `multiViolatedParts`,
  `infeasibleParts_eq_union_violatedParts`, `sub_card_infeasibleParts_eq_sub_multiViolatedParts`,
  `multiViolatedParts_nonempty_of_card_lt`.
- **Minimal-size refinement algorithm, excess splits, & size optimality**:
  `algSplitStep`, `iterAlgSplit`, `exists_refinement_add_card_eq_of_le_sub`,
  `exists_refinement_add_min_multiViolatedParts`, `IsAlgRefinementOutput`, `algRefinement`,
  `isAlgRefinementOutput_algRefinement`, `IsAlgRefinementOutput.not_isLowerPartitionFeasible`,
  `exists_refinement_card_eq_not_feasible`, `card_parts_add_refinementExtraSize_le_of_not_feasible`,
  `IsAlgRefinementOutput.isLeast_card_parts_not_feasible`.
- **Strict lower-bound improvement & attainment specializations**:
  `IsAlgRefinementOutput.lowerPartitionVal_lt_and_isLeast`,
  `algRefinement_lowerPartitionVal_lt_and_isLeast`,
  `IsAlgRefinementOutput.lowerPartitionVal_lt_of_finite`,
  `isCompact_setOf_isLowerPartitionFeasible`,
  `IsAlgRefinementOutput.lowerPartitionVal_lt_of_compact`, and `Fin 4` witnesses.

## Source correspondence

- `chapters/3-splits.tex`: `\label{sec:refinement}`,
  `\label{ass:equiprobable}`, `\label{remark:chance-cons-equi}`, `\label{eq:condition-removal}`,
  `\label{def:refinement}`, `\label{prop:refined-relax}`, `\label{eq:reform-refined}`,
  `\label{prop:smallest-refinement}`, `\label{eq:extrasize-bound}`, `\label{eq:split-possible}`,
  `\label{eq:unrdored-infeasible}`, `\label{prop:lower-bound-part}`, `\label{eq:condition-mu}`,
  `\label{cor:min-size-ref}`, `\label{thm:strictly-incr-lower}`.
- `algorithms/refinement.tex`: `\label{alg:refinement}`.
- `appendix/size-iterations.tex`: `\label{sec:trade-betw-part}`.

-/

public section

open scoped Finset
open ChanceConstrained

namespace Papers.arxiv_2312_13180

namespace ChanceConstrained

/-! ### 1. Equiprobable binary-indicator characterization and trivial feasibility -/

section EquiprobableBinaryCharacterization
variable {S X : Type*} [Fintype S] [DecidableEq S] {Xset : Set X} {Xs : S → Set X} {τ : ℝ}
  {P : Finpartition (Finset.univ : Finset S)} {x : X}

private lemma sum_parts_partMinWeight_uniform
    (P : Finpartition (Finset.univ : Finset S)) :
    ∑ B ∈ P.parts, partMinWeight (uniformScenarioWeight S) B =
      (#P.parts : ℝ) * (Fintype.card S : ℝ)⁻¹ := by
  have hc : ∀ B ∈ P.parts, partMinWeight (uniformScenarioWeight S) B = (Fintype.card S : ℝ)⁻¹ :=
    fun B hB ↦ partMinWeight_uniformScenarioWeight (P.nonempty_of_mem_parts hB)
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]

private lemma sum_binary_parts_eq_card_feasibleParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) {z : Finset S → ℝ}
    (hz_bin : ∀ B ∈ P.parts, Optimization.IsBinary (z B))
    (hz_iff : ∀ B ∈ P.parts, z B = 1 ↔ x ∈ partFeasibleSet Xs B) :
    ∑ B ∈ P.parts, z B = (#(feasibleParts Xs P x) : ℝ) := by
  classical
  have hfilt : feasibleParts Xs P x = P.parts.filter (fun B ↦ x ∈ partFeasibleSet Xs B) := by
    ext B; simp only [mem_feasibleParts_iff, Finset.mem_filter]
  rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  by_cases hxB : x ∈ partFeasibleSet Xs B
  · rw [ite_eq_left hxB, (hz_iff B hB).mpr hxB]
  · rw [ite_eq_right hxB, (hz_bin B hB).eq_zero_of_ne_one fun h1 ↦ hxB ((hz_iff B hB).mp h1)]

/-- **Equiprobable binary-indicator floor characterization**: on nonempty `S` and for any `τ : ℝ`,
`IsLowerPartitionFeasible` under `uniformScenarioWeight S` is equivalent to the existence of exact
binary block indicators `z` satisfying
`((#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ : ℝ) ≤ ∑ B ∈ P.parts, z B`. -/
theorem isLowerPartitionFeasible_uniform_iff_exists_binary_floor [Nonempty S] :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ ∃ z : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (z B)) ∧
        (∀ B ∈ P.parts, z B = 1 ↔ x ∈ partFeasibleSet Xs B) ∧
        (((#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ : ℤ) : ℝ) ≤ ∑ B ∈ P.parts, z B := by
  have hN : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  rw [isLowerPartitionFeasible_iff_exists_binary]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun hz_bin ↦
    and_congr_right fun hz_iff ↦ ?_
  have hsum_mul : ∑ B ∈ P.parts, partMinWeight (uniformScenarioWeight S) B * z B =
      (∑ B ∈ P.parts, z B) * (Fintype.card S : ℝ)⁻¹ := by
    have hc : ∀ B ∈ P.parts, partMinWeight (uniformScenarioWeight S) B * z B =
        z B * (Fintype.card S : ℝ)⁻¹ := fun B hB ↦ by
      rw [partMinWeight_uniformScenarioWeight (P.nonempty_of_mem_parts hB), mul_comm]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
  rw [sum_parts_partMinWeight_uniform P, hsum_mul,
    sum_binary_parts_eq_card_feasibleParts Xs P x hz_bin hz_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (#P.parts : ℝ) - τ * Fintype.card S ≤ (#(feasibleParts Xs P x) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right h hN.le
      rwa [sub_mul, mul_assoc, inv_mul_cancel₀ hN.ne', mul_one, mul_assoc, inv_mul_cancel₀ hN.ne',
        mul_one] at h1
    have hfl : (#P.parts : ℤ) - (#(feasibleParts Xs P x) : ℤ) ≤ ⌊τ * Fintype.card S⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    have hres : (((#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ : ℤ) : ℝ) ≤
        ((#(feasibleParts Xs P x) : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    rwa [Int.cast_natCast] at hres
  · rw [← Int.cast_natCast #(feasibleParts Xs P x)] at h
    have hle_int := Int.cast_le.mp h
    have hfl : (((#P.parts : ℤ) - (#(feasibleParts Xs P x) : ℤ) : ℤ) : ℝ) ≤ τ * Fintype.card S :=
      (Int.cast_le.mpr (by omega)).trans (Int.floor_le _)
    have h2 : (#P.parts : ℝ) - τ * Fintype.card S ≤ (#(feasibleParts Xs P x) : ℝ) := by
      push_cast at hfl; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hN.le)
    rwa [sub_mul, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one] at h3

/-- **Relaxed equiprobable binary-indicator floor characterization**: on nonempty `S` and for any
`τ : ℝ`, `IsLowerPartitionFeasible` under `uniformScenarioWeight S` is equivalent to the existence
of binary variables `z` with `z B = 1 → x ∈ partFeasibleSet Xs B` and the integer floor bound. -/
theorem isLowerPartitionFeasible_uniform_iff_exists_binary_floor_relaxed [Nonempty S] :
    IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ↔
      x ∈ Xset ∧ ∃ z : Finset S → ℝ, (∀ B ∈ P.parts, Optimization.IsBinary (z B)) ∧
        (∀ B ∈ P.parts, z B = 1 → x ∈ partFeasibleSet Xs B) ∧
        (((#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ : ℤ) : ℝ) ≤ ∑ B ∈ P.parts, z B := by
  rw [isLowerPartitionFeasible_uniform_iff_exists_binary_floor]
  refine and_congr_right fun _ ↦ ⟨fun ⟨z, hb, hi, hs⟩ ↦ ⟨z, hb, fun B hB ↦ (hi B hB).mp, hs⟩, ?_⟩
  rintro ⟨z, hz_bin, hz_imp, hsum⟩; classical
  let w : Finset S → ℝ := fun B ↦ if x ∈ partFeasibleSet Xs B then 1 else 0
  have hw_bin : ∀ B ∈ P.parts, Optimization.IsBinary (w B) := fun _ _ ↦ Optimization.isBinary_ite _
  have hw_iff : ∀ B ∈ P.parts, w B = 1 ↔ x ∈ partFeasibleSet Xs B := fun B _ ↦ by
    dsimp [w]; split_ifs with hxB <;> simp [hxB]
  refine ⟨w, hw_bin, hw_iff, hsum.trans (Finset.sum_le_sum fun B hB ↦ ?_)⟩
  rcases (Optimization.isBinary_iff _).mp (hz_bin B hB) with hz0 | hz1
  · rw [hz0]; exact (hw_bin B hB).nonneg
  · rw [hz1, (hw_iff B hB).mpr (hz_imp B hB hz1)]

/-- **Trivial equiprobable lower-bound relaxation**: when `[Nonempty S]`, `0 ≤ τ`, and
`#P.parts ≤ ⌊τ * Fintype.card S⌋₊`, `lowerPartitionVal` collapses to the deterministic infimum. -/
theorem lowerPartitionVal_uniform_eq_sInf_Xset_of_card_parts_le [Nonempty S]
    (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (hτ : 0 ≤ τ)
    (hcard : #P.parts ≤ ⌊τ * Fintype.card S⌋₊) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P =
      sInf ((fun x ↦ (f x : WithTop ℝ)) '' Xset) := by
  have heq : {x | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x} = Xset :=
    Set.ext fun _ ↦ ⟨fun hx ↦ (isLowerPartitionFeasible_iff.mp hx).1,
      isLowerPartitionFeasible_uniform_of_card_parts_le hτ hcard⟩
  rw [lowerPartitionVal_def, heq]
end EquiprobableBinaryCharacterization

/-! ### 2. Standalone reweighted CCSP, refinement relaxation, and Big-$M$ inheritance -/

section ReweightedCCSPAndRelaxation
variable {S X : Type*} [Fintype S] [DecidableEq S] {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
  {p : S → ℝ} {τ : ℝ} {P R : Finpartition (Finset.univ : Finset S)} {x : X}

/-- Normalized block scenario probability
`partMinWeight p C.1 / ∑ C' ∈ R.parts, partMinWeight p C'` on `C : R.parts`. -/
noncomputable def reweightedPartProb (p : S → ℝ)
    (R : Finpartition (Finset.univ : Finset S)) (C : R.parts) : ℝ :=
  partMinWeight p C.1 / ∑ C' ∈ R.parts, partMinWeight p C'
theorem reweightedPartProb_def (p : S → ℝ) (R : Finpartition (Finset.univ : Finset S))
    (C : R.parts) :
    reweightedPartProb p R C = partMinWeight p C.1 / ∑ C' ∈ R.parts, partMinWeight p C' := by rfl
@[simp, grind =]
theorem reweightedPartProb_apply (p : S → ℝ) (R : Finpartition (Finset.univ : Finset S))
    (C : R.parts) :
    reweightedPartProb p R C = partMinWeight p C.1 / ∑ C' ∈ R.parts, partMinWeight p C' := by rfl

/-- Normalized risk threshold `τ / ∑ C' ∈ R.parts, partMinWeight p C'` on `R.parts`. -/
noncomputable def reweightedPartRisk (p : S → ℝ)
    (R : Finpartition (Finset.univ : Finset S)) (τ : ℝ) : ℝ :=
  τ / ∑ C' ∈ R.parts, partMinWeight p C'
theorem reweightedPartRisk_def (p : S → ℝ) (R : Finpartition (Finset.univ : Finset S)) (τ : ℝ) :
    reweightedPartRisk p R τ = τ / ∑ C' ∈ R.parts, partMinWeight p C' := by rfl
@[simp, grind =]
theorem reweightedPartRisk_apply (p : S → ℝ) (R : Finpartition (Finset.univ : Finset S)) (τ : ℝ) :
    reweightedPartRisk p R τ = τ / ∑ C' ∈ R.parts, partMinWeight p C' := by rfl

/-- For scenario weights `p ≥ 0`, `reweightedPartProb p R` is nonnegative on `R.parts`. -/
theorem reweightedPartProb_nonneg (hp : ∀ s, 0 ≤ p s)
    (R : Finpartition (Finset.univ : Finset S)) (C : R.parts) : 0 ≤ reweightedPartProb p R C :=
  div_nonneg (partMinWeight_nonneg fun s _ ↦ hp s)
    (Finset.sum_nonneg fun _ _ ↦ partMinWeight_nonneg fun s _ ↦ hp s)

/-- When `0 < ∑ C' ∈ R.parts, partMinWeight p C'`, `reweightedPartProb p R` sums to `1`. -/
theorem sum_reweightedPartProb (hpos : 0 < ∑ C' ∈ R.parts, partMinWeight p C') :
    ∑ C : R.parts, reweightedPartProb p R C = 1 := by
  simp only [reweightedPartProb_apply, ← Finset.sum_div]
  rw [Finset.sum_coe_sort R.parts (partMinWeight p), div_self hpos.ne']

/-- **Standalone reweighted CCSP equivalence**: when `0 < ∑ C' ∈ R.parts, partMinWeight p C'`,
lower-partition feasibility on `R` coincides with weighted JCC feasibility over `R.parts`. -/
theorem isLowerPartitionFeasible_iff_reweightedJCC
    (hpos : 0 < ∑ C' ∈ R.parts, partMinWeight p C') :
    IsLowerPartitionFeasible Xset Xs p τ R x ↔
      IsWeightedJCCFeasible Xset (fun C : R.parts ↦ partFeasibleSet Xs C.1)
        (reweightedPartProb p R) (reweightedPartRisk p R τ) x := by
  rw [isLowerPartitionFeasible_iff, isWeightedJCCFeasible_iff]; refine and_congr_right fun _ ↦ ?_
  let Yr : R.parts → Set X := fun C ↦ partFeasibleSet Xs C.1
  set W := ∑ C' ∈ R.parts, partMinWeight p C'
  have hsum_eq : ∑ C ∈ feasibleScenarios Yr x, reweightedPartProb p R C =
      (∑ B ∈ feasibleParts Xs R x, partMinWeight p B) / W := by
    simp only [reweightedPartProb_apply, ← Finset.sum_div]; congr 1
    refine Finset.sum_bij (fun C _ ↦ C.1)
      (fun C hC ↦ mem_feasibleParts_iff.mpr ⟨C.2, (mem_feasibleScenarios_iff (Xs := Yr)).mp hC⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun B hB ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hBR, hxB⟩ := mem_feasibleParts_iff.mp hB
    exact ⟨⟨B, hBR⟩, (mem_feasibleScenarios_iff (Xs := Yr)).mpr hxB, rfl⟩
  have h1 : 1 - τ / W = (W - τ) / W := by rw [sub_div, div_self hpos.ne']
  rw [hsum_eq, reweightedPartRisk_apply, h1, div_le_div_iff_of_pos_right hpos]

/-- **Standalone reweighted CCSP optimal-value equality**: when
`0 < ∑ C' ∈ R.parts, partMinWeight p C'`, `lowerPartitionVal` on `R` equals `weightedJCCVal` on
`R.parts`. -/
theorem lowerPartitionVal_eq_reweightedJCCVal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X)
    (τ : ℝ) (hpos : 0 < ∑ C' ∈ R.parts, partMinWeight p C') :
    lowerPartitionVal Xset f Xs p τ R =
      weightedJCCVal Xset f (fun C : R.parts ↦ partFeasibleSet Xs C.1)
        (reweightedPartProb p R) (reweightedPartRisk p R τ) := by
  have heq : {x | IsLowerPartitionFeasible Xset Xs p τ R x} =
      {x | IsWeightedJCCFeasible Xset (fun C : R.parts ↦ partFeasibleSet Xs C.1)
        (reweightedPartProb p R) (reweightedPartRisk p R τ) x} :=
    Set.ext fun _ ↦ isLowerPartitionFeasible_iff_reweightedJCC hpos
  rw [lowerPartitionVal_def, weightedJCCVal_def, heq]

/-- **Refinement relaxation chain (general scenario weights)**: for `R ≤ P`, `p ≥ 0`,
`∑ s, p s = 1`, and `BddBelow` on `P`, `lowerPartitionVal` on `P`, `lowerPartitionVal` on `R`, and
`weightedJCCVal` form a monotone lower-bound chain. -/
theorem lowerPartitionVal_le_lowerPartitionVal_le_weightedJCCVal (hRP : R ≤ P)
    (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) :
    lowerPartitionVal Xset f Xs p τ P ≤ lowerPartitionVal Xset f Xs p τ R ∧
      lowerPartitionVal Xset f Xs p τ R ≤ weightedJCCVal Xset f Xs p τ :=
  ⟨lowerPartitionVal_anti hRP hp hbdd, lowerPartitionVal_le_weightedJCCVal hp hsum R
    (hbdd.mono (Set.image_mono fun _ hx ↦ isLowerPartitionFeasible_of_le hRP hp hx))⟩

/-- **Big-$M$ validity inheritance under refinement**: for `p ≥ 0`, any Big-$M$ bound profile `M`
valid on `P` remains valid on every refinement `R ≤ P`. -/
theorem IsPartitionBigMBound.of_le {κ : S → Type*} {G : ∀ s : S, X → κ s → ℝ}
    {M : ∀ s : S, κ s → ℝ} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s)
    (hM : IsPartitionBigMBound Xset G p τ P M) : IsPartitionBigMBound Xset G p τ R M :=
  isPartitionBigMBound_iff.mpr fun x hx ↦
    isPartitionBigMBound_iff.mp hM x (isLowerPartitionFeasible_of_le hRP hp hx)

/-- Reusing a Big-$M$ profile `M` valid on `P` preserves exactness of `partitionBigMModelVal` on
every refinement `R ≤ P` when `p ≥ 0`. -/
theorem partitionBigMModelVal_eq_lowerPartitionVal_of_le {κ : S → Type*} (f : X → ℝ)
    {G : ∀ s : S, X → κ s → ℝ} {M : ∀ s : S, κ s → ℝ} (hRP : R ≤ P) (hp : ∀ s, 0 ≤ p s)
    (hM : IsPartitionBigMBound Xset G p τ P M) :
    partitionBigMModelVal Xset f G p τ R M =
      lowerPartitionVal Xset f (ineqScenarioSet G) p τ R :=
  partitionBigMModelVal_eq_lowerPartitionVal f hp (hM.of_le hRP hp)
end ReweightedCCSPAndRelaxation

/-! ### 3. Elementary block split and violated-scenario pigeonhole principle -/

section ElementaryBlockSplit
variable {S X : Type*} [DecidableEq S] {A : Finset S}

private lemma supIndep_insert_splitPart (R : Finpartition A) {B B₁ B₂ : Finset S}
    (hB : B ∈ R.parts) (hdisj : Disjoint B₁ B₂) (hunion : B₁ ∪ B₂ = B) :
    (insert B₁ (insert B₂ (R.parts.erase B))).SupIndep id := by
  have hsub₁ : B₁ ⊆ B := hunion ▸ Finset.subset_union_left
  have hsub₂ : B₂ ⊆ B := hunion ▸ Finset.subset_union_right
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  have hpd_erase : ((R.parts.erase B : Finset (Finset S)) : Set (Finset S)).PairwiseDisjoint id :=
    R.supIndep.pairwiseDisjoint.subset (Finset.erase_subset _ _)
  have hpd₂ : ((insert B₂ (R.parts.erase B) : Finset (Finset S)) :
      Set (Finset S)).PairwiseDisjoint id := by
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hpd_erase, fun C hCe _ ↦
      (R.disjoint hB (Finset.mem_erase.mp hCe).2 (Finset.mem_erase.mp hCe).1.symm).mono_left hsub₂⟩
  rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
  refine ⟨hpd₂, fun C hCi _ ↦ ?_⟩
  rcases Finset.mem_insert.mp hCi with rfl | hCe
  · exact hdisj
  · exact (R.disjoint hB (Finset.mem_erase.mp hCe).2
      (Finset.mem_erase.mp hCe).1.symm).mono_left hsub₁

private lemma sup_parts_insert_splitPart (R : Finpartition A) {B B₁ B₂ : Finset S}
    (hB : B ∈ R.parts) (hunion : B₁ ∪ B₂ = B) :
    (insert B₁ (insert B₂ (R.parts.erase B))).sup id = A := by
  have h1 : B₁ ⊔ B₂ = id B := hunion
  rw [Finset.sup_insert, Finset.sup_insert, id_eq, id_eq, ← sup_assoc, h1,
    ← Finset.sup_insert (b := B) (f := id), Finset.insert_erase hB, R.sup_parts]

private lemma bot_notMem_insert_splitPart (R : Finpartition A) {B B₁ B₂ : Finset S}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) : ⊥ ∉ insert B₁ (insert B₂ (R.parts.erase B)) := by
  rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
  exact ⟨hB₁.ne_empty.symm, hB₂.ne_empty.symm, fun h ↦ R.bot_notMem (Finset.mem_of_mem_erase h)⟩

/-- Elementary two-way split of `R : Finpartition A`, replacing `B ∈ R.parts` by two nonempty
disjoint subblocks `B₁` and `B₂` with `B₁ ∪ B₂ = B`. -/
def splitPart (R : Finpartition A) {B B₁ B₂ : Finset S}
    (hB : B ∈ R.parts) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hdisj : Disjoint B₁ B₂) (hunion : B₁ ∪ B₂ = B) : Finpartition A where
  parts := insert B₁ (insert B₂ (R.parts.erase B))
  supIndep := supIndep_insert_splitPart R hB hdisj hunion
  sup_parts := sup_parts_insert_splitPart R hB hunion
  bot_notMem := bot_notMem_insert_splitPart R hB₁ hB₂

section SplitPartBasic
variable (R : Finpartition A) {B B₁ B₂ : Finset S} (hB : B ∈ R.parts)
  (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂) (hunion : B₁ ∪ B₂ = B)

theorem splitPart_def :
    (splitPart R hB hB₁ hB₂ hdisj hunion).parts =
      insert B₁ (insert B₂ (R.parts.erase B)) := by rfl
@[simp, grind =]
theorem parts_splitPart :
    (splitPart R hB hB₁ hB₂ hdisj hunion).parts =
      insert B₁ (insert B₂ (R.parts.erase B)) := by rfl

/-- Splitting a block `B ∈ R.parts` into `B₁` and `B₂` yields a refinement of `R`. -/
theorem splitPart_le : splitPart R hB hB₁ hB₂ hdisj hunion ≤ R := by
  intro C hC; rw [parts_splitPart, Finset.mem_insert, Finset.mem_insert] at hC
  rcases hC with rfl | rfl | hCe
  · exact ⟨B, hB, hunion ▸ Finset.subset_union_left⟩
  · exact ⟨B, hB, hunion ▸ Finset.subset_union_right⟩
  · exact ⟨C, Finset.mem_of_mem_erase hCe, Finset.Subset.refl C⟩

/-- Splitting `B ∈ R.parts` into two nonempty disjoint subblocks increases `#R.parts` by `1`. -/
theorem card_parts_splitPart : #(splitPart R hB hB₁ hB₂ hdisj hunion).parts = #R.parts + 1 := by
  have hne₁₂ : B₁ ≠ B₂ := fun heq ↦ hB₁.ne_empty (disjoint_self.mp (heq ▸ hdisj))
  have hnot₁ : B₁ ∉ R.parts.erase B := fun hm ↦ hB₁.ne_empty (disjoint_self.mp
    ((R.disjoint (Finset.mem_erase.mp hm).2 hB (Finset.mem_erase.mp hm).1).mono_right
      (hunion ▸ Finset.subset_union_left)))
  have hnot₂ : B₂ ∉ R.parts.erase B := fun hm ↦ hB₂.ne_empty (disjoint_self.mp
    ((R.disjoint (Finset.mem_erase.mp hm).2 hB (Finset.mem_erase.mp hm).1).mono_right
      (hunion ▸ Finset.subset_union_right)))
  have hnot₁_ins : B₁ ∉ insert B₂ (R.parts.erase B) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne₁₂, hnot₁⟩
  rw [parts_splitPart, Finset.card_insert_of_notMem hnot₁_ins, Finset.card_insert_of_notMem hnot₂]
  have herase := Finset.card_erase_add_one hB; omega

/-- Splitting `B ∈ R.parts` into two nonempty disjoint subblocks produces a strict refinement. -/
theorem splitPart_lt : splitPart R hB hB₁ hB₂ hdisj hunion < R :=
  lt_of_le_of_ne (splitPart_le R hB hB₁ hB₂ hdisj hunion) fun heq ↦ by
    have hcard := card_parts_splitPart R hB hB₁ hB₂ hdisj hunion; rw [heq] at hcard; omega
end SplitPartBasic

section SplitPartClassification
variable [Fintype S] {Xs : S → Set X} (R : Finpartition A) {B B₁ B₂ : Finset S}
  (hB : B ∈ R.parts) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂)
  (hunion : B₁ ∪ B₂ = B) {x : X}

private lemma not_mem_partFeasibleSet_of_inter_infeasible_nonempty
    {C : Finset S} (h : (C ∩ infeasibleScenarios Xs x).Nonempty) : x ∉ partFeasibleSet Xs C := by
  obtain ⟨s, hs⟩ := h
  exact fun hxC ↦ (mem_infeasibleScenarios_iff.mp (Finset.mem_inter.mp hs).2)
    (mem_partFeasibleSet_iff.mp hxC s (Finset.mem_inter.mp hs).1)

/-- When both `B₁` and `B₂` contain at least one violated scenario, `feasibleParts` is unchanged. -/
theorem feasibleParts_splitPart_eq (hinf₁ : (B₁ ∩ infeasibleScenarios Xs x).Nonempty)
    (hinf₂ : (B₂ ∩ infeasibleScenarios Xs x).Nonempty) :
    feasibleParts Xs (splitPart R hB hB₁ hB₂ hdisj hunion) x = feasibleParts Xs R x := by
  have hx₁ := not_mem_partFeasibleSet_of_inter_infeasible_nonempty hinf₁
  have hx₂ := not_mem_partFeasibleSet_of_inter_infeasible_nonempty hinf₂
  have hxB : x ∉ partFeasibleSet Xs B := fun h ↦
    hx₁ (partFeasibleSet_anti (hunion ▸ Finset.subset_union_left) h)
  ext C; simp only [mem_feasibleParts_iff, parts_splitPart, Finset.mem_insert, Finset.mem_erase]
  exact ⟨by rintro ⟨rfl | rfl | ⟨_, hCR⟩, hxC⟩; exacts [(hx₁ hxC).elim, (hx₂ hxC).elim, ⟨hCR, hxC⟩],
    fun ⟨hCR, hxC⟩ ↦ ⟨Or.inr (Or.inr ⟨fun hCB ↦ hxB (hCB ▸ hxC), hCR⟩), hxC⟩⟩

/-- Splitting `B` into two violated subblocks preserves `#(feasibleParts Xs R x)`. -/
theorem card_feasibleParts_splitPart_eq (hinf₁ : (B₁ ∩ infeasibleScenarios Xs x).Nonempty)
    (hinf₂ : (B₂ ∩ infeasibleScenarios Xs x).Nonempty) :
    #(feasibleParts Xs (splitPart R hB hB₁ hB₂ hdisj hunion) x) = #(feasibleParts Xs R x) :=
  congrArg Finset.card (feasibleParts_splitPart_eq R hB hB₁ hB₂ hdisj hunion hinf₁ hinf₂)

/-- Splitting `B` into two violated subblocks replaces `B` by `B₁` and `B₂` in `infeasibleParts`. -/
theorem infeasibleParts_splitPart_eq (hinf₁ : (B₁ ∩ infeasibleScenarios Xs x).Nonempty)
    (hinf₂ : (B₂ ∩ infeasibleScenarios Xs x).Nonempty) :
    infeasibleParts Xs (splitPart R hB hB₁ hB₂ hdisj hunion) x =
      insert B₁ (insert B₂ ((infeasibleParts Xs R x).erase B)) := by
  have hx₁ := not_mem_partFeasibleSet_of_inter_infeasible_nonempty hinf₁
  have hx₂ := not_mem_partFeasibleSet_of_inter_infeasible_nonempty hinf₂
  ext C; simp only [mem_infeasibleParts_iff, parts_splitPart, Finset.mem_insert, Finset.mem_erase]
  exact ⟨by rintro ⟨rfl | rfl | ⟨hCB, hCR⟩, hxC⟩
            exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hCB, hCR, hxC⟩)],
    by rintro (rfl | rfl | ⟨hCB, hCR, hxC⟩)
       exacts [⟨Or.inl rfl, hx₁⟩, ⟨Or.inr (Or.inl rfl), hx₂⟩, ⟨Or.inr (Or.inr ⟨hCB, hCR⟩), hxC⟩]⟩

/-- Splitting `B` into two violated subblocks increases `#(infeasibleParts Xs R x)` by `1`. -/
theorem card_infeasibleParts_splitPart (hinf₁ : (B₁ ∩ infeasibleScenarios Xs x).Nonempty)
    (hinf₂ : (B₂ ∩ infeasibleScenarios Xs x).Nonempty) :
    #(infeasibleParts Xs (splitPart R hB hB₁ hB₂ hdisj hunion) x) =
      #(infeasibleParts Xs R x) + 1 := by
  have htot₁ := card_feasibleParts_add_card_infeasibleParts Xs
    (splitPart R hB hB₁ hB₂ hdisj hunion) x
  have htot₂ := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hcard := card_parts_splitPart R hB hB₁ hB₂ hdisj hunion
  have hfeas := card_feasibleParts_splitPart_eq R hB hB₁ hB₂ hdisj hunion hinf₁ hinf₂; omega
end SplitPartClassification
end ElementaryBlockSplit

section ViolatedScenarioPigeonhole
variable {S X : Type*} [Fintype S] [DecidableEq S] {A : Finset S}

/-- Blocks `B ∈ P.parts` containing **exactly one** scenario violated by `x` (`P₁(x)`). -/
noncomputable def singleViolatedParts (Xs : S → Set X) (P : Finpartition A) (x : X) :
    Finset (Finset S) := P.parts.filter fun B ↦ #(B ∩ infeasibleScenarios Xs x) = 1
theorem singleViolatedParts_def (Xs : S → Set X) (P : Finpartition A) (x : X) :
    singleViolatedParts Xs P x =
      P.parts.filter (fun B ↦ #(B ∩ infeasibleScenarios Xs x) = 1) := by rfl
@[simp, grind =]
theorem mem_singleViolatedParts_iff {Xs : S → Set X} {P : Finpartition A} {x : X} {B : Finset S} :
    B ∈ singleViolatedParts Xs P x ↔ B ∈ P.parts ∧ #(B ∩ infeasibleScenarios Xs x) = 1 := by
  exact Finset.mem_filter

/-- Blocks `B ∈ P.parts` containing **at least two** scenarios violated by `x` (`P₂(x)`). -/
noncomputable def multiViolatedParts (Xs : S → Set X) (P : Finpartition A) (x : X) :
    Finset (Finset S) := P.parts.filter fun B ↦ 2 ≤ #(B ∩ infeasibleScenarios Xs x)
theorem multiViolatedParts_def (Xs : S → Set X) (P : Finpartition A) (x : X) :
    multiViolatedParts Xs P x =
      P.parts.filter (fun B ↦ 2 ≤ #(B ∩ infeasibleScenarios Xs x)) := by rfl
@[simp, grind =]
theorem mem_multiViolatedParts_iff {Xs : S → Set X} {P : Finpartition A} {x : X} {B : Finset S} :
    B ∈ multiViolatedParts Xs P x ↔ B ∈ P.parts ∧ 2 ≤ #(B ∩ infeasibleScenarios Xs x) := by
  exact Finset.mem_filter

private lemma mem_infeasibleParts_iff_one_le_card_inter {Xs : S → Set X} {P : Finpartition A}
    {x : X} {B : Finset S} :
    B ∈ infeasibleParts Xs P x ↔ B ∈ P.parts ∧ 1 ≤ #(B ∩ infeasibleScenarios Xs x) := by
  rw [mem_infeasibleParts_iff]; refine and_congr_right fun _ ↦ ?_
  rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty, mem_partFeasibleSet_iff]
  push Not; exact exists_congr fun s ↦ by rw [Finset.mem_inter, mem_infeasibleScenarios_iff]

/-- `singleViolatedParts Xs P x` and `multiViolatedParts Xs P x` are disjoint. -/
theorem disjoint_singleViolatedParts_multiViolatedParts (Xs : S → Set X) (P : Finpartition A)
    (x : X) : Disjoint (singleViolatedParts Xs P x) (multiViolatedParts Xs P x) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have hc₁ := (mem_singleViolatedParts_iff.mp h₁).2
    have hc₂ := (mem_multiViolatedParts_iff.mp h₂).2; omega

/-- `infeasibleParts Xs P x` decomposes into `singleViolatedParts` and `multiViolatedParts`. -/
theorem infeasibleParts_eq_union_violatedParts (Xs : S → Set X) (P : Finpartition A) (x : X) :
    infeasibleParts Xs P x = singleViolatedParts Xs P x ∪ multiViolatedParts Xs P x := by
  ext B; rw [mem_infeasibleParts_iff_one_le_card_inter, Finset.mem_union,
    mem_singleViolatedParts_iff, mem_multiViolatedParts_iff]
  exact ⟨fun ⟨hBP, hle⟩ ↦ by
      rcases (by omega : #(B ∩ infeasibleScenarios Xs x) = 1 ∨
        2 ≤ #(B ∩ infeasibleScenarios Xs x)) with h1 | h2
      exacts [Or.inl ⟨hBP, h1⟩, Or.inr ⟨hBP, h2⟩],
    by rintro (⟨hBP, h1⟩ | ⟨hBP, h2⟩) <;> exact ⟨hBP, by omega⟩⟩

/-- `#(infeasibleParts Xs P x)` equals `#(singleViolatedParts)` plus `#(multiViolatedParts)`. -/
theorem card_infeasibleParts_eq_add_violatedParts (Xs : S → Set X) (P : Finpartition A) (x : X) :
    #(infeasibleParts Xs P x) =
      #(singleViolatedParts Xs P x) + #(multiViolatedParts Xs P x) := by
  rw [infeasibleParts_eq_union_violatedParts,
    Finset.card_union_of_disjoint (disjoint_singleViolatedParts_multiViolatedParts Xs P x)]

private lemma card_infeasibleScenarios_inter_biUnion (Xs : S → Set X) {P : Finpartition A}
    {F : Finset (Finset S)} (hF : F ⊆ P.parts) (x : X) :
    #(infeasibleScenarios Xs x ∩ F.biUnion id) = ∑ B ∈ F, #(B ∩ infeasibleScenarios Xs x) := by
  have heq : infeasibleScenarios Xs x ∩ F.biUnion id =
      F.biUnion (fun B ↦ B ∩ infeasibleScenarios Xs x) := by
    ext s; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]; tauto
  have hdisj : (F : Set (Finset S)).PairwiseDisjoint (fun B ↦ B ∩ infeasibleScenarios Xs x) :=
    fun _ h₁ _ h₂ hne ↦
      (P.disjoint (hF h₁) (hF h₂) hne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [heq, Finset.card_biUnion hdisj]

private lemma infeasibleScenarios_eq_inter_biUnion_infeasibleParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    infeasibleScenarios Xs x = infeasibleScenarios Xs x ∩ (infeasibleParts Xs P x).biUnion id := by
  refine (Finset.inter_eq_left.mpr fun s hs ↦ ?_).symm
  obtain ⟨B, hBP, hsB⟩ := P.exists_mem (Finset.mem_univ s)
  refine Finset.mem_biUnion.mpr ⟨B, mem_infeasibleParts_iff.mpr ⟨hBP, fun hxB ↦ ?_⟩, hsB⟩
  exact (mem_infeasibleScenarios_iff.mp hs) (mem_partFeasibleSet_iff.mp hxB s hsB)

/-- Every block in `singleViolatedParts Xs P x` contributes exactly one violated scenario. -/
theorem card_inter_biUnion_singleViolatedParts (Xs : S → Set X) (P : Finpartition A) (x : X) :
    #(infeasibleScenarios Xs x ∩ (singleViolatedParts Xs P x).biUnion id) =
      #(singleViolatedParts Xs P x) := by
  rw [card_infeasibleScenarios_inter_biUnion Xs (fun _ h ↦ (mem_singleViolatedParts_iff.mp h).1) x,
    Finset.sum_congr rfl fun B hB ↦ (mem_singleViolatedParts_iff.mp hB).2,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- `#(infeasibleParts Xs P x) ≤ #(infeasibleScenarios Xs x)` on `Finset.univ`. -/
theorem card_infeasibleParts_le_card_infeasibleScenarios (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    #(infeasibleParts Xs P x) ≤ #(infeasibleScenarios Xs x) := by
  calc #(infeasibleParts Xs P x)
      = ∑ _B ∈ infeasibleParts Xs P x, 1 := by simp
    _ ≤ ∑ B ∈ infeasibleParts Xs P x, #(B ∩ infeasibleScenarios Xs x) :=
        Finset.sum_le_sum fun B hB ↦ (mem_infeasibleParts_iff_one_le_card_inter.mp hB).2
    _ = #(infeasibleScenarios Xs x) := by
        rw [← card_infeasibleScenarios_inter_biUnion Xs
            (fun _ h ↦ (mem_infeasibleParts_iff.mp h).1) x,
          ← infeasibleScenarios_eq_inter_biUnion_infeasibleParts Xs P x]

/-- **Violated-scenario excess identity**: on `Finset.univ`,
`#(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x)` equals the excess over
`multiViolatedParts Xs P x`. -/
theorem sub_card_infeasibleParts_eq_sub_multiViolatedParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x) =
      #(infeasibleScenarios Xs x ∩ (multiViolatedParts Xs P x).biUnion id) -
        #(multiViolatedParts Xs P x) := by
  have hsc : #(infeasibleScenarios Xs x) = #(singleViolatedParts Xs P x) +
      #(infeasibleScenarios Xs x ∩ (multiViolatedParts Xs P x).biUnion id) := by
    calc #(infeasibleScenarios Xs x)
        = #(infeasibleScenarios Xs x ∩ (infeasibleParts Xs P x).biUnion id) :=
          congrArg Finset.card (infeasibleScenarios_eq_inter_biUnion_infeasibleParts Xs P x)
      _ = ∑ B ∈ infeasibleParts Xs P x, #(B ∩ infeasibleScenarios Xs x) :=
          card_infeasibleScenarios_inter_biUnion Xs (fun _ h ↦ (mem_infeasibleParts_iff.mp h).1) x
      _ = ∑ B ∈ singleViolatedParts Xs P x, #(B ∩ infeasibleScenarios Xs x) +
            ∑ B ∈ multiViolatedParts Xs P x, #(B ∩ infeasibleScenarios Xs x) := by
          rw [infeasibleParts_eq_union_violatedParts,
            Finset.sum_union (disjoint_singleViolatedParts_multiViolatedParts Xs P x)]
      _ = #(singleViolatedParts Xs P x) +
            #(infeasibleScenarios Xs x ∩ (multiViolatedParts Xs P x).biUnion id) := by
          rw [← card_infeasibleScenarios_inter_biUnion Xs
              (fun _ h ↦ (mem_singleViolatedParts_iff.mp h).1) x,
            card_inter_biUnion_singleViolatedParts,
            ← card_infeasibleScenarios_inter_biUnion Xs
              (fun _ h ↦ (mem_multiViolatedParts_iff.mp h).1) x]
  have hpt := card_infeasibleParts_eq_add_violatedParts Xs P x; omega

/-- `#(multiViolatedParts Xs P x)` never exceeds `#(infeasibleScenarios) - #(infeasibleParts)`. -/
theorem card_multiViolatedParts_le_sub_card_infeasibleParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    #(multiViolatedParts Xs P x) ≤ #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x) := by
  rw [sub_card_infeasibleParts_eq_sub_multiViolatedParts,
    card_infeasibleScenarios_inter_biUnion Xs (fun _ h ↦ (mem_multiViolatedParts_iff.mp h).1) x]
  have h2 : 2 * #(multiViolatedParts Xs P x) ≤
      ∑ B ∈ multiViolatedParts Xs P x, #(B ∩ infeasibleScenarios Xs x) :=
    (by simp [mul_comm] : 2 * #(multiViolatedParts Xs P x) =
      ∑ _B ∈ multiViolatedParts Xs P x, 2).trans_le
      (Finset.sum_le_sum fun _ hB ↦ (mem_multiViolatedParts_iff.mp hB).2)
  omega

/-- **Violated-scenario pigeonhole principle**: if `#(infeasibleParts Xs R x)` is strictly below
`#(infeasibleScenarios Xs x)`, then `(multiViolatedParts Xs R x).Nonempty`. -/
theorem multiViolatedParts_nonempty_of_card_lt {Xs : S → Set X}
    {R : Finpartition (Finset.univ : Finset S)} {x : X}
    (hlt : #(infeasibleParts Xs R x) < #(infeasibleScenarios Xs x)) :
    (multiViolatedParts Xs R x).Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub := sub_card_infeasibleParts_eq_sub_multiViolatedParts Xs R x
  rw [hempty, Finset.biUnion_empty, Finset.inter_empty, Finset.card_empty] at hsub; omega
end ViolatedScenarioPigeonhole

/-! ### 4. Iterated infeasible splits, minimal-size refinement algorithm, and size optimality -/

section MinimalSizeRefinementAlgorithm
variable {S X : Type*} [Fintype S] [DecidableEq S]

private lemma split_witness_aux {Xs : S → Set X} {R : Finpartition (Finset.univ : Finset S)}
    {x : X} {B : Finset S} (hB : B ∈ multiViolatedParts Xs R x) :
    (B ∩ infeasibleScenarios Xs x).Nonempty :=
  Finset.card_pos.mp (by have h2 := (mem_multiViolatedParts_iff.mp hB).2; omega)

private lemma erase_inter_infeasible_nonempty {Xs : S → Set X}
    {R : Finpartition (Finset.univ : Finset S)} {x : X} {B : Finset S}
    (hB : B ∈ multiViolatedParts Xs R x) :
    ((B.erase (split_witness_aux hB).choose) ∩ infeasibleScenarios Xs x).Nonempty := by
  have hs₁ := (split_witness_aux hB).choose_spec
  have h2 := (mem_multiViolatedParts_iff.mp hB).2
  have heq : (B.erase (split_witness_aux hB).choose) ∩ infeasibleScenarios Xs x =
      (B ∩ infeasibleScenarios Xs x).erase (split_witness_aux hB).choose := by
    ext t; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  rw [heq]; have hcard := Finset.card_erase_add_one hs₁; exact Finset.card_pos.mp (by omega)

private noncomputable def splitChosenMultiViolated {Xs : S → Set X}
    (R : Finpartition (Finset.univ : Finset S)) {x : X}
    (h : (multiViolatedParts Xs R x).Nonempty) : Finpartition (Finset.univ : Finset S) :=
  let hBm := h.choose_spec
  let s₁ := (split_witness_aux hBm).choose
  splitPart R (mem_multiViolatedParts_iff.mp hBm).1 (Finset.singleton_nonempty s₁)
    ((erase_inter_infeasible_nonempty hBm).mono Finset.inter_subset_left)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase s₁ h.choose))
    ((Finset.singleton_union s₁ (h.choose.erase s₁)).trans
      (Finset.insert_erase (Finset.mem_inter.mp (split_witness_aux hBm).choose_spec).1))

/-- Single infeasible-preserving split step on `R`: splits a chosen block of
`multiViolatedParts Xs R x` into `{s₁}` and `B.erase s₁` when nonempty, and returns `R`
otherwise. -/
noncomputable def algSplitStep (Xs : S → Set X) (R : Finpartition (Finset.univ : Finset S))
    (x : X) : Finpartition (Finset.univ : Finset S) :=
  if h : (multiViolatedParts Xs R x).Nonempty then splitChosenMultiViolated R h else R

@[simp, grind =]
theorem algSplitStep_of_not_nonempty {Xs : S → Set X} {R : Finpartition (Finset.univ : Finset S)}
    {x : X} (h : ¬ (multiViolatedParts Xs R x).Nonempty) : algSplitStep Xs R x = R :=
  dite_eq_right h

/-- `algSplitStep Xs R x` always refines `R`. -/
theorem algSplitStep_le (Xs : S → Set X) (R : Finpartition (Finset.univ : Finset S)) (x : X) :
    algSplitStep Xs R x ≤ R := by
  dsimp [algSplitStep]; split_ifs with h
  · dsimp [splitChosenMultiViolated]; exact splitPart_le _ _ _ _ _ _
  · exact le_rfl

/-- `algSplitStep Xs R x` preserves `feasibleParts` unconditionally. -/
theorem feasibleParts_algSplitStep (Xs : S → Set X) (R : Finpartition (Finset.univ : Finset S))
    (x : X) : feasibleParts Xs (algSplitStep Xs R x) x = feasibleParts Xs R x := by
  dsimp [algSplitStep]; split_ifs with h
  · dsimp [splitChosenMultiViolated]
    let hBm := h.choose_spec
    have hs₁ := (split_witness_aux hBm).choose_spec
    have hinf₁ : ({(split_witness_aux hBm).choose} ∩ infeasibleScenarios Xs x).Nonempty :=
      ⟨(split_witness_aux hBm).choose,
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp hs₁).2⟩⟩
    exact feasibleParts_splitPart_eq _ _ _ _ _ _ hinf₁ (erase_inter_infeasible_nonempty hBm)
  · rfl

/-- When `(multiViolatedParts Xs R x).Nonempty`, `algSplitStep` increases `#R.parts` by `1`. -/
theorem card_parts_algSplitStep_of_nonempty {Xs : S → Set X}
    {R : Finpartition (Finset.univ : Finset S)} {x : X}
    (h : (multiViolatedParts Xs R x).Nonempty) : #(algSplitStep Xs R x).parts = #R.parts + 1 := by
  change #(if hn : (multiViolatedParts Xs R x).Nonempty then
    splitChosenMultiViolated R hn else R).parts = #R.parts + 1
  rw [dite_eq_left h]; dsimp [splitChosenMultiViolated]; exact card_parts_splitPart _ _ _ _ _ _

/-- When `(multiViolatedParts Xs R x).Nonempty`, `algSplitStep` increases `#(infeasibleParts)` by
`1`. -/
theorem card_infeasibleParts_algSplitStep_of_nonempty {Xs : S → Set X}
    {R : Finpartition (Finset.univ : Finset S)} {x : X}
    (h : (multiViolatedParts Xs R x).Nonempty) :
    #(infeasibleParts Xs (algSplitStep Xs R x) x) = #(infeasibleParts Xs R x) + 1 := by
  have htot₁ := card_feasibleParts_add_card_infeasibleParts Xs (algSplitStep Xs R x) x
  have htot₂ := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hcard := card_parts_algSplitStep_of_nonempty h
  have hfeas := congrArg Finset.card (feasibleParts_algSplitStep Xs R x); omega

/-- Iterated infeasible-preserving split operator executing `k` steps of `algSplitStep` from `P`. -/
noncomputable def iterAlgSplit (Xs : S → Set X) (P : Finpartition (Finset.univ : Finset S))
    (x : X) (k : ℕ) : Finpartition (Finset.univ : Finset S) := (fun R ↦ algSplitStep Xs R x)^[k] P

section IterAlgSplitProps
variable (Xs : S → Set X) (P : Finpartition (Finset.univ : Finset S)) (x : X)

theorem iterAlgSplit_def (k : ℕ) :
    iterAlgSplit Xs P x k = (fun R ↦ algSplitStep Xs R x)^[k] P := by rfl
@[simp, grind =]
theorem iterAlgSplit_zero : iterAlgSplit Xs P x 0 = P := by rfl
@[simp, grind =]
theorem iterAlgSplit_succ (k : ℕ) :
    iterAlgSplit Xs P x (k + 1) = algSplitStep Xs (iterAlgSplit Xs P x k) x := by
  exact Function.iterate_succ_apply' (fun R ↦ algSplitStep Xs R x) k P

/-- Every iterate `iterAlgSplit Xs P x k` refines `P`. -/
theorem iterAlgSplit_le (k : ℕ) : iterAlgSplit Xs P x k ≤ P := by
  induction k with
  | zero => exact le_rfl
  | succ n ih => exact (iterAlgSplit_succ Xs P x n) ▸ (algSplitStep_le Xs _ x).trans ih

/-- Every iterate `iterAlgSplit Xs P x k` preserves `feasibleParts Xs · x`. -/
theorem feasibleParts_iterAlgSplit (k : ℕ) :
    feasibleParts Xs (iterAlgSplit Xs P x k) x = feasibleParts Xs P x := by
  induction k with
  | zero => rfl
  | succ n ih => rw [iterAlgSplit_succ, feasibleParts_algSplitStep, ih]

/-- Every iterate `iterAlgSplit Xs P x k` preserves `#(feasibleParts Xs · x)`. -/
theorem card_feasibleParts_iterAlgSplit (k : ℕ) :
    #(feasibleParts Xs (iterAlgSplit Xs P x k) x) = #(feasibleParts Xs P x) :=
  congrArg Finset.card (feasibleParts_iterAlgSplit Xs P x k)
end IterAlgSplitProps

/-- For `k ≤ #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x)`, iterating `k` splits yields
exact part count `#P.parts + k` and violated-part count `#(infeasibleParts Xs P x) + k`. -/
theorem card_parts_and_infeasibleParts_iterAlgSplit {Xs : S → Set X}
    {P : Finpartition (Finset.univ : Finset S)} {x : X} {k : ℕ}
    (hk : k ≤ #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x)) :
    #(iterAlgSplit Xs P x k).parts = #P.parts + k ∧
      #(infeasibleParts Xs (iterAlgSplit Xs P x k) x) = #(infeasibleParts Xs P x) + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    obtain ⟨hcard_n, hinf_n⟩ := ih (Nat.le_of_succ_le hk)
    have hle_tot := card_infeasibleParts_le_card_infeasibleScenarios Xs P x
    have hne := multiViolatedParts_nonempty_of_card_lt
      (by omega : #(infeasibleParts Xs (iterAlgSplit Xs P x n) x) < #(infeasibleScenarios Xs x))
    rw [iterAlgSplit_succ]
    exact ⟨by rw [card_parts_algSplitStep_of_nonempty hne, hcard_n]; omega,
      by rw [card_infeasibleParts_algSplitStep_of_nonempty hne, hinf_n]; omega⟩

/-- **Excess multi-split existence (sequential form)**: for any split budget
`k ≤ #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x)`, there exists `R ≤ P` of size
`#P.parts + k` with `#(feasibleParts Xs R x) = #(feasibleParts Xs P x)`. -/
theorem exists_refinement_add_card_eq_of_le_sub {Xs : S → Set X}
    {P : Finpartition (Finset.univ : Finset S)} {x : X} {k : ℕ}
    (hk : k ≤ #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x)) :
    ∃ R ≤ P, #R.parts = #P.parts + k ∧ #(feasibleParts Xs R x) = #(feasibleParts Xs P x) :=
  ⟨iterAlgSplit Xs P x k, iterAlgSplit_le Xs P x k,
    (card_parts_and_infeasibleParts_iterAlgSplit hk).1, card_feasibleParts_iterAlgSplit Xs P x k⟩

/-- **Excess multi-split existence (clamped single-round form)**: for any `k : ℕ`, performing
`min k #(multiViolatedParts Xs P x)` splits produces `R ≤ P` of size
`#P.parts + min k #(multiViolatedParts Xs P x)` with `#(feasibleParts Xs R x)` unchanged. -/
theorem exists_refinement_add_min_multiViolatedParts (Xs : S → Set X)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) (k : ℕ) :
    ∃ R ≤ P, #R.parts = #P.parts + min k #(multiViolatedParts Xs P x) ∧
      #(feasibleParts Xs R x) = #(feasibleParts Xs P x) :=
  exists_refinement_add_card_eq_of_le_sub ((min_le_right k _).trans
    (card_multiViolatedParts_le_sub_card_infeasibleParts Xs P x))

/-- Relational specification of any valid output `R` of the minimal-size refinement procedure: `R`
refines `P`, adds `refinementExtraSize Xs τ P x` parts, and preserves `#(feasibleParts Xs P x)`. -/
def IsAlgRefinementOutput (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X)
    (R : Finpartition (Finset.univ : Finset S)) : Prop :=
  R ≤ P ∧ #R.parts = #P.parts + refinementExtraSize Xs τ P x ∧
    #(feasibleParts Xs R x) = #(feasibleParts Xs P x)
theorem isAlgRefinementOutput_def {Xs : S → Set X} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsAlgRefinementOutput Xs τ P x R ↔
      R ≤ P ∧ #R.parts = #P.parts + refinementExtraSize Xs τ P x ∧
        #(feasibleParts Xs R x) = #(feasibleParts Xs P x) := by rfl
@[simp, grind =]
theorem isAlgRefinementOutput_iff {Xs : S → Set X} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsAlgRefinementOutput Xs τ P x R ↔
      R ≤ P ∧ #R.parts = #P.parts + refinementExtraSize Xs τ P x ∧
        #(feasibleParts Xs R x) = #(feasibleParts Xs P x) := by rfl

/-- Concrete minimal-size refinement operator iterating `algSplitStep`
`refinementExtraSize Xs τ P x` times from `P`. -/
noncomputable def algRefinement (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    Finpartition (Finset.univ : Finset S) := iterAlgSplit Xs P x (refinementExtraSize Xs τ P x)
theorem algRefinement_def (Xs : S → Set X) (τ : ℝ) (P : Finpartition (Finset.univ : Finset S))
    (x : X) : algRefinement Xs τ P x = iterAlgSplit Xs P x (refinementExtraSize Xs τ P x) := by rfl
/-- `algRefinement Xs τ P x` always refines `P`. -/
theorem algRefinement_le (Xs : S → Set X) (τ : ℝ) (P : Finpartition (Finset.univ : Finset S))
    (x : X) : algRefinement Xs τ P x ≤ P := iterAlgSplit_le Xs P x _
/-- `algRefinement Xs τ P x` always preserves `feasibleParts Xs · x`. -/
theorem feasibleParts_algRefinement (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    feasibleParts Xs (algRefinement Xs τ P x) x = feasibleParts Xs P x :=
  feasibleParts_iterAlgSplit Xs P x _

section UniformAlgRefinement
variable {Xset : Set X} {Xs : S → Set X} {τ : ℝ}
  {P R : Finpartition (Finset.univ : Finset S)} {x : X}

/-- Every valid refinement output `R` for a lower-partition feasible `x` on `P` (`0 ≤ τ`) has exact
violated-part count `⌊τ * Fintype.card S⌋₊ + 1`. -/
theorem IsAlgRefinementOutput.card_infeasibleParts_eq (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    #(infeasibleParts Xs R x) = ⌊τ * Fintype.card S⌋₊ + 1 := by
  obtain ⟨_, hcard, hfeas⟩ := isAlgRefinementOutput_iff.mp hR
  have htot := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hadd := card_parts_add_refinementExtraSize hxP hτ; omega

variable [Nonempty S]

/-- When `[Nonempty S]`, `0 ≤ τ`, `x` is equiprobable lower-partition feasible on `P`, and `x` is
JCC-infeasible, `algRefinement Xs τ P x` satisfies `IsAlgRefinementOutput`. -/
theorem isAlgRefinementOutput_algRefinement (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x) :
    IsAlgRefinementOutput Xs τ P x (algRefinement Xs τ P x) := by
  have hxX : x ∈ Xset := (isLowerPartitionFeasible_iff.mp hxP).1
  have hgt : ⌊τ * Fintype.card S⌋₊ + 1 ≤ #(infeasibleScenarios Xs x) := by
    by_contra hle; exact hxJCC ((isWeightedJCCFeasible_uniform_iff hτ).mpr ⟨hxX, by omega⟩)
  have hmu : refinementExtraSize Xs τ P x ≤
      #(infeasibleScenarios Xs x) - #(infeasibleParts Xs P x) := by
    rw [refinementExtraSize_apply]; omega
  exact ⟨algRefinement_le Xs τ P x, (card_parts_and_infeasibleParts_iterAlgSplit hmu).1,
    card_feasibleParts_iterAlgSplit Xs P x _⟩

/-- **Solution exclusion of minimal-size refinement outputs**: on nonempty `S` with `0 ≤ τ`, if
`x` is equiprobable lower-partition feasible on `P` and `IsAlgRefinementOutput Xs τ P x R` holds,
then `x` is infeasible on `R`. -/
theorem IsAlgRefinementOutput.not_isLowerPartitionFeasible (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x := by
  rw [isLowerPartitionFeasible_uniform_iff hτ, hR.card_infeasibleParts_eq hτ hxP]
  rintro ⟨_, hle⟩; omega

/-- If `x` is lower-partition feasible on `P` and admits `IsAlgRefinementOutput Xs τ P x R`, then
`x` is not equiprobable JCC-feasible. -/
theorem IsAlgRefinementOutput.not_isWeightedJCCFeasible (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x := fun hxJCC ↦
  hR.not_isLowerPartitionFeasible hτ hxP
    (isLowerPartitionFeasible_of_isWeightedJCCFeasible uniformScenarioWeight_nonneg
      sum_uniformScenarioWeight R hxJCC)

/-- **Existence of a solution-excluding refinement of size `#P.parts + μ`**: on nonempty `S` with
`0 ≤ τ`, for any `x` equiprobable lower-partition feasible on `P` and JCC-infeasible, there exists
`R ≤ P` of size `#P.parts + refinementExtraSize Xs τ P x` on which `x` is infeasible. -/
theorem exists_refinement_card_eq_not_feasible (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x) :
    ∃ R ≤ P, #R.parts = #P.parts + refinementExtraSize Xs τ P x ∧
      ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x := by
  have hR := isAlgRefinementOutput_algRefinement hτ hxP hxJCC
  exact ⟨algRefinement Xs τ P x, hR.1, hR.2.1, hR.not_isLowerPartitionFeasible hτ hxP⟩

/-- **Lower bound on solution-excluding refinements (additive form)**: on nonempty `S` with
`0 ≤ τ`, any refinement `R ≤ P` rendering `x ∈ Xset` infeasible satisfies
`#P.parts + refinementExtraSize Xs τ P x ≤ #R.parts`. -/
theorem card_parts_add_refinementExtraSize_le_of_not_feasible (hτ : 0 ≤ τ) (hRP : R ≤ P)
    (hxX : x ∈ Xset) (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x) :
    #P.parts + refinementExtraSize Xs τ P x ≤ #R.parts := by
  have hinfR : ⌊τ * Fintype.card S⌋₊ + 1 ≤ #(infeasibleParts Xs R x) := by
    by_contra hle; exact hnotR ((isLowerPartitionFeasible_uniform_iff hτ).mpr ⟨hxX, by omega⟩)
  have hfeas := card_feasibleParts_le_of_le (Xs := Xs) hRP x
  have htotP := card_feasibleParts_add_card_infeasibleParts Xs P x
  have htotR := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hmono := Finpartition.card_mono hRP
  rw [refinementExtraSize_apply]; omega

/-- **Lower bound on solution-excluding refinements (difference form)**: on nonempty `S` with
`0 ≤ τ`, any refinement `R ≤ P` excluding `x ∈ Xset` satisfies
`refinementExtraSize Xs τ P x ≤ #R.parts - #P.parts`. -/
theorem refinementExtraSize_le_sub_card_parts_of_not_feasible (hτ : 0 ≤ τ) (hRP : R ≤ P)
    (hxX : x ∈ Xset) (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x) :
    refinementExtraSize Xs τ P x ≤ #R.parts - #P.parts := by
  have hle := card_parts_add_refinementExtraSize_le_of_not_feasible hτ hRP hxX hnotR; omega

/-- **Minimal-size optimality of refinement outputs**: on nonempty `S` with `0 ≤ τ`, if `x` is
equiprobable lower-partition feasible on `P` and `IsAlgRefinementOutput Xs τ P x R` holds, then
`#R.parts` is the least cardinality among all refinements `R' ≤ P` excluding `x`. -/
theorem IsAlgRefinementOutput.isLeast_card_parts_not_feasible (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    IsLeast ((fun R' ↦ #R'.parts) ''
      {R' | R' ≤ P ∧ ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R' x})
      #R.parts := by
  refine ⟨⟨R, ⟨hR.1, hR.not_isLowerPartitionFeasible hτ hxP⟩, rfl⟩, ?_⟩
  rintro _ ⟨R', ⟨hR'P, hnotR'⟩, rfl⟩; rw [hR.2.1]
  exact card_parts_add_refinementExtraSize_le_of_not_feasible hτ hR'P
    (isLowerPartitionFeasible_iff.mp hxP).1 hnotR'

/-- Concrete specialization of minimal-size optimality to `algRefinement Xs τ P x`. -/
theorem algRefinement_isLeast_card_parts_not_feasible (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x) :
    IsLeast ((fun R' ↦ #R'.parts) ''
      {R' | R' ≤ P ∧ ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R' x})
      #(algRefinement Xs τ P x).parts :=
  (isAlgRefinementOutput_algRefinement hτ hxP hxJCC).isLeast_card_parts_not_feasible hτ hxP
end UniformAlgRefinement
end MinimalSizeRefinementAlgorithm

/-! ### 5. Strict lower-bound improvement under unique optimality and valid specializations -/

section StrictLowerBoundImprovement
variable {S X : Type*} [Fintype S] [DecidableEq S] {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
  {τ : ℝ} {P R : Finpartition (Finset.univ : Finset S)} {x : X}

/-- **Sharp repaired strict lower-bound improvement and size minimality**: on nonempty `S` with
`0 ≤ τ`, if `x` is the unique optimal solution of the equiprobable lower-partition model on `P`,
`IsAlgRefinementOutput Xs τ P x R` holds, and the refined model on `R` either is infeasible or
attains an optimal solution, then `lowerPartitionVal` strictly increases from `P` to `R` and
`#R.parts` is the minimum part count among refinements `R' ≤ P` with strictly larger value. -/
theorem IsAlgRefinementOutput.lowerPartitionVal_lt_and_isLeast [Nonempty S] (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R)
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ R y) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R ∧
      IsLeast ((fun R' ↦ #R'.parts) ''
        {R' | R' ≤ P ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R'}) #R.parts := by
  have hxOpt := (isUniqueLowerPartitionOptimal_iff.mp hx).1
  have hxP := (isLowerPartitionOptimal_iff.mp hxOpt).1
  have hnotR := hR.not_isLowerPartitionFeasible hτ hxP
  have hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R := by
    rw [hxOpt.lowerPartitionVal_eq_coe]
    rcases hatt with hempty | ⟨y, hy⟩
    · have hset : {z | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R z} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr hempty
      rw [lowerPartitionVal_def, hset, Set.image_empty, WithTop.sInf_empty]
      exact WithTop.coe_lt_top (f x)
    · rw [hy.lowerPartitionVal_eq_coe, WithTop.coe_lt_coe]
      have hyR := (isLowerPartitionOptimal_iff.mp hy).1
      exact hx.lt_of_isLowerPartitionFeasible_of_ne
        (isLowerPartitionFeasible_of_le hR.1 uniformScenarioWeight_nonneg hyR)
        fun heq ↦ hnotR (heq ▸ hyR)
  refine ⟨hlt, ⟨⟨R, ⟨hR.1, hlt⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨R', ⟨hR'P, hlt'⟩, rfl⟩
  have hnotR' : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R' x := fun hxR' ↦ by
    have heqR' : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R' = (f x : WithTop ℝ) :=
      lowerPartitionVal_eq_coe_of_isMin hxR' fun z hz ↦
        (isLowerPartitionOptimal_iff.mp hxOpt).2 z
          (isLowerPartitionFeasible_of_le hR'P uniformScenarioWeight_nonneg hz)
    rw [hxOpt.lowerPartitionVal_eq_coe, heqR'] at hlt'; exact lt_irrefl _ hlt'
  rw [hR.2.1]
  exact card_parts_add_refinementExtraSize_le_of_not_feasible hτ hR'P
    (isLowerPartitionFeasible_iff.mp hxP).1 hnotR'

/-- Concrete specialization of `IsAlgRefinementOutput.lowerPartitionVal_lt_and_isLeast` to
`algRefinement Xs τ P x` when `x` is JCC-infeasible. -/
theorem algRefinement_lowerPartitionVal_lt_and_isLeast [Nonempty S] (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x)
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ
        (algRefinement Xs τ P x) y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ
        (algRefinement Xs τ P x) y) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (algRefinement Xs τ P x) ∧
      IsLeast ((fun R' ↦ #R'.parts) ''
        {R' | R' ≤ P ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R'})
        #(algRefinement Xs τ P x).parts :=
  (isAlgRefinementOutput_algRefinement hτ
    (isLowerPartitionOptimal_iff.mp (isUniqueLowerPartitionOptimal_iff.mp hx).1).1
    hxJCC).lowerPartitionVal_lt_and_isLeast hτ hx hatt

/-- On `Xset.Finite`, every lower-partition model either is infeasible or attains a minimizer. -/
theorem exists_isLowerPartitionOptimal_or_infeasible_of_finite (hfin : Xset.Finite) (f : X → ℝ)
    (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) (R : Finpartition (Finset.univ : Finset S)) :
    (∀ y, ¬ IsLowerPartitionFeasible Xset Xs p τ R y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs p τ R y := by
  let T := {y | IsLowerPartitionFeasible Xset Xs p τ R y}
  rcases T.eq_empty_or_nonempty with hempty | hne
  · exact Or.inl fun y hy ↦ Set.eq_empty_iff_forall_notMem.mp hempty y hy
  · obtain ⟨y, hyT, hymin⟩ := Set.exists_min_image T f
      (hfin.subset fun _ hy ↦ (isLowerPartitionFeasible_iff.mp hy).1) hne
    exact Or.inr ⟨y, isLowerPartitionOptimal_iff.mpr ⟨hyT, hymin⟩⟩

/-- **Unconditional strict lower-bound improvement on finite decision sets**: when `Xset.Finite`,
`IsAlgRefinementOutput` strictly increases `lowerPartitionVal` and achieves minimum size. -/
theorem IsAlgRefinementOutput.lowerPartitionVal_lt_and_isLeast_of_finite [Nonempty S]
    (hfin : Xset.Finite) (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R ∧
      IsLeast ((fun R' ↦ #R'.parts) ''
        {R' | R' ≤ P ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R'}) #R.parts :=
  hR.lowerPartitionVal_lt_and_isLeast hτ hx
    (exists_isLowerPartitionOptimal_or_infeasible_of_finite hfin f Xs _ τ R)

/-- Strict lower-bound improvement for `IsAlgRefinementOutput` when `Xset.Finite`. -/
theorem IsAlgRefinementOutput.lowerPartitionVal_lt_of_finite [Nonempty S]
    (hfin : Xset.Finite) (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R :=
  (hR.lowerPartitionVal_lt_and_isLeast_of_finite hfin hτ hx).1

section CompactAttainment
variable [TopologicalSpace X]

/-- When `Xset` is compact, every `Xs s` is closed, and `p ≥ 0`, the lower-partition feasible set
`{y | IsLowerPartitionFeasible Xset Xs p τ R y}` is compact. -/
theorem isCompact_setOf_isLowerPartitionFeasible (hXset : IsCompact Xset)
    (hXs : ∀ s, IsClosed (Xs s)) {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (τ : ℝ)
    (R : Finpartition (Finset.univ : Finset S)) :
    IsCompact {y | IsLowerPartitionFeasible Xset Xs p τ R y} := by
  let ℱ : Finset (Finset (Finset S)) := R.parts.powerset.filter fun F ↦
    ∑ B ∈ R.parts, partMinWeight p B - τ ≤ ∑ B ∈ F, partMinWeight p B
  have heq : {y | IsLowerPartitionFeasible Xset Xs p τ R y} =
      Xset ∩ ⋃ F ∈ ℱ, ⋂ B ∈ F, partFeasibleSet Xs B := by
    ext y; simp only [Set.mem_ofPred_eq, isLowerPartitionFeasible_iff, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_powerset, ℱ]
    refine and_congr_right fun _ ↦ ⟨fun hsum ↦ ⟨feasibleParts Xs R y,
      ⟨fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1, hsum⟩,
      fun _ hB ↦ (mem_feasibleParts_iff.mp hB).2⟩, fun ⟨F, ⟨hFR, hFsum⟩, hyF⟩ ↦
      hFsum.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun B hBF ↦ mem_feasibleParts_iff.mpr ⟨hFR hBF, hyF B hBF⟩)
        fun _ _ _ ↦ partMinWeight_nonneg fun s _ ↦ hp s)⟩
  rw [heq]
  refine hXset.inter_right (isClosed_biUnion_finset fun _ _ ↦ isClosed_biInter fun _ _ ↦ ?_)
  rw [partFeasibleSet_def]; exact isClosed_biInter fun s _ ↦ hXs s

/-- Under `IsCompact Xset`, closed scenario sets `Xs s`, `p ≥ 0`, and lower semicontinuity of `f`
on `Xset`, the lower-partition model on `R` either is infeasible or attains a global minimizer. -/
theorem exists_isLowerPartitionOptimal_or_infeasible_of_compact (hXset : IsCompact Xset)
    (hf : LowerSemicontinuousOn f Xset) (hXs : ∀ s, IsClosed (Xs s)) {p : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (τ : ℝ) (R : Finpartition (Finset.univ : Finset S)) :
    (∀ y, ¬ IsLowerPartitionFeasible Xset Xs p τ R y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs p τ R y := by
  let T := {y | IsLowerPartitionFeasible Xset Xs p τ R y}
  rcases T.eq_empty_or_nonempty with hempty | hne
  · exact Or.inl fun y hy ↦ Set.eq_empty_iff_forall_notMem.mp hempty y hy
  · obtain ⟨y, hyT, hymin⟩ :=
      (hf.mono fun _ hy ↦ (isLowerPartitionFeasible_iff.mp hy).1).exists_isMinOn hne
        (isCompact_setOf_isLowerPartitionFeasible hXset hXs hp τ R)
    exact Or.inr ⟨y, isLowerPartitionOptimal_iff.mpr ⟨hyT, isMinOn_iff.mp hymin⟩⟩

/-- **Unconditional strict lower-bound improvement on compact spaces**: when `Xset` is compact,
every `Xs s` is closed, and `f` is lower semicontinuous on `Xset`, `IsAlgRefinementOutput` strictly
increases `lowerPartitionVal` and achieves minimum refinement size. -/
theorem IsAlgRefinementOutput.lowerPartitionVal_lt_and_isLeast_of_compact [Nonempty S]
    (hXset : IsCompact Xset) (hf : LowerSemicontinuousOn f Xset) (hXs : ∀ s, IsClosed (Xs s))
    (hτ : 0 ≤ τ) (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R ∧
      IsLeast ((fun R' ↦ #R'.parts) ''
        {R' | R' ≤ P ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R'}) #R.parts :=
  hR.lowerPartitionVal_lt_and_isLeast hτ hx
    (exists_isLowerPartitionOptimal_or_infeasible_of_compact hXset hf hXs
      uniformScenarioWeight_nonneg τ R)

/-- Strict lower-bound improvement for `IsAlgRefinementOutput` under `IsCompact Xset`, closed
scenario sets `Xs s`, and `LowerSemicontinuousOn f Xset`. -/
theorem IsAlgRefinementOutput.lowerPartitionVal_lt_of_compact [Nonempty S]
    (hXset : IsCompact Xset) (hf : LowerSemicontinuousOn f Xset) (hXs : ∀ s, IsClosed (Xs s))
    (hτ : 0 ≤ τ) (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ R :=
  (hR.lowerPartitionVal_lt_and_isLeast_of_compact hXset hf hXs hτ hx).1
end CompactAttainment
end StrictLowerBoundImprovement

/-! ### 6. Non-vacuity and non-tautology witnesses on `Fin 4` and `Fin 2 → ℝ` -/

section Witnesses

private def refBox : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
private def refObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1
private def refThresh : Fin 4 → ℝ | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
private def refScenarioSet (s : Fin 4) : Set (Fin 2 → ℝ) :=
  {x | refThresh s ≤ x 0 ∧ refThresh s ≤ x 1}
private def refCoarsePart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ker fun s : Fin 4 ↦ decide (s = 0)
private lemma parts_refCoarsePart : refCoarsePart.parts = {{0}, {1, 2, 3}} := by
  ext B; rw [refCoarsePart, Finpartition.mem_parts_ker_iff]; decide +revert
private lemma card_parts_refCoarsePart : #refCoarsePart.parts = 2 := by
  rw [parts_refCoarsePart]; decide
private lemma floor_nat_quarter_four : ⌊(1 / 4 : ℝ) * Fintype.card (Fin 4)⌋₊ = 1 := by
  have h : (1 / 4 : ℝ) * Fintype.card (Fin 4) = 1 := by norm_num [Fintype.card_fin]
  rw [h, Nat.floor_one]

private lemma not_isWeightedJCCFeasible_ref_of_le {c : ℝ} (hc : c ≤ 2) :
    ¬ IsWeightedJCCFeasible refBox refScenarioSet
      (uniformScenarioWeight (Fin 4)) (1 / 4) (fun _ ↦ c) := by
  rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_nat_quarter_four]; rintro ⟨_, hcard⟩
  have h2 : (2 : Fin 4) ∈ infeasibleScenarios refScenarioSet (fun _ ↦ c) := by
    rw [mem_infeasibleScenarios_iff]; rintro ⟨h, _⟩; dsimp [refThresh] at h; linarith
  have h3 : (3 : Fin 4) ∈ infeasibleScenarios refScenarioSet (fun _ ↦ c) := by
    rw [mem_infeasibleScenarios_iff]; rintro ⟨h, _⟩; dsimp [refThresh] at h; linarith
  exact absurd (Finset.one_lt_card.mpr ⟨2, h2, 3, h3, by decide⟩) (by omega)

private lemma le_of_isLowerPartitionFeasible_refCoarse {x : Fin 2 → ℝ}
    (hx : IsLowerPartitionFeasible refBox refScenarioSet
      (uniformScenarioWeight (Fin 4)) (1 / 4) refCoarsePart x) : 1 ≤ x 0 ∧ 1 ≤ x 1 := by
  obtain ⟨_, hcard⟩ := (isLowerPartitionFeasible_uniform_iff (by norm_num)).mp hx
  rw [floor_nat_quarter_four] at hcard; by_contra hnot
  have h0 : ({0} : Finset (Fin 4)) ∈ infeasibleParts refScenarioSet refCoarsePart x := by
    rw [mem_infeasibleParts_iff, parts_refCoarsePart]
    exact ⟨by decide, fun hxP ↦ hnot (mem_partFeasibleSet_iff.mp hxP 0 (by decide))⟩
  have h123 : ({1, 2, 3} : Finset (Fin 4)) ∈ infeasibleParts refScenarioSet refCoarsePart x := by
    rw [mem_infeasibleParts_iff, parts_refCoarsePart]; refine ⟨by decide, fun hxP ↦ hnot ?_⟩
    obtain ⟨a, b⟩ := mem_partFeasibleSet_iff.mp hxP 1 (by decide)
    dsimp [refScenarioSet, refThresh] at a b; exact ⟨by linarith, by linarith⟩
  exact absurd (Finset.one_lt_card.mpr ⟨{0}, h0, {1, 2, 3}, h123, by decide⟩) (by omega)

private lemma isLowerPartitionFeasible_refCoarse_of_le {x : Fin 2 → ℝ}
    (hx0 : 1 ≤ x 0) (hx1 : 1 ≤ x 1) :
    IsLowerPartitionFeasible refBox refScenarioSet
      (uniformScenarioWeight (Fin 4)) (1 / 4) refCoarsePart x := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_quarter_four]
  have hnot0 : ({0} : Finset (Fin 4)) ∉ infeasibleParts refScenarioSet refCoarsePart x := by
    rw [mem_infeasibleParts_iff]; rintro ⟨_, hnot⟩
    refine hnot (mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_)
    obtain rfl : s = 0 := Finset.mem_singleton.mp hs; exact ⟨hx0, hx1⟩
  refine ⟨⟨by linarith, by linarith⟩, Finset.card_le_one.mpr fun B₁ h₁ B₂ h₂ ↦ ?_⟩
  have h123 : ∀ B ∈ infeasibleParts refScenarioSet refCoarsePart x, B = {1, 2, 3} := fun B hB ↦ by
    rcases Finset.mem_insert.mp (parts_refCoarsePart ▸ (mem_infeasibleParts_iff.mp hB).1) with
      rfl | hB'
    · exact (hnot0 hB).elim
    · exact Finset.mem_singleton.mp hB'
  exact (h123 B₁ h₁).trans (h123 B₂ h₂).symm

private lemma isUniqueLowerPartitionOptimal_refCoarse_ones :
    IsUniqueLowerPartitionOptimal refBox refObj refScenarioSet
      (uniformScenarioWeight (Fin 4)) (1 / 4) refCoarsePart (fun _ ↦ 1) := by
  refine ⟨⟨isLowerPartitionFeasible_refCoarse_of_le le_rfl le_rfl, fun y hy ↦ ?_⟩,
    fun y hy hfy ↦ ?_⟩
  · obtain ⟨hy0, hy1⟩ := le_of_isLowerPartitionFeasible_refCoarse hy; dsimp [refObj]; linarith
  · obtain ⟨hy0, hy1⟩ := le_of_isLowerPartitionFeasible_refCoarse hy
    dsimp [refObj] at hfy; funext i; fin_cases i <;> dsimp <;> linarith

/-- Positive and negative membership witnesses for `singleViolatedParts` and `multiViolatedParts`
on `Fin 4` scenarios and `Fin 2 → ℝ` decisions. -/
theorem exists_singleViolatedParts_and_multiViolatedParts_fin_four :
    ∃ (Xs : Fin 4 → Set (Fin 2 → ℝ)) (P : Finpartition (Finset.univ : Finset (Fin 4)))
      (x : Fin 2 → ℝ) (B₁ B₂ : Finset (Fin 4)),
      B₁ ∈ singleViolatedParts Xs P x ∧ B₁ ∉ multiViolatedParts Xs P x ∧
        B₂ ∈ multiViolatedParts Xs P x ∧ B₂ ∉ singleViolatedParts Xs P x := by
  let P₁ : Finpartition (Finset.univ : Finset (Fin 4)) :=
    Finpartition.ker fun s : Fin 4 ↦ decide (s = 0 ∨ s = 1)
  have hp : P₁.parts = {{0, 1}, {2, 3}} := by
    ext B; rw [Finpartition.mem_parts_ker_iff]; decide +revert
  have hinf : infeasibleScenarios refScenarioSet (fun _ ↦ (3 / 2 : ℝ)) = {1, 2, 3} := by
    ext s; rw [mem_infeasibleScenarios_iff]
    fin_cases s <;> dsimp [refScenarioSet, refThresh] <;> norm_num
  have h1 : ({0, 1} : Finset (Fin 4)) ∈
      singleViolatedParts refScenarioSet P₁ (fun _ ↦ (3 / 2 : ℝ)) := by
    rw [mem_singleViolatedParts_iff, hp, hinf]; decide
  have h2 : ({2, 3} : Finset (Fin 4)) ∈
      multiViolatedParts refScenarioSet P₁ (fun _ ↦ (3 / 2 : ℝ)) := by
    rw [mem_multiViolatedParts_iff, hp, hinf]; decide
  have hd := disjoint_singleViolatedParts_multiViolatedParts refScenarioSet P₁
    (fun _ ↦ (3 / 2 : ℝ))
  exact ⟨refScenarioSet, P₁, fun _ ↦ 3 / 2, {0, 1}, {2, 3}, h1,
    Finset.disjoint_left.mp hd h1, h2, Finset.disjoint_right.mp hd h2⟩

/-- Positive non-vacuity witness on `Fin 4` and `Fin 2 → ℝ`: `algRefinement` produces an
intermediate refinement `⊥ < algRefinement ... < P` (`#parts = 3`) strictly improving
`lowerPartitionVal`. -/
theorem exists_algRefinement_strict_improvement_fin_four :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ))
      (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 4))) (x : Fin 2 → ℝ),
      0 ≤ τ ∧ IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P x ∧
        ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ x ∧
        IsAlgRefinementOutput Xs τ P x (algRefinement Xs τ P x) ∧
        ⊥ < algRefinement Xs τ P x ∧ algRefinement Xs τ P x < P ∧
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ
            (algRefinement Xs τ P x) := by
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let R := algRefinement refScenarioSet (1 / 4) refCoarsePart x₀
  have hxP := isLowerPartitionFeasible_refCoarse_of_le (x := x₀) le_rfl le_rfl
  have hxJCC := not_isWeightedJCCFeasible_ref_of_le (c := 1) (by norm_num)
  have hR : IsAlgRefinementOutput refScenarioSet (1 / 4) refCoarsePart x₀ R :=
    isAlgRefinementOutput_algRefinement (by norm_num) hxP hxJCC
  have hinfP : infeasibleParts refScenarioSet refCoarsePart x₀ = {{1, 2, 3}} := by
    ext B; simp only [mem_infeasibleParts_iff, parts_refCoarsePart, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl, hnot⟩
               · exact (hnot (mem_partFeasibleSet_iff.mpr fun s hs ↦ by
                   obtain rfl := Finset.mem_singleton.mp hs; exact ⟨le_rfl, le_rfl⟩)).elim
               · rfl,
      by rintro rfl; exact ⟨Or.inr rfl, fun hxB ↦ by
        have h1 := (mem_partFeasibleSet_iff.mp hxB 1 (by decide)).1
        dsimp [refThresh, x₀] at h1; norm_num at h1⟩⟩
  have hcardR : #R.parts = 3 := by
    rw [hR.2.1, card_parts_refCoarsePart, refinementExtraSize_apply, floor_nat_quarter_four,
      hinfP, Finset.card_singleton]
  have hbot_lt : ⊥ < R := Finpartition.bot_lt_of_card_parts_lt R
    (by rw [hcardR, Finset.card_univ, Fintype.card_fin]; omega)
  have hR_lt : R < refCoarsePart := lt_of_le_of_ne hR.1 fun heq ↦ by
    have hc := card_parts_refCoarsePart; rw [← heq, hcardR] at hc; omega
  have hval_lt : lowerPartitionVal refBox refObj refScenarioSet (uniformScenarioWeight (Fin 4))
      (1 / 4) refCoarsePart <
      lowerPartitionVal refBox refObj refScenarioSet (uniformScenarioWeight (Fin 4)) (1 / 4) R := by
    rw [isUniqueLowerPartitionOptimal_refCoarse_ones.1.lowerPartitionVal_eq_coe]
    have h23 : ((refObj x₀ : ℝ) : WithTop ℝ) < (3 : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by dsimp [refObj, x₀]; norm_num)
    refine lt_of_lt_of_le h23 (le_lowerPartitionVal fun y hy ↦ WithTop.coe_le_coe.mpr ?_)
    have hmax : 2 ≤ y 0 ∧ 2 ≤ y 1 := by
      by_contra hnot2
      have hx₀_sub : feasibleParts refScenarioSet R y ⊆ feasibleParts refScenarioSet R x₀ := by
        intro C hCy; obtain ⟨hCR, hyC⟩ := mem_feasibleParts_iff.mp hCy
        refine mem_feasibleParts_iff.mpr ⟨hCR, mem_partFeasibleSet_iff.mpr fun s hsC ↦ ?_⟩
        rcases eq_or_ne s 0 with rfl | hs0
        · exact ⟨le_rfl, le_rfl⟩
        · obtain ⟨a, b⟩ := mem_partFeasibleSet_iff.mp hyC s hsC
          have h2s : 2 ≤ refThresh s := by fin_cases s <;> simp_all [refThresh] <;> norm_num
          exact (hnot2 ⟨by linarith, by linarith⟩).elim
      have hle_f := Finset.card_le_card hx₀_sub
      have htot_y := card_feasibleParts_add_card_infeasibleParts refScenarioSet R y
      have htot_x := card_feasibleParts_add_card_infeasibleParts refScenarioSet R x₀
      have hinf_y := ((isLowerPartitionFeasible_uniform_iff (by norm_num)).mp hy).2
      have hinf_x := hR.card_infeasibleParts_eq (by norm_num) hxP; omega
    dsimp [refObj]; linarith
  exact ⟨refBox, refObj, refScenarioSet, 1 / 4, refCoarsePart, x₀, by norm_num,
    isUniqueLowerPartitionOptimal_refCoarse_ones, hxJCC, hR, hbot_lt, hR_lt, hval_lt⟩

/-- Non-tautology witness on `Fin 4`: a refinement `R' ≤ P` can have the exact target cardinality
`#R'.parts = #P.parts + refinementExtraSize Xs τ P x` while failing `IsAlgRefinementOutput` (and
failing to exclude `x`) when a split creates a newly feasible subblock. -/
theorem exists_refinement_card_eq_not_isAlgRefinementOutput_fin_four :
    ∃ (Xset : Set (Fin 2 → ℝ)) (Xs : Fin 4 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P R' : Finpartition (Finset.univ : Finset (Fin 4))) (x : Fin 2 → ℝ),
      0 ≤ τ ∧ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ P x ∧
        ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ x ∧
        R' ≤ P ∧ #R'.parts = #P.parts + refinementExtraSize Xs τ P x ∧
        ¬ IsAlgRefinementOutput Xs τ P x R' ∧
        IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ R' x := by
  let x₂ : Fin 2 → ℝ := fun _ ↦ 2
  let P₀ : Finpartition (Finset.univ : Finset (Fin 4)) := ⊤
  let R' : Finpartition (Finset.univ : Finset (Fin 4)) :=
    Finpartition.ker fun s : Fin 4 ↦ decide (s = 0 ∨ s = 1)
  have hpartsP₀ : P₀.parts = {Finset.univ} := Finpartition.parts_top Finset.univ_nonempty.ne_empty
  have hpartsR' : R'.parts = {{0, 1}, {2, 3}} := by
    ext B; rw [Finpartition.mem_parts_ker_iff]; decide +revert
  have hx₂_not_univ : x₂ ∉ partFeasibleSet refScenarioSet Finset.univ := fun h ↦ by
    have h2 := (mem_partFeasibleSet_iff.mp h 2 (Finset.mem_univ 2)).1
    dsimp [refThresh, x₂] at h2; norm_num at h2
  have hinfP₀ : infeasibleParts refScenarioSet P₀ x₂ = {Finset.univ} := by
    ext B; rw [mem_infeasibleParts_iff, hpartsP₀, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx₂_not_univ⟩⟩
  have hfeasP₀ : feasibleParts refScenarioSet P₀ x₂ = ∅ := by
    ext B; rw [mem_feasibleParts_iff, hpartsP₀, Finset.mem_singleton]
    simp only [Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact hx₂_not_univ
  have hx₂P₀ : IsLowerPartitionFeasible refBox refScenarioSet (uniformScenarioWeight (Fin 4))
      (1 / 4) P₀ x₂ := by
    rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_quarter_four, hinfP₀,
      Finset.card_singleton]
    exact ⟨⟨by norm_num [x₂], by norm_num [x₂]⟩, le_rfl⟩
  have hcard_eq : #R'.parts = #P₀.parts + refinementExtraSize refScenarioSet (1 / 4) P₀ x₂ := by
    rw [hpartsR', hpartsP₀, refinementExtraSize_apply, floor_nat_quarter_four, hinfP₀,
      Finset.card_singleton]; decide
  have hmem01 : ({0, 1} : Finset (Fin 4)) ∈ feasibleParts refScenarioSet R' x₂ := by
    rw [mem_feasibleParts_iff, hpartsR']
    refine ⟨by decide, mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · dsimp [refScenarioSet, refThresh, x₂]; norm_num
    · obtain rfl := Finset.mem_singleton.mp hs1; dsimp [refScenarioSet, refThresh, x₂]; norm_num
  have hnot_out : ¬ IsAlgRefinementOutput refScenarioSet (1 / 4) P₀ x₂ R' := by
    rw [isAlgRefinementOutput_iff, hfeasP₀, Finset.card_empty]
    rintro ⟨_, _, hc0⟩; exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hc0 ▸ hmem01)
  have hx₂R' : IsLowerPartitionFeasible refBox refScenarioSet (uniformScenarioWeight (Fin 4))
      (1 / 4) R' x₂ := by
    rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts (by norm_num),
      floor_nat_quarter_four, hpartsR']
    have h1 : 1 ≤ #(feasibleParts refScenarioSet R' x₂) := Finset.card_pos.mpr ⟨{0, 1}, hmem01⟩
    have hcR' : #({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) = 2 := by decide
    exact ⟨⟨by norm_num [x₂], by norm_num [x₂]⟩, by omega⟩
  exact ⟨refBox, refScenarioSet, 1 / 4, P₀, R', x₂, by norm_num, hx₂P₀,
    not_isWeightedJCCFeasible_ref_of_le le_rfl, le_top, hcard_eq, hnot_out, hx₂R'⟩

end Witnesses

end ChanceConstrained

end Papers.arxiv_2312_13180
