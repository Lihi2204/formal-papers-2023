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

public import Papers.arxiv_2312_13180.Refinement

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Minimal-Size and Equal-Value Mergers for Scenario-Partitioned Chance Constraints

Multi-block partition merging, lower-bound comparison inequalities across refinements and mergers,
strict lower-bound improvement under unique lower-partition optimality, maximal-size solution
exclusion via merging, minimal-size refinement and merger compositions, non-cycling guarantees,
equal-value mergers over $\delta$-feasible regions, and completely sufficient partitions over
`Finpartition (Finset.univ : Finset S)`.

## Main declarations

In namespace `Papers.arxiv_2312_13180.ChanceConstrained`:
- **Multi-block merging**: `mergeFinsetParts`, `mergeFinsetParts_def`, `parts_mergeFinsetParts`,
  `le_mergeFinsetParts`, `card_parts_mergeFinsetParts`,
  `card_feasibleParts_mergeFinsetParts_of_subset`, `lowerPartitionVal_mergeFinsetParts_le`.
- **Merger and refinement bounds**: `exists_mem_newParts_or_card_feasibleParts_le`,
  `exists_mem_newParts_or_isLowerPartitionFeasible`,
  `min_lowerPartitionVal_inf_newParts_refinement_le`,
  `min_lowerPartitionVal_inf_newParts_merger_le`.
- **Strict improvement on mergers**: `lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger`,
  `lowerPartitionVal_lt_merger_of_finite`, `lowerPartitionVal_lt_merger_of_isCompact`.
- **Maximal-size mergers, refinement-merger compositions, and non-cycling**: `IsAlgMergeOutput`,
  `isAlgMergeOutput_def`, `isAlgMergeOutput_iff`, `IsAlgMergeOutput.not_isLowerPartitionFeasible`,
  `not_isLowerPartitionFeasible_iff_card_feasibleParts_eq`, `algMerge`, `algMerge_def`,
  `le_algMerge`, `isAlgMergeOutput_algMerge`, `exists_merger_card_eq_not_feasible`,
  `IsAlgMergeOutput.lowerPartitionVal_lt`, `algMerge_lowerPartitionVal_lt`,
  `algMerge_lowerPartitionVal_lt_of_finite`, `algMerge_lowerPartitionVal_lt_of_isCompact`,
  `IsAlgRefinementOutput.algMerge_card_and_lowerPartitionVal_lt`,
  `algMerge_algRefinement_card_and_lowerPartitionVal_lt`,
  `algMerge_algRefinement_card_and_lowerPartitionVal_lt_of_finite`,
  `algMerge_algRefinement_card_and_lowerPartitionVal_lt_of_isCompact`,
  `not_isLowerPartitionFeasible_merger_of_le_val`,
  `not_isLowerPartitionFeasible_algMerge_of_le_val`,
  `IsAlgRefinementOutput.not_isLowerPartitionFeasible_algMerge_of_le_val`,
  `not_isLowerPartitionFeasible_algMerge_algRefinement_of_le_val`.
- **Equal-value mergers, sufficient partitions, and witnesses**:
  `exists_merger_card_sub_lowerPartitionVal_eq`, `lowerPartitionVal_mergeFinsetParts_eq`,
  `exists_merger_card_sub_add_one_lowerPartitionVal_eq`, `exists_sufficient_partition_card_sub`,
  `exists_sufficient_partition_card_sub_add_one`, and `Fin 4` / `Fin 2 → ℝ` witnesses.

## Source correspondence

- `chapters/4-merging.tex`: `\label{sec:merge}`,
  `\label{def:merge}`, `\label{prop:merge-worse}`, `\label{prop:merge-bound}`,
  `\label{prop:refinement-bound}`, `\label{coro:lbsol-feasible-part}`,
  `\label{prop:merger-construction}`, `\label{thm:strict-increase-merge}`, `\label{prop:cycling}`,
  `\label{sec:suff-part-thro}`, `\label{prop:union-inter}`, `\label{cor:less-hard}`.
- `algorithms/refinement.tex`: `\label{alg:refinement}`.
- `algorithms/merge.tex`: `\label{alg:merge}`.

-/

@[expose] public section

open scoped Finset
open ChanceConstrained

namespace Papers.arxiv_2312_13180

namespace ChanceConstrained

/-! ### 1. Multi-block mergers (`mergeFinsetParts`) and merger relaxation -/

section CombinatorialMerge
variable {S X : Type*} [DecidableEq S] {A : Finset S}

theorem supIndep_insert_biUnion_sdiff (Q : Finpartition A) {ℬ : Finset (Finset S)}
    (hsub : ℬ ⊆ Q.parts) : (insert (ℬ.biUnion id) (Q.parts \ ℬ)).SupIndep id := by
  refine (Q.supIndep.subset Finset.sdiff_subset).insert ?_
  rw [Finset.sup_eq_biUnion, id_eq]; refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
  obtain ⟨B, hB, hsB⟩ := Finset.mem_biUnion.mp hs₁; obtain ⟨C, hC, hsC⟩ := Finset.mem_biUnion.mp hs₂
  obtain ⟨hCQ, hCnot⟩ := Finset.mem_sdiff.mp hC
  exact Finset.disjoint_left.mp (Q.disjoint (hsub hB) hCQ fun hBC ↦ hCnot (hBC ▸ hB)) hsB hsC

theorem sup_insert_biUnion_sdiff (Q : Finpartition A) {ℬ : Finset (Finset S)}
    (hsub : ℬ ⊆ Q.parts) : (insert (ℬ.biUnion id) (Q.parts \ ℬ)).sup id = A := by
  rw [Finset.sup_insert, id_eq, ← Finset.sup_eq_biUnion, ← Finset.sup_union,
    Finset.union_sdiff_of_subset hsub, Q.sup_parts]

theorem bot_notMem_insert_biUnion_sdiff (Q : Finpartition A) {ℬ : Finset (Finset S)}
    (hsub : ℬ ⊆ Q.parts) (hne : ℬ.Nonempty) : ⊥ ∉ insert (ℬ.biUnion id) (Q.parts \ ℬ) := by
  rw [Finset.bot_eq_empty, Finset.mem_insert, not_or]
  obtain ⟨B, hB⟩ := hne; obtain ⟨s, hs⟩ := Q.nonempty_of_mem_parts (hsub hB)
  exact ⟨(Finset.ne_empty_of_mem (Finset.mem_biUnion.mpr ⟨B, hB, hs⟩)).symm,
    fun h ↦ Q.bot_notMem (Finset.sdiff_subset h)⟩

/-- Coarsened partition obtained from `Q` by merging `ℬ ⊆ Q.parts` into `ℬ.biUnion id`. -/
def mergeFinsetParts (Q : Finpartition A) {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts)
    (hne : ℬ.Nonempty) : Finpartition A :=
  ⟨insert (ℬ.biUnion id) (Q.parts \ ℬ), supIndep_insert_biUnion_sdiff Q hsub,
    sup_insert_biUnion_sdiff Q hsub, bot_notMem_insert_biUnion_sdiff Q hsub hne⟩

theorem mergeFinsetParts_def (Q : Finpartition A) {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts)
    (hne : ℬ.Nonempty) : mergeFinsetParts Q hsub hne =
      ⟨insert (ℬ.biUnion id) (Q.parts \ ℬ), supIndep_insert_biUnion_sdiff Q hsub,
        sup_insert_biUnion_sdiff Q hsub, bot_notMem_insert_biUnion_sdiff Q hsub hne⟩ := rfl

@[simp, grind =]
theorem parts_mergeFinsetParts (Q : Finpartition A) {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts)
    (hne : ℬ.Nonempty) :
    (mergeFinsetParts Q hsub hne).parts = insert (ℬ.biUnion id) (Q.parts \ ℬ) := rfl

private lemma biUnion_notMem_sdiff_parts (Q : Finpartition A) {ℬ : Finset (Finset S)}
    (hsub : ℬ ⊆ Q.parts) (hne : ℬ.Nonempty) : ℬ.biUnion id ∉ Q.parts \ ℬ := fun hmem ↦ by
  obtain ⟨hQ, hnot⟩ := Finset.mem_sdiff.mp hmem
  obtain ⟨B, hB⟩ := hne; obtain ⟨s, hs⟩ := Q.nonempty_of_mem_parts (hsub hB)
  exact hnot (Q.eq_of_mem_parts (hsub hB) hQ hs (Finset.mem_biUnion.mpr ⟨B, hB, hs⟩) ▸ hB)

/-- Merging a nonempty family `ℬ ⊆ Q.parts` produces a coarsening (merger) of `Q`. -/
theorem le_mergeFinsetParts (Q : Finpartition A) {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts)
    (hne : ℬ.Nonempty) : Q ≤ mergeFinsetParts Q hsub hne := fun B hB ↦ by
  rw [parts_mergeFinsetParts]; by_cases hBℬ : B ∈ ℬ
  · exact ⟨ℬ.biUnion id, Finset.mem_insert_self _ _, Finset.subset_biUnion_of_mem id hBℬ⟩
  · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hB, hBℬ⟩), le_rfl⟩

/-- Merging `ℬ ⊆ Q.parts` satisfies `#(mergeFinsetParts Q hsub hne).parts + #ℬ = #Q.parts + 1`. -/
theorem card_parts_mergeFinsetParts (Q : Finpartition A) {ℬ : Finset (Finset S)}
    (hsub : ℬ ⊆ Q.parts) (hne : ℬ.Nonempty) :
    #(mergeFinsetParts Q hsub hne).parts + #ℬ = #Q.parts + 1 := by
  rw [parts_mergeFinsetParts, Finset.card_insert_of_notMem (biUnion_notMem_sdiff_parts Q hsub hne)]
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub; omega

private lemma mem_partFeasibleSet_biUnion_iff {Xs : S → Set X} {ℬ : Finset (Finset S)} {x : X} :
    x ∈ partFeasibleSet Xs (ℬ.biUnion id) ↔ ∀ B ∈ ℬ, x ∈ partFeasibleSet Xs B := by
  simp only [mem_partFeasibleSet_iff, Finset.mem_biUnion, id_eq]
  exact ⟨fun h B hB s hs ↦ h s ⟨B, hB, hs⟩, fun h s ⟨B, hB, hs⟩ ↦ h B hB s hs⟩

/-- Merging `ℬ ⊆ feasibleParts Xs Q x` satisfies `#(feasibleParts ... M x) + #ℬ = #(...) + 1`. -/
theorem card_feasibleParts_mergeFinsetParts_of_subset {Xs : S → Set X} (Q : Finpartition A)
    {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts) (hne : ℬ.Nonempty) {x : X}
    (hfeas : ℬ ⊆ feasibleParts Xs Q x) :
    #(feasibleParts Xs (mergeFinsetParts Q hsub hne) x) + #ℬ = #(feasibleParts Xs Q x) + 1 := by
  have hx_u : x ∈ partFeasibleSet Xs (ℬ.biUnion id) :=
    mem_partFeasibleSet_biUnion_iff.mpr fun B hB ↦ (mem_feasibleParts_iff.mp (hfeas hB)).2
  have heq : feasibleParts Xs (mergeFinsetParts Q hsub hne) x =
      insert (ℬ.biUnion id) (feasibleParts Xs Q x \ ℬ) := by
    ext C; simp only [mem_feasibleParts_iff, parts_mergeFinsetParts, Finset.mem_insert,
      Finset.mem_sdiff]
    exact ⟨by rintro ⟨rfl | ⟨hCQ, hCn⟩, hxC⟩; exacts [Or.inl rfl, Or.inr ⟨⟨hCQ, hxC⟩, hCn⟩],
      by rintro (rfl | ⟨⟨hCQ, hxC⟩, hCn⟩); exacts [⟨Or.inl rfl, hx_u⟩, ⟨Or.inr ⟨hCQ, hCn⟩, hxC⟩]⟩
  have hnotMem : ℬ.biUnion id ∉ feasibleParts Xs Q x \ ℬ := fun h ↦
    biUnion_notMem_sdiff_parts Q hsub hne
      (Finset.sdiff_subset_sdiff (fun _ hC ↦ (mem_feasibleParts_iff.mp hC).1) le_rfl h)
  rw [heq, Finset.card_insert_of_notMem hnotMem]
  have hsdiff := Finset.card_sdiff_add_card_eq_card hfeas; omega

private lemma feasibleParts_mergeFinsetParts_of_exists_notMem {Xs : S → Set X} (Q : Finpartition A)
    {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ Q.parts) (hne : ℬ.Nonempty) {x : X}
    (hinf : ∃ B ∈ ℬ, x ∉ partFeasibleSet Xs B) :
    feasibleParts Xs (mergeFinsetParts Q hsub hne) x = feasibleParts Xs Q x \ ℬ := by
  have hx_not : x ∉ partFeasibleSet Xs (ℬ.biUnion id) := fun h ↦
    let ⟨B, hB, hxB⟩ := hinf; hxB (mem_partFeasibleSet_biUnion_iff.mp h B hB)
  ext C; simp only [mem_feasibleParts_iff, parts_mergeFinsetParts, Finset.mem_insert,
    Finset.mem_sdiff]
  exact ⟨by rintro ⟨rfl | ⟨hCQ, hCn⟩, hxC⟩; exacts [(hx_not hxC).elim, ⟨⟨hCQ, hxC⟩, hCn⟩],
    fun ⟨⟨hCQ, hxC⟩, hCn⟩ ↦ ⟨Or.inr ⟨hCQ, hCn⟩, hxC⟩⟩
end CombinatorialMerge

/-- Multi-block merging never increases `lowerPartitionVal` when `p ≥ 0` and bounded below. -/
theorem lowerPartitionVal_mergeFinsetParts_le {S X : Type*} [Fintype S] [DecidableEq S]
    {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} {ℬ : Finset (Finset S)} (hsub : ℬ ⊆ P.parts)
    (hne : ℬ.Nonempty) (hp : ∀ s, 0 ≤ p s)
    (hbdd : BddBelow
      (f '' {x | IsLowerPartitionFeasible Xset Xs p τ (mergeFinsetParts P hsub hne) x})) :
    lowerPartitionVal Xset f Xs p τ (mergeFinsetParts P hsub hne) ≤
      lowerPartitionVal Xset f Xs p τ P :=
  lowerPartitionVal_anti (le_mergeFinsetParts P hsub hne) hp hbdd

/-! ### 2. Merger and refinement lower-bound inequalities -/

private lemma card_le_card_of_forall_exists_subset {S : Type*} [DecidableEq S] {A : Finset S}
    (P M : Finpartition A) {F G : Finset (Finset S)} (hFM : F ⊆ M.parts) (hGP : G ⊆ P.parts)
    (hex : ∀ K ∈ F, ∃ C ∈ G, C ⊆ K) : #F ≤ #G := by
  classical
  refine Finset.card_le_card_of_injOn (fun K ↦ if hK : K ∈ F then (hex K hK).choose else ∅)
    (fun K hK ↦ by
      have hk : K ∈ F := hK; simp only [hk, ↓reduceDIte]; exact (hex K hk).choose_spec.1)
    fun K₁ h₁ K₂ h₂ heq ↦ ?_
  have hk₁ : K₁ ∈ F := h₁; have hk₂ : K₂ ∈ F := h₂; simp only [hk₁, hk₂, ↓reduceDIte] at heq
  obtain ⟨s, hs⟩ := P.nonempty_of_mem_parts (hGP (hex K₁ hk₁).choose_spec.1)
  exact M.eq_of_mem_parts (hFM hk₁) (hFM hk₂) ((hex K₁ hk₁).choose_spec.2 hs)
    ((hex K₂ hk₂).choose_spec.2 (heq ▸ hs))

/-- Given `P, R, M` with `R ≤ M`, either `x` satisfies some `C ∈ newParts P R`, or
`#(feasibleParts Xs M x) ≤ #(feasibleParts Xs P x)`. -/
theorem exists_mem_newParts_or_card_feasibleParts_le {S X : Type*} [DecidableEq S] {A : Finset S}
    {Xs : S → Set X} (P : Finpartition A) {R M : Finpartition A} (hRM : R ≤ M) (x : X) :
    (∃ C ∈ newParts P R, x ∈ partFeasibleSet Xs C) ∨
      #(feasibleParts Xs M x) ≤ #(feasibleParts Xs P x) := by
  by_cases hex : ∃ C ∈ newParts P R, x ∈ partFeasibleSet Xs C
  · exact Or.inl hex
  · push Not at hex
    refine Or.inr (card_le_card_of_forall_exists_subset P M
      (fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1) (fun _ hC ↦ (mem_feasibleParts_iff.mp hC).1)
      fun B hBMf ↦ ?_)
    obtain ⟨hBM, hxB⟩ := mem_feasibleParts_iff.mp hBMf
    obtain ⟨C, hCf⟩ := subparts_nonempty_of_le hRM hBM
    obtain ⟨hCR, hCB⟩ := Finset.mem_filter.mp hCf
    have hxC : x ∈ partFeasibleSet Xs C := partFeasibleSet_anti hCB hxB
    exact ⟨C, mem_feasibleParts_iff.mpr ⟨by
      by_contra hnotP; exact hex C (mem_newParts_iff.mpr ⟨hCR, hnotP⟩) hxC, hxC⟩, hCB⟩

section UniformBounds
variable {S X : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Xset : Set X} {f : X → ℝ}
  {Xs : S → Set X} {τ : ℝ} {P R M : Finpartition (Finset.univ : Finset S)} {x : X}

/-- Under equiprobable weights, `0 ≤ τ`, `R ≤ M`, and `#P.parts ≤ #M.parts`, any `x` feasible on
`M` either satisfies some `C ∈ newParts P R` or is lower-partition feasible on `P`. -/
theorem exists_mem_newParts_or_isLowerPartitionFeasible (hτ : 0 ≤ τ) (hRM : R ≤ M)
    (hcard : #P.parts ≤ #M.parts)
    (hxM : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x) :
    (∃ C ∈ newParts P R, x ∈ partFeasibleSet Xs C) ∨
      IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x :=
  (exists_mem_newParts_or_card_feasibleParts_le P hRM x).imp_right fun _ ↦
    let ⟨hxX, _⟩ := (isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mp hxM
    (isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mpr ⟨hxX, by omega⟩

/-- **Refinement-based merger lower bound** across `R ≤ M` with `#P.parts ≤ #M.parts`. -/
theorem min_lowerPartitionVal_inf_newParts_refinement_le (hτ : 0 ≤ τ) (hRM : R ≤ M)
    (hcard : #P.parts ≤ #M.parts)
    (hbddP : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x}))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C))) :
    min (lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P)
        ((newParts P R).inf (subsetMinCost Xset f Xs)) ≤
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M :=
  le_lowerPartitionVal fun _ hyM ↦
    (exists_mem_newParts_or_isLowerPartitionFeasible hτ hRM hcard hyM).elim
      (fun ⟨C, hC, hyC⟩ ↦ min_le_of_right_le ((Finset.inf_le hC).trans
        (subsetMinCost_le_of_mem (hbddR C hC) (isLowerPartitionFeasible_iff.mp hyM).1 hyC)))
      (fun hyP ↦ min_le_of_left_le (lowerPartitionVal_le_of_feasible hbddP hyP))

/-- **Direct merger lower bound** when `#P.parts ≤ #M.parts`. -/
theorem min_lowerPartitionVal_inf_newParts_merger_le (hτ : 0 ≤ τ) (hcard : #P.parts ≤ #M.parts)
    (hbddP : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x}))
    (hbddM : ∀ B ∈ newParts P M, BddBelow (f '' (Xset ∩ partFeasibleSet Xs B))) :
    min (lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P)
        ((newParts P M).inf (subsetMinCost Xset f Xs)) ≤
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M :=
  min_lowerPartitionVal_inf_newParts_refinement_le hτ le_rfl hcard hbddP hbddM
end UniformBounds

/-! ### 3. Strict lower-bound improvement on mergers under unique optimality -/

private lemma isClosed_partFeasibleSet {S X : Type*} [TopologicalSpace X] {Xs : S → Set X}
    (hXs : ∀ s, IsClosed (Xs s)) (B : Finset S) : IsClosed (partFeasibleSet Xs B) := by
  have heq : partFeasibleSet Xs B = ⋂ s ∈ B, Xs s := by
    ext x; simp only [mem_partFeasibleSet_iff, Set.mem_iInter]
  rw [heq]; exact isClosed_biInter fun s _ ↦ hXs s

private lemma bddBelow_partFeasibleSet_of_isCompact {S X : Type*} [TopologicalSpace X]
    {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} (hXset : IsCompact Xset)
    (hXs : ∀ s, IsClosed (Xs s)) (hf : LowerSemicontinuousOn f Xset) (B : Finset S) :
    BddBelow (f '' (Xset ∩ partFeasibleSet Xs B)) := by
  by_cases hne : (Xset ∩ partFeasibleSet Xs B).Nonempty
  · obtain ⟨y, -, hy_min⟩ := (hf.mono Set.inter_subset_left).exists_isMinOn hne
      (hXset.inter_right (isClosed_partFeasibleSet hXs B))
    exact ⟨f y, by rintro _ ⟨z, hz, rfl⟩; exact hy_min hz⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]; exact bddBelow_empty

private lemma lowerPartitionVal_eq_top_of_forall_not_feasible {S X : Type*} [Fintype S]
    [DecidableEq S] {Xset : Set X} (f : X → ℝ) {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {M : Finpartition (Finset.univ : Finset S)}
    (hinfeas : ∀ y, ¬ IsLowerPartitionFeasible Xset Xs p τ M y) :
    lowerPartitionVal Xset f Xs p τ M = ⊤ :=
  top_unique (le_lowerPartitionVal fun y hy ↦ (hinfeas y hy).elim)

section StrictImprovement
variable {S X : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Xset : Set X} {f : X → ℝ}
  {Xs : S → Set X} {τ : ℝ} {P M : Finpartition (Finset.univ : Finset S)} {x : X}

/-- **Strict lower-bound improvement on a merger** under unique optimality on `P` and attainment or
infeasibility on `M`. -/
theorem lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hnotM : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x)
    (hcard : #P.parts ≤ #M.parts)
    (hbound : (lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          (newParts P M).inf (subsetMinCost Xset f Xs) ∧
        ∀ B ∈ newParts P M, BddBelow (f '' (Xset ∩ partFeasibleSet Xs B))) ∨
      ∃ R, R ≤ M ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          (newParts P R).inf (subsetMinCost Xset f Xs) ∧
        ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ M y) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M := by
  have hvalP := (isUniqueLowerPartitionOptimal_iff.mp hx).1.lowerPartitionVal_eq_coe
  rcases hatt with hinfeas | ⟨y, hyM_opt⟩
  · rw [hvalP, lowerPartitionVal_eq_top_of_forall_not_feasible f hinfeas]
    exact WithTop.coe_lt_top (f x)
  · rw [hyM_opt.lowerPartitionVal_eq_coe]; obtain ⟨hyM, -⟩ := isLowerPartitionOptimal_iff.mp hyM_opt
    obtain ⟨R, hRM, hlt, hbddR⟩ : ∃ R, R ≤ M ∧
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
          (newParts P R).inf (subsetMinCost Xset f Xs) ∧
        ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)) :=
      hbound.elim (fun ⟨h1, h2⟩ ↦ ⟨M, le_rfl, h1, h2⟩) id
    rcases exists_mem_newParts_or_isLowerPartitionFeasible hτ hRM hcard hyM with ⟨C, hC, hyC⟩ | hyP
    · exact hlt.trans_le ((Finset.inf_le hC).trans
        (subsetMinCost_le_of_mem (hbddR C hC) (isLowerPartitionFeasible_iff.mp hyM).1 hyC))
    · rw [hvalP]; exact WithTop.coe_lt_coe.mpr
        (hx.lt_of_isLowerPartitionFeasible_of_ne hyP fun heq ↦ hnotM (heq ▸ hyM))

/-- Finite-domain specialization of `lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger`. -/
theorem lowerPartitionVal_lt_merger_of_finite (hfin : Xset.Finite) (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hnotM : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x)
    (hcard : #P.parts ≤ #M.parts)
    (hbound : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        (newParts P M).inf (subsetMinCost Xset f Xs) ∨
      ∃ R, R ≤ M ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        (newParts P R).inf (subsetMinCost Xset f Xs)) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M := by
  have hbdd : ∀ B : Finset S, BddBelow (f '' (Xset ∩ partFeasibleSet Xs B)) :=
    fun _ ↦ ((hfin.subset Set.inter_subset_left).image f).bddBelow
  exact lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger hτ hx hnotM hcard
    (hbound.imp (fun hlt ↦ ⟨hlt, fun B _ ↦ hbdd B⟩)
      fun ⟨R, hRM, hlt⟩ ↦ ⟨R, hRM, hlt, fun C _ ↦ hbdd C⟩)
    (exists_isLowerPartitionOptimal_or_infeasible_of_finite hfin f Xs _ τ M)

/-- Compact/closed/lower-semicontinuous specialization of
`lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger`. -/
theorem lowerPartitionVal_lt_merger_of_isCompact [TopologicalSpace X] (hXset : IsCompact Xset)
    (hXs : ∀ s, IsClosed (Xs s)) (hf : LowerSemicontinuousOn f Xset) (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hnotM : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x)
    (hcard : #P.parts ≤ #M.parts)
    (hbound : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        (newParts P M).inf (subsetMinCost Xset f Xs) ∨
      ∃ R, R ≤ M ∧ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        (newParts P R).inf (subsetMinCost Xset f Xs)) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M := by
  have hbdd := bddBelow_partFeasibleSet_of_isCompact hXset hXs hf
  exact lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger hτ hx hnotM hcard
    (hbound.imp (fun hlt ↦ ⟨hlt, fun B _ ↦ hbdd B⟩)
      fun ⟨R, hRM, hlt⟩ ↦ ⟨R, hRM, hlt, fun C _ ↦ hbdd C⟩)
    (exists_isLowerPartitionOptimal_or_infeasible_of_compact hXset hf hXs
      uniformScenarioWeight_nonneg τ M)
end StrictImprovement

/-! ### 4. Maximal-size merger construction (`algMerge`), strict improvement, and non-cycling -/

section AlgMergeDefinition
variable {S X : Type*} [Fintype S] [DecidableEq S]

/-- Output specification for a maximal-size excluding merger `M` of `R` relative to `P` and `x`. -/
def IsAlgMergeOutput (Xs : S → Set X) (τ : ℝ) (P R M : Finpartition (Finset.univ : Finset S))
    (x : X) : Prop :=
  R ≤ M ∧ #M.parts = #P.parts ∧
    #(feasibleParts Xs M x) + refinementExtraSize Xs τ P x = #(feasibleParts Xs P x)

theorem isAlgMergeOutput_def {Xs : S → Set X} {τ : ℝ}
    {P R M : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsAlgMergeOutput Xs τ P R M x ↔ R ≤ M ∧ #M.parts = #P.parts ∧
      #(feasibleParts Xs M x) + refinementExtraSize Xs τ P x = #(feasibleParts Xs P x) := Iff.rfl

@[simp, grind =]
theorem isAlgMergeOutput_iff {Xs : S → Set X} {τ : ℝ}
    {P R M : Finpartition (Finset.univ : Finset S)} {x : X} :
    IsAlgMergeOutput Xs τ P R M x ↔ R ≤ M ∧ #M.parts = #P.parts ∧
      #(feasibleParts Xs M x) + refinementExtraSize Xs τ P x = #(feasibleParts Xs P x) := Iff.rfl

/-- Maximal-size merger operator merging `refinementExtraSize Xs τ P x` satisfied blocks of `R`
with one violated block when `#P.parts = ⌊τ * Fintype.card S⌋₊ + 1`, or merging
`refinementExtraSize Xs τ P x + 1` satisfied blocks when `⌊τ * Fintype.card S⌋₊ + 2 ≤ #P.parts`. -/
noncomputable def algMerge (Xs : S → Set X) (τ : ℝ)
    (P R : Finpartition (Finset.univ : Finset S)) (x : X) : Finpartition (Finset.univ : Finset S) :=
  if #P.parts = ⌊τ * Fintype.card S⌋₊ + 1 then
    if h1 : refinementExtraSize Xs τ P x ≤ #(feasibleParts Xs R x) ∧
        (infeasibleParts Xs R x).Nonempty then
      mergeFinsetParts R (Finset.insert_subset (mem_infeasibleParts_iff.mp h1.2.choose_spec).1
        ((Finset.exists_subset_card_eq h1.1).choose_spec.1.trans
          fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1)) (Finset.insert_nonempty _ _)
    else R
  else if h2 : ⌊τ * Fintype.card S⌋₊ + 2 ≤ #P.parts ∧
      refinementExtraSize Xs τ P x + 1 ≤ #(feasibleParts Xs R x) then
    mergeFinsetParts R
      ((Finset.exists_subset_card_eq h2.2).choose_spec.1.trans
        fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1)
      (Finset.card_pos.mp (by rw [(Finset.exists_subset_card_eq h2.2).choose_spec.2]; omega))
  else R

theorem algMerge_def (Xs : S → Set X) (τ : ℝ)
    (P R : Finpartition (Finset.univ : Finset S)) (x : X) :
    algMerge Xs τ P R x =
      if #P.parts = ⌊τ * Fintype.card S⌋₊ + 1 then
        if h1 : refinementExtraSize Xs τ P x ≤ #(feasibleParts Xs R x) ∧
            (infeasibleParts Xs R x).Nonempty then
          mergeFinsetParts R (Finset.insert_subset (mem_infeasibleParts_iff.mp h1.2.choose_spec).1
            ((Finset.exists_subset_card_eq h1.1).choose_spec.1.trans
              fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1)) (Finset.insert_nonempty _ _)
        else R
      else if h2 : ⌊τ * Fintype.card S⌋₊ + 2 ≤ #P.parts ∧
          refinementExtraSize Xs τ P x + 1 ≤ #(feasibleParts Xs R x) then
        mergeFinsetParts R
          ((Finset.exists_subset_card_eq h2.2).choose_spec.1.trans
            fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1)
          (Finset.card_pos.mp (by rw [(Finset.exists_subset_card_eq h2.2).choose_spec.2]; omega))
      else R := rfl

/-- `algMerge Xs τ P R x` is unconditionally a merger (coarsening) of `R`. -/
theorem le_algMerge (Xs : S → Set X) (τ : ℝ) (P R : Finpartition (Finset.univ : Finset S))
    (x : X) : R ≤ algMerge Xs τ P R x := by
  rw [algMerge_def]; split_ifs <;> first | exact le_mergeFinsetParts R _ _ | exact le_rfl

private lemma isAlgMergeOutput_algMerge_of_card_eq {Xs : S → Set X} {τ : ℝ}
    {P R : Finpartition (Finset.univ : Finset S)} {x : X}
    (hinfP : #(infeasibleParts Xs P x) ≤ ⌊τ * Fintype.card S⌋₊)
    (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hfeasR : #(feasibleParts Xs R x) = #(feasibleParts Xs P x)) :
    IsAlgMergeOutput Xs τ P R (algMerge Xs τ P R x) x := by
  have htotP := card_feasibleParts_add_card_infeasibleParts Xs P x
  have htotR := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hμ_eq : #(infeasibleParts Xs P x) + refinementExtraSize Xs τ P x =
      ⌊τ * Fintype.card S⌋₊ + 1 := by rw [refinementExtraSize_apply]; omega
  by_cases hcase : #P.parts = ⌊τ * Fintype.card S⌋₊ + 1
  · have h1 : refinementExtraSize Xs τ P x ≤ #(feasibleParts Xs R x) ∧
        (infeasibleParts Xs R x).Nonempty := ⟨by omega, Finset.card_pos.mp (by omega)⟩
    rw [algMerge_def, ite_eq_left hcase, dite_eq_left h1, isAlgMergeOutput_iff]
    have hB₀ : h1.2.choose ∈ infeasibleParts Xs R x := h1.2.choose_spec
    have hℬ₁ := (Finset.exists_subset_card_eq h1.1).choose_spec
    have hsub₁ := Finset.insert_subset (mem_infeasibleParts_iff.mp hB₀).1
      (hℬ₁.1.trans fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1)
    have hne₁ := Finset.insert_nonempty h1.2.choose (Finset.exists_subset_card_eq h1.1).choose
    have hB₀_nf : h1.2.choose ∉ feasibleParts Xs R x :=
      Finset.disjoint_right.mp (disjoint_feasibleParts_infeasibleParts Xs R x) hB₀
    have hcard_ins : #(insert h1.2.choose (Finset.exists_subset_card_eq h1.1).choose) =
        refinementExtraSize Xs τ P x + 1 := by
      rw [Finset.card_insert_of_notMem fun hm ↦ hB₀_nf (hℬ₁.1 hm), hℬ₁.2]
    have hcardM := card_parts_mergeFinsetParts R hsub₁ hne₁
    have hfeasM : feasibleParts Xs (mergeFinsetParts R hsub₁ hne₁) x =
        feasibleParts Xs R x \ (Finset.exists_subset_card_eq h1.1).choose := by
      rw [feasibleParts_mergeFinsetParts_of_exists_notMem R hsub₁ hne₁
        ⟨h1.2.choose, Finset.mem_insert_self _ _, (mem_infeasibleParts_iff.mp hB₀).2⟩]
      ext C; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      exact ⟨fun ⟨hC, _, hC2⟩ ↦ ⟨hC, hC2⟩,
        fun ⟨hC, hC2⟩ ↦ ⟨hC, fun hCB₀ ↦ hB₀_nf (hCB₀ ▸ hC), hC2⟩⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card hℬ₁.1
    exact ⟨le_mergeFinsetParts R hsub₁ hne₁, by omega, by rw [hfeasM]; omega⟩
  · have h2 : ⌊τ * Fintype.card S⌋₊ + 2 ≤ #P.parts ∧
        refinementExtraSize Xs τ P x + 1 ≤ #(feasibleParts Xs R x) := ⟨by omega, by omega⟩
    rw [algMerge_def, ite_eq_right hcase, dite_eq_left h2, isAlgMergeOutput_iff]
    have hℬ₂ := (Finset.exists_subset_card_eq h2.2).choose_spec
    have hsub₂ := hℬ₂.1.trans fun _ hB ↦ (mem_feasibleParts_iff.mp hB).1
    have hne₂ := Finset.card_pos.mp (by rw [hℬ₂.2]; omega)
    have hcardM := card_parts_mergeFinsetParts R hsub₂ hne₂
    have hfeasM := card_feasibleParts_mergeFinsetParts_of_subset R hsub₂ hne₂ hℬ₂.1
    exact ⟨le_mergeFinsetParts R hsub₂ hne₂, by omega, by omega⟩
end AlgMergeDefinition

section UniformAlgMerge
variable {S X : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Xset : Set X} {f : X → ℝ}
  {Xs : S → Set X} {τ : ℝ} {P R M : Finpartition (Finset.univ : Finset S)} {x y : X}

/-- Any `IsAlgMergeOutput` merger excludes `x` when `0 ≤ τ` and `x` is feasible on `P`. -/
theorem IsAlgMergeOutput.not_isLowerPartitionFeasible (hτ : 0 ≤ τ)
    (hM : IsAlgMergeOutput Xs τ P R M x)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x := fun hxM ↦ by
  obtain ⟨-, hcardM, hfeasM⟩ := isAlgMergeOutput_iff.mp hM
  have hadd := card_parts_add_refinementExtraSize hxP hτ
  have htotM := card_feasibleParts_add_card_infeasibleParts Xs M x
  have hinfM := ((isLowerPartitionFeasible_uniform_iff hτ).mp hxM).2; omega

/-- For `R ≤ P` of size `#P.parts + refinementExtraSize Xs τ P x`, `x` is infeasible on `R` iff
`#(feasibleParts Xs R x) = #(feasibleParts Xs P x)`. -/
theorem not_isLowerPartitionFeasible_iff_card_feasibleParts_eq (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x ↔
      #(feasibleParts Xs R x) = #(feasibleParts Xs P x) := by
  have hxX : x ∈ Xset := (isLowerPartitionFeasible_iff.mp hxP).1
  rw [isLowerPartitionFeasible_uniform_iff hτ, not_and, not_le]
  have htotR := card_feasibleParts_add_card_infeasibleParts Xs R x
  have hadd := card_parts_add_refinementExtraSize hxP hτ
  have hle := card_feasibleParts_le_of_le (Xs := Xs) hRP x
  exact ⟨fun h ↦ by have hgt := h hxX; omega, fun heq _ ↦ by omega⟩

/-- `algMerge` satisfies `IsAlgMergeOutput` on minimal-size excluding refinements. -/
theorem isAlgMergeOutput_algMerge (hτ : 0 ≤ τ) (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x) :
    IsAlgMergeOutput Xs τ P R (algMerge Xs τ P R x) x :=
  isAlgMergeOutput_algMerge_of_card_eq ((isLowerPartitionFeasible_uniform_iff hτ).mp hxP).2 hgt
    hcardR ((not_isLowerPartitionFeasible_iff_card_feasibleParts_eq hτ hxP hRP hcardR).mp hnotR)

/-- **Existence of a minimal-size excluding merger** of size `#P.parts`. -/
theorem exists_merger_card_eq_not_feasible (hτ : 0 ≤ τ) (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x) :
    ∃ M : Finpartition (Finset.univ : Finset S), R ≤ M ∧ #M.parts = #P.parts ∧
      ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M x :=
  let hM := isAlgMergeOutput_algMerge hτ hgt hxP hRP hcardR hnotR
  ⟨algMerge Xs τ P R x, (isAlgMergeOutput_iff.mp hM).1, (isAlgMergeOutput_iff.mp hM).2.1,
    hM.not_isLowerPartitionFeasible hτ hxP⟩

/-- **Strict lower-bound increase for `IsAlgMergeOutput` mergers**. -/
theorem IsAlgMergeOutput.lowerPartitionVal_lt (hτ : 0 ≤ τ)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hM : IsAlgMergeOutput Xs τ P R M x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ M y) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M := by
  have hxP := (isLowerPartitionOptimal_iff.mp (isUniqueLowerPartitionOptimal_iff.mp hx).1).1
  obtain ⟨hRM, hcardM, -⟩ := isAlgMergeOutput_iff.mp hM
  exact lowerPartitionVal_lt_of_unique_optimal_not_feasible_merger hτ hx
    (hM.not_isLowerPartitionFeasible hτ hxP) hcardM.ge (Or.inr ⟨R, hRM, hlt, hbddR⟩) hatt

/-- **Strict lower-bound increase via `algMerge`**. -/
theorem algMerge_lowerPartitionVal_lt (hτ : 0 ≤ τ) (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P R x) y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P R x) y) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) :=
  (isAlgMergeOutput_algMerge hτ hgt
    (isLowerPartitionOptimal_iff.mp (isUniqueLowerPartitionOptimal_iff.mp hx).1).1 hRP hcardR
    hnotR).lowerPartitionVal_lt hτ hx hlt hbddR hatt

/-- Unconditional finite-domain specialization of `algMerge_lowerPartitionVal_lt`. -/
theorem algMerge_lowerPartitionVal_lt_of_finite (hfin : Xset.Finite) (hτ : 0 ≤ τ)
    (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs)) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) :=
  algMerge_lowerPartitionVal_lt hτ hgt hx hRP hcardR hnotR hlt
    (fun _ _ ↦ ((hfin.subset Set.inter_subset_left).image f).bddBelow)
    (exists_isLowerPartitionOptimal_or_infeasible_of_finite hfin f Xs _ τ _)

/-- Unconditional compact/closed/lower-semicontinuous specialization of
`algMerge_lowerPartitionVal_lt`. -/
theorem algMerge_lowerPartitionVal_lt_of_isCompact [TopologicalSpace X] (hXset : IsCompact Xset)
    (hXs : ∀ s, IsClosed (Xs s)) (hf : LowerSemicontinuousOn f Xset) (hτ : 0 ≤ τ)
    (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs)) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) :=
  algMerge_lowerPartitionVal_lt hτ hgt hx hRP hcardR hnotR hlt
    (fun C _ ↦ bddBelow_partFeasibleSet_of_isCompact hXset hXs hf C)
    (exists_isLowerPartitionOptimal_or_infeasible_of_compact hXset hf hXs
      uniformScenarioWeight_nonneg τ _)

/-- **Composed refinement-and-merger strict lower-bound increase (relational form)**: on nonempty
`S` with `0 ≤ τ` and `⌊τ * Fintype.card S⌋₊ < #P.parts`, if `x` is uniquely lower-partition optimal
on `P` under `uniformScenarioWeight S`, `IsAlgRefinementOutput Xs τ P x R` holds,
`lowerPartitionVal ... P < (newParts P R).inf (subsetMinCost Xset f Xs)` with `BddBelow` on each
block of `newParts P R`, and `algMerge Xs τ P R x` is either infeasible or attains an optimal
solution, then `#(algMerge Xs τ P R x).parts = #P.parts` and `lowerPartitionVal` strictly increases
from `P` to `algMerge Xs τ P R x`. -/
theorem IsAlgRefinementOutput.algMerge_card_and_lowerPartitionVal_lt (hτ : 0 ≤ τ)
    (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P R x) y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P R x) y) :
    #(algMerge Xs τ P R x).parts = #P.parts ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) := by
  have hxP := (isLowerPartitionOptimal_iff.mp (isUniqueLowerPartitionOptimal_iff.mp hx).1).1
  have hM := isAlgMergeOutput_algMerge hτ hgt hxP (isAlgRefinementOutput_iff.mp hR).1
    (isAlgRefinementOutput_iff.mp hR).2.1 (hR.not_isLowerPartitionFeasible hτ hxP)
  exact ⟨(isAlgMergeOutput_iff.mp hM).2.1, hM.lowerPartitionVal_lt hτ hx hlt hbddR hatt⟩

/-- **Composed `algRefinement` and `algMerge` strict lower-bound increase**: on nonempty `S` with
`0 ≤ τ` and `⌊τ * Fintype.card S⌋₊ < #P.parts`, if `x` is uniquely lower-partition optimal on `P`
and JCC-infeasible under `uniformScenarioWeight S`, `(newParts P (algRefinement Xs τ P x)).inf
(subsetMinCost Xset f Xs)` strictly exceeds `lowerPartitionVal ... P` with `BddBelow` on each new
block, and `algMerge Xs τ P (algRefinement Xs τ P x) x` is either infeasible or attains an optimal
solution, then `algMerge Xs τ P (algRefinement Xs τ P x) x` has `#P.parts` parts and strictly
larger `lowerPartitionVal` than `P`. -/
theorem algMerge_algRefinement_card_and_lowerPartitionVal_lt (hτ : 0 ≤ τ)
    (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P (algRefinement Xs τ P x)).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P (algRefinement Xs τ P x),
      BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hatt : (∀ y, ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P (algRefinement Xs τ P x) x) y) ∨
      ∃ y, IsLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P (algRefinement Xs τ P x) x) y) :
    #(algMerge Xs τ P (algRefinement Xs τ P x) x).parts = #P.parts ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ
          (algMerge Xs τ P (algRefinement Xs τ P x) x) :=
  (isAlgRefinementOutput_algRefinement hτ
    (isLowerPartitionOptimal_iff.mp (isUniqueLowerPartitionOptimal_iff.mp hx).1).1
    hxJCC).algMerge_card_and_lowerPartitionVal_lt hτ hgt hx hlt hbddR hatt

/-- Unconditional finite-domain (`Xset.Finite`) specialization of
`algMerge_algRefinement_card_and_lowerPartitionVal_lt`. -/
theorem algMerge_algRefinement_card_and_lowerPartitionVal_lt_of_finite (hfin : Xset.Finite)
    (hτ : 0 ≤ τ) (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P (algRefinement Xs τ P x)).inf (subsetMinCost Xset f Xs)) :
    #(algMerge Xs τ P (algRefinement Xs τ P x) x).parts = #P.parts ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ
          (algMerge Xs τ P (algRefinement Xs τ P x) x) :=
  algMerge_algRefinement_card_and_lowerPartitionVal_lt hτ hgt hx hxJCC hlt
    (fun _ _ ↦ ((hfin.subset Set.inter_subset_left).image f).bddBelow)
    (exists_isLowerPartitionOptimal_or_infeasible_of_finite hfin f Xs _ τ _)

/-- Unconditional compact/closed/lower-semicontinuous specialization of
`algMerge_algRefinement_card_and_lowerPartitionVal_lt` under `IsCompact Xset`, closed `Xs s`, and
`LowerSemicontinuousOn f Xset`. -/
theorem algMerge_algRefinement_card_and_lowerPartitionVal_lt_of_isCompact [TopologicalSpace X]
    (hXset : IsCompact Xset) (hXs : ∀ s, IsClosed (Xs s)) (hf : LowerSemicontinuousOn f Xset)
    (hτ : 0 ≤ τ) (hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts)
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P (algRefinement Xs τ P x)).inf (subsetMinCost Xset f Xs)) :
    #(algMerge Xs τ P (algRefinement Xs τ P x) x).parts = #P.parts ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ
          (algMerge Xs τ P (algRefinement Xs τ P x) x) :=
  algMerge_algRefinement_card_and_lowerPartitionVal_lt hτ hgt hx hxJCC hlt
    (fun C _ ↦ bddBelow_partFeasibleSet_of_isCompact hXset hXs hf C)
    (exists_isLowerPartitionOptimal_or_infeasible_of_compact hXset hf hXs
      uniformScenarioWeight_nonneg τ _)

/-- **Non-cycling across refinement and merger steps**. -/
theorem not_isLowerPartitionFeasible_merger_of_le_val (hτ : 0 ≤ τ) (hRM : R ≤ M)
    (hcard : #P.parts ≤ #M.parts)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hnotP : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P y)
    (hle : (f y : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ M y := fun hyM ↦ by
  rcases exists_mem_newParts_or_isLowerPartitionFeasible hτ hRM hcard hyM with ⟨C, hC, hyC⟩ | hyP
  · exact lt_irrefl _ ((hle.trans_lt hlt).trans_le ((Finset.inf_le hC).trans
      (subsetMinCost_le_of_mem (hbddR C hC) (isLowerPartitionFeasible_iff.mp hyM).1 hyC)))
  · exact hnotP hyP

/-- Non-cycling specialization to `algMerge Xs τ P R x`: on nonempty `S` with `0 ≤ τ`, if `x` is
equiprobable lower-partition feasible on `P`, `R ≤ P` has size
`#P.parts + refinementExtraSize Xs τ P x` and excludes `x`, `(newParts P R).inf (subsetMinCost ...)`
strictly exceeds `lowerPartitionVal ... P` with `BddBelow` on `newParts P R`, and `y` is infeasible
on `P` with `(f y : WithTop ℝ) ≤ lowerPartitionVal ... P`, then `y` is infeasible on
`algMerge Xs τ P R x`. -/
theorem not_isLowerPartitionFeasible_algMerge_of_le_val (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hRP : R ≤ P)
    (hcardR : #R.parts = #P.parts + refinementExtraSize Xs τ P x)
    (hnotR : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ R x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hnotP : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P y)
    (hle : (f y : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) y :=
  fun hyM ↦ by
    by_cases hgt : ⌊τ * Fintype.card S⌋₊ < #P.parts
    · have hM := isAlgMergeOutput_algMerge hτ hgt hxP hRP hcardR hnotR
      exact not_isLowerPartitionFeasible_merger_of_le_val hτ (isAlgMergeOutput_iff.mp hM).1
        (isAlgMergeOutput_iff.mp hM).2.1.ge hlt hbddR hnotP hle hyM
    · exact hnotP (isLowerPartitionFeasible_uniform_of_card_parts_le hτ (not_lt.mp hgt)
        (isLowerPartitionFeasible_iff.mp hyM).1)

/-- **Non-cycling of composed refinement and `algMerge` (relational form)**: on nonempty `S` with
`0 ≤ τ`, if `x` is equiprobable lower-partition feasible on `P`, `IsAlgRefinementOutput Xs τ P x R`
holds, `lowerPartitionVal ... P < (newParts P R).inf (subsetMinCost Xset f Xs)` with `BddBelow` on
each block of `newParts P R`, and `y` is infeasible on `P` with
`(f y : WithTop ℝ) ≤ lowerPartitionVal ... P`, then `y` remains infeasible on
`algMerge Xs τ P R x`. -/
theorem IsAlgRefinementOutput.not_isLowerPartitionFeasible_algMerge_of_le_val (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hR : IsAlgRefinementOutput Xs τ P x R)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P R).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P R, BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hnotP : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P y)
    (hle : (f y : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ (algMerge Xs τ P R x) y :=
  ChanceConstrained.not_isLowerPartitionFeasible_algMerge_of_le_val hτ hxP
    (isAlgRefinementOutput_iff.mp hR).1 (isAlgRefinementOutput_iff.mp hR).2.1
    (hR.not_isLowerPartitionFeasible hτ hxP) hlt hbddR hnotP hle

/-- **Non-cycling of composed `algRefinement` and `algMerge`**: on nonempty `S` with `0 ≤ τ`, if
`x` is equiprobable lower-partition feasible on `P` and JCC-infeasible,
`lowerPartitionVal ... P < (newParts P (algRefinement Xs τ P x)).inf (subsetMinCost Xset f Xs)` with
`BddBelow` on each new block, and `y` is infeasible on `P` with
`(f y : WithTop ℝ) ≤ lowerPartitionVal ... P`, then `y` remains infeasible on
`algMerge Xs τ P (algRefinement Xs τ P x) x`. -/
theorem not_isLowerPartitionFeasible_algMerge_algRefinement_of_le_val (hτ : 0 ≤ τ)
    (hxP : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x)
    (hxJCC : ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight S) τ x)
    (hlt : lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P <
      (newParts P (algRefinement Xs τ P x)).inf (subsetMinCost Xset f Xs))
    (hbddR : ∀ C ∈ newParts P (algRefinement Xs τ P x),
      BddBelow (f '' (Xset ∩ partFeasibleSet Xs C)))
    (hnotP : ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P y)
    (hle : (f y : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P) :
    ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ
        (algMerge Xs τ P (algRefinement Xs τ P x) x) y :=
  (isAlgRefinementOutput_algRefinement hτ hxP hxJCC).not_isLowerPartitionFeasible_algMerge_of_le_val
    hτ hxP hlt hbddR hnotP hle
end UniformAlgMerge

/-! ### 5. Equal-value mergers and completely sufficient partitions -/

section PairedMergerHelpers
variable {S : Type*} [DecidableEq S] {A : Finset S}

private lemma pairedUnion_injOn (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (hP₁ : P₁ ⊆ P.parts) (hP₂ : P₂ ⊆ P.parts) (hdisj : Disjoint P₁ P₂) (e : P₁ ≃ P₂) :
    Set.InjOn (fun B : P₁ ↦ B.1 ∪ (e B).1) P₁.attach := fun B _ B' _ heq ↦ by
  have heq' : B.1 ∪ (e B).1 = B'.1 ∪ (e B').1 := heq
  obtain ⟨s, hs⟩ := P.nonempty_of_mem_parts (hP₁ B.2)
  rcases Finset.mem_union.mp (heq' ▸ Finset.mem_union_left _ hs) with hsB' | hseB'
  · exact Subtype.ext (P.eq_of_mem_parts (hP₁ B.2) (hP₁ B'.2) hs hsB')
  · exact (Finset.disjoint_left.mp hdisj B.2
      (P.eq_of_mem_parts (hP₁ B.2) (hP₂ (e B').2) hs hseB' ▸ (e B').2)).elim

private lemma disjoint_pairedUnion_sdiff (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (hP₁ : P₁ ⊆ P.parts) (e : P₁ ≃ P₂) :
    Disjoint (P₁.attach.image fun B : P₁ ↦ B.1 ∪ (e B).1) (P.parts \ (P₁ ∪ P₂)) := by
  refine Finset.disjoint_left.mpr fun K hK hKsdiff ↦ ?_
  obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hK; obtain ⟨hKP, hKnot⟩ := Finset.mem_sdiff.mp hKsdiff
  obtain ⟨s, hs⟩ := P.nonempty_of_mem_parts (hP₁ B.2)
  exact hKnot (P.eq_of_mem_parts (hP₁ B.2) hKP hs (Finset.mem_union_left _ hs) ▸
    Finset.mem_union_left _ B.2)

private lemma supIndep_pairedUnion (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (hP₁ : P₁ ⊆ P.parts) (hP₂ : P₂ ⊆ P.parts) (hdisj : Disjoint P₁ P₂) (e : P₁ ≃ P₂) :
    ((P₁.attach.image fun B : P₁ ↦ B.1 ∪ (e B).1) ∪ (P.parts \ (P₁ ∪ P₂))).SupIndep id := by
  have hpair : ∀ B : P₁, ∀ C ∈ P.parts \ (P₁ ∪ P₂), Disjoint (B.1 ∪ (e B).1) C := fun B C hC ↦ by
    obtain ⟨hCP, hCn⟩ := Finset.mem_sdiff.mp hC
    exact Finset.disjoint_union_left.mpr
      ⟨P.disjoint (hP₁ B.2) hCP fun h ↦ hCn (h ▸ Finset.mem_union_left _ B.2),
        P.disjoint (hP₂ (e B).2) hCP fun h ↦ hCn (h ▸ Finset.mem_union_right _ (e B).2)⟩
  rw [Finset.supIndep_iff_pairwiseDisjoint]; intro K₁ hK₁ K₂ hK₂ hne; change Disjoint K₁ K₂
  rcases Finset.mem_union.mp hK₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hK₂ with h₂ | h₂
  · obtain ⟨B₁, -, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨B₂, -, rfl⟩ := Finset.mem_image.mp h₂
    have hneB : B₁ ≠ B₂ := fun h ↦ hne (congrArg (fun B : P₁ ↦ B.1 ∪ (e B).1) h)
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨P.disjoint (hP₁ B₁.2) (hP₁ B₂.2) (Subtype.coe_injective.ne hneB),
        P.disjoint (hP₁ B₁.2) (hP₂ (e B₂).2) fun h ↦
          Finset.disjoint_left.mp hdisj B₁.2 (h ▸ (e B₂).2)⟩,
      Finset.disjoint_union_right.mpr
        ⟨P.disjoint (hP₂ (e B₁).2) (hP₁ B₂.2) fun h ↦
          Finset.disjoint_right.mp hdisj (e B₁).2 (h ▸ B₂.2),
          P.disjoint (hP₂ (e B₁).2) (hP₂ (e B₂).2)
            (Subtype.coe_injective.ne (e.injective.ne hneB))⟩⟩
  · obtain ⟨B₁, -, rfl⟩ := Finset.mem_image.mp h₁; exact hpair B₁ K₂ h₂
  · obtain ⟨B₂, -, rfl⟩ := Finset.mem_image.mp h₂; exact (hpair B₂ K₁ h₁).symm
  · exact P.disjoint (Finset.sdiff_subset h₁) (Finset.sdiff_subset h₂) hne

private lemma exists_superset_pairedUnion (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (e : P₁ ≃ P₂) {C : Finset S} (hC : C ∈ P.parts) :
    ∃ K ∈ (P₁.attach.image fun B : P₁ ↦ B.1 ∪ (e B).1) ∪ (P.parts \ (P₁ ∪ P₂)), C ⊆ K := by
  by_cases hC₁ : C ∈ P₁
  · exact ⟨C ∪ (e ⟨C, hC₁⟩).1, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨C, hC₁⟩)), Finset.subset_union_left⟩
  · by_cases hC₂ : C ∈ P₂
    · let B := e.symm ⟨C, hC₂⟩
      have heB : (e B).1 = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hC₂⟩)
      exact ⟨B.1 ∪ (e B).1, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ B)),
        heB ▸ (Finset.subset_union_right : (e B).1 ⊆ B.1 ∪ (e B).1)⟩
    · exact ⟨C, Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hC, fun hu ↦ (Finset.mem_union.mp hu).elim hC₁ hC₂⟩), le_rfl⟩

private noncomputable def pairedMerger (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (hP₁ : P₁ ⊆ P.parts) (hP₂ : P₂ ⊆ P.parts) (hdisj : Disjoint P₁ P₂) (e : P₁ ≃ P₂) :
    Finpartition A where
  parts := (P₁.attach.image fun B : P₁ ↦ B.1 ∪ (e B).1) ∪ (P.parts \ (P₁ ∪ P₂))
  supIndep := supIndep_pairedUnion P hP₁ hP₂ hdisj e
  sup_parts := le_antisymm
    (Finset.sup_le fun _ hK ↦ (Finset.mem_union.mp hK).elim
      (fun himg ↦ let ⟨B, _, hBK⟩ := Finset.mem_image.mp himg
        hBK ▸ Finset.union_subset (P.le (hP₁ B.2)) (P.le (hP₂ (e B).2)))
      fun hsdiff ↦ P.le (Finset.sdiff_subset hsdiff))
    (P.sup_parts.symm.trans_le (Finset.sup_le fun _ hC ↦
      let ⟨_, hKM, hCK⟩ := exists_superset_pairedUnion P e hC
      hCK.trans (Finset.le_sup (f := id) hKM)))
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_union, not_or]
    refine ⟨fun himg ↦ ?_, fun h ↦ P.bot_notMem (Finset.sdiff_subset h)⟩
    obtain ⟨B, -, hBempty⟩ := Finset.mem_image.mp himg
    obtain ⟨s, hs⟩ := P.nonempty_of_mem_parts (hP₁ B.2)
    exact Finset.notMem_empty s (hBempty ▸ Finset.mem_union_left _ hs)

private lemma card_parts_pairedMerger (P : Finpartition A) {P₁ P₂ : Finset (Finset S)}
    (hP₁ : P₁ ⊆ P.parts) (hP₂ : P₂ ⊆ P.parts) {δ : ℕ} (hcard₁ : #P₁ = δ) (hcard₂ : #P₂ = δ)
    (hdisj : Disjoint P₁ P₂) (e : P₁ ≃ P₂) :
    #(pairedMerger P hP₁ hP₂ hdisj e).parts = #P.parts - δ ∧ 2 * δ ≤ #P.parts := by
  change #((P₁.attach.image fun B : P₁ ↦ B.1 ∪ (e B).1) ∪ (P.parts \ (P₁ ∪ P₂))) =
    #P.parts - δ ∧ _
  rw [Finset.card_union_of_disjoint (disjoint_pairedUnion_sdiff P hP₁ e),
    Finset.card_image_of_injOn (pairedUnion_injOn P hP₁ hP₂ hdisj e), Finset.card_attach]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hP₁ hP₂)
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂] at hsdiff; exact ⟨by omega, by omega⟩
end PairedMergerHelpers

section EqualValueTheorems
variable {S X : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Xset : Set X} {f : X → ℝ}
  {Xs : S → Set X} {τ : ℝ} {P : Finpartition (Finset.univ : Finset S)}
  {P₁ P₂ ℬ : Finset (Finset S)} {δ : ℕ}

omit [Nonempty S] in
private lemma bddBelow_feasible_of_bddBelow (hbdd : BddBelow (f '' Xset))
    (Q : Finpartition (Finset.univ : Finset S)) :
    BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ Q x}) :=
  hbdd.mono (Set.image_mono fun _ hx ↦ (isLowerPartitionFeasible_iff.mp hx).1)

/-- **Equal-value pairwise-union merger** over `deltaFeasibleRegion Xset f Xs τ P δ`. -/
theorem exists_merger_card_sub_lowerPartitionVal_eq (hτ : 0 ≤ τ) (hbdd : BddBelow (f '' Xset))
    (hP₁ : P₁ ⊆ P.parts) (hP₂ : P₂ ⊆ P.parts) (hcard₁ : #P₁ = δ) (hcard₂ : #P₂ = δ)
    (hdisj : Disjoint P₁ P₂)
    (hcov : deltaFeasibleRegion Xset f Xs τ P δ ⊆
      (⋂ B ∈ P₁, partFeasibleSet Xs B) ∪ (⋂ B ∈ P₂, partFeasibleSet Xs B)) :
    ∃ M : Finpartition (Finset.univ : Finset S), P ≤ M ∧ #M.parts = #P.parts - δ ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M =
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P := by
  have e : P₁ ≃ P₂ := Fintype.equivOfCardEq (by simp [hcard₁, hcard₂])
  let M := pairedMerger P hP₁ hP₂ hdisj e
  have hPM : P ≤ M := fun _ hC ↦ exists_superset_pairedUnion P e hC
  obtain ⟨hcardM_raw, h2δ⟩ := card_parts_pairedMerger P hP₁ hP₂ hcard₁ hcard₂ hdisj e
  have hcardM : #M.parts = #P.parts - δ := hcardM_raw
  refine ⟨M, hPM, hcardM, le_antisymm (lowerPartitionVal_anti hPM uniformScenarioWeight_nonneg
    (bddBelow_feasible_of_bddBelow hbdd M)) (le_lowerPartitionVal fun x hxM ↦ ?_)⟩
  rcases le_or_gt (lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P)
    (f x : WithTop ℝ) with hle | hlt
  · exact hle
  · obtain ⟨hxX, hMfeas⟩ := (isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mp hxM
    have hfeas_le := card_feasibleParts_le_of_le (Xs := Xs) hPM x
    have hx_union := hcov (mem_deltaFeasibleRegion_iff.mpr
      ⟨mem_objSublevelRegion_iff.mpr ⟨hxX, hlt.le⟩, by omega⟩)
    simp only [Set.mem_union, Set.mem_iInter] at hx_union
    have hbranch : ∀ (Q₀ : Finset (Finset S)) (hQ₀P : Q₀ ⊆ P.parts)
        (pick : P₁ → Finset S) (hpick : ∀ B : P₁, pick B ∈ P.parts ∧ pick B ∉ Q₀ ∧
          pick B ⊆ B.1 ∪ (e B).1) (hrem_n : ∀ K ∈ P.parts \ (P₁ ∪ P₂), K ∉ Q₀)
        (hxQ₀ : ∀ B ∈ Q₀, x ∈ partFeasibleSet Xs B),
        Q₀ ⊆ feasibleParts Xs P x ∧ ∀ K ∈ feasibleParts Xs M x,
          ∃ C ∈ feasibleParts Xs P x \ Q₀, C ⊆ K := fun Q₀ hQ₀P pick hpick hrem_n hxQ₀ ↦
      ⟨fun B hB ↦ mem_feasibleParts_iff.mpr ⟨hQ₀P hB, hxQ₀ B hB⟩, fun K hKf ↦ by
        obtain ⟨hKM, hxK⟩ := mem_feasibleParts_iff.mp hKf
        rcases Finset.mem_union.mp hKM with himg | hsdiff
        · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp himg
          exact ⟨pick B, Finset.mem_sdiff.mpr ⟨mem_feasibleParts_iff.mpr
            ⟨(hpick B).1, partFeasibleSet_anti (hpick B).2.2 hxK⟩, (hpick B).2.1⟩, (hpick B).2.2⟩
        · exact ⟨K, Finset.mem_sdiff.mpr ⟨mem_feasibleParts_iff.mpr
            ⟨Finset.sdiff_subset hsdiff, hxK⟩, hrem_n K hsdiff⟩, le_rfl⟩⟩
    obtain ⟨Q₀, hQ₀_card, hQ₀_sub, hexC⟩ : ∃ Q₀, #Q₀ = δ ∧ Q₀ ⊆ feasibleParts Xs P x ∧
        ∀ K ∈ feasibleParts Xs M x, ∃ C ∈ feasibleParts Xs P x \ Q₀, C ⊆ K := by
      rcases hx_union with hx₁ | hx₂
      · exact ⟨P₁, hcard₁, hbranch P₁ hP₁ (fun B ↦ (e B).1)
          (fun B ↦ ⟨hP₂ (e B).2, Finset.disjoint_right.mp hdisj (e B).2, Finset.subset_union_right⟩)
          (fun _ hK h₁ ↦ (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_left _ h₁)) hx₁⟩
      · exact ⟨P₂, hcard₂, hbranch P₂ hP₂ (fun B ↦ B.1)
          (fun B ↦ ⟨hP₁ B.2, Finset.disjoint_left.mp hdisj B.2, Finset.subset_union_left⟩)
          (fun _ hK h₂ ↦ (Finset.mem_sdiff.mp hK).2 (Finset.mem_union_right _ h₂)) hx₂⟩
    have hinj_le := card_le_card_of_forall_exists_subset P M
      (fun _ hK ↦ (mem_feasibleParts_iff.mp hK).1)
      (fun _ hC ↦ (mem_feasibleParts_iff.mp (Finset.mem_sdiff.mp hC).1).1) hexC
    have hsdiff := Finset.card_sdiff_add_card_eq_card hQ₀_sub
    exact lowerPartitionVal_le_of_feasible (bddBelow_feasible_of_bddBelow hbdd P)
      ((isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mpr ⟨hxX, by omega⟩)

/-- **Equal-value multi-block merger (`mergeFinsetParts`)** over `deltaFeasibleRegion`. -/
theorem lowerPartitionVal_mergeFinsetParts_eq (hτ : 0 ≤ τ) (hbdd : BddBelow (f '' Xset))
    (hℬ : ℬ ⊆ P.parts) (hne : ℬ.Nonempty) (hcard : #ℬ = δ)
    (hcov : deltaFeasibleRegion Xset f Xs τ P (δ - 1) ⊆ ⋂ B ∈ ℬ, partFeasibleSet Xs B) :
    lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ (mergeFinsetParts P hℬ hne) =
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P := by
  have hPM := le_mergeFinsetParts P hℬ hne
  have hcardM := card_parts_mergeFinsetParts P hℬ hne
  have hδ_pos : 1 ≤ δ := hcard ▸ Finset.card_pos.mpr hne
  have hle_parts : δ ≤ #P.parts := hcard ▸ Finset.card_le_card hℬ
  refine le_antisymm (lowerPartitionVal_mergeFinsetParts_le hℬ hne uniformScenarioWeight_nonneg
    (bddBelow_feasible_of_bddBelow hbdd _)) (le_lowerPartitionVal fun x hxM ↦ ?_)
  rcases le_or_gt (lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P)
    (f x : WithTop ℝ) with hle | hlt
  · exact hle
  · obtain ⟨hxX, hMfeas⟩ := (isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mp hxM
    have hfeas_le := card_feasibleParts_le_of_le (Xs := Xs) hPM x
    have hx_delta : x ∈ deltaFeasibleRegion Xset f Xs τ P (δ - 1) :=
      mem_deltaFeasibleRegion_iff.mpr ⟨mem_objSublevelRegion_iff.mpr ⟨hxX, hlt.le⟩, by omega⟩
    have hfeas_eq := card_feasibleParts_mergeFinsetParts_of_subset P hℬ hne fun B hB ↦
      mem_feasibleParts_iff.mpr ⟨hℬ hB, Set.mem_iInter₂.mp (hcov hx_delta) B hB⟩
    exact lowerPartitionVal_le_of_feasible (bddBelow_feasible_of_bddBelow hbdd P)
      ((isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ).mpr ⟨hxX, by omega⟩)

/-- **Existential equal-value multi-block merger** of size `#P.parts - δ + 1`. -/
theorem exists_merger_card_sub_add_one_lowerPartitionVal_eq (hτ : 0 ≤ τ)
    (hbdd : BddBelow (f '' Xset)) (hℬ : ℬ ⊆ P.parts) (hcard : #ℬ = δ) (hδ : 1 ≤ δ)
    (hcov : deltaFeasibleRegion Xset f Xs τ P (δ - 1) ⊆ ⋂ B ∈ ℬ, partFeasibleSet Xs B) :
    ∃ M : Finpartition (Finset.univ : Finset S), P ≤ M ∧ #M.parts = #P.parts - δ + 1 ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M =
        lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P := by
  have hne : ℬ.Nonempty := Finset.card_pos.mp (by omega)
  have hle_parts : δ ≤ #P.parts := hcard ▸ Finset.card_le_card hℬ
  have hcardM := card_parts_mergeFinsetParts P hℬ hne
  exact ⟨mergeFinsetParts P hℬ hne, le_mergeFinsetParts P hℬ hne, by omega,
    lowerPartitionVal_mergeFinsetParts_eq hτ hbdd hℬ hne hcard hcov⟩

/-- **Completely sufficient partition via pairwise-union merging at `⊥`**. -/
theorem exists_sufficient_partition_card_sub (hτ : 0 ≤ τ) (hbdd : BddBelow (f '' Xset))
    (hP₁ : P₁ ⊆ (⊥ : Finpartition (Finset.univ : Finset S)).parts)
    (hP₂ : P₂ ⊆ (⊥ : Finpartition (Finset.univ : Finset S)).parts)
    (hcard₁ : #P₁ = δ) (hcard₂ : #P₂ = δ) (hdisj : Disjoint P₁ P₂)
    (hcov : paperLiteralDeltaFeasibleRegion Xset f Xs τ ⊥ δ ⊆
      (⋂ B ∈ P₁, partFeasibleSet Xs B) ∪ (⋂ B ∈ P₂, partFeasibleSet Xs B)) :
    ∃ M : Finpartition (Finset.univ : Finset S), #M.parts = Fintype.card S - δ ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M =
        weightedJCCVal Xset f Xs (uniformScenarioWeight S) τ := by
  rw [paperLiteralDeltaFeasibleRegion_bot_eq_deltaFeasibleRegion] at hcov
  obtain ⟨M, -, hcardM, hval⟩ :=
    exists_merger_card_sub_lowerPartitionVal_eq hτ hbdd hP₁ hP₂ hcard₁ hcard₂ hdisj hcov
  rw [(Finpartition.card_bot _).trans Finset.card_univ] at hcardM
  exact ⟨M, hcardM, hval.trans (lowerPartitionVal_bot Xset f Xs sum_uniformScenarioWeight τ)⟩

/-- **Completely sufficient partition of size `Fintype.card S - δ + 1` at `⊥`**. -/
theorem exists_sufficient_partition_card_sub_add_one (hτ : 0 ≤ τ) (hbdd : BddBelow (f '' Xset))
    (hℬ : ℬ ⊆ (⊥ : Finpartition (Finset.univ : Finset S)).parts) (hcard : #ℬ = δ) (hδ : 1 ≤ δ)
    (hcov : paperLiteralDeltaFeasibleRegion Xset f Xs τ ⊥ (δ - 1) ⊆
      ⋂ B ∈ ℬ, partFeasibleSet Xs B) :
    ∃ M : Finpartition (Finset.univ : Finset S), #M.parts = Fintype.card S - δ + 1 ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ M =
        weightedJCCVal Xset f Xs (uniformScenarioWeight S) τ := by
  rw [paperLiteralDeltaFeasibleRegion_bot_eq_deltaFeasibleRegion] at hcov
  obtain ⟨M, -, hcardM, hval⟩ :=
    exists_merger_card_sub_add_one_lowerPartitionVal_eq hτ hbdd hℬ hcard hδ hcov
  rw [(Finpartition.card_bot _).trans Finset.card_univ] at hcardM
  exact ⟨M, hcardM, hval.trans (lowerPartitionVal_bot Xset f Xs sum_uniformScenarioWeight τ)⟩
end EqualValueTheorems

/-! ### 6. Non-vacuity and non-tautology witnesses on `Fin 4` and `Fin 2 → ℝ` -/

section Witnesses
private def mergeGrid : Set (Fin 2 → ℝ) := {0, 1, 4}
private def mergeObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1
private def mergeScen (s : Fin 4) : Set (Fin 2 → ℝ) := {x | (s.val + 1 : ℝ) ≤ x 0}
private def mergeInitPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ker fun s : Fin 4 ↦ decide (s = 0)
private def mergeRefPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ker fun s : Fin 4 ↦ if s = 0 then (0 : Fin 3) else if s = 3 then 2 else 1
private lemma finite_mergeGrid : mergeGrid.Finite := ((Set.finite_singleton _).insert _).insert _
private lemma parts_mergeInitPart : mergeInitPart.parts = {{0}, {1, 2, 3}} := by
  ext B; rw [mergeInitPart, Finpartition.mem_parts_ker_iff]; decide +revert
private lemma parts_mergeRefPart : mergeRefPart.parts = {{0}, {1, 2}, {3}} := by
  ext B; rw [mergeRefPart, Finpartition.mem_parts_ker_iff]; decide +revert
private lemma mergeRefPart_le_mergeInitPart : mergeRefPart ≤ mergeInitPart := fun B hB ↦ by
  rw [parts_mergeRefPart] at hB; rw [parts_mergeInitPart]
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact ⟨{0}, by decide, le_rfl⟩
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · exact ⟨{1, 2, 3}, by decide, by decide⟩
    · obtain rfl := Finset.mem_singleton.mp hB; exact ⟨{1, 2, 3}, by decide, by decide⟩
private lemma floor_nat_quarter_four : ⌊(1 / 4 : ℝ) * Fintype.card (Fin 4)⌋₊ = 1 := by
  have h : (1 / 4 : ℝ) * Fintype.card (Fin 4) = 1 := by norm_num [Fintype.card_fin]
  rw [h, Nat.floor_one]
private lemma card_parts_mergeInitPart : #mergeInitPart.parts = 2 := by
  rw [parts_mergeInitPart]; decide
private lemma gt_floor_mergeInitPart :
    ⌊(1 / 4 : ℝ) * Fintype.card (Fin 4)⌋₊ < #mergeInitPart.parts := by
  rw [floor_nat_quarter_four, card_parts_mergeInitPart]; omega

private lemma mem_infeasibleParts_of_lt {Q : Finpartition (Finset.univ : Finset (Fin 4))}
    (B : Finset (Fin 4)) (hBQ : B ∈ Q.parts) (s : Fin 4) (hs : s ∈ B) {x : Fin 2 → ℝ}
    (hlt : x 0 < (s.val + 1 : ℝ)) : B ∈ infeasibleParts mergeScen Q x :=
  mem_infeasibleParts_iff.mpr ⟨hBQ, fun hx ↦ not_le_of_gt hlt (mem_partFeasibleSet_iff.mp hx s hs)⟩

private lemma not_feasible_mergeInitPart_zero :
    ¬ IsLowerPartitionFeasible mergeGrid mergeScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      mergeInitPart 0 := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_quarter_four]; rintro ⟨_, hc⟩
  have h0 := mem_infeasibleParts_of_lt {0} (by rw [parts_mergeInitPart]; decide) 0
    (by decide) (x := 0) (by norm_num)
  have h123 := mem_infeasibleParts_of_lt {1, 2, 3} (by rw [parts_mergeInitPart]; decide) 3
    (by decide) (x := 0) (by norm_num)
  exact absurd (Finset.one_lt_card.mpr ⟨{0}, h0, {1, 2, 3}, h123, by decide⟩) (by omega)

private lemma card_infeasibleParts_mergeInitPart_one :
    #(infeasibleParts mergeScen mergeInitPart 1) = 1 := by
  have hfeas : feasibleParts mergeScen mergeInitPart 1 = {{0}} := by
    ext B; rw [mem_feasibleParts_iff, parts_mergeInitPart]; refine ⟨fun ⟨hB, hxB⟩ ↦ ?_, fun hB ↦ ?_⟩
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Finset.mem_singleton_self _
      · obtain rfl := Finset.mem_singleton.mp hB'
        have hx3 := mem_partFeasibleSet_iff.mp hxB 3 (by decide)
        dsimp [mergeScen] at hx3; norm_num at hx3
    · obtain rfl := Finset.mem_singleton.mp hB
      refine ⟨by decide, mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.mp hs; dsimp [mergeScen]; norm_num
  have htot := card_feasibleParts_add_card_infeasibleParts mergeScen mergeInitPart 1
  rw [hfeas, card_parts_mergeInitPart, Finset.card_singleton] at htot; omega

private lemma isLowerPartitionFeasible_mergeInitPart_one :
    IsLowerPartitionFeasible mergeGrid mergeScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      mergeInitPart 1 := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_quarter_four,
    card_infeasibleParts_mergeInitPart_one]
  exact ⟨Or.inr (Or.inl rfl), le_rfl⟩

private lemma isUniqueLowerPartitionOptimal_mergeInitPart :
    IsUniqueLowerPartitionOptimal mergeGrid mergeObj mergeScen (uniformScenarioWeight (Fin 4))
      (1 / 4) mergeInitPart 1 := by
  refine isUniqueLowerPartitionOptimal_iff.mpr
    ⟨isLowerPartitionOptimal_iff.mpr ⟨isLowerPartitionFeasible_mergeInitPart_one, fun y hy ↦ ?_⟩,
      fun y hy hfy ↦ ?_⟩
  · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl | rfl
    · exact (not_feasible_mergeInitPart_zero hy).elim
    · exact le_rfl
    · dsimp [mergeObj]; norm_num
  · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl | rfl
    · exact (not_feasible_mergeInitPart_zero hy).elim
    · rfl
    · dsimp [mergeObj] at hfy; norm_num at hfy

private lemma not_isLowerPartitionFeasible_mergeRefPart_one :
    ¬ IsLowerPartitionFeasible mergeGrid mergeScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      mergeRefPart 1 := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_quarter_four]; rintro ⟨_, hc⟩
  have h12 := mem_infeasibleParts_of_lt {1, 2} (by rw [parts_mergeRefPart]; decide) 2
    (by decide) (x := 1) (by norm_num)
  have h3 := mem_infeasibleParts_of_lt {3} (by rw [parts_mergeRefPart]; decide) 3
    (by decide) (x := 1) (by norm_num)
  exact absurd (Finset.one_lt_card.mpr ⟨{1, 2}, h12, {3}, h3, by decide⟩) (by omega)

private lemma refinementExtraSize_mergeInitPart_one :
    refinementExtraSize mergeScen (1 / 4) mergeInitPart 1 = 1 := by
  rw [refinementExtraSize_apply, floor_nat_quarter_four, card_infeasibleParts_mergeInitPart_one]

private lemma card_parts_mergeRefPart_eq : #mergeRefPart.parts =
    #mergeInitPart.parts + refinementExtraSize mergeScen (1 / 4) mergeInitPart 1 := by
  rw [parts_mergeRefPart, card_parts_mergeInitPart, refinementExtraSize_mergeInitPart_one]; decide

private lemma val_lt_inf_newParts_mergeRefPart :
    lowerPartitionVal mergeGrid mergeObj mergeScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      mergeInitPart <
      (newParts mergeInitPart mergeRefPart).inf (subsetMinCost mergeGrid mergeObj mergeScen) := by
  rw [(isUniqueLowerPartitionOptimal_iff.mp
    isUniqueLowerPartitionOptimal_mergeInitPart).1.lowerPartitionVal_eq_coe]
  have hnew : newParts mergeInitPart mergeRefPart = {{1, 2}, {3}} := by
    ext B; rw [mem_newParts_iff, parts_mergeRefPart, parts_mergeInitPart]; decide +revert
  rw [hnew]; refine lt_of_lt_of_le (b := ((8 : ℝ) : WithTop ℝ))
    (WithTop.coe_lt_coe.mpr (by dsimp [mergeObj]; norm_num))
    (Finset.le_inf fun B hB ↦ le_subsetMinCost fun x hxX hxB ↦ WithTop.coe_le_coe.mpr ?_)
  have hx23 : (2 : ℝ) ≤ x 0 := by
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · have h2 := mem_partFeasibleSet_iff.mp hxB 2 (by decide); dsimp [mergeScen] at h2; linarith
    · obtain rfl := Finset.mem_singleton.mp hB'
      have h3 := mem_partFeasibleSet_iff.mp hxB 3 (by decide); dsimp [mergeScen] at h3; linarith
  rcases hxX with rfl | rfl | rfl
  · norm_num at hx23
  · norm_num at hx23
  · dsimp [mergeObj]; norm_num

/-- Positive non-vacuity witness for `IsAlgMergeOutput` on `Fin 4` scenarios and `Fin 2 → ℝ`. -/
theorem exists_isAlgMergeOutput_fin_four :
    ∃ (Xs : Fin 4 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P R M : Finpartition (Finset.univ : Finset (Fin 4))) (x : Fin 2 → ℝ),
      IsAlgMergeOutput Xs τ P R M x :=
  ⟨mergeScen, 1 / 4, mergeInitPart, mergeRefPart,
    algMerge mergeScen (1 / 4) mergeInitPart mergeRefPart 1, 1,
    isAlgMergeOutput_algMerge (by norm_num) gt_floor_mergeInitPart
      isLowerPartitionFeasible_mergeInitPart_one mergeRefPart_le_mergeInitPart
      card_parts_mergeRefPart_eq not_isLowerPartitionFeasible_mergeRefPart_one⟩

/-- Negative non-tautology witness for `IsAlgMergeOutput` on `Fin 4` scenarios and `Fin 2 → ℝ`. -/
theorem exists_not_isAlgMergeOutput_fin_four :
    ∃ (Xs : Fin 4 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P R M : Finpartition (Finset.univ : Finset (Fin 4))) (x : Fin 2 → ℝ),
      R ≤ M ∧ #M.parts = #P.parts ∧ ¬ IsAlgMergeOutput Xs τ P R M x := by
  refine ⟨mergeScen, 1 / 4, mergeInitPart, mergeRefPart, mergeInitPart, 1,
    mergeRefPart_le_mergeInitPart, rfl, ?_⟩
  rw [isAlgMergeOutput_iff, refinementExtraSize_mergeInitPart_one]; rintro ⟨-, -, hcard⟩; omega

/-- Active witness on `Fin 4` and `Fin 2 → ℝ` for strict lower-bound improvement via `algMerge`. -/
theorem exists_algMerge_lowerPartitionVal_lt_fin_four :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P R : Finpartition (Finset.univ : Finset (Fin 4))) (x : Fin 2 → ℝ),
      #(algMerge Xs τ P R x).parts = #P.parts ∧
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ (algMerge Xs τ P R x) :=
  let hM := isAlgMergeOutput_algMerge (by norm_num) gt_floor_mergeInitPart
    isLowerPartitionFeasible_mergeInitPart_one mergeRefPart_le_mergeInitPart
    card_parts_mergeRefPart_eq not_isLowerPartitionFeasible_mergeRefPart_one
  ⟨mergeGrid, mergeObj, mergeScen, 1 / 4, mergeInitPart, mergeRefPart, 1,
    (isAlgMergeOutput_iff.mp hM).2.1,
    algMerge_lowerPartitionVal_lt_of_finite finite_mergeGrid (by norm_num) gt_floor_mergeInitPart
      isUniqueLowerPartitionOptimal_mergeInitPart mergeRefPart_le_mergeInitPart
      card_parts_mergeRefPart_eq not_isLowerPartitionFeasible_mergeRefPart_one
      val_lt_inf_newParts_mergeRefPart⟩

/-- Active witness on `Fin 4` and `Fin 2 → ℝ` for equal-value merging at `⊥`. -/
theorem exists_equal_val_merger_fin_four :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (M : Finpartition (Finset.univ : Finset (Fin 4))),
      #M.parts = 3 ∧
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ M =
          weightedJCCVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ := by
  let Xset : Set (Fin 2 → ℝ) := {x | 1 ≤ x 0 ∧ 0 ≤ x 1}
  let Xs' : Fin 4 → Set (Fin 2 → ℝ) := fun s ↦ if s = 3 then {x | 2 ≤ x 0} else {x | 1 ≤ x 0}
  let ℬ : Finset (Finset (Fin 4)) := {{0}, {1}}
  have hℬ : ℬ ⊆ (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts := fun B hB ↦ by
    rw [Finpartition.mem_bot_iff]
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact ⟨0, Finset.mem_univ 0, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hB'; exact ⟨1, Finset.mem_univ 1, rfl⟩
  have hbdd : BddBelow (mergeObj '' Xset) :=
    ⟨1, by rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩; dsimp [mergeObj]; linarith⟩
  have hcov : paperLiteralDeltaFeasibleRegion Xset mergeObj Xs' (1 / 4) ⊥ (2 - 1) ⊆
      ⋂ B ∈ ℬ, partFeasibleSet Xs' B := fun x hx ↦ by
    rw [paperLiteralDeltaFeasibleRegion_bot_eq_deltaFeasibleRegion] at hx
    have hx0 := (mem_objSublevelRegion_iff.mp (mem_deltaFeasibleRegion_iff.mp hx).1).1.1
    refine Set.mem_iInter₂.mpr fun B hB ↦ mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · obtain rfl := Finset.mem_singleton.mp hs
      simpa only [Xs', (by decide : (0 : Fin 4) ≠ 3), ↓reduceIte, Set.mem_ofPred_eq] using hx0
    · obtain rfl := Finset.mem_singleton.mp hB'; obtain rfl := Finset.mem_singleton.mp hs
      simpa only [Xs', (by decide : (1 : Fin 4) ≠ 3), ↓reduceIte, Set.mem_ofPred_eq] using hx0
  obtain ⟨M, hcardM, hval⟩ := exists_sufficient_partition_card_sub_add_one (by norm_num)
    hbdd hℬ (by decide) (by omega) hcov
  exact ⟨Xset, mergeObj, Xs', 1 / 4, M, by simpa [Fintype.card_fin] using hcardM, hval⟩
end Witnesses

end ChanceConstrained

end Papers.arxiv_2312_13180
