module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05998.AncestralLineage
public import Papers.arxiv_2309_05998.BlockMaxLaws
public import TauCeti.MeasureTheory.MeasurableSpace.List

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Ancestral Lineage Sampling for Bellman–Harris Trees

Formalization of Theorem 2.1 (`\label{th:1-general}`, `\eqref{fullformula}` in Section 2) and
its inductive proof (Section 4) of Jan Lukas
Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in continuous-time branching trees
under various sampling schemes* (`arXiv:2309.05998`, `II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.bhUnifMeasure`, `Papers.arxiv_2309_05998.bhUnifShift`,
  `Papers.arxiv_2309_05998.bhUnifPicked`, `Papers.arxiv_2309_05998.bhUnifMaxMarker`: marked
  tree measure `bhTreeMeasure ν μ` paired with i.i.d. `Unif[0, 1]` markers on `List ℕ`, shifts,
  argmax pick `V`, and maximal marker `S`.
- `Papers.arxiv_2309_05998.measure_bhUnifPicked_and_bhUnifMaxMarker_cond`: conditional
  uniformity of `bhUnifPicked` on `bhAliveFinset` and joint law with `bhUnifMaxMarker`.
- `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq`,
  `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq_of_offspringMean`: joint ancestral lineage
  law
  (`\label{th:1-general}`, `\eqref{fullformula}`).
- `Papers.arxiv_2309_05998.bhNodeEnum`, `Papers.arxiv_2309_05998.bhRootChildPop`,
  `Papers.arxiv_2309_05998.bhRootChildUnif`,
  `Papers.arxiv_2309_05998.map_blockMaxSup_bhRootChildUnif_restrict_eq`: root-step bridge to
  `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_restrict_eq_eq_withDensity`.

## Source correspondence

- `II.tex`: Section 2 (`\label{th:1-general}`, `II.tex:154-169`)
  and Section 4 (`\label{proof2}`, `II.tex:237-260`).

## Formalization Notes

- `II.tex:257` writes `\tau_j' ≥ T - t_1` instead of `\tau_j' > T - t_1`;
  `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq` uses the strict slice `bhRenewalSlice`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 1. Canonical marked Bellman–Harris space and conditional uniform sampling -/

section CanonicalSpace

/-- Canonical marked Bellman–Harris product measure pairing `ProbabilityTheory.bhTreeMeasure` with
independent `Unif[0, 1]` markers attached to every Ulam–Harris node `u : List ℕ`. -/
def bhUnifMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0) :
    Measure ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :=
  (bhTreeMeasure ν μ).prod (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhUnifMeasure`. -/
theorem bhUnifMeasure_def (ν : Measure ℕ) (μ : Measure ℝ≥0) :
    bhUnifMeasure ν μ =
      (bhTreeMeasure ν μ).prod (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1) := rfl

instance instIsProbabilityMeasureBhUnifMeasure (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (bhUnifMeasure ν μ) := by rw [bhUnifMeasure_def]; infer_instance

/-- Subtree shift on `(List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)` at an Ulam–Harris word `v`. -/
def bhUnifShift (v : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) := (bhShift v ω.1, fun u ↦ ω.2 (v ++ u))

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhUnifShift`. -/
theorem bhUnifShift_def (v : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhUnifShift v ω = (bhShift v ω.1, fun u ↦ ω.2 (v ++ u)) := rfl

@[simp, grind =] theorem bhUnifShift_fst (v : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    (bhUnifShift v ω).1 = bhShift v ω.1 := rfl
@[simp, grind =] theorem bhUnifShift_snd (v : List ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ))
    (u : List ℕ) : (bhUnifShift v ω).2 u = ω.2 (v ++ u) := rfl
@[simp, grind =] theorem bhUnifShift_nil (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhUnifShift [] ω = ω := by ext <;> simp [bhUnifShift_def]
@[simp, grind =] theorem bhUnifShift_append (v w : List ℕ)
    (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhUnifShift (v ++ w) ω = bhUnifShift w (bhUnifShift v ω) := by
  ext <;> simp [bhUnifShift_def, List.append_assoc]
@[fun_prop] theorem measurable_bhUnifShift (v : List ℕ) : Measurable (bhUnifShift v) :=
  (measurable_bhShift v).comp measurable_fst |>.prodMk
    (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (v ++ u)).comp measurable_snd)

/-- Subtree shift `Papers.arxiv_2309_05998.bhUnifShift v` preserves
`Papers.arxiv_2309_05998.bhUnifMeasure`. -/
theorem measurePreserving_bhUnifShift (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (v : List ℕ) :
    MeasurePreserving (bhUnifShift v) (bhUnifMeasure ν μ) (bhUnifMeasure ν μ) := by
  rw [bhUnifMeasure_def]
  exact (measurePreserving_bhShift_bhTreeMeasure ν μ v).prod
    ⟨measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ uniformMeasure 0 1)
        (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)⟩

@[simp, grind =] theorem bhUnifMeasure_map_bhUnifShift (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (v : List ℕ) :
    (bhUnifMeasure ν μ).map (bhUnifShift v) = bhUnifMeasure ν μ :=
  (measurePreserving_bhUnifShift ν μ v).map_eq

/-- The individual `V` alive at time `T` maximizing the uniform marker on `bhAliveFinset ω.1 T`,
breaking ties deterministically via `Papers.arxiv_2309_05998.finsetArgmax` (returning `[]` when
empty). -/
def bhUnifPicked (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) : List ℕ :=
  if h : (bhAliveFinset ω.1 T).Nonempty then finsetArgmax h ω.2 else []

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhUnifPicked`. -/
theorem bhUnifPicked_def (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhUnifPicked T ω =
      if h : (bhAliveFinset ω.1 T).Nonempty then finsetArgmax h ω.2 else [] := rfl

/-- The largest uniform marker `S` among individuals alive at time `T` on `bhAliveFinset ω.1 T`,
returning `0` when no individual is alive. -/
def bhUnifMaxMarker (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) : ℝ :=
  if h : (bhAliveFinset ω.1 T).Nonempty then (bhAliveFinset ω.1 T).sup' h ω.2 else 0

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhUnifMaxMarker`. -/
theorem bhUnifMaxMarker_def (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhUnifMaxMarker T ω =
      if h : (bhAliveFinset ω.1 T).Nonempty then (bhAliveFinset ω.1 T).sup' h ω.2 else 0 := rfl

private lemma bhAliveFinset_eq_empty_of_not_lt_top {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hinf : ¬ bhPopCount ω t < ⊤) : bhAliveFinset ω t = ∅ :=
  dite_eq_right (fun hf ↦ ((bhPopCount_lt_top_iff_finite ω t).mpr hf).not_ge (not_lt.mp hinf))

private lemma bhPopCount_lt_top_of_zero_lt_bhPopSize {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hpos : 0 < bhPopSize ω t) : bhPopCount ω t < ⊤ := by
  by_contra hnot
  have htop : bhPopCount ω t = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  rw [bhPopSize_def, htop, ENNReal.toReal_top, Nat.floor_zero] at hpos; exact hpos.false

private lemma bhAliveFinset_nonempty_of_pos {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hpos : 0 < bhPopSize ω t) : (bhAliveFinset ω t).Nonempty := by
  rw [← Finset.card_pos, card_bhAliveFinset_eq_bhPopSize
    (bhPopCount_lt_top_of_zero_lt_bhPopSize hpos)]
  exact hpos

/-- Whenever `0 < bhPopSize ω.1 T`, `bhUnifPicked T ω ∈ bhAliveFinset ω.1 T`. -/
theorem bhUnifPicked_mem_bhAliveFinset {T : ℝ≥0}
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hpos : 0 < bhPopSize ω.1 T) :
    bhUnifPicked T ω ∈ bhAliveFinset ω.1 T := by
  have hne := bhAliveFinset_nonempty_of_pos hpos
  rw [bhUnifPicked_def, dite_eq_left hne]; exact finsetArgmax_mem hne ω.2

/-- Whenever `0 < bhPopSize ω.1 T`, `bhUnifMaxMarker T ω = ω.2 (bhUnifPicked T ω)`. -/
theorem bhUnifMaxMarker_eq_apply_bhUnifPicked {T : ℝ≥0}
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hpos : 0 < bhPopSize ω.1 T) :
    bhUnifMaxMarker T ω = ω.2 (bhUnifPicked T ω) := by
  have hne := bhAliveFinset_nonempty_of_pos hpos
  rw [bhUnifMaxMarker_def, bhUnifPicked_def, dite_eq_left hne, dite_eq_left hne]
  exact (apply_finsetArgmax hne ω.2).symm

private lemma measurableSet_mem_bhAliveAtSet (u : List ℕ) (T : ℝ≥0) :
    MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω₁ T} := by
  rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | u ∈ bhAliveAtSet ω₁ T} =
      {ω₁ | ulamHarrisAlive (bhOffspring ω₁) u = true} ∩
        ({ω₁ | bhBirthTime ω₁ u ≤ T} ∩ {ω₁ | T < bhDeathTime ω₁ u}) from by
    ext ω₁; simp [mem_bhAliveAtSet_iff]]
  exact (((measurable_ulamHarrisAlive u).comp measurable_bhOffspring)
      (measurableSet_singleton true)).inter
    ((measurableSet_le (measurable_bhBirthTime u) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_bhDeathTime u)))

private lemma measurableSet_bhAliveFinset_eq (T : ℝ≥0) (s : Finset (List ℕ)) :
    MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | bhAliveFinset ω₁ T = s} := by
  let matchSet : Set (List ℕ → ℕ × ℝ≥0) := {ω₁ | bhPopCount ω₁ T < ⊤} ∩ ⋂ u : List ℕ,
    if u ∈ s then {ω₁ | u ∈ bhAliveAtSet ω₁ T} else {ω₁ | u ∈ bhAliveAtSet ω₁ T}ᶜ
  have hm_match : MeasurableSet matchSet :=
    (measurable_bhPopCount T measurableSet_Iio).inter (MeasurableSet.iInter fun u ↦ by
      split_ifs <;> [exact measurableSet_mem_bhAliveAtSet u T;
        exact (measurableSet_mem_bhAliveAtSet u T).compl])
  have hmatch_iff : ∀ ω₁, ω₁ ∈ matchSet ↔ bhPopCount ω₁ T < ⊤ ∧ bhAliveFinset ω₁ T = s := by
    intro ω₁; simp only [matchSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun ⟨hfin, hu⟩ ↦ ⟨hfin, Finset.ext fun u ↦ ?_⟩, fun ⟨hfin, heq⟩ ↦ ⟨hfin, fun u ↦ ?_⟩⟩
    · rw [mem_bhAliveFinset hfin]
      by_cases h : u ∈ s
      · exact iff_of_true (by have := hu u; rwa [ite_eq_left h] at this) h
      · exact iff_of_false (by have := hu u; rwa [ite_eq_right h] at this) h
    · by_cases h : u ∈ s
      · rw [ite_eq_left h]; exact (mem_bhAliveFinset hfin).mp (heq ▸ h)
      · rw [ite_eq_right h]; intro hm; exact h (heq ▸ (mem_bhAliveFinset hfin).mpr hm)
  by_cases hs : s = ∅
  · subst hs
    rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | bhAliveFinset ω₁ T = ∅} =
        {ω₁ | ¬ bhPopCount ω₁ T < ⊤} ∪ matchSet from by
      ext ω₁; rw [Set.mem_union, hmatch_iff]
      exact ⟨fun h ↦ by by_cases hf : bhPopCount ω₁ T < ⊤; exacts [Or.inr ⟨hf, h⟩, Or.inl hf],
        fun h ↦ h.elim bhAliveFinset_eq_empty_of_not_lt_top And.right⟩]
    exact (measurable_bhPopCount T measurableSet_Iio).compl.union hm_match
  · rw [show {ω₁ : List ℕ → ℕ × ℝ≥0 | bhAliveFinset ω₁ T = s} = matchSet from by
      ext ω₁; rw [hmatch_iff]
      exact ⟨fun h ↦ ⟨by by_contra hinf; exact hs (h.symm.trans
        (bhAliveFinset_eq_empty_of_not_lt_top hinf)), h⟩, And.right⟩]
    exact hm_match

/-- Preimages of singletons under `Papers.arxiv_2309_05998.bhUnifPicked T` are measurable. -/
theorem measurableSet_bhUnifPicked_eq (T : ℝ≥0) (u : List ℕ) :
    MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhUnifPicked T ω = u} := by
  classical
  rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhUnifPicked T ω = u} =
      ({ω | bhAliveFinset ω.1 T = ∅} ∩ {ω | ([] : List ℕ) = u}) ∪
        ⋃ s : {s : Finset (List ℕ) // s.Nonempty},
          ({ω | bhAliveFinset ω.1 T = s.1} ∩ {ω | finsetArgmax s.2 ω.2 = u}) from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Subtype.exists]
    refine ⟨fun hu ↦ ?_, ?_⟩
    · by_cases hne : (bhAliveFinset ω.1 T).Nonempty
      · exact Or.inr ⟨_, hne, rfl, by rwa [bhUnifPicked_def, dite_eq_left hne] at hu⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact Or.inl ⟨hne, by simpa [bhUnifPicked_def, hne] using hu⟩
    · rintro (⟨h0, hu⟩ | ⟨s, hs, rfl, hu⟩)
      · simp [bhUnifPicked_def, h0, hu]
      · simp [bhUnifPicked_def, dite_eq_left hs, hu]]
  exact ((measurable_fst (measurableSet_bhAliveFinset_eq T ∅)).inter
      (by by_cases h : ([] : List ℕ) = u <;> simp [h])).union
    (MeasurableSet.iUnion fun s ↦ (measurable_fst (measurableSet_bhAliveFinset_eq T s.1)).inter
      (measurable_snd (measurableSet_finsetArgmax_eq s.2 u)))

/-- Measurability of `Papers.arxiv_2309_05998.bhUnifPicked T`. -/
@[fun_prop] theorem measurable_bhUnifPicked (T : ℝ≥0) : Measurable (bhUnifPicked T) :=
  measurable_to_countable' (measurableSet_bhUnifPicked_eq T)

/-- Measurability of `Papers.arxiv_2309_05998.bhUnifMaxMarker T`. -/
@[fun_prop] theorem measurable_bhUnifMaxMarker (T : ℝ≥0) : Measurable (bhUnifMaxMarker T) := by
  intro B hB
  rw [show bhUnifMaxMarker T ⁻¹' B =
      ({ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhAliveFinset ω.1 T = ∅} ∩ {ω | (0 : ℝ) ∈ B}) ∪
        ⋃ s : {s : Finset (List ℕ) // s.Nonempty},
          ({ω | bhAliveFinset ω.1 T = s.1} ∩ {ω | s.1.sup' s.2 ω.2 ∈ B}) from by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · by_cases hne : (bhAliveFinset ω.1 T).Nonempty
      · exact Or.inr ⟨_, hne, rfl, by rwa [bhUnifMaxMarker_def, dite_eq_left hne] at hmem⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact Or.inl ⟨hne, by simpa [bhUnifMaxMarker_def, hne] using hmem⟩
    · rintro (⟨h0, hmem⟩ | ⟨s, hs, rfl, hmem⟩)
      · simp [bhUnifMaxMarker_def, h0, hmem]
      · simp [bhUnifMaxMarker_def, dite_eq_left hs, hmem]]
  refine ((measurable_fst (measurableSet_bhAliveFinset_eq T ∅)).inter
      (by by_cases h : (0 : ℝ) ∈ B <;> simp [h])).union
    (MeasurableSet.iUnion fun s ↦ (measurable_fst (measurableSet_bhAliveFinset_eq T s.1)).inter ?_)
  have hsup : Measurable fun ω₂ : List ℕ → ℝ ↦ s.1.sup' s.2 ω₂ := by
    rw [show (fun ω₂ : List ℕ → ℝ ↦ s.1.sup' s.2 ω₂) = s.1.sup' s.2 fun a ω₂ ↦ ω₂ a from
      funext fun ω₂ ↦ by simp [Finset.sup'_apply]]
    exact Finset.measurable_sup' s.2 fun a _ ↦ measurable_pi_apply a
  exact measurable_snd (hsup hB)

private lemma measurable_comp_bhUnifPicked {β : Type*} [MeasurableSpace β] (T : ℝ≥0)
    (f : (List ℕ → ℕ × ℝ≥0) → List ℕ → β) (hf : ∀ u : List ℕ, Measurable fun ω₁ ↦ f ω₁ u) :
    Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ f ω.1 (bhUnifPicked T ω) := by
  intro S hS
  rw [show (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ f ω.1 (bhUnifPicked T ω)) ⁻¹' S =
      ⋃ u : List ℕ, {ω | bhUnifPicked T ω = u} ∩ {ω | f ω.1 u ∈ S} from by ext ω; simp]
  exact MeasurableSet.iUnion fun u ↦ (measurableSet_bhUnifPicked_eq T u).inter
    (measurable_fst ((hf u) hS))

@[fun_prop] theorem measurable_bhLineageTimesLen_bhUnifPicked (j : ℕ) (T : ℝ≥0) :
    Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
      bhLineageTimesLen j ω.1 (bhUnifPicked T ω) :=
  measurable_comp_bhUnifPicked T (fun ω₁ u ↦ bhLineageTimesLen j ω₁ u)
    (measurable_bhLineageTimesLen j)

@[fun_prop] theorem measurable_bhLineageOffspringLen_bhUnifPicked (j : ℕ) (T : ℝ≥0) :
    Measurable fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦
      bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) :=
  measurable_comp_bhUnifPicked T (fun ω₁ u ↦ bhLineageOffspringLen j ω₁ u)
    (measurable_bhLineageOffspringLen j)

private lemma measure_sup'_bhAliveFinset_mem {ω₁ : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hpos : 0 < bhPopSize ω₁ T) (hfin : bhPopCount ω₁ T < ⊤) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)
        {ω₂ | (bhAliveFinset ω₁ T).sup' (bhAliveFinset_nonempty_of_pos hpos) ω₂ ∈ B} =
      ∫⁻ s in B ∩ Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((bhPopSize ω₁ T : ℝ) * s ^ (bhPopSize ω₁ T - 1)) := by
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  let e : Fin (bhPopSize ω₁ T) ≃ bhAliveFinset ω₁ T :=
    (Finset.equivFinOfCardEq (card_bhAliveFinset_eq_bhPopSize hfin)).symm
  let V : Fin (bhPopSize ω₁ T) → (List ℕ → ℝ) → ℝ := fun i ω₂ ↦ ω₂ (e i).1
  have hV_ind : iIndepFun V P₂ :=
    (iIndepFun_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1)).precomp
      (Subtype.val_injective.comp e.injective)
  have hV_law : ∀ i, HasLaw (V i) (uniformMeasure 0 1) P₂ := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1) (e i).1).hasLaw
  have hsup_eq : ∀ ω₂ : List ℕ → ℝ,
      (bhAliveFinset ω₁ T).sup' (bhAliveFinset_nonempty_of_pos hpos) ω₂ =
        finMaxReal hpos (fun i ↦ V i ω₂) := fun ω₂ ↦ by
    rw [finMaxReal_def]
    refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦ ?_)
      (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' ω₂ (e i).2)
    simpa [V] using Finset.le_sup' (fun j ↦ V j ω₂) (Finset.mem_univ (e.symm ⟨u, hu⟩))
  have hmV : Measurable (fun ω₂ : List ℕ → ℝ ↦ finMaxReal hpos (fun i ↦ V i ω₂)) :=
    (measurable_finMaxReal hpos).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i).1)
  have hval := congrArg (fun m : Measure ℝ ↦ m B) (map_finMaxReal_uniformMeasure hpos hV_ind hV_law)
  rw [Measure.map_apply hmV hB, withDensity_apply _ hB,
    setLIntegral_indicator measurableSet_Ioc, Set.inter_comm (Ioc (0 : ℝ) 1) B] at hval
  rwa [show (fun ω₂ : List ℕ → ℝ ↦ finMaxReal hpos (fun i ↦ V i ω₂)) ⁻¹' B =
      {ω₂ | (bhAliveFinset ω₁ T).sup' (bhAliveFinset_nonempty_of_pos hpos) ω₂ ∈ B} from by
    ext ω₂; simp [hsup_eq]] at hval

/-- Conditional uniformity on `bhAliveFinset ω₁ T`: for fixed `ω₁` with `0 < bhPopSize ω₁ T`,
`bhPopCount ω₁ T < ⊤`, and `u ∈ bhAliveFinset ω₁ T`, the conditional probability that
`bhUnifPicked T (ω₁, ω₂) = u` and `bhUnifMaxMarker T (ω₁, ω₂) ∈ B` equals
`∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1))`. -/
theorem measure_bhUnifPicked_and_bhUnifMaxMarker_cond {ω₁ : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hpos : 0 < bhPopSize ω₁ T) (hfin : bhPopCount ω₁ T < ⊤) {u : List ℕ}
    (hu : u ∈ bhAliveFinset ω₁ T) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)
        {ω₂ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
      ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1)) := by
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  have hne : (bhAliveFinset ω₁ T).Nonempty := ⟨u, hu⟩
  have harg := measure_finsetArgmax_eq_and_sup'_mem hne
    (iIndepFun_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1))
    (fun a ↦ (measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1) a).hasLaw)
    hu hB
  rw [show {ω₂ : List ℕ → ℝ | finsetArgmax hne ω₂ = u ∧ (bhAliveFinset ω₁ T).sup' hne ω₂ ∈ B} =
        {ω₂ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} from by
      ext ω₂; simp [bhUnifPicked_def, bhUnifMaxMarker_def, dite_eq_left hne],
    show {ω₂ : List ℕ → ℝ | (bhAliveFinset ω₁ T).sup' hne ω₂ ∈ B} =
      {ω₂ | (bhAliveFinset ω₁ T).sup' (bhAliveFinset_nonempty_of_pos hpos) ω₂ ∈ B} from rfl,
    measure_sup'_bhAliveFinset_mem hpos hfin hB, card_bhAliveFinset_eq_bhPopSize hfin] at harg
  let ℓ := bhPopSize ω₁ T
  have hmul : (fun s : ℝ ↦ ENNReal.ofReal ((ℓ : ℝ) * s ^ (ℓ - 1))) =
      fun s ↦ (ℓ : ℝ≥0∞) * ENNReal.ofReal (s ^ (ℓ - 1)) := funext fun s ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg ℓ), ENNReal.ofReal_natCast]
  rw [harg, hmul, lintegral_const_mul _ (by fun_prop), ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top ℓ), one_mul]

private lemma measure_bhUnifMaxMarker_cond {ω₁ : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hpos : 0 < bhPopSize ω₁ T) (hfin : bhPopCount ω₁ T < ⊤) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)
        {ω₂ | bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
      ∫⁻ s in B ∩ Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((bhPopSize ω₁ T : ℝ) * s ^ (bhPopSize ω₁ T - 1)) := by
  have hne := bhAliveFinset_nonempty_of_pos hpos
  rw [show {ω₂ : List ℕ → ℝ | bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
      {ω₂ | (bhAliveFinset ω₁ T).sup' hne ω₂ ∈ B} from by
    ext ω₂; simp [bhUnifMaxMarker_def, dite_eq_left hne]]
  exact measure_sup'_bhAliveFinset_mem hpos hfin hB

end CanonicalSpace

/-! ### 2. Main ancestral lineage theorem and root-step block-maximum bridge -/

section MainTheorem

/-- Joint measurability of `(t, s) ↦ bhPGF ν μ t s`. -/
@[fun_prop]
theorem measurable_uncurry_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ≥0 × ℝ ↦ bhPGF ν μ p.1 p.2) := by
  have hstr : StronglyMeasurable
      (Function.uncurry fun (p : ℝ≥0 × ℝ) (ω : List ℕ → ℕ × ℝ≥0) ↦ p.2 ^ bhPopSize ω p.1) :=
    (Measurable.pow (measurable_snd.comp measurable_fst)
      (measurable_uncurry_bhPopSize.comp (measurable_snd.prodMk
        (measurable_fst.comp measurable_fst)))).stronglyMeasurable
  rw [show (fun p : ℝ≥0 × ℝ ↦ bhPGF ν μ p.1 p.2) =
      fun p ↦ ∫ ω, p.2 ^ bhPopSize ω p.1 ∂bhTreeMeasure ν μ from
    funext fun p ↦ by rw [bhPGF_def, pgf_def]]
  exact (hstr.integral_prod_right (ν := bhTreeMeasure ν μ)).measurable

private lemma measurableSet_lineageEvent (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) (ℓ : Fin j → ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
      0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
        bhUnifMaxMarker T ω ∈ B} :=
  (measurable_fst ((measurable_bhPopSize T) measurableSet_Ioi)).inter
    ((((TauCeti.measurable_list_length.comp (measurable_bhUnifPicked T))
        (measurableSet_singleton j))).inter
      (((measurable_bhLineageTimesLen_bhUnifPicked j T) hA).inter
        (((measurable_bhLineageOffspringLen_bhUnifPicked j T) (measurableSet_singleton ℓ)).inter
          ((measurable_bhUnifMaxMarker T) hB))))

private lemma measurable_prod_bhPGF_renewal (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ) (ℓ : Fin j → ℕ) :
    Measurable fun p : (ℕ → ℝ≥0) × ℝ ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1)) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hm_t : Measurable fun p : (ℕ → ℝ≥0) × ℝ ↦ T - bhRenewalVec j p.1 i :=
    measurable_const.sub ((measurable_pi_apply i).comp ((measurable_bhRenewalVec j).comp
      measurable_fst))
  exact (((measurable_uncurry_bhPGF ν μ).comp (hm_t.prodMk measurable_snd)).pow_const
    (ℓ i - 1)).ennreal_ofReal

private lemma lintegral_lineageSection_eq_tsum (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)}
    (ℓ : Fin j → ℕ) {B : Set ℝ} (hB : MeasurableSet B) {ω₁ : List ℕ → ℕ × ℝ≥0}
    (hpop : bhPopCount ω₁ T < ⊤) :
    (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)
        (Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
          bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
          bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
          bhUnifMaxMarker T ω ∈ B}) =
      ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ∑' u : List ℕ,
        @ite ℝ≥0∞ (u.length = j ∧ u ∈ bhAliveAtSet ω₁ T ∧
            bhLineageTimesLen j ω₁ u ∈ A ∧ bhLineageOffspringLen j ω₁ u = ℓ)
          (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1))) 0 := by
  classical
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  let condU (u : List ℕ) : Prop := u.length = j ∧ u ∈ bhAliveAtSet ω₁ T ∧
    bhLineageTimesLen j ω₁ u ∈ A ∧ bhLineageOffspringLen j ω₁ u = ℓ
  have hm_u : ∀ u : List ℕ, Measurable fun s : ℝ ↦ @ite ℝ≥0∞ (condU u)
      (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1))) 0 := fun u ↦ by
    by_cases hu : condU u <;> simp only [hu, ↓reduceIte] <;> [fun_prop; exact measurable_const]
  rw [lintegral_tsum fun u ↦ (hm_u u).aemeasurable, tsum_congr fun u ↦ show (∫⁻ s in B ∩ Ioc 0 1,
      @ite ℝ≥0∞ (condU u) (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1)))
        0) = @ite ℝ≥0∞ (condU u) (Classical.propDecidable _) (∫⁻ s in B ∩ Ioc (0 : ℝ) 1,
        ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1))) 0 from by
    by_cases hu : condU u <;> simp only [hu, ↓reduceIte, lintegral_zero]]
  by_cases hpos : 0 < bhPopSize ω₁ T
  · let S_u : Finset (List ℕ) := (bhAliveFinset ω₁ T).filter fun u ↦
      u.length = j ∧ bhLineageTimesLen j ω₁ u ∈ A ∧ bhLineageOffspringLen j ω₁ u = ℓ
    have hpre : Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
          bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
          bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧ bhUnifMaxMarker T ω ∈ B} =
        ⋃ u ∈ S_u, {ω₂ : List ℕ → ℝ |
          bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} := by
      ext ω₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        S_u]
      exact ⟨fun ⟨_, hlen, ht, ho, hBω⟩ ↦
          ⟨_, ⟨bhUnifPicked_mem_bhAliveFinset hpos, hlen, ht, ho⟩, rfl, hBω⟩,
        fun ⟨_, ⟨_, hlen, ht, ho⟩, hpick, hBω⟩ ↦ ⟨hpos, hpick ▸ hlen, hpick ▸ ht, hpick ▸ ho, hBω⟩⟩
    have hdisj : (S_u : Set (List ℕ)).PairwiseDisjoint fun u ↦
        {ω₂ : List ℕ → ℝ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} :=
      fun u₁ _ u₂ _ hne ↦ Set.disjoint_left.mpr fun ω₂ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [hpre, measure_biUnion_finset hdisj fun u _ ↦
      ((measurableSet_bhUnifPicked_eq T u).preimage (measurable_const.prodMk
        measurable_id)).inter (((measurable_bhUnifMaxMarker T).comp
        (measurable_const.prodMk measurable_id)) hB),
      Finset.sum_congr rfl fun u hu ↦ measure_bhUnifPicked_and_bhUnifMaxMarker_cond hpos hpop
        (Finset.mem_filter.mp hu).1 hB]
    symm; rw [tsum_eq_sum (s := S_u)]
    · exact Finset.sum_congr rfl fun u hu ↦ by
        have hm := Finset.mem_filter.mp hu
        simp [condU, hm.2.1, (mem_bhAliveFinset hpop).mp hm.1, hm.2.2.1, hm.2.2.2]
    · intro u hu; have hnot : ¬ condU u := fun hcu ↦ hu (Finset.mem_filter.mpr
        ⟨(mem_bhAliveFinset hpop).mpr hcu.2.1, hcu.1, hcu.2.2.1, hcu.2.2.2⟩); simp [hnot]
  · have hempty : bhAliveFinset ω₁ T = ∅ := by
      rw [← Finset.card_eq_zero, card_bhAliveFinset_eq_bhPopSize hpop, Nat.eq_zero_of_not_pos hpos]
    rw [show Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
          bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
          bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
          bhUnifMaxMarker T ω ∈ B} = ∅ from by ext ω₂; simp [hpos], measure_empty]
    exact (tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun hcu ↦
      (Finset.notMem_empty u (hempty ▸ (mem_bhAliveFinset hpop).mpr hcu.2.1)).elim).symm

private lemma measurable_setLIntegral_prod_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    Measurable fun s : ℝ ↦ ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
      (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)))
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let SA := bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A
  have hSA_meas : MeasurableSet SA :=
    (measurableSet_bhRenewalSlice T j).inter (measurable_bhRenewalVec j hA)
  let H : ℝ × (ℕ → ℝ≥0) → ℝ≥0∞ := (Prod.snd ⁻¹' SA).indicator
    ((fun p : (ℕ → ℝ≥0) × ℝ ↦ ∏ i : Fin j,
      ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1))) ∘ Prod.swap)
  have hH_meas : Measurable H :=
    ((measurable_prod_bhPGF_renewal ν μ T j ℓ).comp measurable_swap).indicator
      (measurable_snd hSA_meas)
  have heq : (fun s : ℝ ↦ ∫⁻ ξ in SA, (∏ i : Fin j,
        ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)))
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) =
      fun s ↦ ∫⁻ ξ, H (s, ξ) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := funext fun s ↦ by
    rw [← lintegral_indicator hSA_meas]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases h : ξ ∈ SA
    · dsimp only [H]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (s, ξ) ∈ Prod.snd ⁻¹' SA from h)]
      rfl
    · dsimp only [H]
      rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show (s, ξ) ∉ Prod.snd ⁻¹' SA from h)]
  rw [heq]
  exact hH_meas.lintegral_prod_right'

/-- **Joint ancestral lineage distribution** (`\label{th:1-general}`, `\eqref{fullformula}`):
under `[IsProbabilityMeasure ν] [IsProbabilityMeasure μ]` and almost-sure nonexplosion
`∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤`, the joint law of `(J, T₁, ..., T_J, L₁, ..., L_J,
S)` along the uniformly picked individual at time `T` on `{0 < bhPopSize ω.1 T}` equals
`(∏ i, ℓ i * ν {ℓ i})` times the integral of `∏ i, (bhPGF ν μ (T - τ_i) s) ^ (ℓ i - 1)` over
`(bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) ×ˢ (B ∩ Ioc 0 1)`. -/
theorem measure_bhUnif_lineage_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
        bhUnifMaxMarker T ω ∈ B} =
      (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ p in (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) ×ˢ (B ∩ Ioc (0 : ℝ) 1),
          (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1)))
          ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod volume) := by
  classical
  let P₁ := bhTreeMeasure ν μ; let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  let E : Set ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :=
    {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
      bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
      bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧ bhUnifMaxMarker T ω ∈ B}
  let F : (List ℕ → ℕ × ℝ≥0) → ℝ → ℝ≥0∞ := fun ω₁ s ↦ ∑' u : List ℕ, @ite ℝ≥0∞
    (u.length = j ∧ u ∈ bhAliveAtSet ω₁ T ∧ bhLineageTimesLen j ω₁ u ∈ A ∧
      bhLineageOffspringLen j ω₁ u = ℓ)
    (Classical.propDecidable _) (ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1))) 0
  have hF_meas : Measurable (fun p : (List ℕ → ℕ × ℝ≥0) × ℝ ↦ F p.1 p.2) :=
    Measurable.tsum fun u ↦ Measurable.ite (measurable_fst ((by
        by_cases hu : u.length = j <;> simp [hu] :
          MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | u.length = j}).inter
      ((measurableSet_mem_bhAliveAtSet u T).inter (((measurable_bhLineageTimesLen j u) hA).inter
        ((measurable_bhLineageOffspringLen j u) (measurableSet_singleton ℓ))))))
      ((measurable_snd.pow ((measurable_bhPopSize T).comp measurable_fst |>.sub
        measurable_const)).ennreal_ofReal) measurable_const
  have hsec_ae : (fun ω₁ ↦ P₂ (Prod.mk ω₁ ⁻¹' E)) =ᵐ[P₁]
      fun ω₁ ↦ ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, F ω₁ s := hfin.mono fun _ hω₁ ↦
    lintegral_lineageSection_eq_tsum T j ℓ hB ((bhPopCount_le_bhBornCount _ T).trans_lt hω₁)
  have hIoc_fin : IsFiniteMeasure (volume.restrict (B ∩ Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_right).trans_lt
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)⟩
  calc bhUnifMeasure ν μ E
      = ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' E) ∂P₁ := by
          rw [bhUnifMeasure_def, Measure.prod_apply (measurableSet_lineageEvent T j hA ℓ hB)]
    _ = ∫⁻ ω₁, (∫⁻ s in B ∩ Ioc (0 : ℝ) 1, F ω₁ s) ∂P₁ := lintegral_congr_ae hsec_ae
    _ = ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ∫⁻ ω₁, F ω₁ s ∂P₁ :=
          lintegral_lintegral_swap hF_meas.aemeasurable
    _ = ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A, (∏ i : Fin j,
            ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1))) ∂Pμ :=
          setLIntegral_congr_fun (hB.inter measurableSet_Ioc) fun s hs ↦
            lintegral_tsum_bhAliveAtSet_lineage_pow_sub_one ν μ T hfin j hA ℓ
              (Ioc_subset_Icc_self hs.2)
    _ = (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ p in (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) ×ˢ (B ∩ Ioc (0 : ℝ) 1),
            (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1)))
            ∂(Pμ.prod volume) := by
          rw [lintegral_const_mul _ (measurable_setLIntegral_prod_bhPGF ν μ T j hA ℓ),
            setLIntegral_prod_symm _
              (measurable_prod_bhPGF_renewal ν μ T j ℓ).aemeasurable.restrict]

/-- Finite-offspring-mean version of `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq` under the
nonexplosion condition `offspringMean ν * μ.real {0} < 1`. -/
theorem measure_bhUnif_lineage_eq_of_offspringMean (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
        bhUnifMaxMarker T ω ∈ B} =
      (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ p in (bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A) ×ˢ (B ∩ Ioc (0 : ℝ) 1),
          (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1)))
          ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod volume) :=
  measure_bhUnif_lineage_eq ν μ T
    ((ae_forall_bhBornCount_lt_top ν μ h0).mono fun _ h ↦ h T) j hA ℓ hB

/-- Deterministic enumeration of `ℕ` starting with the elements of `s : Finset (List ℕ)`
followed by fresh lists outside `s`. -/
def bhNodeEnum (s : Finset (List ℕ)) (j : ℕ) : List ℕ :=
  if hj : j < s.card then ((s.equivFin).symm ⟨j, hj⟩).1
  else List.replicate (s.sup List.length + 1 + j) 0

private lemma bhNodeEnum_injective (s : Finset (List ℕ)) : Function.Injective (bhNodeEnum s) := by
  intro j₁ j₂ heq
  by_cases h1 : j₁ < s.card <;> by_cases h2 : j₂ < s.card
  · simp only [bhNodeEnum, dite_eq_left h1, dite_eq_left h2] at heq
    exact Fin.val_eq_of_eq (s.equivFin.symm.injective (Subtype.ext heq))
  · simp only [bhNodeEnum, dite_eq_left h1, dite_eq_right h2] at heq
    have hlen := congrArg List.length heq
    have hle := Finset.le_sup (f := List.length) ((s.equivFin).symm ⟨j₁, h1⟩).2
    rw [List.length_replicate] at hlen; omega
  · simp only [bhNodeEnum, dite_eq_right h1, dite_eq_left h2] at heq
    have hlen := congrArg List.length heq
    have hle := Finset.le_sup (f := List.length) ((s.equivFin).symm ⟨j₂, h2⟩).2
    rw [List.length_replicate] at hlen; omega
  · simp only [bhNodeEnum, dite_eq_right h1, dite_eq_right h2] at heq
    have hlen := congrArg List.length heq; simp only [List.length_replicate] at hlen; omega

private lemma bhNodeEnum_mem {s : Finset (List ℕ)} {j : ℕ} (hj : j < s.card) :
    bhNodeEnum s j ∈ s := by
  simp only [bhNodeEnum, dite_eq_left hj]; exact ((s.equivFin).symm ⟨j, hj⟩).2

private lemma exists_lt_card_bhNodeEnum_eq {s : Finset (List ℕ)} {v : List ℕ} (hv : v ∈ s) :
    ∃ j < s.card, bhNodeEnum s j = v :=
  ⟨(s.equivFin ⟨v, hv⟩).1, (s.equivFin ⟨v, hv⟩).2, by simp [bhNodeEnum]⟩

/-- Root-child population size `N_k(t)` at remaining horizon `t : ℝ≥0`. -/
def bhRootChildPop (t : ℝ≥0) (k : ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) : ℕ :=
  bhPopSize (bhShift [k] ω.1) t

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhRootChildPop`. -/
theorem bhRootChildPop_def (t : ℝ≥0) (k : ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhRootChildPop t k ω = bhPopSize (bhShift [k] ω.1) t := rfl

/-- Measurability of `Papers.arxiv_2309_05998.bhRootChildPop`. -/
@[fun_prop]
theorem measurable_bhRootChildPop (t : ℝ≥0) (k : ℕ) : Measurable (bhRootChildPop t k) :=
  (measurable_bhPopSize t).comp ((measurable_bhShift [k]).comp measurable_fst)

/-- Canonical enumeration of uniform markers in the `k`-th root child's subtree at horizon `t`,
indexing `bhAliveFinset (bhShift [k] ω.1) t` on `j < bhRootChildPop t k ω`. -/
def bhRootChildUnif (t : ℝ≥0) (k j : ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) : ℝ :=
  ω.2 (k :: bhNodeEnum (bhAliveFinset (bhShift [k] ω.1) t) j)

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhRootChildUnif`. -/
theorem bhRootChildUnif_def (t : ℝ≥0) (k j : ℕ) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhRootChildUnif t k j ω = ω.2 (k :: bhNodeEnum (bhAliveFinset (bhShift [k] ω.1) t) j) := rfl

/-- Measurability of `Papers.arxiv_2309_05998.bhRootChildUnif`. -/
@[fun_prop]
theorem measurable_bhRootChildUnif (t : ℝ≥0) (k j : ℕ) :
    Measurable (bhRootChildUnif t k j) := fun S hS ↦ by
  rw [show bhRootChildUnif t k j ⁻¹' S = ⋃ s : Finset (List ℕ),
      {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhAliveFinset (bhShift [k] ω.1) t = s} ∩
        {ω | ω.2 (k :: bhNodeEnum s j) ∈ S} from by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      bhRootChildUnif_def]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩]
  exact MeasurableSet.iUnion fun s ↦
    (((measurableSet_bhAliveFinset_eq t s).preimage (measurable_bhShift [k])).preimage
      measurable_fst).inter (measurable_snd ((measurable_pi_apply (k :: bhNodeEnum s j)) hS))

private lemma blockMax_bhRootChildUnif_eq_sup (t : ℝ≥0) (k : ℕ)
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hfin : bhPopCount (bhShift [k] ω.1) t < ⊤) :
    blockMax (bhRootChildUnif t) (bhRootChildPop t) k ω =
      (bhAliveFinset (bhShift [k] ω.1) t).sup fun v ↦ (ω.2 (k :: v) : EReal) := by
  rw [blockMax_def, bhRootChildPop_def]
  have hcard := card_bhAliveFinset_eq_bhPopSize hfin
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun v hv ↦ ?_)
  · rw [bhRootChildUnif_def]
    exact Finset.le_sup (f := fun v ↦ (ω.2 (k :: v) : EReal))
      (bhNodeEnum_mem (hcard ▸ Finset.mem_range.mp hj))
  · obtain ⟨j, hj, rfl⟩ := exists_lt_card_bhNodeEnum_eq hv
    rw [← bhRootChildUnif_def]
    exact Finset.le_sup (f := fun j ↦ (bhRootChildUnif t k j ω : EReal))
      (Finset.mem_range.mpr (hcard ▸ hj))

/-- Whenever `0 < bhRootChildPop t k ω`,
`(blockMax (bhRootChildUnif t) (bhRootChildPop t) k ω).toReal` equals
`bhUnifMaxMarker t (bhUnifShift [k] ω)`. -/
theorem toReal_blockMax_bhRootChildUnif_eq (t : ℝ≥0) (k : ℕ)
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hpos : 0 < bhRootChildPop t k ω) :
    (blockMax (bhRootChildUnif t) (bhRootChildPop t) k ω).toReal =
      bhUnifMaxMarker t (bhUnifShift [k] ω) := by
  have hfin := bhPopCount_lt_top_of_zero_lt_bhPopSize hpos
  have hne := bhAliveFinset_nonempty_of_pos hpos
  rw [blockMax_bhRootChildUnif_eq_sup t k hfin, bhUnifMaxMarker_def, bhUnifShift_fst,
    dite_eq_left hne, ← Finset.sup'_eq_sup hne]
  have hne_val : (bhAliveFinset (bhShift [k] ω.1) t).sup' hne (fun v ↦ (ω.2 (k :: v) : EReal)) =
      (((bhAliveFinset (bhShift [k] ω.1) t).sup' hne
        (fun v ↦ (bhUnifShift [k] ω).2 v) : ℝ) : EReal) :=
    le_antisymm (Finset.sup'_le _ _ fun v hv ↦ EReal.coe_le_coe_iff.mpr
        (Finset.le_sup' (fun v ↦ (bhUnifShift [k] ω).2 v) hv))
      (by obtain ⟨v, hv, h⟩ := Finset.exists_mem_eq_sup' hne (fun v ↦ (bhUnifShift [k] ω).2 v)
          exact h ▸ Finset.le_sup' (fun v ↦ (ω.2 (k :: v) : EReal)) hv)
  rw [hne_val, EReal.toReal_coe]

/-- On the root-branching event `(ω.1 []).2 ≤ T`, `(ω.1 []).1 = ℓ`, `bhPopCount ω.1 T < ⊤`, and
`0 < bhPopSize ω.1 T`, the block supremum over `Finset.range ℓ` of
`blockMax (bhRootChildUnif (T - (ω.1 []).2)) (bhRootChildPop (T - (ω.1 []).2))` coincides with
`bhUnifMaxMarker T ω`. -/
theorem toReal_blockMaxSup_bhRootChildUnif_eq (T : ℝ≥0) (ℓ : ℕ)
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (ht : (ω.1 []).2 ≤ T) (hL : (ω.1 []).1 = ℓ)
    (hfin : bhPopCount ω.1 T < ⊤) (hpos : 0 < bhPopSize ω.1 T) :
    (blockMaxSup ℓ (blockMax (bhRootChildUnif (T - (ω.1 []).2))
        (bhRootChildPop (T - (ω.1 []).2))) ω).toReal = bhUnifMaxMarker T ω := by
  let t := T - (ω.1 []).2
  have hsub_fin : ∀ k ∈ Finset.range ℓ, bhPopCount (bhShift [k] ω.1) t < ⊤ := fun k hk ↦
    lt_of_le_of_lt (by
      rw [bhPopCount_of_rootLifetime_le ht]
      exact Finset.single_le_sum (f := fun i ↦ bhPopCount (bhShift [i] ω.1) t)
        (fun _ _ ↦ zero_le) (hL.symm ▸ hk)) hfin
  have hne := bhAliveFinset_nonempty_of_pos hpos
  have hsup_eq : blockMaxSup ℓ (blockMax (bhRootChildUnif t) (bhRootChildPop t)) ω =
      ((bhUnifMaxMarker T ω : ℝ) : EReal) := by
    rw [blockMaxSup_def, bhUnifMaxMarker_def, dite_eq_left hne]
    refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) ?_
    · rw [blockMax_bhRootChildUnif_eq_sup t k (hsub_fin k hk)]
      refine Finset.sup_le fun v hv ↦ EReal.coe_le_coe_iff.mpr (Finset.le_sup' ω.2 ?_)
      rw [bhAliveFinset_of_rootLifetime_le ht hfin, Finset.mem_biUnion]
      exact ⟨k, hL.symm ▸ hk, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
    · obtain ⟨u, hu, humax⟩ := Finset.exists_mem_eq_sup' hne ω.2
      rw [bhAliveFinset_of_rootLifetime_le ht hfin, Finset.mem_biUnion] at hu
      rcases hu with ⟨k, hk, hu'⟩; rcases Finset.mem_map.mp hu' with ⟨v, hv, rfl⟩
      refine humax ▸ le_trans ?_
        (Finset.le_sup (f := fun k ↦ blockMax (bhRootChildUnif t) (bhRootChildPop t) k ω)
          (hL ▸ hk))
      rw [blockMax_bhRootChildUnif_eq_sup t k (hsub_fin k (hL ▸ hk))]
      exact Finset.le_sup (f := fun v ↦ (ω.2 (k :: v) : EReal)) hv
  rw [hsup_eq, EReal.toReal_coe]

private lemma bhUnifMeasure_fst_and_bhRootChildUnif_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    (t : ℝ≥0) {A : Set (List ℕ → ℕ × ℝ≥0)} (hA : MeasurableSet A) (F : Finset (ℕ × ℕ))
    (E : ℕ × ℕ → Set ℝ) (hE : ∀ p ∈ F, MeasurableSet (E p)) :
    bhUnifMeasure ν μ (Prod.fst ⁻¹' A ∩ ⋂ p ∈ F, bhRootChildUnif t p.1 p.2 ⁻¹' E p) =
      bhTreeMeasure ν μ A * ∏ p ∈ F, uniformMeasure 0 1 (E p) := by
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  let S := Prod.fst ⁻¹' A ∩ ⋂ p ∈ F, bhRootChildUnif t p.1 p.2 ⁻¹' E p
  have hS_meas : MeasurableSet S := (measurable_fst hA).inter
    (Finset.measurableSet_biInter F fun p hp ↦ (measurable_bhRootChildUnif t p.1 p.2) (hE p hp))
  rw [bhUnifMeasure_def, Measure.prod_apply hS_meas]
  have hinner : ∀ ω₁, P₂ (Prod.mk ω₁ ⁻¹' S) =
      A.indicator (fun _ ↦ ∏ p ∈ F, uniformMeasure 0 1 (E p)) ω₁ := fun ω₁ ↦ by
    by_cases hω₁ : ω₁ ∈ A
    · rw [Set.indicator_of_mem hω₁]
      let φ : ℕ × ℕ → List ℕ :=
        fun p ↦ p.1 :: bhNodeEnum (bhAliveFinset (bhShift [p.1] ω₁) t) p.2
      have hφ_inj : Function.Injective φ := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
        obtain ⟨h1, h2⟩ := List.cons.inj heq; subst h1
        exact Prod.ext rfl (bhNodeEnum_injective _ h2)
      have hind := (iIndepFun_eval_infinitePi (fun _ : List ℕ ↦ uniformMeasure 0 1)).precomp hφ_inj
      rw [show Prod.mk ω₁ ⁻¹' S = ⋂ p ∈ F, (fun ω₂ : List ℕ → ℝ ↦ ω₂ (φ p)) ⁻¹' E p from by
          ext ω₂
          simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, bhRootChildUnif_def, φ]
          exact ⟨fun ⟨_, h⟩ p hp ↦ h p hp, fun h ↦ ⟨hω₁, h⟩⟩,
        hind.measure_inter_preimage_eq_mul F hE]
      exact Finset.prod_congr rfl fun p hp ↦ by
        rw [← Measure.map_apply (measurable_pi_apply (φ p)) (hE p hp), Measure.infinitePi_map_eval]
    · rw [Set.indicator_of_notMem hω₁,
        show Prod.mk ω₁ ⁻¹' S = ∅ from by ext ω₂; simp [S, hω₁], measure_empty]
  rw [lintegral_congr hinner, lintegral_indicator hA, setLIntegral_const, mul_comm]

private lemma indepFun_prod_right_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hYZ : IndepFun Y Z P := hXYZ.comp measurable_snd measurable_id
  let μL : Measure (β × γ) := (P.restrict (X ⁻¹' A)).map (fun ω ↦ (Y ω, Z ω))
  let μR : Measure (β × γ) := P (X ⁻¹' A) • P.map (fun ω ↦ (Y ω, Z ω))
  have hfinR : IsFiniteMeasure μR := ⟨by simp [μR]⟩
  have heq : μL = μR := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
      rw [Measure.map_apply (hY.prodMk hZ) (hS₁.prod hS₂), Measure.restrict_apply' (hX hA),
        smul_apply, smul_eq_mul, Measure.map_apply (hY.prodMk hZ) (hS₁.prod hS₂),
        show (fun ω ↦ (Y ω, Z ω)) ⁻¹' (S₁ ×ˢ S₂) ∩ X ⁻¹' A =
          (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ S₁) ∩ Z ⁻¹' S₂ from by ext ω; simp; tauto,
        hXYZ.measure_inter_preimage_eq_mul (A ×ˢ S₁) S₂ (hA.prod hS₁) hS₂,
        show (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ S₁) = X ⁻¹' A ∩ Y ⁻¹' S₁ from rfl,
        hXY.measure_inter_preimage_eq_mul A S₁ hA hS₁,
        show (fun ω ↦ (Y ω, Z ω)) ⁻¹' (S₁ ×ˢ S₂) = Y ⁻¹' S₁ ∩ Z ⁻¹' S₂ from rfl,
        hYZ.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂, mul_assoc]
    · simp [μL, μR, Measure.map_apply (hY.prodMk hZ) MeasurableSet.univ,
        Measure.restrict_apply' (hX hA)]
  have hB_eq := congrArg (fun m : Measure (β × γ) ↦ m B) heq
  rw [Measure.map_apply (hY.prodMk hZ) hB, Measure.restrict_apply' (hX hA),
    smul_apply, smul_eq_mul, Measure.map_apply (hY.prodMk hZ) hB, Set.inter_comm] at hB_eq
  exact hB_eq

private lemma bhRootChild_U_laws (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) :
    iIndepFun (fun p : ℕ × ℕ ↦ bhRootChildUnif t p.1 p.2) (bhUnifMeasure ν μ) ∧
      (∀ k j, HasLaw (bhRootChildUnif t k j) (uniformMeasure 0 1) (bhUnifMeasure ν μ)) ∧
      IndepFun (Prod.fst : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → _)
        (fun ω (p : ℕ × ℕ) ↦ bhRootChildUnif t p.1 p.2 ω) (bhUnifMeasure ν μ) := by
  let P := bhUnifMeasure ν μ; let P₁ := bhTreeMeasure ν μ
  let PUnif : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ ↦ uniformMeasure 0 1
  let Ufun : ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) → (ℕ × ℕ → ℝ) :=
    fun ω p ↦ bhRootChildUnif t p.1 p.2 ω
  have hU_meas : Measurable Ufun :=
    measurable_pi_iff.mpr fun p ↦ measurable_bhRootChildUnif t p.1 p.2
  have hU_map : P.map Ufun = PUnif := Measure.eq_infinitePi _ fun F sets hsets ↦ by
    rw [Measure.map_apply hU_meas (MeasurableSet.pi F.countable_toSet fun i _ ↦ hsets i),
      show Ufun ⁻¹' Set.pi (F : Set (ℕ × ℕ)) sets = Prod.fst ⁻¹' Set.univ ∩
        ⋂ p ∈ F, bhRootChildUnif t p.1 p.2 ⁻¹' sets p from by ext ω; simp [Ufun],
      bhUnifMeasure_fst_and_bhRootChildUnif_eq ν μ t MeasurableSet.univ F sets fun p _ ↦ hsets p,
      measure_univ, one_mul]
  have hU_law : ∀ k j, HasLaw (bhRootChildUnif t k j) (uniformMeasure 0 1) P := fun k j ↦
    ⟨(measurable_bhRootChildUnif t k j).aemeasurable, by
      rw [show bhRootChildUnif t k j = (fun z : ℕ × ℕ → ℝ ↦ z (k, j)) ∘ Ufun from rfl,
        ← Measure.map_map (measurable_pi_apply (k, j)) hU_meas, hU_map,
        Measure.infinitePi_map_eval]⟩
  have hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ bhRootChildUnif t p.1 p.2) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun (p : ℕ × ℕ) ω ↦ bhRootChildUnif t p.1 p.2 ω)
      (fun p ↦ measurable_bhRootChildUnif t p.1 p.2),
      show (fun ω (p : ℕ × ℕ) ↦ bhRootChildUnif t p.1 p.2 ω) = Ufun from rfl, hU_map]
    exact congrArg Measure.infinitePi (funext fun p ↦ (hU_law p.1 p.2).map_eq.symm)
  have hfst_U_ind : IndepFun (Prod.fst : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → _) Ufun P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A T hA hT
    have hfst_eq : P (Prod.fst ⁻¹' A) = P₁ A := by
      rw [← Measure.map_apply measurable_fst hA]; dsimp only [P, P₁]
      rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
    have hU_eq : P (Ufun ⁻¹' T) = PUnif T := by rw [← Measure.map_apply hU_meas hT, hU_map]
    rw [hfst_eq, hU_eq]
    by_cases hA0 : P₁ A = 0
    · exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (hfst_eq.trans hA0))
        zero_le |>.trans (by rw [hA0, zero_mul])
    · let Q : Measure (ℕ × ℕ → ℝ) := (P₁ A)⁻¹ • (P.restrict (Prod.fst ⁻¹' A)).map Ufun
      have hQ_eq : Q = PUnif := Measure.eq_infinitePi _ fun F sets hsets ↦ by
        rw [smul_apply, smul_eq_mul, Measure.map_apply hU_meas
            (MeasurableSet.pi F.countable_toSet fun i _ ↦ hsets i),
          Measure.restrict_apply' (measurable_fst hA), Set.inter_comm,
          show Prod.fst ⁻¹' A ∩ Ufun ⁻¹' Set.pi (F : Set (ℕ × ℕ)) sets = Prod.fst ⁻¹' A ∩
            ⋂ p ∈ F, bhRootChildUnif t p.1 p.2 ⁻¹' sets p from by ext ω; simp [Ufun],
          bhUnifMeasure_fst_and_bhRootChildUnif_eq ν μ t hA F sets fun p _ ↦ hsets p,
          ← mul_assoc, ENNReal.inv_mul_cancel hA0 (measure_ne_top P₁ A), one_mul]
      have hQ_T := congrArg (fun m : Measure (ℕ × ℕ → ℝ) ↦ m T) hQ_eq
      rw [smul_apply, smul_eq_mul, Measure.map_apply hU_meas hT,
        Measure.restrict_apply' (measurable_fst hA), Set.inter_comm] at hQ_T
      calc P (Prod.fst ⁻¹' A ∩ Ufun ⁻¹' T)
          = P₁ A * ((P₁ A)⁻¹ * P (Prod.fst ⁻¹' A ∩ Ufun ⁻¹' T)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 (measure_ne_top P₁ A), one_mul]
        _ = P₁ A * PUnif T := by rw [hQ_T]
  exact ⟨hU_ind, hU_law, hfst_U_ind⟩

private lemma bhRootChild_indep_laws (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) :
    iIndepFun (bhRootChildPop t) (bhUnifMeasure ν μ) ∧
      (∀ k, IdentDistrib (bhRootChildPop t k) (bhRootChildPop t 0)
        (bhUnifMeasure ν μ) (bhUnifMeasure ν μ)) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ bhRootChildUnif t p.1 p.2) (bhUnifMeasure ν μ) ∧
      (∀ k j, HasLaw (bhRootChildUnif t k j) (uniformMeasure 0 1) (bhUnifMeasure ν μ)) ∧
      IndepFun (fun ω k ↦ bhRootChildPop t k ω)
        (fun ω (p : ℕ × ℕ) ↦ bhRootChildUnif t p.1 p.2 ω) (bhUnifMeasure ν μ) ∧
      IndepFun (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ (ω.1 []).1)
        (fun ω ↦ (fun k ↦ bhRootChildPop t k ω, fun p : ℕ × ℕ ↦ bhRootChildUnif t p.1 p.2 ω))
        (bhUnifMeasure ν μ) := by
  let P := bhUnifMeasure ν μ; let P₁ := bhTreeMeasure ν μ
  obtain ⟨hU_ind, hU_law, hfst_U_ind⟩ := bhRootChild_U_laws ν μ t
  let R : (List ℕ → ℕ × ℝ≥0) → (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) :=
    fun ω₁ ↦ (ω₁ [], fun k ↦ bhShift [k] ω₁)
  have hR_meas : Measurable R :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_bhShift [k])
  have hmap_fst : P.map Prod.fst = P₁ := by
    dsimp only [P, P₁]; rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
  let S_map : ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) → (ℕ → List ℕ → ℕ × ℝ≥0) :=
    fun ω k ↦ bhShift [k] ω.1
  have hS_meas : Measurable S_map :=
    measurable_pi_iff.mpr fun k ↦ (measurable_bhShift [k]).comp measurable_fst
  have hshift_map : P.map S_map = Measure.infinitePi fun _ : ℕ ↦ P₁ := by
    rw [show S_map = Prod.snd ∘ R ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd (hR_meas.comp measurable_fst),
      ← Measure.map_map hR_meas measurable_fst, hmap_fst, bhTreeMeasure_map_root_shift,
      Measure.map_snd_prod]
    simp; rfl
  let N := bhRootChildPop t
  have hN_meas : ∀ k, Measurable (N k) := measurable_bhRootChildPop t
  have hN_map_eval : ∀ k, P.map (N k) = P₁.map (fun ω₁ ↦ bhPopSize ω₁ t) := fun k ↦ by
    let φk : (ℕ → List ℕ → ℕ × ℝ≥0) → ℕ := fun g ↦ bhPopSize (g k) t
    have hφk : Measurable φk := (measurable_bhPopSize t).comp (measurable_pi_apply k)
    rw [show N k = φk ∘ S_map from rfl, ← Measure.map_map hφk hS_meas, hshift_map,
      show φk = (fun ω₁ ↦ bhPopSize ω₁ t) ∘ (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ g k) from rfl,
      ← Measure.map_map (measurable_bhPopSize t) (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
  have hN_ind : iIndepFun N P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hN_meas]
    let Φ : (ℕ → List ℕ → ℕ × ℝ≥0) → (ℕ → ℕ) := fun g k ↦ bhPopSize (g k) t
    have hΦ : Measurable Φ :=
      measurable_pi_iff.mpr fun k ↦ (measurable_bhPopSize t).comp (measurable_pi_apply k)
    rw [show (fun ω k ↦ N k ω) = Φ ∘ S_map from rfl, ← Measure.map_map hΦ hS_meas,
      hshift_map, Measure.infinitePi_map_pi _ fun _ ↦ measurable_bhPopSize t]
    exact congrArg Measure.infinitePi (funext fun k ↦ (hN_map_eval k).symm)
  have hN_id : ∀ k, IdentDistrib (N k) (N 0) P P := fun k ↦
    ⟨(hN_meas k).aemeasurable, (hN_meas 0).aemeasurable, by rw [hN_map_eval k, hN_map_eval 0]⟩
  have hNU_ind : IndepFun (fun ω k ↦ N k ω)
      (fun ω (p : ℕ × ℕ) ↦ bhRootChildUnif t p.1 p.2 ω) P := hfst_U_ind.comp
    (measurable_pi_iff.mpr fun k ↦ (measurable_bhPopSize t).comp (measurable_bhShift [k]))
    measurable_id
  let L : ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) → ℕ := fun ω ↦ (ω.1 []).1
  have hL_meas : Measurable L := measurable_fst.comp ((measurable_pi_apply []).comp measurable_fst)
  have hLN_ind : IndepFun L (fun ω k ↦ N k ω) P := by
    let hm1 : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → ℕ := fun z ↦ z.1.1
    let hm2 : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → (ℕ → ℕ) := fun z k ↦ bhPopSize (z.2 k) t
    have hm1_m : Measurable hm1 := measurable_fst.comp measurable_fst
    have hm2_m : Measurable hm2 := measurable_pi_iff.mpr fun k ↦
      (measurable_bhPopSize t).comp ((measurable_pi_apply k).comp measurable_snd)
    have hL_R : IndepFun hm1 hm2 (P₁.map R) := by
      rw [bhTreeMeasure_map_root_shift]
      exact (indepFun_prod measurable_id measurable_id).comp measurable_fst
        (measurable_pi_iff.mpr fun k ↦ (measurable_bhPopSize t).comp (measurable_pi_apply k))
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro S₁ S₂ hS₁ hS₂
    rw [show L ⁻¹' S₁ ∩ (fun ω k ↦ N k ω) ⁻¹' S₂ =
          (R ∘ Prod.fst) ⁻¹' (hm1 ⁻¹' S₁ ∩ hm2 ⁻¹' S₂) from rfl,
      show L ⁻¹' S₁ = (R ∘ Prod.fst) ⁻¹' (hm1 ⁻¹' S₁) from rfl,
      show (fun ω k ↦ N k ω) ⁻¹' S₂ = (R ∘ Prod.fst) ⁻¹' (hm2 ⁻¹' S₂) from rfl,
      ← Measure.map_apply (hR_meas.comp measurable_fst) ((hm1_m hS₁).inter (hm2_m hS₂)),
      ← Measure.map_apply (hR_meas.comp measurable_fst) (hm1_m hS₁),
      ← Measure.map_apply (hR_meas.comp measurable_fst) (hm2_m hS₂),
      ← Measure.map_map hR_meas measurable_fst, hmap_fst]
    exact hL_R.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
  have hLNU_ind := hfst_U_ind.comp ((measurable_fst.comp (measurable_pi_apply [])).prodMk
    (measurable_pi_iff.mpr fun k ↦ (measurable_bhPopSize t).comp (measurable_bhShift [k])))
    measurable_id
  exact ⟨hN_ind, hN_id, hU_ind, hU_law, hNU_ind, indepFun_prod_right_of_indepFun hL_meas
    (measurable_pi_iff.mpr hN_meas)
    (measurable_pi_iff.mpr fun p ↦ measurable_bhRootChildUnif t p.1 p.2) hLN_ind hLNU_ind⟩

/-- **Root-step block-maximum bridge** connecting the root-branching block maximum of
`bhUnifMaxMarker` to `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_restrict_eq_eq_withDensity`
(`Corollary 3.2`): at any remaining horizon `t : ℝ≥0`, the law of
`(blockMaxSup ℓ (blockMax (bhRootChildUnif t) (bhRootChildPop t))).toReal` restricted to
`{(ω.1 []).1 = ℓ ∧ 0 < ∑ k ∈ range ℓ, bhRootChildPop t k ω}` equals
`ℓ * ν.real {ℓ} * (bhPGF ν μ t s) ^ (ℓ - 1)` on `[0, 1]` with respect to
`((bhUnifMeasure ν μ).restrict {0 < bhPopSize ·.1 t}).map (bhUnifMaxMarker t)`. -/
theorem map_blockMaxSup_bhRootChildUnif_restrict_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) (ℓ : ℕ) :
    ((bhUnifMeasure ν μ |>.restrict
        {ω | (ω.1 []).1 = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, bhRootChildPop t k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax (bhRootChildUnif t) (bhRootChildPop t)) ω).toReal)) =
      (((bhUnifMeasure ν μ).restrict {ω | 0 < bhPopSize ω.1 t}).map
          (bhUnifMaxMarker t)).withDensity
        (fun s ↦ if s ∈ Icc (0 : ℝ) 1 then
          ENNReal.ofReal ((ℓ : ℝ) * ν.real {ℓ} * (bhPGF ν μ t s) ^ (ℓ - 1)) else 0) := by
  let P := bhUnifMeasure ν μ; let N := bhRootChildPop t; let U := bhRootChildUnif t
  let L : ((List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) → ℕ := fun ω ↦ (ω.1 []).1
  have hL_meas : Measurable L := measurable_fst.comp ((measurable_pi_apply []).comp measurable_fst)
  obtain ⟨hN_ind, hN_id, hU_ind, hU_law, hNU_ind, hL_ind⟩ := bhRootChild_indep_laws ν μ t
  have hcor := map_blockMaxSup_toReal_restrict_eq_eq_withDensity
    hN_ind hN_id hU_ind hU_law hNU_ind hL_meas.aemeasurable hL_ind ℓ
  have hP_L : P.real {ω | L ω = ℓ} = ν.real {ℓ} := by
    rw [Measure.real, Measure.real, show {ω | L ω = ℓ} = L ⁻¹' {ℓ} from rfl,
      ← Measure.map_apply hL_meas (measurableSet_singleton ℓ),
      show L = Prod.fst ∘ (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ ω₁ []) ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst ((measurable_pi_apply []).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply []) measurable_fst]
    dsimp only [P]; rw [bhUnifMeasure_def, Measure.map_fst_prod]; simp
  have hpgf : ∀ s : ℝ, pgf (N 0) P s = bhPGF ν μ t s := fun s ↦ by
    have hmp1 : MeasurePreserving (bhShift [0] ∘ Prod.fst) P (bhTreeMeasure ν μ) := by
      have hmp_f : MeasurePreserving Prod.fst P (bhTreeMeasure ν μ) := by
        dsimp only [P]; rw [bhUnifMeasure_def]; exact measurePreserving_fst
      exact hmp_f.comp (measurePreserving_bhUnifShift ν μ [0])
    rw [show N 0 = (fun ω₁ ↦ bhPopSize ω₁ t) ∘ (bhShift [0] ∘ Prod.fst) from rfl,
      bhPGF_def, ← pgf_map (measurable_bhPopSize t).aemeasurable,
      ← pgf_map ((measurable_bhPopSize t).comp hmp1.measurable).aemeasurable,
      ← Measure.map_map (measurable_bhPopSize t) hmp1.measurable, hmp1.map_eq]
  have hbase : ((P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal)) =
      (P.restrict {ω | 0 < bhPopSize ω.1 t}).map (bhUnifMaxMarker t) := by
    have hmp0 := measurePreserving_bhUnifShift ν μ [0]
    have hS0_m : MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | 0 < bhPopSize ω.1 t} :=
      measurable_fst ((measurable_bhPopSize t) measurableSet_Ioi)
    rw [show {ω | 0 < N 0 ω} = bhUnifShift [0] ⁻¹' {ω | 0 < bhPopSize ω.1 t} from rfl,
      Measure.map_congr ((ae_restrict_iff' (hS0_m.preimage hmp0.measurable)).mpr
        (ae_of_all P fun ω hω ↦ toReal_blockMax_bhRootChildUnif_eq t 0 hω))]
    ext B hB
    rw [show (fun ω ↦ bhUnifMaxMarker t (bhUnifShift [0] ω)) = bhUnifMaxMarker t ∘ bhUnifShift [0]
        from rfl,
      Measure.map_apply ((measurable_bhUnifMaxMarker t).comp hmp0.measurable) hB,
      Measure.map_apply (measurable_bhUnifMaxMarker t) hB,
      Measure.restrict_apply' (hS0_m.preimage hmp0.measurable), Measure.restrict_apply' hS0_m,
      Set.preimage_comp, ← Set.preimage_inter,
      hmp0.measure_preimage (((measurable_bhUnifMaxMarker t) hB).inter hS0_m).nullMeasurableSet]
  simpa only [P, N, U, L, hP_L, hpgf, hbase] using hcor

end MainTheorem

end Papers.arxiv_2309_05998
