module

/- Source paper attribution (adapted work): Adapted from "A universal right tail upper bound for
supercritical Galton-Watson processes with bounded offspring" by John Fernley and Emmanuel Jacob,
arXiv:2307.07241 (v2), https://arxiv.org/abs/2307.07241, Copyright © 2023 John Fernley and
Emmanuel Jacob, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided "as is" without warranties (see
Section 5 of CC BY 4.0). Modifications: adapted into an AI-generated Lean 4 formalization; no
endorsement by the original authors is implied. -/

public import PaperLib.Probability.BranchingProcess.Martingale

/-!
# Breadth-First Stopping Trace for Supercritical Galton–Watson Processes

This module develops deterministic breadth-first generation lists, finite bounded-word coordinate
blocks, and the single-node breadth-first stopping trace `gwBfsTrace` used to
witness when a Galton–Watson normalized martingale exceeds `a * d`:

1. **Deterministic generation lists and bounded-word cylinders**:
   `Papers.arxiv_2307_07241.ulamHarrisGenList` (duplicate-free BFS ordering of generation `g`),
   `Papers.arxiv_2307_07241.ulamHarrisGenSize_add_eq_sum`,
   `Papers.arxiv_2307_07241.boundedWordsOfLen`,
   and `Papers.arxiv_2307_07241.boundedWordsLT`.
2. **Triggering and single-node BFS stopping trace**:
   `Papers.arxiv_2307_07241.gwTriggersAt`, `Papers.arxiv_2307_07241.gwTriggers`,
   `Papers.arxiv_2307_07241.GWTriggerTrace`, and `Papers.arxiv_2307_07241.gwBfsTrace`,
   establishing exact finite-cylinder measurability on realized traces, pairwise prefix-freeness of
   children and disjointness from explored coordinates, the exact descendant generation partition,
   and the bounded-offspring child-weight sum inequality.

## Main declarations

- `Papers.arxiv_2307_07241.ulamHarrisGenList`,
  `Papers.arxiv_2307_07241.ulamHarrisGenFinset_add_eq_biUnion`,
  `Papers.arxiv_2307_07241.ulamHarrisGenSize_add_eq_sum`,
  `Papers.arxiv_2307_07241.boundedWordsOfLen`,
  `Papers.arxiv_2307_07241.boundedWordsLT`,
  `Papers.arxiv_2307_07241.ulamHarrisGenSize_congr_boundedWordsLT`.
- `Papers.arxiv_2307_07241.gwTriggersAt`, `Papers.arxiv_2307_07241.gwTriggers`,
  `Papers.arxiv_2307_07241.measurableSet_gwTriggers`,
  `Papers.arxiv_2307_07241.isUpperSet_gwTriggers`.
- `Papers.arxiv_2307_07241.GWTriggerTrace`, `Papers.arxiv_2307_07241.GWTriggerTrace.IsBounded`,
  `Papers.arxiv_2307_07241.gwBfsTrace`,
  `Papers.arxiv_2307_07241.gwBfsTrace_eq_some_iff_of_realized`,
  `Papers.arxiv_2307_07241.measurableSet_gwBfsTrace_eq_some`,
  `Papers.arxiv_2307_07241.measurableSet_gwBfsTrace_eq_none`,
  `Papers.arxiv_2307_07241.children_prefixFree_of_gwBfsTrace`,
  `Papers.arxiv_2307_07241.children_disjoint_explored_of_gwBfsTrace`,
  `Papers.arxiv_2307_07241.children_gen_partition_of_gwBfsTrace`,
  `Papers.arxiv_2307_07241.sum_children_weight_le_of_isBounded`.

## Source correspondence

- `main.tex` (`arXiv:2307.07241v2`), Section 2:
  - One-step breadth-first exploration witnessing `W_l > a d` with at most `a d m^(n+1) + d`
    revealed generation-`(n+1)` children and at most `a d m^n` unexplored generation-`n` vertices:
    `Papers.arxiv_2307_07241.GWTriggerTrace`, `Papers.arxiv_2307_07241.gwBfsTrace`,
    `Papers.arxiv_2307_07241.sum_children_weight_le_of_isBounded`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2307_07241

open ProbabilityTheory

/-! ### 1. Deterministic generation lists, shift additivity, and bounded-word cylinders -/

section GenerationLists

/-- Breadth-first ordered list of alive Ulam–Harris words in generation `g` under `ω`. -/
@[expose] def ulamHarrisGenList (ω : List ℕ → ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | g + 1 => (ulamHarrisGenList ω g).flatMap fun u ↦ (List.range (ω u)).map fun i ↦ u ++ [i]

@[simp, grind =]
theorem ulamHarrisGenList_zero (ω : List ℕ → ℕ) : ulamHarrisGenList ω 0 = [[]] := rfl

@[simp, grind =]
theorem ulamHarrisGenList_succ (ω : List ℕ → ℕ) (g : ℕ) :
    ulamHarrisGenList ω (g + 1) =
      (ulamHarrisGenList ω g).flatMap fun u ↦ (List.range (ω u)).map fun i ↦ u ++ [i] := rfl

/-- Exact membership equivalence between `ulamHarrisGenList` and `ulamHarrisGenFinset`. -/
@[simp, grind =]
theorem mem_ulamHarrisGenList {ω : List ℕ → ℕ} {g : ℕ} {u : List ℕ} :
    u ∈ ulamHarrisGenList ω g ↔ u ∈ ulamHarrisGenFinset ω g := by
  induction g generalizing u with
  | zero => simp
  | succ g ih =>
    simp only [ulamHarrisGenList_succ, ulamHarrisGenFinset_succ, List.mem_flatMap, List.mem_map,
      List.mem_range, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih]

/-- Every breadth-first generation list `ulamHarrisGenList ω g` has no duplicate words. -/
theorem nodup_ulamHarrisGenList (ω : List ℕ → ℕ) (g : ℕ) :
    (ulamHarrisGenList ω g).Nodup := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [ulamHarrisGenList_succ, List.nodup_flatMap]
    refine ⟨fun u _ ↦ (List.nodup_range).map fun _ _ h ↦ List.singleton_inj.mp
      (List.append_cancel_left h), ?_⟩
    exact ih.imp fun hne ↦ List.disjoint_left.mpr fun w hwu hwv ↦ hne <| by
      simp only [List.mem_map, List.mem_range] at hwu hwv
      rcases hwu with ⟨i, _, rfl⟩
      rcases hwv with ⟨j, _, heq⟩
      simpa using (congrArg List.dropLast heq).symm

/-- Converting `ulamHarrisGenList ω g` to a `Finset` recovers `ulamHarrisGenFinset ω g`. -/
@[simp, grind =]
theorem toFinset_ulamHarrisGenList (ω : List ℕ → ℕ) (g : ℕ) :
    (ulamHarrisGenList ω g).toFinset = ulamHarrisGenFinset ω g := by
  ext u; simp

/-- The length of `ulamHarrisGenList ω g` equals `ulamHarrisGenSize ω g`. -/
@[simp, grind =]
theorem length_ulamHarrisGenList (ω : List ℕ → ℕ) (g : ℕ) :
    (ulamHarrisGenList ω g).length = ulamHarrisGenSize ω g := by
  rw [← List.toFinset_card_of_nodup (nodup_ulamHarrisGenList ω g), toFinset_ulamHarrisGenList,
    ulamHarrisGenSize_apply]

/-- Decomposition of generation `k + m` across generation-`k` ancestors:
`L_{k+m}(ω) = ⋃_{u ∈ L_k(ω)} {u ++ w | w ∈ L_m(θ_u ω)}`. -/
theorem ulamHarrisGenFinset_add_eq_biUnion (ω : List ℕ → ℕ) (k m : ℕ) :
    ulamHarrisGenFinset ω (k + m) =
      (ulamHarrisGenFinset ω k).biUnion fun u ↦
        (ulamHarrisGenFinset (ulamHarrisShift u ω) m).image fun w ↦ u ++ w := by
  ext z
  simp only [mem_ulamHarrisGenFinset, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨fun ⟨hz_len, hz_alive⟩ ↦ ?_, ?_⟩
  · refine ⟨z.take k, ⟨by simp [hz_len], ?_⟩, z.drop k, ⟨by simp [hz_len], ?_⟩,
      List.take_append_drop k z⟩
    · exact ulamHarrisAlive_of_prefix (List.take_prefix k z) hz_alive
    · have hz' := hz_alive
      rw [← List.take_append_drop k z, ulamHarrisAlive_append, Bool.and_eq_true] at hz'
      exact hz'.2
  · rintro ⟨u, ⟨hu_len, hu_alive⟩, w, ⟨hw_len, hw_alive⟩, rfl⟩
    refine ⟨by simp [hu_len, hw_len], ?_⟩
    rw [ulamHarrisAlive_append, Bool.and_eq_true]
    exact ⟨hu_alive, hw_alive⟩

/-- Shift-additive branching identity: `Z_{k+m}(ω) = ∑_{u ∈ L_k(ω)} Z_m(θ_u ω)`. -/
theorem ulamHarrisGenSize_add_eq_sum (ω : List ℕ → ℕ) (k m : ℕ) :
    ulamHarrisGenSize ω (k + m) =
      ∑ u ∈ ulamHarrisGenFinset ω k, ulamHarrisGenSize (ulamHarrisShift u ω) m := by
  rw [ulamHarrisGenSize_apply, ulamHarrisGenFinset_add_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ List.append_cancel_left h,
      ulamHarrisGenSize_apply]
  · intro u hu v hv huv
    refine Finset.disjoint_left.mpr fun z hzu hzv ↦ huv ?_
    simp only [Finset.mem_image] at hzu hzv
    rcases hzu with ⟨_, _, rfl⟩
    rcases hzv with ⟨_, _, heq⟩
    have hu_len : u.length = k := (mem_ulamHarrisGenFinset.mp hu).1
    have hv_len : v.length = k := (mem_ulamHarrisGenFinset.mp hv).1
    have htake := congrArg (List.take k) heq
    rw [List.take_left' hu_len, List.take_left' hv_len] at htake
    exact htake.symm

/-- Finite set of Ulam–Harris words of length `l` with all child indices strictly below `d`. -/
@[expose] def boundedWordsOfLen (d : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l + 1 => (boundedWordsOfLen d l).biUnion fun u ↦ (Finset.range d).image fun i ↦ u ++ [i]

/-- Finite set of Ulam–Harris words of length `< n` with all child indices strictly below `d`. -/
@[expose] def boundedWordsLT (d n : ℕ) : Finset (List ℕ) :=
  (Finset.range n).biUnion (boundedWordsOfLen d)

/-- Any alive generation-`l` word under a `d`-bounded configuration belongs to
`boundedWordsOfLen d l`. -/
theorem ulamHarrisGenFinset_subset_boundedWordsOfLen {ω : List ℕ → ℕ} {d : ℕ}
    (hω : ∀ u, ω u ≤ d) (l : ℕ) :
    ulamHarrisGenFinset ω l ⊆ boundedWordsOfLen d l := by
  induction l with
  | zero => simp [boundedWordsOfLen]
  | succ l ih =>
    intro z hz
    simp only [ulamHarrisGenFinset_succ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      at hz
    rcases hz with ⟨u, hu, i, hi, rfl⟩
    simp only [boundedWordsOfLen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨u, ih hu, i, lt_of_lt_of_le hi (hω u), rfl⟩

/-- On `d`-bounded configurations, `ulamHarrisGenFinset ω n` depends only on coordinates in
`boundedWordsLT d n`. -/
theorem ulamHarrisGenFinset_congr_boundedWordsLT {ω₁ ω₂ : List ℕ → ℕ} {d n : ℕ}
    (h₂ : ∀ u, ω₂ u ≤ d)
    (h : ∀ u ∈ boundedWordsLT d n, ω₁ u = ω₂ u) :
    ulamHarrisGenFinset ω₁ n = ulamHarrisGenFinset ω₂ n := by
  suffices hsub : ∀ l ≤ n, ulamHarrisGenFinset ω₁ l = ulamHarrisGenFinset ω₂ l from hsub n le_rfl
  intro l hl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ulamHarrisGenFinset_succ, ulamHarrisGenFinset_succ, ih (Nat.le_of_succ_le hl)]
    refine Finset.biUnion_congr rfl fun u hu ↦ ?_
    have hu' : u ∈ boundedWordsLT d n := Finset.mem_biUnion.mpr
      ⟨l, Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hl),
        ulamHarrisGenFinset_subset_boundedWordsOfLen h₂ l hu⟩
    rw [h u hu']

/-- On `d`-bounded configurations, `ulamHarrisGenSize ω n` depends only on coordinates in
`boundedWordsLT d n`. -/
theorem ulamHarrisGenSize_congr_boundedWordsLT {ω₁ ω₂ : List ℕ → ℕ} {d n : ℕ}
    (h₂ : ∀ u, ω₂ u ≤ d)
    (h : ∀ u ∈ boundedWordsLT d n, ω₁ u = ω₂ u) :
    ulamHarrisGenSize ω₁ n = ulamHarrisGenSize ω₂ n := by
  rw [ulamHarrisGenSize_apply, ulamHarrisGenSize_apply,
    ulamHarrisGenFinset_congr_boundedWordsLT h₂ h]

end GenerationLists

/-! ### 2. Triggering predicate and single-node BFS stopping trace -/

section BfsTrace

/-- Single-generation trigger condition at relative generation `g + 1` for a node of type `k₀`:
`a * d * m^(k₀ + g + 1) < Z_{g + 1}(ω)`. -/
@[expose] def gwTriggersAt (a : ℝ) (d : ℕ) (m : ℝ) (k₀ g : ℕ) (ω : List ℕ → ℕ) : Prop :=
  a * (d : ℝ) * m ^ (k₀ + g + 1) < (ulamHarrisGenSize ω (g + 1) : ℝ)

theorem gwTriggersAt_def (a : ℝ) (d : ℕ) (m : ℝ) (k₀ g : ℕ) (ω : List ℕ → ℕ) :
    gwTriggersAt a d m k₀ g ω ↔
      a * (d : ℝ) * m ^ (k₀ + g + 1) < (ulamHarrisGenSize ω (g + 1) : ℝ) := Iff.rfl

/-- Triggering predicate for a node of type `k₀`: there exists `g : ℕ` with
`a * d * m^(k₀ + g + 1) < Z_{g + 1}(ω)`. -/
@[expose] def gwTriggers (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) (ω : List ℕ → ℕ) : Prop :=
  ∃ g : ℕ, gwTriggersAt a d m k₀ g ω

theorem gwTriggers_def (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) (ω : List ℕ → ℕ) :
    gwTriggers a d m k₀ ω ↔ ∃ g : ℕ, gwTriggersAt a d m k₀ g ω := Iff.rfl

/-- Measurability of `{ω | gwTriggersAt a d m k₀ g ω}`. -/
theorem measurableSet_gwTriggersAt (a : ℝ) (d : ℕ) (m : ℝ) (k₀ g : ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | gwTriggersAt a d m k₀ g ω} :=
  measurableSet_lt measurable_const (measurable_from_top.comp (measurable_ulamHarrisGenSize _))

/-- Measurability of `{ω | gwTriggers a d m k₀ ω}`. -/
theorem measurableSet_gwTriggers (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | gwTriggers a d m k₀ ω} := by
  simp_rw [gwTriggers_def, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun g ↦ measurableSet_gwTriggersAt a d m k₀ g

/-- Triggering is monotone (upper set) under coordinatewise domination `ω₁ ≤ ω₂`. -/
theorem isUpperSet_gwTriggers (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) :
    IsUpperSet {ω : List ℕ → ℕ | gwTriggers a d m k₀ ω} := by
  rintro ω₁ ω₂ hle ⟨g, hg⟩
  exact ⟨g, lt_of_lt_of_le hg (Nat.cast_le.mpr (ulamHarrisGenSize_mono hle (g + 1)))⟩

/-- Witness trace of one internal node in the breadth-first exploration tree: triggering generation
`gen`, explored coordinate-value pairs `explored`, and resulting child pairs `(word, nodeType)`. -/
@[ext]
structure GWTriggerTrace : Type where
  /-- Triggering relative generation offset `g` (`Z_{g + 1} > a d m^(k₀ + g + 1)`). -/
  gen : ℕ
  /-- Finite list of `(word, offspringCount)` pairs queried up to the stopping step. -/
  explored : List (List ℕ × ℕ)
  /-- List of resulting child `(word, type)` pairs (`type ∈ {k₀ + gen, k₀ + gen + 1}`). -/
  children : List (List ℕ × ℕ)
  deriving DecidableEq

private def encodeTriggerTrace (tr : GWTriggerTrace) : ℕ × List (List ℕ × ℕ) × List (List ℕ × ℕ) :=
  (tr.gen, tr.explored, tr.children)

private lemma encodeTriggerTrace_injective : Function.Injective encodeTriggerTrace := by
  intro t₁ t₂ h
  rcases t₁ with ⟨g₁, e₁, c₁⟩
  rcases t₂ with ⟨g₂, e₂, c₂⟩
  simp only [encodeTriggerTrace, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

instance instCountableGWTriggerTrace : Countable GWTriggerTrace :=
  encodeTriggerTrace_injective.countable

instance instMeasurableSpaceGWTriggerTrace : MeasurableSpace GWTriggerTrace := ⊤

instance instDiscreteMeasurableSpaceGWTriggerTrace : DiscreteMeasurableSpace GWTriggerTrace :=
  ⟨fun _ ↦ trivial⟩

/-- Bounded-offspring condition on a trace: every queried coordinate value is `≤ d`. -/
@[expose] def GWTriggerTrace.IsBounded (d : ℕ) (tr : GWTriggerTrace) : Prop :=
  ∀ p ∈ tr.explored, p.2 ≤ d

@[simp, grind =]
theorem GWTriggerTrace.isBounded_iff (d : ℕ) (tr : GWTriggerTrace) :
    tr.IsBounded d ↔ ∀ p ∈ tr.explored, p.2 ≤ d := by rfl

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ as.toFinset := by simpa using hl.1
    simp only [List.toFinset_cons, Finset.sum_insert ha, List.map_cons, List.sum_cons, ih hl.2]

private lemma sum_map_ulamHarrisGenList (ω : List ℕ → ℕ) (g : ℕ) :
    ((ulamHarrisGenList ω g).map ω).sum = ulamHarrisGenSize ω (g + 1) := by
  classical
  rw [ulamHarrisGenSize_succ_eq_sum, ← toFinset_ulamHarrisGenList,
    list_sum_map_eq_finset_sum (nodup_ulamHarrisGenList ω g)]

private def priorPairs (ω : List ℕ → ℕ) (g : ℕ) : List (List ℕ × ℕ) :=
  (List.range g).flatMap fun l ↦ (ulamHarrisGenList ω l).map fun u ↦ (u, ω u)

private lemma mem_priorPairs {ω : List ℕ → ℕ} {g : ℕ} {p : List ℕ × ℕ} :
    p ∈ priorPairs ω g → p.1.length < g ∧ p.1 ∈ ulamHarrisGenList ω p.1.length ∧ ω p.1 = p.2 := by
  simp only [priorPairs, List.mem_flatMap, List.mem_range, List.mem_map]
  rintro ⟨l, hl, u, hu, rfl⟩
  have hlen : u.length = l := (mem_ulamHarrisGenFinset.mp (mem_ulamHarrisGenList.mp hu)).1
  exact ⟨hlen ▸ hl, hlen ▸ hu, rfl⟩

private lemma priorPairs_congr {ω₁ ω₂ : List ℕ → ℕ} (g : ℕ)
    (h : ∀ p ∈ priorPairs ω₁ g, ω₂ p.1 = p.2) :
    (∀ l ≤ g, ulamHarrisGenList ω₂ l = ulamHarrisGenList ω₁ l) ∧
      priorPairs ω₂ g = priorPairs ω₁ g := by
  have hgen : ∀ l ≤ g, ulamHarrisGenList ω₂ l = ulamHarrisGenList ω₁ l := by
    intro l hl
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [ulamHarrisGenList_succ, ulamHarrisGenList_succ, ih (Nat.le_of_succ_le hl)]
      refine List.flatMap_congr fun u hu ↦ ?_
      have hmem : (u, ω₁ u) ∈ priorPairs ω₁ g := by
        simp only [priorPairs, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨l, hl, u, hu, rfl⟩
      rw [h (u, ω₁ u) hmem]
  refine ⟨hgen, ?_⟩
  simp only [priorPairs]
  refine List.flatMap_congr fun l hl ↦ ?_
  have hlt : l < g := List.mem_range.mp hl
  rw [hgen l hlt.le]
  refine List.map_congr_left fun u hu ↦ ?_
  have hmem : (u, ω₁ u) ∈ priorPairs ω₁ g := by
    simp only [priorPairs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨l, hlt, u, hu, rfl⟩
  rw [h (u, ω₁ u) hmem]

private def bfsSplit (ω : List ℕ → ℕ) (thresh : ℝ) :
    List (List ℕ) → ℝ → List (List ℕ × ℕ) × List (List ℕ) × List (List ℕ)
  | [], _ => ([], [], [])
  | u :: us, acc =>
    let c := ω u
    let acc' := acc + (c : ℝ)
    let newChildren := (List.range c).map fun i ↦ u ++ [i]
    if thresh < acc' then
      ([(u, c)], newChildren, us)
    else
      let res := bfsSplit ω thresh us acc'
      ((u, c) :: res.1, newChildren ++ res.2.1, res.2.2)

private structure BfsSplitSpec (ω : List ℕ → ℕ) (thresh acc : ℝ)
    (L : List (List ℕ)) (res : List (List ℕ × ℕ) × List (List ℕ) × List (List ℕ)) : Prop where
  ne_nil : res.1 ≠ []
  part : L = res.1.map Prod.fst ++ res.2.2
  val : ∀ p ∈ res.1, ω p.1 = p.2
  rev_eq : res.2.1 = res.1.flatMap (fun p ↦ (List.range p.2).map fun i ↦ p.1 ++ [i])
  gt : thresh < acc + (res.2.1.length : ℝ)
  le_last : ∃ last ∈ res.1, (res.2.1.length : ℝ) ≤ thresh - acc + (last.2 : ℝ)

private lemma bfsSplit_spec (ω : List ℕ → ℕ) (thresh : ℝ) :
    ∀ (L : List (List ℕ)) (acc : ℝ),
      acc ≤ thresh →
      thresh < acc + ((L.map ω).sum : ℝ) →
      BfsSplitSpec ω thresh acc L (bfsSplit ω thresh L acc) := by
  intro L
  induction L with
  | nil =>
    intro acc hacc hlt
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero] at hlt
    exact False.elim (by linarith)
  | cons u us ih =>
    intro acc hacc hlt
    dsimp [bfsSplit]
    split_ifs with hc
    · refine ⟨by simp, rfl, fun p hp ↦ ?_, by simp, ?_, (u, ω u), List.mem_cons_self, ?_⟩
      · rcases List.mem_singleton.mp hp with rfl; rfl
      · simpa only [List.length_map, List.length_range] using hc
      · simp only [List.length_map, List.length_range]; linarith
    · push Not at hc
      have hlt_tail : thresh < acc + (ω u : ℝ) + ((us.map ω).sum : ℝ) := by
        simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_assoc] using hlt
      have hs := ih (acc + (ω u : ℝ)) hc hlt_tail
      rcases hs.le_last with ⟨last, hlast_mem, hlen_le⟩
      refine ⟨by simp, ?_, fun p hp ↦ ?_, ?_, ?_, last, List.mem_cons_of_mem _ hlast_mem, ?_⟩
      · simp [← hs.part]
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hs.val p hp'
      · simp only [List.flatMap_cons, List.append_cancel_left_eq]; exact hs.rev_eq
      · simp only [List.length_append, List.length_map, List.length_range, Nat.cast_add]
        have := hs.gt
        linarith
      · simp only [List.length_append, List.length_map, List.length_range, Nat.cast_add]
        linarith

private lemma bfsSplit_congr {ω₁ ω₂ : List ℕ → ℕ} (thresh : ℝ) :
    ∀ (L : List (List ℕ)) (acc : ℝ),
      (∀ p ∈ (bfsSplit ω₁ thresh L acc).1, ω₂ p.1 = p.2) →
      bfsSplit ω₂ thresh L acc = bfsSplit ω₁ thresh L acc := by
  intro L
  induction L with
  | nil => intro acc _; rfl
  | cons u us ih =>
    intro acc h
    have hhead : (u, ω₁ u) ∈ (bfsSplit ω₁ thresh (u :: us) acc).1 := by
      dsimp [bfsSplit]; split_ifs <;> simp
    have hu_eq : ω₂ u = ω₁ u := h (u, ω₁ u) hhead
    dsimp [bfsSplit]
    rw [hu_eq]
    split_ifs with hc
    · rfl
    · have htail : ∀ p ∈ (bfsSplit ω₁ thresh us (acc + (ω₁ u : ℝ))).1, ω₂ p.1 = p.2 := by
        intro p hp
        refine h p ?_
        dsimp [bfsSplit]
        simp only [hc, ↓reduceIte, List.mem_cons]
        exact Or.inr hp
      rw [ih (acc + (ω₁ u : ℝ)) htail]

private noncomputable def findTrigger (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) (ω : List ℕ → ℕ)
    (h : gwTriggers a d m k₀ ω) : ℕ := by
  classical
  exact Nat.find h

private lemma findTrigger_spec {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    (h : gwTriggers a d m k₀ ω) :
    gwTriggersAt a d m k₀ (findTrigger a d m k₀ ω h) ω := by
  classical
  exact Nat.find_spec h

private lemma findTrigger_min {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    (h : gwTriggers a d m k₀ ω) {l : ℕ} (hl : l < findTrigger a d m k₀ ω h) :
    ¬ gwTriggersAt a d m k₀ l ω := by
  classical
  exact Nat.find_min h hl

private lemma findTrigger_le {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    (h : gwTriggers a d m k₀ ω) {g : ℕ} (hg : gwTriggersAt a d m k₀ g ω) :
    findTrigger a d m k₀ ω h ≤ g := by
  classical
  exact Nat.find_le hg

/-- Breadth-first stopping trace at a node of type `k₀`: returns `none` if `¬ gwTriggers` and
`some tr` capturing the minimal triggering generation `tr.gen`, queried pairs `tr.explored`, and
resulting children `tr.children`. -/
def gwBfsTrace (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) (ω : List ℕ → ℕ) : Option GWTriggerTrace := by
  classical
  exact if h : gwTriggers a d m k₀ ω then
    let g := findTrigger a d m k₀ ω h
    let thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
    let L := ulamHarrisGenList ω g
    let res := bfsSplit ω thresh L 0
    let rev := res.2.1.map fun v ↦ (v, k₀ + g + 1)
    let rest := res.2.2.map fun u ↦ (u, k₀ + g)
    some ⟨g, priorPairs ω g ++ res.1, rev ++ rest⟩
  else none

private lemma gwBfsTrace_of_triggers {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    (h : gwTriggers a d m k₀ ω) :
    let g := findTrigger a d m k₀ ω h
    let thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
    let res := bfsSplit ω thresh (ulamHarrisGenList ω g) 0
    gwBfsTrace a d m k₀ ω =
      some ⟨g, priorPairs ω g ++ res.1,
        res.2.1.map (fun v ↦ (v, k₀ + g + 1)) ++ res.2.2.map (fun u ↦ (u, k₀ + g))⟩ := by
  classical
  simp [gwBfsTrace, h]

/-- `gwBfsTrace` returns `none` if and only if `¬ gwTriggers`. -/
theorem gwBfsTrace_eq_none_iff (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) (ω : List ℕ → ℕ) :
    gwBfsTrace a d m k₀ ω = none ↔ ¬ gwTriggers a d m k₀ ω := by
  classical
  simp [gwBfsTrace]

private lemma gwBfsTrace_eq_some_unpack {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω = some tr) :
    ∃ h : gwTriggers a d m k₀ ω,
      let g := findTrigger a d m k₀ ω h
      let thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
      let res := bfsSplit ω thresh (ulamHarrisGenList ω g) 0
      tr.gen = g ∧
      tr.explored = priorPairs ω g ++ res.1 ∧
      tr.children = res.2.1.map (fun v ↦ (v, k₀ + g + 1)) ++ res.2.2.map (fun u ↦ (u, k₀ + g)) ∧
      0 ≤ thresh ∧
      thresh < ((ulamHarrisGenList ω g).map ω).sum := by
  by_cases h : gwTriggers a d m k₀ ω
  · have hsome := gwBfsTrace_of_triggers h
    rw [hsome] at htr
    rcases Option.some.inj htr with rfl
    refine ⟨h, rfl, rfl, rfl, by positivity, ?_⟩
    rw [sum_map_ulamHarrisGenList]
    exact findTrigger_spec h
  · have hnone := (gwBfsTrace_eq_none_iff a d m k₀ ω).mpr h
    rw [hnone] at htr
    simp at htr

/-- Below `tr.gen`, no earlier generation triggers: if `gwBfsTrace a d m k₀ ω = some tr` and
`l < tr.gen`, then `¬ gwTriggersAt a d m k₀ l ω`. -/
theorem not_gwTriggersAt_of_lt_gen {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    {tr : GWTriggerTrace} (htr : gwBfsTrace a d m k₀ ω = some tr) {l : ℕ} (hl : l < tr.gen) :
    ¬ gwTriggersAt a d m k₀ l ω := by
  by_cases h : gwTriggers a d m k₀ ω
  · have hsome := gwBfsTrace_of_triggers h
    rw [hsome] at htr
    rcases Option.some.inj htr with rfl
    exact findTrigger_min h hl
  · have hnone := (gwBfsTrace_eq_none_iff a d m k₀ ω).mpr h
    rw [hnone] at htr
    simp at htr

/-- The trace generation `tr.gen` satisfies `gwTriggersAt a d m k₀ tr.gen ω`. -/
theorem gwTriggersAt_gen_of_eq_some {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    {tr : GWTriggerTrace} (htr : gwBfsTrace a d m k₀ ω = some tr) :
    gwTriggersAt a d m k₀ tr.gen ω := by
  by_cases h : gwTriggers a d m k₀ ω
  · have hsome := gwBfsTrace_of_triggers h
    rw [hsome] at htr
    rcases Option.some.inj htr with rfl
    exact findTrigger_spec h
  · have hnone := (gwBfsTrace_eq_none_iff a d m k₀ ω).mpr h
    rw [hnone] at htr
    simp at htr

/-- Every coordinate-value pair in `tr.explored` agrees with `ω` when
`gwBfsTrace a d m k₀ ω = some tr`. -/
theorem mem_explored_of_gwBfsTrace_eq_some {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω = some tr) :
    ∀ p ∈ tr.explored, ω p.1 = p.2 := by
  rcases gwBfsTrace_eq_some_unpack ha hm htr with ⟨h, _, hexp, _, hth0, hth⟩
  have hspec := bfsSplit_spec ω (a * (d : ℝ) * m ^ (k₀ + findTrigger a d m k₀ ω h + 1))
    (ulamHarrisGenList ω (findTrigger a d m k₀ ω h)) 0 hth0 (by simpa using hth)
  intro p hp
  rw [hexp, List.mem_append] at hp
  rcases hp with hp | hp
  · exact (mem_priorPairs hp).2.2
  · exact hspec.val p hp

/-- On any realized trace `tr = gwBfsTrace a d m k₀ ω₀`, the fiber
`{ω | gwBfsTrace a d m k₀ ω = some tr}` is the exact finite cylinder
`{ω | ∀ p ∈ tr.explored, ω p.1 = p.2}`. -/
theorem gwBfsTrace_eq_some_iff_of_realized {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (h₀ : gwBfsTrace a d m k₀ ω₀ = some tr) (ω : List ℕ → ℕ) :
    gwBfsTrace a d m k₀ ω = some tr ↔ ∀ p ∈ tr.explored, ω p.1 = p.2 := by
  refine ⟨fun h p hp ↦ mem_explored_of_gwBfsTrace_eq_some ha hm h p hp, fun hall ↦ ?_⟩
  rcases gwBfsTrace_eq_some_unpack ha hm h₀ with ⟨h, hgen, hexp, hch, hth0, hth⟩
  set g := findTrigger a d m k₀ ω₀ h
  set thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
  have hprior : ∀ p ∈ priorPairs ω₀ g, ω p.1 = p.2 := fun p hp ↦
    hall p (hexp ▸ List.mem_append_left _ hp)
  rcases priorPairs_congr g hprior with ⟨hlist, hpr_eq⟩
  have hres1 : ∀ p ∈ (bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).1, ω p.1 = p.2 :=
    fun p hp ↦ hall p (hexp ▸ List.mem_append_right _ hp)
  have hsplit_eq : bfsSplit ω thresh (ulamHarrisGenList ω g) 0 =
      bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0 := by
    rw [hlist g le_rfl]
    exact bfsSplit_congr thresh (ulamHarrisGenList ω₀ g) 0 hres1
  have hspec := bfsSplit_spec ω₀ thresh (ulamHarrisGenList ω₀ g) 0 hth0 (by simpa using hth)
  have hrev_eq : ((bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).2.1.length : ℝ) =
      ((bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).1.map (fun p ↦ ω p.1) |>.sum : ℝ) := by
    have h1 : (bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).2.1.length =
        ((bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).1.map Prod.snd).sum := by
      rw [hspec.rev_eq, List.length_flatMap]
      simp
    rw [h1]
    congr 1
    exact Nat.cast_inj.mpr (congrArg List.sum (List.map_congr_left hres1).symm)
  have hsum_le : ((bfsSplit ω₀ thresh (ulamHarrisGenList ω₀ g) 0).1.map (fun p ↦ ω p.1)).sum ≤
      ulamHarrisGenSize ω (g + 1) := by
    rw [← sum_map_ulamHarrisGenList, hlist g le_rfl]
    conv_rhs => rw [hspec.part]
    simp [List.map_append, List.sum_append, Function.comp_def]
  have htrig_g : gwTriggersAt a d m k₀ g ω := by
    rw [gwTriggersAt_def]
    have hgt := hspec.gt
    rw [zero_add, hrev_eq] at hgt
    exact lt_of_lt_of_le hgt (Nat.cast_le.mpr hsum_le)
  have hω : gwTriggers a d m k₀ ω := ⟨g, htrig_g⟩
  have hfind_eq : findTrigger a d m k₀ ω hω = g := by
    refine le_antisymm (findTrigger_le hω htrig_g) ?_
    by_contra hlt
    push Not at hlt
    have hmin := findTrigger_spec hω
    set l := findTrigger a d m k₀ ω hω
    have heq_sz : ulamHarrisGenSize ω (l + 1) = ulamHarrisGenSize ω₀ (l + 1) := by
      rw [← length_ulamHarrisGenList, ← length_ulamHarrisGenList, ulamHarrisGenList_succ,
        ulamHarrisGenList_succ, hlist l hlt.le]
      congr 1
      refine List.flatMap_congr fun u hu ↦ ?_
      have hu_mem : (u, ω₀ u) ∈ priorPairs ω₀ g := by
        simp only [priorPairs, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨l, hlt, u, hu, rfl⟩
      rw [hprior (u, ω₀ u) hu_mem]
    rw [gwTriggersAt_def, heq_sz] at hmin
    exact findTrigger_min h hlt hmin
  rw [gwBfsTrace_of_triggers hω, hfind_eq, hpr_eq, hsplit_eq]
  congr 1
  ext <;> simp [hgen, hexp, hch]

/-- Preimage `{ω | gwBfsTrace a d m k₀ ω = some tr}` is measurable in the product σ-algebra. -/
theorem measurableSet_gwBfsTrace_eq_some {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (tr : GWTriggerTrace) :
    MeasurableSet {ω : List ℕ → ℕ | gwBfsTrace a d m k₀ ω = some tr} := by
  by_cases hne : ∃ ω₀, gwBfsTrace a d m k₀ ω₀ = some tr
  · rcases hne with ⟨ω₀, h₀⟩
    have heq : {ω : List ℕ → ℕ | gwBfsTrace a d m k₀ ω = some tr} =
        ⋂ p ∈ tr.explored, {ω : List ℕ → ℕ | ω p.1 = p.2} := by
      ext ω
      simp [gwBfsTrace_eq_some_iff_of_realized ha hm h₀ ω]
    rw [heq]
    refine MeasurableSet.biInter (List.finite_toSet _).countable fun p _ ↦ ?_
    change MeasurableSet ((fun ω : List ℕ → ℕ ↦ ω p.1) ⁻¹' {p.2})
    exact (measurable_pi_apply p.1) (measurableSet_singleton p.2)
  · have heq : {ω : List ℕ → ℕ | gwBfsTrace a d m k₀ ω = some tr} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hne ⟨ω, h⟩
    rw [heq]; exact MeasurableSet.empty

/-- Preimage `{ω | gwBfsTrace a d m k₀ ω = none}` is measurable in the product σ-algebra. -/
theorem measurableSet_gwBfsTrace_eq_none (a : ℝ) (d : ℕ) (m : ℝ) (k₀ : ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | gwBfsTrace a d m k₀ ω = none} := by
  simp_rw [gwBfsTrace_eq_none_iff]
  exact (measurableSet_gwTriggers a d m k₀).compl

private lemma rev_rest_props {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) :
    (∀ c ∈ tr.children, c.2 = k₀ + tr.gen + 1 ∨ c.2 = k₀ + tr.gen) ∧
    (tr.children.map Prod.fst).Nodup ∧
    (∀ c₁ ∈ tr.children, ∀ c₂ ∈ tr.children, c₁ ≠ c₂ → ¬ (c₁.1 <+: c₂.1)) ∧
    (∀ c ∈ tr.children, ∀ p ∈ tr.explored, ∀ w : List ℕ, c.1 ++ w ≠ p.1) := by
  rcases gwBfsTrace_eq_some_unpack ha hm htr with ⟨h, hgen, hexp, hch, hth0, hth⟩
  set g := findTrigger a d m k₀ ω₀ h
  set thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
  set L := ulamHarrisGenList ω₀ g
  set res := bfsSplit ω₀ thresh L 0
  have hspec := bfsSplit_spec ω₀ thresh L 0 hth0 (by simpa using hth)
  have hL_nodup : L.Nodup := nodup_ulamHarrisGenList ω₀ g
  rw [hspec.part] at hL_nodup
  have hexp1_nodup : (res.1.map Prod.fst).Nodup := (List.nodup_append.mp hL_nodup).1
  have hrest_nodup : res.2.2.Nodup := (List.nodup_append.mp hL_nodup).2.1
  have hdisj_er : List.Disjoint (res.1.map Prod.fst) res.2.2 :=
    List.disjoint_left.mpr fun x hx₁ hx₂ ↦ (List.nodup_append.mp hL_nodup).2.2 x hx₁ x hx₂ rfl
  have hlen_res1 : ∀ p ∈ res.1, p.1.length = g := fun p hp ↦ by
    have hpL : p.1 ∈ L := hspec.part ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
    exact (mem_ulamHarrisGenFinset.mp (mem_ulamHarrisGenList.mp hpL)).1
  have hlen_rest : ∀ u ∈ res.2.2, u.length = g := fun u hu ↦ by
    have huL : u ∈ L := hspec.part ▸ List.mem_append_right _ hu
    exact (mem_ulamHarrisGenFinset.mp (mem_ulamHarrisGenList.mp huL)).1
  have hrev_eq_flat : res.2.1 = res.1.flatMap (fun p ↦ (List.range p.2).map fun i ↦ p.1 ++ [i]) :=
    hspec.rev_eq
  have hlen_rev : ∀ v ∈ res.2.1, v.length = g + 1 := fun v hv ↦ by
    rw [hrev_eq_flat, List.mem_flatMap] at hv
    rcases hv with ⟨p, hp, hv'⟩
    rcases List.mem_map.mp hv' with ⟨i, _, rfl⟩
    simp [hlen_res1 p hp]
  have hrev_nodup : res.2.1.Nodup := by
    rw [hrev_eq_flat, List.nodup_flatMap]
    refine ⟨fun p _ ↦ (List.nodup_range).map fun _ _ heq ↦ List.singleton_inj.mp
      (List.append_cancel_left heq), ?_⟩
    have hpair_res : res.1.Pairwise (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1) := List.pairwise_map.mp hexp1_nodup
    exact hpair_res.imp fun {p₁ p₂} hfst ↦ List.disjoint_left.mpr fun v hv₁ hv₂ ↦ hfst <| by
      rcases List.mem_map.mp hv₁ with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hv₂ with ⟨j, _, heq⟩
      simpa using (congrArg List.dropLast heq).symm
  have hchild_types : ∀ c ∈ tr.children, c.2 = k₀ + tr.gen + 1 ∨ c.2 = k₀ + tr.gen := by
    intro c hc
    rw [hch, List.mem_append, List.mem_map, List.mem_map] at hc
    rcases hc with ⟨v, _, rfl⟩ | ⟨u, _, rfl⟩ <;> simp [hgen]
  have hch_fst_nodup : (tr.children.map Prod.fst).Nodup := by
    rw [hch, List.map_append, List.map_map, List.map_map]
    simp only [Function.comp_def, List.map_id']
    refine List.nodup_append.mpr ⟨hrev_nodup, hrest_nodup, fun x h1 y h2 heq ↦ ?_⟩
    subst heq
    have hl1 := hlen_rev x h1
    have hl2 := hlen_rest x h2
    omega
  have hpf : ∀ c₁ ∈ tr.children, ∀ c₂ ∈ tr.children, c₁ ≠ c₂ → ¬ (c₁.1 <+: c₂.1) := by
    intro c₁ hc₁ c₂ hc₂ hne hpref
    rw [hch, List.mem_append, List.mem_map, List.mem_map] at hc₁ hc₂
    rcases hc₁ with ⟨v₁, hv₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩ <;>
      rcases hc₂ with ⟨v₂, hv₂, rfl⟩ | ⟨u₂, hu₂, rfl⟩
    · have heq := List.IsPrefix.eq_of_length hpref ((hlen_rev v₁ hv₁).trans (hlen_rev v₂ hv₂).symm)
      exact hne (congrArg (fun v ↦ (v, k₀ + g + 1)) heq)
    · have hl1 := hlen_rev v₁ hv₁
      have hl2 := hlen_rest u₂ hu₂
      have hle := hpref.length_le
      dsimp only at hle
      omega
    · rw [hrev_eq_flat, List.mem_flatMap] at hv₂
      rcases hv₂ with ⟨p, hp, hv₂'⟩
      rcases List.mem_map.mp hv₂' with ⟨i, _, rfl⟩
      have hlen_p : p.1.length = g := hlen_res1 p hp
      have hlen_u1 : u₁.length = g := hlen_rest u₁ hu₁
      rcases hpref with ⟨w, hw⟩
      have hw_len : w.length = 1 := by
        have hlen := congrArg List.length hw
        dsimp only at hlen
        rw [List.length_append, List.length_append, List.length_singleton, hlen_u1, hlen_p] at hlen
        omega
      cases w with
      | nil => simp at hw_len
      | cons b bs =>
        cases bs with
        | nil =>
          have heq_p : u₁ = p.1 := by simpa using congrArg List.dropLast hw
          exact hdisj_er (List.mem_map_of_mem hp) (heq_p ▸ hu₁)
        | cons _ _ => simp at hw_len
    · have heq :=
        List.IsPrefix.eq_of_length hpref ((hlen_rest u₁ hu₁).trans (hlen_rest u₂ hu₂).symm)
      exact hne (congrArg (fun u ↦ (u, k₀ + g)) heq)
  have hdisj_exp : ∀ c ∈ tr.children, ∀ p ∈ tr.explored, ∀ w : List ℕ, c.1 ++ w ≠ p.1 := by
    intro c hc p hp w heq
    rw [hexp, List.mem_append] at hp
    rw [hch, List.mem_append, List.mem_map, List.mem_map] at hc
    have hlen_c : g ≤ c.1.length := by
      rcases hc with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
      · dsimp only; exact Nat.le_of_succ_le (hlen_rev v hv).ge
      · dsimp only; exact (hlen_rest u hu).ge
    rcases hp with hp | hp
    · have hp_lt := (mem_priorPairs hp).1
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append] at hlen_eq
      omega
    · have hp_len := hlen_res1 p hp
      rcases hc with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
      · have hv_len := hlen_rev v hv
        have hlen_eq := congrArg List.length heq
        dsimp only at hlen_eq
        simp only [List.length_append] at hlen_eq
        omega
      · have hu_len := hlen_rest u hu
        have hlen_eq := congrArg List.length heq
        dsimp only at hlen_eq
        simp only [List.length_append] at hlen_eq
        have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst hw0
        simp only [List.append_nil] at heq
        exact hdisj_er (heq ▸ List.mem_map_of_mem hp) hu
  exact ⟨hchild_types, hch_fst_nodup, hpf, hdisj_exp⟩

/-- Every child in `tr.children` has type `k₀ + tr.gen + 1` or `k₀ + tr.gen`. -/
theorem child_type_mem_of_gwBfsTrace {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) :
    ∀ c ∈ tr.children, c.2 = k₀ + tr.gen + 1 ∨ c.2 = k₀ + tr.gen :=
  (rev_rest_props ha hm htr).1

/-- Child words in `tr.children` are duplicate-free. -/
theorem children_nodup_fst_of_gwBfsTrace {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) :
    (tr.children.map Prod.fst).Nodup :=
  (rev_rest_props ha hm htr).2.1

/-- Distinct children in `tr.children` are pairwise prefix-free. -/
theorem children_prefixFree_of_gwBfsTrace {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) :
    ∀ c₁ ∈ tr.children, ∀ c₂ ∈ tr.children, c₁ ≠ c₂ → ¬ (c₁.1 <+: c₂.1) :=
  (rev_rest_props ha hm htr).2.2.1

/-- No word inside any child subtree belongs to `tr.explored`. -/
theorem children_disjoint_explored_of_gwBfsTrace {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) :
    ∀ c ∈ tr.children, ∀ p ∈ tr.explored, ∀ w : List ℕ, c.1 ++ w ≠ p.1 :=
  (rev_rest_props ha hm htr).2.2.2

private lemma sum_nat_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun x ↦ (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Exact generation-`s` size decomposition across `tr.children` whenever `tr.gen + 1 ≤ s`. -/
theorem children_gen_partition_of_gwBfsTrace {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω = some tr) {s : ℕ} (hs : tr.gen + 1 ≤ s) :
    ulamHarrisGenSize ω s =
      (tr.children.map fun c ↦ ulamHarrisGenSize (ulamHarrisShift c.1 ω) (k₀ + s - c.2)).sum := by
  classical
  rcases gwBfsTrace_eq_some_unpack ha hm htr with ⟨h, hgen, _, hch, hth0, hth⟩
  set g := findTrigger a d m k₀ ω h
  set thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
  set L := ulamHarrisGenList ω g
  set res := bfsSplit ω thresh L 0
  have hspec := bfsSplit_spec ω thresh L 0 hth0 (by simpa using hth)
  have hs_g : g + 1 ≤ s := hgen ▸ hs
  have hs_decomp : s = g + (s - g) := (Nat.add_sub_cancel' (Nat.le_of_succ_le hs_g)).symm
  have hpart1 : ulamHarrisGenSize ω s =
      ∑ u ∈ ulamHarrisGenFinset ω g, ulamHarrisGenSize (ulamHarrisShift u ω) (s - g) := by
    conv_lhs => rw [hs_decomp]
    exact ulamHarrisGenSize_add_eq_sum ω g (s - g)
  rw [hpart1, ← toFinset_ulamHarrisGenList,
    list_sum_map_eq_finset_sum (nodup_ulamHarrisGenList ω g)]
  change (L.map fun u ↦ ulamHarrisGenSize (ulamHarrisShift u ω) (s - g)).sum = _
  conv_lhs => rw [hspec.part]
  simp only [List.map_append, List.sum_append, hch, List.map_map]
  have hrest_eq : (res.2.2.map ((fun c : List ℕ × ℕ ↦
      ulamHarrisGenSize (ulamHarrisShift c.1 ω) (k₀ + s - c.2)) ∘ fun u ↦ (u, k₀ + g))).sum =
      (res.2.2.map fun u ↦ ulamHarrisGenSize (ulamHarrisShift u ω) (s - g)).sum := by
    congr 1
    refine List.map_congr_left fun u _ ↦ ?_
    simp only [Function.comp_apply]
    rw [show k₀ + s - (k₀ + g) = s - g by omega]
  have hrev_eq : (res.2.1.map ((fun c : List ℕ × ℕ ↦
      ulamHarrisGenSize (ulamHarrisShift c.1 ω) (k₀ + s - c.2)) ∘ fun v ↦ (v, k₀ + g + 1))).sum =
      ((res.1.map Prod.fst).map fun u ↦ ulamHarrisGenSize (ulamHarrisShift u ω) (s - g)).sum := by
    have hflat : res.2.1.map ((fun c : List ℕ × ℕ ↦
        ulamHarrisGenSize (ulamHarrisShift c.1 ω) (k₀ + s - c.2)) ∘ fun v ↦ (v, k₀ + g + 1)) =
        res.1.flatMap fun p ↦ (List.range p.2).map fun i ↦
          ulamHarrisGenSize (ulamHarrisShift (p.1 ++ [i]) ω) (s - (g + 1)) := by
      rw [hspec.rev_eq, List.map_flatMap]
      refine List.flatMap_congr fun p _ ↦ ?_
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, show k₀ + s - (k₀ + g + 1) = s - (g + 1) by omega]
    rw [hflat, sum_nat_flatMap, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp ↦ ?_
    have hsg : s - g = (s - (g + 1)) + 1 := by omega
    have hpu : ω p.1 = p.2 := hspec.val p hp
    simp only [Function.comp_apply]
    rw [hsg, ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift (ulamHarrisShift p.1 ω) (s - (g + 1)),
      ulamHarrisShift_apply, List.append_nil, hpu,
      ← list_sum_map_eq_finset_sum List.nodup_range, List.toFinset_range]
    congr 1
    funext i
    rw [← ulamHarrisShift_append]
  dsimp only [res] at hrest_eq hrev_eq ⊢
  rw [hrest_eq, hrev_eq, List.map_map, add_comm]

/-- Bounded-offspring weight sum inequality over the children of a realized bounded trace `tr`:
any nonnegative weight function `f : ℕ → ℝ` sums over `tr.children` to at most
`(a * d * m^(k₀ + tr.gen + 1) + d) * f (k₀ + tr.gen + 1) + (a * d * m^(k₀ + tr.gen)) *
f (k₀ + tr.gen)`. -/
theorem sum_children_weight_le_of_isBounded {a : ℝ} {d : ℕ} {m : ℝ} {k₀ : ℕ} {ω₀ : List ℕ → ℕ}
    {tr : GWTriggerTrace} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (htr : gwBfsTrace a d m k₀ ω₀ = some tr) (hbdd : tr.IsBounded d)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (tr.children.map fun c ↦ f c.2).sum ≤
      (a * (d : ℝ) * m ^ (k₀ + tr.gen + 1) + (d : ℝ)) * f (k₀ + tr.gen + 1) +
        (a * (d : ℝ) * m ^ (k₀ + tr.gen)) * f (k₀ + tr.gen) := by
  rcases gwBfsTrace_eq_some_unpack ha hm htr with ⟨h, hgen, hexp, hch, hth0, hth⟩
  set g := findTrigger a d m k₀ ω₀ h
  set thresh := a * (d : ℝ) * m ^ (k₀ + g + 1)
  set L := ulamHarrisGenList ω₀ g
  set res := bfsSplit ω₀ thresh L 0
  have hspec := bfsSplit_spec ω₀ thresh L 0 hth0 (by simpa using hth)
  rcases hspec.le_last with ⟨last, hlast_mem, hrev_len_le⟩
  have hlast_le : last.2 ≤ d := hbdd last (hexp ▸ List.mem_append_right _ hlast_mem)
  have hrev_bound : (res.2.1.length : ℝ) ≤ thresh + (d : ℝ) := by
    have hsub : thresh - 0 + (last.2 : ℝ) ≤ thresh + (d : ℝ) := by
      linarith [Nat.cast_le (α := ℝ).mpr hlast_le]
    exact hrev_len_le.trans hsub
  have hrest_bound : (res.2.2.length : ℝ) ≤ a * (d : ℝ) * m ^ (k₀ + g) := by
    cases hg : g with
    | zero =>
      have hlenL : L.length = 1 := by simp [L, hg]
      have hne : res.1 ≠ [] := hspec.ne_nil
      have hlen_split : L.length = res.1.length + res.2.2.length := by
        conv_lhs => rw [hspec.part, List.length_append, List.length_map]
      have hlen_pos : 1 ≤ res.1.length := List.length_pos_iff.mpr hne
      have hrest0 : res.2.2.length = 0 := by omega
      rw [hrest0, Nat.cast_zero]
      positivity
    | succ g' =>
      have hlt : g' < g := by omega
      have hnt := findTrigger_min h hlt
      rw [gwTriggersAt_def, not_lt] at hnt
      have hlen_le : res.2.2.length ≤ L.length := by
        have hpart := congrArg List.length hspec.part
        dsimp only [res, L] at hpart ⊢
        rw [List.length_append, List.length_map] at hpart
        omega
      have hsz : (L.length : ℝ) = (ulamHarrisGenSize ω₀ (g' + 1) : ℝ) := by
        rw [← hg, length_ulamHarrisGenList]
      have h1 : (res.2.2.length : ℝ) ≤ a * (d : ℝ) * m ^ (k₀ + g' + 1) :=
        (Nat.cast_le.mpr hlen_le).trans (hsz ▸ hnt)
      simpa [hg, Nat.add_assoc] using h1
  rw [hch, List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((res.2.1.map ((fun c : List ℕ × ℕ ↦ f c.2) ∘ fun v ↦ (v, k₀ + g + 1))).sum) =
      (res.2.1.length : ℝ) * f (k₀ + g + 1) := by
    simp [Function.comp_def, nsmul_eq_mul]
  have h2 : ((res.2.2.map ((fun c : List ℕ × ℕ ↦ f c.2) ∘ fun u ↦ (u, k₀ + g))).sum) =
      (res.2.2.length : ℝ) * f (k₀ + g) := by
    simp [Function.comp_def, nsmul_eq_mul]
  rw [h1, h2, ← hgen]
  have h3 := mul_le_mul_of_nonneg_right hrev_bound (hf (k₀ + g + 1))
  have h4 := mul_le_mul_of_nonneg_right hrest_bound (hf (k₀ + g))
  dsimp [thresh] at h3
  rw [← hgen] at h3 h4
  linarith

end BfsTrace

end Papers.arxiv_2307_07241

