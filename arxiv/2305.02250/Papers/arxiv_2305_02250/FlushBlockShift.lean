module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière,
   "On linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.NuTamari.Tree

/-!
# Bottom-$k$ Block-Commutation and Down-Flushing Maximality Engine

This module develops the finite-set `botK` / `forbStep` algebra, multi-step block commutation
engine, and right-to-left down-flushing compatibility and maximality criteria for column-vector
and reduced-column-vector vertical flushing in Ceballos and Chenevière, *"On linear intervals in
the alt $\nu$-Tamari lattices"* (`arXiv:2305.02250v1`):

- **Bottom-$k$ selection (`botK`) and forbidden-row step (`forbStep`)**: uniqueness, `sdiff`
  concatenation (`botK_union_botK_sdiff`, `sdiff_botK_sdiff`, `botK_sdiff_botK`), nested slices
  (`botK_botK_of_le`, `botK_sdiff_botK_of_add_le`), and threshold splits (`botK_union_of_le_lt`,
  `forbStep_botK_eq`, `forbStep_botK_union_of_le_lt`, `forbStep_nonRel_union_botK`).
- **Multi-step block commutation (`blockColSlice`, `blockSweepForb`, `blockBotForb`)**: syntactic
  `r₀`-independence on `{0..a}`, validity equivalence `blockBeforeValid_iff_blockAfterValid`, exit
  commutation (`blockBeforeExitForb_eq_blockAfterExitForb_empty`, `blockAfterExitForb_eq`), and
  explicit red-path shift and occupied-set identities (`blockCommutation_redPath_shift`).
- **Down-flushing compatibility & maximality (`sliceForb`, `sliceNodes`)**: pairwise
  $\nu$-compatibility (`isPairwiseNuCompatible_sliceNodes`) and maximality criteria
  (`isMaximalCompatible_sliceNodes_of_card_eq`, `isMaximalCompatible_sliceNodes_of_nonRel_rel`,
  `isMaximalCompatible_unreducedFlush`, `isMaximalCompatible_reducedFlush`).

## Main declarations

- `Papers.arxiv_2305_02250.botK`, `Papers.arxiv_2305_02250.forbStep`,
  `Papers.arxiv_2305_02250.botK_union_botK_sdiff`,
  `Papers.arxiv_2305_02250.forbStep_botK_union_of_le_lt`,
  `Papers.arxiv_2305_02250.forbStep_nonRel_union_botK`.
- `Papers.arxiv_2305_02250.blockColSlice`, `Papers.arxiv_2305_02250.blockSweepForb`,
  `Papers.arxiv_2305_02250.blockBotForb`, `Papers.arxiv_2305_02250.blockSweepValid_iff`,
  `Papers.arxiv_2305_02250.blockBeforeValid_iff_blockAfterValid`,
  `Papers.arxiv_2305_02250.blockBeforeExitForb_eq_blockAfterExitForb_empty`,
  `Papers.arxiv_2305_02250.blockCommutation_redPath_shift`.
- `Papers.arxiv_2305_02250.sliceForb`, `Papers.arxiv_2305_02250.sliceNodes`,
  `Papers.arxiv_2305_02250.isPairwiseNuCompatible_sliceNodes`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_unreducedFlush`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_reducedFlush`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`):
- , :
  `Papers.arxiv_2305_02250.botK`, `Papers.arxiv_2305_02250.forbStep`,
  `Papers.arxiv_2305_02250.isPairwiseNuCompatible_sliceNodes`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_sliceNodes_of_card_eq`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_sliceNodes_of_nonRel_rel`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_unreducedFlush`,
  `Papers.arxiv_2305_02250.isMaximalCompatible_reducedFlush`.
- , ,
  , :
  `Papers.arxiv_2305_02250.botK_union_botK_sdiff`,
  `Papers.arxiv_2305_02250.forbStep_nonRel_union_botK`,
  `Papers.arxiv_2305_02250.blockSweepForb_eq_of_valid`,
  `Papers.arxiv_2305_02250.blockBeforeValid_iff_blockAfterValid`,
  `Papers.arxiv_2305_02250.blockBeforeExitForb_eq_blockAfterExitForb_empty`,
  `Papers.arxiv_2305_02250.blockAfterExitForb_eq`,
  `Papers.arxiv_2305_02250.blockCommutation_redPath_shift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Bottom-$k$ Selection and Forbidden-Step Split Algebra -/

section BotK

/-- Select the `k` smallest elements of a finite set `s : Finset ℕ`. -/
def botK (s : Finset ℕ) (k : ℕ) : Finset ℕ := s.filter fun x ↦ (s.filter (· < x)).card < k

/-- Definitional expansion of `botK`. -/
theorem botK_def (s : Finset ℕ) (k : ℕ) :
    botK s k = s.filter fun x ↦ (s.filter (· < x)).card < k := rfl

@[simp, grind =] theorem mem_botK {s : Finset ℕ} {k x : ℕ} :
    x ∈ botK s k ↔ x ∈ s ∧ (s.filter (· < x)).card < k := by rw [botK_def, mem_filter]

@[simp, grind =] theorem botK_zero (s : Finset ℕ) : botK s 0 = ∅ := by ext x; simp

@[simp, grind =] theorem botK_empty (k : ℕ) : botK ∅ k = ∅ := by ext x; simp

/-- `botK s k` is always a subset of `s`. -/
theorem botK_subset (s : Finset ℕ) (k : ℕ) : botK s k ⊆ s := filter_subset _ _

/-- `botK s` is monotone in the count argument `k`. -/
theorem botK_mono_right (s : Finset ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : botK s k₁ ⊆ botK s k₂ :=
  fun _ hx ↦ mem_botK.mpr ⟨(mem_botK.mp hx).1, (mem_botK.mp hx).2.trans_le hk⟩

/-- When `s.card ≤ k`, `botK s k` equals all of `s`. -/
theorem botK_eq_self_of_card_le {s : Finset ℕ} {k : ℕ} (hk : s.card ≤ k) : botK s k = s := by
  refine Subset.antisymm (botK_subset s k) fun x hx ↦ mem_botK.mpr ⟨hx, ?_⟩
  have hsub : s.filter (· < x) ⊆ s.erase x :=
    fun z hz ↦ mem_erase.mpr ⟨(mem_filter.mp hz).2.ne, (mem_filter.mp hz).1⟩
  exact (card_le_card hsub).trans_lt ((card_erase_lt_of_mem hx).trans_le hk)

/-- Every element of `botK s k` is strictly smaller than every element of `s \ botK s k`. -/
theorem gt_of_mem_botK_of_mem_sdiff {s : Finset ℕ} {k x y : ℕ}
    (hx : x ∈ botK s k) (hy : y ∈ s \ botK s k) : x < y := by
  rw [mem_botK] at hx; rw [mem_sdiff, mem_botK] at hy; by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hyx
  · exact hy.2 hx
  · exact hy.2 ⟨hy.1, (card_le_card fun z hz ↦ by
      rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hyx⟩).trans_lt hx.2⟩

/-- `botK s k` is downward-closed inside `s`. -/
theorem mem_botK_of_lt {s : Finset ℕ} {k x y : ℕ} (hy : y ∈ botK s k) (hx : x ∈ s)
    (hxy : x < y) : x ∈ botK s k := by
  by_contra hnot
  exact absurd (gt_of_mem_botK_of_mem_sdiff hy (mem_sdiff.mpr ⟨hx, hnot⟩)) (not_lt_of_gt hxy)

private lemma filter_gt_eq_insert_min' {s : Finset ℕ} (hne : s.Nonempty) {x : ℕ}
    (hxS : x ∈ s) (hxM : x ≠ s.min' hne) :
    s.filter (· < x) = insert (s.min' hne) ((s.erase (s.min' hne)).filter (· < x)) := by
  have hlt := lt_of_le_of_ne (s.min'_le x hxS) hxM.symm
  ext z; simp only [mem_filter, mem_insert, mem_erase]
  exact ⟨fun ⟨hzS, hzx⟩ ↦ if hzM : z = s.min' hne then Or.inl hzM else Or.inr ⟨⟨hzM, hzS⟩, hzx⟩,
    fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨s.min'_mem hne, hlt⟩) fun ⟨⟨_, hzS⟩, hzx⟩ ↦ ⟨hzS, hzx⟩⟩

private lemma erase_min'_botK (s : Finset ℕ) (hne : s.Nonempty) (k : ℕ) :
    (botK s (k + 1)).erase (s.min' hne) = botK (s.erase (s.min' hne)) k := by
  ext x; simp only [mem_erase, mem_botK]
  refine ⟨fun ⟨hxM, hxS, hc⟩ ↦ ⟨⟨hxM, hxS⟩, ?_⟩, fun ⟨⟨hxM, hxS⟩, hc⟩ ↦ ⟨hxM, hxS, ?_⟩⟩
  · rw [filter_gt_eq_insert_min' hne hxS hxM, card_insert_of_notMem (by simp)] at hc
    exact Nat.lt_of_succ_lt_succ hc
  · rw [filter_gt_eq_insert_min' hne hxS hxM, card_insert_of_notMem (by simp)]
    exact Nat.succ_lt_succ hc

/-- When `k ≤ s.card`, `botK s k` has cardinality `k`. -/
theorem card_botK {s : Finset ℕ} {k : ℕ} (hk : k ≤ s.card) : (botK s k).card = k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hm_mem : s.min' hne ∈ botK s (k + 1) := mem_botK.mpr ⟨s.min'_mem hne, by
      rw [show s.filter (· < s.min' hne) = ∅ by
        ext z; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
        exact s.min'_le z, card_empty]; exact Nat.succ_pos _⟩
    have hih := ih (by rw [card_erase_of_mem (s.min'_mem hne)]; omega)
    rw [← erase_min'_botK s hne k, card_erase_of_mem hm_mem] at hih
    have := Finset.card_pos.mpr ⟨_, hm_mem⟩; omega

/-- General cardinality formula `(botK s k).card = min k s.card`. -/
theorem card_botK_eq_min (s : Finset ℕ) (k : ℕ) : (botK s k).card = min k s.card := by
  by_cases hk : k ≤ s.card
  · rw [min_eq_left hk, card_botK hk]
  · rw [min_eq_right (by omega), botK_eq_self_of_card_le (by omega)]

@[simp] theorem card_sdiff_botK (s : Finset ℕ) (k : ℕ) : (s \ botK s k).card = s.card - k := by
  have hcs := card_sdiff_add_card_eq_card (botK_subset s k)
  rw [card_botK_eq_min] at hcs; omega

/-- If `1 ≤ k` and `k ≤ s.card`, then `botK s k` is nonempty. -/
theorem botK_nonempty {s : Finset ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ s.card) :
    (botK s k).Nonempty := Finset.card_pos.mp (by rw [card_botK hk2]; exact hk1)

/-- Uniqueness of `botK`: any `k`-element `t ⊆ s` lying strictly below `s \ t` is `botK s k`. -/
theorem eq_botK_of_subset_of_card_of_lt {s t : Finset ℕ} {k : ℕ}
    (ht_sub : t ⊆ s) (ht_card : t.card = k) (hlt : ∀ x ∈ t, ∀ y ∈ s \ t, x < y) :
    t = botK s k := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ mem_botK.mpr ⟨ht_sub hx, ?_⟩)
    (by rw [card_botK (ht_card ▸ card_le_card ht_sub), ht_card])
  have hsub : s.filter (· < x) ⊆ t.erase x := fun y hy ↦ by
    rw [mem_filter] at hy; refine mem_erase.mpr ⟨hy.2.ne, by_contra fun hn ↦ ?_⟩
    exact absurd (hlt x hx y (mem_sdiff.mpr ⟨hy.1, hn⟩)) (not_lt_of_gt hy.2)
  have := Finset.card_pos.mpr ⟨x, hx⟩
  exact (card_le_card hsub).trans_lt (by rw [card_erase_of_mem hx, ht_card]; omega)

/-- Concatenation of `botK` across set difference: `botK U r ∪ botK (U \ botK U r) s =
botK U (r + s)`. -/
theorem botK_union_botK_sdiff (U : Finset ℕ) (r s : ℕ) :
    botK U r ∪ botK (U \ botK U r) s = botK U (r + s) := by
  by_cases hrs : r + s ≤ U.card
  · have hdisj : Disjoint (botK U r) (botK (U \ botK U r) s) :=
      Disjoint.mono_right (botK_subset _ _) disjoint_sdiff_self_right
    refine eq_botK_of_subset_of_card_of_lt
      (union_subset (botK_subset U r) ((botK_subset _ _).trans sdiff_subset))
      (by rw [card_union_of_disjoint hdisj, card_botK (by omega),
            card_botK (by rw [card_sdiff_botK]; omega)]) fun x hx y hy ↦ ?_
    rw [mem_sdiff, mem_union, not_or] at hy
    exact (mem_union.mp hx).elim
      (fun hxr ↦ gt_of_mem_botK_of_mem_sdiff hxr (mem_sdiff.mpr ⟨hy.1, hy.2.1⟩))
      (fun hxs ↦ gt_of_mem_botK_of_mem_sdiff hxs
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy.1, hy.2.1⟩, hy.2.2⟩))
  · by_cases hr : U.card ≤ r
    · simp [botK_eq_self_of_card_le hr, botK_eq_self_of_card_le (show U.card ≤ r + s by omega)]
    · rw [botK_eq_self_of_card_le (s := U \ botK U r) (by rw [card_sdiff_botK]; omega),
        union_sdiff_of_subset (botK_subset U r), botK_eq_self_of_card_le (by omega)]

/-- Iterated complement after two `botK` selections equals removing `botK U (r + s)`. -/
theorem sdiff_botK_sdiff (U : Finset ℕ) (r s : ℕ) :
    (U \ botK U r) \ botK (U \ botK U r) s = U \ botK U (r + s) := by
  rw [← botK_union_botK_sdiff U r s]; ext x; simp only [mem_sdiff, mem_union]; tauto

/-- Difference of nested `botK` slices `botK U (r + s) \ botK U r` is `botK (U \ botK U r) s`. -/
theorem botK_sdiff_botK (U : Finset ℕ) (r s : ℕ) :
    botK U (r + s) \ botK U r = botK (U \ botK U r) s := by
  rw [← botK_union_botK_sdiff U r s]
  exact union_sdiff_cancel_left (Disjoint.mono_right (botK_subset _ _) disjoint_sdiff_self_right)

/-- Overlapping union identity: for `1 ≤ k`, `botK U (M + 1) ∪ botK (U \ botK U M) k =
botK U (M + k)`. -/
theorem botK_succ_union_botK_sdiff (U : Finset ℕ) (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    botK U (M + 1) ∪ botK (U \ botK U M) k = botK U (M + k) := by
  refine Subset.antisymm (union_subset (botK_mono_right U (by omega)) ?_) ?_
  · rw [← botK_union_botK_sdiff U M k]; exact subset_union_right
  · rw [← botK_union_botK_sdiff U M k]
    exact union_subset_union_left (botK_mono_right U (Nat.le_succ M))

/-- Nested `botK`: for `r ≤ M`, taking the bottom `r` elements of `botK U M` gives `botK U r`. -/
theorem botK_botK_of_le (U : Finset ℕ) {r M : ℕ} (hrM : r ≤ M) :
    botK (botK U M) r = botK U r := by
  by_cases hr : r ≤ U.card
  · refine (eq_botK_of_subset_of_card_of_lt (botK_mono_right U hrM) (card_botK hr)
      fun x hx y hy ↦ gt_of_mem_botK_of_mem_sdiff hx
        (mem_sdiff.mpr ⟨botK_subset U M (mem_sdiff.mp hy).1, (mem_sdiff.mp hy).2⟩)).symm
  · have hU : U.card ≤ r := by omega
    rw [botK_eq_self_of_card_le (hU.trans hrM), botK_eq_self_of_card_le hU]

/-- Sub-slice inside `botK U M`: when `S + k ≤ M`, `botK (botK U M \ botK (botK U M) S) k` agrees
with `botK (U \ botK U S) k`. -/
theorem botK_sdiff_botK_of_add_le (U : Finset ℕ) {S k M : ℕ} (h : S + k ≤ M) :
    botK (botK U M \ botK (botK U M) S) k = botK (U \ botK U S) k := by
  rw [botK_botK_of_le U (by omega : S ≤ M), ← (by omega : S + (M - S) = M),
    botK_sdiff_botK U S (M - S), botK_botK_of_le (U \ botK U S) (by omega)]

/-- Threshold split for `botK (B ∪ U) k` when `B` lies `≤ a` and `U` lies `> a`. -/
theorem botK_union_of_le_lt {B U : Finset ℕ} {a : ℕ} (hB : ∀ x ∈ B, x ≤ a)
    (hU : ∀ y ∈ U, a < y) (k : ℕ) :
    botK (B ∪ U) k = if k ≤ B.card then botK B k else B ∪ botK U (k - B.card) := by
  have hdisj : Disjoint B U := disjoint_left.mpr fun z hzB hzU ↦ not_lt_of_ge (hB z hzB) (hU z hzU)
  have hfB : ∀ z ∈ B, (B ∪ U).filter (· < z) = B.filter (· < z) := fun z hzB ↦ by
    ext w; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hw, hwz⟩ ↦ ⟨hw.elim id fun hwU ↦
      absurd (hwz.trans_le (hB z hzB)) (not_lt_of_ge (hU w hwU).le), hwz⟩,
      fun ⟨hw, hwz⟩ ↦ ⟨Or.inl hw, hwz⟩⟩
  have hfU : ∀ z ∈ U, (B ∪ U).filter (· < z) = B ∪ U.filter (· < z) := fun z hzU ↦ by
    ext w; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hw, hwz⟩ ↦ hw.elim Or.inl fun hwU ↦ Or.inr ⟨hwU, hwz⟩,
      fun h ↦ h.elim (fun hwB ↦ ⟨Or.inl hwB, (hB w hwB).trans_lt (hU z hzU)⟩)
        fun ⟨hwU, hwz⟩ ↦ ⟨Or.inr hwU, hwz⟩⟩
  have hdisjF : ∀ z, Disjoint B (U.filter (· < z)) :=
    fun _ ↦ Disjoint.mono_right (filter_subset _ _) hdisj
  ext z; by_cases hk : k ≤ B.card
  · rw [ite_eq_left hk, mem_botK, mem_botK, mem_union]
    refine ⟨?_, fun ⟨hzB, hlt⟩ ↦ by rw [hfB z hzB]; exact ⟨Or.inl hzB, hlt⟩⟩
    rintro ⟨hzB | hzU, hlt⟩
    · rw [hfB z hzB] at hlt; exact ⟨hzB, hlt⟩
    · rw [hfU z hzU, card_union_of_disjoint (hdisjF z)] at hlt; omega
  · rw [ite_eq_right hk]; simp only [mem_botK, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨hzB | hzU, hlt⟩
      · exact Or.inl hzB
      · rw [hfU z hzU, card_union_of_disjoint (hdisjF z)] at hlt; exact Or.inr ⟨hzU, by omega⟩
    · rintro (hzB | ⟨hzU, hlt⟩)
      · refine ⟨Or.inl hzB, ?_⟩; rw [hfB z hzB]
        have hsub : B.filter (· < z) ⊆ B.erase z :=
          fun w hw ↦ mem_erase.mpr ⟨(mem_filter.mp hw).2.ne, (mem_filter.mp hw).1⟩
        have := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hzB); omega
      · refine ⟨Or.inr hzU, ?_⟩; rw [hfU z hzU, card_union_of_disjoint (hdisjF z)]; omega

/-- Rows newly forbidden after placing `chosen`: all elements strictly below its maximum. -/
def forbStep (chosen : Finset ℕ) : Finset ℕ :=
  if hne : chosen.Nonempty then chosen.erase (chosen.max' hne) else ∅

/-- Definitional expansion of `forbStep`. -/
theorem forbStep_def (chosen : Finset ℕ) :
    forbStep chosen = if hne : chosen.Nonempty then chosen.erase (chosen.max' hne) else ∅ := rfl

@[simp, grind =] theorem forbStep_empty : forbStep ∅ = ∅ := by simp [forbStep_def]

@[simp, grind =] theorem mem_forbStep {s : Finset ℕ} {y : ℕ} :
    y ∈ forbStep s ↔ y ∈ s ∧ ∃ z ∈ s, y < z := by
  rw [forbStep_def]; by_cases hne : s.Nonempty
  · rw [dite_eq_left hne, mem_erase]
    exact ⟨fun ⟨hneM, hys⟩ ↦ ⟨hys, s.max' hne, s.max'_mem hne,
        lt_of_le_of_ne (s.le_max' y hys) hneM⟩,
      fun ⟨hys, z, hzs, hyz⟩ ↦ ⟨ne_of_lt (hyz.trans_le (s.le_max' z hzs)), hys⟩⟩
  · rw [dite_eq_right hne]
    exact ⟨fun hy ↦ (notMem_empty y hy).elim, fun ⟨hy, _⟩ ↦ (hne ⟨y, hy⟩).elim⟩

/-- `forbStep s` is always a subset of `s`. -/
theorem forbStep_subset (s : Finset ℕ) : forbStep s ⊆ s := fun _ hy ↦ (mem_forbStep.mp hy).1

@[simp] theorem card_forbStep (s : Finset ℕ) : (forbStep s).card = s.card - 1 := by
  rw [forbStep_def]; by_cases hne : s.Nonempty
  · rw [dite_eq_left hne, card_erase_of_mem (s.max'_mem hne)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- When `A` lies `≤ a`, `B` lies `> a`, and `B.Nonempty`, `forbStep (A ∪ B) = A ∪ forbStep B`. -/
theorem forbStep_union_of_le_lt {A B : Finset ℕ} {a : ℕ} (hA : ∀ x ∈ A, x ≤ a)
    (hB : ∀ y ∈ B, a < y) (hne : B.Nonempty) : forbStep (A ∪ B) = A ∪ forbStep B := by
  rcases hne with ⟨b₀, hb₀⟩; ext y; simp only [mem_forbStep, mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨hyA | hyB, z, hzA | hzB, hyz⟩
    · exact Or.inl hyA
    · exact Or.inl hyA
    · exact absurd (hyz.trans_le (hA z hzA)) (not_lt_of_ge (hB y hyB).le)
    · exact Or.inr ⟨hyB, z, hzB, hyz⟩
  · rintro (hyA | ⟨hyB, z, hzB, hyz⟩)
    · exact ⟨Or.inl hyA, b₀, Or.inr hb₀, (hA y hyA).trans_lt (hB b₀ hb₀)⟩
    · exact ⟨Or.inr hyB, z, Or.inr hzB, hyz⟩

/-- When `k ≤ s.card`, `forbStep (botK s k) = botK s (k - 1)`. -/
theorem forbStep_botK_eq {s : Finset ℕ} {k : ℕ} (hk : k ≤ s.card) :
    forbStep (botK s k) = botK s (k - 1) := by
  refine eq_botK_of_subset_of_card_of_lt ((forbStep_subset _).trans (botK_subset s k))
    (by rw [card_forbStep, card_botK hk]) fun x hx y hy ↦ ?_
  rw [mem_forbStep] at hx; rw [mem_sdiff, mem_forbStep, not_and] at hy
  by_cases hys : y ∈ botK s k
  · rcases hx.2 with ⟨z, hz, hxz⟩
    have : ¬ y < z := fun hyz ↦ hy.2 hys ⟨z, hz, hyz⟩; omega
  · exact gt_of_mem_botK_of_mem_sdiff hx.1 (mem_sdiff.mpr ⟨hy.1, hys⟩)

/-- Threshold split for `forbStep (botK (B ∪ U) k)` when `B ⊆ {0..a}` and `U ⊆ {a+1..}`. -/
theorem forbStep_botK_union_of_le_lt {B U : Finset ℕ} {a k : ℕ} (hB : ∀ x ∈ B, x ≤ a)
    (hU : ∀ y ∈ U, a < y) (hk2 : k ≤ B.card + U.card) :
    forbStep (botK (B ∪ U) k) =
      if k ≤ B.card then botK B (k - 1) else B ∪ botK U (k - B.card - 1) := by
  rw [botK_union_of_le_lt hB hU k]; by_cases hk : k ≤ B.card
  · rw [ite_eq_left hk, ite_eq_left hk, forbStep_botK_eq hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    have hle : k - B.card ≤ U.card := by omega
    rw [forbStep_union_of_le_lt hB (fun y hy ↦ hU y (botK_subset U _ hy))
      (botK_nonempty (by omega) hle), forbStep_botK_eq hle]

/-- Reduced threshold split for `forbStep (N₀ ∪ botK (R₀ ∪ U) k)` across threshold `a`. -/
theorem forbStep_nonRel_union_botK {N₀ R₀ U : Finset ℕ} {a k : ℕ}
    (hN₀ : ∀ x ∈ N₀, x ≤ a) (hR₀ : ∀ x ∈ R₀, x ≤ a) (hU : ∀ y ∈ U, a < y)
    (hk2 : k ≤ R₀.card + U.card) :
    forbStep (N₀ ∪ botK (R₀ ∪ U) k) =
      if k ≤ R₀.card then forbStep (N₀ ∪ botK R₀ k)
      else (N₀ ∪ R₀) ∪ botK U (k - R₀.card - 1) := by
  rw [botK_union_of_le_lt hR₀ hU k]; by_cases hk : k ≤ R₀.card
  · rw [ite_eq_left hk, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk, ← union_assoc]
    have hNR : ∀ x ∈ N₀ ∪ R₀, x ≤ a := fun x hx ↦ (mem_union.mp hx).elim (hN₀ x) (hR₀ x)
    have hle : k - R₀.card ≤ U.card := by omega
    rw [forbStep_union_of_le_lt hNR (fun y hy ↦ hU y (botK_subset U _ hy))
      (botK_nonempty (by omega) hle), forbStep_botK_eq hle]

/-- Cardinality of `N₀ ∪ botK (R₀ ∪ U) k` when `Disjoint N₀ R₀` and `N₀, R₀ ⊆ {0..a} < U`. -/
theorem card_nonRel_union_botK {N₀ R₀ U : Finset ℕ} {a k : ℕ} (hdisj : Disjoint N₀ R₀)
    (hN₀ : ∀ x ∈ N₀, x ≤ a) (hR₀ : ∀ x ∈ R₀, x ≤ a) (hU : ∀ y ∈ U, a < y)
    (hk : k ≤ R₀.card + U.card) :
    (N₀ ∪ botK (R₀ ∪ U) k).card = N₀.card + k := by
  have hRU : Disjoint R₀ U := disjoint_left.mpr fun z hzR hzU ↦ not_lt_of_ge (hR₀ z hzR) (hU z hzU)
  have hNU : Disjoint N₀ U := disjoint_left.mpr fun z hzN hzU ↦ not_lt_of_ge (hN₀ z hzN) (hU z hzU)
  rw [card_union_of_disjoint (Disjoint.mono_right (botK_subset _ _)
    (disjoint_union_right.mpr ⟨hdisj, hNU⟩)), card_botK (by rwa [card_union_of_disjoint hRU])]

end BotK

/-! ### Multi-Step Block Commutation Engine -/

section BlockCommutation

private lemma filter_fin_lt_succ {L k : ℕ} (hk : k < L) :
    (Finset.univ.filter fun j : Fin L ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin L ↦ j.1 < k) := by
  ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega

private lemma filter_fin_lt_self (L : ℕ) :
    (Finset.univ.filter fun i : Fin L ↦ i.1 < L) = Finset.univ := by ext i; simp

/-- One right-to-left down-flushing step with bottom non-relevant candidates `N₀`, bottom relevant
candidates `R₀`, top pool `A_top`, relevant demand `need`, and current forbidden set `forb`. -/
def blockColSlice (N₀ R₀ A_top : Finset ℕ) (need : ℕ) (forb : Finset ℕ) : Finset ℕ :=
  (N₀ \ forb) ∪ botK ((R₀ ∪ A_top) \ forb) need

/-- Definitional expansion of `blockColSlice`. -/
theorem blockColSlice_def (N₀ R₀ A_top : Finset ℕ) (need : ℕ) (forb : Finset ℕ) :
    blockColSlice N₀ R₀ A_top need forb = (N₀ \ forb) ∪ botK ((R₀ ∪ A_top) \ forb) need := rfl

/-- Forbidden set after `k` steps (`0 ≤ k ≤ L`) of an `L`-column block sweep from `F_init`. -/
def blockSweepForb {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) : ℕ → Finset ℕ
  | 0 => F_init
  | k + 1 =>
    if hk : k < L then
      let forb := blockSweepForb N R need A_top F_init k
      forb ∪ forbStep (blockColSlice (N ⟨k, hk⟩) (R ⟨k, hk⟩) A_top (need ⟨k, hk⟩) forb)
    else blockSweepForb N R need A_top F_init k

@[simp, grind =] theorem blockSweepForb_zero {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) : blockSweepForb N R need A_top F_init 0 = F_init := rfl

/-- Step recursion for `blockSweepForb` when `k < L`. -/
theorem blockSweepForb_succ_of_lt {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) {k : ℕ} (hk : k < L) :
    blockSweepForb N R need A_top F_init (k + 1) =
      blockSweepForb N R need A_top F_init k ∪
        forbStep (blockColSlice (N ⟨k, hk⟩) (R ⟨k, hk⟩) A_top (need ⟨k, hk⟩)
          (blockSweepForb N R need A_top F_init k)) := by rw [blockSweepForb, dite_eq_left hk]

/-- Stabilization of `blockSweepForb` once `L ≤ k`. -/
theorem blockSweepForb_succ_of_ge {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) {k : ℕ} (hk : ¬ k < L) :
    blockSweepForb N R need A_top F_init (k + 1) = blockSweepForb N R need A_top F_init k := by
  rw [blockSweepForb, dite_eq_right hk]

/-- `blockSweepForb` is monotone in the step count `k`. -/
theorem blockSweepForb_mono {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    blockSweepForb N R need A_top F_init k₁ ⊆ blockSweepForb N R need A_top F_init k₂ := by
  refine monotone_nat_of_le_succ (fun k ↦ ?_) h; by_cases hk : k < L
  · rw [blockSweepForb_succ_of_lt N R need A_top F_init hk]; exact subset_union_left
  · rw [blockSweepForb_succ_of_ge N R need A_top F_init hk]

/-- Purely bottom (`≤ a`) reference forbidden-set evolution, syntactically independent of `A_top`
and of any initial top-pool offset `r₀`. -/
def blockBotForb {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ) (F_bot : Finset ℕ) :
    ℕ → Finset ℕ
  | 0 => F_bot
  | k + 1 =>
    if hk : k < L then
      let forb := blockBotForb N R need F_bot k
      let N' := N ⟨k, hk⟩ \ forb
      let R' := R ⟨k, hk⟩ \ forb
      if need ⟨k, hk⟩ ≤ R'.card then forb ∪ forbStep (N' ∪ botK R' (need ⟨k, hk⟩))
      else forb ∪ (N' ∪ R')
    else blockBotForb N R need F_bot k

@[simp, grind =] theorem blockBotForb_zero {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) : blockBotForb N R need F_bot 0 = F_bot := rfl

/-- Step recursion for `blockBotForb` when `k < L`. -/
theorem blockBotForb_succ_of_lt {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) {k : ℕ} (hk : k < L) :
    blockBotForb N R need F_bot (k + 1) =
      let forb := blockBotForb N R need F_bot k
      let N' := N ⟨k, hk⟩ \ forb
      let R' := R ⟨k, hk⟩ \ forb
      if need ⟨k, hk⟩ ≤ R'.card then forb ∪ forbStep (N' ∪ botK R' (need ⟨k, hk⟩))
      else forb ∪ (N' ∪ R') := by rw [blockBotForb, dite_eq_left hk]

/-- Every element of `blockBotForb` remains `≤ a` when `N`, `R`, and `F_bot` lie in `{0..a}`. -/
theorem blockBotForb_le {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ} {F_bot : Finset ℕ}
    (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a) (hF : ∀ x ∈ F_bot, x ≤ a)
    (k : ℕ) : ∀ x ∈ blockBotForb N R need F_bot k, x ≤ a := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    by_cases hk : k < L
    · rw [blockBotForb_succ_of_lt N R need F_bot hk]; dsimp only
      split_ifs with hle <;> intro x hx <;> rcases mem_union.mp hx with hx1 | hx2
      · exact ih x hx1
      · exact (mem_union.mp (forbStep_subset _ hx2)).elim (fun h ↦ hN _ x (sdiff_subset h))
          (fun h ↦ hR _ x (sdiff_subset (botK_subset _ _ h)))
      · exact ih x hx1
      · exact (mem_union.mp hx2).elim (fun h ↦ hN _ x (sdiff_subset h))
          (fun h ↦ hR _ x (sdiff_subset h))
    · rw [blockBotForb, dite_eq_right hk]; exact ih

/-- Available bottom non-relevant rows at step `i : Fin L` (independent of `A_top` and `r₀`). -/
def blockAvailNonRel {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ) (F_bot : Finset ℕ)
    (i : Fin L) : Finset ℕ := N i \ blockBotForb N R need F_bot i.1

/-- Available bottom relevant rows at step `i : Fin L` (independent of `A_top` and `r₀`). -/
def blockAvailRel {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ) (F_bot : Finset ℕ)
    (i : Fin L) : Finset ℕ := R i \ blockBotForb N R need F_bot i.1

/-- Top-pool overflow demand `need i - (blockAvailRel ... i).card` at step `i : Fin L`. -/
def blockOvf {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ) (F_bot : Finset ℕ)
    (i : Fin L) : ℕ := need i - (blockAvailRel N R need F_bot i).card

/-- Cumulative number of top-pool rows newly forbidden by steps `j < k`. -/
def blockPrefixLoss {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ) (F_bot : Finset ℕ)
    (k : ℕ) : ℕ := ∑ j : Fin L with j.1 < k, (blockOvf N R need F_bot j - 1)

@[simp, grind =] theorem blockPrefixLoss_zero {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) : blockPrefixLoss N R need F_bot 0 = 0 := by simp [blockPrefixLoss]

/-- Step recursion for `blockPrefixLoss` when `k < L`. -/
theorem blockPrefixLoss_succ_of_lt {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) {k : ℕ} (hk : k < L) :
    blockPrefixLoss N R need F_bot (k + 1) =
      blockPrefixLoss N R need F_bot k + (blockOvf N R need F_bot ⟨k, hk⟩ - 1) := by
  rw [blockPrefixLoss, blockPrefixLoss, filter_fin_lt_succ hk, sum_insert (by simp), add_comm]

/-- Total `blockPrefixLoss` after all `L` steps equals the sum over `Fin L`. -/
theorem blockPrefixLoss_full {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) :
    blockPrefixLoss N R need F_bot L = ∑ i : Fin L, (blockOvf N R need F_bot i - 1) := by
  rw [blockPrefixLoss, filter_fin_lt_self]

/-- `blockPrefixLoss` is monotone in `k`. -/
theorem blockPrefixLoss_mono {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    blockPrefixLoss N R need F_bot k₁ ≤ blockPrefixLoss N R need F_bot k₂ :=
  sum_le_sum_of_subset fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans_le h⟩

/-- Filtering `blockPrefixLoss` to overflowing steps leaves the sum unchanged. -/
theorem blockPrefixLoss_eq_sum_overflow {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) (k : ℕ) :
    blockPrefixLoss N R need F_bot k =
      ∑ j : Fin L with j.1 < k ∧ (blockAvailRel N R need F_bot j).card < need j,
        (blockOvf N R need F_bot j - 1) := by
  rw [blockPrefixLoss]; symm
  refine sum_subset (fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩)
    fun j hj hnot ↦ ?_
  rw [mem_filter] at hj hnot
  simp [blockOvf, Nat.sub_eq_zero_of_le (not_lt.mp fun hlt ↦ hnot ⟨hj.1, hj.2, hlt⟩)]

/-- Stepwise overflow bound `blockPrefixLoss ... i.1 + blockOvf ... i ≤ 1 + blockPrefixLoss ... k`.
-/
theorem blockPrefixLoss_add_ovf_le {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (F_bot : Finset ℕ) {i : Fin L} {k : ℕ} (hik : i.1 < k)
    (hovf : (blockAvailRel N R need F_bot i).card < need i) :
    blockPrefixLoss N R need F_bot i.1 + blockOvf N R need F_bot i ≤
      1 + blockPrefixLoss N R need F_bot k := by
  have h1 : 1 ≤ blockOvf N R need F_bot i := Nat.sub_pos_of_lt hovf
  have hstep := blockPrefixLoss_succ_of_lt N R need F_bot i.isLt; rw [Fin.eta] at hstep
  have hmono := blockPrefixLoss_mono N R need F_bot (show i.1 + 1 ≤ k by omega); omega

/-- Validity of the first `k` steps of `blockSweepForb`: at each step `i < k`, at least `need i`
available rows exist in `(R i ∪ A_top) \ forb_i`. -/
def BlockSweepValid {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) (k : ℕ) : Prop :=
  ∀ i : Fin L, i.1 < k →
    need i ≤ ((R i ∪ A_top) \ blockSweepForb N R need A_top F_init i.1).card

@[simp] theorem blockSweepValid_zero {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) :
    BlockSweepValid N R need A_top F_init 0 := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

theorem blockSweepValid_succ_iff {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F_init : Finset ℕ) {k : ℕ} (hk : k < L) :
    BlockSweepValid N R need A_top F_init (k + 1) ↔
      BlockSweepValid N R need A_top F_init k ∧
        need ⟨k, hk⟩ ≤ ((R ⟨k, hk⟩ ∪ A_top) \ blockSweepForb N R need A_top F_init k).card := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩, ?_⟩
  rintro ⟨hprev, hlast⟩ i hi
  exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim
    (fun heq ↦ (Fin.ext heq : i = ⟨k, hk⟩) ▸ hlast) (hprev i)

private lemma filter_le_union_gt (F : Finset ℕ) (a : ℕ) :
    F.filter (· ≤ a) ∪ F.filter (a < ·) = F := by
  ext x; simp only [mem_union, mem_filter]
  exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hx ↦
    (le_or_gt x a).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

private lemma union_rearr1 (A B C D : Finset ℕ) : (A ∪ B ∪ C) ∪ D = (A ∪ D) ∪ B ∪ C := by
  ext; simp only [mem_union]; tauto

private lemma union_rearr2 (A B C D E : Finset ℕ) :
    (A ∪ B ∪ C) ∪ (D ∪ E) = (A ∪ D) ∪ B ∪ (C ∪ E) := by
  ext; simp only [mem_union]; tauto

private lemma sdiff_sweep_bot {S F_bot F₀ A_top : Finset ℕ} {a M : ℕ}
    (hS : ∀ x ∈ S, x ≤ a) (hA : ∀ y ∈ A_top, a < y) :
    S \ (F_bot ∪ F₀.filter (a < ·) ∪ botK A_top M) = S \ F_bot := by
  ext x; simp only [mem_sdiff, mem_union, mem_filter]
  refine ⟨fun ⟨hxS, hnot⟩ ↦ ⟨hxS, fun hb ↦ hnot (Or.inl (Or.inl hb))⟩, fun ⟨hxS, hnb⟩ ↦ ⟨hxS, ?_⟩⟩
  rintro ((hb | ⟨_, hgt⟩) | hu)
  · exact hnb hb
  · exact absurd (hS x hxS) (not_le_of_gt hgt)
  · exact absurd (hS x hxS) (not_le_of_gt (hA x (botK_subset _ _ hu)))

private lemma sdiff_decomp_top {A_top F_bot F_top U_forb : Finset ℕ} {a : ℕ}
    (hA : ∀ y ∈ A_top, a < y) (hF_bot : ∀ x ∈ F_bot, x ≤ a) (hdisj : Disjoint F_top A_top) :
    A_top \ (F_bot ∪ F_top ∪ U_forb) = A_top \ U_forb := by
  ext y; simp only [mem_sdiff, mem_union]
  refine ⟨fun ⟨hyA, hnot⟩ ↦ ⟨hyA, fun hu ↦ hnot (Or.inr hu)⟩, fun ⟨hyA, hnu⟩ ↦ ⟨hyA, ?_⟩⟩
  rintro ((hb | ht) | hu)
  · exact absurd (hF_bot y hb) (not_le_of_gt (hA y hyA))
  · exact disjoint_left.mp hdisj ht hyA
  · exact hnu hu

private lemma filter_top_union_eq {P Q : Finset ℕ} {a : ℕ}
    (hP : ∀ x ∈ P, x ≤ a) (hQ : ∀ y ∈ Q, a < y) : (P ∪ Q).filter (a < ·) = Q := by
  ext y; simp only [mem_filter, mem_union]
  exact ⟨fun ⟨h, hya⟩ ↦ h.elim (fun hp ↦ absurd (hP y hp) (not_le_of_gt hya)) id,
    fun hq ↦ ⟨Or.inr hq, hQ y hq⟩⟩

private theorem blockSweep_master_aux {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) (r₀ : ℕ) {k : ℕ} (hk : k ≤ L) :
    let F_bot := F₀.filter (· ≤ a)
    (BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k ↔
      ∀ i : Fin L, i.1 < k → (blockAvailRel N R need F_bot i).card < need i →
        r₀ + blockPrefixLoss N R need F_bot i.1 + blockOvf N R need F_bot i ≤ A_top.card) ∧
    (BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k →
      blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k =
        blockBotForb N R need F_bot k ∪ F₀.filter (a < ·) ∪
          botK A_top (r₀ + blockPrefixLoss N R need F_bot k)) := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ ↦ blockSweepValid_zero _ _ _ _ _⟩,
      fun _ ↦ ?_⟩
    rw [blockSweepForb_zero, blockBotForb_zero, blockPrefixLoss_zero, add_zero,
      filter_le_union_gt F₀ a]
  | succ k ih =>
    have hk_lt : k < L := Nat.lt_of_succ_le hk
    obtain ⟨ih_iff, ih_eq⟩ := ih hk_lt.le
    let F_bot := F₀.filter (· ≤ a)
    let ik : Fin L := ⟨k, hk_lt⟩
    let M := r₀ + blockPrefixLoss N R need F_bot k
    have hF_bot_le : ∀ x ∈ blockBotForb N R need F_bot k, x ≤ a :=
      blockBotForb_le hN hR (fun _ hx ↦ (mem_filter.mp hx).2) k
    have hF_top_disj : Disjoint (F₀.filter (a < ·)) A_top :=
      Disjoint.mono_left (filter_subset _ _) hF₀A
    have hdisj_RA : Disjoint (blockAvailRel N R need F_bot ik) (A_top \ botK A_top M) :=
      disjoint_left.mpr fun z hzR hzA ↦
        not_lt_of_ge (hR ik z (sdiff_subset hzR)) (hA z (sdiff_subset hzA))
    have hRA : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k →
        R ik \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k =
          blockAvailRel N R need F_bot ik ∧
        A_top \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k = A_top \ botK A_top M :=
      fun hvk ↦ by
        rw [ih_eq hvk]
        exact ⟨sdiff_sweep_bot (hR ik) hA, sdiff_decomp_top hA hF_bot_le hF_top_disj⟩
    have hstep_iff : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k →
        (need ik ≤ ((R ik ∪ A_top) \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k).card ↔
          ((blockAvailRel N R need F_bot ik).card < need ik →
            M + blockOvf N R need F_bot ik ≤ A_top.card)) := fun hvk ↦ by
      rw [union_sdiff_distrib, (hRA hvk).1, (hRA hvk).2, card_union_of_disjoint hdisj_RA,
        card_sdiff_botK A_top M]
      by_cases hlt : (blockAvailRel N R need F_bot ik).card < need ik <;> simp [hlt, blockOvf] <;>
        omega
    have hvalid_iff : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) (k + 1) ↔
        ∀ i : Fin L, i.1 < k + 1 → (blockAvailRel N R need F_bot i).card < need i →
          r₀ + blockPrefixLoss N R need F_bot i.1 + blockOvf N R need F_bot i ≤ A_top.card := by
      rw [blockSweepValid_succ_iff N R need A_top _ hk_lt]
      refine ⟨fun ⟨hvk, hlast⟩ i hi hovf ↦ ?_, fun hall ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt_i
        · have hik_eq : i = ik := Fin.ext heq
          subst hik_eq; exact (hstep_iff hvk).mp hlast hovf
        · exact ih_iff.mp hvk i hlt_i hovf
      · have hvk := ih_iff.mpr fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)
        exact ⟨hvk, (hstep_iff hvk).mpr (hall ik (Nat.lt_succ_self k))⟩
    refine ⟨hvalid_iff, fun hv_succ ↦ ?_⟩
    obtain ⟨hvk, hlast⟩ := (blockSweepValid_succ_iff N R need A_top _ hk_lt).mp hv_succ
    have hN_eq : N ⟨k, hk_lt⟩ \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k =
        blockAvailNonRel N R need F_bot ik := by rw [ih_eq hvk, sdiff_sweep_bot (hN ik) hA]; rfl
    have hneed_le : need ⟨k, hk_lt⟩ ≤
        (blockAvailRel N R need F_bot ik).card + (A_top \ botK A_top M).card := by
      rwa [union_sdiff_distrib, (hRA hvk).1, (hRA hvk).2, card_union_of_disjoint hdisj_RA] at hlast
    rw [blockSweepForb_succ_of_lt N R need A_top _ hk_lt, blockColSlice_def, union_sdiff_distrib,
      hN_eq, (hRA hvk).1, (hRA hvk).2,
      forbStep_nonRel_union_botK (N₀ := blockAvailNonRel N R need F_bot ik)
        (R₀ := blockAvailRel N R need F_bot ik) (fun x hx ↦ hN ik x (sdiff_subset hx))
        (fun x hx ↦ hR ik x (sdiff_subset hx)) (fun y hy ↦ hA y (sdiff_subset hy)) hneed_le,
      ih_eq hvk, blockBotForb_succ_of_lt N R need F_bot hk_lt,
      blockPrefixLoss_succ_of_lt N R need F_bot hk_lt]
    change _ = (if need ik ≤ (blockAvailRel N R need F_bot ik).card then
        blockBotForb N R need F_bot k ∪
          forbStep (blockAvailNonRel N R need F_bot ik ∪
            botK (blockAvailRel N R need F_bot ik) (need ik))
      else blockBotForb N R need F_bot k ∪
        (blockAvailNonRel N R need F_bot ik ∪ blockAvailRel N R need F_bot ik)) ∪
      F₀.filter (a < ·) ∪
      botK A_top (r₀ + (blockPrefixLoss N R need F_bot k + (blockOvf N R need F_bot ik - 1)))
    by_cases hle : need ik ≤ (blockAvailRel N R need F_bot ik).card
    · rw [ite_eq_left hle, ite_eq_left hle,
        show blockOvf N R need F_bot ik - 1 = 0 by simp [blockOvf, Nat.sub_eq_zero_of_le hle],
        add_zero, union_rearr1]
    · rw [ite_eq_right hle, ite_eq_right hle, union_rearr2, botK_union_botK_sdiff, add_assoc]
      rfl

/-- Exact `r₀`-parametric validity criterion for the first `k` steps of `blockSweepForb`. -/
theorem blockSweepValid_iff {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) (r₀ : ℕ) {k : ℕ} (hk : k ≤ L) :
    BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k ↔
      ∀ i : Fin L, i.1 < k → (blockAvailRel N R need (F₀.filter (· ≤ a)) i).card < need i →
        r₀ + blockPrefixLoss N R need (F₀.filter (· ≤ a)) i.1 +
          blockOvf N R need (F₀.filter (· ≤ a)) i ≤ A_top.card :=
  (blockSweep_master_aux hN hR hA hF₀A r₀ hk).1

/-- Exact decomposition of `blockSweepForb` into `blockBotForb`, `F₀.filter (a < ·)`, and
`botK A_top (r₀ + blockPrefixLoss ...)`. -/
theorem blockSweepForb_eq_of_valid {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {r₀ k : ℕ} (hk : k ≤ L)
    (hvalid : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k) :
    blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k =
      blockBotForb N R need (F₀.filter (· ≤ a)) k ∪ F₀.filter (a < ·) ∪
        botK A_top (r₀ + blockPrefixLoss N R need (F₀.filter (· ≤ a)) k) :=
  (blockSweep_master_aux hN hR hA hF₀A r₀ hk).2 hvalid

/-- The `{0..a}` part of `blockSweepForb` equals `blockBotForb`, independent of `r₀`. -/
theorem blockSweepForb_filter_le_eq {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {r₀ k : ℕ} (hk : k ≤ L)
    (hvalid : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k) :
    (blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k).filter (· ≤ a) =
      blockBotForb N R need (F₀.filter (· ≤ a)) k := by
  rw [blockSweepForb_eq_of_valid hN hR hA hF₀A hk hvalid]
  have hble : ∀ x ∈ blockBotForb N R need (F₀.filter (· ≤ a)) k, x ≤ a :=
    blockBotForb_le hN hR (fun _ hx ↦ (mem_filter.mp hx).2) k
  ext x; simp only [mem_filter, mem_union]
  refine ⟨fun ⟨h, hxa⟩ ↦ ?_, fun hb ↦ ⟨Or.inl (Or.inl hb), hble x hb⟩⟩
  rcases h with (hb | ht) | hu
  · exact hb
  · exact absurd hxa (not_le_of_gt ht.2)
  · exact absurd hxa (not_le_of_gt (hA x (botK_subset _ _ hu)))

/-- Available top pool `A_top \ forb_k` after `k` valid steps equals `A_top \ botK A_top (r₀ +
blockPrefixLoss ...)`. -/
theorem blockSweepForb_sdiff_top_eq {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {r₀ k : ℕ} (hk : k ≤ L)
    (hvalid : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) k) :
    A_top \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) k =
      A_top \ botK A_top (r₀ + blockPrefixLoss N R need (F₀.filter (· ≤ a)) k) := by
  rw [blockSweepForb_eq_of_valid hN hR hA hF₀A hk hvalid]
  exact sdiff_decomp_top hA (blockBotForb_le hN hR (fun _ hx ↦ (mem_filter.mp hx).2) k)
    (Disjoint.mono_left (filter_subset _ _) hF₀A)

/-- Explicit formula for `blockColSlice` at step `i : Fin L` under `BlockSweepValid`. -/
theorem blockColSlice_eq_of_valid {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {r₀ : ℕ}
    (hvalid : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) L) (i : Fin L) :
    let F_bot := F₀.filter (· ≤ a)
    let N' := blockAvailNonRel N R need F_bot i
    let R' := blockAvailRel N R need F_bot i
    blockColSlice (N i) (R i) A_top (need i)
        (blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) i.1) =
      if need i ≤ R'.card then N' ∪ botK R' (need i)
      else N' ∪ R' ∪
        botK (A_top \ botK A_top (r₀ + blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i) := by
  intro F_bot N' R'
  have hvi : BlockSweepValid N R need A_top (F₀ ∪ botK A_top r₀) i.1 :=
    fun j hj ↦ hvalid j (hj.trans i.isLt)
  have hforb := blockSweepForb_eq_of_valid hN hR hA hF₀A i.isLt.le hvi
  have hN_eq : N i \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) i.1 = N' := by
    rw [hforb, sdiff_sweep_bot (hN i) hA]; rfl
  have hR_eq : R i \ blockSweepForb N R need A_top (F₀ ∪ botK A_top r₀) i.1 = R' := by
    rw [hforb, sdiff_sweep_bot (hR i) hA]; rfl
  rw [blockColSlice_def, union_sdiff_distrib, hN_eq, hR_eq,
    blockSweepForb_sdiff_top_eq hN hR hA hF₀A i.isLt.le hvi,
    botK_union_of_le_lt (B := R') (fun x hx ↦ hR i x (sdiff_subset hx))
      (fun y hy ↦ hA y (sdiff_subset hy))]
  split_ifs
  · rfl
  · rw [← union_assoc]; rfl

/-- Validity of running `d_star` BEFORE the `L`-step block (`r₀ = d_star - 1`). -/
def BlockBeforeValid {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F₀ : Finset ℕ) (d_star : ℕ) : Prop :=
  d_star ≤ A_top.card ∧ BlockSweepValid N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) L

/-- Exit forbidden set when running `d_star` BEFORE the `L`-step block. -/
def blockBeforeExitForb {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F₀ : Finset ℕ) (d_star : ℕ) : Finset ℕ :=
  blockSweepForb N R need A_top (F₀ ∪ forbStep (botK A_top d_star)) L

/-- Validity of running the `L`-step block FIRST (`r₀ = 0`) followed by `d_star`. -/
def BlockAfterValid {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F₀ : Finset ℕ) (d_star : ℕ) : Prop :=
  BlockSweepValid N R need A_top F₀ L ∧
    d_star ≤ (A_top \ blockSweepForb N R need A_top F₀ L).card

/-- Exit forbidden set when running the `L`-step block FIRST followed by `(N_star, d_star)`. -/
def blockAfterExitForb {L : ℕ} (N R : Fin L → Finset ℕ) (need : Fin L → ℕ)
    (A_top F₀ N_star : Finset ℕ) (d_star : ℕ) : Finset ℕ :=
  let F_L := blockSweepForb N R need A_top F₀ L
  F_L ∪ forbStep (blockColSlice N_star ∅ A_top d_star F_L)

/-- Running `d_star` BEFORE the `L`-step block succeeds iff `1 + (d_star - 1) + blockPrefixLoss
... L ≤ A_top.card`. -/
theorem blockBeforeValid_iff_bound {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {d_star : ℕ} (hd_star : 1 ≤ d_star) :
    BlockBeforeValid N R need A_top F₀ d_star ↔
      1 + (d_star - 1) + blockPrefixLoss N R need (F₀.filter (· ≤ a)) L ≤ A_top.card := by
  refine ⟨?_, fun hbd ↦ ⟨by omega, ?_⟩⟩
  · rintro ⟨hd, hv⟩; rw [forbStep_botK_eq hd] at hv
    have hall := (blockSweepValid_iff hN hR hA hF₀A (d_star - 1) le_rfl).mp hv
    by_cases hex : ∃ i : Fin L, (blockAvailRel N R need (F₀.filter (· ≤ a)) i).card < need i
    · let S := Finset.univ.filter fun i : Fin L ↦
        (blockAvailRel N R need (F₀.filter (· ≤ a)) i).card < need i
      have hSne : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      let im := S.max' hSne
      have him_lt : (blockAvailRel N R need (F₀.filter (· ≤ a)) im).card < need im :=
        (mem_filter.mp (S.max'_mem hSne)).2
      have htail : blockPrefixLoss N R need (F₀.filter (· ≤ a)) L =
          blockPrefixLoss N R need (F₀.filter (· ≤ a)) (im.1 + 1) := by
        rw [blockPrefixLoss_eq_sum_overflow, blockPrefixLoss_eq_sum_overflow]
        refine sum_congr (by
          ext j; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hj⟩ ↦ ⟨Nat.lt_succ_of_le (Fin.le_def.mp (S.le_max' j
            (mem_filter.mpr ⟨mem_univ j, hj⟩))), hj⟩, fun ⟨_, hj⟩ ↦ ⟨j.isLt, hj⟩⟩) fun _ _ ↦ rfl
      have hbd := hall im im.isLt him_lt
      have hsucc := blockPrefixLoss_succ_of_lt N R need (F₀.filter (· ≤ a)) im.isLt
      rw [Fin.eta] at hsucc
      have hovf_pos : 1 ≤ blockOvf N R need (F₀.filter (· ≤ a)) im := Nat.sub_pos_of_lt him_lt
      omega
    · push Not at hex
      have hzero : blockPrefixLoss N R need (F₀.filter (· ≤ a)) L = 0 := by
        rw [blockPrefixLoss_eq_sum_overflow]
        exact sum_eq_zero fun i hi ↦ absurd (mem_filter.mp hi).2.2 (not_lt_of_ge (hex i))
      omega
  · rw [forbStep_botK_eq (by omega), blockSweepValid_iff hN hR hA hF₀A (d_star - 1) le_rfl]
    intro i hi hovf
    have := blockPrefixLoss_add_ovf_le N R need (F₀.filter (· ≤ a)) hi hovf; omega

/-- Running the `L`-step block FIRST followed by `d_star` succeeds iff `1 + (d_star - 1) +
blockPrefixLoss ... L ≤ A_top.card`. -/
theorem blockAfterValid_iff_bound {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {d_star : ℕ} (hd_star : 1 ≤ d_star) :
    BlockAfterValid N R need A_top F₀ d_star ↔
      1 + (d_star - 1) + blockPrefixLoss N R need (F₀.filter (· ≤ a)) L ≤ A_top.card := by
  have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
  refine ⟨?_, fun hbd ↦ ?_⟩
  · rintro ⟨hv, hd⟩
    have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by rwa [← hF0]
    have htop := blockSweepForb_sdiff_top_eq hN hR hA hF₀A le_rfl hv0
    rw [← hF0, zero_add] at htop; rw [htop, card_sdiff_botK] at hd; omega
  · have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by
      rw [blockSweepValid_iff hN hR hA hF₀A 0 le_rfl]; intro i hi hovf
      have := blockPrefixLoss_add_ovf_le N R need (F₀.filter (· ≤ a)) hi hovf; omega
    have htop := blockSweepForb_sdiff_top_eq hN hR hA hF₀A le_rfl hv0
    rw [← hF0, zero_add] at htop
    exact ⟨by rwa [← hF0] at hv0, by rw [htop, card_sdiff_botK]; omega⟩

/-- Block commutation validity equivalence: running `d_star` BEFORE the `L`-step block succeeds on
all `L + 1` columns iff running the `L`-step block FIRST followed by `d_star` succeeds. -/
theorem blockBeforeValid_iff_blockAfterValid {L a : ℕ} {N R : Fin L → Finset ℕ}
    {need : Fin L → ℕ} {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a)
    (hR : ∀ i, ∀ x ∈ R i, x ≤ a) (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top)
    {d_star : ℕ} (hd_star : 1 ≤ d_star) :
    BlockBeforeValid N R need A_top F₀ d_star ↔ BlockAfterValid N R need A_top F₀ d_star := by
  rw [blockBeforeValid_iff_bound hN hR hA hF₀A hd_star,
    blockAfterValid_iff_bound hN hR hA hF₀A hd_star]

/-- Decomposition of `blockBeforeExitForb` under `BlockBeforeValid`. -/
theorem blockBeforeExitForb_eq {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {d_star : ℕ}
    (hvalid : BlockBeforeValid N R need A_top F₀ d_star) :
    blockBeforeExitForb N R need A_top F₀ d_star =
      blockBotForb N R need (F₀.filter (· ≤ a)) L ∪ F₀.filter (a < ·) ∪
        botK A_top ((d_star - 1) + blockPrefixLoss N R need (F₀.filter (· ≤ a)) L) := by
  rcases hvalid with ⟨hd, hv⟩
  rw [blockBeforeExitForb, forbStep_botK_eq hd]; rw [forbStep_botK_eq hd] at hv
  exact blockSweepForb_eq_of_valid hN hR hA hF₀A le_rfl hv

/-- Decomposition of `blockAfterExitForb` (with `N_star ⊆ {0..a}`) under `BlockAfterValid`. -/
theorem blockAfterExitForb_eq {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ N_star : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hN_star : ∀ x ∈ N_star, x ≤ a) (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top)
    {d_star : ℕ} (hd_star : 1 ≤ d_star) (hvalid : BlockAfterValid N R need A_top F₀ d_star) :
    let F_bot := F₀.filter (· ≤ a)
    let botL := blockBotForb N R need F_bot L
    blockAfterExitForb N R need A_top F₀ N_star d_star =
      (botL ∪ (N_star \ botL)) ∪ F₀.filter (a < ·) ∪
        botK A_top ((d_star - 1) + blockPrefixLoss N R need F_bot L) := by
  intro F_bot botL
  have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
  rcases hvalid with ⟨hv, hd⟩
  have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by rwa [← hF0]
  have hFL := blockSweepForb_eq_of_valid hN hR hA hF₀A le_rfl hv0; rw [← hF0, zero_add] at hFL
  let S_tot := blockPrefixLoss N R need F_bot L
  have hN_eq : N_star \ blockSweepForb N R need A_top F₀ L = N_star \ botL := by
    rw [hFL, sdiff_sweep_bot hN_star hA]
  have hA_eq : (∅ ∪ A_top) \ blockSweepForb N R need A_top F₀ L = A_top \ botK A_top S_tot := by
    rw [empty_union, hFL, sdiff_decomp_top hA
      (blockBotForb_le hN hR (fun _ hx ↦ (mem_filter.mp hx).2) L)
      (Disjoint.mono_left (filter_subset _ _) hF₀A)]
  have hd' : d_star ≤ (A_top \ botK A_top S_tot).card := by
    rw [empty_union] at hA_eq; rwa [hA_eq] at hd
  rw [blockAfterExitForb, blockColSlice_def, hN_eq, hA_eq,
    forbStep_union_of_le_lt (fun x hx ↦ hN_star x (sdiff_subset hx))
      (fun y hy ↦ hA y (sdiff_subset (botK_subset _ _ hy))) (botK_nonempty hd_star hd'),
    forbStep_botK_eq hd', hFL]
  have hmerge : botK A_top S_tot ∪ botK (A_top \ botK A_top S_tot) (d_star - 1) =
      botK A_top ((d_star - 1) + S_tot) := by rw [botK_union_botK_sdiff, add_comm]
  rw [← hmerge]; ext z; simp only [mem_union]; tauto

/-- Unreduced (`N_star = ∅`) exit forbidden-set commutation across `L + 1` columns. -/
theorem blockBeforeExitForb_eq_blockAfterExitForb_empty {L a : ℕ} {N R : Fin L → Finset ℕ}
    {need : Fin L → ℕ} {A_top F₀ : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a)
    (hR : ∀ i, ∀ x ∈ R i, x ≤ a) (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top)
    {d_star : ℕ} (hd_star : 1 ≤ d_star) (hvalid : BlockBeforeValid N R need A_top F₀ d_star) :
    blockBeforeExitForb N R need A_top F₀ d_star =
      blockAfterExitForb N R need A_top F₀ ∅ d_star := by
  have hva := (blockBeforeValid_iff_blockAfterValid hN hR hA hF₀A hd_star).mp hvalid
  rw [blockBeforeExitForb_eq hN hR hA hF₀A hvalid,
    blockAfterExitForb_eq hN hR (fun _ h ↦ (notMem_empty _ h).elim) hA hF₀A hd_star hva,
    empty_sdiff, union_empty]

/-- Reduced (`N_star ⊆ {0..a}`) exit commutation: both orders forbid the same rows above `a`,
place the same non-relevant rows `N_star \ botL`, and satisfy `F_bef ∪ (N_star \ F_bef) = F_aft`. -/
theorem blockBeforeExitForb_union_nonRel_eq_blockAfterExitForb {L a : ℕ}
    {N R : Fin L → Finset ℕ} {need : Fin L → ℕ} {A_top F₀ N_star : Finset ℕ}
    (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a) (hN_star : ∀ x ∈ N_star, x ≤ a)
    (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top) {d_star : ℕ} (hd_star : 1 ≤ d_star)
    (hvalid : BlockBeforeValid N R need A_top F₀ d_star) :
    let F_bef := blockBeforeExitForb N R need A_top F₀ d_star
    let F_aft := blockAfterExitForb N R need A_top F₀ N_star d_star
    let botL := blockBotForb N R need (F₀.filter (· ≤ a)) L
    N_star \ F_bef = N_star \ blockSweepForb N R need A_top F₀ L ∧
      N_star \ F_bef = N_star \ botL ∧
      F_bef.filter (a < ·) = F_aft.filter (a < ·) ∧
      F_bef ∪ (N_star \ F_bef) = F_aft := by
  intro F_bef F_aft botL
  have hva := (blockBeforeValid_iff_blockAfterValid hN hR hA hF₀A hd_star).mp hvalid
  have hbef := blockBeforeExitForb_eq hN hR hA hF₀A hvalid
  have haft := blockAfterExitForb_eq hN hR hN_star hA hF₀A hd_star hva
  have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
  have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by
    have hv := hva.1; rwa [hF0] at hv
  have hFL := blockSweepForb_eq_of_valid hN hR hA hF₀A le_rfl hv0; rw [← hF0, zero_add] at hFL
  have hs1 : N_star \ F_bef = N_star \ botL := by
    rw [show F_bef = _ from hbef, sdiff_sweep_bot hN_star hA]
  have hs2 : N_star \ blockSweepForb N R need A_top F₀ L = N_star \ botL := by
    rw [hFL, sdiff_sweep_bot hN_star hA]
  refine ⟨hs1.trans hs2.symm, hs1, ?_, ?_⟩
  · rw [show F_bef = _ from hbef, show F_aft = _ from haft]
    ext y; simp only [mem_filter, mem_union, mem_sdiff]
    have hble : ∀ x ∈ botL, x ≤ a := blockBotForb_le hN hR (fun _ hx ↦ (mem_filter.mp hx).2) L
    refine ⟨?_, ?_⟩
    · rintro ⟨(hb | ht) | hu, hya⟩
      · exact absurd (hble y hb) (not_le_of_gt hya)
      · exact ⟨Or.inl (Or.inr ht), hya⟩
      · exact ⟨Or.inr hu, hya⟩
    · rintro ⟨((hb | ⟨hn, _⟩) | ht) | hu, hya⟩
      · exact absurd (hble y hb) (not_le_of_gt hya)
      · exact absurd (hN_star y hn) (not_le_of_gt hya)
      · exact ⟨Or.inl (Or.inr ht), hya⟩
      · exact ⟨Or.inr hu, hya⟩
  · rw [hs1, show F_bef = _ from hbef, show F_aft = _ from haft]
    ext z; simp only [mem_union]; tauto

/-- Explicit red-path height-shift and occupied-set theorem across the `(L + 1)`-column window:
non-overflowing columns place identical slices, overflowing columns shift their top-pool slice down
by `d_star - 1` inside `A_red := botK A_top (d_star + S_tot)`, the `d_star` column moves from
`botK A_red d_star` to `A_red \ botK A_red S_tot`, and the union of placed `> a` rows is `A_red`. -/
theorem blockCommutation_redPath_shift {L a : ℕ} {N R : Fin L → Finset ℕ} {need : Fin L → ℕ}
    {A_top F₀ N_star : Finset ℕ} (hN : ∀ i, ∀ x ∈ N i, x ≤ a) (hR : ∀ i, ∀ x ∈ R i, x ≤ a)
    (hN_star : ∀ x ∈ N_star, x ≤ a) (hA : ∀ y ∈ A_top, a < y) (hF₀A : Disjoint F₀ A_top)
    {d_star : ℕ} (hd_star : 1 ≤ d_star) (hvalid : BlockBeforeValid N R need A_top F₀ d_star) :
    let F_bot := F₀.filter (· ≤ a)
    let S_tot := blockPrefixLoss N R need F_bot L
    let A_red := botK A_top (d_star + S_tot)
    let F_bef_init := F₀ ∪ forbStep (botK A_top d_star)
    let slice_bef (i : Fin L) :=
      blockColSlice (N i) (R i) A_top (need i) (blockSweepForb N R need A_top F_bef_init i.1)
    let slice_aft (i : Fin L) :=
      blockColSlice (N i) (R i) A_top (need i) (blockSweepForb N R need A_top F₀ i.1)
    let star_bef := botK A_top d_star
    let star_aft := blockColSlice N_star ∅ A_top d_star (blockSweepForb N R need A_top F₀ L)
    (∀ i : Fin L, need i ≤ (blockAvailRel N R need F_bot i).card → slice_bef i = slice_aft i) ∧
    (∀ i : Fin L, (blockAvailRel N R need F_bot i).card < need i →
      (slice_bef i).filter (a < ·) =
        botK (A_red \ botK A_red ((d_star - 1) + blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i) ∧
      (slice_aft i).filter (a < ·) =
        botK (A_red \ botK A_red (blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i)) ∧
    (star_bef = botK A_red d_star ∧ star_aft.filter (a < ·) = A_red \ botK A_red S_tot) ∧
    (star_bef ∪ (Finset.univ.biUnion fun i ↦ (slice_bef i).filter (a < ·)) = A_red ∧
      (Finset.univ.biUnion fun i ↦ (slice_aft i).filter (a < ·)) ∪ star_aft.filter (a < ·) =
        A_red) := by
  intro F_bot S_tot A_red F_bef_init slice_bef slice_aft star_bef star_aft
  have hva := (blockBeforeValid_iff_blockAfterValid hN hR hA hF₀A hd_star).mp hvalid
  have hforb_star : forbStep (botK A_top d_star) = botK A_top (d_star - 1) :=
    forbStep_botK_eq hvalid.1
  have hvb : BlockSweepValid N R need A_top (F₀ ∪ botK A_top (d_star - 1)) L := by
    have hv := hvalid.2; rwa [hforb_star] at hv
  have hF0 : F₀ = F₀ ∪ botK A_top 0 := by simp
  have hv0 : BlockSweepValid N R need A_top (F₀ ∪ botK A_top 0) L := by
    have hv := hva.1; rwa [← hF0]
  have hsb_eq : ∀ i : Fin L, slice_bef i =
      if need i ≤ (blockAvailRel N R need F_bot i).card then
        blockAvailNonRel N R need F_bot i ∪ botK (blockAvailRel N R need F_bot i) (need i)
      else blockAvailNonRel N R need F_bot i ∪ blockAvailRel N R need F_bot i ∪
        botK (A_top \ botK A_top ((d_star - 1) + blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i) := fun i ↦ by
    dsimp only [slice_bef, F_bef_init]; rw [hforb_star]
    exact blockColSlice_eq_of_valid hN hR hA hF₀A hvb i
  have hsa_eq : ∀ i : Fin L, slice_aft i =
      if need i ≤ (blockAvailRel N R need F_bot i).card then
        blockAvailNonRel N R need F_bot i ∪ botK (blockAvailRel N R need F_bot i) (need i)
      else blockAvailNonRel N R need F_bot i ∪ blockAvailRel N R need F_bot i ∪
        botK (A_top \ botK A_top (blockPrefixLoss N R need F_bot i.1))
          (blockOvf N R need F_bot i) := fun i ↦ by
    dsimp only [slice_aft]
    have h := blockColSlice_eq_of_valid hN hR hA hF₀A hv0 i
    dsimp only at h; rwa [← hF0, zero_add] at h
  have hNR_le : ∀ i : Fin L,
      ∀ x ∈ blockAvailNonRel N R need F_bot i ∪ blockAvailRel N R need F_bot i, x ≤ a :=
    fun i x hx ↦ (mem_union.mp hx).elim (fun h ↦ hN i x (sdiff_subset h))
      (fun h ↦ hR i x (sdiff_subset h))
  have hA_bot : ∀ {S k}, ∀ y ∈ botK (A_top \ botK A_top S) k, a < y :=
    fun _ hy ↦ hA _ (sdiff_subset (botK_subset _ _ hy))
  have hstar_aft_top : star_aft.filter (a < ·) = botK (A_top \ botK A_top S_tot) d_star := by
    have htop := blockSweepForb_sdiff_top_eq hN hR hA hF₀A le_rfl hv0
    rw [← hF0, zero_add] at htop; dsimp only [star_aft]; rw [blockColSlice_def, empty_union, htop]
    exact filter_top_union_eq (fun x hx ↦ hN_star x (sdiff_subset hx)) hA_bot
  refine ⟨fun i hle ↦ by rw [hsb_eq i, hsa_eq i, ite_eq_left hle, ite_eq_left hle],
    fun i hovf ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hnot : ¬ need i ≤ (blockAvailRel N R need F_bot i).card := not_le_of_gt hovf
    have hstep := blockPrefixLoss_add_ovf_le N R need F_bot i.isLt hovf
    refine ⟨?_, ?_⟩
    · rw [hsb_eq i, ite_eq_right hnot, filter_top_union_eq (hNR_le i) hA_bot]
      exact (botK_sdiff_botK_of_add_le A_top (M := d_star + S_tot) (by dsimp [S_tot]; omega)).symm
    · rw [hsa_eq i, ite_eq_right hnot, filter_top_union_eq (hNR_le i) hA_bot]
      exact (botK_sdiff_botK_of_add_le A_top (M := d_star + S_tot) (by dsimp [S_tot]; omega)).symm
  · exact (botK_botK_of_le A_top (Nat.le_add_right d_star S_tot)).symm
  · rw [hstar_aft_top]
    change _ = botK A_top (d_star + S_tot) \ botK (botK A_top (d_star + S_tot)) S_tot
    rw [botK_botK_of_le A_top (Nat.le_add_left S_tot d_star), add_comm d_star S_tot,
      botK_sdiff_botK A_top S_tot d_star]
  · have hrec : ∀ k ≤ L, star_bef ∪
        ((Finset.univ.filter fun i : Fin L ↦ i.1 < k).biUnion fun i ↦
          (slice_bef i).filter (a < ·)) =
        botK A_top (d_star + blockPrefixLoss N R need F_bot k) := by
      intro k hk; induction k with
      | zero => simp [star_bef]
      | succ k ih =>
        have hk_lt : k < L := Nat.lt_of_succ_le hk
        rw [filter_fin_lt_succ hk_lt, biUnion_insert, union_left_comm, ih hk_lt.le,
          blockPrefixLoss_succ_of_lt N R need F_bot hk_lt]
        by_cases hle : need ⟨k, hk_lt⟩ ≤ (blockAvailRel N R need F_bot ⟨k, hk_lt⟩).card
        · have hempty : (slice_bef ⟨k, hk_lt⟩).filter (a < ·) = ∅ := by
            rw [hsb_eq ⟨k, hk_lt⟩, ite_eq_left hle]
            ext y; simp only [mem_filter, mem_union, notMem_empty, iff_false, not_and]
            exact fun h ↦ h.elim (fun h1 ↦ not_lt_of_ge (hN _ y (sdiff_subset h1)))
              (fun h2 ↦ not_lt_of_ge (hR _ y (sdiff_subset (botK_subset _ _ h2))))
          rw [hempty, empty_union,
            show blockOvf N R need F_bot ⟨k, hk_lt⟩ - 1 = 0 by
              simp [blockOvf, Nat.sub_eq_zero_of_le hle], add_zero]
        · have htop_ik : (slice_bef ⟨k, hk_lt⟩).filter (a < ·) =
              botK (A_top \ botK A_top ((d_star - 1) + blockPrefixLoss N R need F_bot k))
                (blockOvf N R need F_bot ⟨k, hk_lt⟩) := by
            rw [hsb_eq ⟨k, hk_lt⟩, ite_eq_right hle]; exact filter_top_union_eq (hNR_le _) hA_bot
          have hovf_pos : 1 ≤ blockOvf N R need F_bot ⟨k, hk_lt⟩ := by rw [blockOvf]; omega
          rw [htop_ik, union_comm,
            show d_star + blockPrefixLoss N R need F_bot k =
              ((d_star - 1) + blockPrefixLoss N R need F_bot k) + 1 by omega,
            botK_succ_union_botK_sdiff A_top _ hovf_pos]; congr 1; omega
    have hfull := hrec L le_rfl; rwa [filter_fin_lt_self] at hfull
  · rw [hstar_aft_top]
    have hsub : (Finset.univ.biUnion fun i : Fin L ↦ (slice_aft i).filter (a < ·)) ⊆
        botK A_top (S_tot + 1) := by
      refine biUnion_subset.mpr fun i _ ↦ ?_
      by_cases hle : need i ≤ (blockAvailRel N R need F_bot i).card
      · rw [hsa_eq i, ite_eq_left hle]; intro y hy
        rcases mem_filter.mp hy with ⟨hmem, hya⟩
        exact (mem_union.mp hmem).elim
          (fun h1 ↦ absurd (hN i y (sdiff_subset h1)) (not_le_of_gt hya))
          (fun h2 ↦ absurd (hR i y (sdiff_subset (botK_subset _ _ h2))) (not_le_of_gt hya))
      · rw [hsa_eq i, ite_eq_right hle, filter_top_union_eq (hNR_le i) hA_bot]
        have hstep := blockPrefixLoss_add_ovf_le N R need F_bot i.isLt (not_le.mp hle)
        exact Subset.trans (by rw [← botK_union_botK_sdiff]; exact subset_union_right)
          (botK_mono_right A_top (by dsimp [S_tot]; omega))
    have hrec0 : ∀ k ≤ L, botK A_top (blockPrefixLoss N R need F_bot k) ⊆
        (Finset.univ.filter fun i : Fin L ↦ i.1 < k).biUnion fun i ↦
          (slice_aft i).filter (a < ·) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < L := Nat.lt_of_succ_le hk
        rw [filter_fin_lt_succ hk_lt, biUnion_insert,
          blockPrefixLoss_succ_of_lt N R need F_bot hk_lt]
        by_cases hle : need ⟨k, hk_lt⟩ ≤ (blockAvailRel N R need F_bot ⟨k, hk_lt⟩).card
        · rw [show blockOvf N R need F_bot ⟨k, hk_lt⟩ - 1 = 0 by
            simp [blockOvf, Nat.sub_eq_zero_of_le hle], add_zero]
          exact (ih hk_lt.le).trans subset_union_right
        · rw [← botK_union_botK_sdiff]
          refine union_subset ((ih hk_lt.le).trans subset_union_right)
            ((botK_mono_right _ (Nat.sub_le _ 1)).trans ?_)
          rw [hsa_eq ⟨k, hk_lt⟩, ite_eq_right hle, filter_top_union_eq (hNR_le _) hA_bot]
          exact subset_union_left
    have hlow := hrec0 L le_rfl; rw [filter_fin_lt_self] at hlow
    refine Subset.antisymm (union_subset (hsub.trans
      (botK_mono_right A_top (by dsimp [S_tot]; omega))) ?_) ?_ <;>
    · dsimp only [A_red]
      rw [show d_star + S_tot = S_tot + d_star from add_comm _ _, ← botK_union_botK_sdiff]
      first | exact subset_union_right | exact union_subset_union_left hlow

end BlockCommutation

/-! ### General Down-Flushing Compatibility and Maximality Criterion -/

section SliceMaximality

/-- Rows forbidden before column `x` by columns strictly to the right of `x`. -/
def sliceForb {m : ℕ} (C : Fin (m + 1) → Finset ℕ) (x : Fin (m + 1)) : Finset ℕ :=
  (Finset.univ.filter (x < ·)).biUnion fun x' ↦ forbStep (C x')

/-- Definitional expansion of `sliceForb`. -/
theorem sliceForb_def {m : ℕ} (C : Fin (m + 1) → Finset ℕ) (x : Fin (m + 1)) :
    sliceForb C x = (Finset.univ.filter (x < ·)).biUnion fun x' ↦ forbStep (C x') := rfl

@[simp, grind =] theorem sliceForb_last {m : ℕ} (C : Fin (m + 1) → Finset ℕ) :
    sliceForb C (Fin.last m) = ∅ := by
  ext y; simp only [sliceForb_def, mem_biUnion, mem_filter, mem_univ, true_and, notMem_empty,
    iff_false, not_exists, not_and]
  exact fun x hx ↦ absurd hx (not_lt_of_ge (Fin.le_last x))

/-- Right-to-left step recursion for `sliceForb` from `x.succ` to `x.castSucc`. -/
theorem sliceForb_castSucc {m : ℕ} (C : Fin (m + 1) → Finset ℕ) (x : Fin m) :
    sliceForb C x.castSucc = sliceForb C x.succ ∪ forbStep (C x.succ) := by
  rw [sliceForb_def, sliceForb_def]
  have hfilt : (Finset.univ.filter (x.castSucc < ·)) =
      insert x.succ (Finset.univ.filter (x.succ < ·)) := by
    ext x'; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]; omega
  rw [hfilt, biUnion_insert, union_comm]

/-- `sliceForb C` is antitone in the column index `x`. -/
theorem sliceForb_antitone {m : ℕ} (C : Fin (m + 1) → Finset ℕ) {x₁ x₂ : Fin (m + 1)}
    (hx : x₁ ≤ x₂) : sliceForb C x₂ ⊆ sliceForb C x₁ := by
  intro y hy; rw [sliceForb_def, mem_biUnion] at hy ⊢; rcases hy with ⟨x', hx', hy'⟩
  exact ⟨x', mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hx (mem_filter.mp hx').2⟩, hy'⟩

/-- Elementwise characterization of `sliceForb C x`. -/
theorem mem_sliceForb {m : ℕ} {C : Fin (m + 1) → Finset ℕ} {x : Fin (m + 1)} {y : ℕ} :
    y ∈ sliceForb C x ↔ ∃ x' : Fin (m + 1), x < x' ∧ y ∈ forbStep (C x') := by simp [sliceForb_def]

/-- Lattice point set assembled from a family of column slices `C : Fin (m + 1) → Finset ℕ`. -/
def sliceNodes {m : ℕ} (C : Fin (m + 1) → Finset ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun x ↦ (C x).image (x.1, ·)

/-- Definitional expansion of `sliceNodes`. -/
theorem sliceNodes_def {m : ℕ} (C : Fin (m + 1) → Finset ℕ) :
    sliceNodes C = Finset.univ.biUnion fun x ↦ (C x).image (x.1, ·) := rfl

@[simp, grind =] theorem mem_sliceNodes {m : ℕ} {C : Fin (m + 1) → Finset ℕ} {p : ℕ × ℕ} :
    p ∈ sliceNodes C ↔ ∃ hx : p.1 ≤ m, p.2 ∈ C ⟨p.1, Nat.lt_succ_of_le hx⟩ := by
  rcases p with ⟨px, py⟩
  simp only [sliceNodes_def, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨x, y, hy, h1, h2⟩ ↦ ⟨h1 ▸ Nat.lt_succ_iff.mp x.isLt, by subst h1 h2; exact hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨⟨px, Nat.lt_succ_of_le hx⟩, py, hy, rfl, rfl⟩⟩

@[simp] theorem filter_fst_sliceNodes_image_snd {m : ℕ} (C : Fin (m + 1) → Finset ℕ)
    (x : Fin (m + 1)) :
    ((sliceNodes C).filter fun p ↦ p.1 = x.1).image Prod.snd = C x := by
  ext y; simp only [mem_image, mem_filter, mem_sliceNodes]
  exact ⟨fun ⟨⟨_, _⟩, ⟨⟨_, hy'⟩, rfl⟩, rfl⟩ ↦ hy',
    fun hy ↦ ⟨(x.1, y), ⟨⟨Nat.lt_succ_iff.mp x.isLt, hy⟩, rfl⟩, rfl⟩⟩

/-- Total cardinality of `sliceNodes C` equals the sum of column slice cardinalities. -/
theorem card_sliceNodes {m : ℕ} (C : Fin (m + 1) → Finset ℕ) :
    (sliceNodes C).card = ∑ x : Fin (m + 1), (C x).card := by
  rw [sliceNodes_def, card_biUnion]
  · exact sum_congr rfl fun x _ ↦ card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
  · intro x₁ _ x₂ _ hne; refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rcases mem_image.mp hp₁ with ⟨_, _, rfl⟩; rcases mem_image.mp hp₂ with ⟨_, _, heq⟩
    exact Fin.ext (congrArg Prod.fst heq).symm

/-- General down-flushing pairwise $\nu$-compatibility theorem on any left-bounded shape `D`: if
each `y ∈ C x` lies in `D \ sliceForb C x` and `C x` is downward closed on unforbidden relevant
rows (`a y₁ < x`), then `sliceNodes C` is pairwise $\nu$-compatible. -/
theorem isPairwiseNuCompatible_sliceNodes {n : ℕ} {ν : Fin (n + 1) → ℕ} {a : Fin (n + 1) → ℕ}
    {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (C : Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (ha : ∀ x, ∀ y ∈ C x, (x.1, y) ∈ D ∧ y ∉ sliceForb C x)
    (hb : ∀ x y₁ y₂ (hy₁ : y₁ ≤ n), y₁ < y₂ → y₂ ∈ C x → (x.1, y₁) ∈ D →
      a ⟨y₁, Nat.lt_succ_of_le hy₁⟩ < x.1 → y₁ ∉ sliceForb C x → y₁ ∈ C x) :
    IsPairwiseNuCompatible ν (sliceNodes C) := by
  have hsubD : sliceNodes C ⊆ D := fun p hp ↦
    let ⟨hx, hy⟩ := mem_sliceNodes.mp hp; (ha ⟨p.1, Nat.lt_succ_of_le hx⟩ p.2 hy).1
  have hsubF : sliceNodes C ⊆ ferrersFinset ν := hsubD.trans hD.subset_ferrersFinset
  have haux : ∀ p ∈ sliceNodes C, ∀ q ∈ sliceNodes C, p.1 < q.1 → p.2 < q.2 →
      IsFerrersPoint ν (q.1, p.2) → False := fun p hp q hq hlt1 hlt2 hbr ↦ by
    rcases mem_sliceNodes.mp hp with ⟨hxp, hyp⟩; rcases mem_sliceNodes.mp hq with ⟨hxq, hyq⟩
    let xp : Fin (NuPath.eastCount ν + 1) := ⟨p.1, Nat.lt_succ_of_le hxp⟩
    let xq : Fin (NuPath.eastCount ν + 1) := ⟨q.1, Nat.lt_succ_of_le hxq⟩
    have hxpq : xp < xq := hlt1
    rcases (hD.2.2.2 p).mp (hsubD hp) with ⟨hp2, hap, _⟩
    have ha_lt : a ⟨p.2, Nat.lt_succ_of_le hp2⟩ < xq.1 := lt_of_le_of_lt hap hlt1
    have hqpD : (xq.1, p.2) ∈ D :=
      (hD.2.2.2 (xq.1, p.2)).mpr ⟨hp2, ha_lt.le, (isFerrersPoint_iff ν _).mp hbr |>.2⟩
    by_cases hforb_q : p.2 ∈ sliceForb C xq
    · exact (ha xp p.2 hyp).2 (sliceForb_antitone C hxpq.le hforb_q)
    · exact (ha xp p.2 hyp).2 (mem_sliceForb.mpr ⟨xq, hxpq,
        mem_forbStep.mpr ⟨hb xq p.2 q.2 hp2 hlt2 hyq hqpD ha_lt hforb_q, q.2, hyq, hlt2⟩⟩)
  intro p hp q hq hincomp
  rw [nuIncompatible_iff_corners (hsubF hp) (hsubF hq)] at hincomp
  rcases hincomp with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hbr⟩
  · rw [max_eq_right h1.le, min_eq_left h2.le] at hbr; exact haux p hp q hq h1 h2 hbr
  · rw [max_eq_left h1.le, min_eq_right h2.le] at hbr; exact haux q hq p hp h1 h2 hbr

/-- Unreduced cardinality maximality criterion: if `C` satisfies `(ha)` and `(hb)` on `D` and
`∑ x, (C x).card = NuPath.eastCount ν + n + 1`, then `sliceNodes C` is maximal in `D`. -/
theorem isMaximalCompatible_sliceNodes_of_card_eq {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (C : Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (ha : ∀ x, ∀ y ∈ C x, (x.1, y) ∈ D ∧ y ∉ sliceForb C x)
    (hb : ∀ x y₁ y₂ (hy₁ : y₁ ≤ n), y₁ < y₂ → y₂ ∈ C x → (x.1, y₁) ∈ D →
      a ⟨y₁, Nat.lt_succ_of_le hy₁⟩ < x.1 → y₁ ∉ sliceForb C x → y₁ ∈ C x)
    (hcard : ∑ x : Fin (NuPath.eastCount ν + 1), (C x).card = NuPath.eastCount ν + n + 1) :
    IsMaximalCompatible ν D (sliceNodes C) := by
  have hsubD : sliceNodes C ⊆ D := fun p hp ↦
    let ⟨hx, hy⟩ := mem_sliceNodes.mp hp; (ha ⟨p.1, Nat.lt_succ_of_le hx⟩ p.2 hy).1
  have hcomp := isPairwiseNuCompatible_sliceNodes hD C ha hb
  have hmaxF := isMaximalCompatible_of_card_eq (hsubD.trans hD.subset_ferrersFinset) hcomp
    ((card_sliceNodes C).trans hcard)
  exact ⟨hsubD, hcomp, fun q hqD hins ↦ hmaxF.2.2 q (hD.subset_ferrersFinset hqD) hins⟩

/-- Every left-boundary coordinate `a y` of a left-bounded shape `D` is at most `eastCount ν`. -/
theorem leftBound_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {a : Fin (n + 1) → ℕ}
    {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D) (y : Fin (n + 1)) :
    a y ≤ NuPath.eastCount ν :=
  isFerrersPoint_fst_le_eastCount (p := (a y, y.1)) ⟨Nat.lt_succ_iff.mp y.isLt, hD.2.2.1 y⟩

/-- Reduced down-flushing maximality criterion: if `C` satisfies `(ha)` and `(hb)` on `D`, includes
every unforbidden left-boundary point `(a y, y)`, and places a relevant point (`a y < x`) in each
column `x ≥ 1`, then `biUnion forbStep = range n` and `IsMaximalCompatible ν D (sliceNodes C)`. -/
theorem isMaximalCompatible_sliceNodes_of_nonRel_rel {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {a : Fin (n + 1) → ℕ} {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (C : Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (ha : ∀ x, ∀ y ∈ C x, (x.1, y) ∈ D ∧ y ∉ sliceForb C x)
    (hb : ∀ x y₁ y₂ (hy₁ : y₁ ≤ n), y₁ < y₂ → y₂ ∈ C x → (x.1, y₁) ∈ D →
      a ⟨y₁, Nat.lt_succ_of_le hy₁⟩ < x.1 → y₁ ∉ sliceForb C x → y₁ ∈ C x)
    (hc_left : ∀ y : Fin (n + 1),
      let xa : Fin (NuPath.eastCount ν + 1) :=
        ⟨a y, Nat.lt_succ_of_le (leftBound_le_eastCount hD y)⟩
      y.1 ∉ sliceForb C xa → y.1 ∈ C xa)
    (hc_rel : ∀ x : Fin (NuPath.eastCount ν + 1), 1 ≤ x.1 →
      ∃ y ∈ C x, ∃ hy : y ≤ n, a ⟨y, Nat.lt_succ_of_le hy⟩ < x.1) :
    Finset.univ.biUnion (fun x ↦ forbStep (C x)) = Finset.range n ∧
      ∑ x : Fin (NuPath.eastCount ν + 1), (C x).card = NuPath.eastCount ν + n + 1 ∧
      IsMaximalCompatible ν D (sliceNodes C) := by
  let m := NuPath.eastCount ν
  let x0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hy_le_n : ∀ x, ∀ y ∈ C x, y ≤ n := fun x y hy ↦ ((hD.2.2.2 (x.1, y)).mp (ha x y hy).1).1
  have hn_not_forb : ∀ x, n ∉ forbStep (C x) := fun x hn ↦
    let ⟨z, hz, hnz⟩ := (mem_forbStep.mp hn).2; absurd (hy_le_n x z hz) (not_le_of_gt hnz)
  have hn_mem_0 : n ∈ C x0 := by
    have hlast := hc_left (Fin.last n)
    have hxa : (⟨a (Fin.last n),
        Nat.lt_succ_of_le (leftBound_le_eastCount hD (Fin.last n))⟩ : Fin (m + 1)) = x0 :=
      Fin.ext hD.2.1
    dsimp only at hlast; rw [hxa] at hlast
    exact hlast fun hm ↦ let ⟨x', _, hx'⟩ := mem_sliceForb.mp hm; hn_not_forb x' hx'
  have hne_col : ∀ x : Fin (m + 1), (C x).Nonempty := fun x ↦
    if hx1 : 1 ≤ x.1 then let ⟨y, hy, _⟩ := hc_rel x hx1; ⟨y, hy⟩
    else (Fin.ext (by dsimp [x0]; omega) : x = x0) ▸ ⟨n, hn_mem_0⟩
  have hdisj_forb : ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint
      fun x ↦ forbStep (C x) := fun x₁ _ x₂ _ hne ↦ disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · exact (ha x₁ y (forbStep_subset _ hy₁)).2 (mem_sliceForb.mpr ⟨x₂, hlt, hy₂⟩)
    · exact hne heq
    · exact (ha x₂ y (forbStep_subset _ hy₂)).2 (mem_sliceForb.mpr ⟨x₁, hgt, hy₁⟩)
  have hbi_eq : Finset.univ.biUnion (fun x ↦ forbStep (C x)) = Finset.range n := by
    ext y; simp only [mem_biUnion, mem_univ, true_and, mem_range]
    refine ⟨fun ⟨x, hy⟩ ↦ let ⟨z, hz, hyz⟩ := (mem_forbStep.mp hy).2;
      lt_of_lt_of_le hyz (hy_le_n x z hz), fun hyn ↦ ?_⟩
    let yi : Fin (n + 1) := ⟨y, Nat.lt_succ_of_le hyn.le⟩
    let xa : Fin (m + 1) := ⟨a yi, Nat.lt_succ_of_le (leftBound_le_eastCount hD yi)⟩
    by_cases hsf : y ∈ sliceForb C xa
    · rcases mem_sliceForb.mp hsf with ⟨x', _, hx'⟩; exact ⟨x', hx'⟩
    · have hy_xa : y ∈ C xa := hc_left yi hsf
      by_cases hxa1 : 1 ≤ xa.1
      · rcases hc_rel xa hxa1 with ⟨z, hz_xa, hzn, haz⟩
        refine ⟨xa, mem_forbStep.mpr ⟨hy_xa, z, hz_xa, by_contra fun hle ↦ ?_⟩⟩
        exact absurd (hD.1 (Fin.le_def.mpr (not_lt.mp hle) :
          (⟨z, Nat.lt_succ_of_le hzn⟩ : Fin (n + 1)) ≤ yi)) (not_le_of_gt haz)
      · have hxa0 : xa = x0 := Fin.ext (by dsimp [xa, x0] at hxa1 ⊢; omega)
        exact ⟨x0, mem_forbStep.mpr ⟨hxa0 ▸ hy_xa, n, hn_mem_0, hyn⟩⟩
  have hsum_card : ∑ x : Fin (m + 1), (C x).card = m + n + 1 := by
    have hstep : ∀ x : Fin (m + 1), (C x).card = (forbStep (C x)).card + 1 := fun x ↦ by
      rw [card_forbStep]; have := Finset.card_pos.mpr (hne_col x); omega
    calc ∑ x : Fin (m + 1), (C x).card
      _ = ∑ x : Fin (m + 1), ((forbStep (C x)).card + 1) := sum_congr rfl fun x _ ↦ hstep x
      _ = (∑ x : Fin (m + 1), (forbStep (C x)).card) + (m + 1) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ = (Finset.univ.biUnion fun x ↦ forbStep (C x)).card + (m + 1) := by
          rw [card_biUnion hdisj_forb]
      _ = m + n + 1 := by rw [hbi_eq, card_range]; omega
  exact ⟨hbi_eq, hsum_card, isMaximalCompatible_sliceNodes_of_card_eq hD C ha hb hsum_card⟩

/-- Direct unreduced `botK` flush corollary yielding `IsMaximalCompatible ν D (sliceNodes C)`. -/
theorem isMaximalCompatible_unreducedFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {a : Fin (n + 1) → ℕ}
    {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (C : Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (colNeed : Fin (NuPath.eastCount ν + 1) → ℕ)
    (hC : ∀ x, C x =
      botK (((Finset.Icc 0 n).filter fun y ↦ (x.1, y) ∈ D) \ sliceForb C x) (colNeed x))
    (hfit : ∀ x,
      colNeed x ≤ (((Finset.Icc 0 n).filter fun y ↦ (x.1, y) ∈ D) \ sliceForb C x).card)
    (hsum : ∑ x : Fin (NuPath.eastCount ν + 1), colNeed x = NuPath.eastCount ν + n + 1) :
    IsMaximalCompatible ν D (sliceNodes C) := by
  refine isMaximalCompatible_sliceNodes_of_card_eq hD C (fun x y hy ↦ ?_)
    (fun x y₁ y₂ hy₁ hlt hy₂ hy₁D _ hy₁_nf ↦ ?_) ?_
  · rw [hC x] at hy; have hs := mem_sdiff.mp (botK_subset _ _ hy)
    exact ⟨(mem_filter.mp hs.1).2, hs.2⟩
  · rw [hC x] at hy₂ ⊢
    exact mem_botK_of_lt hy₂
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hy₁⟩, hy₁D⟩, hy₁_nf⟩) hlt
  · rw [← hsum]; exact sum_congr rfl fun x _ ↦ by rw [hC x, card_botK (hfit x)]

/-- Direct reduced `botK` flush corollary yielding `IsMaximalCompatible ν D (sliceNodes C)`. -/
theorem isMaximalCompatible_reducedFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {a : Fin (n + 1) → ℕ}
    {D : Finset (ℕ × ℕ)} (hD : IsLeftBoundedShape ν a D)
    (C : Fin (NuPath.eastCount ν + 1) → Finset ℕ)
    (relNeed : Fin (NuPath.eastCount ν) → ℕ)
    (hC : ∀ x : Fin (NuPath.eastCount ν + 1), C x =
      (((Finset.Icc 0 n).filter fun y ↦
          (x.1, y) ∈ D ∧ ∀ hy : y ≤ n, a ⟨y, Nat.lt_succ_of_le hy⟩ = x.1) \ sliceForb C x) ∪
        if hx : 1 ≤ x.1 then
          botK (((Finset.Icc 0 n).filter fun y ↦
              (x.1, y) ∈ D ∧ ∀ hy : y ≤ n, a ⟨y, Nat.lt_succ_of_le hy⟩ < x.1) \ sliceForb C x)
            (relNeed ⟨x.1 - 1, by have := x.isLt; omega⟩)
        else ∅)
    (hpos : ∀ j : Fin (NuPath.eastCount ν), 1 ≤ relNeed j)
    (hfit : ∀ j : Fin (NuPath.eastCount ν),
      let x : Fin (NuPath.eastCount ν + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
      relNeed j ≤ (((Finset.Icc 0 n).filter fun y ↦
        (x.1, y) ∈ D ∧ ∀ hy : y ≤ n, a ⟨y, Nat.lt_succ_of_le hy⟩ < x.1) \ sliceForb C x).card) :
    IsMaximalCompatible ν D (sliceNodes C) := by
  refine (isMaximalCompatible_sliceNodes_of_nonRel_rel hD C (fun x y hy ↦ ?_)
    (fun x y₁ y₂ hy₁ hlt hy₂ hy₁D ha₁ hy₁_nf ↦ ?_) (fun y hy_nf ↦ ?_) (fun x hx1 ↦ ?_)).2.2
  · rw [hC x, mem_union] at hy; rcases hy with hyN | hyR
    · rcases mem_sdiff.mp hyN with ⟨hf, hnf⟩; exact ⟨(mem_filter.mp hf).2.1, hnf⟩
    · by_cases hx1 : 1 ≤ x.1
      · rw [dite_eq_left hx1] at hyR
        rcases mem_sdiff.mp (botK_subset _ _ hyR) with ⟨hf, hnf⟩
        exact ⟨(mem_filter.mp hf).2.1, hnf⟩
      · rw [dite_eq_right hx1] at hyR; exact (notMem_empty _ hyR).elim
  · have hx1 : 1 ≤ x.1 := by omega
    rw [hC x, dite_eq_left hx1, mem_union] at hy₂ ⊢; rcases hy₂ with hy₂N | hy₂R
    · rcases (mem_filter.mp (mem_sdiff.mp hy₂N).1).2 with ⟨hy₂D, ha₂_eq⟩
      rcases (hD.2.2.2 (x.1, y₂)).mp hy₂D with ⟨hy₂n, _, _⟩
      have hanti := hD.1 (Fin.le_def.mpr hlt.le :
        (⟨y₁, Nat.lt_succ_of_le hy₁⟩ : Fin (n + 1)) ≤ ⟨y₂, Nat.lt_succ_of_le hy₂n⟩)
      have := ha₂_eq hy₂n; omega
    · exact Or.inr (mem_botK_of_lt hy₂R (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hy₁⟩, hy₁D, fun _ ↦ ha₁⟩, hy₁_nf⟩) hlt)
  · let xa : Fin (NuPath.eastCount ν + 1) :=
      ⟨a y, Nat.lt_succ_of_le (leftBound_le_eastCount hD y)⟩
    rw [hC xa]; refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.zero_le _, Nat.lt_succ_iff.mp y.isLt⟩, ?_, fun _ ↦ rfl⟩, hy_nf⟩)
    exact (hD.2.2.2 (a y, y.1)).mpr ⟨Nat.lt_succ_iff.mp y.isLt, le_rfl, hD.2.2.1 y⟩
  · let j : Fin (NuPath.eastCount ν) := ⟨x.1 - 1, by have := x.isLt; omega⟩
    have hxj : x = ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext (by dsimp [j]; omega)
    rcases botK_nonempty (hpos j) (hxj ▸ hfit j) with ⟨y, hy⟩
    rcases (mem_filter.mp (mem_sdiff.mp (botK_subset _ _ hy)).1) with ⟨hyIcc, _, ha_lt⟩
    exact ⟨y, by rw [hC x, dite_eq_left hx1]; exact mem_union_right _ hy,
      (mem_Icc.mp hyIcc).2, ha_lt (mem_Icc.mp hyIcc).2⟩

end SliceMaximality

/-! ### Joint Non-Vacuity Benchmark Witness -/

section Benchmarks

/-- Concrete non-vacuity witness for `blockBeforeValid_iff_blockAfterValid` and
`blockBeforeExitForb_eq_blockAfterExitForb_empty` (`a = 1`, `A_top = {2, 3, 4}`, `d_star = 2`). -/
theorem flushBlockShift_commutation_benchmark :
    let N : Fin 2 → Finset ℕ := ![∅, ∅]
    let R : Fin 2 → Finset ℕ := ![{1}, {0}]
    let need : Fin 2 → ℕ := ![3, 1]
    let A_top : Finset ℕ := {2, 3, 4}
    BlockBeforeValid N R need A_top ∅ 2 ∧
      BlockAfterValid N R need A_top ∅ 2 ∧
      blockBeforeExitForb N R need A_top ∅ 2 = {1, 2, 3} ∧
      blockAfterExitForb N R need A_top ∅ ∅ 2 = {1, 2, 3} := by
  intro N R need A_top
  have hN : ∀ i, ∀ x ∈ N i, x ≤ 1 := fun i ↦ by fin_cases i <;> decide
  have hR : ∀ i, ∀ x ∈ R i, x ≤ 1 := fun i ↦ by fin_cases i <;> decide
  have hA : ∀ y ∈ A_top, 1 < y := by decide
  have hbef : BlockBeforeValid N R need A_top ∅ 2 := by
    rw [blockBeforeValid_iff_bound hN hR hA (disjoint_empty_left _) (by decide)]; decide
  have haft := (blockBeforeValid_iff_blockAfterValid hN hR hA (disjoint_empty_left _)
    (by decide)).mp hbef
  have heq := blockBeforeExitForb_eq_blockAfterExitForb_empty hN hR hA
    (disjoint_empty_left _) (by decide) hbef
  have hval : blockBeforeExitForb N R need A_top ∅ 2 = {1, 2, 3} := by
    rw [blockBeforeExitForb_eq hN hR hA (disjoint_empty_left _) hbef]; decide
  exact ⟨hbef, haft, hval, heq.symm.trans hval⟩

end Benchmarks

end Papers.arxiv_2305_02250
