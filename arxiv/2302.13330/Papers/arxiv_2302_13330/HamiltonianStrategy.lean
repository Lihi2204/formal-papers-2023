module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_13330.HamiltonianStrategyCore

/-!
# Section 5.1 Hamiltonian Strategy Invariants, Color Counts, and One-Step Deltas

Inductive `IsPathList`/disjointness/red-separation invariants, six-set color partition bounds, and
exact one-step `(ΔX, ΔY, ΔR)` updates for `hamAdaptiveStrategy` under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* (`arXiv:2302.13330`).
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 3: Color Partition Bounds and Inductive State Invariant -/

section ColorPartitionAndInvariant

private lemma isRedAt_iff {n : ℕ} (st : HamState n) (i : ℕ) :
    st.isRedAt i = true ↔ ∃ h : i < st.path.length, st.isRed st.path[i] = true := by
  simp only [HamState.isRedAt_def]; split_ifs with hi
  exacts [⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩, by simp [hi]]

private lemma isGreen_iff {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isGreen u = true ↔
      ∃ i, ∃ hi : i < st.path.length, st.isGreenAt i = true ∧ st.path[i] = u := by
  simp only [HamState.isGreen_def, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hg, h⟩ ↦ ⟨i, hi, hg, by simpa [hi] using h⟩,
    fun ⟨i, hi, hg, h⟩ ↦ ⟨i, hi, hg, h ▸ List.getElem?_eq_getElem hi⟩⟩

private lemma isDist2_iff {n : ℕ} (st : HamState n) (u : Fin n) :
    st.isDist2 u = true ↔
      ∃ i, ∃ hi : i < st.path.length, st.isDist2At i = true ∧ st.path[i] = u := by
  simp only [HamState.isDist2_def, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun ⟨i, hi, hd, h⟩ ↦ ⟨i, hi, hd, by simpa [hi] using h⟩,
    fun ⟨i, hi, hd, h⟩ ↦ ⟨i, hi, hd, h ▸ List.getElem?_eq_getElem hi⟩⟩

private lemma isGreen_getElem {n : ℕ} {st : HamState n} (hnd : st.path.Nodup)
    {i : ℕ} (hi : i < st.path.length) : st.isGreen st.path[i] = st.isGreenAt i :=
  Bool.eq_iff_iff.mpr <| by
    rw [isGreen_iff]; exact ⟨fun ⟨_, _, h, heq⟩ ↦ (List.Nodup.getElem_inj_iff hnd).mp heq ▸ h,
      fun h ↦ ⟨i, hi, h, rfl⟩⟩

private lemma isDist2_getElem {n : ℕ} {st : HamState n} (hnd : st.path.Nodup)
    {i : ℕ} (hi : i < st.path.length) : st.isDist2 st.path[i] = st.isDist2At i :=
  Bool.eq_iff_iff.mpr <| by
    rw [isDist2_iff]; exact ⟨fun ⟨_, _, h, heq⟩ ↦ (List.Nodup.getElem_inj_iff hnd).mp heq ▸ h,
      fun h ↦ ⟨i, hi, h, rfl⟩⟩

private lemma mem_path_of_isGreen {n : ℕ} {st : HamState n} {u : Fin n}
    (hg : st.isGreen u = true) : u ∈ st.path :=
  let ⟨_, hi, _, h⟩ := (isGreen_iff st u).mp hg; h ▸ List.getElem_mem hi

private lemma not_isRed_of_isGreen {n : ℕ} {st : HamState n} {u : Fin n}
    (hg : st.isGreen u = true) : st.isRed u = false := by
  obtain ⟨i, hi, hgi, rfl⟩ := (isGreen_iff st u).mp hg
  simp only [HamState.isGreenAt_def, Bool.and_eq_true, Bool.not_eq_true'] at hgi
  simpa only [HamState.isRedAt_def, hi, ↓reduceDIte] using hgi.1.2

private lemma not_isGreen_of_isDist2 {n : ℕ} {st : HamState n} (hnd : st.path.Nodup) {u : Fin n}
    (hd : st.isDist2 u = true) : st.isGreen u = false := by
  obtain ⟨i, hi, hdi, rfl⟩ := (isDist2_iff st u).mp hd; rw [isGreen_getElem hnd hi]
  simp only [HamState.isDist2At_def, Bool.and_eq_true, Bool.not_eq_true'] at hdi; exact hdi.1.2

private lemma filter_path_card {n : ℕ} {st : HamState n} {p : Fin n → Bool} {q : ℕ → Bool}
    (hpq : ∀ i, (hi : i < st.path.length) → p st.path[i] = q i) :
    (st.path.filter p).length = ((Finset.range st.path.length).filter fun i ↦ q i = true).card := by
  have h1 : ∀ (L : List (Fin n)), (L.filter p).length =
      ((Finset.range L.length).filter fun i ↦ L[i]?.elim false p = true).card := fun L ↦ by
    induction L with
    | nil => simp
    | cons a xs ih =>
      rw [List.filter_cons, List.length_cons, Finset.card_filter, Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ]
      rw [Finset.card_filter] at ih; by_cases hp : p a = true <;> simp [hp, ih, Nat.add_comm]
  rw [h1]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, by rwa [List.getElem?_eq_getElem hi, Option.elim_some, hpq i hi] at h⟩,
    fun ⟨hi, h⟩ ↦ ⟨hi, by rwa [List.getElem?_eq_getElem hi, Option.elim_some, hpq i hi]⟩⟩

private lemma red_green_nonRG_length {n : ℕ} (st : HamState n) :
    st.numRed + (st.path.filter st.isGreen).length + st.nonRGList.length = st.path.length := by
  have hL : ∀ L : List (Fin n), (L.filter st.isRed).length + (L.filter st.isGreen).length +
      (L.filter fun u ↦ !st.isRed u && !st.isGreen u).length = L.length := fun L ↦ by
    induction L with
    | nil => simp
    | cons a xs ih =>
      simp only [List.filter_cons]; cases hr : st.isRed a <;> cases hg : st.isGreen a
      · simp [List.length_cons]; omega
      · simp [List.length_cons]; omega
      · simp [List.length_cons]; omega
      · exact absurd (not_isRed_of_isGreen hg) (by simp [hr])
  rw [HamState.numRed_def, HamState.nonRGList_def]; exact hL st.path

private lemma dist2_length_le {n : ℕ} {st : HamState n} (hnd : st.path.Nodup) :
    (st.path.filter st.isDist2).length ≤ 2 * st.numRed := by
  let R := (Finset.range st.path.length).filter fun i ↦ st.isRedAt i = true
  let D2 := (Finset.range st.path.length).filter fun i ↦ st.isDist2At i = true
  rw [filter_path_card (q := st.isDist2At) fun i hi ↦ isDist2_getElem hnd hi, HamState.numRed_def,
    filter_path_card (q := st.isRedAt) fun i hi ↦ by simp [HamState.isRedAt_def, hi]]
  change D2.card ≤ 2 * R.card
  have hsub : D2 ⊆ R.image (· + 2) ∪ R.image (· - 2) := fun i hi ↦ by
    simp only [D2, Finset.mem_filter, Finset.mem_range, HamState.isDist2At_def,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨_, _, ⟨_, h2⟩ | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 2, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((isRedAt_iff st (i + 2)).mp h2).1, h2⟩, by omega⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
    have := Nat.add_le_add (Finset.card_image_le (f := (· + 2)) (s := R))
      (Finset.card_image_le (f := (· - 2)) (s := R)); omega))

private lemma green_card_bounds {n : ℕ} {st : HamState n} (hnd : st.path.Nodup)
    (hsep : ∀ i j : ℕ, i < j → j < st.path.length →
      st.isRedAt i = true → st.isRedAt j = true → i + 3 ≤ j) :
    2 * st.numRed - 2 ≤ (st.path.filter st.isGreen).length ∧
      (st.path.filter st.isGreen).length ≤ 2 * st.numRed := by
  let R := (Finset.range st.path.length).filter fun i ↦ st.isRedAt i = true
  let G := (Finset.range st.path.length).filter fun i ↦ st.isGreenAt i = true
  rw [HamState.numRed_def, filter_path_card fun i hi ↦ isGreen_getElem hnd hi,
    filter_path_card (q := st.isRedAt) fun i hi ↦ by simp [HamState.isRedAt_def, hi]]
  change 2 * R.card - 2 ≤ G.card ∧ G.card ≤ 2 * R.card; refine ⟨?_, ?_⟩
  · let Rs := R.filter (· + 1 < st.path.length); let Rp := R.filter (0 < ·)
    have hRs : Rs.image (· + 1) ⊆ G := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hjR, hj_lt⟩ := Finset.mem_filter.mp hj; have hjr := (Finset.mem_filter.mp hjR).2
      have hnot : st.isRedAt (j + 1) = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := hsep j (j + 1) (by omega) hj_lt hjr h; omega
      simp [G, hj_lt, HamState.isGreenAt_def, hnot, hjr]
    have hRp : Rp.image (· - 1) ⊆ G := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hjR, hj0⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj_lt, hjr⟩ := Finset.mem_filter.mp hjR; rw [Finset.mem_range] at hj_lt
      have hnot : st.isRedAt (j - 1) = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := hsep (j - 1) j (by omega) hj_lt h hjr; omega
      simp [G, HamState.isGreenAt_def, show j - 1 < st.path.length by omega, hnot,
        show st.isRedAt (j - 1 + 1) = true by simpa [Nat.sub_add_cancel hj0] using hjr]
    have hdisj : Disjoint (Rs.image (· + 1)) (Rp.image (· - 1)) := Finset.disjoint_left.mpr
      fun x hx1 hx2 ↦ by
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j₂, hj₂, hjeq⟩ := Finset.mem_image.mp hx2
        change j₂ - 1 = j₁ + 1 at hjeq
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1
        have := (Finset.mem_filter.mp hj₂).2
        have := hsep j₁ j₂ (by omega) (Finset.mem_range.mp h2.1) h1.2 h2.2; omega
    have hRs_lb : R.card ≤ Rs.card + 1 := (Finset.card_le_card (s := R)
      (t := Rs ∪ {st.path.length - 1}) fun j hj ↦ by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; rw [Finset.mem_union]
        exact if h1 : j + 1 < st.path.length then Or.inl (Finset.mem_filter.mpr ⟨hj, h1⟩)
          else Or.inr (Finset.mem_singleton.mpr (by omega))).trans
      ((Finset.card_union_le _ _).trans (by simp))
    have hRp_lb : R.card ≤ Rp.card + 1 := (Finset.card_le_card (s := R) (t := Rp ∪ {0}) fun j hj ↦
      by rw [Finset.mem_union]; exact if h0 : 0 < j then Or.inl (Finset.mem_filter.mpr ⟨hj, h0⟩)
        else Or.inr (Finset.mem_singleton.mpr (by omega))).trans
      ((Finset.card_union_le _ _).trans (by simp))
    have hle_G : Rs.card + Rp.card ≤ G.card := by
      rw [← Finset.card_image_of_injective Rs (fun _ _ h ↦ Nat.add_right_cancel h),
        ← Finset.card_image_of_injOn (s := Rp) (f := (· - 1)) (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
          change j₁ - 1 = j₂ - 1 at h; omega),
        ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hRs hRp)
    omega
  · have hsub : G ⊆ R.image (· + 1) ∪ R.image (· - 1) := fun i hi ↦ by
      simp only [G, Finset.mem_filter, Finset.mem_range, HamState.isGreenAt_def,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with ⟨_, _, ⟨_, h2⟩ | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((isRedAt_iff st (i + 1)).mp h2).1, h2⟩, by omega⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      have := Nat.add_le_add (Finset.card_image_le (f := (· + 1)) (s := R))
        (Finset.card_image_le (f := (· - 1)) (s := R)); omega))

private lemma uselessList_spec {n : ℕ} {st : HamState n} (hnd : st.path.Nodup) :
    st.uselessList.Nodup ∧ (∀ u ∈ st.uselessList, u ∈ st.nonRGList) ∧
      (∀ u, st.isDist2 u = true → u ∈ st.uselessList) ∧
      st.uselessList.length = min (2 * st.numRed) st.nonRGList.length := by
  have hd2_eq : st.path.filter st.isDist2 = st.nonRGList.filter st.isDist2 := by
    rw [HamState.nonRGList_def, List.filter_filter]; refine List.filter_congr fun u _ ↦ ?_
    cases hdu : st.isDist2 u with
    | false => simp
    | true =>
      obtain ⟨i, hi, hdi, rfl⟩ := (isDist2_iff st u).mp hdu
      have hr : st.isRed st.path[i] = false := by
        simp only [HamState.isDist2At_def, HamState.isRedAt_def, hi, ↓reduceDIte,
          Bool.and_eq_true, Bool.not_eq_true'] at hdi; exact hdi.1.1.2
      simp [hr, not_isGreen_of_isDist2 hnd hdu]
  have hsum_non : (st.path.filter st.isDist2).length +
      (st.nonRGList.filter fun u ↦ !st.isDist2 u).length = st.nonRGList.length := by
    rw [hd2_eq]; induction st.nonRGList with
    | nil => simp | cons a xs ih => cases h : st.isDist2 a <;> simp [h] <;> omega
  have hd2_le_2r := dist2_length_le hnd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [HamState.uselessList_def]
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup hnd,
      (List.take_sublist _ _).nodup (List.filter_sublist.nodup
        (by rw [HamState.nonRGList_def]; exact List.filter_sublist.nodup hnd)),
      fun a ha b hb hab ↦ ?_⟩
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp (List.mem_of_mem_take (hab ▸ hb))).2; simp [h1] at h2
  · intro u hu; rw [HamState.uselessList_def, List.mem_append] at hu
    rcases hu with hu | hu
    exacts [(List.mem_filter.mp (hd2_eq ▸ hu)).1, (List.mem_filter.mp (List.mem_of_mem_take hu)).1]
  · intro u hu; rw [HamState.uselessList_def, List.mem_append]
    exact Or.inl (List.mem_filter.mpr ⟨let ⟨_, hi, _, h⟩ := (isDist2_iff st u).mp hu
      h ▸ List.getElem_mem hi, hu⟩)
  · rw [HamState.uselessList_def, List.length_append, List.length_take]; omega

private lemma mem_nonRGList_iff {n : ℕ} {st : HamState n} {u : Fin n} :
    u ∈ st.nonRGList ↔ u ∈ st.path ∧ st.isRed u = false ∧ st.isGreen u = false := by
  simp [HamState.nonRGList_def]

private lemma six_part_counts {n : ℕ} {st : HamState n} (hnd : st.path.Nodup)
    (hpnd : st.matchedList.Nodup) (hdisj : ∀ v ∈ st.path, v ∉ st.matchedList)
    (hred : ∀ x : Fin n, st.isRed x = true → x ∈ st.path) :
    (Finset.univ.filter fun v : Fin n ↦ st.isMatched v).card = 2 * st.pairs.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isRed v).card = st.numRed ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isGreen v).card = (st.path.filter st.isGreen).length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isUseless v).card = st.uselessList.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isPermissible v).card =
        st.nonRGList.length - st.uselessList.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isUnsat v).card =
        n - st.path.length - 2 * st.pairs.length := by
  have hus := uselessList_spec hnd
  have hM : Finset.univ.filter (fun v : Fin n ↦ st.isMatched v) = st.matchedList.toFinset := by
    ext v; simp [HamState.isMatched_def]
  have hR : Finset.univ.filter (fun v : Fin n ↦ st.isRed v) =
      (st.path.filter st.isRed).toFinset := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter]; exact ⟨fun hr ↦ ⟨hred v hr, hr⟩, fun h ↦ h.2⟩
  have hG : Finset.univ.filter (fun v : Fin n ↦ st.isGreen v) =
      (st.path.filter st.isGreen).toFinset := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter]; exact ⟨fun hg ↦ ⟨mem_path_of_isGreen hg, hg⟩, fun h ↦ h.2⟩
  have hUs : Finset.univ.filter (fun v : Fin n ↦ st.isUseless v) = st.uselessList.toFinset := by
    ext v; simp [HamState.isUseless_def]
  have hP : Finset.univ.filter (fun v : Fin n ↦ st.isPermissible v) =
      st.nonRGList.toFinset \ st.uselessList.toFinset := by
    ext v; simp [HamState.isPermissible_def, HamState.isUseless_def, mem_nonRGList_iff]; tauto
  have hU : Finset.univ.filter (fun v : Fin n ↦ st.isUnsat v) =
      Finset.univ \ (st.path.toFinset ∪ st.matchedList.toFinset) := by
    ext v; simp [HamState.isUnsat_def, HamState.isMatched_def]
  have hdisj_pm : Disjoint st.path.toFinset st.matchedList.toFinset := Finset.disjoint_left.mpr
    fun v h1 h2 ↦ hdisj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM, List.toFinset_card_of_nodup hpnd, HamState.matchedList_length]
  · rw [hR, List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd), HamState.numRed_def]
  · rw [hG, List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd)]
  · rw [hUs, List.toFinset_card_of_nodup hus.1]
  · rw [hP, Finset.card_sdiff_of_subset fun v hv ↦ List.mem_toFinset.mpr
        (hus.2.1 v (List.mem_toFinset.mp hv)), List.toFinset_card_of_nodup hus.1,
      HamState.nonRGList_def, List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd)]
  · rw [hU, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_pm, List.toFinset_card_of_nodup hnd,
      List.toFinset_card_of_nodup hpnd, HamState.matchedList_length, Nat.sub_sub]

/-- Lookup specification for `redNeighbor` on green path vertices. -/
theorem redNeighbor_some_of_isGreen {n : ℕ} {st : HamState n} {u : Fin n}
    (hg : st.isGreen u = true) :
    ∃ y : Fin n, st.redNeighbor u = some y ∧ st.isRed y = true ∧
      ∃ i : ℕ, ∃ hi : i + 1 < st.path.length,
        (st.path[i] = u ∧ st.path[i + 1] = y) ∨ (st.path[i] = y ∧ st.path[i + 1] = u) := by
  obtain ⟨i₀, hi₀, hg₀, hpu⟩ := (isGreen_iff st u).mp hg
  have hne : st.redNeighbor u ≠ none := fun hnone ↦ by
    rw [HamState.redNeighbor_def, List.findSome?_eq_none_iff] at hnone
    have hfi := hnone i₀ (List.mem_range.mpr hi₀)
    simp only [HamState.isGreenAt_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg₀
    simp only [hi₀, ↓reduceDIte, hpu, ↓reduceIte] at hfi
    by_cases h0 : 0 < i₀ ∧ st.isRedAt (i₀ - 1) = true
    · simp [h0] at hfi
    · rcases hg₀.2 with h0' | hr2
      exacts [h0 h0', by simp [h0, ((isRedAt_iff st (i₀ + 1)).mp hr2).1, hr2] at hfi]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  have hy' := hy; rw [HamState.redNeighbor_def] at hy'
  obtain ⟨_, j, _, _, hfj, _⟩ := List.findSome?_eq_some_iff.mp hy'
  split_ifs at hfj with hj hju h0 h1
  · obtain rfl := Option.some.inj hfj
    exact ⟨st.path[j - 1]'(by omega), hy, ((isRedAt_iff st (j - 1)).mp h0.2).2,
      j - 1, by omega, Or.inr ⟨rfl, by simpa [Nat.sub_add_cancel h0.1] using hju⟩⟩
  · obtain rfl := Option.some.inj hfj
    exact ⟨st.path[j + 1]'h1.1, hy, ((isRedAt_iff st (j + 1)).mp h1.2).2,
      j, h1.1, Or.inl ⟨hju, rfl⟩⟩

private lemma snoc_lt {α : Type*} {t : ℕ} (h : Fin t → α) (a : α) {s : ℕ} (hs : s < t) :
    Fin.snoc (α := fun _ ↦ α) h a ⟨s, Nat.lt_succ_of_lt hs⟩ = h ⟨s, hs⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) a h ⟨s, hs⟩

private structure HamInv {n t : ℕ} (hist : Fin t → Fin n × Fin n) (st : HamState n) : Prop where
  isPath : IsPathList (semiRandomGraphOfHist hist) st.path
  pairs_nodup : st.matchedList.Nodup
  path_pairs_disj : ∀ v ∈ st.path, v ∉ st.matchedList
  pairs_link : ∀ p ∈ st.pairs, ∃ e : ℕ, (semiRandomGraphOfHist hist).IsLink e p.1 p.2
  red_spec : ∀ x z s, st.redEdge x = some (z, s) →
    x ∈ st.path ∧ z ∉ st.path ∧ s < t ∧ ∃ e : ℕ, (semiRandomGraphOfHist hist).IsLink e x z
  red_round : ∀ x z s, st.redEdge x = some (z, s) → ∃ hs : s < t, hist ⟨s, hs⟩ = (x, z)
  red_inj_round : ∀ x₁ x₂ z₁ z₂ s,
    st.redEdge x₁ = some (z₁, s) → st.redEdge x₂ = some (z₂, s) → x₁ = x₂
  red_sep : ∀ i j : ℕ, i < j → j < st.path.length →
    st.isRedAt i = true → st.isRedAt j = true → i + 3 ≤ j
  five_r_le : 5 * st.numRed ≤ st.path.length + 6

private lemma match_redEdge_ite_eq {n : ℕ} {r : Option (Fin n × ℕ)} {p : Fin n → Prop}
    [DecidablePred p] {z : Fin n} {s : ℕ} :
    (match r with | none => none | some (z', s') => if p z' then none else some (z', s')) =
      some (z, s) ↔ r = some (z, s) ∧ ¬p z := by
  cases r with
  | none => simp
  | some zs =>
    rcases zs with ⟨z₀, s₀⟩; simp only; split_ifs with hp
    · exact ⟨(fun h ↦ by cases h),
        fun ⟨h1, hn⟩ ↦ hn ((Prod.mk.inj (Option.some.inj h1)).1 ▸ hp)⟩
    · exact ⟨fun h ↦ by obtain ⟨rfl, rfl⟩ := Option.some.inj h; exact ⟨rfl, hp⟩,
        fun ⟨h1, _⟩ ↦ congrArg some (Option.some.inj h1)⟩

private lemma hamInv_init (n : ℕ) [NeZero n] :
    HamInv (Fin.elim0 : Fin 0 → Fin n × Fin n) (hamInitState n) where
  isPath := by simp [hamInitState_def]
  pairs_nodup := by simp [HamState.matchedList_def]
  path_pairs_disj := by simp [HamState.matchedList_def]
  pairs_link := by simp
  red_spec := by simp
  red_round := by simp
  red_inj_round := by simp
  red_sep := fun _ _ _ _ hri _ ↦ by simp [HamState.isRedAt_def, HamState.isRed_def] at hri
  five_r_le := by
    rw [HamState.numRed_def, hamInitState_def]; simp [HamState.isRed_def]

private lemma numRed_le_of_red_sub {n : ℕ} {st st' : HamState n} (hnd : st.path.Nodup)
    (hnd' : st'.path.Nodup)
    (hsub : ∀ x : Fin n, st'.isRed x = true → x ∈ st.path ∧ st.isRed x = true) :
    st'.numRed ≤ st.numRed := by
  have hs : (st'.path.filter st'.isRed).toFinset ⊆ (st.path.filter st.isRed).toFinset :=
    fun x hx ↦ by simp only [List.mem_toFinset, List.mem_filter] at hx ⊢; exact hsub x hx.2
  rw [HamState.numRed_def, HamState.numRed_def,
    ← List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd'),
    ← List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd)]
  exact Finset.card_le_card hs

private lemma filter_ite_true_length {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {u : α} (hu : u ∈ L) {p : α → Bool} (hpu : p u = false) :
    (L.filter fun x ↦ if x = u then true else p x).length = (L.filter p).length + 1 := by
  induction L with
  | nil => simp at hu
  | cons a xs ih =>
    obtain ⟨ha_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hau : a = u
    · subst hau
      have hf : xs.filter (fun x ↦ if x = a then true else p x) = xs.filter p :=
        List.filter_congr fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx) ha_xs
      rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp [hpu]), hf,
        List.length_cons]
    · simp only [List.mem_cons, Ne.symm hau, false_or] at hu
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_pos hpa,
          List.length_cons, List.length_cons, ih hnd_xs hu]
      · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
        rw [List.filter_cons_of_neg (by simp [hau, hpa']), List.filter_cons_of_neg hpa,
          ih hnd_xs hu]

private lemma hamInv_of_red_sub {n t : ℕ} {hist : Fin t → Fin n × Fin n} {uv : Fin n × Fin n}
    {st st' : HamState n} (hinv : HamInv hist st)
    (hpath' : IsPathList (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))
      st'.path)
    (hp_nd' : st'.matchedList.Nodup) (hdisj' : ∀ w ∈ st'.path, w ∉ st'.matchedList)
    (hp_link' : ∀ p ∈ st'.pairs,
      ∃ e, (semiRandomGraphOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)).IsLink e p.1 p.2)
    (hred_sub : ∀ x z s, st'.redEdge x = some (z, s) → st.redEdge x = some (z, s) ∧ z ∉ st'.path)
    (hlen_le : st.path.length ≤ st'.path.length) (φ : ℕ → ℕ)
    (hgetφ : ∀ i (hi : i < st.path.length),
      ∃ hφ : φ i < st'.path.length, st'.path[φ i]'hφ = st.path[i]'hi)
    (hsepφ : ∀ i j, i ≤ j → j < st.path.length → φ i + (j - i) ≤ φ j) :
    HamInv (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) st' := by
  have hsub := (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist uv).le
  have hnd := ((isPathList_def _ _).mp hinv.isPath).2.1
  have hnd' := ((isPathList_def _ _).mp hpath').2.1
  have hp_mono : ∀ w ∈ st.path, w ∈ st'.path := fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨hφ, hget⟩ := hgetφ i hi; exact hget ▸ List.getElem_mem hφ
  have hnum_le : st'.numRed ≤ st.numRed := numRed_le_of_red_sub hnd hnd' fun x hx ↦ by
    obtain ⟨⟨z, s⟩, hzs⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ x ▸ hx)
    have hrx := (hred_sub x z s hzs).1
    exact ⟨(hinv.red_spec x z s hrx).1, by simp [HamState.isRed_def, hrx]⟩
  refine ⟨hpath', hp_nd', hdisj', hp_link', fun x z s hx ↦ ?_, fun x z s hx ↦ ?_,
    fun x₁ x₂ z₁ z₂ s h1 h2 ↦ hinv.red_inj_round x₁ x₂ z₁ z₂ s
      (hred_sub x₁ z₁ s h1).1 (hred_sub x₂ z₂ s h2).1,
    fun a b hab hb hra hrb ↦ ?_, by have := hinv.five_r_le; omega⟩
  · obtain ⟨hrx, hzn⟩ := hred_sub x z s hx
    obtain ⟨hx1, _, _, e, he⟩ := hinv.red_spec x z s hrx
    exact ⟨hp_mono x hx1, hzn, by omega, e, he.mono hsub⟩
  · obtain ⟨hs, heq⟩ := hinv.red_round x z s (hred_sub x z s hx).1
    exact ⟨Nat.lt_succ_of_lt hs, (snoc_lt hist uv hs).trans heq⟩
  · obtain ⟨_, hxa⟩ := (isRedAt_iff _ a).mp hra; obtain ⟨_, hxb⟩ := (isRedAt_iff _ b).mp hrb
    obtain ⟨⟨za, sa⟩, hza⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ _ ▸ hxa)
    obtain ⟨⟨zb, sb⟩, hzb⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ _ ▸ hxb)
    have hr1 := (hred_sub _ za sa hza).1; have hr2 := (hred_sub _ zb sb hzb).1
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp (hinv.red_spec _ za sa hr1).1
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp (hinv.red_spec _ zb sb hr2).1
    obtain ⟨_, hgi⟩ := hgetφ i hi; obtain ⟨_, hgj⟩ := hgetφ j hj
    obtain rfl := (List.Nodup.getElem_inj_iff hnd').mp (hpi.symm.trans hgi.symm)
    obtain rfl := (List.Nodup.getElem_inj_iff hnd').mp (hpj.symm.trans hgj.symm)
    have hij : i < j := by by_contra! hji; have := hsepφ j i hji hi; omega
    have := hinv.red_sep i j hij hj
      ((isRedAt_iff st i).mpr ⟨hi, by simp [HamState.isRed_def, hr1, hpi]⟩)
      ((isRedAt_iff st j).mpr ⟨hj, by simp [HamState.isRed_def, hr2, hpj]⟩)
    have := hsepφ i j hij.le hj; omega

private lemma stepHamState_invariant {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    {st : HamState n} (hinv : HamInv hist st) {u v : Fin n} (hleg : st.isLegalEdge u v = true) :
    HamInv (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)) (stepHamState t st u v) := by
  let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
  let G' := semiRandomGraphOfHist hist'
  have hsub := (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist (u, v)).le
  have hlink_uv : G'.IsLink t u v := (isLink_semiRandomGraphOfHist hist').mpr
    ⟨Nat.lt_succ_self t, by
      change s((hist' (Fin.last t)).1, (hist' (Fin.last t)).2) = _; simp [hist']⟩
  have hnd_p := ((isPathList_def _ _).mp hinv.isPath).2.1
  by_cases hU : st.isUnsat u = true
  · have hvU : st.isUnsat v = true := by simpa [HamState.isLegalEdge_def, hU] using hleg
    have hU' := hU; have hvU' := hvU
    simp only [HamState.isUnsat_def, Bool.and_eq_true, Bool.not_eq_true',
      HamState.isMatched_def, decide_eq_false_iff_not] at hU' hvU'
    by_cases huv : u = v
    · subst huv; simp only [stepHamState_def, hU, ↓reduceIte]
      exact hamInv_of_red_sub hinv (hinv.isPath.mono hsub) hinv.pairs_nodup hinv.path_pairs_disj
        (fun p hp ↦ let ⟨e, he⟩ := hinv.pairs_link p hp; ⟨e, he.mono hsub⟩)
        (fun x z s hx ↦ ⟨hx, (hinv.red_spec x z s hx).2.1⟩) le_rfl (fun i ↦ i)
        (fun i hi ↦ ⟨hi, rfl⟩) (fun i j hij _ ↦ by omega)
    · simp only [stepHamState_def, hU, huv, ↓reduceIte]
      have hm_nd : ({ st with pairs := (u, v) :: st.pairs } : HamState n).matchedList.Nodup := by
        simp only [HamState.matchedList_def, List.map_cons, List.cons_append, List.nodup_cons,
          List.nodup_append]
        have ha := List.nodup_append.mp
          (by simpa only [HamState.matchedList_def] using hinv.pairs_nodup)
        have hUm : u ∉ st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := by
          simpa only [HamState.matchedList_def] using hU'.2
        have hvUm : v ∉ st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := by
          simpa only [HamState.matchedList_def] using hvU'.2
        refine ⟨by simp only [List.mem_append, List.mem_cons, not_or]; exact
            ⟨fun h ↦ hUm (List.mem_append_left _ h), huv,
              fun h ↦ hUm (List.mem_append_right _ h)⟩,
          ha.1, ⟨fun h ↦ hvUm (List.mem_append_right _ h), ha.2.1⟩, fun a ha' b hb hab ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        exacts [hvUm (hab ▸ List.mem_append_left _ ha'), ha.2.2 a ha' b hb' hab]
      refine hamInv_of_red_sub hinv (hinv.isPath.mono hsub) hm_nd (fun w hw hm ↦ ?_)
        (fun p hp ↦ ?_) (fun x z s hx ↦ ⟨hx, (hinv.red_spec x z s hx).2.1⟩)
        le_rfl (fun i ↦ i) (fun i hi ↦ ⟨hi, rfl⟩) (fun i j hij _ ↦ by omega)
      · simp only [HamState.matchedList_def, List.map_cons, List.cons_append, List.mem_cons,
          List.mem_append] at hm
        rcases hm with rfl | hm | rfl | hm
        · exact hU'.1 hw
        · exact hinv.path_pairs_disj w hw
            (by rw [HamState.matchedList_def]; exact List.mem_append_left _ hm)
        · exact hvU'.1 hw
        · exact hinv.path_pairs_disj w hw
            (by rw [HamState.matchedList_def]; exact List.mem_append_right _ hm)
      · rcases List.mem_cons.mp hp with rfl | hp'
        exacts [⟨t, hlink_uv⟩, let ⟨e, he⟩ := hinv.pairs_link p hp'; ⟨e, he.mono hsub⟩]
  · by_cases hM : st.isMatched u = true
    · have hu_m : u ∈ st.matchedList := by simpa [HamState.isMatched_def] using hM
      have hp_nd : (st.pairs.map Prod.fst ++ st.pairs.map Prod.snd).Nodup := by
        simpa only [HamState.matchedList_def] using hinv.pairs_nodup
      have hu_m' : u ∈ st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := by
        simpa only [HamState.matchedList_def] using hu_m
      obtain ⟨w, hfp, hwu, hmem_p, hw_m⟩ := findPartner_some_of_mem hp_nd hu_m'
      rcases List.exists_cons_of_ne_nil hinv.isPath.ne_nil with ⟨hd, _, hp_eq⟩
      have hv_eq : v = hd := by simpa [HamState.isLegalEdge_def, hU, hM, hp_eq] using hleg
      simp only [stepHamState_def, hU, hM, hfp, Bool.false_eq_true, ↓reduceIte]
      have hu_np : u ∉ st.path := fun h ↦ hinv.path_pairs_disj u h hu_m
      have hw_np : w ∉ st.path := fun h ↦
        hinv.path_pairs_disj w h (by simpa only [HamState.matchedList_def] using hw_m)
      have her := erasePairOf_spec hp_nd hmem_p
      obtain ⟨e_wu, hlink_wu⟩ : ∃ e, G'.IsLink e w u := hmem_p.elim
        (fun h ↦ let ⟨e, he⟩ := hinv.pairs_link _ h; ⟨e, (he.mono hsub).symm⟩)
        (fun h ↦ let ⟨e, he⟩ := hinv.pairs_link _ h; ⟨e, he.mono hsub⟩)
      have hlink_uh : G'.IsLink t u (st.path.head hinv.isPath.ne_nil) := by
        simpa only [hp_eq, List.head_cons, ← hv_eq] using hlink_uv
      have hpath' : IsPathList G' (w :: u :: st.path) :=
        (hinv.isPath.cons hsub hu_np hlink_uh).cons le_rfl (by simp [hwu, hw_np]) hlink_wu
      refine hamInv_of_red_sub hinv hpath' (by simpa only [HamState.matchedList_def] using her.1)
        (fun x hx hm ↦ ?_)
        (fun p hp ↦ let ⟨e, he⟩ := hinv.pairs_link p (her.2.2.2 p hp); ⟨e, he.mono hsub⟩)
        (fun x z s hx ↦ ?_) (by simp; omega) (· + 2) (fun i hi ↦ ⟨by simp; omega, rfl⟩)
        (fun i j hij _ ↦ by omega)
      · rw [HamState.matchedList_def] at hm; have hm' := (her.2.2.1 x).mp hm
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hm'.2.2 rfl
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          exacts [hm'.2.1 rfl,
            hinv.path_pairs_disj x hx2 (by rw [HamState.matchedList_def]; exact hm'.1)]
      · obtain ⟨hrx, hzw⟩ := match_redEdge_ite_eq.mp hx
        refine ⟨hrx, fun h ↦ ?_⟩
        rcases List.mem_cons.mp h with rfl | h1
        · exact hzw (Or.inr rfl)
        · rcases List.mem_cons.mp h1 with rfl | hp
          exacts [hzw (Or.inl rfl), (hinv.red_spec x z s hrx).2.1 hp]
    · by_cases hG : st.isGreen u = true
      · obtain ⟨y, hy_rn, hy_red, hadj⟩ := redNeighbor_some_of_isGreen hG
        obtain ⟨⟨z, s₀⟩, hre_y⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ _ ▸ hy_red)
        obtain ⟨_, hz_np, _, e_yz, hyz⟩ := hinv.red_spec y z s₀ hre_y
        have hsp_inv : ∀ (ins : List (Fin n)) (pairs' : List (Fin n × Fin n))
            (red' : Fin n → Option (Fin n × ℕ)) (hndI : ins.Nodup) (hneI : ins ≠ [])
            (hdisjI : ∀ w ∈ ins, w ∉ st.path) (hchI : ins.IsChain fun a b ↦ ∃ e, G'.IsLink e a b)
            (hl1 : ∃ e, G'.IsLink e u (ins.head hneI))
            (hl2 : ∃ e, G'.IsLink e (ins.getLast hneI) y)
            (hp_nd' : (pairs'.map Prod.fst ++ pairs'.map Prod.snd).Nodup)
            (hp_sub' : ∀ p ∈ pairs', p ∈ st.pairs)
            (hp_disj' : ∀ w ∈ ins, w ∉ pairs'.map Prod.fst ++ pairs'.map Prod.snd)
            (hp_old' : ∀ w, w ∈ pairs'.map Prod.fst ++ pairs'.map Prod.snd → w ∈ st.matchedList)
            (hred' : ∀ x z' s, red' x = some (z', s) → st.redEdge x = some (z', s) ∧ z' ∉ ins),
            HamInv hist' { path := splicePair st.path u y ins, pairs := pairs', redEdge := red' } :=
          fun ins pairs' red' hndI hneI hdisjI hchI hl1 hl2 hp_nd' hp_sub' hp_disj' hp_old'
              hred' ↦ by
            have hp_mono := (isPathList_def _ _).mp (hinv.isPath.mono hsub)
            obtain ⟨hnd', hlen', hmem', hch', hne', φ, hgetφ, hsepφ⟩ :=
              splicePair_spec hnd_p hndI hneI hdisjI hadj (fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩)
                hp_mono.2.2 hchI hl1 hl2
            refine hamInv_of_red_sub hinv ((isPathList_def _ _).mpr ⟨hne', hnd', hch'⟩)
              (by simpa only [HamState.matchedList_def] using hp_nd')
              (fun w hw hm ↦ ((hmem' w).mp hw).elim
                (fun hp ↦ hinv.path_pairs_disj w hp
                  (hp_old' w (by simpa only [HamState.matchedList_def] using hm)))
                (fun hi ↦ hp_disj' w hi (by simpa only [HamState.matchedList_def] using hm)))
              (fun p hp ↦ let ⟨e, he⟩ := hinv.pairs_link p (hp_sub' p hp); ⟨e, he.mono hsub⟩)
              (fun x z' s hx ↦ let ⟨hrx, hzn⟩ := hred' x z' s hx
                ⟨hrx, fun h ↦ ((hmem' z').mp h).elim (hinv.red_spec x z' s hrx).2.1 hzn⟩)
              (by dsimp only; omega) φ hgetφ hsepφ
        by_cases hzU : st.isUnsat z = true
        · have hv_eq : v = z := Eq.symm <| by
            simpa [HamState.isLegalEdge_def, hU, hM, hG, HamState.caseCTarget_def,
              hy_rn, hre_y, hzU] using hleg
          have hz_nm : z ∉ st.matchedList := by
            rw [HamState.isUnsat_def] at hzU
            simpa [HamState.isMatched_def] using (Bool.and_eq_true _ _ |>.mp hzU).2
          simp only [stepHamState_def, hU, hM, hG, hy_rn, hre_y, hzU,
            Bool.false_eq_true, ↓reduceIte]
          exact hsp_inv [z] st.pairs _ (List.nodup_singleton z) (List.cons_ne_nil z [])
            (fun w hw ↦ by simp only [List.mem_singleton] at hw; exact hw ▸ hz_np)
            (List.isChain_singleton z) ⟨t, by subst hv_eq; exact hlink_uv⟩
            ⟨e_yz, (hyz.mono hsub).symm⟩
            (by simpa only [HamState.matchedList_def] using hinv.pairs_nodup)
            (fun _ h ↦ h)
            (fun w hw ↦ by
              simp only [List.mem_singleton] at hw
              exact hw ▸ (by simpa only [HamState.matchedList_def] using hz_nm))
            (fun _ h ↦ by rwa [HamState.matchedList_def]) fun x z' s hx ↦ by
              split_ifs at hx; exact let ⟨h1, h2⟩ := match_redEdge_ite_eq.mp hx; ⟨h1, by simp [h2]⟩
        · have hz_m : z ∈ st.matchedList := by
            by_contra hm; simp [HamState.isUnsat_def, HamState.isMatched_def, hz_np, hm] at hzU
          have hp_nd : (st.pairs.map Prod.fst ++ st.pairs.map Prod.snd).Nodup := by
            simpa only [HamState.matchedList_def] using hinv.pairs_nodup
          have hz_m' : z ∈ st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := by
            simpa only [HamState.matchedList_def] using hz_m
          obtain ⟨q, hfp, hqz, hmem_p, hq_m⟩ := findPartner_some_of_mem hp_nd hz_m'
          have hv_eq : v = q := Eq.symm <| by
            simpa [HamState.isLegalEdge_def, hU, hM, hG, HamState.caseCTarget_def,
              hy_rn, hre_y, hzU, hfp] using hleg
          have hlink_qz : ∃ e, G'.IsLink e q z := hmem_p.elim
            (fun h ↦ let ⟨e, he⟩ := hinv.pairs_link _ h; ⟨e, (he.mono hsub).symm⟩)
            (fun h ↦ let ⟨e, he⟩ := hinv.pairs_link _ h; ⟨e, he.mono hsub⟩)
          have her := erasePairOf_spec hp_nd hmem_p
          simp only [stepHamState_def, hU, hM, hG, hy_rn, hre_y, hzU, hfp,
            Bool.false_eq_true, ↓reduceIte]
          exact hsp_inv [q, z] (erasePairOf st.pairs z) _
            (List.nodup_cons.mpr ⟨by simpa using hqz, List.nodup_singleton z⟩)
            (List.cons_ne_nil q [z]) (fun w hw ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact fun h ↦ hinv.path_pairs_disj w h
                  (by rw [HamState.matchedList_def]; exact hq_m)
              · exact hz_np)
            (List.isChain_cons_cons.mpr ⟨hlink_qz, List.isChain_singleton z⟩)
            ⟨t, by subst hv_eq; exact hlink_uv⟩ ⟨e_yz, (hyz.mono hsub).symm⟩
            her.1 her.2.2.2 (fun w hw hm ↦ by
              have h1 := (her.2.2.1 w).mp hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl; exacts [h1.2.2 rfl, h1.2.1 rfl])
            (fun w hm ↦ by
              rw [HamState.matchedList_def]; exact (her.2.2.1 w).mp hm |>.1)
            fun x z' s hx ↦ by
              split_ifs at hx
              exact let ⟨h1, h2⟩ := match_redEdge_ite_eq.mp hx;
                ⟨h1, by simp only [List.mem_cons]; tauto⟩
      · by_cases hP : (st.isPermissible u && decide (st.path.length < n)) = true
        · simp only [HamState.isLegalEdge_def, hU, hM, hG, hP, Bool.false_eq_true, ↓reduceIte,
            Bool.not_eq_true', decide_eq_false_iff_not] at hleg
          simp only [stepHamState_def, hU, hM, hG, hP, Bool.false_eq_true, ↓reduceIte]
          have hperm := hP
          simp only [Bool.and_eq_true, HamState.isPermissible_def, decide_eq_true_eq,
            Bool.not_eq_true'] at hperm
          rcases hperm with ⟨⟨⟨⟨hu_p, hu_nr⟩, hu_ng⟩, hu_nu⟩, _⟩
          have hu_nd2 : st.isDist2 u = false := Bool.eq_false_iff.mpr fun hd ↦ by
            have := (uselessList_spec hnd_p).2.2.1 u hd
            simp [HamState.isUseless_def, this] at hu_nu
          obtain ⟨i₀, hi₀, hpi₀⟩ := List.mem_iff_getElem.mp hu_p
          have hg_i₀ : st.isGreenAt i₀ = false := by
            simpa only [← hpi₀, isGreen_getElem hnd_p hi₀] using hu_ng
          have hd_i₀ : st.isDist2At i₀ = false := by
            simpa only [← hpi₀, isDist2_getElem hnd_p hi₀] using hu_nd2
          have hr_i₀ : st.isRedAt i₀ = false := by
            simpa [HamState.isRedAt_def, hi₀, hpi₀] using hu_nr
          have hsep_i₀ : ∀ j < st.path.length, st.isRedAt j = true →
              i₀ + 3 ≤ j ∨ j + 3 ≤ i₀ := fun j hj hrj ↦ by
            by_contra! hband; have hne : j ≠ i₀ := fun h ↦ by subst h; simp [hrj] at hr_i₀
            rcases (by omega : j + 1 = i₀ ∨ i₀ + 1 = j ∨ j + 2 = i₀ ∨ i₀ + 2 = j) with
              rfl | rfl | rfl | rfl
            · have : st.isGreenAt (j + 1) = true := by
                simp [HamState.isGreenAt_def, hi₀, hr_i₀, show st.isRedAt j = true from hrj]
              simp [hg_i₀] at this
            · have : st.isGreenAt i₀ = true := by simp [HamState.isGreenAt_def, hi₀, hr_i₀, hrj]
              simp [hg_i₀] at this
            · have : st.isDist2At (j + 2) = true := by
                simp [HamState.isDist2At_def, hi₀, hr_i₀, hg_i₀,
                  show st.isRedAt j = true from hrj]
              simp [hd_i₀] at this
            · have : st.isDist2At i₀ = true := by
                simp [HamState.isDist2At_def, hi₀, hr_i₀, hg_i₀, hrj]
              simp [hd_i₀] at this
          have hus := uselessList_spec hnd_p
          have hus_lt : st.uselessList.length < st.nonRGList.length := by
            have hsub_u : st.uselessList.toFinset ⊂ st.nonRGList.toFinset :=
              (Finset.ssubset_iff_of_subset fun x hx ↦
                List.mem_toFinset.mpr (hus.2.1 x (List.mem_toFinset.mp hx))).mpr
                ⟨u, List.mem_toFinset.mpr (mem_nonRGList_iff.mpr ⟨hu_p, hu_nr, hu_ng⟩),
                  fun h ↦ by simp [HamState.isUseless_def, List.mem_toFinset.mp h] at hu_nu⟩
            simpa only [List.toFinset_card_of_nodup hus.1, HamState.nonRGList_def,
              List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd_p)] using
              Finset.card_lt_card hsub_u
          have := hus.2.2.2; have := green_card_bounds hnd_p hinv.red_sep
          have := red_green_nonRG_length st
          let red' : Fin n → Option (Fin n × ℕ) :=
            fun x ↦ if x = u then some (v, t) else st.redEdge x
          have hnum_eq : ({ st with redEdge := red' } : HamState n).numRed = st.numRed + 1 := by
            rw [HamState.numRed_def, HamState.numRed_def]
            have hcongr : st.path.filter ({ st with redEdge := red' } : HamState n).isRed =
                st.path.filter fun x ↦ if x = u then true else st.isRed x :=
              List.filter_congr fun x _ ↦ by
                rw [HamState.isRed_def, HamState.isRed_def]; dsimp only [red']; split_ifs <;> rfl
            rw [hcongr]; exact filter_ite_true_length hnd_p hu_p hu_nr
          refine ⟨hinv.isPath.mono hsub,
            (by simpa only [HamState.matchedList_def] using hinv.pairs_nodup),
            (by simpa only [HamState.matchedList_def] using hinv.path_pairs_disj),
            fun p hp ↦ let ⟨e, he⟩ := hinv.pairs_link p hp; ⟨e, he.mono hsub⟩,
            fun x z s hx ↦ by
              dsimp only [red'] at hx; split_ifs at hx with hxu
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
                subst hxu; exact ⟨hu_p, hleg, by omega, t, hlink_uv⟩
              · obtain ⟨h1, h2, _, e, he⟩ := hinv.red_spec x z s hx
                exact ⟨h1, h2, by omega, e, he.mono hsub⟩,
            fun x z s hx ↦ by
              dsimp only [red'] at hx; split_ifs at hx with hxu
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
                exact ⟨Nat.lt_succ_self t, by
                  change Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v) (Fin.last t) = (x, v)
                  rw [Fin.snoc_last, hxu]⟩
              · obtain ⟨hs, heq⟩ := hinv.red_round x z s hx
                exact ⟨Nat.lt_succ_of_lt hs, (snoc_lt hist (u, v) hs).trans heq⟩,
            fun x₁ x₂ z₁ z₂ s h1 h2 ↦ by
              dsimp only [red'] at h1 h2; split_ifs at h1 with hx1 <;> split_ifs at h2 with hx2
              · exact hx1.trans hx2.symm
              · have := (hinv.red_spec x₂ z₂ s h2).2.2.1; simp at h1; omega
              · have := (hinv.red_spec x₁ z₁ s h1).2.2.1; simp at h2; omega
              · exact hinv.red_inj_round x₁ x₂ z₁ z₂ s h1 h2,
            fun i j hij hj hri hrj ↦ by
              obtain ⟨hi_lt, hxi⟩ := (isRedAt_iff _ i).mp hri
              obtain ⟨hj_lt, hxj⟩ := (isRedAt_iff _ j).mp hrj
              have hc : ∀ k (hk : k < st.path.length),
                  ({ st with redEdge := red' } : HamState n).isRed st.path[k] = true →
                  st.path[k] = u ∨ st.isRedAt k = true := fun k hk hxk ↦
                if heq : st.path[k] = u then Or.inl heq
                else Or.inr ((isRedAt_iff _ k).mpr
                  ⟨hk, by simpa [HamState.isRed_eq, red', heq] using hxk⟩)
              rcases hc i hi_lt hxi with hiu | hri' <;> rcases hc j hj_lt hxj with hju | hrj'
              · obtain rfl := (List.Nodup.getElem_inj_iff hnd_p).mp (hiu.trans hju.symm); omega
              · obtain rfl := (List.Nodup.getElem_inj_iff hnd_p).mp (hiu.trans hpi₀.symm)
                rcases hsep_i₀ j hj_lt hrj' with h1 | h2; exacts [h1, by omega]
              · obtain rfl := (List.Nodup.getElem_inj_iff hnd_p).mp (hju.trans hpi₀.symm)
                rcases hsep_i₀ i (hij.trans hj_lt) hri' with h1 | h2; exacts [by omega, h2]
              · exact hinv.red_sep i j hij hj_lt hri' hrj',
            by dsimp only at hnum_eq ⊢; rw [hnum_eq]; omega⟩
        · simp only [stepHamState_def, hU, hM, hG, hP, Bool.false_eq_true, ↓reduceIte]
          exact hamInv_of_red_sub hinv (hinv.isPath.mono hsub)
            (by simpa only [HamState.matchedList_def] using hinv.pairs_nodup)
            (by simpa only [HamState.matchedList_def] using hinv.path_pairs_disj)
            (fun p hp ↦ let ⟨e, he⟩ := hinv.pairs_link p hp; ⟨e, he.mono hsub⟩)
            (fun x z s hx ↦ ⟨hx, (hinv.red_spec x z s hx).2.1⟩) le_rfl (fun i ↦ i)
            (fun i hi ↦ ⟨hi, rfl⟩) (fun _ _ _ _ ↦ by omega)

private lemma hamState_invariant {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n)
    (hvalid : hamValidHist hist) : HamInv hist (hamStateOfHist hist) := by
  revert hist hvalid; induction t with
  | zero => intro hist _; obtain rfl : hist = Fin.elim0 := funext fun s ↦ s.elim0
            rw [hamStateOfHist_def, hamStateValidAux_zero]; exact hamInv_init n
  | succ t ih =>
    intro hist hvalid
    have hv' := Bool.and_eq_true _ _ |>.mp
      (by simpa [hamValidHist_def, hamStateValidAux_succ] using hvalid)
    have hsnoc : Fin.snoc (α := fun _ ↦ Fin n × Fin n)
        (fun s : Fin t ↦ hist s.castSucc) ((hist (Fin.last t)).1, (hist (Fin.last t)).2) =
        hist := funext fun s ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) s
    rw [hamStateOfHist_def, hamStateValidAux_succ]; dsimp only; rw [← hamStateOfHist_def]
    have h0 := stepHamState_invariant (fun s : Fin t ↦ hist s.castSucc)
      (ih _ (by simpa [hamValidHist_def] using hv'.1))
      (by simpa only [hamStateOfHist_def] using hv'.2)
    rwa [hsnoc] at h0

/-- On every legal history `hist`, `(hamStateOfHist hist).path` is a valid simple path in
`semiRandomGraphOfHist hist`. -/
theorem isPathList_hamStateOfHist {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    IsPathList (semiRandomGraphOfHist hist) (hamStateOfHist hist).path :=
  (hamState_invariant hist hvalid).isPath

/-- **Path-order bridge**: every legal history `hist` satisfies
`hasPathOrderGe (hamStateOfHist hist).path.length (semiRandomGraphOfHist hist)`. -/
theorem hasPathOrderGe_hamX {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    hasPathOrderGe (hamStateOfHist hist).path.length (semiRandomGraphOfHist hist) :=
  (hasPathOrderGe_iff_exists_isPathList _ _).mpr
    ⟨(hamStateOfHist hist).path, isPathList_hamStateOfHist hvalid, le_rfl⟩

/-- Structural state invariants on any legal `t`-round history `hist`. -/
theorem hamValidHist_state_spec {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    let st := hamStateOfHist hist
    st.path ≠ [] ∧ st.path.Nodup ∧ st.matchedList.Nodup ∧
      (∀ v ∈ st.path, v ∉ st.matchedList) ∧
      (∀ x z s, st.redEdge x = some (z, s) →
        x ∈ st.path ∧ z ∉ st.path ∧ ∃ hs : s < t, hist ⟨s, hs⟩ = (x, z)) ∧
      (∀ x₁ x₂ z₁ z₂ s,
        st.redEdge x₁ = some (z₁, s) → st.redEdge x₂ = some (z₂, s) → x₁ = x₂) ∧
      5 * st.numRed ≤ st.path.length + 6 := by
  have hinv := hamState_invariant hist hvalid; have hp := (isPathList_def _ _).mp hinv.isPath
  exact ⟨hp.1, hp.2.1, hinv.pairs_nodup, hinv.path_pairs_disj, fun x z s hx ↦
    let ⟨h1, h2, _⟩ := hinv.red_spec x z s hx; ⟨h1, h2, hinv.red_round x z s hx⟩,
    hinv.red_inj_round, hinv.five_r_le⟩

/-- Exact six-set vertex partition counts and containment properties on legal histories. -/
theorem hamValidHist_color_counts {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    let st := hamStateOfHist hist
    (Finset.univ.filter fun v : Fin n ↦ st.isMatched v).card = 2 * st.pairs.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isRed v).card = st.numRed ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isGreen v).card = (st.path.filter st.isGreen).length ∧
      (2 * st.numRed - 2 ≤ (st.path.filter st.isGreen).length ∧
        (st.path.filter st.isGreen).length ≤ 2 * st.numRed) ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isUseless v).card = st.uselessList.length ∧
      st.uselessList.length = min (2 * st.numRed) st.nonRGList.length ∧
      st.numRed + (st.path.filter st.isGreen).length + st.nonRGList.length = st.path.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isPermissible v).card =
        st.nonRGList.length - st.uselessList.length ∧
      (Finset.univ.filter fun v : Fin n ↦ st.isUnsat v).card =
        n - st.path.length - 2 * st.pairs.length ∧
      (∀ v : Fin n, st.isGreen v = true → v ∈ st.path ∧ st.isRed v = false) ∧
      (∀ v : Fin n, st.isUseless v = true →
        v ∈ st.path ∧ st.isRed v = false ∧ st.isGreen v = false) ∧
      (∀ v : Fin n, st.isRed v = true → v ∈ st.path) := by
  have hinv := hamState_invariant hist hvalid
  have hnd := ((isPathList_def _ _).mp hinv.isPath).2.1
  have hred : ∀ x : Fin n, (hamStateOfHist hist).isRed x = true →
      x ∈ (hamStateOfHist hist).path := fun x hx ↦ by
    obtain ⟨⟨z, s⟩, hzs⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ x ▸ hx)
    exact (hinv.red_spec x z s hzs).1
  have hc := six_part_counts hnd hinv.pairs_nodup hinv.path_pairs_disj hred
  have hus := uselessList_spec hnd
  exact ⟨hc.1, hc.2.1, hc.2.2.1, green_card_bounds hnd hinv.red_sep, hc.2.2.2.1, hus.2.2.2,
    red_green_nonRG_length _, hc.2.2.2.2.1, hc.2.2.2.2.2,
    fun v hg ↦ ⟨mem_path_of_isGreen hg, not_isRed_of_isGreen hg⟩,
    fun v hu ↦ mem_nonRGList_iff.mp (hus.2.1 v (by simpa [HamState.isUseless_def] using hu)), hred⟩

/-- Nonnegativity and upper bound `0 ≤ hamX hist ≤ n` on legal histories. -/
theorem hamX_bounds {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) : 0 ≤ hamX hist ∧ hamX hist ≤ n := by
  have hnd := ((isPathList_def _ _).mp (isPathList_hamStateOfHist hvalid)).2.1
  have hle : (hamStateOfHist hist).path.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_univ (hamStateOfHist hist).path.toFinset
  exact ⟨by simp [hamX_def], by rw [hamX_def]; exact_mod_cast hle⟩

/-- Nonnegativity and upper bound `0 ≤ hamY hist ≤ n` on legal histories. -/
theorem hamY_bounds {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) : 0 ≤ hamY hist ∧ hamY hist ≤ n := by
  have hpnd := (hamState_invariant hist hvalid).pairs_nodup
  have hlen : 2 * (hamStateOfHist hist).pairs.length ≤ n := by
    rw [← HamState.matchedList_length, ← List.toFinset_card_of_nodup hpnd]
    simpa using Finset.card_le_univ (hamStateOfHist hist).matchedList.toFinset
  exact ⟨by simp [hamY_def], by rw [hamY_def]; exact_mod_cast hlen⟩

/-- Nonnegativity and upper bound `0 ≤ hamR hist ≤ hamX hist` (`5 R ≤ X + 6`) on legal
histories. -/
theorem hamR_bounds {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    0 ≤ hamR hist ∧ hamR hist ≤ hamX hist ∧ 5 * hamR hist ≤ hamX hist + 6 :=
  ⟨by simp [hamR_def],
    by rw [hamR_def, hamX_def, HamState.numRed_def]; exact_mod_cast (List.length_filter_le _ _),
    by rw [hamR_def, hamX_def]; exact_mod_cast (hamState_invariant hist hvalid).five_r_le⟩

private lemma redLoad_disj_add {n : ℕ} (st : HamState n) {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ.filter fun x : Fin n ↦
      ((st.redEdge x).map Prod.fst == some a ||
        (st.redEdge x).map Prod.fst == some b : Bool)).card =
      st.redLoad a + st.redLoad b := by
  rw [HamState.redLoad_def, HamState.redLoad_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hx1 hx2
    exact hab (Option.some.inj (hx1.symm.trans hx2))

private lemma numRed_sub_eq_of_erase {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u v : Fin n} (hleg : (hamStateOfHist hist).isLegalEdge u v = true)
    (p : Fin n → Bool)
    (hiff : ∀ x, (stepHamState t (hamStateOfHist hist) u v).isRed x = true ↔
      (hamStateOfHist hist).isRed x = true ∧ p x = false)
    (hp_red : ∀ x, p x = true → (hamStateOfHist hist).isRed x = true) :
    hamR (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)) - hamR hist =
      -(((Finset.univ.filter fun x : Fin n ↦ p x).card : ℕ) : ℝ) := by
  have hinv := hamState_invariant hist hvalid
  have hinv' := stepHamState_invariant hist hinv hleg
  let st := hamStateOfHist hist; let st' := stepHamState t st u v
  have hnd := ((isPathList_def _ _).mp hinv.isPath).2.1
  have hnd' := ((isPathList_def _ _).mp hinv'.isPath).2.1
  have hred : ∀ {t₀ : ℕ} {h : Fin t₀ → Fin n × Fin n} {s0 : HamState n}, HamInv h s0 →
      ∀ x, s0.isRed x = true → x ∈ s0.path := fun hi x hx ↦ by
    obtain ⟨⟨z, s⟩, hzs⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ x ▸ hx)
    exact (hi.red_spec x z s hzs).1
  let S' := (st'.path.filter st'.isRed).toFinset; let E := Finset.univ.filter fun x : Fin n ↦ p x
  have hdisj : Disjoint S' E := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have h1' := ((hiff x).mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).2).2
    have h2' := (Finset.mem_filter.mp h2).2; simp [h1'] at h2'
  have hunion : S' ∪ E = (st.path.filter st.isRed).toFinset := by
    ext x; simp only [S', E, Finset.mem_union, List.mem_toFinset, List.mem_filter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro (⟨_, h⟩ | h); exacts [⟨hred hinv x ((hiff x).mp h).1, ((hiff x).mp h).1⟩,
        ⟨hred hinv x (hp_red x h), hp_red x h⟩],
      fun ⟨_, hr⟩ ↦ by cases hp : p x with
        | true => exact Or.inr rfl
        | false => have h' := (hiff x).mpr ⟨hr, hp⟩; exact Or.inl ⟨hred hinv' x h', h'⟩⟩
  have hnr : st'.numRed + E.card = st.numRed := by
    rw [HamState.numRed_def, HamState.numRed_def,
      ← List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd'),
      ← List.toFinset_card_of_nodup (List.filter_sublist.nodup hnd),
      ← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hamR_def, hamR_def, hamStateOfHist_snoc]
  have hnrR : (st'.numRed : ℝ) + (E.card : ℝ) = (st.numRed : ℝ) := by exact_mod_cast hnr
  linarith

/-- On legal histories, every green vertex has a valid Case (c) target vertex. -/
theorem caseCTarget_some_of_isGreen {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u : Fin n} (hg : (hamStateOfHist hist).isGreen u = true) :
    ∃ y z v : Fin n, ∃ s₀ : ℕ, (hamStateOfHist hist).redNeighbor u = some y ∧
      (hamStateOfHist hist).redEdge y = some (z, s₀) ∧
      (hamStateOfHist hist).caseCTarget u = some v ∧
      (hamStateOfHist hist).isLegalEdge u v = true := by
  have hinv := hamState_invariant hist hvalid; set st := hamStateOfHist hist
  have hU : st.isUnsat u = false := Bool.eq_false_iff.mpr fun h ↦ by
    rw [HamState.isUnsat_def] at h
    have hu := (Bool.and_eq_true _ _ |>.mp h).1; simp [mem_path_of_isGreen hg] at hu
  have hM : st.isMatched u = false := Bool.eq_false_iff.mpr fun h ↦
    hinv.path_pairs_disj u (mem_path_of_isGreen hg) (by
      simpa only [HamState.isMatched_def, decide_eq_true_eq] using h)
  obtain ⟨y, hy_rn, hy_red, _⟩ := redNeighbor_some_of_isGreen hg
  obtain ⟨⟨z, s₀⟩, hre_y⟩ := Option.isSome_iff_exists.mp (HamState.isRed_eq _ _ ▸ hy_red)
  obtain ⟨_, hz_np, _, _⟩ := hinv.red_spec y z s₀ hre_y
  by_cases hzU : st.isUnsat z = true
  · exact ⟨y, z, z, s₀, hy_rn, hre_y, by simp [HamState.caseCTarget_def, hy_rn, hre_y, hzU],
      by simp [HamState.isLegalEdge_def, hU, hM, hg, HamState.caseCTarget_def, hy_rn, hre_y, hzU]⟩
  · have hz_m : z ∈ st.matchedList := by
      by_contra hm; simp [HamState.isUnsat_def, HamState.isMatched_def, hz_np, hm] at hzU
    obtain ⟨q, hfp, _⟩ := findPartner_some_of_mem
      (by simpa only [HamState.matchedList_def] using hinv.pairs_nodup)
      (by simpa only [HamState.matchedList_def] using hz_m)
    exact ⟨y, z, q, s₀, hy_rn, hre_y,
      by simp [HamState.caseCTarget_def, hy_rn, hre_y, hzU, hfp],
      by simp [HamState.isLegalEdge_def, hU, hM, hg,
        HamState.caseCTarget_def, hy_rn, hre_y, hzU, hfp]⟩

/-- Every step sampled with positive probability from `hamChoicePMF` preserves `hamValidHist`. -/
theorem hamValidHist_snoc_of_choose {n k t : ℕ} [NeZero n] [NeZero k]
    {hist : Fin t → Fin n × Fin n} (hvalid : hamValidHist hist)
    {sq : Fin k → Fin n} {iv : Fin k × Fin n} (hne : hamChoicePMF n k t hist sq iv ≠ 0) :
    hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq iv.1, iv.2)) := by
  rw [hamValidHist_snoc]; refine ⟨hvalid, ?_⟩
  have hinv := hamState_invariant hist hvalid
  rw [hamChoicePMF_def] at hne; simp only [hvalid, ↓reduceIte, hamStepPMF_def] at hne
  have nf : ∀ (p : Fin k → Bool), (List.finRange k).find? p = none → p iv.1 = false :=
    fun p hn ↦ Bool.eq_false_iff.mpr fun h ↦ by
      have := List.find?_eq_none.mp hn iv.1 (List.mem_finRange iv.1); simp [h] at this
  cases hfA : (List.finRange k).find? (fun i ↦ (hamStateOfHist hist).isUnsat (sq i)) with
  | some i₀ =>
    have hi₀ : (hamStateOfHist hist).isUnsat (sq i₀) = true := by simpa using List.find?_some hfA
    have hU : (Finset.univ.filter fun v : Fin n ↦ (hamStateOfHist hist).isUnsat v).Nonempty :=
      ⟨sq i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    rw [hfA] at hne; dsimp only at hne
    simp only [hU, ↓reduceDIte, PMF.map_apply, tsum_fintype] at hne
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hv with hiv
    · subst hiv; rw [uniformFinsetPMF_apply] at hv
      split_ifs at hv with hvU
      · simpa [HamState.isLegalEdge_def, hi₀] using hvU
      · exact (hv rfl).elim
    · exact (hv rfl).elim
  | none =>
    have hU := nf _ hfA; rw [hfA] at hne; dsimp only at hne
    cases hfB : (List.finRange k).find? (fun i ↦ (hamStateOfHist hist).isMatched (sq i)) with
    | some i₀ =>
      have hi₀ : (hamStateOfHist hist).isMatched (sq i₀) = true := by
        simpa using List.find?_some hfB
      rcases List.exists_cons_of_ne_nil hinv.isPath.ne_nil with ⟨hd, _, hp_eq⟩
      rw [hfB] at hne; dsimp only at hne; rw [hp_eq] at hne; dsimp only at hne
      have hiv : iv = (i₀, hd) := by by_contra h; simp [PMF.pure_apply, h] at hne
      subst hiv; simp [HamState.isLegalEdge_def, hU, hi₀, hp_eq]
    | none =>
      have hM := nf _ hfB; rw [hfB] at hne; dsimp only at hne
      cases hfC : (List.finRange k).find? (fun i ↦ (hamStateOfHist hist).isGreen (sq i)) with
      | some i₀ =>
        have hi₀ : (hamStateOfHist hist).isGreen (sq i₀) = true := by
          simpa using List.find?_some hfC
        obtain ⟨_, _, trg, _, _, _, htrg, hleg⟩ := caseCTarget_some_of_isGreen hvalid hi₀
        rw [hfC] at hne; dsimp only at hne; rw [htrg] at hne; dsimp only at hne
        have hiv : iv = (i₀, trg) := by by_contra h; simp [PMF.pure_apply, h] at hne
        subst hiv; exact hleg
      | none =>
        have hG := nf _ hfC; rw [hfC] at hne; dsimp only at hne
        cases hfD : (List.finRange k).find?
            (fun i ↦ (hamStateOfHist hist).isPermissible (sq i) &&
              decide ((hamStateOfHist hist).path.length < n)) with
        | some i₀ =>
          have hi₀ : ((hamStateOfHist hist).isPermissible (sq i₀) &&
              decide ((hamStateOfHist hist).path.length < n)) = true := by
            simpa using List.find?_some hfD
          have hnd := ((isPathList_def _ _).mp hinv.isPath).2.1
          have hOut : (Finset.univ.filter fun v : Fin n ↦
              !(v ∈ (hamStateOfHist hist).path)).Nonempty := by
            have hlt : (hamStateOfHist hist).path.length < n := by
              simpa using (Bool.and_eq_true _ _ |>.mp hi₀).2
            by_contra! hemp
            have hsub : Finset.univ ⊆ (hamStateOfHist hist).path.toFinset := fun v _ ↦ by
              have h0 := Finset.ext_iff.mp hemp v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
                decide_eq_false_iff_not, not_not, Finset.notMem_empty, iff_false] at h0
              exact List.mem_toFinset.mpr h0
            have := (Finset.card_le_card hsub).trans (List.toFinset_card_of_nodup hnd).le
            simp only [Finset.card_univ, Fintype.card_fin] at this; omega
          rw [hfD] at hne; dsimp only at hne
          simp only [hOut, ↓reduceDIte, PMF.map_apply, tsum_fintype] at hne
          obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          split_ifs at hv with hiv
          · subst hiv; rw [uniformFinsetPMF_apply] at hv
            split_ifs at hv with hvO
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
                decide_eq_false_iff_not] at hvO
              simp [HamState.isLegalEdge_def, hU, hM, hG, hi₀, hvO]
            · exact (hv rfl).elim
          · exact (hv rfl).elim
        | none =>
          have hP := nf _ hfD; rw [hfD] at hne; dsimp only at hne
          have hiv : iv = (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩) := by
            by_contra h; simp only [PMF.pure_apply, h, ↓reduceIte] at hne; exact hne rfl
          subst hiv; dsimp only at hU hM hG hP
          have h0 : (⟨0, NeZero.pos k⟩ : Fin k) = 0 := rfl; rw [h0] at hU hM hG hP
          change (hamStateOfHist hist).isLegalEdge (sq 0) (sq 0) = true
          simp [HamState.isLegalEdge_def, hU, hM, hG, hP]

/-- Exact one-step `(ΔX, ΔY, ΔR)` changes in Case (a). -/
theorem hamStep_caseA_delta {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    {u v : Fin n} (hU : (hamStateOfHist hist).isUnsat u = true)
    (_hvU : (hamStateOfHist hist).isUnsat v = true) :
    let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
    hamX hist' - hamX hist = 0 ∧ hamY hist' - hamY hist = (if u = v then 0 else 2) ∧
    hamR hist' - hamR hist = 0 := by
  have hsn := hamStateOfHist_snoc hist (u, v)
  simp only [hamX_def, hamY_def, hamR_def, hsn, stepHamState_def, hU, ↓reduceIte]
  split_ifs with huv
  · simp
  · refine ⟨by simp, by push_cast [List.length_cons]; ring, ?_⟩
    rw [HamState.numRed_def, HamState.numRed_def]
    rw [show ({ hamStateOfHist hist with
        pairs := (u, v) :: (hamStateOfHist hist).pairs } : HamState n).isRed =
        (hamStateOfHist hist).isRed from
      funext fun x ↦ by rw [HamState.isRed_def, HamState.isRed_def]]
    dsimp only; ring

/-- Exact one-step `(ΔX, ΔY, ΔR)` changes in Case (b). -/
theorem hamStep_caseB_delta {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u v : Fin n}
    (hU : (hamStateOfHist hist).isUnsat u = false) (hM : (hamStateOfHist hist).isMatched u = true)
    (hv : v = (hamStateOfHist hist).path.head (hamValidHist_state_spec hvalid).1) :
    let st := hamStateOfHist hist
    let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
    ∃ w : Fin n, findPartner st.pairs u = some w ∧ w ≠ u ∧ st.isMatched w = true ∧
      hamX hist' - hamX hist = 2 ∧ hamY hist' - hamY hist = -2 ∧
      hamR hist' - hamR hist = -((st.redLoad u + st.redLoad w : ℕ) : ℝ) := by
  have hinv := hamState_invariant hist hvalid
  have hp_nd : ((hamStateOfHist hist).pairs.map Prod.fst ++
      (hamStateOfHist hist).pairs.map Prod.snd).Nodup := by
    simpa only [HamState.matchedList_def] using hinv.pairs_nodup
  have hu_m' : u ∈ (hamStateOfHist hist).pairs.map Prod.fst ++
      (hamStateOfHist hist).pairs.map Prod.snd := by
    simpa only [HamState.isMatched_def, HamState.matchedList_def, decide_eq_true_eq] using hM
  obtain ⟨w, hfp, hwu, hmem_p, hw_m⟩ := findPartner_some_of_mem (u := u) hp_nd hu_m'
  have her := erasePairOf_spec hp_nd hmem_p
  have hleg : (hamStateOfHist hist).isLegalEdge u v = true := by
    rcases List.exists_cons_of_ne_nil hinv.isPath.ne_nil with ⟨hd, _, hp⟩
    have hv' : v = hd := by simpa [hp] using hv
    simp [HamState.isLegalEdge_def, hU, hM, hp, hv']
  have hst' := hamStateOfHist_snoc hist (u, v)
  have hst'_eq : stepHamState t (hamStateOfHist hist) u v =
      { path := w :: u :: (hamStateOfHist hist).path,
        pairs := erasePairOf (hamStateOfHist hist).pairs u,
        redEdge := fun x ↦ match (hamStateOfHist hist).redEdge x with
          | none => none | some (z, s) => if z = u ∨ z = w then none else some (z, s) } := by
    simp only [stepHamState_def, hU, hM, hfp, Bool.false_eq_true, ↓reduceIte]; rfl
  let p : Fin n → Bool := fun x ↦ ((hamStateOfHist hist).redEdge x).map Prod.fst == some u ||
    ((hamStateOfHist hist).redEdge x).map Prod.fst == some w
  have hR := numRed_sub_eq_of_erase hvalid hleg p (fun x ↦ by
    rw [hst'_eq]; cases hrx : (hamStateOfHist hist).redEdge x with
    | none => simp [HamState.isRed_def, hrx, p]
    | some zs => rcases zs with ⟨z, s⟩; by_cases hzw : z = u ∨ z = w <;>
        simp [HamState.isRed_def, hrx, p, hzw] <;> tauto)
    (fun x ↦ by cases hrx : (hamStateOfHist hist).redEdge x <;> simp [p, HamState.isRed_def, hrx])
  rw [redLoad_disj_add _ hwu.symm] at hR
  refine ⟨w, hfp, hwu,
    (by rw [HamState.isMatched_def, HamState.matchedList_def]; exact decide_eq_true hw_m),
    by rw [hamX_def, hamX_def, hst', hst'_eq]; simp; ring,
    ?_, hR⟩
  rw [hamY_def, hamY_def, hst', hst'_eq]
  have hlenR : ((2 * (erasePairOf (hamStateOfHist hist).pairs u).length : ℕ) : ℝ) + 2 =
      ((2 * (hamStateOfHist hist).pairs.length : ℕ) : ℝ) := by
    exact_mod_cast (by have := her.2.1; omega)
  linarith

/-- Exact one-step `(ΔX, ΔY, ΔR)` changes in Case (c). -/
theorem hamStep_caseC_delta {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u v : Fin n}
    (hU : (hamStateOfHist hist).isUnsat u = false) (hM : (hamStateOfHist hist).isMatched u = false)
    (hG : (hamStateOfHist hist).isGreen u = true)
    (hv : (hamStateOfHist hist).caseCTarget u = some v) :
    let st := hamStateOfHist hist
    let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
    ∃ y z : Fin n, ∃ s₀ : ℕ, st.redNeighbor u = some y ∧ st.redEdge y = some (z, s₀) ∧
      (st.isUnsat z = true → v = z ∧
        hamX hist' - hamX hist = 1 ∧ hamY hist' - hamY hist = 0 ∧
        hamR hist' - hamR hist = -((st.redLoad z : ℕ) : ℝ)) ∧
      (st.isUnsat z = false → ∃ q : Fin n, findPartner st.pairs z = some q ∧
        q ≠ z ∧ st.isMatched z = true ∧ st.isMatched q = true ∧ v = q ∧
        hamX hist' - hamX hist = 2 ∧ hamY hist' - hamY hist = -2 ∧
        hamR hist' - hamR hist = -((st.redLoad z + st.redLoad q : ℕ) : ℝ)) := by
  have hinv := hamState_invariant hist hvalid
  obtain ⟨y, z, v', s₀, hy_rn, hre_y, htrg, hleg⟩ := caseCTarget_some_of_isGreen hvalid hG
  obtain rfl : v = v' := Option.some.inj (hv.symm.trans htrg)
  have hst' := hamStateOfHist_snoc hist (u, v)
  have hz_np : z ∉ (hamStateOfHist hist).path := (hinv.red_spec y z s₀ hre_y).2.1
  obtain ⟨y', hy_rn', _, hadj⟩ := redNeighbor_some_of_isGreen hG
  obtain rfl : y = y' := Option.some.inj (hy_rn.symm.trans hy_rn')
  have hadj' : ∃ i : ℕ, ∃ hi : i + 1 < (hamStateOfHist hist).path.length,
      ((hamStateOfHist hist).path[i] = u ∧ (hamStateOfHist hist).path[i + 1] = y) ∨
      ((hamStateOfHist hist).path[i] = y ∧ (hamStateOfHist hist).path[i + 1] = u) :=
    let ⟨i, hi, hp⟩ := hadj; ⟨i, hi, hp⟩
  refine ⟨y, z, s₀, hy_rn, hre_y, fun hzU ↦ ?_, fun hzU ↦ ?_⟩
  · have hv_eq : v = z := Option.some.inj
      (by simpa [HamState.caseCTarget_def, hy_rn, hre_y, hzU] using hv.symm)
    have hst'_eq : stepHamState t (hamStateOfHist hist) u v =
        { path := splicePair (hamStateOfHist hist).path u y [z],
          pairs := (hamStateOfHist hist).pairs,
          redEdge := fun x ↦ if x = y then none else match (hamStateOfHist hist).redEdge x with
            | none => none | some (z', s) => if z' = z then none else some (z', s) } := by
      simp only [stepHamState_def, hU, hM, hG, hy_rn, hre_y, hzU,
        Bool.false_eq_true, ↓reduceIte]; rfl
    let p : Fin n → Bool := fun x ↦ ((hamStateOfHist hist).redEdge x).map Prod.fst == some z
    have hR := numRed_sub_eq_of_erase hvalid hleg p (fun x ↦ by
      rw [hst'_eq]; by_cases hxy : x = y
      · simp [HamState.isRed_def, hxy, p, hre_y]
      · cases hrx : (hamStateOfHist hist).redEdge x with
        | none => simp [HamState.isRed_def, hrx, p, hxy]
        | some zs => rcases zs with ⟨z', s'⟩; by_cases hzz : z' = z <;>
            simp [HamState.isRed_def, hrx, p, hxy, hzz])
      (fun x ↦ by cases hrx : (hamStateOfHist hist).redEdge x <;> simp [p, HamState.isRed_def, hrx])
    refine ⟨hv_eq, by
        rw [hamX_def, hamX_def, hst', hst'_eq]; dsimp only
        rw [splicePair_length hadj']; simp,
      by rw [hamY_def, hamY_def, hst', hst'_eq]; simp,
      by simpa only [HamState.redLoad_def] using hR⟩
  · have hz_m : z ∈ (hamStateOfHist hist).matchedList := by
      by_contra hm; simp [HamState.isUnsat_def, HamState.isMatched_def, hz_np, hm] at hzU
    have hp_nd : ((hamStateOfHist hist).pairs.map Prod.fst ++
        (hamStateOfHist hist).pairs.map Prod.snd).Nodup := by
      simpa only [HamState.matchedList_def] using hinv.pairs_nodup
    have hz_m' : z ∈ (hamStateOfHist hist).pairs.map Prod.fst ++
        (hamStateOfHist hist).pairs.map Prod.snd := by
      simpa only [HamState.matchedList_def] using hz_m
    obtain ⟨q, hfp, hqz, hmem_p, hq_m⟩ := findPartner_some_of_mem hp_nd hz_m'
    have hv_eq : v = q := Option.some.inj
      (by simpa [HamState.caseCTarget_def, hy_rn, hre_y, hzU, hfp] using hv.symm)
    have her := erasePairOf_spec hp_nd hmem_p
    have hst'_eq : stepHamState t (hamStateOfHist hist) u v =
        { path := splicePair (hamStateOfHist hist).path u y [q, z],
          pairs := erasePairOf (hamStateOfHist hist).pairs z,
          redEdge := fun x ↦ if x = y then none else match (hamStateOfHist hist).redEdge x with
            | none => none | some (z', s) => if z' = z ∨ z' = q then none else some (z', s) } := by
      simp only [stepHamState_def, hU, hM, hG, hy_rn, hre_y, hzU, hfp,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    let p : Fin n → Bool := fun x ↦
      ((hamStateOfHist hist).redEdge x).map Prod.fst == some z ||
      ((hamStateOfHist hist).redEdge x).map Prod.fst == some q
    have hR := numRed_sub_eq_of_erase hvalid hleg p (fun x ↦ by
      rw [hst'_eq]; by_cases hxy : x = y
      · simp [HamState.isRed_def, hxy, p, hre_y]
      · cases hrx : (hamStateOfHist hist).redEdge x with
        | none => simp [HamState.isRed_def, hrx, p, hxy]
        | some zs => rcases zs with ⟨z', s'⟩; by_cases hzq : z' = z ∨ z' = q <;>
            simp [HamState.isRed_def, hrx, p, hxy, hzq] <;> tauto)
      (fun x ↦ by cases hrx : (hamStateOfHist hist).redEdge x <;> simp [p, HamState.isRed_def, hrx])
    rw [redLoad_disj_add _ hqz.symm] at hR
    refine ⟨q, hfp, hqz, (by rw [HamState.isMatched_def]; exact decide_eq_true hz_m),
      (by rw [HamState.isMatched_def, HamState.matchedList_def]; exact decide_eq_true hq_m),
      hv_eq, by
        rw [hamX_def, hamX_def, hst', hst'_eq]; dsimp only
        rw [splicePair_length hadj']; simp,
      ?_, hR⟩
    rw [hamY_def, hamY_def, hst', hst'_eq]
    have hlenR : ((2 * (erasePairOf (hamStateOfHist hist).pairs z).length : ℕ) : ℝ) + 2 =
        ((2 * (hamStateOfHist hist).pairs.length : ℕ) : ℝ) := by
      exact_mod_cast (by have := her.2.1; omega)
    linarith

/-- Exact one-step `(ΔX, ΔY, ΔR)` changes in Case (d). -/
theorem hamStep_caseD_delta {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u v : Fin n}
    (hU : (hamStateOfHist hist).isUnsat u = false) (hM : (hamStateOfHist hist).isMatched u = false)
    (hG : (hamStateOfHist hist).isGreen u = false)
    (hP : ((hamStateOfHist hist).isPermissible u &&
      decide ((hamStateOfHist hist).path.length < n)) = true) :
    let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
    hamX hist' - hamX hist = 0 ∧ hamY hist' - hamY hist = 0 ∧ hamR hist' - hamR hist = 1 := by
  have hnd_p := ((isPathList_def _ _).mp (hamState_invariant hist hvalid).isPath).2.1
  have hperm := hP
  simp only [Bool.and_eq_true, HamState.isPermissible_def, decide_eq_true_eq,
    Bool.not_eq_true'] at hperm
  have hst' := hamStateOfHist_snoc hist (u, v)
  have hst'_eq : stepHamState t (hamStateOfHist hist) u v =
      { hamStateOfHist hist with
        redEdge := fun x ↦ if x = u then some (v, t) else (hamStateOfHist hist).redEdge x } := by
    simp only [stepHamState_def, hU, hM, hG, hP, Bool.false_eq_true, ↓reduceIte]
  have hnum_eq : (stepHamState t (hamStateOfHist hist) u v).numRed =
      (hamStateOfHist hist).numRed + 1 := by
    rw [hst'_eq, HamState.numRed_def, HamState.numRed_def]
    let st' : HamState n := { hamStateOfHist hist with
      redEdge := fun x ↦ if x = u then some (v, t) else (hamStateOfHist hist).redEdge x }
    have hcongr : (hamStateOfHist hist).path.filter st'.isRed =
        (hamStateOfHist hist).path.filter fun x ↦
          if x = u then true else (hamStateOfHist hist).isRed x :=
      List.filter_congr fun x _ ↦ by
        rw [HamState.isRed_def, HamState.isRed_def]; dsimp only [st']; split_ifs <;> rfl
    change ((hamStateOfHist hist).path.filter st'.isRed).length = _
    rw [hcongr]; exact filter_ite_true_length hnd_p hperm.1.1.1.1 hperm.1.1.1.2
  refine ⟨by rw [hamX_def, hamX_def, hst', hst'_eq]; simp,
    by rw [hamY_def, hamY_def, hst', hst'_eq]; simp,
    by rw [hamR_def, hamR_def, hst', hnum_eq]; push_cast; ring⟩

/-- Exact one-step `(ΔX, ΔY, ΔR)` changes in Case (e). -/
theorem hamStep_caseE_delta {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    {u v : Fin n} (hU : (hamStateOfHist hist).isUnsat u = false)
    (hM : (hamStateOfHist hist).isMatched u = false) (hG : (hamStateOfHist hist).isGreen u = false)
    (hP : ((hamStateOfHist hist).isPermissible u &&
      decide ((hamStateOfHist hist).path.length < n)) = false) :
    let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (u, v)
    hamX hist' - hamX hist = 0 ∧ hamY hist' - hamY hist = 0 ∧ hamR hist' - hamR hist = 0 := by
  have hst' := hamStateOfHist_snoc hist (u, v)
  have hst'_eq : stepHamState t (hamStateOfHist hist) u v = hamStateOfHist hist := by
    simp [stepHamState_def, hU, hM, hG, hP]
  simp [hamX_def, hamY_def, hamR_def, hst', hst'_eq]

end ColorPartitionAndInvariant

end Papers.arxiv_2302_13330
