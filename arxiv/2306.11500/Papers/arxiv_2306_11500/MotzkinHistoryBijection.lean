module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11500.PermPrefixAutomaton

import Mathlib.Data.List.InsertIdx

/-!
# Exact Motzkin-History Bijection for Permutations and D-Permutations

This module establishes the bijection between permutations `Equiv.Perm (Fin n)` and labeled
Motzkin histories `MotzkinHistoryPath n 0 0` via the prefix automaton in `PermPrefixAutomaton`:

1. `permOfHistory_historyOfPerm`: `permOfHistory (historyOfPerm σ) = σ` for every
   `σ : Perm (Fin n)`.
2. `historyOfPerm_permOfHistory`: `historyOfPerm (permOfHistory ω) = ω` for every
   `ω : MotzkinHistoryPath n 0 0`.
3. `permEquivMotzkinHistory`: the explicit equivalence `Perm (Fin n) ≃ MotzkinHistoryPath n 0 0`.
4. `isDPerm_permOfHistory_iff` and `dpermEquivMotzkinHistory`: restriction of the bijection to
   D-permutations `dpermFinset n ≃ {ω : MotzkinHistoryPath (2 * n) 0 0 // ω.IsDPerm true}`,
   plus weight-transfer lemmas `weight_permOfHistory` and `dpermWeight_permOfHistory`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open Combinatorics
open Equiv
open Equiv.Perm

section ListHelpers

private lemma pairwise_lt_headD_eq {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ f a < f b) →
      ∀ {x d : α}, x ∈ l → (∀ y ∈ l, f x ≤ f y) → l.headD d = x
  | [], _, _, _, hx, _ => by simp at hx
  | a :: _, hp, x, _, hx, hmin => by
    rw [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rfl
    · have hlt : f a < f x := (List.pairwise_cons.mp hp).1 x hxt
      have hle : f x ≤ f a := hmin a List.mem_cons_self
      exact absurd hlt hle.not_gt

private lemma pairwise_gt_getD_eq {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· > ·) →
      ∀ {x d : α}, x ∈ l →
        (l.filter fun y ↦ decide (x < y)).length < l.length ∧
          l.getD (l.filter fun y ↦ decide (x < y)).length d = x
  | [], _, _, _, hx => by simp at hx
  | a :: t, hp, x, d, hx => by
    have hcons := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hemp : (List.filter (fun y ↦ decide (x < y)) t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [not_lt_of_gt (hcons.1 y hy)]
      simp [hemp]
    · have hgt : x < a := hcons.1 x hxt
      have ih := pairwise_gt_getD_eq hcons.2 (d := d) hxt
      simp only [List.filter_cons, decide_eq_true hgt, ↓reduceIte, List.length_cons,
        List.getD_cons_succ]
      exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

private lemma pairwise_lt_insertIdx {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ f a < f b) →
      ∀ (a : α), (∀ y ∈ l, f y ≠ f a) →
        (l.insertIdx (l.filter fun y ↦ decide (f y < f a)).length a).Pairwise
          (fun x y ↦ f x < f y)
  | [], _, a, _ => by simp
  | b :: t, hp, a, hne => by
    have hcons := List.pairwise_cons.mp hp
    by_cases hba : f b < f a
    · have ih := pairwise_lt_insertIdx f hcons.2 a fun y hy ↦ hne y (List.mem_cons_of_mem b hy)
      simp only [List.filter_cons, decide_eq_true hba, ↓reduceIte, List.length_cons,
        List.insertIdx_succ_cons, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih⟩
      have hlen : (List.filter (fun y ↦ decide (f y < f a)) t).length ≤ t.length :=
        List.length_filter_le _ _
      rw [List.mem_insertIdx hlen] at hy
      rcases hy with rfl | hyt
      · exact hba
      · exact hcons.1 y hyt
    · have hab : f a < f b :=
        lt_of_le_of_ne (not_lt.mp hba) (hne b List.mem_cons_self).symm
      have hflt : (List.filter (fun y ↦ decide (f y < f a)) (b :: t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyt
        · simp [hba]
        · simp [not_lt_of_gt (lt_trans hab (hcons.1 y hyt))]
      rw [hflt, List.length_nil, List.insertIdx_zero, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, hp⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hab
      · exact lt_trans hab (hcons.1 y hyt)

private lemma pairwise_lt_filter_length_eq_of_insertIdx {α β : Type*} [LinearOrder β]
    (f : α → β) :
    ∀ {l : List α} {k : ℕ} {a : α},
      k ≤ l.length → (l.insertIdx k a).Pairwise (fun x y ↦ f x < f y) →
        k = (l.filter fun y ↦ decide (f y < f a)).length
  | [], 0, _, _, _ => by simp
  | [], _ + 1, _, hk, _ => by simp at hk
  | b :: t, 0, a, _, hp => by
    simp only [List.insertIdx_zero, List.pairwise_cons] at hp
    have hab : f a < f b := hp.1 b List.mem_cons_self
    have hemp : (List.filter (fun y ↦ decide (f y < f a)) t) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp [le_of_lt (hp.1 y (List.mem_cons_of_mem b hy))]
    simp [hab.not_gt, hemp]
  | b :: t, k + 1, a, hk, hp => by
    simp only [List.insertIdx_succ_cons, List.pairwise_cons] at hp
    have hlt_len : k ≤ t.length := Nat.succ_le_succ_iff.mp hk
    have ha_mem : a ∈ t.insertIdx k a := (List.mem_insertIdx hlt_len).mpr (Or.inl rfl)
    have hba : f b < f a := hp.1 a ha_mem
    have ih := pairwise_lt_filter_length_eq_of_insertIdx f hlt_len hp.2
    simp only [List.filter_cons, decide_eq_true hba, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ ih

private lemma pairwise_gt_filter_length_eq_of_getD {α : Type*} [LinearOrder α] :
    ∀ {l : List α} {k : ℕ} (d : α),
      k < l.length → l.Pairwise (· > ·) →
        k = (l.filter fun y ↦ decide (l.getD k d < y)).length
  | [], _, _, hk, _ => by simp at hk
  | b :: t, 0, _, _, hp => by
    have hcons := List.pairwise_cons.mp hp
    have hemp : (List.filter (fun y ↦ decide (b < y)) t) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp [not_lt_of_gt (hcons.1 y hy)]
    simp [hemp]
  | b :: t, k + 1, d, hk, hp => by
    have hcons := List.pairwise_cons.mp hp
    have hk' : k < t.length := Nat.succ_lt_succ_iff.mp hk
    have hmem : t.getD k d ∈ t := list_getD_mem hk'
    have hgt : t.getD k d < b := hcons.1 _ hmem
    have ih := pairwise_gt_filter_length_eq_of_getD d hk' hcons.2
    simp only [List.getD_cons_succ, List.filter_cons, decide_eq_true hgt, ↓reduceIte,
      List.length_cons]
    exact congrArg Nat.succ ih

private lemma runHistoryAux_castStart {n p m j₁ j₂ l : ℕ} (hmp : m + p = n) (hj : j₁ = j₂)
    (ω : MotzkinHistoryPath p j₁ l) (st : PermPrefixState n) :
    runHistoryAux n hmp (ω.castStart hj) st = runHistoryAux n hmp ω st := by
  subst hj
  rw [MotzkinHistoryPath.castStart_rfl]

end ListHelpers

section StateCharacterization

private lemma mem_upper_of_next?_iff {n m h : ℕ} {σ : Perm (Fin n)}
    {st : PermPrefixState n} (hv : st.IsValid m h)
    (hnext : ∀ x y : Fin n,
      st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x)
    (x : Fin n) :
    x ∈ st.upper ↔ (x : ℕ) < m ∧ m ≤ (σ x : ℕ) := by
  have hdom := hv.next?_dom x
  have hnone : st.next? x = none ↔ ¬ (st.next? x).isSome := by cases st.next? x <;> simp
  constructor
  · intro hx
    have hlt := hv.upper_lt x hx
    have hnot : ¬ (st.next? x).isSome := fun hs' ↦ (hdom.mp hs').2 hx
    rw [← hnone] at hnot
    refine ⟨hlt, by_contra fun hge ↦ ?_⟩
    have hlt' : (σ x : ℕ) < m := Nat.lt_of_not_le hge
    have hsome := (hnext x (σ x)).mpr ⟨hlt, hlt', rfl⟩
    rw [hsome] at hnot
    simp at hnot
  · intro ⟨hlt, hge⟩
    by_contra hnot
    have hsome : (st.next? x).isSome := hdom.mpr ⟨hlt, hnot⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hlt' := ((hnext x y).mp hy).2.1
    omega

private lemma mem_lower_of_next?_iff {n m h : ℕ} {σ : Perm (Fin n)}
    {st : PermPrefixState n} (hv : st.IsValid m h)
    (hnext : ∀ x y : Fin n,
      st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x)
    (y : Fin n) :
    y ∈ st.lower ↔ (y : ℕ) < m ∧ m ≤ (σ⁻¹ y : ℕ) := by
  have hrng := hv.next?_range y
  constructor
  · intro hy
    have hlt := hv.lower_lt y hy
    refine ⟨hlt, by_contra fun hge ↦ ?_⟩
    have hlt' : (σ⁻¹ y : ℕ) < m := Nat.lt_of_not_le hge
    have hsome : st.next? (σ⁻¹ y) = some y :=
      (hnext (σ⁻¹ y) y).mpr ⟨hlt', by simpa using hlt, by simp⟩
    exact (hrng.mp ⟨σ⁻¹ y, hsome⟩).2 hy
  · intro ⟨hlt, hge⟩
    by_contra hnot
    obtain ⟨x, hx⟩ := hrng.mpr ⟨hlt, hnot⟩
    obtain ⟨hx_lt, _, hy_eq⟩ := (hnext x y).mp hx
    have hinv : x = σ⁻¹ y := (σ.eq_symm_apply).mpr hy_eq.symm
    rw [hinv] at hx_lt
    omega

private lemma permHeight_eq_of_next?_iff {n m h : ℕ} {σ : Perm (Fin n)}
    {st : PermPrefixState n} (hv : st.IsValid m h)
    (hnext : ∀ x y : Fin n,
      st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x) :
    permHeight σ m = h := by
  rw [permHeight_def, ← hv.upper_len, ← List.toFinset_card_of_nodup hv.upper_nodup]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact (mem_upper_of_next?_iff hv hnext x).symm

private lemma filter_lt_length_eq_upperCrossingsAt {n m : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : (i : ℕ) = m) {L : List (Fin n)} (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ (x : ℕ) < m ∧ m + 1 ≤ (σ x : ℕ)) :
    (L.filter fun x ↦ decide (σ x < σ i)).length = σ.upperCrossingsAt i := by
  have hnd' : (L.filter fun x ↦ decide (σ x < σ i)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd', upperCrossingsAt_def]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hmem,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hlt⟩
    exact ⟨Fin.lt_def.mpr (hi ▸ hx1), Fin.lt_def.mpr (by omega), hlt⟩
  · rintro ⟨hx1, hx2, hlt⟩
    have hx1' : (x : ℕ) < m := hi ▸ Fin.lt_def.mp hx1
    have hx2' : m < (σ x : ℕ) := hi ▸ Fin.lt_def.mp hx2
    exact ⟨⟨hx1', hx2'⟩, hlt⟩

private lemma filter_gt_length_eq_lowerCrossingsAt {n m : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : (i : ℕ) = m) {L : List (Fin n)} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ (y : ℕ) < m ∧ m ≤ (σ⁻¹ y : ℕ)) :
    (L.filter fun y ↦ decide (σ i < y)).length = σ.lowerCrossingsAt i := by
  have hnd' : (L.filter fun y ↦ decide (σ i < y)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd', lowerCrossingsAt_def]
  refine Finset.card_bij (fun y _ ↦ σ⁻¹ y) ?_ ?_ ?_
  · intro y hy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hmem] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.inv_def, Equiv.apply_symm_apply]
    have hyi : y < i := Fin.lt_def.mpr (hi ▸ hy.1.1)
    have hne : σ⁻¹ y ≠ i := fun heq ↦ hy.2.ne' ((σ.symm_apply_eq).mp heq)
    exact ⟨hy.2, hyi, lt_of_le_of_ne (Fin.le_def.mpr (hi ▸ hy.1.2)) hne.symm⟩
  · intro _ _ _ _ h; exact σ⁻¹.injective h
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    refine ⟨σ l, ?_, by simp⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hmem]
    exact ⟨⟨hi ▸ Fin.lt_def.mp hl.2.1, le_of_lt (by simpa [hi] using Fin.lt_def.mp hl.2.2)⟩, hl.1⟩

end StateCharacterization

section LeftInverse

attribute [local instance] instDecidablePredIsCyclePeakAt instDecidablePredIsCycleValleyAt
  instDecidablePredIsCycleDoubleRiseAt instDecidablePredIsCycleDoubleFallAt

private structure PermMatchesState {n : ℕ} (σ : Perm (Fin n)) (m : ℕ)
    (st : PermPrefixState n) : Prop where
  valid : st.IsValid m (permHeight σ m)
  next?_iff : ∀ x y : Fin n,
    st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x
  upper_sorted : st.upper.Pairwise (fun x₁ x₂ ↦ σ x₁ < σ x₂)

private lemma permMatchesState_empty {n : ℕ} (σ : Perm (Fin n)) :
    PermMatchesState σ 0 (PermPrefixState.empty n) where
  valid := by rw [permHeight_zero]; exact PermPrefixState.isValid_empty n
  next?_iff x y := by simp
  upper_sorted := by simp

private lemma PermMatchesState.upper_headD_eq {n m : ℕ} {σ : Perm (Fin n)}
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) {i : Fin n} (hi : (i : ℕ) = m)
    (hinv : σ⁻¹ i < i) : st.upper.headD i = σ⁻¹ i := by
  have hmem := mem_upper_of_next?_iff hs.valid hs.next?_iff
  refine pairwise_lt_headD_eq (fun x ↦ σ x) hs.upper_sorted ?_ ?_
  · rw [hmem]
    exact ⟨hi ▸ Fin.lt_def.mp hinv, by simp [hi]⟩
  · intro y hy
    rw [hmem] at hy
    simpa [Fin.le_def, hi] using hy.2

private lemma next?_iff_step_unchanged {n m : ℕ} {σ : Perm (Fin n)} {st : PermPrefixState n}
    {i : Fin n} (hi : (i : ℕ) = m) (h1 : i < σ i) (h2 : i < σ⁻¹ i)
    (hnext : ∀ x y : Fin n,
      st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x) :
    ∀ x y : Fin n,
      st.next? x = some y ↔ (x : ℕ) < m + 1 ∧ (σ x : ℕ) < m + 1 ∧ y = σ x := by
  intro x y
  rw [hnext x y]
  constructor
  · rintro ⟨hx1, hx2, rfl⟩
    exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hx2, rfl⟩
  · rintro ⟨hx1, hx2, rfl⟩
    have hx_ne : (x : ℕ) ≠ m := fun heq ↦ by
      have hxi : x = i := Fin.ext (heq.trans hi.symm)
      have : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp h1
      rw [hxi] at hx2
      omega
    have hsx_ne : (σ x : ℕ) ≠ m := fun heq ↦ by
      have hxi : σ x = i := Fin.ext (heq.trans hi.symm)
      have hxinv : x = σ⁻¹ i := (σ.eq_symm_apply).mpr hxi
      have : (i : ℕ) < (σ⁻¹ i : ℕ) := Fin.lt_def.mp h2
      rw [hxinv] at hx1
      omega
    exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1) hx_ne,
      lt_of_le_of_ne (Nat.lt_succ_iff.mp hx2) hsx_ne, rfl⟩

private lemma next?_iff_step_update_upper {n m : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    {f : Fin n → Option (Fin n)} (hi : (i : ℕ) = m) (h1 : i < σ i) (hinv : σ⁻¹ i < i)
    (hnext : ∀ x y : Fin n, f x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x) :
    ∀ x y : Fin n,
      (if x = σ⁻¹ i then some i else f x) = some y ↔
        (x : ℕ) < m + 1 ∧ (σ x : ℕ) < m + 1 ∧ y = σ x := by
  intro x y
  by_cases hx : x = σ⁻¹ i
  · subst hx
    have hlt : (σ⁻¹ i : ℕ) < m := hi ▸ Fin.lt_def.mp hinv
    simp only [↓reduceIte, Option.some.injEq, Perm.inv_def, Equiv.apply_symm_apply]
    constructor
    · rintro rfl; exact ⟨Nat.lt_succ_of_lt hlt, by omega, rfl⟩
    · rintro ⟨_, _, rfl⟩; rfl
  · simp only [hx, ↓reduceIte, hnext x y]
    constructor
    · rintro ⟨hx1, hx2, rfl⟩
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hx2, rfl⟩
    · rintro ⟨hx1, hx2, rfl⟩
      have hx_ne : (x : ℕ) ≠ m := fun heq ↦ by
        have hxi : x = i := Fin.ext (heq.trans hi.symm)
        have : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp h1
        rw [hxi] at hx2
        omega
      have hsx_ne : (σ x : ℕ) ≠ m := fun heq ↦
        hx ((σ.eq_symm_apply).mpr (Fin.ext (heq.trans hi.symm)))
      exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1) hx_ne,
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hx2) hsx_ne, rfl⟩

private lemma next?_iff_step_update_lower {n m : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    {f : Fin n → Option (Fin n)} (hi : (i : ℕ) = m) (h1 : σ i < i) (h2 : i < σ⁻¹ i)
    (hnext : ∀ x y : Fin n, f x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x) :
    ∀ x y : Fin n,
      (if x = i then some (σ i) else f x) = some y ↔
        (x : ℕ) < m + 1 ∧ (σ x : ℕ) < m + 1 ∧ y = σ x := by
  intro x y
  by_cases hx : x = i
  · have hlt : (σ i : ℕ) < m := hi ▸ Fin.lt_def.mp h1
    simp only [hx, ↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨by omega, Nat.lt_succ_of_lt hlt, rfl⟩
    · rintro ⟨_, _, rfl⟩; rfl
  · simp only [hx, ↓reduceIte, hnext x y]
    constructor
    · rintro ⟨hx1, hx2, rfl⟩
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hx2, rfl⟩
    · rintro ⟨hx1, hx2, rfl⟩
      have hx_ne : (x : ℕ) ≠ m := fun heq ↦ hx (Fin.ext (heq.trans hi.symm))
      have hsx_ne : (σ x : ℕ) ≠ m := fun heq ↦ by
        have hxi : σ x = i := Fin.ext (heq.trans hi.symm)
        have hxinv : x = σ⁻¹ i := (σ.eq_symm_apply).mpr hxi
        have : (i : ℕ) < (σ⁻¹ i : ℕ) := Fin.lt_def.mp h2
        rw [hxinv] at hx1
        omega
      exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1) hx_ne,
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hx2) hsx_ne, rfl⟩

private lemma next?_iff_step_fix {n m : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    {f : Fin n → Option (Fin n)} (hi : (i : ℕ) = m) (hfix : σ i = i)
    (hnext : ∀ x y : Fin n, f x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x) :
    ∀ x y : Fin n,
      (if x = i then some i else f x) = some y ↔
        (x : ℕ) < m + 1 ∧ (σ x : ℕ) < m + 1 ∧ y = σ x := by
  intro x y
  by_cases hx : x = i
  · simp only [hx, ↓reduceIte, Option.some.injEq, hfix]
    exact ⟨by rintro rfl; exact ⟨by omega, by omega, rfl⟩, by rintro ⟨_, _, rfl⟩; rfl⟩
  · simp only [hx, ↓reduceIte, hnext x y]
    constructor
    · rintro ⟨hx1, hx2, rfl⟩
      exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hx2, rfl⟩
    · rintro ⟨hx1, hx2, rfl⟩
      have hx_ne : (x : ℕ) ≠ m := fun heq ↦ hx (Fin.ext (heq.trans hi.symm))
      have hsx_ne : (σ x : ℕ) ≠ m := fun heq ↦ by
        have hxi : σ x = i := Fin.ext (heq.trans hi.symm)
        exact hx (σ.injective (hxi.trans hfix.symm))
      exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1) hx_ne,
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hx2) hsx_ne, rfl⟩

private lemma isValid_stepPermState_of_eq {n m : ℕ} {σ : Perm (Fin n)}
    {i : Fin n} (hi : (i : ℕ) = m) (hm : m + 1 ≤ n)
    {s : MotzkinStep} (hs : s.nextHeight? (permHeight σ i) = some (permHeight σ ((i : ℕ) + 1)))
    (lbl : MotzkinStepLabel s (permHeight σ i)) {st : PermPrefixState n}
    (hv : st.IsValid m (permHeight σ m)) :
    (stepPermState i lbl st).IsValid (m + 1) (permHeight σ (m + 1)) := by
  have hvalid₀ : st.IsValid m (permHeight σ i) := by simpa [hi] using hv
  have htmp := isValid_stepPermState hs lbl hvalid₀ hm
  have hieq : (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ : Fin n) = i :=
    Fin.ext hi.symm
  rw [hieq] at htmp
  simpa [hi] using htmp

private lemma permMatchesState_step_cval {n m : ℕ} {σ : Perm (Fin n)}
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) (hv : σ.IsCycleValleyAt i)
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) :
    PermMatchesState σ (m + 1)
      (stepPermState i
        (.up (permHeight σ i) ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_succ_of_cval hv⟩)
        st) := by
  have hmemU := mem_upper_of_next?_iff hs.valid hs.next?_iff
  have hvalid₁ : (stepPermState i (.up (permHeight σ i)
      ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_succ_of_cval hv⟩) st).IsValid
      (m + 1) (permHeight σ (m + 1)) :=
    isValid_stepPermState_of_eq hi hm (nextHeight_up_of_cval hv) _ hs.valid
  refine ⟨hvalid₁, ?_, ?_⟩
  · rw [stepPermState_up]
    exact next?_iff_step_unchanged hi hv.2 hv.1 hs.next?_iff
  · have hmem' : ∀ x, x ∈ st.upper ↔ (x : ℕ) < m ∧ m + 1 ≤ (σ x : ℕ) := fun x ↦ by
      rw [hmemU x]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, lt_of_le_of_ne hx2 fun heq ↦ ?_⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨hx1, le_of_lt hx2⟩⟩
      have hxinv : x = σ⁻¹ i := (σ.eq_symm_apply).mpr (Fin.ext (heq.symm.trans hi.symm))
      have hlt : (i : ℕ) < (σ⁻¹ i : ℕ) := Fin.lt_def.mp hv.1
      omega
    rw [stepPermState_up]; dsimp only
    rw [← filter_lt_length_eq_upperCrossingsAt hi hs.valid.upper_nodup hmem']
    refine pairwise_lt_insertIdx (fun x ↦ σ x) hs.upper_sorted i fun y hy heq ↦ ?_
    have hmy : (y : ℕ) < m := (hmemU y).mp hy |>.1
    have : y = i := σ.injective heq
    omega

private lemma permMatchesState_step_cpeak {n m : ℕ} {σ : Perm (Fin n)}
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n)
    (hnv : ¬ σ.IsCycleValleyAt i) (hp : σ.IsCyclePeakAt i)
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) :
    PermMatchesState σ (m + 1)
      (stepPermState i
        (.down (permHeight σ i) ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cpeak hp⟩)
        st) := by
  have hmemL := mem_lower_of_next?_iff hs.valid hs.next?_iff
  have hx0 : st.upper.headD i = σ⁻¹ i := hs.upper_headD_eq hi hp.1
  have hget := pairwise_gt_getD_eq hs.valid.lower_sorted (d := i)
    ((hmemL (σ i)).mpr ⟨hi ▸ Fin.lt_def.mp hp.2, by simp [hi]⟩)
  have hy0 : st.lower.getD (σ.lowerCrossingsAt i) i = σ i := by
    rw [← filter_gt_length_eq_lowerCrossingsAt hi hs.valid.lower_nodup hmemL]
    exact hget.2
  have hvalid₁ : (stepPermState i (.down (permHeight σ i)
      ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cpeak hp⟩) st).IsValid
      (m + 1) (permHeight σ (m + 1)) :=
    isValid_stepPermState_of_eq hi hm (nextHeight_down_of_cpeak hnv hp) _ hs.valid
  refine ⟨hvalid₁, ?_, ?_⟩
  · intro x y
    rw [stepPermState_down, hx0, hy0]
    by_cases h1 : x = σ⁻¹ i
    · have hxinv : (σ⁻¹ i : ℕ) < m := hi ▸ Fin.lt_def.mp hp.1
      simp only [h1, ↓reduceIte, Option.some.injEq, Perm.inv_def, Equiv.apply_symm_apply]
      exact ⟨by rintro rfl; exact ⟨Nat.lt_succ_of_lt hxinv, by omega, rfl⟩,
        by rintro ⟨_, _, rfl⟩; rfl⟩
    · by_cases h2 : x = i
      · have hsxi : (σ i : ℕ) < m := hi ▸ Fin.lt_def.mp hp.2
        have hne : i ≠ σ⁻¹ i := hp.1.ne'
        simp only [h2, hne, ↓reduceIte, Option.some.injEq]
        exact ⟨by rintro rfl; exact ⟨by omega, Nat.lt_succ_of_lt hsxi, rfl⟩,
          by rintro ⟨_, _, rfl⟩; rfl⟩
      · simp only [h1, h2, ↓reduceIte, hs.next?_iff x y]
        constructor
        · rintro ⟨hx1, hx2, rfl⟩
          exact ⟨Nat.lt_succ_of_lt hx1, Nat.lt_succ_of_lt hx2, rfl⟩
        · rintro ⟨hx1, hx2, rfl⟩
          exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hx1)
            (fun h ↦ h2 (Fin.ext (h.trans hi.symm))),
            lt_of_le_of_ne (Nat.lt_succ_iff.mp hx2)
            (fun h ↦ h1 ((σ.eq_symm_apply).mpr (Fin.ext (h.trans hi.symm)))), rfl⟩
  · rw [stepPermState_down]
    exact hs.upper_sorted.tail

private lemma permMatchesState_step_cdrise {n m : ℕ} {σ : Perm (Fin n)}
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n)
    (hnv : ¬ σ.IsCycleValleyAt i) (hnp : ¬ σ.IsCyclePeakAt i) (hr : σ.IsCycleDoubleRiseAt i)
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) :
    PermMatchesState σ (m + 1)
      (stepPermState i
        (.levelCdrise (permHeight σ i)
          ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_of_cdrise hr⟩)
        st) := by
  have hmemU := mem_upper_of_next?_iff hs.valid hs.next?_iff
  have hx0 : st.upper.headD i = σ⁻¹ i := hs.upper_headD_eq hi hr.1
  obtain ⟨x0', utail, hut⟩ : ∃ x0' utail, st.upper = x0' :: utail := by
    cases h : st.upper with
    | nil =>
      have := (hmemU (σ⁻¹ i)).mpr ⟨hi ▸ Fin.lt_def.mp hr.1, by simp [hi]⟩
      simp [h] at this
    | cons a t => exact ⟨a, t, rfl⟩
  have hx0_eq : x0' = σ⁻¹ i := by simpa [hut] using hx0
  subst hx0_eq
  have hut_nodup : utail.Nodup := (List.nodup_cons.mp (hut ▸ hs.valid.upper_nodup)).2
  have hut_not : σ⁻¹ i ∉ utail := (List.nodup_cons.mp (hut ▸ hs.valid.upper_nodup)).1
  have hut_sorted : utail.Pairwise (fun x₁ x₂ ↦ σ x₁ < σ x₂) :=
    (List.pairwise_cons.mp (hut ▸ hs.upper_sorted)).2
  have hvalid₁ : (stepPermState i (.levelCdrise (permHeight σ i)
      ⟨σ.upperCrossingsAt i, upperCrossingsAt_lt_of_cdrise hr⟩) st).IsValid
      (m + 1) (permHeight σ (m + 1)) :=
    isValid_stepPermState_of_eq hi hm (nextHeight_level_of_neither hnv hnp) _ hs.valid
  refine ⟨hvalid₁, ?_, ?_⟩
  · intro x y
    rw [stepPermState_levelCdrise, hx0]
    exact next?_iff_step_update_upper hi hr.2 hr.1 hs.next?_iff x y
  · have hmem' : ∀ x, x ∈ utail ↔ (x : ℕ) < m ∧ m + 1 ≤ (σ x : ℕ) := fun x ↦ by
      have hx_all : x ∈ st.upper ↔ x = σ⁻¹ i ∨ x ∈ utail := by rw [hut, List.mem_cons]
      constructor
      · intro hx
        have hx_up := (hmemU x).mp (hx_all.mpr (Or.inr hx))
        refine ⟨hx_up.1, lt_of_le_of_ne hx_up.2 fun heq ↦ hut_not ?_⟩
        have hxe : x = σ⁻¹ i := (σ.eq_symm_apply).mpr (Fin.ext (heq.symm.trans hi.symm))
        rwa [← hxe]
      · intro ⟨hx1, hx2⟩
        have hx_up := (hmemU x).mpr ⟨hx1, le_of_lt hx2⟩
        rcases hx_all.mp hx_up with rfl | hx
        · simp [hi] at hx2
        · exact hx
    rw [stepPermState_levelCdrise, hut, List.tail_cons]; dsimp only
    rw [← filter_lt_length_eq_upperCrossingsAt hi hut_nodup hmem']
    refine pairwise_lt_insertIdx (fun x ↦ σ x) hut_sorted i fun y hy heq ↦ ?_
    have hmy : (y : ℕ) < m := (hmem' y).mp hy |>.1
    have : y = i := σ.injective heq
    omega

private lemma permMatchesState_step_cdfall {n m : ℕ} {σ : Perm (Fin n)}
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n)
    (hnv : ¬ σ.IsCycleValleyAt i) (hnp : ¬ σ.IsCyclePeakAt i) (hf : σ.IsCycleDoubleFallAt i)
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) :
    PermMatchesState σ (m + 1)
      (stepPermState i
        (.levelCdfall (permHeight σ i)
          ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cdfall hf⟩)
        st) := by
  have hmemL := mem_lower_of_next?_iff hs.valid hs.next?_iff
  have hget := pairwise_gt_getD_eq hs.valid.lower_sorted (d := i)
    ((hmemL (σ i)).mpr ⟨hi ▸ Fin.lt_def.mp hf.1, by simp [hi]⟩)
  have hy0 : st.lower.getD (σ.lowerCrossingsAt i) i = σ i := by
    rw [← filter_gt_length_eq_lowerCrossingsAt hi hs.valid.lower_nodup hmemL]
    exact hget.2
  have hvalid₁ : (stepPermState i (.levelCdfall (permHeight σ i)
      ⟨σ.lowerCrossingsAt i, lowerCrossingsAt_lt_of_cdfall hf⟩) st).IsValid
      (m + 1) (permHeight σ (m + 1)) :=
    isValid_stepPermState_of_eq hi hm (nextHeight_level_of_neither hnv hnp) _ hs.valid
  refine ⟨hvalid₁, ?_, ?_⟩
  · intro x y
    rw [stepPermState_levelCdfall, hy0]
    exact next?_iff_step_update_lower hi hf.1 hf.2 hs.next?_iff x y
  · rw [stepPermState_levelCdfall]; exact hs.upper_sorted

private lemma permMatchesState_step_fix {n m : ℕ} {σ : Perm (Fin n)}
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n)
    (hnv : ¬ σ.IsCycleValleyAt i) (hnp : ¬ σ.IsCyclePeakAt i) (hfix : σ i = i)
    {st : PermPrefixState n} (hs : PermMatchesState σ m st) :
    PermMatchesState σ (m + 1) (stepPermState i (.levelFix (permHeight σ i)) st) := by
  have hvalid₁ : (stepPermState i (.levelFix (permHeight σ i)) st).IsValid
      (m + 1) (permHeight σ (m + 1)) :=
    isValid_stepPermState_of_eq hi hm (nextHeight_level_of_neither hnv hnp) _ hs.valid
  refine ⟨hvalid₁, ?_, ?_⟩
  · rw [stepPermState_levelFix]
    exact next?_iff_step_fix hi hfix hs.next?_iff
  · rw [stepPermState_levelFix]; exact hs.upper_sorted

private lemma permMatchesState_run_historyOfPermAux {n : ℕ} (σ : Perm (Fin n)) :
    ∀ (p m : ℕ) (hmp : m + p = n) (st : PermPrefixState n),
      PermMatchesState σ m st →
      PermMatchesState σ n (runHistoryAux n hmp (historyOfPermAux σ p m hmp) st)
  | 0, m, hmp, st, hs => by
    obtain rfl : m = n := by omega
    rw [historyOfPermAux_zero, runHistoryAux_castStart]
    exact hs
  | p + 1, m, hmp, st, hs => by
    rw [historyOfPermAux_succ]
    let i : Fin n := ⟨m, by omega⟩
    let tail := historyOfPermAux σ p (m + 1) ((Nat.add_right_comm m 1 p).symm ▸ hmp)
    by_cases hv : σ.IsCycleValleyAt i
    · rw [stepHistoryOfPerm_cval hv, runHistoryAux_cons]
      exact permMatchesState_run_historyOfPermAux σ p (m + 1) (by omega) _
        (permMatchesState_step_cval i rfl (by omega) hv hs)
    · by_cases hp : σ.IsCyclePeakAt i
      · rw [stepHistoryOfPerm_cpeak hp, runHistoryAux_cons]
        exact permMatchesState_run_historyOfPermAux σ p (m + 1) (by omega) _
          (permMatchesState_step_cpeak i rfl (by omega) hv hp hs)
      · by_cases hr : σ.IsCycleDoubleRiseAt i
        · rw [stepHistoryOfPerm_cdrise hr, runHistoryAux_cons]
          exact permMatchesState_run_historyOfPermAux σ p (m + 1) (by omega) _
            (permMatchesState_step_cdrise i rfl (by omega) hv hp hr hs)
        · by_cases hf : σ.IsCycleDoubleFallAt i
          · rw [stepHistoryOfPerm_cdfall hf, runHistoryAux_cons]
            exact permMatchesState_run_historyOfPermAux σ p (m + 1) (by omega) _
              (permMatchesState_step_cdfall i rfl (by omega) hv hp hf hs)
          · have hfix : σ i = i := by
              rcases lt_trichotomy i (σ i) with hlt | heq | hgt
              · rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
                · exact absurd ⟨h1, hlt⟩ hv
                · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
                · exact absurd ⟨h3, hlt⟩ hr
              · exact heq.symm
              · rcases lt_trichotomy (σ⁻¹ i) i with h1 | h2 | h3
                · exact absurd ⟨h1, hgt⟩ hp
                · exact absurd ((σ.inv_eq_iff_eq).mp h2) hgt.ne'
                · exact absurd ⟨hgt, h3⟩ hf
            rw [stepHistoryOfPerm_fix hfix, runHistoryAux_cons]
            exact permMatchesState_run_historyOfPermAux σ p (m + 1) (by omega) _
              (permMatchesState_step_fix i rfl (by omega) hv hp hfix hs)

theorem permOfHistory_historyOfPerm {n : ℕ} (σ : Perm (Fin n)) :
    permOfHistory (historyOfPerm σ) = σ := by
  have hm := permMatchesState_run_historyOfPermAux σ n 0 (zero_add n)
    (PermPrefixState.empty n) (permMatchesState_empty σ)
  have heq_run :
      runHistoryAux n (zero_add n) (historyOfPermAux σ n 0 (zero_add n))
        (PermPrefixState.empty n) =
      runHistory (historyOfPerm σ) := by
    rw [runHistory_def, historyOfPerm_def, runHistoryAux_castStart]
  rw [heq_run] at hm
  ext x
  have h1 := (runHistory (historyOfPerm σ)).toPerm_spec (isValid_runHistory (historyOfPerm σ)) x
  have h2 := (hm.next?_iff x (σ x)).mpr ⟨x.isLt, (σ x).isLt, rfl⟩
  rw [h1, Option.some.injEq] at h2
  change (permOfHistory (historyOfPerm σ) x : ℕ) = (σ x : ℕ)
  exact congrArg Fin.val h2

end LeftInverse

section RightInverse

attribute [local instance] instDecidablePredIsCyclePeakAt instDecidablePredIsCycleValleyAt
  instDecidablePredIsCycleDoubleRiseAt instDecidablePredIsCycleDoubleFallAt

private structure RunHistorySpec {n : ℕ} (σ : Perm (Fin n)) (m h : ℕ)
    (st : PermPrefixState n) : Prop where
  valid : st.IsValid m h
  next?_eq : ∀ x y : Fin n, st.next? x = some y → σ x = y
  upper_ge : ∀ x ∈ st.upper, m ≤ (σ x : ℕ)
  upper_sorted : st.upper.Pairwise (fun x₁ x₂ ↦ σ x₁ < σ x₂)
  lower_ge : ∀ y ∈ st.lower, m ≤ (σ⁻¹ y : ℕ)

private lemma runHistorySpec_aux {n : ℕ} :
    ∀ {p m h : ℕ} (hmp : m + p = n) (ω : MotzkinHistoryPath p h 0)
      {st : PermPrefixState n} (hv : st.IsValid m h),
      RunHistorySpec ((runHistoryAux n hmp ω st).toPerm (isValid_runHistoryAux hmp ω hv)) m h st
  | 0, m, h, hmp, ω, st, hv => by
    cases ω
    obtain rfl : m = n := by omega
    refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have hspec := st.toPerm_spec hv x
      simp only [runHistoryAux_nil] at *
      rw [hspec] at hxy
      exact Option.some.inj hxy
    · intro x hx
      have hnil : st.upper = [] := List.eq_nil_of_length_eq_zero hv.upper_len
      simp [hnil] at hx
    · have hnil : st.upper = [] := List.eq_nil_of_length_eq_zero hv.upper_len
      simp [hnil]
    · intro y hy
      have hnil : st.lower = [] := List.eq_nil_of_length_eq_zero hv.lower_len
      simp [hnil] at hy
  | p + 1, m, h, hmp, .cons s hs lbl tail, st, hv => by
    let i : Fin n := ⟨m, by omega⟩
    let st₁ := stepPermState i lbl st
    have hv₁ : st₁.IsValid (m + 1) _ := isValid_stepPermState hs lbl hv (by omega)
    have ih := runHistorySpec_aux (p := p) (m := m + 1) (by omega) tail hv₁
    have hperm_eq :
        (runHistoryAux n hmp (.cons s hs lbl tail) st).toPerm
          (isValid_runHistoryAux hmp (.cons s hs lbl tail) hv) =
        (runHistoryAux n (p := p) (m := m + 1) (by omega) tail st₁).toPerm
          (isValid_runHistoryAux (p := p) (m := m + 1) (by omega) tail hv₁) := by
      ext x
      have h1 := (runHistoryAux n hmp (.cons s hs lbl tail) st).toPerm_spec
        (isValid_runHistoryAux hmp (.cons s hs lbl tail) hv) x
      have h2 := (runHistoryAux n (p := p) (m := m + 1) (by omega) tail st₁).toPerm_spec
        (isValid_runHistoryAux (p := p) (m := m + 1) (by omega) tail hv₁) x
      simp only [runHistoryAux_cons] at h1
      rw [h1] at h2
      exact congrArg Fin.val (Option.some.inj h2)
    rw [← hperm_eq] at ih
    refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have hprop := hv.next?_some_prop hxy
      have hne_i : x ≠ i := fun heq ↦ (congrArg Fin.val heq ▸ hprop.1).ne rfl
      have hnot_up : x ∉ st.upper := hprop.2.1
      have hne_head : x ≠ st.upper.headD i := fun heq ↦ by
        cases hu : st.upper with
        | nil => rw [hu, List.headD_nil] at heq; exact hne_i heq
        | cons a t =>
          rw [hu, List.headD_cons] at heq
          exact hnot_up (hu ▸ heq ▸ List.mem_cons_self)
      have hst₁ : st₁.next? x = some y := by
        dsimp only [st₁]
        cases lbl with
        | up _ _ => rw [stepPermState_up]; exact hxy
        | down _ _ =>
          rw [stepPermState_down]; dsimp only; simp only [hne_head, ↓reduceIte, hne_i]; exact hxy
        | levelFix _ =>
          rw [stepPermState_levelFix]; dsimp only; simp only [hne_i, ↓reduceIte]; exact hxy
        | levelCdrise _ _ =>
          rw [stepPermState_levelCdrise]; dsimp only; simp only [hne_head, ↓reduceIte]; exact hxy
        | levelCdfall _ _ =>
          rw [stepPermState_levelCdfall]; dsimp only; simp only [hne_i, ↓reduceIte]; exact hxy
      exact ih.next?_eq x y hst₁
    · intro x hx
      cases lbl with
      | up _ ℓ =>
        have hx₁ : x ∈ st₁.upper := by
          dsimp only [st₁]; rw [stepPermState_up]
          exact (list_sublist_insertIdx st.upper ℓ.1 i).subset hx
        exact Nat.le_of_succ_le (ih.upper_ge x hx₁)
      | down _ _ =>
        cases hu : st.upper with
        | nil => simp [hu] at hx
        | cons x0 utail =>
          rw [hu, List.mem_cons] at hx
          rcases hx with rfl | hxt
          · have hst₁ : st₁.next? x = some i := by
              dsimp only [st₁]; rw [stepPermState_down, hu, List.headD_cons]; simp
            have hσ : _ = i := ih.next?_eq x i hst₁
            rw [hσ]
          · have hx₁ : x ∈ st₁.upper := by
              dsimp only [st₁]; rw [stepPermState_down, hu]; simp [hxt]
            exact Nat.le_of_succ_le (ih.upper_ge x hx₁)
      | levelFix _ =>
        have hx₁ : x ∈ st₁.upper := by
          dsimp only [st₁]; rw [stepPermState_levelFix]; exact hx
        exact Nat.le_of_succ_le (ih.upper_ge x hx₁)
      | levelCdrise _ ℓ =>
        cases hu : st.upper with
        | nil => simp [hu] at hx
        | cons x0 utail =>
          rw [hu, List.mem_cons] at hx
          rcases hx with rfl | hxt
          · have hst₁ : st₁.next? x = some i := by
              dsimp only [st₁]; rw [stepPermState_levelCdrise, hu, List.headD_cons]; simp
            have hσ : _ = i := ih.next?_eq x i hst₁
            rw [hσ]
          · have hx₁ : x ∈ st₁.upper := by
              dsimp only [st₁]; rw [stepPermState_levelCdrise, hu, List.tail_cons]
              exact (list_sublist_insertIdx utail ℓ.1 i).subset hxt
            exact Nat.le_of_succ_le (ih.upper_ge x hx₁)
      | levelCdfall _ _ =>
        have hx₁ : x ∈ st₁.upper := by
          dsimp only [st₁]; rw [stepPermState_levelCdfall]; exact hx
        exact Nat.le_of_succ_le (ih.upper_ge x hx₁)
    · cases lbl with
      | up _ ℓ =>
        have hsub : st.upper.Sublist st₁.upper := by
          dsimp only [st₁]; rw [stepPermState_up]; exact list_sublist_insertIdx _ _ _
        exact ih.upper_sorted.sublist hsub
      | down _ _ =>
        cases hu : st.upper with
        | nil => simp
        | cons x0 utail =>
          rw [List.pairwise_cons]
          have hst₁ : st₁.next? x0 = some i := by
            dsimp only [st₁]; rw [stepPermState_down, hu, List.headD_cons]; simp
          have hσ0 : _ = i := ih.next?_eq x0 i hst₁
          have hut : utail = st₁.upper := by
            dsimp only [st₁]; rw [stepPermState_down, hu]; rfl
          refine ⟨fun x₂ hx₂ ↦ ?_, hut ▸ ih.upper_sorted⟩
          have hm1 : m + 1 ≤ (_ : ℕ) := ih.upper_ge x₂ (hut ▸ hx₂)
          exact Fin.lt_def.mpr (by rw [hσ0]; simpa [i] using hm1)
      | levelFix _ =>
        dsimp only [st₁] at ih; rw [stepPermState_levelFix] at ih; exact ih.upper_sorted
      | levelCdrise _ ℓ =>
        cases hu : st.upper with
        | nil => simp
        | cons x0 utail =>
          rw [List.pairwise_cons]
          have hst₁ : st₁.next? x0 = some i := by
            dsimp only [st₁]; rw [stepPermState_levelCdrise, hu, List.headD_cons]; simp
          have hσ0 : _ = i := ih.next?_eq x0 i hst₁
          have hsub : utail.Sublist st₁.upper := by
            dsimp only [st₁]; rw [stepPermState_levelCdrise, hu, List.tail_cons]
            exact list_sublist_insertIdx _ _ _
          refine ⟨fun x₂ hx₂ ↦ ?_, ih.upper_sorted.sublist hsub⟩
          have hm1 : m + 1 ≤ (_ : ℕ) := ih.upper_ge x₂ (hsub.subset hx₂)
          exact Fin.lt_def.mpr (by rw [hσ0]; simpa [i] using hm1)
      | levelCdfall _ _ =>
        dsimp only [st₁] at ih; rw [stepPermState_levelCdfall] at ih; exact ih.upper_sorted
    · intro y hy
      cases lbl with
      | up _ _ =>
        have hy₁ : y ∈ st₁.lower := by
          dsimp only [st₁]; rw [stepPermState_up]; exact List.mem_cons_of_mem i hy
        exact Nat.le_of_succ_le (ih.lower_ge y hy₁)
      | down _ ℓ =>
        have hℓ : ℓ.1 < st.lower.length := by rw [hv.lower_len]; exact ℓ.isLt
        have hperm := list_perm_getD_eraseIdx st.lower ℓ.1 i hℓ
        rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hyt
        · have hx0_mem : st.upper.headD i ∈ st.upper := by
            cases hu : st.upper with
            | nil =>
              have hlen := hv.upper_len
              have hpos := ℓ.pos
              rw [hu, List.length_nil] at hlen
              omega
            | cons a t => rw [List.headD_cons]; exact List.mem_cons_self
          have hne : i ≠ st.upper.headD i := fun heq ↦
            (hv.upper_lt _ hx0_mem).ne (congrArg Fin.val heq.symm)
          have hst₁ : st₁.next? i = some (st.lower.getD ℓ.1 i) := by
            dsimp only [st₁]; rw [stepPermState_down]; dsimp only
            simp only [hne, ↓reduceIte]
          have hσ := ih.next?_eq i _ hst₁
          rw [← hσ]; simp [i]
        · have hy₁ : y ∈ st₁.lower := by
            dsimp only [st₁]; rw [stepPermState_down]; exact hyt
          exact Nat.le_of_succ_le (ih.lower_ge y hy₁)
      | levelFix _ =>
        have hy₁ : y ∈ st₁.lower := by
          dsimp only [st₁]; rw [stepPermState_levelFix]; exact hy
        exact Nat.le_of_succ_le (ih.lower_ge y hy₁)
      | levelCdrise _ _ =>
        have hy₁ : y ∈ st₁.lower := by
          dsimp only [st₁]; rw [stepPermState_levelCdrise]; exact hy
        exact Nat.le_of_succ_le (ih.lower_ge y hy₁)
      | levelCdfall _ ℓ =>
        have hℓ : ℓ.1 < st.lower.length := by rw [hv.lower_len]; exact ℓ.isLt
        have hperm := list_perm_getD_eraseIdx st.lower ℓ.1 i hℓ
        rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hyt
        · have hst₁ : st₁.next? i = some (st.lower.getD ℓ.1 i) := by
            dsimp only [st₁]; rw [stepPermState_levelCdfall]; simp
          have hσ := ih.next?_eq i _ hst₁
          rw [← hσ]; simp [i]
        · have hy₁ : y ∈ st₁.lower := by
            dsimp only [st₁]; rw [stepPermState_levelCdfall]; exact List.mem_cons_of_mem i hyt
          exact Nat.le_of_succ_le (ih.lower_ge y hy₁)

private lemma RunHistorySpec.next?_iff {n m h : ℕ} {σ : Perm (Fin n)} {st : PermPrefixState n}
    (hs : RunHistorySpec σ m h st) (x y : Fin n) :
    st.next? x = some y ↔ (x : ℕ) < m ∧ (σ x : ℕ) < m ∧ y = σ x := by
  constructor
  · intro hxy
    have hp := hs.valid.next?_some_prop hxy
    have hσ := hs.next?_eq x y hxy
    exact ⟨hp.1, hσ ▸ hp.2.2.1, hσ.symm⟩
  · rintro ⟨hx1, hx2, rfl⟩
    have hnot : x ∉ st.upper := fun hx ↦ not_lt_of_ge (hs.upper_ge x hx) hx2
    have hsome := (hs.valid.next?_dom x).mpr ⟨hx1, hnot⟩
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hy', hs.next?_eq x y' hy']

private lemma motzkinHistoryPath_cons_heq {p j₁ j₂ k₁ k₂ l : ℕ}
    (hj : j₁ = j₂) (hk : k₁ = k₂)
    {s : MotzkinStep} (hs₁ : s.nextHeight? j₁ = some k₁) (hs₂ : s.nextHeight? j₂ = some k₂)
    {lbl₁ : MotzkinStepLabel s j₁} {lbl₂ : MotzkinStepLabel s j₂}
    (hlbl : HEq lbl₁ lbl₂)
    {t₁ : MotzkinHistoryPath p k₁ l} {t₂ : MotzkinHistoryPath p k₂ l}
    (ht : HEq t₁ t₂) :
    HEq (MotzkinHistoryPath.cons s hs₁ lbl₁ t₁) (MotzkinHistoryPath.cons s hs₂ lbl₂ t₂) := by
  subst hj; subst hk; subst hlbl; subst ht; rfl

private lemma stepLabel_up_heq {j₁ j₂ : ℕ} (hj : j₁ = j₂) {ℓ₁ : Fin (j₁ + 1)} {ℓ₂ : Fin (j₂ + 1)}
    (hℓ : ℓ₁.1 = ℓ₂.1) : HEq (MotzkinStepLabel.up j₁ ℓ₁) (MotzkinStepLabel.up j₂ ℓ₂) := by
  subst hj; exact heq_of_eq (congrArg (MotzkinStepLabel.up j₁) (Fin.ext hℓ))

private lemma stepLabel_down_heq {j₁ j₂ : ℕ} (hj : j₁ = j₂) {ℓ₁ : Fin j₁} {ℓ₂ : Fin j₂}
    (hℓ : ℓ₁.1 = ℓ₂.1) : HEq (MotzkinStepLabel.down j₁ ℓ₁) (MotzkinStepLabel.down j₂ ℓ₂) := by
  subst hj; exact heq_of_eq (congrArg (MotzkinStepLabel.down j₁) (Fin.ext hℓ))

private lemma stepLabel_cdrise_heq {j₁ j₂ : ℕ} (hj : j₁ = j₂) {ℓ₁ : Fin j₁} {ℓ₂ : Fin j₂}
    (hℓ : ℓ₁.1 = ℓ₂.1) :
    HEq (MotzkinStepLabel.levelCdrise j₁ ℓ₁) (MotzkinStepLabel.levelCdrise j₂ ℓ₂) := by
  subst hj; exact heq_of_eq (congrArg (MotzkinStepLabel.levelCdrise j₁) (Fin.ext hℓ))

private lemma stepLabel_cdfall_heq {j₁ j₂ : ℕ} (hj : j₁ = j₂) {ℓ₁ : Fin j₁} {ℓ₂ : Fin j₂}
    (hℓ : ℓ₁.1 = ℓ₂.1) :
    HEq (MotzkinStepLabel.levelCdfall j₁ ℓ₁) (MotzkinStepLabel.levelCdfall j₂ ℓ₂) := by
  subst hj; exact heq_of_eq (congrArg (MotzkinStepLabel.levelCdfall j₁) (Fin.ext hℓ))

private lemma stepLabel_levelFix_heq {j₁ j₂ : ℕ} (hj : j₁ = j₂) :
    HEq (MotzkinStepLabel.levelFix j₁) (MotzkinStepLabel.levelFix j₂) := by
  subst hj; rfl

private lemma historyOfPermAux_runHistoryAux_heq {n : ℕ} :
    ∀ {p m h : ℕ} (hmp : m + p = n) (ω : MotzkinHistoryPath p h 0)
      {st : PermPrefixState n} (hv : st.IsValid m h),
      HEq (historyOfPermAux ((runHistoryAux n hmp ω st).toPerm (isValid_runHistoryAux hmp ω hv))
          p m hmp) ω
  | 0, m, h, hmp, ω, _, _ => by
    cases ω
    rw [historyOfPermAux_zero]
    exact MotzkinHistoryPath.castStart_heq _ (.nil 0)
  | p + 1, m, h, hmp, .cons s hs lbl tail, st, hv => by
    let i : Fin n := ⟨m, by omega⟩
    let st₁ := stepPermState i lbl st
    have hv₁ : st₁.IsValid (m + 1) _ := isValid_stepPermState hs lbl hv (by omega)
    let σ := (runHistoryAux n hmp (.cons s hs lbl tail) st).toPerm
      (isValid_runHistoryAux hmp (.cons s hs lbl tail) hv)
    let σ₁ := (runHistoryAux n (p := p) (m := m + 1) (by omega) tail st₁).toPerm
      (isValid_runHistoryAux (p := p) (m := m + 1) (by omega) tail hv₁)
    have hσ_eq : σ = σ₁ := by
      ext x
      have h1 := (runHistoryAux n hmp (.cons s hs lbl tail) st).toPerm_spec
        (isValid_runHistoryAux hmp (.cons s hs lbl tail) hv) x
      have h2 := (runHistoryAux n (p := p) (m := m + 1) (by omega) tail st₁).toPerm_spec
        (isValid_runHistoryAux (p := p) (m := m + 1) (by omega) tail hv₁) x
      simp only [runHistoryAux_cons] at h1
      rw [h1] at h2
      exact congrArg Fin.val (Option.some.inj h2)
    have hspec := runHistorySpec_aux hmp (.cons s hs lbl tail) hv
    have hspec₁ := runHistorySpec_aux (p := p) (m := m + 1) (by omega) tail hv₁
    change RunHistorySpec σ m h st at hspec
    change RunHistorySpec σ₁ (m + 1) _ st₁ at hspec₁
    rw [← hσ_eq] at hspec₁
    have hnext := hspec.next?_iff
    have hnext₁ := hspec₁.next?_iff
    have hh : permHeight σ m = h := permHeight_eq_of_next?_iff hv hnext
    have hh₁ : permHeight σ (m + 1) = _ := permHeight_eq_of_next?_iff hv₁ hnext₁
    have hmemU := mem_upper_of_next?_iff hv hnext
    have hmemL := mem_lower_of_next?_iff hv hnext
    have ih : HEq (historyOfPermAux σ p (m + 1) ((Nat.add_right_comm m 1 p).symm ▸ hmp)) tail := by
      rw [hσ_eq]; exact historyOfPermAux_runHistoryAux_heq (by omega) tail hv₁
    rw [historyOfPermAux_succ]
    change HEq (stepHistoryOfPerm σ i
      (historyOfPermAux σ p (m + 1) ((Nat.add_right_comm m 1 p).symm ▸ hmp)))
      (MotzkinHistoryPath.cons s hs lbl tail)
    cases lbl with
    | up _ ℓ =>
      obtain rfl : h + 1 = _ := Option.some.inj hs
      have hlen : ℓ.1 ≤ st.upper.length := by rw [hv.upper_len]; exact Nat.le_of_lt_succ ℓ.isLt
      have hiU₁ : i ∈ st₁.upper := by
        dsimp only [st₁]; rw [stepPermState_up, List.mem_insertIdx hlen]; exact Or.inl rfl
      have hiL₁ : i ∈ st₁.lower := by
        dsimp only [st₁]; rw [stepPermState_up]; exact List.mem_cons_self
      have hgt_i : i < σ i := Fin.lt_def.mpr (by simpa [i] using hspec₁.upper_ge i hiU₁)
      have hgt_inv : i < σ⁻¹ i := Fin.lt_def.mpr (by simpa [i] using hspec₁.lower_ge i hiL₁)
      have hcval : σ.IsCycleValleyAt i := ⟨hgt_inv, hgt_i⟩
      have hℓ_flt : ℓ.1 = (st.upper.filter fun x ↦ decide (σ x < σ i)).length :=
        pairwise_lt_filter_length_eq_of_insertIdx (fun x ↦ σ x) hlen
          (by have := hspec₁.upper_sorted; dsimp only [st₁] at this
              rw [stepPermState_up] at this; exact this)
      have hmem' : ∀ x, x ∈ st.upper ↔ (x : ℕ) < m ∧ m + 1 ≤ (σ x : ℕ) := fun x ↦ by
        rw [hmemU x]
        refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, lt_of_le_of_ne hx2 fun heq ↦ ?_⟩,
          fun ⟨hx1, hx2⟩ ↦ ⟨hx1, le_of_lt hx2⟩⟩
        have hxi : σ x = i := Fin.ext heq.symm
        have hxinv : σ⁻¹ i = x := (σ.symm_apply_eq).mpr hxi.symm
        have hlt : (i : ℕ) < (x : ℕ) := by simpa [hxinv] using Fin.lt_def.mp hgt_inv
        have hi_val : (i : ℕ) = m := rfl
        omega
      have hℓ_eq : σ.upperCrossingsAt i = ℓ.1 := by
        rw [hℓ_flt, filter_lt_length_eq_upperCrossingsAt rfl hv.upper_nodup hmem']
      rw [stepHistoryOfPerm_cval hcval]
      exact motzkinHistoryPath_cons_heq (by simpa [i] using hh) hh₁ _ _
        (stepLabel_up_heq (by simpa [i] using hh) hℓ_eq) ih
    | down _ ℓ =>
      cases h with
      | zero => simp at hs
      | succ h'' =>
        obtain rfl : h'' = _ := Option.some.inj hs
        obtain ⟨x0, utail, hut⟩ : ∃ x0 utail, st.upper = x0 :: utail := by
          cases hst_u : st.upper with
          | nil => have hl := hv.upper_len; simp [hst_u] at hl
          | cons a t => exact ⟨a, t, rfl⟩
        have hℓ_lt : ℓ.1 < st.lower.length := by rw [hv.lower_len]; exact ℓ.isLt
        have hx0_mem : x0 ∈ st.upper := by rw [hut]; exact List.mem_cons_self
        have hx0_ne : i ≠ x0 := fun heq ↦ (hv.upper_lt x0 hx0_mem).ne (congrArg Fin.val heq.symm)
        have hhead : st.upper.headD i = x0 := by rw [hut, List.headD_cons]
        have hst₁_x0 : st₁.next? x0 = some i := by
          dsimp only [st₁]; rw [stepPermState_down, hhead]; simp
        have hst₁_i : st₁.next? i = some (st.lower.getD ℓ.1 i) := by
          dsimp only [st₁]; rw [stepPermState_down, hhead]; simp [hx0_ne]
        have hσx0 : σ x0 = i := hspec₁.next?_eq x0 i hst₁_x0
        have hσi : σ i = st.lower.getD ℓ.1 i := hspec₁.next?_eq i _ hst₁_i
        have hinv_eq : σ⁻¹ i = x0 := (σ.symm_apply_eq).mpr hσx0.symm
        have hinv_lt : σ⁻¹ i < i := Fin.lt_def.mpr (by rw [hinv_eq]; exact hv.upper_lt x0 hx0_mem)
        have hy0_mem : st.lower.getD ℓ.1 i ∈ st.lower := list_getD_mem hℓ_lt
        have hlt_i : σ i < i := Fin.lt_def.mpr (by rw [hσi]; exact hv.lower_lt _ hy0_mem)
        have hcpeak : σ.IsCyclePeakAt i := ⟨hinv_lt, hlt_i⟩
        have hℓ_flt : ℓ.1 = (st.lower.filter fun y ↦ decide (σ i < y)).length := by
          rw [hσi]
          exact pairwise_gt_filter_length_eq_of_getD i hℓ_lt hv.lower_sorted
        have hℓ_eq : σ.lowerCrossingsAt i = ℓ.1 := by
          rw [hℓ_flt, filter_gt_length_eq_lowerCrossingsAt rfl hv.lower_nodup hmemL]
        rw [stepHistoryOfPerm_cpeak hcpeak]
        exact motzkinHistoryPath_cons_heq (by simpa [i] using hh) hh₁ _ _
          (stepLabel_down_heq (by simpa [i] using hh) hℓ_eq) ih
    | levelFix _ =>
      obtain rfl : h = _ := Option.some.inj hs
      have hst₁_i : st₁.next? i = some i := by
        dsimp only [st₁]; rw [stepPermState_levelFix]; simp
      have hfix : σ i = i := hspec₁.next?_eq i i hst₁_i
      rw [stepHistoryOfPerm_fix hfix]
      refine motzkinHistoryPath_cons_heq (by simpa [i] using hh) hh₁ _ _
        (stepLabel_levelFix_heq (by simpa [i] using hh)) ih
    | levelCdrise _ ℓ =>
      obtain rfl : h = _ := Option.some.inj hs
      obtain ⟨x0, utail, hut⟩ : ∃ x0 utail, st.upper = x0 :: utail := by
        cases hst_u : st.upper with
        | nil =>
          have hl := hv.upper_len
          rw [hst_u] at hl
          exact absurd hl (Nat.ne_of_lt ℓ.pos)
        | cons a t => exact ⟨a, t, rfl⟩
      have hut_len : utail.length = h - 1 := by
        have hl := hv.upper_len; rw [hut, List.length_cons] at hl; omega
      have hℓ_le : ℓ.1 ≤ utail.length := by rw [hut_len]; omega
      have hhead : st.upper.headD i = x0 := by rw [hut, List.headD_cons]
      have hst₁_x0 : st₁.next? x0 = some i := by
        dsimp only [st₁]; rw [stepPermState_levelCdrise, hhead]; simp
      have hσx0 : σ x0 = i := hspec₁.next?_eq x0 i hst₁_x0
      have hinv_eq : σ⁻¹ i = x0 := (σ.symm_apply_eq).mpr hσx0.symm
      have hx0_mem : x0 ∈ st.upper := by rw [hut]; exact List.mem_cons_self
      have hinv_lt : σ⁻¹ i < i := Fin.lt_def.mpr (by rw [hinv_eq]; exact hv.upper_lt x0 hx0_mem)
      have hiU₁ : i ∈ st₁.upper := by
        dsimp only [st₁]
        rw [stepPermState_levelCdrise, hut, List.tail_cons, List.mem_insertIdx hℓ_le]
        exact Or.inl rfl
      have hgt_i : i < σ i := Fin.lt_def.mpr (by simpa [i] using hspec₁.upper_ge i hiU₁)
      have hcdrise : σ.IsCycleDoubleRiseAt i := ⟨hinv_lt, hgt_i⟩
      have hut_nodup : utail.Nodup := (List.nodup_cons.mp (hut ▸ hv.upper_nodup)).2
      have hut_not : x0 ∉ utail := (List.nodup_cons.mp (hut ▸ hv.upper_nodup)).1
      have hℓ_flt : ℓ.1 = (utail.filter fun x ↦ decide (σ x < σ i)).length :=
        pairwise_lt_filter_length_eq_of_insertIdx (fun x ↦ σ x) hℓ_le
          (by have := hspec₁.upper_sorted; dsimp only [st₁] at this
              rw [stepPermState_levelCdrise, hut, List.tail_cons] at this; exact this)
      have hmem' : ∀ x, x ∈ utail ↔ (x : ℕ) < m ∧ m + 1 ≤ (σ x : ℕ) := fun x ↦ by
        have hx_all : x ∈ st.upper ↔ x = x0 ∨ x ∈ utail := by rw [hut, List.mem_cons]
        constructor
        · intro hx
          have hx_up := (hmemU x).mp (hx_all.mpr (Or.inr hx))
          refine ⟨hx_up.1, lt_of_le_of_ne hx_up.2 fun heq ↦ hut_not ?_⟩
          have hxi : σ x = i := Fin.ext (heq.symm.trans rfl)
          have hxe : x = x0 := σ.injective (hxi.trans hσx0.symm)
          rwa [← hxe]
        · intro ⟨hx1, hx2⟩
          have hx_up := (hmemU x).mpr ⟨hx1, le_of_lt hx2⟩
          rcases hx_all.mp hx_up with rfl | hx
          · simp [hσx0, i] at hx2
          · exact hx
      have hℓ_eq : σ.upperCrossingsAt i = ℓ.1 := by
        rw [hℓ_flt, filter_lt_length_eq_upperCrossingsAt rfl hut_nodup hmem']
      rw [stepHistoryOfPerm_cdrise hcdrise]
      exact motzkinHistoryPath_cons_heq (by simpa [i] using hh) hh₁ _ _
        (stepLabel_cdrise_heq (by simpa [i] using hh) hℓ_eq) ih
    | levelCdfall _ ℓ =>
      obtain rfl : h = _ := Option.some.inj hs
      have hℓ_lt : ℓ.1 < st.lower.length := by rw [hv.lower_len]; exact ℓ.isLt
      have hst₁_i : st₁.next? i = some (st.lower.getD ℓ.1 i) := by
        dsimp only [st₁]; rw [stepPermState_levelCdfall]; simp
      have hσi : σ i = st.lower.getD ℓ.1 i := hspec₁.next?_eq i _ hst₁_i
      have hy0_mem : st.lower.getD ℓ.1 i ∈ st.lower := list_getD_mem hℓ_lt
      have hlt_i : σ i < i := Fin.lt_def.mpr (by rw [hσi]; exact hv.lower_lt _ hy0_mem)
      have hiL₁ : i ∈ st₁.lower := by
        dsimp only [st₁]; rw [stepPermState_levelCdfall]; exact List.mem_cons_self
      have hgt_inv : i < σ⁻¹ i := Fin.lt_def.mpr (by simpa [i] using hspec₁.lower_ge i hiL₁)
      have hcdfall : σ.IsCycleDoubleFallAt i := ⟨hlt_i, hgt_inv⟩
      have hℓ_flt : ℓ.1 = (st.lower.filter fun y ↦ decide (σ i < y)).length := by
        rw [hσi]
        exact pairwise_gt_filter_length_eq_of_getD i hℓ_lt hv.lower_sorted
      have hℓ_eq : σ.lowerCrossingsAt i = ℓ.1 := by
        rw [hℓ_flt, filter_gt_length_eq_lowerCrossingsAt rfl hv.lower_nodup hmemL]
      rw [stepHistoryOfPerm_cdfall hcdfall]
      exact motzkinHistoryPath_cons_heq (by simpa [i] using hh) hh₁ _ _
        (stepLabel_cdfall_heq (by simpa [i] using hh) hℓ_eq) ih

theorem historyOfPerm_permOfHistory {n : ℕ} (ω : MotzkinHistoryPath n 0 0) :
    historyOfPerm (permOfHistory ω) = ω := by
  have ih := historyOfPermAux_runHistoryAux_heq (zero_add n) ω (PermPrefixState.isValid_empty n)
  have hcast := MotzkinHistoryPath.castStart_heq (permHeight_zero (permOfHistory ω))
    (historyOfPermAux (permOfHistory ω) n 0 (zero_add n))
  rw [← historyOfPerm_def] at hcast
  change HEq (historyOfPermAux (permOfHistory ω) n 0 (zero_add n)) ω at ih
  exact eq_of_heq (hcast.trans ih)

end RightInverse

section BijectionAndWeights

/-- Exact bijection between permutations `Perm (Fin n)` and labeled Motzkin histories
`MotzkinHistoryPath n 0 0`. -/
noncomputable def permEquivMotzkinHistory (n : ℕ) :
    Perm (Fin n) ≃ MotzkinHistoryPath n 0 0 where
  toFun := historyOfPerm
  invFun := permOfHistory
  left_inv := permOfHistory_historyOfPerm
  right_inv := historyOfPerm_permOfHistory

@[simp] theorem permEquivMotzkinHistory_apply {n : ℕ} (σ : Perm (Fin n)) :
    permEquivMotzkinHistory n σ = historyOfPerm σ := rfl

@[simp] theorem permEquivMotzkinHistory_symm_apply {n : ℕ} (ω : MotzkinHistoryPath n 0 0) :
    (permEquivMotzkinHistory n).symm ω = permOfHistory ω := rfl

theorem isDPerm_permOfHistory_iff {n : ℕ} (ω : MotzkinHistoryPath (2 * n) 0 0) :
    IsDPerm (permOfHistory ω) ↔ ω.IsDPerm true := by
  have h := isDPerm_historyOfPerm_iff (permOfHistory ω)
  rw [historyOfPerm_permOfHistory] at h
  exact h.symm

/-- Exact bijection between D-permutations on `Fin (2 * n)` and D-permutation-admissible
Motzkin histories `{ω : MotzkinHistoryPath (2 * n) 0 0 // ω.IsDPerm true}`. -/
noncomputable def dpermEquivMotzkinHistory (n : ℕ) :
    {σ : Perm (Fin (2 * n)) // IsDPerm σ} ≃
      {ω : MotzkinHistoryPath (2 * n) 0 0 // ω.IsDPerm true} where
  toFun σ := ⟨historyOfPerm σ.1, (isDPerm_historyOfPerm_iff σ.1).mpr σ.2⟩
  invFun ω := ⟨permOfHistory ω.1, (isDPerm_permOfHistory_iff ω.1).mpr ω.2⟩
  left_inv σ := Subtype.ext (permOfHistory_historyOfPerm σ.1)
  right_inv ω := Subtype.ext (historyOfPerm_permOfHistory ω.1)

theorem weight_permOfHistory {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e : ℕ → A) (ω : MotzkinHistoryPath n 0 0) :
    (∏ i ∈ (permOfHistory ω).cycleValleySet,
        a ((permOfHistory ω).upperCrossingsAt i) ((permOfHistory ω).upperNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cyclePeakSet,
        b ((permOfHistory ω).lowerCrossingsAt i) ((permOfHistory ω).lowerNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cycleDoubleFallSet,
        c ((permOfHistory ω).lowerCrossingsAt i) ((permOfHistory ω).lowerNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cycleDoubleRiseSet,
        d ((permOfHistory ω).upperCrossingsAt i) ((permOfHistory ω).upperNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).fixedPointFinset,
        e ((permOfHistory ω).pseudoNestingsAt i)) =
      ω.weight a b c d e := by
  have hw := weight_historyOfPerm a b c d e (permOfHistory ω)
  rw [historyOfPerm_permOfHistory] at hw
  exact hw.symm

theorem dpermWeight_permOfHistory {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (ω : MotzkinHistoryPath (2 * n) 0 0) :
    (∏ i ∈ (permOfHistory ω).cycleValleySet,
        a ((permOfHistory ω).upperCrossingsAt i) ((permOfHistory ω).upperNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cyclePeakSet,
        b ((permOfHistory ω).lowerCrossingsAt i) ((permOfHistory ω).lowerNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cycleDoubleFallSet,
        c ((permOfHistory ω).lowerCrossingsAt i) ((permOfHistory ω).lowerNestingsAt i)) *
      (∏ i ∈ (permOfHistory ω).cycleDoubleRiseSet,
        d ((permOfHistory ω).upperCrossingsAt i) ((permOfHistory ω).upperNestingsAt i)) *
      (∏ i ∈ evenfixSet (permOfHistory ω), e ((permOfHistory ω).pseudoNestingsAt i)) *
      (∏ i ∈ oddfixSet (permOfHistory ω), f ((permOfHistory ω).pseudoNestingsAt i)) =
      ω.dpermWeight a b c d e f true := by
  have hw := dpermWeight_historyOfPerm a b c d e f (permOfHistory ω)
  rw [historyOfPerm_permOfHistory] at hw
  exact hw.symm

end BijectionAndWeights

end Papers.arxiv_2306_11500
