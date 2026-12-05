module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.TripathBase
import Papers.arxiv_2309_12059.TripathRefresh
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Tripath block-slot indexing and fact classification

This module provides canonical block-slot indexing (`slotKey`) and block-membership classification
lemmas for tripaths, used by both the fork-tripath (`Section 9`) and triangle-tripath (`Section 10`)
gadget constructions.

## Main definitions

* `slotKey`: canonical key of block slot `(branch, index)` in a tripath `T`.

## Main results

* `slotKey_inj`: distinct block slots in a tripath have distinct primary keys.
* `classify_tripath_fact`: exact case split on membership in `T.toDatabase`.
* `mem_stem_block_of_keyEq`, `mem_left_block_of_keyEq`, `mem_right_block_of_keyEq`: every fact in
  `T.toDatabase` sharing a slot's primary key is one of that slot's two facts.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Tripath block-slot indexing and structural lemmas -/

/-- Canonical key of block slot `(branch, index)` in a tripath `T`:
`(0, i)` for stem, `(1, i)` for left branch, `(2, i)` for right branch. -/
@[expose] def slotKey {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : Fin 3 × ℕ → Option (Fin S.keyArity → α)
  | (⟨0, _⟩, i) => (T.stem[i]?).map fun p => bkey S p.1
  | (⟨1, _⟩, i) => (T.leftBranch[i]?).map fun p => bkey S p.2
  | (⟨2, _⟩, i) => (T.rightBranch[i]?).map fun p => bkey S p.2

/-- Distinct block slots in a tripath have distinct primary keys. -/
theorem slotKey_inj {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {s₁ s₂ : Fin 3 × ℕ} {k : Fin S.keyArity → α}
    (h1 : slotKey T s₁ = some k) (h2 : slotKey T s₂ = some k) : s₁ = s₂ := by
  have hnd := T.keys_nodup
  rw [List.nodup_append, List.nodup_append] at hnd
  rcases s₁ with ⟨⟨b₁, hb1⟩, i₁⟩
  rcases s₂ with ⟨⟨b₂, hb2⟩, i₂⟩
  have hSL : ∀ i (hi : i < T.stem.length) j (hj : j < T.leftBranch.length),
      bkey S (T.stem[i]).1 ≠ bkey S (T.leftBranch[j]).2 := fun i hi j hj =>
    hnd.1.2.2 _ (List.mem_map.mpr ⟨T.stem[i], List.getElem_mem _, rfl⟩)
      _ (List.mem_map.mpr ⟨T.leftBranch[j], List.getElem_mem _, rfl⟩)
  have hSR : ∀ i (hi : i < T.stem.length) j (hj : j < T.rightBranch.length),
      bkey S (T.stem[i]).1 ≠ bkey S (T.rightBranch[j]).2 := fun i hi j hj =>
    hnd.2.2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨T.stem[i], List.getElem_mem _, rfl⟩))
      _ (List.mem_map.mpr ⟨T.rightBranch[j], List.getElem_mem _, rfl⟩)
  have hLR : ∀ i (hi : i < T.leftBranch.length) j (hj : j < T.rightBranch.length),
      bkey S (T.leftBranch[i]).2 ≠ bkey S (T.rightBranch[j]).2 := fun i hi j hj =>
    hnd.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨T.leftBranch[i], List.getElem_mem _,
      rfl⟩))
      _ (List.mem_map.mpr ⟨T.rightBranch[j], List.getElem_mem _, rfl⟩)
  interval_cases b₁ <;> interval_cases b₂ <;> simp only [slotKey, Option.map_eq_some_iff,
    List.getElem?_eq_some_iff] at h1 h2
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    have := (hnd.1.1.getElem_inj_iff (i := i₁) (j := i₂)
      (hi := by simp [hi1]) (hj := by simp [hi2])).mp (by simpa using heq.symm)
    simp [this]
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq.symm (hSL i₁ hi1 i₂ hi2)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq.symm (hSR i₁ hi1 i₂ hi2)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq (hSL i₂ hi2 i₁ hi1)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    have := (hnd.1.2.1.getElem_inj_iff (i := i₁) (j := i₂)
      (hi := by simp [hi1]) (hj := by simp [hi2])).mp (by simpa using heq.symm)
    simp [this]
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq.symm (hLR i₁ hi1 i₂ hi2)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq (hSR i₂ hi2 i₁ hi1)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    exact absurd heq (hLR i₂ hi2 i₁ hi1)
  · rcases h1 with ⟨_, ⟨hi1, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨hi2, rfl⟩, heq⟩
    have := (hnd.2.1.getElem_inj_iff (i := i₁) (j := i₂)
      (hi := by simp [hi1]) (hj := by simp [hi2])).mp (by simpa using heq.symm)
    simp [this]

/-- Stem slot `(0, i)` has key `bkey S (T.stem[i]).1`. -/
theorem slotKey_stem {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) :
    slotKey T (0, i) = some (bkey S (T.stem[i]'hi).1) := by
  simp [slotKey, List.getElem?_eq_getElem hi]

/-- Left-branch slot `(1, i)` has key `bkey S (T.leftBranch[i]).2`. -/
theorem slotKey_left {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.leftBranch.length) :
    slotKey T (1, i) = some (bkey S (T.leftBranch[i]'hi).2) := by
  simp [slotKey, List.getElem?_eq_getElem hi]

/-- Right-branch slot `(2, i)` has key `bkey S (T.rightBranch[i]).2`. -/
theorem slotKey_right {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.rightBranch.length) :
    slotKey T (2, i) = some (bkey S (T.rightBranch[i]'hi).2) := by
  simp [slotKey, List.getElem?_eq_getElem hi]

/-- Under `TwoWayDet`, `(T.d, T.f)` never matches `q` because `T.f` and `T.e` have distinct keys. -/
theorem not_matchesPair_d_f {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) : ¬MatchesPair q T.d T.f := by
  intro hdf
  have hkeq : KeyEq S T.f T.e := (lemma_key_inclusion_consequence htwd T.center_de).1 hdf
  have h1 := slotKey_right T (i := 0) (by have := T.right_len; omega)
  have h2 := slotKey_stem T (i := T.stem.length - 1) (by have := T.stem_len; omega)
  have heq := slotKey_inj T (hkeq ▸ h1) h2
  simp at heq

/-- Distinctness of terminal facts, branch lengths, and distinguished constants of a nice
tripath. -/
theorem tripath_keys_distinct_of_nice {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (T : Tripath (α := α) q)
    {x y z c₀ c₁ c₂ : α}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) :
    2 ≤ T.leftBranch.length ∧ 2 ≤ T.rightBranch.length ∧
    T.u₀ ≠ T.u₁ ∧ T.u₀ ≠ T.u₂ ∧ T.u₁ ≠ T.u₂ ∧
    c₀ ≠ x ∧ c₀ ≠ y ∧ c₀ ≠ z ∧
    c₁ ≠ x ∧ c₁ ≠ y ∧ c₁ ≠ z ∧
    c₂ ≠ x ∧ c₂ ≠ y ∧ c₂ ≠ z ∧
    c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ := by
  have hL2 : 2 ≤ T.leftBranch.length := by
    by_contra hlt
    have hl1 : T.leftBranch.length = 1 := by have := T.left_len; omega
    have hdu1 : T.d = T.u₁ := by
      rw [T.d_eq_leftBranch_zero, T.u₁_eq_leftBranch_last]
      simp [hl1]
    exact hx1 (hdu1 ▸ hx_d)
  have hR2 : 2 ≤ T.rightBranch.length := by
    by_contra hlt
    have hr1 : T.rightBranch.length = 1 := by have := T.right_len; omega
    have hfu2 : T.f = T.u₂ := by
      rw [T.f_eq_rightBranch_zero, T.u₂_eq_rightBranch_last]
      simp [hr1]
    exact hz2 (hfu2 ▸ hz_f)
  have hu01 : T.u₀ ≠ T.u₁ := fun h => by
    have h1 := slotKey_stem T (i := 0) (by have := T.stem_len; omega)
    have h2 := slotKey_left T (i := T.leftBranch.length - 1) (by omega)
    have := slotKey_inj T (congrArg (bkey S) h ▸ h1) h2
    simp at this
  have hu02 : T.u₀ ≠ T.u₂ := fun h => by
    have h1 := slotKey_stem T (i := 0) (by have := T.stem_len; omega)
    have h2 := slotKey_right T (i := T.rightBranch.length - 1) (by omega)
    have := slotKey_inj T (congrArg (bkey S) h ▸ h1) h2
    simp at this
  have hu12 : T.u₁ ≠ T.u₂ := fun h => by
    have h1 := slotKey_left T (i := T.leftBranch.length - 1) (by omega)
    have h2 := slotKey_right T (i := T.rightBranch.length - 1) (by omega)
    have := slotKey_inj T (congrArg (bkey S) h ▸ h1) h2
    simp at this
  refine ⟨hL2, hR2, hu01, hu02, hu12,
    fun h => hx0 (h ▸ hc0), fun h => hy0 (h ▸ hc0), fun h => hz0 (h ▸ hc0),
    fun h => hx1 (h ▸ hc1), fun h => hy1 (h ▸ hc1), fun h => hz1 (h ▸ hc1),
    fun h => hx2 (h ▸ hc2), fun h => hy2 (h ▸ hc2), fun h => hz2 (h ▸ hc2),
    fun h => hc0_u T.u₁ T.u₁_mem_toDatabase hu01.symm (h ▸ hc1),
    fun h => hc0_u T.u₂ T.u₂_mem_toDatabase hu02.symm (h ▸ hc2),
    fun h => hc1_u T.u₂ T.u₂_mem_toDatabase hu12.symm (h ▸ hc2)⟩

/-- A fact in a non-terminal slot of `T` is distinct from `T.u₀`, `T.u₁`, and `T.u₂`. -/
theorem nonterminal_of_slot {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {s : Fin 3 × ℕ} {a : Fact α S.arity}
    (hs : slotKey T s = some (bkey S a))
    (hs0 : s ≠ (0, 0)) (hs1 : s ≠ (1, T.leftBranch.length - 1))
    (hs2 : s ≠ (2, T.rightBranch.length - 1)) :
    a ≠ T.u₀ ∧ a ≠ T.u₁ ∧ a ≠ T.u₂ := by
  refine ⟨fun h => hs0 (slotKey_inj T (h ▸ hs)
      (slotKey_stem T (i := 0) (by have := T.stem_len; omega))),
    fun h => hs1 (slotKey_inj T (h ▸ hs)
      (slotKey_left T (i := T.leftBranch.length - 1) (by have := T.left_len; omega))),
    fun h => hs2 (slotKey_inj T (h ▸ hs)
      (slotKey_right T (i := T.rightBranch.length - 1) (by have := T.right_len; omega)))⟩

/-- Every enforced pair in a tripath with branches of length at least 2 contains a non-terminal. -/
theorem enforcedPair_has_nonterminal {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (T : Tripath (α := α) q)
    (hL2 : 2 ≤ T.leftBranch.length) (hR2 : 2 ≤ T.rightBranch.length)
    {a b : Fact α S.arity} (hab : (a, b) ∈ T.enforcedPairs) :
    (a ≠ T.u₀ ∧ a ≠ T.u₁ ∧ a ≠ T.u₂) ∨ (b ≠ T.u₀ ∧ b ≠ T.u₁ ∧ b ≠ T.u₂) := by
  have hntS : ∀ i (hi : i < T.stem.length), 0 < i →
      (T.stem[i]).2 ≠ T.u₀ ∧ (T.stem[i]).2 ≠ T.u₁ ∧ (T.stem[i]).2 ≠ T.u₂ := fun i hi hp =>
    nonterminal_of_slot T ((T.stem_blocks i hi hp).1 ▸ slotKey_stem T hi)
      (by simp; omega) (by simp) (by simp)
  have hntL : ∀ i (hi : i + 1 < T.leftBranch.length),
      (T.leftBranch[i]'(by omega)).1 ≠ T.u₀ ∧ (T.leftBranch[i]'(by omega)).1 ≠ T.u₁ ∧
      (T.leftBranch[i]'(by omega)).1 ≠ T.u₂ := fun i hi =>
    nonterminal_of_slot T ((T.left_blocks i (by omega) hi).1.symm ▸ slotKey_left T (by omega))
      (by simp) (by simp; omega) (by simp)
  have hntR : ∀ i (hi : i + 1 < T.rightBranch.length),
      (T.rightBranch[i]'(by omega)).1 ≠ T.u₀ ∧ (T.rightBranch[i]'(by omega)).1 ≠ T.u₁ ∧
      (T.rightBranch[i]'(by omega)).1 ≠ T.u₂ := fun i hi =>
    nonterminal_of_slot T ((T.right_blocks i (by omega) hi).1.symm ▸ slotKey_right T (by omega))
      (by simp) (by simp) (by simp; omega)
  have hntE : T.e ≠ T.u₀ ∧ T.e ≠ T.u₁ ∧ T.e ≠ T.u₂ :=
    nonterminal_of_slot T (slotKey_stem T (i := T.stem.length - 1) (by have := T.stem_len; omega))
      (by have := T.stem_len; simp; omega) (by simp) (by simp)
  rcases T.mem_enforcedPairs_iff.mp hab with
    ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (hntS (i + 1) hi (by omega))
  · exact Or.inl (hntS (i + 1) hi (by omega))
  · exact Or.inl (hntL i hi)
  · exact Or.inr (hntL i hi)
  · exact Or.inl (hntR i hi)
  · exact Or.inr (hntR i hi)
  · exact Or.inr hntE
  · exact Or.inl hntE
  · exact Or.inl hntE
  · exact Or.inr hntE

/-! ### Tripath membership and block-slot classification -/

/-- The first fact of every stem pair belongs to `T.toDatabase`. -/
theorem stem_fst_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) :
    (T.stem[i]).1 ∈ T.toDatabase := by
  refine T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_iff.mpr ?_))
  cases i with
  | zero => exact Or.inl T.u₀_eq_stem_zero.symm
  | succ k => exact Or.inr ⟨k + 1, hi, by omega, Or.inl rfl⟩

/-- The second fact of every non-root stem pair belongs to `T.toDatabase`. -/
theorem stem_snd_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) (hpos : 0 < i) :
    (T.stem[i]).2 ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_iff.mpr (Or.inr ⟨i, hi, hpos, Or.inr rfl⟩)))

private theorem branchFacts_fst_mem {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) {i : ℕ} (hi : i + 1 < l.length) :
    (l[i]'(by omega)).1 ∈ Tripath.branchFacts l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    cases rest with
    | nil => simp at hi
    | cons q rest' =>
      cases i with
      | zero => simp
      | succ k =>
        simp only [Tripath.branchFacts_cons_cons, List.mem_cons]; right; right
        exact ih (by simp at hi ⊢; omega)

private theorem branchFacts_snd_mem {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) {i : ℕ} (hi : i < l.length) :
    (l[i]'hi).2 ∈ Tripath.branchFacts l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    cases rest with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    | cons q rest' =>
      cases i with
      | zero => simp
      | succ k =>
        simp only [Tripath.branchFacts_cons_cons, List.mem_cons]; right; right
        exact ih (by simp at hi ⊢; omega)

/-- The first fact of every non-terminal left-branch pair belongs to `T.toDatabase`. -/
theorem left_fst_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i + 1 < T.leftBranch.length) :
    (T.leftBranch[i]'(by omega)).1 ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inl (branchFacts_fst_mem T.leftBranch hi)))

/-- The second fact of every left-branch pair belongs to `T.toDatabase`. -/
theorem left_snd_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.leftBranch.length) :
    (T.leftBranch[i]'hi).2 ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inl (branchFacts_snd_mem T.leftBranch hi)))

/-- The first fact of every non-terminal right-branch pair belongs to `T.toDatabase`. -/
theorem right_fst_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i + 1 < T.rightBranch.length) :
    (T.rightBranch[i]'(by omega)).1 ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inr (branchFacts_fst_mem T.rightBranch hi)))

/-- The second fact of every right-branch pair belongs to `T.toDatabase`. -/
theorem right_snd_mem_toDatabase {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.rightBranch.length) :
    (T.rightBranch[i]'hi).2 ∈ T.toDatabase :=
  T.mem_toDatabase_iff.mpr (Or.inr (Or.inr (branchFacts_snd_mem T.rightBranch hi)))

/-- Exact slot-by-slot classification of any fact belonging to `T.toDatabase`. -/
theorem classify_tripath_fact {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {a : Fact α S.arity} (ha : a ∈ T.toDatabase) :
    a = T.u₀ ∨
    (∃ i, ∃ hi : i < T.stem.length, 0 < i ∧ (a = (T.stem[i]'hi).1 ∨ a = (T.stem[i]'hi).2)) ∨
    (∃ i, ∃ hi : i + 1 < T.leftBranch.length,
      a = (T.leftBranch[i]'(by omega)).1 ∨ a = (T.leftBranch[i]'(by omega)).2) ∨
    a = T.u₁ ∨
    (∃ i, ∃ hi : i + 1 < T.rightBranch.length,
      a = (T.rightBranch[i]'(by omega)).1 ∨ a = (T.rightBranch[i]'(by omega)).2) ∨
    a = T.u₂ := by
  rcases T.mem_toDatabase_iff.mp ha with hs | hL | hR
  · cases hst : T.stem with
    | nil => have := T.stem_len; simp [hst] at this
    | cons hd tl =>
      rw [T.stemFacts_eq_of_cons hst] at hs
      simp only [List.mem_cons, List.mem_flatMap] at hs
      rcases hs with rfl | ⟨p, hp, hpe⟩
      · left; rw [T.u₀_eq_stem_zero]; simp [hst]
      · right; left; rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
        refine ⟨k + 1, by simp; omega, by omega, ?_⟩
        simp only [List.not_mem_nil, or_false] at hpe; simpa [hst] using hpe
  · rcases branchFacts_mem_idx T.leftBranch hL with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · by_cases hlt : i + 1 < T.leftBranch.length
      · exact Or.inr (Or.inr (Or.inl ⟨i, hlt, Or.inr rfl⟩))
      · have heq : i = T.leftBranch.length - 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [T.u₁_eq_leftBranch_last]; simp [heq]))))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl rfl⟩))
  · rcases branchFacts_mem_idx T.rightBranch hR with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · by_cases hlt : i + 1 < T.rightBranch.length
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hlt, Or.inr rfl⟩))))
      · have heq : i = T.rightBranch.length - 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by rw [T.u₂_eq_rightBranch_last]; simp [heq])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl rfl⟩))))

/-- Every fact in `T.toDatabase` with the primary key of stem slot `i > 0` is one of that slot's
two facts. -/
theorem mem_stem_block_of_keyEq {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i < T.stem.length) (hpos : 0 < i)
    {b : Fact α S.arity} (hb : b ∈ T.toDatabase) (hkeq : KeyEq S b (T.stem[i]'hi).1) :
    b = (T.stem[i]'hi).1 ∨ b = (T.stem[i]'hi).2 := by
  have hs := slotKey_stem T hi
  have hS0 : 0 < T.stem.length := by have := T.stem_len; omega
  rcases classify_tripath_fact T hb with
    rfl | ⟨j, hj, hpj, hbj⟩ | ⟨j, hj, hbj⟩ | rfl | ⟨j, hj, hbj⟩ | rfl
  · exfalso; have := slotKey_inj T (hkeq ▸ slotKey_stem T hS0) hs; simp at this; omega
  · have hkj : slotKey T (0, j) = some (bkey S (T.stem[i]'hi).1) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact slotKey_stem T hj
      · exact (T.stem_blocks j hj hpj).1 ▸ slotKey_stem T hj
    have hij := slotKey_inj T hkj hs; simp only [Prod.mk.injEq] at hij
    rcases hij with ⟨-, rfl⟩; exact hbj
  · exfalso; have hkj : slotKey T (1, j) = some (bkey S (T.stem[i]'hi).1) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.left_blocks j (by omega) hj).1.symm ▸ slotKey_left T (by omega)
      · exact slotKey_left T (by omega)
    have := slotKey_inj T hkj hs; simp at this
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_left T (i := T.leftBranch.length - 1) (by have := T.left_len; omega)) hs
    simp at this
  · exfalso; have hkj : slotKey T (2, j) = some (bkey S (T.stem[i]'hi).1) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.right_blocks j (by omega) hj).1.symm ▸ slotKey_right T (by omega)
      · exact slotKey_right T (by omega)
    have := slotKey_inj T hkj hs; simp at this
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_right T (i := T.rightBranch.length - 1) (by have := T.right_len; omega)) hs
    simp at this

/-- Every fact in `T.toDatabase` with the primary key of non-terminal left-branch slot `i` is one
of that slot's two facts. -/
theorem mem_left_block_of_keyEq {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i + 1 < T.leftBranch.length)
    {b : Fact α S.arity} (hb : b ∈ T.toDatabase)
    (hkeq : KeyEq S b (T.leftBranch[i]'(by omega)).2) :
    b = (T.leftBranch[i]'(by omega)).1 ∨ b = (T.leftBranch[i]'(by omega)).2 := by
  have hs := slotKey_left T (by omega : i < T.leftBranch.length)
  have hS0 : 0 < T.stem.length := by have := T.stem_len; omega
  rcases classify_tripath_fact T hb with
    rfl | ⟨j, hj, hpj, hbj⟩ | ⟨j, hj, hbj⟩ | rfl | ⟨j, hj, hbj⟩ | rfl
  · exfalso; have := slotKey_inj T (hkeq ▸ slotKey_stem T hS0) hs; simp at this
  · exfalso; have hkj : slotKey T (0, j) = some (bkey S (T.leftBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact slotKey_stem T hj
      · exact (T.stem_blocks j hj hpj).1 ▸ slotKey_stem T hj
    have := slotKey_inj T hkj hs; simp at this
  · have hkj : slotKey T (1, j) = some (bkey S (T.leftBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.left_blocks j (by omega) hj).1.symm ▸ slotKey_left T (by omega)
      · exact slotKey_left T (by omega)
    have hij := slotKey_inj T hkj hs; simp only [Prod.mk.injEq] at hij
    rcases hij with ⟨-, rfl⟩; exact hbj
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_left T (i := T.leftBranch.length - 1) (by have := T.left_len; omega)) hs
    simp at this; omega
  · exfalso; have hkj : slotKey T (2, j) = some (bkey S (T.leftBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.right_blocks j (by omega) hj).1.symm ▸ slotKey_right T (by omega)
      · exact slotKey_right T (by omega)
    have := slotKey_inj T hkj hs; simp at this
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_right T (i := T.rightBranch.length - 1) (by have := T.right_len; omega)) hs
    simp at this

/-- Every fact in `T.toDatabase` with the primary key of non-terminal right-branch slot `i` is one
of that slot's two facts. -/
theorem mem_right_block_of_keyEq {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {i : ℕ} (hi : i + 1 < T.rightBranch.length)
    {b : Fact α S.arity} (hb : b ∈ T.toDatabase)
    (hkeq : KeyEq S b (T.rightBranch[i]'(by omega)).2) :
    b = (T.rightBranch[i]'(by omega)).1 ∨ b = (T.rightBranch[i]'(by omega)).2 := by
  have hs := slotKey_right T (by omega : i < T.rightBranch.length)
  have hS0 : 0 < T.stem.length := by have := T.stem_len; omega
  rcases classify_tripath_fact T hb with
    rfl | ⟨j, hj, hpj, hbj⟩ | ⟨j, hj, hbj⟩ | rfl | ⟨j, hj, hbj⟩ | rfl
  · exfalso; have := slotKey_inj T (hkeq ▸ slotKey_stem T hS0) hs; simp at this
  · exfalso; have hkj : slotKey T (0, j) = some (bkey S (T.rightBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact slotKey_stem T hj
      · exact (T.stem_blocks j hj hpj).1 ▸ slotKey_stem T hj
    have := slotKey_inj T hkj hs; simp at this
  · exfalso; have hkj : slotKey T (1, j) = some (bkey S (T.rightBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.left_blocks j (by omega) hj).1.symm ▸ slotKey_left T (by omega)
      · exact slotKey_left T (by omega)
    have := slotKey_inj T hkj hs; simp at this
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_left T (i := T.leftBranch.length - 1) (by have := T.left_len; omega)) hs
    simp at this
  · have hkj : slotKey T (2, j) = some (bkey S (T.rightBranch[i]'(by omega)).2) := by
      rw [← hkeq]
      rcases hbj with rfl | rfl
      · exact (T.right_blocks j (by omega) hj).1.symm ▸ slotKey_right T (by omega)
      · exact slotKey_right T (by omega)
    have hij := slotKey_inj T hkj hs; simp only [Prod.mk.injEq] at hij
    rcases hij with ⟨-, rfl⟩; exact hbj
  · exfalso; have := slotKey_inj T
      (hkeq ▸ slotKey_right T (i := T.rightBranch.length - 1) (by have := T.right_len; omega)) hs
    simp at this; omega

end Papers.arxiv_2309_12059
