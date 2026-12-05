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

public import Papers.arxiv_2309_12059.TripathBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Terminal-edge refreshment and branch truncation for tripaths

This module provides structural operations on `Tripath` instances used to establish Conditions 2, 3,
and 4 of `Proposition 7.2` (`prop-nice-tripath`, `main.tex:805-818`):

## Main results

* `refresh_root_unique`, `refresh_left_unique`: refresh a terminal edge of a tripath with fresh
  non-shared key variables while preserving `SolutionNice` and center type (fork vs. triangle).
* `exists_stem_truncated_at`, `exists_left_truncated_at`: truncate the stem or left branch at the
  extremal block violating a key predicate `P`, preserving `SolutionNice` and center type.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Helper lemmas for `TwoWayDet` key differences and `Tripath` fact lists -/

theorem exists_keyA_not_keyB {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    ∃ v : ℕ, v ∈ key S q.atomA ∧ v ∉ key S q.atomB := by
  by_contra h
  push Not at h
  exact htwd.1 h

theorem exists_keyB_not_keyA {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    ∃ v : ℕ, v ∈ key S q.atomB ∧ v ∉ key S q.atomA := by
  by_contra h
  push Not at h
  exact htwd.2.1 h

/-- If `a` and `b` match `q` (in either order) and `c ∈ key(b)`, then `c` occurs at some
position of `a` (by `TwoWayDet`). -/
theorem exists_pos_eq_of_matchesUnord_mem_key {α : Type*} [DecidableEq α]
    {S : Schema} {q : Query S} (htwd : TwoWayDet q) {a b : Fact α S.arity}
    (hab : MatchesUnord q a b) {c : α} (hc : c ∈ key S b) :
    ∃ j : Fin S.arity, a j = c := by
  rcases Finset.mem_image.mp hc with ⟨i, -, rfl⟩
  rcases hab with ⟨μ, hA, hB⟩ | ⟨μ, hA, hB⟩
  · have hv : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ vars q.atomA :=
      htwd.2.2.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hv with ⟨j, -, hj⟩
    refine ⟨j, ?_⟩
    calc
      a j = μ (q.atomA j) := (hA j).symm
      _ = μ (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
      _ = bkey S b i := hB _
  · have hv : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ vars q.atomB :=
      htwd.2.2.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rcases Finset.mem_image.mp hv with ⟨j, -, hj⟩
    refine ⟨j, ?_⟩
    calc
      a j = μ (q.atomB j) := (hB j).symm
      _ = μ (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
      _ = bkey S b i := hA _

private theorem branchFacts_map {α β : Type*} {S : Schema} (f : α → β)
    (l : List (Fact α S.arity × Fact α S.arity)) :
    Tripath.branchFacts (l.map fun p => (f ∘ p.1, f ∘ p.2)) =
      (Tripath.branchFacts l).map (fun x => f ∘ x) :=
  Tripath.branchFacts_map f l

theorem stemFacts_map {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Schema}
    {q : Query S} {T : Tripath (α := α) q} {T' : Tripath (α := β) q} (f : α → β)
    (hS : T'.stem = T.stem.map fun p => (f ∘ p.1, f ∘ p.2)) :
    T'.stemFacts = T.stemFacts.map (fun x => f ∘ x) := by
  cases hT : T.stem with
  | nil => have := T.stem_len; simp [hT] at this
  | cons hd tl =>
    have hT' : T'.stem = (f ∘ hd.1, f ∘ hd.2) :: tl.map (fun p => (f ∘ p.1, f ∘ p.2)) := by
      simp [hS, hT]
    rw [T.stemFacts_eq_of_cons hT, T'.stemFacts_eq_of_cons hT']
    simp only [List.map_cons, List.cons.injEq, true_and]
    clear hT hT'
    induction tl with
    | nil => rfl
    | cons p ps ih => simp [List.flatMap_cons, ih]

theorem bkey_mem_of_mem_branchFacts {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity))
    (hbl : ∀ i (hi : i < l.length), i + 1 < l.length → KeyEq S (l[i]).1 (l[i]).2)
    {x : Fact α S.arity} (hx : x ∈ Tripath.branchFacts l) :
    bkey S x ∈ l.map fun p => bkey S p.2 := by
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [Tripath.branchFacts_singleton, List.mem_singleton] at hx
      subst hx; simp
    | cons _ _ =>
      simp only [Tripath.branchFacts_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hr
      · exact List.mem_cons.mpr (Or.inl (hbl 0 (by simp) (by simp)))
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih (fun i hi hlt =>
          hbl (i + 1) (by simpa using hi) (by simpa using hlt)) hr))

theorem bkey_mem_of_mem_stemFacts {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (T : Tripath (α := α) q) {x : Fact α S.arity} (hx : x ∈ T.stemFacts) :
    bkey S x ∈ T.stem.map fun p => bkey S p.1 := by
  cases hs : T.stem with
  | nil => have := T.stem_len; simp [hs] at this
  | cons r rest =>
    rw [T.stemFacts_eq_of_cons hs] at hx
    simp only [List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨p, hp, hap⟩
    · simp
    · rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
      have hlt : idx + 1 < T.stem.length := by rw [hs]; simp; omega
      have hpeq : rest[idx] = T.stem[idx + 1]'hlt := by simp [hs]
      rw [hpeq] at hap
      simp only [List.not_mem_nil, or_false] at hap
      rcases hap with rfl | rfl
      · exact List.mem_map.mpr ⟨T.stem[idx + 1]'hlt, hs ▸ List.getElem_mem hlt, rfl⟩
      · rw [← (T.stem_blocks (idx + 1) hlt (by omega)).1]
        exact List.mem_map.mpr ⟨T.stem[idx + 1]'hlt, hs ▸ List.getElem_mem hlt, rfl⟩

theorem branchFacts_mem_idx {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) {x : Fact α S.arity}
    (hx : x ∈ Tripath.branchFacts l) :
    (∃ i, ∃ hi : i < l.length, x = (l[i]).2) ∨
    (∃ i, ∃ hi : i + 1 < l.length, x = (l[i]'(by omega)).1) := by
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [Tripath.branchFacts_singleton, List.mem_singleton] at hx
      exact Or.inl ⟨0, by simp, hx⟩
    | cons _ _ =>
      simp only [Tripath.branchFacts_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hr
      · exact Or.inr ⟨0, by simp, rfl⟩
      · exact Or.inl ⟨0, by simp, rfl⟩
      · rcases ih hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨i + 1, by simpa using hi, rfl⟩
        · exact Or.inr ⟨i + 1, by simpa using hi, rfl⟩

theorem branchFacts_take_subset {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) (k : ℕ) (hk : k ≤ l.length)
    {x : Fact α S.arity} (hx : x ∈ Tripath.branchFacts (l.take k)) :
    x ∈ Tripath.branchFacts l := by
  induction l generalizing k with
  | nil => simp at hx
  | cons hd tl ih =>
    cases k with
    | zero => simp at hx
    | succ k' =>
      cases k' with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero, Tripath.branchFacts_singleton,
          List.mem_singleton] at hx
        subst hx; exact Tripath.mem_branchFacts_snd (hd :: tl) 0 (by simp)
      | succ k'' =>
        cases tl with
        | nil => simp at hk
        | cons hd2 tl2 =>
          simp only [List.take_succ_cons, Tripath.branchFacts_cons_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | rfl | hr
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (ih (k'' + 1) (by simpa using hk)
              (by simpa [List.take_succ_cons] using hr)))

/-! ### Part 1: Refreshing terminal edges with unique key elements -/

/-- Refresh a single unordered `q`-edge `{u, v}` at its free endpoint `u`, replacing all variables
not in `v`'s key by fresh `Sum.inr` values so that `u'` acquires a fresh key element while `v'`
keeps `Sum.inl ∘ bkey(v)` and `v' ≠ Sum.inl ∘ w` for any `w` (all `inl`). -/
private theorem refresh_terminal_edge {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {u v : Fact α S.arity} (huv : MatchesUnord q u v) :
    ∃ (u' v' : Fact (α ⊕ ℕ) S.arity) (c₀ : ℕ) (h : α ⊕ ℕ → α),
      (∀ x, h (Sum.inl x) = x) ∧
      h ∘ u' = u ∧ h ∘ v' = v ∧
      MatchesUnord q u' v' ∧
      KeyEq S v' (Sum.inl ∘ v) ∧
      (∀ w : Fact α S.arity, v' ≠ Sum.inl ∘ w) ∧
      Sum.inr c₀ ∈ key S u' ∧
      (∀ x : α, Sum.inl x ∈ key S u' → x ∈ key S u) := by
  classical
  rcases huv with ⟨μ, hA, hB⟩ | ⟨μ, hA, hB⟩
  · obtain ⟨v₀, hv₀A, hv₀B⟩ := exists_keyA_not_keyB htwd
    let μ' : ℕ → α ⊕ ℕ := fun w => if w ∈ key S q.atomB then Sum.inl (μ w) else Sum.inr w
    let u' : Fact (α ⊕ ℕ) S.arity := μ' ∘ q.atomA
    let v' : Fact (α ⊕ ℕ) S.arity := μ' ∘ q.atomB
    let h : α ⊕ ℕ → α := Sum.elim id μ
    refine ⟨u', v', v₀, h, fun _ => rfl, ?_, ?_, Or.inl ⟨μ', fun _ => rfl, fun _ => rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · funext j; dsimp only [Function.comp_apply, u', μ', h]; split_ifs <;> exact hA j
    · funext j; dsimp only [Function.comp_apply, v', μ', h]; split_ifs <;> exact hB j
    · funext i
      have hi : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomB :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [bkey_apply, v', Function.comp_apply, μ', hi, ↓reduceIte]
      exact congrArg Sum.inl (hB _)
    · intro w heq
      have hv₀_vB : v₀ ∈ vars q.atomB := htwd.2.2.1 hv₀A
      rcases Finset.mem_image.mp hv₀_vB with ⟨j, -, hj⟩
      have h0 := congrFun heq j
      simp only [v', Function.comp_apply, μ', hj, hv₀B, ↓reduceIte] at h0
      cases h0
    · rcases Finset.mem_image.mp hv₀A with ⟨i, -, hi⟩
      change q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ = v₀ at hi
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp only [bkey_apply, u', Function.comp_apply, μ', hi, hv₀B, ↓reduceIte]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, hi⟩
      simp only [bkey_apply, u', Function.comp_apply, μ'] at hi
      split_ifs at hi
      have hxeq : μ (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = x :=
        Sum.inl.inj hi
      rw [← hxeq, hA _]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · obtain ⟨v₀, hv₀B, hv₀A⟩ := exists_keyB_not_keyA htwd
    let μ' : ℕ → α ⊕ ℕ := fun w => if w ∈ key S q.atomA then Sum.inl (μ w) else Sum.inr w
    let u' : Fact (α ⊕ ℕ) S.arity := μ' ∘ q.atomB
    let v' : Fact (α ⊕ ℕ) S.arity := μ' ∘ q.atomA
    let h : α ⊕ ℕ → α := Sum.elim id μ
    refine ⟨u', v', v₀, h, fun _ => rfl, ?_, ?_, Or.inr ⟨μ', fun _ => rfl, fun _ => rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · funext j; dsimp only [Function.comp_apply, u', μ', h]; split_ifs <;> exact hB j
    · funext j; dsimp only [Function.comp_apply, v', μ', h]; split_ifs <;> exact hA j
    · funext i
      have hi : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [bkey_apply, v', Function.comp_apply, μ', hi, ↓reduceIte]
      exact congrArg Sum.inl (hA _)
    · intro w heq
      have hv₀_vA : v₀ ∈ vars q.atomA := htwd.2.2.2 hv₀B
      rcases Finset.mem_image.mp hv₀_vA with ⟨j, -, hj⟩
      have h0 := congrFun heq j
      simp only [v', Function.comp_apply, μ', hj, hv₀A, ↓reduceIte] at h0
      cases h0
    · rcases Finset.mem_image.mp hv₀B with ⟨i, -, hi⟩
      change q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ = v₀ at hi
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp only [bkey_apply, u', Function.comp_apply, μ', hi, hv₀A, ↓reduceIte]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, hi⟩
      simp only [bkey_apply, u', Function.comp_apply, μ'] at hi
      split_ifs at hi
      have hxeq : μ (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = x :=
        Sum.inl.inj hi
      rw [← hxeq, hB _]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Refresh the root edge of a tripath `T` (with `2 ≤ T.stem.length`) so that `u₀'` has a unique
element `Sum.inr c₀` absent from the key of every other fact in `T'`, with a homomorphism
`h : α ⊕ ℕ → α` projecting `T'` back onto `T` (so `SolutionNice` is preserved). -/
theorem refresh_root_unique {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hlen2 : 2 ≤ T.stem.length) :
    ∃ (T' : Tripath (α := α ⊕ ℕ) q) (c₀ : ℕ),
      T'.d = Sum.inl ∘ T.d ∧ T'.e = Sum.inl ∘ T.e ∧ T'.f = Sum.inl ∘ T.f ∧
      T'.leftBranch = T.leftBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.rightBranch = T.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.stem.length = T.stem.length ∧
      (∀ i (hi : i < T'.stem.length) (hi' : i < T.stem.length), 0 < i →
        bkey S (T'.stem[i]).1 = bkey S (Sum.inl ∘ (T.stem[i]).1)) ∧
      Sum.inr c₀ ∈ key S T'.u₀ ∧
      (∀ a ∈ T'.toDatabase, a ≠ T'.u₀ → Sum.inr c₀ ∉ key S a) ∧
      (∀ x : α, Sum.inl x ∈ key S T'.u₀ → x ∈ key S T.u₀) ∧
      (T.SolutionNice → T'.SolutionNice) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  have hEdge0 := T.stem_edges 0 (by omega)
  obtain ⟨u₀', b₁', c₀, h, h_inl, hu₀', hb₁', hedge', hb₁'_key, hb₁'_ne, hc₀_mem, hu₀'_sub⟩ :=
    refresh_terminal_edge htwd hEdge0
  let newStem : List (Fact (α ⊕ ℕ) S.arity × Fact (α ⊕ ℕ) S.arity) :=
    (List.range T.stem.length).map fun i =>
      if h0 : i = 0 then (u₀', u₀')
      else if h1 : i = 1 then
        (Sum.inl ∘ (T.stem[1]'(by omega)).1, b₁')
      else if hi : i < T.stem.length then
        (Sum.inl ∘ (T.stem[i]).1, Sum.inl ∘ (T.stem[i]).2)
      else (u₀', u₀')
  have hns_len : newStem.length = T.stem.length := by simp [newStem]
  have hns_get0 : newStem[0]'(by omega) = (u₀', u₀') := by simp [newStem]
  have hns_get1 : newStem[1]'(by omega) = (Sum.inl ∘ (T.stem[1]'(by omega)).1, b₁') := by
    simp [newStem]
  have hns_getge2 : ∀ i (hi : i < T.stem.length), 2 ≤ i →
      newStem[i]'(by omega) = (Sum.inl ∘ (T.stem[i]).1, Sum.inl ∘ (T.stem[i]).2) := by
    intro i hi h2
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [newStem, h0, h1, hi]
  have hns_fst_pos : ∀ i (hi : i < T.stem.length), 0 < i →
      (newStem[i]'(by omega)).1 = Sum.inl ∘ (T.stem[i]).1 := by
    intro i hi hpos
    by_cases h1 : i = 1
    · subst h1; simp [hns_get1]
    · simp [hns_getge2 i hi (by omega)]
  have hns_last : (newStem[newStem.length - 1]'(by omega)).1 = Sum.inl ∘ T.e := by
    rw [hns_fst_pos (newStem.length - 1) (by omega) (by omega)]
    simp [T.e_eq_stem_last, hns_len]
  have hblk1_key : KeyEq S (Sum.inl ∘ (T.stem[1]'(by omega)).1) b₁' := by
    have h1 := (T.stem_blocks 1 (by omega) (by omega)).1
    exact ((keyEq_map_iff Sum.inl_injective).mpr h1).trans hb₁'_key.symm
  have hhead : newStem = (u₀', u₀') :: newStem.tail := by
    cases hns : newStem with
    | nil => simp [hns] at hns_len; omega
    | cons hd tl =>
      have : hd = (u₀', u₀') := by simpa [hns] using hns_get0
      simp [this]
  have hkeys_nd : ((newStem.map fun p => bkey S p.1) ++
      ((T.leftBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
        fun p => bkey S p.2) ++
      ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
        fun p => bkey S p.2)).Nodup := by
    have hns_tail : (newStem.tail.map fun p => bkey S p.1) =
        (T.stem.tail.map fun p => bkey S p.1).map (fun k => Sum.inl ∘ k) := by
      apply List.ext_getElem
      · simp [hns_len]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_tail]
        have hi : i + 1 < T.stem.length := by
          simp only [List.length_map, List.length_tail, hns_len] at h1; omega
        rw [hns_fst_pos (i + 1) hi (by omega)]; rfl
    rw [hhead, List.map_cons, List.cons_append, List.cons_append, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [hns_tail] at hmem
      have hsub : ∀ k ∈ ((T.stem.tail.map fun p => bkey S p.1).map fun k => Sum.inl (β := ℕ) ∘ k) ++
          ((T.leftBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2) ++
          ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2),
          ∃ k0 : Fin S.keyArity → α, k = Sum.inl (β := ℕ) ∘ k0 := by
        intro k hk
        simp only [List.mem_append, List.mem_map] at hk
        rcases hk with ((⟨_, ⟨p, -, rfl⟩, rfl⟩ | ⟨p, ⟨p0, -, rfl⟩, rfl⟩) | ⟨p, ⟨p0, -, rfl⟩, rfl⟩)
        · exact ⟨bkey S p.1, rfl⟩
        · exact ⟨bkey S p0.2, rfl⟩
        · exact ⟨bkey S p0.2, rfl⟩
      rcases hsub _ hmem with ⟨k0, hk0⟩
      rcases Finset.mem_image.mp hc₀_mem with ⟨i, -, hi⟩
      have hbad := congrFun hk0 i
      change bkey S u₀' i = Sum.inl (k0 i) at hbad
      rw [hi] at hbad; cases hbad
    · rw [hns_tail]
      have hcomb : ((T.stem.tail.map fun p => bkey S p.1).map fun k => Sum.inl (β := ℕ) ∘ k) ++
          ((T.leftBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2) ++
          ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2) =
          ((T.stem.tail.map fun p => bkey S p.1) ++
           (T.leftBranch.map fun p => bkey S p.2) ++
           (T.rightBranch.map fun p => bkey S p.2)).map (fun k => Sum.inl (β := ℕ) ∘ k) := by
        simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc]; rfl
      rw [hcomb]
      apply List.Nodup.map (fun _ _ he => funext fun i => Sum.inl.inj (congrFun he i))
      exact T.keys_nodup.sublist (List.Sublist.append_right
        (List.Sublist.append_right ((List.tail_sublist T.stem).map _) _) _)
  let T' : Tripath (α := α ⊕ ℕ) q := {
    stem := newStem
    leftBranch := T.leftBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    rightBranch := T.rightBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    stem_len := by omega
    left_len := by simp [T.left_len]
    right_len := by simp [T.right_len]
    stem_blocks := fun i hi hpos => by
      by_cases h1 : i = 1
      · subst h1; simp only [hns_get1]; exact ⟨hblk1_key, (hb₁'_ne _).symm⟩
      · simp only [hns_getge2 i (by omega) (by omega)]
        have hblk := T.stem_blocks i (by omega) hpos
        exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
          fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    left_blocks := fun i hi hlt => by
      simp only [List.length_map] at hi hlt; simp only [List.getElem_map]
      have hblk := T.left_blocks i hi hlt
      exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
        fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    right_blocks := fun i hi hlt => by
      simp only [List.length_map] at hi hlt; simp only [List.getElem_map]
      have hblk := T.right_blocks i hi hlt
      exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
        fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    keys_nodup := hkeys_nd
    stem_edges := fun i hi => by
      by_cases h0 : i = 0
      · subst h0; simp only [hns_get0, hns_get1]; exact hedge'
      · have hi' : i + 1 < T.stem.length := by omega
        rw [hns_fst_pos i (by omega) (by omega), hns_getge2 (i + 1) hi' (by omega)]
        exact (T.stem_edges i hi').map Sum.inl
    left_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.left_edges i hi).map Sum.inl
    right_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.right_edges i hi).map Sum.inl
    center_de := by
      simp only [List.getElem_map, hns_last]
      exact matchesPair_map Sum.inl T.center_de
    center_ef := by
      simp only [List.getElem_map, hns_last]
      exact matchesPair_map Sum.inl T.center_ef
    escape_root := by
      simp only [List.getElem_map, hns_last, hns_get0, gSet_map S Sum.inl_injective]
      intro hsub; apply T.escape_root
      intro x hx; exact hu₀'_sub x (hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    escape_left := by
      simp only [List.length_map, List.getElem_map, hns_last,
        gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_left
    escape_right := by
      simp only [List.length_map, List.getElem_map, hns_last,
        gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_right
  }
  have hT'_u0 : T'.u₀ = u₀' := by rw [T'.u₀_eq_stem_zero]; simp [T', hns_get0]
  have hT'_d : T'.d = Sum.inl ∘ T.d := by
    rw [T'.d_eq_leftBranch_zero, T.d_eq_leftBranch_zero]; simp [T']
  have hT'_e : T'.e = Sum.inl ∘ T.e := by rw [T'.e_eq_stem_last]; exact hns_last
  have hT'_f : T'.f = Sum.inl ∘ T.f := by
    rw [T'.f_eq_rightBranch_zero, T.f_eq_rightBranch_zero]; simp [T']
  have hmem_classify : ∀ a ∈ T'.toDatabase,
      a = u₀' ∨ a = b₁' ∨ ∃ a0 ∈ T.toDatabase, a = Sum.inl ∘ a0 := by
    intro a ha
    rcases T'.mem_toDatabase_iff.mp ha with hstem | hleft | h3
    · rw [T'.stemFacts_eq_of_cons hhead] at hstem
      simp only [List.mem_cons, List.mem_flatMap] at hstem
      rcases hstem with rfl | ⟨p, hp, hap⟩
      · exact Or.inl rfl
      · rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
        rw [List.length_tail, hns_len] at hidx
        rw [List.getElem_tail] at hap
        simp only [List.not_mem_nil, or_false] at hap
        by_cases hi1 : idx = 0
        · subst hi1; rw [hns_get1] at hap
          rcases hap with rfl | rfl
          · exact Or.inr (Or.inr ⟨(T.stem[1]'(by omega)).1,
              T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_fst (i := 1) (by omega))), rfl⟩)
          · exact Or.inr (Or.inl rfl)
        · rw [hns_getge2 (idx + 1) (by omega) (by omega)] at hap
          rcases hap with rfl | rfl
          · exact Or.inr (Or.inr ⟨(T.stem[idx + 1]'(by omega)).1,
              T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_fst (i := idx + 1) (by omega))),
              rfl⟩)
          · exact Or.inr (Or.inr ⟨(T.stem[idx + 1]'(by omega)).2,
              T.mem_toDatabase_iff.mpr
                (Or.inl (T.mem_stemFacts_snd (i := idx + 1) (by omega) (by omega))), rfl⟩)
    · rw [branchFacts_map] at hleft
      rcases List.mem_map.mp hleft with ⟨a0, ha0, rfl⟩
      exact Or.inr (Or.inr ⟨a0, T.mem_toDatabase_iff.mpr (Or.inr (Or.inl ha0)), rfl⟩)
    · rw [branchFacts_map] at h3
      rcases List.mem_map.mp h3 with ⟨a0, ha0, rfl⟩
      exact Or.inr (Or.inr ⟨a0, T.mem_toDatabase_iff.mpr (Or.inr (Or.inr ha0)), rfl⟩)
  have hh_mem : ∀ a ∈ T'.toDatabase, h ∘ a ∈ T.toDatabase := by
    intro a ha
    rcases hmem_classify a ha with ha_eq | ha_eq | ⟨a0, ha0, ha_eq⟩
    · rw [ha_eq, hu₀']; exact T.u₀_mem_toDatabase
    · rw [ha_eq, hb₁']
      exact T.mem_toDatabase_iff.mpr (Or.inl (T.mem_stemFacts_snd (i := 1) (by omega) (by omega)))
    · have hcomp : h ∘ (Sum.inl ∘ a0) = a0 := funext fun j => h_inl (a0 j)
      rw [ha_eq, hcomp]; exact ha0
  have hh_inj_on : ∀ a ∈ T'.toDatabase, ∀ b ∈ T'.toDatabase, h ∘ a = h ∘ b → a = b := by
    have hnd := T.keys_nodup
    rw [List.nodup_append, List.nodup_append] at hnd
    have hnd_get := List.nodup_iff_injective_getElem.mp hnd.1.1
    have hnot_inl : ∀ (a0 : Fact α S.arity), Sum.inl ∘ a0 ∈ T'.toDatabase →
        a0 ≠ T.u₀ ∧ a0 ≠ (T.stem[1]'(by omega)).2 := by
      intro a0 hin
      have hblk1 := T.stem_blocks 1 (by omega) (by omega)
      have hu0_S : bkey S T.u₀ ∈ T.stem.map fun p => bkey S p.1 :=
        List.mem_map.mpr ⟨T.stem[0]'(by omega), List.getElem_mem _, rfl⟩
      have hs1_S : bkey S (T.stem[1]'(by omega)).1 ∈ T.stem.map fun p => bkey S p.1 :=
        List.mem_map.mpr ⟨T.stem[1]'(by omega), List.getElem_mem _, rfl⟩
      rcases T'.mem_toDatabase_iff.mp hin with hstem | hleft | h3
      · rw [T'.stemFacts_eq_of_cons hhead] at hstem
        simp only [List.mem_cons, List.mem_flatMap] at hstem
        rcases hstem with heq0 | ⟨p, hp, hap⟩
        · rcases Finset.mem_image.mp hc₀_mem with ⟨i, -, hi⟩
          have h0 := congrFun heq0 ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩
          change Sum.inl (a0 _) = bkey S u₀' i at h0
          rw [hi] at h0; cases h0
        · rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
          rw [List.length_tail, hns_len] at hidx
          rw [List.getElem_tail] at hap
          simp only [List.not_mem_nil, or_false] at hap
          have hneq0 : bkey S (T.stem[idx + 1]'(by omega)).1 ≠ bkey S T.u₀ := by
            intro hbad
            have h0eq : (T.stem.map fun p => bkey S p.1)[idx + 1]'(by simp; omega) =
                (T.stem.map fun p => bkey S p.1)[0]'(by simp; omega) := by
              simpa [T.u₀_eq_stem_zero] using hbad
            have := congrArg Fin.val (hnd_get (a₁ := ⟨idx + 1, by simp; omega⟩)
              (a₂ := ⟨0, by simp; omega⟩) h0eq)
            simp at this
          by_cases hi1 : idx = 0
          · subst hi1; rw [hns_get1] at hap
            rcases hap with heq1 | heq2
            · have ha0 : a0 = (T.stem[1]'(by omega)).1 :=
                funext fun j => Sum.inl.inj (congrFun heq1 j)
              subst ha0
              exact ⟨fun he => hneq0 (congrArg (bkey S) he), hblk1.2⟩
            · exact False.elim (hb₁'_ne a0 heq2.symm)
          · rw [hns_getge2 (idx + 1) (by omega) (by omega)] at hap
            have hneq1 : bkey S (T.stem[idx + 1]'(by omega)).1 ≠
                bkey S (T.stem[1]'(by omega)).1 := by
              intro hbad
              have h0eq : (T.stem.map fun p => bkey S p.1)[idx + 1]'(by simp; omega) =
                  (T.stem.map fun p => bkey S p.1)[1]'(by simp; omega) := by simpa using hbad
              have := congrArg Fin.val (hnd_get (a₁ := ⟨idx + 1, by simp; omega⟩)
                (a₂ := ⟨1, by simp; omega⟩) h0eq)
              simp at this; omega
            have hkey_eq : bkey S (T.stem[idx + 1]'(by omega)).1 = bkey S a0 := by
              rcases hap with heq1 | heq2
              · exact congrArg (bkey S) (funext fun j => Sum.inl.inj (congrFun heq1 j)).symm
              · exact (T.stem_blocks (idx + 1) (by omega) (by omega)).1.trans
                  (congrArg (bkey S) (funext fun j => Sum.inl.inj (congrFun heq2 j)).symm)
            exact ⟨fun he => hneq0 (hkey_eq.trans (congrArg (bkey S) he)),
              fun he => hneq1 (hkey_eq.trans ((congrArg (bkey S) he).trans hblk1.1.symm))⟩
      · rw [branchFacts_map] at hleft
        rcases List.mem_map.mp hleft with ⟨x0, hx0L, hxeq⟩
        have hx0 : x0 = a0 := funext fun j => Sum.inl.inj (congrFun hxeq j)
        subst hx0
        have hmL := bkey_mem_of_mem_branchFacts T.leftBranch
          (fun i hi hlt => (T.left_blocks i hi hlt).1) hx0L
        exact ⟨fun he => hnd.1.2.2 _ hu0_S _ hmL (congrArg (bkey S) he).symm,
          fun he => hnd.1.2.2 _ hs1_S _ hmL (hblk1.1.trans (congrArg (bkey S) he).symm)⟩
      · rw [branchFacts_map] at h3
        rcases List.mem_map.mp h3 with ⟨x0, hx0R, hxeq⟩
        have hx0 : x0 = a0 := funext fun j => Sum.inl.inj (congrFun hxeq j)
        subst hx0
        have hmR := bkey_mem_of_mem_branchFacts T.rightBranch
          (fun i hi hlt => (T.right_blocks i hi hlt).1) hx0R
        exact ⟨fun he => hnd.2.2 _ (List.mem_append_left _ hu0_S) _ hmR (congrArg (bkey S) he).symm,
          fun he => hnd.2.2 _ (List.mem_append_left _ hs1_S) _ hmR
            (hblk1.1.trans (congrArg (bkey S) he).symm)⟩
    have hb1_ne_u0 : (T.stem[1]'(by omega)).2 ≠ T.u₀ := by
      intro heq
      have hblk1 := (T.stem_blocks 1 (by omega) (by omega)).1
      have h0eq : (T.stem.map fun p => bkey S p.1)[1]'(by simp; omega) =
          (T.stem.map fun p => bkey S p.1)[0]'(by simp; omega) := by
        simpa [T.u₀_eq_stem_zero] using hblk1.bkey_eq.trans (congrArg (bkey S) heq)
      have := congrArg Fin.val (hnd_get (a₁ := ⟨1, by simp; omega⟩)
        (a₂ := ⟨0, by simp; omega⟩) h0eq)
      simp at this
    intro a ha b hb heq
    have hcomp_inl : ∀ x : Fact α S.arity, h ∘ (Sum.inl ∘ x) = x := fun x =>
      funext fun j => h_inl (x j)
    rcases hmem_classify a ha with ha_eq | ha_eq | ⟨a0, -, ha_eq⟩ <;>
    rcases hmem_classify b hb with hb_eq | hb_eq | ⟨b0, -, hb_eq⟩
    · rw [ha_eq, hb_eq]
    · rw [ha_eq, hb_eq, hu₀', hb₁'] at heq; exact False.elim (hb1_ne_u0 heq.symm)
    · rw [ha_eq, hb_eq, hu₀', hcomp_inl] at heq; rw [hb_eq] at hb
      exact False.elim ((hnot_inl b0 hb).1 heq.symm)
    · rw [ha_eq, hb_eq, hb₁', hu₀'] at heq; exact False.elim (hb1_ne_u0 heq)
    · rw [ha_eq, hb_eq]
    · rw [ha_eq, hb_eq, hb₁', hcomp_inl] at heq; rw [hb_eq] at hb
      exact False.elim ((hnot_inl b0 hb).2 heq.symm)
    · rw [ha_eq, hb_eq, hcomp_inl, hu₀'] at heq; rw [ha_eq] at ha
      exact False.elim ((hnot_inl a0 ha).1 heq)
    · rw [ha_eq, hb_eq, hcomp_inl, hb₁'] at heq; rw [ha_eq] at ha
      exact False.elim ((hnot_inl a0 ha).2 heq)
    · rw [ha_eq, hb_eq, hcomp_inl, hcomp_inl] at heq; rw [ha_eq, hb_eq, heq]
  refine ⟨T', c₀, hT'_d, hT'_e, hT'_f, rfl, rfl, hns_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi' hpos; rw [hns_fst_pos i hi' hpos]
  · rw [hT'_u0]; exact hc₀_mem
  · intro a ha hne
    rw [hT'_u0] at hne
    rcases hmem_classify a ha with ha_eq | ha_eq | ⟨a0, -, ha_eq⟩
    · exact False.elim (hne ha_eq)
    · rw [ha_eq, key_eq_of_keyEq hb₁'_key, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
    · rw [ha_eq, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
  · rw [hT'_u0]; exact hu₀'_sub
  · intro hsn a ha b hb hab
    have hres := hsn (h ∘ a) (hh_mem a ha) (h ∘ b) (hh_mem b hb) (matchesPair_map h hab)
    have hcomp_inl : ∀ x : Fact α S.arity, h ∘ (Sum.inl ∘ x) = x := fun x =>
      funext fun j => h_inl (x j)
    rcases hres with henf | ⟨haf, hbd⟩ | ⟨had, hbf⟩
    · left
      have lift_pair : ∀ x' y', x' ∈ T'.toDatabase → y' ∈ T'.toDatabase →
          h ∘ x' = h ∘ a → h ∘ y' = h ∘ b →
          (x', y') ∈ T'.enforcedPairs → (a, b) ∈ T'.enforcedPairs := by
        intro x' y' hx' hy' hxa hyb hxy
        rw [hh_inj_on a ha x' hx' hxa.symm, hh_inj_on b hb y' hy' hyb.symm]; exact hxy
      rcases T.mem_enforcedPairs_iff.mp henf with
        ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hiT' : i + 1 < T'.stem.length := by simp only [T', hns_len]; omega
        have hx'm : (T'.stem[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inl (T'.mem_stemFacts_fst (by omega)))
        have hy'm : (T'.stem[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inl (T'.mem_stemFacts_snd hiT' (by omega)))
        have hfx : h ∘ (T'.stem[i]'(by omega)).1 = (T.stem[i]'(by omega)).1 := by
          by_cases h0 : i = 0
          · subst h0; simp only [T', hns_get0]; exact hu₀'
          · simp only [T']; rw [hns_fst_pos i (by omega) (by omega)]; exact hcomp_inl _
        have hfy : h ∘ (T'.stem[i + 1]'hiT').2 = (T.stem[i + 1]'hi').2 := by
          by_cases h0 : i = 0
          · subst h0; simp only [T', hns_get1]; exact hb₁'
          · simp only [T']; rw [hns_getge2 (i + 1) hi' (by omega)]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩))
      · have hiT' : i + 1 < T'.leftBranch.length := by simp [T', hi']
        have hx'm : (T'.leftBranch[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_fst _ i hiT')))
        have hy'm : (T'.leftBranch[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_snd _ (i + 1) hiT')))
        have hfx : h ∘ (T'.leftBranch[i]'(by omega)).1 = (T.leftBranch[i]'(by omega)).1 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        have hfy : h ∘ (T'.leftBranch[i + 1]'hiT').2 = (T.leftBranch[i + 1]'hi').2 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩)))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩)))
      · have hiT' : i + 1 < T'.rightBranch.length := by simp [T', hi']
        have hx'm : (T'.rightBranch[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inr (Tripath.mem_branchFacts_fst _ i hiT')))
        have hy'm : (T'.rightBranch[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inr (Tripath.mem_branchFacts_snd _ (i + 1) hiT')))
        have hfx : h ∘ (T'.rightBranch[i]'(by omega)).1 = (T.rightBranch[i]'(by omega)).1 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        have hfy : h ∘ (T'.rightBranch[i + 1]'hiT').2 = (T.rightBranch[i + 1]'hi').2 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩))))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩))))
      · have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
        have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        exact lift_pair T'.d T'.e T'.d_mem_toDatabase T'.e_mem_toDatabase
          (hhd.trans h1.symm) (hhe.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
        have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        exact lift_pair T'.e T'.d T'.e_mem_toDatabase T'.d_mem_toDatabase
          (hhe.trans h1.symm) (hhd.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
        exact lift_pair T'.e T'.f T'.e_mem_toDatabase T'.f_mem_toDatabase
          (hhe.trans h1.symm) (hhf.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
        exact lift_pair T'.f T'.e T'.f_mem_toDatabase T'.e_mem_toDatabase
          (hhf.trans h1.symm) (hhe.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
    · right; left
      have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
      have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
      exact ⟨hh_inj_on a ha T'.f T'.f_mem_toDatabase (haf.trans hhf.symm),
        hh_inj_on b hb T'.d T'.d_mem_toDatabase (hbd.trans hhd.symm)⟩
    · right; right
      have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
      have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
      exact ⟨hh_inj_on a ha T'.d T'.d_mem_toDatabase (had.trans hhd.symm),
        hh_inj_on b hb T'.f T'.f_mem_toDatabase (hbf.trans hhf.symm)⟩
  · intro hf; change ¬MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact hf
  · intro ht; change MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact ht

/-- Refresh the left-leaf edge of a tripath `T` (with `2 ≤ T.leftBranch.length`) so that `u₁'` has
a unique element `Sum.inr c₁` absent from the key of every other fact in `T'`, preserving
`SolutionNice` and center type. -/
theorem refresh_left_unique {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hlen2 : 2 ≤ T.leftBranch.length) :
    ∃ (T' : Tripath (α := α ⊕ ℕ) q) (c₁ : ℕ),
      T'.d = Sum.inl ∘ T.d ∧ T'.e = Sum.inl ∘ T.e ∧ T'.f = Sum.inl ∘ T.f ∧
      T'.stem = T.stem.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.rightBranch = T.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.leftBranch.length = T.leftBranch.length ∧
      (∀ i (hi : i < T'.leftBranch.length) (hi' : i < T.leftBranch.length),
        i + 1 < T'.leftBranch.length →
        bkey S (T'.leftBranch[i]).2 = bkey S (Sum.inl ∘ (T.leftBranch[i]).2)) ∧
      Sum.inr c₁ ∈ key S T'.u₁ ∧
      (∀ a ∈ T'.toDatabase, a ≠ T'.u₁ → Sum.inr c₁ ∉ key S a) ∧
      (∀ x : α, Sum.inl x ∈ key S T'.u₁ → x ∈ key S T.u₁) ∧
      (T.SolutionNice → T'.SolutionNice) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let k := T.leftBranch.length
  have hsub1 : k - 2 + 1 = k - 1 := by omega
  have hEdgeL : MatchesUnord q (T.leftBranch[k - 2]'(by omega)).1
      (T.leftBranch[k - 1]'(by omega)).2 := by
    simpa [hsub1] using T.left_edges (k - 2) (by omega)
  obtain ⟨u₁', a_prev', c₁, h, h_inl, hu₁', haprev', hedge', haprev'_key, haprev'_ne, hc₁_mem,
      hu₁'_sub⟩ := refresh_terminal_edge htwd hEdgeL.symm
  let newLeft : List (Fact (α ⊕ ℕ) S.arity × Fact (α ⊕ ℕ) S.arity) :=
    (List.range k).map fun i =>
      if hlast : i = k - 1 then (u₁', u₁')
      else if hprev : i = k - 2 then
        (a_prev', Sum.inl ∘ (T.leftBranch[k - 2]'(by omega)).2)
      else if hi : i < k then
        (Sum.inl ∘ (T.leftBranch[i]).1, Sum.inl ∘ (T.leftBranch[i]).2)
      else (u₁', u₁')
  have hnl_len : newLeft.length = k := by simp [newLeft]
  have hnl_last : newLeft[k - 1]'(by omega) = (u₁', u₁') := by simp [newLeft]
  have hnl_prev : newLeft[k - 2]'(by omega) =
      (a_prev', Sum.inl ∘ (T.leftBranch[k - 2]'(by omega)).2) := by
    have hne : k - 2 ≠ k - 1 := by omega
    simp [newLeft, hne]
  have hnl_lt : ∀ i (hi : i < k - 2),
      newLeft[i]'(by omega) = (Sum.inl ∘ (T.leftBranch[i]'(by omega)).1,
        Sum.inl ∘ (T.leftBranch[i]'(by omega)).2) := by
    intro i hi
    have h1 : i ≠ k - 1 := by omega
    have h2 : i ≠ k - 2 := by omega
    have h3 : i < k := by omega
    simp [newLeft, h1, h2, h3]
  have hnl_snd_lt : ∀ i (hi : i < k - 1),
      (newLeft[i]'(by omega)).2 = Sum.inl ∘ (T.leftBranch[i]'(by omega)).2 := by
    intro i hi
    by_cases hp : i = k - 2
    · subst hp; simp [hnl_prev]
    · simp [hnl_lt i (by omega)]
  have hnl_0 : (newLeft[0]'(by omega)).2 = Sum.inl ∘ T.d := by
    rw [hnl_snd_lt 0 (by omega)]; rfl
  have hblk_prev_key : KeyEq S a_prev' (Sum.inl ∘ (T.leftBranch[k - 2]'(by omega)).2) := by
    have hp := (T.left_blocks (k - 2) (by omega) (by omega)).1
    exact haprev'_key.trans ((keyEq_map_iff Sum.inl_injective).mpr hp)
  have hkeys_nd : (((T.stem.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
        fun p => bkey S p.1) ++
      (newLeft.map fun p => bkey S p.2) ++
      ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
        fun p => bkey S p.2)).Nodup := by
    have hnl_split : newLeft = newLeft.take (k - 1) ++ [(u₁', u₁')] := by
      apply List.ext_getElem
      · simp [hnl_len]; omega
      · intro i hi1 hi2
        by_cases hlt : i < k - 1
        · rw [List.getElem_append_left (by simp [hnl_len]; omega), List.getElem_take]
        · have heq : i = k - 1 := by omega
          subst heq
          rw [List.getElem_append_right (by simp [hnl_len])]
          simp [hnl_last]
    have htake_map : ((newLeft.take (k - 1)).map fun p => bkey S p.2) =
        ((T.leftBranch.take (k - 1)).map fun p => bkey S p.2).map
          (fun x => Sum.inl (β := ℕ) ∘ x) := by
      apply List.ext_getElem
      · simp [hnl_len, k]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_take]
        have hi : i < k - 1 := by
          simp only [List.length_map, List.length_take, hnl_len] at h1; omega
        rw [hnl_snd_lt i hi]; rfl
    rw [hnl_split, List.map_append, List.map_singleton, htake_map]
    let oldList := ((T.stem.map fun p => bkey S p.1) ++
        ((T.leftBranch.take (k - 1)).map fun p => bkey S p.2) ++
        (T.rightBranch.map fun p => bkey S p.2)).map (fun x => Sum.inl (β := ℕ) ∘ x)
    have hold_nd : oldList.Nodup := by
      apply List.Nodup.map (fun _ _ he => funext fun i => Sum.inl.inj (congrFun he i))
      exact T.keys_nodup.sublist (List.Sublist.append_right
        (List.Sublist.append_left ((List.take_sublist (k - 1) T.leftBranch).map _) _) _)
    have hperm' : (((T.stem.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
          fun p => bkey S p.1) ++
        (((T.leftBranch.take (k - 1)).map fun p => bkey S p.2).map
            (fun x => Sum.inl (β := ℕ) ∘ x) ++
          [bkey S u₁']) ++
        ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
          fun p => bkey S p.2)).Perm
        (bkey S u₁' :: oldList) := by
      have hold_eq : oldList =
          ((T.stem.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.1) ++
          (((T.leftBranch.take (k - 1)).map fun p => bkey S p.2).map
            fun x => Sum.inl (β := ℕ) ∘ x) ++
          ((T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2) := by
        simp only [oldList, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
        rfl
      rw [hold_eq]
      simpa only [List.append_assoc, List.singleton_append] using
        (List.perm_middle (a := bkey S u₁')
          (l₁ := ((T.stem.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
              fun p => bkey S p.1) ++
            (((T.leftBranch.take (k - 1)).map fun p => bkey S p.2).map
              fun x => Sum.inl (β := ℕ) ∘ x))
          (l₂ := (T.rightBranch.map fun p => (Sum.inl (β := ℕ) ∘ p.1, Sum.inl (β := ℕ) ∘ p.2)).map
            fun p => bkey S p.2))
    rw [hperm'.nodup_iff, List.nodup_cons]
    refine ⟨?_, hold_nd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨k0, -, hk0⟩
    rcases Finset.mem_image.mp hc₁_mem with ⟨i, -, hi⟩
    have hbad := congrFun hk0 i
    change Sum.inl (k0 i) = bkey S u₁' i at hbad
    rw [hi] at hbad; cases hbad
  let T' : Tripath (α := α ⊕ ℕ) q := {
    stem := T.stem.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    leftBranch := newLeft
    rightBranch := T.rightBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    stem_len := by simp [T.stem_len]
    left_len := by omega
    right_len := by simp [T.right_len]
    stem_blocks := fun i hi hpos => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      have hblk := T.stem_blocks i hi hpos
      exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
        fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    left_blocks := fun i hi hlt => by
      by_cases hp : i = k - 2
      · subst hp; simp only [hnl_prev]; exact ⟨hblk_prev_key, haprev'_ne _⟩
      · simp only [hnl_lt i (by omega)]
        have hblk := T.left_blocks i (by omega) (by omega)
        exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
          fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    right_blocks := fun i hi hlt => by
      simp only [List.length_map] at hi hlt; simp only [List.getElem_map]
      have hblk := T.right_blocks i hi hlt
      exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
        fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
    keys_nodup := hkeys_nd
    stem_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.stem_edges i hi).map Sum.inl
    left_edges := fun i hi => by
      by_cases hp : i = k - 2
      · subst hp; simp only [hnl_prev, hsub1, hnl_last]; exact hedge'.symm
      · have hilt : i < k - 2 := by omega
        have hi1 : i + 1 < k - 1 := by omega
        rw [hnl_lt i hilt, hnl_snd_lt (i + 1) hi1]
        exact (T.left_edges i (by omega)).map Sum.inl
    right_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.right_edges i hi).map Sum.inl
    center_de := by
      simp only [List.length_map, List.getElem_map, hnl_0]
      exact matchesPair_map Sum.inl T.center_de
    center_ef := by
      simp only [List.length_map, List.getElem_map]; exact matchesPair_map Sum.inl T.center_ef
    escape_root := by
      simp only [List.length_map, List.getElem_map, hnl_0, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_root
    escape_left := by
      simp only [List.length_map, List.getElem_map, hnl_len, hnl_0, hnl_last,
        gSet_map S Sum.inl_injective]
      intro hsub; apply T.escape_left
      intro x hx; exact hu₁'_sub x (hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    escape_right := by
      simp only [List.length_map, List.getElem_map, hnl_0, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_right
  }
  have hT'_u1 : T'.u₁ = u₁' := by
    rw [T'.u₁_eq_leftBranch_last]; simp [T', hnl_len, hnl_last]
  have hT'_d : T'.d = Sum.inl ∘ T.d := by
    rw [T'.d_eq_leftBranch_zero]; simp [T', hnl_0]
  have hT'_e : T'.e = Sum.inl ∘ T.e := by
    rw [T'.e_eq_stem_last, T.e_eq_stem_last]; simp [T']
  have hT'_f : T'.f = Sum.inl ∘ T.f := by
    rw [T'.f_eq_rightBranch_zero, T.f_eq_rightBranch_zero]; simp [T']
  have hmem_classify : ∀ a ∈ T'.toDatabase,
      a = u₁' ∨ a = a_prev' ∨ ∃ a0 ∈ T.toDatabase, a = Sum.inl ∘ a0 := by
    intro a ha
    rcases T'.mem_toDatabase_iff.mp ha with hstem | hleft | h3
    · rw [stemFacts_map (T := T) (T' := T') Sum.inl rfl] at hstem
      rcases List.mem_map.mp hstem with ⟨a0, ha0, rfl⟩
      exact Or.inr (Or.inr ⟨a0, T.mem_toDatabase_iff.mpr (Or.inl ha0), rfl⟩)
    · rcases branchFacts_mem_idx newLeft hleft with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · by_cases hlast : i = k - 1
        · subst hlast; rw [hnl_last]; exact Or.inl rfl
        · rw [hnl_snd_lt i (by omega)]
          exact Or.inr (Or.inr ⟨(T.leftBranch[i]'(by omega)).2,
            T.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_snd _ i (by omega)))),
            rfl⟩)
      · by_cases hp : i = k - 2
        · subst hp; rw [hnl_prev]; exact Or.inr (Or.inl rfl)
        · rw [hnl_lt i (by omega)]
          exact Or.inr (Or.inr ⟨(T.leftBranch[i]'(by omega)).1,
            T.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_fst _ i (by omega)))),
            rfl⟩)
    · rw [branchFacts_map] at h3
      rcases List.mem_map.mp h3 with ⟨a0, ha0, rfl⟩
      exact Or.inr (Or.inr ⟨a0, T.mem_toDatabase_iff.mpr (Or.inr (Or.inr ha0)), rfl⟩)
  have hh_mem : ∀ a ∈ T'.toDatabase, h ∘ a ∈ T.toDatabase := by
    intro a ha
    rcases hmem_classify a ha with rfl | rfl | ⟨a0, ha0, rfl⟩
    · rw [hu₁']; exact T.u₁_mem_toDatabase
    · rw [haprev']
      exact T.mem_toDatabase_iff.mpr
        (Or.inr (Or.inl (Tripath.mem_branchFacts_fst _ (k - 2) (by omega))))
    · have hcomp : h ∘ (Sum.inl ∘ a0) = a0 := funext fun j => h_inl (a0 j)
      rw [hcomp]; exact ha0
  have hh_inj_on : ∀ a ∈ T'.toDatabase, ∀ b ∈ T'.toDatabase, h ∘ a = h ∘ b → a = b := by
    have hcomp_inl : ∀ x : Fact α S.arity, h ∘ (Sum.inl ∘ x) = x := fun x =>
      funext fun j => h_inl (x j)
    have hnd := T.keys_nodup
    rw [List.nodup_append, List.nodup_append] at hnd
    have hnd_get := List.nodup_iff_injective_getElem.mp hnd.1.2.1
    have hnot_inl_in_T' : ∀ (a0 : Fact α S.arity), Sum.inl ∘ a0 ∈ T'.toDatabase →
        a0 ≠ T.u₁ ∧ a0 ≠ (T.leftBranch[k - 2]'(by omega)).1 := by
      intro a0 hin
      have hblk_p := T.left_blocks (k - 2) (by omega) (by omega)
      have hkey_not_u1 : bkey S a0 ≠ bkey S T.u₁ → a0 ≠ T.u₁ := fun hne heq => hne (heq ▸ rfl)
      have hkey_not_p : bkey S a0 ≠ bkey S (T.leftBranch[k - 2]'(by omega)).2 →
          a0 ≠ (T.leftBranch[k - 2]'(by omega)).1 := fun hne heq => hne (heq ▸ hblk_p.1)
      rcases T'.mem_toDatabase_iff.mp hin with hstem | hleft | h3
      · rw [stemFacts_map (T := T) (T' := T') Sum.inl rfl] at hstem
        rcases List.mem_map.mp hstem with ⟨x0, hx0, hxeq⟩
        have hx0eq : x0 = a0 := funext fun j => Sum.inl.inj (congrFun hxeq j)
        subst hx0eq
        have hsf_key := bkey_mem_of_mem_stemFacts T hx0
        refine ⟨hkey_not_u1 (fun hk => hnd.1.2.2 _ hsf_key _
          (List.mem_map.mpr ⟨T.leftBranch[k - 1]'(by omega), List.getElem_mem _, rfl⟩) hk),
          hkey_not_p (fun hk => hnd.1.2.2 _ hsf_key _
            (List.mem_map.mpr ⟨T.leftBranch[k - 2]'(by omega), List.getElem_mem _, rfl⟩) hk)⟩
      · rcases branchFacts_mem_idx newLeft hleft with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
        · by_cases hlast : i = k - 1
          · subst hlast; rw [hnl_last] at heq
            rcases Finset.mem_image.mp hc₁_mem with ⟨j, -, hj⟩
            have h0 := congrFun heq ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩
            change Sum.inl (a0 _) = bkey S u₁' j at h0
            rw [hj] at h0; cases h0
          · rw [hnl_snd_lt i (by omega)] at heq
            have ha0eq : a0 = (T.leftBranch[i]'(by omega)).2 :=
              funext fun j => Sum.inl.inj (congrFun heq j)
            subst ha0eq
            refine ⟨hkey_not_u1 (fun hk => ?_), ?_⟩
            · have h0eq : (T.leftBranch.map fun p => bkey S p.2)[i]'(by simp; omega) =
                  (T.leftBranch.map fun p => bkey S p.2)[k - 1]'(by simp; omega) := by
                simpa [T.u₁_eq_leftBranch_last, k] using hk
              have := congrArg Fin.val (hnd_get (a₁ := ⟨i, by simp; omega⟩)
                (a₂ := ⟨k - 1, by simp; omega⟩) h0eq)
              simp at this; omega
            · by_cases hp : i = k - 2
              · subst hp; exact hblk_p.2.symm
              · exact hkey_not_p (fun hk => by
                  have h0eq : (T.leftBranch.map fun p => bkey S p.2)[i]'(by simp; omega) =
                      (T.leftBranch.map fun p => bkey S p.2)[k - 2]'(by simp; omega) := by
                    simpa using hk
                  have := congrArg Fin.val (hnd_get (a₁ := ⟨i, by simp; omega⟩)
                    (a₂ := ⟨k - 2, by simp; omega⟩) h0eq)
                  simp at this; omega)
        · by_cases hp : i = k - 2
          · subst hp; rw [hnl_prev] at heq; exact False.elim (haprev'_ne a0 heq.symm)
          · rw [hnl_lt i (by omega)] at heq
            have ha0eq : a0 = (T.leftBranch[i]'(by omega)).1 :=
              funext fun j => Sum.inl.inj (congrFun heq j)
            subst ha0eq
            have hblki := (T.left_blocks i (by omega) (by omega)).1
            refine ⟨hkey_not_u1 (fun hk => ?_), hkey_not_p (fun hk => ?_)⟩
            · have h0eq : (T.leftBranch.map fun p => bkey S p.2)[i]'(by simp; omega) =
                  (T.leftBranch.map fun p => bkey S p.2)[k - 1]'(by simp; omega) := by
                simpa [T.u₁_eq_leftBranch_last, k] using hblki.bkey_eq.symm.trans hk
              have := congrArg Fin.val (hnd_get (a₁ := ⟨i, by simp; omega⟩)
                (a₂ := ⟨k - 1, by simp; omega⟩) h0eq)
              simp at this; omega
            · have h0eq : (T.leftBranch.map fun p => bkey S p.2)[i]'(by simp; omega) =
                  (T.leftBranch.map fun p => bkey S p.2)[k - 2]'(by simp; omega) := by
                simpa using hblki.bkey_eq.symm.trans hk
              have := congrArg Fin.val (hnd_get (a₁ := ⟨i, by simp; omega⟩)
                (a₂ := ⟨k - 2, by simp; omega⟩) h0eq)
              simp at this; omega
      · rw [branchFacts_map] at h3
        rcases List.mem_map.mp h3 with ⟨x0, hx0R, hxeq⟩
        have hx0eq : x0 = a0 := funext fun j => Sum.inl.inj (congrFun hxeq j)
        subst hx0eq
        have hmR := bkey_mem_of_mem_branchFacts T.rightBranch
          (fun i hi hlt => (T.right_blocks i hi hlt).1) hx0R
        refine ⟨hkey_not_u1 (fun hk => hnd.2.2 _ (List.mem_append_right _
            (List.mem_map.mpr ⟨T.leftBranch[k - 1]'(by omega), List.getElem_mem _, rfl⟩)) _ hmR
            hk.symm),
          hkey_not_p (fun hk => hnd.2.2 _ (List.mem_append_right _
            (List.mem_map.mpr ⟨T.leftBranch[k - 2]'(by omega), List.getElem_mem _, rfl⟩)) _ hmR
            hk.symm)⟩
    have hprev_ne_u1 : (T.leftBranch[k - 2]'(by omega)).1 ≠ T.u₁ := by
      intro heq
      have hblkp := (T.left_blocks (k - 2) (by omega) (by omega)).1
      have h0eq : (T.leftBranch.map fun p => bkey S p.2)[k - 2]'(by simp; omega) =
          (T.leftBranch.map fun p => bkey S p.2)[k - 1]'(by simp; omega) := by
        simpa [T.u₁_eq_leftBranch_last, k] using hblkp.bkey_eq.symm.trans (congrArg (bkey S) heq)
      have := congrArg Fin.val (hnd_get (a₁ := ⟨k - 2, by simp; omega⟩)
        (a₂ := ⟨k - 1, by simp; omega⟩) h0eq)
      simp at this; omega
    intro a ha b hb heq
    rcases hmem_classify a ha with ha_eq | ha_eq | ⟨a0, -, ha_eq⟩ <;>
    rcases hmem_classify b hb with hb_eq | hb_eq | ⟨b0, -, hb_eq⟩
    · rw [ha_eq, hb_eq]
    · rw [ha_eq, hb_eq, hu₁', haprev'] at heq; exact False.elim (hprev_ne_u1 heq.symm)
    · rw [ha_eq, hb_eq, hu₁', hcomp_inl] at heq; rw [hb_eq] at hb
      exact False.elim ((hnot_inl_in_T' b0 hb).1 heq.symm)
    · rw [ha_eq, hb_eq, haprev', hu₁'] at heq; exact False.elim (hprev_ne_u1 heq)
    · rw [ha_eq, hb_eq]
    · rw [ha_eq, hb_eq, haprev', hcomp_inl] at heq; rw [hb_eq] at hb
      exact False.elim ((hnot_inl_in_T' b0 hb).2 heq.symm)
    · rw [ha_eq, hb_eq, hcomp_inl, hu₁'] at heq; rw [ha_eq] at ha
      exact False.elim ((hnot_inl_in_T' a0 ha).1 heq)
    · rw [ha_eq, hb_eq, hcomp_inl, haprev'] at heq; rw [ha_eq] at ha
      exact False.elim ((hnot_inl_in_T' a0 ha).2 heq)
    · rw [ha_eq, hb_eq, hcomp_inl, hcomp_inl] at heq; rw [ha_eq, hb_eq, heq]
  refine ⟨T', c₁, hT'_d, hT'_e, hT'_f, rfl, rfl, hnl_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi' hlt; simp only [T', hnl_len] at hlt; rw [hnl_snd_lt i (by omega)]
  · rw [hT'_u1]; exact hc₁_mem
  · intro a ha hne
    rw [hT'_u1] at hne
    rcases hmem_classify a ha with ha_eq | ha_eq | ⟨a0, -, ha_eq⟩
    · exact False.elim (hne ha_eq)
    · rw [ha_eq, key_eq_of_keyEq haprev'_key, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
    · rw [ha_eq, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
  · rw [hT'_u1]; exact hu₁'_sub
  · intro hsn a ha b hb hab
    have hres := hsn (h ∘ a) (hh_mem a ha) (h ∘ b) (hh_mem b hb) (matchesPair_map h hab)
    have hcomp_inl : ∀ x : Fact α S.arity, h ∘ (Sum.inl ∘ x) = x := fun x =>
      funext fun j => h_inl (x j)
    rcases hres with henf | ⟨haf, hbd⟩ | ⟨had, hbf⟩
    · left
      have lift_pair : ∀ x' y', x' ∈ T'.toDatabase → y' ∈ T'.toDatabase →
          h ∘ x' = h ∘ a → h ∘ y' = h ∘ b →
          (x', y') ∈ T'.enforcedPairs → (a, b) ∈ T'.enforcedPairs := by
        intro x' y' hx' hy' hxa hyb hxy
        rw [hh_inj_on a ha x' hx' hxa.symm, hh_inj_on b hb y' hy' hyb.symm]; exact hxy
      rcases T.mem_enforcedPairs_iff.mp henf with
        ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hiT' : i + 1 < T'.stem.length := by simp [T', hi']
        have hx'm : (T'.stem[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inl (T'.mem_stemFacts_fst (by omega)))
        have hy'm : (T'.stem[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inl (T'.mem_stemFacts_snd hiT' (by omega)))
        have hfx : h ∘ (T'.stem[i]'(by omega)).1 = (T.stem[i]'(by omega)).1 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        have hfy : h ∘ (T'.stem[i + 1]'hiT').2 = (T.stem[i + 1]'hi').2 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩))
      · have hiT' : i + 1 < T'.leftBranch.length := by simp only [T', hnl_len, k]; omega
        have hx'm : (T'.leftBranch[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_fst _ i hiT')))
        have hy'm : (T'.leftBranch[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inl (Tripath.mem_branchFacts_snd _ (i + 1) hiT')))
        have hfx : h ∘ (T'.leftBranch[i]'(by omega)).1 = (T.leftBranch[i]'(by omega)).1 := by
          by_cases hp2 : i = k - 2
          · subst hp2; simp only [T', hnl_prev]; exact haprev'
          · simp only [T']; rw [hnl_lt i (by omega)]; exact hcomp_inl _
        have hfy : h ∘ (T'.leftBranch[i + 1]'hiT').2 = (T.leftBranch[i + 1]'hi').2 := by
          by_cases hp2 : i = k - 2
          · subst hp2; simp only [T', hsub1, hnl_last]; exact hu₁'
          · simp only [T']; rw [hnl_snd_lt (i + 1) (by omega)]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩)))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩)))
      · have hiT' : i + 1 < T'.rightBranch.length := by simp [T', hi']
        have hx'm : (T'.rightBranch[i]'(by omega)).1 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inr (Tripath.mem_branchFacts_fst _ i hiT')))
        have hy'm : (T'.rightBranch[i + 1]'hiT').2 ∈ T'.toDatabase :=
          T'.mem_toDatabase_iff.mpr (Or.inr (Or.inr (Tripath.mem_branchFacts_snd _ (i + 1) hiT')))
        have hfx : h ∘ (T'.rightBranch[i]'(by omega)).1 = (T.rightBranch[i]'(by omega)).1 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        have hfy : h ∘ (T'.rightBranch[i + 1]'hiT').2 = (T.rightBranch[i + 1]'hi').2 := by
          simp only [T', List.getElem_map]; exact hcomp_inl _
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact lift_pair _ _ hx'm hy'm (hfx.trans h1.symm) (hfy.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hiT', Or.inl ⟨rfl, rfl⟩⟩))))
        · exact lift_pair _ _ hy'm hx'm (hfy.trans h1.symm) (hfx.trans h2.symm)
            (T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hiT', Or.inr ⟨rfl, rfl⟩⟩))))
      · have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
        have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        exact lift_pair T'.d T'.e T'.d_mem_toDatabase T'.e_mem_toDatabase
          (hhd.trans h1.symm) (hhe.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
        have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        exact lift_pair T'.e T'.d T'.e_mem_toDatabase T'.d_mem_toDatabase
          (hhe.trans h1.symm) (hhd.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
        exact lift_pair T'.e T'.f T'.e_mem_toDatabase T'.f_mem_toDatabase
          (hhe.trans h1.symm) (hhf.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
      · have hhe : h ∘ T'.e = T.e := by rw [hT'_e]; exact hcomp_inl _
        have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
        exact lift_pair T'.f T'.e T'.f_mem_toDatabase T'.e_mem_toDatabase
          (hhf.trans h1.symm) (hhe.trans h2.symm) (T'.mem_enforcedPairs_iff.mpr (by simp))
    · right; left
      have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
      have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
      exact ⟨hh_inj_on a ha T'.f T'.f_mem_toDatabase (haf.trans hhf.symm),
        hh_inj_on b hb T'.d T'.d_mem_toDatabase (hbd.trans hhd.symm)⟩
    · right; right
      have hhd : h ∘ T'.d = T.d := by rw [hT'_d]; exact hcomp_inl _
      have hhf : h ∘ T'.f = T.f := by rw [hT'_f]; exact hcomp_inl _
      exact ⟨hh_inj_on a ha T'.d T'.d_mem_toDatabase (had.trans hhd.symm),
        hh_inj_on b hb T'.f T'.f_mem_toDatabase (hbf.trans hhf.symm)⟩
  · intro hf; change ¬MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact hf
  · intro ht; change MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact ht

end Papers.arxiv_2309_12059
