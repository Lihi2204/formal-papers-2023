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

public import Papers.arxiv_2309_12059.TripathExtend
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Variable-niceness and full niceness normalization for tripaths

This module proves the variable-niceness stage and the Conditions 3–4 normalization stage of
`Proposition 7.2` (`prop-nice-tripath`, `main.tex:805-818`).

## Main results

* `exists_variableNice_of_tripath`: every tripath of a `TwoWayDet` query can be transformed into a
  `VariableNice` tripath preserving fork vs. triangle center type.
* `exists_nice_of_variableNice_solutionNice`: every `VariableNice` and `SolutionNice` tripath of a
  `TwoWayDet` query can be transformed into a `Nice` tripath preserving fork vs. triangle center
  type.
-/

public section

universe u

namespace Papers.arxiv_2309_12059

/-! ### Part 1: Clearing all non-`key(e)` elements from terminal keys -/

/-- Rename all values outside `key(T.e)` along the stem (except `T.e` itself, keeping `T.d, T.e,
T.f` and both branches under `Sum.inl`). Every non-center stem block then has `Sum.inl` key
elements contained in `key(T.e)`. -/
private theorem rename_stem_outside_key_e {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) :
    ∃ T' : Tripath (α := α ⊕ α) q,
      T'.d = Sum.inl ∘ T.d ∧ T'.e = Sum.inl ∘ T.e ∧ T'.f = Sum.inl ∘ T.f ∧
      T'.leftBranch = T.leftBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.rightBranch = T.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.stem.length = T.stem.length ∧
      (∀ i (hi : i < T'.stem.length), i + 1 < T'.stem.length →
        ∀ x : α, Sum.inl x ∈ key S (T'.stem[i]).1 → x ∈ key S T.e) ∧
      (∀ x : α, Sum.inl x ∈ key S T'.u₀ → x ∈ key S T.u₀ ∧ x ∈ key S T.e) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let m := T.stem.length
  have hm2 : 2 ≤ m := T.stem_len
  let ψ : α → α ⊕ α := fun x => if x ∈ key S T.e then Sum.inl x else Sum.inr x
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy; dsimp only [ψ] at hxy; split_ifs at hxy <;> simp_all
  have hψ_eq_inl : ∀ x y : α, ψ x = Sum.inl y → x ∈ key S T.e ∧ x = y := by
    intro x y hxy; dsimp only [ψ] at hxy; by_cases hx : x ∈ key S T.e
    · simp only [hx, ↓reduceIte] at hxy; exact ⟨hx, Sum.inl.inj hxy⟩
    · simp only [hx, ↓reduceIte] at hxy; cases hxy
  let newStem : List (Fact (α ⊕ α) S.arity × Fact (α ⊕ α) S.arity) :=
    (List.range m).map fun i =>
      if hlast : i = m - 1 then
        (Sum.inl ∘ T.e, ψ ∘ (T.stem[m - 1]'(by omega)).2)
      else if hi : i < m then
        (ψ ∘ (T.stem[i]).1, ψ ∘ (T.stem[i]).2)
      else (Sum.inl ∘ T.e, Sum.inl ∘ T.e)
  have hns_len : newStem.length = m := by simp [newStem]
  have hns_last : newStem[m - 1]'(by omega) =
      (Sum.inl ∘ T.e, ψ ∘ (T.stem[m - 1]'(by omega)).2) := by simp [newStem]
  have hns_lt : ∀ i (hi : i < m - 1),
      newStem[i]'(by omega) = (ψ ∘ (T.stem[i]'(by omega)).1, ψ ∘ (T.stem[i]'(by omega)).2) := by
    intro i hi
    have h1 : i ≠ m - 1 := by omega
    have h2 : i < m := by omega
    simp [newStem, h1, h2]
  have hns_snd : ∀ i (hi : i < m),
      (newStem[i]'(by omega)).2 = ψ ∘ (T.stem[i]).2 := by
    intro i hi
    by_cases hlast : i = m - 1
    · subst hlast; simp [hns_last]
    · simp [hns_lt i (by omega)]
  have hns_bkey : newStem.map (fun p => bkey S p.1) =
      (T.stem.map fun p => bkey S p.1).map (fun k => ψ ∘ k) := by
    apply List.ext_getElem
    · simp [hns_len, m]
    · intro i h1 h2
      simp only [List.length_map, hns_len] at h1
      simp only [List.getElem_map]
      by_cases hlast : i = m - 1
      · subst hlast; rw [hns_last]
        funext j
        have hm : (T.stem[m - 1]'(by omega)).1 ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈
            key S T.e := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        simp only [bkey_apply, Function.comp_apply, ψ, hm, ↓reduceIte]
        rfl
      · rw [hns_lt i (by omega)]; rfl
  have hkeys_nd : ((newStem.map fun p => bkey S p.1) ++
      ((T.leftBranch.map fun p => (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map
        fun p => bkey S p.2) ++
      ((T.rightBranch.map fun p => (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map
        fun p => bkey S p.2)).Nodup := by
    rw [hns_bkey]
    have hnd := T.keys_nodup
    rw [List.nodup_append, List.nodup_append] at hnd
    have hLR : ((T.leftBranch.map fun p => (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map
          fun p => bkey S p.2) ++
        ((T.rightBranch.map fun p => (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map
          fun p => bkey S p.2) =
        ((T.leftBranch.map fun p => bkey S p.2) ++
         (T.rightBranch.map fun p => bkey S p.2)).map (fun k => Sum.inl (β := α) ∘ k) := by
      simp only [List.map_append, List.map_map, Function.comp_def]; rfl
    rw [List.append_assoc, hLR, List.nodup_append]
    refine ⟨hnd.1.1.map (fun _ _ h => funext fun i => hψ_inj (congrFun h i)),
      (List.nodup_append.mpr ⟨hnd.1.2.1, hnd.2.1, fun a ha b hb =>
        hnd.2.2 a (List.mem_append_right _ ha) b hb⟩).map
        (fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i)),
      fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp ha with ⟨ka, hka, rfl⟩
    rcases List.mem_map.mp hb with ⟨kb, hkb, rfl⟩
    have hkeq : ka = kb := funext fun i => (hψ_eq_inl (ka i) (kb i) (congrFun heq i)).2
    rcases List.mem_append.mp hkb with hkbL | hkbR
    · exact hnd.1.2.2 ka hka kb hkbL hkeq
    · exact hnd.2.2 ka (List.mem_append_left _ hka) kb hkbR hkeq
  let T' : Tripath (α := α ⊕ α) q := {
    stem := newStem
    leftBranch := T.leftBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    rightBranch := T.rightBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    stem_len := by omega
    left_len := by simp [T.left_len]
    right_len := by simp [T.right_len]
    stem_blocks := fun i hi hpos => by
      by_cases hlast : i = m - 1
      · subst hlast; rw [hns_last]
        have hblk := T.stem_blocks (m - 1) (by omega) (by omega)
        refine ⟨funext fun j => ?_, fun heq => hblk.2 (funext fun j => ?_)⟩
        · have hje : (T.stem[m - 1]'(by omega)).2 ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ =
              T.e ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ := (congrFun hblk.1 j).symm
          have hm : T.e ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S T.e :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [bkey_apply, Function.comp_apply, ψ, hje, hm, ↓reduceIte]
        · exact (hψ_eq_inl _ _ (congrFun heq j).symm).2.symm
      · rw [hns_lt i (by omega)]
        have hblk := T.stem_blocks i (by omega) hpos
        exact ⟨(keyEq_map_iff hψ_inj).mpr hblk.1,
          fun heq => hblk.2 (funext fun j => hψ_inj (congrFun heq j))⟩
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
      have hilt : i < m - 1 := by omega
      rw [hns_lt i hilt, hns_snd (i + 1) (by omega)]
      exact (T.stem_edges i (by omega)).map ψ
    left_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.left_edges i hi).map Sum.inl
    right_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.right_edges i hi).map Sum.inl
    center_de := by
      simp only [List.getElem_map, hns_len, hns_last]; exact matchesPair_map Sum.inl T.center_de
    center_ef := by
      simp only [List.getElem_map, hns_len, hns_last]; exact matchesPair_map Sum.inl T.center_ef
    escape_root := by
      simp only [List.getElem_map, hns_len, hns_last, hns_lt 0 (by omega),
        gSet_map S Sum.inl_injective, key_map]
      intro hsub; apply T.escape_root
      intro x hx
      rcases Finset.mem_image.mp (hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)) with ⟨y, hy, hye⟩
      exact (hψ_eq_inl y x hye).2 ▸ hy
    escape_left := by
      simp only [List.length_map, List.getElem_map, hns_len, hns_last,
        gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_left
    escape_right := by
      simp only [List.length_map, List.getElem_map, hns_len, hns_last,
        gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_right
  }
  have hT'_d : T'.d = Sum.inl ∘ T.d := by simp [T', Tripath.d_eq_leftBranch_zero]
  have hT'_e : T'.e = Sum.inl ∘ T.e := by simp [T', Tripath.e_eq_stem_last, hns_len, hns_last]
  have hT'_f : T'.f = Sum.inl ∘ T.f := by simp [T', Tripath.f_eq_rightBranch_zero]
  refine ⟨T', hT'_d, hT'_e, hT'_f, rfl, rfl, hns_len, ?_, ?_, ?_, ?_⟩
  · intro i hi hlt x hx
    simp only [T', hns_len] at hi hlt
    simp only [T', hns_lt i (by omega), key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, -, hye⟩
    have hy := hψ_eq_inl y x hye
    exact hy.2 ▸ hy.1
  · intro x hx
    simp only [T', Tripath.u₀_eq_stem_zero, hns_lt 0 (by omega), key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hye⟩
    have hy' := hψ_eq_inl y x hye
    exact ⟨hy'.2 ▸ hy, hy'.2 ▸ hy'.1⟩
  · intro hf; change ¬MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact hf
  · intro ht; change MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact ht

/-- Starting from a tripath `T` with `c ∈ gSet(T.d, T.e, T.f)` absent from all three terminal keys,
construct a tripath `T'` with an injective embedding `emb : α → β` preserving `(d, e, f)` such that
`emb c` AND every `emb w` with `w ∉ key(T.e)` are absent from `key(u₀) ∪ key(u₁) ∪ key(u₂)`. -/
private theorem exists_escape_outside_key_e {α : Type u} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) {c : α}
    (hc_g : c ∈ gSet S T.d T.e T.f)
    (hc_u0 : c ∉ key S T.u₀) (hc_u1 : c ∉ key S T.u₁) (hc_u2 : c ∉ key S T.u₂) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q) (emb : α → β),
      Function.Injective emb ∧
      T'.d = emb ∘ T.d ∧ T'.e = emb ∘ T.e ∧ T'.f = emb ∘ T.f ∧
      emb c ∉ key S T'.u₀ ∧ emb c ∉ key S T'.u₁ ∧ emb c ∉ key S T'.u₂ ∧
      (∀ w : α, w ∉ key S T.e →
        emb w ∉ key S T'.u₀ ∧ emb w ∉ key S T'.u₁ ∧ emb w ∉ key S T'.u₂) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  -- Step 1: rename non-`key(T.e)` values on `T.stem`
  obtain ⟨T₂, hd2, he2, hf2, hL2, hR2, hSlen2, hS_out2, hu0_sub2, hfork2, htri2⟩ :=
    rename_stem_outside_key_e T
  have hc_g2 : Sum.inl c ∈ gSet S T₂.d T₂.e T₂.f := by
    rw [hd2, he2, hf2, gSet_map S Sum.inl_injective]; exact Finset.mem_image.mpr ⟨c, hc_g, rfl⟩
  have hc_u0_2 : Sum.inl c ∉ key S T₂.u₀ := fun hm => hc_u0 (hu0_sub2 c hm).1
  -- Step 2: truncate `T₂.stem` at `Sum.inl c`
  obtain ⟨T₃, hd3, he3, hf3, hL3, hR3, hS2_3, hc_u0_3, hS_has3, ⟨imax, himax_lt, hS_drop3⟩, -,
      hfork3, htri3⟩ :=
    exists_stem_truncated_at T₂ (P := fun K => Sum.inl c ∈ K)
      (gSet_subset_key_e S T₂.d T₂.e T₂.f hc_g2) hc_u0_2 (fun K hK hsub => hK (hsub hc_g2))
  have hu0_in_e3 : ∀ w : α, Sum.inl w ∈ key S T₃.u₀ → w ∈ key S T.e := by
    intro w hw
    have hu0eq : T₃.u₀ = (T₂.stem[imax]'(by omega)).1 := by
      simp [Tripath.u₀_eq_stem_zero, hS_drop3]
    rw [hu0eq] at hw
    exact hS_out2 imax (by omega) (by omega) w hw
  -- Step 3: refresh `T₃.u₀` so every block of `T₄.stem` has an element outside `key(u₁)`/`key(u₂)`
  obtain ⟨T₄, c₀, hd4, he4, hf4, hL4, hR4, hSlen4, hSkeys4, hc₀_u0, -, hu0_sub4, -,
      hfork4, htri4⟩ := refresh_root_unique htwd T₃ hS2_3
  have hc_g4 : Sum.inl (Sum.inl c) ∈ gSet S T₄.d T₄.e T₄.f := by
    rw [hd4, he4, hf4, gSet_map S Sum.inl_injective]
    exact Finset.mem_image.mpr ⟨Sum.inl c, by rw [hd3, he3, hf3]; exact hc_g2, rfl⟩
  have hc_u0_4 : Sum.inl (Sum.inl c) ∉ key S T₄.u₀ := fun hm => hc_u0_3 (hu0_sub4 _ hm)
  have hu0_in_e4 : ∀ w : α, Sum.inl (Sum.inl w) ∈ key S T₄.u₀ → w ∈ key S T.e := fun w hw =>
    hu0_in_e3 w (hu0_sub4 _ hw)
  have hc_u1_4 : Sum.inl (Sum.inl c) ∉ key S T₄.u₁ := by
    simp only [Tripath.u₁_eq_leftBranch_last, hL4, hL3, hL2, List.length_map, List.getElem_map,
      key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxe⟩
    exact hc_u1 ((Sum.inl.inj (hxe.trans (Sum.inl.inj hye))) ▸ hx)
  -- Step 4: truncate `T₄.leftBranch` at `c₄` and extend left via stem -> `T₅`!
  obtain ⟨T₄', hd4', he4', hf4', hS4', hR4', hc_u1_4', hL_has4', ⟨kL, hkL_le, hL_take4'⟩, -,
      hfork4', htri4'⟩ :=
    exists_left_truncated_at T₄ (P := fun K => Sum.inl (Sum.inl c) ∈ K) hc_u1_4
      (fun K hK hsub => hK (hsub hc_g4))
  have hstem_out4' : ∀ i (hi : i < T₄'.stem.length),
      ∃ x ∈ key S (T₄'.stem[i]).1, x ∉ key S T₄'.u₁ := by
    intro i hi
    simp only [hS4'] at hi ⊢
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨Sum.inr c₀, hc₀_u0, ?_⟩
      simp only [Tripath.u₁_eq_leftBranch_last, hL_take4', List.getElem_take, hL4, List.getElem_map,
        key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
    · refine ⟨Sum.inl (Sum.inl c), ?_, hc_u1_4'⟩
      rw [key_eq_of_keyEq (hSkeys4 i hi (by omega) (by omega)), key_map]
      exact Finset.mem_image.mpr ⟨Sum.inl c, hS_has3 i (by omega) (by omega), rfl⟩
  obtain ⟨T₅, hd5, he5, hf5, hS5, hR5, hu1_sub5, hfork5, htri5⟩ :=
    extend_left_via_stem htwd T₄' (by rw [hS4', hSlen4]; exact hS2_3)
      (gSet_subset_key_e S T₄'.d T₄'.e T₄'.f (by rw [hd4', he4', hf4']; exact hc_g4))
      hc_u1_4' hL_has4' hstem_out4'
  -- Step 5: swap `T₅`, truncate left (= `T₅.rightBranch`) at `c₅`, extend left via stem, unswap!
  have htwd_sw : TwoWayDet q.swap := htwd.swap
  have hc_g5 : Sum.inl (Sum.inl (Sum.inl c)) ∈ gSet S T₅.d T₅.e T₅.f := by
    rw [hd5, he5, hf5, hd4', he4', hf4', gSet_map S Sum.inl_injective]
    exact Finset.mem_image.mpr ⟨Sum.inl (Sum.inl c), hc_g4, rfl⟩
  have hc_u2_5 : Sum.inl (Sum.inl (Sum.inl c)) ∉ key S T₅.u₂ := by
    simp only [Tripath.u₂_eq_rightBranch_last, hR5, hR4', hR4, hR3, hR2, List.length_map,
      List.getElem_map, key_map]
    intro hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, hze⟩
    rcases Finset.mem_image.mp hz with ⟨y, hy, hye⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxe⟩
    exact hc_u2 ((Sum.inl.inj (hxe.trans (Sum.inl.inj (hye.trans (Sum.inl.inj hze))))) ▸ hx)
  have hc_g5s : Sum.inl (Sum.inl (Sum.inl c)) ∈ gSet S T₅.swap.d T₅.swap.e T₅.swap.f := by
    rw [Tripath.swap_d, Tripath.swap_e, Tripath.swap_f, gSet_symm_df]; exact hc_g5
  obtain ⟨T₅s', hd5s', he5s', hf5s', hS5s', hR5s', hc_u1_5s', hL_has5s', ⟨kR, hkR_le, hL_take5s'⟩,
      -, hfork5s', htri5s'⟩ :=
    exists_left_truncated_at T₅.swap (P := fun K => Sum.inl (Sum.inl (Sum.inl c)) ∈ K) hc_u2_5
      (fun K hK hsub => hK (hsub hc_g5s))
  have hstem_out5s' : ∀ i (hi : i < T₅s'.stem.length),
      ∃ x ∈ key S (T₅s'.stem[i]).1, x ∉ key S T₅s'.u₁ := by
    intro i hi
    have hi4 : i < T₄.stem.length := by simpa [hS5s', hS5, hS4'] using hi
    have hst_eq : (T₅s'.stem[i]).1 = Sum.inl ∘ (T₄.stem[i]'hi4).1 := by
      simp [hS5s', hS5, hS4']
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨Sum.inl (Sum.inr c₀), ?_, ?_⟩
      · rw [hst_eq, key_map]; exact Finset.mem_image.mpr ⟨Sum.inr c₀, hc₀_u0, rfl⟩
      · simp only [Tripath.u₁_eq_leftBranch_last, hL_take5s', List.getElem_take,
          Tripath.swap_leftBranch, hR5, hR4', hR4, List.getElem_map, key_map]
        intro hm
        rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
        rcases Finset.mem_image.mp hy with ⟨_, -, hbad⟩
        have := hbad.trans (Sum.inl.inj hye); cases this
    · refine ⟨Sum.inl (Sum.inl (Sum.inl c)), ?_, hc_u1_5s'⟩
      rw [hst_eq, key_map]
      refine Finset.mem_image.mpr ⟨Sum.inl (Sum.inl c), ?_, rfl⟩
      rw [key_eq_of_keyEq (hSkeys4 i hi4 (by omega) (by omega)), key_map]
      exact Finset.mem_image.mpr ⟨Sum.inl c, hS_has3 i (by omega) (by omega), rfl⟩
  obtain ⟨T₆s, hd6s, he6s, hf6s, hS6s, hR6s, hu1_sub6s, hfork6s, htri6s⟩ :=
    extend_left_via_stem htwd_sw T₅s'
      (by simp only [hS5s', Tripath.swap_stem, hS5, hS4', List.length_map, hSlen4]; exact hS2_3)
      (gSet_subset_key_e S T₅s'.d T₅s'.e T₅s'.f (by rw [hd5s', he5s', hf5s']; exact hc_g5s))
      hc_u1_5s' hL_has5s' hstem_out5s'
  have hq_sw : q.swap.swap = q := by cases q; rfl
  let T₆ : Tripath (α := (((α ⊕ α) ⊕ ℕ) ⊕ ((α ⊕ α) ⊕ ℕ)) ⊕
      (((α ⊕ α) ⊕ ℕ) ⊕ ((α ⊕ α) ⊕ ℕ))) q := hq_sw ▸ T₆s.swap
  let emb : α → (((α ⊕ α) ⊕ ℕ) ⊕ ((α ⊕ α) ⊕ ℕ)) ⊕ (((α ⊕ α) ⊕ ℕ) ⊕ ((α ⊕ α) ⊕ ℕ)) :=
    Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  have hemb_inj : Function.Injective emb :=
    Sum.inl_injective.comp (Sum.inl_injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  have hT6_d : T₆.d = emb ∘ T.d := by
    cases q
    change T₆s.f = _
    rw [hf6s, hf5s']
    change Sum.inl ∘ T₅.d = _
    rw [hd5, hd4', hd4, hd3, hd2]; rfl
  have hT6_e : T₆.e = emb ∘ T.e := by
    cases q
    change T₆s.e = _
    rw [he6s, he5s']
    change Sum.inl ∘ T₅.e = _
    rw [he5, he4', he4, he3, he2]; rfl
  have hT6_f : T₆.f = emb ∘ T.f := by
    cases q
    change T₆s.d = _
    rw [hd6s, hd5s']
    change Sum.inl ∘ T₅.f = _
    rw [hf5, hf4', hf4, hf3, hf2]; rfl
  have hT6_u0_sub : ∀ x, Sum.inl (Sum.inl x) ∈ key S T₆.u₀ → x ∈ key S T₄.u₀ := by
    intro x hx
    have hu0 : T₆.u₀ = Sum.inl ∘ (Sum.inl ∘ T₄.u₀) := by
      cases q; change T₆s.u₀ = _; simp [Tripath.u₀_eq_stem_zero, hS6s, hS5s', hS5, hS4']
    rw [hu0, key_map, key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hye⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, hze⟩
    exact (Sum.inl.inj (hze.trans (Sum.inl.inj hye))) ▸ hz
  have hT6_u1_sub : ∀ x, Sum.inl (Sum.inl x) ∈ key S T₆.u₁ → x ∈ key S T₄.u₀ := by
    intro x hx
    have hu1 : T₆.u₁ = Sum.inl ∘ T₅.u₁ := by
      cases q; change T₆s.u₂ = _
      simp [Tripath.u₂_eq_rightBranch_last, Tripath.u₁_eq_leftBranch_last, hR6s, hR5s']
    rw [hu1, key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hye⟩
    have hy' : Sum.inl x ∈ key S T₅.u₁ := (Sum.inl.inj hye) ▸ hy
    have h4' := (hu1_sub5 x hy').1
    simpa [Tripath.u₀_eq_stem_zero, hS4'] using h4'
  have hT6_u2_sub : ∀ x, Sum.inl (Sum.inl x) ∈ key S T₆.u₂ → x ∈ key S T₄.u₀ := by
    intro x hx
    have h1 : Sum.inl x ∈ key S T₅s'.u₀ := by
      cases q; exact (hu1_sub6s (Sum.inl x) hx).1
    have hu0 : T₅s'.u₀ = Sum.inl ∘ T₄.u₀ := by
      simp [Tripath.u₀_eq_stem_zero, hS5s', hS5, hS4']
    rw [hu0, key_map] at h1
    rcases Finset.mem_image.mp h1 with ⟨y, hy, hye⟩
    exact (Sum.inl.inj hye) ▸ hy
  refine ⟨_, inferInstance, T₆, emb, hemb_inj, hT6_d, hT6_e, hT6_f,
    fun hm => hc_u0_4 (hT6_u0_sub _ hm),
    fun hm => hc_u0_4 (hT6_u1_sub _ hm),
    fun hm => hc_u0_4 (hT6_u2_sub _ hm),
    fun w hw => ⟨fun hm => hw (hu0_in_e4 w (hT6_u0_sub _ hm)),
      fun hm => hw (hu0_in_e4 w (hT6_u1_sub _ hm)),
      fun hm => hw (hu0_in_e4 w (hT6_u2_sub _ hm))⟩,
    ?_, ?_⟩
  · intro hf
    have hf5 := hfork5 (hfork4' (hfork4 (hfork3 (hfork2 hf))))
    have hf6s : T₆s.IsForkTripath := hfork6s (hfork5s' (T₅.swap_isForkTripath_iff.mpr hf5))
    cases q; exact T₆s.swap_isForkTripath_iff.mpr hf6s
  · intro ht
    have ht5 := htri5 (htri4' (htri4 (htri3 (htri2 ht))))
    have ht6s : T₆s.IsTriangleTripath := htri6s (htri5s' (T₅.swap_isTriangleTripath_iff.mpr ht5))
    cases q; exact T₆s.swap_isTriangleTripath_iff.mpr ht6s

/-! ### Part 2: Explicit construction for the incomparable sub-key case (`key d, key f ⊆ key e`) -/

private theorem exists_variableNice_incomparable {α : Type u} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) (T : Tripath (α := α) q)
    (hde : key S T.d ⊆ key S T.e) (hfe : key S T.f ⊆ key S T.e)
    (hdf : ¬(key S T.d ⊆ key S T.f)) (hfd : ¬(key S T.f ⊆ key S T.d)) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q),
      T'.VariableNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  have hx₀_ex : ∃ x₀ ∈ key S T.d, x₀ ∉ key S T.f := by
    by_contra h; push Not at h; exact hdf h
  have hz₀_ex : ∃ z₀ ∈ key S T.f, z₀ ∉ key S T.d := by
    by_contra h; push Not at h; exact hfd h
  rcases hx₀_ex with ⟨x₀, hx₀_d, hx₀_nf⟩
  rcases hz₀_ex with ⟨z₀, hz₀_f, hz₀_nd⟩
  have hx₀_e : x₀ ∈ key S T.e := hde hx₀_d
  have hz₀_e : z₀ ∈ key S T.e := hfe hz₀_f
  obtain ⟨vA, hvA_A, hvA_nB⟩ := exists_keyA_not_keyB htwd
  obtain ⟨vB, hvB_B, hvB_nA⟩ := exists_keyB_not_keyA htwd
  rcases T.center_de with ⟨τ_de, hτ_deA, hτ_deB⟩
  rcases T.center_ef with ⟨τ_ef, hτ_efA, hτ_efB⟩
  let γ := α ⊕ (Fin 6 × (α ⊕ ℕ))
  let inl : α → γ := Sum.inl
  let ψ_d : α → γ := fun w => if w ∈ key S T.d then inl w else Sum.inr (0, Sum.inl w)
  let ψ_f : α → γ := fun w => if w ∈ key S T.f then inl w else Sum.inr (1, Sum.inl w)
  let μ_2 : ℕ → γ := fun v => if v ∈ key S q.atomA then inl (τ_ef v) else Sum.inr (2, Sum.inr v)
  let μ_L : ℕ → γ := fun v => if v ∈ key S q.atomA then ψ_d (τ_ef v) else Sum.inr (4, Sum.inr v)
  let μ_R : ℕ → γ := fun v => if v ∈ key S q.atomB then ψ_f (τ_de v) else Sum.inr (5, Sum.inr v)
  let b_c : Fact γ S.arity := μ_2 ∘ q.atomA
  let a_2 : Fact γ S.arity := μ_2 ∘ q.atomB
  let a_L1 : Fact γ S.arity := μ_L ∘ q.atomA
  let u₁' : Fact γ S.arity := μ_L ∘ q.atomB
  let a_R1 : Fact γ S.arity := μ_R ∘ q.atomB
  let u₂' : Fact γ S.arity := μ_R ∘ q.atomA
  -- Key membership & tag separation facts
  have ha2_tag2 : Sum.inr (2, Sum.inr vB) ∈ key S a_2 := by
    rcases Finset.mem_image.mp hvB_B with ⟨i, -, hi⟩
    change q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ = vB at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply, a_2, Function.comp_apply, μ_2, hi, hvB_nA, ↓reduceIte]⟩
  have hψde_tag0 : Sum.inr (0, Sum.inl z₀) ∈ key S (ψ_d ∘ T.e) := by
    rcases Finset.mem_image.mp hz₀_e with ⟨i, -, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply, Function.comp_apply, ψ_d, show T.e _ = z₀ from hi, hz₀_nd,
        ↓reduceIte]⟩
  have hu1_tag4 : Sum.inr (4, Sum.inr vB) ∈ key S u₁' := by
    rcases Finset.mem_image.mp hvB_B with ⟨i, -, hi⟩
    change q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ = vB at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply, u₁', Function.comp_apply, μ_L, hi, hvB_nA, ↓reduceIte]⟩
  have hψfe_tag1 : Sum.inr (1, Sum.inl x₀) ∈ key S (ψ_f ∘ T.e) := by
    rcases Finset.mem_image.mp hx₀_e with ⟨i, -, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply, Function.comp_apply, ψ_f, show T.e _ = x₀ from hi, hx₀_nf,
        ↓reduceIte]⟩
  have hu2_tag5 : Sum.inr (5, Sum.inr vA) ∈ key S u₂' := by
    rcases Finset.mem_image.mp hvA_A with ⟨i, -, hi⟩
    change q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ = vA at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply, u₂', Function.comp_apply, μ_R, hi, hvA_nB, ↓reduceIte]⟩
  have ha2_inl : ∀ w : α, inl w ∈ key S a_2 → w ∈ key S T.f := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, -, hi⟩
    simp only [bkey_apply, a_2, Function.comp_apply, μ_2] at hi
    split_ifs at hi
    have hweq : τ_ef (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = w := Sum.inl.inj hi
    rw [← hweq, hτ_efB _]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hu1_inl : ∀ w : α, inl w ∈ key S u₁' → w ∈ key S T.d ∧ w ∈ key S T.f := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, -, hi⟩
    simp only [bkey_apply, u₁', Function.comp_apply, μ_L] at hi
    split_ifs at hi
    simp only [ψ_d] at hi
    split_ifs at hi with hmem
    have hweq : τ_ef (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = w := Sum.inl.inj hi
    refine ⟨hweq ▸ hmem, ?_⟩
    rw [← hweq, hτ_efB _]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hu2_inl : ∀ w : α, inl w ∈ key S u₂' → w ∈ key S T.d ∧ w ∈ key S T.f := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, -, hi⟩
    simp only [bkey_apply, u₂', Function.comp_apply, μ_R] at hi
    split_ifs at hi
    simp only [ψ_f] at hi
    split_ifs at hi with hmem
    have hweq : τ_de (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = w := Sum.inl.inj hi
    refine ⟨?_, hweq ▸ hmem⟩
    rw [← hweq, hτ_deA _]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hbr := T.isBranching_center
  -- Prove `keys_nodup` for the 8 blocks!
  have htag_sep : ∀ (f₁ f₂ : Fact γ S.arity) (t : Fin 6) (v : α ⊕ ℕ),
      Sum.inr (t, v) ∈ key S f₁ → (∀ i : Fin S.keyArity, bkey S f₂ i ≠ Sum.inr (t, v)) →
      bkey S f₁ ≠ bkey S f₂ := by
    intro f₁ f₂ t v h1 h2 heq
    rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    exact h2 i (heq ▸ hi)
  have hkeys_nd :
      ([bkey S a_2, bkey S (inl ∘ T.e)] ++
       [bkey S (inl ∘ T.d), bkey S (ψ_d ∘ T.e), bkey S u₁'] ++
       [bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂']).Nodup := by
    have hinl_no : ∀ (f : Fact α S.arity) (t : Fin 6) (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S (inl ∘ f) i ≠ Sum.inr (t, v) := fun _ _ _ _ h => by cases h
    have ha2_no : ∀ (t : Fin 6), t ≠ 2 → ∀ (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S a_2 i ≠ Sum.inr (t, v) := by
      intro t ht v i h; simp only [bkey_apply, a_2, Function.comp_apply, μ_2] at h
      split_ifs at h; exact ht (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hψde_no : ∀ (t : Fin 6), t ≠ 0 → ∀ (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S (ψ_d ∘ T.e) i ≠ Sum.inr (t, v) := by
      intro t ht v i h; simp only [bkey_apply, Function.comp_apply, ψ_d] at h
      split_ifs at h; exact ht (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hψfe_no : ∀ (t : Fin 6), t ≠ 1 → ∀ (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S (ψ_f ∘ T.e) i ≠ Sum.inr (t, v) := by
      intro t ht v i h; simp only [bkey_apply, Function.comp_apply, ψ_f] at h
      split_ifs at h; exact ht (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hu1_no : ∀ (t : Fin 6), t ≠ 0 → t ≠ 4 → ∀ (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S u₁' i ≠ Sum.inr (t, v) := by
      intro t ht0 ht4 v i h; simp only [bkey_apply, u₁', Function.comp_apply, μ_L] at h
      split_ifs at h
      · simp only [ψ_d] at h; split_ifs at h; exact ht0 (Prod.mk.inj (Sum.inr.inj h)).1.symm
      · exact ht4 (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hu2_no : ∀ (t : Fin 6), t ≠ 1 → t ≠ 5 → ∀ (v : α ⊕ ℕ) (i : Fin S.keyArity),
        bkey S u₂' i ≠ Sum.inr (t, v) := by
      intro t ht1 ht5 v i h; simp only [bkey_apply, u₂', Function.comp_apply, μ_R] at h
      split_ifs at h
      · simp only [ψ_f] at h; split_ifs at h; exact ht1 (Prod.mk.inj (Sum.inr.inj h)).1.symm
      · exact ht5 (Prod.mk.inj (Sum.inr.inj h)).1.symm
    have hinl_ne : ∀ {x y : Fact α S.arity}, ¬KeyEq S x y → bkey S (inl ∘ x) ≠ bkey S (inl ∘ y) :=
      fun h heq => h (funext fun i => Sum.inl.inj (congrFun heq i))
    have hnd1 : bkey S a_2 ∉ [bkey S (inl ∘ T.e), bkey S (inl ∘ T.d), bkey S (ψ_d ∘ T.e),
        bkey S u₁', bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h)
      · exact htag_sep _ _ 2 _ ha2_tag2 (hinl_no T.e 2 _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hinl_no T.d 2 _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hψde_no 2 (by decide) _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hu1_no 2 (by decide) (by decide) _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hinl_no T.f 2 _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hψfe_no 2 (by decide) _) h
      · exact htag_sep _ _ 2 _ ha2_tag2 (hu2_no 2 (by decide) (by decide) _) h
    have hnd2 : bkey S (inl ∘ T.e) ∉ [bkey S (inl ∘ T.d), bkey S (ψ_d ∘ T.e),
        bkey S u₁', bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h)
      · exact hinl_ne (fun h' => hbr.2.2.1 h'.symm) h
      · exact htag_sep _ _ 0 _ hψde_tag0 (hinl_no T.e 0 _) h.symm
      · exact htag_sep _ _ 4 _ hu1_tag4 (hinl_no T.e 4 _) h.symm
      · exact hinl_ne hbr.2.2.2.1 h
      · exact htag_sep _ _ 1 _ hψfe_tag1 (hinl_no T.e 1 _) h.symm
      · exact htag_sep _ _ 5 _ hu2_tag5 (hinl_no T.e 5 _) h.symm
    have hnd3 : bkey S (inl ∘ T.d) ∉ [bkey S (ψ_d ∘ T.e),
        bkey S u₁', bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · exact htag_sep _ _ 0 _ hψde_tag0 (hinl_no T.d 0 _) h.symm
      · exact htag_sep _ _ 4 _ hu1_tag4 (hinl_no T.d 4 _) h.symm
      · exact hinl_ne hbr.2.2.2.2 h
      · exact htag_sep _ _ 1 _ hψfe_tag1 (hinl_no T.d 1 _) h.symm
      · exact htag_sep _ _ 5 _ hu2_tag5 (hinl_no T.d 5 _) h.symm
    have hnd4 : bkey S (ψ_d ∘ T.e) ∉
        [bkey S u₁', bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h)
      · exact htag_sep _ _ 4 _ hu1_tag4 (hψde_no 4 (by decide) _) h.symm
      · exact htag_sep _ _ 0 _ hψde_tag0 (hinl_no T.f 0 _) h
      · exact htag_sep _ _ 0 _ hψde_tag0 (hψfe_no 0 (by decide) _) h
      · exact htag_sep _ _ 0 _ hψde_tag0 (hu2_no 0 (by decide) (by decide) _) h
    have hnd5 : bkey S u₁' ∉ [bkey S (inl ∘ T.f), bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact htag_sep _ _ 4 _ hu1_tag4 (hinl_no T.f 4 _) h
      · exact htag_sep _ _ 4 _ hu1_tag4 (hψfe_no 4 (by decide) _) h
      · exact htag_sep _ _ 4 _ hu1_tag4 (hu2_no 4 (by decide) (by decide) _) h
    have hnd6 : bkey S (inl ∘ T.f) ∉ [bkey S (ψ_f ∘ T.e), bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact htag_sep _ _ 1 _ hψfe_tag1 (hinl_no T.f 1 _) h.symm
      · exact htag_sep _ _ 5 _ hu2_tag5 (hinl_no T.f 5 _) h.symm
    have hnd7 : bkey S (ψ_f ∘ T.e) ∉ [bkey S u₂'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h; exact htag_sep _ _ 5 _ hu2_tag5 (hψfe_no 5 (by decide) _) h.symm
    exact List.nodup_cons.mpr ⟨hnd1, List.nodup_cons.mpr ⟨hnd2, List.nodup_cons.mpr ⟨hnd3,
      List.nodup_cons.mpr ⟨hnd4, List.nodup_cons.mpr ⟨hnd5, List.nodup_cons.mpr ⟨hnd6,
        List.nodup_cons.mpr ⟨hnd7, List.nodup_singleton _⟩⟩⟩⟩⟩⟩⟩
  have hgSet_eq : gSet S T.d T.e T.f = key S T.e :=
    gSet_eq_key_e_of_incomparable hde hfe hdf hfd
  let T_half : Tripath (α := γ) q := {
    stem := [(a_2, a_2), (inl ∘ T.e, b_c)]
    leftBranch := [(ψ_d ∘ T.d, inl ∘ T.d), (a_L1, ψ_d ∘ T.e), (u₁', u₁')]
    rightBranch := [(ψ_f ∘ T.f, inl ∘ T.f), (a_R1, ψ_f ∘ T.e), (u₂', u₂')]
    stem_len := by simp
    left_len := by simp
    right_len := by simp
    stem_blocks := fun i hi hpos => by
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1
      refine ⟨funext fun j => ?_, fun heq => ?_⟩
      · have hj : q.atomA ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S q.atomA :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, bkey_apply, b_c,
          Function.comp_apply, μ_2, hj, ↓reduceIte]
        exact congrArg inl (hτ_efA _).symm
      · rcases Finset.mem_image.mp (htwd.2.2.2 hvB_B) with ⟨j, -, hj⟩
        have h0 := congrFun heq j
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, b_c, Function.comp_apply, μ_2,
          hj, hvB_nA, ↓reduceIte] at h0
        cases h0
    left_blocks := fun i hi hlt => by
      have hi2 : i < 2 := by simp at hlt; omega
      interval_cases i
      · refine ⟨funext fun j => ?_, fun heq => ?_⟩
        · have hj : T.d ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S T.d :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [List.getElem_cons_zero, bkey_apply, Function.comp_apply, ψ_d, hj, ↓reduceIte]
        · obtain ⟨j, hj⟩ :=
            exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl T.center_de) hz₀_e
          change T.d j = z₀ at hj
          have h0 : ψ_d (T.d j) = inl (T.d j) := congrFun heq j
          rw [hj] at h0
          simp only [ψ_d, hz₀_nd, ↓reduceIte] at h0
          cases h0
      · refine ⟨funext fun j => ?_, fun heq => ?_⟩
        · have hj : q.atomA ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S q.atomA :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, bkey_apply, a_L1,
            Function.comp_apply, μ_L, hj, ↓reduceIte]
          exact congrArg ψ_d (hτ_efA _)
        · rcases Finset.mem_image.mp (htwd.2.2.2 hvB_B) with ⟨j, -, hj⟩
          have h0 := congrFun heq j
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, a_L1, Function.comp_apply,
            μ_L, hj, hvB_nA, ↓reduceIte, ψ_d] at h0
          split_ifs at h0
          exact (by decide : (4 : Fin 6) ≠ 0) (Prod.mk.inj (Sum.inr.inj h0)).1
    right_blocks := fun i hi hlt => by
      have hi2 : i < 2 := by simp at hlt; omega
      interval_cases i
      · refine ⟨funext fun j => ?_, fun heq => ?_⟩
        · have hj : T.f ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S T.f :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [List.getElem_cons_zero, bkey_apply, Function.comp_apply, ψ_f, hj, ↓reduceIte]
        · obtain ⟨j, hj⟩ :=
            exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inr T.center_ef) hx₀_e
          change T.f j = x₀ at hj
          have h0 : ψ_f (T.f j) = inl (T.f j) := congrFun heq j
          rw [hj] at h0
          simp only [ψ_f, hx₀_nf, ↓reduceIte] at h0
          cases h0
      · refine ⟨funext fun j => ?_, fun heq => ?_⟩
        · have hj : q.atomB ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩ ∈ key S q.atomB :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, bkey_apply, a_R1,
            Function.comp_apply, μ_R, hj, ↓reduceIte]
          exact congrArg ψ_f (hτ_deB _)
        · rcases Finset.mem_image.mp (htwd.2.2.1 hvA_A) with ⟨j, -, hj⟩
          have h0 := congrFun heq j
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, a_R1, Function.comp_apply,
            μ_R, hj, hvA_nB, ↓reduceIte, ψ_f] at h0
          split_ifs at h0
          exact (by decide : (5 : Fin 6) ≠ 1) (Prod.mk.inj (Sum.inr.inj h0)).1
    keys_nodup := by simpa using hkeys_nd
    stem_edges := fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact Or.inr ⟨μ_2, fun _ => rfl, fun _ => rfl⟩
    left_edges := fun i hi => by
      have hi2 : i < 2 := by simp at hi; omega
      interval_cases i
      · exact Or.inl (matchesPair_map ψ_d T.center_de)
      · exact Or.inl ⟨μ_L, fun _ => rfl, fun _ => rfl⟩
    right_edges := fun i hi => by
      have hi2 : i < 2 := by simp at hi; omega
      interval_cases i
      · exact Or.inr (matchesPair_map ψ_f T.center_ef)
      · exact Or.inr ⟨μ_R, fun _ => rfl, fun _ => rfl⟩
    center_de := matchesPair_map inl T.center_de
    center_ef := matchesPair_map inl T.center_ef
    escape_root := by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.getElem_cons_zero, List.getElem_cons_succ]
      change ¬gSet S (Sum.inl ∘ T.d) (Sum.inl ∘ T.e) (Sum.inl ∘ T.f) ⊆ key S a_2
      rw [gSet_map S Sum.inl_injective, hgSet_eq]
      intro hsub
      exact hx₀_nf (ha2_inl x₀ (hsub (Finset.mem_image.mpr ⟨x₀, hx₀_e, rfl⟩)))
    escape_left := by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.getElem_cons_zero, List.getElem_cons_succ]
      change ¬gSet S (Sum.inl ∘ T.d) (Sum.inl ∘ T.e) (Sum.inl ∘ T.f) ⊆ key S u₁'
      rw [gSet_map S Sum.inl_injective, hgSet_eq]
      intro hsub
      exact hx₀_nf (hu1_inl x₀ (hsub (Finset.mem_image.mpr ⟨x₀, hx₀_e, rfl⟩))).2
    escape_right := by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        List.getElem_cons_zero, List.getElem_cons_succ]
      change ¬gSet S (Sum.inl ∘ T.d) (Sum.inl ∘ T.e) (Sum.inl ∘ T.f) ⊆ key S u₂'
      rw [gSet_map S Sum.inl_injective, hgSet_eq]
      intro hsub
      exact hx₀_nf (hu2_inl x₀ (hsub (Finset.mem_image.mpr ⟨x₀, hx₀_e, rfl⟩))).2
  }
  -- Now apply `extend_stem_via_left` to `T_half` with `c = inl x₀`!
  have hx0_not_u0 : inl x₀ ∉ key S T_half.u₀ := fun hm => hx₀_nf (ha2_inl x₀ hm)
  have hL_out : ∀ i (hi : i < T_half.leftBranch.length),
      ∃ w ∈ key S (T_half.leftBranch[i]).2, w ∉ key S T_half.u₀ := by
    intro i hi; simp [T_half] at hi
    interval_cases i
    · refine ⟨inl x₀, ?_, hx0_not_u0⟩
      simp only [T_half, List.getElem_cons_zero, key_map, Finset.mem_image]
      exact ⟨x₀, hx₀_d, rfl⟩
    · refine ⟨Sum.inr (0, Sum.inl z₀), hψde_tag0, ?_⟩
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, -, hj⟩
      simp only [T_half, Tripath.u₀_eq_stem_zero, List.getElem_cons_zero, bkey_apply, a_2,
        Function.comp_apply, μ_2] at hj
      split_ifs at hj
      exact (by decide : (2 : Fin 6) ≠ 0) (Prod.mk.inj (Sum.inr.inj hj)).1
    · refine ⟨Sum.inr (4, Sum.inr vB), hu1_tag4, ?_⟩
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, -, hj⟩
      simp only [T_half, Tripath.u₀_eq_stem_zero, List.getElem_cons_zero, bkey_apply, a_2,
        Function.comp_apply, μ_2] at hj
      split_ifs at hj
      exact (by decide : (2 : Fin 6) ≠ 4) (Prod.mk.inj (Sum.inr.inj hj)).1
  obtain ⟨T_fin, hd_f, he_f, hf_f, hL_f, hR_f, -, -, hu0_sub_f, hfork_f, htri_f⟩ :=
    extend_stem_via_left htwd T_half (by simp [T_half]) hx0_not_u0
      (fun i hi hpos => by
        have hi1 : i = 1 := by simp [T_half] at hi; omega
        subst hi1
        simp only [T_half, List.getElem_cons_succ, List.getElem_cons_zero, key_map,
          Finset.mem_image]
        exact ⟨x₀, hx₀_e, rfl⟩)
      hL_out
  have hT_half_fork : T.IsForkTripath → T_half.IsForkTripath := by
    intro hf; change ¬MatchesPair q (inl ∘ T.f) (inl ∘ T.d)
    rw [matchesPair_map_iff Sum.inl_injective]; exact hf
  have hT_half_tri : T.IsTriangleTripath → T_half.IsTriangleTripath := by
    intro ht; change MatchesPair q (inl ∘ T.f) (inl ∘ T.d)
    rw [matchesPair_map_iff Sum.inl_injective]; exact ht
  refine ⟨γ ⊕ γ, inferInstance, T_fin, ?_, fun hf => hfork_f (hT_half_fork hf),
    fun ht => htri_f (hT_half_tri ht)⟩
  refine ⟨Sum.inl (inl x₀), ?_, Sum.inl (inl x₀), ?_, Sum.inl (inl z₀), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_f]
    simp only [T_half, Tripath.d_eq_leftBranch_zero, List.getElem_cons_zero, key_map,
      Finset.mem_image]
    exact ⟨inl x₀, ⟨x₀, hx₀_d, rfl⟩, rfl⟩
  · rw [he_f]
    simp only [T_half, Tripath.e_eq_stem_last, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem_cons_succ, List.getElem_cons_zero, key_map, Finset.mem_image]
    exact ⟨inl x₀, ⟨x₀, hx₀_e, rfl⟩, rfl⟩
  · rw [hf_f]
    simp only [T_half, Tripath.f_eq_rightBranch_zero, List.getElem_cons_zero, key_map,
      Finset.mem_image]
    exact ⟨inl z₀, ⟨z₀, hz₀_f, rfl⟩, rfl⟩
  · intro hm; exact hx₀_nf (hu1_inl x₀ (hu0_sub_f _ hm).1).2
  · simp only [Tripath.u₁_eq_leftBranch_last, hL_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hx₀_nf (hu1_inl x₀ ((Sum.inl.inj hwe) ▸ hw)).2
  · simp only [Tripath.u₂_eq_rightBranch_last, hR_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hx₀_nf (hu2_inl x₀ ((Sum.inl.inj hwe) ▸ hw)).2
  · intro hm; exact hx₀_nf (hu1_inl x₀ (hu0_sub_f _ hm).1).2
  · simp only [Tripath.u₁_eq_leftBranch_last, hL_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hx₀_nf (hu1_inl x₀ ((Sum.inl.inj hwe) ▸ hw)).2
  · simp only [Tripath.u₂_eq_rightBranch_last, hR_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hx₀_nf (hu2_inl x₀ ((Sum.inl.inj hwe) ▸ hw)).2
  · intro hm; exact hz₀_nd (hu1_inl z₀ (hu0_sub_f _ hm).1).1
  · simp only [Tripath.u₁_eq_leftBranch_last, hL_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hz₀_nd (hu1_inl z₀ ((Sum.inl.inj hwe) ▸ hw)).1
  · simp only [Tripath.u₂_eq_rightBranch_last, hR_f, List.length_map, List.getElem_map, key_map]
    intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    exact hz₀_nd (hu2_inl z₀ ((Sum.inl.inj hwe) ▸ hw)).1

/-! ### Part 3: Full `VariableNice` transformation -/

/-- Every tripath of a `TwoWayDet` query can be transformed into a `VariableNice` tripath
preserving fork vs. triangle center type (`Proposition 7.2`, Condition 2). -/
theorem exists_variableNice_of_tripath {α : Type u} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q),
      T'.VariableNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  obtain ⟨β, _, T₁, c, hc_g, hc_u0, hc_u1, hc_u2, hfork1, htri1⟩ :=
    exists_common_gSet_escape htwd T
  by_cases hde : key S T₁.d ⊆ key S T₁.e
  · by_cases hfe : key S T₁.f ⊆ key S T₁.e
    · by_cases hdf : key S T₁.d ⊆ key S T₁.f
      · -- `gSet = key d ⊆ key f ⊆ key e`
        have hc_d : c ∈ key S T₁.d := (gSet_eq_key_d_of_sub_sub hdf hfe) ▸ hc_g
        exact ⟨β, inferInstance, T₁,
          ⟨c, hc_d, c, hde hc_d, c, hdf hc_d, hc_u0, hc_u1, hc_u2, hc_u0, hc_u1, hc_u2,
            hc_u0, hc_u1, hc_u2⟩, hfork1, htri1⟩
      · by_cases hfd : key S T₁.f ⊆ key S T₁.d
        · -- `gSet = key f ⊆ key d ⊆ key e`
          have hc_f : c ∈ key S T₁.f := (gSet_eq_key_f_of_sub_sub hfd hde) ▸ hc_g
          exact ⟨β, inferInstance, T₁,
            ⟨c, hfd hc_f, c, hfe hc_f, c, hc_f, hc_u0, hc_u1, hc_u2, hc_u0, hc_u1, hc_u2,
              hc_u0, hc_u1, hc_u2⟩, hfork1, htri1⟩
        · -- Incomparable sub-keys: use explicit construction!
          obtain ⟨γ, _, T₂, hvn2, hfork2, htri2⟩ :=
            exists_variableNice_incomparable htwd T₁ hde hfe hdf hfd
          exact ⟨γ, inferInstance, T₂, hvn2, fun hf => hfork2 (hfork1 hf),
            fun ht => htri2 (htri1 ht)⟩
    · -- `key d ⊆ key e ∧ ¬(key f ⊆ key e)`: `gSet = key d`
      have hc_d : c ∈ key S T₁.d := (gSet_eq_key_d_of_sub_not_sub hde hfe) ▸ hc_g
      have hz_ex : ∃ z ∈ key S T₁.f, z ∉ key S T₁.e := by
        by_contra h; push Not at h; exact hfe h
      rcases hz_ex with ⟨z, hz_f, hz_ne⟩
      obtain ⟨γ, _, T₂, emb, _, hd2, he2, hf2, hc0, hc1, hc2, hout, hfork2, htri2⟩ :=
        exists_escape_outside_key_e htwd T₁ hc_g hc_u0 hc_u1 hc_u2
      obtain ⟨hz0, hz1, hz2⟩ := hout z hz_ne
      exact ⟨γ, inferInstance, T₂,
        ⟨emb c, by rw [hd2, key_map]; exact Finset.mem_image.mpr ⟨c, hc_d, rfl⟩,
         emb c, by rw [he2, key_map]; exact Finset.mem_image.mpr ⟨c, hde hc_d, rfl⟩,
         emb z, by rw [hf2, key_map]; exact Finset.mem_image.mpr ⟨z, hz_f, rfl⟩,
         hc0, hc1, hc2, hc0, hc1, hc2, hz0, hz1, hz2⟩,
        fun hf => hfork2 (hfork1 hf), fun ht => htri2 (htri1 ht)⟩
  · by_cases hfe : key S T₁.f ⊆ key S T₁.e
    · -- `¬(key d ⊆ key e) ∧ key f ⊆ key e`: `gSet = key f`
      have hc_f : c ∈ key S T₁.f := (gSet_eq_key_f_of_not_sub_sub hde hfe) ▸ hc_g
      have hx_ex : ∃ x ∈ key S T₁.d, x ∉ key S T₁.e := by
        by_contra h; push Not at h; exact hde h
      rcases hx_ex with ⟨x, hx_d, hx_ne⟩
      obtain ⟨γ, _, T₂, emb, _, hd2, he2, hf2, hc0, hc1, hc2, hout, hfork2, htri2⟩ :=
        exists_escape_outside_key_e htwd T₁ hc_g hc_u0 hc_u1 hc_u2
      obtain ⟨hx0, hx1, hx2⟩ := hout x hx_ne
      exact ⟨γ, inferInstance, T₂,
        ⟨emb x, by rw [hd2, key_map]; exact Finset.mem_image.mpr ⟨x, hx_d, rfl⟩,
         emb c, by rw [he2, key_map]; exact Finset.mem_image.mpr ⟨c, hfe hc_f, rfl⟩,
         emb c, by rw [hf2, key_map]; exact Finset.mem_image.mpr ⟨c, hc_f, rfl⟩,
         hx0, hx1, hx2, hc0, hc1, hc2, hc0, hc1, hc2⟩,
        fun hf => hfork2 (hfork1 hf), fun ht => htri2 (htri1 ht)⟩
    · -- `¬(key d ⊆ key e) ∧ ¬(key f ⊆ key e)`: `gSet = key e`
      have hc_e : c ∈ key S T₁.e := gSet_subset_key_e S T₁.d T₁.e T₁.f hc_g
      have hx_ex : ∃ x ∈ key S T₁.d, x ∉ key S T₁.e := by
        by_contra h; push Not at h; exact hde h
      have hz_ex : ∃ z ∈ key S T₁.f, z ∉ key S T₁.e := by
        by_contra h; push Not at h; exact hfe h
      rcases hx_ex with ⟨x, hx_d, hx_ne⟩
      rcases hz_ex with ⟨z, hz_f, hz_ne⟩
      obtain ⟨γ, _, T₂, emb, _, hd2, he2, hf2, hc0, hc1, hc2, hout, hfork2, htri2⟩ :=
        exists_escape_outside_key_e htwd T₁ hc_g hc_u0 hc_u1 hc_u2
      obtain ⟨hx0, hx1, hx2⟩ := hout x hx_ne
      obtain ⟨hz0, hz1, hz2⟩ := hout z hz_ne
      exact ⟨γ, inferInstance, T₂,
        ⟨emb x, by rw [hd2, key_map]; exact Finset.mem_image.mpr ⟨x, hx_d, rfl⟩,
         emb c, by rw [he2, key_map]; exact Finset.mem_image.mpr ⟨c, hc_e, rfl⟩,
         emb z, by rw [hf2, key_map]; exact Finset.mem_image.mpr ⟨z, hz_f, rfl⟩,
         hx0, hx1, hx2, hc0, hc1, hc2, hz0, hz1, hz2⟩,
        fun hf => hfork2 (hfork1 hf), fun ht => htri2 (htri1 ht)⟩

/-! ### Part 4: Conditions 3 & 4 (`VariableNice ∧ SolutionNice → Nice`) -/

private theorem toDatabase_swap {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : T.swap.toDatabase = T.toDatabase :=
  T.swap_toDatabase

private theorem enforcedPairs_swap {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) (a b : Fact α S.arity) :
    (a, b) ∈ T.swap.enforcedPairs ↔ (b, a) ∈ T.enforcedPairs := by
  simp only [Tripath.mem_enforcedPairs_iff, Tripath.swap_stem, Tripath.swap_leftBranch,
    Tripath.swap_rightBranch, Tripath.swap_d, Tripath.swap_e, Tripath.swap_f]
  have hsw : ∀ (l : List (Fact α S.arity × Fact α S.arity)),
      (∃ (i : ℕ) (hi : i + 1 < l.length),
        (a = (l[i]'(by omega)).1 ∧ b = (l[i + 1]'hi).2) ∨
        (a = (l[i + 1]'hi).2 ∧ b = (l[i]'(by omega)).1)) ↔
      (∃ (i : ℕ) (hi : i + 1 < l.length),
        (b = (l[i]'(by omega)).1 ∧ a = (l[i + 1]'hi).2) ∨
        (b = (l[i + 1]'hi).2 ∧ a = (l[i]'(by omega)).1)) := fun l =>
    ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by tauto⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, by tauto⟩⟩
  constructor
  · rintro (h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ((hsw T.stem).mp h)
    · exact Or.inr (Or.inr (Or.inl ((hsw T.rightBranch).mp h)))
    · exact Or.inr (Or.inl ((hsw T.leftBranch).mp h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · rintro (h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ((hsw T.stem).mpr h)
    · exact Or.inr (Or.inr (Or.inl ((hsw T.leftBranch).mpr h)))
    · exact Or.inr (Or.inl ((hsw T.rightBranch).mpr h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem solutionNice_swap_iff {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) : T.swap.SolutionNice ↔ T.SolutionNice := by
  constructor
  · intro hsn a ha b hb hab
    have hres := hsn b (by rw [toDatabase_swap]; exact hb) a (by rw [toDatabase_swap]; exact ha)
      (matchesPair_swap_iff.mpr hab)
    rcases hres with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ((enforcedPairs_swap T b a).mp henf)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · intro hsn a ha b hb hab
    rw [toDatabase_swap] at ha hb
    have hres := hsn b hb a ha (matchesPair_swap_iff.mp hab)
    rcases hres with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ((enforcedPairs_swap T a b).mpr henf)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Helper: every non-terminal fact of `T` has key equal to one of the non-terminal block keys. -/
private theorem nonterminal_key_pred {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {P : Finset α → Prop}
    (hS : ∀ i (hi : i < T.stem.length), 0 < i → P (key S (T.stem[i]).1))
    (hL : ∀ i (hi : i < T.leftBranch.length), i + 1 < T.leftBranch.length →
      P (key S (T.leftBranch[i]).2))
    (hR : ∀ i (hi : i < T.rightBranch.length), i + 1 < T.rightBranch.length →
      P (key S (T.rightBranch[i]).2)) :
    ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ → P (key S a) := by
  intro a ha hne0 hne1 hne2
  rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at ha
  rcases List.mem_append.mp ha with h12 | h3
  · rcases List.mem_append.mp h12 with hstem | hleft
    · cases hs : T.stem with
      | nil => have := T.stem_len; simp [hs] at this
      | cons r rest =>
        rw [Tripath.stemFacts_eq_of_cons T hs] at hstem
        simp only [List.mem_cons, List.mem_flatMap] at hstem
        rcases hstem with rfl | ⟨p, hp, hap⟩
        · exact False.elim (hne0 (by simp [Tripath.u₀_eq_stem_zero, hs]))
        · rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
          have hlt : idx + 1 < T.stem.length := by rw [hs]; simp; omega
          have hpeq : rest[idx] = T.stem[idx + 1]'hlt := by simp [hs]
          rw [hpeq] at hap
          simp only [List.not_mem_nil, or_false] at hap
          rcases hap with rfl | rfl
          · exact hS (idx + 1) hlt (by omega)
          · rw [← key_eq_of_keyEq (T.stem_blocks (idx + 1) hlt (by omega)).1]
            exact hS (idx + 1) hlt (by omega)
    · rcases branchFacts_mem_idx T.leftBranch hleft with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · by_cases hlast : i = T.leftBranch.length - 1
        · subst hlast; exact False.elim (hne1 rfl)
        · exact hL i hi (by omega)
      · rw [key_eq_of_keyEq (T.left_blocks i (by omega) hi).1]
        exact hL i (by omega) hi
  · rcases branchFacts_mem_idx T.rightBranch h3 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · by_cases hlast : i = T.rightBranch.length - 1
      · subst hlast; exact False.elim (hne2 rfl)
      · exact hR i hi (by omega)
    · rw [key_eq_of_keyEq (T.right_blocks i (by omega) hi).1]
      exact hR i (by omega) hi

/-- Helper: a fact `a ∈ T'.toDatabase` after `refresh_left_unique` inherits key-absence of any
element `c` that was absent from every fact of `T` except `u` (where `u` is `T.u₀` or `T.u₂`). -/
private theorem preserve_unique_after_refresh_left {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} {T : Tripath (α := α) q} {T' : Tripath (α := α ⊕ ℕ) q}
    (hS : T'.stem = T.stem.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2))
    (hR : T'.rightBranch = T.rightBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2))
    (hLlen : T'.leftBranch.length = T.leftBranch.length)
    (hLkeys : ∀ i (hi : i < T'.leftBranch.length) (hi' : i < T.leftBranch.length),
      i + 1 < T'.leftBranch.length →
      bkey S (T'.leftBranch[i]).2 = bkey S (Sum.inl ∘ (T.leftBranch[i]).2))
    (hu1_sub : ∀ x : α, Sum.inl x ∈ key S T'.u₁ → x ∈ key S T.u₁)
    {u : Fact α S.arity} {c : α}
    (hu_not_L : ∀ i (hi : i < T.leftBranch.length), (T.leftBranch[i]).2 ≠ u)
    (hc_uniq : ∀ a ∈ T.toDatabase, a ≠ u → c ∉ key S a) :
    ∀ a ∈ T'.toDatabase, a ≠ Sum.inl ∘ u → Sum.inl c ∉ key S a := by
  intro a ha hne hm
  rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at ha
  rcases List.mem_append.mp ha with h12 | h3
  · rcases List.mem_append.mp h12 with hstem | hleft
    · rw [stemFacts_map (T := T) (T' := T') Sum.inl hS] at hstem
      rcases List.mem_map.mp hstem with ⟨a0, ha0, rfl⟩
      rw [key_map] at hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
      have ha0_db : a0 ∈ T.toDatabase := by
        rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset]
        exact List.mem_append_left _ (List.mem_append_left _ ha0)
      exact hc_uniq a0 ha0_db (fun heq => hne (heq ▸ rfl)) ((Sum.inl.inj hxe) ▸ hx)
    · rcases branchFacts_mem_idx T'.leftBranch hleft with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · by_cases hlast : i = T'.leftBranch.length - 1
        · subst hlast
          have hc_u1 : c ∈ key S T.u₁ := hu1_sub c hm
          exact hc_uniq T.u₁ T.u₁_mem_toDatabase
            (hu_not_L (T.leftBranch.length - 1) (by have := T.left_len; omega)) hc_u1
        · rw [key_eq_of_keyEq (hLkeys i hi (by omega) (by omega)), key_map] at hm
          rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
          have hmem : (T.leftBranch[i]'(by omega)).2 ∈ T.toDatabase := by
            rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset]
            exact List.mem_append_left _ (List.mem_append_right _
              (Tripath.mem_branchFacts_snd _ i (by omega)))
          exact hc_uniq _ hmem (hu_not_L i (by omega)) ((Sum.inl.inj hxe) ▸ hx)
      · rw [key_eq_of_keyEq (T'.left_blocks i (by omega) hi).1,
          key_eq_of_keyEq (hLkeys i (by omega) (by omega) hi), key_map] at hm
        rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
        have hmem : (T.leftBranch[i]'(by omega)).2 ∈ T.toDatabase := by
          rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset]
          exact List.mem_append_left _ (List.mem_append_right _
            (Tripath.mem_branchFacts_snd _ i (by omega)))
        exact hc_uniq _ hmem (hu_not_L i (by omega)) ((Sum.inl.inj hxe) ▸ hx)
  · rw [hR, Tripath.branchFacts_map] at h3
    rcases List.mem_map.mp h3 with ⟨a0, ha0, rfl⟩
    rw [key_map] at hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
    have ha0_db : a0 ∈ T.toDatabase := by
      rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset]; exact List.mem_append_right _ ha0
    exact hc_uniq a0 ha0_db (fun heq => hne (heq ▸ rfl)) ((Sum.inl.inj hxe) ▸ hx)

/-- Every `VariableNice` and `SolutionNice` tripath of a `TwoWayDet` query can be transformed into
a `Nice` tripath (satisfying Conditions 1–4 of `Proposition 7.2`), preserving fork vs. triangle
center type. -/
theorem exists_nice_of_variableNice_solutionNice {α : Type u} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) (T : Tripath (α := α) q)
    (hvn : T.VariableNice) (hsn : T.SolutionNice) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q),
      T'.Nice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  rcases hvn with ⟨x, hx_d, y, hy_e, z, hz_f, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
  let P : Finset α → Prop := fun K => x ∈ K ∨ y ∈ K ∨ z ∈ K
  have hP_esc : ∀ K, ¬P K → ¬(gSet S T.d T.e T.f ⊆ K) := by
    intro K hK hsub
    rcases gSet_mem_triple S T.d T.e T.f with h | h | h
    · exact hK (Or.inl (hsub (h ▸ hx_d)))
    · exact hK (Or.inr (Or.inl (hsub (h ▸ hy_e))))
    · exact hK (Or.inr (Or.inr (hsub (h ▸ hz_f))))
  -- Condition 3: truncate stem, leftBranch, rightBranch at `P`
  obtain ⟨T₁, hd1, he1, hf1, hL1, hR1, hS2_1, hPu0_1, hS_P1, -, hsn1, hfork1, htri1⟩ :=
    exists_stem_truncated_at T (P := P) (Or.inr (Or.inl hy_e))
      (by simp [P, hx0, hy0, hz0]) hP_esc
  have hP_esc1 : ∀ K, ¬P K → ¬(gSet S T₁.d T₁.e T₁.f ⊆ K) := by
    rw [hd1, he1, hf1]; exact hP_esc
  obtain ⟨T₂, hd2, he2, hf2, hS2, hR2, hPu1_2, hL_P2, -, hsn2, hfork2, htri2⟩ :=
    exists_left_truncated_at T₁ (P := P)
      (by
        have hu1 : T₁.u₁ = T.u₁ := by simp [Tripath.u₁_eq_leftBranch_last, hL1]
        rw [hu1]; rintro (h | h | h)
        · exact hx1 h
        · exact hy1 h
        · exact hz1 h) hP_esc1
  have htwd_sw : TwoWayDet q.swap := htwd.swap
  have hP_esc2s : ∀ K, ¬P K → ¬(gSet S T₂.swap.d T₂.swap.e T₂.swap.f ⊆ K) := by
    rw [Tripath.swap_d, Tripath.swap_e, Tripath.swap_f, gSet_symm_df, hd2, he2, hf2, hd1, he1, hf1]
    exact hP_esc
  obtain ⟨T₃s, hd3s, he3s, hf3s, hS3s, hR3s, hPu1_3s, hL_P3s, -, hsn3s, hfork3s, htri3s⟩ :=
    exists_left_truncated_at T₂.swap (P := P)
      (by
        have hu2 : T₂.swap.u₁ = T.u₂ := by simp [Tripath.u₂_eq_rightBranch_last, hR2, hR1]
        rw [hu2]; rintro (h | h | h)
        · exact hx2 h
        · exact hy2 h
        · exact hz2 h) hP_esc2s
  have hq_sw : q.swap.swap = q := by cases q; rfl
  let T₃ : Tripath (α := α) q := hq_sw ▸ T₃s.swap
  have hT3_d : T₃.d = T.d := by
    cases q; change T₃s.f = _; rw [hf3s]; change T₂.d = _; rw [hd2, hd1]
  have hT3_e : T₃.e = T.e := by
    cases q; change T₃s.e = _; rw [he3s]; change T₂.e = _; rw [he2, he1]
  have hT3_f : T₃.f = T.f := by
    cases q; change T₃s.d = _; rw [hd3s]; change T₂.f = _; rw [hf2, hf1]
  have hT3_sn : T₃.SolutionNice := by
    have h1 : T₂.swap.SolutionNice := (solutionNice_swap_iff T₂).mpr (hsn2 (hsn1 hsn))
    have h2 : T₃s.SolutionNice := hsn3s h1
    cases q; exact (solutionNice_swap_iff T₃s).mpr h2
  have hT3_S : T₃.stem = T₁.stem := by cases q; exact hS3s.trans hS2
  have hT3_L : T₃.leftBranch = T₂.leftBranch := by cases q; exact hR3s
  have hT3_Pu0 : ¬P (key S T₃.u₀) := by simp only [Tripath.u₀_eq_stem_zero, hT3_S]; exact hPu0_1
  have hT3_Pu1 : ¬P (key S T₃.u₁) := by
    simp only [Tripath.u₁_eq_leftBranch_last, hT3_L]; exact hPu1_2
  have hT3_Pu2 : ¬P (key S T₃.u₂) := by cases q; exact hPu1_3s
  have hT3_S2 : 2 ≤ T₃.stem.length := by rw [hT3_S]; exact hS2_1
  have hT3_L2 : 2 ≤ T₃.leftBranch.length := by
    have hlen := T₃.left_len
    by_contra hlt
    have heq : T₃.leftBranch.length = 1 := by omega
    have hu1d : T₃.u₁ = T₃.d := by
      simp [Tripath.u₁_eq_leftBranch_last, Tripath.d_eq_leftBranch_zero, heq]
    exact hT3_Pu1 (Or.inl (by rw [hu1d, hT3_d]; exact hx_d))
  have hT3_R2 : 2 ≤ T₃.rightBranch.length := by
    have hlen := T₃.right_len
    by_contra hlt
    have heq : T₃.rightBranch.length = 1 := by omega
    have hu2f : T₃.u₂ = T₃.f := by
      simp [Tripath.u₂_eq_rightBranch_last, Tripath.f_eq_rightBranch_zero, heq]
    exact hT3_Pu2 (Or.inr (Or.inr (by rw [hu2f, hT3_f]; exact hz_f)))
  have hT3_S_P : ∀ i (hi : i < T₃.stem.length), 0 < i → P (key S (T₃.stem[i]).1) := by
    simpa [hT3_S] using hS_P1
  have hT3_L_P : ∀ i (hi : i < T₃.leftBranch.length), i + 1 < T₃.leftBranch.length →
      P (key S (T₃.leftBranch[i]).2) := by
    simpa [hT3_L] using hL_P2
  have hT3_R_P : ∀ i (hi : i < T₃.rightBranch.length), i + 1 < T₃.rightBranch.length →
      P (key S (T₃.rightBranch[i]).2) := by
    cases q; exact hL_P3s
  -- Condition 4: refresh root -> T₄, refresh left -> T₅, refresh right (via swap) -> T₆!
  obtain ⟨T₄, c₀, hd4, he4, hf4, hL4, hR4, hSlen4, hSkeys4, hc₀_u0, hc₀_uniq, hu0_sub4,
      hsn4, hfork4, htri4⟩ := refresh_root_unique htwd T₃ hT3_S2
  obtain ⟨T₅, c₁, hd5, he5, hf5, hS5, hR5, hLlen5, hLkeys5, hc₁_u1, hc₁_uniq, hu1_sub5,
      hsn5, hfork5, htri5⟩ :=
    refresh_left_unique htwd T₄ (by simp only [hL4, List.length_map]; exact hT3_L2)
  obtain ⟨T₆s, c₂, hd6s, he6s, hf6s, hS6s, hR6s, hLlen6s, hLkeys6s, hc₂_u1s, hc₂_uniqs, hu1_sub6s,
      hsn6s, hfork6s, htri6s⟩ :=
    refresh_left_unique htwd_sw T₅.swap
      (by simp only [Tripath.swap_leftBranch, hR5, hR4, List.length_map]; exact hT3_R2)
  let T₆ : Tripath (α := ((α ⊕ ℕ) ⊕ ℕ) ⊕ ℕ) q := hq_sw ▸ T₆s.swap
  let emb : α → ((α ⊕ ℕ) ⊕ ℕ) ⊕ ℕ := Sum.inl ∘ Sum.inl ∘ Sum.inl
  have hT6_d : T₆.d = emb ∘ T.d := by
    cases q; change T₆s.f = _; rw [hf6s]; change Sum.inl ∘ T₅.d = _
    rw [hd5, hd4, hT3_d]; rfl
  have hT6_e : T₆.e = emb ∘ T.e := by
    cases q; change T₆s.e = _; rw [he6s]; change Sum.inl ∘ T₅.e = _
    rw [he5, he4, hT3_e]; rfl
  have hT6_f : T₆.f = emb ∘ T.f := by
    cases q; change T₆s.d = _; rw [hd6s]; change Sum.inl ∘ T₅.f = _
    rw [hf5, hf4, hT3_f]; rfl
  have hT6_sn : T₆.SolutionNice := by
    have h5 : T₅.SolutionNice := hsn5 (hsn4 hT3_sn)
    have h6s : T₆s.SolutionNice := hsn6s ((solutionNice_swap_iff T₅).mpr h5)
    cases q; exact (solutionNice_swap_iff T₆s).mpr h6s
  -- Uniqueness of `c₀`, `c₁`, `c₂` in `T₆`!
  have hc₀_uniq5 : ∀ a ∈ T₅.toDatabase, a ≠ T₅.u₀ → Sum.inl (Sum.inr c₀) ∉ key S a := by
    have hu0_5 : T₅.u₀ = Sum.inl ∘ T₄.u₀ := by simp [Tripath.u₀_eq_stem_zero, hS5]
    rw [hu0_5]
    apply preserve_unique_after_refresh_left hS5 hR5 hLlen5 hLkeys5 hu1_sub5 _ hc₀_uniq
    intro i hi heq
    have hnd := T₄.keys_nodup; rw [List.nodup_append, List.nodup_append] at hnd
    have h0 : bkey S T₄.u₀ ∈ T₄.stem.map fun p => bkey S p.1 :=
      List.mem_map.mpr ⟨T₄.stem[0]'(by have := T₄.stem_len; omega), List.getElem_mem _, rfl⟩
    have hL : bkey S (T₄.leftBranch[i]).2 ∈ T₄.leftBranch.map fun p => bkey S p.2 :=
      List.mem_map.mpr ⟨T₄.leftBranch[i], List.getElem_mem _, rfl⟩
    exact hnd.1.2.2 _ h0 _ hL (congrArg (bkey S) heq).symm
  have hc₀_uniq6 : ∀ a ∈ T₆.toDatabase, a ≠ T₆.u₀ → Sum.inl (Sum.inl (Sum.inr c₀)) ∉ key S a := by
    have hres := preserve_unique_after_refresh_left hS6s hR6s hLlen6s hLkeys6s hu1_sub6s
      (u := T₅.swap.u₀) (c := Sum.inl (Sum.inr c₀))
      (fun i hi heq => by
        have hnd := T₅.swap.keys_nodup; rw [List.nodup_append, List.nodup_append] at hnd
        have h0 : bkey S T₅.swap.u₀ ∈ T₅.swap.stem.map fun p => bkey S p.1 :=
          List.mem_map.mpr ⟨T₅.swap.stem[0]'(by have := T₅.swap.stem_len; omega),
            List.getElem_mem _, rfl⟩
        have hL : bkey S (T₅.swap.leftBranch[i]).2 ∈ T₅.swap.leftBranch.map fun p => bkey S p.2 :=
          List.mem_map.mpr ⟨T₅.swap.leftBranch[i], List.getElem_mem _, rfl⟩
        exact hnd.1.2.2 _ h0 _ hL (congrArg (bkey S) heq).symm)
      (fun a ha hne => hc₀_uniq5 a (by rwa [toDatabase_swap] at ha) hne)
    intro a ha hne
    have ha' : a ∈ T₆s.toDatabase := by cases q; rw [← toDatabase_swap T₆s]; exact ha
    have hu0' : T₆.u₀ = Sum.inl ∘ T₅.swap.u₀ := by
      cases q; change T₆s.u₀ = _; simp [Tripath.u₀_eq_stem_zero, hS6s]
    exact hres a ha' (hu0' ▸ hne)
  have hc₁_uniq6 : ∀ a ∈ T₆.toDatabase, a ≠ T₆.u₁ → Sum.inl (Sum.inr c₁) ∉ key S a := by
    have hres := preserve_unique_after_refresh_left hS6s hR6s hLlen6s hLkeys6s hu1_sub6s
      (u := T₅.u₁) (c := Sum.inr c₁)
      (fun i hi heq => by
        have hnd := T₅.keys_nodup; rw [List.nodup_append, List.nodup_append] at hnd
        have hL : bkey S T₅.u₁ ∈ T₅.leftBranch.map fun p => bkey S p.2 :=
          List.mem_map.mpr ⟨T₅.leftBranch[T₅.leftBranch.length - 1]'(by have := T₅.left_len; omega),
            List.getElem_mem _, rfl⟩
        have hR : bkey S (T₅.rightBranch[i]).2 ∈ T₅.rightBranch.map fun p => bkey S p.2 :=
          List.mem_map.mpr ⟨T₅.rightBranch[i], List.getElem_mem _, rfl⟩
        exact hnd.2.2 _ (List.mem_append_right _ hL) _ hR (congrArg (bkey S) heq).symm)
      (fun a ha hne => hc₁_uniq a (by rwa [toDatabase_swap] at ha) hne)
    intro a ha hne
    have ha' : a ∈ T₆s.toDatabase := by cases q; rw [← toDatabase_swap T₆s]; exact ha
    have hu1' : T₆.u₁ = Sum.inl ∘ T₅.u₁ := by
      cases q; change T₆s.u₂ = _
      simp [Tripath.u₂_eq_rightBranch_last, Tripath.u₁_eq_leftBranch_last, hR6s]
    exact hres a ha' (hu1' ▸ hne)
  have hc₂_uniq6 : ∀ a ∈ T₆.toDatabase, a ≠ T₆.u₂ → Sum.inr c₂ ∉ key S a := by
    intro a ha hne
    have ha' : a ∈ T₆s.toDatabase := by cases q; rw [← toDatabase_swap T₆s]; exact ha
    have hu2' : T₆.u₂ = T₆s.u₁ := by cases q; rfl
    exact hc₂_uniqs a ha' (hu2' ▸ hne)
  -- Non-terminal `P` preservation in `T₆`!
  have hT6_P_nonterm : ∀ a ∈ T₆.toDatabase, a ≠ T₆.u₀ → a ≠ T₆.u₁ → a ≠ T₆.u₂ →
      emb x ∈ key S a ∨ emb y ∈ key S a ∨ emb z ∈ key S a := by
    have hP_emb : ∀ (K : Finset α), P K →
        emb x ∈ K.image emb ∨ emb y ∈ K.image emb ∨ emb z ∈ K.image emb := by
      intro K hK
      rcases hK with hx | hy | hz
      · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
    apply nonterminal_key_pred T₆ (P := fun K => emb x ∈ K ∨ emb y ∈ K ∨ emb z ∈ K)
    · intro i hi hpos
      have hkeq : bkey S (T₆.stem[i]).1 = bkey S (emb ∘ (T₃.stem[i]'(by
          have : T₆.stem.length = T₃.stem.length := by
            cases q; simp [T₆, hS6s, hS5, hSlen4]
          omega)).1) := by
        have hi4 : i < T₄.stem.length := by
          have : T₆.stem.length = T₄.stem.length := by
            cases q; simp [T₆, hS6s, hS5]
          omega
        have hs6 : (T₆.stem[i]).1 = Sum.inl ∘ (Sum.inl ∘ (T₄.stem[i]'hi4).1) := by
          cases q; simp [T₆, hS6s, hS5]
        rw [hs6]
        funext j
        exact congrArg (Sum.inl ∘ Sum.inl) (congrFun (hSkeys4 i hi4 (by omega) hpos) j)
      rw [key_eq_of_keyEq hkeq, key_map]
      exact hP_emb _ (hT3_S_P i _ hpos)
    · intro i hi hlt
      have hlen5 : T₆.leftBranch.length = T₅.leftBranch.length := by
        cases q; simp [T₆, hR6s]
      have hlen3 : T₅.leftBranch.length = T₃.leftBranch.length := by simp [hLlen5, hL4]
      have hkeq : bkey S (T₆.leftBranch[i]).2 = bkey S (emb ∘ (T₃.leftBranch[i]'(by omega)).2) := by
        have hL6 : (T₆.leftBranch[i]).2 = Sum.inl ∘ (T₅.leftBranch[i]'(by omega)).2 := by
          cases q; simp [T₆, hR6s]
        rw [hL6]
        funext j
        have h54 := congrFun (hLkeys5 i (by omega) (by rw [hL4]; simp; omega) (by omega)) j
        have h43 : (T₄.leftBranch[i]'(by rw [hL4]; simp; omega)).2 =
            Sum.inl ∘ (T₃.leftBranch[i]'(by omega)).2 := by simp [hL4]
        simp only [bkey_apply, Function.comp_apply] at h54 ⊢
        rw [h54, h43]; rfl
      rw [key_eq_of_keyEq hkeq, key_map]
      exact hP_emb _ (hT3_L_P i _ (by omega))
    · intro i hi hlt
      have hlen6 : T₆.rightBranch.length = T₆s.leftBranch.length := by cases q; rfl
      have hlen3 : T₆s.leftBranch.length = T₃.rightBranch.length := by
        simp [hLlen6s, hR5, hR4]
      have hkeq :
          bkey S (T₆.rightBranch[i]).2 = bkey S (emb ∘ (T₃.rightBranch[i]'(by omega)).2) := by
        have h6s := hLkeys6s i (by omega) (by simp [hR5, hR4]; omega) (by omega)
        have h6eq : (T₆.rightBranch[i]).2 = (T₆s.leftBranch[i]'(by omega)).2 := by cases q; rfl
        rw [h6eq, h6s]
        funext j
        simp [hR5, hR4, bkey_apply, emb]
      rw [key_eq_of_keyEq hkeq, key_map]
      exact hP_emb _ (hT3_R_P i _ (by omega))
  -- Terminal absence of `emb x, emb y, emb z` in `T₆`!
  have hu0_6_sub : ∀ w : α, emb w ∈ key S T₆.u₀ → w ∈ key S T₃.u₀ := by
    intro w hw
    have hu0 : T₆.u₀ = Sum.inl ∘ (Sum.inl ∘ T₄.u₀) := by
      cases q; change T₆s.u₀ = _; simp [Tripath.u₀_eq_stem_zero, hS6s, hS5]
    rw [hu0, key_map, key_map] at hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, hae⟩
    rcases Finset.mem_image.mp ha with ⟨b, hb, hbe⟩
    exact hu0_sub4 w ((Sum.inl.inj (hbe.trans (Sum.inl.inj hae))) ▸ hb)
  have hu1_6_sub : ∀ w : α, emb w ∈ key S T₆.u₁ → w ∈ key S T₃.u₁ := by
    intro w hw
    have hu1 : T₆.u₁ = Sum.inl ∘ T₅.u₁ := by
      cases q; change T₆s.u₂ = _
      simp [Tripath.u₂_eq_rightBranch_last, Tripath.u₁_eq_leftBranch_last, hR6s]
    rw [hu1, key_map] at hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, hae⟩
    have hae' : a = Sum.inl (Sum.inl w) := Sum.inl.inj hae
    subst hae'
    have ha4 : Sum.inl w ∈ key S T₄.u₁ := hu1_sub5 (Sum.inl w) ha
    simp only [Tripath.u₁_eq_leftBranch_last, hL4, List.length_map, List.getElem_map,
      key_map] at ha4
    rcases Finset.mem_image.mp ha4 with ⟨b, hb, hbe⟩
    exact (Sum.inl.inj hbe) ▸ hb
  have hu2_6_sub : ∀ w : α, emb w ∈ key S T₆.u₂ → w ∈ key S T₃.u₂ := by
    intro w hw
    have h5 : Sum.inl (Sum.inl w) ∈ key S T₅.swap.u₁ := by
      cases q; exact hu1_sub6s (Sum.inl (Sum.inl w)) hw
    simp only [Tripath.swap_u₁, Tripath.u₂_eq_rightBranch_last, hR5, hR4, List.length_map,
      List.getElem_map, key_map] at h5
    rcases Finset.mem_image.mp h5 with ⟨a, ha, hae⟩
    rcases Finset.mem_image.mp ha with ⟨b, hb, hbe⟩
    exact (Sum.inl.inj (hbe.trans (Sum.inl.inj hae))) ▸ hb
  refine ⟨_, inferInstance, T₆, ?_, ?_, ?_⟩
  · refine ⟨emb x, by rw [hT6_d, key_map]; exact Finset.mem_image.mpr ⟨x, hx_d, rfl⟩,
      emb y, by rw [hT6_e, key_map]; exact Finset.mem_image.mpr ⟨y, hy_e, rfl⟩,
      emb z, by rw [hT6_f, key_map]; exact Finset.mem_image.mpr ⟨z, hz_f, rfl⟩,
      fun hm => hT3_Pu0 (Or.inl (hu0_6_sub x hm)),
      fun hm => hT3_Pu1 (Or.inl (hu1_6_sub x hm)),
      fun hm => hT3_Pu2 (Or.inl (hu2_6_sub x hm)),
      fun hm => hT3_Pu0 (Or.inr (Or.inl (hu0_6_sub y hm))),
      fun hm => hT3_Pu1 (Or.inr (Or.inl (hu1_6_sub y hm))),
      fun hm => hT3_Pu2 (Or.inr (Or.inl (hu2_6_sub y hm))),
      fun hm => hT3_Pu0 (Or.inr (Or.inr (hu0_6_sub z hm))),
      fun hm => hT3_Pu1 (Or.inr (Or.inr (hu1_6_sub z hm))),
      fun hm => hT3_Pu2 (Or.inr (Or.inr (hu2_6_sub z hm))),
      hT6_sn, hT6_P_nonterm,
      ⟨Sum.inl (Sum.inl (Sum.inr c₀)), by
        have hu0 : T₆.u₀ = Sum.inl ∘ (Sum.inl ∘ T₄.u₀) := by
          cases q; change T₆s.u₀ = _; simp [Tripath.u₀_eq_stem_zero, hS6s, hS5]
        rw [hu0, key_map, key_map]
        exact Finset.mem_image.mpr ⟨Sum.inl (Sum.inr c₀),
          Finset.mem_image.mpr ⟨Sum.inr c₀, hc₀_u0, rfl⟩, rfl⟩,
        hc₀_uniq6⟩,
      ⟨Sum.inl (Sum.inr c₁), by
        have hu1 : T₆.u₁ = Sum.inl ∘ T₅.u₁ := by
          cases q; change T₆s.u₂ = _
          simp [Tripath.u₂_eq_rightBranch_last, Tripath.u₁_eq_leftBranch_last, hR6s]
        rw [hu1, key_map]; exact Finset.mem_image.mpr ⟨Sum.inr c₁, hc₁_u1, rfl⟩,
        hc₁_uniq6⟩,
      ⟨Sum.inr c₂, by cases q; exact hc₂_u1s, hc₂_uniq6⟩⟩
  · intro hf
    have hf3 : T₃.IsForkTripath := by
      have hf2 := hfork2 (hfork1 hf)
      have hf3s : T₃s.IsForkTripath := hfork3s (T₂.swap_isForkTripath_iff.mpr hf2)
      cases q; exact T₃s.swap_isForkTripath_iff.mpr hf3s
    have hf5 := hfork5 (hfork4 hf3)
    have hf6s : T₆s.IsForkTripath := hfork6s (T₅.swap_isForkTripath_iff.mpr hf5)
    cases q; exact T₆s.swap_isForkTripath_iff.mpr hf6s
  · intro ht
    have ht3 : T₃.IsTriangleTripath := by
      have ht2 := htri2 (htri1 ht)
      have ht3s : T₃s.IsTriangleTripath := htri3s (T₂.swap_isTriangleTripath_iff.mpr ht2)
      cases q; exact T₃s.swap_isTriangleTripath_iff.mpr ht3s
    have ht5 := htri5 (htri4 ht3)
    have ht6s : T₆s.IsTriangleTripath := htri6s (T₅.swap_isTriangleTripath_iff.mpr ht5)
    cases q; exact T₆s.swap_isTriangleTripath_iff.mpr ht6s

end Papers.arxiv_2309_12059
