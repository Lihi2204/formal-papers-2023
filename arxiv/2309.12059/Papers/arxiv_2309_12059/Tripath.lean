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

public import Papers.arxiv_2309_12059.TripathDetour
public import Papers.arxiv_2309_12059.TripathSplice
public import Papers.arxiv_2309_12059.TripathVarNice
public import Papers.arxiv_2309_12059.ForkHardness
public import Papers.arxiv_2309_12059.TriangleLowerBound
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Nice tripaths (`Proposition 7.2`), `coNP`-hardness, and `Cert_k` lower bound

This module combines the variable-niceness construction (`TripathVarNice`), the `GF(2)` key-linear
`BA`-start detours (`TripathDetour`), and the universal 3-edge zig-zag splice (`TripathSplice`) to
prove `Proposition 7.2` in full generality, yielding unconditional `Theorem 9.1` and `Theorem 10.1`.

## Main results

* `exists_variableNice_solutionNice_of_tripath`: every tripath of a `TwoWayDet` query transforms
  into a `VariableNice ∧ SolutionNice` tripath preserving fork vs. triangle center type.
* `prop_nice_tripath`: `Proposition 7.2` (`main.tex:805-809`) — every tripath of a `TwoWayDet`
  query yields a `Nice` tripath over `ℕ` preserving fork vs. triangle center type.
* `theorem_conp_hardness`: `Theorem 9.1` (`main.tex:946-950`) — if `q` is `TwoWayDet` and admits
  a fork-tripath, then `CertainLang q` is `coNP`-complete.
* `thm_triangle_tripath_lower_bound`: `Theorem 10.1` (`main.tex:1053-1056`) — if `q` is
  `TwoWayDet` and admits a triangle-tripath, then `CertainLang q ≠ CertKLang q k` for all `k`.
-/

public section

namespace Papers.arxiv_2309_12059

open Cslib.Complexity

/-! ### Full `VariableNice ∧ SolutionNice`, transport to `ℕ`, and `Proposition 7.2` -/

/-- Under `SAL q`, every `VariableNice` tripath transforms into a `VariableNice ∧ SolutionNice`
tripath preserving fork vs. triangle center type. -/
private theorem exists_variableNice_solutionNice_of_sal.{u} {α : Type u} [DecidableEq α]
    {S : Schema} {q : Query S} (htwd : TwoWayDet q) (hsal : SAL q)
    (T : Tripath (α := α) q) (hvn : T.VariableNice) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q),
      T'.VariableNice ∧ T'.SolutionNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  obtain ⟨T₁, hvn1, hba_s1, hfork1, htri1⟩ := make_stem_ba_start htwd T hvn
  obtain ⟨T₂, hvn2, hba_s2, hba_r2, hfork2, htri2⟩ := make_right_ba_start htwd T₁ hvn1 hba_s1
  by_cases htriT : T₂.IsTriangleTripath
  · obtain ⟨T₃, hvn3, htri3, hba_s3, hba_r3, hba_l3⟩ :=
      make_left_ba_start_triangle htwd T₂ hvn2 htriT hba_s2 hba_r2
    obtain ⟨T₄, hvn4, hsn4, hfork4, htri4⟩ :=
      exists_variableNice_solutionNice_of_sal_ba_starts htwd hsal T₃ hvn3 hba_s3 hba_r3
        (fun _ => hba_l3)
    exact ⟨_, inferInstance, T₄, hvn4, hsn4,
      fun hf => False.elim (hfork2 (hfork1 hf) htriT), fun _ => htri4 htri3⟩
  · obtain ⟨T₄, hvn4, hsn4, hfork4, htri4⟩ :=
      exists_variableNice_solutionNice_of_sal_ba_starts htwd hsal T₂ hvn2 hba_s2 hba_r2
        (fun ht => False.elim (htriT ht))
    exact ⟨_, inferInstance, T₄, hvn4, hsn4,
      fun hf => hfork4 (hfork2 (hfork1 hf)), fun ht => htri4 (htri2 (htri1 ht))⟩

/-- Every tripath of a `TwoWayDet` query transforms into a `VariableNice ∧ SolutionNice` tripath
preserving fork vs. triangle center type. -/
theorem exists_variableNice_solutionNice_of_tripath.{u} {α : Type u} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q),
      T'.VariableNice ∧ T'.SolutionNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  obtain ⟨β₁, _, T₁, hvn1, hfork1, htri1⟩ := exists_variableNice_of_tripath htwd T
  by_cases hsal : SAL q
  · obtain ⟨β₂, _, T₂, hvn2, hsn2, hfork2, htri2⟩ :=
      exists_variableNice_solutionNice_of_sal htwd hsal T₁ hvn1
    exact ⟨β₂, inferInstance, T₂, hvn2, hsn2,
      fun hf => hfork2 (hfork1 hf), fun ht => htri2 (htri1 ht)⟩
  · by_cases hsar : SAR q
    · have hvn1_sw : T₁.swap.VariableNice := by
        rcases hvn1 with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
        exact ⟨z, hzf, y, hye, x, hxd, hz0, hz2, hz1, hy0, hy2, hy1, hx0, hx2, hx1⟩
      obtain ⟨β₂, _, T₂s, hvn2s, hsn2s, hfork2s, htri2s⟩ :=
        exists_variableNice_solutionNice_of_sal htwd.swap (sar_iff_sal_swap q |>.mp hsar)
          T₁.swap hvn1_sw
      have hq_sw : q.swap.swap = q := by cases q; rfl
      let T₂ : Tripath (α := β₂) q := hq_sw ▸ T₂s.swap
      refine ⟨β₂, inferInstance, T₂, ?_, ?_, ?_, ?_⟩
      · rcases hvn2s with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
        cases q
        exact ⟨z, hzf, y, hye, x, hxd, hz0, hz2, hz1, hy0, hy2, hy1, hx0, hx2, hx1⟩
      · cases q; exact (solutionNice_swap_iff T₂s).mpr hsn2s
      · intro hf
        have hf1 : T₁.swap.IsForkTripath := T₁.swap_isForkTripath_iff.mpr (hfork1 hf)
        have hf2s := hfork2s hf1
        cases q
        exact T₂s.swap_isForkTripath_iff.mpr hf2s
      · intro ht
        have ht1 : T₁.swap.IsTriangleTripath := T₁.swap_isTriangleTripath_iff.mpr (htri1 ht)
        have ht2s := htri2s ht1
        cases q
        exact T₂s.swap_isTriangleTripath_iff.mpr ht2s
    · obtain ⟨T₂, hvn2, hsn2, hfork2, htri2⟩ :=
        exists_variableNice_solutionNice_of_not_sal_not_sar htwd hsal hsar T₁ hvn1
      exact ⟨_, inferInstance, T₂, hvn2, hsn2,
        fun hf => hfork2 (hfork1 hf), fun ht => htri2 (htri1 ht)⟩

/-- Transport any `Nice` tripath over an arbitrary type `α` into a `Nice` tripath over `ℕ`,
preserving fork vs. triangle center type (by injectively numbering the finite active domain). -/
theorem Tripath.exists_nat_nice {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) (hnice : T.Nice) :
    ∃ T' : Tripath (α := ℕ) q,
      T'.Nice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let allFacts : List (Fact α S.arity) :=
    (T.stem.flatMap fun p => [p.1, p.2]) ++
    (T.leftBranch.flatMap fun p => [p.1, p.2]) ++
    (T.rightBranch.flatMap fun p => [p.1, p.2])
  let U : Finset α := allFacts.toFinset.biUnion fun a => Finset.univ.image a
  let Ulist : List α := U.toList
  have hU_mem : ∀ {a : Fact α S.arity}, a ∈ allFacts → ∀ j : Fin S.arity, a j ∈ U := by
    intro a ha j
    exact Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  let f : α → ℕ := fun x => Ulist.idxOf x
  have hf_injOn : ∀ {x y : α}, x ∈ U → y ∈ U → f x = f y → x = y := by
    intro x y hx hy hxy
    have hx' : x ∈ Ulist := Finset.mem_toList.mpr hx
    have hy' : y ∈ Ulist := Finset.mem_toList.mpr hy
    have hlt1 : Ulist.idxOf x < Ulist.length := List.idxOf_lt_length_of_mem hx'
    have hlt2 : Ulist.idxOf y < Ulist.length := List.idxOf_lt_length_of_mem hy'
    have h1 : Ulist[Ulist.idxOf x]'hlt1 = x := List.getElem_idxOf hlt1
    have h2 : Ulist[Ulist.idxOf y]'hlt2 = y := List.getElem_idxOf hlt2
    rw [← h1, ← h2]; congr 1
  have hdb_sub : ∀ a ∈ T.toDatabase, a ∈ allFacts := by
    intro a ha
    have hbr_sub : ∀ l : List (Fact α S.arity × Fact α S.arity),
        ∀ x ∈ Tripath.branchFacts l, x ∈ l.flatMap fun p => [p.1, p.2] := by
      intro l; induction l with
      | nil => intro x hx; simp at hx
      | cons p rest ih =>
        intro x hx; cases rest with
        | nil =>
          have hx' : x = p.2 := by simpa using hx
          subst hx'; simp
        | cons q' rest' =>
          simp only [Tripath.branchFacts_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx'
          · simp
          · simp
          · exact List.mem_append_right _ (ih x hx')
    rcases T.mem_toDatabase_iff.mp ha with hS | hL | hR
    · apply List.mem_append_left; apply List.mem_append_left
      cases hs : T.stem with
      | nil => have := T.stem_len; simp [hs] at this
      | cons r rest =>
        rw [T.stemFacts_eq_of_cons hs] at hS
        simp only [List.mem_cons, List.mem_flatMap] at hS
        rcases hS with rfl | ⟨p, hp, hxp⟩
        · simp
        · simp only [List.flatMap_cons, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨p, hp, by simpa using hxp⟩)
    · exact List.mem_append_left _ (List.mem_append_right _ (hbr_sub _ a hL))
    · exact List.mem_append_right _ (hbr_sub _ a hR)
  have hf_fact_inj : ∀ {a b : Fact α S.arity}, a ∈ allFacts → b ∈ allFacts →
      f ∘ a = f ∘ b → a = b := fun ha hb h => funext fun j =>
    hf_injOn (hU_mem ha j) (hU_mem hb j) (congrFun h j)
  have hf_bkey_inj : ∀ {a b : Fact α S.arity}, a ∈ allFacts → b ∈ allFacts →
      bkey S (f ∘ a) = bkey S (f ∘ b) → bkey S a = bkey S b := fun ha hb h => funext fun i =>
    hf_injOn (hU_mem ha _) (hU_mem hb _) (congrFun h i)
  have hf_match_iff : ∀ {a b : Fact α S.arity}, a ∈ allFacts → b ∈ allFacts →
      (MatchesPair q (f ∘ a) (f ∘ b) ↔ MatchesPair q a b) := by
    intro a b ha hb
    refine ⟨?_, matchesPair_map f⟩
    rintro ⟨τ, hA, hB⟩
    let inv : ℕ → α := fun n => if hn : n < Ulist.length then Ulist[n]'hn else T.e ⟨0, S.arity_pos⟩
    have hinv_f : ∀ x ∈ U, inv (f x) = x := fun x hx => by
      have hx' : x ∈ Ulist := Finset.mem_toList.mpr hx
      have hlt : Ulist.idxOf x < Ulist.length := List.idxOf_lt_length_of_mem hx'
      simp only [inv, f, hlt, ↓reduceDIte, List.getElem_idxOf]
    refine ⟨inv ∘ τ, fun j => ?_, fun j => ?_⟩
    · simp only [Function.comp_apply, hA j]; exact hinv_f _ (hU_mem ha j)
    · simp only [Function.comp_apply, hB j]; exact hinv_f _ (hU_mem hb j)
  have hS_in : ∀ i (hi : i < T.stem.length),
      (T.stem[i]).1 ∈ allFacts ∧ (T.stem[i]).2 ∈ allFacts := fun i hi =>
    ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨T.stem[i], List.getElem_mem hi, by simp⟩)),
     List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨T.stem[i], List.getElem_mem hi, by simp⟩))⟩
  have hL_in : ∀ i (hi : i < T.leftBranch.length),
      (T.leftBranch[i]).1 ∈ allFacts ∧ (T.leftBranch[i]).2 ∈ allFacts := fun i hi =>
    ⟨List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨T.leftBranch[i], List.getElem_mem hi, by simp⟩)),
     List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨T.leftBranch[i], List.getElem_mem hi, by simp⟩))⟩
  have hR_in : ∀ i (hi : i < T.rightBranch.length),
      (T.rightBranch[i]).1 ∈ allFacts ∧ (T.rightBranch[i]).2 ∈ allFacts := fun i hi =>
    ⟨List.mem_append_right _
      (List.mem_flatMap.mpr ⟨T.rightBranch[i], List.getElem_mem hi, by simp⟩),
     List.mem_append_right _
      (List.mem_flatMap.mpr ⟨T.rightBranch[i], List.getElem_mem hi, by simp⟩)⟩
  have hkey_sub_iff : ∀ {a b : Fact α S.arity}, a ∈ allFacts → b ∈ allFacts →
      (key S (f ∘ a) ⊆ key S (f ∘ b) ↔ key S a ⊆ key S b) := by
    intro a b ha hb
    constructor
    · intro hsub w hw
      rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
      have hfw : f (bkey S a i) ∈ key S (f ∘ b) :=
        hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp hfw with ⟨j, -, hj⟩
      have heq := hf_injOn (hU_mem hb _) (hU_mem ha _) hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩
    · intro hsub w hw
      rw [key_map] at hw ⊢
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, hsub hx, rfl⟩
  have hgSet_f : gSet S (f ∘ T.d) (f ∘ T.e) (f ∘ T.f) = (gSet S T.d T.e T.f).image f := by
    have hd_in : T.d ∈ allFacts := (hL_in 0 (by have := T.left_len; omega)).2
    have he_in : T.e ∈ allFacts := (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1
    have hf_in : T.f ∈ allFacts := (hR_in 0 (by have := T.right_len; omega)).2
    exact gSet_map_of_key_sub_iff S f
      (hkey_sub_iff hd_in he_in) (hkey_sub_iff hf_in he_in)
      (hkey_sub_iff hd_in hf_in) (hkey_sub_iff hf_in hd_in)
  let hmapP : List (Fact α S.arity × Fact α S.arity) → List (Fact ℕ S.arity × Fact ℕ S.arity) :=
    List.map fun p => (f ∘ p.1, f ∘ p.2)
  have hnd_f : ((hmapP T.stem |>.map fun p => bkey S p.1) ++
      (hmapP T.leftBranch |>.map fun p => bkey S p.2) ++
      (hmapP T.rightBranch |>.map fun p => bkey S p.2)).Nodup := by
    let src : List (Fact α S.arity) :=
      T.stem.map Prod.fst ++ T.leftBranch.map Prod.snd ++ T.rightBranch.map Prod.snd
    have hsrc_in : ∀ a ∈ src, a ∈ allFacts := by
      intro a ha
      rcases List.mem_append.mp ha with hSL | hR
      · rcases List.mem_append.mp hSL with hS | hL
        · rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
          exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))
        · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
          exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))
      · rcases List.mem_map.mp hR with ⟨p, hp, rfl⟩
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
    have hnd_src : (src.map (bkey S)).Nodup := by
      have h := T.keys_nodup
      simpa [src, List.map_append, List.map_map, Function.comp_def] using h
    have heq_f : (hmapP T.stem |>.map fun p => bkey S p.1) ++
        (hmapP T.leftBranch |>.map fun p => bkey S p.2) ++
        (hmapP T.rightBranch |>.map fun p => bkey S p.2) =
        src.map (fun a => bkey S (f ∘ a)) := by
      simp [hmapP, src, List.map_append, List.map_map, Function.comp_def]
    rw [heq_f, List.nodup_iff_injective_getElem]
    have hnd_g := List.nodup_iff_injective_getElem.mp hnd_src
    intro i j hij
    have hi_lt : i.1 < src.length := by simpa using i.2
    have hj_lt : j.1 < src.length := by simpa using j.2
    simp only [List.getElem_map] at hij
    have hkeq := hf_bkey_inj (hsrc_in _ (List.getElem_mem hi_lt))
      (hsrc_in _ (List.getElem_mem hj_lt)) hij
    have := congrArg Fin.val (hnd_g (a₁ := ⟨i.1, by simp; omega⟩) (a₂ := ⟨j.1, by simp; omega⟩)
      (by simpa using hkeq))
    exact Fin.ext (by simpa using this)
  let T' : Tripath (α := ℕ) q := {
    stem := hmapP T.stem, leftBranch := hmapP T.leftBranch, rightBranch := hmapP T.rightBranch
    stem_len := by simp only [hmapP, List.length_map]; exact T.stem_len
    left_len := by simp only [hmapP, List.length_map]; exact T.left_len
    right_len := by simp only [hmapP, List.length_map]; exact T.right_len
    stem_blocks := fun i hi hpos => by
      simp only [hmapP, List.length_map] at hi; simp only [hmapP, List.getElem_map]
      have hblk := T.stem_blocks i hi hpos
      exact ⟨funext fun k => congrArg f (congrFun hblk.1 k),
        fun h => hblk.2 (hf_fact_inj (hS_in i hi).1 (hS_in i hi).2 h)⟩
    left_blocks := fun i hi hlt => by
      simp only [hmapP, List.length_map] at hi hlt; simp only [hmapP, List.getElem_map]
      have hblk := T.left_blocks i hi hlt
      exact ⟨funext fun k => congrArg f (congrFun hblk.1 k),
        fun h => hblk.2 (hf_fact_inj (hL_in i hi).1 (hL_in i hi).2 h)⟩
    right_blocks := fun i hi hlt => by
      simp only [hmapP, List.length_map] at hi hlt; simp only [hmapP, List.getElem_map]
      have hblk := T.right_blocks i hi hlt
      exact ⟨funext fun k => congrArg f (congrFun hblk.1 k),
        fun h => hblk.2 (hf_fact_inj (hR_in i hi).1 (hR_in i hi).2 h)⟩
    keys_nodup := hnd_f
    stem_edges := fun i hi => by
      simp only [hmapP, List.length_map] at hi; simp only [hmapP, List.getElem_map]
      rcases T.stem_edges i hi with h1 | h2
      · exact Or.inl (matchesPair_map f h1)
      · exact Or.inr (matchesPair_map f h2)
    left_edges := fun i hi => by
      simp only [hmapP, List.length_map] at hi; simp only [hmapP, List.getElem_map]
      rcases T.left_edges i hi with h1 | h2
      · exact Or.inl (matchesPair_map f h1)
      · exact Or.inr (matchesPair_map f h2)
    right_edges := fun i hi => by
      simp only [hmapP, List.length_map] at hi; simp only [hmapP, List.getElem_map]
      rcases T.right_edges i hi with h1 | h2
      · exact Or.inl (matchesPair_map f h1)
      · exact Or.inr (matchesPair_map f h2)
    center_de := by
      simpa [hmapP, T.d_eq_leftBranch_zero, T.e_eq_stem_last] using matchesPair_map f T.center_de
    center_ef := by
      simpa [hmapP, T.e_eq_stem_last, T.f_eq_rightBranch_zero] using matchesPair_map f T.center_ef
    escape_root := by
      have hd_eq : (hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega) =
          (f ∘ (T.leftBranch[0]'(by have := T.left_len; omega)).1, f ∘ T.d) := by
        simp [hmapP, T.d_eq_leftBranch_zero]
      have he_eq : (hmapP T.stem)[(hmapP T.stem).length - 1]'(
          by simp [hmapP]; have := T.stem_len; omega) =
          (f ∘ T.e, f ∘ (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2) := by
        simp [hmapP, T.e_eq_stem_last]
      have hf_eq : (hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega) =
          (f ∘ (T.rightBranch[0]'(by have := T.right_len; omega)).1, f ∘ T.f) := by
        simp [hmapP, T.f_eq_rightBranch_zero]
      have hu0_eq : (hmapP T.stem)[0]'(by simp [hmapP]; have := T.stem_len; omega) =
          (f ∘ T.u₀, f ∘ (T.stem[0]'(by have := T.stem_len; omega)).2) := by
        simp [hmapP, T.u₀_eq_stem_zero]
      change ¬gSet S ((hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega)).2
        ((hmapP T.stem)[(hmapP T.stem).length - 1]'(by simp [hmapP]; have := T.stem_len; omega)).1
        ((hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega)).2 ⊆
        key S ((hmapP T.stem)[0]'(by simp [hmapP]; have := T.stem_len; omega)).1
      rw [hd_eq, he_eq, hf_eq, hu0_eq]; dsimp only
      rw [hgSet_f, key_map]; intro hsub; apply T.escape_root; intro w hw
      have hfw := hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      rcases Finset.mem_image.mp hfw with ⟨v, hv, hfv⟩
      have hwU : w ∈ U := by
        change w ∈ gSet S T.d T.e T.f at hw
        rcases gSet_mem_triple S T.d T.e T.f with h | h | h <;> rw [h] at hw <;>
        rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
        · exact hU_mem (hL_in 0 (by have := T.left_len; omega)).2 _
        · exact hU_mem (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1 _
        · exact hU_mem (hR_in 0 (by have := T.right_len; omega)).2 _
      have hvU : v ∈ U := by
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
        exact hU_mem (hS_in 0 (by have := T.stem_len; omega)).1 _
      exact (hf_injOn hvU hwU hfv) ▸ hv
    escape_left := by
      have hd_eq : (hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega) =
          (f ∘ (T.leftBranch[0]'(by have := T.left_len; omega)).1, f ∘ T.d) := by
        simp [hmapP, T.d_eq_leftBranch_zero]
      have he_eq : (hmapP T.stem)[(hmapP T.stem).length - 1]'(
          by simp [hmapP]; have := T.stem_len; omega) =
          (f ∘ T.e, f ∘ (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2) := by
        simp [hmapP, T.e_eq_stem_last]
      have hf_eq : (hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega) =
          (f ∘ (T.rightBranch[0]'(by have := T.right_len; omega)).1, f ∘ T.f) := by
        simp [hmapP, T.f_eq_rightBranch_zero]
      have hu1_eq : (hmapP T.leftBranch)[(hmapP T.leftBranch).length - 1]'(
          by simp [hmapP]; have := T.left_len; omega) =
          (f ∘ (T.leftBranch[T.leftBranch.length - 1]'(by have := T.left_len; omega)).1,
            f ∘ T.u₁) := by
        simp [hmapP, T.u₁_eq_leftBranch_last]
      change ¬gSet S ((hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega)).2
        ((hmapP T.stem)[(hmapP T.stem).length - 1]'(by simp [hmapP]; have := T.stem_len; omega)).1
        ((hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega)).2 ⊆
        key S ((hmapP T.leftBranch)[(hmapP T.leftBranch).length - 1]'(
          by simp [hmapP]; have := T.left_len; omega)).2
      rw [hd_eq, he_eq, hf_eq, hu1_eq]; dsimp only
      rw [hgSet_f, key_map]; intro hsub; apply T.escape_left; intro w hw
      have hfw := hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      rcases Finset.mem_image.mp hfw with ⟨v, hv, hfv⟩
      have hwU : w ∈ U := by
        change w ∈ gSet S T.d T.e T.f at hw
        rcases gSet_mem_triple S T.d T.e T.f with h | h | h <;> rw [h] at hw <;>
        rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
        · exact hU_mem (hL_in 0 (by have := T.left_len; omega)).2 _
        · exact hU_mem (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1 _
        · exact hU_mem (hR_in 0 (by have := T.right_len; omega)).2 _
      have hvU : v ∈ U := by
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
        exact hU_mem (hL_in (T.leftBranch.length - 1) (by have := T.left_len; omega)).2 _
      exact (hf_injOn hvU hwU hfv) ▸ hv
    escape_right := by
      have hd_eq : (hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega) =
          (f ∘ (T.leftBranch[0]'(by have := T.left_len; omega)).1, f ∘ T.d) := by
        simp [hmapP, T.d_eq_leftBranch_zero]
      have he_eq : (hmapP T.stem)[(hmapP T.stem).length - 1]'(
          by simp [hmapP]; have := T.stem_len; omega) =
          (f ∘ T.e, f ∘ (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2) := by
        simp [hmapP, T.e_eq_stem_last]
      have hf_eq : (hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega) =
          (f ∘ (T.rightBranch[0]'(by have := T.right_len; omega)).1, f ∘ T.f) := by
        simp [hmapP, T.f_eq_rightBranch_zero]
      have hu2_eq : (hmapP T.rightBranch)[(hmapP T.rightBranch).length - 1]'(
          by simp [hmapP]; have := T.right_len; omega) =
          (f ∘ (T.rightBranch[T.rightBranch.length - 1]'(by have := T.right_len; omega)).1,
            f ∘ T.u₂) := by
        simp [hmapP, T.u₂_eq_rightBranch_last]
      change ¬gSet S ((hmapP T.leftBranch)[0]'(by simp [hmapP]; have := T.left_len; omega)).2
        ((hmapP T.stem)[(hmapP T.stem).length - 1]'(by simp [hmapP]; have := T.stem_len; omega)).1
        ((hmapP T.rightBranch)[0]'(by simp [hmapP]; have := T.right_len; omega)).2 ⊆
        key S ((hmapP T.rightBranch)[(hmapP T.rightBranch).length - 1]'(
          by simp [hmapP]; have := T.right_len; omega)).2
      rw [hd_eq, he_eq, hf_eq, hu2_eq]; dsimp only
      rw [hgSet_f, key_map]; intro hsub; apply T.escape_right; intro w hw
      have hfw := hsub (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      rcases Finset.mem_image.mp hfw with ⟨v, hv, hfv⟩
      have hwU : w ∈ U := by
        change w ∈ gSet S T.d T.e T.f at hw
        rcases gSet_mem_triple S T.d T.e T.f with h | h | h <;> rw [h] at hw <;>
        rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
        · exact hU_mem (hL_in 0 (by have := T.left_len; omega)).2 _
        · exact hU_mem (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1 _
        · exact hU_mem (hR_in 0 (by have := T.right_len; omega)).2 _
      have hvU : v ∈ U := by
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
        exact hU_mem (hR_in (T.rightBranch.length - 1) (by have := T.right_len; omega)).2 _
      exact (hf_injOn hvU hwU hfv) ▸ hv
  }
  have hT'd : T'.d = f ∘ T.d := by
    rw [T'.d_eq_leftBranch_zero, T.d_eq_leftBranch_zero]; simp [T', hmapP]
  have hT'e : T'.e = f ∘ T.e := by
    rw [T'.e_eq_stem_last, T.e_eq_stem_last]; simp [T', hmapP]
  have hT'f : T'.f = f ∘ T.f := by
    rw [T'.f_eq_rightBranch_zero, T.f_eq_rightBranch_zero]; simp [T', hmapP]
  have hT'u0 : T'.u₀ = f ∘ T.u₀ := by
    rw [T'.u₀_eq_stem_zero, T.u₀_eq_stem_zero]; simp [T', hmapP]
  have hT'u1 : T'.u₁ = f ∘ T.u₁ := by
    rw [T'.u₁_eq_leftBranch_last, T.u₁_eq_leftBranch_last]; simp [T', hmapP]
  have hT'u2 : T'.u₂ = f ∘ T.u₂ := by
    rw [T'.u₂_eq_rightBranch_last, T.u₂_eq_rightBranch_last]; simp [T', hmapP]
  have hdb_eq : T'.toDatabase = T.toDatabase.image (fun a => f ∘ a) := by
    ext a
    simp only [Tripath.toDatabase_eq_toFinset, Finset.mem_image, List.mem_toFinset]
    rw [stemFacts_map f (T' := T') (T := T) rfl, Tripath.branchFacts_map f,
      Tripath.branchFacts_map f, ← List.map_append, ← List.map_append, List.mem_map]
  have henf_map : ∀ a b, (a, b) ∈ T.enforcedPairs → (f ∘ a, f ∘ b) ∈ T'.enforcedPairs := by
    intro a b hab
    rw [T'.mem_enforcedPairs_iff]
    rcases T.mem_enforcedPairs_iff.mp hab with
      ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inl ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩
    · exact Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inr ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩
    · exact Or.inr (Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inl ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩)
    · exact Or.inr (Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inr ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inl ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, by simpa [T', hmapP] using hi,
        Or.inr ⟨by simp [T', hmapP], by simp [T', hmapP]⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT'd.symm, hT'e.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT'e.symm, hT'd.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT'e.symm, hT'f.symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hT'f.symm, hT'e.symm⟩)))))
  have hmem_key_f : ∀ {a : Fact α S.arity} {w : α}, a ∈ allFacts → w ∈ U →
      (f w ∈ key S (f ∘ a) ↔ w ∈ key S a) := by
    intro a w ha hw
    rw [key_map, Finset.mem_image]
    refine ⟨fun ⟨v, hv, hfv⟩ => ?_, fun h => ⟨w, h, rfl⟩⟩
    have hvU : v ∈ U := by rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact hU_mem ha _
    exact (hf_injOn hvU hw hfv) ▸ hv
  rcases hnice with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2,
    hsn, hcond3, ⟨c₀, hc0, hc0_u⟩, ⟨c₁, hc1, hc1_u⟩, ⟨c₂, hc2, hc2_u⟩⟩
  have hxU : x ∈ U := by
    rcases Finset.mem_image.mp hxd with ⟨i, -, rfl⟩
    exact hU_mem (hL_in 0 (by have := T.left_len; omega)).2 _
  have hyU : y ∈ U := by
    rcases Finset.mem_image.mp hye with ⟨i, -, rfl⟩
    exact hU_mem (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1 _
  have hzU : z ∈ U := by
    rcases Finset.mem_image.mp hzf with ⟨i, -, rfl⟩
    exact hU_mem (hR_in 0 (by have := T.right_len; omega)).2 _
  have hc0U : c₀ ∈ U := by
    rcases Finset.mem_image.mp hc0 with ⟨i, -, rfl⟩
    exact hU_mem (hS_in 0 (by have := T.stem_len; omega)).1 _
  have hc1U : c₁ ∈ U := by
    rcases Finset.mem_image.mp hc1 with ⟨i, -, rfl⟩
    exact hU_mem (hL_in (T.leftBranch.length - 1) (by have := T.left_len; omega)).2 _
  have hc2U : c₂ ∈ U := by
    rcases Finset.mem_image.mp hc2 with ⟨i, -, rfl⟩
    exact hU_mem (hR_in (T.rightBranch.length - 1) (by have := T.right_len; omega)).2 _
  have hu0_in : T.u₀ ∈ allFacts := (hS_in 0 (by have := T.stem_len; omega)).1
  have hu1_in : T.u₁ ∈ allFacts :=
    (hL_in (T.leftBranch.length - 1) (by have := T.left_len; omega)).2
  have hu2_in : T.u₂ ∈ allFacts :=
    (hR_in (T.rightBranch.length - 1) (by have := T.right_len; omega)).2
  refine ⟨T', ?_, ?_, ?_⟩
  · refine ⟨f x,
      by rw [hT'd]; exact (hmem_key_f (hL_in 0 (by have := T.left_len; omega)).2 hxU).mpr hxd,
      f y, by
        rw [hT'e]
        exact (hmem_key_f (hS_in (T.stem.length - 1) (by have := T.stem_len; omega)).1 hyU).mpr hye,
      f z, by rw [hT'f]; exact (hmem_key_f (hR_in 0 (by have := T.right_len; omega)).2 hzU).mpr hzf,
      by rw [hT'u0, hmem_key_f hu0_in hxU]; exact hx0,
      by rw [hT'u1, hmem_key_f hu1_in hxU]; exact hx1,
      by rw [hT'u2, hmem_key_f hu2_in hxU]; exact hx2,
      by rw [hT'u0, hmem_key_f hu0_in hyU]; exact hy0,
      by rw [hT'u1, hmem_key_f hu1_in hyU]; exact hy1,
      by rw [hT'u2, hmem_key_f hu2_in hyU]; exact hy2,
      by rw [hT'u0, hmem_key_f hu0_in hzU]; exact hz0,
      by rw [hT'u1, hmem_key_f hu1_in hzU]; exact hz1,
      by rw [hT'u2, hmem_key_f hu2_in hzU]; exact hz2,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro a' ha' b' hb' hab'
      rw [hdb_eq, Finset.mem_image] at ha' hb'
      rcases ha' with ⟨a, ha, rfl⟩; rcases hb' with ⟨b, hb, rfl⟩
      have hab : MatchesPair q a b := (hf_match_iff (hdb_sub a ha) (hdb_sub b hb)).mp hab'
      rcases hsn a ha b hb hab with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (henf_map a b henf)
      · exact Or.inr (Or.inl ⟨hT'f.symm, hT'd.symm⟩)
      · exact Or.inr (Or.inr ⟨hT'd.symm, hT'f.symm⟩)
    · intro a' ha' h0 h1 h2
      rw [hdb_eq, Finset.mem_image] at ha'
      rcases ha' with ⟨a, ha, rfl⟩
      have ha_all := hdb_sub a ha
      rcases hcond3 a ha (fun h => h0 (h ▸ hT'u0.symm)) (fun h => h1 (h ▸ hT'u1.symm))
        (fun h => h2 (h ▸ hT'u2.symm)) with h | h | h
      · exact Or.inl ((hmem_key_f ha_all hxU).mpr h)
      · exact Or.inr (Or.inl ((hmem_key_f ha_all hyU).mpr h))
      · exact Or.inr (Or.inr ((hmem_key_f ha_all hzU).mpr h))
    · refine ⟨f c₀, by rw [hT'u0, hmem_key_f hu0_in hc0U]; exact hc0, fun a' ha' hne => ?_⟩
      rw [hdb_eq, Finset.mem_image] at ha'; rcases ha' with ⟨a, ha, rfl⟩
      rw [hmem_key_f (hdb_sub a ha) hc0U]
      exact hc0_u a ha (fun h => hne (h ▸ hT'u0.symm))
    · refine ⟨f c₁, by rw [hT'u1, hmem_key_f hu1_in hc1U]; exact hc1, fun a' ha' hne => ?_⟩
      rw [hdb_eq, Finset.mem_image] at ha'; rcases ha' with ⟨a, ha, rfl⟩
      rw [hmem_key_f (hdb_sub a ha) hc1U]
      exact hc1_u a ha (fun h => hne (h ▸ hT'u1.symm))
    · refine ⟨f c₂, by rw [hT'u2, hmem_key_f hu2_in hc2U]; exact hc2, fun a' ha' hne => ?_⟩
      rw [hdb_eq, Finset.mem_image] at ha'; rcases ha' with ⟨a, ha, rfl⟩
      rw [hmem_key_f (hdb_sub a ha) hc2U]
      exact hc2_u a ha (fun h => hne (h ▸ hT'u2.symm))
  · intro hf hm; apply hf
    change MatchesPair q T'.f T'.d at hm; rw [hT'f, hT'd] at hm
    exact (hf_match_iff (hR_in 0 (by have := T.right_len; omega)).2
      (hL_in 0 (by have := T.left_len; omega)).2).mp hm
  · intro ht; change MatchesPair q T'.f T'.d; rw [hT'f, hT'd]; exact matchesPair_map f ht

/-- `Proposition 7.2` (`main.tex:805-809`): if a `TwoWayDet` query `q` admits a tripath `T`,
then `q` admits a `Nice` tripath `T'` over `ℕ` of the same type (fork vs. triangle). -/
theorem prop_nice_tripath {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    ∃ T' : Tripath (α := ℕ) q,
      T'.Nice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  obtain ⟨β₁, _, T₁, hvn1, hsn1, hfork1, htri1⟩ :=
    exists_variableNice_solutionNice_of_tripath htwd T
  obtain ⟨β₂, _, T₂, hnice2, hfork2, htri2⟩ :=
    exists_nice_of_variableNice_solutionNice htwd T₁ hvn1 hsn1
  obtain ⟨T₃, hnice3, hfork3, htri3⟩ := T₂.exists_nat_nice hnice2
  exact ⟨T₃, hnice3, fun hf => hfork3 (hfork2 (hfork1 hf)), fun ht => htri3 (htri2 (htri1 ht))⟩

/-- `Theorem 9.1` (`main.tex:946-950`): if a `TwoWayDet` query `q` admits a fork-tripath, then
`CertainLang q` is `coNP`-complete. -/
theorem theorem_conp_hardness {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (hfork : AdmitsForkTripath q) :
    coNPComplete (encDB S.arity) (CertainLang q) := by
  rcases hfork with ⟨T, hTf⟩
  obtain ⟨T', hnice, hTf', -⟩ := prop_nice_tripath htwd T
  exact theorem_conp_hardness_of_nice htwd T' hnice (hTf' hTf)

/-- `Theorem 10.1` (`main.tex:1053-1056`): if a `TwoWayDet` query `q` admits a triangle-tripath,
then for every `k : ℕ`, `CertainLang q ≠ CertKLang q k` (hence `Cert_k` does not express
`Certain(q)`). -/
theorem thm_triangle_tripath_lower_bound {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (htri : AdmitsTriangleTripath q) (k : ℕ) :
    CertainLang q ≠ CertKLang q k := by
  rcases htri with ⟨T, hTt⟩
  obtain ⟨T', hnice, -, hTt'⟩ := prop_nice_tripath htwd T
  exact thm_triangle_tripath_lower_bound_of_nice htwd T' hnice (hTt' hTt) k

end Papers.arxiv_2309_12059
