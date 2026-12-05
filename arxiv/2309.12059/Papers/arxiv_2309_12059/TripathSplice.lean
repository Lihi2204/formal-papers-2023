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

public import Papers.arxiv_2309_12059.TripathSpliceBase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Universal three-edge zig-zag splice and solution-niceness

This module assembles the spliced tripath from `TripathSpliceBase` and proves that every
`VariableNice` tripath becomes `VariableNice ∧ SolutionNice` under `¬SAL q ∧ ¬SAR q`, and also
under `SAL q` provided the stem, right branch (when length ≥ 2), and — in the triangle case — left
branch (when length ≥ 2) leave the center via `BA` edges.

## Main results

* `exists_variableNice_solutionNice_of_not_sal_not_sar`: if `¬SAL q ∧ ¬SAR q`, every
  `VariableNice` tripath transforms into a `VariableNice ∧ SolutionNice` tripath preserving fork
  vs. triangle center type.
* `exists_variableNice_solutionNice_of_sal_ba_starts`: if `SAL q`, every `VariableNice` tripath
  whose stem, right branch (when length ≥ 2), and — in the triangle case — left branch (when
  length ≥ 2) leave the center via `BA` transforms into a `VariableNice ∧ SolutionNice` tripath
  preserving fork vs. triangle center type.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Auxiliary helpers for `spliceStemList`, fact membership, and `VariableNice` lifting -/

private theorem mem_stemFacts_iff_getElem {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {x : Fact α S.arity} (hx : x ∈ T.stemFacts) :
    ∃ (idx : ℕ) (hidx : idx < T.stem.length),
      x = (T.stem[idx]).1 ∨ (0 < idx ∧ x = (T.stem[idx]).2) := by
  have hlen : 2 ≤ T.stem.length := T.stem_len
  cases hns : T.stem with
  | nil => simp [hns] at hlen
  | cons r rest =>
    rw [T.stemFacts_eq_of_cons hns] at hx
    simp only [List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨p, hp, hxp⟩
    · refine ⟨0, by simp, Or.inl rfl⟩
    · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      refine ⟨k + 1, by simp; omega, ?_⟩
      simp only [List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, rfl⟩

private theorem mem_branchFacts_iff_getElem {α : Type*} {S : Schema}
    (l : List (Fact α S.arity × Fact α S.arity)) {x : Fact α S.arity}
    (hx : x ∈ Tripath.branchFacts l) :
    ∃ (idx : ℕ) (hidx : idx < l.length),
      (idx + 1 < l.length ∧ x = (l[idx]).1) ∨ x = (l[idx]).2 := by
  induction l with
  | nil => simp at hx
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [Tripath.branchFacts_singleton, List.mem_singleton] at hx
      exact ⟨0, by simp, Or.inr hx⟩
    | cons q' rest' =>
      simp only [Tripath.branchFacts_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · exact ⟨0, by simp, Or.inl ⟨by simp, rfl⟩⟩
      · exact ⟨0, by simp, Or.inr rfl⟩
      · rcases ih hx' with ⟨k, hk, h⟩
        refine ⟨k + 1, by simp at hk ⊢; omega, ?_⟩
        rcases h with ⟨hlt, rfl⟩ | rfl
        · exact Or.inl ⟨by simp at hlt ⊢; omega, rfl⟩
        · exact Or.inr rfl

private theorem variableNice_of_bkey_inl {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {T : Tripath (α := α) q} {T' : Tripath (α := SpliceDom α) q} (hvn : T.VariableNice)
    (hd : bkey S T'.d = Sum.inl ∘ bkey S T.d) (he : bkey S T'.e = Sum.inl ∘ bkey S T.e)
    (hf : bkey S T'.f = Sum.inl ∘ bkey S T.f) (hu0 : bkey S T'.u₀ = Sum.inl ∘ bkey S T.u₀)
    (hu1 : bkey S T'.u₁ = Sum.inl ∘ bkey S T.u₁) (hu2 : bkey S T'.u₂ = Sum.inl ∘ bkey S T.u₂) :
    T'.VariableNice := by
  rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
  have hmem : ∀ (u : Fact (SpliceDom α) S.arity) (v : Fact α S.arity),
      bkey S u = Sum.inl ∘ bkey S v → ∀ w : α, Sum.inl w ∈ key S u ↔ w ∈ key S v := by
    intro u v hk w
    rw [key_eq_of_keyEq (b := Sum.inl ∘ v) hk, key_map, Finset.mem_image]
    exact ⟨fun ⟨a, ha, hae⟩ => (Sum.inl.inj hae) ▸ ha, fun hw => ⟨w, hw, rfl⟩⟩
  exact ⟨Sum.inl x, (hmem _ _ hd x).mpr hxd, Sum.inl y, (hmem _ _ he y).mpr hye,
    Sum.inl z, (hmem _ _ hf z).mpr hzf,
    fun h => hx0 ((hmem _ _ hu0 x).mp h), fun h => hx1 ((hmem _ _ hu1 x).mp h),
    fun h => hx2 ((hmem _ _ hu2 x).mp h), fun h => hy0 ((hmem _ _ hu0 y).mp h),
    fun h => hy1 ((hmem _ _ hu1 y).mp h), fun h => hy2 ((hmem _ _ hu2 y).mp h),
    fun h => hz0 ((hmem _ _ hu0 z).mp h), fun h => hz1 ((hmem _ _ hu1 z).mp h),
    fun h => hz2 ((hmem _ _ hu2 z).mp h)⟩

private def isEdgeMid {α : Type*} {S : Schema} {q : Query S} {eid : Fin 4 × ℕ}
    (es : EdgeSplice (α := α) q eid) (a : Fact (SpliceDom α) S.arity) : Prop :=
  a = es.m₁a ∨ a = es.m₁b ∨ a = es.m₂a ∨ a = es.m₂b

private theorem edgeSplice_avoids_of_mem {α : Type*} {S : Schema} {q : Query S}
    {eid e₂ : Fin 4 × ℕ} (hne : eid ≠ e₂) (es : EdgeSplice (α := α) q eid)
    {x : Fact (SpliceDom α) S.arity}
    (hx : x = es.leftEnd ∨ x = es.rightEnd ∨ isEdgeMid es x) : AvoidsEid e₂ x := by
  have hav := edgeSplice_end_avoids_other_eid hne es
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hav.1
  · exact hav.2.1
  · exact hav.2.2.1
  · exact hav.2.2.2.1
  · exact hav.2.2.2.2.1
  · exact hav.2.2.2.2.2

private theorem spliceStemList_bkey {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    let mS := T.stem.length
    let newStem := spliceStemList htwd T
    let esS (i : ℕ) (hi : i + 1 < mS) := mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)
    ∀ idx (hidx : idx < newStem.length),
    (idx % 3 = 0 ∧ bkey S (newStem[idx]).1 =
      Sum.inl ∘ bkey S (T.stem[idx / 3]'(by
        have hlen : newStem.length = 3 * (mS - 1) + 1 := spliceStemList_length htwd T
        have hmS2 : 2 ≤ mS := T.stem_len
        omega)).1) ∨
    (idx % 3 = 1 ∧ ∃ hi : idx / 3 + 1 < mS,
      bkey S (newStem[idx]).1 = bkey S (esS (idx / 3) hi).1.m₁a) ∨
    (idx % 3 = 2 ∧ ∃ hi : idx / 3 + 1 < mS,
      bkey S (newStem[idx]).1 = bkey S (esS (idx / 3) hi).1.m₂a) := by
  intro mS newStem esS idx hidx
  have hsp := spliceStemList_specs htwd T
  have hlenS : newStem.length = 3 * (mS - 1) + 1 := hsp.1
  have hmS2 : 2 ≤ mS := T.stem_len
  have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left; refine ⟨h0, ?_⟩
    by_cases hlast : idx = 3 * (mS - 1)
    · subst hlast; rw [hsp.2.1]
      have hdiv : 3 * (mS - 1) / 3 = mS - 1 := by omega
      simp only [hdiv]; rfl
    · have hi : idx / 3 + 1 < mS := by omega
      by_cases hpos : 0 < idx / 3
      · have heq : newStem[idx] = newStem[3 * (idx / 3)]'(by omega) := by congr 1; omega
        rw [heq, hsp.2.2.2.1 _ hi hpos]
        exact (esS (idx / 3) hi).2.1
      · have hiz : idx / 3 = 0 := by omega
        have heq : newStem[idx] = newStem[0]'(by omega) := by congr 1; omega
        rw [heq, hsp.2.2.1]
        simpa [hiz] using (esS 0 (by omega)).2.1
  · right; left; refine ⟨h1, by omega, ?_⟩
    have hi : idx / 3 + 1 < mS := by omega
    have heq : newStem[idx] = newStem[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
    rw [heq, hsp.2.2.2.2.1 _ hi]
  · right; right; refine ⟨h2, by omega, ?_⟩
    have hi : idx / 3 + 1 < mS := by omega
    have heq : newStem[idx] = newStem[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
    rw [heq, hsp.2.2.2.2.2 _ hi]

private theorem spliceStemList_nodup {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q)
    (hnd_orig : (T.stem.map fun p => bkey S p.1).Nodup) :
    ((spliceStemList htwd T).map fun p => bkey S p.1).Nodup := by
  have hndS := List.nodup_iff_injective_getElem.mp hnd_orig
  have hbk := spliceStemList_bkey htwd T
  have hlenS := (spliceStemList_specs htwd T).1
  have hmS2 : 2 ≤ T.stem.length := T.stem_len
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha_lt : a.1 < (spliceStemList htwd T).length := by simpa using a.2
  have hb_lt : b.1 < (spliceStemList htwd T).length := by simpa using b.2
  simp only [List.getElem_map] at hab
  rcases hbk a.1 ha_lt with ⟨ha0, hka⟩ | ⟨ha1, hia, hka⟩ | ⟨ha2, hia, hka⟩ <;>
  rcases hbk b.1 hb_lt with ⟨hb0, hkb⟩ | ⟨hb1, hib, hkb⟩ | ⟨hb2, hib, hkb⟩
  · rw [hka, hkb] at hab
    have hkeq : bkey S (T.stem[a.1 / 3]'(by omega)).1 = bkey S (T.stem[b.1 / 3]'(by omega)).1 :=
      funext fun i => Sum.inl.inj (congrFun hab i)
    have hdiv : a.1 / 3 = b.1 / 3 := by
      have ha3 : a.1 / 3 < (T.stem.map fun p => bkey S p.1).length := by
        simp only [List.length_map]; omega
      have hb3 : b.1 / 3 < (T.stem.map fun p => bkey S p.1).length := by
        simp only [List.length_map]; omega
      have := congrArg Fin.val (hndS (a₁ := ⟨a.1 / 3, ha3⟩)
        (a₂ := ⟨b.1 / 3, hb3⟩) (by simpa using hkeq))
      simpa using this
    exact Fin.ext (by omega)
  · rw [hka, hkb] at hab; exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).1 hab.symm)
  · rw [hka, hkb] at hab; exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.2.1 hab.symm)
  · rw [hka, hkb] at hab; exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · exact Fin.ext (by omega)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · have hm1 : (mkEdgeSplicePreferAB htwd (0, a.1 / 3) (T.stem_edges (a.1 / 3) hia)).1.m₁a =
          (mkEdgeSplicePreferAB htwd (0, b.1 / 3) (T.stem_edges (b.1 / 3) hib)).1.m₁a := by
        have h' : ∀ {j k : ℕ} (hj : j + 1 < T.stem.length) (hk : k + 1 < T.stem.length), j = k →
            (mkEdgeSplicePreferAB htwd (0, j) (T.stem_edges j hj)).1.m₁a =
            (mkEdgeSplicePreferAB htwd (0, k) (T.stem_edges k hk)).1.m₁a := by
          rintro j _ hj _ rfl; rfl
        exact h' hia hib hdiv
      rw [hm1] at hab
      exact False.elim ((edgeSplice_mid_same_eid htwd _).1 hab)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.1 hab)
  · rw [hka, hkb] at hab; exact False.elim ((edgeSplice_mid_ne_origKey htwd _ _).2.2.1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · have hm2 : (mkEdgeSplicePreferAB htwd (0, a.1 / 3) (T.stem_edges (a.1 / 3) hia)).1.m₂a =
          (mkEdgeSplicePreferAB htwd (0, b.1 / 3) (T.stem_edges (b.1 / 3) hib)).1.m₂a := by
        have h' : ∀ {j k : ℕ} (hj : j + 1 < T.stem.length) (hk : k + 1 < T.stem.length), j = k →
            (mkEdgeSplicePreferAB htwd (0, j) (T.stem_edges j hj)).1.m₂a =
            (mkEdgeSplicePreferAB htwd (0, k) (T.stem_edges k hk)).1.m₂a := by
          rintro j _ hj _ rfl; rfl
        exact h' hia hib hdiv
      rw [hm2] at hab
      exact False.elim ((edgeSplice_mid_same_eid htwd _).1 hab.symm)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.1 hab)
  · rw [hka, hkb] at hab
    by_cases hdiv : a.1 / 3 = b.1 / 3
    · exact Fin.ext (by omega)
    · exact False.elim ((edgeSplice_mid_diff_eid htwd _ _ (by simp [hdiv])).2.2.2.1 hab)

private theorem spliceStemList_blocks_edges {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    let newStem := spliceStemList htwd T
    (∀ idx (hi : idx < newStem.length), 0 < idx →
      KeyEq S (newStem[idx]).1 (newStem[idx]).2 ∧ (newStem[idx]).1 ≠ (newStem[idx]).2) ∧
    (∀ idx (hi : idx + 1 < newStem.length),
      MatchesUnord q (newStem[idx]).1 (newStem[idx + 1]).2) := by
  intro newStem
  let mS := T.stem.length
  let esS (i : ℕ) (hi : i + 1 < mS) := mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)
  have hmS2 : 2 ≤ mS := T.stem_len
  have hsp := spliceStemList_specs htwd T
  have hlenS : newStem.length = 3 * (mS - 1) + 1 := hsp.1
  refine ⟨fun idx hi hpos => ?_, fun idx hi => ?_⟩
  · have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · by_cases hlast : idx = 3 * (mS - 1)
      · subst hlast; rw [hsp.2.1]
        have hblk := T.stem_blocks (mS - 1) (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · rw [keyEq_iff_bkey_eq]
          rw [(esS (mS - 2) (by omega)).2.2.1]
          have hsub : mS - 2 + 1 = mS - 1 := by omega
          funext k; simp only [bkey_apply, Function.comp_apply, T.e_eq_stem_last, hsub, mS]
          exact congrArg Sum.inl (congrFun hblk.1 k)
        · exact (edgeSplice_ends_ne_of_avoidsEid htwd _ (fun _ _ _ h => by cases h)).2.symm
      · have hi3 : idx / 3 + 1 < mS := by omega
        have hpos3 : 0 < idx / 3 := by omega
        have heq : newStem[idx] = newStem[3 * (idx / 3)]'(by omega) := by congr 1; omega
        rw [heq, hsp.2.2.2.1 _ hi3 hpos3]
        have hblk := T.stem_blocks (idx / 3) (by omega) hpos3
        refine ⟨?_, ?_⟩
        · rw [keyEq_iff_bkey_eq]
          rw [(esS (idx / 3) hi3).2.1, (esS (idx / 3 - 1) (by omega)).2.2.1]
          have hsub : idx / 3 - 1 + 1 = idx / 3 := by omega
          funext k; simp only [Function.comp_apply, hsub]
          exact congrArg Sum.inl (congrFun hblk.1 k)
        · exact (edgeSplice_ends_ne_of_avoidsEid htwd _
            (edgeSplice_end_avoids_other_eid (by simp; omega) _).2.1).1
    · have hi3 : idx / 3 + 1 < mS := by omega
      have heq : newStem[idx] = newStem[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      rw [heq, hsp.2.2.2.2.1 _ hi3]
      have he := edgeSplice_edges (esS (idx / 3) hi3).1
      exact ⟨he.2.2.2.1, he.2.2.2.2.1⟩
    · have hi3 : idx / 3 + 1 < mS := by omega
      have heq : newStem[idx] = newStem[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq, hsp.2.2.2.2.2 _ hi3]
      have he := edgeSplice_edges (esS (idx / 3) hi3).1
      exact ⟨he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩
  · have hleft_eq : ∀ {j k : ℕ} (hj : j + 1 < mS) (hk : k + 1 < mS), j = k →
        MatchesUnord q (esS j hj).1.leftEnd (esS k hk).1.m₁b := by
      rintro j _ hj _ rfl; exact (edgeSplice_edges _).1
    have hright_eq : ∀ {j k : ℕ} (hj : j + 1 < mS) (hk : k + 1 < mS), j = k →
        MatchesUnord q (esS j hj).1.m₂a (esS k hk).1.rightEnd := by
      rintro j _ hj _ rfl; exact (edgeSplice_edges _).2.2.1
    have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · have hi3 : idx / 3 + 1 < mS := by omega
      have heq2 : newStem[idx + 1] = newStem[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      rw [heq2, hsp.2.2.2.2.1 _ hi3]
      by_cases hpos : 0 < idx / 3
      · have heq1 : newStem[idx] = newStem[3 * (idx / 3)]'(by omega) := by congr 1; omega
        rw [heq1, hsp.2.2.2.1 _ hi3 hpos]
        exact (edgeSplice_edges _).1
      · have hiz : idx / 3 = 0 := by omega
        have heq1 : newStem[idx] = newStem[0]'(by omega) := by congr 1; omega
        rw [heq1, hsp.2.2.1]
        exact hleft_eq (by omega) hi3 hiz.symm
    · have hi3 : idx / 3 + 1 < mS := by omega
      have heq1 : newStem[idx] = newStem[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
      have heq2 : newStem[idx + 1] = newStem[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq1, heq2, hsp.2.2.2.2.1 _ hi3, hsp.2.2.2.2.2 _ hi3]
      exact (edgeSplice_edges _).2.1
    · have hi3 : idx / 3 + 1 < mS := by omega
      have heq1 : newStem[idx] = newStem[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
      rw [heq1, hsp.2.2.2.2.2 _ hi3]
      by_cases hlast : idx + 1 = 3 * (mS - 1)
      · have heq2 : newStem[idx + 1] = newStem[3 * (mS - 1)]'(by omega) := by congr 1
        rw [heq2, hsp.2.1]
        exact hright_eq hi3 (by omega) (by omega)
      · have hi3' : (idx / 3 + 1) + 1 < mS := by omega
        have heq2 : newStem[idx + 1] = newStem[3 * (idx / 3 + 1)]'(by omega) := by congr 1; omega
        rw [heq2, hsp.2.2.2.1 _ hi3' (by omega)]
        exact (edgeSplice_edges _).2.2.1

/-! ### Core universal splice construction and `SolutionNice` theorem -/

private theorem edgeSplice_mid_handle {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {eid : Fin 4 × ℕ} (es : EdgeSplice (α := α) q eid)
    {ep : Finset (Fact (SpliceDom α) S.arity × Fact (SpliceDom α) S.arity)}
    {a b : Fact (SpliceDom α) S.arity} (hab : MatchesPair q a b)
    (huv : ¬KeyEq S es.leftEnd es.rightEnd)
    (henf : (es.leftEnd, es.m₁b) ∈ ep ∧ (es.m₁b, es.leftEnd) ∈ ep ∧
      (es.m₁a, es.m₂b) ∈ ep ∧ (es.m₂b, es.m₁a) ∈ ep ∧
      (es.m₂a, es.rightEnd) ∈ ep ∧ (es.rightEnd, es.m₂a) ∈ ep)
    (ha_in : isEdgeMid es a ∨ isEdgeMid es b)
    (ha_av : (a = es.leftEnd ∨ a = es.rightEnd ∨ isEdgeMid es a) ∨ AvoidsEid eid a)
    (hb_av : (b = es.leftEnd ∨ b = es.rightEnd ∨ isEdgeMid es b) ∨ AvoidsEid eid b) :
    (a, b) ∈ ep := by
  have hds_uv : ¬KeyEq S es.ds.u' es.ds.v' := by
    cases h : es.isAB
    · rcases es.def_ba h with ⟨h1, -, -, -, -, h6⟩
      rw [h1, h6] at huv; exact fun hk => huv hk.symm
    · rcases es.def_ab h with ⟨h1, -, -, -, -, h6⟩; rw [h1, h6] at huv; exact huv
  have hmid_ds : ∀ x, isEdgeMid es x ↔
      (x = es.ds.m₁b ∨ x = es.ds.m₁a ∨ x = es.ds.m₂b ∨ x = es.ds.m₂a) := by
    intro x; dsimp only [isEdgeMid]
    cases h : es.isAB
    · rcases es.def_ba h with ⟨-, h2, h3, h4, h5, -⟩
      rw [h2, h3, h4, h5]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    · rcases es.def_ab h with ⟨-, h2, h3, h4, h5, -⟩
      rw [h2, h3, h4, h5]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have h6_ds : ∀ x, (x = es.leftEnd ∨ x = es.rightEnd ∨ isEdgeMid es x) ↔
      (x = es.ds.u' ∨ x = es.ds.m₁b ∨ x = es.ds.m₁a ∨ x = es.ds.m₂b ∨ x = es.ds.m₂a ∨
        x = es.ds.v') := by
    intro x; rw [hmid_ds]
    cases h : es.isAB
    · rcases es.def_ba h with ⟨h1, -, -, -, -, h6⟩
      rw [h1, h6]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    · rcases es.def_ab h with ⟨h1, -, -, -, -, h6⟩
      rw [h1, h6]
      constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hna := dirSplice_mid_not_avoidsEid htwd es.ds
  have ha6 : a = es.ds.u' ∨ a = es.ds.m₁b ∨ a = es.ds.m₁a ∨ a = es.ds.m₂b ∨ a = es.ds.m₂a ∨
      a = es.ds.v' := by
    rcases ha_av with h | hav
    · exact (h6_ds a).mp h
    · rcases ha_in with hma | hmb
      · rcases (hmid_ds a).mp hma with rfl | rfl | rfl | rfl
        · exact False.elim (hna.1 hav)
        · exact False.elim (hna.2.1 hav)
        · exact False.elim (hna.2.2.1 hav)
        · exact False.elim (hna.2.2.2 hav)
      · have hnm := dirSplice_not_matches_of_avoidsEid htwd es.ds hav
        rcases (hmid_ds b).mp hmb with rfl | rfl | rfl | rfl
        · exact False.elim (hnm.1 (Or.inr hab))
        · exact False.elim (hnm.2.1 (Or.inr hab))
        · exact False.elim (hnm.2.2.1 (Or.inr hab))
        · exact False.elim (hnm.2.2.2 (Or.inr hab))
  have hb6 : b = es.ds.u' ∨ b = es.ds.m₁b ∨ b = es.ds.m₁a ∨ b = es.ds.m₂b ∨ b = es.ds.m₂a ∨
      b = es.ds.v' := by
    rcases hb_av with h | hav
    · exact (h6_ds b).mp h
    · rcases ha_in with hma | hmb
      · have hnm := dirSplice_not_matches_of_avoidsEid htwd es.ds hav
        rcases (hmid_ds a).mp hma with rfl | rfl | rfl | rfl
        · exact False.elim (hnm.1 (Or.inl hab))
        · exact False.elim (hnm.2.1 (Or.inl hab))
        · exact False.elim (hnm.2.2.1 (Or.inl hab))
        · exact False.elim (hnm.2.2.2 (Or.inl hab))
      · rcases (hmid_ds b).mp hmb with rfl | rfl | rfl | rfl
        · exact False.elim (hna.1 hav)
        · exact False.elim (hna.2.1 hav)
        · exact False.elim (hna.2.2.1 hav)
        · exact False.elim (hna.2.2.2 hav)
  have hmid_ab : (a = es.ds.m₁b ∨ a = es.ds.m₁a ∨ a = es.ds.m₂b ∨ a = es.ds.m₂a) ∨
      (b = es.ds.m₁b ∨ b = es.ds.m₁a ∨ b = es.ds.m₂b ∨ b = es.ds.m₂a) :=
    ha_in.imp (hmid_ds a).mp (hmid_ds b).mp
  have hres := dirSplice_internal_solutions htwd es.ds ha6 hb6 hmid_ab hds_uv hab
  cases h : es.isAB
  · rcases es.def_ba h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6] at henf
    rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact henf.2.2.2.2.2
    · exact henf.2.2.2.2.1
    · exact henf.2.2.1
    · exact henf.2.2.2.1
    · exact henf.2.1
    · exact henf.1
  · rcases es.def_ab h with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6] at henf
    rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact henf.1
    · exact henf.2.1
    · exact henf.2.2.2.1
    · exact henf.2.2.1
    · exact henf.2.2.2.2.1
    · exact henf.2.2.2.2.2

private theorem spliceBranch_enforced {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (bId : Fin 4) (l : List (Fact α S.arity × Fact α S.arity))
    (hl1 : 1 ≤ l.length)
    (hedges : ∀ i (hi : i + 1 < l.length), MatchesUnord q (l[i]).1 (l[i + 1]).2)
    (cFact : Fact (SpliceDom α) S.arity)
    {ep : Finset (Fact (SpliceDom α) S.arity × Fact (SpliceDom α) S.arity)}
    (hmem_ep : ∀ k (hk : k + 1 < (spliceBranchList htwd bId l hedges cFact).length),
      (((spliceBranchList htwd bId l hedges cFact)[k]).1,
        ((spliceBranchList htwd bId l hedges cFact)[k + 1]).2) ∈ ep ∧
      (((spliceBranchList htwd bId l hedges cFact)[k + 1]).2,
        ((spliceBranchList htwd bId l hedges cFact)[k]).1) ∈ ep)
    (i : ℕ) (hi : i + 1 < l.length) :
    let es := (mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1
    (es.leftEnd, es.m₁b) ∈ ep ∧ (es.m₁b, es.leftEnd) ∈ ep ∧
    (es.m₁a, es.m₂b) ∈ ep ∧ (es.m₂b, es.m₁a) ∈ ep ∧
    (es.m₂a, es.rightEnd) ∈ ep ∧ (es.rightEnd, es.m₂a) ∈ ep := by
  let B := spliceBranchList htwd bId l hedges cFact
  have hsp := spliceBranchList_specs htwd bId l hl1 hedges cFact
  have hlenB : B.length = 3 * (l.length - 1) + 1 := hsp.1
  have h2l : 2 ≤ l.length := by omega
  let es := (mkEdgeSplicePreferBA htwd (bId, i) (hedges i hi)).1
  have h0 := hmem_ep (3 * i) (by change 3 * i + 1 < B.length; omega)
  have h1 := hmem_ep (3 * i + 1) (by change 3 * i + 1 + 1 < B.length; omega)
  have h2 := hmem_ep (3 * i + 2) (by change 3 * i + 2 + 1 < B.length; omega)
  have h0L : (B[3 * i]'(by omega)).1 = es.leftEnd := by
    by_cases hp : 0 < i
    · rw [(hsp.2.2 h2l).2.2.1 i hi hp]
    · have hi0 : i = 0 := by omega
      subst hi0; rw [(hsp.2.2 h2l).1]
  have h0R : (B[3 * i + 1]'(by omega)).2 = es.m₁b := by rw [(hsp.2.2 h2l).2.2.2.1 i hi]
  have h1L : (B[3 * i + 1]'(by omega)).1 = es.m₁a := by rw [(hsp.2.2 h2l).2.2.2.1 i hi]
  have h1R : (B[3 * i + 2]'(by omega)).2 = es.m₂b := by rw [(hsp.2.2 h2l).2.2.2.2 i hi]
  have h2L : (B[3 * i + 2]'(by omega)).1 = es.m₂a := by rw [(hsp.2.2 h2l).2.2.2.2 i hi]
  have h2R : (B[3 * i + 2 + 1]'(by omega)).2 = es.rightEnd := by
    have hes_eq : ∀ {j k : ℕ} (hj : j + 1 < l.length) (hk : k + 1 < l.length), j = k →
        (mkEdgeSplicePreferBA htwd (bId, j) (hedges j hj)).1.rightEnd =
        (mkEdgeSplicePreferBA htwd (bId, k) (hedges k hk)).1.rightEnd := by
      rintro j _ hj _ rfl; rfl
    by_cases hlast : 3 * i + 2 + 1 = 3 * (l.length - 1)
    · have heq : B[3 * i + 2 + 1] = B[3 * (l.length - 1)]'(by omega) := by congr 1
      rw [heq, (hsp.2.2 h2l).2.1]
      exact hes_eq (by omega) hi (by omega)
    · have heq : B[3 * i + 2 + 1] = B[3 * (i + 1)]'(by omega) := by congr 1
      rw [heq, (hsp.2.2 h2l).2.2.1 (i + 1) (by omega) (by omega)]
      exact hes_eq (by omega) hi (by omega)
  rw [h0L, h0R] at h0; rw [h1L, h1R] at h1; rw [h2L, h2R] at h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

private theorem spliceStem_enforced {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q)
    {ep : Finset (Fact (SpliceDom α) S.arity × Fact (SpliceDom α) S.arity)}
    (hmem_s : ∀ k (hk : k + 1 < (spliceStemList htwd T).length),
      (((spliceStemList htwd T)[k]).1, ((spliceStemList htwd T)[k + 1]).2) ∈ ep ∧
      (((spliceStemList htwd T)[k + 1]).2, ((spliceStemList htwd T)[k]).1) ∈ ep)
    (i : ℕ) (hi : i + 1 < T.stem.length) :
    let es := (mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)).1
    (es.leftEnd, es.m₁b) ∈ ep ∧ (es.m₁b, es.leftEnd) ∈ ep ∧
    (es.m₁a, es.m₂b) ∈ ep ∧ (es.m₂b, es.m₁a) ∈ ep ∧
    (es.m₂a, es.rightEnd) ∈ ep ∧ (es.rightEnd, es.m₂a) ∈ ep := by
  let mS := T.stem.length
  let newStem := spliceStemList htwd T
  let esS (j : ℕ) (hj : j + 1 < mS) := mkEdgeSplicePreferAB htwd (0, j) (T.stem_edges j hj)
  have hmS2 : 2 ≤ mS := T.stem_len
  have hS_sp := spliceStemList_specs htwd T
  have hlenS : newStem.length = 3 * (mS - 1) + 1 := hS_sp.1
  have h0 := hmem_s (3 * i) (by change 3 * i + 1 < newStem.length; omega)
  have h1 := hmem_s (3 * i + 1) (by change 3 * i + 1 + 1 < newStem.length; omega)
  have h2 := hmem_s (3 * i + 2) (by change 3 * i + 2 + 1 < newStem.length; omega)
  have h0L : (newStem[3 * i]'(by omega)).1 = (esS i hi).1.leftEnd := by
    by_cases hp : 0 < i
    · rw [hS_sp.2.2.2.1 i hi hp]
    · have hi0 : i = 0 := by omega
      subst hi0; rw [hS_sp.2.2.1]
  have h0R : (newStem[3 * i + 1]'(by omega)).2 = (esS i hi).1.m₁b := by rw [hS_sp.2.2.2.2.1 i hi]
  have h1L : (newStem[3 * i + 1]'(by omega)).1 = (esS i hi).1.m₁a := by rw [hS_sp.2.2.2.2.1 i hi]
  have h1R : (newStem[3 * i + 2]'(by omega)).2 = (esS i hi).1.m₂b := by rw [hS_sp.2.2.2.2.2 i hi]
  have h2L : (newStem[3 * i + 2]'(by omega)).1 = (esS i hi).1.m₂a := by rw [hS_sp.2.2.2.2.2 i hi]
  have h2R : (newStem[3 * i + 2 + 1]'(by omega)).2 = (esS i hi).1.rightEnd := by
    have hes_eq : ∀ {j k : ℕ} (hj : j + 1 < mS) (hk : k + 1 < mS), j = k →
        (esS j hj).1.rightEnd = (esS k hk).1.rightEnd := by rintro j _ hj _ rfl; rfl
    by_cases hlast : 3 * i + 2 + 1 = 3 * (mS - 1)
    · have heq : newStem[3 * i + 2 + 1] = newStem[3 * (mS - 1)]'(by omega) := by congr 1
      rw [heq, hS_sp.2.1]
      exact hes_eq (by omega) hi (by omega)
    · have heq : newStem[3 * i + 2 + 1] = newStem[3 * (i + 1)]'(by omega) := by congr 1
      rw [heq, hS_sp.2.2.2.1 (i + 1) (by omega) (by omega)]
      exact hes_eq (by omega) hi (by omega)
  rw [h0L, h0R] at h0; rw [h1L, h1R] at h1; rw [h2L, h2R] at h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

private theorem spliceTripath_core {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q)
    (useFreshF : Bool)
    (hfresh_ok : useFreshF = true → SAL q ∧ T.IsForkTripath)
    (hfresh_req : SAL q → T.IsForkTripath → useFreshF = true)
    (hba_stem : SAL q → MatchesPair q
      (T.stem[T.stem.length - 2]'(by have := T.stem_len; omega)).1
      (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2)
    (hba_right : SAL q → ∀ h2 : 2 ≤ T.rightBranch.length,
      MatchesPair q (T.rightBranch[1]'(by omega)).2 (T.rightBranch[0]'(by omega)).1)
    (hba_left : SAL q → T.IsTriangleTripath → ∀ h2 : 2 ≤ T.leftBranch.length,
      MatchesPair q (T.leftBranch[1]'(by omega)).2 (T.leftBranch[0]'(by omega)).1)
    (hcond_sal : ¬SAL q ∧ ¬SAR q ∨ SAL q) :
    ∃ T' : Tripath (α := SpliceDom α) q,
      bkey S T'.d = Sum.inl ∘ bkey S T.d ∧
      bkey S T'.e = Sum.inl ∘ bkey S T.e ∧
      bkey S T'.f = Sum.inl ∘ bkey S T.f ∧
      bkey S T'.u₀ = Sum.inl ∘ bkey S T.u₀ ∧
      bkey S T'.u₁ = Sum.inl ∘ bkey S T.u₁ ∧
      bkey S T'.u₂ = Sum.inl ∘ bkey S T.u₂ ∧
      T'.SolutionNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  have hnsar : ¬SAR q := by
    rcases hcond_sal with ⟨-, h⟩ | h
    · exact h
    · exact fun hs => not_sal_and_sar htwd ⟨h, hs⟩
  let μ_ef := T.center_ef.choose
  have hμ_efA : ∀ i, μ_ef (q.atomA i) = T.e i := T.center_ef.choose_spec.1
  have hμ_efB : ∀ i, μ_ef (q.atomB i) = T.f i := T.center_ef.choose_spec.2
  let μ_ef' : ℕ → SpliceDom α := fun w =>
    if w ∈ vars q.atomA then Sum.inl (μ_ef w) else Sum.inr ((3, 0), 0, w)
  let fFresh : Fact (SpliceDom α) S.arity := μ_ef' ∘ q.atomB
  let fFact : Fact (SpliceDom α) S.arity := if useFreshF then fFresh else Sum.inl ∘ T.f
  have hfFact_key : bkey S fFact = Sum.inl ∘ bkey S T.f := by
    funext i; dsimp only [fFact]; split_ifs
    · have hi : q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ vars q.atomA :=
        htwd.2.2.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp only [bkey_apply, fFresh, Function.comp_apply, μ_ef', hi, ↓reduceIte, hμ_efB]
    · rfl
  have hfFact_ef : MatchesPair q (Sum.inl ∘ T.e) fFact := by
    dsimp only [fFact]; split_ifs
    · refine ⟨μ_ef', fun i => ?_, fun _ => rfl⟩
      have hi : q.atomA i ∈ vars q.atomA := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [Function.comp_apply, μ_ef', hi, ↓reduceIte, hμ_efA]
    · exact matchesPair_map Sum.inl T.center_ef
  have hfFact_fork : T.IsForkTripath → ¬MatchesPair q fFact (Sum.inl ∘ T.d) := by
    intro hfork hmatch; apply hfork
    let proj : SpliceDom α → α := Sum.elim id (fun t => μ_ef t.2.2)
    have hproj_f : proj ∘ fFact = T.f := by
      funext i; dsimp only [fFact, Function.comp_apply]; split_ifs
      · dsimp only [fFresh, Function.comp_apply, μ_ef']; split_ifs <;> simp [proj, hμ_efB]
      · simp [proj]
    have hproj_d : proj ∘ (Sum.inl ∘ T.d) = T.d := funext fun _ => rfl
    have := matchesPair_map proj hmatch
    rwa [hproj_f, hproj_d] at this
  have hfFact_tri : T.IsTriangleTripath → MatchesPair q fFact (Sum.inl ∘ T.d) := by
    intro htri
    have huf : useFreshF = false := by
      cases hu : useFreshF
      · rfl
      · exact False.elim ((hfresh_ok hu).2 htri)
    simp only [fFact, huf, Bool.false_eq_true, ↓reduceIte]
    exact matchesPair_map Sum.inl htri
  have hfFact_avoids_non3 : ∀ eid : Fin 4 × ℕ, eid.1 ≠ 3 → AvoidsEid eid fFact := by
    intro eid heid j sub w h
    by_cases huf : useFreshF = true
    · simp only [fFact, huf, ↓reduceIte, fFresh, Function.comp_apply, μ_ef'] at h
      by_cases hmem : q.atomB j ∈ vars q.atomA
      · simp only [hmem, ↓reduceIte] at h; cases h
      · simp only [hmem, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
        exact heid (congrArg Prod.fst h.1).symm
    · simp only [fFact, huf] at h; cases h
  let mS := T.stem.length
  let mL := T.leftBranch.length
  let mR := T.rightBranch.length
  have hmS2 : 2 ≤ mS := T.stem_len
  have hmL1 : 1 ≤ mL := T.left_len
  have hmR1 : 1 ≤ mR := T.right_len
  let esS (i : ℕ) (hi : i + 1 < mS) := mkEdgeSplicePreferAB htwd (0, i) (T.stem_edges i hi)
  let esL (i : ℕ) (hi : i + 1 < mL) := mkEdgeSplicePreferBA htwd (1, i) (T.left_edges i hi)
  let esR (i : ℕ) (hi : i + 1 < mR) := mkEdgeSplicePreferBA htwd (2, i) (T.right_edges i hi)
  let newStem := spliceStemList htwd T
  let newLeft := spliceBranchList htwd 1 T.leftBranch T.left_edges (Sum.inl ∘ T.d)
  let newRight := spliceBranchList htwd 2 T.rightBranch T.right_edges fFact
  have hS_sp := spliceStemList_specs htwd T
  have hL_sp := spliceBranchList_specs htwd 1 T.leftBranch hmL1 T.left_edges (Sum.inl ∘ T.d)
  have hR_sp := spliceBranchList_specs htwd 2 T.rightBranch hmR1 T.right_edges fFact
  have hlenS : newStem.length = 3 * (mS - 1) + 1 := hS_sp.1
  have hlenL : newLeft.length = 3 * (mL - 1) + 1 := hL_sp.1
  have hlenR : newRight.length = 3 * (mR - 1) + 1 := hR_sp.1
  have hS_bkey := spliceStemList_bkey htwd T
  have hL_bkey := spliceBranchList_bkey htwd 1 T.leftBranch hmL1 T.left_edges (Sum.inl ∘ T.d) rfl
  have hR_bkey := spliceBranchList_bkey htwd 2 T.rightBranch hmR1 T.right_edges fFact hfFact_key
  have hndT := T.keys_nodup
  rw [List.nodup_append, List.nodup_append] at hndT
  have hkeys_nd : ((newStem.map fun p => bkey S p.1) ++
      (newLeft.map fun p => bkey S p.2) ++
      (newRight.map fun p => bkey S p.2)).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨spliceStemList_nodup htwd T hndT.1.1,
      spliceBranchList_nodup htwd 1 T.leftBranch hmL1 T.left_edges (Sum.inl ∘ T.d) rfl hndT.1.2.1,
      fun k₁ hk₁ k₂ hk₂ heq => ?_⟩,
      spliceBranchList_nodup htwd 2 T.rightBranch hmR1 T.right_edges fFact hfFact_key hndT.2.1,
      fun k₁ hk₁ k₂ hk₂ heq => ?_⟩
    · rcases List.mem_map.mp hk₁ with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp hk₂ with ⟨p₂, hp₂, rfl⟩
      rcases List.mem_iff_getElem.mp hp₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp hp₂ with ⟨i₂, hi₂, rfl⟩
      rcases hS_bkey i₁ hi₁ with ⟨-, hka⟩ | ⟨-, hi1, hka⟩ | ⟨-, hi1, hka⟩ <;>
      rcases hL_bkey i₂ hi₂ with ⟨-, hkb⟩ | ⟨-, hi2, hkb⟩ | ⟨-, hi2, hkb⟩ <;>
      rw [hka, hkb] at heq
      · exact hndT.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
          _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
          (funext fun i => Sum.inl.inj (congrFun heq i))
      · exact (edgeSplice_mid_ne_origKey htwd _ _).2.1 heq.symm
      · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.2 heq.symm
      · exact (edgeSplice_mid_ne_origKey htwd _ _).1 heq
      · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.1 heq
      · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.1 heq
      · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.1 heq
      · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.2.1 heq
      · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.2.2 heq
    · rcases List.mem_map.mp hk₂ with ⟨p₂, hp₂, rfl⟩
      rcases List.mem_iff_getElem.mp hp₂ with ⟨i₂, hi₂, rfl⟩
      rcases List.mem_append.mp hk₁ with hkS | hkL
      · rcases List.mem_map.mp hkS with ⟨p₁, hp₁, rfl⟩
        rcases List.mem_iff_getElem.mp hp₁ with ⟨i₁, hi₁, rfl⟩
        rcases hS_bkey i₁ hi₁ with ⟨-, hka⟩ | ⟨-, hi1, hka⟩ | ⟨-, hi1, hka⟩ <;>
        rcases hR_bkey i₂ hi₂ with ⟨-, hkb⟩ | ⟨-, hi2, hkb⟩ | ⟨-, hi2, hkb⟩ <;>
        rw [hka, hkb] at heq
        · exact hndT.2.2 _ (List.mem_append_left _
              (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
            _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
            (funext fun i => Sum.inl.inj (congrFun heq i))
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.1 heq.symm
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.2 heq.symm
        · exact (edgeSplice_mid_ne_origKey htwd _ _).1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.1 heq
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.2.2.2.2 heq
      · rcases List.mem_map.mp hkL with ⟨p₁, hp₁, rfl⟩
        rcases List.mem_iff_getElem.mp hp₁ with ⟨i₁, hi₁, rfl⟩
        rcases hL_bkey i₁ hi₁ with ⟨-, hka⟩ | ⟨-, hi1, hka⟩ | ⟨-, hi1, hka⟩ <;>
        rcases hR_bkey i₂ hi₂ with ⟨-, hkb⟩ | ⟨-, hi2, hkb⟩ | ⟨-, hi2, hkb⟩ <;>
        rw [hka, hkb] at heq
        · exact hndT.2.2 _ (List.mem_append_right _
              (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
            _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
            (funext fun i => Sum.inl.inj (congrFun heq i))
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.1 heq.symm
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.2 heq.symm
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.1 heq
        · exact (edgeSplice_mid_ne_origKey htwd _ _).2.2.2 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.1 heq
        · exact (edgeSplice_mid_diff_eid htwd _ _ (by simp)).2.2.2.2.2.2.2.1 heq
  have hS_be := spliceStemList_blocks_edges htwd T
  have hL_be := spliceBranchList_blocks_edges htwd 1 T.leftBranch hmL1 T.left_blocks T.left_edges
    (Sum.inl ∘ T.d) rfl (fun _ _ _ _ h => by cases h)
  have hR_be := spliceBranchList_blocks_edges htwd 2 T.rightBranch hmR1 T.right_blocks
    T.right_edges fFact hfFact_key (fun i => hfFact_avoids_non3 (2, i) (by simp))
  have he_eq : (newStem[newStem.length - 1]'(by omega)).1 = Sum.inl ∘ T.e := by
    have hidx : newStem.length - 1 = 3 * (mS - 1) := by omega
    have h1 : newStem[newStem.length - 1]'(by omega) = newStem[3 * (mS - 1)]'(by omega) := by
      congr 1
    rw [h1, hS_sp.2.1]
  have hu0_k : bkey S (newStem[0]'(by omega)).1 = Sum.inl ∘ bkey S T.u₀ := by
    rw [hS_sp.2.2.1]; exact (esS 0 (by omega)).2.1
  have hu1_k : bkey S (newLeft[newLeft.length - 1]'(by omega)).2 = Sum.inl ∘ bkey S T.u₁ := by
    by_cases h2 : 2 ≤ mL
    · have hl : newLeft.length - 1 = 3 * (mL - 1) := by omega
      have h1 : newLeft[newLeft.length - 1]'(by omega) = newLeft[3 * (mL - 1)]'(by omega) := by
        congr 1
      rw [h1, (hL_sp.2.2 h2).2.1]
      have hsub : mL - 2 + 1 = mL - 1 := by omega
      simpa [T.u₁_eq_leftBranch_last, mL, hsub] using (esL (mL - 2) (by omega)).2.2.1
    · have hl1 : mL = 1 := by omega
      have hl : newLeft.length - 1 = 0 := by omega
      have h1 : newLeft[newLeft.length - 1]'(by omega) = newLeft[0]'(by omega) := by congr 1
      rw [h1, hL_sp.2.1, T.u₁_eq_leftBranch_last]; simp [mL, hl1]; rfl
  have hu2_k : bkey S (newRight[newRight.length - 1]'(by omega)).2 = Sum.inl ∘ bkey S T.u₂ := by
    by_cases h2 : 2 ≤ mR
    · have hl : newRight.length - 1 = 3 * (mR - 1) := by omega
      have h1 : newRight[newRight.length - 1]'(by omega) = newRight[3 * (mR - 1)]'(by omega) := by
        congr 1
      rw [h1, (hR_sp.2.2 h2).2.1]
      have hsub : mR - 2 + 1 = mR - 1 := by omega
      simpa [T.u₂_eq_rightBranch_last, mR, hsub] using (esR (mR - 2) (by omega)).2.2.1
    · have hl1 : mR = 1 := by omega
      have hl : newRight.length - 1 = 0 := by omega
      have h1 : newRight[newRight.length - 1]'(by omega) = newRight[0]'(by omega) := by congr 1
      rw [h1, hR_sp.2.1]
      simpa [T.u₂_eq_rightBranch_last, T.f_eq_rightBranch_zero, mR, hl1] using hfFact_key
  let T' : Tripath (α := SpliceDom α) q := {
    stem := newStem, leftBranch := newLeft, rightBranch := newRight
    stem_len := by omega, left_len := by omega, right_len := by omega
    stem_blocks := hS_be.1, left_blocks := hL_be.1, right_blocks := hR_be.1
    keys_nodup := hkeys_nd
    stem_edges := hS_be.2, left_edges := hL_be.2, right_edges := hR_be.2
    center_de := by
      change MatchesPair q (newLeft[0]'(by omega)).2 (newStem[newStem.length - 1]'(by omega)).1
      rw [hL_sp.2.1, he_eq]; exact matchesPair_map Sum.inl T.center_de
    center_ef := by
      change MatchesPair q (newStem[newStem.length - 1]'(by omega)).1 (newRight[0]'(by omega)).2
      rw [he_eq, hR_sp.2.1]; exact hfFact_ef
    escape_root := by
      change ¬gSet S (newLeft[0]'(by omega)).2 (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by omega)).2 ⊆ key S (newStem[0]'(by omega)).1
      rw [hL_sp.2.1, he_eq, hR_sp.2.1,
        gSet_congr (d' := Sum.inl ∘ T.d) (e' := Sum.inl ∘ T.e)
          (f' := Sum.inl ∘ T.f) rfl rfl hfFact_key,
        gSet_map S Sum.inl_injective, key_eq_of_keyEq (b := Sum.inl ∘ T.u₀) hu0_k, key_map,
        Finset.image_subset_image_iff Sum.inl_injective]
      exact T.escape_root
    escape_left := by
      change ¬gSet S (newLeft[0]'(by omega)).2 (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by omega)).2 ⊆ key S (newLeft[newLeft.length - 1]'(by omega)).2
      rw [hL_sp.2.1, he_eq, hR_sp.2.1,
        gSet_congr (d' := Sum.inl ∘ T.d) (e' := Sum.inl ∘ T.e)
          (f' := Sum.inl ∘ T.f) rfl rfl hfFact_key,
        gSet_map S Sum.inl_injective, key_eq_of_keyEq (b := Sum.inl ∘ T.u₁) hu1_k, key_map,
        Finset.image_subset_image_iff Sum.inl_injective]
      exact T.escape_left
    escape_right := by
      change ¬gSet S (newLeft[0]'(by omega)).2 (newStem[newStem.length - 1]'(by omega)).1
        (newRight[0]'(by omega)).2 ⊆ key S (newRight[newRight.length - 1]'(by omega)).2
      rw [hL_sp.2.1, he_eq, hR_sp.2.1,
        gSet_congr (d' := Sum.inl ∘ T.d) (e' := Sum.inl ∘ T.e)
          (f' := Sum.inl ∘ T.f) rfl rfl hfFact_key,
        gSet_map S Sum.inl_injective, key_eq_of_keyEq (b := Sum.inl ∘ T.u₂) hu2_k, key_map,
        Finset.image_subset_image_iff Sum.inl_injective]
      exact T.escape_right
  }
  have hT'_d : T'.d = Sum.inl ∘ T.d := hL_sp.2.1
  have hT'_e : T'.e = Sum.inl ∘ T.e := he_eq
  have hT'_f : T'.f = fFact := hR_sp.2.1
  let hasEdgeSpec (a : Fact (SpliceDom α) S.arity) : Prop :=
    (a = T'.d ∨ a = T'.e ∨ a = T'.f) ∨
    (∃ (i : ℕ) (hi : i + 1 < mS),
      a = (esS i hi).1.leftEnd ∨ a = (esS i hi).1.rightEnd ∨ isEdgeMid (esS i hi).1 a) ∨
    (∃ (i : ℕ) (hi : i + 1 < mL),
      a = (esL i hi).1.leftEnd ∨ a = (esL i hi).1.rightEnd ∨ isEdgeMid (esL i hi).1 a) ∨
    (∃ (i : ℕ) (hi : i + 1 < mR),
      a = (esR i hi).1.leftEnd ∨ a = (esR i hi).1.rightEnd ∨ isEdgeMid (esR i hi).1 a)
  have hmem_classify : ∀ a ∈ T'.toDatabase, hasEdgeSpec a := by
    intro a ha
    rw [T'.toDatabase_eq_toFinset, List.mem_toFinset] at ha
    rcases List.mem_append.mp ha with hSL | hR
    · rcases List.mem_append.mp hSL with hS | hL
      · rcases mem_stemFacts_iff_getElem T' hS with ⟨idx, hidx, h⟩
        have hidx' : idx < newStem.length := hidx
        have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2m
        · by_cases hlast : idx = 3 * (mS - 1)
          · subst hlast
            change a = (newStem[3 * (mS - 1)]'(by omega)).1 ∨
              (0 < 3 * (mS - 1) ∧ a = (newStem[3 * (mS - 1)]'(by omega)).2) at h
            rw [hS_sp.2.1] at h
            rcases h with rfl | ⟨-, rfl⟩
            · exact Or.inl (Or.inr (Or.inl hT'_e.symm))
            · exact Or.inr (Or.inl ⟨mS - 2, by omega, Or.inr (Or.inl rfl)⟩)
          · have hi3 : idx / 3 + 1 < mS := by omega
            by_cases hpos : 0 < idx / 3
            · have heq : T'.stem[idx] = newStem[3 * (idx / 3)]'(by omega) := by congr 1; omega
              rw [heq, hS_sp.2.2.2.1 _ hi3 hpos] at h
              rcases h with rfl | ⟨-, rfl⟩
              · exact Or.inr (Or.inl ⟨idx / 3, hi3, Or.inl rfl⟩)
              · exact Or.inr (Or.inl ⟨idx / 3 - 1, by omega, Or.inr (Or.inl rfl)⟩)
            · have hiz : idx = 0 := by omega
              subst hiz
              change a = (newStem[0]'(by omega)).1 ∨
                (0 < 0 ∧ a = (newStem[0]'(by omega)).2) at h
              rw [hS_sp.2.2.1] at h
              rcases h with rfl | ⟨hpos0, -⟩
              · exact Or.inr (Or.inl ⟨0, by omega, Or.inl rfl⟩)
              · omega
        · have hi3 : idx / 3 + 1 < mS := by omega
          have heq : T'.stem[idx] = newStem[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
          rw [heq, hS_sp.2.2.2.2.1 _ hi3] at h
          rcases h with rfl | ⟨-, rfl⟩
          · exact Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inl rfl))⟩)
          · exact Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
        · have hi3 : idx / 3 + 1 < mS := by omega
          have heq : T'.stem[idx] = newStem[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
          rw [heq, hS_sp.2.2.2.2.2 _ hi3] at h
          rcases h with rfl | ⟨-, rfl⟩
          · exact Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
          · exact Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)
      · rcases mem_branchFacts_iff_getElem newLeft hL with ⟨idx, hidx, h⟩
        by_cases h2 : 2 ≤ mL
        · have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2m
          · by_cases hlast : idx = 3 * (mL - 1)
            · subst hlast; rw [(hL_sp.2.2 h2).2.1] at h
              rcases h with ⟨hlt, -⟩ | rfl
              · omega
              · exact Or.inr (Or.inr (Or.inl ⟨mL - 2, by omega, Or.inr (Or.inl rfl)⟩))
            · have hi3 : idx / 3 + 1 < mL := by omega
              by_cases hpos : 0 < idx / 3
              · have heq : newLeft[idx] = newLeft[3 * (idx / 3)]'(by omega) := by congr 1; omega
                rw [heq, (hL_sp.2.2 h2).2.2.1 _ hi3 hpos] at h
                rcases h with ⟨-, rfl⟩ | rfl
                · exact Or.inr (Or.inr (Or.inl ⟨idx / 3, hi3, Or.inl rfl⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨idx / 3 - 1, by omega, Or.inr (Or.inl rfl)⟩))
              · have hiz : idx = 0 := by omega
                subst hiz; rw [(hL_sp.2.2 h2).1] at h
                rcases h with ⟨-, rfl⟩ | rfl
                · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, Or.inl rfl⟩))
                · exact Or.inl (Or.inl hT'_d.symm)
          · have hi3 : idx / 3 + 1 < mL := by omega
            have heq : newLeft[idx] = newLeft[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
            rw [heq, (hL_sp.2.2 h2).2.2.2.1 _ hi3] at h
            rcases h with ⟨-, rfl⟩ | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inl rfl))⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
          · have hi3 : idx / 3 + 1 < mL := by omega
            have heq : newLeft[idx] = newLeft[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
            rw [heq, (hL_sp.2.2 h2).2.2.2.2 _ hi3] at h
            rcases h with ⟨-, rfl⟩ | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨idx / 3, hi3,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨idx / 3, hi3,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩))
        · have hidx0 : idx = 0 := by omega
          subst hidx0; rcases h with ⟨hlt, -⟩ | rfl
          · omega
          · exact Or.inl (Or.inl (hL_sp.2.1.trans hT'_d.symm))
    · rcases mem_branchFacts_iff_getElem newRight hR with ⟨idx, hidx, h⟩
      by_cases h2 : 2 ≤ mR
      · have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2m
        · by_cases hlast : idx = 3 * (mR - 1)
          · subst hlast; rw [(hR_sp.2.2 h2).2.1] at h
            rcases h with ⟨hlt, -⟩ | rfl
            · omega
            · exact Or.inr (Or.inr (Or.inr ⟨mR - 2, by omega, Or.inr (Or.inl rfl)⟩))
          · have hi3 : idx / 3 + 1 < mR := by omega
            by_cases hpos : 0 < idx / 3
            · have heq : newRight[idx] = newRight[3 * (idx / 3)]'(by omega) := by congr 1; omega
              rw [heq, (hR_sp.2.2 h2).2.2.1 _ hi3 hpos] at h
              rcases h with ⟨-, rfl⟩ | rfl
              · exact Or.inr (Or.inr (Or.inr ⟨idx / 3, hi3, Or.inl rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨idx / 3 - 1, by omega, Or.inr (Or.inl rfl)⟩))
            · have hiz : idx = 0 := by omega
              subst hiz; rw [(hR_sp.2.2 h2).1] at h
              rcases h with ⟨-, rfl⟩ | rfl
              · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, Or.inl rfl⟩))
              · exact Or.inl (Or.inr (Or.inr hT'_f.symm))
        · have hi3 : idx / 3 + 1 < mR := by omega
          have heq : newRight[idx] = newRight[3 * (idx / 3) + 1]'(by omega) := by congr 1; omega
          rw [heq, (hR_sp.2.2 h2).2.2.2.1 _ hi3] at h
          rcases h with ⟨-, rfl⟩ | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inl rfl))⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨idx / 3, hi3, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
        · have hi3 : idx / 3 + 1 < mR := by omega
          have heq : newRight[idx] = newRight[3 * (idx / 3) + 2]'(by omega) := by congr 1; omega
          rw [heq, (hR_sp.2.2 h2).2.2.2.2 _ hi3] at h
          rcases h with ⟨-, rfl⟩ | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨idx / 3, hi3,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨idx / 3, hi3,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩))
      · have hidx0 : idx = 0 := by omega
        subst hidx0; rcases h with ⟨hlt, -⟩ | rfl
        · omega
        · exact Or.inl (Or.inr (Or.inr (hR_sp.2.1.trans hT'_f.symm)))
  -- Enforced-pair helpers for spliced stem and branches
  have henf_S : ∀ i (hi : i + 1 < mS),
      ((esS i hi).1.leftEnd, (esS i hi).1.m₁b) ∈ T'.enforcedPairs ∧
      ((esS i hi).1.m₁b, (esS i hi).1.leftEnd) ∈ T'.enforcedPairs ∧
      ((esS i hi).1.m₁a, (esS i hi).1.m₂b) ∈ T'.enforcedPairs ∧
      ((esS i hi).1.m₂b, (esS i hi).1.m₁a) ∈ T'.enforcedPairs ∧
      ((esS i hi).1.m₂a, (esS i hi).1.rightEnd) ∈ T'.enforcedPairs ∧
      ((esS i hi).1.rightEnd, (esS i hi).1.m₂a) ∈ T'.enforcedPairs :=
    spliceStem_enforced (ep := T'.enforcedPairs) htwd T fun k hk =>
      ⟨T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩),
       T'.mem_enforcedPairs_iff.mpr (Or.inl ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have henf_L := spliceBranch_enforced (ep := T'.enforcedPairs) htwd 1 T.leftBranch hmL1
    T.left_edges (Sum.inl ∘ T.d) fun k hk =>
      ⟨T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)),
       T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inl ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩))⟩
  have henf_R := spliceBranch_enforced (ep := T'.enforcedPairs) htwd 2 T.rightBranch hmR1
    T.right_edges fFact fun k hk =>
      ⟨T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩))),
       T'.mem_enforcedPairs_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩)))⟩
  -- Prove `T'.SolutionNice`!
  have hsn : T'.SolutionNice := by
    intro a ha b hb hab
    have hca := hmem_classify a ha
    have hcb := hmem_classify b hb
    have hav_S : ∀ i (hi : i + 1 < mS) x, hasEdgeSpec x →
        (x = (esS i hi).1.leftEnd ∨ x = (esS i hi).1.rightEnd ∨ isEdgeMid (esS i hi).1 x) ∨
        AvoidsEid (0, i) x := by
      intro i hi x hx
      rcases hx with (rfl | rfl | rfl) | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩
      · right; rw [hT'_d]; intro _ _ _ h; cases h
      · right; rw [hT'_e]; intro _ _ _ h; cases h
      · right; rw [hT'_f]; exact hfFact_avoids_non3 (0, i) (by simp)
      · by_cases hij : j = i
        · subst hij; exact Or.inl hxj
        · exact Or.inr (edgeSplice_avoids_of_mem (by simp [hij]) (esS j hj).1 hxj)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esL j hj).1 hxj)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esR j hj).1 hxj)
    have hav_L : ∀ i (hi : i + 1 < mL) x, hasEdgeSpec x →
        (x = (esL i hi).1.leftEnd ∨ x = (esL i hi).1.rightEnd ∨ isEdgeMid (esL i hi).1 x) ∨
        AvoidsEid (1, i) x := by
      intro i hi x hx
      rcases hx with (rfl | rfl | rfl) | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩
      · right; rw [hT'_d]; intro _ _ _ h; cases h
      · right; rw [hT'_e]; intro _ _ _ h; cases h
      · right; rw [hT'_f]; exact hfFact_avoids_non3 (1, i) (by simp)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esS j hj).1 hxj)
      · by_cases hij : j = i
        · subst hij; exact Or.inl hxj
        · exact Or.inr (edgeSplice_avoids_of_mem (by simp [hij]) (esL j hj).1 hxj)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esR j hj).1 hxj)
    have hav_R : ∀ i (hi : i + 1 < mR) x, hasEdgeSpec x →
        (x = (esR i hi).1.leftEnd ∨ x = (esR i hi).1.rightEnd ∨ isEdgeMid (esR i hi).1 x) ∨
        AvoidsEid (2, i) x := by
      intro i hi x hx
      rcases hx with (rfl | rfl | rfl) | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩
      · right; rw [hT'_d]; intro _ _ _ h; cases h
      · right; rw [hT'_e]; intro _ _ _ h; cases h
      · right; rw [hT'_f]; exact hfFact_avoids_non3 (2, i) (by simp)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esS j hj).1 hxj)
      · exact Or.inr (edgeSplice_avoids_of_mem (by simp) (esL j hj).1 hxj)
      · by_cases hij : j = i
        · subst hij; exact Or.inl hxj
        · exact Or.inr (edgeSplice_avoids_of_mem (by simp [hij]) (esR j hj).1 hxj)
    have huv_S : ∀ i (hi : i + 1 < mS), ¬KeyEq S (esS i hi).1.leftEnd (esS i hi).1.rightEnd := by
      intro i hi hkeq
      rw [keyEq_iff_bkey_eq] at hkeq
      rw [(esS i hi).2.1, (esS i hi).2.2.1] at hkeq
      have hi1 : i < T.stem.length := by omega
      have hi2 : i + 1 < T.stem.length := hi
      have h1 : bkey S (T.stem[i]'hi1).1 = bkey S (T.stem[i + 1]'hi2).2 :=
        funext fun k => Sum.inl.inj (congrFun hkeq k)
      have h2 := (T.stem_blocks (i + 1) hi2 (by omega)).1
      have hndS := List.nodup_iff_injective_getElem.mp hndT.1.1
      have := congrArg Fin.val (hndS (a₁ := ⟨i, by simp only [List.length_map]; exact hi1⟩)
        (a₂ := ⟨i + 1, by simp only [List.length_map]; exact hi2⟩)
        (by simpa using h1.trans h2.symm))
      simp at this
    have huv_L : ∀ i (hi : i + 1 < mL), ¬KeyEq S (esL i hi).1.leftEnd (esL i hi).1.rightEnd := by
      intro i hi hkeq
      rw [keyEq_iff_bkey_eq] at hkeq
      rw [(esL i hi).2.1, (esL i hi).2.2.1] at hkeq
      have hi1 : i < T.leftBranch.length := by omega
      have hi2 : i + 1 < T.leftBranch.length := hi
      have h1 : bkey S (T.leftBranch[i]'hi1).1 = bkey S (T.leftBranch[i + 1]'hi2).2 :=
        funext fun k => Sum.inl.inj (congrFun hkeq k)
      have h2 := (T.left_blocks i hi1 hi2).1
      have hndL := List.nodup_iff_injective_getElem.mp hndT.1.2.1
      have := congrArg Fin.val (hndL (a₁ := ⟨i, by simp only [List.length_map]; exact hi1⟩)
        (a₂ := ⟨i + 1, by simp only [List.length_map]; exact hi2⟩)
        (by simpa using Eq.trans h2.symm h1))
      simp at this
    have huv_R : ∀ i (hi : i + 1 < mR), ¬KeyEq S (esR i hi).1.leftEnd (esR i hi).1.rightEnd := by
      intro i hi hkeq
      rw [keyEq_iff_bkey_eq] at hkeq
      rw [(esR i hi).2.1, (esR i hi).2.2.1] at hkeq
      have hi1 : i < T.rightBranch.length := by omega
      have hi2 : i + 1 < T.rightBranch.length := hi
      have h1 : bkey S (T.rightBranch[i]'hi1).1 = bkey S (T.rightBranch[i + 1]'hi2).2 :=
        funext fun k => Sum.inl.inj (congrFun hkeq k)
      have h2 := (T.right_blocks i hi1 hi2).1
      have hndR := List.nodup_iff_injective_getElem.mp hndT.2.1
      have := congrArg Fin.val (hndR (a₁ := ⟨i, by simp only [List.length_map]; exact hi1⟩)
        (a₂ := ⟨i + 1, by simp only [List.length_map]; exact hi2⟩)
        (by simpa using Eq.trans h2.symm h1))
      simp at this
    -- Step 1: if either `a` or `b` is a middle fact of any spliced edge, `edgeSplice_mid_handle`!
    by_cases hmidS : ∃ (i : ℕ) (hi : i + 1 < mS),
        isEdgeMid (esS i hi).1 a ∨ isEdgeMid (esS i hi).1 b
    · rcases hmidS with ⟨i, hi, hm⟩
      exact Or.inl (edgeSplice_mid_handle htwd (esS i hi).1 hab (huv_S i hi) (henf_S i hi) hm
        (hav_S i hi a hca) (hav_S i hi b hcb))
    by_cases hmidL : ∃ (i : ℕ) (hi : i + 1 < mL),
        isEdgeMid (esL i hi).1 a ∨ isEdgeMid (esL i hi).1 b
    · rcases hmidL with ⟨i, hi, hm⟩
      exact Or.inl (edgeSplice_mid_handle htwd (esL i hi).1 hab (huv_L i hi) (henf_L i hi) hm
        (hav_L i hi a hca) (hav_L i hi b hcb))
    by_cases hmidR : ∃ (i : ℕ) (hi : i + 1 < mR),
        isEdgeMid (esR i hi).1 a ∨ isEdgeMid (esR i hi).1 b
    · rcases hmidR with ⟨i, hi, hm⟩
      exact Or.inl (edgeSplice_mid_handle htwd (esR i hi).1 hab (huv_R i hi) (henf_R i hi) hm
        (hav_R i hi a hca) (hav_R i hi b hcb))
    -- Step 2: both `a` and `b` are original-block facts!
    have hkind : ∀ x, hasEdgeSpec x →
        (∀ i (hi : i + 1 < mS), ¬isEdgeMid (esS i hi).1 x) →
        (∀ i (hi : i + 1 < mL), ¬isEdgeMid (esL i hi).1 x) →
        (∀ i (hi : i + 1 < mR), ¬isEdgeMid (esR i hi).1 x) →
        OrigFactKind q x := by
      intro x hx hns hnl hnr
      rcases hx with (rfl | rfl | rfl) | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
      · exact OrigFactKind.centerInl (by rw [hT'_d]; intro j; exact ⟨T.d j, rfl⟩)
      · exact OrigFactKind.centerInl (by rw [hT'_e]; intro j; exact ⟨T.e j, rfl⟩)
      · rw [hT'_f]; dsimp only [fFact]
        cases huf : useFreshF
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact OrigFactKind.centerInl (fun j => ⟨T.f j, rfl⟩)
        · simp only [↓reduceIte]
          exact OrigFactKind.freshF (hfresh_ok huf).1 (fun j =>
            ⟨fun h => ⟨μ_ef (q.atomB j), by simp [fFresh, μ_ef', h]⟩,
             fun h => by simp [fFresh, μ_ef', h]⟩)
      · rcases hxi with rfl | rfl | hm
        · exact (edgeSplice_end_kinds (by simp) (esS i hi).1).1
        · exact (edgeSplice_end_kinds (by simp) (esS i hi).1).2
        · exact False.elim (hns i hi hm)
      · rcases hxi with rfl | rfl | hm
        · exact (edgeSplice_end_kinds (by simp) (esL i hi).1).1
        · exact (edgeSplice_end_kinds (by simp) (esL i hi).1).2
        · exact False.elim (hnl i hi hm)
      · rcases hxi with rfl | rfl | hm
        · exact (edgeSplice_end_kinds (by simp) (esR i hi).1).1
        · exact (edgeSplice_end_kinds (by simp) (esR i hi).1).2
        · exact False.elim (hnr i hi hm)
    have hka : OrigFactKind q a := hkind a hca (fun i hi hm => hmidS ⟨i, hi, Or.inl hm⟩)
      (fun i hi hm => hmidL ⟨i, hi, Or.inl hm⟩) (fun i hi hm => hmidR ⟨i, hi, Or.inl hm⟩)
    have hkb : OrigFactKind q b := hkind b hcb (fun i hi hm => hmidS ⟨i, hi, Or.inr hm⟩)
      (fun i hi hm => hmidL ⟨i, hi, Or.inr hm⟩) (fun i hi hm => hmidR ⟨i, hi, Or.inr hm⟩)
    have ha_ok := origFactKind_hasOrigKey htwd hka
    have hb_ok := origFactKind_hasOrigKey htwd hkb
    have eq_center_of_inl : ∀ x, hasEdgeSpec x →
        (∀ j : Fin S.arity, ∃ y : α, x j = Sum.inl y) →
        (∀ i (hi : i + 1 < mS), ¬isEdgeMid (esS i hi).1 x) →
        (∀ i (hi : i + 1 < mL), ¬isEdgeMid (esL i hi).1 x) →
        (∀ i (hi : i + 1 < mR), ¬isEdgeMid (esR i hi).1 x) →
        x = T'.d ∨ x = T'.e ∨ x = T'.f := by
      intro x hx hinl hns hnl hnr
      have hav : ∀ eid, AvoidsEid eid x := fun _ j _ _ h => by
        rcases hinl j with ⟨y, hy⟩; rw [hy] at h; cases h
      rcases hx with hc | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
      · exact hc
      · rcases hxi with rfl | rfl | hm
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esS i hi).1 (hav _)).1 rfl)
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esS i hi).1 (hav _)).2 rfl)
        · exact False.elim (hns i hi hm)
      · rcases hxi with rfl | rfl | hm
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esL i hi).1 (hav _)).1 rfl)
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esL i hi).1 (hav _)).2 rfl)
        · exact False.elim (hnl i hi hm)
      · rcases hxi with rfl | rfl | hm
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esR i hi).1 (hav _)).1 rfl)
        · exact False.elim ((edgeSplice_ends_ne_of_avoidsEid htwd (esR i hi).1 (hav _)).2 rfl)
        · exact False.elim (hnr i hi hm)
    clear hav_S hav_L hav_R huv_S huv_L huv_R hkind henf_S henf_L henf_R hmem_classify
    rcases hka with ha_inl | ⟨hsal_a, ha_ff⟩ | ⟨eidA, _, dsA, rfl⟩ | ⟨eidB, _, dsB, rfl⟩
    · -- `a` is `centerInl` (`T'.d`, `T'.e`, or `T'.f` when `useFreshF = false`)
      have ha_ctr : a = T'.d ∨ a = T'.e ∨ a = T'.f :=
        eq_center_of_inl a hca ha_inl (fun i hi hm => hmidS ⟨i, hi, Or.inl hm⟩)
          (fun i hi hm => hmidL ⟨i, hi, Or.inl hm⟩) (fun i hi hm => hmidR ⟨i, hi, Or.inl hm⟩)
      have hbr := T'.isBranching_center
      have hde_enf : (T'.d, T'.e) ∈ T'.enforcedPairs :=
        T'.mem_enforcedPairs_iff.mpr (by simp)
      have hef_enf : (T'.e, T'.f) ∈ T'.enforcedPairs :=
        T'.mem_enforcedPairs_iff.mpr (by simp)
      rcases hkb with hb_inl | ⟨hsal_b, hb_ff⟩ | ⟨eid2, heid2, ds2, rfl⟩ | ⟨eid2, _, ds2, rfl⟩
      · -- Both `a, b` are `centerInl`
        have hb_ctr : b = T'.d ∨ b = T'.e ∨ b = T'.f :=
          eq_center_of_inl b hcb hb_inl (fun i hi hm => hmidS ⟨i, hi, Or.inr hm⟩)
            (fun i hi hm => hmidL ⟨i, hi, Or.inr hm⟩) (fun i hi hm => hmidR ⟨i, hi, Or.inr hm⟩)
        rcases ha_ctr with rfl | rfl | rfl <;> rcases hb_ctr with rfl | rfl | rfl
        · exact False.elim (hbr.2.2.1 (keyEq_right_of_twoWayDet htwd hbr.1 hab))
        · exact Or.inl hde_enf
        · exact False.elim (hbr.2.2.2.1 (keyEq_right_of_twoWayDet htwd hbr.1 hab).symm)
        · exact False.elim (hbr.2.2.2.2 (keyEq_right_of_twoWayDet htwd hbr.2.1 hab))
        · exact False.elim (hbr.2.2.1 (keyEq_left_of_twoWayDet htwd hbr.1 hab).symm)
        · exact Or.inl hef_enf
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact False.elim (hbr.2.2.2.2 (keyEq_left_of_twoWayDet htwd hbr.1 hab).symm)
        · exact False.elim (hbr.2.2.2.1 (keyEq_left_of_twoWayDet htwd hbr.2.1 hab).symm)
      · -- `a` is `centerInl`, `b` is `freshF` (so `b = T'.f`)
        have hb_eq_f : b = T'.f := by
          have hb_av : ∀ eid : Fin 4 × ℕ, eid.1 ≠ 3 → AvoidsEid eid b := fun eid heid j _ _ h => by
            by_cases hv : q.atomB j ∈ vars q.atomA
            · rcases (hb_ff j).1 hv with ⟨y, hy⟩; rw [hy] at h; cases h
            · rw [(hb_ff j).2 hv] at h
              exact heid (congrArg Prod.fst (Prod.mk.inj (Sum.inr.inj h)).1).symm
          rcases hcb with (rfl | rfl | rfl) | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
          · obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
            rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
            have h1 := (hb_ff j).2 (hsal_b j (hj.symm ▸ hw₀A)); rw [hT'_d] at h1; cases h1
          · obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
            rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
            have h1 := (hb_ff j).2 (hsal_b j (hj.symm ▸ hw₀A)); rw [hT'_e] at h1; cases h1
          · rfl
          · rcases hxi with rfl | rfl | hm
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).1 rfl).elim
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).2 rfl).elim
            · exact False.elim (hmidS ⟨i, hi, Or.inr hm⟩)
          · rcases hxi with rfl | rfl | hm
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).1 rfl).elim
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).2 rfl).elim
            · exact False.elim (hmidL ⟨i, hi, Or.inr hm⟩)
          · rcases hxi with rfl | rfl | hm
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).1 rfl).elim
            · exact ((edgeSplice_ends_ne_of_avoidsEid htwd _ (hb_av _ (by simp))).2 rfl).elim
            · exact False.elim (hmidR ⟨i, hi, Or.inr hm⟩)
        subst hb_eq_f
        rcases ha_ctr with rfl | rfl | rfl
        · exact False.elim (hbr.2.2.2.1 (keyEq_right_of_twoWayDet htwd hbr.1 hab).symm)
        · exact Or.inl hef_enf
        · exact False.elim (hbr.2.2.2.1 (keyEq_left_of_twoWayDet htwd hbr.2.1 hab).symm)
      · -- `a` is `centerInl`, `b` is `typeA` (`ds2.u'`, `eid2.1 ≠ 3`)
        rcases hcond_sal with ⟨hnsal, -⟩ | hsal
        · exact False.elim (not_matchesPair_nonA_typeA_of_not_sal hnsal
            (fun _ _ j w h => by rcases ha_inl j with ⟨y, hy⟩; rw [hy] at h; cases h) heid2 ds2 hab)
        · -- Under `SAL q`, `ds2.u'` cannot have key `e`, `f`, or (on triangles) `d`!
          have hu'_ne_ctr : ds2.u' ≠ T'.d ∧ ds2.u' ≠ T'.e ∧ ds2.u' ≠ T'.f :=
            ⟨dirSplice_u'_ne_of_avoids0 htwd ds2 (by rw [hT'_d]; intro _ _ h; cases h),
             dirSplice_u'_ne_of_avoids0 htwd ds2 (by rw [hT'_e]; intro _ _ h; cases h),
             dirSplice_u'_ne_of_avoids0 htwd ds2
               (by rw [hT'_f]; exact fun j w => hfFact_avoids_non3 eid2 heid2 j 0 w)⟩
          have hnot_u'_of_bkey_e : ¬KeyEq S ds2.u' T'.e := by
            intro hkeq; rw [keyEq_iff_bkey_eq] at hkeq
            have hndS := List.nodup_iff_injective_getElem.mp hndT.1.1
            rcases hcb with (hc | hc | hc) | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
            · exact hu'_ne_ctr.1 hc
            · exact hu'_ne_ctr.2.1 hc
            · exact hu'_ne_ctr.2.2 hc
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esS i hi).2.1, hT'_e] at hkeq
                have hk0 : bkey S (T.stem[i]'(by omega)).1 = bkey S T.e :=
                  funext fun k => Sum.inl.inj (congrFun hkeq k)
                have := congrArg Fin.val (hndS (a₁ := ⟨i, by simp; omega⟩)
                  (a₂ := ⟨mS - 1, by simp; omega⟩)
                  (by simpa [T.e_eq_stem_last, mS] using hk0))
                simp at this; omega
              · rw [h1, (esS i hi).2.2.1, hT'_e] at hkeq
                have hk0 : bkey S (T.stem[i + 1]).2 = bkey S T.e :=
                  funext fun k => Sum.inl.inj (congrFun hkeq k)
                have hblk := (T.stem_blocks (i + 1) hi (by omega)).1
                have := congrArg Fin.val (hndS (a₁ := ⟨i + 1, by simp; omega⟩)
                  (a₂ := ⟨mS - 1, by simp; omega⟩)
                  (by simpa [T.e_eq_stem_last, mS] using Eq.trans hblk hk0))
                simp at this
                have him : i = mS - 2 := by omega
                subst him
                have hab_t : (esS (mS - 2) hi).1.isAB = true :=
                  (esS (mS - 2) hi).2.2.2 (by
                    simpa only [show mS - 2 + 1 = T.stem.length - 1 by omega] using hba_stem hsal)
                have hre := ((esS (mS - 2) hi).1.def_ab hab_t).2.2.2.2.2
                rw [hre] at h1
                by_cases he : eid2 = (0, mS - 2)
                · subst he
                  exact dirSplice_v'_ne_of_avoids1 htwd (esS (mS - 2) hi).1.ds
                    (dirSplice_u'_avoids12 ds2).1 h1.symm
                · have hav := edgeSplice_end_avoids_other_eid (e₂ := eid2) (Ne.symm he)
                    (esS (mS - 2) hi).1
                  rw [hre] at hav
                  exact dirSplice_u'_ne_of_avoids0 htwd ds2 (fun j w => hav.2.1 j 0 w) h1
              · exact hmidS ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esL i hi).2.1, hT'_e] at hkeq
                have hblk := (T.left_blocks i (by omega) hi).1
                exact hndT.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  ((funext fun k => Sum.inl.inj (congrFun hkeq k)).symm.trans hblk)
              · rw [h1, (esL i hi).2.2.1, hT'_e] at hkeq
                exact hndT.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k)).symm
              · exact hmidL ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esR i hi).2.1, hT'_e] at hkeq
                have hblk := (T.right_blocks i (by omega) hi).1
                exact hndT.2.2 _ (List.mem_append_left _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  ((funext fun k => Sum.inl.inj (congrFun hkeq k)).symm.trans hblk)
              · rw [h1, (esR i hi).2.2.1, hT'_e] at hkeq
                exact hndT.2.2 _ (List.mem_append_left _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k)).symm
              · exact hmidR ⟨i, hi, Or.inr hm⟩
          have hnot_u'_of_bkey_f : ¬KeyEq S ds2.u' T'.f := by
            intro hkeq; rw [keyEq_iff_bkey_eq] at hkeq
            have hndR := List.nodup_iff_injective_getElem.mp hndT.2.1
            rcases hcb with (hc | hc | hc) | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
            · exact hu'_ne_ctr.1 hc
            · exact hu'_ne_ctr.2.1 hc
            · exact hu'_ne_ctr.2.2 hc
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esS i hi).2.1, hT'_f, hfFact_key] at hkeq
                exact hndT.2.2 _ (List.mem_append_left _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k))
              · rw [h1, (esS i hi).2.2.1, hT'_f, hfFact_key] at hkeq
                have hblk := (T.stem_blocks (i + 1) hi (by omega)).1
                exact hndT.2.2 _ (List.mem_append_left _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (hblk.trans (funext fun k => Sum.inl.inj (congrFun hkeq k)))
              · exact hmidS ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esL i hi).2.1, hT'_f, hfFact_key] at hkeq
                have hblk := (T.left_blocks i (by omega) hi).1
                exact hndT.2.2 _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (hblk.symm.trans (funext fun k => Sum.inl.inj (congrFun hkeq k)))
              · rw [h1, (esL i hi).2.2.1, hT'_f, hfFact_key] at hkeq
                exact hndT.2.2 _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k))
              · exact hmidL ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esR i hi).2.1, hT'_f, hfFact_key] at hkeq
                have hblk := (T.right_blocks i (by omega) hi).1
                have hk0 : bkey S (T.rightBranch[i]'(by omega)).1 = bkey S T.f :=
                  funext fun k => Sum.inl.inj (congrFun hkeq k)
                have := congrArg Fin.val (hndR (a₁ := ⟨i, by simp; omega⟩)
                  (a₂ := ⟨0, by simp; omega⟩)
                  (by simpa [T.f_eq_rightBranch_zero] using Eq.trans hblk.symm hk0))
                have hi0 : i = 0 := by simpa using this
                subst hi0
                have hba_f : (esR 0 hi).1.isAB = false :=
                  (esR 0 hi).2.2.2 (hba_right hsal (by omega))
                have hle := ((esR 0 hi).1.def_ba hba_f).1
                rw [hle] at h1
                by_cases he : eid2 = (2, 0)
                · subst he
                  exact dirSplice_v'_ne_of_avoids1 htwd (esR 0 hi).1.ds
                    (dirSplice_u'_avoids12 ds2).1 h1.symm
                · have hav := edgeSplice_end_avoids_other_eid (e₂ := eid2) (Ne.symm he) (esR 0 hi).1
                  rw [hle] at hav
                  exact dirSplice_u'_ne_of_avoids0 htwd ds2 (fun j w => hav.1 j 0 w) h1
              · rw [h1, (esR i hi).2.2.1, hT'_f, hfFact_key] at hkeq
                have := congrArg Fin.val (hndR (a₁ := ⟨i + 1, by simp; omega⟩)
                  (a₂ := ⟨0, by simp; omega⟩)
                  (by
                    simpa [T.f_eq_rightBranch_zero] using
                      funext fun k => Sum.inl.inj (congrFun hkeq k)))
                simp at this
              · exact hmidR ⟨i, hi, Or.inr hm⟩
          have hnot_u'_of_bkey_d : T.IsTriangleTripath → ¬KeyEq S ds2.u' T'.d := by
            intro htri hkeq; rw [keyEq_iff_bkey_eq] at hkeq
            have hndL := List.nodup_iff_injective_getElem.mp hndT.1.2.1
            rcases hcb with (hc | hc | hc) | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩
            · exact hu'_ne_ctr.1 hc
            · exact hu'_ne_ctr.2.1 hc
            · exact hu'_ne_ctr.2.2 hc
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esS i hi).2.1, hT'_d] at hkeq
                exact hndT.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k))
              · rw [h1, (esS i hi).2.2.1, hT'_d] at hkeq
                have hblk := (T.stem_blocks (i + 1) hi (by omega)).1
                exact hndT.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (hblk.trans (funext fun k => Sum.inl.inj (congrFun hkeq k)))
              · exact hmidS ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esL i hi).2.1, hT'_d] at hkeq
                have hblk := (T.left_blocks i (by omega) hi).1
                have hk0 : bkey S (T.leftBranch[i]'(by omega)).1 = bkey S T.d :=
                  funext fun k => Sum.inl.inj (congrFun hkeq k)
                have := congrArg Fin.val (hndL (a₁ := ⟨i, by simp; omega⟩)
                  (a₂ := ⟨0, by simp; omega⟩)
                  (by simpa [T.d_eq_leftBranch_zero] using Eq.trans hblk.symm hk0))
                have hi0 : i = 0 := by simpa using this
                subst hi0
                have hba_d : (esL 0 hi).1.isAB = false :=
                  (esL 0 hi).2.2.2 (hba_left hsal htri (by omega))
                have hle := ((esL 0 hi).1.def_ba hba_d).1
                rw [hle] at h1
                by_cases he : eid2 = (1, 0)
                · subst he
                  exact dirSplice_v'_ne_of_avoids1 htwd (esL 0 hi).1.ds
                    (dirSplice_u'_avoids12 ds2).1 h1.symm
                · have hav := edgeSplice_end_avoids_other_eid (e₂ := eid2) (Ne.symm he) (esL 0 hi).1
                  rw [hle] at hav
                  exact dirSplice_u'_ne_of_avoids0 htwd ds2 (fun j w => hav.1 j 0 w) h1
              · rw [h1, (esL i hi).2.2.1, hT'_d] at hkeq
                have hk0 : bkey S (T.leftBranch[i + 1]).2 = bkey S T.d :=
                  funext fun k => Sum.inl.inj (congrFun hkeq k)
                have := congrArg Fin.val (hndL (a₁ := ⟨i + 1, by simp; omega⟩)
                  (a₂ := ⟨0, by simp; omega⟩) (by simpa [T.d_eq_leftBranch_zero] using hk0))
                simp at this
              · exact hmidL ⟨i, hi, Or.inr hm⟩
            · rcases hxi with h1 | h1 | hm
              · rw [h1, (esR i hi).2.1, hT'_d] at hkeq
                have hblk := (T.right_blocks i (by omega) hi).1
                exact hndT.2.2 _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  ((funext fun k => Sum.inl.inj (congrFun hkeq k)).symm.trans hblk)
              · rw [h1, (esR i hi).2.2.1, hT'_d] at hkeq
                exact hndT.2.2 _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
                  _ (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
                  (funext fun k => Sum.inl.inj (congrFun hkeq k)).symm
              · exact hmidR ⟨i, hi, Or.inr hm⟩
          rcases ha_ctr with rfl | rfl | rfl
          · exact False.elim (hnot_u'_of_bkey_e (keyEq_right_of_twoWayDet htwd hbr.1 hab))
          · exact False.elim (hnot_u'_of_bkey_f (keyEq_right_of_twoWayDet htwd hbr.2.1 hab))
          · have huf : useFreshF = false := by
              cases hu : useFreshF
              · rfl
              · exfalso
                obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
                rcases Finset.mem_image.mp (htwd.2.2.2 hw₀B) with ⟨j, -, hj⟩
                have hBj : q.atomB j ∉ vars q.atomA := hsal j (hj.symm ▸ hw₀A)
                rcases ha_inl j with ⟨y, hy⟩
                simp only [hT'_f, fFact, hu, ↓reduceIte, fFresh, Function.comp_apply, μ_ef', hBj]
                  at hy
                cases hy
            have htri : T.IsTriangleTripath := Classical.byContradiction fun hfork => by
              have := hfresh_req hsal hfork; rw [huf] at this; cases this
            have hfd : MatchesPair q T'.f T'.d := by rw [hT'_f, hT'_d]; exact hfFact_tri htri
            exact False.elim (hnot_u'_of_bkey_d htri (keyEq_right_of_twoWayDet htwd hfd hab))
      · exact False.elim (not_matchesPair_orig_typeB htwd ha_ok ds2 hab)
    · exact False.elim (not_matchesPair_freshF_orig htwd hsal_a ha_ff hb_ok hab)
    · exact False.elim (not_matchesPair_typeA_orig htwd dsA hb_ok hab)
    · -- `a` is `typeB` (`dsB.v'`)
      rcases hkb with hb_inl | ⟨-, hb_ff⟩ | ⟨eid2, _, ds2, rfl⟩ | ⟨eid2, _, ds2, rfl⟩
      · exact False.elim (not_matchesPair_typeB_nonB_of_not_sar hnsar dsB
          ⟨fun j w h => (by rcases hb_inl j with ⟨y, hy⟩; rw [hy] at h; cases h),
           fun j w h => (by rcases hb_inl j with ⟨y, hy⟩; rw [hy] at h; cases h)⟩ hab)
      · exact False.elim (not_matchesPair_typeB_nonB_of_not_sar hnsar dsB
          ⟨fun j w h => (by
             by_cases hv : q.atomB j ∈ vars q.atomA
             · rcases (hb_ff j).1 hv with ⟨y, hy⟩; rw [hy] at h; cases h
             · rw [(hb_ff j).2 hv] at h; cases h),
           fun j w h => (by
             by_cases hv : q.atomB j ∈ vars q.atomA
             · rcases (hb_ff j).1 hv with ⟨y, hy⟩; rw [hy] at h; cases h
             · rw [(hb_ff j).2 hv] at h; cases h)⟩ hab)
      · have hb_no12 : AvoidsSub eidB 1 ds2.u' ∧ AvoidsSub eidB 2 ds2.u' := by
          by_cases he : eid2 = eidB
          · subst he; exact dirSplice_u'_avoids12 ds2
          · refine ⟨fun j w hw => ?_, fun j w hw => ?_⟩ <;>
            · by_cases hA : q.atomA j ∈ key S q.atomA
              · rcases (ds2.u'_spec j).1 hA with ⟨y, hy⟩; rw [hy] at hw; cases hw
              · rw [(ds2.u'_spec j).2 hA] at hw; exact he (Prod.mk.inj (Sum.inr.inj hw)).1
        exact False.elim (not_matchesPair_typeB_nonB_of_not_sar hnsar dsB hb_no12 hab)
      · exact False.elim (not_matchesPair_orig_typeB htwd ha_ok ds2 hab)
  refine ⟨T', ?_, ?_, ?_, hu0_k, hu1_k, hu2_k, hsn, ?_, ?_⟩
  · rw [hT'_d]; rfl
  · rw [hT'_e]; rfl
  · rw [hT'_f]; exact hfFact_key
  · intro hf; change ¬MatchesPair q T'.f T'.d; rw [hT'_f, hT'_d]; exact hfFact_fork hf
  · intro ht; change MatchesPair q T'.f T'.d; rw [hT'_f, hT'_d]; exact hfFact_tri ht

/-- If `¬SAL q ∧ ¬SAR q`, every `VariableNice` tripath transforms into a
`VariableNice ∧ SolutionNice` tripath preserving fork vs. triangle center type. -/
theorem exists_variableNice_solutionNice_of_not_sal_not_sar {α : Type*} [DecidableEq α]
    {S : Schema} {q : Query S} (htwd : TwoWayDet q) (hnsal : ¬SAL q) (hnsar : ¬SAR q)
    (T : Tripath (α := α) q) (hvn : T.VariableNice) :
    ∃ T' : Tripath (α := SpliceDom α) q,
      T'.VariableNice ∧ T'.SolutionNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧ (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  obtain ⟨T', hd, he, hf, hu0, hu1, hu2, hsn, hfork, htri⟩ :=
    spliceTripath_core htwd T false (fun h => by cases h) (fun h => False.elim (hnsal h))
      (fun h => False.elim (hnsal h)) (fun h => False.elim (hnsal h))
      (fun h => False.elim (hnsal h)) (Or.inl ⟨hnsal, hnsar⟩)
  exact ⟨T', variableNice_of_bkey_inl hvn hd he hf hu0 hu1 hu2, hsn, hfork, htri⟩

/-- If `SAL q`, every `VariableNice` tripath whose stem, right branch (when length ≥ 2), and — in
the triangle case — left branch (when length ≥ 2) leave the center via `BA` transforms into a
`VariableNice ∧ SolutionNice` tripath preserving fork vs. triangle center type. -/
theorem exists_variableNice_solutionNice_of_sal_ba_starts {α : Type*} [DecidableEq α]
    {S : Schema} {q : Query S} (htwd : TwoWayDet q) (hsal : SAL q)
    (T : Tripath (α := α) q) (hvn : T.VariableNice)
    (hba_stem : MatchesPair q (T.stem[T.stem.length - 2]'(by have := T.stem_len; omega)).1
      (T.stem[T.stem.length - 1]'(by have := T.stem_len; omega)).2)
    (hba_right : ∀ h2 : 2 ≤ T.rightBranch.length,
      MatchesPair q (T.rightBranch[1]'(by omega)).2 (T.rightBranch[0]'(by omega)).1)
    (hba_left : T.IsTriangleTripath → ∀ h2 : 2 ≤ T.leftBranch.length,
      MatchesPair q (T.leftBranch[1]'(by omega)).2 (T.leftBranch[0]'(by omega)).1) :
    ∃ T' : Tripath (α := SpliceDom α) q,
      T'.VariableNice ∧ T'.SolutionNice ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧ (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  by_cases htriT : T.IsTriangleTripath
  · obtain ⟨T', hd, he, hf, hu0, hu1, hu2, hsn, hfork, htri⟩ :=
      spliceTripath_core htwd T false (fun h => by cases h) (fun _ hfk => False.elim (hfk htriT))
        (fun _ => hba_stem) (fun _ => hba_right) (fun _ => hba_left) (Or.inr hsal)
    exact ⟨T', variableNice_of_bkey_inl hvn hd he hf hu0 hu1 hu2, hsn, hfork, htri⟩
  · obtain ⟨T', hd, he, hf, hu0, hu1, hu2, hsn, hfork, htri⟩ :=
      spliceTripath_core htwd T true (fun _ => ⟨hsal, htriT⟩) (fun _ _ => rfl)
        (fun _ => hba_stem) (fun _ => hba_right) (fun _ => hba_left) (Or.inr hsal)
    exact ⟨T', variableNice_of_bkey_inl hvn hd he hf hu0 hu1 hu2, hsn, hfork, htri⟩

end Papers.arxiv_2309_12059
