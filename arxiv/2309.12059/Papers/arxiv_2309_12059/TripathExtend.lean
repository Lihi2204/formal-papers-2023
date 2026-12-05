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

public import Papers.arxiv_2309_12059.TripathRefresh
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Branch extensions and common `gSet`-escape for tripaths

This module proves that every tripath of a `TwoWayDet` query can be transformed (preserving fork
vs. triangle center status) into a tripath admitting a single element `c ∈ gSet(d, e, f)` absent
from all three terminal keys `key(u₀)`, `key(u₁)`, and `key(u₂)`.

## Main results

* `exists_common_gSet_escape`: given any `Tripath q` of a `TwoWayDet` query, constructs a tripath
  `T'` (preserving fork/triangle status) and `c ∈ gSet(T'.d, T'.e, T'.f)` such that
  `c ∉ key(T'.u₀)`, `c ∉ key(T'.u₁)`, and `c ∉ key(T'.u₂)`.
-/

public section

universe u

namespace Papers.arxiv_2309_12059

/-! ### Branch truncation preserving `SolutionNice` -/

theorem exists_stem_truncated_at {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {P : Finset α → Prop}
    (hP_e : P (key S T.e)) (hP_u0 : ¬P (key S T.u₀))
    (hP_esc : ∀ K, ¬P K → ¬(gSet S T.d T.e T.f ⊆ K)) :
    ∃ T' : Tripath (α := α) q,
      T'.d = T.d ∧ T'.e = T.e ∧ T'.f = T.f ∧
      T'.leftBranch = T.leftBranch ∧ T'.rightBranch = T.rightBranch ∧
      2 ≤ T'.stem.length ∧
      ¬P (key S T'.u₀) ∧
      (∀ i (hi : i < T'.stem.length), 0 < i → P (key S (T'.stem[i]).1)) ∧
      (∃ imax < T.stem.length - 1, T'.stem = T.stem.drop imax) ∧
      (T.SolutionNice → T'.SolutionNice) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let Sidx : Finset (Fin T.stem.length) :=
    Finset.univ.filter fun i => ¬P (key S (T.stem[i.1]).1)
  have hSne : Sidx.Nonempty :=
    ⟨⟨0, by have := T.stem_len; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_u0⟩⟩
  let imax : Fin T.stem.length := Sidx.max' hSne
  have himax_not : ¬P (key S (T.stem[imax.1]).1) :=
    (Finset.mem_filter.mp (Finset.max'_mem Sidx hSne)).2
  have himax_lt_last : imax.1 < T.stem.length - 1 := by
    by_contra hge
    have heq : imax.1 = T.stem.length - 1 := by omega
    exact himax_not (by simpa [Tripath.e_eq_stem_last, heq] using hP_e)
  have hgt_mem : ∀ j (hj : j < T.stem.length), imax.1 < j → P (key S (T.stem[j]).1) := by
    intro j hj hgt
    by_contra hnot
    have hle : (⟨j, hj⟩ : Fin T.stem.length) ≤ imax :=
      Finset.le_max' Sidx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    exact Nat.not_lt.mpr hle hgt
  let newStem := T.stem.drop imax.1
  have hns_len : newStem.length = T.stem.length - imax.1 := List.length_drop
  have hns_ge2 : 2 ≤ newStem.length := by omega
  have hns_last : imax.1 + (newStem.length - 1) = T.stem.length - 1 := by omega
  let T' : Tripath (α := α) q := {
    stem := newStem
    leftBranch := T.leftBranch
    rightBranch := T.rightBranch
    stem_len := by omega
    left_len := T.left_len
    right_len := T.right_len
    stem_blocks := fun i hi hpos => by
      simp only [newStem, List.getElem_drop]
      exact T.stem_blocks (imax.1 + i) (by omega) (by omega)
    left_blocks := T.left_blocks
    right_blocks := T.right_blocks
    keys_nodup := T.keys_nodup.sublist (List.Sublist.append_right
      (List.Sublist.append_right ((List.drop_sublist imax.1 T.stem).map _) _) _)
    stem_edges := fun i hi => by
      simp only [newStem, List.getElem_drop]
      exact T.stem_edges (imax.1 + i) (by omega)
    left_edges := T.left_edges
    right_edges := T.right_edges
    center_de := by simp only [newStem, List.getElem_drop, hns_last]; exact T.center_de
    center_ef := by simp only [newStem, List.getElem_drop, hns_last]; exact T.center_ef
    escape_root := by
      simp only [newStem, List.getElem_drop, hns_last, Nat.add_zero]
      exact hP_esc _ himax_not
    escape_left := by simp only [newStem, List.getElem_drop, hns_last]; exact T.escape_left
    escape_right := by simp only [newStem, List.getElem_drop, hns_last]; exact T.escape_right
  }
  have hT'_e : T'.e = T.e := by
    simp only [T', Tripath.e_eq_stem_last, newStem, List.getElem_drop, hns_last]
  have hsub_db : ∀ a ∈ T'.toDatabase, a ∈ T.toDatabase := by
    intro a ha
    rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at ha ⊢
    rcases List.mem_append.mp ha with h12 | h3
    · rcases List.mem_append.mp h12 with hstem | hleft
      · apply List.mem_append_left; apply List.mem_append_left
        cases hns : newStem with
        | nil => simp [hns] at hns_ge2
        | cons r rest =>
          rw [Tripath.stemFacts_eq_of_cons T' (show T'.stem = r :: rest from hns)] at hstem
          simp only [List.mem_cons, List.mem_flatMap] at hstem
          rcases hstem with rfl | ⟨p, hp, hap⟩
          · have h0 : r = T.stem[imax.1]'(by omega) := by
              have := congrArg (fun l => l[0]?) hns
              simp [newStem] at this; exact this.symm
            rw [h0]; exact T.mem_stemFacts_fst (by omega)
          · rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
            have hlt : imax.1 + (idx + 1) < T.stem.length := by
              have hlen : rest.length + 1 = newStem.length := by rw [hns]; simp
              omega
            have hpeq : rest[idx] = T.stem[imax.1 + (idx + 1)]'hlt := by
              have h1' : (r :: rest)[idx + 1]'(by simp; omega) = rest[idx] := rfl
              have h2' : newStem[idx + 1]'(by rw [hns]; simp; omega) =
                  T.stem[imax.1 + (idx + 1)]'hlt := List.getElem_drop ..
              rw [← h1', ← h2']; simp only [hns]
            rw [hpeq] at hap
            simp only [List.not_mem_nil, or_false] at hap
            rcases hap with rfl | rfl
            · exact T.mem_stemFacts_fst _
            · exact T.mem_stemFacts_snd _ (by omega)
      · exact List.mem_append_left _ (List.mem_append_right _ hleft)
    · exact List.mem_append_right _ h3
  refine ⟨T', rfl, hT'_e, rfl, rfl, rfl, hns_ge2, ?_, ?_, ⟨imax.1, himax_lt_last, rfl⟩, ?_, ?_, ?_⟩
  · simpa [T', Tripath.u₀_eq_stem_zero, newStem] using himax_not
  · intro i hi hpos
    simp only [T', hns_len] at hi
    simp only [T', newStem, List.getElem_drop]
    exact hgt_mem (imax.1 + i) (by omega) (by omega)
  · intro hsn a ha b hb hab
    rcases hsn a (hsub_db a ha) b (hsub_db b hb) hab with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hdropped_not_mem : ∀ j (hj : j < imax.1), (T.stem[j]).1 ∉ T'.toDatabase := by
        intro j hj hin
        have hnd := T.keys_nodup
        rw [List.nodup_append, List.nodup_append] at hnd
        have hnd_get := List.nodup_iff_injective_getElem.mp hnd.1.1
        have hjS : bkey S (T.stem[j]).1 ∈ T.stem.map fun p => bkey S p.1 :=
          List.mem_map.mpr ⟨T.stem[j], List.getElem_mem _, rfl⟩
        rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at hin
        rcases List.mem_append.mp hin with h12 | h3
        · rcases List.mem_append.mp h12 with hstem | hleft
          · have hk := bkey_mem_of_mem_stemFacts T' hstem
            rcases List.mem_map.mp hk with ⟨p, hp, hpeq⟩
            rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
            simp only [T', hns_len] at hidx
            simp only [T', newStem, List.getElem_drop] at hpeq
            have h0eq : (T.stem.map fun p => bkey S p.1)[imax.1 + idx]'(by simp; omega) =
                (T.stem.map fun p => bkey S p.1)[j]'(by simp; omega) := by simpa using hpeq
            have := congrArg Fin.val (hnd_get (a₁ := ⟨imax.1 + idx, by simp; omega⟩)
              (a₂ := ⟨j, by simp; omega⟩) h0eq)
            simp at this; omega
          · have hmL := bkey_mem_of_mem_branchFacts T.leftBranch
              (fun i hi hlt => (T.left_blocks i hi hlt).1) hleft
            exact hnd.1.2.2 _ hjS _ hmL rfl
        · have hmR := bkey_mem_of_mem_branchFacts T.rightBranch
            (fun i hi hlt => (T.right_blocks i hi hlt).1) h3
          exact hnd.2.2 _ (List.mem_append_left _ hjS) _ hmR rfl
      rw [Tripath.mem_enforcedPairs_iff] at henf ⊢
      rcases henf with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hctr
      · by_cases hlt : i < imax.1
        · rcases hp with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact False.elim (hdropped_not_mem i hlt (h1 ▸ ha))
          · exact False.elim (hdropped_not_mem i hlt (h2 ▸ hb))
        · left
          refine ⟨i - imax.1, by simp only [T', hns_len]; omega, ?_⟩
          simp only [T', newStem, List.getElem_drop]
          have h1 : imax.1 + (i - imax.1) = i := by omega
          have h2 : imax.1 + (i - imax.1 + 1) = i + 1 := by omega
          simpa [h1, h2] using hp
      · exact Or.inr (Or.inl ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
      · exact Or.inr (Or.inr (Or.inr (by
          have hT'_d : T'.d = T.d := rfl
          have hT'_f : T'.f = T.f := rfl
          simpa [hT'_d, hT'_e, hT'_f] using hctr)))
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
  · exact id
  · exact id

theorem exists_left_truncated_at {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) {P : Finset α → Prop}
    (hP_u1 : ¬P (key S T.u₁)) (hP_esc : ∀ K, ¬P K → ¬(gSet S T.d T.e T.f ⊆ K)) :
    ∃ T' : Tripath (α := α) q,
      T'.d = T.d ∧ T'.e = T.e ∧ T'.f = T.f ∧
      T'.stem = T.stem ∧ T'.rightBranch = T.rightBranch ∧
      ¬P (key S T'.u₁) ∧
      (∀ i (hi : i < T'.leftBranch.length), i + 1 < T'.leftBranch.length →
        P (key S (T'.leftBranch[i]).2)) ∧
      (∃ k ≤ T.leftBranch.length, T'.leftBranch = T.leftBranch.take k) ∧
      (T.SolutionNice → T'.SolutionNice) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let Sidx : Finset (Fin T.leftBranch.length) :=
    Finset.univ.filter fun i => ¬P (key S (T.leftBranch[i.1]).2)
  have hSne : Sidx.Nonempty :=
    ⟨⟨T.leftBranch.length - 1, by have := T.left_len; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_u1⟩⟩
  let imin : Fin T.leftBranch.length := Sidx.min' hSne
  have himin_not : ¬P (key S (T.leftBranch[imin.1]).2) :=
    (Finset.mem_filter.mp (Finset.min'_mem Sidx hSne)).2
  have hlt_mem : ∀ j (hj : j < T.leftBranch.length), j < imin.1 →
      P (key S (T.leftBranch[j]).2) := by
    intro j hj hlt
    by_contra hnot
    have hle : imin ≤ ⟨j, hj⟩ :=
      Finset.min'_le Sidx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    exact Nat.not_lt.mpr hle hlt
  let newLeft := T.leftBranch.take (imin.1 + 1)
  have hnl_len : newLeft.length = imin.1 + 1 := by simp [newLeft]
  let T' : Tripath (α := α) q := {
    stem := T.stem
    leftBranch := newLeft
    rightBranch := T.rightBranch
    stem_len := T.stem_len
    left_len := by omega
    right_len := T.right_len
    stem_blocks := T.stem_blocks
    left_blocks := fun i hi hlt => by
      simp only [newLeft, List.getElem_take]; exact T.left_blocks i (by omega) (by omega)
    right_blocks := T.right_blocks
    keys_nodup := T.keys_nodup.sublist (List.Sublist.append_right
      (List.Sublist.append_left ((List.take_sublist (imin.1 + 1) T.leftBranch).map _) _) _)
    stem_edges := T.stem_edges
    left_edges := fun i hi => by
      simp only [newLeft, List.getElem_take]; exact T.left_edges i (by omega)
    right_edges := T.right_edges
    center_de := by simp only [newLeft, List.getElem_take]; exact T.center_de
    center_ef := T.center_ef
    escape_root := by simp only [newLeft, List.getElem_take]; exact T.escape_root
    escape_left := by
      have hlast : newLeft.length - 1 = imin.1 := by omega
      simp only [newLeft, List.getElem_take, hlast]; exact hP_esc _ himin_not
    escape_right := by simp only [newLeft, List.getElem_take]; exact T.escape_right
  }
  have hT'_d : T'.d = T.d := by simp [T', Tripath.d_eq_leftBranch_zero, newLeft]
  have hsub_db : ∀ a ∈ T'.toDatabase, a ∈ T.toDatabase := by
    intro a ha
    rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at ha ⊢
    rcases List.mem_append.mp ha with h12 | h3
    · rcases List.mem_append.mp h12 with hstem | hleft
      · exact List.mem_append_left _ (List.mem_append_left _ hstem)
      · exact List.mem_append_left _ (List.mem_append_right _
          (branchFacts_take_subset T.leftBranch (imin.1 + 1) (by omega) hleft))
    · exact List.mem_append_right _ h3
  refine ⟨T', hT'_d, rfl, rfl, rfl, rfl, ?_, ?_, ⟨imin.1 + 1, by omega, rfl⟩, ?_, ?_, ?_⟩
  · have hlast : newLeft.length - 1 = imin.1 := by omega
    simpa [T', Tripath.u₁_eq_leftBranch_last, newLeft, hlast] using himin_not
  · intro i hi hlt
    simp only [T', hnl_len] at hi hlt
    simp only [T', newLeft, List.getElem_take]
    exact hlt_mem i (by omega) (by omega)
  · intro hsn a ha b hb hab
    rcases hsn a (hsub_db a ha) b (hsub_db b hb) hab with henf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hdropped_not_mem : ∀ j (hj : j < T.leftBranch.length), imin.1 < j →
          (T.leftBranch[j]).2 ∉ T'.toDatabase := by
        intro j hj hgt hin
        have hnd := T.keys_nodup
        rw [List.nodup_append, List.nodup_append] at hnd
        have hnd_get := List.nodup_iff_injective_getElem.mp hnd.1.2.1
        rw [Tripath.toDatabase_eq_toFinset, List.mem_toFinset] at hin
        have hjL : bkey S (T.leftBranch[j]).2 ∈ T.leftBranch.map fun p => bkey S p.2 :=
          List.mem_map.mpr ⟨T.leftBranch[j], List.getElem_mem _, rfl⟩
        rcases List.mem_append.mp hin with h12 | h3
        · rcases List.mem_append.mp h12 with hstem | hleft
          · exact hnd.1.2.2 _ (bkey_mem_of_mem_stemFacts T hstem) _ hjL rfl
          · have hmL := bkey_mem_of_mem_branchFacts newLeft
              (fun i hi hlt => T'.left_blocks i hi hlt |>.1) hleft
            rcases List.mem_map.mp hmL with ⟨p, hp, hpeq⟩
            rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
            simp only [newLeft, List.getElem_take] at hpeq
            have h0eq : (T.leftBranch.map fun p => bkey S p.2)[idx]'(by simp; omega) =
                (T.leftBranch.map fun p => bkey S p.2)[j]'(by simp; omega) := by simpa using hpeq
            have := congrArg Fin.val (hnd_get (a₁ := ⟨idx, by simp; omega⟩)
              (a₂ := ⟨j, by simp; omega⟩) h0eq)
            simp at this; omega
        · have hmR := bkey_mem_of_mem_branchFacts T.rightBranch
            (fun i hi hlt => (T.right_blocks i hi hlt).1) h3
          exact hnd.2.2 _ (List.mem_append_right _ hjL) _ hmR rfl
      rw [Tripath.mem_enforcedPairs_iff] at henf ⊢
      rcases henf with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | hctr
      · exact Or.inl ⟨i, hi, hp⟩
      · by_cases hge : imin.1 ≤ i
        · rcases hp with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact False.elim (hdropped_not_mem (i + 1) hi (by omega) (h2 ▸ hb))
          · exact False.elim (hdropped_not_mem (i + 1) hi (by omega) (h1 ▸ ha))
        · refine Or.inr (Or.inl ⟨i, by simp only [T', hnl_len]; omega, ?_⟩)
          simpa only [T', newLeft, List.getElem_take] using hp
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, hp⟩))
      · exact Or.inr (Or.inr (Or.inr (by
          have hT'_e : T'.e = T.e := rfl
          have hT'_f : T'.f = T.f := rfl
          simpa [hT'_d, hT'_e, hT'_f] using hctr)))
    · right; left; exact ⟨rfl, hT'_d.symm⟩
    · right; right; exact ⟨hT'_d.symm, rfl⟩
  · intro hf; rw [T'.isForkTripath_iff, hT'_d]; exact T.isForkTripath_iff.mp hf
  · intro ht; rw [T'.isTriangleTripath_iff, hT'_d]; exact T.isTriangleTripath_iff.mp ht

/-- Generic stem-extension helper: extend `T.stem` past `u₀` using `ψ(L^{rev} ++ stem.tail^{rev})`
assuming every non-root stem block contains `c ∉ key(u₀)` and every block of `T.leftBranch`
contains some element outside `key(u₀)`. -/
theorem extend_stem_via_left {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hstem2 : 2 ≤ T.stem.length)
    {c : α} (hc_u0 : c ∉ key S T.u₀)
    (hstem_has : ∀ i (hi : i < T.stem.length), 0 < i → c ∈ key S (T.stem[i]).1)
    (hL_out : ∀ i (hi : i < T.leftBranch.length),
      ∃ w ∈ key S (T.leftBranch[i]).2, w ∉ key S T.u₀) :
    ∃ T' : Tripath (α := α ⊕ α) q,
      T'.d = Sum.inl ∘ T.d ∧ T'.e = Sum.inl ∘ T.e ∧ T'.f = Sum.inl ∘ T.f ∧
      T'.leftBranch = T.leftBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.rightBranch = T.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      2 ≤ T'.stem.length ∧
      (∀ i (hi : i < T'.stem.length),
        (∃ y : α, Sum.inr y ∈ key S (T'.stem[i]).1) ∨
        ∃ j : ℕ, ∃ hj : j < T.stem.length,
          bkey S (T'.stem[i]).1 = bkey S (Sum.inl ∘ (T.stem[j]'hj).1)) ∧
      (∀ x : α, Sum.inl x ∈ key S T'.u₀ → x ∈ key S T.u₁ ∧ x ∈ key S T.u₀) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let ψ : α → α ⊕ α := fun x => if x ∈ key S T.u₀ then Sum.inl x else Sum.inr x
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy; dsimp only [ψ] at hxy; split_ifs at hxy <;> simp_all
  have hψ_u0_key : bkey S (ψ ∘ T.u₀) = bkey S (Sum.inl ∘ T.u₀) := by
    funext i
    have hm : T.u₀ ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S T.u₀ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp [bkey_apply, ψ, hm]
  have hψ_u0_ne : Sum.inl ∘ T.u₀ ≠ ψ ∘ T.u₀ := by
    have hc_in_1 : c ∈ key S (T.stem[1]'(by omega)).2 := by
      rw [← key_eq_of_keyEq (T.stem_blocks 1 (by omega) (by omega)).1]
      exact hstem_has 1 (by omega) (by omega)
    obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (T.stem_edges 0 (by omega)) hc_in_1
    intro heq
    have hval := congrFun heq j
    simp only [Function.comp_apply, ψ, show T.u₀ j = c from hj, hc_u0, ↓reduceIte] at hval
    cases hval
  let extL := T.leftBranch.reverse.map fun p => (ψ ∘ p.2, ψ ∘ p.1)
  let extP := T.stem.tail.reverse.map fun p => (ψ ∘ p.2, ψ ∘ p.1)
  let origTail : List (Fact (α ⊕ α) S.arity × Fact (α ⊕ α) S.arity) :=
    T.stem.tail.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
  let newStem := extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)] ++ origTail
  have hL_len : extL.length = T.leftBranch.length := by simp [extL]
  have hP_len : extP.length = T.stem.length - 1 := by simp [extP]
  have hO_len : origTail.length = T.stem.length - 1 := by simp [origTail]
  have hns_len : newStem.length =
      T.leftBranch.length + (T.stem.length - 1) + 1 + (T.stem.length - 1) := by
    simp [newStem, hL_len, hP_len, hO_len]; omega
  have hns_0 : (newStem[0]'(by have := T.left_len; omega)).1 = ψ ∘ T.u₁ := by
    have h0 : 0 < extL.length := by have := T.left_len; omega
    simp only [newStem, List.append_assoc, List.getElem_append_left h0, extL, List.getElem_map,
      List.getElem_reverse]
    simp [Tripath.u₁_eq_leftBranch_last]
  have hns_last : newStem[newStem.length - 1]'(by have := T.left_len; omega) =
      (Sum.inl ∘ (T.stem[T.stem.length - 1]'(by omega)).1,
       Sum.inl ∘ (T.stem[T.stem.length - 1]'(by omega)).2) := by
    have hge : (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ newStem.length - 1 := by
      simp [hL_len, hP_len, hns_len]; omega
    have hidx : newStem.length - 1 - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length =
        T.stem.length - 2 := by simp [hL_len, hP_len, hns_len]; omega
    have hget : newStem[newStem.length - 1]'(by have := T.left_len; omega) =
        origTail[T.stem.length - 2]'(by omega) := by
      calc
        newStem[newStem.length - 1]'(by have := T.left_len; omega)
            = origTail[newStem.length - 1 -
                (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length]'(by omega) :=
          List.getElem_append_right hge
        _ = origTail[T.stem.length - 2]'(by omega) := by congr 1
    rw [hget]
    simp only [origTail, List.getElem_map, List.getElem_tail]
    have h1 : T.stem.length - 2 + 1 = T.stem.length - 1 := by omega
    simp only [h1]
  have hfresh_extL : ∀ k ∈ extL.map (fun p => bkey S p.1),
      ∃ i : Fin S.keyArity, ∃ w : α, k i = Sum.inr w := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q0, hq0, rfl⟩
    rw [List.mem_reverse] at hq0
    rcases List.mem_iff_getElem.mp hq0 with ⟨idx, hidx, rfl⟩
    obtain ⟨w, hw_in, hw_out⟩ := hL_out idx hidx
    rcases Finset.mem_image.mp hw_in with ⟨i, -, hi⟩
    refine ⟨i, w, ?_⟩
    simp only [bkey_apply, Function.comp_apply, ψ, show (T.leftBranch[idx]).2 _ = w from hi, hw_out,
      ↓reduceIte]
  have hfresh_extP : ∀ k ∈ extP.map (fun p => bkey S p.1),
      ∃ i : Fin S.keyArity, ∃ w : α, k i = Sum.inr w := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q0, hq0, rfl⟩
    rw [List.mem_reverse] at hq0
    rcases List.mem_iff_getElem.mp hq0 with ⟨idx, hidx, rfl⟩
    rw [List.length_tail] at hidx; rw [List.getElem_tail]
    have hc_mem : c ∈ key S (T.stem[idx + 1]'(by omega)).2 := by
      rw [← key_eq_of_keyEq (T.stem_blocks (idx + 1) (by omega) (by omega)).1]
      exact hstem_has (idx + 1) (by omega) (by omega)
    rcases Finset.mem_image.mp hc_mem with ⟨i, -, hi⟩
    refine ⟨i, c, ?_⟩
    simp only [bkey_apply, Function.comp_apply, ψ,
      show (T.stem[idx + 1]'(by omega)).2 _ = c from hi, hc_u0, ↓reduceIte]
  have hkeys_nd : ((newStem.map fun p => bkey S p.1) ++
      ((T.leftBranch.map fun p =>
        (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2) ++
      ((T.rightBranch.map fun p =>
        (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2)).Nodup := by
    let oldKeys := ((T.stem.map fun p => bkey S p.1) ++
      (T.leftBranch.map fun p => bkey S p.2) ++
      (T.rightBranch.map fun p => bkey S p.2)).map (fun k => Sum.inl (β := α) ∘ k)
    have hold_nd : oldKeys.Nodup :=
      T.keys_nodup.map (fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i))
    have htail_eq : (((Sum.inl ∘ T.u₀, ψ ∘ T.u₀) :: origTail).map fun p => bkey S p.1) =
        (T.stem.map fun p => bkey S p.1).map (fun k => Sum.inl ∘ k) := by
      cases hs : T.stem with
      | nil => simp [hs] at hstem2
      | cons r rest =>
        have hu0r : T.u₀ = r.1 := by simp [Tripath.u₀_eq_stem_zero, hs]
        simp only [origTail, hs, hu0r, List.tail_cons, List.map_cons, List.map_map]
        rfl
    have hnew_part_eq : ((extL ++ extP).map fun p => bkey S p.1) =
        ((T.leftBranch.reverse.map fun p => bkey S p.2) ++
         (T.stem.tail.reverse.map fun p => bkey S p.1)).map (fun k => ψ ∘ k) := by
      rw [List.map_append, List.map_append]; congr 1
      · simp only [extL, List.map_map]
        apply List.map_congr_left; intro p _; rfl
      · rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro p hp; rw [List.mem_reverse] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
        rw [List.length_tail] at hidx; rw [List.getElem_tail]
        have hblk := T.stem_blocks (idx + 1) (by omega) (by omega)
        funext i; exact congrArg ψ (congrFun hblk.1.symm i)
    have hnew_nd : ((extL ++ extP).map fun p => bkey S p.1).Nodup := by
      rw [hnew_part_eq]
      apply List.Nodup.map (fun _ _ h => funext fun i => hψ_inj (congrFun h i))
      have hnd1 := T.keys_nodup
      rw [List.nodup_append, List.nodup_append] at hnd1
      rw [List.nodup_append]
      refine ⟨by rw [List.map_reverse, List.nodup_reverse]; exact hnd1.1.2.1,
        by rw [List.map_reverse, List.nodup_reverse]
           exact hnd1.1.1.sublist ((List.tail_sublist T.stem).map _), fun a ha b hb heq => ?_⟩
      rw [List.map_reverse, List.mem_reverse] at ha hb
      exact hnd1.1.2.2 b ((List.tail_sublist T.stem).map _ |>.subset hb) a ha heq.symm
    have hfull_eq : (newStem.map fun p => bkey S p.1) ++
        ((T.leftBranch.map fun p =>
          (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2) ++
        ((T.rightBranch.map fun p =>
          (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2) =
        ((extL ++ extP).map fun p => bkey S p.1) ++ oldKeys := by
      have hmid : (newStem.map fun p => bkey S p.1) =
          ((extL ++ extP).map fun p => bkey S p.1) ++
          ((T.stem.map fun p => bkey S p.1).map fun k => Sum.inl ∘ k) := by
        dsimp only [newStem]
        rw [List.map_append, List.map_append, List.append_assoc]; congr 1
      rw [hmid]; simp only [oldKeys, List.map_append, List.map_map, List.append_assoc]; rfl
    rw [hfull_eq, List.nodup_append]
    refine ⟨hnew_nd, hold_nd, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp hb with ⟨b0, -, rfl⟩
    rw [List.map_append, List.mem_append] at ha
    rcases ha.elim (hfresh_extL a) (hfresh_extP a) with ⟨i, _, hi⟩
    have hbad := congrFun heq i; rw [hi] at hbad; cases hbad
  let T' : Tripath (α := α ⊕ α) q := {
    stem := newStem
    leftBranch := T.leftBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    rightBranch := T.rightBranch.map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
    stem_len := by have := T.left_len; omega
    left_len := by simp [T.left_len]
    right_len := by simp [T.right_len]
    stem_blocks := fun i hi hpos => by
      by_cases h1 : i < extL.length
      · have h1' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by simp; omega
        have h1'' : i < (extL ++ extP).length := by simp; omega
        simp only [newStem, List.getElem_append_left h1', List.getElem_append_left h1'',
          List.getElem_append_left h1, extL, List.getElem_map, List.getElem_reverse]
        have hblk := T.left_blocks (T.leftBranch.length - 1 - i) (by omega) (by omega)
        exact ⟨(keyEq_map_iff hψ_inj).mpr hblk.1.symm,
          fun heq => hblk.2 (funext fun j => hψ_inj (congrFun heq j)).symm⟩
      · by_cases h2 : i < (extL ++ extP).length
        · have h2' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
            simp at h2 ⊢; omega
          simp only [newStem, List.getElem_append_left h2', List.getElem_append_left h2,
            List.getElem_append_right (show extL.length ≤ i by omega), extP, List.getElem_map,
            List.getElem_reverse, List.getElem_tail]
          have hlen_t : T.stem.tail.length = T.stem.length - 1 := List.length_tail
          have hblk := T.stem_blocks (T.stem.tail.length - 1 - (i - extL.length) + 1)
            (by omega) (by omega)
          exact ⟨(keyEq_map_iff hψ_inj).mpr hblk.1.symm,
            fun heq => hblk.2 (funext fun j => hψ_inj (congrFun heq j)).symm⟩
        · by_cases h3 : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length
          · have hidx0 : i - (extL ++ extP).length = 0 := by simp at h2 h3 ⊢; omega
            simp only [newStem, List.getElem_append_left h3,
              List.getElem_append_right (show (extL ++ extP).length ≤ i by omega), hidx0,
              List.getElem_singleton]
            exact ⟨hψ_u0_key.symm, hψ_u0_ne⟩
          · have hge3 : (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ i := by omega
            simp only [newStem, List.getElem_append_right hge3, origTail, List.getElem_map,
              List.getElem_tail]
            have hblk := T.stem_blocks
              (i - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length + 1)
              (by simp [hL_len, hP_len] at hge3 ⊢; omega) (by omega)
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
      by_cases h1 : i + 1 < extL.length
      · have h1a' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by simp; omega
        have h1a'' : i < (extL ++ extP).length := by simp; omega
        have h1b' : i + 1 < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by simp; omega
        have h1b'' : i + 1 < (extL ++ extP).length := by simp; omega
        simp only [newStem, List.getElem_append_left h1a', List.getElem_append_left h1a'',
          List.getElem_append_left (show i < extL.length by omega), List.getElem_append_left h1b',
          List.getElem_append_left h1b'', List.getElem_append_left h1, extL, List.getElem_map,
          List.getElem_reverse]
        have hedge := T.left_edges (T.leftBranch.length - 1 - (i + 1)) (by omega)
        have hsub : T.leftBranch.length - 1 - (i + 1) + 1 = T.leftBranch.length - 1 - i := by omega
        simp only [hsub] at hedge; exact (hedge.symm).map ψ
      · by_cases h1b : i + 1 = extL.length
        · have h1a' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by simp; omega
          have h1a'' : i < (extL ++ extP).length := by simp; omega
          have h2b' : i + 1 < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
            simp [hP_len]; omega
          have h2b'' : i + 1 < (extL ++ extP).length := by simp [hP_len]; omega
          simp only [newStem, List.getElem_append_left h1a', List.getElem_append_left h1a'',
            List.getElem_append_left (show i < extL.length by omega), List.getElem_append_left h2b',
            List.getElem_append_left h2b'',
            List.getElem_append_right (show extL.length ≤ i + 1 by omega), extL, extP,
            List.getElem_map, List.getElem_reverse, List.getElem_tail]
          apply Or.inl
          have hidxL : T.leftBranch.length - 1 - i = 0 := by omega
          have hidxP : T.stem.tail.length - 1 -
              (i + 1 - (List.map (fun p => (ψ ∘ p.2, ψ ∘ p.1)) T.leftBranch.reverse).length) + 1 =
              T.stem.length - 1 := by
            simp only [List.length_tail, List.length_map, List.length_reverse]
            simp only [extL, List.length_map, List.length_reverse] at h1b; omega
          simp only [hidxL, hidxP]
          exact matchesPair_map ψ T.center_de
        · by_cases h2 : i + 1 < (extL ++ extP).length
          · have h2a' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
              simp at h2 ⊢; omega
            have h2b' : i + 1 < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
              simp at h2 ⊢; omega
            simp only [newStem, List.getElem_append_left h2a',
              List.getElem_append_left (show i < (extL ++ extP).length by omega),
              List.getElem_append_right (show extL.length ≤ i by omega),
              List.getElem_append_left h2b', List.getElem_append_left h2,
              List.getElem_append_right (show extL.length ≤ i + 1 by omega), extP, List.getElem_map,
              List.getElem_reverse, List.getElem_tail]
            have hlen_t : T.stem.tail.length = T.stem.length - 1 := List.length_tail
            have hidx : T.stem.tail.length - 1 - (i + 1 - extL.length) + 1 + 1 =
                T.stem.tail.length - 1 - (i - extL.length) + 1 := by simp [hP_len] at h2; omega
            have hedge := T.stem_edges (T.stem.tail.length - 1 - (i + 1 - extL.length) + 1)
              (by simp [hP_len] at h2; omega)
            simp only [hidx] at hedge; exact (hedge.symm).map ψ
          · by_cases h2b : i + 1 = (extL ++ extP).length
            · have h2a' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
                simp at h2b ⊢; omega
              have h3b' : i + 1 < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
                simp at h2b ⊢; omega
              have hidx0 : i + 1 - (extL ++ extP).length = 0 := by omega
              simp only [newStem, List.getElem_append_left h2a',
                List.getElem_append_left (show i < (extL ++ extP).length by omega),
                List.getElem_append_right
                  (show extL.length ≤ i by simp at h2b ⊢; omega),
                List.getElem_append_left h3b',
                List.getElem_append_right (show (extL ++ extP).length ≤ i + 1 by omega), hidx0,
                List.getElem_singleton, extP, List.getElem_map, List.getElem_reverse,
                List.getElem_tail]
              have hidx1 : T.stem.tail.length - 1 - (i - extL.length) + 1 = 1 := by
                rw [List.length_tail]; simp [hP_len] at h2b; omega
              simp only [hidx1]; exact ((T.stem_edges 0 (by omega)).symm).map ψ
            · by_cases h3b : i + 1 = (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length
              · have hidx0 : i - (extL ++ extP).length = 0 := by simp at h3b ⊢; omega
                have hidx0' :
                    i + 1 - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length = 0 := by omega
                simp only [newStem,
                  List.getElem_append_left
                    (show i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length by omega),
                  List.getElem_append_right
                    (show (extL ++ extP).length ≤ i by simp at h3b ⊢; omega),
                  hidx0, List.getElem_singleton,
                  List.getElem_append_right
                    (show (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ i + 1 by omega),
                  hidx0', origTail, List.getElem_map, List.getElem_tail]
                exact (T.stem_edges 0 (by omega)).map Sum.inl
              · have hge3 : (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ i := by
                  simp at h2 h2b h3b ⊢; omega
                have hge3' : (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ i + 1 := by
                  omega
                simp only [newStem, List.getElem_append_right hge3, List.getElem_append_right hge3',
                  origTail, List.getElem_map, List.getElem_tail]
                have hstep :
                    i + 1 - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length + 1 =
                    (i - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length + 1) + 1 := by omega
                simp only [hstep]
                exact (T.stem_edges
                  (i - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length + 1)
                  (by simp [hL_len, hP_len] at hge3 hi ⊢; omega)).map Sum.inl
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
      simp only [List.getElem_map, hns_last, hns_0, gSet_map S Sum.inl_injective, key_map]
      intro hsub; apply T.escape_left
      intro x hx
      have hm := hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
      dsimp only [ψ] at hye
      split_ifs at hye; simp_all [Tripath.u₁_eq_leftBranch_last]
    escape_left := by
      simp only [List.length_map, List.getElem_map, hns_last, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_left
    escape_right := by
      simp only [List.length_map, List.getElem_map, hns_last, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_right
  }
  have hT'_d : T'.d = Sum.inl ∘ T.d := by simp [T', Tripath.d_eq_leftBranch_zero]
  have hT'_e : T'.e = Sum.inl ∘ T.e := by simp [T', Tripath.e_eq_stem_last, hns_last]
  have hT'_f : T'.f = Sum.inl ∘ T.f := by simp [T', Tripath.f_eq_rightBranch_zero]
  refine ⟨T', hT'_d, hT'_e, hT'_f, rfl, rfl, by have := T.left_len; simp [T', hns_len]; omega,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [T'] at hi ⊢
    by_cases h1 : i < extL.length
    · left
      have h1' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by simp; omega
      have h1'' : i < (extL ++ extP).length := by simp; omega
      simp only [newStem, List.getElem_append_left h1', List.getElem_append_left h1'',
        List.getElem_append_left h1]
      have hmem : bkey S (extL[i]'h1).1 ∈ extL.map fun p => bkey S p.1 :=
        List.mem_map.mpr ⟨extL[i]'h1, List.getElem_mem _, rfl⟩
      rcases hfresh_extL _ hmem with ⟨idx, w, hidx⟩
      exact ⟨w, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩⟩
    · by_cases h2 : i < (extL ++ extP).length
      · left
        have h2' : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length := by
          simp at h2 ⊢; omega
        simp only [newStem, List.getElem_append_left h2', List.getElem_append_left h2,
          List.getElem_append_right (show extL.length ≤ i by omega)]
        have hidxp : i - extL.length < extP.length := by simp at h2; omega
        have hmem : bkey S (extP[i - extL.length]'hidxp).1 ∈ extP.map fun p => bkey S p.1 :=
          List.mem_map.mpr ⟨extP[i - extL.length]'hidxp, List.getElem_mem _, rfl⟩
        rcases hfresh_extP _ hmem with ⟨idx, w, hidx⟩
        exact ⟨w, Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, hidx⟩⟩
      · by_cases h3 : i < (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length
        · right
          have hidx0 : i - (extL ++ extP).length = 0 := by simp at h2 h3 ⊢; omega
          simp only [newStem, List.getElem_append_left h3,
            List.getElem_append_right (show (extL ++ extP).length ≤ i by omega), hidx0,
            List.getElem_singleton]
          exact ⟨0, by omega, rfl⟩
        · right
          have hge3 : (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length ≤ i := by omega
          simp only [newStem, List.getElem_append_right hge3, origTail, List.getElem_map,
            List.getElem_tail]
          exact ⟨i - (extL ++ extP ++ [(Sum.inl ∘ T.u₀, ψ ∘ T.u₀)]).length + 1,
            by simp [hL_len, hP_len, hns_len] at hi hge3 ⊢; omega, rfl⟩
  · intro x hx
    simp only [T', Tripath.u₀_eq_stem_zero, hns_0, key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hye⟩
    dsimp only [ψ] at hye
    split_ifs at hye with hyu0; simp_all
  · intro hf; change ¬MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact hf
  · intro ht; change MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact ht

/-- Extend `T.leftBranch` past `u₁` using `ψ(L.init^{rev} ++ stem^{rev})` whenever every non-leaf
block of `L` contains `c ∈ key(e) \ key(u₁)` AND every block of `T.stem` contains some element not
in `key(u₁)`. -/
theorem extend_left_via_stem {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) (hstem2 : 2 ≤ T.stem.length)
    {c : α} (hc_e : c ∈ key S T.e) (hc_u1 : c ∉ key S T.u₁)
    (hL_has : ∀ i (hi : i < T.leftBranch.length), i + 1 < T.leftBranch.length →
      c ∈ key S (T.leftBranch[i]).2)
    (hstem_out : ∀ i (hi : i < T.stem.length), ∃ x ∈ key S (T.stem[i]).1, x ∉ key S T.u₁) :
    ∃ T' : Tripath (α := α ⊕ α) q,
      T'.d = Sum.inl ∘ T.d ∧ T'.e = Sum.inl ∘ T.e ∧ T'.f = Sum.inl ∘ T.f ∧
      T'.stem = T.stem.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      T'.rightBranch = T.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) ∧
      (∀ x : α, Sum.inl x ∈ key S T'.u₁ → x ∈ key S T.u₀ ∧ x ∈ key S T.u₁) ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧
      (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  let k := T.leftBranch.length
  let m := T.stem.length
  let ψ : α → α ⊕ α := fun x => if x ∈ key S T.u₁ then Sum.inl x else Sum.inr x
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy; dsimp only [ψ] at hxy; split_ifs at hxy <;> simp_all
  have hψ_u1_key : bkey S (ψ ∘ T.u₁) = bkey S (Sum.inl ∘ T.u₁) := by
    funext i
    have hm : T.u₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S T.u₁ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp [bkey_apply, ψ, hm]
  have hψ_u1_ne : ψ ∘ T.u₁ ≠ Sum.inl ∘ T.u₁ := by
    have hpos : ∃ j : Fin S.arity, T.u₁ j = c := by
      by_cases hk1 : k = 1
      · have hu1d : T.u₁ = T.d := by
          simp [Tripath.u₁_eq_leftBranch_last, Tripath.d_eq_leftBranch_zero, k, hk1]
        rw [hu1d]
        exact exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl T.center_de) hc_e
      · have hk2 : 2 ≤ k := by have := T.left_len; omega
        have hedge := T.left_edges (k - 2) (by omega)
        have hu1_eq : (T.leftBranch[k - 2 + 1]'(by omega)).2 = T.u₁ := by
          simp only [Tripath.u₁_eq_leftBranch_last, k]; congr 2; omega
        rw [hu1_eq] at hedge
        have hc_prev : c ∈ key S (T.leftBranch[k - 2]'(by omega)).1 := by
          rw [key_eq_of_keyEq (T.left_blocks (k - 2) (by omega) (by omega)).1]
          exact hL_has (k - 2) (by omega) (by omega)
        exact exists_pos_eq_of_matchesUnord_mem_key htwd hedge.symm hc_prev
    rcases hpos with ⟨j, hj⟩
    intro heq
    have hval := congrFun heq j
    simp only [Function.comp_apply, ψ, hj, hc_u1, ↓reduceIte] at hval
    cases hval
  let origInit : List (Fact (α ⊕ α) S.arity × Fact (α ⊕ α) S.arity) :=
    (T.leftBranch.take (k - 1)).map fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)
  let revLInit := (T.leftBranch.take (k - 1)).reverse.map fun p => (ψ ∘ p.2, ψ ∘ p.1)
  let revStem := T.stem.reverse.map fun p => (ψ ∘ p.2, ψ ∘ p.1)
  let newLeft := origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit ++ revStem
  have hOI_len : origInit.length = k - 1 := by simp [origInit, k]
  have hRL_len : revLInit.length = k - 1 := by simp [revLInit, k]
  have hRS_len : revStem.length = m := by simp [revStem, m]
  have hnl_len : newLeft.length = (k - 1) + 1 + (k - 1) + m := by
    simp [newLeft, hOI_len, hRL_len, hRS_len]; omega
  have hnl_0 : (newLeft[0]'(by omega)).2 = Sum.inl ∘ T.d := by
    by_cases hk1 : k = 1
    · have h0 : origInit.length = 0 := by omega
      have hlt : 0 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by simp
      have hlt2 : 0 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp
      simp only [newLeft, List.getElem_append_left hlt, List.getElem_append_left hlt2,
        List.getElem_append_right (show origInit.length ≤ 0 by omega), h0, Nat.sub_zero,
        List.getElem_singleton]
      simp [Tripath.u₁_eq_leftBranch_last, Tripath.d_eq_leftBranch_zero, k, hk1]
    · have h0 : 0 < origInit.length := by have := T.left_len; omega
      have hlt : 0 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
        simp
      have hlt2 : 0 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp
      simp only [newLeft, List.getElem_append_left hlt, List.getElem_append_left hlt2,
        List.getElem_append_left h0, origInit, List.getElem_map, List.getElem_take]
      rfl
  have hnl_last : (newLeft[newLeft.length - 1]'(by omega)).2 = ψ ∘ T.u₀ := by
    have hge :
        (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ newLeft.length - 1 := by
      simp [hOI_len, hRL_len, hnl_len]; omega
    have hidx : newLeft.length - 1 -
        (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length = m - 1 := by
      simp [hOI_len, hRL_len, hnl_len]; omega
    have hget : newLeft[newLeft.length - 1]'(by omega) = revStem[m - 1]'(by omega) := by
      calc
        newLeft[newLeft.length - 1]'(by omega)
            = revStem[newLeft.length - 1 -
                (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length]'(by omega) :=
          List.getElem_append_right hge
        _ = revStem[m - 1]'(by omega) := by congr 1
    rw [hget]
    simp only [revStem, List.getElem_map, List.getElem_reverse, Tripath.u₀_eq_stem_zero]
    have h0 : T.stem.length - 1 - (m - 1) = 0 := by simp [m]
    simp only [h0]
  have hfresh_revL : ∀ keyf ∈ revLInit.map (fun p => bkey S p.2),
      ∃ i : Fin S.keyArity, ∃ x : α, keyf i = Sum.inr x := by
    intro keyf hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q0, hq0, rfl⟩
    rw [List.mem_reverse] at hq0
    rcases List.mem_iff_getElem.mp hq0 with ⟨idx, hidx, rfl⟩
    rw [List.length_take] at hidx
    have hidx' : idx < k - 1 := by omega
    rw [List.getElem_take]
    have hblk := (T.left_blocks idx (by omega) (by omega)).1
    have hcm : c ∈ key S (T.leftBranch[idx]'(by omega)).1 := by
      rw [key_eq_of_keyEq hblk]; exact hL_has idx (by omega) (by omega)
    rcases Finset.mem_image.mp hcm with ⟨i, -, hi⟩
    refine ⟨i, c, ?_⟩
    simp only [bkey_apply, Function.comp_apply, ψ,
      show (T.leftBranch[idx]'(by omega)).1 _ = c from hi, hc_u1, ↓reduceIte]
  have hfresh_revS : ∀ keyf ∈ revStem.map (fun p => bkey S p.2),
      ∃ i : Fin S.keyArity, ∃ x : α, keyf i = Sum.inr x := by
    intro keyf hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q0, hq0, rfl⟩
    rw [List.mem_reverse] at hq0
    rcases List.mem_iff_getElem.mp hq0 with ⟨idx, hidx, rfl⟩
    obtain ⟨x, hx_in, hx_not⟩ := hstem_out idx hidx
    rcases Finset.mem_image.mp hx_in with ⟨i, -, hi⟩
    refine ⟨i, x, ?_⟩
    simp only [bkey_apply, Function.comp_apply, ψ,
      show (T.stem[idx]).1 _ = x from hi, hx_not, ↓reduceIte]
  have hkeys_nd : (((T.stem.map fun p =>
      (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.1) ++
      (newLeft.map fun p => bkey S p.2) ++
      ((T.rightBranch.map fun p =>
        (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2)).Nodup := by
    let oldKeys := ((T.stem.map fun p => bkey S p.1) ++
        (T.leftBranch.map fun p => bkey S p.2) ++
        (T.rightBranch.map fun p => bkey S p.2)).map (fun f => Sum.inl (β := α) ∘ f)
    have hold_nd : oldKeys.Nodup :=
      T.keys_nodup.map (fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i))
    have horig_eq : ((origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).map
        fun p : Fact (α ⊕ α) S.arity × Fact (α ⊕ α) S.arity => bkey S p.2) =
        (T.leftBranch.map fun p => bkey S p.2).map (fun f => Sum.inl (β := α) ∘ f) := by
      have hsplit :
          T.leftBranch =
            T.leftBranch.take (k - 1) ++ [T.leftBranch[k - 1]'(by have := T.left_len; omega)] := by
        apply List.ext_getElem
        · simp [k]; have := T.left_len; omega
        · intro i h1 h2
          by_cases hlt : i < k - 1
          · rw [List.getElem_append_left (by simp [k]; omega), List.getElem_take]
          · have heq : i = k - 1 := by omega
            subst heq
            rw [List.getElem_append_right (by simp [k])]
            simp
      conv_rhs => rw [hsplit]
      simp only [origInit, List.map_append, List.map_singleton, List.map_map, Function.comp_def]
      rfl
    have hnew_eq : ((revLInit ++ revStem).map fun p => bkey S p.2) =
        (((T.leftBranch.take (k - 1)).reverse.map fun p => bkey S p.2) ++
         (T.stem.reverse.map fun p => bkey S p.1)).map (fun f => ψ ∘ f) := by
      rw [List.map_append, List.map_append]; congr 1
      · rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro p hp; rw [List.mem_reverse] at hp
        rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
        rw [List.length_take] at hidx; rw [List.getElem_take]
        have hblk := (T.left_blocks idx (by omega) (by omega)).1
        funext i; exact congrArg ψ (congrFun hblk i)
      · simp only [revStem, List.map_map]
        apply List.map_congr_left; intro p _; rfl
    have hnew_nd : ((revLInit ++ revStem).map fun p => bkey S p.2).Nodup := by
      rw [hnew_eq]
      apply List.Nodup.map (fun _ _ h => funext fun i => hψ_inj (congrFun h i))
      have hnd1 := T.keys_nodup
      rw [List.nodup_append, List.nodup_append] at hnd1
      rw [List.nodup_append]
      refine ⟨by rw [List.map_reverse, List.nodup_reverse]
                 exact hnd1.1.2.1.sublist ((List.take_sublist (k - 1) T.leftBranch).map _),
        by rw [List.map_reverse, List.nodup_reverse]; exact hnd1.1.1, fun a ha b hb heq => ?_⟩
      rw [List.map_reverse, List.mem_reverse] at ha hb
      exact hnd1.1.2.2 b hb a ((List.take_sublist (k - 1) T.leftBranch).map _ |>.subset ha) heq.symm
    have hperm' : (((T.stem.map fun p =>
        (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.1) ++
        (newLeft.map fun p => bkey S p.2) ++
        ((T.rightBranch.map fun p =>
          (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2)).Perm
        (((revLInit ++ revStem).map fun p => bkey S p.2) ++ oldKeys) := by
      have hnl_map : (newLeft.map fun p => bkey S p.2) =
          ((T.leftBranch.map fun p => bkey S p.2).map fun f => Sum.inl ∘ f) ++
          ((revLInit ++ revStem).map fun p => bkey S p.2) := by
        dsimp only [newLeft]
        rw [List.append_assoc (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]) revLInit revStem,
          List.map_append, horig_eq]
      have hold_eq : oldKeys =
          ((T.stem.map fun p =>
            (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.1) ++
          ((T.leftBranch.map fun p => bkey S p.2).map fun f => Sum.inl ∘ f) ++
          ((T.rightBranch.map fun p =>
            (Sum.inl (β := α) ∘ p.1, Sum.inl (β := α) ∘ p.2)).map fun p => bkey S p.2) := by
        simp only [oldKeys, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
        rfl
      rw [hnl_map, hold_eq]
      have h1 : ∀ (A B C D : List (Fin S.keyArity → α ⊕ α)),
          (A ++ (B ++ C) ++ D).Perm (C ++ (A ++ B ++ D)) := by
        intro A B C D
        have p1 : A ++ (B ++ C) ++ D = (A ++ B) ++ (C ++ D) := by simp [List.append_assoc]
        have p2 : ((A ++ B) ++ (C ++ D)).Perm ((C ++ D) ++ (A ++ B)) := List.perm_append_comm
        have p3 : (C ++ D) ++ (A ++ B) = C ++ (D ++ (A ++ B)) := by simp [List.append_assoc]
        have p4 : (C ++ (D ++ (A ++ B))).Perm (C ++ ((A ++ B) ++ D)) :=
          List.Perm.append_left C List.perm_append_comm
        have p5 : C ++ ((A ++ B) ++ D) = C ++ (A ++ B ++ D) := by simp [List.append_assoc]
        rw [p1, ← p5]
        exact p2.trans (p3 ▸ p4)
      exact h1 _ _ _ _
    rw [hperm'.nodup_iff, List.nodup_append]
    refine ⟨hnew_nd, hold_nd, fun a ha b hb heq => ?_⟩
    rcases List.mem_map.mp hb with ⟨b0, -, rfl⟩
    rw [List.map_append, List.mem_append] at ha
    rcases ha.elim (hfresh_revL a) (hfresh_revS a) with ⟨i, x, hi⟩
    have hbad := congrFun heq i; rw [hi] at hbad; cases hbad
  let T' : Tripath (α := α ⊕ α) q := {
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
      by_cases h1 : i < origInit.length
      · have h1' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
          simp; omega
        have h1'' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp; omega
        simp only [newLeft, List.getElem_append_left h1', List.getElem_append_left h1'',
          List.getElem_append_left h1, origInit, List.getElem_map, List.getElem_take]
        have hblk := T.left_blocks i (by omega) (by omega)
        exact ⟨(keyEq_map_iff Sum.inl_injective).mpr hblk.1,
          fun heq => hblk.2 (funext fun j => Sum.inl.inj (congrFun heq j))⟩
      · by_cases h2 : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length
        · have h2' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
            simp at h2 ⊢; omega
          have hidx0 : i - origInit.length = 0 := by simp at h1 h2 ⊢; omega
          simp only [newLeft, List.getElem_append_left h2', List.getElem_append_left h2,
            List.getElem_append_right (show origInit.length ≤ i by omega), hidx0,
            List.getElem_singleton]
          exact ⟨hψ_u1_key, hψ_u1_ne⟩
        · by_cases h3 : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length
          · simp only [newLeft, List.getElem_append_left h3,
              List.getElem_append_right
                (show (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length ≤ i by omega),
              revLInit, List.getElem_map, List.getElem_reverse, List.getElem_take]
            have hlen_tk : (T.leftBranch.take (k - 1)).length = k - 1 := by simp [k]
            have hblk := T.left_blocks
              ((T.leftBranch.take (k - 1)).length - 1 -
                (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length))
              (by have := T.left_len; simp [hOI_len, hRL_len, hlen_tk, k] at h2 h3 ⊢; omega)
              (by have := T.left_len; simp [hOI_len, hRL_len, hlen_tk, k] at h2 h3 ⊢; omega)
            exact ⟨(keyEq_map_iff hψ_inj).mpr hblk.1.symm,
              fun heq => hblk.2 (funext fun j => hψ_inj (congrFun heq j)).symm⟩
          · have hge3 : (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ i := by
              omega
            simp only [newLeft, List.getElem_append_right hge3, revStem, List.getElem_map,
              List.getElem_reverse]
            have hpos : 0 < T.stem.length - 1 -
                (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length) := by
              simp [hOI_len, hRL_len, hnl_len, m] at hge3 hlt ⊢; omega
            have hblk := T.stem_blocks
              (T.stem.length - 1 -
                (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length))
              (by omega) hpos
            exact ⟨(keyEq_map_iff hψ_inj).mpr hblk.1.symm,
              fun heq => hblk.2 (funext fun j => hψ_inj (congrFun heq j)).symm⟩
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
      by_cases h1 : i + 1 < origInit.length
      · have h1a' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
          simp; omega
        have h1a'' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp; omega
        have h1b' : i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
          simp; omega
        have h1b'' : i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp; omega
        simp only [newLeft, List.getElem_append_left h1a', List.getElem_append_left h1a'',
          List.getElem_append_left (show i < origInit.length by omega),
          List.getElem_append_left h1b', List.getElem_append_left h1b'',
          List.getElem_append_left h1, origInit, List.getElem_map, List.getElem_take]
        exact (T.left_edges i (by omega)).map Sum.inl
      · by_cases h1b : i + 1 = origInit.length
        · have h1a' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
            simp; omega
          have h1a'' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp; omega
          have h2b' : i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
            simp; omega
          have h2b'' : i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by simp; omega
          have hidx0 : i + 1 - origInit.length = 0 := by omega
          simp only [newLeft, List.getElem_append_left h1a', List.getElem_append_left h1a'',
            List.getElem_append_left (show i < origInit.length by omega),
            List.getElem_append_left h2b', List.getElem_append_left h2b'',
            List.getElem_append_right (show origInit.length ≤ i + 1 by omega), hidx0,
            List.getElem_singleton, origInit, List.getElem_map, List.getElem_take]
          have hedge := T.left_edges i (by omega)
          have hsub : i + 1 = k - 1 := by omega
          simpa [Tripath.u₁_eq_leftBranch_last, k, hsub] using hedge.map Sum.inl
        · by_cases h2 : i + 1 = (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length
          · have h2a' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
              simp at h2 ⊢; omega
            have h2a'' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length := by omega
            have hidx0 : i - origInit.length = 0 := by simp at h2 ⊢; omega
            by_cases hk1 : k = 1
            · have hge3 :
                  (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ i + 1 := by
                simp [hRL_len, hk1] at h2 ⊢; omega
              have hidx0' :
                  i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length = 0 := by
                simp [hRL_len, hk1] at h2 ⊢; omega
              simp only [newLeft, List.getElem_append_left h2a', List.getElem_append_left h2a'',
                List.getElem_append_right (show origInit.length ≤ i by simp at h2 ⊢; omega),
                hidx0, List.getElem_singleton, List.getElem_append_right hge3, hidx0', revStem,
                List.getElem_map, List.getElem_reverse]
              have hu1d : T.u₁ = T.d := by
                simp [Tripath.u₁_eq_leftBranch_last, Tripath.d_eq_leftBranch_zero, k, hk1]
              simp only [hu1d, Nat.sub_zero]; exact Or.inl (matchesPair_map ψ T.center_de)
            · have h3b' :
                  i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
                simp [hRL_len] at h2 ⊢; have := T.left_len; omega
              have hidx0' : i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length = 0 := by
                omega
              simp only [newLeft, List.getElem_append_left h2a', List.getElem_append_left h2a'',
                List.getElem_append_right (show origInit.length ≤ i by simp at h2 ⊢; omega),
                hidx0, List.getElem_singleton, List.getElem_append_left h3b',
                List.getElem_append_right
                  (show (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length ≤ i + 1 by omega),
                hidx0', revLInit, List.getElem_map, List.getElem_reverse, List.getElem_take]
              have hidx : (T.leftBranch.take (k - 1)).length - 1 - 0 = k - 2 := by
                simp [k]; have := T.left_len; omega
              simp only [hidx]
              have hedge := T.left_edges (k - 2) (by have := T.left_len; omega)
              have hsub : k - 2 + 1 = k - 1 := by have := T.left_len; omega
              simpa [Tripath.u₁_eq_leftBranch_last, k, hsub] using (hedge.symm).map ψ
          · by_cases h3 : i + 1 < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length
            · have h3a' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
                omega
              have hge2 : (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length ≤ i := by
                simp at h1 h1b h2 ⊢; omega
              have hge2' : (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length ≤ i + 1 := by omega
              simp only [newLeft, List.getElem_append_left h3a', List.getElem_append_right hge2,
                List.getElem_append_left h3, List.getElem_append_right hge2', revLInit,
                List.getElem_map, List.getElem_reverse, List.getElem_take]
              have hlen_tk : (T.leftBranch.take (k - 1)).length = k - 1 := by simp [k]
              have hidx : (T.leftBranch.take (k - 1)).length - 1 -
                  (i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length) + 1 =
                  (T.leftBranch.take (k - 1)).length - 1 -
                  (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length) := by
                simp [hRL_len, hOI_len, hlen_tk] at h3 hge2 ⊢; omega
              have hedge := T.left_edges
                ((T.leftBranch.take (k - 1)).length - 1 -
                  (i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length))
                (by simp [hRL_len, hOI_len, hlen_tk] at h3 hge2 ⊢; omega)
              simp only [hidx] at hedge; exact (hedge.symm).map ψ
            · by_cases h3b :
                i + 1 = (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length
              · have h3a' : i < (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length := by
                  omega
                have hge2 : (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length ≤ i := by
                  simp [hRL_len] at h2 h3b ⊢; omega
                have hge3 :
                    (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ i + 1 := by
                  omega
                have hidx0' : i + 1 -
                    (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length = 0 := by omega
                simp only [newLeft, List.getElem_append_left h3a', List.getElem_append_right hge2,
                  List.getElem_append_right hge3, hidx0', revLInit, revStem, List.getElem_map,
                  List.getElem_reverse, List.getElem_take]
                have hidxL : (T.leftBranch.take (k - 1)).length - 1 -
                    (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)]).length) = 0 := by
                  simp [hRL_len, k] at h3b ⊢; omega
                simp only [hidxL, Nat.sub_zero]
                exact Or.inl (matchesPair_map ψ T.center_de)
              · have hge3 : (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ i := by
                  omega
                have hge3' :
                    (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length ≤ i + 1 := by
                  omega
                simp only [newLeft, List.getElem_append_right hge3, List.getElem_append_right hge3',
                  revStem, List.getElem_map, List.getElem_reverse]
                have hidx : T.stem.length - 1 -
                    (i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length) + 1 =
                    T.stem.length - 1 -
                    (i - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length) := by
                  simp [hOI_len, hRL_len, hnl_len, m] at hge3 hi ⊢; omega
                have hedge := T.stem_edges
                  (T.stem.length - 1 -
                    (i + 1 - (origInit ++ [(ψ ∘ T.u₁, Sum.inl ∘ T.u₁)] ++ revLInit).length))
                  (by simp [hOI_len, hRL_len, hnl_len, m] at hge3 hi ⊢; omega)
                simp only [hidx] at hedge; exact (hedge.symm).map ψ
    right_edges := fun i hi => by
      simp only [List.length_map] at hi; simp only [List.getElem_map]
      exact (T.right_edges i hi).map Sum.inl
    center_de := by
      simp only [List.length_map, List.getElem_map, hnl_0]
      exact matchesPair_map Sum.inl T.center_de
    center_ef := by
      simp only [List.length_map, List.getElem_map]
      exact matchesPair_map Sum.inl T.center_ef
    escape_root := by
      simp only [List.length_map, List.getElem_map, hnl_0, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_root
    escape_left := by
      simp only [List.length_map, List.getElem_map, hnl_0, hnl_last, gSet_map S Sum.inl_injective,
        key_map]
      intro hsub; apply T.escape_root
      intro x hx
      have hm := hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
      dsimp only [ψ] at hye
      split_ifs at hye; simp_all [Tripath.u₀_eq_stem_zero]
    escape_right := by
      simp only [List.length_map, List.getElem_map, hnl_0, gSet_map S Sum.inl_injective, key_map]
      rw [Finset.image_subset_image_iff Sum.inl_injective]; exact T.escape_right
  }
  have hT'_d : T'.d = Sum.inl ∘ T.d := by simp [T', Tripath.d_eq_leftBranch_zero, hnl_0]
  have hT'_e : T'.e = Sum.inl ∘ T.e := by simp [T', Tripath.e_eq_stem_last]
  have hT'_f : T'.f = Sum.inl ∘ T.f := by simp [T', Tripath.f_eq_rightBranch_zero]
  refine ⟨T', hT'_d, hT'_e, hT'_f, rfl, rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [T', Tripath.u₁_eq_leftBranch_last, hnl_last, key_map] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hye⟩
    dsimp only [ψ] at hye
    split_ifs at hye with hyu1; simp_all
  · intro hf; change ¬MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact hf
  · intro ht; change MatchesPair q T'.f T'.d
    rw [hT'_f, hT'_d, matchesPair_map_iff Sum.inl_injective]; exact ht

/-- Step 1a: Produce a tripath where a SINGLE element `c ∈ gSet` is absent from `key(u₀)` and
`key(u₁)` simultaneously. -/
private theorem exists_shared_escape_root_left {α : Type u} [DecidableEq α] {S : Schema}
    {q : Query S} (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q) (c : β),
      c ∈ gSet S T'.d T'.e T'.f ∧ c ∉ key S T'.u₀ ∧ c ∉ key S T'.u₁ ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧ (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  have ha0_ex : ∃ a₀ ∈ gSet S T.d T.e T.f, a₀ ∉ key S T.u₀ := by
    by_contra h; push Not at h; exact T.escape_root h
  rcases ha0_ex with ⟨a₀, ha₀_g, ha₀_u0⟩
  obtain ⟨T₁, hd1, he1, hf1, -, -, hstem2, ha0_u0_1, hstem_has, -, -, hfork1, htri1⟩ :=
    exists_stem_truncated_at T (P := fun K => a₀ ∈ K)
      (gSet_subset_key_e S T.d T.e T.f ha₀_g) ha₀_u0 (fun K hK hsub => hK (hsub ha₀_g))
  have ha₀_g1 : a₀ ∈ gSet S T₁.d T₁.e T₁.f := by rw [hd1, he1, hf1]; exact ha₀_g
  by_cases hLmiss : ∃ i, ∃ hi : i < T₁.leftBranch.length, a₀ ∉ key S (T₁.leftBranch[i]).2
  · rcases hLmiss with ⟨i, hi, hi_not⟩
    let T₂ : Tripath (α := α) q := {
      stem := T₁.stem
      leftBranch := T₁.leftBranch.take (i + 1)
      rightBranch := T₁.rightBranch
      stem_len := T₁.stem_len
      left_len := by simp; omega
      right_len := T₁.right_len
      stem_blocks := T₁.stem_blocks
      left_blocks := fun j hj hlt => by
        simp only [List.length_take] at hj hlt; simp only [List.getElem_take]
        exact T₁.left_blocks j (by omega) (by omega)
      right_blocks := T₁.right_blocks
      keys_nodup := T₁.keys_nodup.sublist (List.Sublist.append_right
        (List.Sublist.append_left ((List.take_sublist (i + 1) T₁.leftBranch).map _) _) _)
      stem_edges := T₁.stem_edges
      left_edges := fun j hj => by
        simp only [List.length_take] at hj; simp only [List.getElem_take]
        exact T₁.left_edges j (by omega)
      right_edges := T₁.right_edges
      center_de := by simp only [List.getElem_take]; exact T₁.center_de
      center_ef := T₁.center_ef
      escape_root := by simp only [List.getElem_take]; exact T₁.escape_root
      escape_left := by
        have hl : (T₁.leftBranch.take (i + 1)).length - 1 = i := by simp; omega
        simp only [List.getElem_take, hl]; intro hsub; exact hi_not (hsub ha₀_g1)
      escape_right := by simp only [List.getElem_take]; exact T₁.escape_right
    }
    refine ⟨α, inferInstance, T₂, a₀, ?_, ha0_u0_1, ?_, ?_, ?_⟩
    · simpa [T₂, Tripath.d_eq_leftBranch_zero, Tripath.e_eq_stem_last,
        Tripath.f_eq_rightBranch_zero] using ha₀_g1
    · have hl : (T₁.leftBranch.take (i + 1)).length - 1 = i := by simp; omega
      change a₀ ∉ key S
        ((T₁.leftBranch.take (i + 1))[(T₁.leftBranch.take (i + 1)).length - 1]'(by simp; omega)).2
      simp only [List.getElem_take, hl]; exact hi_not
    · intro hf
      simpa [T₂, Tripath.isForkTripath_iff, Tripath.d_eq_leftBranch_zero,
        Tripath.f_eq_rightBranch_zero] using hfork1 hf
    · intro ht
      simpa [T₂, Tripath.isTriangleTripath_iff, Tripath.d_eq_leftBranch_zero,
        Tripath.f_eq_rightBranch_zero] using htri1 ht
  · push Not at hLmiss
    have ha1_ex : ∃ a₁ ∈ gSet S T₁.d T₁.e T₁.f, a₁ ∉ key S T₁.u₁ := by
      by_contra h; push Not at h; exact T₁.escape_left h
    rcases ha1_ex with ⟨a₁, ha₁_g1, ha₁_u1⟩
    obtain ⟨T₂, hd2, he2, hf2, hL2, -, -, -, hu0_sub, hfork2, htri2⟩ :=
      extend_stem_via_left htwd T₁ hstem2 ha0_u0_1 hstem_has
        (fun i hi => ⟨a₀, hLmiss i hi, ha0_u0_1⟩)
    refine ⟨α ⊕ α, inferInstance, T₂, Sum.inl a₁, ?_, ?_, ?_, fun hf => hfork2 (hfork1 hf),
      fun ht => htri2 (htri1 ht)⟩
    · rw [hd2, he2, hf2, gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨a₁, ha₁_g1, rfl⟩
    · intro hm; exact ha₁_u1 (hu0_sub a₁ hm).1
    · simp only [Tripath.u₁_eq_leftBranch_last, hL2, List.length_map, List.getElem_map, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hx_eq⟩
      exact ha₁_u1 ((Sum.inl.inj hx_eq) ▸ hx)

/-- Step 1b: Produce a tripath where a SINGLE element `c ∈ gSet` is absent from ALL THREE terminal
keys `u₀, u₁, u₂`. -/
theorem exists_common_gSet_escape {α : Type u} [DecidableEq α] {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) (T : Tripath (α := α) q) :
    ∃ (β : Type u) (_ : DecidableEq β) (T' : Tripath (α := β) q) (c : β),
      c ∈ gSet S T'.d T'.e T'.f ∧
      c ∉ key S T'.u₀ ∧ c ∉ key S T'.u₁ ∧ c ∉ key S T'.u₂ ∧
      (T.IsForkTripath → T'.IsForkTripath) ∧ (T.IsTriangleTripath → T'.IsTriangleTripath) := by
  classical
  obtain ⟨β, _, T₁, c, hc_g, hc_u0, hc_u1, hfork1, htri1⟩ := exists_shared_escape_root_left htwd T
  obtain ⟨T₂, hd2, he2, hf2, hL2, hR2, hstem2, hc_u0_2, hstem_has2, -, -, hfork2, htri2⟩ :=
    exists_stem_truncated_at T₁ (P := fun K => c ∈ K)
      (gSet_subset_key_e S T₁.d T₁.e T₁.f hc_g) hc_u0 (fun K hK hsub => hK (hsub hc_g))
  have hc_g2 : c ∈ gSet S T₂.d T₂.e T₂.f := by rw [hd2, he2, hf2]; exact hc_g
  have hc_u1_2 : c ∉ key S T₂.u₁ := by simp only [Tripath.u₁_eq_leftBranch_last, hL2]; exact hc_u1
  obtain ⟨T₃, hd3, he3, hf3, hS3, hR3, hc_u1_3, hleft_has3, -, -, hfork3, htri3⟩ :=
    exists_left_truncated_at T₂ (P := fun K => c ∈ K) hc_u1_2 (fun K hK hsub => hK (hsub hc_g2))
  have hc_g3 : c ∈ gSet S T₃.d T₃.e T₃.f := by rw [hd3, he3, hf3]; exact hc_g2
  have hc_u0_3 : c ∉ key S T₃.u₀ := by simp only [Tripath.u₀_eq_stem_zero, hS3]; exact hc_u0_2
  have hstem2_3 : 2 ≤ T₃.stem.length := by rw [hS3]; exact hstem2
  have hstem_has3 : ∀ i (hi : i < T₃.stem.length), 0 < i → c ∈ key S (T₃.stem[i]).1 := by
    simpa [hS3] using hstem_has2
  by_cases hRmiss : ∃ i, ∃ hi : i < T₃.rightBranch.length, c ∉ key S (T₃.rightBranch[i]).2
  · rcases hRmiss with ⟨i, hi, hi_not⟩
    let T₄ : Tripath (α := β) q := {
      stem := T₃.stem
      leftBranch := T₃.leftBranch
      rightBranch := T₃.rightBranch.take (i + 1)
      stem_len := T₃.stem_len
      left_len := T₃.left_len
      right_len := by simp; omega
      stem_blocks := T₃.stem_blocks
      left_blocks := T₃.left_blocks
      right_blocks := fun j hj hlt => by
        simp only [List.length_take] at hj hlt; simp only [List.getElem_take]
        exact T₃.right_blocks j (by omega) (by omega)
      keys_nodup := T₃.keys_nodup.sublist
        (List.Sublist.append_left ((List.take_sublist (i + 1) T₃.rightBranch).map _) _)
      stem_edges := T₃.stem_edges
      left_edges := T₃.left_edges
      right_edges := fun j hj => by
        simp only [List.length_take] at hj; simp only [List.getElem_take]
        exact T₃.right_edges j (by omega)
      center_de := T₃.center_de
      center_ef := by simp only [List.getElem_take]; exact T₃.center_ef
      escape_root := by simp only [List.getElem_take]; exact T₃.escape_root
      escape_left := by simp only [List.getElem_take]; exact T₃.escape_left
      escape_right := by
        have hl : (T₃.rightBranch.take (i + 1)).length - 1 = i := by simp; omega
        simp only [List.getElem_take, hl]; intro hsub; exact hi_not (hsub hc_g3)
    }
    refine ⟨β, inferInstance, T₄, c, ?_, hc_u0_3, hc_u1_3, ?_, ?_, ?_⟩
    · simpa [T₄, Tripath.d_eq_leftBranch_zero, Tripath.e_eq_stem_last,
        Tripath.f_eq_rightBranch_zero] using hc_g3
    · have hl : (T₃.rightBranch.take (i + 1)).length - 1 = i := by simp; omega
      change c ∉ key S
        ((T₃.rightBranch.take (i + 1))[(T₃.rightBranch.take (i + 1)).length - 1]'(by simp; omega)).2
      simp only [List.getElem_take, hl]; exact hi_not
    · intro hf
      simpa [T₄, Tripath.isForkTripath_iff, Tripath.d_eq_leftBranch_zero,
        Tripath.f_eq_rightBranch_zero] using hfork3 (hfork2 (hfork1 hf))
    · intro ht
      simpa [T₄, Tripath.isTriangleTripath_iff, Tripath.d_eq_leftBranch_zero,
        Tripath.f_eq_rightBranch_zero] using htri3 (htri2 (htri1 ht))
  · push Not at hRmiss
    have ha2_ex : ∃ a₂ ∈ gSet S T₃.d T₃.e T₃.f, a₂ ∉ key S T₃.u₂ := by
      by_contra h; push Not at h; exact T₃.escape_right h
    rcases ha2_ex with ⟨a₂, ha₂_g3, ha₂_u2⟩
    obtain ⟨T₃', c₀, hd3', he3', hf3', hL3', hR3', hSlen3', hSkeys3', hc₀_u0, -, hu0_sub3',
        -, hfork3', htri3'⟩ := refresh_root_unique htwd T₃ hstem2_3
    have hc_g3' : Sum.inl c ∈ gSet S T₃'.d T₃'.e T₃'.f := by
      rw [hd3', he3', hf3', gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨c, hc_g3, rfl⟩
    have ha2_g3' : Sum.inl a₂ ∈ gSet S T₃'.d T₃'.e T₃'.f := by
      rw [hd3', he3', hf3', gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨a₂, ha₂_g3, rfl⟩
    have hc_u0_3' : Sum.inl c ∉ key S T₃'.u₀ := fun hm => hc_u0_3 (hu0_sub3' c hm)
    have hstem_has3' : ∀ i (hi : i < T₃'.stem.length), 0 < i →
        Sum.inl c ∈ key S (T₃'.stem[i]).1 := by
      intro i hi hpos
      rw [key_eq_of_keyEq (hSkeys3' i hi (by omega) hpos), key_map]
      exact Finset.mem_image.mpr ⟨c, hstem_has3 i (by omega) hpos, rfl⟩
    have hR_has3' : ∀ i (hi : i < T₃'.rightBranch.length),
        Sum.inl c ∈ key S (T₃'.rightBranch[i]).2 := by
      intro i hi
      simp only [hR3', List.length_map] at hi
      simp only [hR3', List.getElem_map, key_map]
      exact Finset.mem_image.mpr ⟨c, hRmiss i hi, rfl⟩
    have htwd_sw : TwoWayDet q.swap := htwd.swap
    obtain ⟨T₄s, hd4s, he4s, hf4s, hL4s, hR4s, hS2_4s, hSprov4s, hu0_sub4s, hfork4s, htri4s⟩ :=
      extend_stem_via_left htwd_sw T₃'.swap (by simp; omega) hc_u0_3'
        hstem_has3' (fun i hi => ⟨Sum.inl c, hR_has3' i hi, hc_u0_3'⟩)
    have hq_sw : q.swap.swap = q := by cases q; rfl
    let T₄ : Tripath (α := (β ⊕ ℕ) ⊕ (β ⊕ ℕ)) q := hq_sw ▸ T₄s.swap
    have hT4_d : T₄.d = Sum.inl ∘ T₃'.d := by
      change (hq_sw ▸ T₄s.swap).d = _; cases q; exact hf4s
    have hT4_e : T₄.e = Sum.inl ∘ T₃'.e := by
      change (hq_sw ▸ T₄s.swap).e = _; cases q; exact he4s
    have hT4_f : T₄.f = Sum.inl ∘ T₃'.f := by
      change (hq_sw ▸ T₄s.swap).f = _; cases q; exact hd4s
    have hT4_stem : T₄.stem = T₄s.stem := by cases q; rfl
    have hT4_u0 : ∀ x : β ⊕ ℕ, Sum.inl x ∈ key S T₄.u₀ →
        x ∈ key S T₃'.u₂ ∧ x ∈ key S T₃'.u₀ := by
      cases q; exact hu0_sub4s
    have hT4_L : T₄.leftBranch = T₃'.leftBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) := by
      cases q; exact hR4s
    have hT4_R : T₄.rightBranch =
        T₃'.rightBranch.map (fun p => (Sum.inl ∘ p.1, Sum.inl ∘ p.2)) := by
      cases q; exact hL4s
    have hT4_fork : T.IsForkTripath → T₄.IsForkTripath := by
      intro hf
      have hf3' := hfork3' (hfork3 (hfork2 (hfork1 hf)))
      have hf4s' : T₄s.IsForkTripath := hfork4s (T₃'.swap_isForkTripath_iff.mpr hf3')
      cases q; exact T₄s.swap_isForkTripath_iff.mpr hf4s'
    have hT4_tri : T.IsTriangleTripath → T₄.IsTriangleTripath := by
      intro ht
      have ht3' := htri3' (htri3 (htri2 (htri1 ht)))
      have ht4s' : T₄s.IsTriangleTripath := htri4s (T₃'.swap_isTriangleTripath_iff.mpr ht3')
      cases q; exact T₄s.swap_isTriangleTripath_iff.mpr ht4s'
    have hc_g4 : Sum.inl (Sum.inl c) ∈ gSet S T₄.d T₄.e T₄.f := by
      rw [hT4_d, hT4_e, hT4_f, gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨Sum.inl c, hc_g3', rfl⟩
    have ha2_g4 : Sum.inl (Sum.inl a₂) ∈ gSet S T₄.d T₄.e T₄.f := by
      rw [hT4_d, hT4_e, hT4_f, gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨Sum.inl a₂, ha2_g3', rfl⟩
    have ha2_u0_4 : Sum.inl (Sum.inl a₂) ∉ key S T₄.u₀ := by
      intro hm
      have h1 := (hT4_u0 (Sum.inl a₂) hm).1
      simp only [Tripath.u₂_eq_rightBranch_last, hR3', List.length_map, List.getElem_map,
        key_map] at h1
      rcases Finset.mem_image.mp h1 with ⟨x, hx, hxe⟩
      exact ha₂_u2 ((Sum.inl.inj hxe) ▸ hx)
    have ha2_u2_4 : Sum.inl (Sum.inl a₂) ∉ key S T₄.u₂ := by
      simp only [Tripath.u₂_eq_rightBranch_last, hT4_R, hR3', List.length_map, List.getElem_map,
        key_map]
      intro hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, hxe⟩
      exact ha₂_u2 ((Sum.inl.inj (hxe.trans (Sum.inl.inj hye))) ▸ hx)
    have hc_u1_4 : Sum.inl (Sum.inl c) ∉ key S T₄.u₁ := by
      simp only [Tripath.u₁_eq_leftBranch_last, hT4_L, hL3', List.length_map, List.getElem_map,
        key_map]
      intro hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, hxe⟩
      exact hc_u1_3 ((Sum.inl.inj (hxe.trans (Sum.inl.inj hye))) ▸ hx)
    have hL_has4 : ∀ i (hi : i < T₄.leftBranch.length), i + 1 < T₄.leftBranch.length →
        Sum.inl (Sum.inl c) ∈ key S (T₄.leftBranch[i]).2 := by
      intro i hi hlt
      simp only [hT4_L, hL3', List.length_map] at hi hlt
      simp only [hT4_L, hL3', List.getElem_map, key_map]
      exact Finset.mem_image.mpr ⟨Sum.inl c,
        Finset.mem_image.mpr ⟨c, hleft_has3 i hi hlt, rfl⟩, rfl⟩
    have hstem_out4 : ∀ i (hi : i < T₄.stem.length),
        ∃ x ∈ key S (T₄.stem[i]).1, x ∉ key S T₄.u₁ := by
      intro i hi
      have hi' : i < T₄s.stem.length := by rw [← hT4_stem]; exact hi
      rcases hSprov4s i hi' with ⟨y, hy⟩ | ⟨j, hj, hkeq⟩
      · refine ⟨Sum.inr y, ?_, ?_⟩
        · simpa [hT4_stem] using hy
        · simp only [Tripath.u₁_eq_leftBranch_last, hT4_L, List.length_map, List.getElem_map,
            key_map]
          intro hm; rcases Finset.mem_image.mp hm with ⟨_, -, hbad⟩; cases hbad
      · have hj' : j < T₃'.stem.length := by simpa using hj
        have hkeq' : key S (T₄.stem[i]'hi).1 = key S (Sum.inl ∘ (T₃'.stem[j]'hj').1) := by
          apply key_eq_of_keyEq
          simpa [keyEq_iff_bkey_eq, hT4_stem] using hkeq
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨Sum.inl (Sum.inr c₀), ?_, ?_⟩
          · rw [hkeq', key_map]
            exact Finset.mem_image.mpr ⟨Sum.inr c₀, hc₀_u0, rfl⟩
          · simp only [Tripath.u₁_eq_leftBranch_last, hT4_L, hL3', List.length_map,
              List.getElem_map, key_map]
            intro hm
            rcases Finset.mem_image.mp hm with ⟨y, hy, hye⟩
            rcases Finset.mem_image.mp hy with ⟨x, -, hxe⟩
            have hbad := hxe.trans (Sum.inl.inj hye); cases hbad
        · refine ⟨Sum.inl (Sum.inl c), ?_, hc_u1_4⟩
          rw [hkeq', key_map]
          exact Finset.mem_image.mpr ⟨Sum.inl c, hstem_has3' j hj' (by omega), rfl⟩
    obtain ⟨T₅, hd5, he5, hf5, hS5, hR5, hu1_sub5, hfork5, htri5⟩ :=
      extend_left_via_stem htwd T₄ (by rw [hT4_stem]; exact hS2_4s)
        (gSet_subset_key_e S T₄.d T₄.e T₄.f hc_g4) hc_u1_4 hL_has4 hstem_out4
    refine ⟨_, inferInstance, T₅, Sum.inl (Sum.inl (Sum.inl a₂)), ?_, ?_, ?_, ?_,
      fun hf => hfork5 (hT4_fork hf), fun ht => htri5 (hT4_tri ht)⟩
    · rw [hd5, he5, hf5, gSet_map S Sum.inl_injective]
      exact Finset.mem_image.mpr ⟨Sum.inl (Sum.inl a₂), ha2_g4, rfl⟩
    · simp only [Tripath.u₀_eq_stem_zero, hS5, List.getElem_map, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
      exact ha2_u0_4 ((Sum.inl.inj hxe) ▸ hx)
    · intro hm
      exact ha2_u0_4 (hu1_sub5 (Sum.inl (Sum.inl a₂)) hm).1
    · simp only [Tripath.u₂_eq_rightBranch_last, hR5, List.length_map, List.getElem_map, key_map]
      intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hxe⟩
      exact ha2_u2_4 ((Sum.inl.inj hxe) ▸ hx)

end Papers.arxiv_2309_12059
