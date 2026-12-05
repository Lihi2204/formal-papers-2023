module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.BrooksSpaces
public import Papers.arxiv_2306_15520.GroupDefect
public import Papers.arxiv_2306_15520.MonoidSpanning

/-!
# Spanning Sets of Free Group Counting and Brooks Quotients

Spanning decompositions inside `C(F)` and `Br(F)` modulo extension and symmetrized extension
relations, yielding spanning sets for the quotient spaces `Ĉ(F)` and `Br̂(F)`.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.elemCountFun_mem_groupBasisSubmodule_sup_groupExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.groupBasisSubmodule_sup_groupExtSpan_eq_top`,
  `Papers.arxiv_2306_15520.FreeGroup.span_quotElemCount_basisWords_eq_top`.
- `Papers.arxiv_2306_15520.FreeGroup.brooksSymExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksSymExtSpan_def`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBasisSubmodule`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBasisSubmodule_def`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksSymExtSpan_le_brooksBoundedKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.map_sigma1_groupExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.map_inclusion_brooksSymExtSpan`.
- `Papers.arxiv_2306_15520.FreeGroup.brooksQuasiFun_mem_brooksBasisSubmodule_sup_brooksSymExtSpan`
- `Papers.arxiv_2306_15520.FreeGroup.brooksBasisSubmodule_sup_brooksSymExtSpan_eq_top`
- `Papers.arxiv_2306_15520.FreeGroup.span_quotBrooksQuasi_of_isBrooksBasisSet_eq_top`

## Source correspondence

- `\label{lemm:fspan}` (`main.tex`):
  `FreeGroup.elemCountFun_mem_groupBasisSubmodule_sup_groupExtSpan`,
  `FreeGroup.groupBasisSubmodule_sup_groupExtSpan_eq_top`,
  `FreeGroup.span_quotElemCount_basisWords_eq_top`.
- `\label{lemm:bspan}` (`main.tex`):
  `FreeGroup.brooksQuasiFun_mem_brooksBasisSubmodule_sup_brooksSymExtSpan`,
  `FreeGroup.brooksBasisSubmodule_sup_brooksSymExtSpan_eq_top`,
  `FreeGroup.span_quotBrooksQuasi_of_isBrooksBasisSet_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace FreeGroup

section Spanning

variable {α : Type*}

private lemma sum_filter_split_point {β M : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (p : β → Prop) [DecidablePred p] {x : β} (hx : p x) (f : β → M) :
    ∑ s ∈ Finset.univ.filter p, f s =
      f x + ∑ s ∈ Finset.univ.filter (fun s ↦ s ≠ x ∧ p s), f s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]
  congr 1; exact Finset.sum_congr (by ext s; simp [Finset.mem_erase]) (fun _ _ ↦ rfl)

private lemma invRev_cons_eq (x : α × Bool) (L : List (α × Bool)) :
    _root_.FreeGroup.invRev (x :: L) = _root_.FreeGroup.invRev L ++ [(x.1, !x.2)] := by
  simp [_root_.FreeGroup.invRev]

private lemma invRev_ne_nil_iff {L : List (α × Bool)} :
    _root_.FreeGroup.invRev L ≠ [] ↔ L ≠ [] := by
  simp [_root_.FreeGroup.invRev]

private lemma elemCountFun_mem_of_groupDefectK_pos (𝕜 : Type*) [Field 𝕜] [Fintype α]
    [DecidableEq α] {a₁ a₂ : α} {w : _root_.FreeGroup α} (hk : 0 < groupDefectK a₁ w.toWord)
    (ih : ∀ u : _root_.FreeGroup α, groupDefect a₁ a₂ u < groupDefect a₁ a₂ w →
      elemCountFun 𝕜 α u ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α) :
    elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  have hhead : w.toWord.head? = some (a₁, true) := by
    by_contra hne; exact absurd ((groupDefectK_eq_zero_iff a₁ w.toWord).mpr hne) (by omega)
  cases hw_word : w.toWord with
  | nil => simp [hw_word] at hhead
  | cons x V =>
    rw [hw_word, List.head?_cons, Option.some.injEq] at hhead; subst x
    cases hV_nil : V with
    | nil =>
      have hw_of : w = _root_.FreeGroup.of a₁ :=
        _root_.FreeGroup.toWord_injective (by rw [hw_word, hV_nil, _root_.FreeGroup.toWord_of])
      have h1 : elemCountFun 𝕜 α (1 : _root_.FreeGroup α) =
          elemCountFun 𝕜 α (_root_.FreeGroup.of a₁) +
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true)),
            elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) := by
        rw [elemCountFun_one_eq_sum]
        simpa [_root_.FreeGroup.of] using sum_filter_split_point (fun _ : α × Bool ↦ True) trivial
          (fun s ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]))
      have hdef_1 : groupDefect a₁ a₂ 1 < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, _root_.FreeGroup.toWord_one, hw_word, hV_nil]
        simp [groupDefectLeft_def]
      rw [show elemCountFun 𝕜 α w = elemCountFun 𝕜 α 1 -
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true)),
            elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) by rw [hw_of, h1]; abel]
      refine Submodule.sub_mem _ (ih 1 hdef_1) (Submodule.sum_mem _ fun s hs ↦ ?_)
      have hs_ne : s ≠ (a₁, true) := (Finset.mem_filter.mp hs).2
      by_cases hs_inv : s = (a₁, false)
      · subst hs_inv
        have hmem_bas : (_root_.FreeGroup.of a₁)⁻¹ ∈ basisWords a₁ a₂ :=
          (mem_basisWords_iff a₁ a₂ _).mpr ⟨Or.inr rfl, fun heq ↦ by
            have := congrArg _root_.FreeGroup.toWord heq
            simp [_root_.FreeGroup.invRev] at this⟩
        exact Submodule.mem_sup_left (by
          rw [groupBasisSubmodule_def]
          exact Submodule.subset_span ⟨⟨(_root_.FreeGroup.of a₁)⁻¹, hmem_bas⟩, rfl⟩)
      · have hdef_s : groupDefect a₁ a₂ (_root_.FreeGroup.mk [s]) < groupDefect a₁ a₂ w := by
          rw [groupDefect_eq, groupDefect_eq, hw_word, hV_nil, _root_.FreeGroup.toWord_mk,
            _root_.FreeGroup.reduce_singleton]
          have hsinv_ne : (_root_.FreeGroup.invRev [s]).head? ≠ some (a₁, true) :=
            invRev_head?_ne_iff.mpr (by simpa using hs_inv)
          have hl1 : groupDefectLeft a₁ a₂ [s] = 0 :=
            (groupDefectLeft_eq_zero_iff a₁ a₂ [s]).mpr
              ⟨by simpa using hs_ne, fun h ↦ by have := h.length_le; simp at this⟩
          have hl2 : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev [s]) = 0 :=
            (groupDefectLeft_eq_zero_iff a₁ a₂ _).mpr
              ⟨hsinv_ne, fun h ↦ by have := h.length_le; simp at this⟩
          rw [hl1, hl2]; simp [groupDefectLeft_def]
        exact ih (_root_.FreeGroup.mk [s]) hdef_s
    | cons y ys =>
      let v : _root_.FreeGroup α := _root_.FreeGroup.mk V
      have hv_word : v.toWord = V :=
        toWord_mk_of_infix w ⟨[(a₁, true)], [], by rw [hw_word]; simp⟩
      have hv_head : V.head? ≠ some (a₁, false) := by
        have hred := _root_.FreeGroup.isReduced_toWord (x := w)
        rw [hw_word, hV_nil, _root_.FreeGroup.isReduced_cons_cons] at hred
        intro h; rw [hV_nil, List.head?_cons, Option.some.injEq] at h
        rcases h with rfl; have hf := hred.1 rfl; simp at hf
      have hw_eq : w = _root_.FreeGroup.mk [(a₁, true)] * v := _root_.FreeGroup.toWord_injective (by
        rw [_root_.FreeGroup.toWord_mk_mul_eq, hv_word, Bool.not_true,
          ite_eq_right_iff.mpr fun h ↦ (hv_head h).elim, hw_word])
      have hv_V_ne : V ≠ [] := by rw [hV_nil]; simp
      have hdef_v : groupDefect a₁ a₂ v < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hw_word, hv_word, groupDefectLeft_cons_self]
        have hinv_le : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev V) ≤
            groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev ((a₁, true) :: V)) := by
          rw [invRev_cons_eq]
          exact groupDefectLeft_append_of_head?_ne a₁ a₂ (by simp) _
        omega
      rw [hw_eq, elemCountFun_mk_mul_eq_sub_leftExt 𝕜 (a₁, true) v
        (by rw [hv_word]; exact hv_head)]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih v hdef_v)
        (Submodule.mem_sup_right (leftExt_mem_groupExtSpan v)))
        (Submodule.sum_mem _ fun s hs ↦ ?_)
      obtain ⟨hs_ne, hs_red⟩ := (Finset.mem_filter.mp hs).2
      have hsv_word : (_root_.FreeGroup.mk [s] * v).toWord = s :: V := by
        rw [_root_.FreeGroup.toWord_mk_mul_eq, hv_word,
          ite_eq_right_iff.mpr fun h ↦ (hs_red (hv_word ▸ h)).elim]
      have hdef_sv : groupDefect a₁ a₂ (_root_.FreeGroup.mk [s] * v) < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hw_word, hsv_word, groupDefectLeft_cons_self]
        have hl_sv : groupDefectLeft a₁ a₂ (s :: V) = 0 :=
          groupDefectLeft_cons_of_ne hs_ne hv_head
        have hinv_V_last : (_root_.FreeGroup.invRev V).getLast? ≠ some (a₁, true) :=
          invRev_getLast?_ne_iff.mpr hv_head
        have hsinv_ne : (s.1, !s.2) ≠ (a₁, false) := (flip_ne_iff s (a₁, false)).mpr hs_ne
        have hr_le : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev (s :: V)) ≤
            groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev ((a₁, true) :: V)) := by
          rw [invRev_cons_eq, invRev_cons_eq]
          exact groupDefectLeft_append_singleton_of_getLast?_ne a₁ a₂
            (invRev_ne_nil_iff.mpr hv_V_ne) hinv_V_last hsinv_ne
        omega
      exact ih (_root_.FreeGroup.mk [s] * v) hdef_sv

private lemma elemCountFun_mem_of_groupDefectK_inv_pos (𝕜 : Type*) [Field 𝕜] [Fintype α]
    [DecidableEq α] {a₁ a₂ : α} {w : _root_.FreeGroup α}
    (hk' : 0 < groupDefectK a₁ (_root_.FreeGroup.invRev w.toWord))
    (ih : ∀ u : _root_.FreeGroup α, groupDefect a₁ a₂ u < groupDefect a₁ a₂ w →
      elemCountFun 𝕜 α u ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α) :
    elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  have hlast : w.toWord.getLast? = some (a₁, false) := by
    rw [← Bool.not_true, ← invRev_head?_eq_some_iff]
    by_contra hne
    exact absurd ((groupDefectK_eq_zero_iff a₁ (_root_.FreeGroup.invRev w.toWord)).mpr hne)
      (by omega)
  rcases List.eq_nil_or_concat w.toWord with hnil | ⟨V, x, hw_word⟩
  · simp [hnil] at hlast
  · rw [List.concat_eq_append] at hw_word
    rw [hw_word, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast
    subst x
    cases hV_nil : V with
    | nil =>
      have hw_inv : w = (_root_.FreeGroup.of a₁)⁻¹ := _root_.FreeGroup.toWord_injective (by
        rw [hw_word, hV_nil, List.nil_append, _root_.FreeGroup.toWord_inv,
          _root_.FreeGroup.toWord_of]; rfl)
      have hmem_bas : (_root_.FreeGroup.of a₁)⁻¹ ∈ basisWords a₁ a₂ :=
        (mem_basisWords_iff a₁ a₂ _).mpr ⟨Or.inr rfl, fun heq ↦ by
          have := congrArg _root_.FreeGroup.toWord heq
          simp [_root_.FreeGroup.invRev] at this⟩
      rw [hw_inv]
      exact Submodule.mem_sup_left (by
        rw [groupBasisSubmodule_def]
        exact Submodule.subset_span ⟨⟨(_root_.FreeGroup.of a₁)⁻¹, hmem_bas⟩, rfl⟩)
    | cons _ _ =>
      let v : _root_.FreeGroup α := _root_.FreeGroup.mk V
      have hv_word : v.toWord = V :=
        toWord_mk_of_infix w ⟨[], [(a₁, false)], by rw [hw_word]; simp⟩
      have hv_V_ne : V ≠ [] := by rw [hV_nil]; simp
      have hv_last : V.getLast? ≠ some (a₁, true) := by
        have hred_inv : _root_.FreeGroup.IsReduced ((a₁, true) :: _root_.FreeGroup.invRev V) := by
          have := _root_.FreeGroup.isReduced_toWord (x := w⁻¹)
          rwa [_root_.FreeGroup.toWord_inv, hw_word, _root_.FreeGroup.invRev_append] at this
        intro hgl
        have hinv_head : (_root_.FreeGroup.invRev V).head? = some (a₁, false) :=
          invRev_head?_eq_some_iff.mpr hgl
        cases hinv_V : _root_.FreeGroup.invRev V with
        | nil => exact invRev_ne_nil_iff.mpr hv_V_ne hinv_V
        | cons z zs =>
          rw [hinv_V, _root_.FreeGroup.isReduced_cons_cons] at hred_inv
          rw [hinv_V, List.head?_cons, Option.some.injEq] at hinv_head
          rcases hinv_head with rfl; have hf := hred_inv.1 rfl; simp at hf
      have hw_eq : w = v * _root_.FreeGroup.mk [(a₁, false)] :=
        _root_.FreeGroup.toWord_injective (by
          rw [_root_.FreeGroup.toWord_mul_mk_eq, hv_word, Bool.not_false,
            ite_eq_right_iff.mpr fun h ↦ (hv_last h).elim, List.concat_eq_append, hw_word])
      have hinv_hw : _root_.FreeGroup.invRev w.toWord =
          (a₁, true) :: _root_.FreeGroup.invRev V := by
        rw [hw_word, _root_.FreeGroup.invRev_append]; rfl
      have hdef_v : groupDefect a₁ a₂ v < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hv_word, hinv_hw, groupDefectLeft_cons_self]
        have hl_le : groupDefectLeft a₁ a₂ V ≤ groupDefectLeft a₁ a₂ (V ++ [(a₁, false)]) :=
          groupDefectLeft_append_of_head?_ne a₁ a₂ (by simp) V
        rw [hw_word]; omega
      rw [hw_eq, elemCountFun_mul_mk_eq_sub_rightExt 𝕜 (a₁, false) v
        (by rw [hv_word]; exact hv_last)]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih v hdef_v)
        (Submodule.mem_sup_right (rightExt_mem_groupExtSpan v)))
        (Submodule.sum_mem _ fun s hs ↦ ?_)
      obtain ⟨hs_ne, hs_red⟩ := (Finset.mem_filter.mp hs).2
      have hvs_word : (v * _root_.FreeGroup.mk [s]).toWord = V ++ [s] := by
        rw [_root_.FreeGroup.toWord_mul_mk_eq, hv_word,
          ite_eq_right_iff.mpr fun h ↦ (hs_red (hv_word ▸ h)).elim, List.concat_eq_append]
      have hinv_head_ne : (_root_.FreeGroup.invRev V).head? ≠ some (a₁, false) :=
        invRev_head?_ne_iff.mpr hv_last
      have hsinv_ne : (s.1, !s.2) ≠ (a₁, true) := (flip_ne_iff s (a₁, true)).mpr hs_ne
      have hdef_vs : groupDefect a₁ a₂ (v * _root_.FreeGroup.mk [s]) < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hvs_word, _root_.FreeGroup.invRev_append, hinv_hw,
          groupDefectLeft_cons_self]
        have hr_vs : groupDefectLeft a₁ a₂
            (_root_.FreeGroup.invRev [s] ++ _root_.FreeGroup.invRev V) = 0 :=
          groupDefectLeft_cons_of_ne hsinv_ne hinv_head_ne
        have hl_le : groupDefectLeft a₁ a₂ (V ++ [s]) ≤
            groupDefectLeft a₁ a₂ (V ++ [(a₁, false)]) :=
          groupDefectLeft_append_singleton_of_getLast?_ne a₁ a₂ hv_V_ne hv_last hs_ne
        rw [hw_word]; omega
      exact ih (v * _root_.FreeGroup.mk [s]) hdef_vs

private lemma elemCountFun_mem_of_groupDefectM_pos (𝕜 : Type*) [Field 𝕜] [Fintype α]
    [DecidableEq α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {w : _root_.FreeGroup α}
    (hk : groupDefectK a₁ w.toWord = 0)
    (hk' : groupDefectK a₁ (_root_.FreeGroup.invRev w.toWord) = 0)
    (hm : 0 < groupDefectM a₁ a₂ w.toWord)
    (ih : ∀ u : _root_.FreeGroup α, groupDefect a₁ a₂ u < groupDefect a₁ a₂ w →
      elemCountFun 𝕜 α u ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α) :
    elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  have hlast_ne : w.toWord.getLast? ≠ some (a₁, false) := by
    rw [← Bool.not_true]
    exact invRev_head?_ne_iff.mp
      ((groupDefectK_eq_zero_iff a₁ (_root_.FreeGroup.invRev w.toWord)).mp hk')
  cases hw_word : w.toWord with
  | nil => simp [hw_word] at hm
  | cons x rest =>
    cases rest with
    | nil => simp [hw_word] at hm
    | cons z V =>
      rw [hw_word, groupDefectM_cons_cons] at hm
      split_ifs at hm with hxz
      swap
      · exact absurd hm (Nat.not_lt_zero _)
      rcases hxz with ⟨rfl, rfl⟩
      have hV_ne : V ≠ [] := by rintro rfl; apply hlast_ne; rw [hw_word]; simp
      have hV_last : V.getLast? ≠ some (a₁, false) := by
        cases hV_eq : V with
        | nil => exact (hV_ne hV_eq).elim
        | cons _ _ => simpa [hw_word, hV_eq] using hlast_ne
      let y : _root_.FreeGroup α := _root_.FreeGroup.mk ((a₁, false) :: V)
      have hy_word : y.toWord = (a₁, false) :: V :=
        toWord_mk_of_infix w ⟨[(a₂, true)], [], by rw [hw_word]; simp⟩
      have hw_eq : w = _root_.FreeGroup.mk [(a₂, true)] * y := _root_.FreeGroup.toWord_injective (by
        rw [_root_.FreeGroup.toWord_mk_mul_eq, hy_word]
        split_ifs with h
        · simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h
          exact (h₁₂ h.1).elim
        · exact hw_word)
      have hU_ne : _root_.FreeGroup.invRev V ≠ [] := invRev_ne_nil_iff.mpr hV_ne
      have hU_head : (_root_.FreeGroup.invRev V).head? ≠ some (a₁, true) :=
        invRev_head?_ne_iff.mpr hV_last
      have hm_w : 0 < groupDefectLeft a₁ a₂ w.toWord := by
        rw [groupDefectLeft_def, hk, List.drop_zero, zero_add, hw_word, groupDefectM_cons_cons,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim]
        exact Nat.succ_pos _
      have hr_w : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev w.toWord) =
          groupDefectM a₁ a₂ (_root_.FreeGroup.invRev V) := by
        rw [hw_word, show _root_.FreeGroup.invRev ((a₂, true) :: (a₁, false) :: V) =
          _root_.FreeGroup.invRev V ++ [(a₁, true), (a₂, false)] by simp [_root_.FreeGroup.invRev]]
        exact groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hU_ne hU_head (by simp)
      have hdef_y : groupDefect a₁ a₂ y < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hy_word, hr_w]
        have hl_y : groupDefectLeft a₁ a₂ ((a₁, false) :: V) = 0 := by
          rw [groupDefectLeft_eq_zero_iff]; refine ⟨by simp, ?_⟩
          rintro ⟨t, ht⟩; simp at ht
        have hr_y : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev ((a₁, false) :: V)) =
            groupDefectM a₁ a₂ (_root_.FreeGroup.invRev V) := by
          rw [show _root_.FreeGroup.invRev ((a₁, false) :: V) =
            _root_.FreeGroup.invRev V ++ [(a₁, true)] by simp [_root_.FreeGroup.invRev]]
          exact groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hU_ne hU_head (by simp)
        omega
      rw [hw_eq, elemCountFun_mk_mul_eq_sub_leftExt 𝕜 (a₂, true) y
        (by rw [hy_word]; simp [h₁₂])]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih y hdef_y)
        (Submodule.mem_sup_right (leftExt_mem_groupExtSpan y)))
        (Submodule.sum_mem _ fun s hs ↦ ?_)
      obtain ⟨hs_ne2, hs_red⟩ := (Finset.mem_filter.mp hs).2
      have hsy_word : (_root_.FreeGroup.mk [s] * y).toWord = s :: (a₁, false) :: V := by
        rw [_root_.FreeGroup.toWord_mk_mul_eq, hy_word,
          ite_eq_right_iff.mpr fun h ↦ (hs_red (hy_word ▸ h)).elim]
      have hs_ne1 : s ≠ (a₁, true) := fun h ↦ hs_red (by rw [h, hy_word]; simp)
      have hdef_sy : groupDefect a₁ a₂ (_root_.FreeGroup.mk [s] * y) < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hsy_word, hr_w]
        have hl_sy : groupDefectLeft a₁ a₂ (s :: (a₁, false) :: V) = 0 := by
          rw [groupDefectLeft_eq_zero_iff]; refine ⟨by simpa using hs_ne1, ?_⟩
          rintro ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hs_ne2 ht.1.symm
        have hr_sy : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev (s :: (a₁, false) :: V)) =
            groupDefectM a₁ a₂ (_root_.FreeGroup.invRev V) := by
          rw [show _root_.FreeGroup.invRev (s :: (a₁, false) :: V) =
            _root_.FreeGroup.invRev V ++ [(a₁, true), (s.1, !s.2)]
            by simp [_root_.FreeGroup.invRev]]
          exact groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hU_ne hU_head (by simp)
        omega
      exact ih (_root_.FreeGroup.mk [s] * y) hdef_sy

private lemma elemCountFun_mem_of_groupDefectM_inv_pos (𝕜 : Type*) [Field 𝕜] [Fintype α]
    [DecidableEq α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {w : _root_.FreeGroup α}
    (hk : groupDefectK a₁ w.toWord = 0)
    (hk' : groupDefectK a₁ (_root_.FreeGroup.invRev w.toWord) = 0)
    (hm' : 0 < groupDefectM a₁ a₂ (_root_.FreeGroup.invRev w.toWord))
    (ih : ∀ u : _root_.FreeGroup α, groupDefect a₁ a₂ u < groupDefect a₁ a₂ w →
      elemCountFun 𝕜 α u ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α) :
    elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  have hhead_ne : w.toWord.head? ≠ some (a₁, true) :=
    (groupDefectK_eq_zero_iff a₁ w.toWord).mp hk
  cases hinv_word : _root_.FreeGroup.invRev w.toWord with
  | nil => simp [hinv_word] at hm'
  | cons x rest =>
    cases rest with
    | nil => simp [hinv_word] at hm'
    | cons z U =>
      rw [hinv_word, groupDefectM_cons_cons] at hm'
      split_ifs at hm' with hxz
      swap
      · exact absurd hm' (Nat.not_lt_zero _)
      rcases hxz with ⟨rfl, rfl⟩
      let V : List (α × Bool) := _root_.FreeGroup.invRev U
      have hw_word : w.toWord = V ++ [(a₁, true), (a₂, false)] := by
        have := congrArg _root_.FreeGroup.invRev hinv_word
        rw [_root_.FreeGroup.invRev_invRev] at this
        simpa [V, _root_.FreeGroup.invRev] using this
      have hV_ne : V ≠ [] := fun hV_eq ↦ hhead_ne (by rw [hw_word, hV_eq]; simp)
      have hV_head : V.head? ≠ some (a₁, true) := by
        cases hV_eq : V with
        | nil => exact (hV_ne hV_eq).elim
        | cons _ _ => simpa [hw_word, hV_eq] using hhead_ne
      let y : _root_.FreeGroup α := _root_.FreeGroup.mk (V ++ [(a₁, true)])
      have hy_word : y.toWord = V ++ [(a₁, true)] :=
        toWord_mk_of_infix w ⟨[], [(a₂, false)], by rw [hw_word]; simp⟩
      have hy_last : y.toWord.getLast? = some (a₁, true) := by
        rw [hy_word, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
      have hw_eq : w = y * _root_.FreeGroup.mk [(a₂, false)] :=
        _root_.FreeGroup.toWord_injective (by
        rw [_root_.FreeGroup.toWord_mul_mk_eq, hy_last, List.concat_eq_append, hy_word,
          ite_eq_right_iff.mpr (by simp [h₁₂]), List.append_assoc, hw_word]; rfl)
      have hm'_w : 0 < groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev w.toWord) := by
        rw [groupDefectLeft_def, hk', List.drop_zero, zero_add, hinv_word, groupDefectM_cons_cons,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨rfl, rfl⟩).elim]
        exact Nat.succ_pos _
      have hl_w : groupDefectLeft a₁ a₂ w.toWord = groupDefectM a₁ a₂ V := by
        rw [hw_word]; exact groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hV_ne hV_head (by simp)
      have hdef_y : groupDefect a₁ a₂ y < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hy_word, hl_w]
        have hl_y : groupDefectLeft a₁ a₂ (V ++ [(a₁, true)]) = groupDefectM a₁ a₂ V :=
          groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hV_ne hV_head (by simp)
        have hr_y : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev (V ++ [(a₁, true)])) = 0 := by
          rw [_root_.FreeGroup.invRev_append, groupDefectLeft_eq_zero_iff]
          have hinv1 : _root_.FreeGroup.invRev [(a₁, true)] = [(a₁, false)] := rfl
          rw [hinv1, List.singleton_append]; refine ⟨by simp, ?_⟩
          rintro ⟨t, ht⟩; simp at ht
        omega
      rw [hw_eq, elemCountFun_mul_mk_eq_sub_rightExt 𝕜 (a₂, false) y
        (by rw [hy_last]; simp [h₁₂])]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (ih y hdef_y)
        (Submodule.mem_sup_right (rightExt_mem_groupExtSpan y)))
        (Submodule.sum_mem _ fun s hs ↦ ?_)
      obtain ⟨hs_ne2, hs_red⟩ := (Finset.mem_filter.mp hs).2
      have hys_word : (y * _root_.FreeGroup.mk [s]).toWord = V ++ [(a₁, true), s] := by
        rw [_root_.FreeGroup.toWord_mul_mk_eq, ite_eq_right_iff.mpr fun h ↦ (hs_red h).elim,
          hy_word, List.concat_eq_append, List.append_assoc, List.singleton_append]
      have hs_ne1 : s ≠ (a₁, false) := fun h ↦ hs_red (by rw [h, hy_last]; rfl)
      have hdef_ys : groupDefect a₁ a₂ (y * _root_.FreeGroup.mk [s]) < groupDefect a₁ a₂ w := by
        rw [groupDefect_eq, groupDefect_eq, hys_word, hl_w]
        have hl_ys : groupDefectLeft a₁ a₂ (V ++ [(a₁, true), s]) = groupDefectM a₁ a₂ V :=
          groupDefectLeft_append_of_head?_eq_of_ne h₁₂ hV_ne hV_head (by simp)
        have hr_ys : groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev (V ++ [(a₁, true), s])) =
          0 := by
          rw [_root_.FreeGroup.invRev_append]
          have hinv1 : _root_.FreeGroup.invRev [(a₁, true), s] = [(s.1, !s.2), (a₁, false)] := rfl
          rw [hinv1, List.cons_append, List.singleton_append, groupDefectLeft_eq_zero_iff]
          have hs1' : (s.1, !s.2) ≠ (a₁, true) := (flip_ne_iff s (a₁, true)).mpr hs_ne1
          have hs2' : (s.1, !s.2) ≠ (a₂, true) := (flip_ne_iff s (a₂, true)).mpr hs_ne2
          refine ⟨by simpa using hs1', ?_⟩
          rintro ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hs2' ht.1.symm
        omega
      exact ih (y * _root_.FreeGroup.mk [s]) hdef_ys

/-- For distinct letters `a₁ ≠ a₂`, every elementary counting function `elemCountFun 𝕜 α w` on
`_root_.FreeGroup α` decomposes into a combination of basis functions from `basisWords a₁ a₂` and
extension relations in `groupExtSpan 𝕜 α`. -/
theorem elemCountFun_mem_groupBasisSubmodule_sup_groupExtSpan (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) (w : _root_.FreeGroup α) :
    elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  classical
  suffices h : ∀ d : ℕ, ∀ w : _root_.FreeGroup α, groupDefect a₁ a₂ w = d →
      elemCountFun 𝕜 α w ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α from
    h (groupDefect a₁ a₂ w) w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro w hd
    have ih' : ∀ u : _root_.FreeGroup α, groupDefect a₁ a₂ u < groupDefect a₁ a₂ w →
        elemCountFun 𝕜 α u ∈ groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := fun u hu ↦
      ih (groupDefect a₁ a₂ u) (hd ▸ hu) u rfl
    by_cases hd0 : d = 0
    · subst hd0
      have hw_pre : w ∈ basisPreWords a₁ a₂ := mem_basisPreWords_of_groupDefect_eq_zero hd
      by_cases hw2 : w = _root_.FreeGroup.of a₂
      · subst hw2; exact elemCountFun_of_mem_groupBasisSubmodule_sup_groupExtSpan 𝕜 h₁₂
      · exact Submodule.mem_sup_left (by
          rw [groupBasisSubmodule_def]
          exact Submodule.subset_span
            ⟨⟨w, (mem_basisWords_iff a₁ a₂ w).mpr ⟨Or.inl hw_pre, hw2⟩⟩, rfl⟩)
    · by_cases hk : 0 < groupDefectK a₁ w.toWord
      · exact elemCountFun_mem_of_groupDefectK_pos 𝕜 hk ih'
      · have hk0 : groupDefectK a₁ w.toWord = 0 := Nat.eq_zero_of_not_pos hk
        by_cases hk' : 0 < groupDefectK a₁ (_root_.FreeGroup.invRev w.toWord)
        · exact elemCountFun_mem_of_groupDefectK_inv_pos 𝕜 hk' ih'
        · have hk'0 : groupDefectK a₁ (_root_.FreeGroup.invRev w.toWord) = 0 :=
            Nat.eq_zero_of_not_pos hk'
          by_cases hm : 0 < groupDefectM a₁ a₂ w.toWord
          · exact elemCountFun_mem_of_groupDefectM_pos 𝕜 h₁₂ hk0 hk'0 hm ih'
          · have hm0 : groupDefectM a₁ a₂ w.toWord = 0 := Nat.eq_zero_of_not_pos hm
            rw [groupDefect_eq, groupDefectLeft_def, groupDefectLeft_def, hk0, hk'0,
              List.drop_zero, List.drop_zero, zero_add, zero_add, hm0, zero_add] at hd
            exact elemCountFun_mem_of_groupDefectM_inv_pos 𝕜 h₁₂ hk0 hk'0 (by omega) ih'

/-- For distinct letters `a₁ ≠ a₂`, the group basis submodule and the extension-relation submodule
jointly span `FreeGroup.countingSubmodule 𝕜 α`. -/
theorem groupBasisSubmodule_sup_groupExtSpan_eq_top (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) :
    groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α = ⊤ := by
  rw [eq_top_iff, ← span_elemCountFun_ne_one 𝕜 α, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact elemCountFun_mem_groupBasisSubmodule_sup_groupExtSpan 𝕜 h₁₂ w.1

/-- For distinct letters `a₁ ≠ a₂`, the quotient classes `quotElemCount 𝕜 α w` for
`w ∈ basisWords a₁ a₂` span `FreeGroup.quotCounting 𝕜 α`. -/
theorem span_quotElemCount_basisWords_eq_top (𝕜 : Type*) [NormedField 𝕜]
    {α : Type*} [Finite α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) :
    Submodule.span 𝕜 (Set.range fun w : basisWords a₁ a₂ ↦ quotElemCount 𝕜 α w.1) = ⊤ := by
  have := Fintype.ofFinite α
  simp_rw [quotElemCount_def]
  exact span_mkQ_eq_top_of_sup_eq_top (groupBasisSubmodule_def 𝕜 α a₁ a₂)
    (groupExtSpan_le_boundedKernel 𝕜 α)
    (groupBasisSubmodule_sup_groupExtSpan_eq_top 𝕜 h₁₂)

/-- Submodule of `brooksSubmodule 𝕜 α` spanned by the symmetrized extension images
`sigma1 𝕜 α (leftExt 𝕜 w)` (coinciding with `symExt 𝕜 w` inside `countingSubmodule 𝕜 α`). -/
noncomputable def brooksSymExtSpan (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Submodule 𝕜 (brooksSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range fun w : _root_.FreeGroup α ↦ sigma1 𝕜 α (leftExt 𝕜 w))

/-- Definitional unfolding of `FreeGroup.brooksSymExtSpan`. -/
theorem brooksSymExtSpan_def (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    brooksSymExtSpan 𝕜 α =
      Submodule.span 𝕜 (Set.range fun w : _root_.FreeGroup α ↦ sigma1 𝕜 α (leftExt 𝕜 w)) := by
  rfl

/-- Submodule of `brooksSubmodule 𝕜 α` spanned by the Brooks quasimorphisms `brooksQuasiFun 𝕜 α w`
for `w ∈ W`. -/
noncomputable def brooksBasisSubmodule (𝕜 α : Type*) [Field 𝕜] (W : Set (_root_.FreeGroup α)) :
    Submodule 𝕜 (brooksSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range fun w : W ↦ brooksQuasiFun 𝕜 α w.1)

/-- Definitional unfolding of `FreeGroup.brooksBasisSubmodule`. -/
theorem brooksBasisSubmodule_def (𝕜 α : Type*) [Field 𝕜] (W : Set (_root_.FreeGroup α)) :
    brooksBasisSubmodule 𝕜 α W =
      Submodule.span 𝕜 (Set.range fun w : W ↦ brooksQuasiFun 𝕜 α w.1) := by
  rfl

/-- Every symmetrized extension relation in `brooksSymExtSpan 𝕜 α` lies in
`FreeGroup.brooksBoundedKernel 𝕜 α`. -/
theorem brooksSymExtSpan_le_brooksBoundedKernel (𝕜 α : Type*) [NormedField 𝕜] [Fintype α] :
    brooksSymExtSpan 𝕜 α ≤ brooksBoundedKernel 𝕜 α := by
  rw [brooksSymExtSpan_def, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  have hsym : symExt 𝕜 w ∈ boundedKernel 𝕜 α := by
    rw [symExt_def]
    exact (boundedKernel 𝕜 α).sub_mem (leftExt_mem_boundedKernel 𝕜 w)
      (rightExt_mem_boundedKernel 𝕜 w⁻¹)
  obtain ⟨C, hC⟩ := mem_boundedKernel_iff.mp hsym
  refine mem_brooksBoundedKernel_iff.mpr ⟨C, fun v ↦ ?_⟩
  have hval := congrArg (fun f : countingSubmodule 𝕜 α ↦ f.1 v) (sigma1_leftExt_eq_symExt 𝕜 w)
  simp only [Submodule.coe_inclusion] at hval
  exact hval ▸ hC v

/-- Under `sigma1 𝕜 α`, the group extension span `groupExtSpan 𝕜 α` maps onto
`brooksSymExtSpan 𝕜 α`. -/
theorem map_sigma1_groupExtSpan (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Submodule.map (sigma1 𝕜 α) (groupExtSpan 𝕜 α) = brooksSymExtSpan 𝕜 α := by
  rw [groupExtSpan_def, brooksSymExtSpan_def, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, (⟨w, rfl⟩ | ⟨w, rfl⟩), rfl⟩
    · exact Submodule.subset_span ⟨w, rfl⟩
    · have hneg : sigma1 𝕜 α (rightExt 𝕜 w) = -sigma1 𝕜 α (leftExt 𝕜 w⁻¹) := by
        ext v
        have h1 := congrArg (fun f : countingSubmodule 𝕜 α ↦ f.1 v)
          (sigma1_rightExt_inv_eq_neg_symExt 𝕜 w⁻¹)
        have h2 := congrArg (fun f : countingSubmodule 𝕜 α ↦ f.1 v)
          (sigma1_leftExt_eq_symExt 𝕜 w⁻¹)
        simp only [inv_inv, Submodule.coe_inclusion, NegMemClass.coe_neg, Pi.neg_apply] at h1 h2
        rw [h1, ← h2]; rfl
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨w⁻¹, rfl⟩)
  · rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨leftExt 𝕜 w, Or.inl ⟨w, rfl⟩, rfl⟩

/-- Embedding `brooksSymExtSpan 𝕜 α` into `FreeGroup.countingSubmodule 𝕜 α` yields the span of all
symmetrized extension relations `symExt 𝕜 w`. -/
theorem map_inclusion_brooksSymExtSpan (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Submodule.map (Submodule.inclusion (brooksSubmodule_le_countingSubmodule 𝕜 α))
        (brooksSymExtSpan 𝕜 α) =
      Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α))) := by
  rw [brooksSymExtSpan_def, Submodule.map_span, ← Set.range_comp]
  congr 1; ext f; simp [Function.comp_def, sigma1_leftExt_eq_symExt]

private lemma map_sigma1_groupBasisSubmodule_le {𝕜 : Type*} [Field 𝕜] {α : Type*}
    {a₁ a₂ : α} {W : Set (_root_.FreeGroup α)} (hW : IsBrooksBasisSet a₁ a₂ W) :
    Submodule.map (sigma1 𝕜 α) (groupBasisSubmodule 𝕜 α a₁ a₂) ≤ brooksBasisSubmodule 𝕜 α W := by
  rw [groupBasisSubmodule_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
  rw [sigma1_elemCountFun]
  by_cases hu1 : u = 1
  · subst hu1; rw [brooksQuasiFun_one]; exact Submodule.zero_mem _
  · have hu_pre : u ∈ brooksPreWords a₁ a₂ :=
      (mem_brooksPreWords_iff a₁ a₂ u).mpr ⟨Or.inl hu, hu1⟩
    rcases (ncard_pair_inter_eq_one_iff hu1).mp ((isBrooksBasisSet_iff.mp hW).2 u hu_pre) with
      ⟨huW, _⟩ | ⟨_, hinvW⟩
    · exact Submodule.subset_span ⟨⟨u, huW⟩, rfl⟩
    · rw [show brooksQuasiFun 𝕜 α u = -brooksQuasiFun 𝕜 α u⁻¹ by
        rw [brooksQuasiFun_inv, neg_neg]]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨u⁻¹, hinvW⟩, rfl⟩)

/-- For distinct letters `a₁ ≠ a₂` and any Brooks basis set `W` satisfying
`IsBrooksBasisSet a₁ a₂ W`, every Brooks quasimorphism `brooksQuasiFun 𝕜 α w` lies in
`brooksBasisSubmodule 𝕜 α W ⊔ brooksSymExtSpan 𝕜 α`. -/
theorem brooksQuasiFun_mem_brooksBasisSubmodule_sup_brooksSymExtSpan (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {W : Set (_root_.FreeGroup α)}
    (hW : IsBrooksBasisSet a₁ a₂ W) (w : _root_.FreeGroup α) :
    brooksQuasiFun 𝕜 α w ∈ brooksBasisSubmodule 𝕜 α W ⊔ brooksSymExtSpan 𝕜 α := by
  have hw := elemCountFun_mem_groupBasisSubmodule_sup_groupExtSpan 𝕜 h₁₂ w
  have himg := Submodule.mem_map_of_mem (f := sigma1 𝕜 α) hw
  rw [sigma1_elemCountFun, Submodule.map_sup, map_sigma1_groupExtSpan] at himg
  exact sup_le_sup_right (map_sigma1_groupBasisSubmodule_le hW) (brooksSymExtSpan 𝕜 α) himg

/-- For distinct letters `a₁ ≠ a₂` and any Brooks basis set `W` satisfying
`IsBrooksBasisSet a₁ a₂ W`, `brooksBasisSubmodule 𝕜 α W` and `brooksSymExtSpan 𝕜 α` jointly span
`brooksSubmodule 𝕜 α`. -/
theorem brooksBasisSubmodule_sup_brooksSymExtSpan_eq_top (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {W : Set (_root_.FreeGroup α)}
    (hW : IsBrooksBasisSet a₁ a₂ W) :
    brooksBasisSubmodule 𝕜 α W ⊔ brooksSymExtSpan 𝕜 α = ⊤ := by
  have htop : Submodule.map (sigma1 𝕜 α) ⊤ = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact sigma1_surjective 𝕜 α
  rw [eq_top_iff, ← htop, ← groupBasisSubmodule_sup_groupExtSpan_eq_top 𝕜 h₁₂, Submodule.map_sup,
    map_sigma1_groupExtSpan]
  exact sup_le_sup_right (map_sigma1_groupBasisSubmodule_le hW) (brooksSymExtSpan 𝕜 α)

/-- For distinct letters `a₁ ≠ a₂` and any Brooks basis set `W` satisfying
`IsBrooksBasisSet a₁ a₂ W`, the quotient classes `quotBrooksQuasi 𝕜 α w` for `w ∈ W` span
`FreeGroup.quotBrooks 𝕜 α`. -/
theorem span_quotBrooksQuasi_of_isBrooksBasisSet_eq_top (𝕜 : Type*) [NormedField 𝕜]
    {α : Type*} [Finite α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {W : Set (_root_.FreeGroup α)}
    (hW : IsBrooksBasisSet a₁ a₂ W) :
    Submodule.span 𝕜 (Set.range fun w : W ↦ quotBrooksQuasi 𝕜 α w.1) = ⊤ := by
  have := Fintype.ofFinite α
  simp_rw [quotBrooksQuasi_def]
  exact span_mkQ_eq_top_of_sup_eq_top (brooksBasisSubmodule_def 𝕜 α W)
    (brooksSymExtSpan_le_brooksBoundedKernel 𝕜 α)
    (brooksBasisSubmodule_sup_brooksSymExtSpan_eq_top 𝕜 h₁₂ hW)

end Spanning

end FreeGroup

end Papers.arxiv_2306_15520
