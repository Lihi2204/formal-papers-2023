module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact and Approximate Matching Relations (Section 5.3)

This module defines the exact matching relation $M^\triangle(w)$ and approximate matching
predicates (`matchingRel`, `IsApproxMatching`) from Section 5.3 of *"The $\mathsf{AC}^0$-Complexity
Of Visibly Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`), and proves their
fundamental structural properties: uniqueness (`matchingRel_unique_right`,
`matchingRel_unique_left`), non-crossing (`matchingRel_no_cross`), and the matching
characterization of well-matched words (`wellMatched_iff_matchingRel`).

## Main definitions

* `matchingRel`, `IsApproxMatching`

## Main results

* `matchingRel_unique_right`, `matchingRel_unique_left`, `matchingRel_no_cross`
* `wellMatched_iff_matchingRel`
-/

public section

namespace Papers.arxiv_2302_13116

/-- The matching relation $M^\triangle(w)$ on positions of a word `w : List α`: position `i` is
matched to position `j` iff `i < j`, `w[i]` is a call, `w[j]` is a return, and the strictly
intervening factor `w[i+1 .. j-1]` is well-matched (`longversion.tex:3690`). -/
@[expose] def matchingRel {α : Type*} (V : VPAlphabet α) (w : List α)
    (i j : Fin w.length) : Prop :=
  i.val < j.val ∧ V.IsCall w[i] ∧ V.IsRet w[j] ∧
    WellMatched V ((w.drop (i.val + 1)).take (j.val - i.val - 1))

/-- An **approximate matching relative to `L`** agrees with `matchingRel V w` on every `w ∈ L` and
is contained in `matchingRel V w` for all `w : List α` (`longversion.tex:3711`). -/
@[expose] def IsApproxMatching {α : Type*} (V : VPAlphabet α) (L : Language α)
    (M : (w : List α) → Fin w.length → Fin w.length → Prop) : Prop :=
  (∀ w ∈ L, M w = matchingRel V w) ∧
  (∀ (w : List α) (i j : Fin w.length), M w i j → matchingRel V w i j)

/-- Slice helper: `w[a .. c-1]` equals `w[a .. b-1] ++ w[b .. c-1]`. -/
private theorem slice_split {α : Type*} (w : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.length) :
    (w.drop a).take (c - a) = (w.drop a).take (b - a) ++ (w.drop b).take (c - b) := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
  simp only [List.length_take, List.length_drop] at ht₁
  rw [List.getElem_take, List.getElem_drop]
  by_cases hlt : t < b - a
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_drop]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
    simp only [List.length_take, List.length_drop]
    congr 1; omega

/-- Slice of length 1 at index `i < w.length` is `[w[i]]`. -/
private theorem slice_singleton {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    (w.drop i).take 1 = [w[i]'hi] := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
  have ht0 : t = 0 := by simp at ht₂; omega
  subst ht0; simp

/-- Indexing into `a :: l` at a positive index `k` accesses `l[k - 1]`. -/
private theorem getElem_cons_pos {α : Type*} (a : α) (l : List α) {k : ℕ} (hk : k < (a :: l).length)
    (hpos : 0 < k) : (a :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
  have heq : (a :: l)[k]'hk = (a :: l)[(k - 1) + 1]'(by simp at hk ⊢; omega) := by
    congr 1; omega
  rw [heq]; rfl

/-- Every call position matches at most one return position in `w`. -/
theorem matchingRel_unique_right {α : Type*} {V : VPAlphabet α} {w : List α}
    {i j₁ j₂ : Fin w.length} (h1 : matchingRel V w i j₁) (h2 : matchingRel V w i j₂) :
    j₁ = j₂ := by
  suffices h : ∀ {a b : Fin w.length}, matchingRel V w i a → matchingRel V w i b →
      a.val < b.val → False by
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact False.elim (h h1 h2 hlt)
    · exact Fin.ext heq
    · exact False.elim (h h2 h1 hgt)
  intro a b ha hb hlt
  have hsp : (w.drop (i.val + 1)).take (b.val - i.val - 1) =
      ((w.drop (i.val + 1)).take (a.val - i.val - 1) ++ [w[a]]) ++
        (w.drop (a.val + 1)).take (b.val - a.val - 1) := by
    have h1' := slice_split w (a := i.val + 1) (b := a.val + 1) (c := b.val)
      (by have := ha.1; omega) (by omega) (le_of_lt b.isLt)
    have h2' := slice_split w (a := i.val + 1) (b := a.val) (c := a.val + 1)
      (by have := ha.1; omega) (by omega) a.isLt
    rw [show a.val + 1 - a.val = 1 by omega, slice_singleton w a.isLt] at h2'
    rw [show b.val - i.val - 1 = b.val - (i.val + 1) by omega,
      show a.val - i.val - 1 = a.val - (i.val + 1) by omega,
      show b.val - a.val - 1 = b.val - (a.val + 1) by omega, h1', h2']
    rfl
  have hge := (wellMatched_iff_heightDelta.mp hb.2.2.2).2 _ _ hsp
  rw [heightDelta_append, ha.2.2.2.heightDelta_eq_zero, zero_add,
    heightDelta_singleton, V.letterDelta_ret ha.2.2.1] at hge
  omega

/-- Every return position matches at most one call position in `w`. -/
theorem matchingRel_unique_left {α : Type*} {V : VPAlphabet α} {w : List α}
    {i₁ i₂ j : Fin w.length} (h1 : matchingRel V w i₁ j) (h2 : matchingRel V w i₂ j) :
    i₁ = i₂ := by
  suffices h : ∀ {a b : Fin w.length}, matchingRel V w a j → matchingRel V w b j →
      a.val < b.val → False by
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · exact False.elim (h h1 h2 hlt)
    · exact Fin.ext heq
    · exact False.elim (h h2 h1 hgt)
  intro a b ha hb hlt
  have hsp : (w.drop (a.val + 1)).take (j.val - a.val - 1) =
      (w.drop (a.val + 1)).take (b.val - a.val - 1) ++
        ([w[b]] ++ (w.drop (b.val + 1)).take (j.val - b.val - 1)) := by
    have h1' := slice_split w (a := a.val + 1) (b := b.val) (c := j.val)
      (by omega) (by have := hb.1; omega) (le_of_lt j.isLt)
    have h2' := slice_split w (a := b.val) (b := b.val + 1) (c := j.val)
      (by omega) (by have := hb.1; omega) (le_of_lt j.isLt)
    rw [show b.val + 1 - b.val = 1 by omega, slice_singleton w b.isLt] at h2'
    rw [show j.val - a.val - 1 = j.val - (a.val + 1) by omega,
      show b.val - a.val - 1 = b.val - (a.val + 1) by omega,
      show j.val - b.val - 1 = j.val - (b.val + 1) by omega, h1', h2']
    rfl
  have h0 := ha.2.2.2.heightDelta_eq_zero
  have hge := (wellMatched_iff_heightDelta.mp ha.2.2.2).2 _ _ hsp
  rw [hsp, heightDelta_append, heightDelta_append, hb.2.2.2.heightDelta_eq_zero, add_zero,
    heightDelta_singleton, V.letterDelta_call hb.2.1] at h0
  omega

/-- Matched pairs never cross: if `i₁ < i₂ < j₁` and `i₁` matches `j₁` and `i₂` matches `j₂`,
then `j₂ < j₁`. -/
theorem matchingRel_no_cross {α : Type*} {V : VPAlphabet α} {w : List α}
    {i₁ j₁ i₂ j₂ : Fin w.length} (h1 : matchingRel V w i₁ j₁) (h2 : matchingRel V w i₂ j₂)
    (hi : i₁.val < i₂.val) (hij : i₂.val < j₁.val) : j₂.val < j₁.val := by
  by_contra hge
  have hle : j₁.val ≤ j₂.val := not_lt.mp hge
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hEq : j₁ = j₂ := Fin.ext heq
    subst hEq
    exact absurd (matchingRel_unique_left h1 h2) (fun h => by rw [h] at hi; exact lt_irrefl _ hi)
  · have hsp1 : (w.drop (i₁.val + 1)).take (j₁.val - i₁.val - 1) =
        (w.drop (i₁.val + 1)).take (i₂.val - i₁.val - 1) ++
          ([w[i₂]] ++ (w.drop (i₂.val + 1)).take (j₁.val - i₂.val - 1)) := by
      have ha := slice_split w (a := i₁.val + 1) (b := i₂.val) (c := j₁.val)
        (by omega) (by omega) (le_of_lt j₁.isLt)
      have hb := slice_split w (a := i₂.val) (b := i₂.val + 1) (c := j₁.val)
        (by omega) (by omega) (le_of_lt j₁.isLt)
      rw [show i₂.val + 1 - i₂.val = 1 by omega, slice_singleton w i₂.isLt] at hb
      rw [show j₁.val - i₁.val - 1 = j₁.val - (i₁.val + 1) by omega,
        show i₂.val - i₁.val - 1 = i₂.val - (i₁.val + 1) by omega,
        show j₁.val - i₂.val - 1 = j₁.val - (i₂.val + 1) by omega, ha, hb]
      rfl
    have hsp2 : (w.drop (i₂.val + 1)).take (j₂.val - i₂.val - 1) =
        ((w.drop (i₂.val + 1)).take (j₁.val - i₂.val - 1) ++ [w[j₁]]) ++
          (w.drop (j₁.val + 1)).take (j₂.val - j₁.val - 1) := by
      have ha := slice_split w (a := i₂.val + 1) (b := j₁.val + 1) (c := j₂.val)
        (by omega) (by omega) (le_of_lt j₂.isLt)
      have hb := slice_split w (a := i₂.val + 1) (b := j₁.val) (c := j₁.val + 1)
        (by omega) (by omega) j₁.isLt
      rw [show j₁.val + 1 - j₁.val = 1 by omega, slice_singleton w j₁.isLt] at hb
      rw [show j₂.val - i₂.val - 1 = j₂.val - (i₂.val + 1) by omega,
        show j₁.val - i₂.val - 1 = j₁.val - (i₂.val + 1) by omega,
        show j₂.val - j₁.val - 1 = j₂.val - (j₁.val + 1) by omega, ha, hb]
      rfl
    have hd1 := h1.2.2.2.heightDelta_eq_zero
    have hg1 := (wellMatched_iff_heightDelta.mp h1.2.2.2).2 _ _ hsp1
    rw [hsp1, heightDelta_append, heightDelta_append,
      heightDelta_singleton, V.letterDelta_call h2.2.1] at hd1
    have hg2 := (wellMatched_iff_heightDelta.mp h2.2.2.2).2 _ _ hsp2
    rw [heightDelta_append, heightDelta_singleton, V.letterDelta_ret h1.2.2.1] at hg2
    omega

/-- A word `w` is well-matched iff every call position in `w` matches some return position and
every return position matches some call position (`longversion.tex:3695`). -/
theorem wellMatched_iff_matchingRel {α : Type*} {V : VPAlphabet α} {w : List α} :
    WellMatched V w ↔
      (∀ i : Fin w.length, V.IsCall w[i] → ∃ j : Fin w.length, matchingRel V w i j) ∧
      (∀ j : Fin w.length, V.IsRet w[j] → ∃ i : Fin w.length, matchingRel V w i j) := by
  constructor
  · intro hwm
    induction hwm with
    | nil => exact ⟨fun i => i.elim0, fun j => j.elim0⟩
    | @int c hc =>
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · fin_cases i
        change V.kind c = .call at hi
        change V.kind c = .int at hc
        rw [hc] at hi; cases hi
      · fin_cases j
        change V.kind c = .ret at hj
        change V.kind c = .int at hc
        rw [hc] at hj; cases hj
    | @wrap a b u ha hb hu ih =>
      simp only [List.singleton_append]
      have hlen : (a :: u ++ [b]).length = u.length + 2 := by simp
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · by_cases hi0 : i.val = 0
        · refine ⟨⟨u.length + 1, by omega⟩, by dsimp only; omega, hi, ?_, ?_⟩
          · change V.IsRet (a :: u ++ [b])[u.length + 1]
            simp only [List.cons_append, List.getElem_cons_succ,
              List.getElem_append_right (le_refl u.length), Nat.sub_self, List.getElem_singleton]
            exact hb
          · have hdrop : ((a :: u ++ [b]).drop 1).take u.length = u := by simp
            simpa [hi0] using (hdrop ▸ hu)
        · have hi_lt : i.val - 1 < u.length := by
            by_contra hge
            have hi_last : i.val = u.length + 1 := by omega
            have hval : (a :: u ++ [b])[i.val] = b := by
              simp only [hi_last, List.cons_append, List.getElem_cons_succ,
                List.getElem_append_right (le_refl u.length), Nat.sub_self,
                List.getElem_singleton]
            change V.kind ((a :: u ++ [b])[i.val]) = .call at hi
            rw [hval] at hi
            change V.kind b = .ret at hb
            rw [hb] at hi; cases hi
          have hu_call : V.IsCall u[i.val - 1] := by
            have hval : (a :: (u ++ [b]))[i.val] = u[i.val - 1] := by
              rw [getElem_cons_pos a (u ++ [b]) i.isLt (by omega), List.getElem_append_left hi_lt]
            change V.IsCall (a :: (u ++ [b]))[i.val] at hi
            rwa [hval] at hi
          obtain ⟨j₀, hjlt, _, hjret, hjwm⟩ := ih.1 ⟨i.val - 1, hi_lt⟩ hu_call
          dsimp only at hjlt
          refine ⟨⟨j₀.val + 1, by omega⟩, by dsimp only; omega, hi, ?_, ?_⟩
          · change V.IsRet (a :: u ++ [b])[j₀.val + 1]
            simp only [List.cons_append, List.getElem_cons_succ,
              List.getElem_append_left j₀.isLt]
            exact hjret
          · have hslice : ((a :: u ++ [b]).drop (i.val + 1)).take (j₀.val + 1 - i.val - 1) =
                (u.drop (i.val - 1 + 1)).take (j₀.val - (i.val - 1) - 1) := by
              have h1 : (a :: u ++ [b]).drop (i.val + 1) = u.drop i.val ++ [b] := by
                simp [List.drop_append_of_le_length (by omega : i.val ≤ u.length)]
              rw [h1, show i.val - 1 + 1 = i.val by omega,
                show j₀.val + 1 - i.val - 1 = j₀.val - i.val by omega,
                show j₀.val - (i.val - 1) - 1 = j₀.val - i.val by omega]
              exact List.take_append_of_le_length (by simp; omega)
            simpa only [Fin.val_mk, hslice] using hjwm
      · by_cases hjlast : j.val = u.length + 1
        · refine ⟨⟨0, by omega⟩, by dsimp only; omega, ?_, hj, ?_⟩
          · exact ha
          · have hdrop : ((a :: u ++ [b]).drop 1).take u.length = u := by simp
            simpa [hjlast] using (hdrop ▸ hu)
        · have hj0 : j.val ≠ 0 := by
            intro h0
            have hval : (a :: u ++ [b])[j.val] = a := by simp [h0]
            change V.kind ((a :: u ++ [b])[j.val]) = .ret at hj
            rw [hval] at hj; change V.kind a = .call at ha; rw [ha] at hj; cases hj
          have hj_lt : j.val - 1 < u.length := by omega
          have hu_ret : V.IsRet u[j.val - 1] := by
            have hval : (a :: (u ++ [b]))[j.val] = u[j.val - 1] := by
              rw [getElem_cons_pos a (u ++ [b]) j.isLt (by omega), List.getElem_append_left hj_lt]
            change V.IsRet (a :: (u ++ [b]))[j.val] at hj
            rwa [hval] at hj
          obtain ⟨i₀, hilt, hicall, _, hiwm⟩ := ih.2 ⟨j.val - 1, hj_lt⟩ hu_ret
          dsimp only at hilt
          refine ⟨⟨i₀.val + 1, by omega⟩, by dsimp only; omega, ?_, hj, ?_⟩
          · change V.IsCall (a :: u ++ [b])[i₀.val + 1]
            simp only [List.cons_append, List.getElem_cons_succ,
              List.getElem_append_left i₀.isLt]
            exact hicall
          · have hslice : ((a :: u ++ [b]).drop (i₀.val + 1 + 1)).take
                (j.val - (i₀.val + 1) - 1) =
                (u.drop (i₀.val + 1)).take (j.val - 1 - i₀.val - 1) := by
              have h1 : (a :: u ++ [b]).drop (i₀.val + 1 + 1) = u.drop (i₀.val + 1) ++ [b] := by
                simp [List.drop_append_of_le_length (by omega : i₀.val + 1 ≤ u.length)]
              rw [h1, show j.val - (i₀.val + 1) - 1 = j.val - 1 - i₀.val - 1 by omega]
              exact List.take_append_of_le_length (by simp; omega)
            simpa only [Fin.val_mk, hslice] using hiwm
    | @append u v hu hv ihu ihv =>
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · by_cases hilt : i.val < u.length
        · have hu_call : V.IsCall u[i.val] := by
            simpa [List.getElem_append_left hilt] using hi
          obtain ⟨j₀, hjlt, _, hjret, hjwm⟩ := ihu.1 ⟨i.val, hilt⟩ hu_call
          refine ⟨⟨j₀.val, by simp; omega⟩, hjlt, hi,
            by simpa [List.getElem_append_left j₀.isLt], ?_⟩
          have hslice : ((u ++ v).drop (i.val + 1)).take (j₀.val - i.val - 1) =
              (u.drop (i.val + 1)).take (j₀.val - i.val - 1) := by
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)]
          simpa only [Fin.val_mk, hslice] using hjwm
        · have hv_lt : i.val - u.length < v.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hv_call : V.IsCall v[i.val - u.length] := by
            simpa [List.getElem_append_right (not_lt.mp hilt)] using hi
          obtain ⟨j₀, hjlt, _, hjret, hjwm⟩ := ihv.1 ⟨i.val - u.length, hv_lt⟩ hv_call
          dsimp only at hjlt
          refine ⟨⟨u.length + j₀.val, by simp [j₀.isLt]⟩, by dsimp only; omega, hi,
            by simpa [List.getElem_append_right (by omega : u.length ≤ u.length + j₀.val)], ?_⟩
          have hslice : ((u ++ v).drop (i.val + 1)).take (u.length + j₀.val - i.val - 1) =
              (v.drop (i.val - u.length + 1)).take (j₀.val - (i.val - u.length) - 1) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              show i.val + 1 - u.length = i.val - u.length + 1 by omega,
              show u.length + j₀.val - i.val - 1 = j₀.val - (i.val - u.length) - 1 by omega]
          simpa only [Fin.val_mk, hslice] using hjwm
      · by_cases hjlt : j.val < u.length
        · have hu_ret : V.IsRet u[j.val] := by
            simpa [List.getElem_append_left hjlt] using hj
          obtain ⟨i₀, hilt, hicall, _, hiwm⟩ := ihu.2 ⟨j.val, hjlt⟩ hu_ret
          refine ⟨⟨i₀.val, by simp; omega⟩, hilt,
            by simpa [List.getElem_append_left i₀.isLt], hj, ?_⟩
          have hslice : ((u ++ v).drop (i₀.val + 1)).take (j.val - i₀.val - 1) =
              (u.drop (i₀.val + 1)).take (j.val - i₀.val - 1) := by
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)]
          simpa only [Fin.val_mk, hslice] using hiwm
        · have hv_lt : j.val - u.length < v.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          have hv_ret : V.IsRet v[j.val - u.length] := by
            simpa [List.getElem_append_right (not_lt.mp hjlt)] using hj
          obtain ⟨i₀, hilt, hicall, _, hiwm⟩ := ihv.2 ⟨j.val - u.length, hv_lt⟩ hv_ret
          dsimp only at hilt
          refine ⟨⟨u.length + i₀.val, by simp [i₀.isLt]⟩, by dsimp only; omega,
            by simpa [List.getElem_append_right (by omega : u.length ≤ u.length + i₀.val)], hj,
            ?_⟩
          have hslice : ((u ++ v).drop (u.length + i₀.val + 1)).take
              (j.val - (u.length + i₀.val) - 1) =
              (v.drop (i₀.val + 1)).take (j.val - u.length - i₀.val - 1) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              show u.length + i₀.val + 1 - u.length = i₀.val + 1 by omega,
              show j.val - (u.length + i₀.val) - 1 = j.val - u.length - i₀.val - 1 by omega]
          simpa only [Fin.val_mk, hslice] using hiwm
  · intro ⟨hcall, hret⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      cases w with
      | nil => exact .nil
      | cons a t =>
        have hn_len : t.length + 1 = n := by simpa using hn
        cases hka : V.kind a with
        | int =>
          have hwm_t : WellMatched V t := ih t.length (by omega)
            (fun i hi => by
              obtain ⟨j, hjlt, _, hjret, hjwm⟩ :=
                hcall ⟨i.val + 1, by simp [i.isLt]⟩ (by simpa)
              dsimp only at hjlt
              have hjlt_t : j.val - 1 < t.length := by
                have := j.isLt; simp only [List.length_cons] at this; omega
              refine ⟨⟨j.val - 1, hjlt_t⟩, by dsimp only; omega, hi, ?_, ?_⟩
              · change V.IsRet t[j.val - 1]
                change V.IsRet (a :: t)[j.val] at hjret
                rwa [getElem_cons_pos a t j.isLt (by omega)] at hjret
              · simpa only [Fin.val_mk, List.drop_succ_cons,
                  show j.val - 1 - i.val - 1 = j.val - (i.val + 1) - 1 by omega] using hjwm)
            (fun j hj => by
              obtain ⟨i, hilt, hicall, _, hiwm⟩ :=
                hret ⟨j.val + 1, by simp [j.isLt]⟩ (by simpa)
              dsimp only at hilt
              have hipos : 0 < i.val := by
                by_contra h0
                have hi0 : i.val = 0 := by omega
                change V.kind ((a :: t)[i.val]) = .call at hicall
                simp [hi0, hka] at hicall
              have hilt_t : i.val - 1 < t.length := by
                have := i.isLt; simp only [List.length_cons] at this; omega
              refine ⟨⟨i.val - 1, hilt_t⟩, by dsimp only; omega, ?_, hj, ?_⟩
              · change V.IsCall t[i.val - 1]
                change V.IsCall (a :: t)[i.val] at hicall
                rwa [getElem_cons_pos a t i.isLt hipos] at hicall
              · have hdrop : ((a :: t).drop (i.val + 1)) = t.drop i.val := rfl
                rw [hdrop] at hiwm
                simpa only [Fin.val_mk, show i.val - 1 + 1 = i.val by omega,
                  show j.val - (i.val - 1) - 1 = j.val + 1 - i.val - 1 by omega] using hiwm) rfl
          exact WellMatched.append (WellMatched.int hka) hwm_t
        | ret =>
          obtain ⟨i, hilt, _, _, _⟩ := hret ⟨0, by simp⟩ (by simpa [VPAlphabet.isRet_iff])
          exact absurd hilt (Nat.not_lt_zero _)
        | call =>
          obtain ⟨j, hjlt, _, hjret, hjwm⟩ := hcall ⟨0, by simp⟩ (by simpa [VPAlphabet.isCall_iff])
          dsimp only at hjlt
          let u := t.take (j.val - 1)
          let v := t.drop j.val
          let b := (a :: t)[j.val]'j.isLt
          have hj1 : j.val - 1 < t.length := by
            have := j.isLt; simp only [List.length_cons] at this; omega
          have hsplit : a :: t = ([a] ++ u ++ [b]) ++ v := by
            have htb : t[j.val - 1]'hj1 = b := (getElem_cons_pos a t j.isLt (by omega)).symm
            have h1 : t = u ++ [b] ++ v := by
              have hsp := (List.take_append_drop (j.val - 1) t).symm
              rw [hsp]; simp only [u, v, List.append_assoc]
              congr 1
              rw [List.drop_eq_getElem_cons hj1, htb, show j.val - 1 + 1 = j.val by omega]
              rfl
            simpa [List.singleton_append, List.cons_append, List.append_assoc] using
              congrArg (a :: ·) h1
          have hwm_u : WellMatched V u := by simpa [u] using hjwm
          have hwm_wrap : WellMatched V ([a] ++ u ++ [b]) := WellMatched.wrap hka hjret hwm_u
          have hv_len : v.length = t.length - j.val := List.length_drop
          have hwm_v : WellMatched V v := ih v.length (by omega)
            (fun i hi => by
              have hi' : j.val + 1 + i.val < (a :: t).length := by
                have := i.isLt; simp only [List.length_cons]; omega
              have hicall' : V.IsCall ((a :: t)[j.val + 1 + i.val]'hi') := by
                have hval : (a :: t)[j.val + 1 + i.val]'hi' = v[i.val] := by
                  rw [getElem_cons_pos a t hi' (by omega)]
                  simp only [v, List.getElem_drop]; congr 1; omega
                rwa [hval]
              obtain ⟨k, hklt, _, hkret, hkwm⟩ := hcall ⟨j.val + 1 + i.val, hi'⟩ hicall'
              dsimp only at hklt
              have hk_lt_v : k.val - (j.val + 1) < v.length := by
                have := k.isLt; simp only [List.length_cons] at this; omega
              refine ⟨⟨k.val - (j.val + 1), hk_lt_v⟩, by dsimp only; omega, hi, ?_, ?_⟩
              · change V.IsRet (v[k.val - (j.val + 1)]'hk_lt_v)
                have hkv : (a :: t)[k.val] = v[k.val - (j.val + 1)]'hk_lt_v := by
                  rw [getElem_cons_pos a t k.isLt (by omega)]
                  simp only [v, List.getElem_drop]; congr 1; omega
                change V.IsRet (a :: t)[k.val] at hkret
                rwa [hkv] at hkret
              · have hdrop : ((a :: t).drop (j.val + 1 + i.val + 1)) = v.drop (i.val + 1) := by
                  simp only [v, List.drop_succ_cons, List.drop_drop]
                  congr 1; omega
                dsimp only at hkwm
                rw [hdrop] at hkwm
                simpa only [Fin.val_mk,
                  show k.val - (j.val + 1) - i.val - 1 = k.val - (j.val + 1 + i.val) - 1
                    by omega] using hkwm)
            (fun k hk => by
              have hk' : j.val + 1 + k.val < (a :: t).length := by
                have := k.isLt; simp only [List.length_cons]; omega
              have hkret' : V.IsRet ((a :: t)[j.val + 1 + k.val]'hk') := by
                have hval : (a :: t)[j.val + 1 + k.val]'hk' = v[k.val] := by
                  rw [getElem_cons_pos a t hk' (by omega)]
                  simp only [v, List.getElem_drop]; congr 1; omega
                rwa [hval]
              obtain ⟨i, hilt, hicall, _, hiwm⟩ := hret ⟨j.val + 1 + k.val, hk'⟩ hkret'
              dsimp only at hilt
              have hi_gt : j.val < i.val := by
                by_contra hle
                have hi_le : i.val ≤ j.val := not_lt.mp hle
                rcases eq_or_lt_of_le hi_le with heq | hi_lt
                · have hval : (a :: t)[i.val] = b := by simp [b, heq]
                  change V.kind ((a :: t)[i.val]) = .call at hicall
                  rw [hval] at hicall
                  change V.kind b = .ret at hjret
                  rw [hjret] at hicall; cases hicall
                · have h0j : matchingRel V (a :: t) ⟨0, by simp⟩ j := ⟨hjlt, hka, hjret, hjwm⟩
                  by_cases hi0 : i.val = 0
                  · have hi_eq : i = ⟨0, by simp⟩ := Fin.ext hi0
                    subst hi_eq
                    have hEq := matchingRel_unique_right h0j ⟨hilt, hicall, hkret', hiwm⟩
                    have := congrArg Fin.val hEq; dsimp only at this; omega
                  · have hcross := matchingRel_no_cross h0j ⟨hilt, hicall, hkret', hiwm⟩
                      (by dsimp only; omega) hi_lt
                    dsimp only at hcross; omega
              have hi_lt_v : i.val - (j.val + 1) < v.length := by
                have := i.isLt; simp only [List.length_cons] at this; omega
              refine ⟨⟨i.val - (j.val + 1), hi_lt_v⟩, by dsimp only; omega, ?_, hk, ?_⟩
              · change V.IsCall (v[i.val - (j.val + 1)]'hi_lt_v)
                have hiv : (a :: t)[i.val] = v[i.val - (j.val + 1)]'hi_lt_v := by
                  rw [getElem_cons_pos a t i.isLt (by omega)]
                  simp only [v, List.getElem_drop]; congr 1; omega
                change V.IsCall (a :: t)[i.val] at hicall
                rwa [hiv] at hicall
              · have hdrop : ((a :: t).drop (i.val + 1)) = v.drop (i.val - (j.val + 1) + 1) := by
                  simp only [v, List.drop_succ_cons, List.drop_drop]
                  congr 1; omega
                dsimp only at hiwm
                rw [hdrop] at hiwm
                simpa only [Fin.val_mk,
                  show k.val - (i.val - (j.val + 1)) - 1 = j.val + 1 + k.val - i.val - 1
                    by omega] using hiwm) rfl
          rw [hsplit]
          exact WellMatched.append hwm_wrap hwm_v

end Papers.arxiv_2302_13116
