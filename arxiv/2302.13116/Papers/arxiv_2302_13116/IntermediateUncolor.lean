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


public import Papers.arxiv_2302_13116.IntermediateRedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma `L uncolor`: $N_e \le_{\mathrm{cd}} M_e$ (Section 5.4)

This module proves Lemma `L uncolor` (`longversion.tex:5950`) from Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`): whenever every positive-height stabilizer context of $e$ has hills bounded
by $n$, the colored language $N_e$ constant-depth reduces to $M_e$.

## Main results

* `langNe_cdReduces_langMe`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

private def validColoredLang {α : Type} (V : VPAlphabet α) (n : ℕ) : Language (UpsilonAlpha α) :=
  { w | ∃ u v : List (UpsilonAlpha α),
      w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      (∀ x ∈ u, isLeftU V x) ∧ (∀ y ∈ v, isRightU V y) ∧
      (∃ a, .orig a ∈ u ∧ V.IsCall a) ∧ (∃ b, .orig b ∈ v ∧ V.IsRet b) ∧
      (∀ p x q : List (UpsilonAlpha α), u = p ++ x ++ q →
        (∀ z ∈ x, ∃ a, z = .tilde a) →
        (p = [] ∨ ∃ a, p.getLast? = some (.orig a)) →
        (q = [] ∨ ∃ a, q.head? = some (.orig a)) →
        ∃ x' : List α, x = tildeWord x' ∧ x'.length ≤ n ∧ WellMatched V x') ∧
      (∀ p y q : List (UpsilonAlpha α), v = p ++ y ++ q →
        (∀ z ∈ y, ∃ b, z = .bar b) →
        (p = [] ∨ ∃ b, p.getLast? = some (.orig b)) →
        (q = [] ∨ ∃ b, q.head? = some (.orig b)) →
        ∃ y' : List α, y = barWord y' ∧ y'.length ≤ n ∧ WellMatched V y') }

private def validColoredFOPred {α : Type} (V : VPAlphabet α) (n : ℕ)
    (w : List (UpsilonAlpha α)) : Prop :=
  ∃ p : Fin w.length,
    (1 < p.val + 1 ∧
      (∀ k : Fin w.length, k.val < p.val → isLeftU V w[k]) ∧
      (∀ k : Fin w.length, ¬ k.val < p.val → isRightU V w[k])) ∧
    ((∃ ic : Fin w.length, ic.val < p.val ∧ ∃ a, w[ic] = .orig a ∧ V.IsCall a) ∧
     (∃ ir : Fin w.length, ¬ ir.val < p.val ∧ ∃ b, w[ir] = .orig b ∧ V.IsRet b)) ∧
    (∀ i j : Fin w.length,
      (i.val + 1 ≤ j.val + 1 ∧ j.val < p.val ∧
        (∀ k : Fin w.length, i.val + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ j.val + 1 →
          ∃ a, w[k] = .tilde a) ∧
        (i.val + 1 = 1 ∨ ∃ k : Fin w.length, k.val + 1 + 1 = i.val + 1 ∧
          ∃ a, w[k] = .orig a ∧ V.IsCall a) ∧
        (j.val + 1 + 1 = p.val + 1 ∨ ∃ k : Fin w.length, j.val + 1 + 1 = k.val + 1 ∧
          ∃ a, w[k] = .orig a ∧ V.IsCall a)) →
      i.val ≤ j.val ∧ ∃ x' : List α, x'.length ≤ n ∧ WellMatched V x' ∧
        (w.drop i.val).take (j.val - i.val + 1) = tildeWord x') ∧
    (∀ i j : Fin w.length,
      (p.val + 1 ≤ i.val + 1 ∧ i.val + 1 ≤ j.val + 1 ∧
        (∀ k : Fin w.length, i.val + 1 ≤ k.val + 1 ∧ k.val + 1 ≤ j.val + 1 →
          ∃ b, w[k] = .bar b) ∧
        (i.val + 1 = p.val + 1 ∨ ∃ k : Fin w.length, k.val + 1 + 1 = i.val + 1 ∧
          ∃ b, w[k] = .orig b ∧ V.IsRet b) ∧
        ((¬ ∃ k : Fin w.length, j.val < k.val) ∨ ∃ k : Fin w.length, j.val + 1 + 1 = k.val + 1 ∧
          ∃ b, w[k] = .orig b ∧ V.IsRet b)) →
      i.val ≤ j.val ∧ ∃ y' : List α, y'.length ≤ n ∧ WellMatched V y' ∧
        (w.drop i.val).take (j.val - i.val + 1) = barWord y')

private theorem validColored_of_foPred {α : Type} (V : VPAlphabet α) (n : ℕ)
    {w : List (UpsilonAlpha α)} (h : validColoredFOPred V n w) :
    w ∈ validColoredLang V n := by
  rcases h with ⟨p, ⟨hp0, hLall, hRall⟩, ⟨⟨ic, hicp, a₀, hic_eq, ha₀⟩, ⟨ir, hirp, b₀, hir_eq, hb₀⟩⟩,
    htilde_ok, hbar_ok⟩
  refine ⟨w.take p.val, w.drop p.val, (List.take_append_drop _ _).symm,
    List.ne_nil_of_length_pos (by simp; omega),
    List.ne_nil_of_length_pos (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, min_eq_left (le_of_lt p.isLt)] at hk
    rw [List.getElem_take]; exact hLall ⟨k, by omega⟩ hk
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop] at hk
    rw [List.getElem_drop]; exact hRall ⟨p.val + k, by omega⟩ (by dsimp only; omega)
  · refine ⟨a₀, ?_, ha₀⟩
    rw [List.mem_iff_getElem]
    exact ⟨ic.val, by simp; omega, by rw [List.getElem_take]; exact hic_eq⟩
  · refine ⟨b₀, ?_, hb₀⟩
    rw [List.mem_iff_getElem]
    exact ⟨ir.val - p.val, by simp; have := ir.isLt; omega, by
      rw [List.getElem_drop]; simpa [show p.val + (ir.val - p.val) =
        ir.val by omega] using hir_eq⟩
  · intro pre x suf hu hx hpre hsuf
    by_cases hx0 : x = []
    · exact ⟨[], by simp [hx0, tildeWord_eq_map], Nat.zero_le n, .nil⟩
    · have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx0
      have htot : pre.length + x.length + suf.length = p.val := by
        have := congrArg List.length hu; simp only [List.length_take, List.length_append,
          min_eq_left (le_of_lt p.isLt)] at this; omega
      let i : Fin w.length := ⟨pre.length, by omega⟩
      let j : Fin w.length := ⟨pre.length + x.length - 1, by omega⟩
      have hslice_x : (w.drop i.val).take (j.val - i.val + 1) = x := by
        have h1 := congrArg (fun l => (l.drop pre.length).take x.length) hu
        rw [List.append_assoc, List.drop_left, List.take_left] at h1
        have h2 : ((w.take p.val).drop pre.length).take x.length =
            (w.drop i.val).take (j.val - i.val + 1) := by
          refine List.ext_getElem (by simp [i, j]; omega) fun t ht₁ ht₂ => ?_
          simp only [List.length_take, List.length_drop] at ht₁
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_take,
            List.getElem_drop]
        exact h2.symm.trans h1
      have hres := htilde_ok i j ⟨by dsimp only [i, j]; omega, by dsimp only [j]; omega,
        fun k ⟨h1, h2⟩ => by
          have hmem : w[k] ∈ x := by
            rw [← hslice_x, List.mem_iff_getElem]
            exact ⟨k.val - i.val, by
              simp only [List.length_take, List.length_drop]
              dsimp only [i, j] at h1 h2 ⊢; have := j.isLt; omega, by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; dsimp only [i] at h1 ⊢; omega⟩
          exact hx _ hmem,
        ?_, ?_⟩
      · obtain ⟨_, x', hx'n, hwm, heq⟩ := hres
        exact ⟨x', hslice_x.symm.trans heq, hx'n, hwm⟩
      · rcases hpre with rfl | ⟨a, ha⟩
        · exact Or.inl rfl
        · right
          have hp_pos : 0 < pre.length := by
            cases pre with | nil => simp at ha | cons _ _ => simp
          refine ⟨⟨pre.length - 1, by omega⟩, by dsimp only [i]; omega, a, ?_, ?_⟩
          · have hget := congrArg (fun l => l[pre.length - 1]?) hu
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take,
              List.append_assoc, List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)] at hget
            have hlast := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos)
            rw [ha] at hlast; injection hlast with hlast'
            rw [List.getLast_eq_getElem] at hlast'
            rw [← hlast'] at hget; exact Option.some.inj hget
          · have hmemL := hLall ⟨pre.length - 1, by omega⟩ (by dsimp only; omega)
            have hget := congrArg (fun l => l[pre.length - 1]?) hu
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take,
              List.append_assoc, List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)] at hget
            have hlast := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos)
            rw [ha] at hlast; injection hlast with hlast'
            rw [List.getLast_eq_getElem] at hlast'; rw [← hlast'] at hget
            have hwa := Option.some.inj hget
            change isLeftU V w[pre.length - 1] at hmemL
            rw [hwa] at hmemL; exact hmemL
      · rcases hsuf with rfl | ⟨a, ha⟩
        · exact Or.inl (by dsimp only [j]; simp at htot; omega)
        · right
          have hs_pos : 0 < suf.length := by
            cases suf with | nil => simp at ha | cons _ _ => simp
          refine ⟨⟨pre.length + x.length, by omega⟩, by dsimp only [j]; omega, a, ?_, ?_⟩
          · have hget := congrArg (fun l => l[pre.length + x.length]?) hu
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take,
              List.getElem?_append_right (by simp), List.length_append, Nat.sub_self] at hget
            rw [List.head?_eq_getElem?] at ha; rw [ha] at hget
            exact Option.some.inj hget
          · have hmemL := hLall ⟨pre.length + x.length, by omega⟩ (by dsimp only; omega)
            have hget := congrArg (fun l => l[pre.length + x.length]?) hu
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take,
              List.getElem?_append_right (by simp), List.length_append, Nat.sub_self] at hget
            rw [List.head?_eq_getElem?] at ha; rw [ha] at hget
            have hwa := Option.some.inj hget
            change isLeftU V w[pre.length + x.length] at hmemL
            rw [hwa] at hmemL; exact hmemL
  · intro pre y suf hv hy hpre hsuf
    by_cases hy0 : y = []
    · exact ⟨[], by simp [hy0, barWord_eq_map], Nat.zero_le n, .nil⟩
    · have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy0
      have htot : pre.length + y.length + suf.length = w.length - p.val := by
        have := congrArg List.length hv; simp only [List.length_drop,
          List.length_append] at this
        omega
      let i : Fin w.length := ⟨p.val + pre.length, by omega⟩
      let j : Fin w.length := ⟨p.val + pre.length + y.length - 1, by omega⟩
      have hslice_y : (w.drop i.val).take (j.val - i.val + 1) = y := by
        have h1 := congrArg (fun l => (l.drop pre.length).take y.length) hv
        rw [List.append_assoc, List.drop_left, List.take_left, List.drop_drop] at h1
        simpa [i, j, show p.val + pre.length + y.length - 1 - (p.val + pre.length) + 1 =
          y.length by omega] using h1
      have hres := hbar_ok i j ⟨by dsimp only [i]; omega, by dsimp only [i, j]; omega,
        fun k ⟨h1, h2⟩ => by
          have hmem : w[k] ∈ y := by
            rw [← hslice_y, List.mem_iff_getElem]
            exact ⟨k.val - i.val, by
              simp only [List.length_take, List.length_drop]
              dsimp only [i, j] at h1 h2 ⊢; have := j.isLt; omega, by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; dsimp only [i] at h1 ⊢; omega⟩
          exact hy _ hmem,
        ?_, ?_⟩
      · obtain ⟨_, y', hy'n, hwm, heq⟩ := hres
        exact ⟨y', hslice_y.symm.trans heq, hy'n, hwm⟩
      · rcases hpre with rfl | ⟨b, hb⟩
        · exact Or.inl (by dsimp only [i]; simp)
        · right
          have hp_pos : 0 < pre.length := by
            cases pre with | nil => simp at hb | cons _ _ => simp
          refine ⟨⟨p.val + pre.length - 1, by omega⟩, by dsimp only [i]; omega, b, ?_, ?_⟩
          · have hget := congrArg (fun l => l[pre.length - 1]?) hv
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_drop,
              List.append_assoc, List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)] at hget
            have hlast := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos)
            rw [hb] at hlast; injection hlast with hlast'
            rw [List.getLast_eq_getElem] at hlast'; rw [← hlast'] at hget
            simpa [show p.val + (pre.length - 1) = p.val + pre.length - 1 by omega] using
              Option.some.inj hget
          · have hmemR := hRall ⟨p.val + pre.length - 1, by omega⟩ (by dsimp only; omega)
            have hget := congrArg (fun l => l[pre.length - 1]?) hv
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_drop,
              List.append_assoc, List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)] at hget
            have hlast := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hp_pos)
            rw [hb] at hlast; injection hlast with hlast'
            rw [List.getLast_eq_getElem] at hlast'; rw [← hlast'] at hget
            have hwb : w[p.val + pre.length - 1]'(by omega) = .orig b := by
              simpa [show p.val + (pre.length - 1) = p.val + pre.length - 1 by omega] using
                Option.some.inj hget
            change isRightU V w[p.val + pre.length - 1] at hmemR
            rw [hwb] at hmemR; exact hmemR
      · rcases hsuf with rfl | ⟨b, hb⟩
        · left; rintro ⟨k, hk⟩; dsimp only [j] at hk; simp at htot; have := k.isLt; omega
        · right
          have hs_pos : 0 < suf.length := by
            cases suf with | nil => simp at hb | cons _ _ => simp
          refine ⟨⟨p.val + pre.length +
            y.length, by omega⟩, by dsimp only [j]; omega, b, ?_, ?_⟩
          · have hget := congrArg (fun l => l[pre.length + y.length]?) hv
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_drop,
              List.getElem?_append_right (by simp), List.length_append, Nat.sub_self] at hget
            rw [List.head?_eq_getElem?] at hb; rw [hb] at hget
            simpa [Nat.add_assoc] using Option.some.inj hget
          · have hmemR := hRall ⟨p.val + pre.length + y.length, by omega⟩
              (by dsimp only; omega)
            have hget := congrArg (fun l => l[pre.length + y.length]?) hv
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_drop,
              List.getElem?_append_right (by simp), List.length_append, Nat.sub_self] at hget
            rw [List.head?_eq_getElem?] at hb; rw [hb] at hget
            have hwb : w[p.val + pre.length + y.length]'(by omega) = .orig b := by
              simpa [Nat.add_assoc] using Option.some.inj hget
            change isRightU V w[p.val + pre.length + y.length] at hmemR
            rw [hwb] at hmemR; exact hmemR

private theorem foPred_of_validColored {α : Type} (V : VPAlphabet α) (n : ℕ)
    {w : List (UpsilonAlpha α)} (h : w ∈ validColoredLang V n) :
    validColoredFOPred V n w := by
  rcases h with ⟨u, v, rfl, hu_ne, hv_ne, huL, hvR, ⟨a₀, ha₀_mem, ha₀⟩, ⟨b₀, hb₀_mem, hb₀⟩,
    htilde_u, hbar_v⟩
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv_ne
  let p : Fin (u ++ v).length := ⟨u.length, by simp; omega⟩
  obtain ⟨ic, hic, hic_eq⟩ := List.getElem_of_mem ha₀_mem
  obtain ⟨ir, hir, hir_eq⟩ := List.getElem_of_mem hb₀_mem
  have hic_lt : ic < (u ++ v).length := by simp; omega
  have hir_lt : u.length + ir < (u ++ v).length := by simp; omega
  have hic_get : (u ++ v)[ic]'hic_lt = .orig a₀ := by
    rw [List.getElem_append_left hic]; exact hic_eq
  have hir_get : (u ++ v)[u.length + ir]'hir_lt = .orig b₀ := by
    rw [List.getElem_append_right (by omega)]; simpa using hir_eq
  refine ⟨p, ⟨by dsimp only [p]; omega,
      fun k hk => by
        change isLeftU V (u ++ v)[k.val]
        rw [List.getElem_append_left hk]; exact huL _ (List.getElem_mem _),
      fun k hk => by
        change isRightU V (u ++ v)[k.val]
        rw [List.getElem_append_right (by dsimp only [p] at hk; omega)]
        exact hvR _ (List.getElem_mem _)⟩,
    ⟨⟨⟨ic, hic_lt⟩, hic, a₀, hic_get, ha₀⟩,
     ⟨⟨u.length + ir, hir_lt⟩, by dsimp only [p]; omega, b₀, hir_get, hb₀⟩⟩,
    ?_, ?_⟩
  · rintro i j ⟨hij, hjp, hallT, hleft, hright⟩
    have hj_u : j.val < u.length := hjp
    have hij' : i.val ≤ j.val := by omega
    let pre := u.take i.val
    let x := (u.drop i.val).take (j.val - i.val + 1)
    let suf := u.drop (j.val + 1)
    have hu_eq : u = pre ++ x ++ suf := by
      have h1 : pre ++ x = u.take (j.val + 1) := by
        refine List.ext_getElem (by simp [pre, x]; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take] at ht₂
        rw [List.getElem_take]
        by_cases hti : t < i.val
        · rw [List.getElem_append_left (by simp [pre]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [pre]; omega), List.getElem_take,
            List.getElem_drop]
          simp only [pre, List.length_take, min_eq_left (by omega : i.val ≤ u.length)]
          congr 1; omega
      rw [h1]; exact (List.take_append_drop _ _).symm
    have hxT : ∀ z ∈ x, ∃ a, z = .tilde a := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      simp only [x, List.length_take, List.length_drop] at ht
      rw [List.getElem_take, List.getElem_drop]
      have h := hallT ⟨i.val + t, by simp; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      change ∃ a, (u ++ v)[i.val + t] = .tilde a at h
      rwa [List.getElem_append_left (by omega)] at h
    have hpre_ok : pre = [] ∨ ∃ a, pre.getLast? = some (.orig a) := by
      rcases hleft with hi0 | ⟨k, hk, a, hwk, _⟩
      · exact Or.inl (by simp [pre, show i.val = 0 by omega])
      · right; refine ⟨a, ?_⟩
        have hne : pre ≠ [] := List.ne_nil_of_length_pos (by simp [pre]; omega)
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp only [pre, List.length_take, min_eq_left (by omega : i.val ≤ u.length),
          List.getElem_take, Option.some.injEq]
        change (u ++ v)[k.val] = .orig a at hwk
        rw [List.getElem_append_left (by omega)] at hwk
        simpa [show i.val - 1 = k.val by omega] using hwk
    have hsuf_ok : suf = [] ∨ ∃ a, suf.head? = some (.orig a) := by
      rcases hright with hjp' | ⟨k, hk, a, hwk, _⟩
      · exact Or.inl (by simp [suf]; dsimp only [p] at hjp'; omega)
      · right; refine ⟨a, ?_⟩
        have hk_lt : k.val < u.length := by
          by_contra hge
          have hk_eq : k.val = j.val + 1 := by omega
          have hju : j.val + 1 = u.length := by omega
          have hmem : (u ++ v)[k.val] = .orig a := hwk
          rw [List.getElem_append_right (by omega)] at hmem
          have hR := hvR _ (List.getElem_mem (l := v) (n := k.val - u.length)
            (by have := k.isLt; simp at this; omega))
          rw [hmem] at hR; change V.IsRet a at hR
          have hC : V.IsCall a := ‹_›
          change V.kind a = .call at hC; change V.kind a = .ret at hR
          rw [hC] at hR; cases hR
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [suf]; omega),
          List.getElem_drop, Option.some.injEq]
        change (u ++ v)[k.val] = .orig a at hwk
        rw [List.getElem_append_left hk_lt] at hwk
        simpa [show j.val + 1 = k.val by omega] using hwk
    obtain ⟨x', hx'_eq, hx'n, hwm⟩ := htilde_u pre x suf hu_eq hxT hpre_ok hsuf_ok
    refine ⟨by omega, x', hx'n, hwm, ?_⟩
    have hsl : ((u ++ v).drop i.val).take (j.val - i.val + 1) = x := by
      refine List.ext_getElem (by simp [x]; omega) fun t ht₁ ht₂ => ?_
      simp only [x, List.length_take, List.length_drop] at ht₂
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
        List.getElem_append_left (by omega)]
    exact hsl.trans hx'_eq
  · rintro i j ⟨hpi, hij, hallB, hleft, hright⟩
    have hpi' : u.length ≤ i.val := by dsimp only [p] at hpi; omega
    have hij' : i.val ≤ j.val := by omega
    have hi_v : i.val - u.length < v.length := by have := i.isLt; simp at this; omega
    have hj_v : j.val - u.length < v.length := by have := j.isLt; simp at this; omega
    let i' := i.val - u.length
    let j' := j.val - u.length
    let pre := v.take i'
    let y := (v.drop i').take (j' - i' + 1)
    let suf := v.drop (j' + 1)
    have hv_eq : v = pre ++ y ++ suf := by
      have h1 : pre ++ y = v.take (j' + 1) := by
        refine List.ext_getElem (by simp [pre, y, i', j']; omega) fun t ht₁ ht₂ => ?_
        simp only [List.length_take] at ht₂
        rw [List.getElem_take]
        by_cases hti : t < i'
        · rw [List.getElem_append_left (by simp [pre]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [pre]; omega), List.getElem_take,
            List.getElem_drop]
          simp only [pre, List.length_take, min_eq_left (by omega : i' ≤ v.length)]
          congr 1; omega
      rw [h1]; exact (List.take_append_drop _ _).symm
    have hyB : ∀ z ∈ y, ∃ b, z = .bar b := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      simp only [y, List.length_take, List.length_drop] at ht
      rw [List.getElem_take, List.getElem_drop]
      have h := hallB ⟨i.val + t, by simp; omega⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
      change ∃ b, (u ++ v)[i.val + t] = .bar b at h
      rw [List.getElem_append_right (by omega)] at h
      simpa [i', show i.val + t - u.length = i' + t by omega] using h
    have hpre_ok : pre = [] ∨ ∃ b, pre.getLast? = some (.orig b) := by
      rcases hleft with hip | ⟨k, hk, b, hwk, _⟩
      · exact Or.inl (by simp [pre, i', show i.val = u.length by dsimp only [p] at hip; omega])
      · right; refine ⟨b, ?_⟩
        have hk_ge : u.length ≤ k.val := by
          by_contra hlt
          have hlt' : k.val < u.length := Nat.lt_of_not_le hlt
          have hL := huL _ (List.getElem_mem (l := u) (n := k.val) hlt')
          change (u ++ v)[k.val] = .orig b at hwk
          rw [List.getElem_append_left hlt'] at hwk
          rw [hwk] at hL; change V.IsCall b at hL
          have hR : V.IsRet b := ‹_›
          change V.kind b = .call at hL; change V.kind b = .ret at hR
          rw [hL] at hR; cases hR
        have hne : pre ≠ [] := List.ne_nil_of_length_pos (by simp [pre, i']; omega)
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp only [pre, List.length_take, min_eq_left (by omega : i' ≤ v.length),
          List.getElem_take, Option.some.injEq]
        change (u ++ v)[k.val] = .orig b at hwk
        rw [List.getElem_append_right hk_ge] at hwk
        simpa [i', show i.val - u.length - 1 = k.val - u.length by omega] using hwk
    have hsuf_ok : suf = [] ∨ ∃ b, suf.head? = some (.orig b) := by
      rcases hright with hlast | ⟨k, hk, b, hwk, _⟩
      · left
        have hj_last : j.val + 1 = (u ++ v).length := by
          by_contra hne
          exact hlast ⟨⟨j.val + 1, by have := j.isLt; omega⟩, by dsimp only; omega⟩
        simp only [suf, j', List.drop_eq_nil_iff]
        simp only [List.length_append] at hj_last; omega
      · right; refine ⟨b, ?_⟩
        have hk_lt : k.val < u.length + v.length := by
          have := k.isLt; simpa [List.length_append] using this
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [suf, j']; omega),
          List.getElem_drop, Option.some.injEq]
        change (u ++ v)[k.val] = .orig b at hwk
        rw [List.getElem_append_right (by omega)] at hwk
        simpa [j', show j.val - u.length + 1 = k.val - u.length by omega] using hwk
    obtain ⟨y', hy'_eq, hy'n, hwm⟩ := hbar_v pre y suf hv_eq hyB hpre_ok hsuf_ok
    refine ⟨by omega, y', hy'n, hwm, ?_⟩
    have hsl : ((u ++ v).drop i.val).take (j.val - i.val + 1) = y := by
      refine List.ext_getElem (by simp [y, i', j']; omega)
        fun t ht₁ ht₂ => ?_
      simp only [y, List.length_take, List.length_drop] at ht₂
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
        List.getElem_append_right (by omega)]
      congr 1; omega
    exact hsl.trans hy'_eq

private theorem validColoredLang_inAC0 {α : Type} [Finite α] {V : VPAlphabet α}
    (Eυ : AlphabetEncoding (UpsilonAlpha α)) (n : ℕ) :
    InAC0 Eυ (validColoredLang V n) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let validColored := validColoredLang V n
  let isLeftF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| (Finset.univ.toList.filter fun z : UpsilonAlpha α =>
      decide (isLeftU V z)).map fun z => .letter z x
  let isRightF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| (Finset.univ.toList.filter fun z : UpsilonAlpha α =>
      decide (isRightU V z)).map fun z => .letter z x
  let isOrigCallF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| (Finset.univ.toList.filter fun a : α =>
      decide (V.IsCall a)).map fun a => .letter (.orig a) x
  let isOrigRetF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| (Finset.univ.toList.filter fun b : α =>
      decide (V.IsRet b)).map fun b => .letter (.orig b) x
  let isTildeF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| Finset.univ.toList.map fun a : α => .letter (.tilde a) x
  let isBarF {m : ℕ} (x : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| Finset.univ.toList.map fun b : α => .letter (.bar b) x
  let allWmUpTo : List (List α) :=
    let allUpTo : ℕ → List (List α) := Nat.rec [[]] fun _ prev =>
      [] :: prev.flatMap fun w => Finset.univ.toList.map fun a => a :: w
    (allUpTo n).filter fun x => decide (1 ≤ x.length ∧ WellMatched V x)
  let tildeRunWm {m : ℕ} (i j : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| allWmUpTo.map fun x =>
      arbAnd (.numPred (fun f => f 0 + x.length = f 1 + 1) ![i, j])
        (arbListAnd <| (List.finRange x.length).map fun t =>
          .ex (arbAnd
            (.numPred (fun f => f 0 + t.val = f 1) ![i.castSucc, Fin.last m])
            (.letter (.tilde x[t]) (Fin.last m))))
  let barRunWm {m : ℕ} (i j : Fin m) : WordFOFormula (UpsilonAlpha α) m :=
    arbListOr <| allWmUpTo.map fun y =>
      arbAnd (.numPred (fun f => f 0 + y.length = f 1 + 1) ![i, j])
        (arbListAnd <| (List.finRange y.length).map fun t =>
          .ex (arbAnd
            (.numPred (fun f => f 0 + t.val = f 1) ![i.castSucc, Fin.last m])
            (.letter (.bar y[t]) (Fin.last m))))
  let splitOK : WordFOFormula (UpsilonAlpha α) 1 :=
    arbAnd (.numPred (fun f => 1 < f 0) ![0])
      (arbAnd
        (arbAll (.imp (.lt 1 0) (isLeftF 1)))
        (arbAll (.imp (arbNot (.lt 1 0)) (isRightF 1))))
  let hasCallRet : WordFOFormula (UpsilonAlpha α) 1 :=
    arbAnd
      (.ex (arbAnd (.lt 1 0) (isOrigCallF 1)))
      (.ex (arbAnd (arbNot (.lt 1 0)) (isOrigRetF 1)))
  let tildeRunsOK : WordFOFormula (UpsilonAlpha α) 1 :=
    arbAll (arbAll (.imp
      (arbAnd (.numPred (fun f => f 0 ≤ f 1) ![1, 2])
        (arbAnd (.lt 2 0)
          (arbAnd
            (arbAll (.imp (arbAnd (.numPred (fun f => f 0 ≤ f 1) ![1, 3])
              (.numPred (fun f => f 0 ≤ f 1) ![3, 2])) (isTildeF 3)))
            (arbAnd
              (arbOr (.numPred (fun f => f 0 = 1) ![1])
                (.ex (arbAnd (.numPred (fun f => f 0 + 1 =
                  f 1) ![3, 1]) (isOrigCallF 3))))
              (arbOr (.numPred (fun f => f 0 + 1 = f 1) ![2, 0])
                (.ex (arbAnd (.numPred (fun f => f 0 + 1 =
                  f 1) ![2, 3]) (isOrigCallF 3))))))))
      (tildeRunWm 1 2)))
  let barRunsOK : WordFOFormula (UpsilonAlpha α) 1 :=
    arbAll (arbAll (.imp
      (arbAnd (.numPred (fun f => f 0 ≤ f 1) ![0, 1])
        (arbAnd (.numPred (fun f => f 0 ≤ f 1) ![1, 2])
          (arbAnd
            (arbAll (.imp (arbAnd (.numPred (fun f => f 0 ≤ f 1) ![1, 3])
              (.numPred (fun f => f 0 ≤ f 1) ![3, 2])) (isBarF 3)))
            (arbAnd
              (arbOr (.numPred (fun f => f 0 = f 1) ![1, 0])
                (.ex (arbAnd (.numPred (fun f => f 0 + 1 =
                  f 1) ![3, 1]) (isOrigRetF 3))))
              (arbOr (arbNot (.ex (.lt 2 3)))
                (.ex (arbAnd (.numPred (fun f => f 0 + 1 =
                  f 1) ![2, 3]) (isOrigRetF 3))))))))
      (barRunWm 1 2)))
  let φ : WordFOFormula (UpsilonAlpha α) 0 :=
    .ex (arbAnd splitOK
      (arbAnd hasCallRet (arbAnd tildeRunsOK barRunsOK)))
  have hArb_isLeft : ∀ {m : ℕ} (x : Fin m), (isLeftF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_isRight : ∀ {m : ℕ} (x : Fin m), (isRightF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_isOrigCall : ∀ {m : ℕ} (x : Fin m), (isOrigCallF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_isOrigRet : ∀ {m : ℕ} (x : Fin m), (isOrigRetF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_isTilde : ∀ {m : ℕ} (x : Fin m), (isTildeF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_isBar : ∀ {m : ℕ} (x : Fin m), (isBarF x).IsFOArb := fun x =>
    isFOArb_arbListOr fun ψ hψ => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ; trivial
  have hArb_tildeRun : ∀ {m : ℕ} (i j : Fin m), (tildeRunWm i j).IsFOArb := fun i j =>
    isFOArb_arbListOr fun ψ hψ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
      exact isFOArb_arbAnd trivial (isFOArb_arbListAnd fun _ h' => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'; exact isFOArb_arbAnd trivial trivial)
  have hArb_barRun : ∀ {m : ℕ} (i j : Fin m), (barRunWm i j).IsFOArb := fun i j =>
    isFOArb_arbListOr fun ψ hψ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
      exact isFOArb_arbAnd trivial (isFOArb_arbListAnd fun _ h' => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'; exact isFOArb_arbAnd trivial trivial)
  have hφ_arb : φ.IsFOArb :=
    isFOArb_arbAnd
      (isFOArb_arbAnd trivial
        (isFOArb_arbAnd
          (isFOArb_arbAll ⟨trivial, hArb_isLeft 1⟩)
          (isFOArb_arbAll ⟨isFOArb_arbNot trivial, hArb_isRight 1⟩)))
      (isFOArb_arbAnd
        (isFOArb_arbAnd
          (isFOArb_arbAnd trivial (hArb_isOrigCall 1))
          (isFOArb_arbAnd (isFOArb_arbNot trivial) (hArb_isOrigRet 1)))
        (isFOArb_arbAnd
          (isFOArb_arbAll (isFOArb_arbAll
            ⟨isFOArb_arbAnd trivial
              (isFOArb_arbAnd trivial
                (isFOArb_arbAnd
                  (isFOArb_arbAll ⟨isFOArb_arbAnd trivial trivial, hArb_isTilde 3⟩)
                  (isFOArb_arbAnd
                    (isFOArb_arbOr trivial (isFOArb_arbAnd trivial (hArb_isOrigCall 3)))
                    (isFOArb_arbOr trivial (isFOArb_arbAnd trivial (hArb_isOrigCall 3)))))),
             hArb_tildeRun 1 2⟩))
          (isFOArb_arbAll (isFOArb_arbAll
            ⟨isFOArb_arbAnd trivial
              (isFOArb_arbAnd trivial
                (isFOArb_arbAnd
                  (isFOArb_arbAll ⟨isFOArb_arbAnd trivial trivial, hArb_isBar 3⟩)
                  (isFOArb_arbAnd
                    (isFOArb_arbOr trivial (isFOArb_arbAnd trivial (hArb_isOrigRet 3)))
                    (isFOArb_arbOr (isFOArb_arbNot trivial)
                      (isFOArb_arbAnd trivial (hArb_isOrigRet 3)))))),
             hArb_barRun 1 2⟩))))
  have hmem_allWm : ∀ x : List α, x ∈ allWmUpTo ↔
    1 ≤ x.length ∧ x.length ≤ n ∧ WellMatched V x := by
    intro x
    have hall : ∀ (k : ℕ) (u : List α),
        u ∈ (Nat.rec (motive := fun _ => List (List α)) [[]] (fun _ prev =>
          [] :: prev.flatMap fun w => Finset.univ.toList.map fun a => a :: w) k) ↔
            u.length ≤ k := by
      intro k
      induction k with
      | zero => intro u; simp
      | succ k ih =>
        intro u; change u ∈ [] :: _ ↔ _
        simp only [List.mem_cons, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        cases u with
        | nil => simp
        | cons a r =>
          simp only [reduceCtorEq, false_or, List.cons.injEq, List.length_cons]
          exact ⟨fun ⟨w, hw, _, h⟩ => by
              have := (ih w).mp hw; cases h.2; omega,
            fun h => ⟨r, (ih r).mpr (by omega), a, rfl, rfl⟩⟩
    simp only [allWmUpTo, List.mem_filter, hall, decide_eq_true_eq]; tauto
  have hlang : φ.language = validColored := by
    ext w
    have hL_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isLeftF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔ isLeftU V w[v x] := by
      intro m x v
      simp only [isLeftF, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩; change w[v x] = z at heq; rwa [heq]
      · intro h; exact ⟨.letter w[v x] x, ⟨w[v x], h, rfl⟩, by change w[v x] = w[v x]; rfl⟩
    have hR_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isRightF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔ isRightU V w[v x] := by
      intro m x v
      simp only [isRightF, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩; change w[v x] = z at heq; rwa [heq]
      · intro h; exact ⟨.letter w[v x] x, ⟨w[v x], h, rfl⟩, by change w[v x] = w[v x]; rfl⟩
    have hOC_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isOrigCallF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ a, w[v x] = .orig a ∧ V.IsCall a := by
      intro m x v
      simp only [isOrigCallF, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ => ⟨a, heq, ha⟩,
        fun ⟨a, heq, ha⟩ => ⟨.letter (.orig a) x, ⟨a, ha, rfl⟩, heq⟩⟩
    have hOR_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isOrigRetF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ b, w[v x] = .orig b ∧ V.IsRet b := by
      intro m x v
      simp only [isOrigRetF, realize_arbListOr, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, heq⟩ => ⟨b, heq, hb⟩,
        fun ⟨b, heq, hb⟩ => ⟨.letter (.orig b) x, ⟨b, hb, rfl⟩, heq⟩⟩
    have hT_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isTildeF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ a, w[v x] = .tilde a := by
      intro m x v
      simp only [isTildeF, realize_arbListOr, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨a, rfl⟩, heq⟩ => ⟨a, heq⟩,
        fun ⟨a, heq⟩ => ⟨.letter (.tilde a) x, ⟨a, rfl⟩, heq⟩⟩
    have hB_r : ∀ {m : ℕ} (x : Fin m) (v : Fin m → Fin w.length),
        (isBarF x).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          ∃ b, w[v x] = .bar b := by
      intro m x v
      simp only [isBarF, realize_arbListOr, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨b, rfl⟩, heq⟩ => ⟨b, heq⟩,
        fun ⟨b, heq⟩ => ⟨.letter (.bar b) x, ⟨b, rfl⟩, heq⟩⟩
    have hTR_r : ∀ {m : ℕ} (i j : Fin m) (v : Fin m → Fin w.length),
        (tildeRunWm i j).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          (v i).val ≤ (v j).val ∧ ∃ x' : List α, x'.length ≤ n ∧ WellMatched V x' ∧
            (w.drop (v i).val).take ((v j).val - (v i).val + 1) = tildeWord x' := by
      intro m i j v
      simp only [tildeRunWm, realize_arbListOr, List.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hbody⟩
        simp only [realize_arbAnd, realize_arbListAnd, List.mem_map, List.mem_finRange,
          true_and,
              WordFOFormula.realize_numPred,
                  Matrix.cons_val_zero, Matrix.cons_val_one] at hbody
        obtain ⟨hlen, hch⟩ := hbody
        obtain ⟨hx1, hxn, hwm⟩ := (hmem_allWm x).mp hx
        refine ⟨by omega, x, hxn, hwm,
          List.ext_getElem (by simp [tildeWord_eq_map]; have := (v j).isLt; omega)
            fun t ht₁ ht₂ => ?_⟩
        simp only [tildeWord_eq_map, List.length_map] at ht₂
        simp only [List.getElem_take, List.getElem_drop, tildeWord_eq_map, List.getElem_map]
        have hstep := hch _ ⟨⟨t, ht₂⟩, rfl⟩
        simp only [WordFOFormula.realize_letter,
            WordFOFormula.realize_numPred,
              WordFOFormula.realize_ex, realize_arbAnd, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc] at hstep
        obtain ⟨z, hz1, hz2⟩ := hstep
        have hzeq : z = ⟨(v i).val + t, by have := (v j).isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hzeq] at hz2; exact hz2
      · rintro ⟨hle, x, hxn, hwm, heq⟩
        have hxlen : x.length = (v j).val - (v i).val + 1 := by
          have := congrArg List.length heq
          simp only [List.length_take, List.length_drop, tildeWord_eq_map, List.length_map] at this
          have := (v j).isLt; omega
        refine ⟨_, ⟨x, (hmem_allWm x).mpr ⟨by omega, hxn, hwm⟩, rfl⟩, ?_⟩
        rw [realize_arbAnd, realize_arbListAnd]
        refine ⟨by change (v i).val + 1 + x.length = (v j).val + 1 + 1; omega, fun _ hmem => ?_⟩
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmem
        simp only [WordFOFormula.realize_letter,
            WordFOFormula.realize_numPred,
              WordFOFormula.realize_ex, realize_arbAnd, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc]
        refine ⟨⟨(v i).val + t.val, by have := (v j).isLt; omega⟩, by dsimp only; omega, ?_⟩
        have hget := congrArg (fun l => l[t.val]?) heq
        rw [tildeWord_eq_map] at hget
        rw [List.getElem?_eq_getElem (by simp; have := (v j).isLt; omega),
          List.getElem_take, List.getElem_drop,
          List.getElem?_eq_getElem (by simp [t.isLt]), List.getElem_map] at hget
        exact Option.some.inj hget
    have hBR_r : ∀ {m : ℕ} (i j : Fin m) (v : Fin m → Fin w.length),
        (barRunWm i j).Realize (fun k => w[k]) (fun _ _ => False) v ↔
          (v i).val ≤ (v j).val ∧ ∃ y' : List α, y'.length ≤ n ∧ WellMatched V y' ∧
            (w.drop (v i).val).take ((v j).val - (v i).val + 1) = barWord y' := by
      intro m i j v
      simp only [barRunWm, realize_arbListOr, List.mem_map]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hbody⟩
        simp only [realize_arbAnd, realize_arbListAnd, List.mem_map, List.mem_finRange,
          true_and,
              WordFOFormula.realize_numPred,
                  Matrix.cons_val_zero, Matrix.cons_val_one] at hbody
        obtain ⟨hlen, hch⟩ := hbody
        obtain ⟨hy1, hyn, hwm⟩ := (hmem_allWm y).mp hy
        refine ⟨by omega, y, hyn, hwm,
          List.ext_getElem (by simp [barWord_eq_map]; have := (v j).isLt; omega)
            fun t ht₁ ht₂ => ?_⟩
        simp only [barWord_eq_map, List.length_map] at ht₂
        simp only [List.getElem_take, List.getElem_drop, barWord_eq_map, List.getElem_map]
        have hstep := hch _ ⟨⟨t, ht₂⟩, rfl⟩
        simp only [WordFOFormula.realize_letter,
            WordFOFormula.realize_numPred,
              WordFOFormula.realize_ex, realize_arbAnd, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc] at hstep
        obtain ⟨z, hz1, hz2⟩ := hstep
        have hzeq : z = ⟨(v i).val + t, by have := (v j).isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hzeq] at hz2; exact hz2
      · rintro ⟨hle, y, hyn, hwm, heq⟩
        have hylen : y.length = (v j).val - (v i).val + 1 := by
          have := congrArg List.length heq
          simp only [List.length_take, List.length_drop, barWord_eq_map, List.length_map] at this
          have := (v j).isLt; omega
        refine ⟨_, ⟨y, (hmem_allWm y).mpr ⟨by omega, hyn, hwm⟩, rfl⟩, ?_⟩
        rw [realize_arbAnd, realize_arbListAnd]
        refine ⟨by change (v i).val + 1 + y.length = (v j).val + 1 + 1; omega, fun _ hmem => ?_⟩
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hmem
        simp only [WordFOFormula.realize_letter,
            WordFOFormula.realize_numPred,
              WordFOFormula.realize_ex, realize_arbAnd, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc]
        refine ⟨⟨(v i).val + t.val, by have := (v j).isLt; omega⟩, by dsimp only; omega, ?_⟩
        have hget := congrArg (fun l => l[t.val]?) heq
        rw [barWord_eq_map] at hget
        rw [List.getElem?_eq_getElem (by simp; have := (v j).isLt; omega),
          List.getElem_take, List.getElem_drop,
          List.getElem?_eq_getElem (by simp [t.isLt]), List.getElem_map] at hget
        exact Option.some.inj hget
    have hs1 : ∀ (p : Fin w.length), Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 p 0 = p :=
      fun _ => rfl
    have hs2_0 : ∀ (p q : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 p) q 0 = p := fun _ _ => rfl
    have hs2_1 : ∀ (p q : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 p) q 1 = q := fun _ _ => rfl
    have hs3_0 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 0 = p :=
      fun _ _ _ => rfl
    have hs3_1 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 1 = q :=
      fun _ _ _ => rfl
    have hs3_2 : ∀ (p q r : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc (Fin.snoc Fin.elim0 p) q) r 2 = r :=
      fun _ _ _ => rfl
    have hs4_1 : ∀ (p q r s : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length)
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) q) r) s 1 = q :=
      fun _ _ _ _ => rfl
    have hs4_2 : ∀ (p q r s : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length)
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) q) r) s 2 = r :=
      fun _ _ _ _ => rfl
    have hs4_3 : ∀ (p q r s : Fin w.length),
        Fin.snoc (α := fun _ => Fin w.length)
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) q) r) s 3 = s :=
      fun _ _ _ _ => rfl
    change φ.Realize (fun k => w[k]) (fun _ _ => False) Fin.elim0 ↔ w ∈ validColored
    simp only [φ, splitOK, hasCallRet, tildeRunsOK, barRunsOK,
      WordFOFormula.realize_lt,
        WordFOFormula.realize_numPred,
          WordFOFormula.realize_imp, WordFOFormula.realize_ex,
      realize_arbAnd, realize_arbOr, realize_arbAll,
      realize_arbNot, hL_r, hR_r, hOC_r, hOR_r, hT_r, hB_r, hTR_r, hBR_r,
      Matrix.cons_val_zero, Matrix.cons_val_one, hs1, hs2_0, hs2_1, hs3_0, hs3_1, hs3_2,
      hs4_1, hs4_2, hs4_3]
    exact ⟨validColored_of_foPred V n, foPred_of_validColored V n⟩
  change InAC0 Eυ validColored
  rw [← hlang]; exact WordFOFormula.inAC0_of_isFOArb Eυ φ hφ_arb

/-- **Lemma `L uncolor`** (`longversion.tex:5950`): if all positive-height stabilizer contexts of
`e` have hills bounded by `n`, then $N_e \le_{\mathrm{cd}} M_e$. -/
theorem langNe_cdReduces_langMe {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (Eυ : AlphabetEncoding (UpsilonAlpha α)) (Eopt : AlphabetEncoding (Option α))
    {e : (syntacticExtAlgebra V L).O} {n : ℕ}
    (hn : ∀ c : Context V, c ∈ stabCtx (syntacticHom V L) e → 0 < c.delta →
      (stairFactor c).hillsBoundedBy n) :
    CDReduces Eυ Eopt (langNe V L e) (langMe V L e) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let validColored : Language (UpsilonAlpha α) := validColoredLang V n
  have hvalid_AC0 : InAC0 Eυ validColored := validColoredLang_inAC0 Eυ n
  -- Decomposition: `langNe V L e = { [] } ⊔ (validColored ⊓ uncolorSplitLang)`
  let uncolorSplit : Language (UpsilonAlpha α) :=
    { w | ∃ u v : List (UpsilonAlpha α),
        w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
        (∀ x ∈ u, isLeftU V x) ∧ (∀ y ∈ v, isRightU V y) ∧
        u.map uncolorLeftLetter ++ [none] ++ v.map uncolorRightLetter ∈ langMe V L e }
  have hnil_AC0 : InAC0 Eυ ({ [] } : Language (UpsilonAlpha α)) := by
    let φ0 : WordFOFormula (UpsilonAlpha α) 0 := arbNot (.ex arbTop)
    have hlang : φ0.language = ({ [] } : Language (UpsilonAlpha α)) := by
      ext w
      change φ0.Realize (fun k => w[k]) (fun _ _ => False) Fin.elim0 ↔ w = []
      simp only [φ0, realize_arbNot, WordFOFormula.realize_ex, not_exists,
        List.eq_nil_iff_length_eq_zero]
      exact ⟨fun h => by by_contra hne; exact h ⟨0, Nat.pos_of_ne_zero hne⟩ realize_arbTop,
        fun h i => (h ▸ i).elim0⟩
    rw [← hlang]
    exact WordFOFormula.inAC0_of_isFOArb Eυ φ0
      (isFOArb_arbNot isFOArb_arbTop)
  have hNe_eq : langNe V L e =
      ({ [] } : Language (UpsilonAlpha α)) ⊔ (validColored ⊓ uncolorSplit) := by
    ext w
    change w ∈ langNe V L e ↔ w = [] ∨ w ∈ validColored ∧ w ∈ uncolorSplit
    constructor
    · rintro (rfl | ⟨c, hd, hstab, rfl⟩)
      · exact Or.inl rfl
      · right
        have hbd := hn c hstab hd
        have hchars := colorContext_chars c
        have hlen := colorContext_lengths c
        have hpos := c.lengths_pos_of_delta_pos hd
        have hunc := colorContext_uncolor c
        refine ⟨?_, (colorContext c).left, (colorContext c).right, rfl,
          List.ne_nil_of_length_pos (by omega), List.ne_nil_of_length_pos (by omega),
          fun x hx => by
            rcases hchars.1 x hx with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
            · exact trivial
            · exact ha,
          fun y hy => by
            rcases hchars.2 y hy with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
            · exact trivial
            · exact hb,
          ⟨c, by rw [hunc.1, hunc.2], hd, hstab⟩⟩
        -- Prove `daggerWord c ∈ validColored` by induction on `stairFactor c`
        have hvalid_st : ∀ (s : StairFactorization V), s.hillsBoundedBy n →
            (∀ p x q, (colorStair s).left = p ++ x ++ q → (∀ z ∈ x, ∃ a, z = .tilde a) →
              (p = [] ∨ ∃ a, p.getLast? = some (.orig a)) →
              (q = [] ∨ ∃ a, q.head? = some (.orig a)) →
              ∃ x' : List α, x = tildeWord x' ∧ x'.length ≤ n ∧ WellMatched V x') ∧
            (∀ p y q, (colorStair s).right = p ++ y ++ q → (∀ z ∈ y, ∃ b, z = .bar b) →
              (p = [] ∨ ∃ b, p.getLast? = some (.orig b)) →
              (q = [] ∨ ∃ b, q.head? = some (.orig b)) →
              ∃ y' : List α, y = barWord y' ∧ y'.length ≤ n ∧ WellMatched V y') := by
          intro s
          induction s with
          | base x₀ y₀ =>
            intro hbd₀
            refine ⟨fun p x q heq _ hpre hsuf => ?_, fun p y q heq _ hpre hsuf => ?_⟩
            · have hp0 : p = [] := by
                rcases hpre with rfl | ⟨a, ha⟩
                · rfl
                · exfalso
                  have hmem : .orig a ∈ tildeWord x₀.val := by
                    change _ ∈ (colorStair (.base x₀ y₀)).left
                    rw [heq]; simp [List.mem_of_getLast? ha]
                  simp [tildeWord_eq_map] at hmem
              have hq0 : q = [] := by
                rcases hsuf with rfl | ⟨a, ha⟩
                · rfl
                · exfalso
                  have hmem : .orig a ∈ tildeWord x₀.val := by
                    change _ ∈ (colorStair (.base x₀ y₀)).left
                    rw [heq]; simp [List.mem_of_head? ha]
                  simp [tildeWord_eq_map] at hmem
              subst hp0; subst hq0
              exact ⟨x₀.val, by simpa using heq.symm, hbd₀.1, x₀.prop⟩
            · have hp0 : p = [] := by
                rcases hpre with rfl | ⟨b, hb⟩
                · rfl
                · exfalso
                  have hmem : .orig b ∈ barWord y₀.val := by
                    change _ ∈ (colorStair (.base x₀ y₀)).right
                    rw [heq]; simp [List.mem_of_getLast? hb]
                  simp [barWord_eq_map] at hmem
              have hq0 : q = [] := by
                rcases hsuf with rfl | ⟨b, hb⟩
                · rfl
                · exfalso
                  have hmem : .orig b ∈ barWord y₀.val := by
                    change _ ∈ (colorStair (.base x₀ y₀)).right
                    rw [heq]; simp [List.mem_of_head? hb]
                  simp [barWord_eq_map] at hmem
              subst hp0; subst hq0
              exact ⟨y₀.val, by simpa using heq.symm, hbd₀.2, y₀.prop⟩
          | step x₀ y₀ a₀ b₀ ha₀ hb₀ rest ih =>
            intro hbd₀
            have ih' := ih hbd₀.2.2
            constructor
            · intro p x q heq hx hpre hsuf
              have heq' : tildeWord x₀.val ++ [.orig a₀] ++ (colorStair rest).left =
                  p ++ x ++ q := by
                simpa [List.append_assoc] using heq
              by_cases hp0 : p = []
              · subst hp0
                have hx_eq : x = tildeWord x₀.val := by
                  rcases hsuf with rfl | ⟨a', ha'⟩
                  · exfalso
                    have hmem : .orig a₀ ∈ x := by
                      have : .orig a₀ ∈ tildeWord x₀.val ++ [.orig a₀] ++ (colorStair rest).left :=
                        by simp
                      rw [heq'] at this; simpa using this
                    obtain ⟨_, h⟩ := hx _ hmem; cases h
                  · cases q with
                    | nil => simp at ha'
                    | cons a'' q' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha'
                      subst ha'
                      have h1 : tildeWord x₀.val ++ [.orig a₀] ++ (colorStair rest).left =
                          x ++ (.orig a' :: q') := by simpa using heq'
                      have hlen_x : x.length = (tildeWord x₀.val).length := by
                        by_contra hne
                        rcases lt_or_gt_of_ne hne with hlt | hgt
                        · have hg := congrArg (fun l => l[x.length]?) h1
                          rw [List.append_assoc, List.getElem?_append_left hlt,
                            List.getElem?_eq_getElem hlt, List.getElem?_append_right le_rfl,
                            Nat.sub_self, List.getElem?_cons_zero] at hg
                          have hmem : UpsilonAlpha.orig a' ∈ tildeWord x₀.val := by
                            rw [← Option.some.inj hg]; exact List.getElem_mem hlt
                          simp [tildeWord_eq_map] at hmem
                        · have hg := congrArg (fun l => l[(tildeWord x₀.val).length]?) h1
                          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
                            List.singleton_append, List.getElem?_cons_zero,
                            List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt] at hg
                          obtain ⟨_, h⟩ := hx _ (Option.some.inj hg ▸ List.getElem_mem hgt)
                          cases h
                      rw [List.append_assoc] at h1
                      exact (List.append_inj h1 hlen_x.symm).1.symm
                exact ⟨x₀.val, hx_eq, hbd₀.1, x₀.prop⟩
              · have hp_ge : (tildeWord x₀.val).length < p.length := by
                  by_contra hle
                  rcases hpre with rfl | ⟨a', ha'⟩
                  · exact hp0 rfl
                  · have hget := congrArg (fun l => l[p.length - 1]?) heq'
                    have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp0
                    rw [List.append_assoc, List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem (by omega), List.append_assoc,
                      List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem (by omega)] at hget
                    have hlast := List.getLast?_eq_some_getLast hp0
                    rw [ha'] at hlast; injection hlast with hlast'
                    rw [List.getLast_eq_getElem] at hlast'; rw [← hlast'] at hget
                    have hmem : UpsilonAlpha.orig a' ∈ tildeWord x₀.val := by
                      rw [← Option.some.inj hget]; exact List.getElem_mem _
                    simp [tildeWord_eq_map] at hmem
                have hdrop := congrArg (List.drop ((tildeWord x₀.val).length + 1)) heq'
                have h1 : (tildeWord x₀.val ++ [UpsilonAlpha.orig a₀] ++
                    (colorStair rest).left).drop ((tildeWord x₀.val).length + 1) =
                    (colorStair rest).left := by
                  have hlen : (tildeWord x₀.val ++ [UpsilonAlpha.orig a₀]).length =
                      (tildeWord x₀.val).length + 1 := by simp
                  rw [← hlen, List.drop_left]
                rw [h1, List.append_assoc, List.drop_append_of_le_length (by omega),
                  ← List.append_assoc] at hdrop
                refine ih'.1 (p.drop ((tildeWord x₀.val).length + 1)) x q hdrop hx ?_ hsuf
                by_cases he : p.length = (tildeWord x₀.val).length + 1
                · exact Or.inl (by simp [he])
                · right
                  rcases hpre with rfl | ⟨a', ha'⟩
                  · exact absurd rfl hp0
                  · refine ⟨a', ?_⟩
                    have hne : p.drop ((tildeWord x₀.val).length + 1) ≠ [] :=
                      List.ne_nil_of_length_pos (by simp; omega)
                    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem,
                      List.getElem_drop]
                    have hlast := List.getLast?_eq_some_getLast hp0
                    rw [ha'] at hlast; injection hlast with hlast'
                    rw [List.getLast_eq_getElem] at hlast'
                    have hidx_eq : (tildeWord x₀.val).length + 1 +
                        ((p.drop ((tildeWord x₀.val).length + 1)).length - 1) = p.length - 1 := by
                      simp; omega
                    simp only [hidx_eq]
                    exact congrArg some hlast'.symm
            · intro p y q heq hy hpre hsuf
              have heq' : (colorStair rest).right ++ [.orig b₀] ++ barWord y₀.val =
                  p ++ y ++ q := by
                simpa [List.append_assoc] using heq
              by_cases hq0 : q = []
              · subst hq0
                have hy_eq : y = barWord y₀.val := by
                  rcases hpre with rfl | ⟨b', hb'⟩
                  · exfalso
                    have hmem : .orig b₀ ∈ y := by
                      have : .orig b₀ ∈ (colorStair rest).right ++ [.orig b₀] ++ barWord y₀.val :=
                        by simp
                      rw [heq'] at this; simpa using this
                    obtain ⟨_, h⟩ := hy _ hmem; cases h
                  · have hp_ne : p ≠ [] := by cases p with | nil => simp at hb' | cons _ _ => simp
                    have hp_eq : p = p.dropLast ++ [.orig b'] := by
                      have hlast := List.getLast?_eq_some_getLast hp_ne
                      rw [hb'] at hlast; injection hlast with hlast'
                      conv_lhs => rw [← List.dropLast_append_getLast hp_ne, ← hlast']
                    have h1 : (colorStair rest).right ++ [.orig b₀] ++ barWord y₀.val =
                        p.dropLast ++ [.orig b'] ++ y := by
                      have h0 : (colorStair rest).right ++ [.orig b₀] ++ barWord y₀.val = p ++ y :=
                        by simpa using heq'
                      conv_rhs at h0 => rw [hp_eq]
                      exact h0
                    have hrev := congrArg List.reverse h1
                    simp only [List.reverse_append, List.reverse_singleton,
                      List.append_assoc] at hrev
                    have hlen_y : y.length = (barWord y₀.val).length := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have hg := congrArg (fun l => l[y.length]?) hrev
                        have hly : y.reverse.length = y.length := List.length_reverse
                        rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hlt),
                          List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hlt),
                          List.getElem?_append_right (by simp), hly, Nat.sub_self,
                          List.singleton_append, List.getElem?_cons_zero] at hg
                        have hmem : UpsilonAlpha.orig b' ∈ (barWord y₀.val).reverse := by
                          rw [← Option.some.inj hg]; exact List.getElem_mem _
                        rw [List.mem_reverse] at hmem; simp [barWord_eq_map] at hmem
                      · have hg := congrArg (fun l => l[(barWord y₀.val).length]?) hrev
                        have hlb : (barWord y₀.val).reverse.length = (barWord y₀.val).length :=
                          List.length_reverse
                        rw [List.getElem?_append_right (by simp), hlb, Nat.sub_self,
                          List.singleton_append, List.getElem?_cons_zero,
                          List.getElem?_append_left (by rw [List.length_reverse]; exact hgt),
                          List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hgt)] at hg
                        have hmem : UpsilonAlpha.orig b₀ ∈ y.reverse := by
                          rw [Option.some.inj hg]; exact List.getElem_mem _
                        rw [List.mem_reverse] at hmem
                        obtain ⟨_, h⟩ := hy _ hmem; cases h
                    have hyrev := (List.append_inj hrev (by simp [hlen_y])).1
                    exact List.reverse_injective hyrev.symm
                exact ⟨y₀.val, hy_eq, hbd₀.2.1, y₀.prop⟩
              · have hq_gt : (barWord y₀.val).length < q.length := by
                  by_contra hle
                  rcases hsuf with rfl | ⟨b', hb'⟩
                  · exact hq0 rfl
                  · have hrev := congrArg List.reverse heq'
                    simp only [List.reverse_append, List.reverse_singleton,
                      List.append_assoc] at hrev
                    have hget := congrArg (fun l => l[q.length - 1]?) hrev
                    have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq0
                    rw [List.getElem?_append_left (by simp; omega),
                      List.getElem?_eq_getElem (by simp; omega),
                      List.getElem?_append_left (by simp; omega),
                      List.getElem?_eq_getElem (by simp; omega)] at hget
                    have hq_rev : q.reverse[q.length - 1]'(by simp; omega) = q[0]'hq_pos := by
                      rw [List.getElem_reverse]; congr 1; omega
                    rw [hq_rev] at hget
                    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq_pos] at hb'
                    injection hb' with hb''
                    rw [hb''] at hget
                    have hmem : UpsilonAlpha.orig b' ∈ (barWord y₀.val).reverse := by
                      rw [← Option.some.inj hget]; exact List.getElem_mem _
                    rw [List.mem_reverse] at hmem; simp [barWord_eq_map] at hmem
                have htot := congrArg List.length heq'
                simp only [List.length_append, List.length_singleton] at htot
                have hsplit_r : (colorStair rest).right =
                    p ++ y ++ q.take ((colorStair rest).right.length - (p.length + y.length)) := by
                  have h2 := congrArg (List.take (colorStair rest).right.length) heq'
                  rw [List.append_assoc, List.take_left,
                    List.take_append, List.take_of_length_le (by simp; omega)] at h2
                  simpa [List.length_append] using h2
                refine ih'.2 p y _ hsplit_r hy hpre ?_
                by_cases he : p.length + y.length = (colorStair rest).right.length
                · exact Or.inl (by simp [he])
                · right
                  rcases hsuf with rfl | ⟨b', hb'⟩
                  · exact absurd rfl hq0
                  · refine ⟨b', ?_⟩
                    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
                      List.getElem_take]
                    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
                      (List.length_pos_of_ne_nil hq0)] at hb'
                    exact hb'
        have hvst := hvalid_st (stairFactor c) hbd
        have hexC : ∃ a, .orig a ∈ (colorContext c).left ∧ V.IsCall a := by
          cases hs : stairFactor c with
          | base x₀ y₀ =>
            have : c.delta = 0 := by
              rw [← stairFactor_toContext c, hs, StairFactorization.delta_toContext]; rfl
            omega
          | step x₀ y₀ a₀ b₀ ha₀ hb₀ rest =>
            refine ⟨a₀, ?_, ha₀⟩
            change _ ∈ (colorStair (stairFactor c)).left
            rw [hs]; simp
        have hexR : ∃ b, .orig b ∈ (colorContext c).right ∧ V.IsRet b := by
          cases hs : stairFactor c with
          | base x₀ y₀ =>
            have : c.delta = 0 := by
              rw [← stairFactor_toContext c, hs, StairFactorization.delta_toContext]; rfl
            omega
          | step x₀ y₀ a₀ b₀ ha₀ hb₀ rest =>
            refine ⟨b₀, ?_, hb₀⟩
            change _ ∈ (colorStair (stairFactor c)).right
            rw [hs]; simp
        exact ⟨(colorContext c).left, (colorContext c).right, rfl,
          List.ne_nil_of_length_pos (by omega), List.ne_nil_of_length_pos (by omega),
          fun x hx => by
            rcases hchars.1 x hx with ⟨a, rfl⟩ | ⟨a, rfl, ha⟩
            · exact trivial
            · exact ha,
          fun y hy => by
            rcases hchars.2 y hy with ⟨b, rfl⟩ | ⟨b, rfl, hb⟩
            · exact trivial
            · exact hb,
          hexC, hexR, hvst.1, hvst.2⟩
    · rintro (rfl | ⟨⟨u, v, rfl, hu_ne, hv_ne, huL, hvR, _, _, htilde_u, hbar_v⟩,
        u', v', huv_eq, _, _, hu'L, hv'R, ⟨c, hc_eq, hd, hstab⟩⟩)
      · exact Or.inl rfl
      · right
        -- Since `isLeftU` and `isRightU` are disjoint, `u = u'` and `v = v'`.
        have hlen_u : u.length = u'.length := by
          by_contra hne
          wlog hlt : u.length < u'.length generalizing u v u' v'
          · have hgt : u'.length < u.length := by omega
            have hget := congrArg (fun l => l[u'.length]?) huv_eq
            rw [List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt,
              List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_eq_getElem (by
                have hlen_uv := congrArg List.length huv_eq; simp at hlen_uv; omega)]
              at hget
            injection hget with hEq
            have hv'_pos : 0 < v'.length := by
              have hlen_uv := congrArg List.length huv_eq; simp at hlen_uv; omega
            have h1 := huL _ (List.getElem_mem (l := u) (n := u'.length) hgt)
            have h2 := hv'R _ (List.getElem_mem (l := v') (n := 0) hv'_pos)
            rw [← hEq] at h2
            cases h_elem : u[u'.length]'hgt with
            | orig a =>
              rw [h_elem] at h1 h2; change V.kind a = .call at h1; change V.kind a = .ret at h2
              rw [h1] at h2; cases h2
            | tilde _ => rw [h_elem] at h2; cases h2
            | bar _ => rw [h_elem] at h1; cases h1
            | hash => rw [h_elem] at h1; cases h1
          have hget := congrArg (fun l => l[u.length]?) huv_eq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_eq_getElem (List.length_pos_of_ne_nil hv_ne),
            List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
          injection hget with hEq
          have h1 := hvR _ (List.getElem_mem (l := v) (n := 0) (List.length_pos_of_ne_nil hv_ne))
          have h2 := hu'L _ (List.getElem_mem (l := u') (n := u.length) hlt)
          rw [← hEq] at h2
          cases h_elem : v[0]'(List.length_pos_of_ne_nil hv_ne) with
          | orig a =>
            rw [h_elem] at h1 h2; change V.kind a = .ret at h1; change V.kind a = .call at h2
            rw [h1] at h2; cases h2
          | tilde _ => rw [h_elem] at h1; cases h1
          | bar _ => rw [h_elem] at h2; cases h2
          | hash => rw [h_elem] at h1; cases h1
        have ⟨hu_eq, hv_eq⟩ := List.append_inj huv_eq hlen_u
        subst hu_eq; subst hv_eq
        -- Split `hc_eq` into `u.map uncolorLeftLetter = c.left.map some` and `v.map ... =
        -- c.right.map some`
        have huncolor_left : ∀ x ∈ u, ∃ a, uncolorLeftLetter x = some a := fun x hx => by
          cases x with
          | orig a => exact ⟨a, rfl⟩
          | tilde a => exact ⟨a, rfl⟩
          | bar _ => cases huL _ hx
          | hash => cases huL _ hx
        have hlen_cl : u.length = c.left.length := by
          by_contra hne
          wlog hlt : u.length < c.left.length generalizing u v c
          · have hgt : c.left.length < u.length := by omega
            have hget := congrArg (fun l => l[c.left.length]?) hc_eq
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt, List.append_assoc,
              List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
              List.singleton_append, List.getElem?_cons_zero] at hget
            obtain ⟨a, ha⟩ := huncolor_left _ (List.getElem_mem (l := u) (n := c.left.length) hgt)
            simp [ha] at hget
          have hget := congrArg (fun l => l[u.length]?) hc_eq
          rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, List.append_assoc,
            List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt] at hget
          cases hget
        rw [List.append_assoc, List.append_assoc] at hc_eq
        have ⟨hL_map, hR_cons⟩ := List.append_inj hc_eq (by simp [hlen_cl])
        have hR_map : v.map uncolorRightLetter = c.right.map some := (List.cons.inj hR_cons).2
        -- Now prove `u = (colorContext c).left` and `v = (colorContext c).right` by strong
        -- induction splitting off maximal tilde/bar hills and matching calls/returns!
        have hfactor_left : ∀ (l : List (UpsilonAlpha α)),
            (∀ x ∈ l, isLeftU V x) →
            (∀ p x q, l = p ++ x ++ q → (∀ z ∈ x, ∃ a, z = .tilde a) →
              (p = [] ∨ ∃ a, p.getLast? = some (.orig a)) →
              (q = [] ∨ ∃ a, q.head? = some (.orig a)) →
              ∃ x' : List α, x = tildeWord x' ∧ x'.length ≤ n ∧ WellMatched V x') →
            ∀ (wL : List α), l.map uncolorLeftLetter = wL.map some →
              ∃ parts : List (WellMatchedWord V × { a : α // V.IsCall a }),
              ∃ lastH : WellMatchedWord V,
                l = (parts.flatMap fun p => tildeWord p.1.val ++ [.orig p.2.1]) ++
                      tildeWord lastH.val ∧
                wL = (parts.flatMap fun p => p.1.val ++ [p.2.1]) ++ lastH.val := by
          intro l
          induction hk : l.length using Nat.strong_induction_on generalizing l with
          | ind k ih =>
            intro hl hrun wL hmap
            by_cases hex : ∃ a, .orig a ∈ l
            · -- Find the FIRST `.orig a` in `l`
              have hex_i : ∃ i : ℕ, ∃ hi : i < l.length, ∃ a, l[i]'hi = .orig a := by
                obtain ⟨a, ha⟩ := hex
                obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ha; exact ⟨i, hi, a, heq⟩
              let i := Nat.find hex_i
              obtain ⟨hi, a, hli⟩ := Nat.find_spec hex_i
              have hi' : i < l.length := hi
              have hmin : ∀ j (hj : j < i), ∀ a', l[j]'(Nat.lt_trans hj hi') ≠ .orig a' :=
                fun j hj a' heq => Nat.find_min hex_i hj ⟨Nat.lt_trans hj hi', a', heq⟩
              have ha_call : V.IsCall a := by
                have := hl _ (List.getElem_mem hi); rwa [hli] at this
              have hpre_tilde : ∀ z ∈ l.take i, ∃ c, z = .tilde c := by
                intro z hz
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
                simp only [List.length_take] at hj
                have hj_lt : j < i := by omega
                rw [List.getElem_take]
                have hL := hl _ (List.getElem_mem (n := j) (by omega))
                cases hlj : l[j]'(by omega) with
                | tilde c => exact ⟨c, rfl⟩
                | orig c => exact absurd hlj (hmin j hj_lt c)
                | bar _ => rw [hlj] at hL; cases hL
                | hash => rw [hlj] at hL; cases hL
              have hsplit : l = [] ++ l.take i ++ (.orig a :: l.drop (i + 1)) := by
                simp only [List.nil_append]
                have := (List.take_append_drop i l).symm
                have hdr : l.drop i = .orig a :: l.drop (i + 1) := by
                  rw [← List.cons_getElem_drop_succ (h := hi), hli]
                rwa [hdr] at this
              obtain ⟨x', hx'_eq, _, hwm_x⟩ := hrun [] (l.take i) (.orig a :: l.drop (i + 1))
                hsplit hpre_tilde (.inl rfl) (.inr ⟨a, rfl⟩)
              let rest := l.drop (i + 1)
              have hrest_len : rest.length < k := by simp [rest]; omega
              have hrest_L : ∀ x ∈ rest, isLeftU V x := fun x hx => hl x (List.mem_of_mem_drop hx)
              have hrest_run : ∀ p x q, rest = p ++ x ++ q → (∀ z ∈ x, ∃ c, z = .tilde c) →
                  (p = [] ∨ ∃ c, p.getLast? = some (.orig c)) →
                  (q = [] ∨ ∃ c, q.head? = some (.orig c)) →
                  ∃ y' : List α, x = tildeWord y' ∧ y'.length ≤ n ∧ WellMatched V y' := by
                intro p x q hr hx hpr hsr
                refine hrun (l.take i ++ [.orig a] ++ p) x q ?_ hx ?_ hsr
                · simp only [List.append_assoc] at hr ⊢
                  rw [← hr]; simpa [rest, List.append_assoc] using hsplit
                · rcases hpr with rfl | ⟨c, hc⟩
                  · exact Or.inr ⟨a, by simp⟩
                  · refine Or.inr ⟨c, ?_⟩
                    have hne : p ≠ [] := by cases p with | nil => simp at hc | cons _ _ => simp
                    rw [List.getLast?_append_of_ne_nil _ hne]; exact hc
              have hmap_rest : rest.map uncolorLeftLetter = (wL.drop (i + 1)).map some := by
                have := congrArg (List.drop (i + 1)) hmap
                rwa [← List.map_drop, ← List.map_drop] at this
              obtain ⟨parts, lastH, hrest_eq, hwL_rest⟩ :=
                ih rest.length hrest_len rest rfl hrest_L hrest_run (wL.drop (i + 1)) hmap_rest
              have hwL_pre : wL.take (i + 1) = x' ++ [a] := by
                have h1 := congrArg (List.take (i + 1)) hmap
                rw [← List.map_take, ← List.map_take] at h1
                have h2 : l.take (i + 1) = tildeWord x' ++ [.orig a] := by
                  rw [List.take_succ_eq_append_getElem hi, hx'_eq, hli]
                rw [h2, List.map_append, List.map_singleton] at h1
                have h3 : (tildeWord x').map uncolorLeftLetter = x'.map some := by
                  simp [tildeWord_eq_map]
                rw [h3, show uncolorLeftLetter (.orig a) = some a from rfl,
                  ← List.map_singleton, ← List.map_append] at h1
                exact (List.map_injective_iff.mpr (Option.some_injective α) h1).symm
              refine ⟨(⟨x', hwm_x⟩, ⟨a, ha_call⟩) :: parts, lastH, ?_, ?_⟩
              · rw [List.flatMap_cons, List.append_assoc, ← hrest_eq, ← hx'_eq]
                simpa [rest, List.append_assoc] using hsplit
              · rw [List.flatMap_cons, List.append_assoc, ← hwL_rest, ← hwL_pre]
                exact (List.take_append_drop (i + 1) wL).symm
            · -- No `.orig` in `l`: all letters are `.tilde`!
              have hallT : ∀ z ∈ l, ∃ c, z = .tilde c := by
                intro z hz
                have hL := hl z hz
                cases z with
                | tilde c => exact ⟨c, rfl⟩
                | orig c => exact absurd ⟨c, hz⟩ hex
                | bar _ => cases hL
                | hash => cases hL
              obtain ⟨x', hx'_eq, _, hwm_x⟩ := hrun [] l [] (by simp) hallT (.inl rfl) (.inl rfl)
              have hwL_eq : wL = x' := by
                rw [hx'_eq] at hmap
                have h3 : (tildeWord x').map uncolorLeftLetter = x'.map some := by
                  simp [tildeWord_eq_map]
                rw [h3] at hmap
                exact (List.map_injective_iff.mpr (Option.some_injective α) hmap).symm
              exact ⟨[], ⟨x', hwm_x⟩, by simpa using hx'_eq, by simpa using hwL_eq⟩
        have hfactor_right : ∀ (l : List (UpsilonAlpha α)),
            (∀ y ∈ l, isRightU V y) →
            (∀ p y q, l = p ++ y ++ q → (∀ z ∈ y, ∃ b, z = .bar b) →
              (p = [] ∨ ∃ b, p.getLast? = some (.orig b)) →
              (q = [] ∨ ∃ b, q.head? = some (.orig b)) →
              ∃ y' : List α, y = barWord y' ∧ y'.length ≤ n ∧ WellMatched V y') →
            ∀ (wR : List α), l.map uncolorRightLetter = wR.map some →
              ∃ parts : List ({ b : α // V.IsRet b } × WellMatchedWord V),
              ∃ firstH : WellMatchedWord V,
                l = barWord firstH.val ++
                      (parts.flatMap fun p => [.orig p.1.1] ++ barWord p.2.val) ∧
                wR = firstH.val ++ (parts.flatMap fun p => [p.1.1] ++ p.2.val) := by
          intro l
          induction hk : l.length using Nat.strong_induction_on generalizing l with
          | ind k ih =>
            intro hl hrun wR hmap
            by_cases hex : ∃ b, .orig b ∈ l
            · have hex_i : ∃ i : ℕ, ∃ hi : i < l.length, ∃ b, l[i]'hi = .orig b := by
                obtain ⟨b, hb⟩ := hex
                obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hb; exact ⟨i, hi, b, heq⟩
              let i := Nat.find hex_i
              obtain ⟨hi, b, hli⟩ := Nat.find_spec hex_i
              have hi' : i < l.length := hi
              have hmin : ∀ j (hj : j < i), ∀ b', l[j]'(Nat.lt_trans hj hi') ≠ .orig b' :=
                fun j hj b' heq => Nat.find_min hex_i hj ⟨Nat.lt_trans hj hi', b', heq⟩
              have hb_ret : V.IsRet b := by
                have := hl _ (List.getElem_mem hi); rwa [hli] at this
              have hpre_bar : ∀ z ∈ l.take i, ∃ c, z = .bar c := by
                intro z hz
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
                simp only [List.length_take] at hj
                have hj_lt : j < i := by omega
                rw [List.getElem_take]
                have hR := hl _ (List.getElem_mem (n := j) (by omega))
                cases hlj : l[j]'(by omega) with
                | bar c => exact ⟨c, rfl⟩
                | orig c => exact absurd hlj (hmin j hj_lt c)
                | tilde _ => rw [hlj] at hR; cases hR
                | hash => rw [hlj] at hR; cases hR
              have hsplit : l = [] ++ l.take i ++ (.orig b :: l.drop (i + 1)) := by
                simp only [List.nil_append]
                have := (List.take_append_drop i l).symm
                have hdr : l.drop i = .orig b :: l.drop (i + 1) := by
                  rw [← List.cons_getElem_drop_succ (h := hi), hli]
                rwa [hdr] at this
              obtain ⟨y', hy'_eq, _, hwm_y⟩ := hrun [] (l.take i) (.orig b :: l.drop (i + 1))
                hsplit hpre_bar (.inl rfl) (.inr ⟨b, rfl⟩)
              let rest := l.drop (i + 1)
              have hrest_len : rest.length < k := by simp [rest]; omega
              have hrest_R : ∀ y ∈ rest, isRightU V y := fun y hy => hl y (List.mem_of_mem_drop hy)
              have hrest_run : ∀ p y q, rest = p ++ y ++ q → (∀ z ∈ y, ∃ c, z = .bar c) →
                  (p = [] ∨ ∃ c, p.getLast? = some (.orig c)) →
                  (q = [] ∨ ∃ c, q.head? = some (.orig c)) →
                  ∃ z' : List α, y = barWord z' ∧ z'.length ≤ n ∧ WellMatched V z' := by
                intro p y q hr hy hpr hsr
                refine hrun (l.take i ++ [.orig b] ++ p) y q ?_ hy ?_ hsr
                · simp only [List.append_assoc] at hr ⊢
                  rw [← hr]; simpa [rest, List.append_assoc] using hsplit
                · rcases hpr with rfl | ⟨c, hc⟩
                  · exact Or.inr ⟨b, by simp⟩
                  · refine Or.inr ⟨c, ?_⟩
                    have hne : p ≠ [] := by cases p with | nil => simp at hc | cons _ _ => simp
                    rw [List.getLast?_append_of_ne_nil _ hne]; exact hc
              have hmap_rest : rest.map uncolorRightLetter = (wR.drop (i + 1)).map some := by
                have := congrArg (List.drop (i + 1)) hmap
                rwa [← List.map_drop, ← List.map_drop] at this
              obtain ⟨parts, firstH, hrest_eq, hwR_rest⟩ :=
                ih rest.length hrest_len rest rfl hrest_R hrest_run (wR.drop (i + 1)) hmap_rest
              have hwR_pre : wR.take (i + 1) = y' ++ [b] := by
                have h1 := congrArg (List.take (i + 1)) hmap
                rw [← List.map_take, ← List.map_take] at h1
                have h2 : l.take (i + 1) = barWord y' ++ [.orig b] := by
                  rw [List.take_succ_eq_append_getElem hi, hy'_eq, hli]
                rw [h2, List.map_append, List.map_singleton] at h1
                have h3 : (barWord y').map uncolorRightLetter = y'.map some := by
                  simp [barWord_eq_map]
                rw [h3, show uncolorRightLetter (.orig b) = some b from rfl,
                  ← List.map_singleton, ← List.map_append] at h1
                exact (List.map_injective_iff.mpr (Option.some_injective α) h1).symm
              refine ⟨(⟨b, hb_ret⟩, firstH) :: parts, ⟨y', hwm_y⟩, ?_, ?_⟩
              · rw [List.flatMap_cons]; dsimp only
                rw [List.append_assoc, ← hrest_eq, ← List.append_assoc, ← hy'_eq]
                simpa [rest, List.append_assoc] using hsplit
              · rw [List.flatMap_cons]; dsimp only
                rw [List.append_assoc, ← hwR_rest, ← List.append_assoc, ← hwR_pre]
                exact (List.take_append_drop (i + 1) wR).symm
            · have hallB : ∀ z ∈ l, ∃ c, z = .bar c := by
                intro z hz
                have hR := hl z hz
                cases z with
                | bar c => exact ⟨c, rfl⟩
                | orig c => exact absurd ⟨c, hz⟩ hex
                | tilde _ => cases hR
                | hash => cases hR
              obtain ⟨y', hy'_eq, _, hwm_y⟩ := hrun [] l [] (by simp) hallB (.inl rfl) (.inl rfl)
              have hwR_eq : wR = y' := by
                rw [hy'_eq] at hmap
                have h3 : (barWord y').map uncolorRightLetter = y'.map some := by
                  simp [barWord_eq_map]
                rw [h3] at hmap
                exact (List.map_injective_iff.mpr (Option.some_injective α) hmap).symm
              exact ⟨[], ⟨y', hwm_y⟩, by simpa using hy'_eq, by simpa using hwR_eq⟩
        obtain ⟨partsL, lastH, hu_fac, hcL_fac⟩ := hfactor_left u huL htilde_u c.left hL_map
        obtain ⟨partsR, firstH, hv_fac, hcR_fac⟩ := hfactor_right v hvR hbar_v c.right hR_map
        -- Compute height deltas: `partsL.length = c.delta = partsR.length`
        have hhdL : heightDelta V c.left = (partsL.length : ℤ) := by
          rw [hcL_fac, heightDelta_append, lastH.prop.heightDelta_eq_zero, add_zero]
          clear hu_fac hcL_fac
          induction partsL with
          | nil => simp
          | cons p ps ih =>
            rw [List.flatMap_cons, heightDelta_append, heightDelta_append,
              p.1.prop.heightDelta_eq_zero, zero_add, heightDelta_singleton,
              V.letterDelta_call p.2.2, ih]; simp; ring
        have hhdR : heightDelta V c.right = -(partsR.length : ℤ) := by
          rw [hcR_fac, heightDelta_append, firstH.prop.heightDelta_eq_zero, zero_add]
          clear hv_fac hcR_fac
          induction partsR with
          | nil => simp
          | cons p ps ih =>
            rw [List.flatMap_cons, heightDelta_append, heightDelta_append, heightDelta_singleton,
              V.letterDelta_ret p.1.2, p.2.prop.heightDelta_eq_zero, add_zero, ih]; simp
        have hlen_parts : partsL.length = partsR.length := by
          have h0 := c.wellMatched.heightDelta_eq_zero
          rw [heightDelta_append, hhdL, hhdR] at h0; omega
        -- Zip `partsL` with `partsR.reverse` into a `StairFactorization V` whose `toContext = c`
        -- and whose `colorStair` has `left = u`, `right = v`!
        have hzip : ∀ (pL : List (WellMatchedWord V × { a : α // V.IsCall a }))
            (pR : List ({ b : α // V.IsRet b } × WellMatchedWord V)),
            pL.length = pR.length →
            ∃ s : StairFactorization V,
              s.toContext.left = (pL.flatMap fun p => p.1.val ++ [p.2.1]) ++ lastH.val ∧
              s.toContext.right = firstH.val ++ (pR.reverse.flatMap fun p => [p.1.1] ++ p.2.val) ∧
              (colorStair s).left =
                (pL.flatMap fun p => tildeWord p.1.val ++ [.orig p.2.1]) ++ tildeWord lastH.val ∧
              (colorStair s).right =
                barWord firstH.val ++
                  (pR.reverse.flatMap fun p => [.orig p.1.1] ++ barWord p.2.val) := by
          intro pL
          induction pL with
          | nil =>
            intro pR hlen
            cases pR with
            | nil =>
              exact ⟨.base lastH firstH, by simp,
                by simp,
                by simp, by simp⟩
            | cons _ _ => simp at hlen
          | cons qL pL' ih =>
            intro pR hlen
            cases pR with
            | nil => simp at hlen
            | cons qR pR' =>
              obtain ⟨s', hsL, hsR, hcL', hcR'⟩ := ih pR' (by simpa using hlen)
              refine ⟨.step qL.1 qR.2 qL.2.1 qR.1.1 qL.2.2 qR.1.2 s', ?_, ?_, ?_, ?_⟩
              · simp [hsL,
                  List.append_assoc]
              · simp [hsR,
                  List.reverse_cons, List.flatMap_append, List.append_assoc]
              · simp [hcL', List.append_assoc]
              · simp [hcR',
                  List.reverse_cons, List.flatMap_append, List.append_assoc]
        obtain ⟨s, hsL, hsR, hcL', hcR'⟩ := hzip partsL partsR.reverse (by simpa using hlen_parts)
        rw [List.reverse_reverse] at hsR hcR'
        have hs_eq : s.toContext = c :=
          Context.ext (hsL.trans hcL_fac.symm) (hsR.trans hcR_fac.symm)
        have hcol_eq : colorContext c = colorStair s := by rw [← hs_eq, colorStair_eq_colorContext]
        refine ⟨c, hd, hstab, ?_⟩
        rw [daggerWord_eq, hcol_eq, hcL', hcR', ← hu_fac, ← hv_fac]
  rw [hNe_eq]
  exact CDReduces.union (CDReducesBool.of_mem_AC0 hnil_AC0)
    (CDReduces.inter (CDReducesBool.of_mem_AC0 hvalid_AC0)
      (uncolorSplit_cdReduces V Eυ Eopt (langMe V L e)))


end Papers.arxiv_2302_13116
