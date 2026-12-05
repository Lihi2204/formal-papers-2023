module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02586.MaxSAT
import Mathlib.Data.Finset.Card

/-!
# Correctness of the MAX-SAT Formulation for Optimal LZ-End Parsing

This module completes the formalization of Section 4 (`sec:maxsat`) of `arXiv:2302.02586`:
proving soundness and completeness of the Partial MAX-SAT CNF formulation (`maxSATHardClauses`,
`maxSATSoftClauses`), yielding the exact optimization equivalence between optimal LZ-End parsing
size and Partial MAX-SAT optimality.

## Main results

* `Papers.arxiv_2302_02586.exists_assignment_of_isLZEndParsing`: every LZ-End parsing `qs`
  of `w` induces a hard-satisfying assignment satisfying `w.length - qs.length` soft clauses.
* `Papers.arxiv_2302_02586.exists_isLZEndParsing_of_eval_hardClauses`: every hard-satisfying
  assignment `σ` induces a valid LZ-End parsing of size `w.length - satSoftCount w σ`.
* `Papers.arxiv_2302_02586.optLZEndSize_le_iff_maxSAT`: exact optimization equivalence for all
  `k ≤ w.length`.
-/

public section

namespace Papers.arxiv_2302_02586

open Cslib.Logic.PL

section Helpers

variable {α : Type*}

/-- Starting position of phrase `t` in `qs`: `(qs.take t).flatten.length`. -/
private def phraseStartPos (qs : List (List α)) (t : ℕ) : ℕ :=
  (qs.take t).flatten.length

private theorem phraseStartPos_zero (qs : List (List α)) : phraseStartPos qs 0 = 0 := by rfl

private theorem phraseStartPos_succ (qs : List (List α)) {t : ℕ} (ht : t < qs.length) :
    phraseStartPos qs (t + 1) = phraseStartPos qs t + qs[t].length := by
  rw [phraseStartPos, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.flatten_append, List.flatten_singleton, List.length_append]
  rfl

private theorem phraseStartPos_strictMono {w : List α} {qs : List (List α)}
    (hqs : IsLZEndParsing w qs) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (ht₂ : t₂ ≤ qs.length) :
    phraseStartPos qs t₁ < phraseStartPos qs t₂ := by
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
    have hstep : phraseStartPos qs t₂ < phraseStartPos qs (t₂ + 1) := by
      rw [phraseStartPos_succ qs (by omega)]
      have hpos : 0 < qs[t₂].length := List.length_pos_iff.mpr (hqs.getElem_ne_nil (by omega))
      omega
    by_cases heq : t₁ = t₂
    · rwa [heq]
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

private theorem getElem_flatten_of_phrase {w : List α} {qs : List (List α)}
    (hflat : qs.flatten = w) {t d : ℕ} (ht : t < qs.length) (hd : d < qs[t].length)
    (hidx : phraseStartPos qs t + d < w.length) :
    w[phraseStartPos qs t + d]'hidx = qs[t][d] := by
  have h1 : qs = qs.take t ++ qs[t] :: qs.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have hw : w = (qs.take t).flatten ++ (qs[t] ++ (qs.drop (t + 1)).flatten) := by
    rw [← hflat]
    conv_lhs => rw [h1]
    simp only [List.flatten_append, List.flatten_cons]
  have hget := congrArg (fun l => l[phraseStartPos qs t + d]?) hw
  rw [List.getElem?_eq_getElem hidx] at hget
  have hR :
      ((qs.take t).flatten ++ (qs[t] ++ (qs.drop (t + 1)).flatten))[phraseStartPos qs t + d]? =
      some qs[t][d] := by
    rw [List.getElem?_append_right (show (qs.take t).flatten.length ≤ phraseStartPos qs t + d by
      simp [phraseStartPos])]
    have hsub : phraseStartPos qs t + d - (qs.take t).flatten.length = d := by
      simp [phraseStartPos]
    rw [hsub, List.getElem?_append_left hd, List.getElem?_eq_getElem hd]
  rw [hR] at hget
  exact Option.some.inj hget

/-- Slice `w[a..b)` (`(w.drop a).take (b - a)`). -/
private def slice (w : List α) (a b : ℕ) : List α :=
  (w.drop a).take (b - a)

private theorem slice_append_slice (w : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice w a b ++ slice w b c = slice w a c := by
  unfold slice
  have h1 : (w.drop a).take (c - a) =
      ((w.drop a).take (b - a)) ++ (((w.drop a).take (c - a)).drop (b - a)) :=
    (List.take_append_drop (b - a) ((w.drop a).take (c - a))).symm |> fun h => by
      rwa [List.take_take, Nat.min_eq_left (by omega)] at h
  rw [h1]
  congr 1
  rw [List.drop_take, List.drop_drop]
  have hadd : a + (b - a) = b := by omega
  have hsub : c - a - (b - a) = c - b := by omega
  rw [hadd, hsub]

end Helpers

section Correctness

variable {α : Type*} [DecidableEq α]

/-- **Forward soundness (`arXiv:2302.02586` Section 4, line 459)**:
Every valid LZ-End parsing `qs` of `w` yields a truth assignment satisfying all hard clauses
of `maxSATHardClauses w` and satisfying exactly `w.length - qs.length` soft clauses. -/
theorem exists_assignment_of_isLZEndParsing {w : List α} {qs : List (List α)}
    (hqs : IsLZEndParsing w qs) :
    ∃ σ : MaxSATVar → Bool,
      (maxSATHardClauses w).eval σ = true ∧
      satSoftCount w σ = w.length - qs.length := by
  classical
  have hcover : ∀ i < w.length, ∃ t < qs.length,
      phraseStartPos qs t ≤ i ∧ i < phraseStartPos qs (t + 1) := by
    intro i hi
    have hex : ∃ t, i < phraseStartPos qs t := by
      refine ⟨qs.length, ?_⟩
      simpa [phraseStartPos, hqs.1] using hi
    let t₁ := Nat.find hex
    have ht₁_gt : i < phraseStartPos qs t₁ := Nat.find_spec hex
    have ht₁_pos : 0 < t₁ := by
      by_contra h0
      have : t₁ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
      rw [this, phraseStartPos_zero] at ht₁_gt
      omega
    have ht₁_le : t₁ ≤ qs.length := by
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex hgt (by simpa [phraseStartPos, hqs.1] using hi)
    have hprev : phraseStartPos qs (t₁ - 1) ≤ i := by
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (by omega) hgt
    exact ⟨t₁ - 1, by omega, hprev, by rwa [Nat.sub_add_cancel ht₁_pos]⟩
  let pFun : ℕ → Bool := fun i => decide (∃ t < qs.length, phraseStartPos qs t = i)
  let refTarget : ∀ i, i < w.length → Option ℕ := fun i hi =>
    let t := (hcover i hi).choose
    have ht : t < qs.length := (hcover i hi).choose_spec.1
    if hs : ∃ j : Fin qs.length, j.1 < t ∧ qs[t] <:+ (qs.take (j.1 + 1)).flatten then
      let j := hs.choose
      let e_t := phraseStartPos qs (t + 1) - 1
      let e_j := phraseStartPos qs (j.1 + 1) - 1
      some (e_j - (e_t - i))
    else none
  let σ₀ : MaxSATVar → Bool := fun v =>
    match v with
    | .phraseStart i => pFun i
    | .leftmost i => isLeftmostOccBool w i
    | .ref i j => if hi : i < w.length then decide (refTarget i hi = some j) else false
    | .seqAux _ _ => false
  have huniq_phrase : ∀ {i t₁ t₂}, t₁ < qs.length → t₂ < qs.length →
      phraseStartPos qs t₁ ≤ i → i < phraseStartPos qs (t₁ + 1) →
      phraseStartPos qs t₂ ≤ i → i < phraseStartPos qs (t₂ + 1) → t₁ = t₂ := by
    intro i t₁ t₂ ht₁ ht₂ h1l h1r h2l h2r
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : phraseStartPos qs (t₁ + 1) ≤ phraseStartPos qs t₂ := by
        by_cases heq : t₁ + 1 = t₂
        · rw [heq]
        · exact (phraseStartPos_strictMono hqs (by omega) ht₂.le).le
      omega
    · have : phraseStartPos qs (t₂ + 1) ≤ phraseStartPos qs t₁ := by
        by_cases heq : t₂ + 1 = t₁
        · rw [heq]
        · exact (phraseStartPos_strictMono hqs (by omega) ht₁.le).le
      omega
  have hsat : SatisfiesMaxSATConstraints w σ₀ := by
    have hphrase_leftmost : ∀ (i : ℕ) (hi : i < w.length),
        let t := (hcover i hi).choose
        have ht : t < qs.length := (hcover i hi).choose_spec.1
        IsLeftmostOcc w i ↔
          ¬ ∃ j : Fin qs.length, j.1 < t ∧ qs[t] <:+ (qs.take (j.1 + 1)).flatten := by
      intro i hi
      dsimp only
      set t := (hcover i hi).choose
      have ht_spec := (hcover i hi).choose_spec
      have ht : t < qs.length := ht_spec.1
      have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
      have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
      have hlen_t : phraseStartPos qs (t + 1) = phraseStartPos qs t + qs[t].length :=
        phraseStartPos_succ qs ht
      set d := i - phraseStartPos qs t
      have hd_lt : d < qs[t].length := by omega
      have hwi : w[i] = qs[t][d] := by
        have hadd : phraseStartPos qs t + d = i := by omega
        have := getElem_flatten_of_phrase hqs.1 ht hd_lt (by omega)
        simpa [hadd] using this
      constructor
      · intro hlm ⟨j, hj_lt, hsuf⟩
        have hpre : (qs.take (j.1 + 1)).flatten <+: w.take i := by
          have h1 : (qs.take (j.1 + 1)).flatten <+: (qs.take t).flatten :=
            List.IsPrefix.flatten (take_isPrefix_take_of_le qs hj_lt)
          have h2 : (qs.take t).flatten <+: w := by
            rw [← hqs.1]
            exact List.IsPrefix.flatten (List.take_prefix t qs)
          have h3 : (qs.take t).flatten <+: w.take i := by
            rw [isPrefix_eq_take h2]
            exact take_isPrefix_take_of_le w hlo
          exact h1.trans h3
        have hmem_i : w[i] ∈ w.take i := hpre.subset (hsuf.subset (hwi ▸ List.getElem_mem hd_lt))
        exact (isLeftmostOcc_iff_not_mem_take.mp hlm).2 hmem_i
      · intro hnosrc
        rcases hqs.2.2 ⟨t, ht⟩ with ⟨c, hc, hnot⟩ | hsrc
        · change qs[t] = [c] at hc
          have hd0 : d = 0 := by
            rw [hc] at hd_lt
            simp at hd_lt
            omega
          have hi_eq : i = phraseStartPos qs t := by omega
          have htake_eq : w.take i = (qs.take t).flatten := by
            have h2 : (qs.take t).flatten <+: w := by
              rw [← hqs.1]
              exact List.IsPrefix.flatten (List.take_prefix t qs)
            rw [hi_eq]
            exact (isPrefix_eq_take h2).symm
          rw [isLeftmostOcc_iff_not_mem_take]
          refine ⟨hi, ?_⟩
          rw [htake_eq, hwi]
          have : qs[t][d] = c := by
            have hget : qs[t][d]? = some c := by rw [hc, hd0]; rfl
            rw [List.getElem?_eq_getElem hd_lt] at hget
            exact Option.some.inj hget
          rwa [this]
        · exact absurd hsrc hnosrc
    have href_props : ∀ (i : ℕ) (hi : i < w.length) (j : ℕ), refTarget i hi = some j →
        let t := (hcover i hi).choose
        ∃ (ht : t < qs.length) (s : Fin qs.length),
          s.1 < t ∧
          qs[t] <:+ (qs.take (s.1 + 1)).flatten ∧
          j + (phraseStartPos qs (t + 1) - 1 - i) = phraseStartPos qs (s.1 + 1) - 1 ∧
          qs[t].length ≤ phraseStartPos qs (s.1 + 1) ∧
          ∃ hj : j < i, w[j]'(Nat.lt_trans hj hi) = w[i] := by
      intro i hi j hrt
      dsimp only
      set t := (hcover i hi).choose
      have ht_spec := (hcover i hi).choose_spec
      have ht : t < qs.length := ht_spec.1
      have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
      have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
      have hlen_t : phraseStartPos qs (t + 1) = phraseStartPos qs t + qs[t].length :=
        phraseStartPos_succ qs ht
      dsimp only [refTarget] at hrt
      split_ifs at hrt with hs
      · set s := hs.choose
        have hs_lt : s.1 < t := hs.choose_spec.1
        have hs_suf : qs[t] <:+ (qs.take (s.1 + 1)).flatten := hs.choose_spec.2
        have hj_eq : j = phraseStartPos qs (s.1 + 1) - 1 - (phraseStartPos qs (t + 1) - 1 - i) :=
          (Option.some.inj hrt).symm
        have hlen_le : qs[t].length ≤ phraseStartPos qs (s.1 + 1) := hs_suf.length_le
        have hqt_pos : 0 < qs[t].length := List.length_pos_iff.mpr (hqs.getElem_ne_nil ht)
        have hps_le : phraseStartPos qs (s.1 + 1) ≤ phraseStartPos qs t := by
          by_cases heq : s.1 + 1 = t
          · rw [heq]
          · exact (phraseStartPos_strictMono hqs (by omega) ht.le).le
        have hj_lt_i : j < i := by omega
        have hj_add :
            j + (phraseStartPos qs (t + 1) - 1 - i) = phraseStartPos qs (s.1 + 1) - 1 := by
          omega
        have hwi_eq : w[j]'(Nat.lt_trans hj_lt_i hi) = w[i] := by
          obtain ⟨pre, hpre⟩ := hs_suf
          have hpre_len : pre.length = phraseStartPos qs (s.1 + 1) - qs[t].length := by
            have := congrArg List.length hpre
            simp only [List.length_append] at this
            change pre.length + qs[t].length = phraseStartPos qs (s.1 + 1) at this
            omega
          set d := i - phraseStartPos qs t
          have hd_lt : d < qs[t].length := by omega
          have hwi : w[i] = qs[t][d] := by
            have hadd : phraseStartPos qs t + d = i := by omega
            simpa [hadd] using getElem_flatten_of_phrase hqs.1 ht hd_lt (by omega)
          have hpref_w : (qs.take (s.1 + 1)).flatten <+: w := by
            rw [← hqs.1]
            exact List.IsPrefix.flatten (List.take_prefix (s.1 + 1) qs)
          have hj_in : j < (qs.take (s.1 + 1)).flatten.length := by
            change j < phraseStartPos qs (s.1 + 1)
            omega
          have hwj1 : w[j]'(Nat.lt_trans hj_lt_i hi) = (qs.take (s.1 + 1)).flatten[j]'hj_in := by
            obtain ⟨rest, hrest⟩ := hpref_w
            have hget := congrArg (fun l => l[j]?) hrest
            rw [List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in,
              List.getElem?_eq_getElem (Nat.lt_trans hj_lt_i hi)] at hget
            exact (Option.some.inj hget).symm
          have hwj2 : (qs.take (s.1 + 1)).flatten[j]'hj_in = qs[t][d] := by
            have hget := congrArg (fun l => l[j]?) hpre
            have hj_ge : pre.length ≤ j := by omega
            have hj_sub : j - pre.length = d := by omega
            rw [List.getElem?_eq_getElem hj_in, List.getElem?_append_right hj_ge, hj_sub,
              List.getElem?_eq_getElem hd_lt] at hget
            exact (Option.some.inj hget).symm
          rw [hwj1, hwj2, hwi]
        exact ⟨ht, s, hs_lt, hs_suf, hj_add, hlen_le, hj_lt_i, hwi_eq⟩
    refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi hlm
      have hnosrc := (hphrase_leftmost i hi).mp hlm
      set t := (hcover i hi).choose
      have ht_spec := (hcover i hi).choose_spec
      have ht_lt : t < qs.length := ht_spec.1
      have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
      have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
      rcases hqs.2.2 ⟨t, ht_lt⟩ with ⟨c, hc, _⟩ | hsrc
      · change qs[t] = [c] at hc
        have hlen : phraseStartPos qs (t + 1) = phraseStartPos qs t + 1 := by
          rw [phraseStartPos_succ qs ht_lt, hc]
          rfl
        have hi_eq : phraseStartPos qs t = i := by omega
        exact decide_eq_true ⟨t, ht_lt, hi_eq⟩
      · exact absurd hsrc hnosrc
    · intro i hi
      dsimp only [σ₀]
      cases hlm : isLeftmostOccBool w i with
      | true =>
        have hnil : prevMatches w i = [] :=
          (prevMatches_eq_nil_iff hi).mpr (isLeftmostOccBool_eq_true_iff.mp hlm)
        simp [hnil]
      | false =>
        have hnotlm : ¬ IsLeftmostOcc w i := fun h => by
          have := isLeftmostOccBool_eq_true_iff.mpr h
          rw [hlm] at this
          exact Bool.false_ne_true this
        have hsrc : ∃ s : Fin qs.length, s.1 < (hcover i hi).choose ∧
            qs[(hcover i hi).choose]'(hcover i hi).choose_spec.1 <:+
              (qs.take (s.1 + 1)).flatten := by
          by_contra hno
          exact hnotlm ((hphrase_leftmost i hi).mpr hno)
        obtain ⟨j₀, hj₀⟩ : ∃ j₀, refTarget i hi = some j₀ := by
          dsimp only [refTarget]
          split_ifs
          exact ⟨_, rfl⟩
        obtain ⟨_, _, _, _, _, _, hj₀_lt, hj₀_eq⟩ := href_props i hi j₀ hj₀
        have hj₀_mem : j₀ ∈ prevMatches w i := (mem_prevMatches_iff hi).mpr ⟨hj₀_lt, hj₀_eq⟩
        have hsum1 : ∀ l : List ℕ, l.Nodup → j₀ ∈ l →
            (l.map fun j => (decide (j₀ = j)).toNat).sum = 1 := by
          intro l hnd hmem
          induction l with
          | nil => simp at hmem
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem_rest
            · have hzero : (rest.map fun j => (decide (j₀ = j)).toNat).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨b, hb, rfl⟩ := hx
                have hne : j₀ ≠ b := fun heq => hnd.1 (heq ▸ hb)
                simp [hne]
              simp [hzero]
            · have hne : j₀ ≠ a := fun heq => hnd.1 (heq ▸ hmem_rest)
              simp [hne, ih hnd.2 hmem_rest]
        simp only [Bool.toNat_false, Nat.zero_add]
        have hcongr : ((prevMatches w i).map fun j =>
            (if hi' : i < w.length then decide (refTarget i hi' = some j) else false).toNat) =
            ((prevMatches w i).map fun j => (decide (j₀ = j)).toNat) :=
          List.map_congr_left fun j _ => by simp [hi, hj₀]
        rw [hcongr]
        exact hsum1 (prevMatches w i) (nodup_prevMatches w i) hj₀_mem
    · intro i hi hi_pos j hj_mem hcond hrij
      dsimp only [σ₀] at hrij ⊢
      split_ifs at hrij
      rw [decide_eq_true_eq] at hrij
      obtain ⟨ht, s, hs_lt, hs_suf, hj_add, hlen_le, hj_lt, _⟩ := href_props i hi j hrij
      set t := (hcover i hi).choose
      have ht_spec := (hcover i hi).choose_spec
      have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
      have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
      change j + (phraseStartPos qs (t + 1) - 1 - i) = phraseStartPos qs (s.1 + 1) - 1 at hj_add
      change qs[t].length ≤ phraseStartPos qs (s.1 + 1) at hlen_le
      have hlen_t : phraseStartPos qs (t + 1) = phraseStartPos qs t + qs[t].length :=
        phraseStartPos_succ qs ht
      by_cases hstart : phraseStartPos qs t = i
      · exact decide_eq_true ⟨t, ht, hstart⟩
      · exfalso
        have hgt_start : phraseStartPos qs t < i := by omega
        have hj_pos : 0 < j := by omega
        rcases hcond with rfl | ⟨hj1, hi1, hne⟩
        · omega
        · obtain ⟨pre, hpre⟩ := hs_suf
          have hpre_len : pre.length = phraseStartPos qs (s.1 + 1) - qs[t].length := by
            have := congrArg List.length hpre
            simp only [List.length_append] at this
            change pre.length + qs[t].length = phraseStartPos qs (s.1 + 1) at this
            omega
          set d := i - 1 - phraseStartPos qs t
          have hd_lt : d < qs[t].length := by omega
          have hwi1 : w[i - 1]'hi1 = qs[t][d] := by
            have hadd : phraseStartPos qs t + d = i - 1 := by omega
            simpa [hadd] using getElem_flatten_of_phrase hqs.1 ht hd_lt (by omega)
          have hpref_w : (qs.take (s.1 + 1)).flatten <+: w := by
            rw [← hqs.1]
            exact List.IsPrefix.flatten (List.take_prefix (s.1 + 1) qs)
          have hj1_in : j - 1 < (qs.take (s.1 + 1)).flatten.length := by
            change j - 1 < phraseStartPos qs (s.1 + 1)
            omega
          have hwj1 : w[j - 1]'hj1 = (qs.take (s.1 + 1)).flatten[j - 1]'hj1_in := by
            obtain ⟨rest, hrest⟩ := hpref_w
            have hget := congrArg (fun l => l[j - 1]?) hrest
            rw [List.getElem?_append_left hj1_in, List.getElem?_eq_getElem hj1_in,
              List.getElem?_eq_getElem hj1] at hget
            exact (Option.some.inj hget).symm
          have hwj2 : (qs.take (s.1 + 1)).flatten[j - 1]'hj1_in = qs[t][d] := by
            have hget := congrArg (fun l => l[j - 1]?) hpre
            have hj1_ge : pre.length ≤ j - 1 := by omega
            have hj1_sub : j - 1 - pre.length = d := by omega
            rw [List.getElem?_eq_getElem hj1_in, List.getElem?_append_right hj1_ge, hj1_sub,
              List.getElem?_eq_getElem hd_lt] at hget
            exact (Option.some.inj hget).symm
          exact hne (hwj1.trans (hwj2.trans hwi1.symm))
    · intro i hi hi_pos j _ hj_pos _ _ _ hrij hpi
      dsimp only [σ₀] at hrij hpi ⊢
      have hi1_w : i - 1 < w.length := by omega
      split_ifs at hrij
      rw [decide_eq_true_eq] at hrij
      split_ifs
      rw [decide_eq_true_eq]
      set t := (hcover i hi).choose
      have ht_spec := (hcover i hi).choose_spec
      have ht_lt : t < qs.length := ht_spec.1
      have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
      have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
      have hnot_start : phraseStartPos qs t ≠ i := by
        intro heq
        have : pFun i = true := decide_eq_true ⟨t, ht_lt, heq⟩
        rw [this] at hpi
        exact Bool.false_ne_true hpi.symm
      have hsame_t : (hcover (i - 1) hi1_w).choose = t :=
        huniq_phrase (hcover (i - 1) hi1_w).choose_spec.1 ht_lt
          (hcover (i - 1) hi1_w).choose_spec.2.1 (hcover (i - 1) hi1_w).choose_spec.2.2
          (by omega) (by omega)
      dsimp only [refTarget] at hrij ⊢
      have hcast : ∀ (t₁ t₂ : ℕ) (h1 : t₁ < qs.length) (h2 : t₂ < qs.length) (_ : t₁ = t₂),
          (if hs : ∃ s : Fin qs.length, s.1 < t₁ ∧
              qs[t₁]'h1 <:+ (qs.take (s.1 + 1)).flatten then
            some (phraseStartPos qs (hs.choose.1 + 1) - 1 -
              (phraseStartPos qs (t₁ + 1) - 1 - (i - 1)))
          else none) =
          (if hs : ∃ s : Fin qs.length, s.1 < t₂ ∧
              qs[t₂]'h2 <:+ (qs.take (s.1 + 1)).flatten then
            some (phraseStartPos qs (hs.choose.1 + 1) - 1 -
              (phraseStartPos qs (t₂ + 1) - 1 - (i - 1)))
          else none) := by
        intro t₁ t₂ h1 h2 heq
        subst heq
        rfl
      rw [hcast (hcover (i - 1) hi1_w).choose t
        (hcover (i - 1) hi1_w).choose_spec.1 ht_lt hsame_t]
      split_ifs at hrij with hs
      split_ifs with hs'
      · have hj_eq : j = phraseStartPos qs (hs.choose.1 + 1) - 1 -
            (phraseStartPos qs (t + 1) - 1 - i) := (Option.some.inj hrij).symm
        congr 1
        have hlen_le : qs[t].length ≤ phraseStartPos qs (hs.choose.1 + 1) :=
          hs.choose_spec.2.length_le
        have hlen_t : phraseStartPos qs (t + 1) = phraseStartPos qs t + qs[t].length :=
          phraseStartPos_succ qs ht_lt
        omega
      · exact absurd hs hs'
    · intro i hi j _
      have hcommon : ∀ (hrij : σ₀ (.ref i j) = true)
          (hend : i + 1 = phraseStartPos qs ((hcover i hi).choose + 1)),
          σ₀ (.phraseStart (j + 1)) = true := by
        intro hrij hend
        dsimp only [σ₀] at hrij ⊢
        split_ifs at hrij
        rw [decide_eq_true_eq] at hrij
        set t := (hcover i hi).choose
        have hend' : i + 1 = phraseStartPos qs (t + 1) := hend
        obtain ⟨ht, s, hs_lt, hs_suf, hj_add, hlen_le, _, _⟩ := href_props i hi j hrij
        change j + (phraseStartPos qs (t + 1) - 1 - i) = phraseStartPos qs (s.1 + 1) - 1 at hj_add
        change qs[t].length ≤ phraseStartPos qs (s.1 + 1) at hlen_le
        have hqt_pos : 0 < qs[t].length := List.length_pos_iff.mpr (hqs.getElem_ne_nil ht)
        have hps_pos : 0 < phraseStartPos qs (s.1 + 1) := by omega
        have hj1 : j + 1 = phraseStartPos qs (s.1 + 1) := by omega
        exact decide_eq_true ⟨s.1 + 1, by omega, hj1.symm⟩
      constructor
      · intro hi1 hrij hpi1
        simp only [σ₀, pFun, decide_eq_true_eq] at hpi1
        obtain ⟨t', ht', ht'_eq⟩ := hpi1
        set t := (hcover i hi).choose
        have ht_spec := (hcover i hi).choose_spec
        have ht_lt : t < qs.length := ht_spec.1
        have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
        have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
        have ht'_gt : t < t' := by
          by_contra hle
          push Not at hle
          have : phraseStartPos qs t' ≤ phraseStartPos qs t := by
            by_cases heq : t' = t
            · rw [heq]
            · exact (phraseStartPos_strictMono hqs (by omega) ht_lt.le).le
          omega
        have ht'_le : t' ≤ t + 1 := by
          by_contra hgt
          push Not at hgt
          have : phraseStartPos qs (t + 1) < phraseStartPos qs t' :=
            phraseStartPos_strictMono hqs (by omega) ht'.le
          omega
        have ht'_eq_succ : t' = t + 1 := by omega
        exact hcommon hrij (by rw [← ht'_eq, ht'_eq_succ])
      · intro hi1 hrij
        set t := (hcover i hi).choose
        have ht_spec := (hcover i hi).choose_spec
        have hlo : phraseStartPos qs t ≤ i := ht_spec.2.1
        have hhi : i < phraseStartPos qs (t + 1) := ht_spec.2.2
        have hle_w : phraseStartPos qs (t + 1) ≤ w.length := by
          have hpre : (qs.take (t + 1)).flatten <+: w := by
            rw [← hqs.1]
            exact List.IsPrefix.flatten (List.take_prefix (t + 1) qs)
          exact hpre.length_le
        exact hcommon hrij (by omega)
  obtain ⟨σ, hhard, hp_eq⟩ := exists_eval_hardClauses_of_satisfies hsat
  refine ⟨σ, hhard, ?_⟩
  have hcount_true : (List.range w.length).countP (fun i => σ (.phraseStart i)) = qs.length := by
    have hcongr : (List.range w.length).countP (fun i => σ (.phraseStart i)) =
        (List.range w.length).countP (fun i => decide (∃ t < qs.length, phraseStartPos qs t = i)) :=
      List.countP_congr fun i _ => by rw [hp_eq]
    rw [hcongr]
    have hfinset : (List.range w.length).countP
        (fun i => decide (∃ t < qs.length, phraseStartPos qs t = i)) =
        ((Finset.range qs.length).image (phraseStartPos qs)).card := by
      have hfilter : ((List.range w.length).filter
          (fun i => decide (∃ t < qs.length, phraseStartPos qs t = i))).toFinset =
          (Finset.range qs.length).image (phraseStartPos qs) := by
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨_, t, ht, rfl⟩
          exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          refine ⟨?_, t, ht, rfl⟩
          have hlt := phraseStartPos_strictMono hqs ht (le_refl _)
          simpa [phraseStartPos, hqs.1] using hlt
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hfilter]
    rw [hfinset, Finset.card_image_of_injOn]
    · simp
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact (phraseStartPos_strictMono hqs hlt ht₂.le).ne heq
      · exact (phraseStartPos_strictMono hqs hgt ht₁.le).ne heq.symm
  have htot := satSoftCount_add_phraseStarts w σ
  rw [hcount_true] at htot
  omega

/-- **Backward completeness (`arXiv:2302.02586` Section 4, lines 461–473)**:
Every truth assignment `σ` satisfying `maxSATHardClauses w` induces a valid LZ-End parsing
of `w` of size `w.length - satSoftCount w σ`. -/
theorem exists_isLZEndParsing_of_eval_hardClauses {w : List α} {σ : MaxSATVar → Bool}
    (h : (maxSATHardClauses w).eval σ = true) :
    ∃ qs : List (List α), IsLZEndParsing w qs ∧ qs.length = w.length - satSoftCount w σ := by
  have hsat := satisfiesMaxSATConstraints_of_eval_hardClauses h
  by_cases hw : w = []
  · subst hw
    have h0 := satSoftCount_add_phraseStarts ([] : List α) σ
    simp only [List.length_nil, List.range_zero, List.countP_nil, Nat.add_zero] at h0
    exact ⟨[], isLZEndParsing_nil, by simp [h0]⟩
  · have hnpos : 0 < w.length := List.length_pos_iff.mpr hw
    have hp0 : σ (.phraseStart 0) = true :=
      hsat.leftmost_start 0 hnpos ⟨hnpos, fun j hj => by omega⟩
    let starts : List ℕ := (List.range w.length).filter fun i => σ (.phraseStart i)
    have hstarts_mem : ∀ i, i ∈ starts ↔ i < w.length ∧ σ (.phraseStart i) = true := by
      intro i
      simp [starts]
    have hstarts_sorted : starts.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hstarts_ne : starts ≠ [] := List.ne_nil_of_mem ((hstarts_mem 0).mpr ⟨hnpos, hp0⟩)
    have hstarts_0 : starts[0]'(List.length_pos_iff.mpr hstarts_ne) = 0 := by
      have h0_mem : 0 ∈ starts := (hstarts_mem 0).mpr ⟨hnpos, hp0⟩
      match hst : starts, hstarts_ne, h0_mem, hstarts_sorted with
      | [], hne, _, _ => exact absurd rfl hne
      | a :: rest, _, h0m, hsort =>
        simp only [List.getElem_cons_zero]
        rcases List.mem_cons.mp h0m with rfl | hrest
        · rfl
        · have := (List.pairwise_cons.mp hsort).1 0 hrest
          omega
    let bound : ℕ → ℕ := fun t => if ht : t < starts.length then starts[t] else w.length
    have hbound_0 : bound 0 = 0 := by
      dsimp only [bound]
      split_ifs with hlt
      · exact hstarts_0
      · exact absurd (List.length_pos_iff.mpr hstarts_ne) hlt
    have hbound_end : bound starts.length = w.length := by
      dsimp only [bound]
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl _)
      · rfl
    have hbound_strict : ∀ t < starts.length, bound t < bound (t + 1) := by
      intro t ht
      dsimp only [bound]
      split_ifs with ht1
      · exact List.pairwise_iff_getElem.mp hstarts_sorted t (t + 1) ht ht1 (Nat.lt_succ_self t)
      · exact ((hstarts_mem starts[t]).mp (List.getElem_mem ht)).1
    have hbound_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → t₂ ≤ starts.length → bound t₁ ≤ bound t₂ := by
      intro t₁ t₂ hle ht₂
      induction t₂ with
      | zero =>
        have : t₁ = 0 := Nat.eq_zero_of_le_zero hle
        rw [this]
      | succ t₂ ih =>
        by_cases heq : t₁ = t₂ + 1
        · rw [heq]
        · exact (ih (by omega) (by omega)).trans (hbound_strict t₂ (by omega)).le
    have hbound_le_len : ∀ t ≤ starts.length, bound t ≤ w.length := fun t ht =>
      hbound_end ▸ hbound_mono ht (le_refl _)
    have hbound_true : ∀ t < starts.length, σ (.phraseStart (bound t)) = true := by
      intro t ht
      dsimp only [bound]
      split_ifs
      · exact ((hstarts_mem starts[t]).mp (List.getElem_mem ht)).2
    have hinterior_false : ∀ t < starts.length, ∀ u, bound t < u → u < bound (t + 1) →
        σ (.phraseStart u) = false := by
      intro t ht u hlo hhi
      by_contra hnotf
      have htrue : σ (.phraseStart u) = true := by
        cases hval : σ (.phraseStart u) with
        | false => exact absurd hval hnotf
        | true => rfl
      have hu_lt : u < w.length := Nat.lt_of_lt_of_le hhi (hbound_le_len (t + 1) ht)
      have hu_mem : u ∈ starts := (hstarts_mem u).mpr ⟨hu_lt, htrue⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hu_mem
      have hb_idx : bound idx = u := by
        dsimp only [bound]
        split_ifs
        · exact hidx_eq
      have hidx_gt : t < idx := by
        by_contra hle
        push Not at hle
        have hle_b : bound idx ≤ bound t := hbound_mono hle ht.le
        rw [hb_idx] at hle_b
        omega
      have hge_b : bound (t + 1) ≤ bound idx := hbound_mono hidx_gt hidx.le
      rw [hb_idx] at hge_b
      omega
    let qs : List (List α) :=
      (List.range starts.length).map fun t => slice w (bound t) (bound (t + 1))
    have hqs_take_flatten : ∀ m ≤ starts.length, (qs.take m).flatten = w.take (bound m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [hbound_0]
      | succ m ih =>
        intro hm
        have hm_lt : m < qs.length := by simp [qs]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
          List.flatten_append, List.flatten_singleton, ih (by omega)]
        have hq_m : qs[m]'hm_lt = slice w (bound m) (bound (m + 1)) := by simp [qs]
        rw [hq_m]
        have htake_eq : w.take (bound m) = slice w 0 (bound m) := by simp [slice]
        have htake_eq' : w.take (bound (m + 1)) = slice w 0 (bound (m + 1)) := by simp [slice]
        rw [htake_eq, htake_eq']
        exact slice_append_slice w (Nat.zero_le _) (hbound_strict m (by omega)).le
    have hqs_flatten : qs.flatten = w := by
      have := hqs_take_flatten starts.length (le_refl _)
      rwa [show starts.length = qs.length by simp [qs], List.take_length,
        show qs.length = starts.length by simp [qs], hbound_end, List.take_length] at this
    refine ⟨qs, ⟨hqs_flatten, ?_, ?_⟩, ?_⟩
    · intro q hq
      simp only [qs, List.mem_map, List.mem_range] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      intro hnil
      have hlen := congrArg List.length hnil
      have hlt := hbound_strict t ht
      have hle := hbound_le_len (t + 1) ht
      simp only [slice, List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    · intro t
      have ht : t.1 < starts.length := by simpa [qs] using t.2
      set s := bound t.1
      set e := bound (t.1 + 1) - 1
      have hs_lt_e1 : s < bound (t.1 + 1) := hbound_strict t.1 ht
      have he_eq : e + 1 = bound (t.1 + 1) := by omega
      have hs_le_e : s ≤ e := by omega
      have he_lt_w : e < w.length := by
        have := hbound_le_len (t.1 + 1) ht
        omega
      have hs_lt_w : s < w.length := Nat.lt_of_le_of_lt hs_le_e he_lt_w
      have hqt_eq : qs[t] = slice w s (e + 1) := by
        simp [qs, s, he_eq]
      by_cases hlm_e : IsLeftmostOcc w e
      · have hes : e = s := by
          by_contra hne
          have hp_false := hinterior_false t.1 ht e (by omega) (by omega)
          have hp_true := hsat.leftmost_start e he_lt_w hlm_e
          rw [hp_false] at hp_true
          exact Bool.false_ne_true hp_true
        left
        refine ⟨w[s]'hs_lt_w, ?_, ?_⟩
        · rw [hqt_eq, hes]
          simp only [slice, Nat.add_sub_cancel_left]
          rw [List.drop_eq_getElem_cons hs_lt_w]
          rfl
        · rw [hqs_take_flatten t.1 ht.le]
          rw [hes] at hlm_e
          exact (isLeftmostOcc_iff_not_mem_take.mp hlm_e).2
      · right
        have hlm_false : isLeftmostOccBool w e = false := by
          cases hval : isLeftmostOccBool w e with
          | false => rfl
          | true => exact absurd (isLeftmostOccBool_eq_true_iff.mp hval) hlm_e
        have hsum_e := hsat.singleton_or_ref e he_lt_w
        rw [hsat.leftmost_val e he_lt_w, hlm_false] at hsum_e
        simp only [Bool.toNat_false, Nat.zero_add] at hsum_e
        have hex_j : ∃ j ∈ prevMatches w e, σ (.ref e j) = true := by
          by_contra hall
          push Not at hall
          have hzero : ((prevMatches w e).map fun j => (σ (.ref e j)).toNat).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            cases hval : σ (.ref e j) with
            | false => rfl
            | true => exact absurd hval (hall j hj)
          omega
        obtain ⟨j, hj_mem, hrej⟩ := hex_j
        have hj_lt_e : j < e := ((mem_prevMatches_iff he_lt_w).mp hj_mem).1
        have hp_j1 : σ (.phraseStart (j + 1)) = true := by
          by_cases he1 : e + 1 < w.length
          · have ht1_lt : t.1 + 1 < starts.length := by
              by_contra hge
              have hteq : t.1 + 1 = starts.length := by omega
              rw [he_eq, hteq, hbound_end] at he1
              omega
            have hp_e1 : σ (.phraseStart (e + 1)) = true := by
              rw [he_eq]
              exact hbound_true (t.1 + 1) ht1_lt
            exact (hsat.copy_from_phrase_end e he_lt_w j hj_mem).1 he1 hrej hp_e1
          · exact (hsat.copy_from_phrase_end e he_lt_w j hj_mem).2 (by omega) hrej
        have hj1_le_s : j + 1 ≤ s := by
          by_contra hgt
          push Not at hgt
          have hfalse := hinterior_false t.1 ht (j + 1) hgt (by omega)
          rw [hfalse] at hp_j1
          exact Bool.false_ne_true hp_j1
        have hj1_mem : j + 1 ∈ starts := (hstarts_mem (j + 1)).mpr ⟨by omega, hp_j1⟩
        obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.mem_iff_getElem.mp hj1_mem
        have hk₁_pos : 0 < k₁ := by
          by_contra h0
          have hk0 : k₁ = 0 := by omega
          subst hk0
          rw [hstarts_0] at hk₁_eq
          omega
        have hbk₁ : bound k₁ = j + 1 := by
          dsimp only [bound]
          split_ifs
          · exact hk₁_eq
        have hk₁_le_t : k₁ ≤ t.1 := by
          by_contra hgt
          push Not at hgt
          have hlt := hbound_strict t.1 ht
          have hge : bound (t.1 + 1) ≤ bound k₁ := hbound_mono hgt hk₁.le
          rw [hbk₁] at hge
          omega
        set k := k₁ - 1
        have hk_lt_t : k < t.1 := by omega
        have hbk1 : bound (k + 1) = j + 1 := by
          have : k + 1 = k₁ := by omega
          rw [this, hbk₁]
        have hback : ∀ d ≤ e - s,
            d ≤ j ∧ σ (.ref (e - d) (j - d)) = true ∧
              w[e - d]'(by omega) = w[j - d]'(by omega) := by
          intro d
          induction d with
          | zero =>
            intro _
            refine ⟨Nat.zero_le _, by simpa using hrej, ?_⟩
            exact ((mem_prevMatches_iff he_lt_w).mp hj_mem).2.symm
          | succ d ih =>
            intro hd
            obtain ⟨hd_le_j, href_d, hweq_d⟩ := ih (by omega)
            have hed_gt_s : s < e - d := by omega
            have hed_lt_w : e - d < w.length := by omega
            have hp_ed : σ (.phraseStart (e - d)) = false :=
              hinterior_false t.1 ht (e - d) hed_gt_s (by omega)
            have hjd_mem : j - d ∈ prevMatches w (e - d) :=
              (mem_prevMatches_iff hed_lt_w).mpr ⟨by omega, hweq_d.symm⟩
            have hjd_pos : 0 < j - d := by
              by_contra h0
              have hjd0 : j - d = 0 := by omega
              have := hsat.ref_adjacent_1 (e - d) hed_lt_w (by omega) (j - d) hjd_mem
                (Or.inl hjd0) href_d
              rw [hp_ed] at this
              exact Bool.false_ne_true this
            have hweq_prev : w[j - d - 1]'(by omega) = w[e - d - 1]'(by omega) := by
              by_contra hne
              have := hsat.ref_adjacent_1 (e - d) hed_lt_w (by omega) (j - d) hjd_mem
                (Or.inr ⟨by omega, by omega, hne⟩) href_d
              rw [hp_ed] at this
              exact Bool.false_ne_true this
            have href_prev : σ (.ref (e - d - 1) (j - d - 1)) = true :=
              hsat.ref_adjacent_2 (e - d) hed_lt_w (by omega) (j - d) hjd_mem hjd_pos
                (by omega) (by omega) hweq_prev href_d hp_ed
            refine ⟨by omega, ?_, ?_⟩
            · simpa only [Nat.sub_sub] using href_prev
            · simpa only [Nat.sub_sub] using hweq_prev.symm
        have hlen_le_j1 : e + 1 - s ≤ j + 1 := by
          have := (hback (e - s) (le_refl _)).1
          omega
        refine ⟨⟨k, by simp [qs]; omega⟩, hk_lt_t, ?_⟩
        rw [hqs_take_flatten (k + 1) (by omega), hbk1, hqt_eq]
        refine ⟨w.take (j + 1 - (e + 1 - s)), ?_⟩
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, slice, List.length_drop]
          omega
        · intro idx hidx₁ hidx₂
          have hlen_pre : (w.take (j + 1 - (e + 1 - s))).length = j + 1 - (e + 1 - s) := by
            rw [List.length_take]; omega
          by_cases hleft : idx < j + 1 - (e + 1 - s)
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          · apply Option.some.inj
            rw [← List.getElem?_eq_getElem hidx₁, ← List.getElem?_eq_getElem hidx₂,
              List.getElem?_append_right (by omega), hlen_pre]
            have hidx_lt : idx < j + 1 := by
              rw [List.length_take] at hidx₂
              omega
            have hidx_s : idx - (j + 1 - (e + 1 - s)) < (slice w s (e + 1)).length := by
              simp only [slice, List.length_take, List.length_drop]
              omega
            rw [List.getElem?_eq_getElem hidx_s, List.getElem?_eq_getElem hidx₂]
            congr 1
            simp only [slice, List.getElem_take, List.getElem_drop]
            set d := e - (s + (idx - (j + 1 - (e + 1 - s))))
            have hd_le : d ≤ e - s := by omega
            have hEq := (hback d hd_le).2.2
            have h1 : e - d = s + (idx - (j + 1 - (e + 1 - s))) := by omega
            have h2 : j - d = idx := by omega
            simpa [h1, h2] using hEq
    · have htot := satSoftCount_add_phraseStarts w σ
      have hlen_starts : starts.length =
          (List.range w.length).countP (fun i => σ (.phraseStart i)) := by
        simp [starts, List.countP_eq_length_filter]
      have hlen_qs : qs.length = starts.length := by simp [qs]
      omega

/-- Exact optimization equivalence between optimal LZ-End parsing and the Partial MAX-SAT
formulation (`arXiv:2302.02586` Section 4). -/
theorem optLZEndSize_le_iff_maxSAT {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    optLZEndSize w ≤ k ↔
      ∃ σ : MaxSATVar → Bool,
        (maxSATHardClauses w).eval σ = true ∧ w.length - k ≤ satSoftCount w σ := by
  rw [optLZEndSize_le_iff]
  constructor
  · rintro ⟨qs, hqs, hlen⟩
    obtain ⟨σ, hhard, hsat⟩ := exists_assignment_of_isLZEndParsing hqs
    exact ⟨σ, hhard, by omega⟩
  · rintro ⟨σ, hhard, hsat⟩
    obtain ⟨qs, hqs, hlen⟩ := exists_isLZEndParsing_of_eval_hardClauses hhard
    exact ⟨qs, hqs, by omega⟩

/-- Non-degenerate ground witness for the Partial MAX-SAT formulation on the binary word
`[false, false, true, false, false, true]` (length `6`, valid `4`-phrase LZ-End parsing
`[[false], [false], [true], [false, false, true]]`, so at least `2` soft clauses are satisfied). -/
theorem exists_maxSAT_concrete_witness :
    ∃ σ : MaxSATVar → Bool,
      (maxSATHardClauses [false, false, true, false, false, true]).eval σ = true ∧
        2 ≤ satSoftCount [false, false, true, false, false, true] σ := by
  let w : List Bool := [false, false, true, false, false, true]
  let qs : List (List Bool) := [[false], [false], [true], [false, false, true]]
  have hqs : IsLZEndParsing w qs := by
    refine ⟨by decide, by decide, ?_⟩
    intro i
    fin_cases i
    · exact Or.inl ⟨false, rfl, by decide⟩
    · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩
    · exact Or.inl ⟨true, rfl, by decide⟩
    · exact Or.inr ⟨⟨2, by decide⟩, by decide, by decide⟩
  have hopt : optLZEndSize w ≤ 4 := optLZEndSize_le_of_isLZEndParsing hqs
  exact (optLZEndSize_le_iff_maxSAT (w := w) (k := 4) (by decide)).mp hopt

end Correctness

end Papers.arxiv_2302_02586
