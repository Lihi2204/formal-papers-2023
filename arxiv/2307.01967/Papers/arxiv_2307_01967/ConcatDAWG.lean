module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.Defs

import Mathlib.Data.List.TakeDrop

/-!
# Unique End-Markers, Concatenation, and Spine Pruning for `DAWG(𝒮)`

Formalizes the mathematical core of Theorem 1 (`theo:dawg_construction`, `main.tex:419-475`):
given a family `𝒮 = {S_0, …, S_{k-1}}` with unique end-markers `#_0, …, #_{k-1}` and its
concatenation `T = S_0 ⋯ S_{k-1}`, proves Equation (1) (`main.tex:435-439`), node-equivalence
preservation (`main.tex:440-443`), and exact spine-pruning correspondence between `DAWG(T)` and
`DAWG(𝒮)` (`main.tex:445-471`).

## Main definitions

* `Papers.arxiv_2307_01967.HasUniqueEndMarkers`: unique terminal end-markers `#_i` per string.
* `Papers.arxiv_2307_01967.concatStrings`, `stringOffset`: concatenation `T = S_0 ⋯ S_{k-1}`
  and starting offsets `|S_0 ⋯ S_{i-1}|`.
* `Papers.arxiv_2307_01967.NoInternalSep`: strings free of internal end-markers.

## Main results

* `endPos_concat_iff`: Equation (1) relating `End_Pos_𝒮(w)` and `End_Pos_T(w)`.
* `endPos_eq_iff_concat`: `[w]_𝒮 = [u]_𝒮 ↔ [w]_T = [u]_T` for all `w, u ∈ Substr(𝒮)`.
* `spine_pruning_path_iff`: removing outgoing edges from separator sink nodes `[#_i]_T` retains
  precisely the paths spelling `Substr(𝒮)`.
-/

public section

namespace Papers.arxiv_2307_01967

variable {α : Type*} {k : ℕ}

/-- Each string `S i` terminates with a unique end-marker `sep i` that does not occur anywhere
else in any string of the family `S` (`main.tex:402-405`). -/
structure HasUniqueEndMarkers (S : Fin k → List α) (sep : Fin k → α) : Prop where
  /-- Each `S i` ends with `sep i`. -/
  ends_with : ∀ i, ∃ body, S i = body ++ [sep i]
  /-- `sep i` occurs only at the very last position of `S i` and nowhere in any `S j`. -/
  unique_occ : ∀ i j (pos : ℕ) (hpos : pos < (S j).length),
    (S j)[pos] = sep i → j = i ∧ pos + 1 = (S i).length

/-- Concatenation `T = S_0 ⋯ S_{k-1}` of the string family (`main.tex:426`). -/
def concatStrings (S : Fin k → List α) : List α :=
  (List.finRange k).flatMap S

/-- Offset `|S_0| + ⋯ + |S_{i-1}|` of string `S i` inside `concatStrings S`. -/
def stringOffset (S : Fin k → List α) (i : Fin k) : ℕ :=
  ((List.finRange k).take i.val).foldl (fun acc r => acc + (S r).length) 0

private theorem flatMap_length_eq_foldl {β : Type*} (f : β → List α) (l : List β) (acc : ℕ) :
    l.foldl (fun a x => a + (f x).length) acc = acc + (l.flatMap f).length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, ih]
    omega

theorem stringOffset_eq_length_take (S : Fin k → List α) (i : Fin k) :
    stringOffset S i = (((List.finRange k).take i.val).flatMap S).length := by
  simpa [stringOffset] using flatMap_length_eq_foldl S ((List.finRange k).take i.val) 0

theorem concatStrings_split (S : Fin k → List α) (i : Fin k) :
    concatStrings S =
      ((List.finRange k).take i.val).flatMap S ++ S i ++
      ((List.finRange k).drop (i.val + 1)).flatMap S := by
  have hfr : List.finRange k =
      (List.finRange k).take i.val ++ [i] ++ (List.finRange k).drop (i.val + 1) := by
    have hi : i.val < (List.finRange k).length := by simp
    have hget : (List.finRange k)[i.val] = i := List.getElem_finRange hi
    rw [List.append_assoc, List.singleton_append]
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange k)]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hi), hget]
  unfold concatStrings
  conv_lhs => rw [hfr]
  simp [List.flatMap_append, List.append_assoc]

theorem length_concatStrings (S : Fin k → List α) :
    (concatStrings S).length = totalLen S := by
  rw [totalLen_eq_sum]
  unfold concatStrings
  rw [List.length_flatMap]
  have hnd : (List.finRange k).Nodup := List.nodup_finRange k
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext i
  simp

theorem stringOffset_add_length_le (S : Fin k → List α) (i : Fin k) :
    stringOffset S i + (S i).length ≤ (concatStrings S).length := by
  rw [concatStrings_split S i, stringOffset_eq_length_take]
  simp only [List.length_append]
  omega

theorem getElem_concatStrings_at (S : Fin k → List α) (i : Fin k) {p : ℕ} (hp : p < (S i).length) :
    (concatStrings S)[stringOffset S i + p]'(by
      have := stringOffset_add_length_le S i; omega) = (S i)[p] := by
  have hsplit := concatStrings_split S i
  have hpre_len : (((List.finRange k).take i.val).flatMap S).length = stringOffset S i :=
    (stringOffset_eq_length_take S i).symm
  have h1 : (concatStrings S)[stringOffset S i + p]'(by
      have := stringOffset_add_length_le S i; omega) =
      (((List.finRange k).take i.val).flatMap S ++ S i ++
        ((List.finRange k).drop (i.val + 1)).flatMap S)[stringOffset S i + p]'(by
      rw [← hsplit]; have := stringOffset_add_length_le S i; omega) := by
    congr 1
  rw [h1, List.getElem_append_left (by simp only [List.length_append, hpre_len]; omega),
    List.getElem_append_right (by omega)]
  simp [hpre_len]

theorem concatStrings_locate (S : Fin k → List α) {pos : ℕ}
    (hpos : pos < (concatStrings S).length) :
    ∃! p : Fin k × ℕ, p.2 < (S p.1).length ∧ stringOffset S p.1 + p.2 = pos := by
  have hex : ∃ p : Fin k × ℕ, p.2 < (S p.1).length ∧ stringOffset S p.1 + p.2 = pos := by
    suffices ∀ m (hm : m ≤ k) (q : ℕ),
        q < (((List.finRange k).take m).flatMap S).length →
        ∃ (i : Fin k) (r : ℕ), i.val < m ∧ r < (S i).length ∧ stringOffset S i + r = q by
      have hfull : (List.finRange k).take k = List.finRange k := List.take_of_length_le (by simp)
      obtain ⟨i, r, _, hr, hsum⟩ := this k le_rfl pos (by simpa [concatStrings, hfull] using hpos)
      exact ⟨(i, r), hr, hsum⟩
    intro m hm
    induction m with
    | zero => intro q hq; simp at hq
    | succ m ih =>
      intro q hq
      have hmt : (List.finRange k).take (m + 1) =
          (List.finRange k).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [hmt, List.flatMap_append, List.flatMap_singleton, List.length_append] at hq
      by_cases hlt : q < (((List.finRange k).take m).flatMap S).length
      · obtain ⟨i, r, him, hr, hsum⟩ := ih (by omega) q hlt
        exact ⟨i, r, by omega, hr, hsum⟩
      · refine ⟨⟨m, hm⟩, q - (((List.finRange k).take m).flatMap S).length, Nat.lt_succ_self m,
          by omega, ?_⟩
        rw [stringOffset_eq_length_take]
        dsimp only
        omega
  obtain ⟨⟨i, r⟩, hr, hsum⟩ := hex
  dsimp only at hr hsum
  refine ⟨(i, r), ⟨hr, hsum⟩, fun ⟨i', r'⟩ ⟨hr', hsum'⟩ => ?_⟩
  dsimp only at hr' hsum'
  have hi_eq : i' = i := by
    by_contra hne
    have hlt_or : i'.val < i.val ∨ i.val < i'.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    have hstep : ∀ a b : Fin k, a.val < b.val →
        stringOffset S a + (S a).length ≤ stringOffset S b := by
      intro a b hab
      rw [stringOffset_eq_length_take, stringOffset_eq_length_take]
      have hsub : (List.finRange k).take b.val =
          (List.finRange k).take a.val ++ [a] ++
            ((List.finRange k).drop (a.val + 1)).take (b.val - (a.val + 1)) := by
        have h1 := List.take_add (l := List.finRange k) (i := a.val) (j := b.val - a.val)
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hab)] at h1
        rw [h1]
        have h2 := List.take_add (l := (List.finRange k).drop a.val) (i := 1)
          (j := b.val - a.val - 1)
        rw [show 1 + (b.val - a.val - 1) = b.val - a.val by omega] at h2
        rw [h2, List.drop_drop, List.append_assoc]
        congr 1
        have ha_lt : a.val < (List.finRange k).length := by simp
        have htake1 : ((List.finRange k).drop a.val).take 1 = [a] := by
          rw [← List.cons_getElem_drop_succ (h := ha_lt)]
          simp
        rw [htake1, show b.val - a.val - 1 = b.val - (a.val + 1) by omega]
      rw [hsub]
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]
      omega
    rcases hlt_or with h1 | h2
    · have := hstep i' i h1; omega
    · have := hstep i i' h2; omega
  subst hi_eq
  ext
  · rfl
  · dsimp only; omega

/-- A string `w` contains no end-marker `sep i` strictly before its last character. -/
def NoInternalSep (sep : Fin k → α) (w : List α) : Prop :=
  ∀ i, sep i ∉ w.dropLast

theorem noInternalSep_of_infix {S : Fin k → List α} {sep : Fin k → α}
    (hsep : HasUniqueEndMarkers S sep) {i : Fin k} {w : List α} (hw : w <:+: S i) :
    NoInternalSep sep w := by
  intro r hr
  obtain ⟨p, t, hpt⟩ := hw
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hr
  have hdl_len : w.dropLast.length = w.length - 1 := List.length_dropLast
  have hq_w : q < w.length := by omega
  have hq_last : q + 1 < w.length := by omega
  have hchar : (S i)[p.length + q]'(by
      rw [← hpt]; simp only [List.length_append]; omega) = sep r := by
    have h1 : (p ++ w ++ t)[p.length + q]'(by simp only [List.length_append]; omega) = w[q] := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp
    have h2 : w[q] = w.dropLast[q] := (List.getElem_dropLast hq_lt).symm
    have h3 : (S i)[p.length + q]'(by rw [← hpt]; simp only [List.length_append]; omega) =
        (p ++ w ++ t)[p.length + q]'(by simp only [List.length_append]; omega) := by
      simp only [← hpt]
    exact h3.trans (h1.trans (h2.trans hq_eq))
  have huniq := hsep.unique_occ r i (p.length + q)
    (by rw [← hpt]; simp only [List.length_append]; omega) hchar
  have hlen : (S i).length = p.length + w.length + t.length := by
    rw [← hpt]; simp only [List.length_append]
  rw [huniq.1] at hlen
  omega

/-- **Equation (1) (`main.tex:435-439`)**: for any nonempty `w ∈ Substr(𝒮)` under unique
end-markers, the offset map `(i, j) ↦ stringOffset S i + j` maps `End_Pos_𝒮(w)` bijectively onto
the ending positions of `w` in the concatenated string `T = S_0 ⋯ S_{k-1}`. -/
theorem endPos_concat_iff {S : Fin k → List α} {sep : Fin k → α}
    (hsep : HasUniqueEndMarkers S sep) {w : List α} (hw : w ≠ []) (hno : NoInternalSep sep w)
    {e : ℕ} :
    ((0 : Fin 1), e) ∈ endPos ![concatStrings S] w ↔
      ∃ i j, (i, j) ∈ endPos S w ∧ stringOffset S i + j = e := by
  have hsingle : (![concatStrings S] : Fin 1 → List α) 0 = concatStrings S := rfl
  constructor
  · intro he
    obtain ⟨he_le, hsuf⟩ := mem_endPos_iff.mp he
    dsimp only at he_le hsuf
    rw [hsingle] at he_le hsuf
    have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
    have he_pos : 0 < e := by
      have := hsuf.length_le
      rw [List.length_take] at this
      omega
    obtain ⟨⟨i, p⟩, ⟨hp_lt, hp_sum⟩, _⟩ := concatStrings_locate S (pos := e - 1) (by omega)
    dsimp only at hp_lt hp_sum
    have hw_le_p1 : w.length ≤ p + 1 := by
      by_contra hgt
      push Not at hgt
      have hoff_pos : 0 < stringOffset S i := by
        have := hsuf.length_le
        rw [List.length_take] at this
        omega
      obtain ⟨⟨r, q⟩, ⟨hq_lt, hq_sum⟩, _⟩ :=
        concatStrings_locate S (pos := stringOffset S i - 1) (by
          have := stringOffset_add_length_le S i; omega)
      dsimp only at hq_lt hq_sum
      have hq_end : q + 1 = (S r).length := by
        by_contra hne
        have hlt' : q + 1 < (S r).length := by omega
        have heq_pos : stringOffset S r + (q + 1) = stringOffset S i := by omega
        have hi0_lt : 0 < (S i).length := by omega
        obtain ⟨_, _, huniq⟩ := concatStrings_locate S (pos := stringOffset S i) (by
          have := stringOffset_add_length_le S i; omega)
        have h1 := huniq (r, q + 1) ⟨hlt', heq_pos⟩
        have h2 := huniq (i, 0) ⟨hi0_lt, by simp⟩
        have hpair : (r, q + 1) = (i, 0) := h1.trans h2.symm
        cases hpair
      obtain ⟨body, hSr⟩ := hsep.ends_with r
      have hsep_char : (S r)[q] = sep r := by
        have hlen_r : (S r).length = body.length + 1 := by rw [hSr]; simp
        have hqb : q = body.length := by omega
        have h1 : (S r)[q] = (body ++ [sep r])[q]'(by rw [← hSr]; exact hq_lt) := by
          simp only [← hSr]
        rw [h1]; subst hqb; simp
      have hT_char : (concatStrings S)[stringOffset S i - 1]'(by
          have := stringOffset_add_length_le S i; omega) = sep r := by
        have h := getElem_concatStrings_at S r hq_lt
        have hidx : stringOffset S r + q = stringOffset S i - 1 := hq_sum
        simpa only [hidx] using h.trans hsep_char
      let d := (stringOffset S i - 1) - (e - w.length)
      have hd_lt : d < w.dropLast.length := by
        rw [List.length_dropLast]
        have := hsuf.length_le; rw [List.length_take] at this
        omega
      have hw_d : w[d]'(by rw [List.length_dropLast] at hd_lt; omega) = sep r := by
        obtain ⟨pref, hpref⟩ := hsuf
        have hpref_len : pref.length = e - w.length := by
          have := congrArg List.length hpref
          simp only [List.length_append, List.length_take] at this
          omega
        have hget1 : ((concatStrings S).take e)[pref.length + d]'(by
            rw [← hpref]; simp only [List.length_append]
            rw [List.length_dropLast] at hd_lt; omega) =
            w[d]'(by rw [List.length_dropLast] at hd_lt; omega) := by
          simp [← hpref]
        rw [List.getElem_take] at hget1
        have hidx_eq : pref.length + d = stringOffset S i - 1 := by omega
        simpa [hidx_eq, hT_char] using hget1.symm
      have hmem_dl : sep r ∈ w.dropLast := by
        rw [← hw_d, ← List.getElem_dropLast hd_lt]
        exact List.getElem_mem hd_lt
      exact hno r hmem_dl
    refine ⟨i, p + 1, mem_endPos_iff.mpr ⟨by dsimp only; omega, ?_⟩, by omega⟩
    dsimp only
    obtain ⟨pref, hpref⟩ := hsuf
    have hpref_len : pref.length = e - w.length := by
      have := congrArg List.length hpref
      simp only [List.length_append, List.length_take] at this
      omega
    refine ⟨(S i).take (p + 1 - w.length), ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take]
      omega
    · intro m hm₁ hm₂
      rw [List.getElem_take]
      by_cases hlt : m < p + 1 - w.length
      · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
        have hlen_t : ((S i).take (p + 1 - w.length)).length = p + 1 - w.length := by
          rw [List.length_take]; omega
        simp only [hlen_t]
        have hd_lt : m - (p + 1 - w.length) < w.length := by
          simp only [List.length_take] at hm₂; omega
        have hget_w : ((concatStrings S).take e)[pref.length + (m - (p + 1 - w.length))]'(by
            rw [← hpref]; simp only [List.length_append]; omega) = w[m - (p + 1 - w.length)] := by
          simp [← hpref]
        rw [List.getElem_take] at hget_w
        rw [← hget_w]
        have hm_lt : m < (S i).length := by simp only [List.length_take] at hm₂; omega
        have hT := getElem_concatStrings_at S i hm_lt
        have hidx : pref.length + (m - (p + 1 - w.length)) = stringOffset S i + m := by omega
        simpa [hidx] using hT
  · rintro ⟨i, j, hij, rfl⟩
    obtain ⟨hj_le, hsuf⟩ := mem_endPos_iff.mp hij
    dsimp only at hj_le hsuf
    rw [mem_endPos_iff]
    dsimp only
    rw [hsingle]
    have hoff_le := stringOffset_add_length_le S i
    refine ⟨by omega, ?_⟩
    have hsplit := concatStrings_split S i
    have hoff := stringOffset_eq_length_take S i
    have htake : (concatStrings S).take (stringOffset S i + j) =
        ((List.finRange k).take i.val).flatMap S ++ (S i).take j := by
      rw [hsplit, List.append_assoc, hoff, List.take_add, List.take_left, List.drop_left,
        List.take_append_of_le_length hj_le]
    rw [htake]
    exact hsuf.trans (List.suffix_append _ _)

private theorem endPos_concat_at_offset {S : Fin k → List α} {sep : Fin k → α}
    (hsep : HasUniqueEndMarkers S sep) {v : List α} (hv0 : v ≠ []) (hnov : NoInternalSep sep v)
    {i : Fin k} {j : ℕ} (hj_pos : 0 < j) (hj_le : j ≤ (S i).length) :
    (i, j) ∈ endPos S v ↔
      ((0 : Fin 1), stringOffset S i + j) ∈ endPos ![concatStrings S] v := by
  rw [endPos_concat_iff hsep hv0 hnov]
  constructor
  · intro h; exact ⟨i, j, h, rfl⟩
  · rintro ⟨i', j', h', hsum⟩
    obtain ⟨hj'_le, hsuf'⟩ := mem_endPos_iff.mp h'
    dsimp only at hj'_le hsuf'
    have hj'_pos : 0 < j' := by
      have h1 := hsuf'.length_le; rw [List.length_take] at h1
      have h2 := List.length_pos_of_ne_nil hv0; omega
    obtain ⟨_, _, huniq⟩ := concatStrings_locate S (pos := stringOffset S i + (j - 1))
      (by have := stringOffset_add_length_le S i; omega)
    have hpair : (i, j - 1) = (i', j' - 1) :=
      (huniq (i, j - 1) ⟨by dsimp only; omega, rfl⟩).trans
        (huniq (i', j' - 1) ⟨by dsimp only; omega, by dsimp only; omega⟩).symm
    rcases Prod.mk.inj hpair with ⟨rfl, hj_eq⟩
    have : j = j' := by omega
    subst this; exact h'

/-- **Node-equivalence preservation (`main.tex:440-443`)**: under unique end-markers, two substrings
`w, u ∈ Substr(𝒮)` are equivalent in `DAWG(𝒮)` iff they are equivalent in `DAWG(T)`. -/
theorem endPos_eq_iff_concat [Nonempty (Fin k)] {S : Fin k → List α} {sep : Fin k → α}
    (hsep : HasUniqueEndMarkers S sep) {w u : List α}
    (hw : w ∈ substrSetFamily S) (hu : u ∈ substrSetFamily S) :
    endPos S w = endPos S u ↔ endPos ![concatStrings S] w = endPos ![concatStrings S] u := by
  by_cases hw0 : w = []
  · subst hw0
    by_cases hu0 : u = []
    · subst hu0; simp
    · constructor
      · intro h; exact absurd h.symm (endPos_ne_endPos_nil hu0)
      · intro h; exact absurd h.symm (endPos_ne_endPos_nil hu0)
  · by_cases hu0 : u = []
    · subst hu0
      constructor
      · intro h; exact absurd h (endPos_ne_endPos_nil hw0)
      · intro h; exact absurd h (endPos_ne_endPos_nil hw0)
    · obtain ⟨iw, hiw⟩ := mem_substrSetFamily_iff_exists.mp hw
      obtain ⟨iu, hiu⟩ := mem_substrSetFamily_iff_exists.mp hu
      have hnow := noInternalSep_of_infix hsep hiw
      have hnou := noInternalSep_of_infix hsep hiu
      constructor
      · intro heq
        ext ⟨z, e⟩
        have hz : z = 0 := Fin.eq_zero z
        subst hz
        rw [endPos_concat_iff hsep hw0 hnow, endPos_concat_iff hsep hu0 hnou, heq]
      · intro heq
        ext ⟨i, j⟩
        by_cases hj_range : 0 < j ∧ j ≤ (S i).length
        · rw [endPos_concat_at_offset hsep hw0 hnow hj_range.1 hj_range.2,
            endPos_concat_at_offset hsep hu0 hnou hj_range.1 hj_range.2, heq]
        · have hw_not : (i, j) ∉ endPos S w := by
            intro h
            obtain ⟨h1, h2⟩ := mem_endPos_iff.mp h
            dsimp only at h1 h2
            have h2' := h2.length_le
            rw [List.length_take] at h2'
            have h3 := List.length_pos_of_ne_nil hw0
            omega
          have hu_not : (i, j) ∉ endPos S u := by
            intro h
            obtain ⟨h1, h2⟩ := mem_endPos_iff.mp h
            dsimp only at h1 h2
            have h2' := h2.length_le
            rw [List.length_take] at h2'
            have h3 := List.length_pos_of_ne_nil hu0
            omega
          simp [hw_not, hu_not]

/-- A substring `w` of `T = concatStrings S` lies in `Substr(𝒮)` iff it contains no end-marker
`sep i` strictly before its last character (`main.tex:445-462`). -/
theorem mem_substrSetFamily_iff_concat_noInternalSep [Nonempty (Fin k)] {S : Fin k → List α}
    {sep : Fin k → α} (hsep : HasUniqueEndMarkers S sep) {w : List α} :
    w ∈ substrSetFamily S ↔ w <:+: concatStrings S ∧ NoInternalSep sep w := by
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp hw
    refine ⟨?_, noInternalSep_of_infix hsep hi⟩
    have hSi : S i <:+: concatStrings S :=
      ⟨((List.finRange k).take i.val).flatMap S,
       ((List.finRange k).drop (i.val + 1)).flatMap S, (concatStrings_split S i).symm⟩
    exact hi.trans hSi
  · rintro ⟨hwT, hno⟩
    by_cases hw0 : w = []
    · subst hw0; exact nil_mem_substrSetFamily S
    · obtain ⟨e, he⟩ := (infix_iff_exists_endPos (S := ![concatStrings S]) (i := 0)).mp hwT
      obtain ⟨i, j, hij, _⟩ := (endPos_concat_iff hsep hw0 hno).mp he
      exact mem_substrSetFamily_iff.mpr (Or.inr ⟨i, infix_iff_exists_endPos.mpr ⟨j, hij⟩⟩)

/-- **Spine-pruning theorem (`main.tex:445-471`)**:
In `DAWG(T)` for `T = concatStrings S`, deleting the outgoing edges of the separator sink nodes
`{[sep i]_T | i : Fin k}` yields precisely the paths spelling strings in `Substr(𝒮)`. -/
theorem spine_pruning_path_iff [Nonempty (Fin k)] {S : Fin k → List α} {sep : Fin k → α}
    (hsep : HasUniqueEndMarkers S sep) {w : List α} :
    w ∈ substrSetFamily S ↔
      w <:+: concatStrings S ∧
      ∀ p b, p ++ [b] <:+: w →
        ∀ i, endPosClass ![concatStrings S] p ≠ endPosClass ![concatStrings S] [sep i] := by
  rw [mem_substrSetFamily_iff_concat_noInternalSep hsep]
  refine ⟨fun ⟨hwT, hno⟩ => ⟨hwT, fun p b hpb i heq => ?_⟩,
    fun ⟨hwT, hall⟩ => ⟨hwT, fun i hi => ?_⟩⟩
  · have hsep_inf : [sep i] <:+: concatStrings S := by
      obtain ⟨body, hSi⟩ := hsep.ends_with i
      have h1 : [sep i] <:+: S i := ⟨body, [], by simp [hSi]⟩
      have h2 : S i <:+: concatStrings S :=
        ⟨((List.finRange k).take i.val).flatMap S,
         ((List.finRange k).drop (i.val + 1)).flatMap S, (concatStrings_split S i).symm⟩
      exact h1.trans h2
    have hp_eq : endPos ![concatStrings S] p = endPos ![concatStrings S] [sep i] :=
      endPosClass_eq_iff.mp heq
    have hp_ne : p ≠ [] := by
      intro hnil; subst hnil
      exact endPos_ne_endPos_nil (List.cons_ne_nil (sep i) []) hp_eq.symm
    have hse_suf : [sep i] <:+ p := by
      have hsep_mem : [sep i] ∈ substrSetFamily ![concatStrings S] :=
        mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1), hsep_inf⟩)
      rcases suffix_or_suffix_of_endPos_eq hsep_mem hp_eq.symm with h | h
      · exact h
      · have hlen := h.length_le
        have hpos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
        have heq1 : p.length = 1 := by simp at hlen; omega
        have heq_p := eq_of_endPos_eq_of_length_eq hsep_mem hp_eq.symm (by simp [heq1])
        rw [heq_p]
    have hmem_p : sep i ∈ p := hse_suf.subset (by simp)
    obtain ⟨s, t, hst⟩ := hpb
    have hmem_dl : sep i ∈ w.dropLast := by
      have hw_eq : w = (s ++ p) ++ ([b] ++ t) := by rw [← hst]; simp [List.append_assoc]
      rw [hw_eq, List.dropLast_append_of_ne_nil (by simp)]
      exact List.mem_append_left _ (List.mem_append_right s hmem_p)
    exact hno i hmem_dl
  · obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hi
    have hq1 : q + 1 < w.length := by rw [List.length_dropLast] at hq_lt; omega
    let p := w.take (q + 1)
    let b := w[q + 1]
    have hpb : p ++ [b] <:+: w := by
      refine ⟨[], w.drop (q + 2), ?_⟩
      simp only [List.nil_append, p, b]
      rw [← List.take_succ_eq_append_getElem hq1, List.take_append_drop]
    have hp_inf : p <:+: concatStrings S := (List.take_prefix (q + 1) w).isInfix.trans hwT
    have hp_suf : [sep i] <:+ p := by
      refine ⟨w.take q, ?_⟩
      have hget : w[q] = sep i := (List.getElem_dropLast hq_lt).symm.trans hq_eq
      simp only [p]
      rw [List.take_succ_eq_append_getElem (by omega), hget]
    have hsep_unique : ∀ e₁ e₂,
        ((0 : Fin 1), e₁) ∈ endPos ![concatStrings S] [sep i] →
        ((0 : Fin 1), e₂) ∈ endPos ![concatStrings S] [sep i] → e₁ = e₂ := by
      intro e₁ e₂ h₁ h₂
      have get_pos : ∀ e, ((0 : Fin 1), e) ∈ endPos ![concatStrings S] [sep i] →
          e = stringOffset S i + (S i).length := by
        intro e he
        obtain ⟨he_le, he_suf⟩ := mem_endPos_iff.mp he
        dsimp only at he_le he_suf
        have he_le' : e ≤ (concatStrings S).length := he_le
        have he_suf' : [sep i] <:+ (concatStrings S).take e := he_suf
        have he_pos : 0 < e := by
          have := he_suf'.length_le; rw [List.length_take] at this; simp at this; omega
        obtain ⟨⟨j, r⟩, ⟨hr_lt, hr_sum⟩, _⟩ := concatStrings_locate S (pos := e - 1) (by omega)
        dsimp only at hr_lt hr_sum
        have hT_eq : (concatStrings S)[e - 1]'(by omega) = sep i := by
          obtain ⟨pref, hpref⟩ := he_suf'
          have hget : (pref ++ [sep i]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) =
              ((concatStrings S).take e).getLast
                (by rw [← hpref]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)) := by
            simp only [hpref]
          rw [List.getLast_append_singleton, List.getLast_eq_getElem] at hget
          have hmin : min e (concatStrings S).length = e := Nat.min_eq_left he_le'
          have hget' : ((concatStrings S).take e)[e - 1]'(by rw [List.length_take]; omega) =
              sep i := by
            simpa [List.length_take, hmin] using hget.symm
          simpa [List.getElem_take] using hget'
        have hSj : (S j)[r] = sep i := by
          have h := getElem_concatStrings_at S j hr_lt
          have h1 : (concatStrings S)[stringOffset S j + r]'(by
              have := stringOffset_add_length_le S j; omega) = sep i := by
            simpa only [hr_sum] using hT_eq
          exact h.symm.trans h1
        obtain ⟨rfl, hr_end⟩ := hsep.unique_occ i j r hr_lt hSj
        omega
      exact (get_pos e₁ h₁).trans (get_pos e₂ h₂).symm
    have hp_endPos : endPos ![concatStrings S] p = endPos ![concatStrings S] [sep i] := by
      apply Set.Subset.antisymm
      · exact mem_endPos_of_suffix hp_suf
      · intro ⟨z, e⟩ he
        have hz : z = 0 := Fin.eq_zero z
        subst hz
        obtain ⟨e₀, he₀⟩ := (infix_iff_exists_endPos (S := ![concatStrings S]) (i := 0)).mp hp_inf
        have he₀' : ((0 : Fin 1), e₀) ∈ endPos ![concatStrings S] [sep i] :=
          mem_endPos_of_suffix hp_suf he₀
        have he_eq : e = e₀ := hsep_unique e e₀ he he₀'
        exact he_eq ▸ he₀
    exact hall p b hpb i (endPosClass_eq_iff.mpr hp_endPos)

end Papers.arxiv_2307_01967
