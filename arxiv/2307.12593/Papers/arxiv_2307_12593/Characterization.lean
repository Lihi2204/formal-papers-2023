module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.FimmelStructure
public import Mathlib.Algebra.Group.Even

import Mathlib.Tactic.Linarith

/-!
# Containment of Maximal Non-Overlapping Codes in $\mathcal{M}_{q,n}$ and Duality

This module formalizes Proposition 5 (`lines 401–431`, unlabelled) of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v1`), showing that every maximal non-overlapping code of length `n ≥ 3` over a
finite alphabet of size `q ≥ 2` lies in $\mathcal{M}_{q,n}$, together with prefix/suffix
characterization lemmas for $\mathcal{M}_{q,n}$.

## Main declarations

- `Papers.arxiv_2307_12593.canonicalFimmelPair`,
  `Papers.arxiv_2307_12593.canonicalFimmelLeft`,
  `Papers.arxiv_2307_12593.canonicalFimmelRight`: the canonical partition sequence `(L_i, R_i)`
  induced by the prefixes of a code `X`.
- `Papers.arxiv_2307_12593.IsMaximalNonOverlappingCode.inFimmelClass`: Proposition 5 proving
  every maximal non-overlapping code of length `n ≥ 3` over an alphabet of size `q ≥ 2` lies in
  $\mathcal{M}_{q,n}$.
- `Papers.arxiv_2307_12593.IsPrefixInCode`, `Papers.arxiv_2307_12593.IsSuffixInCode`,
  `Papers.arxiv_2307_12593.IsFimmelMaximalityCondition`: the prefix/suffix predicates and
  conditions (i)–(iv) of Theorem 3.

## Source correspondence

- `main.tex`:
  - Proposition 5 (`lines 401–431`, unlabelled) — `canonicalFimmelPair`,
    `IsMaximalNonOverlappingCode.inFimmelClass`.
  - Theorem 3 setup (`lines 433–439`) —
    `IsFimmelMaximalityCondition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_iff_no_proper_prefix_suffix
  nonOverlappingWords_self_iff_isBifixFree IsNonOverlappingCode isNonOverlappingCode_def
  IsMaximalNonOverlappingCode isMaximalNonOverlappingCode_def
  isMaximalNonOverlappingCode_iff_forall_insert IsMaximumNonOverlappingCode
  wordConcat wordConcat_def mem_wordConcat_iff card_wordConcat_of_length_eq
  wordSetPow wordSetPow_zero wordSetPow_succ card_wordSetPow_of_length_eq)

section MaximalInFimmelClass

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The canonical pair `(L_i, R_i)` defined recursively from a code `X` by taking `L_i` to be
those words in the level-`i` concatenation pool that occur as prefixes of words in `X`. -/
def canonicalFimmelPair (X : Finset (List α)) : ℕ → Finset (List α) × Finset (List α)
  | 0 => (∅, ∅)
  | 1 =>
      let pool := List.wordsOfLength α 1
      let L := pool.filter (fun u ↦ ∃ w ∈ X, u <+: w)
      (L, pool \ L)
  | i + 2 =>
      let pool := (Finset.Icc 1 (i + 1)).attach.biUnion fun ⟨j, _⟩ ↦
        wordConcat (canonicalFimmelPair X j).1 (canonicalFimmelPair X (i + 2 - j)).2
      let L := pool.filter (fun u ↦ ∃ w ∈ X, u <+: w)
      (L, pool \ L)
termination_by i => i
decreasing_by
  all_goals
    simp_wf
    have := Finset.mem_Icc.mp ‹_›
    omega

/-- The left sequence `L_i` of `canonicalFimmelPair X`. -/
def canonicalFimmelLeft (X : Finset (List α)) (i : ℕ) : Finset (List α) :=
  (canonicalFimmelPair X i).1

/-- The right sequence `R_i` of `canonicalFimmelPair X`. -/
def canonicalFimmelRight (X : Finset (List α)) (i : ℕ) : Finset (List α) :=
  (canonicalFimmelPair X i).2

lemma canonicalFimmelLeft_one (X : Finset (List α)) :
    canonicalFimmelLeft X 1 = (List.wordsOfLength α 1).filter (fun u ↦ ∃ w ∈ X, u <+: w) := by
  simp [canonicalFimmelLeft, canonicalFimmelPair]

lemma canonicalFimmelRight_one (X : Finset (List α)) :
    canonicalFimmelRight X 1 = List.wordsOfLength α 1 \ canonicalFimmelLeft X 1 := by
  simp [canonicalFimmelRight, canonicalFimmelLeft, canonicalFimmelPair]

lemma canonicalFimmelLeft_of_two_le (X : Finset (List α)) {i : ℕ} (hi : 2 ≤ i) :
    canonicalFimmelLeft X i =
      ((Finset.Icc 1 (i - 1)).biUnion fun j ↦
        wordConcat (canonicalFimmelLeft X j) (canonicalFimmelRight X (i - j))).filter
        (fun u ↦ ∃ w ∈ X, u <+: w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 m]
  simp only [canonicalFimmelLeft, canonicalFimmelRight, canonicalFimmelPair]
  congr 1
  ext w
  simp

lemma canonicalFimmelRight_of_two_le (X : Finset (List α)) {i : ℕ} (hi : 2 ≤ i) :
    canonicalFimmelRight X i =
      ((Finset.Icc 1 (i - 1)).biUnion fun j ↦
        wordConcat (canonicalFimmelLeft X j) (canonicalFimmelRight X (i - j))) \
        canonicalFimmelLeft X i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 m]
  simp only [canonicalFimmelRight, canonicalFimmelLeft, canonicalFimmelPair]
  congr 1
  ext w
  simp

omit [DecidableEq α] in
private lemma nonempty_of_isMaximalNonOverlappingCode {n : ℕ} (hn : 3 ≤ n)
    (hq : 2 ≤ Fintype.card α) {X : Finset (List α)} (hX : IsMaximalNonOverlappingCode n X) :
    X.Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_lt_of_le Nat.one_lt_two hq)
  let w : List α := a :: List.replicate (n - 1) b
  have hwlen : w.length = n := by simp [w]; omega
  have hww : NonOverlappingWords w w := by
    intro k hk
    rw [Finset.mem_Ico, hwlen] at hk
    have hdrop : w.drop (n - k) = List.replicate k b := by
      cases hk0 : n - k with
      | zero => omega
      | succ m =>
          simp only [w, List.drop_succ_cons, List.drop_replicate]
          congr 1
          omega
    have htake0 : (w.take k)[0]? = some a := by
      rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      rfl
    have hdrop0 : (w.drop (w.length - k))[0]? = some b := by
      rw [hwlen, hdrop, List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    refine ⟨fun heq ↦ hab (Option.some.inj (hdrop0.symm.trans (heq ▸ htake0))).symm,
      fun heq ↦ hab (Option.some.inj (hdrop0.symm.trans (heq ▸ htake0))).symm⟩
  have hno := (isMaximalNonOverlappingCode_iff_forall_insert.mp hX).2 w hwlen (by simp)
  exact hno ⟨hww, fun c hc ↦ by simp at hc⟩

private lemma canonicalFimmelSeq_isFimmelPartitionSeq {n : ℕ} (hn : 3 ≤ n)
    (hq : 2 ≤ Fintype.card α) {X : Finset (List α)} (hX : IsMaximalNonOverlappingCode n X) :
    IsFimmelPartitionSeq n (canonicalFimmelLeft X) (canonicalFimmelRight X) := by
  obtain ⟨w₀, hw₀⟩ := nonempty_of_isMaximalNonOverlappingCode hn hq hX
  have hw₀len : w₀.length = n := hX.1.1 w₀ hw₀
  have hL1_ne : (canonicalFimmelLeft X 1).Nonempty := by
    refine ⟨[w₀[0]'(by omega)], ?_⟩
    rw [canonicalFimmelLeft_one, Finset.mem_filter, List.mem_wordsOfLength]
    refine ⟨rfl, w₀, hw₀, ?_⟩
    cases w₀ with
    | nil => simp at hw₀len; omega
    | cons c cs => exact ⟨cs, rfl⟩
  have hR1_ne : (canonicalFimmelRight X 1).Nonempty := by
    refine ⟨[w₀[n - 1]'(by omega)], ?_⟩
    rw [canonicalFimmelRight_one, Finset.mem_sdiff, List.mem_wordsOfLength,
      canonicalFimmelLeft_one, Finset.mem_filter, List.mem_wordsOfLength]
    refine ⟨rfl, fun ⟨_, w₁, hw₁, hpref⟩ ↦ ?_⟩
    have hw₁len : w₁.length = n := hX.1.1 w₁ hw₁
    have hsuff : [w₀[n - 1]'(by omega)] <:+ w₀ := by
      have hne : w₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : w₀[n - 1]'(by omega) = w₀.getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      rw [hlast]
      exact ⟨w₀.dropLast, List.dropLast_append_getLast hne⟩
    have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hw₀len hw₁len).mp
      (hX.1.2 w₀ hw₀ w₁ hw₁) [w₀[n - 1]'(by omega)] (by simp) (by simp; omega)
    exact hno.1 ⟨hpref, hsuff⟩
  refine ⟨hn, ⟨?_, ?_, hL1_ne, hR1_ne⟩, fun i hi ↦ ?_⟩
  · rw [canonicalFimmelRight_one, canonicalFimmelLeft_one]
    exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  · rw [canonicalFimmelRight_one]
    exact disjoint_sdiff_self_right
  · rcases Finset.mem_Icc.mp hi with ⟨hi2, _⟩
    rw [canonicalFimmelRight_of_two_le X hi2, canonicalFimmelLeft_of_two_le X hi2]
    exact ⟨Finset.union_sdiff_of_subset (Finset.filter_subset _ _), disjoint_sdiff_self_right⟩

omit [Fintype α] in
private lemma decompStep_length_le_char (L : ℕ → Finset (List α)) :
    ∀ (r : List (Bool × List α)), (decompStep L r).length ≤ r.length
  | [] => by simp
  | [_] => by simp
  | (true, _) :: (false, _) :: rest => by
      simp only [decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_char L rest
      omega
  | (true, _) :: (true, v) :: rest => by
      simp only [decompStep_cons_true_true, List.length_cons]
      have := decompStep_length_le_char L ((true, v) :: rest)
      simp only [List.length_cons] at this
      omega
  | (false, _) :: q :: rest => by
      simp only [decompStep_cons_false_cons, List.length_cons]
      have := decompStep_length_le_char L (q :: rest)
      simp only [List.length_cons] at this
      omega

omit [Fintype α] in
private lemma decompStep_length_lt_char (L : ℕ → Finset (List α)) :
    ∀ (d : List (Bool × List α)), 3 ≤ d.length →
      (∃ u rest, d = (true, u) :: rest) →
      (∃ pre v, d = pre ++ [(false, v)]) →
      (decompStep L d).length < d.length
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [_, _], hlen, _, _ => by simp at hlen
  | (true, u) :: (false, v) :: rest, _, _, _ => by
      simp only [decompStep_cons_true_false, List.length_cons]
      have := decompStep_length_le_char L rest
      omega
  | (true, u) :: (true, v) :: rest, hlen, _, hsuff => by
      simp only [decompStep_cons_true_true, List.length_cons]
      rcases hsuff with ⟨pre, w', hpre⟩
      cases pre with
      | nil => simp at hpre
      | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpre
          rcases hpre with ⟨_, hrest_eq⟩
          cases xs with
          | nil => simp at hrest_eq
          | cons y ys =>
              cases ys with
              | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest_eq
                  rcases hrest_eq with ⟨_, rfl⟩
                  simp
              | cons z zs =>
                  have hlen_eq := congrArg List.length hrest_eq
                  simp only [List.length_cons, List.length_append] at hlen_eq
                  have hlen' : 3 ≤ ((true, v) :: rest).length := by
                    simp only [List.length_cons]
                    omega
                  have hsub := decompStep_length_lt_char L ((true, v) :: rest) hlen'
                    ⟨v, rest, rfl⟩ ⟨y :: z :: zs, w', hrest_eq⟩
                  simp only [List.length_cons] at hsub ⊢
                  omega
  | (false, _) :: _ :: _, _, ⟨_, _, hpref⟩, _ => by simp at hpref

omit [Fintype α] in
private lemma decompStep_last_cases (L : ℕ → Finset (List α)) :
    ∀ (d₀ : List (Bool × List α)), (∃ pre v, d₀ = pre ++ [(false, v)]) →
      (∃ pre' v', decompStep L d₀ = pre' ++ [(false, v')]) ∨
      (∃ a u v, d₀ = a ++ [(true, u), (false, v)] ∧
        u ++ v ∈ L (u.length + v.length))
  | [], ⟨pre, v, hpre⟩ => by cases pre <;> simp at hpre
  | [p], ⟨pre, v, hpre⟩ => by
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hpre
          rcases hpre with ⟨rfl, _⟩
          exact Or.inl ⟨[], v, rfl⟩
      | cons x xs => cases xs <;> simp at hpre
  | (true, u) :: (false, v) :: [], _ => by
      by_cases hL : u ++ v ∈ L (u.length + v.length)
      · exact Or.inr ⟨[], u, v, rfl, hL⟩
      · exact Or.inl ⟨[], u ++ v, by simp [hL]⟩
  | (true, u) :: (false, v) :: z :: rest, hsuff => by
      have hsuff' : ∃ pre' w', z :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x₁ xs₁ =>
            cases xs₁ with
            | nil => simp at hpre
            | cons x₂ xs₂ =>
                simp only [List.cons_append, List.cons.injEq] at hpre
                exact ⟨xs₂, w', hpre.2.2⟩
      rcases decompStep_last_cases L (z :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · exact Or.inl ⟨(decide ((u ++ v) ∈ L (u.length + v.length)), u ++ v) :: pre', v',
          by simp [hstep]⟩
      · exact Or.inr ⟨(true, u) :: (false, v) :: a, u', v', by simp [heq], hL⟩
  | (true, u) :: (true, v) :: rest, hsuff => by
      have hsuff' : ∃ pre' w', (true, v) :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hpre
            exact ⟨xs, w', hpre.2⟩
      rcases decompStep_last_cases L ((true, v) :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · exact Or.inl ⟨(true, u) :: pre', v', by simp [hstep]⟩
      · exact Or.inr ⟨(true, u) :: a, u', v', by simp [heq], hL⟩
  | (false, u) :: q :: rest, hsuff => by
      have hsuff' : ∃ pre' w', q :: rest = pre' ++ [(false, w')] := by
        rcases hsuff with ⟨pre, w', hpre⟩
        cases pre with
        | nil => simp at hpre
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hpre
            exact ⟨xs, w', hpre.2⟩
      rcases decompStep_last_cases L (q :: rest) hsuff' with
        ⟨pre', v', hstep⟩ | ⟨a, u', v', heq, hL⟩
      · exact Or.inl ⟨(false, u) :: pre', v', by simp [hstep]⟩
      · exact Or.inr ⟨(false, u) :: a, u', v', by simp [heq], hL⟩

/-- Proposition 5 (`lines 401–431`, unlabelled): every maximal non-overlapping code `X` of length
`n ≥ 3` over a finite alphabet `α` with `2 ≤ Fintype.card α` lies in `\mathcal{M}_{q,n}`. -/
theorem IsMaximalNonOverlappingCode.inFimmelClass {n : ℕ} (hn : 3 ≤ n)
    (hq : 2 ≤ Fintype.card α) {X : Finset (List α)} (hX : IsMaximalNonOverlappingCode n X) :
    InFimmelClass n X := by
  let L := canonicalFimmelLeft X
  let R := canonicalFimmelRight X
  have hLR : IsFimmelPartitionSeq n L R := canonicalFimmelSeq_isFimmelPartitionSeq hn hq hX
  refine ⟨L, R, hLR, ?_⟩
  have hsub : X ⊆ fimmelCode n L R := by
    intro w hw
    have hwlen : w.length = n := hX.1.1 w hw
    have hfirst : [w[0]'(by omega)] ∈ L 1 := by
      dsimp only [L]
      rw [canonicalFimmelLeft_one, Finset.mem_filter, List.mem_wordsOfLength]
      refine ⟨rfl, w, hw, ?_⟩
      cases w with
      | nil => simp at hwlen; omega
      | cons c cs => exact ⟨cs, rfl⟩
    have hlast : [w[n - 1]'(by omega)] ∈ R 1 := by
      dsimp only [R]
      rw [canonicalFimmelRight_one, Finset.mem_sdiff, List.mem_wordsOfLength,
        canonicalFimmelLeft_one, Finset.mem_filter, List.mem_wordsOfLength]
      refine ⟨rfl, fun ⟨_, w₁, hw₁, hpref⟩ ↦ ?_⟩
      have hw₁len : w₁.length = n := hX.1.1 w₁ hw₁
      have hsuff : [w[n - 1]'(by omega)] <:+ w := by
        have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast : w[n - 1]'(by omega) = w.getLast hne := by
          rw [List.getLast_eq_getElem hne]; congr 1; omega
        rw [hlast]
        exact ⟨w.dropLast, List.dropLast_append_getLast hne⟩
      have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hw₁len).mp
        (hX.1.2 w hw w₁ hw₁) [w[n - 1]'(by omega)] (by simp) (by simp; omega)
      exact hno.1 ⟨hpref, hsuff⟩
    let Inv (d : List (Bool × List α)) : Prop :=
      ValidDecomp n L R d ∧
      d.flatMap Prod.snd = w ∧
      (∃ u rest, d = (true, u) :: rest) ∧
      (∃ pre v, d = pre ++ [(false, v)])
    have h_inv0 : Inv (decompIter L w 0) := by
      refine ⟨validDecomp_initDecomp hLR, flatMap_initDecomp L w, ?_, ?_⟩
      · cases w with
        | nil => simp at hwlen; omega
        | cons c cs =>
            simp only [List.getElem_cons_zero] at hfirst
            exact ⟨[c], initDecomp L cs, by simp [hfirst]⟩
      · have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdrop : w.dropLast ++ [w[n - 1]'(by omega)] = w := by
          have hl : w[n - 1]'(by omega) = w.getLast hne := by
            rw [List.getLast_eq_getElem hne]; congr 1; omega
          rw [hl]
          exact List.dropLast_append_getLast hne
        have hnotL1 : [w[n - 1]'(by omega)] ∉ L 1 :=
          Finset.disjoint_right.mp hLR.2.1.2.1 hlast
        refine ⟨initDecomp L w.dropLast, [w[n - 1]'(by omega)], ?_⟩
        rw [decompIter_zero]
        conv_lhs => rw [← hdrop]
        simp [initDecomp_def, hnotL1]
    have h_step : ∀ d : List (Bool × List α), Inv d → 3 ≤ d.length →
        Inv (decompStep L d) ∧ (decompStep L d).length < d.length ∧
          2 ≤ (decompStep L d).length := by
      rintro d ⟨hval, hflat, hpref, hsuff⟩ hlen3
      have hlen_w : (d.flatMap Prod.snd).length ≤ n := by rw [hflat, hwlen]
      have hhead' : ∃ u' rest', decompStep L d = (true, u') :: rest' := by
        rcases hpref with ⟨u, rest, rfl⟩
        cases rest with
        | nil => simp at hlen3
        | cons q rest' =>
            rcases q with ⟨bq, v⟩
            cases bq
            · simp only [decompStep_cons_true_false]
              refine ⟨u ++ v, decompStep L rest', ?_⟩
              congr 2
              rw [decide_eq_true_iff]
              have hu := hval (true, u) (by simp)
              have hv := hval (false, v) (by simp)
              simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
              have huv_len : (u ++ v).length ≤ n - 1 := by
                cases rest' with
                | nil => simp at hlen3
                | cons r0 rs0 =>
                    have hr0 := hval r0 (by simp)
                    simp only [List.flatMap_cons, List.length_append] at hlen_w ⊢
                    omega
              have huv_mem : u ++ v ∈ L (u.length + v.length) ∪ R (u.length + v.length) :=
                mem_left_union_right_of_mem_concat hLR hu.1 hv.1
                  (by simpa using huv_len) hu.2.2 hv.2.2
              dsimp only [L]
              rw [canonicalFimmelLeft_of_two_le X (by omega), Finset.mem_filter]
              refine ⟨?_, w, hw, ?_⟩
              · rw [← (hLR.2.2 (u.length + v.length)
                  (Finset.mem_Icc.mpr ⟨by omega, by simpa using huv_len⟩)).1]
                exact huv_mem
              · rw [← hflat]
                simp only [List.flatMap_cons, ← List.append_assoc]
                exact List.prefix_append _ _
            · exact ⟨u, decompStep L ((true, v) :: rest'), rfl⟩
      have hsuff' : ∃ pre' v', decompStep L d = pre' ++ [(false, v')] := by
        rcases decompStep_last_cases L d hsuff with hok | ⟨a, u, v, heqd, hLuv⟩
        · exact hok
        · exfalso
          have ha_ne : a ≠ [] := by
            rintro rfl; rw [heqd] at hlen3; simp at hlen3
          have hu := hval (true, u) (by simp [heqd])
          have hv := hval (false, v) (by simp [heqd])
          simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
          have huv_len : (u ++ v).length ≤ n - 1 := by
            have hflat_eq : d.flatMap Prod.snd = a.flatMap Prod.snd ++ (u ++ v) := by
              rw [heqd, List.flatMap_append]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            have ha_pos : 1 ≤ (a.flatMap Prod.snd).length := by
              cases a with
              | nil => exact absurd rfl ha_ne
              | cons a0 as0 =>
                  have ha0 := hval a0 (by simp [heqd])
                  simp only [List.flatMap_cons, List.length_append]
                  omega
            rw [hflat_eq, List.length_append] at hlen_w
            omega
          dsimp only [L] at hLuv
          rw [canonicalFimmelLeft_of_two_le X (by omega), Finset.mem_filter] at hLuv
          rcases hLuv with ⟨_, w', hw', hpref_w'⟩
          have hw'len : w'.length = n := hX.1.1 w' hw'
          have hsuff_w : u ++ v <:+ w := by
            rw [← hflat, heqd, List.flatMap_append]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact List.suffix_append _ _
          have hu1 : 1 ≤ u.length := hu.1
          have hv1 : 1 ≤ v.length := hv.1
          have huv_lt : (u ++ v).length < n := by omega
          have huv_ne : u ++ v ≠ [] :=
            List.ne_nil_of_length_pos (by simp only [List.length_append]; omega)
          have hno := (nonOverlappingWords_iff_no_proper_prefix_suffix hwlen hw'len).mp
            (hX.1.2 w hw w' hw') (u ++ v) huv_ne huv_lt
          exact hno.1 ⟨hpref_w', hsuff_w⟩
      have hlen2' : 2 ≤ (decompStep L d).length := by
        rcases hsuff' with ⟨pre', v', hsuff'⟩
        rcases hhead' with ⟨u', rest', hhead'⟩
        cases pre' with
        | nil =>
            rw [hhead', List.nil_append] at hsuff'
            simp at hsuff'
        | cons p0 ps0 =>
            have hlen_eq := congrArg List.length hsuff'
            simp only [List.length_cons, List.length_append] at hlen_eq
            omega
      exact ⟨⟨validDecomp_decompStep hLR hval hlen_w hlen3,
        by rw [flatMap_decompStep, hflat], hhead', hsuff'⟩,
        decompStep_length_lt_char L d hlen3 hpref hsuff, hlen2'⟩
    have h_reach : ∀ m : ℕ, ∀ k : ℕ, (decompIter L w k).length = m → Inv (decompIter L w k) →
        ∃ k', k ≤ k' ∧ (decompIter L w k').length = 2 ∧ Inv (decompIter L w k') := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro k hk hinv
        have hlen2 : 2 ≤ (decompIter L w k).length := by
          rcases hinv with ⟨_, _, ⟨u, rest, heq⟩, ⟨pre, v, hpre⟩⟩
          cases pre with
          | nil =>
              rw [heq, List.nil_append] at hpre
              simp at hpre
          | cons p0 ps0 =>
              have hlen_eq := congrArg List.length hpre
              simp only [List.length_cons, List.length_append] at hlen_eq
              omega
        rcases eq_or_lt_of_le (hk ▸ hlen2) with hm2 | hm3
        · exact ⟨k, le_rfl, hk.trans hm2.symm, hinv⟩
        · obtain ⟨hinv', hlt, _⟩ := h_step (decompIter L w k) hinv (hk ▸ hm3)
          rw [hk] at hlt
          obtain ⟨k', hk'ge, hk'len, hinv''⟩ :=
            ih (decompStep L (decompIter L w k)).length hlt (k + 1) rfl hinv'
          exact ⟨k', by omega, hk'len, hinv''⟩
    obtain ⟨k', _, hk'len, hval, hflat, ⟨u, rest, heq⟩, hsuff⟩ :=
      h_reach (decompIter L w 0).length 0 rfl h_inv0
    rw [heq] at hk'len hsuff hval hflat
    cases rest with
    | nil => simp at hk'len
    | cons q rest' =>
        cases rest' with
        | nil =>
            rcases hsuff with ⟨pre, v, hpre⟩
            cases pre with
            | nil => simp at hpre
            | cons x xs =>
                cases xs with
                | nil =>
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre
                    rcases hpre with ⟨_, rfl, _⟩
                    have hu := hval (true, u) (by simp)
                    have hv := hval (false, v) (by simp)
                    simp only [ite_true, Bool.false_eq_true, ite_false] at hu hv
                    have huv_eq : u ++ v = w := by simpa using hflat
                    have hvlen : v.length = n - u.length := by
                      have := congrArg List.length huv_eq
                      rw [List.length_append, hwlen] at this
                      omega
                    rw [mem_fimmelCode_iff]
                    refine ⟨u.length, Finset.mem_Icc.mpr ⟨hu.1, hu.2.1⟩, ?_⟩
                    rw [mem_wordConcat_iff]
                    exact ⟨u, hu.2.2, v, hvlen ▸ hv.2.2, huv_eq⟩
                | cons y ys => simp at hpre
        | cons z zs => simp at hk'len
  exact hX.2 (fimmelCode n L R) (isNonOverlappingCode_fimmelCode hLR) hsub

end MaximalInFimmelClass

section CharacterizationHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma prefix_of_prefix_append_of_le {a x y : List α}
    (h : a <+: x ++ y) (hle : a.length ≤ x.length) : a <+: x := by
  rcases h with ⟨t, ht⟩
  have h1 : (a ++ t).take a.length = (x ++ y).take a.length := congrArg (List.take a.length) ht
  rw [List.take_left, List.take_append_of_le_length hle] at h1
  exact ⟨x.drop a.length, by simpa only [← h1] using List.take_append_drop a.length x⟩

omit [Fintype α] [DecidableEq α] in
private lemma suffix_of_suffix_append_of_le {b x y : List α}
    (h : b <:+ x ++ y) (hle : b.length ≤ y.length) : b <:+ y := by
  have hrev : b.reverse <+: y.reverse ++ x.reverse := by
    rw [← List.reverse_append]
    exact List.reverse_prefix.mpr h
  have h1 : b.reverse <+: y.reverse :=
    prefix_of_prefix_append_of_le hrev (by simpa using hle)
  exact List.reverse_prefix.mp h1

omit [Fintype α] [DecidableEq α] in
/-- `IsPrefixInCode C x` holds if `x` occurs as a prefix of some codeword in `C`. -/
def IsPrefixInCode (C : Finset (List α)) (x : List α) : Prop :=
  ∃ w ∈ C, x <+: w

omit [Fintype α] [DecidableEq α] in
lemma isPrefixInCode_def (C : Finset (List α)) (x : List α) :
    IsPrefixInCode C x = (∃ w ∈ C, x <+: w) := rfl

omit [Fintype α] [DecidableEq α] in
/-- `IsSuffixInCode C x` holds if `x` occurs as a suffix of some codeword in `C`. -/
def IsSuffixInCode (C : Finset (List α)) (x : List α) : Prop :=
  ∃ w ∈ C, x <:+ w

omit [Fintype α] [DecidableEq α] in
lemma isSuffixInCode_def (C : Finset (List α)) (x : List α) :
    IsSuffixInCode C x = (∃ w ∈ C, x <:+ w) := rfl

/-- Conditions (i)–(iv) of Theorem 3 characterizing when a
code `C = fimmelCode n L R ∈ \mathcal{M}_{q,n}` is maximal. -/
def IsFimmelMaximalityCondition (n : ℕ) (L R : ℕ → Finset (List α)) : Prop :=
  let C := fimmelCode n L R
  (∀ i ∈ Finset.Icc 1 (n - 1), (L i).Nonempty → R (n - i) = ∅ →
    ∀ x ∈ L i,
      (∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y) ∨
      (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1)) ∧
  (∀ i ∈ Finset.Icc 1 (n - 1), (R i).Nonempty → L (n - i) = ∅ →
    ∀ x ∈ R i,
      (∃ j ∈ Finset.Icc (i + 1) (n - 1), (L (n - j)).Nonempty ∧ ∃ y ∈ R j, x <:+ y) ∨
      (Fintype.card α = 2 ∧ 2 * i = n ∧ (R i).card = 1)) ∧
  (Fintype.card α = 2 → Even n → ∀ u, L (n / 2) = {u} → ¬ IsPrefixInCode C u →
    (∀ j ∈ Finset.Icc 2 (n / 2 - 2), ∀ x ∈ L j, IsPrefixInCode C (x ++ u)) ∧
    ((∀ x ∈ L 1, IsPrefixInCode C (x ++ u)) ∨
      (L (n / 2 - 1) = ∅ ∧ ∀ j ∈ Finset.Icc 1 (n / 2 - 2), ∀ x ∈ L j, ∀ y ∈ L 1,
        IsPrefixInCode C (x ++ y ++ u)))) ∧
  (Fintype.card α = 2 → Even n → ∀ u, R (n / 2) = {u} → ¬ IsSuffixInCode C u →
    (∀ j ∈ Finset.Icc 2 (n / 2 - 2), ∀ x ∈ R j, IsSuffixInCode C (u ++ x)) ∧
    ((∀ x ∈ R 1, IsSuffixInCode C (u ++ x)) ∨
      (R (n / 2 - 1) = ∅ ∧ ∀ j ∈ Finset.Icc 1 (n / 2 - 2), ∀ x ∈ R j, ∀ y ∈ R 1,
        IsSuffixInCode C (u ++ y ++ x))))

lemma isFimmelMaximalityCondition_def (n : ℕ) (L R : ℕ → Finset (List α)) :
    IsFimmelMaximalityCondition n L R =
      let C := fimmelCode n L R
      ((∀ i ∈ Finset.Icc 1 (n - 1), (L i).Nonempty → R (n - i) = ∅ →
        ∀ x ∈ L i,
          (∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y) ∨
          (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1)) ∧
      (∀ i ∈ Finset.Icc 1 (n - 1), (R i).Nonempty → L (n - i) = ∅ →
        ∀ x ∈ R i,
          (∃ j ∈ Finset.Icc (i + 1) (n - 1), (L (n - j)).Nonempty ∧ ∃ y ∈ R j, x <:+ y) ∨
          (Fintype.card α = 2 ∧ 2 * i = n ∧ (R i).card = 1)) ∧
      (Fintype.card α = 2 → Even n → ∀ u, L (n / 2) = {u} → ¬ IsPrefixInCode C u →
        (∀ j ∈ Finset.Icc 2 (n / 2 - 2), ∀ x ∈ L j, IsPrefixInCode C (x ++ u)) ∧
        ((∀ x ∈ L 1, IsPrefixInCode C (x ++ u)) ∨
          (L (n / 2 - 1) = ∅ ∧ ∀ j ∈ Finset.Icc 1 (n / 2 - 2), ∀ x ∈ L j, ∀ y ∈ L 1,
            IsPrefixInCode C (x ++ y ++ u)))) ∧
      (Fintype.card α = 2 → Even n → ∀ u, R (n / 2) = {u} → ¬ IsSuffixInCode C u →
        (∀ j ∈ Finset.Icc 2 (n / 2 - 2), ∀ x ∈ R j, IsSuffixInCode C (u ++ x)) ∧
        ((∀ x ∈ R 1, IsSuffixInCode C (u ++ x)) ∨
          (R (n / 2 - 1) = ∅ ∧ ∀ j ∈ Finset.Icc 1 (n / 2 - 2), ∀ x ∈ R j, ∀ y ∈ R 1,
            IsSuffixInCode C (u ++ y ++ x))))) := rfl

lemma isPrefixInCode_fimmelCode_iff_of_mem_left {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {x : List α} (hx : x ∈ L i) :
    IsPrefixInCode (fimmelCode n L R) x ↔
      (R (n - i)).Nonempty ∨
        ∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y := by
  have hxlen : x.length = i := length_eq_of_mem_left hLR hi1 hin hx
  constructor
  · rintro ⟨w, hw, hpref⟩
    rw [mem_fimmelCode_iff] at hw
    rcases hw with ⟨j, hj, hwj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    rcases mem_wordConcat_iff.mp hwj with ⟨a, ha, b, hb, rfl⟩
    have halen : a.length = j := length_eq_of_mem_left hLR hj1 hjn ha
    have hblen : b.length = n - j := length_eq_of_mem_right hLR (by omega) (by omega) hb
    rcases lt_trichotomy j i with hji | rfl | hij
    · exfalso
      rcases hpref with ⟨t, ht⟩
      have ha_pref_x : a <+: x :=
        prefix_of_prefix_append_of_le ⟨b, ht.symm⟩ (by omega)
      rcases ha_pref_x with ⟨u, hu⟩
      have hulen : u.length = i - j := by
        have := congrArg List.length hu; simp only [List.length_append, halen, hxlen] at this; omega
      have hu_pref_b : u <+: b := by
        have h1 : a ++ (u ++ t) = a ++ b := by rw [← List.append_assoc, hu, ht]
        exact ⟨t, List.append_cancel_left h1⟩
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length (by omega)
        b (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hb)
        x (mem_fimmelExtendedSet_of_mem_left hLR hi1 hin hx)
        (by omega) (by omega) u rfl hu_pref_b ⟨a, hu⟩
    · exact Or.inl ⟨b, hb⟩
    · refine Or.inr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjn⟩, ⟨b, hb⟩, a, ha, ?_⟩
      exact prefix_of_prefix_append_of_le hpref (by omega)
  · rintro (⟨b, hb⟩ | ⟨j, hj, ⟨b, hb⟩, y, hy, hxy⟩)
    · refine ⟨x ++ b, ?_, List.prefix_append x b⟩
      rw [mem_fimmelCode_iff]
      exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hin⟩, mem_wordConcat_iff.mpr ⟨x, hx, b, hb, rfl⟩⟩
    · refine ⟨y ++ b, ?_, hxy.trans (List.prefix_append y b)⟩
      rw [mem_fimmelCode_iff]
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjn⟩,
        mem_wordConcat_iff.mpr ⟨y, hy, b, hb, rfl⟩⟩

lemma isSuffixInCode_fimmelCode_iff_of_mem_right {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {x : List α} (hx : x ∈ R i) :
    IsSuffixInCode (fimmelCode n L R) x ↔
      (L (n - i)).Nonempty ∨
        ∃ j ∈ Finset.Icc (i + 1) (n - 1), (L (n - j)).Nonempty ∧ ∃ y ∈ R j, x <:+ y := by
  have hxlen : x.length = i := length_eq_of_mem_right hLR hi1 hin hx
  constructor
  · rintro ⟨w, hw, hsuff⟩
    rw [mem_fimmelCode_iff] at hw
    rcases hw with ⟨j, hj, hwj⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    rcases mem_wordConcat_iff.mp hwj with ⟨a, ha, b, hb, rfl⟩
    have halen : a.length = j := length_eq_of_mem_left hLR hj1 hjn ha
    have hblen : b.length = n - j := length_eq_of_mem_right hLR (by omega) (by omega) hb
    rcases lt_trichotomy (n - j) i with hji | hjeq | hij
    · exfalso
      rcases hsuff with ⟨s, hs⟩
      have hb_suff_x : b <:+ x :=
        suffix_of_suffix_append_of_le ⟨a, hs.symm⟩ (by omega)
      rcases hb_suff_x with ⟨u, hu⟩
      have hulen : u.length = i - (n - j) := by
        have := congrArg List.length hu; simp only [List.length_append, hblen, hxlen] at this; omega
      have hu_suff_a : u <:+ a := by
        have h1 : (s ++ u) ++ b = a ++ b := by rw [List.append_assoc, hu, hs]
        exact ⟨s, List.append_cancel_right h1⟩
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length (by omega)
        x (mem_fimmelExtendedSet_of_mem_right hLR hi1 hin hx)
        a (mem_fimmelExtendedSet_of_mem_left hLR hj1 hjn ha)
        (by omega) (by omega) u rfl ⟨b, hu⟩ hu_suff_a
    · have hj_eq : j = n - i := by omega
      subst hj_eq
      exact Or.inl ⟨a, ha⟩
    · have ha' : a ∈ L (n - (n - j)) := by convert ha using 2; omega
      refine Or.inr ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨a, ha'⟩, b, hb, ?_⟩
      exact suffix_of_suffix_append_of_le hsuff (by omega)
  · rintro (⟨a, ha⟩ | ⟨j, hj, ⟨a, ha⟩, y, hy, hxy⟩)
    · refine ⟨a ++ x, ?_, List.suffix_append a x⟩
      rw [mem_fimmelCode_iff]
      have hx' : x ∈ R (n - (n - i)) := by convert hx using 2; omega
      exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_wordConcat_iff.mpr ⟨a, ha, x, hx', rfl⟩⟩
    · refine ⟨a ++ y, ?_, hxy.trans (List.suffix_append a y)⟩
      rw [mem_fimmelCode_iff]
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hy' : y ∈ R (n - (n - j)) := by convert hy using 2; omega
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_wordConcat_iff.mpr ⟨a, ha, y, hy', rfl⟩⟩

lemma not_isPrefixInCode_of_mem_right {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {x : List α} (hx : x ∈ R i) :
    ¬ IsPrefixInCode (fimmelCode n L R) x := by
  have hn3 := hLR.1
  rintro ⟨w, hw, hpref⟩
  have hxlen : x.length = i := length_eq_of_mem_right hLR hi1 hin hx
  have hwlen : w.length = n := length_eq_of_mem_fimmelCode hLR hw
  obtain ⟨a, ha⟩ := hLR.2.1.2.2.1
  have halen : a.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) ha
  have hax_ext : a ++ x ∈ fimmelExtendedSet n L R := by
    by_cases htop : i = n - 1
    · subst htop
      refine mem_fimmelExtendedSet_of_mem_fimmelCode hLR ?_
      rw [mem_fimmelCode_iff]
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_wordConcat_iff.mpr ⟨a, ha, x, hx, rfl⟩⟩
    · have hmem : a ++ x ∈ L (1 + i) ∪ R (1 + i) :=
        mem_left_union_right_of_mem_concat hLR le_rfl hi1 (by omega)
          (by simpa [halen] using ha) (by simpa [hxlen] using hx)
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hL
      · exact mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hR
  exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR i hi1
    w (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hw)
    (a ++ x) hax_ext
    (by omega) (by simp [halen, hxlen]) x hxlen hpref (List.suffix_append a x)

lemma not_isSuffixInCode_of_mem_left {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {x : List α} (hx : x ∈ L i) :
    ¬ IsSuffixInCode (fimmelCode n L R) x := by
  have hn3 := hLR.1
  rintro ⟨w, hw, hsuff⟩
  have hxlen : x.length = i := length_eq_of_mem_left hLR hi1 hin hx
  have hwlen : w.length = n := length_eq_of_mem_fimmelCode hLR hw
  obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
  have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
  have hxb_ext : x ++ b ∈ fimmelExtendedSet n L R := by
    by_cases htop : i = n - 1
    · subst htop
      refine mem_fimmelExtendedSet_of_mem_fimmelCode hLR ?_
      rw [mem_fimmelCode_iff]
      refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        mem_wordConcat_iff.mpr ⟨x, hx, b, ?_, rfl⟩⟩
      convert hb using 2
      omega
    · have hmem : x ++ b ∈ L (i + 1) ∪ R (i + 1) :=
        mem_left_union_right_of_mem_concat hLR hi1 le_rfl (by omega)
          (by simpa [hxlen] using hx) (by simpa [hblen] using hb)
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hL
      · exact mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hR
  exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR i hi1
    (x ++ b) hxb_ext
    w (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hw)
    (by simp [hxlen, hblen]) (by omega) x hxlen (List.prefix_append x b) hsuff

lemma card_left_union_right_le_of_le {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {j : ℕ} (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n - 1) :
    (L j ∪ R j).card ≤ (L (j + 1) ∪ R (j + 1)).card := by
  have hn3 := hLR.1
  have h1 : (L j ∪ R j).card = (L j).card + (R j).card :=
    Finset.card_union_of_disjoint (disjoint_left_right hLR (by omega) (by omega))
  have hL1 : 1 ≤ (L 1).card := Finset.card_pos.mpr hLR.2.1.2.2.1
  have hR1 : 1 ≤ (R 1).card := Finset.card_pos.mpr hLR.2.1.2.2.2
  have hsub : wordConcat (L 1) (R j) ∪ wordConcat (L j) (R 1) ⊆ L (j + 1) ∪ R (j + 1) := by
    rw [(hLR.2.2 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjn⟩)).1, Nat.add_sub_cancel]
    intro w hw
    rw [Finset.mem_union] at hw
    rw [Finset.mem_biUnion]
    rcases hw with hw1 | hw2
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        by simpa only [Nat.add_sub_cancel] using hw1⟩
    · exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        by simpa only [Nat.add_sub_cancel_left] using hw2⟩
  have hdisj : Disjoint (wordConcat (L 1) (R j)) (wordConcat (L j) (R 1)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_wordConcat_iff.mp hw1 with ⟨a₁, ha₁, b₁, hb₁, hw1_eq⟩
    rcases mem_wordConcat_iff.mp hw2 with ⟨a₂, ha₂, b₂, hb₂, hw2_eq⟩
    have ha₁len : a₁.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) ha₁
    have ha₂len : a₂.length = j := length_eq_of_mem_left hLR (by omega) (by omega) ha₂
    have hb₁len : b₁.length = j := length_eq_of_mem_right hLR (by omega) (by omega) hb₁
    have ha₁_pref : a₁ <+: a₂ := by
      have h1' : a₁ = (a₁ ++ b₁).take 1 := by rw [← ha₁len, List.take_left]
      rw [h1', hw1_eq, ← hw2_eq, List.take_append_of_le_length (by omega)]
      exact List.take_prefix 1 a₂
    rcases ha₁_pref with ⟨u, hu⟩
    have hulen : u.length = j - 1 := by
      have := congrArg List.length hu; simp only [List.length_append, ha₁len, ha₂len] at this; omega
    have hu_pref_b₁ : u <+: b₁ := by
      have h1' : a₁ ++ (u ++ b₂) = a₁ ++ b₁ := by rw [← List.append_assoc, hu, hw2_eq, hw1_eq]
      exact ⟨b₂, List.append_cancel_left h1'⟩
    exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length (by omega)
      b₁ (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hb₁)
      a₂ (mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) ha₂)
      (by omega) (by omega) u rfl hu_pref_b₁ ⟨a₁, hu⟩
  have hcard_union : (wordConcat (L 1) (R j) ∪ wordConcat (L j) (R 1)).card =
      (L 1).card * (R j).card + (L j).card * (R 1).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      card_wordConcat_of_length_eq (fun l hl ↦ length_eq_of_mem_left hLR le_rfl (by omega) hl),
      card_wordConcat_of_length_eq (fun l hl ↦ length_eq_of_mem_left hLR (by omega) (by omega) hl)]
  have hle_sum : (L j).card + (R j).card ≤ (L 1).card * (R j).card + (L j).card * (R 1).card := by
    nlinarith
  have hle_sub := Finset.card_le_card hsub
  omega

lemma left_union_right_nonempty {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (L k ∪ R k).Nonempty := by
  have hn3 := hLR.1
  induction k with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hk1 with hk1_eq | hm1
      · have hm0 : m = 0 := by omega
        subst hm0
        obtain ⟨x, hx⟩ := hLR.2.1.2.2.1
        exact ⟨x, Finset.mem_union_left _ hx⟩
      · obtain ⟨z, hz⟩ := ih (by omega) (by omega)
        obtain ⟨x, hx⟩ := hLR.2.1.2.2.1
        obtain ⟨y, hy⟩ := hLR.2.1.2.2.2
        rw [(hLR.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)).1, Nat.add_sub_cancel]
        rcases Finset.mem_union.mp hz with hzL | hzR
        · refine ⟨z ++ y, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
          rw [Nat.add_sub_cancel_left]
          exact mem_wordConcat_iff.mpr ⟨z, hzL, y, hy, rfl⟩
        · refine ⟨x ++ z, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
          rw [Nat.add_sub_cancel]
          exact mem_wordConcat_iff.mpr ⟨x, hx, z, hzR, rfl⟩

end CharacterizationHelpers

end Papers.arxiv_2307_12593
