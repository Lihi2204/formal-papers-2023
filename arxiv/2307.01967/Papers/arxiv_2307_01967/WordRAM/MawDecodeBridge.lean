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

public import Papers.arxiv_2307_01967.GeneralKTheory
public import Papers.arxiv_2307_01967.WordRAM.AppendSepsProg
public import Papers.arxiv_2307_01967.WordRAM.MawEmitCore
public import Papers.arxiv_2307_01967.WordRAM.MawCase1Prog
public import Papers.arxiv_2307_01967.WordRAM.MawDiffLoopProg
public import Papers.arxiv_2307_01967.WordRAM.TwoStringSkipProg
import Mathlib.Tactic.FinCases

/-!
# Shared Decoding Helpers and Exact Equivalence for `B = 1^k` (`allOnes`) MAW Streams

Provides the unified 2-bit class `oneZeroNodeClass`, separator-avoidance and decoding bridges
between Word-RAM triple buffers and `mawFamily`, and proves `b11_stream_decode_exact` (which
unifies Lemma 2 / Theorem 2 (`B = 11`), Corollary 1 (`∩`, `∪`), and Theorem 3 (`B = 1^k`)).

## Main definitions

* `Papers.arxiv_2307_01967.readMemSlice`: read `len` consecutive words from `mem` at `base`.
* `Papers.arxiv_2307_01967.oneZeroNodeClass`: unified 2-bit node class code in `{0, 1, 2, 3}`.

## Main results

* `oneZeroNodeClass_two_one`, `oneZeroNodeClass_two_zero`.
* `isSepNodeBool_eq_false_of_mem_familyNodeClass_lt`,
  `not_mem_substrSetFamily_of_no_nonsep_edge`, `edge_char_lt_of_nonsep_dst`,
  `shortestNodeStr_origPos_decode`.
* `b11_stream_decode_exact`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

private theorem singleton_infix_iff {α : Type*} {a : α} {l : List α} :
    [a] <:+: l ↔ a ∈ l :=
  ⟨fun ⟨s, t, h⟩ => by rw [← h]; simp,
   fun h => by obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩⟩

public section

/-- Read `len` consecutive words `[mem base, …, mem (base + len - 1)]` as a `List ℕ`. -/
@[expose] def readMemSlice (mem : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map fun i => mem (base + i)

/-- Evaluation equation for `readMemSlice`. -/
theorem readMemSlice_val (mem : ℕ → ℕ) (base len : ℕ) :
    readMemSlice mem base len = (List.range len).map fun i => mem (base + i) := rfl

/-- Length of `readMemSlice` is `len`. -/
theorem length_readMemSlice (mem : ℕ → ℕ) (base len : ℕ) :
    (readMemSlice mem base len).length = len := by
  simp [readMemSlice]

/-- `getElem` of `decodeMawTriples T (readMemSlice mem base (3 * cnt))` at `t < cnt`. -/
theorem getElem_decodeMawTriples_slice (T : List ℕ) (mem : ℕ → ℕ) (base cnt : ℕ)
    {t : ℕ} (ht : t < cnt) :
    (decodeMawTriples T (readMemSlice mem base (3 * cnt)))[t]'(by
      simp [decodeMawTriples_val, readMemSlice]; omega) =
    (T.drop (mem (base + 3 * t))).take (mem (base + 3 * t + 1)) ++
      [mem (base + 3 * t + 2)] := by
  simp only [decodeMawTriples_val, readMemSlice, List.getElem_map, List.getElem_range]
  have hget : ∀ r < 3, ((List.range (3 * cnt)).map (fun i => mem (base + i))).getD (3 * t + r) 0 =
      mem (base + (3 * t + r)) := fun r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    simp
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, Nat.add_assoc, Nat.add_assoc]

/-- Unified 2-bit node class for a unique-zero bit vector `B` with `B i₀ = false`:
- `3`: substring of EVERY `S i`;
- `1`: substring of every `S i` (`i ≠ i₀`), absent from `S i₀`;
- `2`: substring of `S i₀` ONLY (absent from all `S i`, `i ≠ i₀`);
- `0`: all other words. -/
noncomputable def oneZeroNodeClass {k : ℕ} (S : Fin k → List ℕ) (i₀ : Fin k) (w : List ℕ) : ℕ := by
  classical
  exact if ∀ i, w <:+: S i then 3
  else if (∀ i, i ≠ i₀ → w <:+: S i) ∧ ¬ w <:+: S i₀ then 1
  else if w <:+: S i₀ ∧ (∀ i, i ≠ i₀ → ¬ w <:+: S i) then 2
  else 0

/-- `oneZeroNodeClass` always lies in `{0, 1, 2, 3}`. -/
theorem oneZeroNodeClass_le_three {k : ℕ} (S : Fin k → List ℕ) (i₀ : Fin k) (w : List ℕ) :
    oneZeroNodeClass S i₀ w ≤ 3 := by
  classical
  unfold oneZeroNodeClass
  split_ifs <;> omega

/-- `oneZeroNodeClass S i₀ w = 3` iff `w` is a substring of every `S i`. -/
theorem oneZeroNodeClass_eq_three_iff {k : ℕ} {S : Fin k → List ℕ} {i₀ : Fin k} {w : List ℕ} :
    oneZeroNodeClass S i₀ w = 3 ↔ ∀ i, w <:+: S i := by
  classical
  unfold oneZeroNodeClass
  split_ifs with h1 h2 h3 <;> simp_all

/-- `oneZeroNodeClass S i₀ w = 1` iff `w` occurs in all `S i` (`i ≠ i₀`) and not in `S i₀`. -/
theorem oneZeroNodeClass_eq_one_iff {k : ℕ} {S : Fin k → List ℕ} {i₀ : Fin k} {w : List ℕ} :
    oneZeroNodeClass S i₀ w = 1 ↔ (∀ i, i ≠ i₀ → w <:+: S i) ∧ ¬ w <:+: S i₀ := by
  classical
  unfold oneZeroNodeClass
  split_ifs with h1 h2 h3
  · exact ⟨(fun h => by cases h), fun ⟨_, hn⟩ => absurd (h1 i₀) hn⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), fun h => absurd h h2⟩
  · exact ⟨(fun h => by cases h), fun h => absurd h h2⟩

/-- `oneZeroNodeClass S i₀ w = 2` iff `w` occurs in `S i₀` and in no `S i` (`i ≠ i₀`). -/
theorem oneZeroNodeClass_eq_two_iff {k : ℕ} {S : Fin k → List ℕ} {i₀ : Fin k} {w : List ℕ}
    (hne : ∃ j : Fin k, j ≠ i₀) :
    oneZeroNodeClass S i₀ w = 2 ↔ w <:+: S i₀ ∧ ∀ i, i ≠ i₀ → ¬ w <:+: S i := by
  classical
  unfold oneZeroNodeClass
  split_ifs with h1 h2 h3
  · refine ⟨(fun h => by cases h), fun ⟨_, hno⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hne; exact absurd (h1 j) (hno j hj)
  · exact ⟨(fun h => by cases h), fun ⟨h0, _⟩ => absurd h0 h2.2⟩
  · exact ⟨fun _ => h3, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), fun h => absurd h h3⟩

/-- `oneZeroNodeClass S i₀ w ∈ {1, 3}` iff `w` occurs in all `S i` with `i ≠ i₀`. -/
theorem oneZeroNodeClass_in13_iff {k : ℕ} {S : Fin k → List ℕ} {i₀ : Fin k} {w : List ℕ} :
    (oneZeroNodeClass S i₀ w = 1 ∨ oneZeroNodeClass S i₀ w = 3) ↔ ∀ i, i ≠ i₀ → w <:+: S i := by
  rw [oneZeroNodeClass_eq_one_iff, oneZeroNodeClass_eq_three_iff]
  constructor
  · rintro (⟨h, _⟩ | h) i hi
    · exact h i hi
    · exact h i
  · intro hall
    by_cases h0 : w <:+: S i₀
    · right; intro i
      by_cases hi : i = i₀
      · exact hi ▸ h0
      · exact hall i hi
    · left; exact ⟨hall, h0⟩

/-- For `k = 2` and `i₀ = 1` (`B = 10`), `oneZeroNodeClass` equals `twoLabelCode`. -/
theorem oneZeroNodeClass_two_one (S₀ S₁ w : List ℕ) :
    oneZeroNodeClass ![S₀, S₁] 1 w = twoLabelCode (wordTwoLabel S₀ S₁ w) := by
  have hne : ∃ j : Fin 2, j ≠ 1 := ⟨0, by decide⟩
  cases hl : wordTwoLabel S₀ S₁ w
  · have ⟨hn1, hn2⟩ := wordTwoLabel_eq_absent_iff.mp hl
    rw [twoLabelCode_absent]
    have h1 : oneZeroNodeClass ![S₀, S₁] 1 w ≠ 3 := fun h =>
      hn1 (oneZeroNodeClass_eq_three_iff.mp h 0)
    have h2 : oneZeroNodeClass ![S₀, S₁] 1 w ≠ 1 := fun h =>
      hn1 ((oneZeroNodeClass_eq_one_iff.mp h).1 0 (by decide))
    have h3 : oneZeroNodeClass ![S₀, S₁] 1 w ≠ 2 := fun h =>
      hn2 ((oneZeroNodeClass_eq_two_iff hne).mp h).1
    have hle := oneZeroNodeClass_le_three ![S₀, S₁] 1 w; omega
  · have ⟨h1, hn2⟩ := wordTwoLabel_eq_only1_iff.mp hl
    rw [twoLabelCode_only1]
    exact oneZeroNodeClass_eq_one_iff.mpr ⟨fun i hi => by
      fin_cases i
      · exact h1
      · exact absurd rfl hi, hn2⟩
  · have ⟨hn1, h2⟩ := wordTwoLabel_eq_only2_iff.mp hl
    rw [twoLabelCode_only2]
    exact (oneZeroNodeClass_eq_two_iff hne).mpr ⟨h2, fun i hi => by
      fin_cases i
      · exact hn1
      · exact absurd rfl hi⟩
  · have ⟨h1, h2⟩ := wordTwoLabel_eq_both_iff.mp hl
    rw [twoLabelCode_both]
    exact oneZeroNodeClass_eq_three_iff.mpr fun i => by fin_cases i <;> assumption

/-- For `k = 2` and `i₀ = 0` (`B = 01`), `oneZeroNodeClass` equals `swapCode12 ∘ twoLabelCode`. -/
theorem oneZeroNodeClass_two_zero (S₀ S₁ w : List ℕ) :
    oneZeroNodeClass ![S₀, S₁] 0 w = swapCode12 (twoLabelCode (wordTwoLabel S₀ S₁ w)) := by
  have hne : ∃ j : Fin 2, j ≠ 0 := ⟨1, by decide⟩
  cases hl : wordTwoLabel S₀ S₁ w
  · have ⟨hn1, hn2⟩ := wordTwoLabel_eq_absent_iff.mp hl
    change oneZeroNodeClass ![S₀, S₁] 0 w = 0
    have h1 : oneZeroNodeClass ![S₀, S₁] 0 w ≠ 3 := fun h =>
      hn1 (oneZeroNodeClass_eq_three_iff.mp h 0)
    have h2 : oneZeroNodeClass ![S₀, S₁] 0 w ≠ 1 := fun h =>
      hn2 ((oneZeroNodeClass_eq_one_iff.mp h).1 1 (by decide))
    have h3 : oneZeroNodeClass ![S₀, S₁] 0 w ≠ 2 := fun h =>
      hn1 ((oneZeroNodeClass_eq_two_iff hne).mp h).1
    have hle := oneZeroNodeClass_le_three ![S₀, S₁] 0 w; omega
  · have ⟨h1, hn2⟩ := wordTwoLabel_eq_only1_iff.mp hl
    change oneZeroNodeClass ![S₀, S₁] 0 w = 2
    exact (oneZeroNodeClass_eq_two_iff hne).mpr ⟨h1, fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact hn2⟩
  · have ⟨hn1, h2⟩ := wordTwoLabel_eq_only2_iff.mp hl
    change oneZeroNodeClass ![S₀, S₁] 0 w = 1
    exact oneZeroNodeClass_eq_one_iff.mpr ⟨fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact h2, hn1⟩
  · have ⟨h1, h2⟩ := wordTwoLabel_eq_both_iff.mp hl
    change oneZeroNodeClass ![S₀, S₁] 0 w = 3
    exact oneZeroNodeClass_eq_three_iff.mpr fun i => by fin_cases i <;> assumption

/-- Any reachable DAWG node `z` containing a nonempty word `w` with all characters `< σ ≤ seps i`
cannot be a separator node (`isSepNodeBool ... z = false`). -/
theorem isSepNodeBool_eq_false_of_mem_familyNodeClass_lt {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {z : ℕ} {w : List ℕ} (hw_ne : w ≠ []) (hw_lt : ∀ c ∈ w, c < σ)
    (hrz : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) z)
    (hw_in : w ∈ familyNodeClass (appendSeps S seps)
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) z) :
    isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = false := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  by_contra htr
  have htb : isSepNodeBool T'.reverse tTree seps z = true := by
    cases hb' : isSepNodeBool T'.reverse tTree seps z
    · exact absurd hb' htr
    · rfl
  obtain ⟨hz0, i, hi⟩ := isSepNodeBool_eq_true.mp htb
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  have hocc := hiso.2.2.2.2.2.2 z w hz0 hrz hw_in
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₁⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₁).length := by simp [S', appendSeps_apply]
    have h2 := stringOffset_add_length_le S' i₁
    change stringOffset S' i₁ + (S' i₁).length ≤ T'.length at h2; omega
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz0 (hiso.2.1 z hrz).1
  have hdep_le : tTree.depth.getD z 0 ≤ T'.length - tTree.rep.getD z 0 := hnd.2.2.2.2.2.2.1
  have hcl : (concatStrings S').length = T'.length := rfl
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hw_ne
  have hget := congrArg (fun l => l[w.length - 1]?) hocc.2
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_drop,
    show T'.length - tTree.rep.getD z 0 - w.length + (w.length - 1) =
      T'.length - 1 - tTree.rep.getD z 0 by omega,
    List.getElem?_eq_getElem (by omega)] at hget
  have hT_sep : T'[T'.length - 1 - tTree.rep.getD z 0]'(by omega) = seps i := by
    have hrep_lt : tTree.rep.getD z 0 < T'.reverse.length := by rw [List.length_reverse]; omega
    rw [← List.getElem_reverse hrep_lt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrep_lt] at hi
    exact hi
  rw [hT_sep] at hget
  have := hw_lt (seps i) (Option.some.inj hget ▸ List.getElem_mem (by omega))
  have := hsep_ge i; omega

/-- If a reachable non-separator node `v` has no pruned outgoing edge labeled `b < σ` to a
non-separator node, then `shortestNodeStr v ++ [b] ∉ substrSetFamily S`. -/
theorem not_mem_substrSetFamily_of_no_nonsep_edge {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {v b : ℕ} (hb : b < σ)
    (hrv : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v)
    (hnsv : isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v = false)
    (hno : ∀ z, (v, b, z) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) →
      isSepNodeBool (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = true) :
    shortestNodeStr (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) v ++ [b] ∉
      substrSetFamily S := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  intro hmem
  obtain ⟨j, hj⟩ := mem_substrSetFamily_iff_exists.mp hmem
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, _, hiso_surj, hiso_edge, _, _⟩ := hiso
  have hsh_lt := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hnsv
  rw [← ht_def] at hsh_lt
  have hwb_lt : ∀ c ∈ shortestNodeStr T'.reverse tTree v ++ [b], c < σ := fun c hc => by
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with h1 | rfl
    · exact hsh_lt c h1
    · exact hb
  have hwb_S' : shortestNodeStr T'.reverse tTree v ++ [b] ∈ substrSetFamily S' :=
    mem_substrSetFamily_iff.mpr (Or.inr ⟨j, (infix_append_singleton_iff_of_not_mem (fun hm => by
      have := hwb_lt _ hm; have := hsep_ge j; omega)).mpr hj⟩)
  have hedge_S : (familyNodeClass S' tTree v, b,
      endPosClass S' (shortestNodeStr T'.reverse tTree v ++ [b])) ∈ dawgEdges S' := by
    rw [familyNodeClass_eq_endPosClass]
    exact mem_dawgEdges_iff.mpr ⟨_, b, (hiso_v v hrv).2.1, hwb_S', rfl⟩
  obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S' (shortestNodeStr T'.reverse tTree v ++ [b]))
    (mem_dawgVertices_iff.mpr ⟨_, hwb_S', rfl⟩)
  have hpr := (hiso_edge v b z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
  have hsz := hno z hpr
  have hnsz := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])) hwb_lt hrz
    (by rw [hfz]; exact mem_endPosClass_self S' _)
  rw [← ht_def] at hnsz; rw [hnsz] at hsz; cases hsz

/-- For any pruned edge `(v, b, z)` in `DAWG(appendSeps S seps)` whose target `z` is a
non-separator node (`isSepNodeBool ... z = false`), the edge label `b` is strictly `< σ`. -/
theorem edge_char_lt_of_nonsep_dst {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {v b z : ℕ}
    (hrv : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v)
    (hedge : (v, b, z) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))))
    (hnsz : isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = false) :
    b < σ := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa t
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, _, _, _, hiso_edge, _, _⟩ := hiso
  obtain ⟨hrz, hedge_S⟩ := (hiso_edge v b z hrv).mp hedge
  have hz_lt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrz hnsz
  rw [← ht_def] at hz_lt_all
  obtain ⟨w', b', _, hw'b', heq⟩ := mem_dawgEdges_iff.mp hedge_S
  simp only [Prod.mk.injEq] at heq
  have hep : endPos S' (shortestNodeStr T'.reverse t z) = endPos S' (w' ++ [b']) :=
    endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t z ▸ heq.2.2)
  have hne_z : shortestNodeStr T'.reverse t z ≠ [] := fun hnil =>
    endPos_ne_endPos_nil (List.append_ne_nil_of_right_ne_nil w' (List.cons_ne_nil b' []))
      (by rw [hnil] at hep; exact hep.symm)
  rcases suffix_or_suffix_of_endPos_eq hw'b' hep.symm with hs1 | hs2
  · obtain ⟨p, hp⟩ := hs1
    have hb_in : b' ∈ shortestNodeStr T'.reverse t z := by rw [← hp]; simp
    rw [heq.2.1]; exact hz_lt_all b' hb_in
  · obtain ⟨p, hp⟩ := hs2
    cases hsh : shortestNodeStr T'.reverse t z using List.reverseRecOn with
    | nil => exact absurd hsh hne_z
    | append_singleton init last =>
      rw [hsh, ← List.append_assoc] at hp
      have hlast : last = b' := List.singleton_injective (List.append_inj_right' hp rfl)
      rw [heq.2.1, ← hlast]
      exact hz_lt_all last (by rw [hsh]; simp)

/-- For any reachable non-separator node `v > 0` of `DAWG(appendSeps S seps)` with
`shortestNodeStr v = a :: u` and `origPos` mapping `T'` positions back to `concatStrings S`,
the slice of `concatStrings S` at `origPos (T'.length - rep[v] - (depth[parent[v]] + 1))` of
length `depth[parent[v]] + 1` equals `a :: u`. -/
theorem shortestNodeStr_origPos_decode {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} {origPos : ℕ → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    (horig : ∀ i : Fin k, ∀ r < (S i).length,
      origPos (stringOffset (appendSeps S seps) i + r) = stringOffset S i + r)
    {v : ℕ} (hv0 : 0 < v)
    (hrv : dawgReachable (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v)
    (hns : isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v = false) :
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let t := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let prefLen := t.depth.getD (t.parent.getD v 0) 0 + 1
    t.rep.getD v 0 + prefLen ≤ T'.length ∧
      ((concatStrings S).drop (origPos (T'.length - t.rep.getD v 0 - prefLen))).take prefLen =
        shortestNodeStr T'.reverse t v := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set prefLen := t.depth.getD (t.parent.getD v 0) 0 + 1
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₀).length := by simp [S', appendSeps_apply]
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T'.length at h2; omega
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  have hv_lt : v < t.numNodes := (hiso.2.1 v hrv).1
  have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
  have hdp_lt : t.depth.getD (t.parent.getD v 0) 0 < t.depth.getD v 0 := hnd.2.2.1
  have hdep_le : t.depth.getD v 0 ≤ T'.length - t.rep.getD v 0 := hnd.2.2.2.2.2.2.1
  have hcl : (concatStrings (appendSeps S seps)).length = T'.length := rfl
  have hlen_w : (shortestNodeStr T'.reverse t v).length = prefLen := by
    rw [shortestNodeStr_of_ne_zero T'.reverse t (by omega)]
    simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
    omega
  have hocc := hiso.2.2.2.2.2.2 v (shortestNodeStr T'.reverse t v) hv0 hrv
    (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)
  have hlt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hns
  rw [← ht_def] at hlt_all
  have hocc_eq : shortestNodeStr T'.reverse t v =
      ((concatStrings (appendSeps S seps)).drop (T'.length - t.rep.getD v 0 - prefLen)).take
        (shortestNodeStr T'.reverse t v).length := by
    simpa only [hlen_w] using hocc.2
  have hslice := origPos_slice_eq (S := S) (seps := seps) (origPos := origPos)
    (w := shortestNodeStr T'.reverse t v) (pos := T'.length - t.rep.getD v 0 - prefLen)
    hsep_ge horig (by omega) hlt_all (by omega) hocc_eq
  exact ⟨by omega, by rw [hlen_w] at hslice; exact hslice.2⟩

/-- **Exact Equivalence for `B = 1^k` (`allOnes`) 2-Segment Streams**:
Given a 2-segment triple stream `(c0, c1)` at `outBase`:
- Segment 0 (`[0, c0)`): length-1 gap triples `(0, 0, c)` for `c ∈ [0, σ) \ Char(0)`,
- Segment 1 (`[c0, c0 + c1)`): diff triples for non-sep `v > 0` with
  `∀ i, shortestNodeStr v <:+: S i` and `b ∈ schar_allOnes(parent v) \ Char(v)`,
`decodeMawTriples (concatStrings S) (readMemSlice mem outBase (3 * (c0 + c1)))` is duplicate-free
(`Nodup`) and contains the EXACT set `{w ∈ mawFamily S (fun _ => true) | ∀ c ∈ w, c < σ}`! -/
theorem b11_stream_decode_exact {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {origPos : ℕ → ℕ}
    (horig : ∀ i : Fin k, ∀ r < (S i).length,
      origPos (stringOffset (appendSeps S seps) i + r) = stringOffset S i + r)
    {mem : ℕ → ℕ} {outBase c0 c1 : ℕ}
    (hseg0 : ∀ t < c0,
      mem (outBase + 3 * t) = 0 ∧ mem (outBase + 3 * t + 1) = 0 ∧
      mem (outBase + 3 * t + 2) < σ ∧
      ∀ z, (0, mem (outBase + 3 * t + 2), z) ∈
        prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
          (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (buildLCPTree (concatStrings (appendSeps S seps)).length
              (suffixArray (concatStrings (appendSeps S seps)).reverse)
              (lcpArray (concatStrings (appendSeps S seps)).reverse
                (suffixArray (concatStrings (appendSeps S seps)).reverse)))) →
        isSepNodeBool (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = true)
    (hseg0_sort : ∀ t₁ t₂, t₁ < t₂ → t₂ < c0 →
      mem (outBase + 3 * t₁ + 2) < mem (outBase + 3 * t₂ + 2))
    (hseg0_bwd : ∀ c < σ,
      (∀ z, (0, c, z) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) →
        isSepNodeBool (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = true) →
      ∃ t < c0, mem (outBase + 3 * t + 2) = c)
    (hseg1 : ∃ idx1 : ℕ → ℕ × ℕ,
      (∀ t < c1,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let v := (idx1 t).1; let b := (idx1 t).2
        let p := tTree.parent.getD v 0
        let prefLen := tTree.depth.getD p 0 + 1
        0 < v ∧ dawgReachable T'.reverse tTree seps raw v ∧
        isSepNodeBool T'.reverse tTree seps v = false ∧
        (∀ i, shortestNodeStr T'.reverse tTree v <:+: S i) ∧
        (∃ z, (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw ∧
          isSepNodeBool T'.reverse tTree seps z = false ∧
          (∀ i, shortestNodeStr T'.reverse tTree z <:+: S i)) ∧
        (∀ z, (v, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z = true) ∧
        mem (outBase + 3 * (c0 + t)) = origPos (T'.length - tTree.rep.getD v 0 - prefLen) ∧
        mem (outBase + 3 * (c0 + t) + 1) = prefLen ∧
        mem (outBase + 3 * (c0 + t) + 2) = b) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < c1 →
        (idx1 t₁).1 < (idx1 t₂).1 ∨ ((idx1 t₁).1 = (idx1 t₂).1 ∧ (idx1 t₁).2 < (idx1 t₂).2)) ∧
      (∀ v b z,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let p := tTree.parent.getD v 0
        0 < v → dawgReachable T'.reverse tTree seps raw v →
        isSepNodeBool T'.reverse tTree seps v = false →
        (∀ i, shortestNodeStr T'.reverse tTree v <:+: S i) →
        (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
        isSepNodeBool T'.reverse tTree seps z = false →
        (∀ i, shortestNodeStr T'.reverse tTree z <:+: S i) →
        (∀ z', (v, b, z') ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z' = true) →
        ∃ t < c1, idx1 t = (v, b))) :
    let out := decodeMawTriples (concatStrings S) (readMemSlice mem outBase (3 * (c0 + c1)))
    out.Nodup ∧ (∀ w, w ∈ out ↔ w ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ w, c < σ) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  set pruned := prunedDawgEdges T'.reverse tTree seps raw
  set total := c0 + c1
  set out := decodeMawTriples (concatStrings S) (readMemSlice mem outBase (3 * total))
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, _, hiso_inj, hiso_surj, hiso_edge, _, _⟩ := hiso
  have hout_len : out.length = total := by simp [out, decodeMawTriples_val, readMemSlice_val]
  have hroot_reach : dawgReachable T'.reverse tTree seps raw 0 := ⟨[], .nil 0⟩
  have hsub_iff : ∀ (w : List ℕ), (∀ c ∈ w, c < σ) → ∀ i, w <:+: S' i ↔ w <:+: S i :=
    fun w hw i => infix_append_singleton_iff_of_not_mem (fun hm => by
      have := hw _ hm; have := hsep_ge i; omega)
  have hsh_cons : ∀ v, 0 < v → dawgReachable T'.reverse tTree seps raw v →
      ∃ a u, shortestNodeStr T'.reverse tTree v = a :: u := fun v hv0 hrv => by
    cases h : shortestNodeStr T'.reverse tTree v with
    | nil =>
      exfalso
      have hveq : v = 0 := hiso_inj v 0 hrv hroot_reach (by
        rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, h,
          shortestNodeStr_zero])
      omega
    | cons a u => exact ⟨a, u, rfl⟩
  have hns0 : isSepNodeBool T'.reverse tTree seps 0 = false := by
    cases hb' : isSepNodeBool T'.reverse tTree seps 0
    · rfl
    · exact absurd (isSepNodeBool_eq_true.mp hb').1 (by omega)
  obtain ⟨idx1, h1_fwd, h1_sort, h1_bwd⟩ := hseg1
  have hseg0_dec : ∀ t (ht : t < c0),
      out[t]'(by omega) = [mem (outBase + 3 * t + 2)] ∧
      out[t]'(by omega) ∈ mawFamily S (fun _ => true) ∧
      (∀ c ∈ out[t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨h0, h1, hc_lt, hno⟩ := hseg0 t ht
    have hdec : out[t]'(by omega) = [mem (outBase + 3 * t + 2)] := by
      rw [getElem_decodeMawTriples_slice (cnt := total) (ht := by omega), h0, h1]; simp
    have hnot : [mem (outBase + 3 * t + 2)] ∉ substrSetFamily S := by
      have hna := not_mem_substrSetFamily_of_no_nonsep_edge hchar hsep_ge hsep hc_lt
        hroot_reach hns0 hno
      rw [← ht_def, shortestNodeStr_zero] at hna; simpa using hna
    refine ⟨hdec, ?_, by rw [hdec]; simp [hc_lt]⟩
    rw [hdec, mem_mawFamily_singleton_iff]
    exact ⟨fun i _ hm =>
        hnot (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, singleton_infix_iff.mpr hm⟩)),
      fun _ h => by cases h⟩
  have hseg1_dec : ∀ t (ht : t < c1),
      out[c0 + t]'(by omega) = shortestNodeStr T'.reverse tTree (idx1 t).1 ++ [(idx1 t).2] ∧
      out[c0 + t]'(by omega) ∈ mawFamily S (fun _ => true) ∧
      (∀ c ∈ out[c0 + t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨hv0, hrv, hnsv, hall_v, ⟨z, hpr, hnsz, hall_z⟩, hno, hm0, hm1, hm2⟩ := h1_fwd t ht
    rw [← ht_def] at hrv hnsv hall_v hpr hnsz hall_z hno hm0 hm1
    set v := (idx1 t).1; set b := (idx1 t).2; set p := tTree.parent.getD v 0
    have hdec_pref := shortestNodeStr_origPos_decode hchar hsep_ge hsep horig hv0 hrv hnsv
    dsimp only at hdec_pref; rw [← ht_def] at hdec_pref
    have hdec : out[c0 + t]'(by omega) = shortestNodeStr T'.reverse tTree v ++ [b] := by
      rw [getElem_decodeMawTriples_slice (cnt := total) (ht := by omega), hm0, hm1, hm2,
        hdec_pref.2]
    obtain ⟨a, u, hsh_v⟩ := hsh_cons v hv0 hrv
    have hpar := shortestNodeStr_tail_mem_parent hsep hv0 hrv hsh_v
    dsimp only at hpar; rw [← ht_def] at hpar
    obtain ⟨hrp, hu_in_p, _⟩ := hpar
    have hb_lt : b < σ := edge_char_lt_of_nonsep_dst hchar hsep hrp hpr hnsz
    have hv_lt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hnsv
    rw [← ht_def] at hv_lt_all
    have hw_lt : ∀ c ∈ shortestNodeStr T'.reverse tTree v ++ [b], c < σ := fun c hc => by
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · exact hv_lt_all c h1
      · exact hb_lt
    have hnot_sub : a :: (u ++ [b]) ∉ substrSetFamily S := by
      have hna := not_mem_substrSetFamily_of_no_nonsep_edge hchar hsep_ge hsep hb_lt hrv hnsv hno
      rw [← ht_def, hsh_v] at hna; simpa using hna
    obtain ⟨hrz, hedge_S⟩ := (hiso_edge p b z hrp).mp hpr
    obtain ⟨w', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
    simp only [Prod.mk.injEq] at heq
    have hub_in_z : u ++ [b] ∈ familyNodeClass S' tTree z := by
      have hu_ep : endPos S' u = endPos S' w' :=
        (mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S' tTree p ▸ hu_in_p)).trans
          (endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' tTree p ▸ heq.1))
      rw [heq.2.2, heq.2.1]; exact mem_endPosClass_iff.mpr (endPos_concat_congr hu_ep b')
    have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by rw [hsh_v]; simp [hc])
    have hz_lt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrz hnsz
    rw [← ht_def] at hz_lt_all
    have hall_ub : ∀ i, (u ++ [b]) <:+: S i := fun i => by
      have hep := mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S' tTree z ▸ hub_in_z)
      rw [← hsub_iff _ hub_lt i, infix_iff_exists_endPos, hep, ← infix_iff_exists_endPos,
        hsub_iff _ hz_lt_all i]
      exact hall_z i
    have hmaw : a :: (u ++ [b]) ∈ mawFamily S (fun _ => true) :=
      mem_mawFamily_allOnes_cons_append_iff.mpr ⟨hnot_sub, fun i => hsh_v ▸ hall_v i, hall_ub⟩
    rw [hdec, hsh_v, List.cons_append]
    exact ⟨rfl, hmaw, by simpa [hsh_v] using hw_lt⟩
  refine ⟨?_, fun w => ⟨?_, ?_⟩⟩
  · have hne_lt : ∀ t₁ t₂ (hlt : t₁ < t₂) (ht₂ : t₂ < out.length),
        out[t₁]'(by omega) ≠ out[t₂]'ht₂ := fun t₁ t₂ hlt ht₂ heq => by
      by_cases h1_0 : t₁ < c0
      · obtain ⟨hd1, _, _⟩ := hseg0_dec t₁ h1_0
        by_cases h2_0 : t₂ < c0
        · obtain ⟨hd2, _, _⟩ := hseg0_dec t₂ h2_0
          rw [hd1, hd2] at heq
          have := hseg0_sort t₁ t₂ hlt h2_0; injection heq; omega
        · have hlen1 : (out[t₁]'(by omega)).length = 1 := by rw [hd1]; simp
          have h2 := hseg1_dec (t₂ - c0) (by omega)
          have hidx : c0 + (t₂ - c0) = t₂ := by omega
          have hd2 := h2.1; simp only [hidx] at hd2
          have hv0 := (h1_fwd (t₂ - c0) (by omega)).1
          have hrv := (h1_fwd (t₂ - c0) (by omega)).2.1; rw [← ht_def] at hrv
          obtain ⟨a, u, hsh⟩ := hsh_cons _ hv0 hrv
          rw [heq, hd2, hsh] at hlen1; simp at hlen1
      · have h1 := hseg1_dec (t₁ - c0) (by omega)
        have h2 := hseg1_dec (t₂ - c0) (by omega)
        have hidx1 : c0 + (t₁ - c0) = t₁ := by omega
        have hidx2 : c0 + (t₂ - c0) = t₂ := by omega
        have hd1 := h1.1; have hd2 := h2.1; simp only [hidx1] at hd1; simp only [hidx2] at hd2
        rw [hd1, hd2] at heq
        have hr1 := (h1_fwd (t₁ - c0) (by omega)).2.1; rw [← ht_def] at hr1
        have hr2 := (h1_fwd (t₂ - c0) (by omega)).2.1; rw [← ht_def] at hr2
        have hb_eq : (idx1 (t₁ - c0)).2 = (idx1 (t₂ - c0)).2 :=
          List.singleton_injective (List.append_inj_right' heq rfl)
        have hv_eq : (idx1 (t₁ - c0)).1 = (idx1 (t₂ - c0)).1 :=
          hiso_inj _ _ hr1 hr2 (by
            rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass,
              List.append_inj_left' heq rfl])
        rcases h1_sort (t₁ - c0) (t₂ - c0) (by omega) (by omega) with hlt_v | ⟨_, hlt_b⟩
        · omega
        · omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    dsimp only at heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd heq (hne_lt t₁ t₂ hlt ht₂)
    · rfl
    · exact absurd heq.symm (hne_lt t₂ t₁ hgt ht₁)
  · intro hw_mem
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw_mem
    by_cases h0 : t < c0
    · obtain ⟨_, hmaw, hlt⟩ := hseg0_dec t h0; exact ⟨hmaw, hlt⟩
    · have h := hseg1_dec (t - c0) (by omega)
      have hidx : c0 + (t - c0) = t := by omega
      exact ⟨by simpa only [hidx] using h.2.1, by simpa only [hidx] using h.2.2⟩
  · rintro ⟨hmaw, hw_lt⟩
    obtain ⟨i₁⟩ := ‹Nonempty (Fin k)›
    cases w with
    | nil =>
      exfalso; exact (mem_maw_iff.mp ((mem_mawFamily_iff.mp hmaw).1 i₁ rfl)).1 List.nil_infix
    | cons a rest =>
      cases rest using List.reverseRecOn with
      | nil =>
        have ha_lt : a < σ := hw_lt a (by simp)
        obtain ⟨hnot, _⟩ := mem_mawFamily_singleton_iff.mp hmaw
        have hno0 : ∀ z, (0, a, z) ∈ pruned → isSepNodeBool T'.reverse tTree seps z = true :=
          fun z hpr => by
            by_contra hfl
            have hnsz : isSepNodeBool T'.reverse tTree seps z = false := by
              cases hb' : isSepNodeBool T'.reverse tTree seps z
              · rfl
              · exact absurd hb' hfl
            obtain ⟨hrz, hedge_S⟩ := (hiso_edge 0 a z hroot_reach).mp hpr
            obtain ⟨w', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
            simp only [Prod.mk.injEq] at heq
            have ha_in_z : [a] ∈ familyNodeClass S' tTree z := by
              have h0_ep : endPos S' [] = endPos S' w' :=
                endPosClass_eq_iff.mp (by
                  rw [← shortestNodeStr_zero T'.reverse tTree, ← familyNodeClass_eq_endPosClass]
                  exact heq.1)
              rw [heq.2.2, heq.2.1]
              exact mem_endPosClass_iff.mpr (by simpa using endPos_concat_congr h0_ep b')
            have ha_S' := (mem_nodeClass_of_mem_familyNodeClass hsep hrz ha_in_z).1
            obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp ha_S'
            exact hnot i rfl (singleton_infix_iff.mp ((hsub_iff [a] hw_lt i).mp hi))
        obtain ⟨t, ht, hteq⟩ := hseg0_bwd a ha_lt hno0
        have hd := (hseg0_dec t ht).1; rw [hteq] at hd
        exact hd ▸ List.getElem_mem (by omega : t < out.length)
      | append_singleton u b =>
        obtain ⟨v, ⟨_, hv0, hrv, hnsv, hsh_v⟩, _⟩ :=
          mawFamily_prefix_eq_shortestNodeStr ⟨i₁, rfl⟩ hsep_ge hsep hmaw hw_lt
        rw [← ht_def] at hrv hnsv hsh_v
        have hpar := shortestNodeStr_tail_mem_parent hsep hv0 hrv hsh_v
        dsimp only at hpar; rw [← ht_def] at hpar
        obtain ⟨hrp, hu_in_p, _⟩ := hpar
        set p := tTree.parent.getD v 0
        obtain ⟨hnot_sub, hall_au, hall_ub⟩ := mem_mawFamily_allOnes_cons_append_iff.mp hmaw
        have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by simp [hc])
        have hub_S' : u ++ [b] ∈ substrSetFamily S' :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨i₁, (hsub_iff _ hub_lt i₁).mpr (hall_ub i₁)⟩)
        have hu_S' : u ∈ substrSetFamily S' :=
          substrSetFamily_closed_infix (List.prefix_append u [b]).isInfix hub_S'
        have hedge_S : (familyNodeClass S' tTree p, b, endPosClass S' (u ++ [b])) ∈
            dawgEdges S' := by
          have hp_eq : familyNodeClass S' tTree p = endPosClass S' u := by
            rw [familyNodeClass_eq_endPosClass]
            exact endPosClass_eq_iff.mpr
              (mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S' tTree p ▸ hu_in_p)).symm
          rw [hp_eq]; exact mem_dawgEdges_iff.mpr ⟨u, b, hu_S', hub_S', rfl⟩
        obtain ⟨z_ub, hrz, hfz⟩ := hiso_surj (endPosClass S' (u ++ [b]))
          (mem_dawgVertices_iff.mpr ⟨u ++ [b], hub_S', rfl⟩)
        have hpr_ub : (p, b, z_ub) ∈ pruned :=
          (hiso_edge p b z_ub hrp).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
        have hns_ub : isSepNodeBool T'.reverse tTree seps z_ub = false := by
          have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
            (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])) hub_lt hrz
            (by rw [hfz]; exact mem_endPosClass_self S' _)
          rw [← ht_def] at h; exact h
        have hall_zub : ∀ i, shortestNodeStr T'.reverse tTree z_ub <:+: S i := fun i => by
          have hz_lt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrz hns_ub
          rw [← ht_def] at hz_lt_all
          have hep := endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' tTree z_ub ▸ hfz)
          rw [← hsub_iff _ hz_lt_all i, infix_iff_exists_endPos, hep, ← infix_iff_exists_endPos,
            hsub_iff _ hub_lt i]
          exact hall_ub i
        have hno_v : ∀ z', (v, b, z') ∈ pruned →
            isSepNodeBool T'.reverse tTree seps z' = true := fun z' hpr' => by
          by_contra hfl
          have hns' : isSepNodeBool T'.reverse tTree seps z' = false := by
            cases hb' : isSepNodeBool T'.reverse tTree seps z'
            · rfl
            · exact absurd hb' hfl
          obtain ⟨hrz', hedge_S'⟩ := (hiso_edge v b z' hrv).mp hpr'
          obtain ⟨w', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S'
          simp only [Prod.mk.injEq] at heq
          have haub_in_z' : a :: (u ++ [b]) ∈ familyNodeClass S' tTree z' := by
            have hv_ep : endPos S' (a :: u) = endPos S' w' :=
              endPosClass_eq_iff.mp (by rw [← hsh_v, ← familyNodeClass_eq_endPosClass]; exact heq.1)
            rw [heq.2.2, heq.2.1]
            exact mem_endPosClass_iff.mpr (by simpa using endPos_concat_congr hv_ep b')
          have haub_S' := (mem_nodeClass_of_mem_familyNodeClass hsep hrz' haub_in_z').1
          obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp haub_S'
          exact hnot_sub (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, (hsub_iff _ hw_lt i).mp hi⟩))
        obtain ⟨t, ht, hteq⟩ := h1_bwd v b z_ub hv0 hrv hnsv (fun i => hsh_v ▸ hall_au i)
          hpr_ub hns_ub hall_zub hno_v
        have hd := (hseg1_dec t ht).1
        rw [hteq, hsh_v, List.cons_append] at hd
        exact hd ▸ List.getElem_mem (by omega : c0 + t < out.length)

end

end Papers.arxiv_2307_01967
