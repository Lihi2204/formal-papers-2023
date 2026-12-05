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

public import Papers.arxiv_2307_01967.SpinePruning
public import Papers.arxiv_2307_01967.TwoStringTheory
import Papers.arxiv_2307_01967.LCPTree
import Papers.arxiv_2307_01967.SuffixTreeDAWG
import Mathlib.Tactic.FinCases

/-!
# End-Marker Invariance and DAWG-to-MAW Bridge Lemmas

Bridges the spine-pruned multi-string DAWG (`SpinePruning.lean`) on end-marker-terminated strings
`S' i = S i ++ [seps i]` to generalized minimal absent words `mawFamily S B` over the original
strings `S` (`main.tex:485-863`):
1. Unconditional unique end-marker wrapping (`appendSeps`, `hasUniqueEndMarkers_appendSeps`) and
   substring/label invariance for end-marker-free words (`infix_append_singleton_iff_of_not_mem`,
   `wordTwoLabel_append_seps_eq`).
2. `shortestNodeStr` prefix-slice decoding on `concatStrings S` (`shortestNodeStr_nonsep_chars_lt`,
   `shortestNodeStr_two_slice_eq`) and the universal unique-shortest-prefix bijection
   (`mawFamily_prefix_eq_shortestNodeStr`) for arbitrary `k` and `B ≠ 0^k`.
3. The `O(1)`-per-edge suffix-node depth criterion (`dawg_edge_ub_node_cases`) characterizing the
   node of `ub` as either `z` (when `depth[parent[z]] ≤ depth[parent[v]]`) or `parent[z]` (when
   `depth[parent[z]] = depth[parent[v]] + 1`).

## Main definitions

* `Papers.arxiv_2307_01967.appendSeps`: append distinct end-markers `seps i` to each `S i`.
* `Papers.arxiv_2307_01967.decodeMawTriples`: decode flat `(startPos, prefLen, lastChar)`
  triples against `T` into `List (List ℕ)`.

## Main results

* `Papers.arxiv_2307_01967.hasUniqueEndMarkers_appendSeps`.
* `Papers.arxiv_2307_01967.shortestNodeStr_nonsep_chars_lt`.
* `Papers.arxiv_2307_01967.mawFamily_prefix_eq_shortestNodeStr`.
* `Papers.arxiv_2307_01967.dawg_edge_ub_node_cases`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

private theorem list_getD_eq_getElem_tb {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem concatStrings_pos_of_sep {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} (hsep : HasUniqueEndMarkers S seps) :
    0 < (concatStrings S).length := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
  obtain ⟨body, hSi₀⟩ := hsep.ends_with i₀
  have h1 : 0 < (S i₀).length := by rw [hSi₀]; simp
  have h2 := stringOffset_add_length_le S i₀
  omega

private theorem familyNodeClass_eq_of_dawgPath {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {w : List ℕ} {x : ℕ} :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pruned := prunedDawgEdges T.reverse t seps raw
    DawgPath pruned 0 w x → familyNodeClass S t x = endPosClass S w := by
  dsimp only
  have hiso := spine_pruning_isomorphism hsep (isSuffixArray_suffixArray (concatStrings S).reverse)
  obtain ⟨_, _, _, _, hiso_edge, _, _⟩ := hiso
  intro hp
  induction hp with
  | nil =>
    rw [familyNodeClass_eq_endPosClass, shortestNodeStr_zero]
  | @snoc y z b u hp_u hedge ih =>
    have hry := show dawgReachable _ _ _ _ y from ⟨u, hp_u⟩
    have hedge_S := (hiso_edge y b z hry).mp hedge |>.2
    obtain ⟨u', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
    simp only [Prod.mk.injEq] at heq
    have hu : endPos S u = endPos S u' := endPosClass_eq_iff.mp (ih.symm.trans heq.1)
    rw [heq.2.2, heq.2.1]
    exact endPosClass_eq_iff.mpr (endPos_concat_congr hu b').symm

public section

/-- Any word `w ∈ familyNodeClass S t v` of a reachable vertex `v` in `DAWG(S)` belongs to
`substrSetFamily S` and `nodeClass (concatStrings S) t v`, with length in
`[depth[parent[v]] + 1, depth[v]]` (for `0 < v`). -/
theorem mem_nodeClass_of_mem_familyNodeClass {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {v : ℕ} {w : List ℕ}
    (hrv : dawgReachable (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) seps
      (rawDawgEdges (concatStrings S).reverse
        (suffixArray (concatStrings S).reverse)
        (buildLCPTree (concatStrings S).length
          (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse
            (suffixArray (concatStrings S).reverse)))) v)
    (hw_mem : w ∈ familyNodeClass S
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) v) :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    w ∈ substrSetFamily S ∧ w ∈ nodeClass T t v ∧
      w.length ≤ t.depth.getD v 0 ∧
      (0 < v → t.depth.getD (t.parent.getD v 0) 0 + 1 ≤ w.length) := by
  dsimp only
  set T := concatStrings S
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  set pruned := prunedDawgEdges T.reverse t seps raw
  have hsa := isSuffixArray_suffixArray T.reverse
  have hT_pos : 0 < T.length := concatStrings_pos_of_sep hsep
  have hbij := dawg_lcpTree_bijection hsa hT_pos
  dsimp only at hbij; rw [← ht_def] at hbij
  obtain ⟨hbij_mem, _, hbij_surj, hbij_slink⟩ := hbij
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨hpath, hiso_v, hiso_inj, _, _, _, _⟩ := hiso
  have hep : endPos S w = endPos S (shortestNodeStr T.reverse t v) := by
    rw [familyNodeClass_eq_endPosClass] at hw_mem
    exact mem_endPosClass_iff.mp hw_mem
  have hw_sub : w ∈ substrSetFamily S := by
    rw [← endPos_nonempty_iff, hep]
    exact endPos_nonempty_iff.mpr (hiso_v v hrv).2.1
  have hw_T : w ∈ substrSetFamily ![T] :=
    mem_substrSetFamily_iff.mpr
      (Or.inr ⟨(0 : Fin 1), ((mem_substrSetFamily_iff_concat_noInternalSep hsep).mp hw_sub).1⟩)
  obtain ⟨v', hv'_lt, hv'_cls⟩ :=
    hbij_surj (endPosClass ![T] w) (mem_dawgVertices_iff.mpr ⟨w, hw_T, rfl⟩)
  have hw_in_v' : w ∈ nodeClass T t v' := hv'_cls.symm ▸ mem_endPosClass_self ![T] w
  have hpw : DawgPath pruned 0 w v' := (hpath w v').mpr ⟨hw_sub, hv'_lt, hw_in_v'⟩
  have hfv' : familyNodeClass S t v' = endPosClass S w :=
    familyNodeClass_eq_of_dawgPath hsep hpw
  have hfv_eq : familyNodeClass S t v' = familyNodeClass S t v :=
    hfv'.trans (by rw [familyNodeClass_eq_endPosClass]; exact endPosClass_eq_iff.mpr hep)
  have hv_eq : v' = v := hiso_inj v' v ⟨w, hpw⟩ hrv hfv_eq
  rcases hv_eq with rfl
  exact ⟨hw_sub, hw_in_v', (hbij_mem v' hv'_lt).2 w hw_in_v',
    fun hv0 => (hbij_slink v' hv0 hv'_lt).1 w hw_in_v'⟩

/-- If `v > 0` is reachable in `DAWG(S)` and `shortestNodeStr T.reverse t v = a :: u`, then
`p = t.parent.getD v 0` is reachable and `u ∈ familyNodeClass S t p` (so `p` is the DAWG vertex
of `u` and `u.length = t.depth.getD p 0`). -/
theorem shortestNodeStr_tail_mem_parent {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {v a : ℕ} {u : List ℕ}
    (hv0 : 0 < v)
    (hrv : dawgReachable (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) seps
      (rawDawgEdges (concatStrings S).reverse
        (suffixArray (concatStrings S).reverse)
        (buildLCPTree (concatStrings S).length
          (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse
            (suffixArray (concatStrings S).reverse)))) v)
    (hshort : shortestNodeStr (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) v = a :: u) :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let p := t.parent.getD v 0
    dawgReachable T.reverse t seps raw p ∧
      u ∈ familyNodeClass S t p ∧
      u.length = t.depth.getD p 0 := by
  dsimp only
  set T := concatStrings S
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  set p := t.parent.getD v 0
  have hsa := isSuffixArray_suffixArray T.reverse
  have hT_pos : 0 < T.length := concatStrings_pos_of_sep hsep
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, _, _, _, hiso_sl, _⟩ := hiso
  have hv_lt : v < t.numNodes := (hiso_v v hrv).1
  obtain ⟨hrp, hsl⟩ := hiso_sl v hv0 hrv
  obtain ⟨a1, w1, _, _, _, heq_sl⟩ := mem_dawgSuffixLinks_iff.mp hsl
  simp only [Prod.mk.injEq] at heq_sl
  have hw1_in_p : w1 ∈ familyNodeClass S t p := by
    rw [heq_sl.2.2]; exact mem_endPosClass_self S w1
  have ha1w1_in_v : a1 :: w1 ∈ familyNodeClass S t v := by
    rw [heq_sl.1]; exact mem_endPosClass_self S (a1 :: w1)
  have hw1_le : w1.length ≤ t.depth.getD p 0 := by
    have h := (mem_nodeClass_of_mem_familyNodeClass hsep hrp hw1_in_p).2.2.1
    rwa [← ht_def] at h
  have ha1w1_ge : t.depth.getD p 0 + 1 ≤ (a1 :: w1).length := by
    have h := (mem_nodeClass_of_mem_familyNodeClass hsep hrv ha1w1_in_v).2.2.2 hv0
    rwa [← ht_def] at h
  have hw1_len : w1.length = t.depth.getD p 0 := by simp only [List.length_cons] at ha1w1_ge; omega
  have hcl : (concatStrings S).length = T.length := rfl
  have hsh_len : (a :: u).length = t.depth.getD p 0 + 1 := by
    rw [← hshort, shortestNodeStr_of_ne_zero T.reverse t (by omega)]
    simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
    have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
    have h1 := hnd.2.2.1; have h2 := hnd.2.2.2.2.2.2.1
    dsimp only [p] at *; omega
  have hsh_in_v : a :: u ∈ familyNodeClass S t v := by
    rw [familyNodeClass_eq_endPosClass, hshort]; exact mem_endPosClass_self S (a :: u)
  have hep_eq : endPos S (a :: u) = endPos S (a1 :: w1) := by
    have h1 := mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S t v ▸ hsh_in_v)
    have h2 := mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S t v ▸ ha1w1_in_v)
    exact h1.trans h2.symm
  have heq_cons : a :: u = a1 :: w1 :=
    eq_of_endPos_eq_of_length_eq (hshort ▸ (hiso_v v hrv).2.1) hep_eq (by
      simp only [List.length_cons] at hsh_len ⊢; omega)
  have hu_eq : u = w1 := (List.cons.inj heq_cons).2
  exact ⟨hrp, hu_eq ▸ hw1_in_p, hu_eq ▸ hw1_len⟩

/-- Append end-marker `seps i` to each string `S i`. -/
@[expose] def appendSeps {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ) : Fin k → List ℕ :=
  fun i => S i ++ [seps i]

/-- Pointwise evaluation of `appendSeps`. -/
theorem appendSeps_apply {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ) (i : Fin k) :
    appendSeps S seps i = S i ++ [seps i] := rfl

/-- Decode a flat list of 3-word triples `(startPos, prefLen, lastChar)` against a reference
concatenated string `T` into words `(T.drop startPos).take prefLen ++ [lastChar]`. -/
@[expose] def decodeMawTriples (T out : List ℕ) : List (List ℕ) :=
  (List.range (out.length / 3)).map fun t =>
    (T.drop (out.getD (3 * t) 0)).take (out.getD (3 * t + 1) 0) ++ [out.getD (3 * t + 2) 0]

/-- Evaluation equation for `decodeMawTriples`. -/
theorem decodeMawTriples_val (T out : List ℕ) :
    decodeMawTriples T out =
      (List.range (out.length / 3)).map fun t =>
        (T.drop (out.getD (3 * t) 0)).take (out.getD (3 * t + 1) 0) ++
          [out.getD (3 * t + 2) 0] := rfl

/-- Appending pairwise distinct characters strictly above all input characters satisfies
`HasUniqueEndMarkers`. -/
theorem hasUniqueEndMarkers_appendSeps {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ)
    (hgt : ∀ i j, ∀ c ∈ S j, c < seps i) (hinj : Function.Injective seps) :
    HasUniqueEndMarkers (appendSeps S seps) seps := by
  refine ⟨fun i => ⟨S i, rfl⟩, fun i j pos hpos heq => ?_⟩
  simp only [appendSeps, List.length_append, List.length_singleton] at hpos
  by_cases hlt : pos < (S j).length
  · have hget : (appendSeps S seps j)[pos]'(by
        simp [appendSeps]; omega) = (S j)[pos] := by
      simp only [appendSeps]; rw [List.getElem_append_left hlt]
    rw [hget] at heq
    have hlt_c := hgt i j _ (List.getElem_mem hlt)
    omega
  · have hpos_eq : pos = (S j).length := by omega
    subst hpos_eq
    have hget : (appendSeps S seps j)[(S j).length]'(by simp [appendSeps]) = seps j := by
      simp [appendSeps]
    rw [hget] at heq
    have hji : j = i := hinj heq
    subst hji
    exact ⟨rfl, by simp [appendSeps]⟩

/-- Any word not containing `sep` is a substring of `S ++ [sep]` iff it is a substring of `S`. -/
theorem infix_append_singleton_iff_of_not_mem {α : Type*} {w S : List α} {sep : α}
    (hnot : sep ∉ w) : w <:+: (S ++ [sep]) ↔ w <:+: S := by
  constructor
  · rintro ⟨pre, suf, hps⟩
    cases suf with
    | nil =>
      rw [List.append_nil] at hps
      cases w using List.reverseRecOn with
      | nil => exact List.nil_infix
      | append_singleton w' c =>
        rw [← List.append_assoc] at hps
        have hcs : c = sep := List.singleton_injective (List.append_inj_right' hps rfl)
        exact absurd (hcs ▸ by simp) hnot
    | cons x xs =>
      have hlen : (pre ++ w).length ≤ S.length := by
        have := congrArg List.length hps
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      have htake := congrArg (List.take S.length) hps
      rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl,
        List.take_append, List.take_of_length_le hlen] at htake
      exact ⟨pre, (x :: xs).take (S.length - (pre ++ w).length), by
        simpa [List.append_assoc] using htake⟩
  · intro h; exact h.trans List.infix_append_left

/-- For any word `w` avoiding both end-markers `sep₀, sep₁`, its two-string label in
`(S₀ ++ [sep₀], S₁ ++ [sep₁])` equals its label in `(S₀, S₁)`. -/
theorem wordTwoLabel_append_seps_eq {S₀ S₁ w : List ℕ} {sep₀ sep₁ : ℕ}
    (h0 : sep₀ ∉ w) (h1 : sep₁ ∉ w) :
    wordTwoLabel (S₀ ++ [sep₀]) (S₁ ++ [sep₁]) w = wordTwoLabel S₀ S₁ w := by
  by_cases hA : w <:+: S₀ <;> by_cases hB : w <:+: S₁
  · rw [wordTwoLabel_eq_both_iff.mpr ⟨(infix_append_singleton_iff_of_not_mem h0).mpr hA,
      (infix_append_singleton_iff_of_not_mem h1).mpr hB⟩,
      wordTwoLabel_eq_both_iff.mpr ⟨hA, hB⟩]
  · rw [wordTwoLabel_eq_only1_iff.mpr ⟨(infix_append_singleton_iff_of_not_mem h0).mpr hA,
      fun h => hB ((infix_append_singleton_iff_of_not_mem h1).mp h)⟩,
      wordTwoLabel_eq_only1_iff.mpr ⟨hA, hB⟩]
  · rw [wordTwoLabel_eq_only2_iff.mpr
      ⟨fun h => hA ((infix_append_singleton_iff_of_not_mem h0).mp h),
      (infix_append_singleton_iff_of_not_mem h1).mpr hB⟩,
      wordTwoLabel_eq_only2_iff.mpr ⟨hA, hB⟩]
  · rw [wordTwoLabel_eq_absent_iff.mpr
      ⟨fun h => hA ((infix_append_singleton_iff_of_not_mem h0).mp h),
      fun h => hB ((infix_append_singleton_iff_of_not_mem h1).mp h)⟩,
      wordTwoLabel_eq_absent_iff.mpr ⟨hA, hB⟩]

/-- For a reachable non-separator node `v` of `DAWG(appendSeps S seps)` where all original
characters are `< σ` and all `seps i ≥ σ`, every character of `shortestNodeStr v` is `< σ`. -/
theorem shortestNodeStr_nonsep_chars_lt {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {v : ℕ}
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
    ∀ c ∈ shortestNodeStr (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) v, c < σ := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa t
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₀).length := by simp [S', appendSeps]
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T'.length at h2; omega
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  set w := shortestNodeStr T'.reverse t v with hw_def
  intro c hc
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · rw [hw_def, shortestNodeStr_zero] at hc; cases hc
  · obtain ⟨hv_lt, hw_sub, _⟩ := hiso.2.1 v hrv
    rw [← hw_def] at hw_sub
    rcases (mem_substrSetFamily_iff_exists (S := S')).mp hw_sub with ⟨i, pre, suf, hps⟩
    have hc_in_Si : c ∈ S' i := by rw [← hps]; simp [hc]
    simp only [S', appendSeps, List.mem_append, List.mem_singleton] at hc_in_Si
    rcases hc_in_Si with hlt | rfl
    · exact hchar i c hlt
    · exfalso
      -- `seps i ∈ w` forces `w` to end at `seps i` (unique terminal occurrence in `S' i`)
      obtain ⟨p1, p2, hp12⟩ := List.append_of_mem hc
      have hpos_lt : (pre ++ p1).length < (S' i).length := by
        have := congrArg List.length hps; rw [hp12] at this
        simp only [List.length_append, List.length_cons] at this ⊢; omega
      have hget : (S' i)[(pre ++ p1).length]'hpos_lt = seps i := by
        have h1 : (pre ++ p1 ++ seps i :: (p2 ++ suf))[(pre ++ p1).length]'(by
            simp only [List.length_append, List.length_cons]; omega) = seps i := by
          rw [List.getElem_append_right le_rfl]; simp
        have heq_l : pre ++ p1 ++ seps i :: (p2 ++ suf) = S' i := by
          rw [← hps, hp12]; simp [List.append_assoc]
        simpa only [heq_l] using h1
      have hlast_pos := (hsep.unique_occ i i (pre ++ p1).length hpos_lt hget).2
      have hp2_nil : p2 = [] := by
        have := congrArg List.length hps; rw [hp12] at this
        simp only [List.length_append, List.length_cons] at this hlast_pos
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hw_ne : w ≠ [] := by rw [hp12]; simp
      have hw_last : w[w.length - 1]'(List.length_pos_of_ne_nil hw_ne |> fun h => by omega) =
          seps i := by
        have h1 : (p1 ++ [seps i])[(p1 ++ [seps i]).length - 1]'(by simp) = seps i := by
          rw [List.getElem_append_right (by simp)]; simp
        have hweq : w = p1 ++ [seps i] := by rw [hp12, hp2_nil]
        simpa only [← hweq] using h1
      have hocc := hiso.2.2.2.2.2.2 v w hv0 hrv
        (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' w)
      have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
      have hdep_pos : 0 < t.depth.getD v 0 := hnd.1
      have hdep_le : t.depth.getD v 0 ≤ T'.length - t.rep.getD v 0 := hnd.2.2.2.2.2.2.1
      have hw_le : w.length ≤ t.depth.getD v 0 := hocc.1
      have hlen_w : 0 < w.length := List.length_pos_of_ne_nil hw_ne
      have hcl : (concatStrings S').length = T'.length := rfl
      have hget_w := congrArg (fun l => l[w.length - 1]?) hocc.2
      rw [List.getElem?_eq_getElem (by omega), hw_last, List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, show T'.length - t.rep.getD v 0 - w.length + (w.length - 1) =
          T'.length - 1 - t.rep.getD v 0 by omega,
        List.getElem?_eq_getElem (by omega)] at hget_w
      have hT_eq := Option.some.inj hget_w
      have hv_sep : isSepNode T'.reverse t seps v := by
        refine ⟨hv0, i, ?_⟩
        rw [list_getD_eq_getElem_tb (by rw [List.length_reverse]; omega), List.getElem_reverse]
        exact hT_eq.symm
      exact absurd (isSepNodeBool_eq_true.mpr hv_sep) (by rw [hns]; decide)

/-- Slice-reindexing lemma for two strings: if `au` is a nonempty substring of
`T' = (S₀ ++ [sep₀]) ++ (S₁ ++ [sep₁])` at position `pos` containing neither `sep₀` nor `sep₁`,
then `au = ((S₀ ++ S₁).drop (if pos < S₀.length then pos else pos - 1)).take au.length`. -/
theorem two_string_slice_reindex {S₀ S₁ au : List ℕ} {sep₀ sep₁ pos : ℕ}
    (h0_not : sep₀ ∉ au) (h1_not : sep₁ ∉ au)
    (hau_ne : 0 < au.length)
    (hpos_le : pos + au.length ≤ (S₀ ++ [sep₀] ++ (S₁ ++ [sep₁])).length)
    (heq : au = ((S₀ ++ [sep₀] ++ (S₁ ++ [sep₁])).drop pos).take au.length) :
    au = ((S₀ ++ S₁).drop (if pos < S₀.length then pos else pos - 1)).take au.length := by
  set T' := S₀ ++ [sep₀] ++ (S₁ ++ [sep₁]) with hT'_def
  have hT'_len : T'.length = S₀.length + 1 + S₁.length + 1 := by
    simp only [hT'_def, List.length_append, List.length_singleton]; omega
  have hget_au : ∀ j (hj : j < au.length),
      T'[pos + j]'(by omega) = au[j] := fun j hj => by
    have h1 := congrArg (fun l => l[j]?) heq
    rw [List.getElem?_eq_getElem hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega)] at h1
    exact (Option.some.inj h1).symm
  have hT'_sep0 : T'[S₀.length]'(by omega) = sep₀ := by
    dsimp only [T']; rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]
    simp
  have hT'_sep1 : T'[S₀.length + 1 + S₁.length]'(by omega) = sep₁ := by
    dsimp only [T']
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
    simp
  by_cases hlt : pos < S₀.length
  · rw [ite_eq_left hlt]
    have hend : pos + au.length ≤ S₀.length := by
      by_contra hgt
      have hj : S₀.length - pos < au.length := by omega
      have h1 := hget_au (S₀.length - pos) hj
      have h2 : T'[pos + (S₀.length - pos)]'(by omega) = sep₀ := by
        convert hT'_sep0 using 2; omega
      exact h0_not ((h2.symm.trans h1) ▸ List.getElem_mem hj)
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega)]
    rw [← hget_au j hj1]
    dsimp only [T']
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
  · rw [ite_eq_right hlt]
    have hge : S₀.length + 1 ≤ pos := by
      by_contra hlt'
      have hpeq : pos = S₀.length := by omega
      have h1 := hget_au 0 hau_ne
      have h2 : T'[pos + 0]'(by omega) = sep₀ := by
        convert hT'_sep0 using 2
      exact h0_not ((h2.symm.trans h1) ▸ List.getElem_mem hau_ne)
    have hend : pos + au.length ≤ S₀.length + 1 + S₁.length := by
      by_contra hgt
      have hj : S₀.length + 1 + S₁.length - pos < au.length := by omega
      have h1 := hget_au (S₀.length + 1 + S₁.length - pos) hj
      have h2 : T'[pos + (S₀.length + 1 + S₁.length - pos)]'(by omega) = sep₁ := by
        convert hT'_sep1 using 2; omega
      exact h1_not ((h2.symm.trans h1) ▸ List.getElem_mem hj)
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_right (by omega)]
    rw [← hget_au j hj1]
    dsimp only [T']
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
    congr 1; simp only [List.length_append, List.length_singleton]; omega

/-- **Universal Unique-Shortest-Prefix Theorem for Generalized MAWs (`main.tex:503-510, 808-811`)**:
For any `k`-string family `S` over `[0, σ)`, any bit vector `B` with at least one `1`-bit
(`∃ i₀, B i₀ = true`), and any length-`≥ 2` generalized MAW `a :: u ++ [b] ∈ mawFamily S B` with
all characters `< σ`, there exists a UNIQUE reachable non-root non-separator node `v` of
`DAWG(appendSeps S seps)` such that `shortestNodeStr T'.reverse t v = a :: u`. -/
theorem mawFamily_prefix_eq_shortestNodeStr {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} {B : Fin k → Bool}
    (hB : ∃ i₀ : Fin k, B i₀ = true)
    (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {a b : ℕ} {u : List ℕ}
    (hmaw : a :: (u ++ [b]) ∈ mawFamily S B)
    (hw_lt : ∀ c ∈ a :: (u ++ [b]), c < σ) :
    let S' := appendSeps S seps
    let T' := concatStrings S'
    let sa := suffixArray T'.reverse
    let t := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
    let raw := rawDawgEdges T'.reverse sa t
    ∃! v, v < t.numNodes ∧ 0 < v ∧
      dawgReachable T'.reverse t seps raw v ∧
      isSepNodeBool T'.reverse t seps v = false ∧
      shortestNodeStr T'.reverse t v = a :: u := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa t
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₀).length := by simp [S', appendSeps]
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T'.length at h2; omega
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, hiso_inj, hiso_surj, _, hiso_sl, hiso_occ⟩ := hiso
  obtain ⟨i₀, hi₀⟩ := hB
  have hmaw0 := (mem_mawFamily_iff.mp hmaw).1 i₀ hi₀
  obtain ⟨haub_not, hau_in, hub_in⟩ := mem_maw_cons_append_iff.mp hmaw0
  have hau_in' : (a :: u) <:+: S' i₀ := hau_in.trans List.infix_append_left
  have hau_fam : a :: u ∈ substrSetFamily S' := mem_substrSetFamily_iff.mpr (Or.inr ⟨i₀, hau_in'⟩)
  obtain ⟨v, hrv, hfv⟩ := hiso_surj (endPosClass S' (a :: u))
    (mem_dawgVertices_iff.mpr ⟨a :: u, hau_fam, rfl⟩)
  have hv_lt : v < t.numNodes := (hiso_v v hrv).1
  have hep_v : endPos S' (shortestNodeStr T'.reverse t v) = endPos S' (a :: u) :=
    endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' t v ▸ hfv)
  have hv0 : 0 < v := by
    by_contra hz
    have hveq : v = 0 := by omega
    subst hveq
    rw [shortestNodeStr_zero] at hep_v
    exact endPos_ne_endPos_nil (List.cons_ne_nil a u) hep_v.symm
  -- `a :: u` must equal `shortestNodeStr T'.reverse t v`!
  have hshort_eq : shortestNodeStr T'.reverse t v = a :: u := by
    have hlen_short : (shortestNodeStr T'.reverse t v).length =
        t.depth.getD (t.parent.getD v 0) 0 + 1 := by
      rw [shortestNodeStr_of_ne_zero T'.reverse t (by omega)]
      simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
      have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
      have := hnd.2.2.1; have := hnd.2.2.2.2.2.2.1; omega
    have hshort_mem : shortestNodeStr T'.reverse t v ∈ familyNodeClass S' t v := by
      rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _
    have hau_mem : a :: u ∈ familyNodeClass S' t v := by
      rw [hfv]; exact mem_endPosClass_self S' _
    have hsuf_cases := suffix_or_suffix_of_endPos_eq hau_fam hep_v.symm
    -- First show `shortestNodeStr v` is a suffix of `a :: u` (and cannot be shorter than `a :: u`)
    have hnot_shorter : ¬ (shortestNodeStr T'.reverse t v).length < (a :: u).length := by
      intro hlt
      -- Then `shortestNodeStr v` is a proper suffix of `a :: u`, hence a suffix of `u`!
      have hsuf : shortestNodeStr T'.reverse t v <:+ a :: u := by
        rcases hsuf_cases with h1 | h2
        · exact absurd h1.length_le (not_le.mpr hlt)
        · exact h2
      have hsuf_u : shortestNodeStr T'.reverse t v <:+ u := by
        obtain ⟨p, hp⟩ := hsuf
        cases p with
        | nil => simp only [List.nil_append] at hp; rw [hp] at hlt; omega
        | cons x xs =>
          simp only [List.cons_append] at hp
          exact ⟨xs, (List.cons.inj hp).2⟩
      -- Any intermediate suffix `u` between `shortestNodeStr v` and `a :: u` has the same `endPos`!
      have hep_u : endPos S' u = endPos S' (a :: u) := by
        apply Set.Subset.antisymm
        · rw [← hep_v]; exact mem_endPos_of_suffix hsuf_u
        · exact mem_endPos_of_suffix (List.suffix_cons a u)
      have hep_ub := endPos_concat_congr hep_u b
      have hub_in' : u ++ [b] <:+: S' i₀ := hub_in.trans List.infix_append_left
      obtain ⟨pos, hpos⟩ := (infix_iff_exists_endPos (S := S') (i := i₀)).mp hub_in'
      have haub_in' : (a :: u) ++ [b] <:+: S' i₀ :=
        infix_iff_exists_endPos.mpr ⟨pos, hep_ub ▸ hpos⟩
      have hnot_sep : seps i₀ ∉ a :: (u ++ [b]) := fun hm => by
        have := hw_lt _ hm; have := hsep_ge i₀; omega
      exact haub_not ((infix_append_singleton_iff_of_not_mem hnot_sep).mp haub_in')
    have hmin_len : (shortestNodeStr T'.reverse t v).length ≤ (a :: u).length := by
      rw [hlen_short]
      exact (mem_nodeClass_of_mem_familyNodeClass hsep hrv hau_mem).2.2.2 hv0
    have hlen_eq : (shortestNodeStr T'.reverse t v).length = (a :: u).length := by omega
    rcases hsuf_cases with h1 | h2
    · exact (List.IsSuffix.eq_of_length h1 hlen_eq.symm).symm
    · exact List.IsSuffix.eq_of_length h2 hlen_eq
  -- Non-separator because all characters of `a :: u` are `< σ ≤ seps i`
  have hv_ns : isSepNodeBool T'.reverse t seps v = false := by
    by_contra htrue
    have htb : isSepNodeBool T'.reverse t seps v = true := by
      cases hb : isSepNodeBool T'.reverse t seps v
      · exact absurd hb htrue
      · rfl
    obtain ⟨_, i, hi⟩ := isSepNodeBool_eq_true.mp htb
    have hocc := hiso_occ v (a :: u) hv0 hrv (by
      rw [familyNodeClass_eq_endPosClass, hshort_eq]; exact mem_endPosClass_self S' _)
    have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
    have hdep_pos : 0 < t.depth.getD v 0 := hnd.1
    have hdep_le : t.depth.getD v 0 ≤ T'.length - t.rep.getD v 0 := hnd.2.2.2.2.2.2.1
    have hlen_au : 0 < (a :: u).length := by simp
    have hcl : (concatStrings S').length = T'.length := rfl
    have hget := congrArg (fun l => l[(a :: u).length - 1]?) hocc.2
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_drop,
      show T'.length - t.rep.getD v 0 - (a :: u).length + ((a :: u).length - 1) =
        T'.length - 1 - t.rep.getD v 0 by omega,
      List.getElem?_eq_getElem (by omega)] at hget
    have hT_sep : T'[T'.length - 1 - t.rep.getD v 0]'(by omega) = seps i := by
      rw [← List.getElem_reverse (i := t.rep.getD v 0) (by rw [List.length_reverse]; omega),
        ← list_getD_eq_getElem_tb (by rw [List.length_reverse]; omega)]
      exact hi
    rw [hT_sep] at hget
    have hlast_eq : (a :: u)[(a :: u).length - 1]'(by omega) = seps i := Option.some.inj hget
    have hmem_au : seps i ∈ a :: (u ++ [b]) := by
      have hm : seps i ∈ a :: u := hlast_eq ▸ List.getElem_mem (by omega)
      simp only [List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | hu'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hu')
    have := hw_lt _ hmem_au; have := hsep_ge i; omega
  refine ⟨v, ⟨hv_lt, hv0, hrv, hv_ns, hshort_eq⟩, fun v' ⟨_, _, hrv', _, hsh'⟩ => ?_⟩
  exact hiso_inj v' v hrv' hrv (by
    rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, hsh', hshort_eq])

/-- **`O(1)`-per-edge Suffix-Node Depth Criterion (`main.tex:516-540, 811-835`)**:
For any reachable non-root vertex `v` of `DAWG(S)` whose shortest string is `a :: u`
(of length `prefLen = depth[parent[v]] + 1`) and any pruned outgoing edge `(v, b, z)`, let
`pz = parent[z]`. Then `0 < z < t.numNodes`, `z` and `pz` are reachable,
`t.depth.getD pz 0 ≤ prefLen`, and:
- if `t.depth.getD pz 0 < prefLen`, then `u ++ [b] ∈ familyNodeClass S t z`;
- if `t.depth.getD pz 0 = prefLen`, then `u ++ [b] ∈ familyNodeClass S t pz`. -/
theorem dawg_edge_ub_node_cases {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {v b z a : ℕ} {u : List ℕ}
    (hv0 : 0 < v)
    (hrv : dawgReachable (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) seps
      (rawDawgEdges (concatStrings S).reverse
        (suffixArray (concatStrings S).reverse)
        (buildLCPTree (concatStrings S).length
          (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse
            (suffixArray (concatStrings S).reverse)))) v)
    (hshort_v : shortestNodeStr (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) v = a :: u)
    (hedge : (v, b, z) ∈ prunedDawgEdges (concatStrings S).reverse
      (buildLCPTree (concatStrings S).length
        (suffixArray (concatStrings S).reverse)
        (lcpArray (concatStrings S).reverse
          (suffixArray (concatStrings S).reverse))) seps
      (rawDawgEdges (concatStrings S).reverse
        (suffixArray (concatStrings S).reverse)
        (buildLCPTree (concatStrings S).length
          (suffixArray (concatStrings S).reverse)
          (lcpArray (concatStrings S).reverse
            (suffixArray (concatStrings S).reverse))))) :
    let T := concatStrings S
    let sa := suffixArray T.reverse
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pz := t.parent.getD z 0
    let prefLen := t.depth.getD (t.parent.getD v 0) 0 + 1
    0 < z ∧ z < t.numNodes ∧
      dawgReachable T.reverse t seps raw z ∧
      dawgReachable T.reverse t seps raw pz ∧
      t.depth.getD pz 0 ≤ prefLen ∧
      (t.depth.getD pz 0 < prefLen → u ++ [b] ∈ familyNodeClass S t z) ∧
      (t.depth.getD pz 0 = prefLen → u ++ [b] ∈ familyNodeClass S t pz) := by
  dsimp only
  set T := concatStrings S
  set sa := suffixArray T.reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  set raw := rawDawgEdges T.reverse sa t
  set pruned := prunedDawgEdges T.reverse t seps raw
  set pz := t.parent.getD z 0
  set prefLen := t.depth.getD (t.parent.getD v 0) 0 + 1
  have hsa := isSuffixArray_suffixArray T.reverse
  have hT_pos : 0 < T.length := concatStrings_pos_of_sep hsep
  have hspec := buildLCPTree_spec hsa (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hbij := dawg_lcpTree_bijection hsa hT_pos
  dsimp only at hbij; rw [← ht_def] at hbij
  obtain ⟨_, _, _, hbij_slink⟩ := hbij
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨hpath, hiso_v, _, _, hiso_edge, hiso_sl, hiso_occ⟩ := hiso
  have hv_lt : v < t.numNodes := (hiso_v v hrv).1
  obtain ⟨hrz, hedge_S⟩ := (hiso_edge v b z hrv).mp hedge
  have hz_lt : z < t.numNodes := (hiso_v z hrz).1
  have haub_in_z : a :: (u ++ [b]) ∈ familyNodeClass S t z := by
    obtain ⟨w', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
    simp only [Prod.mk.injEq] at heq
    have hw_ep : endPos S (a :: u) = endPos S w' := by
      have h1 := familyNodeClass_eq_endPosClass S t v ▸ heq.1
      rw [hshort_v] at h1
      exact endPosClass_eq_iff.mp h1
    rw [heq.2.2, heq.2.1]
    exact mem_endPosClass_iff.mpr (by
      simpa only [List.cons_append] using endPos_concat_congr hw_ep b')
  have hz0 : 0 < z := by
    by_contra hz
    have hzeq : z = 0 := by omega
    subst hzeq
    rw [familyNodeClass_eq_endPosClass, shortestNodeStr_zero] at haub_in_z
    exact endPos_ne_endPos_nil (List.cons_ne_nil a (u ++ [b])) (mem_endPosClass_iff.mp haub_in_z)
  obtain ⟨hrpz, hsl_z⟩ := hiso_sl z hz0 hrz
  obtain ⟨haub_sub, _, haub_le_dz, haub_ge_dpz⟩ :=
    mem_nodeClass_of_mem_familyNodeClass hsep hrz haub_in_z
  rw [← ht_def] at haub_le_dz haub_ge_dpz
  have hcl : (concatStrings S).length = T.length := rfl
  have hau_len : (a :: u).length = prefLen := by
    rw [← hshort_v, shortestNodeStr_of_ne_zero T.reverse t (by omega)]
    simp only [List.length_reverse, List.length_take, List.length_drop, List.length_reverse]
    have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
    have := hnd.2.2.1; have := hnd.2.2.2.2.2.2.1; omega
  have haub_len : (a :: (u ++ [b])).length = prefLen + 1 := by
    simp only [List.length_cons, List.length_append, List.length_nil] at hau_len ⊢; omega
  have hub_len : (u ++ [b]).length = prefLen := by
    simp only [List.length_cons] at haub_len; omega
  have hdpz_le : t.depth.getD pz 0 ≤ prefLen := by
    have := haub_ge_dpz hz0; change t.depth.getD pz 0 + 1 ≤ _ at this; omega
  have hub_sub : u ++ [b] ∈ substrSetFamily S :=
    substrSetFamily_closed_infix (List.suffix_cons a (u ++ [b])).isInfix haub_sub
  refine ⟨hz0, hz_lt, hrz, hrpz, hdpz_le, fun hlt => ?_, fun heq_d => ?_⟩
  · -- Case `depth[pz] < prefLen`: `u ++ [b] ∈ nodeClass T t z`, hence in `familyNodeClass S t z`
    have hocc_z := hiso_occ z (a :: (u ++ [b])) hz0 hrz haub_in_z
    have hnd_z := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz0 hz_lt
    have hdz_le : t.depth.getD z 0 ≤ T.length - t.rep.getD z 0 := hnd_z.2.2.2.2.2.2.1
    have hmem_d := (hbij_slink z hz0 hz_lt).2.1 prefLen hlt (by omega)
    have hub_eq : u ++ [b] = ((T.reverse.drop (t.rep.getD z 0)).take prefLen).reverse := by
      have htail := congrArg List.tail hocc_z.2
      simp only [List.tail_cons] at htail
      rw [htail]
      refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
      · simp only [List.length_tail, List.length_take, List.length_drop, List.length_reverse,
          haub_len]
        omega
      · simp only [List.length_tail, List.length_take, List.length_drop, haub_len] at hj1
        rw [List.getElem_tail, List.getElem_take, List.getElem_drop,
          List.getElem_reverse, List.getElem_take, List.getElem_drop, List.getElem_reverse]
        congr 1
        simp only [List.length_take, List.length_drop, List.length_reverse]
        omega
    have hub_nc : u ++ [b] ∈ nodeClass T t z := hub_eq ▸ hmem_d
    have hpw : DawgPath pruned 0 (u ++ [b]) z := (hpath (u ++ [b]) z).mpr ⟨hub_sub, hz_lt, hub_nc⟩
    have hfz := familyNodeClass_eq_of_dawgPath hsep hpw
    rw [hfz]; exact mem_endPosClass_self S (u ++ [b])
  · -- Case `depth[pz] = prefLen`: `u ++ [b]` is the longest string of `pz` (`hsl_z`)
    obtain ⟨a1, w1, _, _, _, heq_sl⟩ := mem_dawgSuffixLinks_iff.mp hsl_z
    simp only [Prod.mk.injEq] at heq_sl
    have hw1_in_pz : w1 ∈ familyNodeClass S t pz := by
      rw [heq_sl.2.2]; exact mem_endPosClass_self S w1
    have ha1w1_in_z : a1 :: w1 ∈ familyNodeClass S t z := by
      rw [heq_sl.1]; exact mem_endPosClass_self S (a1 :: w1)
    have hw1_le : w1.length ≤ t.depth.getD pz 0 := by
      have h := (mem_nodeClass_of_mem_familyNodeClass hsep hrpz hw1_in_pz).2.2.1
      rwa [← ht_def] at h
    have ha1w1_ge : t.depth.getD pz 0 + 1 ≤ (a1 :: w1).length := by
      have h := (mem_nodeClass_of_mem_familyNodeClass hsep hrz ha1w1_in_z).2.2.2 hz0
      rwa [← ht_def] at h
    have hw1_len : w1.length = prefLen := by simp only [List.length_cons] at ha1w1_ge; omega
    have hep_eq : endPos S (a :: (u ++ [b])) = endPos S (a1 :: w1) := by
      have h1 := mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S t z ▸ haub_in_z)
      have h2 := mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S t z ▸ ha1w1_in_z)
      exact h1.trans h2.symm
    have heq_cons : a :: (u ++ [b]) = a1 :: w1 :=
      eq_of_endPos_eq_of_length_eq haub_sub hep_eq (by
        simp only [List.length_cons]; omega)
    have hub_eq : u ++ [b] = w1 := (List.cons.inj heq_cons).2
    exact hub_eq ▸ hw1_in_pz

end

end Papers.arxiv_2307_01967
