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

public import Papers.arxiv_2307_01967.WordRAM.MawDecodeBridge

/-!
# Exact Decoding Equivalence for Unique-Zero (`B = 10` / `B = 01` / `z = 1`) MAW Streams

Proves `b10_stream_decode_exact`: any 4-segment output stream `(c0, c1, c2, c3)` produced by
`emitSingleListProg`, `emitCase1Prog`, `emitDiffLoopProg (3)`, and `emitDiffLoopProg (1)` on
`oneZeroNodeClass S i₀` decodes via `decodeMawTriples (concatStrings S)` to a duplicate-free list
containing the exact set `{w ∈ mawFamily S B | ∀ c ∈ w, c < σ}` (unifying Lemma 1, Theorem 2,
Corollary 1 `△`/`∪`, and Theorem 3 `z = 1`).

## Main results

* `Papers.arxiv_2307_01967.b10_stream_decode_exact`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

private theorem singleton_infix_iff' {α : Type*} {a : α} {l : List α} :
    [a] <:+: l ↔ a ∈ l :=
  ⟨fun ⟨s, t, h⟩ => by rw [← h]; simp,
   fun h => by obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩⟩

public section

/-- **Exact Equivalence for `B = 10` / Unique-Zero (`z = 1`) 4-Segment Streams**:
Given a 4-segment triple stream `(c0, c1, c2, c3)` at `outBase` whose segments encode:
- Segment 0 (`[0, c0)`): length-1 triples `(0, 0, c)` for root non-sep edges with `cls = 2`,
- Segment 1 (`[c0, c0 + c1)`): Case (1) triples `(origPos, prefLen, b)` for `isCase1Edge`,
- Segment 2 (`[c0 + c1, c0 + c1 + c2)`): `cls = 3` diff triples (`schar_1(parent v) \ Char(v)`),
- Segment 3 (`[c0 + c1 + c2, total)`): `cls = 1` diff triples (`schar_13(parent v) \ Char(v)`),
where `cls[v] = oneZeroNodeClass S i₀ (shortestNodeStr v)` on reachable nodes and `B` has unique
zero `i₀` (with `∃ j, j ≠ i₀`), `decodeMawTriples (concatStrings S)` on the `3 * total` output
words is duplicate-free (`Nodup`) and contains `{w ∈ mawFamily S B | ∀ c ∈ w, c < σ}`! -/
theorem b10_stream_decode_exact {k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} {B : Fin k → Bool} {i₀ : Fin k}
    (hB : ∀ i, B i = false ↔ i = i₀) (hne : ∃ j : Fin k, j ≠ i₀)
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    {origPos : ℕ → ℕ}
    (horig : ∀ i : Fin k, ∀ r < (S i).length,
      origPos (stringOffset (appendSeps S seps) i + r) = stringOffset S i + r)
    {mem : ℕ → ℕ} {outBase c0 c1 c2 c3 : ℕ}
    (hseg0 : ∀ t < c0,
      mem (outBase + 3 * t) = 0 ∧ mem (outBase + 3 * t + 1) = 0 ∧
      ∃ z, (0, mem (outBase + 3 * t + 2), z) ∈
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
                (suffixArray (concatStrings (appendSeps S seps)).reverse)))) ∧
        isSepNodeBool (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = false ∧
        oneZeroNodeClass S i₀ (shortestNodeStr (concatStrings (appendSeps S seps)).reverse
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse))) z) = 2)
    (hseg0_sort : ∀ t₁ t₂, t₁ < t₂ → t₂ < c0 →
      mem (outBase + 3 * t₁ + 2) < mem (outBase + 3 * t₂ + 2))
    (hseg0_bwd : ∀ c z,
      (0, c, z) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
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
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps z = false →
      oneZeroNodeClass S i₀ (shortestNodeStr (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) z) = 2 →
      ∃ t < c0, mem (outBase + 3 * t + 2) = c)
    (hseg1 : ∃ idx1 : ℕ → ℕ × ℕ,
      (∀ t < c1,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let v := (idx1 t).1; let b := (idx1 t).2
        let prefLen := tTree.depth.getD (tTree.parent.getD v 0) 0 + 1
        0 < v ∧ dawgReachable T'.reverse tTree seps raw v ∧
        isSepNodeBool T'.reverse tTree seps v = false ∧
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 ∧
        (∃ z, (v, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw ∧
          isSepNodeBool T'.reverse tTree seps z = false ∧
          oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 2 ∧
          tTree.depth.getD (tTree.parent.getD z 0) 0 = prefLen ∧
          oneZeroNodeClass S i₀
            (shortestNodeStr T'.reverse tTree (tTree.parent.getD z 0)) = 3) ∧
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
        let prefLen := tTree.depth.getD (tTree.parent.getD v 0) 0 + 1
        0 < v → dawgReachable T'.reverse tTree seps raw v →
        isSepNodeBool T'.reverse tTree seps v = false →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 →
        (v, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
        isSepNodeBool T'.reverse tTree seps z = false →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 2 →
        tTree.depth.getD (tTree.parent.getD z 0) 0 = prefLen →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree (tTree.parent.getD z 0)) = 3 →
        ∃ t < c1, idx1 t = (v, b)))
    (hseg2 : ∃ idx2 : ℕ → ℕ × ℕ,
      (∀ t < c2,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let v := (idx2 t).1; let b := (idx2 t).2
        let p := tTree.parent.getD v 0
        let prefLen := tTree.depth.getD p 0 + 1
        0 < v ∧ dawgReachable T'.reverse tTree seps raw v ∧
        isSepNodeBool T'.reverse tTree seps v = false ∧
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 ∧
        (∃ z, (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw ∧
          isSepNodeBool T'.reverse tTree seps z = false ∧
          oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 1) ∧
        (∀ z, (v, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z = true) ∧
        mem (outBase + 3 * (c0 + c1 + t)) = origPos (T'.length - tTree.rep.getD v 0 - prefLen) ∧
        mem (outBase + 3 * (c0 + c1 + t) + 1) = prefLen ∧
        mem (outBase + 3 * (c0 + c1 + t) + 2) = b) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < c2 →
        (idx2 t₁).1 < (idx2 t₂).1 ∨ ((idx2 t₁).1 = (idx2 t₂).1 ∧ (idx2 t₁).2 < (idx2 t₂).2)) ∧
      (∀ v b z,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let p := tTree.parent.getD v 0
        0 < v → dawgReachable T'.reverse tTree seps raw v →
        isSepNodeBool T'.reverse tTree seps v = false →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 →
        (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
        isSepNodeBool T'.reverse tTree seps z = false →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 1 →
        (∀ z', (v, b, z') ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z' = true) →
        ∃ t < c2, idx2 t = (v, b)))
    (hseg3 : ∃ idx3 : ℕ → ℕ × ℕ,
      (∀ t < c3,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let v := (idx3 t).1; let b := (idx3 t).2
        let p := tTree.parent.getD v 0
        let prefLen := tTree.depth.getD p 0 + 1
        0 < v ∧ dawgReachable T'.reverse tTree seps raw v ∧
        isSepNodeBool T'.reverse tTree seps v = false ∧
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 1 ∧
        (∃ z, (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw ∧
          isSepNodeBool T'.reverse tTree seps z = false ∧
          (oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 1 ∨
           oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 3)) ∧
        (∀ z, (v, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z = true) ∧
        mem (outBase + 3 * (c0 + c1 + c2 + t)) =
          origPos (T'.length - tTree.rep.getD v 0 - prefLen) ∧
        mem (outBase + 3 * (c0 + c1 + c2 + t) + 1) = prefLen ∧
        mem (outBase + 3 * (c0 + c1 + c2 + t) + 2) = b) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < c3 →
        (idx3 t₁).1 < (idx3 t₂).1 ∨ ((idx3 t₁).1 = (idx3 t₂).1 ∧ (idx3 t₁).2 < (idx3 t₂).2)) ∧
      (∀ v b z,
        let S' := appendSeps S seps
        let T' := concatStrings S'
        let sa := suffixArray T'.reverse
        let tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa)
        let raw := rawDawgEdges T'.reverse sa tTree
        let p := tTree.parent.getD v 0
        0 < v → dawgReachable T'.reverse tTree seps raw v →
        isSepNodeBool T'.reverse tTree seps v = false →
        oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 1 →
        (p, b, z) ∈ prunedDawgEdges T'.reverse tTree seps raw →
        isSepNodeBool T'.reverse tTree seps z = false →
        (oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 1 ∨
         oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 3) →
        (∀ z', (v, b, z') ∈ prunedDawgEdges T'.reverse tTree seps raw →
          isSepNodeBool T'.reverse tTree seps z' = true) →
        ∃ t < c3, idx3 t = (v, b))) :
    let out := decodeMawTriples (concatStrings S)
      (readMemSlice mem outBase (3 * (c0 + c1 + c2 + c3)))
    out.Nodup ∧ (∀ w, w ∈ out ↔ w ∈ mawFamily S B ∧ ∀ c ∈ w, c < σ) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  set pruned := prunedDawgEdges T'.reverse tTree seps raw
  set total := c0 + c1 + c2 + c3
  set out := decodeMawTriples (concatStrings S) (readMemSlice mem outBase (3 * total))
  have hsa := isSuffixArray_suffixArray T'.reverse
  have hiso := spine_pruning_isomorphism hsep hsa
  dsimp only at hiso; rw [← ht_def] at hiso
  obtain ⟨_, hiso_v, hiso_inj, hiso_surj, hiso_edge, _, _⟩ := hiso
  have hout_len : out.length = total := by simp [out, decodeMawTriples_val, readMemSlice_val]
  have hroot_reach : dawgReachable T'.reverse tTree seps raw 0 := ⟨[], .nil 0⟩
  have hBtrue : ∀ i, B i = true ↔ i ≠ i₀ := fun i => by
    cases h : B i
    · simp [(hB i).mp h]
    · simp only [true_iff, ne_eq]; intro heq; have := (hB i).mpr heq; rw [h] at this; cases this
  have hsub_iff : ∀ (w : List ℕ), (∀ c ∈ w, c < σ) → ∀ i, w <:+: S' i ↔ w <:+: S i :=
    fun w hw i => infix_append_singleton_iff_of_not_mem (fun hm => by
      have := hw _ hm; have := hsep_ge i; omega)
  have hcls_eq : ∀ v (hrv : dawgReachable T'.reverse tTree seps raw v)
      (hns : isSepNodeBool T'.reverse tTree seps v = false) {x : List ℕ}
      (hx_lt : ∀ c ∈ x, c < σ) (hx_in : x ∈ familyNodeClass S' tTree v),
      oneZeroNodeClass S i₀ x = oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) := by
    intro v hrv hns x hx_lt hx_in
    have hsh_lt := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hns
    rw [← ht_def] at hsh_lt
    have hep : endPos S' x = endPos S' (shortestNodeStr T'.reverse tTree v) :=
      mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S' tTree v ▸ hx_in)
    have hsub_eq : ∀ i, x <:+: S i ↔ shortestNodeStr T'.reverse tTree v <:+: S i := fun i => by
      rw [← hsub_iff x hx_lt i, ← hsub_iff _ hsh_lt i, infix_iff_exists_endPos,
        infix_iff_exists_endPos, hep]
    by_cases h3 : oneZeroNodeClass S i₀ x = 3
    · rw [h3]
      exact (oneZeroNodeClass_eq_three_iff.mpr fun i =>
        (hsub_eq i).mp (oneZeroNodeClass_eq_three_iff.mp h3 i)).symm
    · by_cases h1 : oneZeroNodeClass S i₀ x = 1
      · rw [h1]; obtain ⟨ha, hb⟩ := oneZeroNodeClass_eq_one_iff.mp h1
        exact (oneZeroNodeClass_eq_one_iff.mpr ⟨fun i hi => (hsub_eq i).mp (ha i hi),
          fun h0 => hb ((hsub_eq i₀).mpr h0)⟩).symm
      · by_cases h2 : oneZeroNodeClass S i₀ x = 2
        · rw [h2]; obtain ⟨ha, hb⟩ := (oneZeroNodeClass_eq_two_iff hne).mp h2
          exact ((oneZeroNodeClass_eq_two_iff hne).mpr ⟨(hsub_eq i₀).mp ha,
            fun i hi h0 => hb i hi ((hsub_eq i).mpr h0)⟩).symm
        · have hx0 : oneZeroNodeClass S i₀ x = 0 := by
            have := oneZeroNodeClass_le_three S i₀ x; omega
          have hy3 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) ≠ 3 := fun h =>
            h3 (oneZeroNodeClass_eq_three_iff.mpr fun i =>
              (hsub_eq i).mpr (oneZeroNodeClass_eq_three_iff.mp h i))
          have hy1 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) ≠ 1 := fun h => by
            obtain ⟨ha, hb⟩ := oneZeroNodeClass_eq_one_iff.mp h
            exact h1 (oneZeroNodeClass_eq_one_iff.mpr ⟨fun i hi => (hsub_eq i).mpr (ha i hi),
              fun h0 => hb ((hsub_eq i₀).mp h0)⟩)
          have hy2 : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) ≠ 2 := fun h => by
            obtain ⟨ha, hb⟩ := (oneZeroNodeClass_eq_two_iff hne).mp h
            exact h2 ((oneZeroNodeClass_eq_two_iff hne).mpr ⟨(hsub_eq i₀).mpr ha,
              fun i hi h0 => hb i hi ((hsub_eq i).mp h0)⟩)
          have := oneZeroNodeClass_le_three S i₀ (shortestNodeStr T'.reverse tTree v); omega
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
  have hedge_class : ∀ u_node b z (hru : dawgReachable T'.reverse tTree seps raw u_node)
      (hedge : (u_node, b, z) ∈ pruned) {w : List ℕ} (hw : w ∈ familyNodeClass S' tTree u_node),
      dawgReachable T'.reverse tTree seps raw z ∧ w ++ [b] ∈ familyNodeClass S' tTree z := by
    intro u_node b z hru hedge w hw
    obtain ⟨hrz, hedge_S⟩ := (hiso_edge u_node b z hru).mp hedge
    obtain ⟨w', b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge_S
    simp only [Prod.mk.injEq] at heq
    have hw_ep : endPos S' w = endPos S' w' :=
      (mem_endPosClass_iff.mp (familyNodeClass_eq_endPosClass S' tTree u_node ▸ hw)).trans
        (endPosClass_eq_iff.mp (familyNodeClass_eq_endPosClass S' tTree u_node ▸ heq.1))
    refine ⟨hrz, ?_⟩
    rw [heq.2.2, heq.2.1]; exact mem_endPosClass_iff.mpr (endPos_concat_congr hw_ep b')
  obtain ⟨idx1, h1_fwd, h1_sort, h1_bwd⟩ := hseg1
  obtain ⟨idx2, h2_fwd, h2_sort, h2_bwd⟩ := hseg2
  obtain ⟨idx3, h3_fwd, h3_sort, h3_bwd⟩ := hseg3
  have hseg0_dec : ∀ t (ht : t < c0),
      out[t]'(by omega) = [mem (outBase + 3 * t + 2)] ∧
      out[t]'(by omega) ∈ mawFamily S B ∧
      (∀ c ∈ out[t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨h0, h1, z, hpr, hnsz, hclz⟩ := hseg0 t ht
    change (0, mem (outBase + 3 * t + 2), z) ∈ pruned at hpr
    change isSepNodeBool T'.reverse tTree seps z = false at hnsz
    change oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 2 at hclz
    have hdec : out[t]'(by omega) = [mem (outBase + 3 * t + 2)] := by
      rw [getElem_decodeMawTriples_slice (cnt := total) (ht := by omega), h0, h1]; simp
    have hc_lt : mem (outBase + 3 * t + 2) < σ :=
      edge_char_lt_of_nonsep_dst hchar hsep hroot_reach hpr hnsz
    have hrz_c := hedge_class 0 (mem (outBase + 3 * t + 2)) z hroot_reach hpr
      (by rw [familyNodeClass_eq_endPosClass, shortestNodeStr_zero]
          exact mem_endPosClass_self S' _)
    have hcl_c : oneZeroNodeClass S i₀ [mem (outBase + 3 * t + 2)] = 2 := by
      have hlt1 : ∀ c ∈ [mem (outBase + 3 * t + 2)], c < σ := fun c hc => by
        simp only [List.mem_singleton] at hc; omega
      have := hcls_eq z hrz_c.1 hnsz hlt1 (by simpa using hrz_c.2)
      omega
    obtain ⟨hin0, hno⟩ := (oneZeroNodeClass_eq_two_iff hne).mp hcl_c
    refine ⟨hdec, ?_, by rw [hdec]; simp [hc_lt]⟩
    rw [hdec, mem_mawFamily_singleton_iff]
    exact ⟨fun i hi hm => hno i ((hBtrue i).mp hi) (singleton_infix_iff'.mpr hm),
      fun i hi => singleton_infix_iff'.mp ((hB i).mp hi ▸ hin0)⟩
  have hseg1_dec : ∀ t (ht : t < c1),
      out[c0 + t]'(by omega) = shortestNodeStr T'.reverse tTree (idx1 t).1 ++ [(idx1 t).2] ∧
      out[c0 + t]'(by omega) ∈ mawFamily S B ∧
      out[c0 + t]'(by omega) ∈ substrSetFamily S ∧
      (∀ c ∈ out[c0 + t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨hv0, hrv, hnsv, hclv, ⟨z, hpr, hnsz, hclz, hdpz, hclpz⟩, hm0, hm1, hm2⟩ := h1_fwd t ht
    rw [← ht_def] at hrv hnsv hclv hpr hnsz hclz hdpz hclpz hm0 hm1
    set v := (idx1 t).1; set b := (idx1 t).2
    have hdec_pref := shortestNodeStr_origPos_decode hchar hsep_ge hsep horig hv0 hrv hnsv
    dsimp only at hdec_pref; rw [← ht_def] at hdec_pref
    have hdec : out[c0 + t]'(by omega) = shortestNodeStr T'.reverse tTree v ++ [b] := by
      rw [getElem_decodeMawTriples_slice (cnt := total) (ht := by omega), hm0, hm1, hm2,
        hdec_pref.2]
    have hb_lt : b < σ := edge_char_lt_of_nonsep_dst hchar hsep hrv hpr hnsz
    have hv_lt_all := shortestNodeStr_nonsep_chars_lt hchar hsep hrv hnsv
    rw [← ht_def] at hv_lt_all
    have hw_lt : ∀ c ∈ shortestNodeStr T'.reverse tTree v ++ [b], c < σ := fun c hc => by
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · exact hv_lt_all c h1
      · exact hb_lt
    obtain ⟨a, u, hsh_v⟩ := hsh_cons v hv0 hrv
    have hcases := dawg_edge_ub_node_cases hsep hv0 hrv hsh_v hpr
    dsimp only at hcases; rw [← ht_def] at hcases
    obtain ⟨_, _, hrz, hrpz, _, _, hub_pz⟩ := hcases
    have hub_in_pz : u ++ [b] ∈ familyNodeClass S' tTree (tTree.parent.getD z 0) := hub_pz hdpz
    have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by rw [hsh_v]; simp [hc])
    have hns_pz : isSepNodeBool T'.reverse tTree seps (tTree.parent.getD z 0) = false := by
      have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
        (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])) hub_lt hrpz hub_in_pz
      rw [← ht_def] at h; exact h
    have hcl_ub : oneZeroNodeClass S i₀ (u ++ [b]) = 3 :=
      (hcls_eq _ hrpz hns_pz hub_lt hub_in_pz).trans hclpz
    have haub_in_z := (hedge_class v b z hrv hpr
      (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)).2
    have hcl_aub : oneZeroNodeClass S i₀ (a :: (u ++ [b])) = 2 := by
      have hw_lt' : ∀ c ∈ a :: (u ++ [b]), c < σ := by
        rw [← List.cons_append, ← hsh_v]; exact hw_lt
      have haub_in_z' : a :: (u ++ [b]) ∈ familyNodeClass S' tTree z := by
        rw [← List.cons_append, ← hsh_v]; exact haub_in_z
      exact (hcls_eq z hrz hnsz hw_lt' haub_in_z').trans hclz
    have hall_au := oneZeroNodeClass_eq_three_iff.mp (hsh_v ▸ hclv)
    have hall_ub := oneZeroNodeClass_eq_three_iff.mp hcl_ub
    obtain ⟨haub_0, haub_no⟩ := (oneZeroNodeClass_eq_two_iff hne).mp hcl_aub
    have haub_fam : a :: (u ++ [b]) ∈ substrSetFamily S :=
      mem_substrSetFamily_iff.mpr (Or.inr ⟨i₀, haub_0⟩)
    have hmaw : a :: (u ++ [b]) ∈ mawFamily S B :=
      (mem_mawFamily_oneZero_cons_append_iff hB).mpr
        (Or.inl ⟨haub_fam, haub_0, fun i hi => ⟨haub_no i hi, hall_au i, hall_ub i⟩⟩)
    rw [hdec, hsh_v, List.cons_append]
    exact ⟨rfl, hmaw, haub_fam, by simpa [hsh_v] using hw_lt⟩
  have hseg2_dec : ∀ t (ht : t < c2),
      out[c0 + c1 + t]'(by omega) = shortestNodeStr T'.reverse tTree (idx2 t).1 ++ [(idx2 t).2] ∧
      out[c0 + c1 + t]'(by omega) ∈ mawFamily S B ∧
      out[c0 + c1 + t]'(by omega) ∉ substrSetFamily S ∧
      shortestNodeStr T'.reverse tTree (idx2 t).1 <:+: S i₀ ∧
      (∀ c ∈ out[c0 + c1 + t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨hv0, hrv, hnsv, hclv, ⟨z, hpr, hnsz, hclz⟩, hno, hm0, hm1, hm2⟩ := h2_fwd t ht
    rw [← ht_def] at hrv hnsv hclv hpr hnsz hclz hno hm0 hm1
    set v := (idx2 t).1; set b := (idx2 t).2; set p := tTree.parent.getD v 0
    have hdec_pref := shortestNodeStr_origPos_decode hchar hsep_ge hsep horig hv0 hrv hnsv
    dsimp only at hdec_pref; rw [← ht_def] at hdec_pref
    have hdec : out[c0 + c1 + t]'(by omega) = shortestNodeStr T'.reverse tTree v ++ [b] := by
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
    have ⟨hrz, hub_in_z⟩ := hedge_class p b z hrp hpr hu_in_p
    have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by rw [hsh_v]; simp [hc])
    have hcl_ub : oneZeroNodeClass S i₀ (u ++ [b]) = 1 :=
      (hcls_eq z hrz hnsz hub_lt hub_in_z).trans hclz
    have hall_au := oneZeroNodeClass_eq_three_iff.mp (hsh_v ▸ hclv)
    obtain ⟨hall_ub, hno_ub0⟩ := oneZeroNodeClass_eq_one_iff.mp hcl_ub
    have hmaw : a :: (u ++ [b]) ∈ mawFamily S B :=
      (mem_mawFamily_oneZero_cons_append_iff hB).mpr
        (Or.inr ⟨hnot_sub, fun i hi => ⟨hall_au i, hall_ub i hi⟩, Or.inr hno_ub0⟩)
    rw [hdec, hsh_v, List.cons_append]
    exact ⟨rfl, hmaw, hnot_sub, hall_au i₀, by simpa [hsh_v] using hw_lt⟩
  have hseg3_dec : ∀ t (ht : t < c3),
      out[c0 + c1 + c2 + t]'(by omega) =
        shortestNodeStr T'.reverse tTree (idx3 t).1 ++ [(idx3 t).2] ∧
      out[c0 + c1 + c2 + t]'(by omega) ∈ mawFamily S B ∧
      out[c0 + c1 + c2 + t]'(by omega) ∉ substrSetFamily S ∧
      ¬ shortestNodeStr T'.reverse tTree (idx3 t).1 <:+: S i₀ ∧
      (∀ c ∈ out[c0 + c1 + c2 + t]'(by omega), c < σ) := fun t ht => by
    obtain ⟨hv0, hrv, hnsv, hclv, ⟨z, hpr, hnsz, hclz⟩, hno, hm0, hm1, hm2⟩ := h3_fwd t ht
    rw [← ht_def] at hrv hnsv hclv hpr hnsz hclz hno hm0 hm1
    set v := (idx3 t).1; set b := (idx3 t).2; set p := tTree.parent.getD v 0
    have hdec_pref := shortestNodeStr_origPos_decode hchar hsep_ge hsep horig hv0 hrv hnsv
    dsimp only at hdec_pref; rw [← ht_def] at hdec_pref
    have hdec : out[c0 + c1 + c2 + t]'(by omega) = shortestNodeStr T'.reverse tTree v ++ [b] := by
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
    have ⟨hrz, hub_in_z⟩ := hedge_class p b z hrp hpr hu_in_p
    have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by rw [hsh_v]; simp [hc])
    have hcl_ub := hcls_eq z hrz hnsz hub_lt hub_in_z
    have hcl_ub13 : oneZeroNodeClass S i₀ (u ++ [b]) = 1 ∨
        oneZeroNodeClass S i₀ (u ++ [b]) = 3 := by rw [hcl_ub]; exact hclz
    have hall_ub := oneZeroNodeClass_in13_iff.mp hcl_ub13
    obtain ⟨hall_au, hno_au0⟩ := oneZeroNodeClass_eq_one_iff.mp (hsh_v ▸ hclv)
    have hmaw : a :: (u ++ [b]) ∈ mawFamily S B :=
      (mem_mawFamily_oneZero_cons_append_iff hB).mpr
        (Or.inr ⟨hnot_sub, fun i hi => ⟨hall_au i hi, hall_ub i hi⟩, Or.inl hno_au0⟩)
    rw [hdec, hsh_v, List.cons_append]
    exact ⟨rfl, hmaw, hnot_sub, hno_au0, by simpa [hsh_v] using hw_lt⟩
  have hvb_inj : ∀ v₁ v₂ b₁ b₂,
      dawgReachable T'.reverse tTree seps raw v₁ → dawgReachable T'.reverse tTree seps raw v₂ →
      shortestNodeStr T'.reverse tTree v₁ ++ [b₁] =
        shortestNodeStr T'.reverse tTree v₂ ++ [b₂] → v₁ = v₂ ∧ b₁ = b₂ := by
    intro v₁ v₂ b₁ b₂ hr1 hr2 heq
    have hb_eq : b₁ = b₂ := List.singleton_injective (List.append_inj_right' heq rfl)
    have hs_eq : shortestNodeStr T'.reverse tTree v₁ = shortestNodeStr T'.reverse tTree v₂ :=
      List.append_inj_left' heq rfl
    exact ⟨hiso_inj v₁ v₂ hr1 hr2 (by
      rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, hs_eq]), hb_eq⟩
  have hsh_len_ge1 : ∀ v, 0 < v → dawgReachable T'.reverse tTree seps raw v →
      1 ≤ (shortestNodeStr T'.reverse tTree v).length := fun v hv0 hrv => by
    obtain ⟨a, u, h⟩ := hsh_cons v hv0 hrv; rw [h]; simp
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
          have hlen2 : 2 ≤ (out[t₂]'ht₂).length := by
            by_cases h2_1 : t₂ < c0 + c1
            · have h2 := hseg1_dec (t₂ - c0) (by omega)
              have hidx : c0 + (t₂ - c0) = t₂ := by omega
              have h0 := (h1_fwd (t₂ - c0) (by omega)).1
              have hr := (h1_fwd (t₂ - c0) (by omega)).2.1; rw [← ht_def] at hr
              have hdec2 := h2.1; simp only [hidx] at hdec2; rw [hdec2, List.length_append]
              have := hsh_len_ge1 _ h0 hr; simp; omega
            · by_cases h2_2 : t₂ < c0 + c1 + c2
              · have h2 := hseg2_dec (t₂ - (c0 + c1)) (by omega)
                have hidx : c0 + c1 + (t₂ - (c0 + c1)) = t₂ := by omega
                have h0 := (h2_fwd (t₂ - (c0 + c1)) (by omega)).1
                have hr := (h2_fwd (t₂ - (c0 + c1)) (by omega)).2.1; rw [← ht_def] at hr
                have hdec2 := h2.1; simp only [hidx] at hdec2; rw [hdec2, List.length_append]
                have := hsh_len_ge1 _ h0 hr; simp; omega
              · have h2 := hseg3_dec (t₂ - (c0 + c1 + c2)) (by omega)
                have hidx : c0 + c1 + c2 + (t₂ - (c0 + c1 + c2)) = t₂ := by omega
                have h0 := (h3_fwd (t₂ - (c0 + c1 + c2)) (by omega)).1
                have hr := (h3_fwd (t₂ - (c0 + c1 + c2)) (by omega)).2.1; rw [← ht_def] at hr
                have hdec2 := h2.1; simp only [hidx] at hdec2; rw [hdec2, List.length_append]
                have := hsh_len_ge1 _ h0 hr; simp; omega
          rw [heq] at hlen1; omega
      · by_cases h1_1 : t₁ < c0 + c1
        · have h1 := hseg1_dec (t₁ - c0) (by omega)
          have hidx1 : c0 + (t₁ - c0) = t₁ := by omega
          by_cases h2_1 : t₂ < c0 + c1
          · have h2 := hseg1_dec (t₂ - c0) (by omega)
            have hidx2 : c0 + (t₂ - c0) = t₂ := by omega
            have hd1 := h1.1; have hd2 := h2.1; simp only [hidx1] at hd1; simp only [hidx2] at hd2
            rw [hd1, hd2] at heq
            have hr1 := (h1_fwd (t₁ - c0) (by omega)).2.1; rw [← ht_def] at hr1
            have hr2 := (h1_fwd (t₂ - c0) (by omega)).2.1; rw [← ht_def] at hr2
            obtain ⟨hv_eq, hb_eq⟩ := hvb_inj _ _ _ _ hr1 hr2 heq
            rcases h1_sort (t₁ - c0) (t₂ - c0) (by omega) (by omega) with hlt_v | ⟨_, hlt_b⟩
            · omega
            · omega
          · have hsub1 := h1.2.2.1; simp only [hidx1] at hsub1
            by_cases h2_2 : t₂ < c0 + c1 + c2
            · have hns2 := (hseg2_dec (t₂ - (c0 + c1)) (by omega)).2.2.1
              have hidx2 : c0 + c1 + (t₂ - (c0 + c1)) = t₂ := by omega
              simp only [hidx2] at hns2; exact hns2 (heq ▸ hsub1)
            · have hns2 := (hseg3_dec (t₂ - (c0 + c1 + c2)) (by omega)).2.2.1
              have hidx2 : c0 + c1 + c2 + (t₂ - (c0 + c1 + c2)) = t₂ := by omega
              simp only [hidx2] at hns2; exact hns2 (heq ▸ hsub1)
        · by_cases h1_2 : t₁ < c0 + c1 + c2
          · have h1 := hseg2_dec (t₁ - (c0 + c1)) (by omega)
            have hidx1 : c0 + c1 + (t₁ - (c0 + c1)) = t₁ := by omega
            have hd1 := h1.1; simp only [hidx1] at hd1
            by_cases h2_2 : t₂ < c0 + c1 + c2
            · have h2 := hseg2_dec (t₂ - (c0 + c1)) (by omega)
              have hidx2 : c0 + c1 + (t₂ - (c0 + c1)) = t₂ := by omega
              have hd2 := h2.1; simp only [hidx2] at hd2
              rw [hd1, hd2] at heq
              have hr1 := (h2_fwd (t₁ - (c0 + c1)) (by omega)).2.1; rw [← ht_def] at hr1
              have hr2 := (h2_fwd (t₂ - (c0 + c1)) (by omega)).2.1; rw [← ht_def] at hr2
              obtain ⟨hv_eq, hb_eq⟩ := hvb_inj _ _ _ _ hr1 hr2 heq
              rcases h2_sort (t₁ - (c0 + c1)) (t₂ - (c0 + c1)) (by omega) (by omega) with
                hlt_v | ⟨_, hlt_b⟩
              · omega
              · omega
            · have h2 := hseg3_dec (t₂ - (c0 + c1 + c2)) (by omega)
              have hidx2 : c0 + c1 + c2 + (t₂ - (c0 + c1 + c2)) = t₂ := by omega
              have hd2 := h2.1; simp only [hidx2] at hd2
              rw [hd1, hd2] at heq
              have hs_eq := List.append_inj_left' heq rfl
              exact h2.2.2.2.1 (hs_eq ▸ h1.2.2.2.1)
          · have h1 := hseg3_dec (t₁ - (c0 + c1 + c2)) (by omega)
            have h2 := hseg3_dec (t₂ - (c0 + c1 + c2)) (by omega)
            have hidx1 : c0 + c1 + c2 + (t₁ - (c0 + c1 + c2)) = t₁ := by omega
            have hidx2 : c0 + c1 + c2 + (t₂ - (c0 + c1 + c2)) = t₂ := by omega
            have hd1 := h1.1; have hd2 := h2.1; simp only [hidx1] at hd1; simp only [hidx2] at hd2
            rw [hd1, hd2] at heq
            have hr1 := (h3_fwd (t₁ - (c0 + c1 + c2)) (by omega)).2.1; rw [← ht_def] at hr1
            have hr2 := (h3_fwd (t₂ - (c0 + c1 + c2)) (by omega)).2.1; rw [← ht_def] at hr2
            obtain ⟨hv_eq, hb_eq⟩ := hvb_inj _ _ _ _ hr1 hr2 heq
            rcases h3_sort (t₁ - (c0 + c1 + c2)) (t₂ - (c0 + c1 + c2)) (by omega) (by omega) with
              hlt_v | ⟨_, hlt_b⟩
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
    · by_cases h1 : t < c0 + c1
      · have h := hseg1_dec (t - c0) (by omega)
        have hidx : c0 + (t - c0) = t := by omega
        exact ⟨by simpa only [hidx] using h.2.1, by simpa only [hidx] using h.2.2.2⟩
      · by_cases h2 : t < c0 + c1 + c2
        · have h := hseg2_dec (t - (c0 + c1)) (by omega)
          have hidx : c0 + c1 + (t - (c0 + c1)) = t := by omega
          exact ⟨by simpa only [hidx] using h.2.1, by simpa only [hidx] using h.2.2.2.2⟩
        · have h := hseg3_dec (t - (c0 + c1 + c2)) (by omega)
          have hidx : c0 + c1 + c2 + (t - (c0 + c1 + c2)) = t := by omega
          exact ⟨by simpa only [hidx] using h.2.1, by simpa only [hidx] using h.2.2.2.2⟩
  · rintro ⟨hmaw, hw_lt⟩
    have ⟨j₁, hj₁⟩ := hne
    have hB1 : ∃ i₁, B i₁ = true := ⟨j₁, (hBtrue j₁).mpr hj₁⟩
    cases w with
    | nil =>
      exfalso
      have h0 := (mem_mawFamily_iff.mp hmaw).1 j₁ ((hBtrue j₁).mpr hj₁)
      exact (mem_maw_iff.mp h0).1 List.nil_infix
    | cons a rest =>
      cases rest using List.reverseRecOn with
      | nil =>
        obtain ⟨hnot1, hin0⟩ := mem_mawFamily_singleton_iff.mp hmaw
        have ha_in0 : [a] <:+: S i₀ := singleton_infix_iff'.mpr (hin0 i₀ ((hB i₀).mpr rfl))
        have ha_S' : [a] ∈ substrSetFamily S' :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨i₀, (hsub_iff [a] hw_lt i₀).mpr ha_in0⟩)
        have hnil_S' : [] ∈ substrSetFamily S' :=
          shortestNodeStr_zero T'.reverse tTree ▸ (hiso_v 0 hroot_reach).2.1
        have hedge_S : (familyNodeClass S' tTree 0, a, endPosClass S' [a]) ∈ dawgEdges S' := by
          rw [familyNodeClass_eq_endPosClass, shortestNodeStr_zero]
          exact mem_dawgEdges_iff.mpr ⟨[], a, hnil_S', ha_S', rfl⟩
        obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S' [a])
          (mem_dawgVertices_iff.mpr ⟨[a], ha_S', rfl⟩)
        have hpr : (0, a, z) ∈ pruned := (hiso_edge 0 a z hroot_reach).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
        have hnsz : isSepNodeBool T'.reverse tTree seps z = false := by
          have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
            (List.cons_ne_nil a []) hw_lt hrz (by rw [hfz]; exact mem_endPosClass_self S' _)
          rw [← ht_def] at h; exact h
        have hclz : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 2 := by
          rw [← hcls_eq z hrz hnsz hw_lt (by rw [hfz]; exact mem_endPosClass_self S' _)]
          exact (oneZeroNodeClass_eq_two_iff hne).mpr ⟨ha_in0, fun i hi hm =>
            hnot1 i ((hBtrue i).mpr hi) (singleton_infix_iff'.mp hm)⟩
        obtain ⟨t, ht, hteq⟩ := hseg0_bwd a z hpr hnsz hclz
        have hd := (hseg0_dec t ht).1
        rw [hteq] at hd
        exact hd ▸ List.getElem_mem (by omega : t < out.length)
      | append_singleton u b =>
        obtain ⟨v, ⟨_, hv0, hrv, hnsv, hsh_v⟩, _⟩ :=
          mawFamily_prefix_eq_shortestNodeStr hB1 hsep_ge hsep hmaw hw_lt
        rw [← ht_def] at hrv hnsv hsh_v
        have hpar := shortestNodeStr_tail_mem_parent hsep hv0 hrv hsh_v
        dsimp only at hpar; rw [← ht_def] at hpar
        obtain ⟨hrp, hu_in_p, _⟩ := hpar
        set p := tTree.parent.getD v 0
        have hub_lt : ∀ c ∈ u ++ [b], c < σ := fun c hc => hw_lt c (by simp [hc])
        have mk_ub_edge : (u ++ [b]) ∈ substrSetFamily S →
            ∃ z_ub, (p, b, z_ub) ∈ pruned ∧ isSepNodeBool T'.reverse tTree seps z_ub = false ∧
              u ++ [b] ∈ familyNodeClass S' tTree z_ub ∧
              oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z_ub) =
                oneZeroNodeClass S i₀ (u ++ [b]) := fun hub_fam => by
          obtain ⟨j, hj⟩ := mem_substrSetFamily_iff_exists.mp hub_fam
          have hub_S' : u ++ [b] ∈ substrSetFamily S' :=
            mem_substrSetFamily_iff.mpr (Or.inr ⟨j, (hsub_iff _ hub_lt j).mpr hj⟩)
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
          have hpr : (p, b, z_ub) ∈ pruned :=
            (hiso_edge p b z_ub hrp).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
          have hnsz : isSepNodeBool T'.reverse tTree seps z_ub = false := by
            have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
              (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])) hub_lt hrz
              (by rw [hfz]; exact mem_endPosClass_self S' _)
            rw [← ht_def] at h; exact h
          exact ⟨z_ub, hpr, hnsz, by rw [hfz]; exact mem_endPosClass_self S' _,
            (hcls_eq z_ub hrz hnsz hub_lt (by rw [hfz]; exact mem_endPosClass_self S' _)).symm⟩
        rcases (mem_mawFamily_oneZero_cons_append_iff hB).mp hmaw with
          ⟨_, haub_0, hall⟩ | ⟨hnot_sub, hall, hfail0⟩
        · have haub_S' : a :: (u ++ [b]) ∈ substrSetFamily S' :=
            mem_substrSetFamily_iff.mpr (Or.inr ⟨i₀, (hsub_iff _ hw_lt i₀).mpr haub_0⟩)
          have hedge_S : (familyNodeClass S' tTree v, b, endPosClass S' (a :: (u ++ [b]))) ∈
              dawgEdges S' := by
            rw [familyNodeClass_eq_endPosClass, hsh_v]
            exact mem_dawgEdges_iff.mpr ⟨a :: u, b, hsh_v ▸ (hiso_v v hrv).2.1, haub_S', rfl⟩
          obtain ⟨z, hrz, hfz⟩ := hiso_surj (endPosClass S' (a :: (u ++ [b])))
            (mem_dawgVertices_iff.mpr ⟨_, haub_S', rfl⟩)
          have hpr : (v, b, z) ∈ pruned := (hiso_edge v b z hrv).mpr ⟨hrz, hfz.symm ▸ hedge_S⟩
          have hnsz : isSepNodeBool T'.reverse tTree seps z = false := by
            have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
              (List.cons_ne_nil a _) hw_lt hrz (by rw [hfz]; exact mem_endPosClass_self S' _)
            rw [← ht_def] at h; exact h
          have hau_0 : (a :: u) <:+: S i₀ :=
            (List.prefix_append (a :: u) [b]).isInfix.trans (by simpa using haub_0)
          have hub_0 : (u ++ [b]) <:+: S i₀ := (List.suffix_cons a (u ++ [b])).isInfix.trans haub_0
          have hclv : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 := by
            rw [hsh_v]; exact oneZeroNodeClass_eq_three_iff.mpr fun i => by
              by_cases hi : i = i₀
              · exact hi ▸ hau_0
              · exact (hall i hi).2.1
          have hclz : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z) = 2 := by
            rw [← hcls_eq z hrz hnsz hw_lt (by rw [hfz]; exact mem_endPosClass_self S' _)]
            exact (oneZeroNodeClass_eq_two_iff hne).mpr ⟨haub_0, fun i hi => (hall i hi).1⟩
          have hcl_ub3 : oneZeroNodeClass S i₀ (u ++ [b]) = 3 :=
            oneZeroNodeClass_eq_three_iff.mpr fun i => by
              by_cases hi : i = i₀
              · exact hi ▸ hub_0
              · exact (hall i hi).2.2
          have hcases := dawg_edge_ub_node_cases hsep hv0 hrv hsh_v hpr
          dsimp only at hcases; rw [← ht_def] at hcases
          obtain ⟨_, _, _, hrpz, hdpz_le, hub_lt_c, hub_eq_c⟩ := hcases
          have hdpz_eq : tTree.depth.getD (tTree.parent.getD z 0) 0 =
              tTree.depth.getD p 0 + 1 := by
            rcases eq_or_lt_of_le hdpz_le with heq | hlt
            · exact heq
            · exfalso
              have hub_in_z := hub_lt_c hlt
              have := hcls_eq z hrz hnsz hub_lt hub_in_z
              omega
          have hub_in_pz := hub_eq_c hdpz_eq
          have hns_pz : isSepNodeBool T'.reverse tTree seps (tTree.parent.getD z 0) = false := by
            have h := isSepNodeBool_eq_false_of_mem_familyNodeClass_lt hsep_ge hsep
              (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])) hub_lt hrpz hub_in_pz
            rw [← ht_def] at h; exact h
          have hclpz : oneZeroNodeClass S i₀
              (shortestNodeStr T'.reverse tTree (tTree.parent.getD z 0)) = 3 :=
            (hcls_eq _ hrpz hns_pz hub_lt hub_in_pz).symm.trans hcl_ub3
          obtain ⟨t, ht, hteq⟩ := h1_bwd v b z hv0 hrv hnsv hclv hpr hnsz hclz hdpz_eq hclpz
          have hd := (hseg1_dec t ht).1
          rw [hteq, hsh_v, List.cons_append] at hd
          exact hd ▸ List.getElem_mem (by omega : c0 + t < out.length)
        · have hno_v : ∀ z', (v, b, z') ∈ pruned →
              isSepNodeBool T'.reverse tTree seps z' = true := fun z' hpr' => by
            by_contra hfl
            have hns' : isSepNodeBool T'.reverse tTree seps z' = false := by
              cases hb' : isSepNodeBool T'.reverse tTree seps z'
              · rfl
              · exact absurd hb' hfl
            have ⟨hrz', haub_in_z'⟩ := hedge_class v b z' hrv hpr'
              (w := shortestNodeStr T'.reverse tTree v)
              (by rw [familyNodeClass_eq_endPosClass]; exact mem_endPosClass_self S' _)
            have haub_S' := (mem_nodeClass_of_mem_familyNodeClass hsep hrz' haub_in_z').1
            obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp haub_S'
            rw [hsh_v, List.cons_append] at hi
            exact hnot_sub (mem_substrSetFamily_iff.mpr (Or.inr ⟨i, (hsub_iff _ hw_lt i).mp hi⟩))
          have hub_fam : (u ++ [b]) ∈ substrSetFamily S :=
            mem_substrSetFamily_iff.mpr (Or.inr ⟨j₁, (hall j₁ hj₁).2⟩)
          obtain ⟨z_ub, hpr_ub, hns_ub, _, hcl_ub_eq⟩ := mk_ub_edge hub_fam
          by_cases hau0 : (a :: u) <:+: S i₀
          · have hno_ub0 : ¬ (u ++ [b]) <:+: S i₀ := by
              rcases hfail0 with h | h
              · exact absurd hau0 h
              · exact h
            have hclv : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 3 := by
              rw [hsh_v]; exact oneZeroNodeClass_eq_three_iff.mpr fun i => by
                by_cases hi : i = i₀
                · exact hi ▸ hau0
                · exact (hall i hi).1
            have hcl_ub : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z_ub) = 1 :=
              hcl_ub_eq.trans (oneZeroNodeClass_eq_one_iff.mpr
                ⟨fun i hi => (hall i hi).2, hno_ub0⟩)
            obtain ⟨t, ht, hteq⟩ := h2_bwd v b z_ub hv0 hrv hnsv hclv hpr_ub hns_ub hcl_ub hno_v
            have hd := (hseg2_dec t ht).1
            rw [hteq, hsh_v, List.cons_append] at hd
            exact hd ▸ List.getElem_mem (by omega : c0 + c1 + t < out.length)
          · have hclv : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree v) = 1 := by
              rw [hsh_v]
              exact oneZeroNodeClass_eq_one_iff.mpr ⟨fun i hi => (hall i hi).1, hau0⟩
            have hcl_ub : oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z_ub) = 1 ∨
                oneZeroNodeClass S i₀ (shortestNodeStr T'.reverse tTree z_ub) = 3 := by
              rw [hcl_ub_eq]; exact oneZeroNodeClass_in13_iff.mpr fun i hi => (hall i hi).2
            obtain ⟨t, ht, hteq⟩ := h3_bwd v b z_ub hv0 hrv hnsv hclv hpr_ub hns_ub hcl_ub hno_v
            have hd := (hseg3_dec t ht).1
            rw [hteq, hsh_v, List.cons_append] at hd
            exact hd ▸ List.getElem_mem (by omega : c0 + c1 + c2 + t < out.length)

end

end Papers.arxiv_2307_01967
