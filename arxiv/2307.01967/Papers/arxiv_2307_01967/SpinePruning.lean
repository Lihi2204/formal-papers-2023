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

public import Papers.arxiv_2307_01967.SuffixTreeDAWG
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Blumer's Edge Bound, Edge-Sorted Adjacency Lists, and Spine Pruning (`DAWG(T) → DAWG(𝒮)`)

This module proves:
1. Blumer et al.'s (1985) linear edge bound `(rawDawgEdges T.reverse sa t).length ≤ 3 * T.length`.
2. Two-pass stable counting sort ordering of DAWG edges by `(src, char)`.
3. Exact spine-pruning isomorphism from `DAWG(T)` (`T = concatStrings S`) to `DAWG(𝒮)` under
   unique end-markers (`HasUniqueEndMarkers S seps`, Section 3, Theorem 1 of `arXiv:2307.01967`).

## Main definitions

* `Papers.arxiv_2307_01967.sortedDawgEdges`: edges of `DAWG(T)` sorted lexicographically by
  `(src, char)` via two-pass `stableCountingSort`.
* `Papers.arxiv_2307_01967.isSepNode`: separator sink predicate `0 < v ∧ ∃ i, R[rep[v]] = seps i`.
* `Papers.arxiv_2307_01967.prunedDawgEdges`: `edges` with outgoing edges of separator nodes
  removed.
* `Papers.arxiv_2307_01967.DawgPath`, `Papers.arxiv_2307_01967.dawgReachable`: paths and
  reachability from root `0` in `prunedDawgEdges`.
* `Papers.arxiv_2307_01967.shortestNodeStr`, `Papers.arxiv_2307_01967.familyNodeClass`:
  vertex of `DAWG(𝒮)` represented by each reachable node `v`.

## Main results

* `Papers.arxiv_2307_01967.rawDawgEdges_length_le`: Blumer's edge bound `|E| ≤ 3 * T.length`.
* `Papers.arxiv_2307_01967.sortedDawgEdges_spec`: permutation and strict `(src, char)` order.
* `Papers.arxiv_2307_01967.spine_pruning_isomorphism`: exact graph isomorphism of the
  spine-pruned DAWG onto `dawgVertices S`, `dawgEdges S`, and `dawgSuffixLinks S`, together with
  the `t.rep[v]` occurrence formula for every string in `familyNodeClass S t v`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.Algorithms.Lean.SuffixArray

private theorem list_getD_eq_getElem {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem nodeClass_eq_endPosClass_iff {T : List ℕ} {t : LCPTree} {v : ℕ} {w : List ℕ} :
    nodeClass T t v = endPosClass ![T] w ↔
      endPos ![T] (nodeStr T.reverse t v) = endPos ![T] w := by
  constructor
  · intro h
    exact mem_endPosClass_iff.mp (h ▸ mem_nodeClass_iff.mpr rfl)
  · intro h
    ext u
    rw [mem_nodeClass_iff, mem_endPosClass_iff, h]

private theorem mem_nodeClass_self (T : List ℕ) (t : LCPTree) (v : ℕ) :
    nodeStr T.reverse t v ∈ nodeClass T t v :=
  mem_nodeClass_iff.mpr rfl

private theorem list_length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.length = (l.filter p).length + (l.filter (!p ·)).length
  | [] => by simp
  | x :: xs => by
    have ih := list_length_filter_add_not p xs
    by_cases h : p x = true <;> simp [h] <;> omega

public section

/-! ### Blumer's edge bound `|E| ≤ 3 * T.length` and sorted adjacency list -/

/-- Edge-sorted adjacency list of `DAWG(T)` ordered lexicographically by `(src, char)`, built by
two-pass stable counting sort when characters lie in `[0, charBound)`. -/
def sortedDawgEdges (R sa : List ℕ) (t : LCPTree) (charBound : ℕ) : List (ℕ × ℕ × ℕ) :=
  let byChar := stableCountingSort charBound (fun e : ℕ × ℕ × ℕ => e.2.1) (rawDawgEdges R sa t)
  stableCountingSort t.numNodes (fun e : ℕ × ℕ × ℕ => e.1) byChar

/-- **Blumer's Edge Bound (`Blumer et al. 1985`, `main.tex:422`)**:
The total number of edges in `DAWG(T)` is at most `3 * T.length`. -/
theorem rawDawgEdges_length_le {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
    (hT : 0 < T.length) :
    (rawDawgEdges T.reverse sa (buildLCPTree T.length sa (lcpArray T.reverse sa))).length ≤
      3 * T.length := by
  have hR : T.reverse.length = T.length := List.length_reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  have hspec := buildLCPTree_spec hsa (hR.symm ▸ hT)
  dsimp only at hspec; rw [hR, ← ht_def] at hspec
  have hbij := dawg_lcpTree_bijection hsa hT
  dsimp only at hbij; rw [← ht_def] at hbij
  obtain ⟨hbij_mem, hbij_inj, _, _⟩ := hbij
  have hnd : (rawDawgEdges T.reverse sa t).Nodup := by
    rw [ht_def]; exact rawDawgEdges_nodup hsa hT
  have hmem_raw : ∀ {e}, e ∈ rawDawgEdges T.reverse sa t ↔
      e.1 < t.numNodes ∧ e.2.2 < t.numNodes ∧
      (nodeClass T t e.1, e.2.1, nodeClass T t e.2.2) ∈ dawgEdges ![T] := fun {e} => by
    rw [ht_def]; exact mem_rawDawgEdges_iff hsa hT
  have hlen_t : ∀ {v}, v < t.numNodes → (nodeStr T.reverse t v).length = t.depth.getD v 0 :=
    fun {v} hv => by rw [ht_def] at hv ⊢; exact nodeStr_length hsa hT hv
  have hmem_ep : ∀ {v}, 0 < v → v < t.numNodes → ∀ {pos},
      ((0 : Fin 1), pos) ∈ endPos ![T] (nodeStr T.reverse t v) ↔
        ∃ idx, t.lb.getD v 0 ≤ idx ∧ idx ≤ t.rb.getD v 0 ∧ pos = T.length - sa.getD idx 0 :=
    fun {v} hv0 hv {pos} => by rw [ht_def] at hv ⊢; exact mem_endPos_nodeStr_iff hsa hT hv0 hv
  clear_value t
  set edges := rawDawgEdges T.reverse sa t
  let isPrim : ℕ × ℕ × ℕ → Bool := fun e => decide (t.depth.getD e.1 0 + 1 = t.depth.getD e.2.2 0)
  have hsplit : edges.length =
      (edges.filter isPrim).length + (edges.filter (!isPrim ·)).length :=
    list_length_filter_add_not isPrim edges
  -- 1. Primary edges inject into `Fin t.numNodes` via `e ↦ e.2.2` (`≤ t.numNodes ≤ 2 * T.length`)
  have hprim_le : (edges.filter isPrim).length ≤ t.numNodes := by
    have hnd_p : (edges.filter isPrim).Nodup := hnd.filter _
    have hinj : ∀ e₁ ∈ edges.filter isPrim, ∀ e₂ ∈ edges.filter isPrim,
        e₁.2.2 = e₂.2.2 → e₁ = e₂ := by
      intro ⟨x₁, b₁, y₁⟩ h₁ ⟨x₂, b₂, y₂⟩ h₂ hy_eq
      dsimp only at hy_eq; subst hy_eq
      obtain ⟨he₁, hp₁⟩ := List.mem_filter.mp h₁
      obtain ⟨he₂, hp₂⟩ := List.mem_filter.mp h₂
      have h1d : t.depth.getD x₁ 0 + 1 = t.depth.getD y₁ 0 := of_decide_eq_true hp₁
      have h2d : t.depth.getD x₂ 0 + 1 = t.depth.getD y₁ 0 := of_decide_eq_true hp₂
      obtain ⟨hx₁_lt, hy_lt, hedge₁⟩ := hmem_raw.mp he₁
      obtain ⟨hx₂_lt, _, hedge₂⟩ := hmem_raw.mp he₂
      dsimp only at hx₁_lt hy_lt hedge₁ hx₂_lt hedge₂
      have get_eq : ∀ x b, x < t.numNodes → t.depth.getD x 0 + 1 = t.depth.getD y₁ 0 →
          (nodeClass T t x, b, nodeClass T t y₁) ∈ dawgEdges ![T] →
          nodeStr T.reverse t x ++ [b] = nodeStr T.reverse t y₁ := by
        intro x b hx_lt hxd hedge
        obtain ⟨u, b', _, _, heq⟩ := mem_dawgEdges_iff.mp hedge
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hx_cls, rfl, hy_cls⟩
        have hxb_ep : endPos ![T] (nodeStr T.reverse t x ++ [b]) =
            endPos ![T] (nodeStr T.reverse t y₁) :=
          (endPos_concat_congr (nodeClass_eq_endPosClass_iff.mp hx_cls) b).trans
            (nodeClass_eq_endPosClass_iff.mp hy_cls).symm
        have hy_sub : nodeStr T.reverse t y₁ ∈ substrSetFamily ![T] := by
          obtain ⟨w, hw, hc⟩ := mem_dawgVertices_iff.mp (hbij_mem y₁ hy_lt).1
          rw [← endPos_nonempty_iff, nodeClass_eq_endPosClass_iff.mp hc]
          exact endPos_nonempty_iff.mpr hw
        exact (eq_of_endPos_eq_of_length_eq hy_sub hxb_ep.symm (by
          rw [hlen_t hy_lt, List.length_append, List.length_singleton,
            hlen_t hx_lt]; omega)).symm
      have h12 := (get_eq x₁ b₁ hx₁_lt h1d hedge₁).trans (get_eq x₂ b₂ hx₂_lt h2d hedge₂).symm
      have hb_eq : b₁ = b₂ := (List.cons.inj (List.append_inj_right' h12 (by simp))).1
      have hx_str : nodeStr T.reverse t x₁ = nodeStr T.reverse t x₂ :=
        List.append_inj_left' h12 (by simp)
      have hx_eq : x₁ = x₂ :=
        hbij_inj x₁ hx₁_lt x₂ hx₂_lt (nodeClass_eq_iff.mpr (by rw [hx_str]))
      subst hx_eq; subst hb_eq; rfl
    have hsub : ((edges.filter isPrim).map (fun e => e.2.2)).toFinset ⊆
        Finset.range t.numNodes := by
      intro y hy
      simp only [List.mem_toFinset, List.mem_map] at hy
      obtain ⟨e, he, rfl⟩ := hy
      exact Finset.mem_range.mpr (hmem_raw.mp (List.mem_filter.mp he).1).2.1
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnd_p.map_on hinj),
      List.length_map, Finset.card_range] at hcard
    exact hcard
  -- 2. Secondary edges inject into `Finset.range T.length` via `e ↦ sufLenOf e - 1`
  let sufLenOf : ℕ × ℕ × ℕ → ℕ := fun e => t.depth.getD e.1 0 + 1 + t.rep.getD e.2.2 0
  have hsec_le : (edges.filter (!isPrim ·)).length ≤ T.length := by
    have hnd_s : (edges.filter (!isPrim ·)).Nodup := hnd.filter _
    have hw_suf : ∀ e ∈ edges.filter (!isPrim ·),
        let w := nodeStr T.reverse t e.1 ++ [e.2.1] ++ T.drop (T.length - t.rep.getD e.2.2 0)
        w <:+ T ∧ w.length = sufLenOf e ∧ 1 ≤ sufLenOf e ∧ sufLenOf e ≤ T.length ∧
        t.depth.getD e.1 0 + 1 < t.depth.getD e.2.2 0 := by
      intro ⟨x, b, y⟩ hm
      obtain ⟨he, hnp⟩ := List.mem_filter.mp hm
      obtain ⟨hx_lt, hy_lt, hedge⟩ := hmem_raw.mp he
      dsimp only at hx_lt hy_lt hedge
      have hy0 : 0 < y := by
        rcases Nat.eq_zero_or_pos y with rfl | hp
        · obtain ⟨u, b', _, _, h⟩ := mem_dawgEdges_iff.mp hedge
          simp only [Prod.mk.injEq] at h
          have h2 := nodeClass_eq_endPosClass_iff.mp h.2.2
          rw [nodeStr_zero] at h2
          exact absurd h2.symm
            (endPos_ne_endPos_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))
        · exact hp
      have hne_d : t.depth.getD x 0 + 1 ≠ t.depth.getD y 0 := by
        intro heq
        simp only [isPrim, heq, decide_true, Bool.not_true, Bool.false_eq_true] at hnp
      obtain ⟨u, b', _, _, hcls⟩ := mem_dawgEdges_iff.mp hedge
      simp only [Prod.mk.injEq] at hcls
      rcases hcls with ⟨hx_cls, rfl, hy_cls⟩
      have hxb_in_y : nodeStr T.reverse t x ++ [b] ∈ nodeClass T t y :=
        mem_nodeClass_iff.mpr
          ((endPos_concat_congr (nodeClass_eq_endPosClass_iff.mp hx_cls) b).trans
            (nodeClass_eq_endPosClass_iff.mp hy_cls).symm)
      have hxb_le := (hbij_mem y hy_lt).2 (nodeStr T.reverse t x ++ [b]) hxb_in_y
      rw [List.length_append, List.length_singleton, hlen_t hx_lt] at hxb_le
      have hlt_d : t.depth.getD x 0 + 1 < t.depth.getD y 0 := by omega
      obtain ⟨hd0, _, _, hlb_rb, _, hrep_eq, hdle, _, _, _, _, _⟩ :=
        hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hy0 hy_lt
      have hep_y : ((0 : Fin 1), T.length - t.rep.getD y 0) ∈
          endPos ![T] (nodeStr T.reverse t y) := by
        rw [hmem_ep hy0 hy_lt]
        exact ⟨t.lb.getD y 0, le_refl _, hlb_rb, by rw [hrep_eq]⟩
      have hep_xb : ((0 : Fin 1), T.length - t.rep.getD y 0) ∈
          endPos ![T] (nodeStr T.reverse t x ++ [b]) := (mem_nodeClass_iff.mp hxb_in_y).symm ▸ hep_y
      obtain ⟨_, hsuf_take⟩ := mem_endPos_iff.mp hep_xb
      dsimp only [Matrix.cons_val_zero] at hsuf_take
      obtain ⟨pref, hpref⟩ := hsuf_take
      have hsuf_T : nodeStr T.reverse t x ++ [b] ++ T.drop (T.length - t.rep.getD y 0) <:+ T :=
        ⟨pref, by rw [← List.append_assoc, hpref, List.take_append_drop]⟩
      have hrep_le : t.rep.getD y 0 ≤ T.length := by clear hspec; omega
      have hlen_w : (nodeStr T.reverse t x ++ [b] ++ T.drop (T.length - t.rep.getD y 0)).length =
          sufLenOf (x, b, y) := by
        simp only [List.length_append, List.length_singleton, List.length_drop,
          hlen_t hx_lt, sufLenOf, Nat.sub_sub_self hrep_le]
      exact ⟨hsuf_T, hlen_w, by dsimp only [sufLenOf]; clear hspec; omega,
        by dsimp only [sufLenOf]; clear hspec; omega, hlt_d⟩
    have hinj_sec : ∀ e₁ ∈ edges.filter (!isPrim ·), ∀ e₂ ∈ edges.filter (!isPrim ·),
        sufLenOf e₁ = sufLenOf e₂ → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ hlen_eq
      obtain ⟨hsuf₁, hwl₁, _, _, _⟩ := hw_suf e₁ h₁
      obtain ⟨hsuf₂, hwl₂, _, _, _⟩ := hw_suf e₂ h₂
      have hw_eq : nodeStr T.reverse t e₁.1 ++ [e₁.2.1] ++ T.drop (T.length - t.rep.getD e₁.2.2 0) =
          nodeStr T.reverse t e₂.1 ++ [e₂.2.1] ++ T.drop (T.length - t.rep.getD e₂.2.2 0) := by
        obtain ⟨p₁, hp₁⟩ := hsuf₁; obtain ⟨p₂, hp₂⟩ := hsuf₂
        have hp_len : p₁.length = p₂.length := by
          have := congrArg List.length (hp₁.trans hp₂.symm)
          simp only [List.length_append, hwl₁, hwl₂, hlen_eq] at this; omega
        have hd := congrArg (List.drop p₁.length) (hp₁.trans hp₂.symm)
        rwa [List.drop_left, hp_len, List.drop_left] at hd
      have hnot_lt : ∀ (a c : ℕ × ℕ × ℕ),
          a ∈ edges.filter (!isPrim ·) → c ∈ edges.filter (!isPrim ·) →
          nodeStr T.reverse t a.1 ++ [a.2.1] ++ T.drop (T.length - t.rep.getD a.2.2 0) =
            nodeStr T.reverse t c.1 ++ [c.2.1] ++ T.drop (T.length - t.rep.getD c.2.2 0) →
          ¬(t.depth.getD a.1 0 < t.depth.getD c.1 0) := by
        intro a c ha hc hweq hdl
        obtain ⟨ha1, ha2, ha_edge⟩ := hmem_raw.mp (List.mem_filter.mp ha).1
        obtain ⟨hc1, _, _⟩ := hmem_raw.mp (List.mem_filter.mp hc).1
        obtain ⟨_, _, _, _, ha_sec⟩ := hw_suf a ha
        have hpref : nodeStr T.reverse t a.1 ++ [a.2.1] <+: nodeStr T.reverse t c.1 := by
          have htake := congrArg (List.take (t.depth.getD a.1 0 + 1)) hweq
          have hl_a : (nodeStr T.reverse t a.1 ++ [a.2.1]).length = t.depth.getD a.1 0 + 1 := by
            rw [List.length_append, List.length_singleton, hlen_t ha1]
          have hl_c : (nodeStr T.reverse t c.1).length = t.depth.getD c.1 0 := hlen_t hc1
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            List.append_assoc, List.take_append_of_le_length (by omega)] at htake
          exact htake ▸ List.take_prefix _ _
        obtain ⟨tail, htail⟩ := hpref
        obtain ⟨u, b', _, _, hcls⟩ := mem_dawgEdges_iff.mp ha_edge
        simp only [Prod.mk.injEq] at hcls
        rcases hcls with ⟨hx_cls, hb'_eq, hy_cls⟩
        have hab_in_y : nodeStr T.reverse t a.1 ++ [a.2.1] ∈ nodeClass T t a.2.2 := by
          rw [hb'_eq]
          exact mem_nodeClass_iff.mpr
            ((endPos_concat_congr (nodeClass_eq_endPosClass_iff.mp hx_cls) b').trans
              (nodeClass_eq_endPosClass_iff.mp hy_cls).symm)
        have hay_sub : nodeStr T.reverse t a.2.2 ∈ substrSetFamily ![T] := by
          obtain ⟨w, hw, hc'⟩ := mem_dawgVertices_iff.mp (hbij_mem a.2.2 ha2).1
          rw [← endPos_nonempty_iff, nodeClass_eq_endPosClass_iff.mp hc']
          exact endPos_nonempty_iff.mpr hw
        have hab_suf : nodeStr T.reverse t a.1 ++ [a.2.1] <:+ nodeStr T.reverse t a.2.2 := by
          rcases suffix_or_suffix_of_endPos_eq hay_sub
              (mem_nodeClass_iff.mp hab_in_y).symm with h1 | h2
          · have := h1.length_le
            rw [hlen_t ha2, List.length_append, List.length_singleton,
              hlen_t ha1] at this; omega
          · exact h2
        obtain ⟨p_ext, hp_ext⟩ := hab_suf
        have hp_pos : 0 < p_ext.length := by
          have := congrArg List.length hp_ext
          rw [List.length_append, List.length_append, List.length_singleton,
            hlen_t ha1, hlen_t ha2] at this; omega
        have heq_ext : p_ext ++ nodeStr T.reverse t c.1 ∈ nodeClass T t c.1 := by
          rw [mem_nodeClass_iff, ← htail, ← List.append_assoc, hp_ext]
          exact endPos_concat_append_congr (mem_nodeClass_iff.mp hab_in_y).symm
        have hle_c := (hbij_mem c.1 hc1).2 (p_ext ++ nodeStr T.reverse t c.1) heq_ext
        rw [List.length_append, hlen_t hc1] at hle_c; omega
      have hd_eq : t.depth.getD e₁.1 0 = t.depth.getD e₂.1 0 := by
        have := hnot_lt e₁ e₂ h₁ h₂ hw_eq
        have := hnot_lt e₂ e₁ h₂ h₁ hw_eq.symm
        omega
      obtain ⟨hx₁_lt, hy₁_lt, hedge₁⟩ := hmem_raw.mp (List.mem_filter.mp h₁).1
      obtain ⟨hx₂_lt, hy₂_lt, hedge₂⟩ := hmem_raw.mp (List.mem_filter.mp h₂).1
      have htake_eq := congrArg (List.take (t.depth.getD e₁.1 0 + 1)) hw_eq
      have hl₁ : (nodeStr T.reverse t e₁.1 ++ [e₁.2.1]).length = t.depth.getD e₁.1 0 + 1 := by
        rw [List.length_append, List.length_singleton, hlen_t hx₁_lt]
      have hl₂ : (nodeStr T.reverse t e₂.1 ++ [e₂.2.1]).length = t.depth.getD e₁.1 0 + 1 := by
        rw [List.length_append, List.length_singleton, hlen_t hx₂_lt, hd_eq]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at htake_eq
      have hb_eq : e₁.2.1 = e₂.2.1 :=
        (List.cons.inj (List.append_inj_right' htake_eq (by simp))).1
      have hx_str : nodeStr T.reverse t e₁.1 = nodeStr T.reverse t e₂.1 :=
        List.append_inj_left' htake_eq (by simp)
      have hx_eq : e₁.1 = e₂.1 :=
        hbij_inj e₁.1 hx₁_lt e₂.1 hx₂_lt (nodeClass_eq_iff.mpr (by rw [hx_str]))
      have hy_cls : nodeClass T t e₁.2.2 = nodeClass T t e₂.2.2 :=
        dawgEdges_deterministic hedge₁ (hx_eq ▸ hb_eq ▸ hedge₂)
      have hy_eq : e₁.2.2 = e₂.2.2 := hbij_inj e₁.2.2 hy₁_lt e₂.2.2 hy₂_lt hy_cls
      rcases e₁ with ⟨x₁, b₁, y₁⟩; rcases e₂ with ⟨x₂, b₂, y₂⟩
      dsimp only at hx_eq hb_eq hy_eq; subst hx_eq; subst hb_eq; subst hy_eq; rfl
    have hsub : ((edges.filter (!isPrim ·)).map (fun e => sufLenOf e - 1)).toFinset ⊆
        Finset.range T.length := by
      intro m hm
      simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨e, he, rfl⟩ := hm
      obtain ⟨_, _, h1, h2, _⟩ := hw_suf e he
      exact Finset.mem_range.mpr (by omega)
    have hnd_map : ((edges.filter (!isPrim ·)).map (fun e => sufLenOf e - 1)).Nodup :=
      hnd_s.map_on fun e₁ h₁ e₂ h₂ hsub_eq => by
        obtain ⟨_, _, h1a, _, _⟩ := hw_suf e₁ h₁
        obtain ⟨_, _, h2a, _, _⟩ := hw_suf e₂ h₂
        exact hinj_sec e₁ h₁ e₂ h₂ (by omega)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map, Finset.card_range] at hcard
    exact hcard
  have hV_le : t.numNodes ≤ 2 * T.length := hspec.2.1
  omega

/-- `sortedDawgEdges` is a permutation of `rawDawgEdges` sorted strictly lexicographically by
`(src, char)`. -/
theorem sortedDawgEdges_spec {T sa : List ℕ} (hsa : IsSuffixArray T.reverse sa)
    (hT : 0 < T.length) {charBound : ℕ} (hB : ∀ c ∈ T, c < charBound) :
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let es := sortedDawgEdges T.reverse sa t charBound
    es.Perm (rawDawgEdges T.reverse sa t) ∧
    es.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1 ∨ (e₁.1 = e₂.1 ∧ e₁.2.1 < e₂.2.1)) := by
  have hR : T.reverse.length = T.length := List.length_reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa)
  set raw := rawDawgEdges T.reverse sa t
  have hchar_lt : ∀ e ∈ raw, e.2.1 < charBound := by
    rintro ⟨x, b, y⟩ hm
    obtain ⟨_, _, hedge⟩ := (mem_rawDawgEdges_iff hsa hT).mp hm
    obtain ⟨u, b', _, hub_sub, heq⟩ := mem_dawgEdges_iff.mp hedge
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, rfl, _⟩
    obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp hub_sub
    have h0 : i = 0 := Fin.eq_zero i; subst h0
    dsimp only [Matrix.cons_val_zero] at hi
    exact hB b (hi.subset (by simp))
  have hsrc_lt : ∀ e ∈ raw, e.1 < t.numNodes := fun ⟨x, b, y⟩ hm =>
    ((mem_rawDawgEdges_iff hsa hT).mp hm).1
  set byChar := stableCountingSort charBound (fun e : ℕ × ℕ × ℕ => e.2.1) raw
  have hperm1 : byChar.Perm raw := stableCountingSort_perm hchar_lt
  have hpw1 : byChar.Pairwise (fun e₁ e₂ => e₁.2.1 ≤ e₂.2.1) := by
    have h := stableCountingSort_pairwise (bound := charBound)
      (key := fun e : ℕ × ℕ × ℕ => e.2.1) (xs := raw) (R := fun _ _ => True)
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
    exact h.imp fun h1 => by rcases h1 with hlt | ⟨heq, _⟩ <;> omega
  have hperm2 : (stableCountingSort t.numNodes (fun e : ℕ × ℕ × ℕ => e.1) byChar).Perm byChar :=
    stableCountingSort_perm (fun e he => hsrc_lt e (hperm1.mem_iff.mp he))
  have hpw2 := stableCountingSort_pairwise (bound := t.numNodes)
    (key := fun e : ℕ × ℕ × ℕ => e.1) hpw1
  refine ⟨hperm2.trans hperm1, ?_⟩
  have hnd : (stableCountingSort t.numNodes (fun e : ℕ × ℕ × ℕ => e.1) byChar).Nodup :=
    (hperm2.trans hperm1).nodup_iff.mpr (rawDawgEdges_nodup hsa hT)
  rw [List.pairwise_iff_getElem] at hpw2 ⊢
  intro p q hp hq hpq
  rcases hpw2 p q hp hq hpq with hlt | ⟨heq_src, hle_c⟩
  · exact Or.inl hlt
  · right
    refine ⟨heq_src, lt_of_le_of_ne hle_c fun heq_c => ?_⟩
    set es := stableCountingSort t.numNodes (fun e : ℕ × ℕ × ℕ => e.1) byChar
    have hm1 : es[p] ∈ raw := (hperm2.trans hperm1).mem_iff.mp (List.getElem_mem hp)
    have hm2 : es[q] ∈ raw := (hperm2.trans hperm1).mem_iff.mp (List.getElem_mem hq)
    obtain ⟨_, hy1, hedge1⟩ := (mem_rawDawgEdges_iff hsa hT).mp hm1
    obtain ⟨_, hy2, hedge2⟩ := (mem_rawDawgEdges_iff hsa hT).mp hm2
    have hy_cls := dawgEdges_deterministic hedge1 (heq_src ▸ heq_c ▸ hedge2)
    have hy_eq := (dawg_lcpTree_bijection hsa hT).2.1 es[p].2.2 hy1 es[q].2.2 hy2 hy_cls
    have he_eq : es[p] = es[q] := Prod.ext heq_src (Prod.ext heq_c hy_eq)
    exact absurd (hnd.getElem_inj_iff.mp he_eq) (by omega)

/-! ### Spine pruning: `DAWG(T) → DAWG(𝒮)` under unique end-markers (`Theorem 1`) -/

/-- A non-root node `v` of `DAWG(T)` is a separator sink iff its last character `R[rep[v]]` is
one of the unique end-markers `seps i`. -/
@[expose] def isSepNode (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ) (v : ℕ) : Prop :=
  0 < v ∧ ∃ i : Fin k, R.getD (t.rep.getD v 0) 0 = seps i

/-- Computable Boolean test for `isSepNode`. -/
@[expose] def isSepNodeBool (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ) (v : ℕ) : Bool :=
  decide (0 < v) && (List.finRange k).any (fun i => decide (R.getD (t.rep.getD v 0) 0 = seps i))

/-- Evaluation equation for `isSepNodeBool`. -/
theorem isSepNodeBool_val (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ) (v : ℕ) :
    isSepNodeBool R t seps v =
      (decide (0 < v) &&
        (List.finRange k).any (fun i => decide (R.getD (t.rep.getD v 0) 0 = seps i))) := rfl

/-- Pruned edge list obtained by deleting all outgoing edges from separator nodes. -/
@[expose] def prunedDawgEdges (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ)
    (edges : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  edges.filter fun e => !isSepNodeBool R t seps e.1

/-- Evaluation equation for `prunedDawgEdges`. -/
theorem prunedDawgEdges_val (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ)
    (edges : List (ℕ × ℕ × ℕ)) :
    prunedDawgEdges R t seps edges = edges.filter fun e => !isSepNodeBool R t seps e.1 := rfl

/-- Directed path from `u` to `v` spelling `w` in an edge list `edges`. -/
inductive DawgPath (edges : List (ℕ × ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | nil (u : ℕ) : DawgPath edges u [] u
  | snoc {u v z b : ℕ} {w : List ℕ} :
      DawgPath edges u w v → (v, b, z) ∈ edges → DawgPath edges u (w ++ [b]) z

/-- Reachable vertices from root `0` in `prunedDawgEdges`. -/
@[expose] def dawgReachable (R : List ℕ) (t : LCPTree) {k : ℕ} (seps : Fin k → ℕ)
    (edges : List (ℕ × ℕ × ℕ)) (v : ℕ) : Prop :=
  ∃ w, DawgPath (prunedDawgEdges R t seps edges) 0 w v

/-- Shortest string of node `v` in `DAWG(T)`: `[]` for `v = 0`, else the suffix of length
`depth[parent[v]] + 1` ending at `T.length - rep[v]`. -/
def shortestNodeStr (R : List ℕ) (t : LCPTree) (v : ℕ) : List ℕ :=
  if v = 0 then []
  else ((R.drop (t.rep.getD v 0)).take (t.depth.getD (t.parent.getD v 0) 0 + 1)).reverse

/-- Vertex of `DAWG(𝒮)` represented by reachable node `v`. -/
def familyNodeClass {k : ℕ} (S : Fin k → List ℕ) (t : LCPTree) (v : ℕ) : Set (List ℕ) :=
  endPosClass S (shortestNodeStr (concatStrings S).reverse t v)

/-- `isSepNodeBool` agrees with `isSepNode`. -/
theorem isSepNodeBool_eq_true {R : List ℕ} {t : LCPTree} {k : ℕ} {seps : Fin k → ℕ}
    {v : ℕ} : isSepNodeBool R t seps v = true ↔ isSepNode R t seps v := by
  simp only [isSepNodeBool, isSepNode, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and]

/-- Root node `0` has empty shortest string `[]`. -/
theorem shortestNodeStr_zero (R : List ℕ) (t : LCPTree) :
    shortestNodeStr R t 0 = [] := by
  simp [shortestNodeStr]

/-- For non-root `v ≠ 0`, `shortestNodeStr R t v` is the reversed prefix of `R.drop (t.rep[v])`
of length `t.depth[t.parent[v]] + 1`. -/
theorem shortestNodeStr_of_ne_zero (R : List ℕ) (t : LCPTree) {v : ℕ} (hv : v ≠ 0) :
    shortestNodeStr R t v =
      ((R.drop (t.rep.getD v 0)).take (t.depth.getD (t.parent.getD v 0) 0 + 1)).reverse := by
  simp [shortestNodeStr, hv]

/-- Semantic unfolding of `familyNodeClass` as `endPosClass S (shortestNodeStr ...)`. -/
theorem familyNodeClass_eq_endPosClass {k : ℕ} (S : Fin k → List ℕ) (t : LCPTree) (v : ℕ) :
    familyNodeClass S t v = endPosClass S (shortestNodeStr (concatStrings S).reverse t v) := by
  rfl

end

private theorem dawgPath_nil_iff {edges : List (ℕ × ℕ × ℕ)} {u v : ℕ} :
    DawgPath edges u [] v ↔ u = v := by
  constructor
  · intro h
    generalize hw : ([] : List ℕ) = w at h
    cases h with
    | nil => rfl
    | snoc _ _ =>
      exact absurd hw (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  · rintro rfl; exact .nil u

private theorem dawgPath_append_singleton_iff {edges : List (ℕ × ℕ × ℕ)} {u v b : ℕ}
    {w : List ℕ} :
    DawgPath edges u (w ++ [b]) v ↔ ∃ x, DawgPath edges u w x ∧ (x, b, v) ∈ edges := by
  constructor
  · intro h
    generalize hw : w ++ [b] = w₀ at h
    cases h with
    | nil => exact absurd hw (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    | snoc h' he =>
      have hb := (List.cons.inj (List.append_inj_right' hw (by simp))).1
      have hw' := List.append_inj_left' hw (by simp)
      subst hb; subst hw'; exact ⟨_, h', he⟩
  · rintro ⟨x, h', he⟩; exact .snoc h' he

private theorem endPos_sep_unique {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (hsep : HasUniqueEndMarkers S seps) {i : Fin k} {e₁ e₂ : ℕ}
    (h₁ : ((0 : Fin 1), e₁) ∈ endPos ![concatStrings S] [seps i])
    (h₂ : ((0 : Fin 1), e₂) ∈ endPos ![concatStrings S] [seps i]) : e₁ = e₂ := by
  set T := concatStrings S with hT_def
  have get_e : ∀ e, ((0 : Fin 1), e) ∈ endPos ![T] [seps i] →
      e = stringOffset S i + (S i).length := by
    intro e he
    obtain ⟨he0, he_le, hpref⟩ := (mem_endPos_single_iff_prefix_reverse (by simp)).mp he
    obtain ⟨⟨j, r⟩, ⟨hr_lt, hr_sum⟩, _⟩ :=
      concatStrings_locate S (pos := e - 1) (by rw [← hT_def]; omega)
    dsimp only at hr_lt hr_sum
    have hT_c : T[e - 1]'(by omega) = seps i := by
      have h1 : T.reverse[T.length - e]'(by rw [List.length_reverse]; omega) = seps i := by
        rw [List.reverse_singleton,
          List.drop_eq_getElem_cons (by rw [List.length_reverse]; omega)] at hpref
        obtain ⟨ts, hts⟩ := hpref; exact (List.cons.inj hts).1.symm
      rw [List.getElem_reverse] at h1
      simpa only [show T.length - 1 - (T.length - e) = e - 1 by omega] using h1
    have hSj : (S j)[r] = seps i := by
      have h := getElem_concatStrings_at S j hr_lt
      have h1 : T[stringOffset S j + r]'(by have := stringOffset_add_length_le S j; omega) =
          seps i := by simpa only [hr_sum] using hT_c
      exact h.symm.trans h1
    obtain ⟨rfl, hr_end⟩ := hsep.unique_occ i j r hr_lt hSj
    omega
  exact (get_e e₁ h₁).trans (get_e e₂ h₂).symm

private theorem isSepNode_iff_endPosClass {k : ℕ} [Nonempty (Fin k)] {S : Fin k → List ℕ}
    {seps : Fin k → ℕ} (hsep : HasUniqueEndMarkers S seps) {sa : List ℕ}
    (hsa : IsSuffixArray (concatStrings S).reverse sa) {v : ℕ}
    (hv : v < (buildLCPTree (concatStrings S).length sa
      (lcpArray (concatStrings S).reverse sa)).numNodes) :
    let T := concatStrings S
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    isSepNode T.reverse t seps v ↔
      ∃ i : Fin k, nodeClass T t v = endPosClass ![T] [seps i] := by
  set T := concatStrings S with hT_def
  have hT : 0 < T.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 0 < (S i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S i₀
    rw [← hT_def] at h2; omega
  have hR : T.reverse.length = T.length := List.length_reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  have hspec := buildLCPTree_spec hsa (hR.symm ▸ hT)
  dsimp only at hspec; rw [hR, ← ht_def] at hspec
  have hmem_ep : ∀ {w_v}, 0 < w_v → w_v < t.numNodes → ∀ {pos},
      ((0 : Fin 1), pos) ∈ endPos ![T] (nodeStr T.reverse t w_v) ↔
        ∃ idx, t.lb.getD w_v 0 ≤ idx ∧ idx ≤ t.rb.getD w_v 0 ∧ pos = T.length - sa.getD idx 0 :=
    fun {w_v} hv0 hwv {pos} => by rw [ht_def] at hwv ⊢; exact mem_endPos_nodeStr_iff hsa hT hv0 hwv
  dsimp only
  rw [← ht_def]
  clear_value t
  constructor
  · rintro ⟨hv0, i, hchar⟩
    refine ⟨i, nodeClass_eq_endPosClass_iff.mpr ?_⟩
    obtain ⟨hd0, _, _, hlb_rb, _, hrep_eq, hdle, _, _, _, _, _⟩ :=
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv
    have hrep_lt : t.rep.getD v 0 < T.reverse.length := by omega
    have hlast : [seps i] <:+ nodeStr T.reverse t v := by
      rw [nodeStr_of_pos hv0, ← List.reverse_prefix, List.reverse_reverse, List.reverse_singleton]
      conv_rhs => rw [show t.depth.getD v 0 = (t.depth.getD v 0 - 1) + 1 by omega]
      rw [List.drop_eq_getElem_cons hrep_lt, List.take_succ_cons]
      rw [list_getD_eq_getElem hrep_lt] at hchar; rw [hchar]; exact ⟨_, rfl⟩
    have hv_ne : (endPos ![T] (nodeStr T.reverse t v)).Nonempty :=
      ⟨((0 : Fin 1), T.length - sa.getD (t.lb.getD v 0) 0),
        (hmem_ep hv0 hv).mpr ⟨t.lb.getD v 0, le_refl _, hlb_rb, rfl⟩⟩
    apply Set.Subset.antisymm
    · exact mem_endPos_of_suffix hlast
    · intro ⟨z, e⟩ he
      have hz : z = 0 := Fin.eq_zero z; subst hz
      obtain ⟨⟨z₀, e₀⟩, he₀⟩ := hv_ne
      have hz₀ : z₀ = 0 := Fin.eq_zero z₀; subst hz₀
      have : e = e₀ := endPos_sep_unique hsep he (mem_endPos_of_suffix hlast he₀)
      exact this ▸ he₀
  · rintro ⟨i, hcls⟩
    have hv0 : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · exfalso
        have h2 := nodeClass_eq_endPosClass_iff.mp hcls
        rw [nodeStr_zero] at h2
        exact endPos_ne_endPos_nil (List.cons_ne_nil (seps i) []) h2.symm
      · exact hpos
    refine ⟨hv0, i, ?_⟩
    obtain ⟨hd0, _, _, hlb_rb, _, hrep_eq, hdle, hrest⟩ :=
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv
    clear hrest hspec
    have hep : ((0 : Fin 1), T.length - t.rep.getD v 0) ∈
        endPos ![T] (nodeStr T.reverse t v) := by
      rw [hmem_ep hv0 hv]
      exact ⟨t.lb.getD v 0, le_refl _, hlb_rb, by rw [hrep_eq]⟩
    have hep_sep : ((0 : Fin 1), T.length - t.rep.getD v 0) ∈ endPos ![T] [seps i] :=
      (nodeClass_eq_endPosClass_iff.mp hcls) ▸ hep
    obtain ⟨_, _, hpref⟩ := (mem_endPos_single_iff_prefix_reverse (by simp)).mp hep_sep
    have hrep_lt : t.rep.getD v 0 < T.reverse.length := by omega
    rw [Nat.sub_sub_self (by omega),
      List.reverse_singleton, List.drop_eq_getElem_cons hrep_lt] at hpref
    obtain ⟨ts, hts⟩ := hpref
    rw [list_getD_eq_getElem hrep_lt]
    exact (List.cons.inj hts).1.symm

public section

/-- **Theorem 1 Pure Spine-Pruning Isomorphism (`main.tex:421-474`)**:
Under unique end-markers (`HasUniqueEndMarkers S seps`), deleting all outgoing edges of separator
vertices from `DAWG(T)` (`T = concatStrings S`) and restricting to nodes reachable from root `0`
yields an exact graph isomorphism onto `DAWG(𝒮)`, preserving vertices, edges, and suffix links
unchanged, and giving the exact `t.rep[v]` occurrence in `T` of every string in
`familyNodeClass`. -/
theorem spine_pruning_isomorphism {k : ℕ} [Nonempty (Fin k)] {S : Fin k → List ℕ}
    {seps : Fin k → ℕ} (hsep : HasUniqueEndMarkers S seps) {sa : List ℕ}
    (hsa : IsSuffixArray (concatStrings S).reverse sa) :
    let T := concatStrings S
    let t := buildLCPTree T.length sa (lcpArray T.reverse sa)
    let raw := rawDawgEdges T.reverse sa t
    let pruned := prunedDawgEdges T.reverse t seps raw
    (∀ w v, DawgPath pruned 0 w v ↔
      w ∈ substrSetFamily S ∧ v < t.numNodes ∧ w ∈ nodeClass T t v) ∧
    (∀ v, dawgReachable T.reverse t seps raw v →
      v < t.numNodes ∧ shortestNodeStr T.reverse t v ∈ substrSetFamily S ∧
      familyNodeClass S t v ∈ dawgVertices S) ∧
    (∀ u v, dawgReachable T.reverse t seps raw u → dawgReachable T.reverse t seps raw v →
      familyNodeClass S t u = familyNodeClass S t v → u = v) ∧
    (∀ x ∈ dawgVertices S, ∃ v, dawgReachable T.reverse t seps raw v ∧ familyNodeClass S t v = x) ∧
    (∀ x b y, dawgReachable T.reverse t seps raw x →
      ((x, b, y) ∈ pruned ↔
        dawgReachable T.reverse t seps raw y ∧
        (familyNodeClass S t x, b, familyNodeClass S t y) ∈ dawgEdges S)) ∧
    (∀ v, 0 < v → dawgReachable T.reverse t seps raw v →
      let p := t.parent.getD v 0
      let a := T.reverse.getD (t.rep.getD v 0 + t.depth.getD p 0) 0
      dawgReachable T.reverse t seps raw p ∧
      (familyNodeClass S t v, a, familyNodeClass S t p) ∈ dawgSuffixLinks S) ∧
    (∀ v w, 0 < v → dawgReachable T.reverse t seps raw v → w ∈ familyNodeClass S t v →
      w.length ≤ t.depth.getD v 0 ∧
      w = (T.drop (T.length - t.rep.getD v 0 - w.length)).take w.length) := by
  set T := concatStrings S with hT_def
  have hT : 0 < T.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    obtain ⟨body, hSi⟩ := hsep.ends_with i₀
    have h1 : 0 < (S i₀).length := by rw [hSi]; simp
    have h2 := stringOffset_add_length_le S i₀
    rw [← hT_def] at h2; omega
  have hR : T.reverse.length = T.length := List.length_reverse
  set t := buildLCPTree T.length sa (lcpArray T.reverse sa) with ht_def
  have hspec := buildLCPTree_spec hsa (hR.symm ▸ hT)
  dsimp only at hspec; rw [hR, ← ht_def] at hspec
  have hbij := dawg_lcpTree_bijection hsa hT
  dsimp only at hbij; rw [← ht_def] at hbij
  obtain ⟨hbij_mem, hbij_inj, hbij_surj, hbij_slink⟩ := hbij
  have hmem_raw : ∀ {e}, e ∈ rawDawgEdges T.reverse sa t ↔
      e.1 < t.numNodes ∧ e.2.2 < t.numNodes ∧
      (nodeClass T t e.1, e.2.1, nodeClass T t e.2.2) ∈ dawgEdges ![T] := fun {e} => by
    rw [ht_def]; exact mem_rawDawgEdges_iff hsa hT
  have hlen_t : ∀ {v}, v < t.numNodes → (nodeStr T.reverse t v).length = t.depth.getD v 0 :=
    fun {v} hv => by rw [ht_def] at hv ⊢; exact nodeStr_length hsa hT hv
  have hmem_ep : ∀ {v}, 0 < v → v < t.numNodes → ∀ {pos},
      ((0 : Fin 1), pos) ∈ endPos ![T] (nodeStr T.reverse t v) ↔
        ∃ idx, t.lb.getD v 0 ≤ idx ∧ idx ≤ t.rb.getD v 0 ∧ pos = T.length - sa.getD idx 0 :=
    fun {v} hv0 hv {pos} => by rw [ht_def] at hv ⊢; exact mem_endPos_nodeStr_iff hsa hT hv0 hv
  have hsep_iff : ∀ {v}, v < t.numNodes →
      (isSepNode T.reverse t seps v ↔
        ∃ i : Fin k, nodeClass T t v = endPosClass ![T] [seps i]) := fun {v} hv => by
    rw [ht_def] at hv ⊢; exact isSepNode_iff_endPosClass hsep hsa hv
  dsimp only
  rw [← ht_def]
  clear_value t
  set raw := rawDawgEdges T.reverse sa t
  set pruned := prunedDawgEdges T.reverse t seps raw
  have hpath : ∀ w v, DawgPath pruned 0 w v ↔
      w ∈ substrSetFamily S ∧ v < t.numNodes ∧ w ∈ nodeClass T t v := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro v
      constructor
      · intro hp
        have h0v : 0 = v := dawgPath_nil_iff.mp hp
        subst h0v
        exact ⟨nil_mem_substrSetFamily S, hspec.1,
          mem_nodeClass_iff.mpr (by rw [nodeStr_zero])⟩
      · rintro ⟨_, hv, hnil⟩
        have hv0 : v = 0 := hbij_inj v hv 0 hspec.1
          (nodeClass_eq_iff.mpr (by rw [nodeStr_zero]; exact (mem_nodeClass_iff.mp hnil).symm))
        subst hv0; exact .nil 0
    | append_singleton w' b ih =>
      intro v
      constructor
      · intro hp
        obtain ⟨u, hp', hedge⟩ := dawgPath_append_singleton_iff.mp hp
        obtain ⟨hw'_sub, hu_lt, hw'_in_u⟩ := (ih u).mp hp'
        obtain ⟨hraw, hnot_sep⟩ := List.mem_filter.mp hedge
        obtain ⟨_, hv_lt, hde⟩ := hmem_raw.mp hraw
        have hnot_sep' : ¬isSepNode T.reverse t seps u := by
          intro hsep_u
          rw [isSepNodeBool_eq_true.mpr hsep_u] at hnot_sep
          cases hnot_sep
        obtain ⟨x, b₀, _, hxb_sub, heq⟩ := mem_dawgEdges_iff.mp hde
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hu_cls, rfl, hv_cls⟩
        have hwb_in_v : w' ++ [b] ∈ nodeClass T t v :=
          mem_nodeClass_iff.mpr
            ((endPos_concat_congr ((mem_nodeClass_iff.mp hw'_in_u).trans
              (nodeClass_eq_endPosClass_iff.mp hu_cls)) b).trans
              (nodeClass_eq_endPosClass_iff.mp hv_cls).symm)
        have hwb_sub_T : w' ++ [b] <:+: T := by
          have : w' ++ [b] ∈ substrSetFamily ![T] := by
            rw [← endPos_nonempty_iff, mem_nodeClass_iff.mp hwb_in_v,
              nodeClass_eq_endPosClass_iff.mp hv_cls]
            exact endPos_nonempty_iff.mpr hxb_sub
          obtain ⟨i, hi⟩ := mem_substrSetFamily_iff_exists.mp this
          have h0 : i = 0 := Fin.eq_zero i; subst h0; exact hi
        have hwb_sub_S : w' ++ [b] ∈ substrSetFamily S := by
          rw [spine_pruning_path_iff hsep]
          refine ⟨hwb_sub_T, fun u_s c huc i hu_sep_cls => ?_⟩
          obtain ⟨pre, suf, hps⟩ := huc
          rcases List.eq_nil_or_concat suf with rfl | ⟨suf', c', rfl⟩
          · rw [List.append_nil] at hps
            have hu_suf : u_s <:+ w' := ⟨pre, by
              rw [← List.append_assoc] at hps
              exact List.append_inj_left' hps (by simp)⟩
            have hu_sep : isSepNode T.reverse t seps u := by
              rw [hsep_iff hu_lt]
              refine ⟨i, nodeClass_eq_endPosClass_iff.mpr ?_⟩
              rw [← mem_nodeClass_iff.mp hw'_in_u]
              have hne_w' : (endPos ![T] w').Nonempty :=
                endPos_nonempty_iff.mpr (mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1),
                  ((spine_pruning_path_iff hsep).mp hw'_sub).1⟩))
              have hsub_u : endPos ![T] w' ⊆ endPos ![T] [seps i] := by
                rw [← endPosClass_eq_iff.mp hu_sep_cls]
                exact mem_endPos_of_suffix hu_suf
              apply Set.Subset.antisymm hsub_u
              intro ⟨z, e⟩ he
              have hz : z = 0 := Fin.eq_zero z; subst hz
              obtain ⟨⟨z₀, e₀⟩, he₀⟩ := hne_w'
              have hz₀ : z₀ = 0 := Fin.eq_zero z₀; subst hz₀
              have : e = e₀ := endPos_sep_unique hsep he (hsub_u he₀)
              exact this ▸ he₀
            exact absurd hu_sep hnot_sep'
          · have huc_w' : u_s ++ [c] <:+: w' := ⟨pre, suf', by
              rw [List.concat_eq_append, ← List.append_assoc] at hps
              have h1 := List.append_inj_left' hps (by simp)
              simpa [List.append_assoc] using h1⟩
            exact ((spine_pruning_path_iff hsep).mp hw'_sub).2 u_s c huc_w' i hu_sep_cls
        exact ⟨hwb_sub_S, hv_lt, hwb_in_v⟩
      · rintro ⟨hwb_sub_S, hv_lt, hwb_in_v⟩
        have hw'_sub_S : w' ∈ substrSetFamily S :=
          substrSetFamily_closed_infix (List.prefix_append w' [b]).isInfix hwb_sub_S
        have hw'_sub_T : w' ∈ substrSetFamily ![T] :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1),
            ((mem_substrSetFamily_iff_concat_noInternalSep hsep).mp hw'_sub_S).1⟩)
        have hwb_sub_T : w' ++ [b] ∈ substrSetFamily ![T] :=
          mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1),
            ((mem_substrSetFamily_iff_concat_noInternalSep hsep).mp hwb_sub_S).1⟩)
        obtain ⟨u, hu_lt, hu_cls⟩ :=
          hbij_surj (endPosClass ![T] w') (mem_dawgVertices_iff.mpr ⟨w', hw'_sub_T, rfl⟩)
        have hp' : DawgPath pruned 0 w' u :=
          (ih u).mpr ⟨hw'_sub_S, hu_lt,
            mem_nodeClass_iff.mpr (nodeClass_eq_endPosClass_iff.mp hu_cls).symm⟩
        have hraw_e : (u, b, v) ∈ raw := hmem_raw.mpr ⟨hu_lt, hv_lt,
          mem_dawgEdges_iff.mpr ⟨w', b, hw'_sub_T, hwb_sub_T, by
            simp only [Prod.mk.injEq, hu_cls, true_and]
            exact nodeClass_eq_endPosClass_iff.mpr (mem_nodeClass_iff.mp hwb_in_v).symm⟩⟩
        have hnot_sep : ¬isSepNode T.reverse t seps u := by
          rw [hsep_iff hu_lt]
          rintro ⟨i, hi⟩
          have hall := ((spine_pruning_path_iff hsep).mp hwb_sub_S).2
          exact hall w' b List.infix_rfl i (hu_cls.symm.trans hi)
        have hbool_false : isSepNodeBool T.reverse t seps u = false :=
          Bool.eq_false_iff.mpr fun h => hnot_sep (isSepNodeBool_eq_true.mp h)
        exact .snoc hp' (List.mem_filter.mpr ⟨hraw_e, by simp [hbool_false]⟩)
  have hshort_spec : ∀ v, dawgReachable T.reverse t seps raw v →
      v < t.numNodes ∧
      shortestNodeStr T.reverse t v ∈ substrSetFamily S ∧
      shortestNodeStr T.reverse t v ∈ nodeClass T t v := by
    intro v ⟨w, hp⟩
    obtain ⟨hw_sub, hv_lt, hw_in_v⟩ := (hpath w v).mp hp
    refine ⟨hv_lt, ?_⟩
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · simp only [shortestNodeStr, ↓reduceIte]
      exact ⟨nil_mem_substrSetFamily S, mem_nodeClass_iff.mpr (by rw [nodeStr_zero])⟩
    · have hmin_in : shortestNodeStr T.reverse t v ∈ nodeClass T t v := by
        unfold shortestNodeStr; simp only [show v ≠ 0 by omega, ↓reduceIte]
        have hp_dlt := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.1
        exact (hbij_slink v hv0 hv_lt).2.1 _ (by omega) (by omega)
      have hlen_le : (shortestNodeStr T.reverse t v).length ≤ w.length := by
        unfold shortestNodeStr; simp only [show v ≠ 0 by omega, ↓reduceIte,
          List.length_reverse, List.length_take, List.length_drop, hR]
        have hdle := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.2.2.2.2.1
        have hp_dlt := (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt).2.2.1
        have hmin_w := (hbij_slink v hv0 hv_lt).1 w hw_in_v
        omega
      have hw_sub_T : w ∈ substrSetFamily ![T] :=
        mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1),
          ((mem_substrSetFamily_iff_concat_noInternalSep hsep).mp hw_sub).1⟩)
      have heq_ws : endPos ![T] w = endPos ![T] (shortestNodeStr T.reverse t v) :=
        (mem_nodeClass_iff.mp hw_in_v).trans (mem_nodeClass_iff.mp hmin_in).symm
      have hs_suf : shortestNodeStr T.reverse t v <:+ w := by
        rcases suffix_or_suffix_of_endPos_eq hw_sub_T heq_ws with h1 | h2
        · rw [eq_of_endPos_eq_of_length_eq hw_sub_T heq_ws (le_antisymm h1.length_le hlen_le)]
        · exact h2
      exact ⟨substrSetFamily_closed_infix hs_suf.isInfix hw_sub, hmin_in⟩
  have hfam_mem : ∀ v, dawgReachable T.reverse t seps raw v →
      ∀ w, w ∈ familyNodeClass S t v ↔ w ∈ substrSetFamily S ∧ w ∈ nodeClass T t v := by
    intro v hrv w
    obtain ⟨_, hs_sub, hs_in_v⟩ := hshort_spec v hrv
    constructor
    · intro hw_fam
      have hw_ep : endPos S w = endPos S (shortestNodeStr T.reverse t v) :=
        mem_endPosClass_iff.mp hw_fam
      have hw_sub : w ∈ substrSetFamily S :=
        endPos_nonempty_iff.mp (hw_ep.symm ▸ endPos_nonempty_iff.mpr hs_sub)
      have heq_T := (endPos_eq_iff_concat hsep hw_sub hs_sub).mp hw_ep
      exact ⟨hw_sub, mem_nodeClass_iff.mpr (heq_T.trans (mem_nodeClass_iff.mp hs_in_v))⟩
    · rintro ⟨hw_sub, hw_in_v⟩
      exact mem_endPosClass_iff.mpr ((endPos_eq_iff_concat hsep hw_sub hs_sub).mpr
        ((mem_nodeClass_iff.mp hw_in_v).trans (mem_nodeClass_iff.mp hs_in_v).symm))
  refine ⟨hpath, fun v hrv => ?_, fun u v hru hrv heq => ?_, fun x hx => ?_,
    fun x b y hrx => ?_, fun v hv0 hrv => ?_, fun v w hv0 hrv hwf => ?_⟩
  · obtain ⟨hv_lt, hs_sub, _⟩ := hshort_spec v hrv
    exact ⟨hv_lt, hs_sub, mem_dawgVertices_iff.mpr ⟨_, hs_sub, rfl⟩⟩
  · obtain ⟨hu_lt, hsu_sub, hsu_in⟩ := hshort_spec u hru
    obtain ⟨hv_lt, hsv_sub, hsv_in⟩ := hshort_spec v hrv
    have heq_T := (endPos_eq_iff_concat hsep hsu_sub hsv_sub).mp (endPosClass_eq_iff.mp heq)
    exact hbij_inj u hu_lt v hv_lt (nodeClass_eq_iff.mpr
      ((mem_nodeClass_iff.mp hsu_in).symm.trans (heq_T.trans (mem_nodeClass_iff.mp hsv_in))))
  · obtain ⟨w, hw_sub, rfl⟩ := mem_dawgVertices_iff.mp hx
    have hw_sub_T : w ∈ substrSetFamily ![T] :=
      mem_substrSetFamily_iff.mpr (Or.inr ⟨(0 : Fin 1),
        ((mem_substrSetFamily_iff_concat_noInternalSep hsep).mp hw_sub).1⟩)
    obtain ⟨v, hv_lt, hv_cls⟩ :=
      hbij_surj (endPosClass ![T] w) (mem_dawgVertices_iff.mpr ⟨w, hw_sub_T, rfl⟩)
    have hrv : dawgReachable T.reverse t seps raw v :=
      ⟨w, (hpath w v).mpr ⟨hw_sub, hv_lt,
        mem_nodeClass_iff.mpr (nodeClass_eq_endPosClass_iff.mp hv_cls).symm⟩⟩
    refine ⟨v, hrv, endPosClass_eq_iff.mpr ?_⟩
    exact (mem_endPosClass_iff.mp ((hfam_mem v hrv w).mpr
      ⟨hw_sub, mem_nodeClass_iff.mpr (nodeClass_eq_endPosClass_iff.mp hv_cls).symm⟩)).symm
  · obtain ⟨w, hpw⟩ := hrx
    obtain ⟨hw_sub, hx_lt, hw_in_x⟩ := (hpath w x).mp hpw
    constructor
    · intro hpe
      have hpy : DawgPath pruned 0 (w ++ [b]) y := .snoc hpw hpe
      have hry : dawgReachable T.reverse t seps raw y := ⟨w ++ [b], hpy⟩
      obtain ⟨hwb_sub, _, hwb_in_y⟩ := (hpath (w ++ [b]) y).mp hpy
      refine ⟨hry, mem_dawgEdges_iff.mpr ⟨w, b, hw_sub, hwb_sub, ?_⟩⟩
      simp only [Prod.mk.injEq, true_and]
      exact ⟨endPosClass_eq_iff.mpr (mem_endPosClass_iff.mp ((hfam_mem x ⟨w, hpw⟩ w).mpr
          ⟨hw_sub, hw_in_x⟩)).symm,
        endPosClass_eq_iff.mpr (mem_endPosClass_iff.mp ((hfam_mem y hry (w ++ [b])).mpr
          ⟨hwb_sub, hwb_in_y⟩)).symm⟩
    · rintro ⟨hry, hedge⟩
      obtain ⟨u, b', hu_sub, hub_sub, heq⟩ := mem_dawgEdges_iff.mp hedge
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hx_cls, rfl, hy_cls⟩
      have hu_in_x : u ∈ nodeClass T t x :=
        ((hfam_mem x ⟨w, hpw⟩ u).mp (mem_endPosClass_iff.mpr (endPosClass_eq_iff.mp hx_cls).symm)).2
      have hub_in_y : u ++ [b] ∈ nodeClass T t y :=
        ((hfam_mem y hry (u ++ [b])).mp
          (mem_endPosClass_iff.mpr (endPosClass_eq_iff.mp hy_cls).symm)).2
      have hpub : DawgPath pruned 0 (u ++ [b]) y :=
        (hpath (u ++ [b]) y).mpr ⟨hub_sub, (hshort_spec y hry).1, hub_in_y⟩
      obtain ⟨x', hpu', hedge'⟩ := dawgPath_append_singleton_iff.mp hpub
      obtain ⟨_, hx'_lt, hu_in_x'⟩ := (hpath u x').mp hpu'
      have hx_eq : x' = x := hbij_inj x' hx'_lt x hx_lt (nodeClass_eq_iff.mpr
        ((mem_nodeClass_iff.mp hu_in_x').symm.trans (mem_nodeClass_iff.mp hu_in_x)))
      rwa [← hx_eq]
  · set p := t.parent.getD v 0 with hp_def
    set a := T.reverse.getD (t.rep.getD v 0 + t.depth.getD p 0) 0
    obtain ⟨hv_lt, hs_sub, _⟩ := hshort_spec v hrv
    obtain ⟨_, hp_lt, hp_dlt, hlb_rb, hrb_lt, hrep_v, hdle, hp_lb, hp_rb, hrest⟩ :=
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
    clear hrest
    rw [← hp_def] at hp_lt hp_dlt hp_lb hp_rb
    have hs_eq : shortestNodeStr T.reverse t v = a :: nodeStr T.reverse t p := by
      have hidx_lt : t.rep.getD v 0 + t.depth.getD p 0 < T.reverse.length := by omega
      unfold shortestNodeStr; simp only [show v ≠ 0 by omega, ↓reduceIte, ← hp_def]
      have htake : (T.reverse.drop (t.rep.getD v 0)).take (t.depth.getD p 0 + 1) =
          (T.reverse.drop (t.rep.getD v 0)).take (t.depth.getD p 0) ++ [a] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega)]
        simp only [List.getElem_drop, a, list_getD_eq_getElem hidx_lt]
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
      congr 1
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · rw [hp0, nodeStr_zero, hspec.2.2.2.2.2.2.2.2.1, List.take_zero, List.reverse_nil]
      · rw [nodeStr_of_pos hp0]; congr 1
        obtain ⟨_, _, _, hlb_p, hrb_p, hrep_p, _, _, _, hmid_p, hrest_p⟩ :=
          hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp0 hp_lt
        clear hrest_p
        have hsa_len : sa.length = T.length := by rw [hsa.length_eq, hR]
        have hlcp_len : (lcpArray T.reverse sa).length = T.length := by
          rw [length_lcpArray, hsa_len]
        rw [hrep_v, hrep_p]
        rcases eq_or_lt_of_le hp_lb with heq | hlt
        · rw [heq]
        · rw [list_getD_eq_getElem (by omega), list_getD_eq_getElem (by omega)]
          have hle_pv : t.depth.getD p 0 ≤
              List.lcpLen (T.reverse.drop (sa[t.lb.getD p 0]'(by omega)))
                (T.reverse.drop (sa[t.lb.getD v 0]'(by omega))) :=
            (le_lcpLen_sa_iff hsa hlt (by omega)).mpr fun k hk1 hk2 => by
              rw [← list_getD_eq_getElem (d := 0) (by omega)]; exact hmid_p k hk1 (by omega)
          exact (List.le_lcpLen_iff.mp hle_pv).2.2.symm
    have hp_sub : nodeStr T.reverse t p ∈ substrSetFamily S :=
      substrSetFamily_closed_infix (by rw [hs_eq]; exact (List.suffix_cons a _).isInfix) hs_sub
    have hrp : dawgReachable T.reverse t seps raw p :=
      ⟨nodeStr T.reverse t p, (hpath _ p).mpr ⟨hp_sub, hp_lt, mem_nodeClass_self T t p⟩⟩
    refine ⟨hrp, ?_⟩
    have hau_sub : a :: nodeStr T.reverse t p ∈ substrSetFamily S := hs_eq ▸ hs_sub
    have hmin_S : ∀ w ∈ endPosClass S (a :: nodeStr T.reverse t p),
        (a :: nodeStr T.reverse t p).length ≤ w.length := fun w hw => by
      have hw' : w ∈ familyNodeClass S t v := by unfold familyNodeClass; rw [hs_eq]; exact hw
      have hw_T := ((hfam_mem v hrv w).mp hw').2
      have hmin_T := (hbij_slink v hv0 hv_lt).1 w hw_T
      rw [List.length_cons, hlen_t hp_lt]; exact hmin_T
    have hsl := (suffixLink_of_shortest hau_sub hmin_S).2
    have hv_cls : endPosClass S (a :: nodeStr T.reverse t p) = familyNodeClass S t v := by
      unfold familyNodeClass; rw [hs_eq]
    have hp_cls : endPosClass S (nodeStr T.reverse t p) = familyNodeClass S t p :=
      endPosClass_eq_iff.mpr (mem_endPosClass_iff.mp ((hfam_mem p hrp (nodeStr T.reverse t p)).mpr
        ⟨hp_sub, mem_nodeClass_self T t p⟩))
    rwa [hv_cls, hp_cls] at hsl
  · obtain ⟨hv_lt, _, _⟩ := hshort_spec v hrv
    have hw_in_v := ((hfam_mem v hrv w).mp hwf).2
    have hle_d : w.length ≤ t.depth.getD v 0 := (hbij_mem v hv_lt).2 w hw_in_v
    refine ⟨hle_d, ?_⟩
    obtain ⟨hd0, _, _, hlb_rb, _, hrep_eq, hdle, hrest⟩ :=
      hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv0 hv_lt
    clear hrest hspec
    have hep : ((0 : Fin 1), T.length - t.rep.getD v 0) ∈ endPos ![T] w := by
      rw [mem_nodeClass_iff.mp hw_in_v, hmem_ep hv0 hv_lt]
      exact ⟨t.lb.getD v 0, le_refl _, hlb_rb, by rw [hrep_eq]⟩
    obtain ⟨_, hsuf⟩ := mem_endPos_iff.mp hep
    dsimp only [Matrix.cons_val_zero] at hsuf
    obtain ⟨pref, hpref⟩ := hsuf
    have hp_len : pref.length = T.length - t.rep.getD v 0 - w.length := by
      have hlen := congrArg List.length hpref
      rw [List.length_append, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] at hlen
      omega
    have h1 := congrArg (List.drop pref.length) hpref
    rw [List.drop_left, hp_len] at h1
    conv_lhs => rw [h1]
    rw [List.drop_take, show T.length - t.rep.getD v 0 - (T.length - t.rep.getD v 0 - w.length) =
      w.length by omega]

end

end Papers.arxiv_2307_01967
