module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2307_08505.CactusPeelStep

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range

/-!
# Exact Cactus `r`-Domination and Theorem 1 (`arXiv:2307.08505`)

Proves progress of ear-peeling on every finite connected cactus graph (`exists_peel_move`),
exactness of `cactusRDomList` (`cactusRDomList_exact`), and **Theorem 1** (`main.tex:380`): an
unconditional `2`-approximation (length `≤ 2 * b(G) - 1 ≤ (11 * b(G)) / 4`, hence `≤ 2.75 * b(G)`)
for graph burning on every finite connected cactus graph.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section CactusDPProof

variable {n : ℕ}

private lemma isCactus_induce {G : SimpleGraph (Fin n)} (hG : IsCactus G) (S : Set (Fin n)) :
    IsCactus (G.induce S) := by
  rw [isCactus_iff]
  intro u₁ u₂ c₁ c₂ hc₁ hc₂ hne_e
  let emb : G.induce S ↪g G := Embedding.induce S
  let c₁' := c₁.map emb.toHom
  let c₂' := c₂.map emb.toHom
  have hc₁' : c₁'.IsCycle := hc₁.map emb.injective
  have hc₂' : c₂'.IsCycle := hc₂.map emb.injective
  have hne' : {e : Sym2 (Fin n) | e ∈ c₁'.edges} ≠ {e : Sym2 (Fin n) | e ∈ c₂'.edges} := by
    intro heq
    apply hne_e
    ext e
    simp only [Set.mem_ofPred_eq]
    have hiff : ∀ {a b} (w : (G.induce S).Walk a b), e ∈ w.edges ↔
        Sym2.map emb.toHom e ∈ (w.map emb.toHom).edges := by
      intro _ _ w
      rw [Walk.edges_map, List.mem_map]
      constructor
      · intro h; exact ⟨e, h, rfl⟩
      · rintro ⟨e', he', hmap⟩
        have hinj : Function.Injective (Sym2.map emb.toHom) := Sym2.map.injective emb.injective
        exact hinj hmap ▸ he'
    rw [hiff c₁, hiff c₂]
    exact Set.ext_iff.mp heq (Sym2.map emb.toHom e)
  have hsub := hG.inter_support_subsingleton c₁' c₂' hc₁' hc₂' hne'
  intro x hx y hy
  have hx' : emb.toHom x ∈ {z | z ∈ c₁'.support} ∩ {z | z ∈ c₂'.support} := by
    refine ⟨?_, ?_⟩ <;> rw [Walk.support_map]
    · exact List.mem_map_of_mem hx.1
    · exact List.mem_map_of_mem hx.2
  have hy' : emb.toHom y ∈ {z | z ∈ c₁'.support} ∩ {z | z ∈ c₂'.support} := by
    refine ⟨?_, ?_⟩ <;> rw [Walk.support_map]
    · exact List.mem_map_of_mem hy.1
    · exact List.mem_map_of_mem hy.2
  exact emb.injective (hsub hx' hy')

/-- **Progress theorem (uses `IsCactus`)**: whenever `2 ≤ active.count true`, either
`findLeafVertex` or `findLeafCycle` succeeds! -/
private lemma exists_peel_move {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hG : IsCactus G) (hadj : MatchesAdjMatrix adj G) {r : ℕ}
    {active : List Bool} {tables : List DPTable}
    (hinv : PeelInv G r active tables) (hge2 : 2 ≤ active.count true) :
    findLeafVertex adj active ≠ none ∨ findLeafCycle adj active ≠ none := by
  classical
  by_cases hleaf : findLeafVertex adj active ≠ none
  · exact Or.inl hleaf
  right
  push Not at hleaf
  set A := activeSet n active
  have hA_card : 2 ≤ A.card := by rwa [activeSet_card_eq_count hinv.active_len]
  let H : SimpleGraph A := G.induce (A : Set (Fin n))
  have hH_conn : H.Connected := hinv.induce_conn
  have hH_cactus : IsCactus H := isCactus_induce hG (A : Set (Fin n))
  -- Every vertex in `A` has active degree `≥ 2` (connected with `|A| ≥ 2` gives `≥ 1`, and
  -- `findLeafVertex = none` rules out `= 1`)!
  have hdeg_ge2 : ∀ u : A, 2 ≤ (A.filter fun v ↦ G.Adj u.1 v).card := by
    intro u
    have hpos : 1 ≤ (A.filter fun v ↦ G.Adj u.1 v).card := by
      obtain ⟨v, hvA, hvu⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) u.1
      obtain ⟨w⟩ := hH_conn.preconnected u ⟨v, hvA⟩
      cases w with
      | nil => exact absurd rfl hvu.symm
      | @cons _ b _ hub _ =>
        exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b.1, Finset.mem_filter.mpr ⟨b.2, hub⟩⟩)
    have hne1 : (A.filter fun v ↦ G.Adj u.1 v).card ≠ 1 := by
      intro h1
      rw [← activeNeighbors_length_eq_card hadj u.1] at h1
      rw [findLeafVertex_eq] at hleaf
      have hnone := List.findSome?_eq_none_iff.mp hleaf u.1.val
        (List.mem_range.mpr (hadj.1.symm ▸ u.1.isLt))
      have hu_act : active.getD u.1.val false = true := mem_activeSet.mp u.2
      simp only [hu_act, ↓reduceIte, h1, beq_self_eq_true] at hnone
      cases hnone
    omega
  -- Helper: active degree in `G` equals degree in `H = G.induce A`.
  have hdeg_H : ∀ u : A, (A.filter fun v ↦ G.Adj u.1 v).card =
      (Finset.univ.filter fun v : A ↦ H.Adj u v).card := by
    intro u
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro v hv; exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
  -- Helper: degree of every vertex in `cycleGraph k` (`3 ≤ k`) is `2`.
  have hdeg_cycle : ∀ (k : ℕ), 3 ≤ k → ∀ x : Fin k,
      (Finset.univ.filter fun y : Fin k ↦ (cycleGraph k).Adj x y).card = 2 := by
    intro k hk x
    have : NeZero k := ⟨by omega⟩
    have h1v : (1 : Fin k).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hset : (Finset.univ.filter fun y : Fin k ↦ (cycleGraph k).Adj x y) = {x - 1, x + 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cycleGraph_adj']
      constructor
      · rintro (h | h)
        · left
          have h' : x - y = 1 := Fin.ext (by rw [h, h1v])
          exact (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp h')).symm
        · right
          have h' : y - x = 1 := Fin.ext (by rw [h, h1v])
          rw [sub_eq_iff_eq_add] at h'
          rw [h', add_comm]
      · rintro (rfl | rfl)
        · left; rw [sub_sub_cancel, h1v]
        · right; rw [add_sub_cancel_left, h1v]
    rw [hset, Finset.card_pair]
    intro heq
    have hneg : (1 : Fin k) = -(1 : Fin k) :=
      (add_left_cancel (a := x) (by simpa [sub_eq_add_neg] using heq)).symm
    have h2 : (1 : Fin k) + 1 = 0 := by
      rw [← eq_neg_iff_add_eq_zero]; exact hneg
    have hval := congrArg Fin.val h2
    simp only [Fin.val_add, h1v, Fin.val_zero] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  -- Examine the finite family `S = Finset.univ : Finset H.BlockVertex` of all blocks of `H`:
  have : Fintype H.BlockVertex := Fintype.ofFinite _
  let S : Finset H.BlockVertex := Finset.univ
  have hS_ne : S.Nonempty := by
    obtain ⟨u0, hu0⟩ := hinv.active_nonempty
    obtain ⟨B0, hB0, -⟩ := H.exists_isBlock_mem ⟨u0, hu0⟩
    exact ⟨⟨B0, hB0⟩, Finset.mem_univ _⟩
  by_cases hS1 : S.card = 1
  · -- Single block `B = Set.univ` with `3 ≤ |A|`, so `H ≃g cycleGraph |A|`: every active vertex
    -- has degree `2`, and `traceLeafCycleFrom` succeeds at any active vertex `u`!
    obtain ⟨B0, hB0_mem⟩ := hS_ne
    have hB0_univ : (B0 : Set A) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨Bx, hBx, hxBx⟩ := H.exists_isBlock_mem x
      have hEq : (⟨Bx, hBx⟩ : H.BlockVertex) = B0 :=
        Finset.card_le_one.mp (le_of_eq hS1) ⟨Bx, hBx⟩ (Finset.mem_univ _) B0 hB0_mem
      exact (congrArg Subtype.val hEq) ▸ hxBx
    have hB0_card : 3 ≤ (B0 : Set A).ncard := by
      rw [hB0_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
      by_contra hlt
      have h2 : A.card = 2 := by omega
      obtain ⟨u0, hu0⟩ := hinv.active_nonempty
      have hle : (A.filter fun v ↦ G.Adj u0 v).card ≤ (A.erase u0).card :=
        Finset.card_le_card fun v hv ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hv).2.ne.symm, (Finset.mem_filter.mp hv).1⟩
      rw [Finset.card_erase_of_mem hu0, h2] at hle
      have hdeg_u0 := hdeg_ge2 ⟨u0, hu0⟩
      dsimp only at hdeg_u0
      omega
    obtain ⟨iso⟩ := hH_cactus.isCycleBlock B0.2 hB0_card
    have hall_deg2 : ∀ u : A, (A.filter fun v ↦ G.Adj u.1 v).card = 2 := by
      intro u
      rw [hdeg_H u]
      have hcard_eq : (Finset.univ.filter fun v : A ↦ H.Adj u v).card =
          (Finset.univ.filter fun j : Fin (B0 : Set A).ncard ↦
            (cycleGraph (B0 : Set A).ncard).Adj (iso.symm ⟨u, hB0_univ ▸ trivial⟩) j).card := by
        refine Finset.card_bij (fun v _ ↦ iso.symm ⟨v, hB0_univ ▸ trivial⟩) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (iso.symm.map_rel_iff (a := ⟨u, hB0_univ ▸ trivial⟩)
            (b := ⟨v, hB0_univ ▸ trivial⟩)).mpr hv.2
        · intro a _ b _ h
          exact congrArg Subtype.val (iso.symm.injective h)
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨(iso j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have := (iso.map_rel_iff (a := iso.symm ⟨u, hB0_univ ▸ trivial⟩) (b := j)).mpr hj.2
          simpa using this
      rw [hcard_eq]
      exact hdeg_cycle _ hB0_card _
    -- Pick any `u ∈ A`: `traceLeafCycleFrom adj active u.val ≠ none`!
    obtain ⟨u0, hu0⟩ := hinv.active_nonempty
    let u : A := ⟨u0, hu0⟩
    intro hnone
    have htr := List.findSome?_eq_none_iff.mp hnone u0.val
      (List.mem_range.mpr (hadj.1.symm ▸ u0.isLt))
    rw [traceLeafCycleFrom_eq] at htr
    have hu_act : active.getD u0.val false = true := mem_activeSet.mp hu0
    have hdeg_u : (activeNeighbors adj active u0.val).length = 2 := by
      rw [activeNeighbors_length_eq_card hadj u0]; exact hall_deg2 u
    simp only [hu_act, hdeg_u, beq_self_eq_true, ↓reduceIte] at htr
    obtain ⟨n₁N, n₂N, hns⟩ : ∃ a b, activeNeighbors adj active u0.val = [a, b] := by
      match h : activeNeighbors adj active u0.val with
      | [a, b] => exact ⟨a, b, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => rw [h] at hdeg_u; simp at hdeg_u
    obtain ⟨hn1_lt, hn1_act, hadj1⟩ :=
      (mem_activeNeighbors_iff hadj (u := u0) (v := n₁N)).mp
        (by rw [hns]; exact List.mem_cons_self)
    let n₁ : Fin n := ⟨n₁N, hn1_lt⟩
    have h1get : (activeNeighbors adj active u0.val).getD 0 0 = n₁.val := by simp [hns, n₁]
    rw [h1get, hadj.1] at htr
    have hinv1 : WalkDeg2Inv G active u0 u0 n₁ [] :=
      ⟨hu0, hu0, hn1_act, hadj1, by simp, by simp, by simp, List.nodup_nil,
        Or.inl ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
    obtain ⟨endV, out, heq, hend_act, hend_stop, hout_nod, hout_act, -, hout_nu, -, -, hout_ends,
      hout_nil, -, -, -⟩ := walkDeg2Aux_spec hadj n u0 n₁ [] hinv1 (by simp)
    have hend_u : endV = u0 :=
      hend_stop.resolve_right (by push Not; exact hall_deg2 ⟨endV, hend_act⟩)
    subst hend_u
    have heq' : walkDeg2Aux adj active endV.val n endV.val n₁.val [] =
        (endV.val, out.map Fin.val) :=
      heq
    simp only [heq', beq_self_eq_true, ↓reduceIte] at htr
    -- `out.length ≥ 2`: `out = []` contradicts `G.Adj u0 u0`, and `out = [x]` contradicts `deg(x) =
    -- 2`!
    have hlen2 : 2 ≤ out.length := by
      have hn_ge3 : 3 ≤ n := by
        have hA3 : 3 ≤ A.card := by
          rw [hB0_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at hB0_card
          exact hB0_card
        have := card_finset_le_n A; omega
      match ho : out with
      | [] => exact absurd (hout_nil rfl) (G.loopless.irrefl _)
      | [x] =>
        have hdeg_n1 : (activeNeighbors adj active n₁.val).length = 2 := by
          rw [activeNeighbors_length_eq_card hadj n₁]; exact hall_deg2 ⟨n₁, hn1_act⟩
        have hstep1 : walkDeg2Aux adj active endV.val n endV.val n₁.val [] =
            walkDeg2Aux adj active endV.val (n - 1) n₁.val
              (if (activeNeighbors adj active n₁.val).getD 0 0 == endV.val
               then (activeNeighbors adj active n₁.val).getD 1 0
               else (activeNeighbors adj active n₁.val).getD 0 0) [n₁.val] := by
          obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
          have hne_n1 : (n₁.val == endV.val) = false :=
            beq_false_of_ne fun h ↦ hadj1.ne (Fin.ext h.symm)
          have hsub : n - 1 = n' := by omega
          have h1 : walkDeg2Aux adj active endV.val n endV.val n₁.val [] =
              walkDeg2Aux adj active endV.val (n' + 1) endV.val n₁.val [] :=
            congrArg (fun fuel ↦ walkDeg2Aux adj active endV.val fuel endV.val n₁.val []) hn'
          rw [h1, hsub]
          conv_lhs => rw [walkDeg2Aux_succ]
          simp [hne_n1, hdeg_n1]
        obtain ⟨hlt, hnxt_ne, -, -, hinv2⟩ := walkDeg2_next_spec hadj hinv1 hadj1.ne.symm hdeg_n1
        let nxt : Fin n := ⟨if (activeNeighbors adj active n₁.val).getD 0 0 == endV.val
          then (activeNeighbors adj active n₁.val).getD 1 0
          else (activeNeighbors adj active n₁.val).getD 0 0, hlt⟩
        have hdeg_nxt : (activeNeighbors adj active nxt.val).length = 2 := by
          rw [activeNeighbors_length_eq_card hadj nxt]; exact hall_deg2 ⟨nxt, hinv2.cur_act⟩
        obtain ⟨n2, hn2⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
        have hsub_eq : n - 1 = n2 + 1 := by omega
        have hne_nxt : (nxt.val == endV.val) = false :=
          beq_false_of_ne fun h ↦ hnxt_ne (Fin.ext h)
        have h3 : walkDeg2Aux adj active endV.val (n - 1) n₁.val nxt.val [n₁.val] =
            walkDeg2Aux adj active endV.val n2 nxt.val
              (if (activeNeighbors adj active nxt.val).getD 0 0 == n₁.val
               then (activeNeighbors adj active nxt.val).getD 1 0
               else (activeNeighbors adj active nxt.val).getD 0 0) [nxt.val, n₁.val] := by
          rw [hsub_eq]
          conv_lhs => rw [walkDeg2Aux_succ]
          simp [hne_nxt, hdeg_nxt]
        obtain ⟨hlt3, -, -, -, hinv3⟩ := walkDeg2_next_spec hadj hinv2 hnxt_ne hdeg_nxt
        let nxt2 : Fin n := ⟨if (activeNeighbors adj active nxt.val).getD 0 0 == n₁.val
          then (activeNeighbors adj active nxt.val).getD 1 0
          else (activeNeighbors adj active nxt.val).getD 0 0, hlt3⟩
        have hmap2 : [nxt.val, n₁.val] = ([nxt, n₁] : List (Fin n)).map Fin.val := rfl
        obtain ⟨_, out2, heq2, -, -, -, -, -, -, -, -, -, -, hsub2, -, -⟩ :=
          walkDeg2Aux_spec hadj n2 nxt nxt2 [nxt, n₁] hinv3 (by simp; omega)
        rw [hstep1, h3, hmap2, heq2] at heq'
        have hlen_eq : out2.length = 1 := by
          have := congrArg (List.length ∘ Prod.snd) heq'
          simpa [ho] using this
        have hsub_len := hsub2.length_le
        simp only [List.length_cons, List.length_nil] at hsub_len
        omega
      | _ :: _ :: _ => simp
    simp [hlen2] at htr
  · -- Multiple blocks (`2 ≤ S.card`): apply `exists_leaf_block_in_finset` to get a leaf block `B`
    -- and unique cut-vertex `p ∈ B`!
    have hS_ge2 : 2 ≤ S.card := by have := Finset.card_pos.mpr hS_ne; omega
    obtain ⟨B, -, p, hpB, hsepB⟩ := exists_leaf_block_in_finset hH_conn S hS_ge2
    -- Every neighbor in `H` of any `x ∈ B \ {p}` MUST lie in `B`!
    have hnbr_in_B : ∀ x ∈ (B : Set A), x ≠ p → ∀ y : A, H.Adj x y → y ∈ (B : Set A) := by
      intro x hxB hxp y hxy
      obtain ⟨C, hC, hpair⟩ := hxy.exists_isBlock_superset_pair
      by_cases hCB : (⟨C, hC⟩ : H.BlockVertex) = B
      · have : C = (B : Set A) := congrArg Subtype.val hCB
        exact this ▸ hpair (by simp)
      · have hsp := hsepB ⟨C, hC⟩ (Finset.mem_univ _) hCB x hxB y (hpair (by simp))
        have hmem := hsp.mem_support (Walk.cons hxy Walk.nil)
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        exact (hmem.resolve_left hxp.symm) ▸ hpB
    -- `3 ≤ B.ncard`: `B` has `≥ 2` vertices, and if `B = {p, q}` then `deg_H(q) ≤ 1`,
    -- contradiction!
    have hB_card : 3 ≤ (B : Set A).ncard := by
      have hB_ge2 : 2 ≤ (B : Set A).ncard := by
        obtain ⟨C, -, hCB⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) B
        -- `p` has at least one neighbor in `B`? Actually any block in a connected graph with
        -- `≥ 2` vertices has `≥ 2` vertices!
        by_contra hlt
        have hB_eq : (B : Set A) = {p} := by
          ext x
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hx
            by_contra hne
            have hsub : ({x, p} : Set A) ⊆ B := by
              intro z hz; rcases hz with rfl | rfl <;> assumption
            have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair hne] at h2; omega
          · rintro rfl; exact hpB
        -- `p` is adjacent to some `w : A`, so `{p, w}` lies in some block `D` with `B ⊂ D`,
        -- contradicting maximality of block `B`!
        obtain ⟨w, hpw⟩ := Finset.card_pos.mp (show 0 < (A.filter fun v ↦ G.Adj p.1 v).card by
          have := hdeg_ge2 p; omega)
        obtain ⟨hwA', hpw'⟩ := Finset.mem_filter.mp hpw
        obtain ⟨D, hD, hpair⟩ := (show H.Adj p ⟨w, hwA'⟩ from hpw').exists_isBlock_superset_pair
        have hBD : (B : Set A) ⊆ D := by
          rw [hB_eq]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hpair (by simp)
        have hEq := B.2.eq_of_subset hD.connected hD.not_isCutVertex hBD
        have hw_in_B : (⟨w, hwA'⟩ : A) ∈ (B : Set A) := hEq ▸ hpair (by simp)
        rw [hB_eq, Set.mem_singleton_iff] at hw_in_B
        exact hpw'.ne (congrArg Subtype.val hw_in_B).symm
      by_contra hlt
      have h2 : (B : Set A).ncard = 2 := by omega
      obtain ⟨q, hqB, hqp⟩ : ∃ q ∈ (B : Set A), q ≠ p := by
        by_contra hno; push Not at hno
        have hsub : (B : Set A) ⊆ {p} := fun z hz ↦ Set.mem_singleton_iff.mpr (hno z hz)
        have := Set.ncard_le_ncard hsub (Set.finite_singleton p)
        rw [Set.ncard_singleton] at this; omega
      have hB_pair : (B : Set A) = {p, q} := by
        have hsub : ({p, q} : Set A) ⊆ B := by
          intro z hz; rcases hz with rfl | rfl <;> assumption
        have hfin : (B : Set A).Finite := Set.toFinite _
        have hcard_p : ({p, q} : Set A).ncard = 2 := Set.ncard_pair hqp.symm
        exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
      have hdeg_q : (Finset.univ.filter fun y : A ↦ H.Adj q y).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun y : A ↦ H.Adj q y) ⊆ {p} := by
          intro y hy
          have hyB := hnbr_in_B q hqB hqp y (Finset.mem_filter.mp hy).2
          rw [hB_pair] at hyB
          exact Finset.mem_singleton.mpr (hyB.resolve_right (Finset.mem_filter.mp hy).2.ne.symm)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have := hdeg_ge2 q
      rw [hdeg_H q] at this
      omega
    -- By `IsCactus.isCycleBlock`, `H.induce B ≃g cycleGraph B.ncard`!
    obtain ⟨iso⟩ := hH_cactus.isCycleBlock B.2 hB_card
    -- Every `x ∈ B \ {p}` has degree `2` in `H`, and `p` has degree `≥ 3` in `H`!
    have hdeg_in_B : ∀ x ∈ (B : Set A), x ≠ p →
        (A.filter fun v ↦ G.Adj x.1 v).card = 2 := by
      intro x hxB hxp
      rw [hdeg_H x]
      have hcard_eq : (Finset.univ.filter fun y : A ↦ H.Adj x y).card =
          (Finset.univ.filter fun j : Fin (B : Set A).ncard ↦
            (cycleGraph (B : Set A).ncard).Adj (iso.symm ⟨x, hxB⟩) j).card := by
        refine Finset.card_bij (fun y hy ↦ iso.symm ⟨y, hnbr_in_B x hxB hxp y
            (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (iso.symm.map_rel_iff (a := ⟨x, hxB⟩)
            (b := ⟨y, hnbr_in_B x hxB hxp y hy.2⟩)).mpr hy.2
        · intro a _ b _ h
          exact congrArg Subtype.val (iso.symm.injective h)
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨(iso j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          have := (iso.map_rel_iff (a := iso.symm ⟨x, hxB⟩) (b := j)).mpr hj.2
          simpa using this
      rw [hcard_eq]
      exact hdeg_cycle _ hB_card _
    have hdeg_p_ge3 : 3 ≤ (A.filter fun v ↦ G.Adj p.1 v).card := by
      rw [hdeg_H p]
      -- `p` has 2 neighbors in `B`, plus at least 1 neighbor outside `B` (toward another block `C ≠
      -- B`)!
      obtain ⟨C, -, hCB⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) B
      obtain ⟨w, hwC, hwB⟩ : ∃ w ∈ (C : Set A), w ∉ (B : Set A) := by
        by_contra hno; push Not at hno
        exact hCB (Subtype.ext (C.2.eq_of_subset B.2.connected B.2.not_isCutVertex hno))
      obtain ⟨q⟩ := hH_conn.preconnected p w
      -- Walk `q : H.Walk p w` starts in `B` and ends outside `B`: its first exit crosses from `p`!
      have hexit : ∃ z : A, z ∉ (B : Set A) ∧ H.Adj p z := by
        have hwalk : ∀ {s t : A} (q' : H.Walk s t), s ∈ (B : Set A) → t ∉ (B : Set A) →
            ∃ z : A, z ∉ (B : Set A) ∧ H.Adj p z := by
          intro s t q'
          induction q' with
          | nil => intro hs ht; exact absurd hs ht
          | @cons a b _ hab rest ih =>
            intro haB hcB
            by_cases hbB : b ∈ (B : Set A)
            · exact ih hbB hcB
            · have hap : a = p := by
                by_contra hne
                exact hbB (hnbr_in_B a haB hne b hab)
              exact ⟨b, hbB, hap ▸ hab⟩
        exact hwalk q hpB hwB
      obtain ⟨z, hzB, hpz⟩ := hexit
      -- Also `p` has 2 neighbors inside `B`:
      have hcard_inB : (Finset.univ.filter fun y : A ↦ y ∈ (B : Set A) ∧ H.Adj p y).card = 2 := by
        have hEq : (Finset.univ.filter fun y : A ↦ y ∈ (B : Set A) ∧ H.Adj p y).card =
            (Finset.univ.filter fun j : Fin (B : Set A).ncard ↦
              (cycleGraph (B : Set A).ncard).Adj (iso.symm ⟨p, hpB⟩) j).card := by
          refine Finset.card_bij (fun y hy ↦ iso.symm ⟨y, (Finset.mem_filter.mp hy).2.1⟩) ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨Finset.mem_univ _, (iso.symm.map_rel_iff (a := ⟨p, hpB⟩)
              (b := ⟨y, hy.2.1⟩)).mpr hy.2.2⟩
          · intro a _ b _ h; exact congrArg Subtype.val (iso.symm.injective h)
          · intro j hj
            rw [Finset.mem_filter] at hj
            refine ⟨(iso j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (iso j).2, ?_⟩, by simp⟩
            have := (iso.map_rel_iff (a := iso.symm ⟨p, hpB⟩) (b := j)).mpr hj.2
            simpa using this
        rw [hEq]
        exact hdeg_cycle _ hB_card _
      have hsub : insert z (Finset.univ.filter fun y : A ↦ y ∈ (B : Set A) ∧ H.Adj p y) ⊆
          Finset.univ.filter fun y : A ↦ H.Adj p y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2.2⟩
      have hnot : z ∉ Finset.univ.filter fun y : A ↦ y ∈ (B : Set A) ∧ H.Adj p y := by
        simp [hzB]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hcard_inB] at hle
      exact hle
    -- Pick any `u ∈ B \ {p}`: both `walkDeg2Aux` runs stay in `B` and terminate at `p`!
    obtain ⟨u, huB, hup⟩ : ∃ u ∈ (B : Set A), u ≠ p := by
      by_contra hno; push Not at hno
      have hsub : (B : Set A) ⊆ {p} := fun z hz ↦ Set.mem_singleton_iff.mpr (hno z hz)
      have := Set.ncard_le_ncard hsub (Set.finite_singleton p)
      rw [Set.ncard_singleton] at this; omega
    intro hnone
    have htr := List.findSome?_eq_none_iff.mp hnone u.1.val
      (List.mem_range.mpr (hadj.1.symm ▸ u.1.isLt))
    rw [traceLeafCycleFrom_eq] at htr
    have hu_act : active.getD u.1.val false = true := mem_activeSet.mp u.2
    have hdeg_u : (activeNeighbors adj active u.1.val).length = 2 := by
      rw [activeNeighbors_length_eq_card hadj u.1]; exact hdeg_in_B u huB hup
    simp only [hu_act, hdeg_u, beq_self_eq_true, ↓reduceIte] at htr
    obtain ⟨n₁N, n₂N, hns⟩ : ∃ a b, activeNeighbors adj active u.1.val = [a, b] := by
      match h : activeNeighbors adj active u.1.val with
      | [a, b] => exact ⟨a, b, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => rw [h] at hdeg_u; simp at hdeg_u
    have hn12 : n₁N ≠ n₂N := by
      have hnod := nodup_activeNeighbors adj active u.1.val
      rw [hns, List.nodup_cons] at hnod
      intro h; subst h; exact hnod.1 List.mem_cons_self
    obtain ⟨hn1_lt, hn1_act, hadj1⟩ :=
      (mem_activeNeighbors_iff hadj (u := u.1) (v := n₁N)).mp
        (by rw [hns]; exact List.mem_cons_self)
    obtain ⟨hn2_lt, hn2_act, hadj2⟩ :=
      (mem_activeNeighbors_iff hadj (u := u.1) (v := n₂N)).mp
        (by rw [hns]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    let n₁ : Fin n := ⟨n₁N, hn1_lt⟩
    let n₂ : Fin n := ⟨n₂N, hn2_lt⟩
    have h1get : (activeNeighbors adj active u.1.val).getD 0 0 = n₁.val := by simp [hns, n₁]
    have h2get : (activeNeighbors adj active u.1.val).getD 1 0 = n₂.val := by simp [hns, n₂]
    rw [h1get, h2get, hadj.1] at htr
    -- Helper: any `walkDeg2Aux` starting at `u ∈ B \ {p}` into a neighbor `w ∈ B` MUST stay in `B`
    -- and terminate at `p`! (It cannot loop back to `u` because `H.induce B` is a cycle containing
    -- `p`, which has `deg ≥ 3`, blocking any cycle-around through `B`!)
    have hwalk_hits_p : ∀ (w : Fin n) (hw_act : w ∈ activeSet n active) (hadj_uw : G.Adj u.1 w),
        ∃ out : List (Fin n),
          walkDeg2Aux adj active u.1.val n u.1.val w.val [] = (p.1.val, out.map Fin.val) ∧
          (w ≠ p.1 → 1 ≤ out.length) := by
      intro w hw_act hadj_uw
      have hinvW : WalkDeg2Inv G active u.1 u.1 w [] :=
        ⟨u.2, u.2, hw_act, hadj_uw, by simp, by simp, by simp, List.nodup_nil,
          Or.inl ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
      obtain ⟨endV, out, heq, hend_act, hend_stop, hout_nod, hout_act, hout_deg, hout_nu, hout_ne,
        hout_adj, hout_ends, hout_nil, -, -, hout_last⟩ :=
        walkDeg2Aux_spec hadj n u.1 w [] hinvW (by simp)
      -- First show every vertex in `out` AND `endV` lies in `B` (since `u ∈ B \ {p}` and every
      -- step starts from a vertex in `B \ {p}`, whose neighbors all lie in `B`!)
      have hout_in_B : ∀ k (hk : k < out.length),
          (⟨out[out.length - 1 -
            k]'(by omega), hout_act _ (List.getElem_mem _)⟩ : A) ∈ (B : Set A) ∧
          (⟨out[out.length - 1 - k]'(by omega), hout_act _ (List.getElem_mem _)⟩ : A) ≠ p := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hne : out ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hgl : out[out.length - 1 - 0]'(by omega) = out.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1
          have hadj_s : G.Adj u.1 (out[out.length - 1 - 0]'(by omega)) := hgl ▸ (hout_ends hne).1
          have hinB : (⟨out[out.length - 1 - 0]'(by omega), hout_act _ (List.getElem_mem _)⟩ : A) ∈
              (B : Set A) := hnbr_in_B u huB hup _ hadj_s
          have hnep : (⟨out[out.length - 1 - 0]'(by omega), hout_act _ (List.getElem_mem _)⟩ : A) ≠
              p := fun h ↦ by
            have hd2 := hout_deg (out[out.length - 1 - 0]'(by omega)) (List.getElem_mem _)
            have hEq : out[out.length - 1 - 0]'(by omega) = p.1 := congrArg Subtype.val h
            rw [hEq] at hd2
            change (A.filter fun y ↦ G.Adj p.1 y).card = 2 at hd2
            omega
          exact ⟨hinB, hnep⟩
        | succ k ih =>
          intro hk
          obtain ⟨hprevB, hprev_np⟩ := ih (by omega)
          have heq1 : out.length - 1 - (k + 1) + 1 = out.length - 1 - k := by omega
          have hstep : G.Adj (out[out.length - 1 - k]'(by omega))
              (out[out.length - 1 - (k + 1)]'(by omega)) := by
            simpa [heq1] using hout_adj (out.length - 1 - (k + 1)) (by omega)
          have hinB : (⟨out[out.length - 1 - (k + 1)]'(by omega),
              hout_act _ (List.getElem_mem _)⟩ : A) ∈ (B : Set A) :=
            hnbr_in_B _ hprevB hprev_np _ hstep
          have hnep : (⟨out[out.length - 1 - (k + 1)]'(by omega),
              hout_act _ (List.getElem_mem _)⟩ : A) ≠ p := fun h ↦ by
            have hd2 := hout_deg (out[out.length - 1 - (k + 1)]'(by omega)) (List.getElem_mem _)
            have hEq : out[out.length - 1 - (k + 1)]'(by omega) = p.1 := congrArg Subtype.val h
            rw [hEq] at hd2
            change (A.filter fun y ↦ G.Adj p.1 y).card = 2 at hd2
            omega
          exact ⟨hinB, hnep⟩
      have hend_in_B : (⟨endV, hend_act⟩ : A) ∈ (B : Set A) := by
        cases ho : out with
        | nil => exact hnbr_in_B u huB hup ⟨endV, hend_act⟩ (hout_nil ho)
        | cons a tl =>
          have hne : out ≠ [] := by simp [ho]
          have hhead := hout_in_B (out.length - 1) (by simp [ho])
          have ha_eq : out[out.length - 1 - (out.length - 1)]'(by simp [ho]) = out.head hne := by
            simp [List.head_eq_getElem_zero]
          have hstep : H.Adj ⟨out[out.length - 1 - (out.length - 1)]'(by simp [ho]),
              hout_act _ (List.getElem_mem _)⟩ ⟨endV, hend_act⟩ := by
            change G.Adj (out[out.length - 1 - (out.length - 1)]'(by simp [ho])) endV
            rw [ha_eq]; exact (hout_ends hne).2.symm
          exact hnbr_in_B _ hhead.1 hhead.2 _ hstep
      -- Show `endV = p.1`!
      have hend_eq_p : endV = p.1 := by
        rcases hend_stop with heq_u | hdeg_ne2
        · -- Cannot return to `u`! Because `u :: out` would form a cycle inside `B \ {p}`,
          -- contradicting that `H.induce B ≃g cycleGraph B.ncard` has NO cycle avoiding `p`!
          exfalso
          have hne : out ≠ [] := fun hnil ↦ G.loopless.irrefl u.1 (heq_u ▸ hout_nil hnil)
          -- Build the walk `c : H.Walk u u` explicitly from `out.reverse`:
          have hwalk_build : ∀ k (hk : k ≤ out.length),
              ∃ c : H.Walk u ⟨if h : k = 0 then u.1 else out[out.length - k]'(by omega),
                  by split_ifs <;> [exact u.2; exact hout_act _ (List.getElem_mem _)]⟩,
                c.length = k ∧
                (∀ z ∈ c.support, z ≠ p) ∧
                (c.support.map Subtype.val =
                  u.1 :: (out.reverse.take k)) := by
            intro k
            induction k with
            | zero =>
              intro _
              refine ⟨Walk.nil, rfl, fun z hz ↦ by
                simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hup, by simp⟩
            | succ k ih =>
              intro hk
              obtain ⟨c, hlen_c, hnp_c, hsup_c⟩ := ih (by omega)
              have hadj_step : H.Adj
                  ⟨if h : k = 0 then u.1 else out[out.length - k]'(by omega),
                    by split_ifs <;> [exact u.2; exact hout_act _ (List.getElem_mem _)]⟩
                  ⟨out[out.length - (k + 1)]'(by omega), hout_act _ (List.getElem_mem _)⟩ := by
                change G.Adj (if h : k = 0 then u.1 else out[out.length - k]'(by omega))
                  (out[out.length - (k + 1)]'(by omega))
                split_ifs with hk0
                · subst hk0
                  have hgl : out[out.length - 1]'(by omega) = out.getLast hne := by
                    rw [List.getLast_eq_getElem]
                  rw [hgl]; exact (hout_ends hne).1
                · have heq1 : out.length - (k + 1) + 1 = out.length - k := by omega
                  simpa [heq1] using hout_adj (out.length - (k + 1)) (by omega)
              let c' := c.append (Walk.cons hadj_step Walk.nil)
              have hnp_new : (⟨out[out.length - (k + 1)]'(by omega),
                  hout_act _ (List.getElem_mem _)⟩ : A) ≠ p := by
                have := (hout_in_B k (by omega)).2
                have heq_idx : out.length - 1 - k = out.length - (k + 1) := by omega
                simpa [heq_idx] using this
              refine ⟨c', by simp [c', hlen_c], fun z hz ↦ ?_, ?_⟩
              · have hz' := (Walk.mem_support_append_iff c (Walk.cons hadj_step Walk.nil)).mp hz
                rcases hz' with h1 | h2
                · exact hnp_c z h1
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · exact hnp_c _ c.end_mem_support
                  · exact hnp_new
              · change List.map Subtype.val (c.append (Walk.cons hadj_step Walk.nil)).support =
                  u.1 :: out.reverse.take (k + 1)
                rw [Walk.support_append, List.map_append, hsup_c]
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.map_cons,
                  List.map_nil]
                rw [List.take_succ_eq_append_getElem (by simp; omega)]
                simp [List.getElem_reverse]
                congr 1; omega
          obtain ⟨c0, hc0_len, hc0_np, hc0_sup⟩ := hwalk_build out.length le_rfl
          have hpos : out.length ≠ 0 := (List.length_pos_iff.mpr hne).ne'
          have hadj_close : H.Adj
              ⟨if h : out.length = 0 then u.1 else out[out.length - out.length]'(by omega),
                by split_ifs <;> [exact u.2; exact hout_act _ (List.getElem_mem _)]⟩ u := by
            change G.Adj
              (if h : out.length = 0 then u.1 else out[out.length - out.length]'(by omega)) u.1
            simp only [hpos, ↓reduceDIte]
            have hhd : out[out.length - out.length]'(by omega) = out.head hne := by
              simp [List.head_eq_getElem_zero]
            rw [hhd]
            exact heq_u ▸ (hout_ends hne).2.symm
          let cyc : H.Walk u u := c0.append (Walk.cons hadj_close Walk.nil)
          have hcyc_sup : cyc.support.map Subtype.val = u.1 :: out.reverse ++ [u.1] := by
            dsimp only [cyc]
            rw [Walk.support_append, List.map_append, hc0_sup]
            simp
          have hcyc_tail_nod : cyc.support.tail.Nodup := by
            have hmap_nod : (cyc.support.tail.map Subtype.val).Nodup := by
              have hmt : cyc.support.tail.map Subtype.val = out.reverse ++ [u.1] := by
                rw [List.map_tail, hcyc_sup]
                simp
              rw [hmt, List.nodup_append]
              exact ⟨List.nodup_reverse.mpr hout_nod, List.nodup_singleton _, fun a ha b hb h ↦ by
                rw [List.mem_singleton.mp hb] at h
                exact hout_nu a (List.mem_reverse.mp ha) h⟩
            exact List.Nodup.of_map Subtype.val hmap_nod
          have hcyc_len3 : 3 ≤ cyc.length := by
            have hl : cyc.length = out.length + 1 := by simp [cyc, hc0_len]
            have hn_ge3 : 3 ≤ n := by
              have hA3 : 3 ≤ A.card := by
                have := Set.ncard_le_ncard (Set.subset_univ (B : Set A)) (Set.toFinite _)
                rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at this; omega
              have := card_finset_le_n A; omega
            have hout_ge2 : 2 ≤ out.length := by
              by_contra hlt1
              have hlen1 : out.length = 1 := by have := List.length_pos_iff.mpr hne; omega
              have hw_in_out : w ∈ out := by
                have := hout_last rfl hne hne
                rw [← this]; exact List.getLast_mem hne
              have hdeg_w : (activeNeighbors adj active w.val).length = 2 := by
                rw [activeNeighbors_length_eq_card hadj w]; exact hout_deg w hw_in_out
              have hstep1 : walkDeg2Aux adj active u.1.val n u.1.val w.val [] =
                  walkDeg2Aux adj active u.1.val (n - 1) w.val
                    (if (activeNeighbors adj active w.val).getD 0 0 == u.1.val
                     then (activeNeighbors adj active w.val).getD 1 0
                     else (activeNeighbors adj active w.val).getD 0 0) [w.val] := by
                obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
                have hne_w : (w.val == u.1.val) = false :=
                  beq_false_of_ne fun h ↦ hadj_uw.ne (Fin.ext h.symm)
                have hsub : n - 1 = n' := by omega
                have h1 : walkDeg2Aux adj active u.1.val n u.1.val w.val [] =
                    walkDeg2Aux adj active u.1.val (n' + 1) u.1.val w.val [] :=
                  congrArg (fun fuel ↦ walkDeg2Aux adj active u.1.val fuel u.1.val w.val []) hn'
                rw [h1, hsub]
                conv_lhs => rw [walkDeg2Aux_succ]
                simp [hne_w, hdeg_w]
              obtain ⟨hlt, hnxt_ne, -, -, hinv2⟩ :=
                walkDeg2_next_spec hadj hinvW hadj_uw.ne.symm hdeg_w
              let nxt : Fin n := ⟨if (activeNeighbors adj active w.val).getD 0 0 == u.1.val
                then (activeNeighbors adj active w.val).getD 1 0
                else (activeNeighbors adj active w.val).getD 0 0, hlt⟩
              obtain ⟨end2, out2, heq2, -, -, -, -, -, -, -, -, -, -, hsub2, -, -⟩ :=
                walkDeg2Aux_spec hadj (n - 1) w nxt [w] hinv2 (by simp; omega)
              have hmap1 : [w.val] = ([w] : List (Fin n)).map Fin.val := rfl
              simp only [List.map_nil] at heq
              rw [hstep1, hmap1, heq2] at heq
              have hend_eq : end2 = u.1 := Fin.ext (heq_u ▸ (Prod.mk.inj heq).1)
              have hout2_len : out2.length = 1 := by
                have := congrArg (List.length ∘ Prod.snd) heq
                simp only [Function.comp_apply, List.length_map] at this
                omega
              have hfuel1 : 1 ≤ n - 1 := by omega
              obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hfuel1
              rw [hf', walkDeg2Aux_succ] at heq2
              by_cases hnu : nxt = u.1
              · exact hnxt_ne hnu
              · have hnu_b : (nxt.val == u.1.val) = false := beq_false_of_ne fun h ↦ hnu (Fin.ext h)
                simp only [hnu_b, Bool.false_eq_true, ↓reduceIte] at heq2
                by_cases hd2 : (activeNeighbors adj active nxt.val).length = 2
                · simp only [hd2, beq_self_eq_true, ↓reduceIte] at heq2
                  obtain ⟨hlt3, -, -, -, hinv3⟩ := walkDeg2_next_spec hadj hinv2 hnu hd2
                  let nxt2 : Fin n := ⟨if (activeNeighbors adj active nxt.val).getD 0 0 == w.val
                    then (activeNeighbors adj active nxt.val).getD 1 0
                    else (activeNeighbors adj active nxt.val).getD 0 0, hlt3⟩
                  have hmap2 : nxt.val :: ([w] : List (Fin n)).map Fin.val =
                      ([nxt, w] : List (Fin n)).map Fin.val := rfl
                  rw [hmap2] at heq2
                  obtain ⟨_, out3, heq3, -, -, -, -, -, -, -, -, -, -, hsub3, -, -⟩ :=
                    walkDeg2Aux_spec hadj f' nxt nxt2 [nxt, w] hinv3 (by simp; omega)
                  rw [heq3] at heq2
                  have hlen3 : out3.length = out2.length := by
                    have := congrArg (List.length ∘ Prod.snd) heq2
                    simpa using this
                  have := hsub3.length_le
                  simp only [List.length_cons, List.length_nil] at this
                  omega
                · have hd2_b : ((activeNeighbors adj active nxt.val).length == 2) = false :=
                    beq_false_of_ne hd2
                  simp only [hd2_b, Bool.false_eq_true, ↓reduceIte] at heq2
                  have : nxt = end2 := Fin.ext (Prod.mk.inj heq2).1
                  exact hnu (this.trans hend_eq)
            omega
          have hcyc_isCycle : cyc.IsCycle := by
            rw [Walk.isCycle_def]
            refine ⟨⟨?_⟩, ?_, ?_⟩
            · rw [List.nodup_iff_injective_getElem]
              intro i j hij
              dsimp only at hij
              have hi : i.val < cyc.length := by simpa [Walk.length_edges] using i.isLt
              have hj : j.val < cyc.length := by simpa [Walk.length_edges] using j.isLt
              have hget : ∀ k (hk : k < cyc.length),
                  cyc.edges[k]'(by simp only [Walk.length_edges]; exact hk) =
                    s(cyc.getVert k, cyc.getVert (k + 1)) := by
                intro k hk
                simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
                  Walk.getVert_eq_support_getElem cyc (by omega : k ≤ cyc.length),
                  Walk.getVert_eq_support_getElem cyc (by omega : k + 1 ≤ cyc.length)]
              rw [hget i.val hi, hget j.val hj, Sym2.eq_iff] at hij
              -- For every `1 ≤ k ≤ cyc.length`, `cyc.getVert k = cyc.support.tail[k - 1]`!
              have hnod_inj := List.nodup_iff_injective_getElem.mp hcyc_tail_nod
              have hgv : ∀ k (hk : k < cyc.length),
                  cyc.support.tail[k]'(by
                    simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right]
                    exact hk) =
                    cyc.getVert (k + 1) := by
                intro k hk
                rw [List.getElem_tail, Walk.getVert_eq_support_getElem cyc (by omega)]
              have hgv0 : cyc.getVert 0 = cyc.getVert cyc.length := by simp
              have hsame : ∀ a b : ℕ, a < cyc.length → b < cyc.length →
                  cyc.getVert (a + 1) = cyc.getVert (b + 1) → a = b := by
                intro a b ha hb h
                have := hnod_inj
                  (a₁ := ⟨a, by
                    simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right]
                    exact ha⟩)
                  (a₂ := ⟨b, by
                    simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right]
                    exact hb⟩)
                  (by dsimp only; rw [hgv a ha, hgv b hb]; exact h)
                exact congrArg Fin.val this
              rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Fin.ext (hsame i.val j.val hi hj h2)
              · -- `getVert i = getVert (j + 1)` and `getVert (i + 1) = getVert j`!
                by_cases hi0 : i.val = 0
                · rw [hi0, hgv0] at h1
                  have hj_last : j.val = cyc.length - 1 := by
                    have := hsame (cyc.length - 1) j.val (by omega) hj (by
                      have hadd : cyc.length - 1 + 1 = cyc.length := by omega
                      rw [hadd]; exact h1)
                    omega
                  have := hsame 0 (cyc.length - 2) (by omega) (by omega) (by
                    have hadd : cyc.length - 2 + 1 = j.val := by omega
                    rw [hadd, ← hi0]; exact h2)
                  omega
                · by_cases hj0 : j.val = 0
                  · rw [hj0, hgv0] at h2
                    have hi_last : i.val = cyc.length - 1 := by
                      have := hsame i.val (cyc.length - 1) hi (by omega) (by
                        have hadd : cyc.length - 1 + 1 = cyc.length := by omega
                        rw [hadd]; exact h2)
                      omega
                    have := hsame (cyc.length - 2) 0 (by omega) (by omega) (by
                      have hadd : cyc.length - 2 + 1 = i.val := by omega
                      rw [hadd, ← hj0]; exact h1)
                    omega
                  · have e1 := hsame (i.val - 1) j.val (by omega) hj (by
                      have hadd : i.val - 1 + 1 = i.val := by omega
                      rw [hadd]; exact h1)
                    have e2 := hsame i.val (j.val - 1) hi (by omega) (by
                      have hadd : j.val - 1 + 1 = j.val := by omega
                      rw [hadd]; exact h2)
                    omega
            · intro hnil; simp [hnil] at hcyc_len3
            · exact hcyc_tail_nod
          obtain ⟨hB_cyc, -⟩ := hH_cactus.isBlock_of_isCycle cyc hcyc_isCycle
          have hsub_B : {x : A | x ∈ cyc.support} ⊆ (B : Set A) := by
            intro x hx
            have hmx : x.1 ∈ u.1 :: out.reverse ++ [u.1] := by
              rw [← hcyc_sup]; exact List.mem_map_of_mem hx
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse,
              List.not_mem_nil, or_false] at hmx
            rcases hmx with h1 | h2 | h3
            · exact Subtype.ext h1 ▸ huB
            · obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem h2
              have hB_j := (hout_in_B (out.length - 1 - j) (by omega)).1
              have heq_idx : out.length - 1 - (out.length - 1 - j) = j := by omega
              have hx_eq : x = ⟨out[out.length - 1 - (out.length - 1 - j)]'(by omega),
                  hout_act _ (List.getElem_mem _)⟩ := Subtype.ext (by simp [heq_idx, hj_eq])
              exact hx_eq ▸ hB_j
            · exact Subtype.ext h3 ▸ huB
          have hEqB := hB_cyc.eq_of_subset B.2.connected B.2.not_isCutVertex hsub_B
          have hp_in_cyc : p ∈ cyc.support := by
            change p ∈ {x : A | x ∈ cyc.support}; rw [hEqB]; exact hpB
          rw [Walk.mem_support_append_iff] at hp_in_cyc
          rcases hp_in_cyc with h1 | h2
          · exact hc0_np p h1 rfl
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at h2
            rcases h2 with h2 | h2
            · exact hc0_np p (by rw [h2]; exact c0.end_mem_support) rfl
            · exact hup h2.symm
        · -- `deg_H(endV) ≠ 2` and `endV ∈ B`, so `endV = p`!
          by_contra hnep
          exact hdeg_ne2 (hdeg_in_B ⟨endV,
            hend_act⟩ hend_in_B (fun h ↦ hnep (congrArg Subtype.val h)))
      subst hend_eq_p
      refine ⟨out, heq, fun hwnp ↦ ?_⟩
      by_contra hlen0
      have hnil : out = [] := List.eq_nil_of_length_eq_zero (by omega)
      -- If `out = []`, `walkDeg2Aux` terminated at `cur = w` without recursing, so `endV = w`,
      -- i.e. `p.1 = w`, contradicting `w ≠ p.1`!
      have hfuel1 : 1 ≤ n := by have := card_finset_le_n A; omega
      obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hfuel1
      have heq_f : walkDeg2Aux adj active u.1.val (f' + 1) u.1.val w.val [] =
          (p.1.val, out.map Fin.val) := by
        simpa [← hf'] using heq
      rw [walkDeg2Aux_succ] at heq_f
      have hwnu : (w.val == u.1.val) = false := beq_false_of_ne fun h ↦ hadj_uw.ne (Fin.ext h.symm)
      simp only [hwnu, Bool.false_eq_true, ↓reduceIte] at heq_f
      by_cases hd2 : (activeNeighbors adj active w.val).length = 2
      · simp only [hd2, beq_self_eq_true, ↓reduceIte] at heq_f
        obtain ⟨hlt, -, -, -, hinv2⟩ := walkDeg2_next_spec hadj hinvW hadj_uw.ne.symm hd2
        let nxt : Fin n := ⟨if (activeNeighbors adj active w.val).getD 0 0 == u.1.val
          then (activeNeighbors adj active w.val).getD 1 0
          else (activeNeighbors adj active w.val).getD 0 0, hlt⟩
        have hmap1 : [w.val] = ([w] : List (Fin n)).map Fin.val := rfl
        rw [hmap1] at heq_f
        obtain ⟨_, out2, heq2, -, -, -, -, -, -, -, -, -, -, hsub2, -, -⟩ :=
          walkDeg2Aux_spec hadj f' w nxt [w] hinv2 (by simp; omega)
        rw [heq2] at heq_f
        have hlen_eq : out2.length = out.length := by
          have := congrArg (List.length ∘ Prod.snd) heq_f; simpa using this
        have := hsub2.length_le
        simp only [List.length_cons, List.length_nil] at this
        omega
      · have hd2_b : ((activeNeighbors adj active w.val).length == 2) = false :=
          beq_false_of_ne hd2
        simp only [hd2_b, Bool.false_eq_true, ↓reduceIte] at heq_f
        exact hwnp (Fin.ext (Prod.mk.inj heq_f).1)
    obtain ⟨out₁, hr1, hlen1⟩ := hwalk_hits_p n₁ hn1_act hadj1
    obtain ⟨out₂, hr2, hlen2⟩ := hwalk_hits_p n₂ hn2_act hadj2
    have hpu_b : (p.1.val == u.1.val) = false :=
      beq_false_of_ne fun h ↦ hup (Subtype.ext (Fin.ext h.symm))
    simp only [hr1, hr2, hpu_b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at htr
    -- Since `n₁ ≠ n₂`, at least one of `n₁, n₂` is `≠ p.1`, so `out₁.length + out₂.length ≥ 1`!
    have hsum_ge2 : 2 ≤ (out₁.map Fin.val ++ u.1.val :: (out₂.map Fin.val).reverse).length := by
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map]
      by_cases h1p : n₁ = p.1
      · have h2p : n₂ ≠ p.1 := fun h ↦ hn12 (congrArg Fin.val (h1p.trans h.symm))
        have := hlen2 h2p; omega
      · have := hlen1 h1p; omega
    simp only [hsum_ge2, ↓reduceIte] at htr
    cases htr

/-- **Exactness of `cactusRDomList`**: on any finite connected cactus graph `G` represented by
`adj`, `cactusRDomList adj r` returns `(cost, centers)` with `cost ≤ n`, `centers.length = cost`,
every entry `< n`, `listToVertSet n centers` `r`-dominating `Finset.univ`, and `cost ≤ S.card`
for every `r`-dominating set `S` of `G`! -/
theorem cactusRDomList_exact {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hG : IsCactus G) (hadj : MatchesAdjMatrix adj G) (hn : 1 ≤ n) (r : ℕ) :
    let res := cactusRDomList adj r
    res.1 ≤ n ∧ res.2.length = res.1 ∧ (∀ x ∈ res.2, x < n) ∧
    (∀ w : Fin n, ∃ c ∈ listToVertSet n res.2, G.dist c w ≤ r) ∧
    (∀ S : Finset (Fin n), (∀ w : Fin n, ∃ c ∈ S, G.dist c w ≤ r) → res.1 ≤ S.card) := by
  -- Prove by induction on `k` that after `k` steps of `cactusPeelStep`, `PeelInv` holds AND
  -- `active.count true ≤ max 1 (n - k)`!
  have hstep : ∀ st : List Bool × List DPTable,
      PeelInv G r st.1 st.2 →
      PeelInv G r (cactusPeelStep adj r st).1 (cactusPeelStep adj r st).2 ∧
      (2 ≤ st.1.count true → (cactusPeelStep adj r st).1.count true < st.1.count true) := by
    intro ⟨active, tables⟩ hinv
    rw [cactusPeelStep_eq]
    dsimp only
    rw [hadj.1]
    split_ifs with hle1
    · exact ⟨hinv, fun h2 ↦ by omega⟩
    · have hge2 : 2 ≤ active.count true := by omega
      cases hfl : findLeafVertex adj active with
      | some up =>
        obtain ⟨uN, pN⟩ := up
        obtain ⟨hinv', hlt⟩ := peelInv_step_leaf hconn hadj hinv hfl
        exact ⟨hinv', fun _ ↦ hlt⟩
      | none =>
        cases hfc : findLeafCycle adj active with
        | some pvs =>
          obtain ⟨pN, vs⟩ := pvs
          obtain ⟨hinv', hlt⟩ := peelInv_step_cycle hconn hadj hinv hfc
          exact ⟨hinv', fun _ ↦ hlt⟩
        | none =>
          exfalso
          rcases exists_peel_move hG hadj hinv hge2 with h1 | h2
          · exact h1 hfl
          · exact h2 hfc
  let st0 : List Bool × List DPTable :=
    (List.replicate n true, (List.range n).map fun i ↦ initVertexTable r i)
  have hfold : ∀ k,
      let st := (List.range k).foldl (fun s _ ↦ cactusPeelStep adj r s) st0
      PeelInv G r st.1 st.2 ∧ st.1.count true + k ≤ n + (if st.1.count true ≤ 1 then k else 0) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, add_zero]
      refine ⟨peelInv_init hconn hn r, ?_⟩
      simp [st0]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (fun s _ ↦ cactusPeelStep adj r s) st0
      obtain ⟨hinv_k, hcnt_k⟩ := ih
      obtain ⟨hinv_s, hdec_s⟩ := hstep st hinv_k
      refine ⟨hinv_s, ?_⟩
      by_cases h1 : st.1.count true ≤ 1
      · have heq : cactusPeelStep adj r st = st := by rw [cactusPeelStep_eq]; simp [h1]
        rw [heq]; simp [h1]; omega
      · have hlt := hdec_s (by omega)
        split_ifs at hcnt_k ⊢ <;> omega
  obtain ⟨hinv_n, hcnt_n⟩ := hfold n
  set finalSt := (List.range n).foldl (fun s _ ↦ cactusPeelStep adj r s) st0
  have hcnt_le1 : finalSt.1.count true ≤ 1 := by
    by_contra hgt
    simp only [show ¬ finalSt.1.count true ≤ 1 from hgt, ↓reduceIte, add_zero] at hcnt_n
    omega
  have hcard_eq1 : (activeSet n finalSt.1).card = 1 := by
    rw [activeSet_card_eq_count hinv_n.active_len]
    have hpos : 1 ≤ (activeSet n finalSt.1).card := Finset.card_pos.mpr hinv_n.active_nonempty
    rw [activeSet_card_eq_count hinv_n.active_len] at hpos
    omega
  obtain ⟨root, hroot_set⟩ := Finset.card_eq_one.mp hcard_eq1
  have hroot_mem : root ∈ activeSet n finalSt.1 := hroot_set ▸ Finset.mem_singleton_self root
  -- `find?` locates `some root.val`!
  have hfind_eq : ((List.range n).find? fun u ↦ finalSt.1.getD u false) = some root.val := by
    cases hf : (List.range n).find? (fun u ↦ finalSt.1.getD u false) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf root.val (List.mem_range.mpr root.isLt)
      exact absurd (mem_activeSet.mp hroot_mem) (by simpa using hfalse)
    | some u =>
      have hu_mem := List.mem_of_find?_eq_some hf
      have hu_act := List.find?_some hf
      have hu_lt : u < n := List.mem_range.mp hu_mem
      have hu_in : (⟨u, hu_lt⟩ : Fin n) ∈ activeSet n finalSt.1 := mem_activeSet.mpr hu_act
      rw [hroot_set, Finset.mem_singleton] at hu_in
      exact congrArg some (congrArg Fin.val hu_in)
  -- Under `PeelInv`, `R root = Finset.univ`, so `finalSt.2[root]` is exact for `Finset.univ`!
  obtain ⟨R, -, -, hcovR, -, htabR⟩ := hinv_n.exists_regions
  have hR_univ : R root = Finset.univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨v, hv_act, hwv⟩ := hcovR w
    rw [hroot_set, Finset.mem_singleton] at hv_act
    exact hv_act ▸ hwv
  have htab_root : TableExact G r root Finset.univ
      (finalSt.2.getD root.val (initVertexTable r root.val)) := hR_univ ▸ htabR root hroot_mem
  have hres_eq : cactusRDomList adj r =
      getEntry n (finalSt.2.getD root.val (initVertexTable r root.val)).1 0 := by
    simp only [cactusRDomList_eq, hadj.1]
    change (match (List.range n).find? fun u ↦ finalSt.1.getD u false with
      | some root => getEntry n (finalSt.2.getD root (initVertexTable r root)).1 0
      | none => infEntry n) = _
    rw [hfind_eq]
  rw [hres_eq]
  -- `Finset.univ` itself is a valid `prov(0)` cover of size `n`, so `res.1 ≤ n`!
  have huniv_prov : IsProvCover G r root Finset.univ Finset.univ 0 :=
    ⟨Finset.Subset.refl _, fun w _ ↦ ⟨w, Finset.mem_univ w, by simp⟩,
      ⟨root, Finset.mem_univ root, by simp⟩⟩
  have hle_n : (getEntry n (finalSt.2.getD root.val (initVertexTable r root.val)).1 0).1 ≤ n := by
    have hopt := htab_root.prov_opt 0 (Nat.zero_le r) Finset.univ huniv_prov
    simpa using hopt
  obtain ⟨hlen, hltV, -, hcov_res, -⟩ := htab_root.prov_sound 0 (Nat.zero_le r) hle_n
  refine ⟨hle_n, hlen, hltV, fun w ↦ hcov_res w (Finset.mem_univ w), fun S hS ↦ ?_⟩
  obtain ⟨c, hcS, hdc⟩ := hS root
  exact htab_root.prov_opt 0 (Nat.zero_le r) S
    ⟨Finset.subset_univ S, fun w _ ↦ hS w, ⟨c, hcS, by omega⟩⟩

end CactusDPProof

/-! ### Theorem 1 (`main.tex:380`): unconditional `2`-approx (`≤ 2.75`-approx) on cactus graphs -/

section Theorem1

variable {n : ℕ}

/-- Full specification of `cactusBurnApproxList` on any finite connected cactus graph `G`
represented by `adj`: every output vertex is `< n`, the output sequence is a valid graph burning
sequence for `G`, and its length satisfies `seq.length ≤ 2 * G.burningNumber - 1`. -/
theorem cactusBurnApproxList_spec {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hG : IsCactus G) (hadj : MatchesAdjMatrix adj G) (hn : 1 ≤ n) :
    let seq := cactusBurnApproxList adj
    (∀ x ∈ seq, x < n) ∧
    (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < n,
      G.IsBurningSeq seq.length (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin n))) ∧
    seq.length ≤ 2 * G.burningNumber - 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set bOpt := G.burningNumber
  have hbOpt_pos : 1 ≤ bOpt := G.burningNumber_pos
  have hbOpt_le_n : bOpt ≤ n := by
    have := G.burningNumber_le_card
    simpa using this
  -- First show `b = bOpt` satisfies `(cactusRDomList adj (bOpt - 1)).1 ≤ bOpt`!
  have hbOpt_ok : (cactusRDomList adj (bOpt - 1)).1 ≤ bOpt := by
    obtain ⟨x, hx⟩ := (G.burningNumber_le_iff).mp (le_refl bOpt)
    rw [SimpleGraph.isBurningSeq_iff] at hx
    let S : Finset (Fin n) := Finset.univ.image x
    have hScard : S.card ≤ bOpt := by
      calc
        S.card ≤ (Finset.univ : Finset (Fin bOpt)).card := Finset.card_image_le
        _ = bOpt := by simp
    have hScov : ∀ w : Fin n, ∃ c ∈ S, G.dist c w ≤ bOpt - 1 := by
      intro w
      obtain ⟨k, hk⟩ := hx w
      refine ⟨x k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, ?_⟩
      have hne : G.edist (x k) w ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr (hconn.preconnected _ _)
      rw [← ENat.natCast_toNat hne] at hk
      have hnat : G.dist (x k) w ≤ bOpt - 1 - k.val := Nat.cast_le.mp hk
      omega
    have hopt := (cactusRDomList_exact hconn hG hadj hn (bOpt - 1)).2.2.2.2 S hScov
    omega
  -- Hence `findSome?` over `List.range n` succeeds at some `k₀ < n` with `k₀ ≤ bOpt - 1`!
  let f : ℕ → Option (List ℕ) := fun k ↦
    let b := k + 1
    let res := cactusRDomList adj (b - 1)
    if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none
  have hf_bOpt : (f (bOpt - 1)).isSome := by
    have hsub : bOpt - 1 + 1 = bOpt := by omega
    simp [f, hsub, hbOpt_ok]
  cases hfind : (List.range n).findSome? f with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfind (bOpt - 1) (List.mem_range.mpr (by omega))
    simp [hnone] at hf_bOpt
  | some seq =>
    -- Obtain the FIRST index `k₀ ∈ List.range n` with `f k₀ = some seq`!
    have hseq_eq : cactusBurnApproxList adj = seq := by
      rw [cactusBurnApproxList_eq, hadj.1]
      change (match (List.range n).findSome? f with | some s => s | none => List.range n) = seq
      rw [hfind]
    suffices ∀ s : List ℕ, seq = s →
        (∀ x ∈ s, x < n) ∧
        (∃ hlt : ∀ i : Fin s.length, s[i.val] < n,
          G.IsBurningSeq s.length (fun i : Fin s.length ↦ (⟨s[i.val], hlt i⟩ : Fin n))) ∧
        s.length ≤ 2 * bOpt - 1 from this _ hseq_eq.symm
    rintro _ rfl
    -- Show `k₀ ≤ bOpt - 1`: `findSome?` returns the FIRST element with `isSome`!
    have hfirst : ∃ k₀ < n, k₀ ≤ bOpt - 1 ∧ f k₀ = some seq := by
      -- Prove the general minimality property of `List.findSome?` on `List.range n`!
      have hmin : ∀ (l : List ℕ) (s : List ℕ), l.findSome? f = some s →
          ∃ a ∈ l, f a = some s ∧ ∀ x, l.idxOf x < l.idxOf a → f x = none := by
        intro l
        induction l with
        | nil => intro s h; simp at h
        | cons hd tl ih =>
          intro s h
          simp only [List.findSome?_cons] at h
          cases hhd : f hd with
          | some v =>
            rw [hhd] at h
            injection h with hvs
            refine ⟨hd, List.mem_cons_self, hvs ▸ hhd, fun x hx ↦ ?_⟩
            simp at hx
          | none =>
            rw [hhd] at h
            obtain ⟨a, ha_tl, hfa, hprev⟩ := ih s h
            refine ⟨a, List.mem_cons_of_mem hd ha_tl, hfa, fun x hx ↦ ?_⟩
            by_cases hxhd : x = hd
            · exact hxhd ▸ hhd
            · have ha_ne : a ≠ hd := fun hEq ↦ by rw [hEq, hhd] at hfa; cases hfa
              have h1 : (hd :: tl).idxOf x = tl.idxOf x + 1 := by
                simp [List.idxOf_cons_ne _ (Ne.symm hxhd)]
              have h2 : (hd :: tl).idxOf a = tl.idxOf a + 1 := by
                simp [List.idxOf_cons_ne _ (Ne.symm ha_ne)]
              rw [h1, h2] at hx
              exact hprev x (by omega)
      obtain ⟨k₀, hk₀_mem, hfk₀, hprev⟩ := hmin (List.range n) seq hfind
      have hk₀_lt : k₀ < n := List.mem_range.mp hk₀_mem
      refine ⟨k₀, hk₀_lt, ?_, hfk₀⟩
      by_contra hgt
      have hlt : bOpt - 1 < k₀ := by omega
      have hidx : ∀ m < n, (List.range n).idxOf m = m := by
        intro m hm
        have hnod : (List.range n).Nodup := List.nodup_range
        have hget : (List.range n)[m]'(by simp [hm]) = m := List.getElem_range _
        exact List.Nodup.idxOf_getElem hnod m (by simp [hm]) |>.trans rfl |> fun h ↦ by
          simpa [hget] using h
      have hnone := hprev (bOpt - 1) (by rw [hidx (bOpt - 1) (by omega), hidx k₀ hk₀_lt]; exact hlt)
      simp [hnone] at hf_bOpt
    obtain ⟨k₀, hk₀_lt, hk₀_le, hfk₀⟩ := hfirst
    set b := k₀ + 1
    set res := cactusRDomList adj (b - 1)
    have hfb : (if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none) = some seq :=
      hfk₀
    split_ifs at hfb with hle_b
    · injection hfb with hseq_def
      subst hseq_def
      obtain ⟨-, hlen, hltV, hcov, -⟩ := cactusRDomList_exact hconn hG hadj hn (b - 1)
      change res.2.length = res.1 at hlen
      have hall_lt : ∀ x ∈ res.2 ++ List.replicate (b - 1) 0, x < n := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hltV x h1
        · rw [List.mem_replicate.mp h2 |>.2]; omega
      have hlen_seq : (res.2 ++ List.replicate (b - 1) 0).length = res.1 + (b - 1) := by
        simp [hlen]
      refine ⟨hall_lt, ⟨fun i ↦ hall_lt _ (List.getElem_mem i.isLt), ?_⟩, ?_⟩
      · rw [SimpleGraph.isBurningSeq_iff]
        intro w
        obtain ⟨c, hcS, hdist⟩ := hcov w
        have hc_mem : c.val ∈ res.2 := mem_listToVertSet.mp hcS
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hc_mem
        refine ⟨⟨j, by simp; omega⟩, ?_⟩
        have hget : (res.2 ++ List.replicate (b - 1) 0)[j]'(by simp; omega) = c.val := by
          rw [List.getElem_append_left hj_lt, hj_eq]
        have hvc : (⟨(res.2 ++ List.replicate (b - 1) 0)[j]'(by simp; omega),
            hall_lt _ (List.getElem_mem _)⟩ : Fin n) = c := Fin.ext hget
        rw [hvc]
        have hne : G.edist c w ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr (hconn.preconnected _ _)
        rw [← ENat.natCast_toNat hne]
        refine Nat.cast_le.mpr ?_
        change G.dist c w ≤ (res.2 ++ List.replicate (b - 1) 0).length - 1 - j
        omega
      · rw [hlen_seq]; omega

/-- **Theorem 1 (exact integer `≤ (11 * b(G)) / 4` bound, `main.tex:380`)**:
On every finite connected cactus graph `G` (`n ≥ 1`), `cactusBurnApproxList adj` returns a valid
burning sequence of length `≤ (11 * G.burningNumber) / 4`. -/
theorem cactusBurnApproxList_length_le_275 {adj : List (List Bool)} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hG : IsCactus G) (hadj : MatchesAdjMatrix adj G) (hn : 1 ≤ n) :
    (cactusBurnApproxList adj).length ≤ (11 * G.burningNumber) / 4 ∧
    ((cactusBurnApproxList adj).length : ℝ) ≤ (2.75 : ℝ) * (G.burningNumber : ℝ) := by
  have h1 := (cactusBurnApproxList_spec hconn hG hadj hn).2.2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : 1 ≤ G.burningNumber := G.burningNumber_pos
  have hint : (cactusBurnApproxList adj).length ≤ (11 * G.burningNumber) / 4 := by omega
  refine ⟨hint, ?_⟩
  have hcast : ((cactusBurnApproxList adj).length : ℝ) ≤ (2 * G.burningNumber : ℕ) := by
    exact_mod_cast (show (cactusBurnApproxList adj).length ≤ 2 * G.burningNumber by omega)
  have hbR : (0 : ℝ) ≤ (G.burningNumber : ℝ) := Nat.cast_nonneg _
  push_cast at hcast
  linarith

/-- **Theorem 1 (`main.tex:380`, polymorphic finite-graph statement)**:
Every finite connected cactus graph `G` admits a burning sequence of length at most
`2 * b(G) - 1 ≤ (11 * b(G)) / 4` (hence at most `2.75 * b(G)`). -/
theorem exists_cactus_burningSeq_approx_275 {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : IsCactus G) :
    ∃ (m : ℕ) (x : Fin m → V),
      G.IsBurningSeq m x ∧ m ≤ 2 * G.burningNumber - 1 ∧
      m ≤ (11 * G.burningNumber) / 4 ∧ (m : ℝ) ≤ (2.75 : ℝ) * (G.burningNumber : ℝ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  have hconn' : G'.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (hiso.symm u) (hiso.symm v)
    exact ⟨(w.map hiso.toHom).copy (by simp) (by simp)⟩
  have hG' : IsCactus G' := by
    rw [isCactus_iff]
    intro u₁ u₂ c₁ c₂ hc₁ hc₂ hne_e
    let c₁' := c₁.map hiso.symm.toHom
    let c₂' := c₂.map hiso.symm.toHom
    have hne' : {ed : Sym2 V | ed ∈ c₁'.edges} ≠ {ed : Sym2 V | ed ∈ c₂'.edges} := by
      intro heq; apply hne_e; ext ed
      have hiff : ∀ {a b} (w : G'.Walk a b), ed ∈ w.edges ↔
          Sym2.map hiso.symm.toHom ed ∈ (w.map hiso.symm.toHom).edges := by
        intro _ _ w; rw [Walk.edges_map, List.mem_map]
        constructor
        · intro h; exact ⟨ed, h, rfl⟩
        · rintro ⟨ed', hed', hm⟩
          exact Sym2.map.injective hiso.symm.injective hm ▸ hed'
      simp only [Set.mem_ofPred_eq] at heq ⊢
      rw [hiff c₁, hiff c₂]
      exact Set.ext_iff.mp heq (Sym2.map hiso.symm.toHom ed)
    have hsub := hG.inter_support_subsingleton c₁' c₂'
      (hc₁.map hiso.symm.injective) (hc₂.map hiso.symm.injective) hne'
    intro a ha b hb
    have ha' : hiso.symm a ∈ {z | z ∈ c₁'.support} ∩ {z | z ∈ c₂'.support} := by
      refine ⟨?_, ?_⟩ <;> rw [Walk.support_map]
      · exact List.mem_map_of_mem ha.1
      · exact List.mem_map_of_mem ha.2
    have hb' : hiso.symm b ∈ {z | z ∈ c₁'.support} ∩ {z | z ∈ c₂'.support} := by
      refine ⟨?_, ?_⟩ <;> rw [Walk.support_map]
      · exact List.mem_map_of_mem hb.1
      · exact List.mem_map_of_mem hb.2
    exact hiso.symm.injective (hsub ha' hb')
  let adj : List (List Bool) :=
    (List.finRange (Fintype.card V)).map fun u ↦
      (List.finRange (Fintype.card V)).map fun v ↦ decide (G'.Adj u v)
  have hadj : MatchesAdjMatrix adj G' := by
    refine ⟨by simp [adj], fun u v ↦ ?_⟩
    simp [adj, adjGet_eq, List.getD_eq_getElem?_getD, u.isLt, v.isLt]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨-, ⟨hlt, hburn'⟩, hlen'⟩ := cactusBurnApproxList_spec hconn' hG' hadj hn
  have hbn_eq : G'.burningNumber = G.burningNumber := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := (G.burningNumber_le_iff).mp (le_refl G.burningNumber)
      refine (G'.burningNumber_le_iff).mpr ⟨fun i ↦ hiso (x i), ?_⟩
      rw [SimpleGraph.isBurningSeq_iff] at hx ⊢
      intro u
      obtain ⟨k, hk⟩ := hx (hiso.symm u)
      refine ⟨k, ?_⟩
      have he : G'.edist (hiso (x k)) u = G.edist (x k) (hiso.symm u) := by
        simpa using hiso.edist_eq (x k) (hiso.symm u)
      rwa [he]
    · obtain ⟨x, hx⟩ := (G'.burningNumber_le_iff).mp (le_refl G'.burningNumber)
      refine (G.burningNumber_le_iff).mpr ⟨fun i ↦ hiso.symm (x i), ?_⟩
      rw [SimpleGraph.isBurningSeq_iff] at hx ⊢
      intro u
      obtain ⟨k, hk⟩ := hx (hiso u)
      refine ⟨k, ?_⟩
      have he : G.edist (hiso.symm (x k)) u = G'.edist (x k) (hiso u) := by
        simpa using hiso.symm.edist_eq (x k) (hiso u)
      rwa [he]
  have hburn : G.IsBurningSeq (cactusBurnApproxList adj).length
      (fun i : Fin (cactusBurnApproxList adj).length ↦
      hiso.symm ⟨(cactusBurnApproxList adj)[i.val], hlt i⟩) := by
    rw [SimpleGraph.isBurningSeq_iff] at hburn' ⊢
    intro u
    obtain ⟨k, hk⟩ := hburn' (hiso u)
    refine ⟨k, ?_⟩
    have he : G.edist (hiso.symm ⟨(cactusBurnApproxList adj)[k.val], hlt k⟩) u =
        G'.edist ⟨(cactusBurnApproxList adj)[k.val], hlt k⟩ (hiso u) := by
      simpa using hiso.symm.edist_eq _ (hiso u)
    rwa [he]
  rw [hbn_eq] at hlen'
  have hb : 1 ≤ G.burningNumber := G.burningNumber_pos
  have hint : (cactusBurnApproxList adj).length ≤ (11 * G.burningNumber) / 4 := by omega
  have hreal : ((cactusBurnApproxList adj).length : ℝ) ≤ (2.75 : ℝ) * (G.burningNumber : ℝ) := by
    have hcast : ((cactusBurnApproxList adj).length : ℝ) ≤ (2 * G.burningNumber : ℕ) := by
      exact_mod_cast (show (cactusBurnApproxList adj).length ≤ 2 * G.burningNumber by omega)
    have hbR : (0 : ℝ) ≤ (G.burningNumber : ℝ) := Nat.cast_nonneg _
    push_cast at hcast
    linarith
  exact ⟨(cactusBurnApproxList adj).length,
    fun i ↦ hiso.symm ⟨(cactusBurnApproxList adj)[i.val], hlt i⟩,
    hburn, hlen', hint, hreal⟩

end Theorem1

end Papers.arxiv_2307_08505
