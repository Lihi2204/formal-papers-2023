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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2307_08505.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Paths

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Cactus Graph Block–Cut Structure (`arXiv:2307.08505`)

Structural properties of finite connected cactus graphs used throughout Section 3 of
`arXiv:2307.08505`: walk separation and distance additivity, `cycleGraph` exact distances and
ball cardinality bounds, the block characterization (`IsCactus.isCycleBlock` and
`IsCactus.isBlock_of_isCycle`), unique closest entry vertices to blocks, and leaf-block
existence in finite families of blocks.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

/-! ### Separation, distance additivity, and Lemma 1 -/

section SeparationAndLemma1

variable {V : Type*}

/-- `Separates G v a b` holds when every walk in `G` from `a` to `b` passes through `v`. -/
def Separates (G : SimpleGraph V) (v a b : V) : Prop :=
  ∀ p : G.Walk a b, v ∈ p.support

theorem separates_iff {G : SimpleGraph V} {v a b : V} :
    Separates G v a b ↔ ∀ p : G.Walk a b, v ∈ p.support :=
  Iff.rfl

theorem Separates.mem_support {G : SimpleGraph V} {v a b : V} (h : Separates G v a b)
    (p : G.Walk a b) : v ∈ p.support :=
  h p

theorem Separates.symm {G : SimpleGraph V} {v a b : V} (h : Separates G v a b) :
    Separates G v b a := by
  intro p
  have hv := h p.reverse
  simpa only [Walk.support_reverse, List.mem_reverse] using hv

theorem separates_self_left (G : SimpleGraph V) (a b : V) : Separates G a a b :=
  fun p ↦ p.start_mem_support

theorem separates_self_right (G : SimpleGraph V) (a b : V) : Separates G b a b :=
  fun p ↦ p.end_mem_support

/-- If `v` separates `a` from `b` in a connected graph `G`, then distances add through `v`. -/
theorem dist_eq_add_of_separates {G : SimpleGraph V} (hG : G.Connected) {v a b : V}
    (hsep : Separates G v a b) : G.dist a b = G.dist a v + G.dist v b := by
  classical
  apply le_antisymm
  · exact hG.dist_triangle
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    have hv : v ∈ p.support := hsep p
    have h1 : G.dist a v ≤ (p.takeUntil v hv).length := G.dist_le _
    have h2 : G.dist v b ≤ (p.dropUntil v hv).length := G.dist_le _
    have hlen : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
      have := congrArg Walk.length (Walk.take_spec p hv)
      simpa only [Walk.length_append] using this
    omega

/-- If `v` separates `f` from `r`, then every vertex `u` is either separated from `r` by `v`
(on the `f`-side) or separated from `f` by `v` (on the `r`-side or another branch). -/
theorem separates_or_same_side {G : SimpleGraph V} {v f r : V}
    (hsep : Separates G v f r) (u : V) :
    Separates G v u r ∨ Separates G v f u := by
  by_contra h
  push Not at h
  obtain ⟨⟨q, hq⟩, ⟨p, hp⟩⟩ : (∃ q : G.Walk u r, v ∉ q.support) ∧
      (∃ p : G.Walk f u, v ∉ p.support) := by
    simpa only [Separates, not_forall] using h
  have hv := hsep (p.append q)
  rw [Walk.mem_support_append_iff] at hv
  exact hv.elim hp hq


end SeparationAndLemma1

/-! ### Cycle graph metric and cactus block characterization -/

section CactusBlocks

variable {V : Type*}

private lemma walk_edges_getElem {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (k : ℕ)
    (hk : k < p.edges.length) :
    p.edges[k] = s(p.getVert k, p.getVert (k + 1)) := by
  have hlen : k < p.length := by simpa [Walk.length_edges] using hk
  simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
    Walk.getVert_eq_support_getElem p (by omega : k ≤ p.length),
    Walk.getVert_eq_support_getElem p (by omega : k + 1 ≤ p.length)]

private lemma walk_getVert_takeUntil {G : SimpleGraph V} [DecidableEq V] {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) {i : ℕ} (hi : i ≤ (p.takeUntil w hw).length) :
    (p.takeUntil w hw).getVert i = p.getVert i := by
  have h := Walk.getVert_append' (p.takeUntil w hw) (p.dropUntil w hw) i
  rw [p.take_spec hw, ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot] at h
  exact h.symm

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · have heq : n - b.val + a.val = n + (a.val - b.val) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have heq : n - b.val + a.val = n + a.val - b.val := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_val {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a.val + b.val = n + (a.val + b.val - n) := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma connected_cycleGraph_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact connected_cycleGraph_add_one

private lemma dist_cycleGraph_step_fwd {n : ℕ} (hn : 3 ≤ n) (a : Fin n) (k : ℕ) :
    (cycleGraph n).dist a (a + ⟨k % n, Nat.mod_lt k (by omega)⟩) ≤ k := by
  have hconn := connected_cycleGraph_of_ge_three hn
  induction k with
  | zero =>
    have h0 : a + ⟨0 % n, Nat.mod_lt 0 (by omega)⟩ = a := by
      have ha := a.isLt
      ext; rw [fin_add_val]; simp only [Nat.zero_mod, add_zero, ha, ↓reduceIte]
    rw [h0, SimpleGraph.dist_self]
  | succ k ih =>
    have hadj : (cycleGraph n).Adj (a + ⟨k % n, Nat.mod_lt k (by omega)⟩)
        (a + ⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩) := by
      rw [cycleGraph_adj']
      right
      have ha := a.isLt
      have hlt1 : k % n < n := Nat.mod_lt k (by omega)
      have hlt2 : (k + 1) % n < n := Nat.mod_lt (k + 1) (by omega)
      have hstep : (k + 1) % n = if k % n + 1 = n then 0 else k % n + 1 := by
        have hm : (k + 1) % n = (k % n + 1) % n := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
        split_ifs with h
        · rw [hm, h, Nat.mod_self]
        · rw [hm, Nat.mod_eq_of_lt (by omega)]
      rw [fin_sub_val, fin_add_val, fin_add_val]
      simp only [hstep]
      split_ifs <;> omega
    have htri := hconn.dist_triangle (u := a)
      (v := a + ⟨k % n, Nat.mod_lt k (by omega)⟩)
      (w := a + ⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩)
    have h1 : (cycleGraph n).dist (a + ⟨k % n, Nat.mod_lt k (by omega)⟩)
        (a + ⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩) ≤ 1 :=
      SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega

/-- On `cycleGraph n` (`n ≥ 3`), the exact distance between `u` and `v` equals
`min (u - v).val (v - u).val`. -/
theorem dist_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = min (u - v).val (v - u).val := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [SimpleGraph.dist_comm]
      have h := dist_cycleGraph_step_fwd hn v (u - v).val
      have heq : v + ⟨(u - v).val % n, Nat.mod_lt _ (by omega)⟩ = u := by
        have hu := u.isLt; have hv := v.isLt
        ext
        rw [fin_add_val]
        simp only [Nat.mod_eq_of_lt (u - v).isLt]
        rw [fin_sub_val]
        split_ifs <;> omega
      rwa [heq] at h
    · have h := dist_cycleGraph_step_fwd hn u (v - u).val
      have heq : u + ⟨(v - u).val % n, Nat.mod_lt _ (by omega)⟩ = v := by
        have hu := u.isLt; have hv := v.isLt
        ext
        rw [fin_add_val]
        simp only [Nat.mod_eq_of_lt (v - u).isLt]
        rw [fin_sub_val]
        split_ifs <;> omega
      rwa [heq] at h
  · have hlower : ∀ {a c : Fin n} (p : (cycleGraph n).Walk a c),
        min (a - c).val (c - a).val ≤ p.length := by
      intro a c p
      induction p with
      | nil =>
        rename_i a
        have ha : (a - a).val = 0 := by rw [fin_sub_val]; simp
        simp [ha]
      | cons hadj rest ih =>
        rename_i a b c
        rw [Walk.length_cons]
        have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
        rw [cycleGraph_adj'] at hadj
        rw [fin_sub_val, fin_sub_val] at hadj ih ⊢
        split_ifs at hadj ih ⊢ <;> omega
    have hconn := connected_cycleGraph_of_ge_three hn
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]
    exact hlower p

/-- On `cycleGraph n` (`n ≥ 3`), the distance between any two vertices is at most `n / 2`. -/
theorem dist_cycleGraph_le_half {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    2 * (cycleGraph n).dist u v ≤ n := by
  rw [dist_cycleGraph_eq hn u v]
  have hu := u.isLt; have hv := v.isLt
  rw [fin_sub_val, fin_sub_val]
  split_ifs <;> omega

/-- On `cycleGraph n` (`n ≥ 3`), every closed ball of radius `r` has cardinality at most
`2 * r + 1`. -/
theorem card_closedBall_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) (q : Fin n) (r : ℕ) :
    (Finset.univ.filter fun u : Fin n ↦ (cycleGraph n).dist q u ≤ r).card ≤ 2 * r + 1 := by
  let fwd : Fin (r + 1) → Fin n := fun i ↦ q + ⟨i.val % n, Nat.mod_lt _ (by omega)⟩
  let bwd : Fin r → Fin n := fun i ↦ q - ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hsub : (Finset.univ.filter fun u : Fin n ↦ (cycleGraph n).dist q u ≤ r) ⊆
      (Finset.univ.image fwd) ∪ (Finset.univ.image bwd) := by
    intro u hu
    have hq := q.isLt; have hu' := u.isLt
    have hdu : min (q - u).val (u - q).val ≤ r := by
      rw [← dist_cycleGraph_eq hn]
      exact (Finset.mem_filter.mp hu).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases le_total (u - q).val (q - u).val with h | h
    · have hle : (u - q).val ≤ r := by omega
      left
      refine ⟨⟨(u - q).val, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      simp only [fwd]
      rw [fin_add_val]
      simp only [Nat.mod_eq_of_lt (u - q).isLt]
      rw [fin_sub_val]
      split_ifs <;> omega
    · have hle : (q - u).val ≤ r := by omega
      by_cases hqu : (q - u).val = 0
      · left
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [fwd]
        rw [fin_add_val]
        simp only [Nat.zero_mod, add_zero, hq, ↓reduceIte]
        rw [fin_sub_val] at hqu
        split_ifs at hqu <;> omega
      · right
        refine ⟨⟨(q - u).val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [bwd]
        rw [fin_sub_val]
        have h1 : ((q - u).val - 1 + 1) % n = (q - u).val := by
          have : (q - u).val - 1 + 1 = (q - u).val := by omega
          rw [this, Nat.mod_eq_of_lt (q - u).isLt]
        simp only [h1]
        rw [fin_sub_val]
        split_ifs <;> omega
  calc
    (Finset.univ.filter fun u : Fin n ↦ (cycleGraph n).dist q u ≤ r).card
      ≤ ((Finset.univ.image fwd) ∪ (Finset.univ.image bwd)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image fwd).card + (Finset.univ.image bwd).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin (r + 1))).card + (Finset.univ : Finset (Fin r)).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * r + 1 := by simp; omega

/-- Every path in `G` between two vertices of a block `B` stays inside `B`. -/
theorem mem_of_isPath_mem_support_of_isBlock {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : G.Walk u v}
    (hp : p.IsPath) {w : V} (hw : w ∈ p.support) : w ∈ B := by
  classical
  have hconn : (G.induce (B ∪ {z | z ∈ p.support})).Connected :=
    induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
      ⟨u, hu, p.start_mem_support⟩
  have hcut : ∀ x, ¬(G.induce (B ∪ {z | z ∈ p.support})).IsCutVertex x :=
    hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hu hv
  have hEq : B = B ∪ {z | z ∈ p.support} := hB.eq_of_subset hconn hcut Set.subset_union_left
  rw [hEq]
  exact Or.inr hw

/-- Every block `B` of any graph `G` is an isometric subgraph: distances inside `G.induce B` agree
with distances in `G`. -/
theorem dist_induce_eq_of_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    (u v : B) : (G.induce B).dist u v = G.dist u.1 v.1 := by
  apply le_antisymm
  · have hreach : G.Reachable u.1 v.1 :=
      (hB.connected.preconnected u v).map (Embedding.induce B).toHom
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp
    let pB : (G.induce B).Walk u v :=
      p.induce B fun w hw ↦ mem_of_isPath_mem_support_of_isBlock hB u.2 v.2 hp_path hw
    have hlen : pB.length = p.length := Walk.length_induce _
    rw [← hp, ← hlen]
    exact SimpleGraph.dist_le pB
  · obtain ⟨p, hp⟩ := hB.connected.exists_walk_length_eq_dist u v
    rw [← hp]
    exact (SimpleGraph.dist_le (p.map (Embedding.induce B).toHom)).trans_eq (Walk.length_map _ _)

/-- **Block characterization of finite cactus graphs**:
In a finite cactus graph `G`, every block `B` with `3 ≤ B.ncard` induces a graph isomorphic to
`cycleGraph B.ncard`. -/
theorem IsCactus.isCycleBlock [Finite V] {G : SimpleGraph V} (hG : IsCactus G)
    {B : Set V} (hB : G.IsBlock B) (hcard : 3 ≤ B.ncard) :
    Nonempty (cycleGraph B.ncard ≃g G.induce B) := by
  classical
  have hcard_en : (3 : ℕ∞) ≤ B.encard := by
    rw [← (Set.toFinite B).cast_ncard_eq]
    exact Nat.cast_le.mpr hcard
  have h2conn : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two hcard_en
  have hB_nontriv : B.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hB_nontriv
  obtain ⟨w₀, hw₀, hadj₀⟩ := hB.exists_adj_of_mem_of_ne hu₀ hv₀ huv₀
  let e₀ : Sym2 B := s(⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩)
  have he₀ : e₀ ∈ (G.induce B).edgeSet := hadj₀
  obtain ⟨c₀, hc₀, he₀c₀⟩ := h2conn.exists_isCycle_mem_edges ⟨u₀, hu₀⟩ he₀
  -- Every edge of `G.induce B` belongs to `c₀.edges` by `IsCactus` + `CommonCycle`.
  have hall_edges : ∀ f ∈ (G.induce B).edgeSet, f ∈ c₀.edges := by
    intro f hf
    obtain ⟨c₁, hc₁, he₀c₁, hfc₁⟩ :=
      h2conn.exists_isCycle_mem_edges_mem_edges (v := ⟨u₀, hu₀⟩) he₀ hf (by simp [e₀])
    let emb : G.induce B ↪g G := Embedding.induce B
    let c₀G := c₀.map emb.toHom
    let c₁G := c₁.map emb.toHom
    have hc₀G : c₀G.IsCycle := hc₀.map emb.injective
    have hc₁G : c₁G.IsCycle := hc₁.map emb.injective
    have heq_edges : {e : Sym2 V | e ∈ c₀G.edges} = {e : Sym2 V | e ∈ c₁G.edges} := by
      by_contra hne
      have hsub := hG.inter_support_subsingleton c₀G c₁G hc₀G hc₁G hne
      have hu₀_mem : u₀ ∈ ({x | x ∈ c₀G.support} ∩ {x | x ∈ c₁G.support}) := by
        have h1 : (⟨u₀, hu₀⟩ : B) ∈ c₀.support := c₀.fst_mem_support_of_mem_edges he₀c₀
        have h2 : (⟨u₀, hu₀⟩ : B) ∈ c₁.support := c₁.fst_mem_support_of_mem_edges he₀c₁
        refine ⟨?_, ?_⟩
        · change u₀ ∈ (c₀.map emb.toHom).support
          rw [Walk.support_map]
          exact List.mem_map_of_mem (f := emb.toHom) h1
        · change u₀ ∈ (c₁.map emb.toHom).support
          rw [Walk.support_map]
          exact List.mem_map_of_mem (f := emb.toHom) h2
      have hw₀_mem : w₀ ∈ ({x | x ∈ c₀G.support} ∩ {x | x ∈ c₁G.support}) := by
        have h1 : (⟨w₀, hw₀⟩ : B) ∈ c₀.support := c₀.snd_mem_support_of_mem_edges he₀c₀
        have h2 : (⟨w₀, hw₀⟩ : B) ∈ c₁.support := c₁.snd_mem_support_of_mem_edges he₀c₁
        refine ⟨?_, ?_⟩
        · change w₀ ∈ (c₀.map emb.toHom).support
          rw [Walk.support_map]
          exact List.mem_map_of_mem (f := emb.toHom) h1
        · change w₀ ∈ (c₁.map emb.toHom).support
          rw [Walk.support_map]
          exact List.mem_map_of_mem (f := emb.toHom) h2
      exact hadj₀.ne (hsub hu₀_mem hw₀_mem)
    have hfG : f.map emb ∈ c₁G.edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem hfc₁
    have hfG0 : f.map emb ∈ c₀G.edges := by
      have := Set.ext_iff.mp heq_edges (f.map emb)
      exact this.mpr hfG
    rw [Walk.edges_map, List.mem_map] at hfG0
    obtain ⟨f', hf'0, hff'⟩ := hfG0
    have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
    exact hinj hff' ▸ hf'0
  -- Hence every vertex of `B` appears in `c₀.support`.
  have hall_verts : ∀ x : B, x ∈ c₀.support := by
    intro x
    by_cases hx : x = ⟨u₀, hu₀⟩
    · exact hx ▸ c₀.start_mem_support
    · obtain ⟨y, hyB, hxy⟩ := hB.exists_adj_of_mem_of_ne x.2 hu₀ (fun h ↦ hx (Subtype.ext h))
      have he : s(x, ⟨y, hyB⟩) ∈ c₀.edges := hall_edges _ hxy
      exact c₀.fst_mem_support_of_mem_edges he
  -- Build the bijection `Fin c₀.length ≃ B` via `i ↦ c₀.getVert i.val`.
  let φ : Fin c₀.length → B := fun i ↦ c₀.getVert i.val
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hnodup : c₀.support.tail.Nodup := hc₀.support_nodup
    have hlen_tail : c₀.support.tail.length = c₀.length := by
      simp [Walk.length_support]
    -- Map `0 ↦ c₀.length - 1` and `k+1 ↦ k` in `c₀.support.tail`.
    let idx : Fin c₀.length → Fin c₀.support.tail.length := fun k ↦
      if hk : k.val = 0 then ⟨c₀.length - 1, by omega⟩
      else ⟨k.val - 1, by omega⟩
    have hget_idx : ∀ k : Fin c₀.length, c₀.support.tail[(idx k).val] = φ k := by
      intro k
      have hlen3 : 3 ≤ c₀.length := hc₀.three_le_length
      by_cases hk : k.val = 0
      · simp only [idx, hk, ↓reduceDIte, φ]
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c₀ (by omega)]
        have h1 : c₀.length - 1 + 1 = c₀.length := by omega
        rw [h1, Walk.getVert_length, Walk.getVert_zero]
      · simp only [idx, hk, ↓reduceDIte, φ]
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c₀ (by omega)]
        have h1 : k.val - 1 + 1 = k.val := by omega
        rw [h1]
    have hidx_eq : idx i = idx j :=
      (List.nodup_iff_injective_getElem.mp hnodup)
        (show c₀.support.tail[(idx i).val] = c₀.support.tail[(idx j).val] by
          rw [hget_idx i, hget_idx j, hij])
    have hval := congrArg Fin.val hidx_eq
    have hlen3 : 3 ≤ c₀.length := hc₀.three_le_length
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [idx, hi, hj, ↓reduceDIte] at hval; omega
    · simp only [idx, hi, hj, ↓reduceDIte] at hval; omega
    · simp only [idx, hi, hj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
  have hφ_surj : Function.Surjective φ := by
    intro x
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (hall_verts x)
    have hlen_sup : c₀.support.length = c₀.length + 1 := c₀.length_support
    have hkle : k ≤ c₀.length := by omega
    have hgv : c₀.getVert k = x := by
      rw [Walk.getVert_eq_support_getElem c₀ hkle]; exact hk_eq
    by_cases hk : k = c₀.length
    · refine ⟨⟨0, by have := hc₀.three_le_length; omega⟩, ?_⟩
      rw [hk, Walk.getVert_length] at hgv
      simpa [φ, Walk.getVert_zero] using hgv
    · exact ⟨⟨k, by omega⟩, hgv⟩
  let e : Fin c₀.length ≃ B := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hlen_eq : c₀.length = B.ncard := by
    have h1 := Nat.card_congr e
    rw [Nat.card_fin] at h1
    simpa [Set.ncard_def] using h1
  -- Show `e` is a graph isomorphism `cycleGraph c₀.length ≃g G.induce B`.
  have hlen3 : 3 ≤ c₀.length := hc₀.three_le_length
  have hmap_adj : ∀ i j : Fin c₀.length,
      (G.induce B).Adj (e i) (e j) ↔ (cycleGraph c₀.length).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have he_mem : s(e i, e j) ∈ c₀.edges := hall_edges _ hadj
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_mem
      have hlen_e : c₀.edges.length = c₀.length := c₀.length_edges
      rw [walk_edges_getElem c₀ k hk_lt] at hk_eq
      have hkn : k < c₀.length := by omega
      let ik : Fin c₀.length := ⟨k, hkn⟩
      let ik1 : Fin c₀.length := ⟨(k + 1) % c₀.length, Nat.mod_lt _ (by omega)⟩
      have he_ik : e ik = c₀.getVert k := rfl
      have he_ik1 : e ik1 = c₀.getVert (k + 1) := by
        by_cases hk1 : k + 1 = c₀.length
        · have hmod : (k + 1) % c₀.length = 0 := by rw [hk1, Nat.mod_self]
          change c₀.getVert ((k + 1) % c₀.length) = c₀.getVert (k + 1)
          rw [hmod, hk1, Walk.getVert_zero, Walk.getVert_length]
        · have hmod : (k + 1) % c₀.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          change c₀.getVert ((k + 1) % c₀.length) = c₀.getVert (k + 1)
          rw [hmod]
      rw [← he_ik, ← he_ik1] at hk_eq
      rw [Sym2.eq_iff] at hk_eq
      have hpair : (ik = i ∧ ik1 = j) ∨ (ik = j ∧ ik1 = i) := by
        rcases hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e.injective h1, e.injective h2⟩
        · exact Or.inr ⟨e.injective h1, e.injective h2⟩
      rw [cycleGraph_adj']
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        rw [fin_sub_val]
        simp only [ik, ik1]
        by_cases hk1 : k + 1 = c₀.length
        · have hmod : (k + 1) % c₀.length = 0 := by rw [hk1, Nat.mod_self]
          rw [hmod]; split_ifs <;> omega
        · have hmod : (k + 1) % c₀.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; split_ifs <;> omega
      · left
        rw [fin_sub_val]
        simp only [ik, ik1]
        by_cases hk1 : k + 1 = c₀.length
        · have hmod : (k + 1) % c₀.length = 0 := by rw [hk1, Nat.mod_self]
          rw [hmod]; split_ifs <;> omega
        · have hmod : (k + 1) % c₀.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; split_ifs <;> omega
    · intro hadj
      rw [cycleGraph_adj'] at hadj
      have hstep : ∀ a b : Fin c₀.length, (b - a).val = 1 → (G.induce B).Adj (e a) (e b) := by
        intro a b hab
        have ha := a.isLt; have hb := b.isLt
        have hstep_adj := c₀.adj_getVert_succ ha
        rw [fin_sub_val] at hab
        have hb_eq : e b = c₀.getVert (a.val + 1) := by
          change c₀.getVert b.val = c₀.getVert (a.val + 1)
          by_cases ha1 : a.val + 1 = c₀.length
          · have hb0 : b.val = 0 := by split_ifs at hab <;> omega
            rw [hb0, ha1, Walk.getVert_zero, Walk.getVert_length]
          · have hba : b.val = a.val + 1 := by split_ifs at hab <;> omega
            rw [hba]
        rw [hb_eq]
        exact hstep_adj
      rcases hadj with h | h
      · exact (hstep j i h).symm
      · exact hstep i j h
  let iso₀ : cycleGraph c₀.length ≃g G.induce B :=
    { toEquiv := e
      map_rel_iff' := @hmap_adj }
  exact ⟨(hlen_eq ▸ iso₀)⟩

/-- In a finite cactus graph `G`, every closed ball of radius `r` intersects any cycle block `B`
(`3 ≤ B.ncard`) in at most `2 * r + 1` vertices (provided `B` is accessed via a closest vertex). -/
theorem IsCactus.card_block_inter_closedBall_le [Finite V] {G : SimpleGraph V}
    (hG : IsCactus G) {B : Set V} (hB : G.IsBlock B) (hcard : 3 ≤ B.ncard)
    {q : V} (hq : q ∈ B) (r : ℕ) :
    {u : V | u ∈ B ∧ G.dist q u ≤ r}.ncard ≤ 2 * r + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨e⟩ := hG.isCycleBlock hB hcard
  let q₀ : Fin B.ncard := e.symm ⟨q, hq⟩
  have hnc : {u : V | u ∈ B ∧ G.dist q u ≤ r}.ncard =
      (Finset.univ.filter fun u : V ↦ u ∈ B ∧ G.dist q u ≤ r).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext u; simp
  rw [hnc]
  have hcard_eq : (Finset.univ.filter fun u : V ↦ u ∈ B ∧ G.dist q u ≤ r).card =
      (Finset.univ.filter fun i : Fin B.ncard ↦ (cycleGraph B.ncard).dist q₀ i ≤ r).card := by
    refine Finset.card_bij (fun u hu ↦ e.symm ⟨u, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
    · intro u hu
      have ⟨huB, hdu⟩ := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (cycleGraph B.ncard).dist q₀ (e.symm ⟨u, huB⟩) =
          (G.induce B).dist ⟨q, hq⟩ ⟨u, huB⟩ := by
        simp [q₀]
      rw [h1, dist_induce_eq_of_isBlock hB]
      exact hdu
    · intro u₁ hu₁ u₂ hu₂ heq
      have h := e.symm.injective heq
      exact congrArg Subtype.val h
    · intro i hi
      have hdi := (Finset.mem_filter.mp hi).2
      refine ⟨(e i).1, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (e i).2, ?_⟩
      rw [← dist_induce_eq_of_isBlock hB ⟨q, hq⟩ (e i)]
      have h1 : (G.induce B).dist ⟨q, hq⟩ (e i) = (cycleGraph B.ncard).dist q₀ i := by
        have hq' : e q₀ = ⟨q, hq⟩ := by simp [q₀]
        rw [← hq']
        exact e.dist_eq q₀ i
      rw [h1]
      exact hdi
  rw [hcard_eq]
  exact card_closedBall_cycleGraph_le hcard q₀ r

/-- On a finite cactus graph `G`, for any two vertices `u, v` in the same cycle block `B`
(`3 ≤ B.ncard`), `2 * G.dist u v ≤ B.ncard`. -/
theorem IsCactus.two_mul_dist_le_ncard_of_block [Finite V] {G : SimpleGraph V}
    (hG : IsCactus G) {B : Set V} (hB : G.IsBlock B) (hcard : 3 ≤ B.ncard)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : 2 * G.dist u v ≤ B.ncard := by
  obtain ⟨e⟩ := hG.isCycleBlock hB hcard
  rw [← dist_induce_eq_of_isBlock hB ⟨u, hu⟩ ⟨v, hv⟩]
  have h1 : (G.induce B).dist ⟨u, hu⟩ ⟨v, hv⟩ =
      (cycleGraph B.ncard).dist (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
    (e.symm.dist_eq ⟨u, hu⟩ ⟨v, hv⟩).symm
  rw [h1]
  exact dist_cycleGraph_le_half hcard _ _

/-- In any connected graph `G`, for any block `B` and any vertex `x`, there is a unique closest
entry vertex `q ∈ B` separating `x` from every vertex of `B`. -/
theorem exists_unique_proj_to_block {G : SimpleGraph V} (hG : G.Connected)
    {B : Set V} (hB : G.IsBlock B) (x : V) :
    ∃ q ∈ B, ∀ u ∈ B, Separates G q x u := by
  classical
  by_cases hxB : x ∈ B
  · exact ⟨x, hxB, fun u _ ↦ separates_self_left G x u⟩
  · obtain ⟨Bx, hBx, hxBx⟩ := G.exists_isBlock_mem x
    have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hG
    let vB : G.BlockVertex := ⟨B, hB⟩
    let vBx : G.BlockVertex := ⟨Bx, hBx⟩
    have hne : (Sum.inl vBx : G.BlockCutVertex) ≠ Sum.inl vB := by
      intro h
      have hEq : Bx = B := congrArg Subtype.val (Sum.inl.inj h)
      exact hxB (hEq ▸ hxBx)
    obtain ⟨p, hp_path⟩ := htree.existsUnique_path (.inl vBx) (.inl vB) |>.exists
    -- Since `blockCutGraph` is bipartite, the penultimate vertex on `p` before `.inl vB` is a cut
    -- vertex `c ∈ B`!
    have hpos : 0 < p.length := by
      have aux : ∀ {a b : G.BlockCutVertex} (w : G.blockCutGraph.Walk a b),
          a ≠ b → 0 < w.length := by
        intro a b w h
        cases w with
        | nil => exact absurd rfl h
        | cons _ _ => simp
      exact aux p hne
    have hadj_last : G.blockCutGraph.Adj (p.getVert (p.length - 1)) (.inl vB) := by
      have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
      have h1 : p.length - 1 + 1 = p.length := by omega
      rw [h1, Walk.getVert_length] at h
      exact h
    cases hpen : p.getVert (p.length - 1) with
    | inl C =>
      rw [hpen] at hadj_last
      exact absurd hadj_last (G.not_blockCutGraph_adj_block_block C vB)
    | inr c =>
      rw [hpen] at hadj_last
      have hcB : (c : V) ∈ B := (G.blockCutGraph_adj_cutVertex_block c vB).mp hadj_last
      refine ⟨c.1, hcB, fun u huB ↦ ?_⟩
      by_cases huc : u = c.1
      · exact huc ▸ separates_self_right G x c.1
      have hxc : x ≠ c.1 := fun h ↦ hxB (h ▸ hcB)
      unfold Separates
      rw [c.forall_mem_support_iff_blockCutGraph vBx vB hxBx huB hxc huc]
      intro q
      have hq_path : q.bypass.IsPath := q.bypass_isPath
      have hpq : q.bypass = p :=
        (htree.existsUnique_path (.inl vBx) (.inl vB)).unique hq_path hp_path
      have hmem : (.inr c : G.BlockCutVertex) ∈ p.support := by
        rw [← hpen]
        exact p.getVert_mem_support (p.length - 1)
      rw [← hpq] at hmem
      exact q.support_bypass_subset_support hmem


/-- Helper: in any tree `T`, the distance between `u` and `v` equals the length of the unique path
between them. -/
theorem isTree_dist_eq_length {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {u v : W} {p : T.Walk u v} (hp : p.IsPath) : T.dist u v = p.length := by
  obtain ⟨q, hq⟩ := hT.1.exists_walk_length_eq_dist u v
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have heq : q = p := (hT.existsUnique_path u v).unique hqp hp
  rw [← hq, heq]


/-- **Leaf-block existence in a finite family of blocks**:
Given `k ≥ 2` distinct blocks in a finite connected graph `G`, there exists a block `B*` in the
family and a cut-vertex `p* ∈ B*` separating every vertex of `B*` from every vertex of every other
block in the family. -/
theorem exists_leaf_block_in_finset {G : SimpleGraph V} (hG : G.Connected)
    (S : Finset G.BlockVertex) (hcard : 2 ≤ S.card) :
    ∃ B ∈ S, ∃ p ∈ (B : Set V),
      ∀ C ∈ S, C ≠ B → ∀ u ∈ (B : Set V), ∀ v ∈ (C : Set V), Separates G p u v := by
  classical
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hG
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let B₀ : G.BlockVertex := hne.choose
  have hB₀ : B₀ ∈ S := hne.choose_spec
  obtain ⟨B, hBS, hBmax⟩ :=
    S.exists_max_image (fun X ↦ G.blockCutGraph.dist (.inl B₀) (.inl X)) hne
  have hBne : B ≠ B₀ := by
    obtain ⟨X, hXS, hXne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) B₀
    intro hEq
    subst hEq
    have hpos : 0 < G.blockCutGraph.dist (.inl B₀) (.inl X) := by
      have h1 : G.blockCutGraph.Reachable (.inl B₀) (.inl X) :=
        htree.1.preconnected _ _
      exact h1.pos_dist_of_ne (fun h ↦ hXne (Sum.inl.inj h).symm)
    have hle := hBmax X hXS
    simp only [SimpleGraph.dist_self] at hle
    omega
  obtain ⟨p0B, hp0B_path⟩ := htree.existsUnique_path (.inl B₀) (.inl B) |>.exists
  have hpos : 0 < p0B.length := by
    have aux : ∀ {a b : G.BlockCutVertex} (w : G.blockCutGraph.Walk a b),
        a ≠ b → 0 < w.length := by
      intro a b w h
      cases w with
      | nil => exact absurd rfl h
      | cons _ _ => simp
    exact aux p0B (fun h ↦ hBne (Sum.inl.inj h).symm)
  have hadj_last : G.blockCutGraph.Adj (p0B.getVert (p0B.length - 1)) (.inl B) := by
    have h := p0B.adj_getVert_succ (i := p0B.length - 1) (by omega)
    have h1 : p0B.length - 1 + 1 = p0B.length := by omega
    rw [h1, Walk.getVert_length] at h
    exact h
  cases hpen : p0B.getVert (p0B.length - 1) with
  | inl D =>
    rw [hpen] at hadj_last
    exact absurd hadj_last (G.not_blockCutGraph_adj_block_block D B)
  | inr c =>
    rw [hpen] at hadj_last
    have hcB : (c : V) ∈ (B : Set V) := (G.blockCutGraph_adj_cutVertex_block c B).mp hadj_last
    refine ⟨B, hBS, c.1, hcB, fun C hCS hCB u huB v hvC ↦ ?_⟩
    by_cases huc : u = c.1
    · exact huc ▸ separates_self_left G c.1 v
    by_cases hvc : v = c.1
    · exact hvc ▸ separates_self_right G u c.1
    unfold Separates
    rw [c.forall_mem_support_iff_blockCutGraph B C huB hvC huc hvc]
    -- Show `.inr c` lies on every walk in `blockCutGraph` from `.inl B` to `.inl C`.
    intro q
    have hq_path : q.bypass.IsPath := q.bypass_isPath
    suffices hmem : (.inr c : G.BlockCutVertex) ∈ q.bypass.support from
      q.support_bypass_subset_support hmem
    by_contra hnot
    -- If `q.bypass` avoids `.inr c`, then `p0B.append q.bypass` is a simple path from `B₀` to `C`,
    -- giving `dist B₀ C = p0B.length + q.bypass.length > p0B.length = dist B₀ B`, contradiction!
    have hdist0B : G.blockCutGraph.dist (.inl B₀) (.inl B) = p0B.length :=
      isTree_dist_eq_length htree hp0B_path
    have hBC_pos : 0 < q.bypass.length := by
      have aux : ∀ {a b : G.BlockCutVertex} (w : G.blockCutGraph.Walk a b),
          a ≠ b → 0 < w.length := by
        intro a b w h
        cases w with
        | nil => exact absurd rfl h
        | cons _ _ => simp
      exact aux q.bypass (fun h ↦ hCB.symm (Sum.inl.inj h))
    -- Since `p0B` and `q.bypass` only meet at `.inl B`? Prove via `IsTree` uniqueness!
    have hdisj : ∀ z ∈ p0B.support, z ∈ q.bypass.support → z = .inl B := by
      intro z hz1 hz2
      by_contra hzB
      -- `p0B.dropUntil z hz1` and `(q.bypass.takeUntil z hz2).reverse` are two paths `z -> .inl B`.
      have h1 : (p0B.dropUntil z hz1).IsPath := hp0B_path.dropUntil hz1
      have h2 : (q.bypass.takeUntil z hz2).reverse.IsPath := (hq_path.takeUntil hz2).reverse
      have heq := (htree.existsUnique_path z (.inl B)).unique h1 h2
      -- Since `z ≠ .inl B`, `p0B.dropUntil z hz1` has length ≥ 1 and ends via `.inr c`.
      have hdrop_pos : 0 < (p0B.dropUntil z hz1).length := by
        cases hd : p0B.dropUntil z hz1 with
        | nil => exact absurd rfl hzB
        | cons _ _ => simp
      have hc_in_drop : (.inr c : G.BlockCutVertex) ∈ (p0B.dropUntil z hz1).support := by
        have hlen_spec := congrArg Walk.length (p0B.take_spec hz1)
        simp only [Walk.length_append] at hlen_spec
        have hget : (p0B.dropUntil z hz1).getVert ((p0B.dropUntil z hz1).length - 1) =
            p0B.getVert (p0B.length - 1) := by
          have := Walk.getVert_append (p := p0B.takeUntil z hz1) (q := p0B.dropUntil z hz1)
            (i := p0B.length - 1)
          rw [p0B.take_spec hz1] at this
          rw [this]
          have hge : ¬ p0B.length - 1 < (p0B.takeUntil z hz1).length := by omega
          simp only [hge, ↓reduceIte]
          congr 1
          omega
        rw [← hpen, ← hget]
        exact Walk.getVert_mem_support _ _
      rw [heq, Walk.support_reverse, List.mem_reverse] at hc_in_drop
      exact hnot (Walk.support_takeUntil_subset_support _ _ hc_in_drop)
    have happ_path : (p0B.append q.bypass).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      rw [List.nodup_append]
      refine ⟨hp0B_path.support_nodup, hq_path.support_nodup.tail, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have ha_q : a ∈ q.bypass.support := List.mem_of_mem_tail hb
      have haB : a = .inl B := hdisj a ha ha_q
      subst haB
      have hhead : q.bypass.support = (.inl B) :: q.bypass.support.tail := by
        cases q.bypass <;> simp
      have hnod := hq_path.support_nodup
      rw [hhead, List.nodup_cons] at hnod
      exact hnod.1 hb
    have hdist0C : G.blockCutGraph.dist (.inl B₀) (.inl C) = (p0B.append q.bypass).length :=
      isTree_dist_eq_length htree happ_path
    have hle := hBmax C hCS
    rw [hdist0C, Walk.length_append, hdist0B] at hle
    omega


/-- Every block `B` of a finite cactus graph `G` with `3 ≤ B.ncard` is spanned by a simple cycle of
length `B.ncard`. -/
theorem IsCactus.exists_cycle_of_isBlock [Finite V] {G : SimpleGraph V} (hG : IsCactus G)
    {B : Set V} (hB : G.IsBlock B) (hcard : 3 ≤ B.ncard) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = B.ncard ∧ ∀ x ∈ B, x ∈ c.support := by
  obtain ⟨iso⟩ := hG.isCycleBlock hB hcard
  obtain ⟨m, hm⟩ : ∃ m, B.ncard = m + 3 := ⟨B.ncard - 3, by omega⟩
  have hiso : Nonempty (cycleGraph (m + 3) ≃g G.induce B) := ⟨hm ▸ iso⟩
  obtain ⟨iso'⟩ := hiso
  let embB : G.induce B ↪g G := Embedding.induce B
  refine ⟨embB.toHom (iso'.toHom 0), ((cycleGraph.cycle m).map iso'.toHom).map embB.toHom,
    (cycleGraph.isCycle_cycle.map iso'.injective).map embB.injective, ?_, ?_⟩
  · rw [Walk.length_map, Walk.length_map, cycleGraph.length_cycle, hm]
  · intro x hx
    have h1 : iso'.symm ⟨x, hx⟩ ∈ (cycleGraph.cycle m).support := cycleGraph.mem_support_cycle _
    have h2 : (⟨x, hx⟩ : B) ∈ ((cycleGraph.cycle m).map iso'.toHom).support := by
      rw [Walk.support_map]
      simpa using List.mem_map_of_mem (f := iso'.toHom) h1
    rw [Walk.support_map]
    exact List.mem_map_of_mem (f := embB.toHom) h2

/-- In a finite cactus graph `G`, every simple cycle `c` has vertex set forming a block `B` of `G`
with `B.ncard = c.length`. -/
theorem IsCactus.isBlock_of_isCycle [Finite V] {G : SimpleGraph V} (hG : IsCactus G)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    G.IsBlock {x | x ∈ c.support} ∧ ({x | x ∈ c.support} : Set V).ncard = c.length := by
  classical
  -- First show `c.support` induces a 2-connected subgraph, hence lies in a block `B`.
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  let S : Set V := {x | x ∈ c.support}
  have hS_conn : (G.induce S).Connected := c.connected_induce_support
  have hS_nocut : ∀ w : S, ¬(G.induce S).IsCutVertex w := by
    intro w
    apply not_isCutVertex_induce_of_exists_walk
    intro x hx a ha b hb hax hbx
    -- Rotate `c` to start at `x`, then `a` and `b` lie on the path `c'.tail` avoiding `x`!
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    have ha' : a ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr ha
    have hb' : b ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hb
    -- Split `c'` at `a` into `takeUntil` and `dropUntil`.
    have hsplit := congrArg Walk.support (c'.take_spec ha')
    rw [Walk.support_append] at hsplit
    have hmem_split : b ∈ (c'.takeUntil a ha').support ∨ b ∈ (c'.dropUntil a ha').support.tail := by
      rw [← hsplit, List.mem_append] at hb'
      exact hb'
    have hnod : c'.support.tail.Nodup := hc'.support_nodup
    have hlen_c' : c'.length = c.length := c.length_rotate x hx
    have hnot_x_mid : ∀ y ∈ (c'.takeUntil a ha').support.tail, y ≠ x := by
      intro y hy hyx
      rcases hyx with rfl
      -- `y` (= `x`) appears at the end of `c'.support.tail`, NOT earlier!
      have hlen_take : (c'.takeUntil a ha').length < c'.length := by
        have h1 := Walk.length_takeUntil_le_length c' ha'
        by_contra hge
        have heq : (c'.takeUntil a ha').length = c'.length := by omega
        have ha_end : a = c'.getVert c'.length := by
          have := walk_getVert_takeUntil c' ha' (i := (c'.takeUntil a ha').length) le_rfl
          rw [Walk.getVert_length, heq] at this
          exact this
        rw [Walk.getVert_length] at ha_end
        exact hax ha_end
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hy
      have hlen_t : (c'.takeUntil a ha').support.tail.length = (c'.takeUntil a ha').length := by
        simp [Walk.length_support]
      have h1 : c'.support.tail[k]'(by simp [Walk.length_support]; omega) = y := by
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
        rw [← walk_getVert_takeUntil c' ha' (i := k + 1) (by omega)]
        rw [Walk.getVert_eq_support_getElem (c'.takeUntil a ha') (by omega)]
        rw [← List.getElem_tail (l := (c'.takeUntil a ha').support)]
        exact hk_eq
      have h2 : c'.support.tail[c'.length - 1]'(by simp [Walk.length_support]; omega) = y := by
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
        have : c'.length - 1 + 1 = c'.length := by omega
        rw [this, Walk.getVert_length]
      have hinj := (List.nodup_iff_injective_getElem.mp hnod)
        (a₁ := ⟨k, by simp [Walk.length_support]; omega⟩)
        (a₂ := ⟨c'.length - 1, by simp [Walk.length_support]; omega⟩)
        (show c'.support.tail[k]'(by simp [Walk.length_support]; omega) =
          c'.support.tail[c'.length - 1]'(by simp [Walk.length_support]; omega) from
          h1.trans h2.symm)
      have : k = c'.length - 1 := congrArg Fin.val hinj
      omega
    rcases hmem_split with hbt | hbd
    · -- `b ∈ (c'.takeUntil a ha').support`, `b ≠ x`: walk backwards from `a` to `b`.
      let q := ((c'.takeUntil a ha').dropUntil b hbt).reverse
      refine ⟨q, fun y hy ↦ ⟨?_, ?_⟩⟩
      · rw [Walk.support_reverse, List.mem_reverse] at hy
        exact (c.mem_support_rotate_iff x hx).mp
          (Walk.support_takeUntil_subset_support _ _ (Walk.support_dropUntil_subset_support _ _ hy))
      · rw [Walk.support_reverse, List.mem_reverse] at hy
        have htail : ∀ z ∈ ((c'.takeUntil a ha').dropUntil b hbt).support,
            z ∈ (c'.takeUntil a ha').support.tail := by
          intro z hz
          have hspec := congrArg Walk.support ((c'.takeUntil a ha').take_spec hbt)
          rw [Walk.support_append] at hspec
          cases h1 : ((c'.takeUntil a ha').takeUntil b hbt).support with
          | nil => exact absurd h1 (Walk.support_ne_nil _)
          | cons hd tl =>
            have hhd : hd = x := by
              have := Walk.head_support ((c'.takeUntil a ha').takeUntil b hbt)
              simp only [h1, List.head_cons] at this
              exact this
            cases tl with
            | nil =>
              have hbx' : b = x := by
                have := Walk.end_mem_support ((c'.takeUntil a ha').takeUntil b hbt)
                rw [h1, hhd] at this
                exact List.mem_singleton.mp this
              exact absurd hbx' hbx
            | cons hd2 tl2 =>
              rw [← hspec, h1]
              simp only [List.cons_append, List.tail_cons]
              have hcons : ((c'.takeUntil a ha').dropUntil b hbt).support =
                  b :: ((c'.takeUntil a ha').dropUntil b hbt).support.tail := by
                cases (c'.takeUntil a ha').dropUntil b hbt <;> simp
              rw [hcons, List.mem_cons] at hz
              rw [← List.cons_append, List.mem_append]
              rcases hz with hzb | hzt
              · left
                rw [hzb]
                have hb_end := Walk.end_mem_support ((c'.takeUntil a ha').takeUntil b hbt)
                rw [h1, List.mem_cons] at hb_end
                exact hb_end.resolve_left (hhd ▸ hbx)
              · exact Or.inr hzt
        exact hnot_x_mid y (htail y hy)
    · -- `b ∈ (c'.dropUntil a ha').support.tail`: walk from `a` to `b` along `dropUntil`!
      have hbd' : b ∈ (c'.dropUntil a ha').support := List.mem_of_mem_tail hbd
      let q := (c'.dropUntil a ha').takeUntil b hbd'
      refine ⟨q, fun y hy ↦ ⟨?_, ?_⟩⟩
      · exact (c.mem_support_rotate_iff x hx).mp
          (Walk.support_dropUntil_subset_support _ _ (Walk.support_takeUntil_subset_support _ _ hy))
      · intro hyx
        rcases hyx with rfl
        have hlen_q : q.length < (c'.dropUntil a ha').length := by
          have h1 : q.length ≤ (c'.dropUntil a ha').length :=
            Walk.length_takeUntil_le_length (c'.dropUntil a ha') hbd'
          by_contra hge
          have heq : q.length = (c'.dropUntil a ha').length := by omega
          have hb_end : b = (c'.dropUntil a ha').getVert (c'.dropUntil a ha').length := by
            have := walk_getVert_takeUntil (c'.dropUntil a ha') hbd' (i := q.length) le_rfl
            rw [Walk.getVert_length, heq] at this
            exact this
          rw [Walk.getVert_length] at hb_end
          exact hbx hb_end
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hy
        have hlen_sup : q.support.length = q.length + 1 := q.length_support
        have hq_def : q.length = ((c'.dropUntil a ha').takeUntil b hbd').length := rfl
        have ht_pos : 1 ≤ (c'.takeUntil a ha').length := by
          have aux : ∀ {u1 u2 : V} (w : G.Walk u1 u2), u1 ≠ u2 → 1 ≤ w.length := by
            intro u1 u2 w h
            cases w with
            | nil => exact absurd rfl h
            | cons _ _ => simp
          exact aux (c'.takeUntil a ha') hax.symm
        have hspec_len := congrArg Walk.length (c'.take_spec ha')
        simp only [Walk.length_append] at hspec_len
        have hpos_idx : (c'.takeUntil a ha').length + k - 1 < c'.length := by omega
        have h1 : c'.support.tail[(c'.takeUntil a ha').length + k - 1]'(by
            simp [Walk.length_support]; omega) = y := by
          rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
          have hadd : (c'.takeUntil a ha').length + k - 1 + 1 =
              (c'.takeUntil a ha').length + k := by omega
          rw [hadd]
          have hga := Walk.getVert_append (p := c'.takeUntil a ha') (q := c'.dropUntil a ha')
            (i := (c'.takeUntil a ha').length + k)
          rw [c'.take_spec ha'] at hga
          rw [hga]
          have hnotlt : ¬ (c'.takeUntil a ha').length + k < (c'.takeUntil a ha').length := by omega
          simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [← walk_getVert_takeUntil (c'.dropUntil a ha') hbd' (i := k) (by omega)]
          rw [Walk.getVert_eq_support_getElem q (by omega)]
          exact hk_eq
        have h2 : c'.support.tail[c'.length - 1]'(by simp [Walk.length_support]; omega) = y := by
          rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
          have : c'.length - 1 + 1 = c'.length := by omega
          rw [this, Walk.getVert_length]
        have hinj := (List.nodup_iff_injective_getElem.mp hnod)
          (a₁ := ⟨(c'.takeUntil a ha').length + k - 1, by simp [Walk.length_support]; omega⟩)
          (a₂ := ⟨c'.length - 1, by simp [Walk.length_support]; omega⟩)
          (show c'.support.tail[(c'.takeUntil a ha').length + k - 1]'(by
              simp [Walk.length_support]; omega) =
            c'.support.tail[c'.length - 1]'(by simp [Walk.length_support]; omega) from
            h1.trans h2.symm)
        have : (c'.takeUntil a ha').length + k - 1 = c'.length - 1 := congrArg Fin.val hinj
        omega
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset hS_conn hS_nocut
  -- Show `S.ncard = c.length` and `B = S` via `IsCactus.isCycleBlock`.
  have hS_card : S.ncard = c.length := by
    have hnod : c.support.tail.Nodup := hc.support_nodup
    have hset : S = {x | x ∈ c.support.tail} := by
      ext x
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · intro hx
        cases hs : c.support with
        | nil => exact absurd hs (Walk.support_ne_nil c)
        | cons hd tl =>
          rw [hs, List.mem_cons] at hx
          rcases hx with hxhd | hxt
          · have hhd : hd = u := by
              have := Walk.head_support c
              simp only [hs, List.head_cons] at this
              exact this
            have hlt : c.length - 1 < tl.length := by
              have := c.length_support; rw [hs] at this; simp at this; omega
            have hget : tl[c.length - 1]'hlt = u := by
              have htail_eq : tl = c.support.tail := by rw [hs]; rfl
              simp only [htail_eq, List.getElem_tail]
              rw [← Walk.getVert_eq_support_getElem c (by omega)]
              have : c.length - 1 + 1 = c.length := by omega
              rw [this, Walk.getVert_length]
            rw [hxhd, hhd, ← hget]
            exact List.getElem_mem hlt
          · exact hxt
      · intro hx
        exact List.mem_of_mem_tail hx
    rw [hset]
    have hfin : ({x | x ∈ c.support.tail} : Set V) = (c.support.tail.toFinset : Set V) := by
      ext x; simp
    rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]
    simp [Walk.length_support]
  have hB_card : 3 ≤ B.ncard := by
    have := Set.ncard_le_ncard hSB (Set.toFinite B)
    omega
  obtain ⟨vB, cB, hcB, -, hmemB⟩ := hG.exists_cycle_of_isBlock hB hB_card
  have hEq : S = B := by
    by_contra hne
    obtain ⟨w, hwB, hwS⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hSB, hne⟩)
    have hw_cB : w ∈ cB.support := hmemB w hwB
    have hne_edges : {e : Sym2 V | e ∈ c.edges} ≠ {e : Sym2 V | e ∈ cB.edges} := by
      intro heq
      let cBr := cB.rotate w hw_cB
      have hcBr : cBr.IsCycle := hcB.rotate hw_cB
      have hlenBr : 3 ≤ cBr.length := hcBr.three_le_length
      have hlt0 : 0 < cBr.edges.length := by simp [Walk.length_edges]; omega
      have he0 : cBr.edges[0]'hlt0 ∈ cB.edges :=
        (cB.rotate_edges w hw_cB).mem_iff.mp (List.getElem_mem hlt0)
      have he0c : cBr.edges[0]'hlt0 ∈ c.edges := (Set.ext_iff.mp heq _).mpr he0
      rw [walk_edges_getElem cBr 0 hlt0, Walk.getVert_zero] at he0c
      exact hwS (c.fst_mem_support_of_mem_edges he0c)
    have hsub := hG.inter_support_subsingleton c cB hc hcB hne_edges
    have hu_in : u ∈ ({x | x ∈ c.support} ∩ {x | x ∈ cB.support}) :=
      ⟨c.start_mem_support, hmemB u (hSB c.start_mem_support)⟩
    have hv_in : c.getVert 1 ∈ ({x | x ∈ c.support} ∩ {x | x ∈ cB.support}) :=
      ⟨c.getVert_mem_support 1, hmemB _ (hSB (c.getVert_mem_support 1))⟩
    have hadj01 : G.Adj u (c.getVert 1) := by
      have := c.adj_getVert_succ (i := 0) (by omega)
      simpa [Walk.getVert_zero] using this
    exact hadj01.ne (hsub hu_in hv_in)
  change G.IsBlock S ∧ S.ncard = c.length
  exact ⟨hEq ▸ hB, hS_card⟩

end CactusBlocks


end Papers.arxiv_2307_08505
