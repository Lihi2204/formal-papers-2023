module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Section 4 Combinatorics: Observation 11, Lemma 12, and Lemma 13

This module proves the structural forest-decomposition lemmas for **Algorithm 1 (`alg:fpt-fvn`)**
and **Theorem 9 (`thm:fpt-fvn`)** of `arXiv:2308.00501`:

## Main results

* `Papers.«arxiv-2308.00501».obs_q_center`: **Observation 11 (`\label{obs:q-center}`)** — if
  $j > |D| + 1$ for a feedback vertex set $D$, then the smaller side $S$ of every $K_{i,j}$
  contains at most one vertex of $F = G - D$.
* `Papers.«arxiv-2308.00501».lem_large_r`: **Lemma 12 (`\label{lem:large-r}`)** — if
  $|R| > 3k$ where $R = \{v \in V(F) \mid |N_F[v] \cap \bigcup_{S \in \mathcal{S}_G} S| \ge 3\}$,
  then no BFVD solution of size $\le k$ is contained in $V(F)$.
* `Papers.«arxiv-2308.00501».lem_large_q`: **Lemma 13 (`\label{lem:large-q}`)** — if
  $|V(F) \cap \bigcup_{S \in \mathcal{S}_G} S| > 2k$, then no BFVD solution of size $\le k$ is
  contained in $V(F) \setminus R$.
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

/-! ### Observation 11 (`obs:q-center`) -/

/-- **Observation 11 (`\label{obs:q-center}`)**: if `D` is a feedback vertex set of `G` and
`j > D.card + 1`, then the smaller side `S` of every `K_{i, j}` biclique `(S, T)` contains at most
one vertex of `V(F) = V(G) \ D`. -/
theorem obs_q_center {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {D : Finset V} (hD : G.IsFeedbackVertexSet (D : Set V))
    {i j : ℕ} (hj : D.card + 1 < j) {S T : Finset V} (hST : IsBiclique G i j S T) :
    (S.filter (fun v => v ∉ D)).card ≤ 1 := by
  classical
  obtain ⟨hdisj, _, hTcard, hadj⟩ := isBiclique_iff.mp hST
  by_contra hgt
  have hS2 : 1 < (S.filter (fun v => v ∉ D)).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hS2
  obtain ⟨huS, huNotD⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvS, hvNotD⟩ := Finset.mem_filter.mp hv
  have hT2 : 1 < (T.filter (fun w => w ∉ D)).card := by
    have hpart : (T.filter (fun w => w ∈ D)).card + (T.filter (fun w => w ∉ D)).card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (p := fun w => w ∈ D)
    have hTD : (T.filter (fun w => w ∈ D)).card ≤ D.card :=
      Finset.card_le_card fun w hw => (Finset.mem_filter.mp hw).2
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hT2
  obtain ⟨haT, haNotD⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hbNotD⟩ := Finset.mem_filter.mp hb
  -- Construct the 4-cycle `u - a - v - b - u` inside `G.induce (D : Set V)ᶜ`
  let F := G.induce (D : Set V)ᶜ
  let u' : { w : V // w ∉ D } := ⟨u, huNotD⟩
  let v' : { w : V // w ∉ D } := ⟨v, hvNotD⟩
  let a' : { w : V // w ∉ D } := ⟨a, haNotD⟩
  let b' : { w : V // w ∉ D } := ⟨b, hbNotD⟩
  have hua : F.Adj u' a' := hadj u huS a haT
  have hav : F.Adj a' v' := (hadj v hvS a haT).symm
  have hvb : F.Adj v' b' := hadj v hvS b hbT
  have hbu : F.Adj b' u' := (hadj u huS b hbT).symm
  have hne_ua : u' ≠ a' := fun h => by
    have h' : u = a := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hdisj huS (h' ▸ haT)
  have hne_ub : u' ≠ b' := fun h => by
    have h' : u = b := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hdisj huS (h' ▸ hbT)
  have hne_va : v' ≠ a' := fun h => by
    have h' : v = a := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hdisj hvS (h' ▸ haT)
  have hne_vb : v' ≠ b' := fun h => by
    have h' : v = b := congrArg Subtype.val h
    exact Finset.disjoint_left.mp hdisj hvS (h' ▸ hbT)
  have hne_uv : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
  have hne_ab : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  let cyc : F.Walk u' u' :=
    Walk.cons hua (Walk.cons hav (Walk.cons hvb (Walk.cons hbu Walk.nil)))
  have hcyc : cyc.IsCycle := by
    refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
    · simp [cyc, hne_ua, hne_ub, hne_vb, hne_uv, hne_ab,
        hne_ua.symm, hne_ub.symm, hne_va.symm, hne_uv.symm]
    · simp [cyc, hne_vb, hne_ab, hne_ua.symm, hne_ub.symm, hne_va.symm, hne_uv.symm]
  exact (isFeedbackVertexSet_iff.mp hD) cyc hcyc

/-! ### Rooted-forest parent/depth helper for acyclic graphs -/

/-- In an acyclic graph `F`, every vertex `v` in a component rooted at `r` has at most one neighbor
strictly closer to `r` (and no neighbor at the same distance as `v`). -/
private theorem acyclic_adj_dist_cases {W : Type*} (F : SimpleGraph W) (hF : F.IsAcyclic)
    (r u v : W) (hr : F.Reachable r u) (hadj : F.Adj u v) :
    F.dist r v = F.dist r u + 1 ∨ F.dist r u = F.dist r v + 1 := by
  classical
  have hrv : F.Reachable r v := hr.trans hadj.reachable
  obtain ⟨pu0, hpu0_len⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨pv0, hpv0_len⟩ := hrv.exists_walk_length_eq_dist
  let pu : F.Walk r u := pu0.bypass
  let pv : F.Walk r v := pv0.bypass
  have hpu_path : pu.IsPath := pu0.bypass_isPath
  have hpv_path : pv.IsPath := pv0.bypass_isPath
  have hpu_len : pu.length = F.dist r u :=
    le_antisymm ((Walk.length_bypass_le_length pu0).trans_eq hpu0_len) (SimpleGraph.dist_le pu)
  have hpv_len : pv.length = F.dist r v :=
    le_antisymm ((Walk.length_bypass_le_length pv0).trans_eq hpv0_len) (SimpleGraph.dist_le pv)
  by_cases hv_pu : v ∈ pu.support
  · let p_pre := pu.takeUntil v hv_pu
    have hpre_path : p_pre.IsPath := hpu_path.takeUntil hv_pu
    have hpre_eq : p_pre = pv :=
      congrArg Subtype.val ((hF.subsingleton_path r v).elim ⟨p_pre, hpre_path⟩ ⟨pv, hpv_path⟩)
    let p_suf := pu.dropUntil v hv_pu
    have hsuf_path : p_suf.IsPath := hpu_path.dropUntil hv_pu
    have hedge_path : (Walk.cons hadj.symm Walk.nil).IsPath := by
      simp [Walk.isPath_def, hadj.ne']
    have hsuf_eq : p_suf = Walk.cons hadj.symm Walk.nil :=
      congrArg Subtype.val ((hF.subsingleton_path v u).elim ⟨p_suf, hsuf_path⟩ ⟨_, hedge_path⟩)
    have hsplit : pu.length = p_pre.length + p_suf.length := by
      rw [← Walk.length_append, Walk.take_spec pu hv_pu]
    rw [hpre_eq, hsuf_eq] at hsplit
    simp only [Walk.length_cons, Walk.length_nil] at hsplit
    right; omega
  · have hcat_path : (pu.concat hadj).IsPath := hpu_path.concat hv_pu hadj
    have hcat_eq : pu.concat hadj = pv :=
      congrArg Subtype.val ((hF.subsingleton_path r v).elim ⟨_, hcat_path⟩ ⟨pv, hpv_path⟩)
    have hlen : pv.length = pu.length + 1 := by
      rw [← hcat_eq, Walk.length_concat]
    left; omega

/-- In an acyclic graph `F`, if `F.Adj u w₁` and `F.Adj u w₂` with `F.dist r w₁ + 1 = F.dist r u`
and `F.dist r w₂ + 1 = F.dist r u`, then `w₁ = w₂` (unique parent!). -/
private theorem acyclic_parent_unique {W : Type*} (F : SimpleGraph W) (hF : F.IsAcyclic)
    (r u w₁ w₂ : W) (hr : F.Reachable r u)
    (h1 : F.Adj u w₁) (hd1 : F.dist r w₁ + 1 = F.dist r u)
    (h2 : F.Adj u w₂) (hd2 : F.dist r w₂ + 1 = F.dist r u) : w₁ = w₂ := by
  classical
  have hr1 : F.Reachable r w₁ := hr.trans h1.reachable
  have hr2 : F.Reachable r w₂ := hr.trans h2.reachable
  obtain ⟨p10, hp10_len⟩ := hr1.exists_walk_length_eq_dist
  obtain ⟨p20, hp20_len⟩ := hr2.exists_walk_length_eq_dist
  let p1 : F.Walk r w₁ := p10.bypass
  let p2 : F.Walk r w₂ := p20.bypass
  have hp1_path : p1.IsPath := p10.bypass_isPath
  have hp2_path : p2.IsPath := p20.bypass_isPath
  have hp1_len : p1.length = F.dist r w₁ :=
    le_antisymm ((Walk.length_bypass_le_length p10).trans_eq hp10_len) (SimpleGraph.dist_le p1)
  have hp2_len : p2.length = F.dist r w₂ :=
    le_antisymm ((Walk.length_bypass_le_length p20).trans_eq hp20_len) (SimpleGraph.dist_le p2)
  have hu_not1 : u ∉ p1.support := by
    intro hu
    have hle : F.dist r u ≤ (p1.takeUntil u hu).length := SimpleGraph.dist_le _
    have hlt : (p1.takeUntil u hu).length ≤ p1.length := Walk.length_takeUntil_le_length p1 hu
    omega
  have hu_not2 : u ∉ p2.support := by
    intro hu
    have hle : F.dist r u ≤ (p2.takeUntil u hu).length := SimpleGraph.dist_le _
    have hlt : (p2.takeUntil u hu).length ≤ p2.length := Walk.length_takeUntil_le_length p2 hu
    omega
  have hcat1 : (p1.concat h1.symm).IsPath := hp1_path.concat hu_not1 h1.symm
  have hcat2 : (p2.concat h2.symm).IsPath := hp2_path.concat hu_not2 h2.symm
  have heq : p1.concat h1.symm = p2.concat h2.symm :=
    congrArg Subtype.val ((hF.subsingleton_path r u).elim ⟨_, hcat1⟩ ⟨_, hcat2⟩)
  have hrev := congrArg (fun wk : F.Walk r u => wk.reverse.getVert 1) heq
  simpa [Walk.reverse_concat] using hrev

/-! ### Lemma 12 (`lem:large-r`) and Lemma 13 (`lem:large-q`) -/

/-- The set `R` of Algorithm 1: vertices `v ∈ V(F)` whose closed neighborhood in `F = G - D`
contains at least `3` vertices of `smallerSideUnion G i j`. -/
noncomputable def fvnBranchSetR {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (i j : ℕ) :
    Finset { v : V // v ∉ D } := by
  classical
  exact Finset.univ.filter (fun v =>
    3 ≤ (Finset.univ.filter (fun u : { w : V // w ∉ D } =>
      (u = v ∨ G.Adj v.1 u.1) ∧ u.1 ∈ smallerSideUnion G i j)).card)

/-- The set `V(F) ∩ S` of vertices outside `D` that belong to `smallerSideUnion G i j`. -/
noncomputable def fvnSmallerSideF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (i j : ℕ) :
    Finset { v : V // v ∉ D } := by
  classical
  exact Finset.univ.filter (fun v : { w : V // w ∉ D } => v.1 ∈ smallerSideUnion G i j)

/-- **Lemma 12 (`\label{lem:large-r}`)**: if `D` is a feedback vertex set of `G`, `j > |D| + 1`,
and `|R| > 3k`, then no BFVD solution `V'` of `(G, i, j, k)` is disjoint from `D` (i.e. contained
in `V(F)`). -/
theorem lem_large_r {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsFeedbackVertexSet (D : Set V))
    {i j k : ℕ} (hj : D.card + 1 < j)
    (hR : 3 * k < (fvnBranchSetR G D i j).card)
    {V' : Finset V} (hV'disj : Disjoint V' D) :
    ¬ IsBFVDSolution G i j k V' := by
  classical
  intro hsol
  obtain ⟨hVcard, hVfree⟩ := isBFVDSolution_iff.mp hsol
  let F : SimpleGraph { v : V // v ∉ D } := G.induce (D : Set V)ᶜ
  have hF : F.IsAcyclic := isFeedbackVertexSet_iff.mp hD
  -- Root each connected component of `F` arbitrarily
  let root (c : F.ConnectedComponent) : { v : V // v ∉ D } := Classical.choose c.exists_rep
  have hroot_comp : ∀ c, F.connectedComponentMk (root c) = c := fun c =>
    Classical.choose_spec c.exists_rep
  let depth (v : { v : V // v ∉ D }) : ℕ := F.dist (root (F.connectedComponentMk v)) v
  have hreach_root : ∀ v, F.Reachable (root (F.connectedComponentMk v)) v := fun v =>
    ConnectedComponent.exact (hroot_comp _)
  -- Partition `R` into `R₀, R₁, R₂` by `depth v % 3`
  set R := fvnBranchSetR G D i j
  let R0 := R.filter (fun v => depth v % 3 = 0)
  let R1 := R.filter (fun v => depth v % 3 = 1)
  let R2 := R.filter (fun v => depth v % 3 = 2)
  have hR_sum : R.card = R0.card + R1.card + R2.card := by
    have h01 : Disjoint R0 R1 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have h012 : Disjoint (R0 ∪ R1) R2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have := (Finset.mem_filter.mp ha).2; omega
      · have := (Finset.mem_filter.mp hb).2; omega
    have hunion : R = (R0 ∪ R1) ∪ R2 := by
      ext v
      simp only [Finset.mem_union, R0, R1, R2, Finset.mem_filter]
      constructor
      · intro hv
        rcases (by omega : depth v % 3 = 0 ∨ depth v % 3 = 1 ∨ depth v % 3 = 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hv, h⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
        · exact Or.inr ⟨hv, h⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    rw [hunion, Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]
  have hex_delta : ∃ δ : ℕ, δ < 3 ∧ k < (R.filter (fun v => depth v % 3 = δ)).card := by
    by_cases h0 : k < R0.card
    · exact ⟨0, by omega, h0⟩
    · by_cases h1 : k < R1.card
      · exact ⟨1, by omega, h1⟩
      · exact ⟨2, by omega, by change k < R2.card; omega⟩
  obtain ⟨δ, hδ, hRδ_gt⟩ := hex_delta
  set Rδ := R.filter (fun v => depth v % 3 = δ)
  -- For every `v ∈ Rδ`, `v` has a child `q_v` (`F.Adj v q_v`, `depth q_v = depth v + 1`) with
  -- `q_v.1 ∈ smallerSideUnion G i j`
  have hex_child : ∀ v ∈ Rδ, ∃ q : { w : V // w ∉ D },
      F.Adj v q ∧ depth q = depth v + 1 ∧ q.1 ∈ smallerSideUnion G i j := by
    intro v hv
    have hvR : v ∈ R := (Finset.mem_filter.mp hv).1
    have hge3 : 3 ≤ (Finset.univ.filter (fun u : { w : V // w ∉ D } =>
        (u = v ∨ G.Adj v.1 u.1) ∧ u.1 ∈ smallerSideUnion G i j)).card := by
      simpa [R, fvnBranchSetR] using (Finset.mem_filter.mp hvR).2
    set NQ := Finset.univ.filter (fun u : { w : V // w ∉ D } =>
      (u = v ∨ G.Adj v.1 u.1) ∧ u.1 ∈ smallerSideUnion G i j)
    by_contra hno
    push Not at hno
    -- Every `u ∈ NQ` is either `v` itself or the unique parent of `v`, so `NQ.card ≤ 2`!
    have hle2 : NQ.card ≤ 2 := by
      have hpar_le1 : (NQ.filter (fun u => ¬ u = v)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro w1 hw1 w2 hw2
        obtain ⟨hw1_NQ, hw1_ne⟩ := Finset.mem_filter.mp hw1
        obtain ⟨hw2_NQ, hw2_ne⟩ := Finset.mem_filter.mp hw2
        obtain ⟨h1_adj_or, h1_ss⟩ := (Finset.mem_filter.mp hw1_NQ).2
        obtain ⟨h2_adj_or, h2_ss⟩ := (Finset.mem_filter.mp hw2_NQ).2
        have h1_adj : F.Adj v w1 := h1_adj_or.resolve_left hw1_ne
        have h2_adj : F.Adj v w2 := h2_adj_or.resolve_left hw2_ne
        have hcomp1 : F.connectedComponentMk w1 = F.connectedComponentMk v :=
          ConnectedComponent.eq.mpr h1_adj.symm.reachable
        have hcomp2 : F.connectedComponentMk w2 = F.connectedComponentMk v :=
          ConnectedComponent.eq.mpr h2_adj.symm.reachable
        have hc1 := acyclic_adj_dist_cases F hF (root (F.connectedComponentMk v)) v w1
          (hreach_root v) h1_adj
        have hc2 := acyclic_adj_dist_cases F hF (root (F.connectedComponentMk v)) v w2
          (hreach_root v) h2_adj
        have hd1 : F.dist (root (F.connectedComponentMk v)) w1 + 1 =
            F.dist (root (F.connectedComponentMk v)) v := by
          rcases hc1 with h | h
          · exact ((hno w1 h1_adj (by simp only [depth, hcomp1]; exact h)) h1_ss).elim
          · exact h.symm
        have hd2 : F.dist (root (F.connectedComponentMk v)) w2 + 1 =
            F.dist (root (F.connectedComponentMk v)) v := by
          rcases hc2 with h | h
          · exact ((hno w2 h2_adj (by simp only [depth, hcomp2]; exact h)) h2_ss).elim
          · exact h.symm
        exact acyclic_parent_unique F hF (root (F.connectedComponentMk v)) v w1 w2
          (hreach_root v) h1_adj hd1 h2_adj hd2
      have hpart := Finset.card_filter_add_card_filter_not (s := NQ) (p := fun u => u = v)
      have hv_le1 : (NQ.filter (fun u => u = v)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      omega
    omega
  -- For each `v ∈ Rδ`, choose a witness vertex `hit v ∈ V'` belonging to `U_v ∩ V(F)`
  have hex_hit : ∀ v ∈ Rδ, ∃ u : { w : V // w ∉ D }, u.1 ∈ V' ∧
      F.connectedComponentMk u = F.connectedComponentMk v ∧
      ((depth u = depth v ∧ u = v) ∨
       (depth u = depth v + 1 ∧ F.Adj v u) ∨
       (depth u = depth v + 2 ∧ ∃ q : { w : V // w ∉ D },
         F.Adj v q ∧ depth q = depth v + 1 ∧ F.Adj q u)) := by
    intro v hv
    obtain ⟨q, hvq, hq_dep, hq_ss⟩ := hex_child v hv
    obtain ⟨S, T, hST, hqS⟩ := mem_smallerSideUnion_iff.mp hq_ss
    -- Since `V'` is a BFVD solution, `V'` must intersect `S ∪ T`
    have hhit_ST : ∃ w ∈ S ∪ T, w ∈ V' := by
      by_contra hno
      push Not at hno
      have hS_surv : ∀ s ∈ S, s ∉ V' := fun s hs => hno s (Finset.mem_union_left T hs)
      have hT_surv : ∀ t ∈ T, t ∉ V' := fun t ht => hno t (Finset.mem_union_right S ht)
      let S' : Finset { w : V // w ∉ V' } := S.attach.image (fun s => ⟨s.1, hS_surv s.1 s.2⟩)
      let T' : Finset { w : V // w ∉ V' } := T.attach.image (fun t => ⟨t.1, hT_surv t.1 t.2⟩)
      have hinjS : Function.Injective (fun s : { w // w ∈ S } =>
          (⟨s.1, hS_surv s.1 s.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
      have hinjT : Function.Injective (fun t : { w // w ∈ T } =>
          (⟨t.1, hT_surv t.1 t.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
      obtain ⟨hdisjST, hSc, hTc, hadjST⟩ := isBiclique_iff.mp hST
      have hST' : IsBiclique (G.induce (V' : Set V)ᶜ) i j S' T' := by
        rw [isBiclique_iff]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxS hxT
          obtain ⟨⟨s, hs⟩, _, hxs⟩ := Finset.mem_image.mp hxS
          obtain ⟨⟨t, ht⟩, _, hxt⟩ := Finset.mem_image.mp hxT
          have hst : s = t :=
            congrArg (Subtype.val : { w : V // w ∉ V' } → V) (hxs.trans hxt.symm)
          exact Finset.disjoint_left.mp hdisjST hs (hst ▸ ht)
        · rw [Finset.card_image_of_injective _ hinjS, Finset.card_attach, hSc]
        · rw [Finset.card_image_of_injective _ hinjT, Finset.card_attach, hTc]
        · intro x hxS y hyT
          obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxS
          obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hyT
          exact hadjST s hs t ht
      exact (isBicliqueFree_iff.mp hVfree) (hasBiclique_iff.mpr ⟨S', T', hST'⟩)
    obtain ⟨w, hwST, hwV'⟩ := hhit_ST
    have hwNotD : w ∉ D := Finset.disjoint_left.mp hV'disj hwV'
    let u : { x : V // x ∉ D } := ⟨w, hwNotD⟩
    have hcomp_q : F.connectedComponentMk q = F.connectedComponentMk v :=
      ConnectedComponent.eq.mpr hvq.symm.reachable
    rcases Finset.mem_union.mp hwST with hwS | hwT
    · -- `w ∈ S \ D`: by Observation 11, `S \ D = {q.1}`, so `u = q`!
      have hle1 := obs_q_center G hD hj hST
      have huq : u = q := by
        apply Subtype.ext
        exact (Finset.card_le_one.mp hle1) w (Finset.mem_filter.mpr ⟨hwS, hwNotD⟩)
          q.1 (Finset.mem_filter.mpr ⟨hqS, q.2⟩)
      subst huq
      exact ⟨u, hwV', hcomp_q, Or.inr (Or.inl ⟨hq_dep, hvq⟩)⟩
    · -- `w ∈ T \ D`: adjacent to `q` in `F`, so either `u = v` (parent of `q`) or child of `q`!
      have hqu : F.Adj q u := (isBiclique_iff.mp hST).2.2.2 q.1 hqS w hwT
      have hcomp_u : F.connectedComponentMk u = F.connectedComponentMk v :=
        (ConnectedComponent.eq.mpr hqu.symm.reachable).trans hcomp_q
      have hcases := acyclic_adj_dist_cases F hF (root (F.connectedComponentMk v)) q u
        (hcomp_q ▸ hreach_root q) hqu
      have hv_dist : F.dist (root (F.connectedComponentMk v)) v = depth v := rfl
      have hq_dist : F.dist (root (F.connectedComponentMk v)) q = depth v + 1 := by
        simpa [depth, hcomp_q] using hq_dep
      have hu_dist : F.dist (root (F.connectedComponentMk v)) u = depth u := by
        simp [depth, hcomp_u]
      rcases hcases with hchild | hpar
      · refine ⟨u, hwV', hcomp_u, Or.inr (Or.inr ⟨by omega, q, hvq, hq_dep, hqu⟩)⟩
      · -- `u` is a parent of `q`, and `v` is also a parent of `q`, so `u = v`!
        have huv : u = v := acyclic_parent_unique F hF (root (F.connectedComponentMk v)) q u v
          (hcomp_q ▸ hreach_root q) hqu (by omega) hvq.symm (by omega)
        subst huv
        exact ⟨u, hwV', rfl, Or.inl ⟨rfl, rfl⟩⟩
  -- Injectivity of `v ↦ hit v` on `Rδ` gives `Rδ.card ≤ V'.card ≤ k`, contradicting `k < Rδ.card`!
  let hit (v : { w : V // w ∉ D }) : { w : V // w ∉ D } :=
    if hv : v ∈ Rδ then Classical.choose (hex_hit v hv) else v
  have hhit_spec : ∀ v (hv : v ∈ Rδ), (hit v).1 ∈ V' ∧
      F.connectedComponentMk (hit v) = F.connectedComponentMk v ∧
      ((depth (hit v) = depth v ∧ hit v = v) ∨
       (depth (hit v) = depth v + 1 ∧ F.Adj v (hit v)) ∨
       (depth (hit v) = depth v + 2 ∧ ∃ q : { w : V // w ∉ D },
         F.Adj v q ∧ depth q = depth v + 1 ∧ F.Adj q (hit v))) := fun v hv => by
    simp only [hit, hv, ↓reduceDIte]; exact Classical.choose_spec (hex_hit v hv)
  have hhit_inj : Set.InjOn (fun v => (hit v).1) (Rδ : Set { w : V // w ∉ D }) := by
    intro v1 hv1 v2 hv2 heq
    have h1 := hhit_spec v1 hv1
    have h2 := hhit_spec v2 hv2
    have hu_eq : hit v1 = hit v2 := Subtype.ext heq
    set u := hit v1
    have hcomp12 : F.connectedComponentMk v1 = F.connectedComponentMk v2 :=
      h1.2.1.symm.trans (hu_eq ▸ h2.2.1)
    have hr_eq : root (F.connectedComponentMk v1) = root (F.connectedComponentMk v2) :=
      congrArg root hcomp12
    have hmod1 : depth v1 % 3 = δ := (Finset.mem_filter.mp hv1).2
    have hmod2 : depth v2 % 3 = δ := (Finset.mem_filter.mp hv2).2
    rcases h1.2.2 with ⟨hd1, he1⟩ | ⟨hd1, hadj1⟩ | ⟨hd1, q1, hvq1, hqd1, hqu1⟩ <;>
    rcases (hu_eq ▸ h2.2.2) with ⟨hd2, he2⟩ | ⟨hd2, hadj2⟩ | ⟨hd2, q2, hvq2, hqd2, hqu2⟩
    · exact he1.symm.trans he2
    · omega
    · omega
    · omega
    · -- Both have `depth u = depth v + 1`, so `v1` and `v2` are both parents of `u`!
      have hd_eq : depth v1 = depth v2 := by omega
      exact acyclic_parent_unique F hF (root (F.connectedComponentMk u)) u v1 v2
        (hreach_root u) hadj1.symm (by simp only [depth, h1.2.1] at hd1 ⊢; omega)
        hadj2.symm (by simp only [depth, h1.2.1, hcomp12] at hd2 ⊢; omega)
    · omega
    · omega
    · omega
    · -- Both have `depth u = depth v + 2`, so `q1 = parent u = q2` and `v1 = parent q1 = v2`!
      have hcq1 : F.connectedComponentMk q1 = F.connectedComponentMk u :=
        ConnectedComponent.eq.mpr hqu1.reachable
      have hcq2 : F.connectedComponentMk q2 = F.connectedComponentMk u :=
        ConnectedComponent.eq.mpr hqu2.reachable
      have hq12 : q1 = q2 := acyclic_parent_unique F hF (root (F.connectedComponentMk u)) u q1 q2
        (hreach_root u) hqu1.symm (by simp only [depth, hcq1, h1.2.1] at hqd1 hd1 ⊢; omega)
        hqu2.symm (by simp only [depth, hcq2, h1.2.1, hcomp12] at hqd2 hd2 ⊢; omega)
      subst hq12
      exact acyclic_parent_unique F hF (root (F.connectedComponentMk u)) q1 v1 v2
        (hcq1 ▸ hreach_root q1) hvq1.symm (by simp only [depth, hcq1, h1.2.1] at hqd1 ⊢; omega)
        hvq2.symm (by simp only [depth, hcq1, h1.2.1, hcomp12] at hqd2 ⊢; omega)
  have hle_V' : Rδ.card ≤ V'.card := by
    calc Rδ.card = (Rδ.image (fun v => (hit v).1)).card :=
          (Finset.card_image_of_injOn hhit_inj).symm
      _ ≤ V'.card := Finset.card_le_card fun w hw => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          exact (hhit_spec v hv).1
  omega

/-- **Lemma 13 (`\label{lem:large-q}`)**: if `D` is a feedback vertex set of `G`, `j > |D| + 1`,
and `|V(F) ∩ smallerSideUnion G i j| > 2k`, then no BFVD solution `V'` of `(G, i, j, k)` is
disjoint from `D ∪ R` (i.e. contained in `V(F) \ R`). -/
theorem lem_large_q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsFeedbackVertexSet (D : Set V))
    {i j k : ℕ} (hj : D.card + 1 < j)
    (hQ : 2 * k < (fvnSmallerSideF G D i j).card)
    {V' : Finset V} (hV'disjD : Disjoint V' D)
    (hV'disjR : ∀ v ∈ fvnBranchSetR G D i j, v.1 ∉ V') :
    ¬ IsBFVDSolution G i j k V' := by
  classical
  intro hsol
  obtain ⟨hVcard, hVfree⟩ := isBFVDSolution_iff.mp hsol
  set Q : Finset { w : V // w ∉ D } := fvnSmallerSideF G D i j
  let V'f : Finset { w : V // w ∉ D } := Finset.univ.filter (fun v => v.1 ∈ V')
  have hV'f_card : V'f.card ≤ k := by
    have hsub : V'f.image Subtype.val ⊆ V' := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hv).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    exact hle.trans hVcard
  -- Closed neighborhood of `V'f` inside `Q` has size at most `2 * V'f.card ≤ 2k < Q.card`
  let hitQ : Finset { w : V // w ∉ D } :=
    V'f.biUnion (fun v' => Q.filter (fun u => u = v' ∨ G.Adj v'.1 u.1))
  have hhit_lt : hitQ.card < Q.card := by
    have hle : hitQ.card ≤ 2 * V'f.card := by
      calc hitQ.card ≤ ∑ v' ∈ V'f, (Q.filter (fun u => u = v' ∨ G.Adj v'.1 u.1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v' ∈ V'f, 2 := by
            refine Finset.sum_le_sum fun v' hv' => ?_
            have hv'V' : v'.1 ∈ V' := (Finset.mem_filter.mp hv').2
            have hv'NotR : v' ∉ fvnBranchSetR G D i j := fun hR => hV'disjR v' hR hv'V'
            simp only [fvnBranchSetR, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hv'NotR
            have heq : Q.filter (fun u => u = v' ∨ G.Adj v'.1 u.1) =
                Finset.univ.filter (fun u : { w : V // w ∉ D } =>
                  (u = v' ∨ G.Adj v'.1 u.1) ∧ u.1 ∈ smallerSideUnion G i j) := by
              ext u; simp [Q, fvnSmallerSideF, and_comm]
            rw [heq]; omega
        _ = 2 * V'f.card := by simp [mul_comm]
    omega
  have hss : hitQ ⊂ Q := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => ?_, fun heq => by rw [heq] at hhit_lt; exact lt_irrefl _ hhit_lt⟩
    obtain ⟨v', _, hu'⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hu').1
  obtain ⟨q, hqQ, hqNotHit⟩ := Finset.exists_of_ssubset hss
  have hq_ss : q.1 ∈ smallerSideUnion G i j := by
    simpa [Q, fvnSmallerSideF] using hqQ
  obtain ⟨S, T, hST, hqS⟩ := mem_smallerSideUnion_iff.mp hq_ss
  -- Show `V'` is disjoint from `S ∪ T`
  have hS_surv : ∀ s ∈ S, s ∉ V' := by
    intro s hs hsV'
    have hsNotD : s ∉ D := Finset.disjoint_left.mp hV'disjD hsV'
    have hle1 := obs_q_center G hD hj hST
    have hsq : s = q.1 := (Finset.card_le_one.mp hle1) s
      (Finset.mem_filter.mpr ⟨hs, hsNotD⟩) q.1 (Finset.mem_filter.mpr ⟨hqS, q.2⟩)
    apply hqNotHit
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq ▸ hsV'⟩,
      Finset.mem_filter.mpr ⟨hqQ, Or.inl rfl⟩⟩
  have hT_surv : ∀ t ∈ T, t ∉ V' := by
    intro t ht htV'
    have htNotD : t ∉ D := Finset.disjoint_left.mp hV'disjD htV'
    have hadj_qt : G.Adj t q.1 := ((isBiclique_iff.mp hST).2.2.2 q.1 hqS t ht).symm
    apply hqNotHit
    exact Finset.mem_biUnion.mpr ⟨⟨t, htNotD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htV'⟩,
      Finset.mem_filter.mpr ⟨hqQ, Or.inr hadj_qt⟩⟩
  let S' : Finset { w : V // w ∉ V' } := S.attach.image (fun s => ⟨s.1, hS_surv s.1 s.2⟩)
  let T' : Finset { w : V // w ∉ V' } := T.attach.image (fun t => ⟨t.1, hT_surv t.1 t.2⟩)
  have hinjS : Function.Injective (fun s : { w // w ∈ S } =>
      (⟨s.1, hS_surv s.1 s.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
  have hinjT : Function.Injective (fun t : { w // w ∈ T } =>
      (⟨t.1, hT_surv t.1 t.2⟩ : { w : V // w ∉ V' })) := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : { w : V // w ∉ V' } → V) h)
  obtain ⟨hdisjST, hSc, hTc, hadjST⟩ := isBiclique_iff.mp hST
  have hST' : IsBiclique (G.induce (V' : Set V)ᶜ) i j S' T' := by
    rw [isBiclique_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxT
      obtain ⟨⟨s, hs⟩, _, hxs⟩ := Finset.mem_image.mp hxS
      obtain ⟨⟨t, ht⟩, _, hxt⟩ := Finset.mem_image.mp hxT
      have hst : s = t :=
        congrArg (Subtype.val : { w : V // w ∉ V' } → V) (hxs.trans hxt.symm)
      exact Finset.disjoint_left.mp hdisjST hs (hst ▸ ht)
    · rw [Finset.card_image_of_injective _ hinjS, Finset.card_attach, hSc]
    · rw [Finset.card_image_of_injective _ hinjT, Finset.card_attach, hTc]
    · intro x hxS y hyT
      obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hyT
      exact hadjST s hs t ht
  exact (isBicliqueFree_iff.mp hVfree) (hasBiclique_iff.mpr ⟨S', T', hST'⟩)

/-- Membership characterization of `fvnBranchSetR`. -/
theorem mem_fvnBranchSetR_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (i j : ℕ)
    (v : { w : V // w ∉ D }) [DecidablePred (· ∈ smallerSideUnion G i j)] :
    v ∈ fvnBranchSetR G D i j ↔
      3 ≤ (Finset.univ.filter (fun u : { w : V // w ∉ D } =>
        (u = v ∨ G.Adj v.1 u.1) ∧ u.1 ∈ smallerSideUnion G i j)).card := by
  classical
  simp only [fvnBranchSetR, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.of_eq (congrArg (fun s : Finset { w : V // w ∉ D } => 3 ≤ s.card) (by ext u; simp))

/-- Membership characterization of `fvnSmallerSideF`. -/
theorem mem_fvnSmallerSideF_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (i j : ℕ) (v : { w : V // w ∉ D }) :
    v ∈ fvnSmallerSideF G D i j ↔ v.1 ∈ smallerSideUnion G i j := by
  classical
  simp [fvnSmallerSideF]

end Papers.arxiv_2308_00501
