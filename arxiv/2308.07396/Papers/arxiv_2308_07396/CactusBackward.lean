module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.NonDegenerateFamilies
public import PaperLib.Combinatorics.CactusGraph.Characterization

/-!
# Non-Cactus Graphs Admitting Degenerate Differential-Flow Networks

Formalization of the backward ("only-if") direction of Theorem 18 (`thm:chord-free_nondeg`) from
Section 3 (`sec:classes_of_nondeg_graphs`) of Brandenberg and Stursberg, *Extremal solutions for
Network Flow with Differential Constraints -- A Generalization of Spanning Trees*
(`arXiv:2308.07396v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07396.not_isTopologyNonDegenerate_of_not_isCactus`: every connected
  loopless antisymmetric directed graph whose underlying simple graph is not a cactus admits
  positive elasticities `b > 0` and extended-real bounds producing a degenerate network at `0`.

## Source correspondence & formalization notes

Covers the "only-if" direction of `thm:chord-free_nondeg` (and Figure `fig:wheatstone-minor`) from
`Paper-Flows.tex`. None.
-/

public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 6. Backward Direction of the Cactus Theorem (`thm:chord-free_nondeg`) -/

section CactusBackward

private lemma peel_path {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) {p : G.Walk a b} (hp : p.IsPath) :
    ∃ (y : V) (hadj : G.Adj a y) (q : G.Walk y b),
      p = SimpleGraph.Walk.cons hadj q ∧ a ∉ q.support ∧ ∀ z ∈ q.support, z ∈ p.support := by
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj q =>
    refine ⟨_, hadj, q, rfl, (List.nodup_cons.mp hp.support_nodup).1, fun z hz ↦ ?_⟩
    exact List.mem_cons_of_mem _ hz

private lemma connected_induce_of_support_subset {V : Type*}
    {G : SimpleGraph V} (W : Finset V) {r : V} (hr : r ∈ W)
    (hreach : ∀ x ∈ W, ∃ (a : V) (p : G.Walk a r),
      x ∈ p.support ∧ ∀ z ∈ p.support, z ∈ W) :
    (G.induce (W : Set V)).Connected := by
  classical
  have : Nonempty ↥(W : Set V) := ⟨⟨r, hr⟩⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r, hr⟩, fun x ↦ ?_⟩
  obtain ⟨a, p, hxp, hpW⟩ := hreach x.1 x.2
  let q := p.dropUntil x.1 hxp
  have hqW : ∀ z ∈ q.support, z ∈ (W : Set V) := fun z hz ↦
    hpW z (SimpleGraph.Walk.support_dropUntil_subset_support p hxp hz)
  exact ⟨(q.induce (W : Set V) hqW).reverse⟩

private lemma connected_induce_insert {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected) {x z : V} (hx : x ∈ s) (hadj : G.Adj x z) :
    (G.induce ((insert z s : Finset V) : Set V)).Connected := by
  have hxs : x ∈ (insert z s : Finset V) := Finset.mem_insert_of_mem hx
  have : Nonempty ↥((insert z s : Finset V) : Set V) := ⟨⟨x, hxs⟩⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hxs⟩, fun y ↦ ?_⟩
  rcases Finset.mem_insert.mp y.2 with hyz | hy
  · have hy_eq : y = ⟨z, Finset.mem_insert_self z s⟩ := Subtype.ext hyz
    rw [hy_eq]
    refine ⟨SimpleGraph.Walk.cons ?_ .nil⟩
    exact hadj
  · obtain ⟨p⟩ := hs ⟨x, hx⟩ ⟨y.1, hy⟩
    let emb : G.induce (s : Set V) →g G.induce ((insert z s : Finset V) : Set V) :=
      { toFun := fun u ↦ ⟨u.1, Finset.mem_insert_of_mem u.2⟩
        map_rel' := fun h ↦ h }
    exact ⟨p.map emb⟩

private lemma exists_adj_leaving_finset {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {a b : V} (ha : a ∈ U) (hb : b ∉ U) (p : G.Walk a b) :
    ∃ x y : V, x ∈ U ∧ y ∉ U ∧ G.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a m b hadj q ih =>
    by_cases hm : m ∈ U
    · exact ih hm hb
    · exact ⟨a, m, ha, hm, hadj⟩

private lemma exists_partition_connected_trees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ (k : ℕ) (V_W V_S V_T : Finset V),
      (Finset.univ \ (V_W ∪ V_S ∪ V_T)).card = k →
      V_W.Nonempty → Disjoint V_W V_S → Disjoint V_W V_T → Disjoint V_S V_T →
      (G.induce (V_W : Set V)).Connected →
      (G.induce (V_S : Set V)).Connected →
      (G.induce (V_T : Set V)).Connected →
      ∃ V_W' V_S' V_T' : Finset V,
        V_W ⊆ V_W' ∧ V_S ⊆ V_S' ∧ V_T ⊆ V_T' ∧
        Disjoint V_W' V_S' ∧ Disjoint V_W' V_T' ∧ Disjoint V_S' V_T' ∧
        V_W' ∪ V_S' ∪ V_T' = Finset.univ ∧
        (G.induce (V_W' : Set V)).Connected ∧
        (G.induce (V_S' : Set V)).Connected ∧
        (G.induce (V_T' : Set V)).Connected := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V_W V_S V_T hk hneW hWS hWT hST hcW hcS hcT
    by_cases hcov : V_W ∪ V_S ∪ V_T = Finset.univ
    · exact ⟨V_W, V_S, V_T, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
        hWS, hWT, hST, hcov, hcW, hcS, hcT⟩
    · have hne_diff : (Finset.univ \ (V_W ∪ V_S ∪ V_T)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hcov (Finset.eq_univ_iff_forall.mpr fun z ↦ by
          by_contra hz
          have hmem : z ∈ Finset.univ \ (V_W ∪ V_S ∪ V_T) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty z hmem)
      obtain ⟨y, hy⟩ := hne_diff
      have hyU : y ∉ V_W ∪ V_S ∪ V_T := (Finset.mem_sdiff.mp hy).2
      have ⟨u₀, hu₀W⟩ := hneW
      have hu₀U : u₀ ∈ V_W ∪ V_S ∪ V_T :=
        Finset.mem_union_left _ (Finset.mem_union_left _ hu₀W)
      obtain ⟨p⟩ := hconn u₀ y
      obtain ⟨x, z, hxU, hzU, hadj⟩ := exists_adj_leaving_finset hu₀U hyU p
      have hk_lt : (Finset.univ \ (insert z (V_W ∪ V_S ∪ V_T))).card < k := by
        have hmem : z ∈ Finset.univ \ (V_W ∪ V_S ∪ V_T) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzU⟩
        have heq : Finset.univ \ insert z (V_W ∪ V_S ∪ V_T) =
            (Finset.univ \ (V_W ∪ V_S ∪ V_T)).erase z := by
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
            Finset.mem_erase, not_or]
        rw [heq, Finset.card_erase_of_mem hmem, ← hk]
        exact Nat.pred_lt (Finset.card_pos.mpr ⟨z, hmem⟩).ne'
      have hzW : z ∉ V_W := fun h ↦ hzU (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hzS : z ∉ V_S := fun h ↦ hzU (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hzT : z ∉ V_T := fun h ↦ hzU (Finset.mem_union_right _ h)
      rcases Finset.mem_union.mp hxU with hxWS | hxT
      · rcases Finset.mem_union.mp hxWS with hxW | hxS
        · have hk' : (Finset.univ \ (insert z V_W ∪ V_S ∪ V_T)).card < k := by
            simpa [Finset.insert_union] using hk_lt
          obtain ⟨V_W', V_S', V_T', h1, h2, h3, d1, d2, d3, hcov', c1, c2, c3⟩ :=
            ih _ hk' (insert z V_W) V_S V_T rfl ⟨x, Finset.mem_insert_of_mem hxW⟩
              (Finset.disjoint_insert_left.mpr ⟨hzS, hWS⟩)
              (Finset.disjoint_insert_left.mpr ⟨hzT, hWT⟩) hST
              (connected_induce_insert hcW hxW hadj) hcS hcT
          exact ⟨V_W', V_S', V_T', (Finset.subset_insert z V_W).trans h1, h2, h3,
            d1, d2, d3, hcov', c1, c2, c3⟩
        · have hk' : (Finset.univ \ (V_W ∪ insert z V_S ∪ V_T)).card < k := by
            simpa [Finset.union_insert, Finset.insert_union] using hk_lt
          obtain ⟨V_W', V_S', V_T', h1, h2, h3, d1, d2, d3, hcov', c1, c2, c3⟩ :=
            ih _ hk' V_W (insert z V_S) V_T rfl hneW
              (Finset.disjoint_insert_right.mpr ⟨hzW, hWS⟩) hWT
              (Finset.disjoint_insert_left.mpr ⟨hzT, hST⟩)
              hcW (connected_induce_insert hcS hxS hadj) hcT
          exact ⟨V_W', V_S', V_T', h1, (Finset.subset_insert z V_S).trans h2, h3,
            d1, d2, d3, hcov', c1, c2, c3⟩
      · have hk' : (Finset.univ \ (V_W ∪ V_S ∪ insert z V_T)).card < k := by
          simpa [Finset.union_insert] using hk_lt
        obtain ⟨V_W', V_S', V_T', h1, h2, h3, d1, d2, d3, hcov', c1, c2, c3⟩ :=
          ih _ hk' V_W V_S (insert z V_T) rfl hneW hWS
            (Finset.disjoint_insert_right.mpr ⟨hzW, hWT⟩)
            (Finset.disjoint_insert_right.mpr ⟨hzS, hST⟩)
            hcW hcS (connected_induce_insert hcT hxT hadj)
        exact ⟨V_W', V_S', V_T', h1, h2, (Finset.subset_insert z V_T).trans h3,
          d1, d2, d3, hcov', c1, c2, c3⟩

private lemma exists_spanning_edgeSet {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (U : Finset V) (hcU : ((underlyingSimpleGraph src dst).induce (U : Set V)).Connected) :
    ∃ E_U : Finset E,
      (∀ e ∈ E_U, src e ∈ U ∧ dst e ∈ U) ∧
      E_U.card + 1 = U.card ∧
      ∀ (G : Network V E), G.src = src → G.dst = dst →
        ∀ x ∈ U, ∀ y ∈ U, (edgeInducedGraph G E_U).Reachable x y := by
  classical
  obtain ⟨T_U, hTle, hT⟩ := hcU.exists_isTree_le
  let E_U : Finset E := Finset.univ.filter fun e : E ↦
    ∃ (hx : src e ∈ U) (hy : dst e ∈ U), T_U.Adj ⟨src e, hx⟩ ⟨dst e, hy⟩
  have hE_end : ∀ e ∈ E_U, src e ∈ U ∧ dst e ∈ U := fun e he ↦ by
    obtain ⟨hx, hy, _⟩ := (Finset.mem_filter.mp he).2
    exact ⟨hx, hy⟩
  have hT_to_edge : ∀ ⦃x y : ↥(U : Set V)⦄, T_U.Adj x y →
      ∃ e ∈ E_U, (src e = x.1 ∧ dst e = y.1) ∨ (src e = y.1 ∧ dst e = x.1) := by
    intro x y hxy
    have hadj : (underlyingSimpleGraph src dst).Adj x.1 y.1 := hTle hxy
    obtain ⟨_, e, he⟩ := (underlyingSimpleGraph_adj src dst x.1 y.1).mp hadj
    have hx : src e ∈ U := by rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ x.2; exact h1 ▸ y.2]
    have hy : dst e ∈ U := by rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ y.2; exact h2 ▸ x.2]
    have hT_e : T_U.Adj ⟨src e, hx⟩ ⟨dst e, hy⟩ := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx' : (⟨src e, hx⟩ : ↥(U : Set V)) = x := Subtype.ext h1
        have hy' : (⟨dst e, hy⟩ : ↥(U : Set V)) = y := Subtype.ext h2
        rwa [hx', hy']
      · have hx' : (⟨src e, hx⟩ : ↥(U : Set V)) = y := Subtype.ext h1
        have hy' : (⟨dst e, hy⟩ : ↥(U : Set V)) = x := Subtype.ext h2
        rwa [hx', hy', T_U.adj_comm]
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hx, hy, hT_e⟩, he⟩
  let toSym2 : ↥E_U → ↥T_U.edgeSet := fun e ↦
    let h := (Finset.mem_filter.mp e.2).2
    ⟨s(⟨src e.1, h.1⟩, ⟨dst e.1, h.2.1⟩), h.2.2⟩
  have hbij : Function.Bijective toSym2 := by
    constructor
    · intro e₁ e₂ heq
      have hval := congrArg Subtype.val heq
      dsimp only [toSym2] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (ha e₁.1 e₂.1
          (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))
      · exact Subtype.ext (ha e₁.1 e₂.1
          (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))
    · rintro ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ x y =>
        obtain ⟨e, he, hor⟩ := hT_to_edge hp
        refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
        dsimp only [toSym2]
        rw [Sym2.eq_iff]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hcard : E_U.card + 1 = U.card := by
    have h1 : E_U.card = T_U.edgeSet.ncard := by
      have hf := Fintype.card_of_bijective hbij
      rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hf
      exact hf
    have h2 := hT.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h2
    omega
  refine ⟨E_U, hE_end, hcard, fun G hsrc hdst x hx y hy ↦ ?_⟩
  obtain ⟨p⟩ := hT.connected ⟨x, hx⟩ ⟨y, hy⟩
  have hlift : ∀ {a b : ↥(U : Set V)}, T_U.Walk a b →
      (edgeInducedGraph G E_U).Reachable a.1 b.1 := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a m b hadj q ih =>
      obtain ⟨e, he, hor⟩ := hT_to_edge hadj
      have hstep : (edgeInducedGraph G E_U).Adj a.1 m.1 := by
        refine ⟨fun h ↦ hadj.ne (Subtype.ext h), e, he, ?_⟩
        rw [hsrc, hdst]; exact hor
      exact hstep.reachable.trans ih
  exact hlift p

/-- Backward direction of `thm:chord-free_nondeg`: every connected loopless antisymmetric directed
graph whose underlying simple graph is not a cactus admits positive elasticities `b > 0` and
extended-real bounds for which `0` is a conforming alpha-tree flow that fails to be extremal. -/
theorem not_isTopologyNonDegenerate_of_not_isCactus {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hnl : ∀ e : E, src e ≠ dst e)
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (hconn : (underlyingSimpleGraph src dst).Connected)
    (hnc : ¬ (underlyingSimpleGraph src dst).IsCactus) :
    ¬ IsTopologyNonDegenerate src dst := by
  classical
  intro htop
  let G₀ := underlyingSimpleGraph src dst
  have hmin : SimpleGraph.diamondGraph.IsTopologicalMinor G₀ := by
    by_contra hnot
    exact hnc ((SimpleGraph.isCactus_iff_not_isTopologicalMinor_diamondGraph hconn).mpr hnot)
  obtain ⟨f, hf_inj, P, hPsym, hPpath, hPavoid, hPdisj⟩ :=
    (SimpleGraph.isTopologicalMinor_iff SimpleGraph.diamondGraph G₀).mp hmin
  have h12 : SimpleGraph.diamondGraph.Adj 1 2 := by decide
  have h10 : SimpleGraph.diamondGraph.Adj 1 0 := by decide
  have h02 : SimpleGraph.diamondGraph.Adj 0 2 := by decide
  have h13 : SimpleGraph.diamondGraph.Adj 1 3 := by decide
  have h32 : SimpleGraph.diamondGraph.Adj 3 2 := by decide
  let v := f 1
  let w := f 2
  have hvw : v ≠ w := hf_inj.ne (by decide)
  obtain ⟨v_s, hadj_vs, q_10, hq10_eq, hv_not_q10, hq10_sub⟩ :=
    peel_path (hf_inj.ne (by decide)) (hPpath h10)
  obtain ⟨w_s, hadj_ws, q_20, hq20_eq, hw_not_q20, hq20_sub⟩ :=
    peel_path (hf_inj.ne (by decide)) (hPpath h02).reverse
  obtain ⟨v_t, hadj_vt, q_13, hq13_eq, hv_not_q13, hq13_sub⟩ :=
    peel_path (hf_inj.ne (by decide)) (hPpath h13)
  obtain ⟨w_t, hadj_wt, q_23, hq23_eq, hw_not_q23, hq23_sub⟩ :=
    peel_path (hf_inj.ne (by decide)) (hPpath h32).reverse
  have hq20_P : ∀ z ∈ q_20.support, z ∈ (P h02).support := fun z hz ↦ by
    have hz' := hq20_sub z hz
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz'
  have hq23_P : ∀ z ∈ q_23.support, z ∈ (P h32).support := fun z hz ↦ by
    have hz' := hq23_sub z hz
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz'
  let V_W0 : Finset V := (P h12).support.toFinset
  let V_S0 : Finset V := q_10.support.toFinset ∪ q_20.support.toFinset
  let V_T0 : Finset V := q_13.support.toFinset ∪ q_23.support.toFinset
  have hv_W0 : v ∈ V_W0 := List.mem_toFinset.mpr (P h12).start_mem_support
  have hw_W0 : w ∈ V_W0 := List.mem_toFinset.mpr (P h12).end_mem_support
  have hvs_S0 : v_s ∈ V_S0 :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr q_10.start_mem_support)
  have hws_S0 : w_s ∈ V_S0 :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr q_20.start_mem_support)
  have hf0_S0 : f 0 ∈ V_S0 :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr q_10.end_mem_support)
  have hvt_T0 : v_t ∈ V_T0 :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr q_13.start_mem_support)
  have hwt_T0 : w_t ∈ V_T0 :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr q_23.start_mem_support)
  have hf3_T0 : f 3 ∈ V_T0 :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr q_13.end_mem_support)
  have hv_not_S0 : f 1 ∉ V_S0 := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hv_not_q10 (List.mem_toFinset.mp h1)
    · have := hPavoid h02 1 (hq20_P _ (List.mem_toFinset.mp h2)); omega
  have hw_not_S0 : f 2 ∉ V_S0 := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · have := hPavoid h10 2 (hq10_sub _ (List.mem_toFinset.mp h1)); omega
    · exact hw_not_q20 (List.mem_toFinset.mp h2)
  have hv_not_T0 : f 1 ∉ V_T0 := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hv_not_q13 (List.mem_toFinset.mp h1)
    · have := hPavoid h32 1 (hq23_P _ (List.mem_toFinset.mp h2)); omega
  have hw_not_T0 : f 2 ∉ V_T0 := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · have := hPavoid h13 2 (hq13_sub _ (List.mem_toFinset.mp h1)); omega
    · exact hw_not_q23 (List.mem_toFinset.mp h2)
  have hWS0 : Disjoint V_W0 V_S0 := Finset.disjoint_left.mpr fun z hzW hzS ↦ by
    have hz12 := List.mem_toFinset.mp hzW
    rcases Finset.mem_union.mp hzS with hz10 | hz20
    · have h := hPdisj h12 h10 (by decide) z hz12 (hq10_sub z (List.mem_toFinset.mp hz10))
      rcases h.1 with rfl | rfl
      · exact hv_not_S0 hzS
      · exact hw_not_S0 hzS
    · have h := hPdisj h12 h02 (by decide) z hz12 (hq20_P z (List.mem_toFinset.mp hz20))
      rcases h.1 with rfl | rfl
      · exact hv_not_S0 hzS
      · exact hw_not_S0 hzS
  have hWT0 : Disjoint V_W0 V_T0 := Finset.disjoint_left.mpr fun z hzW hzT ↦ by
    have hz12 := List.mem_toFinset.mp hzW
    rcases Finset.mem_union.mp hzT with hz13 | hz23
    · have h := hPdisj h12 h13 (by decide) z hz12 (hq13_sub z (List.mem_toFinset.mp hz13))
      rcases h.1 with rfl | rfl
      · exact hv_not_T0 hzT
      · exact hw_not_T0 hzT
    · have h := hPdisj h12 h32 (by decide) z hz12 (hq23_P z (List.mem_toFinset.mp hz23))
      rcases h.1 with rfl | rfl
      · exact hv_not_T0 hzT
      · exact hw_not_T0 hzT
  have hST0 : Disjoint V_S0 V_T0 := Finset.disjoint_left.mpr fun z hzS hzT ↦ by
    rcases Finset.mem_union.mp hzS with hz10 | hz20 <;>
      rcases Finset.mem_union.mp hzT with hz13 | hz23
    · have h := hPdisj h10 h13 (by decide) z (hq10_sub z (List.mem_toFinset.mp hz10))
        (hq13_sub z (List.mem_toFinset.mp hz13))
      rcases h.1 with rfl | heq
      · exact hv_not_S0 hzS
      · rcases h.2 with heq2 | heq2
        · exact hv_not_S0 (heq2 ▸ hzS)
        · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
    · have h := hPdisj h10 h32 (by decide) z (hq10_sub z (List.mem_toFinset.mp hz10))
        (hq23_P z (List.mem_toFinset.mp hz23))
      rcases h.1 with heq | heq <;> rcases h.2 with heq2 | heq2
      · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
      · exact hw_not_S0 (heq2 ▸ hzS)
      · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
      · exact hw_not_S0 (heq2 ▸ hzS)
    · have h := hPdisj h02 h13 (by decide) z (hq20_P z (List.mem_toFinset.mp hz20))
        (hq13_sub z (List.mem_toFinset.mp hz13))
      rcases h.1 with heq | heq <;> rcases h.2 with heq2 | heq2
      · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
      · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
      · exact hw_not_S0 (heq ▸ hzS)
      · exact hw_not_S0 (heq ▸ hzS)
    · have h := hPdisj h02 h32 (by decide) z (hq20_P z (List.mem_toFinset.mp hz20))
        (hq23_P z (List.mem_toFinset.mp hz23))
      rcases h.1 with heq | rfl
      · rcases h.2 with heq2 | heq2
        · exact hf_inj.ne (by decide) (heq.symm.trans heq2)
        · exact hw_not_S0 (heq2 ▸ hzS)
      · exact hw_not_S0 hzS
  have hcW0 : (G₀.induce (V_W0 : Set V)).Connected :=
    connected_induce_of_support_subset V_W0 hw_W0 fun x hx ↦
      ⟨v, P h12, List.mem_toFinset.mp hx, fun z hz ↦ List.mem_toFinset.mpr hz⟩
  have hcS0 : (G₀.induce (V_S0 : Set V)).Connected :=
    connected_induce_of_support_subset V_S0 hf0_S0 fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact ⟨v_s, q_10, List.mem_toFinset.mp h1,
          fun z hz ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr hz)⟩
      · exact ⟨w_s, q_20, List.mem_toFinset.mp h2,
          fun z hz ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr hz)⟩
  have hcT0 : (G₀.induce (V_T0 : Set V)).Connected :=
    connected_induce_of_support_subset V_T0 hf3_T0 fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact ⟨v_t, q_13, List.mem_toFinset.mp h1,
          fun z hz ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr hz)⟩
      · exact ⟨w_t, q_23, List.mem_toFinset.mp h2,
          fun z hz ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr hz)⟩
  obtain ⟨V_W, V_S, V_T, hsubW, hsubS, hsubT, hWS, hWT, hST, hcov, hcW, hcS, hcT⟩ :=
    exists_partition_connected_trees hconn _ V_W0 V_S0 V_T0 rfl ⟨v, hv_W0⟩
      hWS0 hWT0 hST0 hcW0 hcS0 hcT0
  have hvW : v ∈ V_W := hsubW hv_W0
  have hwW : w ∈ V_W := hsubW hw_W0
  have hvsS : v_s ∈ V_S := hsubS hvs_S0
  have hwsS : w_s ∈ V_S := hsubS hws_S0
  have hvtT : v_t ∈ V_T := hsubT hvt_T0
  have hwtT : w_t ∈ V_T := hsubT hwt_T0
  obtain ⟨E_W, hEW_end, hEW_card, hEW_reach⟩ := exists_spanning_edgeSet ha V_W hcW
  obtain ⟨E_S, hES_end, hES_card, hES_reach⟩ := exists_spanning_edgeSet ha V_S hcS
  obtain ⟨E_T, hET_end, hET_card, hET_reach⟩ := exists_spanning_edgeSet ha V_T hcT
  let E_vs : Finset E := Finset.univ.filter fun e ↦
    (src e = v ∧ dst e ∈ V_S) ∨ (dst e = v ∧ src e ∈ V_S)
  let E_vt : Finset E := Finset.univ.filter fun e ↦
    (src e = v ∧ dst e ∈ V_T) ∨ (dst e = v ∧ src e ∈ V_T)
  let E_ws : Finset E := Finset.univ.filter fun e ↦
    (src e = w ∧ dst e ∈ V_S) ∨ (dst e = w ∧ src e ∈ V_S)
  let E_wt : Finset E := Finset.univ.filter fun e ↦
    (src e = w ∧ dst e ∈ V_T) ∨ (dst e = w ∧ src e ∈ V_T)
  obtain ⟨_, e_vs, he_vs⟩ := (underlyingSimpleGraph_adj src dst v v_s).mp hadj_vs
  obtain ⟨_, e_ws, he_ws⟩ := (underlyingSimpleGraph_adj src dst w w_s).mp hadj_ws
  obtain ⟨_, e_vt, he_vt⟩ := (underlyingSimpleGraph_adj src dst v v_t).mp hadj_vt
  obtain ⟨_, e_wt, he_wt⟩ := (underlyingSimpleGraph_adj src dst w w_t).mp hadj_wt
  have he_vs_mem : e_vs ∈ E_vs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases he_vs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 ▸ hvsS⟩
    · exact Or.inr ⟨h2, h1 ▸ hvsS⟩⟩
  have he_ws_mem : e_ws ∈ E_ws := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases he_ws with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 ▸ hwsS⟩
    · exact Or.inr ⟨h2, h1 ▸ hwsS⟩⟩
  have he_vt_mem : e_vt ∈ E_vt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases he_vt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 ▸ hvtT⟩
    · exact Or.inr ⟨h2, h1 ▸ hvtT⟩⟩
  have he_wt_mem : e_wt ∈ E_wt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases he_wt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 ▸ hwtT⟩
    · exact Or.inr ⟨h2, h1 ▸ hwtT⟩⟩
  have hvs_vt : Disjoint E_vs E_vt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hST hd1 hd2
    · exact Finset.disjoint_left.mp hWT (hs1 ▸ hvW) hs2
    · exact Finset.disjoint_left.mp hWS (hs2 ▸ hvW) hs1
    · exact Finset.disjoint_left.mp hST hs1 hs2
  have hvs_ws : Disjoint E_vs E_ws := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact hvw (hs1.symm.trans hs2)
    · exact Finset.disjoint_left.mp hWS (hs1 ▸ hvW) hs2
    · exact Finset.disjoint_left.mp hWS (hs2 ▸ hwW) hs1
    · exact hvw (hd1.symm.trans hd2)
  have hvs_wt : Disjoint E_vs E_wt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hST hd1 hd2
    · exact Finset.disjoint_left.mp hWT (hs1 ▸ hvW) hs2
    · exact Finset.disjoint_left.mp hWS (hs2 ▸ hwW) hs1
    · exact Finset.disjoint_left.mp hST hs1 hs2
  have hvt_ws : Disjoint E_vt E_ws := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hST hd2 hd1
    · exact Finset.disjoint_left.mp hWS (hs1 ▸ hvW) hs2
    · exact Finset.disjoint_left.mp hWT (hs2 ▸ hwW) hs1
    · exact Finset.disjoint_left.mp hST hs2 hs1
  have hvt_wt : Disjoint E_vt E_wt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact hvw (hs1.symm.trans hs2)
    · exact Finset.disjoint_left.mp hWT (hs1 ▸ hvW) hs2
    · exact Finset.disjoint_left.mp hWT (hs2 ▸ hwW) hs1
    · exact hvw (hd1.symm.trans hd2)
  have hws_wt : Disjoint E_ws E_wt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, hd1⟩ | ⟨hd1, hs1⟩ <;>
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, hd2⟩ | ⟨hd2, hs2⟩
    · exact Finset.disjoint_left.mp hST hd1 hd2
    · exact Finset.disjoint_left.mp hWT (hs1 ▸ hwW) hs2
    · exact Finset.disjoint_left.mp hWS (hs2 ▸ hwW) hs1
    · exact Finset.disjoint_left.mp hST hs1 hs2
  let E_F : Finset E := E_W ∪ E_S ∪ E_T
  have hEW_ES : Disjoint E_W E_S := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp hWS (hEW_end e h1).1 (hES_end e h2).1
  have hEW_ET : Disjoint E_W E_T := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp hWT (hEW_end e h1).1 (hET_end e h2).1
  have hES_ET : Disjoint E_S E_T := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp hST (hES_end e h1).1 (hET_end e h2).1
  have hsame_part : ∀ e ∈ E_F,
      (src e ∈ V_W ∧ dst e ∈ V_W) ∨ (src e ∈ V_S ∧ dst e ∈ V_S) ∨
        (src e ∈ V_T ∧ dst e ∈ V_T) := fun e he ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hW | hS
      · exact Or.inl (hEW_end e hW)
      · exact Or.inr (Or.inl (hES_end e hS))
    · exact Or.inr (Or.inr (hET_end e h2))
  have he_vs_not_EF : e_vs ∉ E_F := fun he ↦ by
    have h_or := hsame_part e_vs he
    rcases (Finset.mem_filter.mp he_vs_mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h_or with ⟨_, hd⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · exact Finset.disjoint_left.mp hWS hd h2
      · exact Finset.disjoint_left.mp hWS (h1 ▸ hvW) hs
      · exact Finset.disjoint_left.mp hWT (h1 ▸ hvW) hs
    · rcases h_or with ⟨hs, _⟩ | ⟨_, hd⟩ | ⟨_, hd⟩
      · exact Finset.disjoint_left.mp hWS hs h2
      · exact Finset.disjoint_left.mp hWS (h1 ▸ hvW) hd
      · exact Finset.disjoint_left.mp hWT (h1 ▸ hvW) hd
  have he_wt_not_EF : e_wt ∉ E_F := fun he ↦ by
    have h_or := hsame_part e_wt he
    rcases (Finset.mem_filter.mp he_wt_mem).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h_or with ⟨_, hd⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
      · exact Finset.disjoint_left.mp hWT hd h2
      · exact Finset.disjoint_left.mp hWS (h1 ▸ hwW) hs
      · exact Finset.disjoint_left.mp hWT (h1 ▸ hwW) hs
    · rcases h_or with ⟨hs, _⟩ | ⟨_, hd⟩ | ⟨_, hd⟩
      · exact Finset.disjoint_left.mp hWT hs h2
      · exact Finset.disjoint_left.mp hWS (h1 ▸ hwW) hd
      · exact Finset.disjoint_left.mp hWT (h1 ▸ hwW) hd
  let b : E → ℝ := fun e ↦
    if e ∈ E_vs then 1 / (E_vs.card : ℝ)
    else if e ∈ E_vt then 1 / (E_vt.card : ℝ)
    else if e ∈ E_ws then 1 / (E_ws.card : ℝ)
    else if e ∈ E_wt then 1 / (E_wt.card : ℝ)
    else 1
  have hb_pos : ∀ e : E, 0 < b e := fun e ↦ by
    dsimp only [b]
    split_ifs with h1 h2 h3 h4
    · exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, h1⟩))
    · exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, h2⟩))
    · exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, h3⟩))
    · exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, h4⟩))
    · exact zero_lt_one
  let G : Network V E :=
    { src := src
      dst := dst
      noLoop := hnl
      antiSymm := ha
      weaklyConnected := hconn
      b := b
      hb := hb_pos
      pLower := fun u ↦ if u = v ∨ u = w then ((0 : ℝ) : WithBot ℝ) else ⊥
      pUpper := fun u ↦ if u = v ∨ u = w then ((0 : ℝ) : WithTop ℝ) else ⊤
      hp := fun u ↦ by by_cases hu : u = v ∨ u = w <;> simp [hu]
      fLower := fun e ↦ if e ∈ E_F then ((0 : ℝ) : WithBot ℝ) else ⊥
      fUpper := fun e ↦ if e ∈ E_F then ((0 : ℝ) : WithTop ℝ) else ⊤
      hf := fun e ↦ by by_cases he : e ∈ E_F <;> simp [he] }
  have hnd : G.IsFixedBoundsNonDegenerate := htop G rfl rfl
  let F : AlphaForest V E := ⟨E_F, {v, w}⟩
  have h0_mem : (0 : E → ℝ) ∈ G.diffFlowPolytope := by
    refine ⟨⟨0, by ext e; simp⟩, fun u ↦ ?_, fun e ↦ ?_⟩
    · have h0u : (-(G.incidenceMatrix *ᵥ (0 : E → ℝ)) u) = 0 := by rw [Matrix.mulVec_zero]; simp
      rw [h0u]
      by_cases hu : u = v ∨ u = w <;> simp [G, hu]
    · by_cases he : e ∈ E_F <;> simp [G, he]
  have hconf : ConformsWith G F 0 := by
    refine ⟨fun e he ↦ ?_, fun u hu ↦ ?_⟩
    · have he' : e ∈ E_F := he
      left; simp [G, he']
    · have h0u : (-(G.incidenceMatrix *ᵥ (0 : E → ℝ)) u) = 0 := by rw [Matrix.mulVec_zero]; simp
      rw [h0u]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · left; simp [G]
      · rw [Finset.mem_singleton.mp hu']; left; simp [G]
  have hF_tree : IsAlphaTree G F := by
    let α : F.vertexSet → E := fun u ↦ if u.1 = v then e_vs else e_wt
    have he_vs_ne_wt : e_vs ≠ e_wt :=
      fun h ↦ Finset.disjoint_left.mp hvs_wt he_vs_mem (h ▸ he_wt_mem)
    have hα_inj : Function.Injective α := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
      rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
      · rfl
      · exact absurd (by simpa [α, hvw.symm] using heq) he_vs_ne_wt
      · exact absurd (by simpa [α, hvw.symm] using heq) he_vs_ne_wt.symm
      · rfl
    have hα_inc : ∀ u : F.vertexSet, α u ∉ F.edgeSet ∧
        (G.src (α u) = u.1 ∨ G.dst (α u) = u.1) := fun ⟨u, hu⟩ ↦ by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · refine ⟨by simpa [α] using he_vs_not_EF, ?_⟩
        simpa [α, G] using (Finset.mem_filter.mp he_vs_mem).2.imp And.left And.left
      · refine ⟨by simpa [α, hvw.symm] using he_wt_not_EF, ?_⟩
        simpa [α, hvw.symm, G] using (Finset.mem_filter.mp he_wt_mem).2.imp And.left And.left
    have hV_sum : V_W.card + V_S.card + V_T.card = Fintype.card V := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hWT, hST⟩)
      have h2 := Finset.card_union_of_disjoint hWS
      rw [hcov, Finset.card_univ] at h1
      omega
    have hEF_card : E_F.card + 3 = Fintype.card V := by
      have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hEW_ET, hES_ET⟩)
      have h2 := Finset.card_union_of_disjoint hEW_ES
      have hW1 : 1 ≤ V_W.card := Finset.card_pos.mpr ⟨v, hvW⟩
      have hS1 : 1 ≤ V_S.card := Finset.card_pos.mpr ⟨v_s, hvsS⟩
      have hT1 : 1 ≤ V_T.card := Finset.card_pos.mpr ⟨v_t, hvtT⟩
      change (E_W ∪ E_S ∪ E_T).card + 3 = Fintype.card V
      omega
    have hF_size : F.size = Fintype.card V - 1 := by
      have hvw_card : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
      rw [AlphaForest.size_def]
      change E_F.card + ({v, w} : Finset V).card = Fintype.card V - 1
      omega
    let S := F.edgeSet ∪ Finset.univ.image α
    have hS_conn : (edgeInducedGraph G S).Connected := by
      have : Nonempty V := ⟨v⟩
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨v, fun x ↦ ?_⟩
      have hvs_in_S : e_vs ∈ S := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨v, Finset.mem_insert_self v {w}⟩, Finset.mem_univ _, by simp [α]⟩)
      have hwt_in_S : e_wt ∈ S := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩,
          Finset.mem_univ _, by simp [α, hvw.symm]⟩)
      have hmonoW : edgeInducedGraph G E_W ≤ edgeInducedGraph G S :=
        edgeInducedGraph_mono G (Finset.Subset.trans (Finset.Subset.trans (Finset.subset_union_left)
          Finset.subset_union_left) Finset.subset_union_left)
      have hmonoS : edgeInducedGraph G E_S ≤ edgeInducedGraph G S :=
        edgeInducedGraph_mono G
          (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right
            Finset.subset_union_left) Finset.subset_union_left)
      have hmonoT : edgeInducedGraph G E_T ≤ edgeInducedGraph G S :=
        edgeInducedGraph_mono G (Finset.Subset.trans Finset.subset_union_right
          Finset.subset_union_left)
      have h_vs_reach : (edgeInducedGraph G S).Reachable v v_s := by
        have hadj := edgeInducedGraph_adj_of_mem G hvs_in_S
        rcases he_vs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (show (edgeInducedGraph G S).Adj v v_s from
            by simpa [G, h1, h2] using hadj).reachable
        · exact (show (edgeInducedGraph G S).Adj v_s v from
            by simpa [G, h1, h2] using hadj).symm.reachable
      have h_wt_reach : (edgeInducedGraph G S).Reachable w w_t := by
        have hadj := edgeInducedGraph_adj_of_mem G hwt_in_S
        rcases he_wt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (show (edgeInducedGraph G S).Adj w w_t from
            by simpa [G, h1, h2] using hadj).reachable
        · exact (show (edgeInducedGraph G S).Adj w_t w from
            by simpa [G, h1, h2] using hadj).symm.reachable
      have hx_cov : x ∈ V_W ∪ V_S ∪ V_T := hcov ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx_cov with hxWS | hxT
      · rcases Finset.mem_union.mp hxWS with hxW | hxS
        · exact (hEW_reach G rfl rfl v hvW x hxW).mono hmonoW
        · exact h_vs_reach.trans ((hES_reach G rfl rfl v_s hvsS x hxS).mono hmonoS)
      · exact ((hEW_reach G rfl rfl v hvW w hwW).mono hmonoW).trans
          (h_wt_reach.trans ((hET_reach G rfl rfl w_t hwtT x hxT).mono hmonoT))
    have hS_card : Nat.card (edgeInducedGraph G S).edgeSet + 1 = Nat.card V := by
      change (edgeInducedGraph G S).edgeSet.ncard + 1 = Nat.card V
      rw [ncard_edgeSet_edgeInducedGraph, card_union_image_eq_size hα_inj (fun u ↦ (hα_inc u).1),
        Nat.card_eq_fintype_card, hF_size]
      have h3 : 3 ≤ Fintype.card V := by omega
      omega
    have hS_acyc : (edgeInducedGraph G S).IsAcyclic :=
      (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hS_conn, hS_card⟩).isAcyclic
    exact (isAlphaTree_iff_size_eq G F).mpr ⟨⟨α, hα_inj, hα_inc, hS_acyc⟩, hF_size⟩
  have h0_ext : (0 : E → ℝ) ∈ Set.extremePoints ℝ G.diffFlowPolytope :=
    (hnd 0 h0_mem).mpr ⟨F, hF_tree, hconf⟩
  rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G h0_mem] at h0_ext
  let φ : V → ℝ := fun u ↦ if u ∈ V_S then 1 else if u ∈ V_T then -1 else 0
  have hφW : ∀ u ∈ V_W, φ u = 0 := fun u hu ↦ by
    have h1 : u ∉ V_S := Finset.disjoint_left.mp hWS hu
    have h2 : u ∉ V_T := Finset.disjoint_left.mp hWT hu
    simp [φ, h1, h2]
  have hφS : ∀ u ∈ V_S, φ u = 1 := fun u hu ↦ by simp [φ, hu]
  have hφT : ∀ u ∈ V_T, φ u = -1 := fun u hu ↦ by
    have h1 : u ∉ V_S := Finset.disjoint_right.mp hST hu
    simp [φ, h1, hu]
  let g : E → ℝ := G.elasticityMatrixᵀ *ᵥ φ
  have hg_ne : g ≠ 0 := fun hzero ↦ by
    have hval := congrFun hzero e_vs
    dsimp only [g, Pi.zero_apply] at hval
    rw [G.elasticityMatrix_transpose_mulVec_apply] at hval
    have hφv : φ v = 0 := hφW v hvW
    have hφvs : φ v_s = 1 := hφS v_s hvsS
    rcases (Finset.mem_filter.mp he_vs_mem).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · rcases he_vs with ⟨_, he_d⟩ | ⟨he_s, _⟩
      · rw [show G.dst e_vs = v_s from he_d, show G.src e_vs = v from hs, hφvs, hφv] at hval
        simp [(G.hb e_vs).ne'] at hval
      · exfalso; exact Finset.disjoint_left.mp hWS (hs ▸ hvW) (he_s ▸ hvsS)
    · rcases he_vs with ⟨_, he_d⟩ | ⟨he_s, _⟩
      · exfalso; exact Finset.disjoint_left.mp hWS (hd ▸ hvW) (he_d ▸ hvsS)
      · rw [show G.dst e_vs = v from hd, show G.src e_vs = v_s from he_s, hφv, hφvs] at hval
        simp [(G.hb e_vs).ne'] at hval
  have hg_EF : ∀ e ∈ E_F, g e = 0 := fun e he ↦ by
    rw [show g e = G.b e * (φ (G.dst e) - φ (G.src e)) from
      G.elasticityMatrix_transpose_mulVec_apply φ e]
    rcases hsame_part e he with ⟨hs, hd⟩ | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hφW _ hs, hφW _ hd, sub_self, mul_zero]
    · rw [hφS _ hs, hφS _ hd, sub_self, mul_zero]
    · rw [hφT _ hs, hφT _ hd, sub_self, mul_zero]
  have hsum_vs : ∑ e ∈ E_vs, b e = 1 := by
    have hcongr : ∑ e ∈ E_vs, b e = ∑ _e ∈ E_vs, (1 / (E_vs.card : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by simp [b, he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e_vs, he_vs_mem⟩).ne')]
  have hsum_vt : ∑ e ∈ E_vt, b e = 1 := by
    have hcongr : ∑ e ∈ E_vt, b e = ∑ _e ∈ E_vt, (1 / (E_vt.card : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        have h1 : e ∉ E_vs := Finset.disjoint_right.mp hvs_vt he
        simp [b, h1, he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e_vt, he_vt_mem⟩).ne')]
  have hsum_ws : ∑ e ∈ E_ws, b e = 1 := by
    have hcongr : ∑ e ∈ E_ws, b e = ∑ _e ∈ E_ws, (1 / (E_ws.card : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        have h1 : e ∉ E_vs := Finset.disjoint_right.mp hvs_ws he
        have h2 : e ∉ E_vt := Finset.disjoint_right.mp hvt_ws he
        simp [b, h1, h2, he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e_ws, he_ws_mem⟩).ne')]
  have hsum_wt : ∑ e ∈ E_wt, b e = 1 := by
    have hcongr : ∑ e ∈ E_wt, b e = ∑ _e ∈ E_wt, (1 / (E_wt.card : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        have h1 : e ∉ E_vs := Finset.disjoint_right.mp hvs_wt he
        have h2 : e ∉ E_vt := Finset.disjoint_right.mp hvt_wt he
        have h3 : e ∉ E_ws := Finset.disjoint_right.mp hws_wt he
        simp [b, h1, h2, h3, he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨e_wt, he_wt_mem⟩).ne')]
  have hnodal_zero : ∀ u : V, u = v ∨ u = w →
      (-(G.incidenceMatrix *ᵥ g) u) = 0 := fun u hu ↦ by
    have huW : u ∈ V_W := by rcases hu with rfl | rfl <;> assumption
    have hφu : φ u = 0 := hφW u huW
    change (-(G.incidenceMatrix *ᵥ g)) u = 0
    rw [G.neg_incidenceMatrix_mulVec_apply, G.deltaOut_def, G.deltaIn_def,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have hterm : ∀ e : E,
        (if G.src e = u then g e else 0) - (if G.dst e = u then g e else 0) =
          (if (src e = u ∧ dst e ∈ V_S) ∨ (dst e = u ∧ src e ∈ V_S) then b e else 0) -
          (if (src e = u ∧ dst e ∈ V_T) ∨ (dst e = u ∧ src e ∈ V_T) then b e else 0) := by
      intro e
      have hge : g e = b e * (φ (dst e) - φ (src e)) :=
        G.elasticityMatrix_transpose_mulVec_apply φ e
      change (if src e = u then g e else 0) - (if dst e = u then g e else 0) = _
      by_cases hs : src e = u
      · have hd : dst e ≠ u := fun h ↦ hnl e (hs.trans h.symm)
        simp only [hs, ↓reduceIte, hd, hge, hφu, sub_zero, true_and]
        have h_cov : dst e ∈ V_W ∪ V_S ∪ V_T := hcov ▸ Finset.mem_univ _
        rcases Finset.mem_union.mp h_cov with hWS_e | hT_e
        · rcases Finset.mem_union.mp hWS_e with hW_e | hS_e
          · have h1 : dst e ∉ V_S := Finset.disjoint_left.mp hWS hW_e
            have h2 : dst e ∉ V_T := Finset.disjoint_left.mp hWT hW_e
            simp [hφW _ hW_e, h1, h2]
          · have h2 : dst e ∉ V_T := Finset.disjoint_left.mp hST hS_e
            simp [hφS _ hS_e, hS_e, h2]
        · have h1 : dst e ∉ V_S := Finset.disjoint_right.mp hST hT_e
          simp [hφT _ hT_e, h1, hT_e]
      · by_cases hd : dst e = u
        · simp only [hs, ↓reduceIte, hd, hge, hφu, zero_sub, mul_neg, sub_neg_eq_add,
            false_and, true_and, false_or]
          have h_cov : src e ∈ V_W ∪ V_S ∪ V_T := hcov ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp h_cov with hWS_e | hT_e
          · rcases Finset.mem_union.mp hWS_e with hW_e | hS_e
            · have h1 : src e ∉ V_S := Finset.disjoint_left.mp hWS hW_e
              have h2 : src e ∉ V_T := Finset.disjoint_left.mp hWT hW_e
              simp [hφW _ hW_e, h1, h2]
            · have h2 : src e ∉ V_T := Finset.disjoint_left.mp hST hS_e
              simp [hφS _ hS_e, hS_e, h2]
          · have h1 : src e ∉ V_S := Finset.disjoint_right.mp hST hT_e
            simp [hφT _ hT_e, h1, hT_e]
        · simp [hs, hd]
    rw [Finset.sum_congr rfl (fun e _ ↦ hterm e), Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    rcases hu with rfl | rfl
    · change ∑ e ∈ E_vs, b e - ∑ e ∈ E_vt, b e = 0
      rw [hsum_vs, hsum_vt, sub_self]
    · change ∑ e ∈ E_ws, b e - ∑ e ∈ E_wt, b e = 0
      rw [hsum_ws, hsum_wt, sub_self]
  have hmem_pm : ∀ (s : ℝ) (hs_eq : s = 1 ∨ s = -1), s • g ∈ G.diffFlowPolytope := by
    intro s hs_eq
    refine ⟨⟨s • φ, by rw [Matrix.mulVec_smul, show G.elasticityMatrixᵀ *ᵥ φ = g from rfl]⟩,
      fun u ↦ ?_, fun e ↦ ?_⟩
    · by_cases hu : u = v ∨ u = w
      · have hzero : -(G.incidenceMatrix *ᵥ (s • g)) u = 0 := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            show -(s * (G.incidenceMatrix *ᵥ g) u) = s * (-(G.incidenceMatrix *ᵥ g) u) by ring,
            hnodal_zero u hu, mul_zero]
        rw [hzero]; simp [G, hu]
      · simp [G, hu]
    · by_cases he : e ∈ E_F
      · simp [G, he, hg_EF e he]
      · simp [G, he]
  have hplus : (0 : E → ℝ) + g ∈ G.diffFlowPolytope := by
    simpa [zero_add, one_smul] using hmem_pm 1 (Or.inl rfl)
  have hminus : (0 : E → ℝ) - g ∈ G.diffFlowPolytope := by
    simpa [zero_sub, neg_one_smul] using hmem_pm (-1) (Or.inr rfl)
  exact h0_ext ⟨g, hg_ne, G.isDiffFlow_elasticity_mulVec φ, hplus, hminus⟩

end CactusBackward

end Papers.arxiv_2308_07396
