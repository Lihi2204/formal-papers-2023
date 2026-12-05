module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.PureCycleReduction

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_13769.FixedPointSpecial

/-!
# Theorem 3: Upper Bounds on Pure 2-Cycles

Formalization of **Theorem 3 (`theo:3`)** of Turau (`arXiv:2312.13769`, `main.tex:193-196`,
`main.tex:1153-1211`): for every finite tree $T$ with $n$ nodes and maximum degree $\Delta$,
$|E_{pure}(T)| \le \mathbb{F}_{\lfloor n / 2 \rfloor}$ and
$|\mathcal{P}_{\mathcal{M}}(T)| \le \min(2^{n - \Delta}, 2 \mathbb{F}_{\lfloor n / 2 \rfloor})$.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

private theorem no_triangle_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  have hp1 : (Walk.cons hxy Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne])
  have hp2 : (Walk.cons hxz (Walk.cons hyz.symm Walk.nil)).IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hyz.ne.symm]))
      (by simp [hxz.ne, hxy.ne])
  have heq := (hT.existsUnique_path x y).unique hp1 hp2
  have hlen := congrArg Walk.length heq
  simp at hlen

private theorem no_four_cycle_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v₁ v₂ z : V} (huv1 : G.Adj u v₁) (huv2 : G.Adj u v₂)
    (hv1z : G.Adj v₁ z) (hv2z : G.Adj v₂ z) (hv12 : v₁ ≠ v₂) (hzu : z ≠ u) : False := by
  have hp1 : (Walk.cons huv1 (Walk.cons hv1z Walk.nil)).IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv1z.ne]))
      (by simp [huv1.ne, hzu.symm])
  have hp2 : (Walk.cons huv2 (Walk.cons hv2z Walk.nil)).IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hv2z.ne]))
      (by simp [huv2.ne, hzu.symm])
  have heq := (hT.existsUnique_path u z).unique hp1 hp2
  have hv := congrArg (fun p : G.Walk u z ↦ p.getVert 1) heq
  exact hv12 (by simpa using hv)

/-- Core upper bound for **Theorem 3** (`main.tex:1153-1211`): for every finite tree $T$ with $n$
nodes, $|E_{pure}(T)| \le \mathbb{F}_{\lfloor n / 2 \rfloor}$. -/
theorem card_ePure_le_fib_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (ePure G).card ≤ Nat.fib (Fintype.card V / 2) := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.IsTree → Fintype.card W = n →
      (ePure H).card ≤ Nat.fib (n / 2) from
    this (Fintype.card V) G hT rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hH hcard
    have : Nonempty W := hH.connected.nonempty
    -- Base case: n ≤ 5 ⇒ E^3(H) = ∅
    by_cases hn5 : n ≤ 5
    · by_cases hn1 : n ≤ 1
      · have hzero : (ePure H).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro F hF
          obtain ⟨v⟩ := hH.connected.nonempty
          have hd0 : H.degree v = 0 := by have := H.degree_lt_card_verts v; omega
          have hlt := (isPLegal_iff.mp (mem_ePure_iff.mp hF)).2 v
          omega
        omega
      · have he3_empty : highDegEdges H 3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he3 := mem_highDegEdges_iff.mp he
          have hadj := SimpleGraph.mem_edgeFinset.mp he3.1
          induction e using Sym2.ind with
          | _ x y =>
            have hx3 : 3 ≤ H.degree x := he3.2 x (Sym2.mem_mk_left x y)
            have hy3 : 3 ≤ H.degree y := he3.2 y (Sym2.mem_mk_right x y)
            have hxy : H.Adj x y := hadj
            have hdisj : Disjoint ((H.neighborFinset x).erase y)
                ((H.neighborFinset y).erase x) := by
              rw [Finset.disjoint_left]; intro z hz1 hz2
              have hxz := (SimpleGraph.mem_neighborFinset H x z).mp (Finset.mem_erase.mp hz1).2
              have hyz := (SimpleGraph.mem_neighborFinset H y z).mp (Finset.mem_erase.mp hz2).2
              exact no_triangle_of_isTree hH hxy hxz hyz
            have hnot_xy : Disjoint ({x, y} : Finset W)
                ((H.neighborFinset x).erase y ∪ (H.neighborFinset y).erase x) := by
              rw [Finset.disjoint_left]; intro z hz1 hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
              simp only [Finset.mem_union, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz2
              rcases hz1 with rfl | rfl
              · rcases hz2 with ⟨_, h⟩ | ⟨h, _⟩
                · exact H.loopless.irrefl z h
                · exact h rfl
              · rcases hz2 with ⟨h, _⟩ | ⟨_, h⟩
                · exact h rfl
                · exact H.loopless.irrefl z h
            have hU := Finset.card_le_univ
              (({x, y} : Finset W) ∪ ((H.neighborFinset x).erase y ∪ (H.neighborFinset y).erase x))
            rw [Finset.card_union_of_disjoint hnot_xy, Finset.card_pair hxy.ne,
              Finset.card_union_of_disjoint hdisj,
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H x y).mpr hxy),
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H y x).mpr hxy.symm),
              SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hU
            omega
        have hle1 : (ePure H).card ≤ 1 := by
          have := card_ePure_le_two_pow_highDegEdges H
          rw [he3_empty, Finset.card_empty] at this
          simpa using this
        have hfib1 : 1 ≤ Nat.fib (n / 2) := Nat.fib_pos.mpr (by omega)
        omega
    -- Case 1: some vertex has degree 2 → suppress it
    by_cases hex2 : ∃ w : W, H.degree w = 2
    · obtain ⟨w, hw⟩ := hex2
      have hcard' : Fintype.card (↑({w}ᶜ : Set W)) = n - 1 := by
        have h1 : Fintype.card (↑({w}ᶜ : Set W)) = (Finset.univ.erase w).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
             fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
      have hih := ih (n - 1) (by omega) (suppressVertex H w) (isTree_suppressVertex hH hw) hcard'
      exact (card_ePure_le_suppressVertex hH hw).trans (hih.trans (Nat.fib_mono (by omega)))
    -- Case 2: n ≥ 6 and no vertex has degree 2
    push Not at hex2
    have hdeg_ge3 : ∀ x : W, IsInner H x → 3 ≤ H.degree x := fun x hx ↦ by
      have h2 := isInner_iff.mp hx; have hne := hex2 x; omega
    have hdeg_pos : ∀ x : W, 1 ≤ H.degree x := fun x ↦ by
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨p⟩ := hH.connected x y
      cases p with
      | nil => exact False.elim (hy rfl)
      | @cons _ z _ hxz _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset H x z).mpr hxz⟩
    -- Check if any vertex triggers lem_remPure
    by_cases hrem : ∃ w : W, ((H.neighborFinset w).filter (IsInner H)).card + 1 <
        ((H.neighborFinset w).filter (IsLeaf H)).card
    · obtain ⟨w, hgt⟩ := hrem
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega :
        0 < ((H.neighborFinset w).filter (IsLeaf H)).card)
      rcases Finset.mem_filter.mp hv_mem with ⟨hv_nbr, hv_leaf⟩
      have hvw : H.Adj v w := ((SimpleGraph.mem_neighborFinset H w v).mp hv_nbr).symm
      have hv1 : H.degree v = 1 := isLeaf_iff.mp hv_leaf
      rw [lem_remPure hvw hv1 hgt]
      have hcard' : Fintype.card (↑({v}ᶜ : Set W)) = n - 1 := by
        have h1 : Fintype.card (↑({v}ᶜ : Set W)) = (Finset.univ.erase v).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
             fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      have hih := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W))
        (isTree_induce_compl_singleton hH hv1) hcard'
      exact hih.trans (Nat.fib_mono (by omega))
    -- No vertex triggers lem_remPure: ∀ w, n_l(w) ≤ n_i(w) + 1
    push Not at hrem
    -- Partition of neighborFinset into inner and leaf neighbors
    have hnbr_part : ∀ w : W,
        ((H.neighborFinset w).filter (IsInner H)).card +
        ((H.neighborFinset w).filter (IsLeaf H)).card = H.degree w := fun w ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hdisj : Disjoint ((H.neighborFinset w).filter (IsInner H))
          ((H.neighborFinset w).filter (IsLeaf H)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [Finset.mem_filter, isInner_iff, isLeaf_iff] at h1 h2; omega
      have hunion : (H.neighborFinset w).filter (IsInner H) ∪
          (H.neighborFinset w).filter (IsLeaf H) = H.neighborFinset w := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, isInner_iff, isLeaf_iff]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          have h1 := hdeg_pos z
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact Or.inr ⟨hz, h.symm⟩
          · exact Or.inl ⟨hz, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Work in the leaf-pruned tree T_L = leafPruned H on inner nodes
    have hine : (innerNodes H).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall1 : ∀ x : W, H.degree x = 1 := fun x ↦ by
        have hnot : x ∉ innerNodes H := by rw [hempty]; simp
        rw [mem_innerNodes_iff] at hnot
        have h1 := hdeg_pos x; omega
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
      have hce := hH.card_edgeFinset
      have hsum_eq : ∑ x : W, H.degree x = n := by
        rw [Finset.sum_congr rfl fun x _ ↦ hall1 x, Finset.sum_const, Finset.card_univ,
          hcard, smul_eq_mul, mul_one]
      omega
    have hTL : (leafPruned H).IsTree := isTree_leafPruned hH hine
    have hcard_TL : Fintype.card (LeafPrunedVert H) = (innerNodes H).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.val, mem_innerNodes_iff.mpr (isInner_iff.mp x.prop)⟩,
         fun x ↦ ⟨x.val, isInner_iff.mpr (mem_innerNodes_iff.mp x.prop)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    -- Subcase 2a: |innerNodes H| ≤ 2 ⇒ |E^3(H)| ≤ 1 ⇒ |ePure H| ≤ 2 ≤ F_{n/2}
    by_cases hI2 : (innerNodes H).card ≤ 2
    · have he3_le1 : (highDegEdges H 3).card ≤ 1 := by
        let embI : LeafPrunedVert H ↪ W := Function.Embedding.subtype _
        have hsub : highDegEdges H 3 ⊆ (leafPruned H).edgeFinset.map embI.sym2Map := by
          intro e he
          have he3 := mem_highDegEdges_iff.mp he
          have hadj := SimpleGraph.mem_edgeFinset.mp he3.1
          induction e using Sym2.ind with
          | _ a b =>
            have ha : IsInner H a :=
              isInner_iff.mpr (by have := he3.2 a (Sym2.mem_mk_left a b); omega)
            have hb : IsInner H b :=
              isInner_iff.mpr (by have := he3.2 b (Sym2.mem_mk_right a b); omega)
            exact Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
              SimpleGraph.mem_edgeFinset.mpr (leafPruned_adj_iff.mpr hadj), rfl⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_map] at h1
        have hce := hTL.card_edgeFinset
        omega
      have hle2 : (ePure H).card ≤ 2 :=
        (card_ePure_le_two_pow_highDegEdges H).trans (Nat.pow_le_pow_right (by omega) he3_le1)
      have hfib3 : 2 ≤ Nat.fib (n / 2) :=
        (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
      omega
    -- Subcase 2b: 3 ≤ |innerNodes H|; pick a leaf r₀ of T_L so some vertex has dist(r₀, ·) ≥ 2
    have hleaves_TL_pos : 2 ≤ (leaves (leafPruned H)).card := by
      have hlf := card_leaves_eq_two_add_sum_deg hTL (by omega)
      omega
    obtain ⟨r₀, hr₀_leaf⟩ := Finset.card_pos.mp (by omega : 0 < (leaves (leafPruned H)).card)
    have hr₀_deg1 : (leafPruned H).degree r₀ = 1 := mem_leaves_iff.mp hr₀_leaf
    have hdist_ge2 : ∃ x : LeafPrunedVert H, 2 ≤ (leafPruned H).dist r₀ x := by
      have hcard_nbr1 : ((leafPruned H).neighborFinset r₀).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hr₀_deg1]
      obtain ⟨y, hy_nbr⟩ := Finset.card_eq_one.mp hcard_nbr1
      have hpair_lt : ({r₀, y} : Finset (LeafPrunedVert H)).card <
          (Finset.univ : Finset (LeafPrunedVert H)).card := by
        have hle2 : ({r₀, y} : Finset (LeafPrunedVert H)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ]
        omega
      obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
      refine ⟨x, ?_⟩
      by_contra hlt2
      have h0 : (leafPruned H).dist r₀ x ≠ 0 := fun hd0 ↦ by
        rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 with h | h
        · exact hx_not.1 h.symm
        · exact h (hTL.connected r₀ x)
      have h1 : (leafPruned H).dist r₀ x ≠ 1 := fun hd1 ↦ by
        have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hd1
        have hm : x ∈ (leafPruned H).neighborFinset r₀ :=
          (SimpleGraph.mem_neighborFinset _ r₀ x).mpr hadj
        rw [hy_nbr, Finset.mem_singleton] at hm
        exact hx_not.2 hm
      omega
    obtain ⟨v₀, u, hv₀u, hv₀_deg1, hur, hdu, hv₀_max, hchild_u⟩ :=
      exists_max_dist_leaf_and_parent hTL r₀ hdist_ge2
    -- Children of u in T_L (neighbors of u in T_L at distance dist(r₀, u) + 1)
    let L_u : Finset (LeafPrunedVert H) :=
      (leafPruned H).neighborFinset u |>.filter
        (fun v ↦ (leafPruned H).dist r₀ v = (leafPruned H).dist r₀ u + 1)
    have hv₀_mem_Lu : v₀ ∈ L_u := Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ u v₀).mpr hv₀u.symm, hdu.symm⟩
    -- Every v ∈ L_u has degree 1 in T_L, hence n_i(v) = 1, hence n_l(v) = 2 and deg_H(v) = 3!
    have hdeg_Lu : ∀ v ∈ L_u,
        (leafPruned H).degree v = 1 ∧
        H.degree v.val = 3 ∧
        ((H.neighborFinset v.val).filter (IsLeaf H)).card = 2 ∧
        (H.neighborFinset v.val).filter (IsInner H) = {u.val} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_nbr, hv_dist⟩
      have huv : (leafPruned H).Adj u v := (SimpleGraph.mem_neighborFinset _ u v).mp hv_nbr
      have hv_deg1 : (leafPruned H).degree v = 1 := hchild_u v huv hv_dist
      have hni_eq : (H.neighborFinset v.val).filter (IsInner H) = {u.val} := by
        have hcard_i : ((H.neighborFinset v.val).filter (IsInner H)).card = 1 := by
          rw [← hv_deg1, ← SimpleGraph.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset H v.val x.val).mpr
                (leafPruned_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ v x).mp hx)), x.prop⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hz_nbr, hz_in⟩
            exact ⟨⟨z, hz_in⟩, (SimpleGraph.mem_neighborFinset _ v _).mpr
              (leafPruned_adj_iff.mpr ((SimpleGraph.mem_neighborFinset H v.val z).mp hz_nbr)), rfl⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_i
        have hu_in : u.val ∈ (H.neighborFinset v.val).filter (IsInner H) :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H v.val u.val).mpr
            (leafPruned_adj_iff.mp huv.symm), u.prop⟩
        rw [hz, Finset.mem_singleton] at hu_in
        rw [hz, hu_in]
      have hni1 : ((H.neighborFinset v.val).filter (IsInner H)).card = 1 := by
        rw [hni_eq, Finset.card_singleton]
      have hnl_le := hrem v.val
      have hpart := hnbr_part v.val
      have hv3 := hdeg_ge3 v.val v.prop
      exact ⟨hv_deg1, by omega, by omega, hni_eq⟩
    -- Helper: leaf neighbors of v ∈ L_u in H
    have hleaf_pair : ∀ v ∈ L_u, ∃ a b : W, a ≠ b ∧
        (H.neighborFinset v.val).filter (IsLeaf H) = {a, b} ∧
        H.neighborFinset v.val = {u.val, a, b} := by
      intro v hv
      obtain ⟨_, hv3, hnl2, hni_eq⟩ := hdeg_Lu v hv
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hnl2
      refine ⟨a, b, hab, hpair, ?_⟩
      have hunion : (H.neighborFinset v.val).filter (IsInner H) ∪
          (H.neighborFinset v.val).filter (IsLeaf H) = H.neighborFinset v.val := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, isInner_iff, isLeaf_iff]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          have h1 := hdeg_pos z
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact Or.inr ⟨hz, h.symm⟩
          · exact Or.inl ⟨hz, h⟩
      rw [← hunion, hni_eq, hpair]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    -- Subcase 2b(i): u has a leaf neighbor u' in H
    by_cases hu_leaf : ∃ u' : W, H.Adj u.val u' ∧ H.degree u' = 1
    · obtain ⟨u', huu', hu'1⟩ := hu_leaf
      obtain ⟨a, b, hab, hpair, hnv₀⟩ := hleaf_pair v₀ hv₀_mem_Lu
      obtain ⟨_, hv₀3, _, _⟩ := hdeg_Lu v₀ hv₀_mem_Lu
      have hv₀_adj_a : H.Adj v₀.val a := (SimpleGraph.mem_neighborFinset H v₀.val a).mp
        (by rw [hnv₀]; simp)
      have hv₀_adj_b : H.Adj v₀.val b := (SimpleGraph.mem_neighborFinset H v₀.val b).mp
        (by rw [hnv₀]; simp)
      have ha1 : H.degree a = 1 := isLeaf_iff.mp (Finset.mem_filter.mp
        (by rw [hpair]; simp : a ∈ (H.neighborFinset v₀.val).filter (IsLeaf H))).2
      have hb1 : H.degree b = 1 := isLeaf_iff.mp (Finset.mem_filter.mp
        (by rw [hpair]; simp : b ∈ (H.neighborFinset v₀.val).filter (IsLeaf H))).2
      have huv₀ : H.Adj u.val v₀.val := leafPruned_adj_iff.mp hv₀u.symm
      let e₁ : Sym2 W := s(u.val, v₀.val)
      let S0 := (ePure H).filter (fun F ↦ e₁ ∉ F)
      let S1 := (ePure H).filter (fun F ↦ e₁ ∈ F)
      have hsplit : (ePure H).card = S0.card + S1.card := by
        have := Finset.card_filter_add_card_filter_not (s := ePure H) (p := fun F ↦ e₁ ∈ F)
        dsimp only [S0, S1]; omega
      -- S0 injects into ePure (H \ {a, b}) on n - 2 vertices
      let D0 : Finset W := {a, b}
      let R0 : Set W := (↑D0 : Set W)ᶜ
      have hcard_R0 : Fintype.card R0 = n - 2 := by
        have h1 : Fintype.card R0 = (Finset.univ \ D0).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.prop⟩⟩,
             fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.prop).2⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hab, hcard]
      have hleaf_uniq : ∀ l ∈ D0, ∀ z : W, H.Adj l z → z = v₀.val := fun l hl z hlz ↦ by
        have hl1 : H.degree l = 1 := by
          simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl <;> assumption
        have hlv₀ : H.Adj l v₀.val := by
          simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hv₀_adj_a.symm
          · exact hv₀_adj_b.symm
        have hcard1 : (H.neighborFinset l).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hl1]
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
        have h1 : z = q := by
          have hm := (SimpleGraph.mem_neighborFinset H l z).mpr hlz
          rwa [hq, Finset.mem_singleton] at hm
        have h2 : v₀.val = q := by
          have hm := (SimpleGraph.mem_neighborFinset H l v₀.val).mpr hlv₀
          rwa [hq, Finset.mem_singleton] at hm
        exact h1.trans h2.symm
      have hv₀_not_D0 : v₀.val ∉ D0 := fun hm ↦ by
        simp only [D0, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> (rw [h] at hv₀3; omega)
      have hT_R0 : (H.induce R0).IsTree :=
        isTree_induce_compl_of_unique_portal hH hv₀_not_D0
          (fun l hl z _ hlz ↦ hleaf_uniq l hl z hlz)
      have hdeg_R0 : ∀ x : R0, (H.induce R0).degree x =
          if x.val = v₀.val then 1 else H.degree x.val := fun x ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hmap := SimpleGraph.map_neighborFinset_induce (G := H) (s := R0) x
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map] at hc
        have hcard_x : ((H.induce R0).neighborFinset x).card =
            (H.neighborFinset x.val ∩ R0.toFinset).card := by convert hc
        rw [hcard_x]
        split_ifs with hxv
        · have heq : H.neighborFinset x.val ∩ R0.toFinset = {u.val} := by
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R0, Set.mem_compl_iff,
              Finset.mem_coe, D0, Finset.mem_insert, Finset.mem_singleton, not_or]
            rw [hxv, hnv₀]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hza, hzb⟩
              · rfl
              · exact False.elim (hza rfl)
              · exact False.elim (hzb rfl)
            · rintro rfl
              refine ⟨Or.inl rfl, ?_, ?_⟩
              · intro h; have := hdeg_ge3 u.val u.prop; rw [h] at this; omega
              · intro h; have := hdeg_ge3 u.val u.prop; rw [h] at this; omega
          rw [heq, Finset.card_singleton]
        · have heq : H.neighborFinset x.val ∩ R0.toFinset = H.neighborFinset x.val := by
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R0, Set.mem_compl_iff,
              Finset.mem_coe, and_iff_left_iff_imp]
            intro hz hzD
            exact hxv (hleaf_uniq z hzD x.val
              ((SimpleGraph.mem_neighborFinset H x.val z).mp hz).symm)
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      let embR0 : R0 ↪ W := Function.Embedding.subtype _
      have hS0_le : S0.card ≤ (ePure (H.induce R0)).card := by
        refine Finset.card_le_card_of_injOn
          (fun F ↦ (H.induce R0).edgeFinset.filter (fun y ↦ embR0.sym2Map y ∈ F)) ?_ ?_
        · intro F hF
          rw [Finset.mem_coe, Finset.mem_filter] at hF
          have hsub3 := subset_highDegEdges_three_of_mem_ePure hF.1
          rw [mem_ePure_iff, isPLegal_iff] at hF
          rw [Finset.mem_coe, mem_ePure_iff, isPLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          let F' := (H.induce R0).edgeFinset.filter (fun y ↦ embR0.sym2Map y ∈ F)
          have hsubF : F'.map embR0.sym2Map ⊆ F := fun z hz ↦ by
            rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
          have hdeg_le : edgeDeg F' x ≤ edgeDeg F x.val := by
            have h1 : edgeDeg F' x = edgeDeg (F'.map embR0.sym2Map) x.val := by
              simpa [embR0] using (edgeDeg_map embR0 F' x).symm
            rw [h1]; exact edgeDeg_mono hsubF x.val
          rw [hdeg_R0 x]
          change 2 * edgeDeg F' x < _
          split_ifs with hxv
          · have hzero : edgeDeg F v₀.val = 0 := by
              rw [edgeDeg_eq_zero_iff]
              intro z hz hvz
              have hspec := Sym2.other_spec hvz
              have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
              have hadj_o : H.Adj v₀.val (Sym2.Mem.other hvz) := by
                have := SimpleGraph.mem_edgeFinset.mp hz3.1; rwa [← hspec] at this
              have ho_mem : Sym2.Mem.other hvz ∈ H.neighborFinset v₀.val :=
                (SimpleGraph.mem_neighborFinset H v₀.val _).mpr hadj_o
              rw [hnv₀, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ho_mem
              rcases ho_mem with hu_eq | ha_eq | hb_eq
              · have hz_eq : z = e₁ := by rw [← hspec, hu_eq, Sym2.eq_swap]
                exact hF.2 (hz_eq ▸ hz)
              · have hmem_o : Sym2.Mem.other hvz ∈ z := by
                  have h := Sym2.mem_mk_right v₀.val (Sym2.Mem.other hvz); rwa [hspec] at h
                have := hz3.2 _ hmem_o; rw [ha_eq, ha1] at this; omega
              · have hmem_o : Sym2.Mem.other hvz ∈ z := by
                  have h := Sym2.mem_mk_right v₀.val (Sym2.Mem.other hvz); rwa [hspec] at h
                have := hz3.2 _ hmem_o; rw [hb_eq, hb1] at this; omega
            rw [hxv] at hdeg_le; omega
          · have := hF.1.2 x.val; omega
        · intro F₁ hF₁ F₂ hF₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
          have hrec : ∀ F ∈ ePure H,
              ((H.induce R0).edgeFinset.filter (fun y ↦ embR0.sym2Map y ∈ F)).map
                embR0.sym2Map = F := fun F hF ↦ by
            have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
            ext z; simp only [Finset.mem_map, Finset.mem_filter]
            constructor
            · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
            · intro hz
              have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
              have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
              induction z using Sym2.ind with
              | _ x y =>
                have hxR : x ∈ R0 := fun hm ↦ by
                  simp only [D0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
                  have := hz3.2 x (Sym2.mem_mk_left x y)
                  rcases hm with h | h <;> (rw [h] at this; omega)
                have hyR : y ∈ R0 := fun hm ↦ by
                  simp only [D0, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
                  have := hz3.2 y (Sym2.mem_mk_right x y)
                  rcases hm with h | h <;> (rw [h] at this; omega)
                exact ⟨s(⟨x, hxR⟩, ⟨y, hyR⟩), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
          dsimp only at heq
          rw [← hrec F₁ hF₁.1, ← hrec F₂ hF₂.1, heq]
      -- S1 injects into ePure (H \ {u', v₀, a, b}) on n - 4 vertices
      let D1 : Finset W := {u', v₀.val, a, b}
      let R1 : Set W := (↑D1 : Set W)ᶜ
      have hu'_ne_v₀ : u' ≠ v₀.val := fun h ↦ by rw [h] at hu'1; omega
      have hu'_ne_a : u' ≠ a := fun h ↦
        no_triangle_of_isTree hH huv₀ huu' (h ▸ hv₀_adj_a)
      have hu'_ne_b : u' ≠ b := fun h ↦
        no_triangle_of_isTree hH huv₀ huu' (h ▸ hv₀_adj_b)
      have hv₀_ne_a : v₀.val ≠ a := hv₀_adj_a.ne
      have hv₀_ne_b : v₀.val ≠ b := hv₀_adj_b.ne
      have hcard_D1 : D1.card = 4 := by
        dsimp only [D1]
        rw [Finset.card_insert_of_notMem (by simp [hu'_ne_v₀, hu'_ne_a, hu'_ne_b]),
          Finset.card_insert_of_notMem (by simp [hv₀_ne_a, hv₀_ne_b]), Finset.card_pair hab]
      have hcard_R1 : Fintype.card R1 = n - 4 := by
        have h1 : Fintype.card R1 = (Finset.univ \ D1).card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.prop⟩⟩,
             fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.prop).2⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          hcard_D1, hcard]
      have hu_R1 : u.val ∈ R1 := fun hm ↦ by
        simp only [D1, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
        have hu3 := hdeg_ge3 u.val u.prop
        rcases hm with h | h | h | h
        · rw [h] at hu3; omega
        · exact huv₀.ne h
        · rw [h] at hu3; omega
        · rw [h] at hu3; omega
      have hD1_adj : ∀ d ∈ D1, ∀ z : W, z ∈ R1 → H.Adj d z →
          z = u.val ∧ (d = u' ∨ d = v₀.val) := by
        intro d hd z hzR hdz
        simp only [D1, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd | hd | hd | hd
        · rw [hd] at hdz
          have hcard1 : (H.neighborFinset u').card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hu'1]
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
          have h1 : z = q := by
            have hm := (SimpleGraph.mem_neighborFinset H u' z).mpr hdz
            rwa [hq, Finset.mem_singleton] at hm
          have h2 : u.val = q := by
            have hm := (SimpleGraph.mem_neighborFinset H u' u.val).mpr huu'.symm
            rwa [hq, Finset.mem_singleton] at hm
          exact ⟨h1.trans h2.symm, Or.inl hd⟩
        · rw [hd] at hdz
          have hm := (SimpleGraph.mem_neighborFinset H v₀.val z).mpr hdz
          rw [hnv₀, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact ⟨h, Or.inr hd⟩
          · exact False.elim (hzR (by simp [D1, h]))
          · exact False.elim (hzR (by simp [D1, h]))
        · rw [hd] at hdz
          have hcard1 : (H.neighborFinset a).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, ha1]
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
          have h1 : z = q := by
            have hm := (SimpleGraph.mem_neighborFinset H a z).mpr hdz
            rwa [hq, Finset.mem_singleton] at hm
          have h2 : v₀.val = q := by
            have hm := (SimpleGraph.mem_neighborFinset H a v₀.val).mpr hv₀_adj_a.symm
            rwa [hq, Finset.mem_singleton] at hm
          exact False.elim (hzR (by simp [D1, h1.trans h2.symm]))
        · rw [hd] at hdz
          have hcard1 : (H.neighborFinset b).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hb1]
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
          have h1 : z = q := by
            have hm := (SimpleGraph.mem_neighborFinset H b z).mpr hdz
            rwa [hq, Finset.mem_singleton] at hm
          have h2 : v₀.val = q := by
            have hm := (SimpleGraph.mem_neighborFinset H b v₀.val).mpr hv₀_adj_b.symm
            rwa [hq, Finset.mem_singleton] at hm
          exact False.elim (hzR (by simp [D1, h1.trans h2.symm]))
      have hT_R1 : (H.induce R1).IsTree :=
        isTree_induce_compl_of_unique_portal hH hu_R1
          (fun d hd z hz hdz ↦ (hD1_adj d hd z hz hdz).1)
      have hdeg_R1 : ∀ x : R1, (H.induce R1).degree x =
          if x.val = u.val then H.degree u.val - 2 else H.degree x.val := fun x ↦ by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hmap := SimpleGraph.map_neighborFinset_induce (G := H) (s := R1) x
        have hc := congrArg Finset.card hmap
        rw [Finset.card_map] at hc
        have hcard_x : ((H.induce R1).neighborFinset x).card =
            (H.neighborFinset x.val ∩ R1.toFinset).card := by convert hc
        rw [hcard_x]
        split_ifs with hxu
        · have heq : H.neighborFinset x.val ∩ R1.toFinset =
              H.neighborFinset u.val \ {u', v₀.val} := by
            rw [hxu]
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R1, Set.mem_compl_iff,
              Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz, hnot⟩
              refine ⟨hz, fun h ↦ hnot ?_⟩
              rcases h with rfl | rfl <;> simp [D1]
            · rintro ⟨hz, hnot⟩
              refine ⟨hz, fun hzD ↦ hnot ?_⟩
              exact (hD1_adj z hzD u.val hu_R1
                ((SimpleGraph.mem_neighborFinset H u.val z).mp hz).symm).2
          have hsub : ({u', v₀.val} : Finset W) ⊆ H.neighborFinset u.val := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact huu'
            · exact huv₀
          rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_pair hu'_ne_v₀,
            SimpleGraph.card_neighborFinset_eq_degree]
        · have heq : H.neighborFinset x.val ∩ R1.toFinset = H.neighborFinset x.val := by
            ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R1, Set.mem_compl_iff,
              Finset.mem_coe, and_iff_left_iff_imp]
            intro hz hzD
            exact hxu (hD1_adj z hzD x.val x.prop
              ((SimpleGraph.mem_neighborFinset H x.val z).mp hz).symm).1
          rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      let embR1 : R1 ↪ W := Function.Embedding.subtype _
      have hS1_le : S1.card ≤ (ePure (H.induce R1)).card := by
        refine Finset.card_le_card_of_injOn
          (fun F ↦ (H.induce R1).edgeFinset.filter (fun y ↦ embR1.sym2Map y ∈ F.erase e₁)) ?_ ?_
        · intro F hF
          rw [Finset.mem_coe, Finset.mem_filter] at hF
          rw [mem_ePure_iff, isPLegal_iff] at hF
          rw [Finset.mem_coe, mem_ePure_iff, isPLegal_iff]
          refine ⟨Finset.filter_subset _ _, fun x ↦ ?_⟩
          let F' := (H.induce R1).edgeFinset.filter (fun y ↦ embR1.sym2Map y ∈ F.erase e₁)
          have hsubF : F'.map embR1.sym2Map ⊆ F.erase e₁ := fun z hz ↦ by
            rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
          have hdeg_le : edgeDeg F' x ≤ edgeDeg (F.erase e₁) x.val := by
            have h1 : edgeDeg F' x = edgeDeg (F'.map embR1.sym2Map) x.val := by
              simpa [embR1] using (edgeDeg_map embR1 F' x).symm
            rw [h1]; exact edgeDeg_mono hsubF x.val
          rw [hdeg_R1 x]
          change 2 * edgeDeg F' x < _
          split_ifs with hxu
          · have her := edgeDeg_erase_add_one hF.2 (Sym2.mem_mk_left u.val v₀.val)
            have hbd := hF.1.2 u.val
            rw [hxu] at hdeg_le
            omega
          · have hle' := edgeDeg_mono (Finset.erase_subset e₁ F) x.val
            have hbd := hF.1.2 x.val
            omega
        · intro F₁ hF₁ F₂ hF₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
          have hrec : ∀ F ∈ ePure H, e₁ ∈ F →
              ((H.induce R1).edgeFinset.filter (fun y ↦ embR1.sym2Map y ∈ F.erase e₁)).map
                embR1.sym2Map = F.erase e₁ := fun F hF heF ↦ by
            have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
            have hdeg_v₀ : edgeDeg F v₀.val ≤ 1 := by
              have := (isPLegal_iff.mp (mem_ePure_iff.mp hF)).2 v₀.val; omega
            ext z; simp only [Finset.mem_map, Finset.mem_filter]
            constructor
            · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
            · intro hz
              rcases Finset.mem_erase.mp hz with ⟨hze, hzF⟩
              have hz3 := mem_highDegEdges_iff.mp (hsub3 hzF)
              have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
              have hv₀_not : v₀.val ∉ z := fun hvz ↦ by
                have h2 : 2 ≤ edgeDeg F v₀.val := by
                  have hpair' : ({e₁, z} : Finset (Sym2 W)) ⊆ F.filter (v₀.val ∈ ·) := by
                    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rw [Finset.mem_filter]
                    rcases ht with rfl | rfl
                    · exact ⟨heF, Sym2.mem_mk_right u.val v₀.val⟩
                    · exact ⟨hzF, hvz⟩
                  rw [edgeDeg_eq_card_filter]
                  exact (Finset.card_pair hze.symm).symm ▸ Finset.card_le_card hpair'
                omega
              induction z using Sym2.ind with
              | _ x y =>
                have hxR : x ∈ R1 := fun hm ↦ by
                  simp only [D1, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
                  have hx3 := hz3.2 x (Sym2.mem_mk_left x y)
                  rcases hm with h | h | h | h
                  · rw [h] at hx3; omega
                  · exact hv₀_not (h ▸ Sym2.mem_mk_left x y)
                  · rw [h] at hx3; omega
                  · rw [h] at hx3; omega
                have hyR : y ∈ R1 := fun hm ↦ by
                  simp only [D1, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
                  have hy3 := hz3.2 y (Sym2.mem_mk_right x y)
                  rcases hm with h | h | h | h
                  · rw [h] at hy3; omega
                  · exact hv₀_not (h ▸ Sym2.mem_mk_right x y)
                  · rw [h] at hy3; omega
                  · rw [h] at hy3; omega
                exact ⟨s(⟨x, hxR⟩, ⟨y, hyR⟩), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
          dsimp only at heq
          have her_eq : F₁.erase e₁ = F₂.erase e₁ := by
            rw [← hrec F₁ hF₁.1 hF₁.2, ← hrec F₂ hF₂.1 hF₂.2, heq]
          rw [← Finset.insert_erase hF₁.2, ← Finset.insert_erase hF₂.2, her_eq]
      have hih0 := ih (n - 2) (by omega) (H.induce R0) hT_R0 hcard_R0
      have hih1 := ih (n - 4) (by omega) (H.induce R1) hT_R1 hcard_R1
      have hfib_sum : Nat.fib ((n - 2) / 2) + Nat.fib ((n - 4) / 2) = Nat.fib (n / 2) := by
        have e1 : (n - 2) / 2 = (n - 4) / 2 + 1 := by omega
        have e2 : n / 2 = (n - 4) / 2 + 2 := by omega
        rw [e1, e2, Nat.fib_add_two, add_comm]
      omega
    -- Subcase 2b(ii): u has NO leaf neighbors in H; since u ≠ r₀, u has unique parent p in T_L
    push Not at hu_leaf
    have hu_all_inner : ∀ z : W, H.Adj u.val z → IsInner H z := fun z huz ↦ by
      have h1 := hdeg_pos z
      have hne1 : H.degree z ≠ 1 := hu_leaf z huz
      rw [isInner_iff]; omega
    obtain ⟨p, ⟨hup, hdp⟩, hp_uniq⟩ := exists_unique_parent_of_ne_root hTL r₀ u hur
    let d := L_u.card
    have hnbr_u_TL : (leafPruned H).neighborFinset u = insert p L_u := by
      ext v
      simp only [Finset.mem_insert, L_u, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro huv
        rcases hTL.dist_eq_dist_add_one_of_adj r₀ huv with h1 | h2
        · exact Or.inl (hp_uniq v ⟨huv, h1.symm⟩)
        · exact Or.inr ⟨huv, h2⟩
      · rintro (rfl | ⟨huv, _⟩)
        · exact hup
        · exact huv
    have hp_not_Lu : p ∉ L_u := fun hm ↦ by
      have := (Finset.mem_filter.mp hm).2; omega
    have hdeg_u_eq : H.degree u.val = d + 1 := by
      have h1 : (leafPruned H).degree u = d + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_u_TL,
          Finset.card_insert_of_notMem hp_not_Lu]
      rw [← h1, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
      · intro x hx; exact (SimpleGraph.mem_neighborFinset H u.val x.val).mpr
          (leafPruned_adj_iff.mp ((SimpleGraph.mem_neighborFinset _ u x).mp hx))
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro z hz
        have huz := (SimpleGraph.mem_neighborFinset H u.val z).mp hz
        exact ⟨⟨z, hu_all_inner z huz⟩,
          (SimpleGraph.mem_neighborFinset _ u _).mpr (leafPruned_adj_iff.mpr huz), rfl⟩
    have hd2 : 2 ≤ d := by have := hdeg_ge3 u.val u.prop; omega
    -- Delete all d triples {v, v^a, v^b} for v ∈ L_u to obtain T_rem on R (size n - 3d)
    let triple : LeafPrunedVert H → Finset W := fun v ↦
      insert v.val ((H.neighborFinset v.val).filter (IsLeaf H))
    have htriple_card : ∀ v ∈ L_u, (triple v).card = 3 := fun v hv ↦ by
      obtain ⟨_, _, hnl2, _⟩ := hdeg_Lu v hv
      rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]), hnl2]
    have hpw : Set.PairwiseDisjoint (↑L_u : Set (LeafPrunedVert H)) triple := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [triple, Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        isLeaf_iff] at hz1 hz2
      have hv1_ne_v2 : v₁.val ≠ v₂.val := fun h ↦ hne (Subtype.ext h)
      have huv1 : H.Adj u.val v₁.val := leafPruned_adj_iff.mp
        ((SimpleGraph.mem_neighborFinset _ u v₁).mp (Finset.mem_filter.mp hv₁).1)
      have huv2 : H.Adj u.val v₂.val := leafPruned_adj_iff.mp
        ((SimpleGraph.mem_neighborFinset _ u v₂).mp (Finset.mem_filter.mp hv₂).1)
      rcases hz1 with rfl | ⟨hv1z, hz1⟩
      · rcases hz2 with h | ⟨hv2z, hz2⟩
        · exact hv1_ne_v2 h
        · have := hdeg_ge3 v₁.val v₁.prop; omega
      · rcases hz2 with rfl | ⟨hv2z, _⟩
        · have := hdeg_ge3 v₂.val v₂.prop; omega
        · have hzu : z ≠ u.val := fun h ↦ by have := hdeg_ge3 u.val u.prop; rw [h] at hz1; omega
          exact no_four_cycle_of_isTree hH huv1 huv2 hv1z hv2z hv1_ne_v2 hzu
    let D_u : Finset W := L_u.biUnion triple
    have hcard_Du : D_u.card = 3 * d := by
      dsimp only [D_u, d]
      rw [Finset.card_biUnion hpw, Finset.sum_congr rfl htriple_card, Finset.sum_const,
        smul_eq_mul, mul_comm]
    let R : Set W := (↑D_u : Set W)ᶜ
    have hcard_R : Fintype.card R = n - 3 * d := by
      have h1 : Fintype.card R = (Finset.univ \ D_u).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.prop⟩⟩,
           fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.prop).2⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_Du, hcard]
    have hu_R : u.val ∈ R := fun hm ↦ by
      rcases Finset.mem_biUnion.mp hm with ⟨v, hv, huv⟩
      simp only [triple, Finset.mem_insert, Finset.mem_filter, isLeaf_iff] at huv
      rcases huv with h | ⟨_, h1⟩
      · exact ((SimpleGraph.mem_neighborFinset _ u v).mp (Finset.mem_filter.mp hv).1).ne
          (Subtype.ext h)
      · have := hdeg_ge3 u.val u.prop; omega
    have hp_R : p.val ∈ R := fun hm ↦ by
      rcases Finset.mem_biUnion.mp hm with ⟨v, hv, hpv⟩
      simp only [triple, Finset.mem_insert, Finset.mem_filter, isLeaf_iff] at hpv
      rcases hpv with h | ⟨_, h1⟩
      · exact hp_not_Lu (Subtype.ext h ▸ hv)
      · have := hdeg_ge3 p.val p.prop; omega
    -- Every edge between D_u and R is s(v, u) for some v ∈ L_u
    have hcross : ∀ z ∈ D_u, ∀ x ∈ R, H.Adj z x →
        x = u.val ∧ ∃ v ∈ L_u, z = v.val := by
      intro z hz x hx hzx
      rcases Finset.mem_biUnion.mp hz with ⟨v, hv, hzv⟩
      simp only [triple, Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        isLeaf_iff] at hzv
      rcases hzv with rfl | ⟨hvz, hz1⟩
      · obtain ⟨a, b, _, hpair, hnv⟩ := hleaf_pair v hv
        have hx_nbr := (SimpleGraph.mem_neighborFinset H v.val x).mpr hzx
        rw [hnv, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_nbr
        rcases hx_nbr with hxu | hxa | hxb
        · exact ⟨hxu, v, hv, rfl⟩
        · exact False.elim (hx (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_of_mem
            (by rw [hpair]; simp [hxa])⟩))
        · exact False.elim (hx (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_of_mem
            (by rw [hpair]; simp [hxb])⟩))
      · have hcard1 : (H.neighborFinset z).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hz1]
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
        have h1 : x = q := by
          have hm := (SimpleGraph.mem_neighborFinset H z x).mpr hzx
          rwa [hq, Finset.mem_singleton] at hm
        have h2 : v.val = q := by
          have hm := (SimpleGraph.mem_neighborFinset H z v.val).mpr hvz.symm
          rwa [hq, Finset.mem_singleton] at hm
        exact False.elim (hx (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_self _ _⟩
          |> fun hmem ↦ (h1.trans h2.symm) ▸ hmem))
    -- |R| ≥ 4 (contains u, p, and at least 2 other neighbors of p since deg_H(p) ≥ 3)
    have hR_ge4 : 4 ≤ n - 3 * d := by
      have hp3 := hdeg_ge3 p.val p.prop
      have hsub_p : (H.neighborFinset p.val).erase u.val ⊆ Finset.univ \ D_u := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨_, hz_nbr⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzD ↦ ?_⟩
        have hpz := (SimpleGraph.mem_neighborFinset H p.val z).mp hz_nbr
        exact (leafPruned_adj_iff.mp hup).ne.symm (hcross z hzD p.val hp_R hpz.symm).1
      have hcard_er : 2 ≤ ((H.neighborFinset p.val).erase u.val).card := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H p.val u.val).mpr
          (leafPruned_adj_iff.mp hup.symm)), SimpleGraph.card_neighborFinset_eq_degree]
        omega
      have hp_not_er : p.val ∉ (H.neighborFinset p.val).erase u.val := by
        simp [SimpleGraph.mem_neighborFinset]
      have hu_not_er : u.val ∉ insert p.val ((H.neighborFinset p.val).erase u.val) := by
        simp [(leafPruned_adj_iff.mp hup).ne]
      have hsub4 : insert u.val (insert p.val ((H.neighborFinset p.val).erase u.val)) ⊆
          Finset.univ \ D_u := by
        intro z hz; simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz'
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_R⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_R⟩
        · exact hsub_p hz'
      have hle := Finset.card_le_card hsub4
      rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_insert_of_notMem hp_not_er,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hcard_Du, hcard] at hle
      omega
    -- T_rem = H.induce R is a tree
    let T_rem := H.induce R
    have hT_rem : T_rem.IsTree :=
      isTree_induce_compl_of_unique_portal hH hu_R (fun z hz x hx hzx ↦ (hcross z hz x hx hzx).1)
    -- Degrees in T_rem
    have hdeg_rem : ∀ x : R, T_rem.degree x =
        if x.val = u.val then 1 else H.degree x.val := fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hmap := SimpleGraph.map_neighborFinset_induce (G := H) (s := R) x
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map] at hc
      have hcard_x : (T_rem.neighborFinset x).card =
          (H.neighborFinset x.val ∩ R.toFinset).card := by
        convert hc
      rw [hcard_x]
      split_ifs with hxu
      · have heq : H.neighborFinset x.val ∩ R.toFinset = {p.val} := by
          rw [hxu]
          ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R, Set.mem_compl_iff,
            Finset.mem_coe, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzR⟩
            have huz := (SimpleGraph.mem_neighborFinset H u.val z).mp hz
            have hzI := hu_all_inner z huz
            have hz_TL : (⟨z, hzI⟩ : LeafPrunedVert H) ∈ (leafPruned H).neighborFinset u :=
              (SimpleGraph.mem_neighborFinset _ u _).mpr (leafPruned_adj_iff.mpr huz)
            rw [hnbr_u_TL, Finset.mem_insert] at hz_TL
            rcases hz_TL with h | hzL
            · exact congrArg Subtype.val h
            · exact False.elim (hzR (Finset.mem_biUnion.mpr
                ⟨⟨z, hzI⟩, hzL, Finset.mem_insert_self _ _⟩))
          · rintro rfl
            exact ⟨(SimpleGraph.mem_neighborFinset H u.val p.val).mpr (leafPruned_adj_iff.mp hup),
              hp_R⟩
        rw [heq, Finset.card_singleton]
      · have heq : H.neighborFinset x.val ∩ R.toFinset = H.neighborFinset x.val := by
          ext z; simp only [Finset.mem_inter, Set.mem_toFinset, R, Set.mem_compl_iff,
            Finset.mem_coe, and_iff_left_iff_imp]
          intro hz hzD
          exact hxu (hcross z hzD x.val x.prop
            ((SimpleGraph.mem_neighborFinset H x.val z).mp hz).symm).1
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    -- Build T_plus = attachTwoLeaves T_rem ⟨u.val, hu_R⟩ on n - 3 * d + 2 < n vertices
    let uR : R := ⟨u.val, hu_R⟩
    let pR : R := ⟨p.val, hp_R⟩
    let T_plus := attachTwoLeaves T_rem uR
    have hT_plus : T_plus.IsTree := isTree_attachTwoLeaves hT_rem uR
    have hcard_plus : Fintype.card (R ⊕ Fin 2) = n - 3 * d + 2 := by
      rw [Fintype.card_sum, Fintype.card_fin, hcard_R]
    -- Partition ePure T_plus by e_up = s(.inl uR, .inl pR)
    let e_up_plus : Sym2 (R ⊕ Fin 2) := s(.inl uR, .inl pR)
    let P0 := (ePure T_plus).filter (fun F ↦ e_up_plus ∉ F)
    let P1 := (ePure T_plus).filter (fun F ↦ e_up_plus ∈ F)
    have hP_split : (ePure T_plus).card = P0.card + P1.card := by
      have := Finset.card_filter_add_card_filter_not (s := ePure T_plus)
        (p := fun F ↦ e_up_plus ∈ F)
      dsimp only [P0, P1]; omega
    -- P0.card = (ePure T_rem).card
    have hP0_eq : P0.card = (ePure T_rem).card := by
      let embInl : R ↪ R ⊕ Fin 2 := Function.Embedding.inl
      symm
      refine Finset.card_bij (fun F _ ↦ F.map embInl.sym2Map) ?_ ?_ ?_
      · intro F hF
        rw [mem_ePure_iff, isPLegal_iff] at hF
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_ePure_iff, isPLegal_iff]
          refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
          · rcases Finset.mem_map.mp hx with ⟨e, he, rfl⟩
            have he' := SimpleGraph.mem_edgeFinset.mp (hF.1 he)
            rw [SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ a b => exact he'
          · cases y with
            | inl a =>
              have hd : edgeDeg (F.map embInl.sym2Map) (.inl a) = edgeDeg F a :=
                edgeDeg_map embInl F a
              rw [hd]
              simp only [T_plus, degree_attachTwoLeaves]
              have := hF.2 a
              split_ifs with hau
              · subst hau; omega
              · omega
            | inr i =>
              have hzero : edgeDeg (F.map embInl.sym2Map) (.inr i) = 0 := by
                rw [edgeDeg_eq_zero_iff]; intro e he hm
                rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
                induction e' using Sym2.ind with
                | _ a b => simp [embInl] at hm
              rw [hzero]
              simp only [T_plus, degree_attachTwoLeaves]
              omega
        · intro hm
          rcases Finset.mem_map.mp hm with ⟨e, he, heq⟩
          have he_eq : e = s(uR, pR) := embInl.sym2Map.injective heq
          have h1 : 1 ≤ edgeDeg F uR := by
            rw [edgeDeg_eq_card_filter]
            exact Finset.card_pos.mpr
              ⟨e, Finset.mem_filter.mpr ⟨he, by rw [he_eq]; exact Sym2.mem_mk_left _ _⟩⟩
          have hlt := hF.2 uR
          rw [hdeg_rem uR] at hlt
          change 2 * edgeDeg F uR < if u.val = u.val then 1 else H.degree u.val at hlt
          simp only [↓reduceIte] at hlt
          omega
      · intro _ _ _ _ h; exact Finset.map_injective _ h
      · intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFp, hnot⟩
        have hsub3 := subset_highDegEdges_three_of_mem_ePure hFp
        rw [mem_ePure_iff, isPLegal_iff] at hFp
        let F' := T_rem.edgeFinset.filter (fun y ↦ embInl.sym2Map y ∈ F)
        have hmap : F'.map embInl.sym2Map = F := by
          ext z; simp only [Finset.mem_map, F', Finset.mem_filter]
          constructor
          · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
          · intro hz
            have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
            have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
            induction z using Sym2.ind with
            | _ a b =>
              cases a with
              | inr i =>
                have := hz3.2 (.inr i) (Sym2.mem_mk_left _ _)
                simp only [T_plus, degree_attachTwoLeaves] at this; omega
              | inl a =>
                cases b with
                | inr j =>
                  have := hz3.2 (.inr j) (Sym2.mem_mk_right _ _)
                  simp only [T_plus, degree_attachTwoLeaves] at this; omega
                | inl b =>
                  exact ⟨s(a, b), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
        refine ⟨F', ?_, hmap⟩
        rw [mem_ePure_iff, isPLegal_iff]
        refine ⟨Finset.filter_subset _ _, fun a ↦ ?_⟩
        have hd : edgeDeg F' a = edgeDeg F (.inl a) := by
          rw [← hmap]; simpa [embInl] using (edgeDeg_map embInl F' a).symm
        rw [hd]
        by_cases hau : a = uR
        · subst hau
          have hzero : edgeDeg F (.inl uR) = 0 := by
            rw [edgeDeg_eq_zero_iff]; intro e he hm
            have he_adj := SimpleGraph.mem_edgeFinset.mp (hFp.1 he)
            have hspec := Sym2.other_spec hm
            have hadj_o : T_plus.Adj (.inl uR) (Sym2.Mem.other hm) := by rwa [← hspec] at he_adj
            cases ho : Sym2.Mem.other hm with
            | inr j =>
              have hz3 := mem_highDegEdges_iff.mp (hsub3 he)
              have hmem_o : Sym2.Mem.other hm ∈ e := by
                have h := Sym2.mem_mk_right (.inl uR) (Sym2.Mem.other hm); rwa [hspec] at h
              have := hz3.2 _ hmem_o
              rw [ho] at this
              simp only [T_plus, degree_attachTwoLeaves] at this; omega
            | inl b =>
              rw [ho] at hadj_o
              have hb_eq : b = pR := by
                have hub : H.Adj u.val b.val := hadj_o
                have hbI := hu_all_inner b.val hub
                have hb_TL : (⟨b.val, hbI⟩ : LeafPrunedVert H) ∈ (leafPruned H).neighborFinset u :=
                  (SimpleGraph.mem_neighborFinset _ u _).mpr (leafPruned_adj_iff.mpr hub)
                rw [hnbr_u_TL, Finset.mem_insert] at hb_TL
                rcases hb_TL with h | hbL
                · have hval : b.val = p.val := congrArg Subtype.val h
                  exact Subtype.ext hval
                · exact False.elim (b.prop (Finset.mem_biUnion.mpr
                    ⟨⟨b.val, hbI⟩, hbL, Finset.mem_insert_self _ _⟩))
              have he_eq : e = e_up_plus := by rw [← hspec, ho, hb_eq]
              exact hnot (he_eq ▸ he)
          rw [hzero, hdeg_rem uR]; simp [uR]
        · have hlt := hFp.2 (.inl a)
          simp only [T_plus, degree_attachTwoLeaves, hau, ↓reduceIte] at hlt
          exact hlt
    -- Exact decomposition of ePure H into P0 × (≤ d/2) and P1 × (≤ (d-2)/2)
    let E_star : Finset (Sym2 W) := L_u.image (fun v ↦ s(u.val, v.val))
    have hcard_Estar : E_star.card = d := by
      rw [Finset.card_image_of_injOn]
      intro v₁ hv₁ v₂ hv₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact Subtype.ext h
      · exact False.elim (((SimpleGraph.mem_neighborFinset _ u v₂).mp
          (Finset.mem_filter.mp hv₂).1).ne (Subtype.ext h))
    let A0 := E_star.powerset.filter (fun S ↦ S.card ≤ d / 2)
    let A1 := E_star.powerset.filter (fun S ↦ S.card ≤ (d - 2) / 2)
    have hcard_A0 : A0.card = spiderBinomSum d (d / 2) := by
      dsimp only [A0]; rw [card_powerset_filter_le_eq_spiderBinomSum, hcard_Estar]
    have hcard_A1 : A1.card = spiderBinomSum d ((d - 2) / 2) := by
      dsimp only [A1]; rw [card_powerset_filter_le_eq_spiderBinomSum, hcard_Estar]
    -- Map each F ∈ ePure H into (P0 ×ˢ A0) ∪ (P1 ×ˢ A1) injectively!
    let embR : R ↪ W := Function.Embedding.subtype _
    let embInl : R ↪ R ⊕ Fin 2 := Function.Embedding.inl
    let toPlus : Finset (Sym2 W) → Finset (Sym2 (R ⊕ Fin 2)) := fun F ↦
      (T_rem.edgeFinset.filter (fun y ↦ embR.sym2Map y ∈ F)).map embInl.sym2Map
    have hePure_card_le : (ePure H).card ≤ P0.card * A0.card + P1.card * A1.card := by
      have hdisj : Disjoint (P0 ×ˢ A0) (P1 ×ˢ A1) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        exact h1' h2'
      rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card_of_injOn (fun F ↦ (toPlus F, F ∩ E_star)) ?_ ?_
      · intro F hF
        rw [Finset.mem_coe] at hF ⊢
        have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
        rw [mem_ePure_iff, isPLegal_iff] at hF
        -- Show toPlus F ∈ ePure T_plus
        let F_rem := T_rem.edgeFinset.filter (fun y ↦ embR.sym2Map y ∈ F)
        have hF_rem_sub : F_rem.map embR.sym2Map ⊆ F := fun z hz ↦ by
          rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
        have htoPlus_mem : toPlus F ∈ ePure T_plus := by
          rw [mem_ePure_iff, isPLegal_iff]
          refine ⟨fun e he ↦ ?_, fun y ↦ ?_⟩
          · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
            have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he').1
            rw [SimpleGraph.mem_edgeFinset]
            induction e' using Sym2.ind with | _ a b => exact h1
          · cases y with
            | inr i =>
              have hzero : edgeDeg (toPlus F) (.inr i) = 0 := by
                rw [edgeDeg_eq_zero_iff]; intro e he hm
                rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
                induction e' using Sym2.ind with | _ a b => simp [embInl] at hm
              rw [hzero]
              simp only [T_plus, degree_attachTwoLeaves]
              omega
            | inl a =>
              have hd : edgeDeg (toPlus F) (.inl a) = edgeDeg F_rem a :=
                edgeDeg_map embInl F_rem a
              rw [hd]
              simp only [T_plus, degree_attachTwoLeaves]
              by_cases hau : a = uR
              · subst hau
                simp only [↓reduceIte]
                have hle1 : edgeDeg F_rem uR ≤ T_rem.degree uR := by
                  rw [edgeDeg_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
                  refine Finset.card_le_card_of_injOn
                    (fun e ↦ if h : uR ∈ e then Sym2.Mem.other h else uR) ?_ ?_
                  · intro e he
                    rw [Finset.mem_coe, Finset.mem_filter] at he
                    rw [Finset.mem_coe]
                    dsimp only
                    simp only [he.2, ↓reduceDIte]
                    have heT := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he.1).1
                    have hspec := Sym2.other_spec he.2
                    exact (SimpleGraph.mem_neighborFinset T_rem uR _).mpr (by rwa [← hspec] at heT)
                  · intro e₁ h1 e₂ h2 heq
                    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
                    simp only [h1.2, h2.2, ↓reduceDIte] at heq
                    rw [← Sym2.other_spec h1.2, ← Sym2.other_spec h2.2, heq]
                rw [hdeg_rem uR] at hle1 ⊢; simp only [uR, ↓reduceIte] at hle1 ⊢; omega
              · simp only [hau, ↓reduceIte]
                have hleF : edgeDeg F_rem a ≤ edgeDeg F a.val := by
                  have h1 : edgeDeg F_rem a = edgeDeg (F_rem.map embR.sym2Map) a.val := by
                    simpa [embR] using (edgeDeg_map embR F_rem a).symm
                  rw [h1]; exact edgeDeg_mono hF_rem_sub a.val
                rw [hdeg_rem a]
                have hne_u : a.val ≠ u.val := fun h ↦ hau (Subtype.ext h)
                simp only [hne_u, ↓reduceIte]
                have := hF.2 a.val
                omega
        -- Count incident edges at u.val: (F ∩ E_star) and possibly s(u.val, p.val)
        have hEstar_inc : ∀ e ∈ F ∩ E_star, u.val ∈ e := fun e he ↦ by
          rcases Finset.mem_image.mp (Finset.mem_inter.mp he).2 with ⟨v, _, rfl⟩
          exact Sym2.mem_mk_left _ _
        have hup_not_Estar : s(u.val, p.val) ∉ E_star := fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨v, hv, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hp_not_Lu (Subtype.ext h.symm ▸ hv)
          · exact (leafPruned_adj_iff.mp hup).ne h
        by_cases hup_in : e_up_plus ∈ toPlus F
        · refine Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨htoPlus_mem, hup_in⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩⟩)
          dsimp only
          have hup_F : s(u.val, p.val) ∈ F := by
            rcases Finset.mem_map.mp hup_in with ⟨y, hy, heq⟩
            have hy_eq : y = s(uR, pR) := embInl.sym2Map.injective heq
            have h1 := (Finset.mem_filter.mp hy).2
            rwa [hy_eq] at h1
          have hsub_u : insert s(u.val, p.val) (F ∩ E_star) ⊆ F.filter (u.val ∈ ·) := by
            intro e he; rcases Finset.mem_insert.mp he with rfl | he'
            · exact Finset.mem_filter.mpr ⟨hup_F, Sym2.mem_mk_left _ _⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he').1, hEstar_inc e he'⟩
          have hle_u := Finset.card_le_card hsub_u
          rw [Finset.card_insert_of_notMem (fun hm ↦ hup_not_Estar (Finset.mem_inter.mp hm).2),
            ← edgeDeg_eq_card_filter] at hle_u
          have hlt := hF.2 u.val
          omega
        · refine Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨htoPlus_mem, hup_in⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩⟩)
          dsimp only
          have hsub_u : F ∩ E_star ⊆ F.filter (u.val ∈ ·) := fun e he ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp he).1, hEstar_inc e he⟩
          have hle_u := Finset.card_le_card hsub_u
          rw [← edgeDeg_eq_card_filter] at hle_u
          have hlt := hF.2 u.val
          omega
      · -- Injectivity: F is uniquely recovered as (F_rem.map embR) ∪ (F ∩ E_star)
        intro F₁ hF₁ F₂ hF₂ heq
        rw [Finset.mem_coe] at hF₁ hF₂
        have hpair_eq := Prod.mk.inj heq
        have hrem_eq : T_rem.edgeFinset.filter (fun y ↦ embR.sym2Map y ∈ F₁) =
            T_rem.edgeFinset.filter (fun y ↦ embR.sym2Map y ∈ F₂) :=
          Finset.map_injective embInl.sym2Map hpair_eq.1
        have hrec : ∀ F ∈ ePure H,
            (T_rem.edgeFinset.filter (fun y ↦ embR.sym2Map y ∈ F)).map embR.sym2Map ∪
              (F ∩ E_star) = F := fun F hF ↦ by
          have hsub3 := subset_highDegEdges_three_of_mem_ePure hF
          ext z; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro (⟨y, ⟨_, hy⟩, rfl⟩ | ⟨hz, _⟩)
            · exact hy
            · exact hz
          · intro hz
            have hz3 := mem_highDegEdges_iff.mp (hsub3 hz)
            have hz_adj := SimpleGraph.mem_edgeFinset.mp hz3.1
            induction z using Sym2.ind with
            | _ a b =>
              by_cases haR : a ∈ R
              · by_cases hbR : b ∈ R
                · left
                  exact ⟨s(⟨a, haR⟩, ⟨b, hbR⟩), ⟨SimpleGraph.mem_edgeFinset.mpr hz_adj, hz⟩, rfl⟩
                · right
                  have hbD : b ∈ D_u := by
                    by_contra hnot; exact hbR hnot
                  obtain ⟨rfl, v, hv, rfl⟩ := hcross b hbD a haR hz_adj.symm
                  exact ⟨hz, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
              · have haD : a ∈ D_u := by by_contra hnot; exact haR hnot
                by_cases hbR : b ∈ R
                · right
                  obtain ⟨rfl, v, hv, rfl⟩ := hcross a haD b hbR hz_adj
                  exact ⟨hz, Finset.mem_image.mpr ⟨v, hv, Sym2.eq_swap⟩⟩
                · exfalso
                  have hbD : b ∈ D_u := by by_contra hnot; exact hbR hnot
                  rcases Finset.mem_biUnion.mp haD with ⟨v₁, hv₁, hav₁⟩
                  simp only [triple, Finset.mem_insert, Finset.mem_filter, isLeaf_iff] at hav₁
                  rcases hav₁ with rfl | ⟨_, ha1⟩
                  · have hbI : IsInner H b := isInner_iff.mpr
                      (by have := hz3.2 b (Sym2.mem_mk_right _ _); omega)
                    have hni := (hdeg_Lu v₁ hv₁).2.2.2
                    have hb_in : b ∈ (H.neighborFinset v₁.val).filter (IsInner H) :=
                      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H v₁.val b).mpr hz_adj,
                        hbI⟩
                    rw [hni, Finset.mem_singleton] at hb_in
                    exact hbR (hb_in ▸ hu_R)
                  · have := hz3.2 a (Sym2.mem_mk_left a b); omega
        rw [← hrec F₁ hF₁, ← hrec F₂ hF₂, hrem_eq, hpair_eq.2]
    -- Apply IH to T_rem (size n - 3d) and T_plus (size n - 3d + 2) + Fibonacci identity!
    have hih_rem := ih (n - 3 * d) (by omega) T_rem hT_rem hcard_R
    have hih_plus := ih (n - 3 * d + 2) (by omega) T_plus hT_plus hcard_plus
    let m := (n - 3 * d) / 2
    let k := (3 * d) / 2
    have hm2 : 2 ≤ m := by omega
    have hP0_le : P0.card ≤ Nat.fib m := hP0_eq ▸ hih_rem
    have hP_le : P0.card + P1.card ≤ Nat.fib (m + 1) := by
      have : (n - 3 * d + 2) / 2 = m + 1 := by omega
      rw [← hP_split, ← this]; exact hih_plus
    have hB_le_A : A1.card ≤ A0.card := by
      rw [hcard_A0, hcard_A1]
      exact spiderBinomSum_mono_right (by omega)
    have hA_le : A0.card ≤ Nat.fib (k + 1) := by
      rw [hcard_A0]
      have h1 := spiderBinomSum_le_fib d (d / 2)
      have hidx : d / 2 + d + 1 = k + 1 := by omega
      rwa [hidx] at h1
    have hB_le : A1.card ≤ Nat.fib k := by
      rw [hcard_A1]
      have h1 := spiderBinomSum_le_fib d ((d - 2) / 2)
      have hidx : (d - 2) / 2 + d + 1 = k := by omega
      rwa [hidx] at h1
    have hfib_m : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
      have e1 : m + 1 = (m - 1) + 2 := by omega
      have e2 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [e1]
      rw [Nat.fib_add_two, ← e2]
    have hfib_add : Nat.fib (k + m) =
        Nat.fib (k + 1) * Nat.fib m + Nat.fib k * Nat.fib (m - 1) :=
      fib_add_eq (by omega)
    have hbound : P0.card * A0.card + P1.card * A1.card ≤ Nat.fib (k + m) := by
      have h1 : P0.card * A0.card + P1.card * A1.card =
          (A0.card - A1.card) * P0.card + A1.card * (P0.card + P1.card) := by
        zify [hB_le_A]; ring
      have h2 : (A0.card - A1.card) * P0.card + A1.card * (P0.card + P1.card) ≤
          (A0.card - A1.card) * Nat.fib m + A1.card * Nat.fib (m + 1) :=
        add_le_add (Nat.mul_le_mul_left _ hP0_le) (Nat.mul_le_mul_left _ hP_le)
      have h3 : (A0.card - A1.card) * Nat.fib m + A1.card * Nat.fib (m + 1) =
          A0.card * Nat.fib m + A1.card * Nat.fib (m - 1) := by
        rw [hfib_m]; zify [hB_le_A]; ring
      have h4 : A0.card * Nat.fib m + A1.card * Nat.fib (m - 1) ≤
          Nat.fib (k + 1) * Nat.fib m + Nat.fib k * Nat.fib (m - 1) :=
        add_le_add (Nat.mul_le_mul_right _ hA_le) (Nat.mul_le_mul_right _ hB_le)
      omega
    exact hePure_card_le.trans (hbound.trans (Nat.fib_mono (by omega)))

/-- **Theorem 3 (`theo:3`, `main.tex:193-196`)**: For any finite tree $T$ with $n$ nodes and
maximum degree $\Delta$, and either update rule $\mathcal{M} \in \{\mathcal{MIN}, \mathcal{MAJ}\}$,
$|\mathcal{P}_{\mathcal{M}}(T)| \le \min(2^{n - \Delta}, 2 \mathbb{F}_{\lfloor n / 2 \rfloor})$. -/
theorem theorem3_pureTwoCycle_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (r : Rule) :
    (pureTwoCycles G r).card ≤
      min (2 ^ (Fintype.card V - G.maxDegree)) (2 * Nat.fib (Fintype.card V / 2)) := by
  rw [card_pureTwoCycles_eq_two_mul_card_ePure hT r]
  refine le_min ?_ (Nat.mul_le_mul_left 2 (card_ePure_le_fib_half hT))
  have hle_fix : (ePure G).card ≤ (eFix G).card := Finset.card_le_card (ePure_subset_eFix G)
  have hup1 := lem_firstBoundF hT
  have hn_ge : G.maxDegree + 1 ≤ Fintype.card V := by
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨v, _⟩ := G.exists_maximal_degree_vertex
    have := G.degree_lt_card_verts v
    omega
  have hpow : 2 * 2 ^ (Fintype.card V - G.maxDegree - 1) =
      2 ^ (Fintype.card V - G.maxDegree) := by
    have hsub : Fintype.card V - G.maxDegree - 1 + 1 = Fintype.card V - G.maxDegree := by omega
    calc 2 * 2 ^ (Fintype.card V - G.maxDegree - 1)
        = 2 ^ (Fintype.card V - G.maxDegree - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = 2 ^ (Fintype.card V - G.maxDegree) := by rw [hsub]
  calc 2 * (ePure G).card
      ≤ 2 * (eFix G).card := Nat.mul_le_mul_left 2 hle_fix
    _ ≤ 2 * 2 ^ (Fintype.card V - G.maxDegree - 1) := Nat.mul_le_mul_left 2 hup1
    _ = 2 ^ (Fintype.card V - G.maxDegree) := hpow

end Papers.arxiv_2312_13769
