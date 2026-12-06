module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.Algorithm

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2303.10646`)

This module provides compiling, standard-Lean-axiom counterexamples for the five literal source
discrepancies documented in `README.md` (`## Formalization Notes`),
together with concrete non-degenerate joint-hypothesis witnesses for the main theorems:

1. **Nice clique tree size bounds (`tree_dec_inter`, `main.tex:188`, `≤ 4n`; `tree_dec`,
   `main.tex:201`, `≤ 7n`)**: on the connected chordal split graph `splitCounterexample k`
   (`2k` vertices), every nice clique tree decomposition has at least `k * (k - 1)` nodes
   (`niceCliqueTreeDecomp_card_ge_of_splitCounterexample`), refuting `≤ 4n` at `k = 10`
   (`counterexample_literal_tree_dec_inter`) and `≤ 7n` at `k = 16`
   (`counterexample_literal_tree_dec`).
2. **Literal join condition `(J5)` (`compatible_pair`, `main.tex:446`; `calcul_pair_ineq2`,
   `main.tex:487`; `node_pair_main`, `main.tex:457`)**: because `d_{≤ 2}(X_{i₁})` and
   `d_{≤ 2}(X_{i₂})` include distance-`0` vectors of bag vertices `v ∈ X_i`, no valid pair
   `(I₁, I₂)` can satisfy literal `(J5)` (`not_literalJ5_of_valid`), refuting literal
   `calcul_pair_ineq2` and `node_pair_main` on `P₃` (`counterexample_literal_join_J5`).
3. **Literal introduce compatibility (`compatible_introduce`, `main.tex:543-553`; `join_node2`,
   `join_node4`, `join_node5`, `node_introduce_main`) and outer `D_pair` bound (`main.tex:367`)**:
   counterexamples to literal `(I2)`/`join_node2` on `K₄` (`counterexample_literal_join_node2`),
   literal `(I5)`/`join_node4` (`counterexample_literal_join_node4`), literal
   `(I4)`/`join_node5`/`node_introduce_main` on `P₄` (`counterexample_literal_join_node5`), and
   the outer distance bound `d(y, X_j) ≤ 2` on `P₅` (`counterexample_outer_dist_bound`).
4. **Literal forget compatibility (`resolved_outside2`, `main.tex:712`; `compatible_forget`,
   `main.tex:689-699`; `calcul_forget1`, `calcul_forget2`, `node_forget_main`)**: counterexamples
   to literal `resolved_outside2` on `P₃` (`counterexample_literal_resolved_outside2`), literal
   `(F2)`/`calcul_forget1` on `K₃` (`counterexample_literal_calcul_forget1`), and literal
   `(F3)`/`calcul_forget2`/`node_forget_main` on `P₃` (`counterexample_literal_calcul_forget2`).
5. **Single-vertex edge case in Lemma `multi` (`main.tex:779-785`)**: on `K₁` (`Fin 1`),
   `G.metricDim = 0 ≠ 1 = minResolvingContaining G 0` (`counterexample_literal_multi_fin1`).
6. **Non-degenerate joint-hypothesis non-vacuity witnesses**: explicit connected chordal
   non-tree, non-complete `diamondGraph` on `Fin 4` witnessing `metricDimensionChordalM_spec`,
   `decideMetricDimensionChordalM_spec`, `IsNiceCliqueTreeRootedAt`, `JoinCompat`,
   `IntroCompat1`, `IntroCompat2`, and `ForgetCompat`.
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph

/-! ### 1. Counterexample to literal `tree_dec_inter` (`≤ 4n`) and `tree_dec` (`≤ 7n`) -/

section SplitCounterexample

/-- Connected chordal split graph on `Fin k ⊕ Fin k` (`2k` vertices): `Sum.inl '' univ` is a
`k`-clique `K`, `Sum.inr '' univ` is an independent set, and `Sum.inr j` is adjacent to
`Sum.inl i` iff `i ≠ j`. -/
@[expose, nolint defsWithUnderscore]
def splitCounterexample (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i ≠ j
    | .inr i, .inl j => i ≠ j
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> simp at h⟩

@[nolint defsWithUnderscore]
instance instDecidableRelSplitCounterexampleAdj (k : ℕ) :
    DecidableRel (splitCounterexample k).Adj := fun u v ↦ by
  cases u <;> cases v <;> unfold splitCounterexample <;> dsimp only <;> infer_instance

/-- For `k ≥ 3`, `splitCounterexample k` is connected. -/
theorem splitCounterexample_connected {k : ℕ} (hk : 3 ≤ k) :
    (splitCounterexample k).Connected := by
  let v0 : Fin k ⊕ Fin k := .inl ⟨0, by omega⟩
  let v1 : Fin k ⊕ Fin k := .inl ⟨1, by omega⟩
  have h01 : (splitCounterexample k).Adj v0 v1 := by
    simp [splitCounterexample, v0, v1, Fin.ext_iff]
  have hreach : ∀ u : Fin k ⊕ Fin k, (splitCounterexample k).Reachable v0 u := by
    intro u
    cases u with
    | inl i =>
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (by simp [splitCounterexample, v0, Ne.symm hi])
    | inr j =>
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        exact (Adj.reachable h01).trans
          (Adj.reachable (by simp [splitCounterexample, v1, Fin.ext_iff]))
      · exact Adj.reachable (by simp [splitCounterexample, v0, Ne.symm hj])
  exact (connected_iff _).mpr ⟨fun u w ↦ (hreach u).symm.trans (hreach w), ⟨v0⟩⟩

/-- For every `k`, `splitCounterexample k` is chordal (the ordering placing all `Sum.inr`
vertices before all `Sum.inl` vertices is a perfect elimination ordering). -/
theorem splitCounterexample_isChordal (k : ℕ) : (splitCounterexample k).IsChordal := by
  rw [isChordal_iff_exists_isPerfectElimination]
  let e1 : Fin (k + k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
  let e2 : Fin k ⊕ Fin k ≃ Fin k ⊕ Fin k := Equiv.sumComm (Fin k) (Fin k)
  let hcard : Fintype.card (Fin k ⊕ Fin k) = k + k := by simp
  let σ : Fin (Fintype.card (Fin k ⊕ Fin k)) ≃ Fin k ⊕ Fin k :=
    (finCongr hcard).trans (e1.trans e2)
  refine ⟨σ, fun i u v hu hv hne hadju hadjv ↦ ?_⟩
  have hnot_inr : ∀ {a b : Fin (Fintype.card (Fin k ⊕ Fin k))},
      (splitCounterexample k).Adj (σ a) (σ b) → a < b → ∃ x : Fin k, σ b = .inl x := by
    intro a b hadj hab
    cases hb : σ b with
    | inl x => exact ⟨x, rfl⟩
    | inr y =>
      have hblt : b.1 < k := by
        have h' : e1 (finCongr hcard b) = .inl y := by
          have hswap : (e1 (finCongr hcard b)).swap = .inr y := hb
          cases h1 : e1 (finCongr hcard b) with
          | inl z =>
            rw [h1] at hswap
            simp only [Sum.swap_inl, Sum.inr.injEq] at hswap
            subst hswap; rfl
          | inr z => rw [h1] at hswap; simp at hswap
        have h2 := congrArg finSumFinEquiv h'
        simp only [e1, Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h2
        have hval := congrArg Fin.val h2
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd] at hval
        omega
      have halt : a.1 < k := lt_trans hab hblt
      have ha_inr : ∃ z : Fin k, σ a = .inr z := by
        refine ⟨⟨a.1, halt⟩, ?_⟩
        change e2 (finSumFinEquiv.symm (finCongr hcard a)) = .inr ⟨a.1, halt⟩
        have : finSumFinEquiv (.inl ⟨a.1, halt⟩) = finCongr hcard a := by
          ext; simp
        rw [← this, Equiv.symm_apply_apply]
        rfl
      obtain ⟨z, hz⟩ := ha_inr
      rw [hz, hb] at hadj
      exact hadj.elim
  obtain ⟨xu, hxu⟩ := hnot_inr hadju hu
  obtain ⟨xv, hxv⟩ := hnot_inr hadjv hv
  have hne' : xu ≠ xv := by
    intro h; apply hne; apply σ.injective; rw [hxu, hxv, h]
  rw [hxu, hxv]
  exact hne'

private lemma bag_ncard_le_add_walk_length {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {root : I} (h : IsNiceCliqueTreeDecomp G T X root) :
    ∀ {u w : I} (p : T.Walk u w), (X u).ncard ≤ (X w).ncard + p.length
  | _, _, .nil => by simp
  | a, _, @Walk.cons _ _ _ b _ hadj q => by
    have ih := bag_ncard_le_add_walk_length h q
    have hsub : (X a \ X b).Subsingleton := h.sdiff_subsingleton_of_adj hadj
    have hcard_diff : (X a \ X b).ncard ≤ 1 := by
      rcases hsub.eq_empty_or_singleton with he | ⟨x, he⟩ <;> simp [he]
    have hcover : X a ⊆ X b ∪ (X a \ X b) := fun x hx ↦ by
      by_cases hmem : x ∈ X b
      · exact Or.inl hmem
      · exact Or.inr ⟨hx, hmem⟩
    have hfin : (X b ∪ (X a \ X b)).Finite := Set.toFinite _
    have hle1 : (X a).ncard ≤ (X b ∪ (X a \ X b)).ncard := Set.ncard_le_ncard hcover hfin
    have hle2 : (X b ∪ (X a \ X b)).ncard ≤ (X b).ncard + (X a \ X b).ncard :=
      Set.ncard_union_le _ _
    simp only [Walk.length_cons]
    omega

private lemma mem_support_append_or {I : Type*} {T : SimpleGraph I} {a b c x : I}
    {p : T.Walk a b} {q : T.Walk b c} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rw [Walk.support_append, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Key lower bound: every nice clique tree decomposition of `splitCounterexample k` (`k ≥ 3`)
has at least `k * (k - 1)` nodes. -/
theorem niceCliqueTreeDecomp_card_ge_of_splitCounterexample {k : ℕ} (hk : 3 ≤ k)
    {I : Type*} [Fintype I] {T : SimpleGraph I} {X : I → Set (Fin k ⊕ Fin k)} {root : I}
    (h : IsNiceCliqueTreeDecomp (splitCounterexample k) T X root) :
    k * (k - 1) ≤ Fintype.card I := by
  classical
  let G := splitCounterexample k
  have hTD : G.IsTreeDecomposition T X := h.1
  have hT : T.IsTree := hTD.isTree
  have hCl : ∀ i : I, G.IsClique (X i) := h.2.1
  have hNice : ∀ i : I, IsNiceNode hT X root i := h.2.2
  let K : Set (Fin k ⊕ Fin k) := Set.range Sum.inl
  have hKcl : G.IsClique K := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact fun hij ↦ hne (hij ▸ rfl)
  obtain ⟨tK, htK_sub⟩ := hTD.exists_subset_bag_of_isClique (Set.toFinite K) hKcl
  have htK_eq : X tK = K := by
    apply Set.Subset.antisymm _ htK_sub
    intro x hx
    cases x with
    | inl i => exact ⟨i, rfl⟩
    | inr j =>
      have hj : Sum.inl j ∈ X tK := htK_sub ⟨j, rfl⟩
      have hadj := hCl tK hx hj (by simp)
      exact (hadj rfl).elim
  let C : Fin k → Set (Fin k ⊕ Fin k) := fun j ↦
    insert (.inr j) {x | ∃ i : Fin k, i ≠ j ∧ x = .inl i}
  have hC_card : ∀ j : Fin k, (C j).ncard = k := by
    intro j
    have heq : C j = (Finset.univ.image (fun i : Fin k ↦
        if i = j then Sum.inr j else Sum.inl i) : Set (Fin k ⊕ Fin k)) := by
      ext x
      simp only [C, Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range]
      constructor
      · rintro (rfl | ⟨i, hij, rfl⟩)
        · exact ⟨j, by simp⟩
        · exact ⟨i, by simp [hij]⟩
      · rintro ⟨i, rfl⟩
        by_cases hij : i = j
        · left; simp [hij]
        · right; exact ⟨i, hij, by simp [hij]⟩
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all
  have hC_ex : ∀ j : Fin k, ∃ t : I, X t = C j := by
    intro j
    have hCcl : G.IsClique (C j) := by
      rintro a ha b hb hne
      rcases ha with rfl | ⟨ia, hia, rfl⟩ <;> rcases hb with rfl | ⟨ib, hib, rfl⟩
      · exact (hne rfl).elim
      · exact hib.symm
      · exact hia
      · exact fun h' ↦ hne (h' ▸ rfl)
    obtain ⟨tj, hsub⟩ := hTD.exists_subset_bag_of_isClique (Set.toFinite (C j)) hCcl
    refine ⟨tj, Set.Subset.antisymm ?_ hsub⟩
    intro x hx
    cases x with
    | inl i =>
      by_cases hij : i = j
      · subst hij
        have hmem : Sum.inr i ∈ X tj := hsub (Set.mem_insert _ _)
        have hadj := hCl tj hx hmem (by simp)
        exact (hadj rfl).elim
      · exact Or.inr ⟨i, hij, rfl⟩
    | inr i =>
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · have hmem : Sum.inr j ∈ X tj := hsub (Set.mem_insert _ _)
        have hadj := hCl tj hx hmem (by simp [hij])
        exact hadj.elim
  choose t ht_eq using hC_ex
  have ht_not_anc : ∀ {i j : Fin k}, i ≠ j → ¬ hT.IsAncestor tK (t j) (t i) := by
    intro i j hij hanc
    have hpath := hT.preconnected_induce_iff_forall_isPath_subset.mp
      (hTD.preconnected_fiber (Sum.inl j))
    have hinK : Sum.inl j ∈ X tK := htK_sub ⟨j, rfl⟩
    have hinI : Sum.inl j ∈ X (t i) := by
      rw [ht_eq i]; exact Or.inr ⟨j, hij.symm, rfl⟩
    have hinJ : Sum.inl j ∈ X (t j) :=
      hpath hinK hinI (hT.uniquePath_isPath tK (t i)) ((hT.isAncestor_def tK _ _).mp hanc)
    rw [ht_eq j] at hinJ
    rcases hinJ with h1 | ⟨i', hi', h2⟩
    · simp at h1
    · injection h2 with h3; exact hi' h3.symm
  let S : Fin k → Set I := fun j ↦ hT.sector tK (t j)
  have hS_disj : ∀ {i j : Fin k}, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    have hi_mem : t i ∈ (hT.uniquePath tK w).support := hT.mem_sector_iff.mp hwi
    have hj_mem : t j ∈ (hT.uniquePath tK w).support := hT.mem_sector_iff.mp hwj
    have h1 := hT.uniquePath_append_of_mem_support hi_mem
    have h2 : t j ∈ ((hT.uniquePath tK (t i)).append (hT.uniquePath (t i) w)).support := by
      rw [h1]; exact hj_mem
    rcases mem_support_append_or h2 with hleft | hright
    · exact ht_not_anc hij ((hT.isAncestor_def tK _ _).mpr hleft)
    · have hdist_i : T.dist tK (t i) + T.dist (t i) w = T.dist tK w :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hi_mem
      have hdist_j : T.dist tK (t j) + T.dist (t j) w = T.dist tK w :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hj_mem
      have hdist_ij : T.dist (t i) (t j) + T.dist (t j) w = T.dist (t i) w :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hright
      have hanc_ij : hT.IsAncestor tK (t i) (t j) :=
        hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      exact ht_not_anc hij.symm hanc_ij
  let J : Finset (Fin k) := Finset.univ.filter (fun j ↦ root ∉ S j)
  have hJ_card : k - 1 ≤ J.card := by
    have hcompl : (Finset.univ.filter (fun j : Fin k ↦ root ∈ S j)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj hne)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j ↦ root ∈ S j)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter (fun j : Fin k ↦ root ∈ S j)).card + J.card = k at hsum
    omega
  have hSj_card : ∀ j ∈ J, k ≤ (S j).toFinset.card := by
    intro j hj
    have hroot_not : root ∉ S j := (Finset.mem_filter.mp hj).2
    have hsec_sub : hT.sector root (t j) ⊆ S j := by
      intro w hw
      by_contra hnot
      have h1 : t j ∉ (hT.uniquePath tK root).support := hroot_not
      have h2 : t j ∉ (hT.uniquePath tK w).support := hnot
      have h1' : t j ∉ (hT.uniquePath root tK).support := by
        rw [← hT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact h1
      let walk := (hT.uniquePath root tK).append (hT.uniquePath tK w)
      have hnot_walk : t j ∉ walk.support := by
        intro hm
        rcases mem_support_append_or hm with hl | hr
        · exact h1' hl
        · exact h2 hr
      have hbyp : walk.bypass = hT.uniquePath root w :=
        hT.uniquePath_eq_of_isPath walk.bypass_isPath
      have hmem_w : t j ∈ (hT.uniquePath root w).support := hT.mem_sector_iff.mp hw
      rw [← hbyp] at hmem_w
      exact hnot_walk (Walk.support_bypass_subset_support walk hmem_w)
    have hsec_ne : (hT.sector root (t j)).toFinset.Nonempty :=
      ⟨t j, Set.mem_toFinset.mpr (hT.self_mem_sector root (t j))⟩
    obtain ⟨l, hl_mem, hl_max⟩ :=
      (hT.sector root (t j)).toFinset.exists_max_image (fun u ↦ T.vertexLength root u) hsec_ne
    have hl_sec : l ∈ hT.sector root (t j) := Set.mem_toFinset.mp hl_mem
    have hl_leaf : hT.children root l = ∅ := by
      ext c
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hc
      have hchild : hT.IsChild root l c := hT.mem_children_iff.mp hc
      have hc_sec : c ∈ hT.sector root (t j) :=
        hT.isAncestor_trans (hT.mem_sector_iff.mp hl_sec) hchild.isAncestor
      have hle := hl_max c (Set.mem_toFinset.mpr hc_sec)
      have hgt : T.vertexLength root c = T.vertexLength root l + 1 := hchild.vertexLength_eq
      omega
    have hl_bag_card : (X l).ncard = 1 := by
      rcases hNice l with ⟨_, hcard⟩ | ⟨c, hc, _⟩ | ⟨c, hc, _⟩ | ⟨c1, _, _, hc, _⟩
      · exact hcard
      · rw [hl_leaf] at hc; exact (Set.singleton_ne_empty c hc.symm).elim
      · rw [hl_leaf] at hc; exact (Set.singleton_ne_empty c hc.symm).elim
      · rw [hl_leaf] at hc
        exact (Set.nonempty_iff_ne_empty.mp (Set.insert_nonempty c1 _) hc.symm).elim
    let p := hT.uniquePath (t j) l
    have hp_len : k - 1 ≤ p.length := by
      have hle := bag_ncard_le_add_walk_length h p
      rw [ht_eq j, hC_card j, hl_bag_card] at hle
      omega
    have hp_sub : p.support.toFinset ⊆ (S j).toFinset := by
      intro u hu
      rw [List.mem_toFinset] at hu
      rw [Set.mem_toFinset]
      apply hsec_sub
      have hdist_l : T.dist root (t j) + T.dist (t j) l = T.dist root l :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.mem_sector_iff.mp hl_sec)
      have hdist_u : T.dist (t j) u + T.dist u l = T.dist (t j) l :=
        hT.dist_add_dist_eq_of_mem_uniquePath_support hu
      have htri1 : T.dist root u ≤ T.dist root (t j) + T.dist (t j) u := hT.1.dist_triangle
      have htri2 : T.dist root l ≤ T.dist root u + T.dist u l := hT.1.dist_triangle
      exact hT.mem_sector_iff.mpr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
    have hp_card : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath (t j) l).support_nodup,
        Walk.length_support]
    have hcard_le : p.support.toFinset.card ≤ (S j).toFinset.card := Finset.card_le_card hp_sub
    omega
  have hdisj_fin : (J : Set (Fin k)).PairwiseDisjoint (fun j ↦ (S j).toFinset) := by
    intro a _ b _ hab
    change Disjoint (S a).toFinset (S b).toFinset
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact Set.disjoint_left.mp (hS_disj hab) (Set.mem_toFinset.mp hxa) (Set.mem_toFinset.mp hxb)
  have hbi : (J.biUnion fun j ↦ (S j).toFinset).card = ∑ j ∈ J, (S j).toFinset.card :=
    Finset.card_biUnion hdisj_fin
  have hsum_ge : J.card * k ≤ ∑ j ∈ J, (S j).toFinset.card := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hSj_card
  have hbi_le : (J.biUnion fun j ↦ (S j).toFinset).card ≤ Fintype.card I :=
    Finset.card_le_univ _
  have hmul : k * (k - 1) ≤ J.card * k := by
    rw [mul_comm]; exact Nat.mul_le_mul_right k hJ_card
  omega

/-- **Disproof of literal Lemma `tree_dec_inter` (`arXiv:2303.10646`, `main.tex:188`, `≤ 4n`)**:
on the connected chordal split graph `splitCounterexample 10` (`n = 20`), every nice clique tree
decomposition has at least `90 > 80 = 4n` nodes. -/
theorem counterexample_literal_tree_dec_inter :
    (splitCounterexample 10).Connected ∧
      (splitCounterexample 10).IsChordal ∧
      ∀ {I : Type*} [Fintype I] {T : SimpleGraph I}
        {X : I → Set (Fin 10 ⊕ Fin 10)} {root : I},
        IsNiceCliqueTreeDecomp (splitCounterexample 10) T X root →
        ¬ Fintype.card I ≤ 4 * Fintype.card (Fin 10 ⊕ Fin 10) := by
  refine ⟨splitCounterexample_connected (by omega), splitCounterexample_isChordal 10, ?_⟩
  intro I _ T X root h hle
  have hge := niceCliqueTreeDecomp_card_ge_of_splitCounterexample (k := 10) (by omega) h
  have hcard : Fintype.card (Fin 10 ⊕ Fin 10) = 20 := by decide
  omega

/-- **Disproof of literal Lemma `tree_dec` (`arXiv:2303.10646`, `main.tex:201`, `≤ 7n`)**:
on the connected chordal split graph `splitCounterexample 16` (`n = 32`), every nice clique tree
decomposition has at least `240 > 224 = 7n` nodes. -/
theorem counterexample_literal_tree_dec :
    (splitCounterexample 16).Connected ∧
      (splitCounterexample 16).IsChordal ∧
      ∀ {I : Type*} [Fintype I] {T : SimpleGraph I}
        {X : I → Set (Fin 16 ⊕ Fin 16)} {root : I},
        IsNiceCliqueTreeDecomp (splitCounterexample 16) T X root →
        ¬ Fintype.card I ≤ 7 * Fintype.card (Fin 16 ⊕ Fin 16) := by
  refine ⟨splitCounterexample_connected (by omega), splitCounterexample_isChordal 16, ?_⟩
  intro I _ T X root h hle
  have hge := niceCliqueTreeDecomp_card_ge_of_splitCounterexample (k := 16) (by omega) h
  have hcard : Fintype.card (Fin 16 ⊕ Fin 16) = 32 := by decide
  omega

end SplitCounterexample

/-! ### 2. Counterexample to literal `(J5)` (`compatible_pair`, `calcul_pair_ineq2`) -/

section JoinCounterexample

/-- Literal condition `(J5)` of `arXiv:2303.10646` Definition `compatible_pair` (`main.tex:446`),
quantifying over all distance-`≤ 2` vectors `insideDist2` (including distance-`0` bag vertices). -/
@[expose, nolint defsWithUnderscore]
def LiteralJ5 {V : Type*} [DecidableEq V] (l r : NiceCliqueTree V) (hbag : l.bag = r.bag)
    (I : EMDData (NiceCliqueTree.join l r).bag) (I₁ : EMDData l.bag) (I₂ : EMDData r.bag) : Prop :=
  ∀ p₁ ∈ insideDist2 l, ∀ p₂ ∈ insideDist2 r,
    (p₁, fin4ToFin5 (castVec hbag.symm p₂)) ∈ I₁.dPair ∨
    (p₂, fin4ToFin5 (castVec hbag p₁)) ∈ I₂.dPair ∨
    ∃ t ∈ I.dExt, ResolvesVec t (toNat4 p₁) (toNat4 (castVec hbag.symm p₂))

/-- General obstruction: at **every** valid join node `NiceCliqueTree.join l r`, NO valid child
instances `(I₁, I₂)` can satisfy literal `(J5)`, because a bag vertex `v ∈ l.bag` has distance
vector `p₀` with `p₀ v = 0` in both `insideDist2 l` and `insideDist2 r`, no vertex outside
`l.subtreeVerts` or `r.subtreeVerts` can realize `p₀`, and no trace resolves `(p₀, p₀)`. -/
theorem not_literalJ5_of_valid {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {l r : NiceCliqueTree V} (hSpec : SubtreeSpec G (NiceCliqueTree.join l r))
    (I : EMDData (NiceCliqueTree.join l r).bag) {I₁ : EMDData l.bag} {I₂ : EMDData r.bag}
    (hI₁ : IsValidEMDInstance G l I₁) (hI₂ : IsValidEMDInstance G r I₂) :
    ¬ LiteralJ5 l r hSpec.1.1 I I₁ I₂ := by
  intro hJ5
  have hbag : l.bag = r.bag := hSpec.1.1
  have hSpecL := hSpec.join_left
  have hSpecR := hSpec.join_right
  obtain ⟨v, hvL⟩ := hSpecL.1.bag_nonempty
  have hvR : v ∈ r.bag := hbag ▸ hvL
  let pL : l.bag → Fin 4 := fun u ↦ ⟨G.dist v u.1, by
    have : G.dist v u.1 ≤ 1 := by
      by_cases huv : v = u.1
      · subst huv; simp
      · rw [G.dist_eq_one_iff_adj.mpr (hSpecL.1.bag_isClique hvL u.2 huv)]
    omega⟩
  let pR : r.bag → Fin 4 := fun u ↦ ⟨G.dist v u.1, by
    have : G.dist v u.1 ≤ 1 := by
      by_cases huv : v = u.1
      · subst huv; simp
      · rw [G.dist_eq_one_iff_adj.mpr (hSpecR.1.bag_isClique hvR u.2 huv)]
    omega⟩
  have hpL : pL ∈ insideDist2 l := by
    rw [mem_insideDist2_iff hG hSpecL]
    refine ⟨v, l.bag_subset_subtreeVerts hvL, ?_, rfl⟩
    rw [(distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hSpecL.1.bag_nonempty)).mpr
      (Finset.mem_coe.mpr hvL)]; omega
  have hpR : pR ∈ insideDist2 r := by
    rw [mem_insideDist2_iff hG hSpecR]
    refine ⟨v, r.bag_subset_subtreeVerts hvR, ?_, rfl⟩
    rw [(distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hSpecR.1.bag_nonempty)).mpr
      (Finset.mem_coe.mpr hvR)]; omega
  rcases hJ5 pL hpL pR hpR with h1 | h2 | ⟨t, _, hres⟩
  · obtain ⟨_, y, hy_not, _, hy_vec⟩ := hI₁.2.2.2.2 _ h1
    have h0 : G.dist y v = 0 := by
      have := congrFun hy_vec ⟨v, hvL⟩
      simpa [distVec_apply, fin4ToFin5_val, castVec_apply, pR, toNat5_apply] using this
    exact hy_not ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (hG y v)) ▸ l.bag_subset_subtreeVerts hvL)
  · obtain ⟨_, y, hy_not, _, hy_vec⟩ := hI₂.2.2.2.2 _ h2
    have h0 : G.dist y v = 0 := by
      have := congrFun hy_vec ⟨v, hvR⟩
      simpa [distVec_apply, fin4ToFin5_val, castVec_apply, pL, toNat5_apply] using this
    exact hy_not ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (not_not.mpr (hG y v)) ▸ r.bag_subset_subtreeVerts hvR)
  · exact hres rfl

/-- Nice clique tree for `P₃ = pathGraph 3` rooted at `{1}` whose root is a join node. -/
@[expose, nolint defsWithUnderscore]
def p3JoinTree : NiceCliqueTree (Fin 3) :=
  .join (.forget 0 (.introduce 1 (.leaf 0))) (.forget 2 (.introduce 1 (.leaf 2)))

private lemma pathGraph_connected {n : ℕ} (hn : 0 < n) : (pathGraph n).Connected := by
  have hreach : ∀ v : Fin n, (pathGraph n).Reachable ⟨0, hn⟩ v := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      have hk' : k < n := by omega
      refine (ih hk').trans (Adj.reachable ?_)
      rw [pathGraph_adj]; left; simp
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨⟨0, hn⟩⟩⟩

private lemma pathGraph_isChordal (n : ℕ) : (pathGraph n).IsChordal := by
  rw [isChordal_iff_exists_isPerfectElimination]
  refine ⟨finCongr (Fintype.card_fin n), fun i u v hu hv hne hiu hiv ↦ ?_⟩
  rw [pathGraph_adj] at hiu hiv
  simp only [finCongr_apply, Fin.val_cast] at hiu hiv
  have hu_gt : i.1 < u.1 := hu
  have hv_gt : i.1 < v.1 := hv
  have heq : u.1 = v.1 := by omega
  exact (hne (Fin.ext heq)).elim

private lemma p3JoinTree_rooted :
    p3JoinTree.IsNiceCliqueTreeRootedAt (pathGraph 3) (1 : Fin 3) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · refine ⟨by decide, by decide, ⟨by decide, ?_, trivial⟩⟩
      intro u hu
      simp only [NiceCliqueTree.bag_leaf, Finset.mem_singleton] at hu
      subst hu; rw [pathGraph_adj]; right; decide
    · refine ⟨by decide, by decide, ⟨by decide, ?_, trivial⟩⟩
      intro u hu
      simp only [NiceCliqueTree.bag_leaf, Finset.mem_singleton] at hu
      subst hu; rw [pathGraph_adj]; left; decide
  · ext x; fin_cases x <;> decide
  · intro u v hadj
    rw [pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))

/-- **Disproof of literal `calcul_pair_ineq2` (`main.tex:487`) and `node_pair_main`
(`main.tex:457`)**: on the connected chordal graph `P₃` with nice clique tree `p3JoinTree`
rooted at `{1}`, the root EMD instance `I₀` has finite `emdDim < ⊤`, whereas no valid child pair
satisfies literal `(J5)` (so the literal minimum over `ℱ_J(I₀)` equals `⊤`). -/
theorem counterexample_literal_join_J5 :
    (pathGraph 3).Connected ∧
      (pathGraph 3).IsChordal ∧
      p3JoinTree.IsNiceCliqueTreeRootedAt (pathGraph 3) 1 ∧
      let l := NiceCliqueTree.forget (0 : Fin 3) (.introduce 1 (.leaf 0))
      let r := NiceCliqueTree.forget (2 : Fin 3) (.introduce 1 (.leaf 2))
      let I₀ := rootEMDInstance (T := p3JoinTree) (r := (1 : Fin 3))
      IsValidEMDInstance (pathGraph 3) p3JoinTree I₀ ∧
        emdDim (pathGraph 3) p3JoinTree I₀ < ⊤ ∧
        (∀ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag),
          IsValidEMDInstance (pathGraph 3) l I₁ →
          IsValidEMDInstance (pathGraph 3) r I₂ →
          ¬ LiteralJ5 l r (rfl : l.bag = r.bag) I₀ I₁ I₂) := by
  have hconn := pathGraph_connected (n := 3) (by omega)
  have hchord := pathGraph_isChordal 3
  have hroot := p3JoinTree_rooted
  obtain ⟨hval, hemd⟩ := emdDim_root_eq_minResolvingContaining hconn hroot
  refine ⟨hconn, hchord, hroot, hval, ?_, ?_⟩
  · rw [hemd]; exact ENat.natCast_lt_top _
  · intro I₁ I₂ hI₁ hI₂
    exact not_literalJ5_of_valid hconn hroot.1.subtreeSpec _ hI₁ hI₂

end JoinCounterexample

/-! ### 3. Counterexamples to literal introduce compatibility (`compatible_introduce`) -/

section IntroduceCounterexamples

/-- Literal Type-2 compatibility of `arXiv:2303.10646` Definition `compatible_introduce`
(`main.tex:543-553`): `(I1)` `S_I = insert v S_{I₂}`, `(I2)` reversed inclusion
`∀ r ∈ D_ext(I), r⁻ ∈ D_ext(I₂) ∨ r = 0`, `(I3)` `∀ r ∈ D_int(I), r_v = 1 ∧ r⁻ ∈ D_int(I₂)` or
`r = (1,…,1,0)`, `(I4)` `∀ (p, q) ∈ D_pair(I), (p⁻, q⁻) ∈ D_pair(I₂)`. -/
@[expose, nolint defsWithUnderscore]
def LiteralIntroCompat2 {V : Type*} [DecidableEq V] {v : V} {c : NiceCliqueTree V}
    (I : EMDData (NiceCliqueTree.introduce v c).bag) (I₂ : EMDData c.bag) : Prop :=
  I.sI = insert v I₂.sI ∧
  (∀ r ∈ I.dExt,
    restrictVec (Finset.subset_insert v c.bag) r ∈ I₂.dExt ∨ r = fun _ ↦ false) ∧
  (∀ r ∈ I.dInt,
    (r ⟨v, Finset.mem_insert_self v c.bag⟩ = true ∧
      restrictVec (Finset.subset_insert v c.bag) r ∈ I₂.dInt) ∨
    r = extendVec (fun _ ↦ true) v false) ∧
  (∀ pq ∈ I.dPair,
    (restrictVec (Finset.subset_insert v c.bag) pq.1,
      restrictVec (Finset.subset_insert v c.bag) pq.2) ∈ I₂.dPair)

/-- **Disproof of literal Lemma `join_node2` (`arXiv:2303.10646`, `main.tex:596`, reversed
`(I2)`)**: on `K₄ = completeGraph (Fin 4)` at
`t = introduce 3 (introduce 2 (introduce 1 (leaf 0)))`,
there exist valid instances `I` and `I₂` satisfying literal Type-2 compatibility and a solution
`S = {0}` of `I₂` such that `insert 3 S = {0, 3}` is NOT a solution of `I` (because `I₂.dExt`
may include a vector not coming from `I.dExt` that resolves `(1, 2)`). -/
theorem counterexample_literal_join_node2 :
    let G := completeGraph (Fin 4)
    let c : NiceCliqueTree (Fin 4) := .introduce 2 (.introduce 1 (.leaf 0))
    let t : NiceCliqueTree (Fin 4) := .introduce 3 c
    G.Connected ∧ G.IsChordal ∧ t.IsNiceCliqueTreeOf G ∧
      ∃ (I : EMDData t.bag) (I₂ : EMDData c.bag),
        IsValidEMDInstance G t I ∧
        IsValidEMDInstance G c I₂ ∧
        LiteralIntroCompat2 I I₂ ∧
        IsEMDSolution G c I₂ ({0} : Finset (Fin 4)) ∧
        ¬ IsEMDSolution G t I ({0, 3} : Finset (Fin 4)) := by
  let G := completeGraph (Fin 4)
  let c : NiceCliqueTree (Fin 4) := .introduce 2 (.introduce 1 (.leaf 0))
  let t : NiceCliqueTree (Fin 4) := .introduce 3 c
  have hconn : G.Connected := by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  have hchord : G.IsChordal := by
    rw [isChordal_iff_exists_isPerfectElimination]
    exact ⟨finCongr (Fintype.card_fin 4), fun _ _ _ _ _ hne _ _ heq ↦
      hne ((finCongr _).injective heq)⟩
  have hT : t.IsNiceCliqueTreeOf G := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by decide, fun u hu ↦ ?_,
        ⟨by decide, fun u hu ↦ ?_,
          ⟨by decide, fun u hu ↦ ?_, trivial⟩⟩⟩
      · fin_cases u <;> simp [c] at hu <;> decide
      · fin_cases u <;> simp at hu <;> decide
      · fin_cases u <;> simp at hu; decide
    · ext x; fin_cases x <;> decide
    · intro u v _; left; exact ⟨by fin_cases u <;> decide, by fin_cases v <;> decide⟩
  have hdist_top : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).dist u v = if u = v then 0 else 1 := by
    intro u v
    split_ifs with h
    · subst h; simp
    · exact (⊤ : SimpleGraph (Fin 4)).dist_eq_one_iff_adj.mpr h
  let r₁ : c.bag → Bool := fun u ↦ decide (u.1 ≠ 1)
  let I : EMDData t.bag := ⟨{0, 3}, ∅, ∅, ∅⟩
  let I₂ : EMDData c.bag := ⟨{0}, ∅, {r₁}, ∅⟩
  refine ⟨hconn, hchord, hT, I, I₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, Or.inr (by decide),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_, Or.inr (by decide),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    intro r hr
    rw [Finset.mem_singleton] at hr; subst hr
    exact ⟨⟨1, by decide⟩, rfl⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · refine ⟨by decide, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, by decide⟩
    intro x hx y hy hxy
    have h12 : (x = 0 ∨ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
      fin_cases x <;> fin_cases y <;> simp at hx hy hxy ⊢
    rcases h12 with (rfl | rfl) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simpa [resolves_iff, hdist_top] using hxy
    · left; refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simpa [resolves_iff, hdist_top] using hxy.symm
    · right; refine ⟨r₁, Finset.mem_singleton_self r₁, ?_⟩
      have hv1 : vecMin (fun u : c.bag ↦ distVec G c.bag 1 u + if r₁ u then 1 else 0) = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans (by simp [distVec_apply, r₁])
      have hv2 : 1 ≤ vecMin (fun u : c.bag ↦ distVec G c.bag 2 u + if r₁ u then 1 else 0) := by
        refine le_vecMin (by decide) fun u ↦ ?_
        rcases u with ⟨u, hu⟩
        fin_cases u <;> simp [distVec_apply, r₁, G, hdist_top]
      dsimp only [G, c] at hv1 hv2
      change vecMin _ ≠ vecMin _; omega
    · right; refine ⟨r₁, Finset.mem_singleton_self r₁, ?_⟩
      have hv1 : vecMin (fun u : c.bag ↦ distVec G c.bag 1 u + if r₁ u then 1 else 0) = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans (by simp [distVec_apply, r₁])
      have hv2 : 1 ≤ vecMin (fun u : c.bag ↦ distVec G c.bag 2 u + if r₁ u then 1 else 0) := by
        refine le_vecMin (by decide) fun u ↦ ?_
        rcases u with ⟨u, hu⟩
        fin_cases u <;> simp [distVec_apply, r₁, G, hdist_top]
      dsimp only [G, c] at hv1 hv2
      change vecMin _ ≠ vecMin _; omega
  · intro hsol
    rcases hsol.2.1 1 (by decide) 2 (by decide) (by decide) with
      ⟨s, hs, hres⟩ | ⟨_, hr, _⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [resolves_iff, hdist_top] at hres
    · exact Finset.notMem_empty _ hr

/-- **Disproof of literal `(I5)` and Lemma `join_node4` (`arXiv:2303.10646`, `main.tex:550, 621`)**:
literal `(I5)` requires `(r, (0,…,0)) ∈ D_pair(I₁)` for every distance-`≤ 2` vector `r` on the
child `c`, which is impossible for any valid instance `I₁` because no vertex outside
`c.subtreeVerts` can have distance `0` to any vertex in `c.bag`. -/
theorem counterexample_literal_join_node4 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} {c : NiceCliqueTree V} (hSpec : SubtreeSpec G (.introduce v c))
    {I₁ : EMDData c.bag} (hI₁ : IsValidEMDInstance G c I₁) :
    ¬ ∀ p ∈ insideDist2 c, (p, fun _ ↦ (0 : Fin 5)) ∈ I₁.dPair := by
  intro hI5
  have hSpec_c := hSpec.introduce_child
  obtain ⟨u₀, hu₀⟩ := hSpec_c.1.bag_nonempty
  let p0 : c.bag → Fin 4 := fun u ↦ ⟨G.dist u₀ u.1, by
    have : G.dist u₀ u.1 ≤ 1 := by
      by_cases h : u₀ = u.1
      · subst h; simp
      · rw [G.dist_eq_one_iff_adj.mpr (hSpec_c.1.bag_isClique hu₀ u.2 h)]
    omega⟩
  have hp : p0 ∈ insideDist2 c := by
    rw [mem_insideDist2_iff hG hSpec_c]
    refine ⟨u₀, c.bag_subset_subtreeVerts hu₀, ?_, rfl⟩
    rw [(distToSet_eq_zero_iff hG (Finset.coe_nonempty.mpr hSpec_c.1.bag_nonempty)).mpr
      (Finset.mem_coe.mpr hu₀)]; omega
  obtain ⟨_, y, hy_not, _, hy_vec⟩ := hI₁.2.2.2.2 _ (hI5 p0 hp)
  have h0 : G.dist y u₀ = 0 := by
    have := congrFun hy_vec ⟨u₀, hu₀⟩
    simpa [distVec_apply, toNat5_apply] using this
  exact hy_not ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
    (not_not.mpr (hG y u₀)) ▸ c.bag_subset_subtreeVerts hu₀)

/-- Helper: exact distances on `pathGraph n`. -/
private lemma pathGraph_dist_eq {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b = Int.natAbs ((a.1 : ℤ) - b.1) := by
  have hle : ∀ (u v : Fin n), (pathGraph n).dist u v ≤ Int.natAbs ((u.1 : ℤ) - v.1) := by
    intro u v
    suffices ∀ d (x y : Fin n), x.1 + d = y.1 → (pathGraph n).dist x y ≤ d by
      rcases le_total u.1 v.1 with huv | hvu
      · have := this (v.1 - u.1) u v (by omega); omega
      · rw [dist_comm]; have := this (u.1 - v.1) v u (by omega); omega
    intro d
    induction d with
    | zero => intro x y h; have : x = y := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro x y h
      let z : Fin n := ⟨x.1 + 1, by omega⟩
      have hxz : (pathGraph n).Adj x z := by rw [pathGraph_adj]; left; rfl
      have hdz : (pathGraph n).dist z y ≤ d := ih z y (by simp [z]; omega)
      have htri := (pathGraph_connected (Nat.pos_of_ne_zero (by omega))).dist_triangle
        (u := x) (v := z) (w := y)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxz] at htri
      omega
  have hge : ∀ {u v : Fin n} (w : (pathGraph n).Walk u v),
      Int.natAbs ((u.1 : ℤ) - v.1) ≤ w.length := by
    intro u v w
    induction w with
    | nil => simp
    | cons hadj q ih =>
      rw [pathGraph_adj] at hadj
      simp only [Walk.length_cons]
      omega
  have hconn := pathGraph_connected (n := n) (Fin.pos a)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
  exact le_antisymm (hle a b) (hw ▸ hge w)

/-- **Disproof of literal Lemma `join_node5` (`main.tex:648`) and literal `node_introduce_main`
(`main.tex:556`)**: on `P₄ = pathGraph 4` at the introduce node
`t = introduce 2 (forget 0 (introduce 1 (leaf 0)))`, the valid instance
`I = ({2}, ∅, ∅, {((1,2), (2,1))})` has `S = {2}` as a minimal solution (`emdDim = 1`), yet NO
instance `I₂` satisfying literal Type-2 compatibility `(I4)` has `S \ {2} = ∅` as a solution, and
every such `I₂` has `emdDim(I₂) + 1 ≥ 2 > 1 = emdDim(I)`. -/
theorem counterexample_literal_join_node5 :
    let G := pathGraph 4
    let c : NiceCliqueTree (Fin 4) := .forget 0 (.introduce 1 (.leaf 0))
    let t : NiceCliqueTree (Fin 4) := .introduce 2 c
    let T : NiceCliqueTree (Fin 4) := .forget 2 (.introduce 3 (.forget 1 t))
    G.Connected ∧ G.IsChordal ∧ T.IsNiceCliqueTreeRootedAt G 3 ∧
      ∃ I : EMDData t.bag,
        IsValidEMDInstance G t I ∧
        IsEMDSolution G t I ({2} : Finset (Fin 4)) ∧
        emdDim G t I = 1 ∧
        ∀ I₂ : EMDData c.bag, LiteralIntroCompat2 I I₂ →
          ¬ IsEMDSolution G c I₂ ∅ ∧ (2 : ℕ∞) ≤ emdDim G c I₂ + 1 := by
  let G := pathGraph 4
  let c : NiceCliqueTree (Fin 4) := .forget 0 (.introduce 1 (.leaf 0))
  let t : NiceCliqueTree (Fin 4) := .introduce 2 c
  let T : NiceCliqueTree (Fin 4) := .forget 2 (.introduce 3 (.forget 1 t))
  have hconn : G.Connected := pathGraph_connected (by omega)
  have hchord : G.IsChordal := pathGraph_isChordal 4
  have hT : T.IsNiceCliqueTreeRootedAt G 3 := by
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · refine ⟨by decide, by decide, ⟨by decide, ?_, ⟨by decide, by decide,
          ⟨by decide, ?_, ⟨by decide, by decide, ⟨by decide, ?_, trivial⟩⟩⟩⟩⟩⟩
      · intro u hu; fin_cases u <;> simp [t, c] at hu;
          rw [pathGraph_adj]; right; decide
      · intro u hu; fin_cases u <;> simp [c] at hu;
          rw [pathGraph_adj]; right; decide
      · intro u hu; fin_cases u <;> simp at hu;
          rw [pathGraph_adj]; right; decide
    · ext x; fin_cases x <;> decide
    · intro u v hadj
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp at hadj
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  let p0 : t.bag → Fin 4 := fun u ↦ if u.1 = 1 then 1 else 2
  let q3 : t.bag → Fin 5 := fun u ↦ if u.1 = 1 then 2 else 1
  let I : EMDData t.bag := ⟨{2}, ∅, ∅, {(p0, q3)}⟩
  have hvalid : IsValidEMDInstance G t I := by
    refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, Or.inr (by decide), ?_⟩
    intro pq hpq
    rw [Finset.mem_singleton] at hpq
    subst hpq
    refine ⟨⟨0, by decide, ?_, ?_⟩, ⟨3, by decide, ?_, ?_⟩⟩
    · exact (distToSet_le (G := G) (x := 0) (u := 1) (by decide)).trans
        (by dsimp only [G]; rw [pathGraph_dist_eq]; decide)
    · ext ⟨u, hu⟩; fin_cases u <;> simp [t, c] at hu <;>
        simp [distVec_apply, p0, toNat4_apply, G, pathGraph_dist_eq]
    · have hmin : vecMin (toNat4 p0) = 1 := by
        apply le_antisymm
        · exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans (by simp [toNat4_apply, p0])
        · refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
          fin_cases u <;> simp [t, c] at hu <;> simp [toNat4_apply, p0]
      rw [hmin]
      exact (distToSet_le (G := G) (x := 3) (u := 2) (by decide)).trans
        (by dsimp only [G]; rw [pathGraph_dist_eq]; decide)
    · ext ⟨u, hu⟩; fin_cases u <;> simp [t, c] at hu <;>
        simp [distVec_apply, q3, toNat5_apply, G, pathGraph_dist_eq]
  have hsol : IsEMDSolution G t I ({2} : Finset (Fin 4)) := by
    refine ⟨by decide, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_, by decide⟩
    · intro x hx y hy hxy
      left; refine ⟨2, Finset.mem_singleton_self 2, ?_⟩
      fin_cases x <;> fin_cases y <;>
        simp [t, c] at hx hy hxy <;>
        simp [resolves_iff, G, pathGraph_dist_eq]
    · intro pq hpq x hx hxvec y hy hyvec
      rw [Finset.mem_singleton] at hpq
      subst hpq
      have hx0 : x = 0 := by
        have hv := congrFun hxvec ⟨2, by decide⟩
        fin_cases x <;> simp [t, c] at hx <;>
          simp [distVec_apply, p0, toNat4_apply, G, pathGraph_dist_eq] at hv ⊢
      have hy3 : y = 3 := by
        fin_cases y <;> simp [t, c] at hy ⊢
      subst hx0; subst hy3
      exact ⟨2, Finset.mem_singleton_self 2, by simp [resolves_iff, G, pathGraph_dist_eq]⟩
  have hdim1 : emdDim G t I = 1 := by
    apply le_antisymm
    · exact (emdDim_le_of_isEMDSolution hsol).trans (by simp)
    · refine le_iInf₂ fun S hS ↦ ?_
      have h2S : (2 : Fin 4) ∈ S := by
        have hmem : (2 : Fin 4) ∈ S ∩ t.bag := by rw [hS.2.2.2.2]; decide
        exact (Finset.mem_inter.mp hmem).1
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨2, h2S⟩
      exact_mod_cast this
  refine ⟨hconn, hchord, hT, I, hvalid, hsol, hdim1, ?_⟩
  intro I₂ hcompat
  have hpair_mem : (restrictVec (Finset.subset_insert 2 c.bag) p0,
      restrictVec (Finset.subset_insert 2 c.bag) q3) ∈ I₂.dPair :=
    hcompat.2.2.2 (p0, q3) (Finset.mem_singleton_self _)
  have hne_sol : ∀ S₂ : Finset (Fin 4), IsEMDSolution G c I₂ S₂ → S₂.Nonempty := by
    intro S₂ hS₂
    have h0vec : distVec G c.bag 0 =
        toNat4 (restrictVec (Finset.subset_insert 2 c.bag) p0) := by
      ext ⟨u, hu⟩; fin_cases u <;> simp [c] at hu
      have hp1 : (restrictVec (Finset.subset_insert 2 c.bag) p0 ⟨1, by decide⟩).1 = 1 := rfl
      simp [distVec_apply, toNat4_apply, G, pathGraph_dist_eq, hp1]
    have h3vec : distVec G c.bag 3 =
        toNat5 (restrictVec (Finset.subset_insert 2 c.bag) q3) := by
      ext ⟨u, hu⟩; fin_cases u <;> simp [c] at hu
      have hq1 : (restrictVec (Finset.subset_insert 2 c.bag) q3 ⟨1, by decide⟩).1 = 2 := rfl
      simp [distVec_apply, toNat5_apply, G, pathGraph_dist_eq, hq1]
    obtain ⟨s, hs, _⟩ := hS₂.2.2.2.1 _ hpair_mem 0 (by decide) h0vec 3 (by decide) h3vec
    exact ⟨s, Finset.mem_coe.mp hs⟩
  refine ⟨fun h0 ↦ by obtain ⟨s, hs⟩ := hne_sol ∅ h0; exact Finset.notMem_empty s hs, ?_⟩
  have h1 : (1 : ℕ∞) ≤ emdDim G c I₂ := by
    refine le_iInf₂ fun S₂ hS₂ ↦ ?_
    have : 1 ≤ S₂.card := Finset.card_pos.mpr (hne_sol S₂ hS₂)
    exact_mod_cast this
  calc (2 : ℕ∞) = 1 + 1 := by rfl
    _ ≤ emdDim G c I₂ + 1 := add_le_add h1 le_rfl

/-- **Disproof of outer `D_pair` distance preservation (`arXiv:2303.10646`, `main.tex:367, 639`)**:
on `P₅ = pathGraph 5` at the introduce node `t = introduce 2 (forget 0 (introduce 1 (leaf 0)))`,
vertex `y = 4 ∉ t.subtreeVerts` satisfies `d(4, X_t) = 2 ≤ 2` yet `d(4, X_c) = 3 > 2`. -/
theorem counterexample_outer_dist_bound :
    let G := pathGraph 5
    let c : NiceCliqueTree (Fin 5) := .forget 0 (.introduce 1 (.leaf 0))
    let t : NiceCliqueTree (Fin 5) := .introduce 2 c
    G.Connected ∧ G.IsChordal ∧
      (4 : Fin 5) ∉ t.subtreeVerts ∧
      distToSet G 4 (t.bag : Set (Fin 5)) = 2 ∧
      distToSet G 4 (c.bag : Set (Fin 5)) = 3 := by
  let G := pathGraph 5
  let c : NiceCliqueTree (Fin 5) := .forget 0 (.introduce 1 (.leaf 0))
  let t : NiceCliqueTree (Fin 5) := .introduce 2 c
  refine ⟨pathGraph_connected (by omega), pathGraph_isChordal 5, by decide, ?_, ?_⟩
  · apply le_antisymm
    · exact (distToSet_le (G := G) (x := 4) (u := 2) (by decide)).trans
        (by dsimp only [G]; rw [pathGraph_dist_eq]; decide)
    · refine le_distToSet (Finset.coe_nonempty.mpr (by decide)) fun u hu ↦ ?_
      rw [Finset.mem_coe] at hu
      fin_cases u <;> simp at hu <;>
        dsimp only [G] <;> rw [pathGraph_dist_eq] <;> decide
  · apply le_antisymm
    · exact (distToSet_le (G := G) (x := 4) (u := 1) (by decide)).trans
        (by dsimp only [G]; rw [pathGraph_dist_eq]; decide)
    · refine le_distToSet (Finset.coe_nonempty.mpr (by decide)) fun u hu ↦ ?_
      rw [Finset.mem_coe] at hu
      fin_cases u <;> simp at hu;
        dsimp only [G]; rw [pathGraph_dist_eq]; decide

end IntroduceCounterexamples

/-! ### 4. Counterexamples to literal forget compatibility (`resolved_outside2`) -/

section ForgetCounterexamples

/-- Literal forget compatibility of `arXiv:2303.10646` Definition `compatible_forget`
(`main.tex:689-699`): `(F1)` `S_I = S_{I₁}.erase v`, `(F2)` reversed inclusion
`∀ r ∈ D_ext(I), extendErase v r true ∈ D_ext(I₁)`, `(F3)` `∀ r ∈ D_int(I), extendErase v r false
∈ D_int(I₁) ∨ extendErase v r true ∈ D_int(I₁)` (omitting `extendErase v (fun _ ↦ true) false`
when `r = fun _ ↦ false`), and `(F4)` for `D_pair`. -/
@[expose, nolint defsWithUnderscore]
def LiteralForgetCompat {V : Type*} [DecidableEq V] (v : V) (c : NiceCliqueTree V)
    (I : EMDData (NiceCliqueTree.forget v c).bag) (I₁ : EMDData c.bag) : Prop :=
  I.sI = I₁.sI.erase v ∧
  (∀ r ∈ I.dExt, extendErase v r true ∈ I₁.dExt) ∧
  (∀ r ∈ I.dInt, extendErase v r false ∈ I₁.dInt ∨ extendErase v r true ∈ I₁.dInt) ∧
  (∀ pq ∈ I.dPair, ∀ p' ∈ insideDist2 c,
    restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
      (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair)

/-- **Disproof of literal Lemma `resolved_outside2` (`arXiv:2303.10646`, `main.tex:712-715`)**:
on `P₃ = pathGraph 3` at the forget node `t = forget 0 (introduce 1 (leaf 0))`, the all-ones
binary vector `r = (1, 1)` satisfies `r 0 = true` yet does NOT resolve `(0, 1)` on `{0, 1}` while
its restriction `r⁻ = (1)` DOES resolve `(0, 1)` on `{1}`. -/
theorem counterexample_literal_resolved_outside2 :
    let G := pathGraph 3
    let c : NiceCliqueTree (Fin 3) := .introduce 1 (.leaf 0)
    let t : NiceCliqueTree (Fin 3) := .forget 0 c
    let r : c.bag → Bool := fun _ ↦ true
    let r_minus : t.bag → Bool := restrictVec (Finset.erase_subset 0 c.bag) r
    G.Connected ∧ G.IsChordal ∧
      r ⟨0, by decide⟩ = true ∧
      ¬ ResolvesVec r (distVec G c.bag 0) (distVec G c.bag 1) ∧
      ResolvesVec r_minus (distVec G t.bag 0) (distVec G t.bag 1) := by
  let G := pathGraph 3
  let c : NiceCliqueTree (Fin 3) := .introduce 1 (.leaf 0)
  let t : NiceCliqueTree (Fin 3) := .forget 0 c
  let r : c.bag → Bool := fun _ ↦ true
  let r_minus : t.bag → Bool := restrictVec (Finset.erase_subset 0 c.bag) r
  refine ⟨pathGraph_connected (by omega), pathGraph_isChordal 3, rfl, ?_, ?_⟩
  · intro hres
    apply hres
    have h0 : vecMin (fun u : c.bag ↦ distVec G c.bag 0 u + if r u then 1 else 0) = 1 := by
      apply le_antisymm
      · exact (vecMin_le (by decide) _ ⟨0, by decide⟩).trans
          (by simp [distVec_apply, r])
      · refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [c] at hu <;>
          simp [distVec_apply, r, G, pathGraph_dist_eq]
    have h1 : vecMin (fun u : c.bag ↦ distVec G c.bag 1 u + if r u then 1 else 0) = 1 := by
      apply le_antisymm
      · exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans
          (by simp [distVec_apply, r])
      · refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [c] at hu <;>
          simp [distVec_apply, r, G, pathGraph_dist_eq]
    rw [h0, h1]
  · have hr1 : r_minus ⟨1, by decide⟩ = true := rfl
    have h0 : vecMin (fun u : t.bag ↦ distVec G t.bag 0 u + if r_minus u then 1 else 0) = 2 := by
      apply le_antisymm
      · exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans
          (by simp [distVec_apply, hr1, G, pathGraph_dist_eq])
      · refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [t, c] at hu;
          simp [distVec_apply, hr1, G, pathGraph_dist_eq]
    have h1 : vecMin (fun u : t.bag ↦ distVec G t.bag 1 u + if r_minus u then 1 else 0) = 1 := by
      apply le_antisymm
      · exact (vecMin_le (by decide) _ ⟨1, by decide⟩).trans
          (by simp [distVec_apply, hr1])
      · refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [t, c] at hu;
          simp [distVec_apply, hr1]
    change vecMin _ ≠ vecMin _
    rw [h0, h1]
    omega

/-- **Disproof of literal Lemma `calcul_forget1` (`arXiv:2303.10646`, `main.tex:723`, reversed
`(F2)`)**: on `K₃ = completeGraph (Fin 3)` at the forget node
`t = forget 2 (forget 1 (introduce 2 (introduce 1 (leaf 0))))`, there exist valid instances
`I` and `I₁` satisfying literal `compatible_forget` and a solution `S = {0}` of `I₁` that is NOT
a solution of `I` (because `I₁.dExt` contains a vector resolving `(1, 2)` while `I.dExt = ∅`). -/
theorem counterexample_literal_calcul_forget1 :
    let G := completeGraph (Fin 3)
    let c : NiceCliqueTree (Fin 3) := .forget 1 (.introduce 2 (.introduce 1 (.leaf 0)))
    let t : NiceCliqueTree (Fin 3) := .forget 2 c
    G.Connected ∧ G.IsChordal ∧ t.IsNiceCliqueTreeRootedAt G 0 ∧
      ∃ (I : EMDData t.bag) (I₁ : EMDData c.bag),
        IsValidEMDInstance G t I ∧
        IsValidEMDInstance G c I₁ ∧
        LiteralForgetCompat (2 : Fin 3) c I I₁ ∧
        IsEMDSolution G c I₁ ({0} : Finset (Fin 3)) ∧
        ¬ IsEMDSolution G t I ({0} : Finset (Fin 3)) := by
  let G := completeGraph (Fin 3)
  let c : NiceCliqueTree (Fin 3) := .forget 1 (.introduce 2 (.introduce 1 (.leaf 0)))
  let t : NiceCliqueTree (Fin 3) := .forget 2 c
  have hconn : G.Connected := by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
    by_cases h : u = v
    · subst h; exact Reachable.refl _
    · exact Adj.reachable h
  have hchord : G.IsChordal := by
    rw [isChordal_iff_exists_isPerfectElimination]
    exact ⟨finCongr (Fintype.card_fin 3), fun _ _ _ _ _ hne _ _ heq ↦
      hne ((finCongr _).injective heq)⟩
  have hT : t.IsNiceCliqueTreeRootedAt G 0 := by
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · refine ⟨by decide, by decide, ⟨by decide, by decide,
        ⟨by decide, fun u hu ↦ ?_, ⟨by decide, fun u hu ↦ ?_, trivial⟩⟩⟩⟩
      · fin_cases u <;> simp at hu <;> decide
      · fin_cases u <;> simp at hu; decide
    · ext x; fin_cases x <;> decide
    · intro u v _
      exact Or.inr (Or.inr (Or.inl ⟨by fin_cases u <;> decide, by fin_cases v <;> decide⟩))
  have hdist_top : ∀ u v : Fin 3, (⊤ : SimpleGraph (Fin 3)).dist u v = if u = v then 0 else 1 := by
    intro u v
    split_ifs with h
    · subst h; simp
    · exact (⊤ : SimpleGraph (Fin 3)).dist_eq_one_iff_adj.mpr h
  let r₂ : c.bag → Bool := fun u ↦ decide (u.1 ≠ 2)
  let I : EMDData t.bag := ⟨{0}, ∅, ∅, ∅⟩
  let I₁ : EMDData c.bag := ⟨{0}, ∅, {r₂}, ∅⟩
  refine ⟨hconn, hchord, hT, I, I₁, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, Or.inr (by decide),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_, Or.inr (by decide),
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    intro r hr; rw [Finset.mem_singleton] at hr; subst hr
    exact ⟨⟨2, by decide⟩, rfl⟩
  · refine ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · refine ⟨by decide, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, by decide⟩
    intro x hx y hy hxy
    have hcases : (x = 0 ∨ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    rcases hcases with (rfl | rfl) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simpa [resolves_iff, hdist_top] using hxy
    · left; refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simpa [resolves_iff, hdist_top] using hxy.symm
    · right; refine ⟨r₂, Finset.mem_singleton_self r₂, ?_⟩
      have h1 : 1 ≤ vecMin (fun u : c.bag ↦ distVec G c.bag 1 u + if r₂ u then 1 else 0) := by
        refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [c] at hu <;>
          simp [distVec_apply, r₂, G, hdist_top]
      have h2 : vecMin (fun u : c.bag ↦ distVec G c.bag 2 u + if r₂ u then 1 else 0) = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (vecMin_le (by decide) _ ⟨2, by decide⟩).trans (by simp [distVec_apply, r₂])
      dsimp only [G, c] at h1 h2
      change vecMin _ ≠ vecMin _; omega
    · right; refine ⟨r₂, Finset.mem_singleton_self r₂, ?_⟩
      have h1 : 1 ≤ vecMin (fun u : c.bag ↦ distVec G c.bag 1 u + if r₂ u then 1 else 0) := by
        refine le_vecMin (by decide) fun ⟨u, hu⟩ ↦ ?_
        fin_cases u <;> simp [c] at hu <;>
          simp [distVec_apply, r₂, G, hdist_top]
      have h2 : vecMin (fun u : c.bag ↦ distVec G c.bag 2 u + if r₂ u then 1 else 0) = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact (vecMin_le (by decide) _ ⟨2, by decide⟩).trans (by simp [distVec_apply, r₂])
      dsimp only [G, c] at h1 h2
      change vecMin _ ≠ vecMin _; omega
  · intro hsol
    rcases hsol.2.1 1 (by decide) 2 (by decide) (by decide) with
      ⟨s, hs, hres⟩ | ⟨_, hr, _⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hs; subst hs
      simp [resolves_iff, hdist_top] at hres
    · exact Finset.notMem_empty _ hr

/-- **Disproof of literal Lemma `calcul_forget2` (`main.tex:739`) and literal Lemma
`node_forget_main` (`main.tex:702`)**: on `P₃ = pathGraph 3` at the forget node
`t = forget 0 (introduce 1 (leaf 0))`, the valid instance `I = (∅, {(0)}, {(0)}, ∅)` has unique
solution `S = {0}` (`emdDim = 1`), yet NO `I₁` satisfying literal `(F1)` and `(F3)` admits any
solution (`emdDim(I₁) = ⊤`), because `traceVec {0,1} 0 = (0 ↦ false, 1 ↦ true)` is neither
`r|0` nor `r|1` for `r = (0)` on `{1}`. -/
theorem counterexample_literal_calcul_forget2 :
    let G := pathGraph 3
    let c : NiceCliqueTree (Fin 3) := .introduce 1 (.leaf 0)
    let t : NiceCliqueTree (Fin 3) := .forget 0 c
    let T : NiceCliqueTree (Fin 3) := .forget 1 (.introduce 2 t)
    G.Connected ∧ G.IsChordal ∧ T.IsNiceCliqueTreeRootedAt G 2 ∧
      ∃ I : EMDData t.bag,
        IsValidEMDInstance G t I ∧
        IsEMDSolution G t I ({0} : Finset (Fin 3)) ∧
        emdDim G t I = 1 ∧
        ∀ I₁ : EMDData c.bag,
          LiteralForgetCompat (0 : Fin 3) c I I₁ →
          (¬ IsEMDSolution G c I₁ ({0} : Finset (Fin 3))) ∧ emdDim G c I₁ = ⊤ := by
  let G := pathGraph 3
  let c : NiceCliqueTree (Fin 3) := .introduce 1 (.leaf 0)
  let t : NiceCliqueTree (Fin 3) := .forget 0 c
  let T : NiceCliqueTree (Fin 3) := .forget 1 (.introduce 2 t)
  have hconn : G.Connected := pathGraph_connected (by omega)
  have hchord : G.IsChordal := pathGraph_isChordal 3
  have hT : T.IsNiceCliqueTreeRootedAt G 2 := by
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · refine ⟨by decide, by decide, ⟨by decide, ?_, ⟨by decide, by decide,
        ⟨by decide, ?_, trivial⟩⟩⟩⟩
      · intro u hu; fin_cases u <;> simp [t, c] at hu;
          rw [pathGraph_adj]; right; decide
      · intro u hu; fin_cases u <;> simp at hu;
          rw [pathGraph_adj]; right; decide
    · ext x; fin_cases x <;> decide
    · intro u v hadj
      rw [pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp at hadj
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  let z : t.bag → Bool := fun _ ↦ false
  let I : EMDData t.bag := ⟨∅, {z}, {z}, ∅⟩
  have hvalid : IsValidEMDInstance G t I := by
    refine ⟨by decide, ?_, ?_, Or.inl (by decide), fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    · intro r hr; rw [Finset.mem_singleton] at hr; subst hr; exact ⟨⟨1, by decide⟩, rfl⟩
    · intro r hr; rw [Finset.mem_singleton] at hr; subst hr; exact ⟨⟨1, by decide⟩, rfl⟩
  have hsol : IsEMDSolution G t I ({0} : Finset (Fin 3)) := by
    refine ⟨by decide, ?_, ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim, by decide⟩
    · intro x hx y hy hxy
      left; refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      fin_cases x <;> fin_cases y <;> simp [t, c] at hx hy hxy <;>
        simp [resolves_iff, G, pathGraph_dist_eq]
    · intro r hr
      rw [Finset.mem_singleton] at hr; subst hr
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      ext ⟨u, hu⟩
      fin_cases u <;> simp [t, c] at hu
      have hd : distToSet G 0 (t.bag : Set (Fin 3)) = 1 := by
        apply le_antisymm
        · exact (distToSet_le (G := G) (x := 0) (u := 1) (by decide)).trans
            (by dsimp only [G]; rw [pathGraph_dist_eq]; decide)
        · refine le_distToSet (Finset.coe_nonempty.mpr (by decide)) fun w hw ↦ ?_
          rw [Finset.mem_coe] at hw
          fin_cases w <;> simp [t, c] at hw;
            dsimp only [G]; rw [pathGraph_dist_eq]; decide
      simp [traceVec_apply, hd, z, G, pathGraph_dist_eq]
  have hdim1 : emdDim G t I = 1 := by
    apply le_antisymm
    · exact (emdDim_le_of_isEMDSolution hsol).trans (by simp)
    · refine le_iInf₂ fun S hS ↦ ?_
      obtain ⟨s, hs, _⟩ := hS.2.2.1 z (Finset.mem_singleton_self z)
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hs⟩
      exact_mod_cast this
  refine ⟨hconn, hchord, hT, I, hvalid, hsol, hdim1, ?_⟩
  intro I₁ hcompat
  have hF1 : I₁.sI.erase 0 = ∅ := hcompat.1.symm
  have h1_not_SI : (1 : Fin 3) ∉ I₁.sI := by
    intro h1
    have : (1 : Fin 3) ∈ I₁.sI.erase 0 := Finset.mem_erase.mpr ⟨by decide, h1⟩
    rw [hF1] at this; exact Finset.notMem_empty _ this
  have hF3 := hcompat.2.2.1 z (Finset.mem_singleton_self z)
  have hno_sol : ∀ S₁ : Finset (Fin 3), ¬ IsEMDSolution G c I₁ S₁ := by
    intro S₁ hS₁
    have h1_not : (1 : Fin 3) ∉ S₁ := by
      intro h1
      have : (1 : Fin 3) ∈ S₁ ∩ c.bag := Finset.mem_inter.mpr ⟨h1, by decide⟩
      rw [hS₁.2.2.2.2] at this
      exact h1_not_SI this
    have hget_false1 : ∃ s ∈ S₁, traceVec G c.bag s ⟨1, by decide⟩ = false := by
      rcases hF3 with hmem | hmem
      · obtain ⟨s, hs, htr⟩ := hS₁.2.2.1 _ hmem
        refine ⟨s, hs, ?_⟩
        have h1 := congrFun htr ⟨1, by decide⟩
        have he1 : extendErase 0 z false ⟨1, by decide⟩ = false := rfl
        exact h1.trans he1
      · obtain ⟨s, hs, htr⟩ := hS₁.2.2.1 _ hmem
        refine ⟨s, hs, ?_⟩
        have h1 := congrFun htr ⟨1, by decide⟩
        have he1 : extendErase 0 z true ⟨1, by decide⟩ = false := rfl
        exact h1.trans he1
    obtain ⟨s, hs, htr1⟩ := hget_false1
    have hs_sub : s ∈ c.subtreeVerts := hS₁.1 hs
    have hs0 : s = 0 := by
      fin_cases s
      · rfl
      · exact (h1_not hs).elim
      · simp [c] at hs_sub
    subst hs0
    have hd0 : distToSet G 0 (c.bag : Set (Fin 3)) = 0 :=
      (distToSet_eq_zero_iff hconn (Finset.coe_nonempty.mpr (by decide))).mpr (by decide)
    simp [traceVec_apply, hd0, G, pathGraph_dist_eq] at htr1
  refine ⟨hno_sol {0}, ?_⟩
  rw [emdDim_eq_top_iff]
  exact hno_sol

end ForgetCounterexamples

/-! ### 5. Single-vertex edge case in Lemma `multi` (`main.tex:779-785`) -/

section SingleVertexCounterexample

/-- **Disproof of literal Lemma `multi` (`arXiv:2303.10646`, `main.tex:779-785`) on `K₁`**:
on the 1-vertex connected chordal graph `⊥ : SimpleGraph (Fin 1)`, `metricDim = 0` whereas
`minResolvingContaining G 0 = 1`, so `metricDim ≠ sInf {minResolvingContaining G v | v}` without
`Nontrivial V`. -/
theorem counterexample_literal_multi_fin1 :
    let G : SimpleGraph (Fin 1) := ⊥
    G.Connected ∧ G.IsChordal ∧
      G.metricDim = 0 ∧
      minResolvingContaining G (0 : Fin 1) = 1 ∧
      G.metricDim ≠ sInf {k : ℕ | ∃ v : Fin 1, minResolvingContaining G v = k} := by
  let G : SimpleGraph (Fin 1) := ⊥
  have hconn : G.Connected := (connected_iff _).mpr
    ⟨fun u v ↦ (Subsingleton.elim u v) ▸ Reachable.refl _, ⟨0⟩⟩
  have hchord : G.IsChordal := by
    rw [isChordal_iff_exists_isPerfectElimination]
    refine ⟨finCongr (Fintype.card_fin 1), fun _ u v _ _ hne _ _ ↦ ?_⟩
    have hc := Fintype.card_fin 1
    exact (hne (Fin.ext (by have := u.2; have := v.2; omega))).elim
  have hdim0 : G.metricDim = 0 := by
    have hgen : G.IsMetricGenerator ((∅ : Finset (Fin 1)) : Set (Fin 1)) := fun x y hne ↦
      (hne (Subsingleton.elim x y)).elim
    exact Nat.eq_zero_of_le_zero (by simpa using G.metricDim_le_of_isMetricGenerator hgen)
  have hmin1 : minResolvingContaining G (0 : Fin 1) = 1 := by
    rw [minResolvingContaining_eq_sInf]
    apply le_antisymm
    · refine Nat.sInf_le ⟨{0}, rfl, Finset.mem_singleton_self 0, fun x y hne ↦
        (hne (Subsingleton.elim x y)).elim⟩
    · refine le_csInf ⟨1, {0}, rfl, Finset.mem_singleton_self 0, fun x y hne ↦
        (hne (Subsingleton.elim x y)).elim⟩ ?_
      rintro m ⟨S, rfl, h0S, _⟩
      exact Finset.card_pos.mpr ⟨0, h0S⟩
  have hsInf1 : sInf {k : ℕ | ∃ v : Fin 1, minResolvingContaining G v = k} = 1 := by
    have hset : {k : ℕ | ∃ v : Fin 1, minResolvingContaining G v = k} = {1} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v 0]; exact hmin1
      · rintro rfl; exact ⟨0, hmin1⟩
    rw [hset, csInf_singleton]
  exact ⟨hconn, hchord, hdim0, hmin1, by rw [hdim0, hsInf1]; decide⟩

end SingleVertexCounterexample

/-! ### 6. Non-degenerate joint-hypothesis non-vacuity witnesses (`diamondGraph`) -/

section NonVacuityWitnesses

/-- The 4-vertex diamond graph (`K₄` minus edge `{0, 3}`): finite, connected, chordal, non-tree
(contains triangle `{0, 1, 2}`), non-complete (`¬ Adj 0 3`), with `ω = 3`, `tw = 2`, and
`metricDim = 2`. -/
@[expose, nolint defsWithUnderscore]
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[nolint defsWithUnderscore]
instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun u v ↦ by
  unfold diamondGraph; dsimp only; infer_instance

/-- `diamondGraph` is connected, chordal, non-complete, and contains a triangle. -/
theorem diamondGraph_properties :
    diamondGraph.Connected ∧
      diamondGraph.IsChordal ∧
      diamondGraph ≠ ⊤ ∧
      diamondGraph.IsClique ({0, 1, 2} : Set (Fin 4)) := by
  have hconn : diamondGraph.Connected := by
    have hreach : ∀ v : Fin 4, diamondGraph.Reachable 1 v := by
      intro v
      fin_cases v
      · exact Adj.reachable (by decide)
      · exact Reachable.refl _
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨1⟩⟩
  have hchord : diamondGraph.IsChordal := by
    rw [isChordal_iff_exists_isPerfectElimination]
    refine ⟨finCongr (Fintype.card_fin 4), fun i u v hu hv hne hadju hadjv ↦ ?_⟩
    rcases i with ⟨i, hi⟩; rcases u with ⟨u, hu'⟩; rcases v with ⟨v, hv'⟩
    simp only [finCongr_apply, Fin.cast_mk, diamondGraph, Fin.ext_iff, Fin.lt_def]
      at hu hv hne hadju hadjv ⊢
    omega
  have hne_top : diamondGraph ≠ ⊤ := by
    intro h
    have hadj : diamondGraph.Adj 0 3 := by rw [h]; decide
    exact (by decide : ¬ diamondGraph.Adj 0 3) hadj
  have htri : diamondGraph.IsClique ({0, 1, 2} : Set (Fin 4)) := by
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp [diamondGraph] at ha hb hab ⊢
  exact ⟨hconn, hchord, hne_top, htri⟩

/-- Explicit nice clique tree of `diamondGraph` rooted at `{1}` containing all four node types
(leaf, introduce, forget, join). -/
@[expose, nolint defsWithUnderscore]
def diamondNiceTree : NiceCliqueTree (Fin 4) :=
  .forget 2
    (.join
      (.forget 0 (.introduce 2 (.introduce 1 (.leaf 0))))
      (.forget 3 (.introduce 2 (.introduce 1 (.leaf 3)))))

/-- Joint non-vacuity witness for `IsNiceCliqueTreeRootedAt`, `SubtreeSpec`,
`IsNiceCliqueTreeDecomp`, `niceCliqueTreeOfPEO_spec`, `imdAlgorithmM_spec`,
`metricDimensionChordalM_spec`, and `decideMetricDimensionChordalM_spec` on the non-degenerate
chordal graph `diamondGraph`. -/
theorem witness_main_theorems_diamond :
    diamondNiceTree.IsNiceCliqueTreeRootedAt diamondGraph 1 ∧
      (metricDimensionChordalM diamondGraph).ret = diamondGraph.metricDim ∧
      (metricDimensionChordalM diamondGraph).time ≤
        40 * (Fintype.card (Fin 4) ^ 3 +
          Fintype.card (Fin 4) ^ 2 * mainFPTTreewidth diamondGraph.treewidth + 1) ∧
      ((decideMetricDimensionChordalM diamondGraph 2).ret = true ↔
        diamondGraph.metricDim ≤ 2) := by
  obtain ⟨hconn, hchord, _, _⟩ := diamondGraph_properties
  have htree : diamondNiceTree.IsNiceCliqueTreeRootedAt diamondGraph 1 := by
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · refine ⟨by decide, by decide, ⟨by decide, by decide, ?_, ?_⟩⟩
      · refine ⟨by decide, by decide, ⟨by decide, ?_, ⟨by decide, ?_, trivial⟩⟩⟩
        · intro u hu; fin_cases u <;> simp at hu <;> decide
        · intro u hu; fin_cases u <;> simp at hu; decide
      · refine ⟨by decide, by decide, ⟨by decide, ?_, ⟨by decide, ?_, trivial⟩⟩⟩
        · intro u hu; fin_cases u <;> simp at hu <;> decide
        · intro u hu; fin_cases u <;> simp at hu; decide
    · ext x; fin_cases x <;> decide
    · intro u v hadj
      fin_cases u <;> fin_cases v <;> simp [diamondGraph] at hadj
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
  obtain ⟨hret, _, htw⟩ := metricDimensionChordalM_spec hconn hchord
  obtain ⟨hdec, _, _⟩ := decideMetricDimensionChordalM_spec hconn hchord 2
  exact ⟨htree, hret, htw, hdec⟩

/-- Joint non-vacuity witness for the repaired DP compatibility predicates (`JoinCompat`,
`IntroCompat1`, `IntroCompat2`, `ForgetCompat`) on `diamondNiceTree` (all four node types
realized by valid finite-dimension EMD instances on `diamondGraph`). -/
theorem witness_dp_compat_diamond :
    let l := NiceCliqueTree.forget (0 : Fin 4) (.introduce 2 (.introduce 1 (.leaf 0)))
    let r := NiceCliqueTree.forget (3 : Fin 4) (.introduce 2 (.introduce 1 (.leaf 3)))
    let j := NiceCliqueTree.join l r
    let I₀ := rootEMDInstance (T := diamondNiceTree) (r := (1 : Fin 4))
    (∃ I₁ : EMDData j.bag, IsValidEMDInstance diamondGraph j I₁ ∧
        ForgetCompat (2 : Fin 4) j I₀ I₁ ∧
        emdDim diamondGraph j I₁ < ⊤) ∧
      (∀ I : EMDData j.bag, IsValidEMDInstance diamondGraph j I →
        emdDim diamondGraph j I < ⊤ →
        ∃ (I₁ : EMDData l.bag) (I₂ : EMDData r.bag),
          IsValidEMDInstance diamondGraph l I₁ ∧
          IsValidEMDInstance diamondGraph r I₂ ∧
          JoinCompat l r (rfl : l.bag = r.bag) I I₁ I₂) ∧
      (∀ (c : NiceCliqueTree (Fin 4)) (v : Fin 4),
        SubtreeSpec diamondGraph (NiceCliqueTree.introduce v c) →
        ∀ I : EMDData (NiceCliqueTree.introduce v c).bag,
          IsValidEMDInstance diamondGraph (NiceCliqueTree.introduce v c) I →
          emdDim diamondGraph (NiceCliqueTree.introduce v c) I < ⊤ →
          (∃ I₁ : EMDData c.bag, IsValidEMDInstance diamondGraph c I₁ ∧
            IntroCompat1 v c I I₁) ∨
          (∃ I₂ : EMDData c.bag, IsValidEMDInstance diamondGraph c I₂ ∧
            IntroCompat2 v c I I₂)) := by
  obtain ⟨hconn, _, _, _⟩ := diamondGraph_properties
  have htree := witness_main_theorems_diamond.1
  have hSpec_root : SubtreeSpec diamondGraph diamondNiceTree := htree.1.subtreeSpec
  have hSpec_j : SubtreeSpec diamondGraph
      (.join (.forget 0 (.introduce 2 (.introduce 1 (.leaf 0))))
        (.forget 3 (.introduce 2 (.introduce 1 (.leaf 3))))) :=
    hSpec_root.forget_child
  obtain ⟨hval₀, hemd₀⟩ := emdDim_root_eq_minResolvingContaining hconn htree
  refine ⟨?_, ?_, ?_⟩
  · have hfin :
        emdDim diamondGraph diamondNiceTree
          (rootEMDInstance (T := diamondNiceTree) (r := 1)) ≠ ⊤ := by
      rw [hemd₀]; exact ENat.natCast_ne_top _
    obtain ⟨S, hS_sol, _⟩ := exists_isEMDSolution_card_eq_emdDim hfin
    obtain ⟨I₁, hI₁_val, hI₁_compat, hI₁_sol⟩ :=
      exists_forgetCompat_of_isEMDSolution hconn hSpec_root hval₀ hS_sol
    exact ⟨I₁, hI₁_val, hI₁_compat,
      lt_of_le_of_lt (emdDim_le_of_isEMDSolution hI₁_sol) (ENat.natCast_lt_top _)⟩
  · intro I hI hI_lt
    obtain ⟨S, hS_sol, _⟩ := exists_isEMDSolution_card_eq_emdDim hI_lt.ne
    obtain ⟨I₁, I₂, hI₁, hI₂, hcomp, _, _⟩ :=
      exists_joinCompat_of_isEMDSolution hconn hSpec_j hI hS_sol
    exact ⟨I₁, I₂, hI₁, hI₂, hcomp⟩
  · intro c v hSpec_i I hI hI_lt
    obtain ⟨S, hS_sol, _⟩ := exists_isEMDSolution_card_eq_emdDim hI_lt.ne
    by_cases hvS : v ∈ S
    · obtain ⟨I₂, hI₂_val, hI₂_comp, _⟩ :=
        exists_introCompat2_of_isEMDSolution hconn hSpec_i hI hS_sol hvS
      exact Or.inr ⟨I₂, hI₂_val, hI₂_comp⟩
    · obtain ⟨I₁, hI₁_val, hI₁_comp, _⟩ :=
        exists_introCompat1_of_isEMDSolution hconn hSpec_i hI hS_sol hvS
      exact Or.inl ⟨I₁, hI₁_val, hI₁_comp⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_10646
