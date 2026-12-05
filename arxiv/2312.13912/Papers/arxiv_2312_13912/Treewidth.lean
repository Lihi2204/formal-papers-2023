module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.Defs
public import PaperLib.Combinatorics.GraphMinor.Treewidth
import Mathlib.Data.Set.Card

/-!
# Treewidth Bound for Induced TBSGs (Appendix D)

This module formalizes Appendix D (`\label{app:treewidth}`, `main.tex:872-886`) of
`arXiv:2312.13912`: for any polytopic RMDP `M` with `m = Fintype.card A` actions and underlying
graph treewidth `t`, the induced TBSG `G_M` (and `G^{disc}_M`) has treewidth at most
`(t + 1) * (m + 1) - 1`.

The proof lifts any tree decomposition `(T, X)` of `M.underlyingGraph` of width `t` to a tree
decomposition `(T, X')` of `(inducedTBSG M).underlyingGraph` on the same tree `T` with bags
`X' i = {Sum.inl v | v ∈ X i} ∪ {Sum.inr (v, a) | v ∈ X i, a : A}`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2312_13912

/-- Lifted bag map `B' = {inl v | v ∈ B} ∪ {inr (v, a) | v ∈ B, a : A}` from a tree
decomposition of `M.underlyingGraph` to `(inducedTBSG M).underlyingGraph`
(`arXiv:2312.13912`, Appendix D, line 877). -/
def liftedBag {S A I : Type*} (X : I → Set S) (i : I) : Set (InducedState S A) :=
  (Sum.inl '' X i) ∪ (Sum.inr '' (X i ×ˢ (Set.univ : Set A)))

private lemma mem_liftedBag_inl {S A I : Type*} (X : I → Set S) (i : I) (v : S) :
    (Sum.inl v : InducedState S A) ∈ liftedBag (A := A) X i ↔ v ∈ X i := by
  simp [liftedBag]

private lemma mem_liftedBag_inr {S A I : Type*} (X : I → Set S) (i : I) (v : S) (a : A) :
    (Sum.inr (v, a) : InducedState S A) ∈ liftedBag (A := A) X i ↔ v ∈ X i := by
  simp [liftedBag]

/-- Cardinality of each lifted bag is at most `(X i).ncard * (Fintype.card A + 1)`. -/
theorem ncard_liftedBag_le {S A I : Type*} [Fintype A] (X : I → Set S) (i : I) :
    (liftedBag (A := A) X i).ncard ≤ (X i).ncard * (Fintype.card A + 1) := by
  have h1 : (Sum.inl '' X i : Set (InducedState S A)).ncard = (X i).ncard :=
    Set.ncard_image_of_injective _ Sum.inl_injective
  have h2 : (Sum.inr '' (X i ×ˢ (Set.univ : Set A)) : Set (InducedState S A)).ncard =
      (X i).ncard * Fintype.card A := by
    rw [Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]
  calc
    (liftedBag (A := A) X i).ncard
      ≤ (Sum.inl '' X i : Set (InducedState S A)).ncard +
          (Sum.inr '' (X i ×ˢ (Set.univ : Set A)) : Set (InducedState S A)).ncard :=
        Set.ncard_union_le _ _
    _ = (X i).ncard + (X i).ncard * Fintype.card A := by rw [h1, h2]
    _ = (X i).ncard * (Fintype.card A + 1) := by ring

section InducedTreewidth

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

private lemma inducedTBSG_adj_cases (M : PolytopicRMDP S A) {x y : InducedState S A}
    (hadj : (inducedTBSG M).underlyingGraph.Adj x y) :
    (∃ (v : S) (a : A), (x = Sum.inl v ∧ y = Sum.inr (v, a)) ∨
        (x = Sum.inr (v, a) ∧ y = Sum.inl v)) ∨
    (∃ (v u : S) (a : A), (v = u ∨ M.underlyingGraph.Adj v u) ∧
      ((x = Sum.inr (v, a) ∧ y = Sum.inl u) ∨ (x = Sum.inl u ∧ y = Sum.inr (v, a)))) := by
  have hdir : ∀ {p q : InducedState S A},
      p ≠ q → (∃ act ∈ (inducedTBSG M).avail p, (inducedTBSG M).trans p act q ≠ 0) →
      (∃ (v : S) (a : A), p = Sum.inl v ∧ q = Sum.inr (v, a)) ∨
      (∃ (v u : S) (a : A), (v = u ∨ M.underlyingGraph.Adj v u) ∧
        p = Sum.inr (v, a) ∧ q = Sum.inl u) := by
    intro p q hpq ⟨act, hact, htr⟩
    cases p with
    | inl v =>
      rw [inducedTBSG_avail_inl, Finset.mem_map] at hact
      obtain ⟨a, _, ha⟩ := hact
      have hact' : act = Sum.inl a := ha.symm
      rw [hact', inducedTBSG_trans_inl] at htr
      have hq : q = Sum.inr (v, a) := by
        by_contra hne
        exact htr (PMF.pure_apply_of_ne _ _ hne)
      exact Or.inl ⟨v, a, rfl, hq⟩
    | inr va =>
      rw [inducedTBSG_avail_inr] at hact
      obtain ⟨⟨d, hd⟩, rfl⟩ := hact
      rw [inducedTBSG_trans_inr] at htr
      cases q with
      | inl u =>
        have hdu : d u ≠ 0 := by
          intro h0
          apply htr
          rw [PMF.map_apply, tsum_eq_single u]
          · simp [h0]
          · intro b hb; simp [hb.symm]
        refine Or.inr ⟨va.1, u, va.2, ?_, rfl, rfl⟩
        by_cases hvu : va.1 = u
        · exact Or.inl hvu
        · refine Or.inr ?_
          rw [PolytopicRMDP.underlyingGraph_adj_iff]
          exact ⟨hvu, Or.inl ⟨va.2, d, M.vertices_subset va.1 va.2 hd, hdu⟩⟩
      | inr ub =>
        exfalso
        apply htr
        simp [PMF.map_apply]
  rw [TBSG.underlyingGraph_adj_iff] at hadj
  rcases hadj with ⟨hne, h1 | h2⟩
  · rcases hdir hne h1 with ⟨v, a, hx, hy⟩ | ⟨v, u, a, hvu, hx, hy⟩
    · exact Or.inl ⟨v, a, Or.inl ⟨hx, hy⟩⟩
    · exact Or.inr ⟨v, u, a, hvu, Or.inl ⟨hx, hy⟩⟩
  · rcases hdir hne.symm h2 with ⟨v, a, hy, hx⟩ | ⟨v, u, a, hvu, hy, hx⟩
    · exact Or.inl ⟨v, a, Or.inr ⟨hx, hy⟩⟩
    · exact Or.inr ⟨v, u, a, hvu, Or.inr ⟨hx, hy⟩⟩

/-- Lifting a tree decomposition of `M.underlyingGraph` gives a valid tree decomposition of
`(inducedTBSG M).underlyingGraph` (`arXiv:2312.13912`, Appendix D). -/
theorem isTreeDecomposition_liftedBag {I : Type*} (M : PolytopicRMDP S A)
    {T : SimpleGraph I} {X : I → Set S}
    (hTD : M.underlyingGraph.IsTreeDecomposition T X) :
    (inducedTBSG M).underlyingGraph.IsTreeDecomposition T (liftedBag (A := A) X) := by
  rw [isTreeDecomposition_iff]
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | inl v =>
      obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
      exact ⟨i, (mem_liftedBag_inl X i v).mpr hi⟩
    | inr va =>
      obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex va.1
      exact ⟨i, (mem_liftedBag_inr X i va.1 va.2).mpr hi⟩
  · intro x y hadj
    rcases inducedTBSG_adj_cases M hadj with
      ⟨v, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨v, u, a, hvu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
      exact ⟨i, (mem_liftedBag_inl X i v).mpr hi, (mem_liftedBag_inr X i v a).mpr hi⟩
    · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
      exact ⟨i, (mem_liftedBag_inr X i v a).mpr hi, (mem_liftedBag_inl X i v).mpr hi⟩
    · rcases hvu with rfl | hvu
      · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
        exact ⟨i, (mem_liftedBag_inr X i v a).mpr hi, (mem_liftedBag_inl X i v).mpr hi⟩
      · obtain ⟨i, hv, hu⟩ := hTD.exists_bag_of_adj hvu
        exact ⟨i, (mem_liftedBag_inr X i v a).mpr hv, (mem_liftedBag_inl X i u).mpr hu⟩
    · rcases hvu with rfl | hvu
      · obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
        exact ⟨i, (mem_liftedBag_inl X i v).mpr hi, (mem_liftedBag_inr X i v a).mpr hi⟩
      · obtain ⟨i, hv, hu⟩ := hTD.exists_bag_of_adj hvu
        exact ⟨i, (mem_liftedBag_inl X i u).mpr hu, (mem_liftedBag_inr X i v a).mpr hv⟩
  · intro x
    cases x with
    | inl v =>
      have hfib : {i : I | (Sum.inl v : InducedState S A) ∈ liftedBag (A := A) X i} =
          {i : I | v ∈ X i} := by
        ext i; exact mem_liftedBag_inl X i v
      rw [hfib]
      exact hTD.preconnected_fiber v
    | inr va =>
      have hfib : {i : I | (Sum.inr va : InducedState S A) ∈ liftedBag (A := A) X i} =
          {i : I | va.1 ∈ X i} := by
        ext i; exact mem_liftedBag_inr X i va.1 va.2
      rw [hfib]
      exact hTD.preconnected_fiber va.1

/-- **Appendix D Treewidth Theorem** (`arXiv:2312.13912`, Appendix D,
lines 874–886): if `M` is a polytopic RMDP with `m = Fintype.card A` actions and underlying
graph treewidth `t`, then the induced TBSG `G_M` has treewidth at most
`(t + 1) * (m + 1) - 1`. -/
theorem treewidth_inducedTBSG_le (M : PolytopicRMDP S A) :
    (inducedTBSG M).underlyingGraph.treewidth ≤
      (M.underlyingGraph.treewidth + 1) * (Fintype.card A + 1) - 1 := by
  set t := M.underlyingGraph.treewidth
  set m := Fintype.card A
  have hpos : 1 ≤ (t + 1) * (m + 1) :=
    Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos m)
  rw [treewidth_le_iff, hasTreewidthLe_iff]
  obtain ⟨n, T, X, hTD, hwidth⟩ :=
    hasTreewidthLe_iff.mp (hasTreewidthLe_treewidth M.underlyingGraph)
  refine ⟨n, T, liftedBag (A := A) X, isTreeDecomposition_liftedBag M hTD, fun i ↦ ?_⟩
  refine ⟨Set.toFinite _, ?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact (ncard_liftedBag_le (A := A) X i).trans (Nat.mul_le_mul_right (m + 1) (hwidth i).2)

/-- Same treewidth bound for the discounted-sum induced TBSG `G^{disc}_M`. -/
theorem treewidth_inducedDiscTBSG_le (M : PolytopicRMDP S A) :
    (inducedDiscTBSG M).underlyingGraph.treewidth ≤
      (M.underlyingGraph.treewidth + 1) * (Fintype.card A + 1) - 1 := by
  have hgr : (inducedDiscTBSG M).underlyingGraph = (inducedTBSG M).underlyingGraph := by
    ext x y
    simp only [TBSG.underlyingGraph_adj_iff, inducedDiscTBSG_avail, inducedDiscTBSG_trans]
  rw [hgr]
  exact treewidth_inducedTBSG_le M

end InducedTreewidth


section BalancedSeparator

/-- Splits a duplicate-free list of indices with weights each `≤ W / 2` and total `≤ W` into
two disjoint sublists covering all elements, each of total weight `≤ 2 * W / 3`. -/
private theorem splitBalancedList {ι : Type*} (l : List ι) (hl : l.Nodup)
    (wt : ι → ℕ) (W : ℕ)
    (htot : (l.map wt).sum ≤ W) (heach : ∀ x ∈ l, 2 * wt x ≤ W) :
    ∃ (I₁ I₂ : List ι),
      (∀ x ∈ I₁, x ∈ l) ∧ (∀ x ∈ I₂, x ∈ l) ∧
      (∀ x ∈ l, x ∈ I₁ ∨ x ∈ I₂) ∧ (∀ x ∈ I₁, x ∉ I₂) ∧
      3 * (I₁.map wt).sum ≤ 2 * W ∧ 3 * (I₂.map wt).sum ≤ 2 * W := by
  classical
  by_cases hsmall : 3 * (l.map wt).sum ≤ 2 * W
  · exact ⟨l, [], fun _ h ↦ h, by simp, fun _ h ↦ Or.inl h, by simp, hsmall, by simp⟩
  · have hex : ∃ k : ℕ, k ≤ l.length ∧ W ≤ 3 * ((l.take k).map wt).sum :=
      ⟨l.length, le_rfl, by rw [List.take_length]; omega⟩
    let k := Nat.find hex
    have hk_spec : k ≤ l.length ∧ W ≤ 3 * ((l.take k).map wt).sum := Nat.find_spec hex
    have hWpos : 0 < W := by omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h1 := hk_spec.2
      simp [hk0] at h1
      omega
    have hk_min : 3 * ((l.take (k - 1)).map wt).sum < W := by
      have hlt : k - 1 < k := by omega
      have hnot := Nat.find_min hex hlt
      push Not at hnot
      exact hnot (by omega)
    have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
    have hsum_split : ((l.take k).map wt).sum + ((l.drop k).map wt).sum = (l.map wt).sum := by
      rw [← List.sum_append, ← List.map_append, hsplit]
    have hdisj_td : ∀ x ∈ l.take k, x ∉ l.drop k := by
      have hnd : (l.take k ++ l.drop k).Nodup := hsplit.symm ▸ hl
      exact fun x hx1 hx2 ↦ (List.nodup_append.mp hnd).2.2 x hx1 x hx2 rfl
    by_cases hgood : 3 * ((l.take k).map wt).sum ≤ 2 * W
    · refine ⟨l.take k, l.drop k, fun _ h ↦ List.mem_of_mem_take h,
        fun _ h ↦ List.mem_of_mem_drop h, fun x hx ↦ ?_, hdisj_td, hgood, by omega⟩
      rw [← hsplit, List.mem_append] at hx; exact hx
    · let m := k - 1
      have hm_lt : m < l.length := by omega
      have hk_eq : k = m + 1 := by omega
      have htake_succ : l.take k = l.take m ++ [l[m]] := by
        rw [hk_eq, List.take_succ_eq_append_getElem hm_lt]
      have hsum_k : ((l.take k).map wt).sum = ((l.take m).map wt).sum + wt l[m] := by
        rw [htake_succ, List.map_append, List.sum_append]; simp
      have hlm_mem : l[m] ∈ l := List.getElem_mem hm_lt
      have hlm_le : 2 * wt l[m] ≤ W := heach l[m] hlm_mem
      have hdecomp : l = l.take m ++ (l[m] :: l.drop (m + 1)) := by
        have h1 := (List.take_append_drop (m + 1) l).symm
        rw [List.take_succ_eq_append_getElem hm_lt, List.append_assoc] at h1
        simpa only [List.singleton_append] using h1
      have hnd_dec : (l.take m ++ (l[m] :: l.drop (m + 1))).Nodup := hdecomp ▸ hl
      have hnot_take : l[m] ∉ l.take m := by
        intro hmem
        exact (List.nodup_append.mp hnd_dec).2.2 l[m] hmem l[m] (List.mem_cons.mpr (Or.inl rfl)) rfl
      have hnot_drop : l[m] ∉ l.drop (m + 1) :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd_dec).2.1).1
      have hsum_rest : (((l.take m ++ l.drop (m + 1)).map wt).sum) + wt l[m] = (l.map wt).sum := by
        conv_rhs => rw [hdecomp]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      refine ⟨[l[m]], l.take m ++ l.drop (m + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ hlm_mem
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      · intro x hx
        rw [hdecomp, List.mem_append, List.mem_cons] at hx
        rcases hx with h1 | rfl | h2
        · exact Or.inr (List.mem_append.mpr (Or.inl h1))
        · exact Or.inl (List.mem_singleton_self _)
        · exact Or.inr (List.mem_append.mpr (Or.inr h2))
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        rw [List.mem_append]; push Not; exact ⟨hnot_take, hnot_drop⟩
      · simp only [List.map_singleton, List.sum_singleton]; omega
      · have hm_lt_w : 3 * ((l.take m).map wt).sum < W := hk_min
        omega

/-- **Balanced Separator Theorem for Bounded-Treewidth Graphs**: if a finite graph `G` has
treewidth at most `k`, then every vertex subset `U` admits a separator `B` of cardinality
`≤ k + 1` partitioning `U \ B` into disjoint subsets `U₁, U₂` of size `≤ (2 / 3) * |U|` with no
`G`-edges between `U₁` and `U₂`. -/
theorem exists_balanced_separator {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) {k : ℕ} (hTW : G.HasTreewidthLe k) :
    ∃ (B U₁ U₂ : Finset V),
      B.card ≤ k + 1 ∧
      Disjoint B U₁ ∧ Disjoint B U₂ ∧ Disjoint U₁ U₂ ∧
      U₁ ∪ U₂ = U \ B ∧
      3 * U₁.card ≤ 2 * U.card ∧
      3 * U₂.card ≤ 2 * U.card ∧
      ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v := by
  classical
  by_cases hU : U = ∅
  · subst hU
    exact ⟨∅, ∅, ∅, by simp, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _,
      by simp, by simp, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
  obtain ⟨m, T, X, hTD, hbags⟩ := hasTreewidthLe_iff.mp hTW
  have hT : T.IsTree := hTD.isTree
  obtain ⟨t₀, _⟩ := hTD.exists_mem_of_vertex u₀
  have _ : Nonempty (Fin m) := ⟨t₀⟩
  -- Unique tree paths and tree distance
  let p : ∀ i j : Fin m, T.Walk i j := fun i j ↦ (hT.existsUnique_path i j).choose
  have hp_path : ∀ i j, (p i j).IsPath := fun i j ↦ (hT.existsUnique_path i j).choose_spec.1
  have hp_uniq : ∀ {i j} {w : T.Walk i j}, w.IsPath → w = p i j :=
    fun {i j} {w} hw ↦ (hT.existsUnique_path i j).choose_spec.2 w hw
  let distT : Fin m → Fin m → ℕ := fun i j ↦ (p i j).length
  -- Half-tree `side c j` on the `j`-side of edge `{c, j}`
  let side : Fin m → Fin m → Finset (Fin m) :=
    fun c j ↦ Finset.univ.filter fun t ↦ c ∉ (p j t).support
  have hstep_in : ∀ {c j t : Fin m} (hadj : T.Adj c j), t ∈ side c j →
      p c t = Walk.cons hadj (p j t) := by
    intro c j t hadj ht
    have hc_not : c ∉ (p j t).support := (Finset.mem_filter.mp ht).2
    have hq_path : (Walk.cons hadj (p j t)).IsPath :=
      Walk.IsPath.cons (hp_path j t) hc_not
    exact (hp_uniq hq_path).symm
  have hdist_in : ∀ {c j t : Fin m}, T.Adj c j → t ∈ side c j → distT c t = distT j t + 1 := by
    intro c j t hadj ht
    simp only [distT, hstep_in hadj ht, Walk.length_cons]
  have hdist_out : ∀ {c j t : Fin m}, T.Adj c j → t ∉ side c j → distT j t = distT c t + 1 := by
    intro c j t hadj ht
    have hc_in : c ∈ (p j t).support := by
      simpa only [side, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using ht
    have hw1_path : ((p j t).takeUntil c hc_in).IsPath := (hp_path j t).takeUntil hc_in
    have hw2_path : ((p j t).dropUntil c hc_in).IsPath := (hp_path j t).dropUntil hc_in
    have hedge_path : (Walk.cons hadj.symm Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne.symm])
    have hw1_eq : (p j t).takeUntil c hc_in = Walk.cons hadj.symm Walk.nil := by
      rw [hp_uniq hw1_path, hp_uniq hedge_path]
    have hw2_eq : (p j t).dropUntil c hc_in = p c t := hp_uniq hw2_path
    have hlen : (p j t).length =
        ((p j t).takeUntil c hc_in).length + ((p j t).dropUntil c hc_in).length := by
      rw [← Walk.length_append, Walk.take_spec]
    rw [hw1_eq, hw2_eq] at hlen
    simp only [Walk.length_cons, Walk.length_nil] at hlen
    dsimp only [distT]; omega
  -- Representative bag index for each `v : V`, and node weights `wt t`
  let rep : V → Fin m := fun v ↦ (hTD.exists_mem_of_vertex v).choose
  have hrep_mem : ∀ v : V, v ∈ X (rep v) := fun v ↦ (hTD.exists_mem_of_vertex v).choose_spec
  let wt : Fin m → ℕ := fun t ↦ (U.filter fun v ↦ rep v = t).card
  have hwt_sum : ∑ t : Fin m, wt t = U.card := by
    simpa [wt] using (Finset.card_eq_sum_card_fiberwise
      (f := rep) (s := U) (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)).symm
  -- Weighted tree centroid `c` minimizing `Φ i = ∑ t, wt t * distT i t`
  let Φ : Fin m → ℕ := fun i ↦ ∑ t : Fin m, wt t * distT i t
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  have hside_half : ∀ {j : Fin m}, T.Adj c j → 2 * (∑ t ∈ side c j, wt t) ≤ U.card := by
    intro j hadj
    have hle : Φ c ≤ Φ j := hc_min j (Finset.mem_univ j)
    have hdiff : Φ j + (∑ t ∈ side c j, wt t) =
        Φ c + (∑ t ∈ Finset.univ \ side c j, wt t) := by
      have hsplit : ∀ f : Fin m → ℕ,
          ∑ t : Fin m, f t = (∑ t ∈ side c j, f t) + (∑ t ∈ Finset.univ \ side c j, f t) :=
        fun f ↦ (Finset.sum_sdiff (Finset.subset_univ (side c j))).symm.trans (add_comm _ _)
      dsimp only [Φ]
      rw [hsplit (fun t ↦ wt t * distT j t), hsplit (fun t ↦ wt t * distT c t)]
      have h1 : (∑ t ∈ side c j, wt t * distT j t) + (∑ t ∈ side c j, wt t) =
          ∑ t ∈ side c j, wt t * distT c t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hdist_in hadj ht, mul_add, mul_one]
      have h2 : ∑ t ∈ Finset.univ \ side c j, wt t * distT j t =
          (∑ t ∈ Finset.univ \ side c j, wt t * distT c t) +
            ∑ t ∈ Finset.univ \ side c j, wt t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hdist_out hadj (Finset.mem_sdiff.mp ht).2, mul_add, mul_one]
      omega
    have htot : (∑ t ∈ side c j, wt t) + (∑ t ∈ Finset.univ \ side c j, wt t) = U.card := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (side c j)), hwt_sum]
    omega
  -- Partition `Fin m \ {c}` by `side c j` over neighbors `j` of `c`
  have hside_disj : ∀ {j₁ j₂ t : Fin m}, T.Adj c j₁ → T.Adj c j₂ →
      t ∈ side c j₁ → t ∈ side c j₂ → j₁ = j₂ := by
    intro j₁ j₂ t h1 h2 ht1 ht2
    have heq := (hstep_in h1 ht1).symm.trans (hstep_in h2 ht2)
    exact Walk.cons.inj heq |>.1
  have hside_cover : ∀ {t : Fin m}, t ≠ c → ∃ j : Fin m, T.Adj c j ∧ t ∈ side c j := by
    intro t hne
    cases hpc : p c t with
    | nil => exact absurd rfl hne
    | @cons _ j _ hadj q =>
      have hpath : (Walk.cons hadj q).IsPath := hpc ▸ hp_path c t
      have hq_path : q.IsPath := hpath.of_cons
      have hc_not : c ∉ q.support := (List.nodup_cons.mp hpath.support_nodup).1
      have hq_eq : q = p j t := hp_uniq hq_path
      exact ⟨j, hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq ▸ hc_not⟩⟩
  have hpath_through_c : ∀ {j₁ j₂ t₁ t₂ : Fin m}, T.Adj c j₁ → T.Adj c j₂ → j₁ ≠ j₂ →
      t₁ ∈ side c j₁ → t₂ ∈ side c j₂ → c ∈ (p t₁ t₂).support := by
    intro j₁ j₂ t₁ t₂ h1 h2 hne ht1 ht2
    have hsub_side : ∀ {j t z : Fin m}, T.Adj c j → t ∈ side c j → z ∈ (p j t).support →
        z ∈ side c j := by
      intro j t z hadj ht hz
      have hpre := (hp_path j t).takeUntil (u := z) hz
      have hpre_eq : (p j t).takeUntil z hz = p j z := hp_uniq hpre
      have hc_not : c ∉ (p j t).support := (Finset.mem_filter.mp ht).2
      have hcz : c ∉ (p j z).support := fun hc ↦
        hc_not (Walk.support_takeUntil_subset_support (p j t) hz (hpre_eq ▸ hc))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩
    let w : T.Walk t₁ t₂ := (p c t₁).reverse.append (p c t₂)
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def]
      have h1_eq := hstep_in h1 ht1
      have h2_eq := hstep_in h2 ht2
      have hsupp : w.support = (p j₁ t₁).support.reverse ++ (c :: (p j₂ t₂).support) := by
        dsimp only [w]
        rw [Walk.support_append, h1_eq, h2_eq, Walk.support_reverse, Walk.support_cons,
          Walk.support_cons, List.reverse_cons, List.tail_cons]
        simp [List.append_assoc]
      rw [hsupp, List.nodup_append]
      refine ⟨(List.nodup_reverse.mpr (hp_path j₁ t₁).support_nodup),
        List.nodup_cons.mpr ⟨(Finset.mem_filter.mp ht2).2, (hp_path j₂ t₂).support_nodup⟩, ?_⟩
      intro z₁ hz1 z₂ hz2 heq
      subst heq
      rw [List.mem_reverse] at hz1
      rcases List.mem_cons.mp hz2 with rfl | hz2'
      · exact (Finset.mem_filter.mp ht1).2 hz1
      · exact hne (hside_disj h1 h2 (hsub_side h1 ht1 hz1) (hsub_side h2 ht2 hz2'))
    have hEq : w = p t₁ t₂ := hp_uniq hw_path
    rw [← hEq]
    have h1_eq := hstep_in h1 ht1
    have h2_eq := hstep_in h2 ht2
    have hsupp : w.support = (p j₁ t₁).support.reverse ++ (c :: (p j₂ t₂).support) := by
      dsimp only [w]
      rw [Walk.support_append, h1_eq, h2_eq, Walk.support_reverse, Walk.support_cons,
        Walk.support_cons, List.reverse_cons, List.tail_cons]
      simp [List.append_assoc]
    rw [hsupp]
    exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  -- Separator bag `B = (X c).toFinset`
  let B : Finset V := (hbags c).1.toFinset
  have hB_card : B.card ≤ k + 1 := by
    have hnc := (hbags c).2
    rw [← Set.ncard_coe_finset B]
    simpa [B, Set.Finite.coe_toFinset] using hnc
  -- Neighbor pieces `comp j = (U \ B).filter (fun v ↦ rep v ∈ side c j)`
  let comp : Fin m → Finset V := fun j ↦ (U \ B).filter fun v ↦ rep v ∈ side c j
  let nbrsFin : Finset (Fin m) := Finset.univ.filter fun j ↦ T.Adj c j
  have hcomp_disj : ∀ {j₁ j₂ : Fin m}, j₁ ∈ nbrsFin → j₂ ∈ nbrsFin → j₁ ≠ j₂ →
      Disjoint (comp j₁) (comp j₂) := by
    intro j₁ j₂ hj1 hj2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne (hside_disj (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2)
  have hcomp_no_adj : ∀ {j₁ j₂ : Fin m}, j₁ ∈ nbrsFin → j₂ ∈ nbrsFin → j₁ ≠ j₂ →
      ∀ u ∈ comp j₁, ∀ v ∈ comp j₂, ¬ G.Adj u v := by
    intro j₁ j₂ hj1 hj2 hne u hu v hv hadj
    obtain ⟨t, hut, hvt⟩ := hTD.exists_bag_of_adj hadj
    have hu_not_B : u ∉ X c := by
      have := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
      simpa [B] using this
    have ht_ne : t ≠ c := fun htc ↦ hu_not_B (htc ▸ hut)
    obtain ⟨j, hj_adj, ht_side⟩ := hside_cover ht_ne
    by_cases hj1_eq : j = j₁
    · subst hj1_eq
      have hc_on : c ∈ (p (rep v) t).support :=
        hpath_through_c (Finset.mem_filter.mp hj2).2 hj_adj hne.symm
          (Finset.mem_filter.mp hv).2 ht_side
      have hv_c : v ∈ X c :=
        (IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp
          (hTD.preconnected_fiber v) (hrep_mem v) hvt (hp_path (rep v) t) hc_on
      have hv_not : v ∉ X c := by
        have := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        simpa [B] using this
      exact hv_not hv_c
    · have hc_on : c ∈ (p (rep u) t).support :=
        hpath_through_c (Finset.mem_filter.mp hj1).2 hj_adj (Ne.symm hj1_eq)
          (Finset.mem_filter.mp hu).2 ht_side
      have hu_c : u ∈ X c :=
        (IsTree.preconnected_induce_iff_forall_isPath_subset hT).mp
          (hTD.preconnected_fiber u) (hrep_mem u) hut (hp_path (rep u) t) hc_on
      exact hu_not_B hu_c
  have hcomp_card : ∀ j ∈ nbrsFin, 2 * (comp j).card ≤ U.card := by
    intro j hj
    have hsub : (comp j).card ≤ ∑ t ∈ side c j, wt t := by
      have h1 : (comp j).card ≤ (U.filter fun v ↦ rep v ∈ side c j).card :=
        Finset.card_le_card fun v hv ↦ by
          simp only [comp, Finset.mem_filter, Finset.mem_sdiff] at hv ⊢
          exact ⟨hv.1.1, hv.2⟩
      have h2 : (U.filter fun v ↦ rep v ∈ side c j).card = ∑ t ∈ side c j, wt t := by
        rw [Finset.card_eq_sum_card_fiberwise (f := rep) (t := side c j)
          (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hv).2)]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ ht⟩, h3⟩⟩
      omega
    have := hside_half (Finset.mem_filter.mp hj).2
    omega
  have hcomp_biUnion : nbrsFin.biUnion comp = U \ B := by
    ext v
    simp only [Finset.mem_biUnion, comp, nbrsFin, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hv, _⟩; exact hv
    · intro hv
      have hv_not : v ∉ X c := by
        have := (Finset.mem_sdiff.mp hv).2; simpa [B] using this
      have hne : rep v ≠ c := fun hrc ↦ hv_not (hrc ▸ hrep_mem v)
      obtain ⟨j, hj_adj, hj_side⟩ := hside_cover hne
      exact ⟨j, hj_adj, hv, hj_side⟩
  -- Split `nbrsFin.toList` into two balanced disjoint sublists
  let nbrsList : List (Fin m) := nbrsFin.toList
  have hnd_nbrs : nbrsList.Nodup := Finset.nodup_toList nbrsFin
  have hsum_nbrs : (nbrsList.map fun j ↦ (comp j).card).sum ≤ U.card := by
    have h1 : (nbrsList.map fun j ↦ (comp j).card).sum = ∑ j ∈ nbrsFin, (comp j).card := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [h1, ← Finset.card_biUnion (fun j₁ hj1 j₂ hj2 hne ↦ hcomp_disj hj1 hj2 hne),
      hcomp_biUnion]
    exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨I₁, I₂, hI1_sub, hI2_sub, hI_cov, hI_disj, hI1_w, hI2_w⟩ :=
    splitBalancedList nbrsList hnd_nbrs (fun j ↦ (comp j).card) U.card hsum_nbrs fun j hj ↦
      hcomp_card j ((Finset.mem_toList).mp hj)
  let U₁ : Finset V := I₁.toFinset.biUnion comp
  let U₂ : Finset V := I₂.toFinset.biUnion comp
  have hU1_sub : U₁ ⊆ U \ B := by
    intro v hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hvj).1
  have hU2_sub : U₂ ⊆ U \ B := by
    intro v hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hvj).1
  have hU1_card : U₁.card ≤ (I₁.map fun j ↦ (comp j).card).sum := by
    calc U₁.card ≤ ∑ j ∈ I₁.toFinset, (comp j).card := Finset.card_biUnion_le
      _ ≤ (I₁.map fun j ↦ (comp j).card).sum := by
          clear hU1_sub hU2_sub hI1_w hI2_w hI_cov hI_disj hI1_sub hI2_sub
          induction I₁ with
          | nil => simp
          | cons a as ih =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases ha : a ∈ as.toFinset
            · rw [Finset.insert_eq_of_mem ha]; omega
            · rw [Finset.sum_insert ha]; omega
  have hU2_card : U₂.card ≤ (I₂.map fun j ↦ (comp j).card).sum := by
    calc U₂.card ≤ ∑ j ∈ I₂.toFinset, (comp j).card := Finset.card_biUnion_le
      _ ≤ (I₂.map fun j ↦ (comp j).card).sum := by
          clear hU1_sub hU2_sub hI1_w hI2_w hI_cov hI_disj hI1_sub hI2_sub hU1_card
          induction I₂ with
          | nil => simp
          | cons a as ih =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases ha : a ∈ as.toFinset
            · rw [Finset.insert_eq_of_mem ha]; omega
            · rw [Finset.sum_insert ha]; omega
  refine ⟨B, U₁, U₂, hB_card, ?_, ?_, ?_, ?_, by omega, by omega, ?_⟩
  · exact Finset.disjoint_sdiff.mono_right hU1_sub
  · exact Finset.disjoint_sdiff.mono_right hU2_sub
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨j₁, hj1, hvj1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨j₂, hj2, hvj2⟩ := Finset.mem_biUnion.mp hv2
    have hne : j₁ ≠ j₂ := fun heq ↦ hI_disj j₁ (List.mem_toFinset.mp hj1)
      (heq ▸ List.mem_toFinset.mp hj2)
    exact Finset.disjoint_left.mp
      (hcomp_disj (Finset.mem_toList.mp (hI1_sub j₁ (List.mem_toFinset.mp hj1)))
        (Finset.mem_toList.mp (hI2_sub j₂ (List.mem_toFinset.mp hj2))) hne) hvj1 hvj2
  · ext v
    simp only [Finset.mem_union]
    constructor
    · rintro (h1 | h2)
      · exact hU1_sub h1
      · exact hU2_sub h2
    · intro hv
      rw [← hcomp_biUnion, Finset.mem_biUnion] at hv
      obtain ⟨j, hj, hvj⟩ := hv
      rcases hI_cov j (Finset.mem_toList.mpr hj) with h1 | h2
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr h1, hvj⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr h2, hvj⟩)
  · intro u hu v hv
    obtain ⟨j₁, hj1, huj1⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j₂, hj2, hvj2⟩ := Finset.mem_biUnion.mp hv
    have hne : j₁ ≠ j₂ := fun heq ↦ hI_disj j₁ (List.mem_toFinset.mp hj1)
      (heq ▸ List.mem_toFinset.mp hj2)
    exact hcomp_no_adj
      (Finset.mem_toList.mp (hI1_sub j₁ (List.mem_toFinset.mp hj1)))
      (Finset.mem_toList.mp (hI2_sub j₂ (List.mem_toFinset.mp hj2))) hne u huj1 v hvj2

end BalancedSeparator

end Papers.arxiv_2312_13912
