module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.CompletionBounds
public import Papers.arxiv_2312_02962.ReconstructionTrie
public import Papers.arxiv_2312_02962.SupportSuppression

/-!
# Worst-Case Bounds for Minimum Perfect Transfer Reconstruction (Section 4.2)

Formalizes the worst-case upper and lower bounds on the number of transfer edges required to
reconstruct a perfect transfer network on `k` characters from Section 4.2 of Alitzel López Sánchez
and Manuel Lafond, *Predicting Horizontal Gene Transfers with Perfect Transfer Networks*
(`arXiv:2312.02962v1`):

- `Papers.arxiv_2312_02962.ptn_reconstruction_upper_bound_powerset`,
  `Papers.arxiv_2312_02962.ptn_reconstruction_upper_bound`,
  `Papers.arxiv_2312_02962.ptn_reconstruction_upper_bound_paper_formula`: Lemma 11
  (`\label{fig:lemma16}`, `lemma16.pdf`): on `k` characters, any non-empty taxon family `𝒮 ⊆ 2^𝒞`
  whose union covers `𝒞` is explained by a time-consistent PTN whose leaf labels biject onto `𝒮`
  using at most `2^k - k - 1` (and hence at most `2^k - (k - 1)`) transfer edges.
- `Papers.arxiv_2312_02962.ptn_reconstruction_lower_bound`,
  `Papers.arxiv_2312_02962.ptn_reconstruction_lower_bound_div`,
  `Papers.arxiv_2312_02962.ptnTaxa_reconstruction_lower_bound`: Lemma 12
  (`\label{fig:markednodes}`, `markednodes.pdf`): for `k ≥ 1`, any finite PTN `G` (on any vertex
  type `W`, with zero external base-tree hypotheses) whose leaves are in bijection with `2^𝒞`
  requires at least `2^k / (3k) - 1` transfer edges (`2^k ≤ 3 * k * (|E_T| + 1)`).

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section 4.2):
  - Lemma 11: `ptn_reconstruction_upper_bound_powerset`,
    `ptn_reconstruction_upper_bound`, `ptn_reconstruction_upper_bound_paper_formula`.
  - Lemma 12: `ptn_reconstruction_lower_bound`,
    `ptn_reconstruction_lower_bound_div`, `ptnTaxa_reconstruction_lower_bound`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section ReconstructionUpperBound

/-- Vertex type of the complete binary tree of depth `k`: level `i ∈ {0, …, k}` paired with a
bitvector `f : Fin k → Bool` whose coordinates at depth `≥ i` are `false`. -/
abbrev CompleteBinaryVertex (k : ℕ) : Type :=
  { p : Fin (k + 1) × (Fin k → Bool) // ∀ j : Fin k, p.1.1 ≤ j.1 → p.2 j = false }

private def cbtRoot (k : ℕ) : CompleteBinaryVertex k :=
  ⟨(⟨0, Nat.zero_lt_succ k⟩, fun _ ↦ false), fun _ _ ↦ rfl⟩

private def cbtChild (k : ℕ) (u : CompleteBinaryVertex k) (hu : u.1.1.1 < k) (b : Bool) :
    CompleteBinaryVertex k :=
  ⟨(⟨u.1.1.1 + 1, Nat.succ_lt_succ hu⟩, Function.update u.1.2 ⟨u.1.1.1, hu⟩ b), by
    intro j hj
    dsimp only at hj
    have hne : j ≠ ⟨u.1.1.1, hu⟩ := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    dsimp only
    rw [Function.update_of_ne hne]
    exact u.2 j (by omega)⟩

private def cbtParent (k : ℕ) (u : CompleteBinaryVertex k) : CompleteBinaryVertex k :=
  if h : 0 < u.1.1.1 then
    have hu2 : u.1.1.1 < k + 1 := u.1.1.2
    ⟨(⟨u.1.1.1 - 1, by omega⟩, Function.update u.1.2 ⟨u.1.1.1 - 1, by omega⟩ false), by
      intro j hj
      dsimp only at hj ⊢
      by_cases hjeq : j = ⟨u.1.1.1 - 1, by omega⟩
      · rw [hjeq, Function.update_self]
      · rw [Function.update_of_ne hjeq]
        have hj_ne_val : j.1 ≠ u.1.1.1 - 1 := fun hval ↦ hjeq (Fin.ext hval)
        exact u.2 j (by omega)⟩
  else
    cbtRoot k

/-- Directed complete binary tree of depth `k`: `(i, f)` has arcs to its two children at depth
`i + 1`. -/
def cbtTree (k : ℕ) : Digraph (CompleteBinaryVertex k) where
  Adj u v :=
    ∃ (hu : u.1.1.1 < k) (b : Bool),
      v.1 = (⟨u.1.1.1 + 1, Nat.succ_lt_succ hu⟩, Function.update u.1.2 ⟨u.1.1.1, hu⟩ b)

private instance instDecidableRelCbtTree (k : ℕ) : DecidableRel (cbtTree k).Adj := fun u v ↦ by
  dsimp only [cbtTree]
  infer_instance

private lemma cbtTree_adj_iff_child {k : ℕ} (u v : CompleteBinaryVertex k) :
    (cbtTree k).Adj u v ↔ ∃ (hu : u.1.1.1 < k) (b : Bool), v = cbtChild k u hu b := by
  dsimp only [cbtTree, cbtChild]
  constructor
  · rintro ⟨hu, b, hv⟩; exact ⟨hu, b, Subtype.ext hv⟩
  · rintro ⟨hu, b, rfl⟩; exact ⟨hu, b, rfl⟩

private lemma cbtChild_ne {k : ℕ} (u : CompleteBinaryVertex k) (hu : u.1.1.1 < k) :
    cbtChild k u hu false ≠ cbtChild k u hu true := by
  intro heq
  have h1 := congrArg (fun x : CompleteBinaryVertex k ↦ x.1.2 ⟨u.1.1.1, hu⟩) heq
  simp [cbtChild] at h1

private lemma cbtTree_adj_iff_parent {k : ℕ} (u v : CompleteBinaryVertex k) :
    (cbtTree k).Adj u v ↔ 0 < v.1.1.1 ∧ u = cbtParent k v := by
  rw [cbtTree_adj_iff_child]
  constructor
  · rintro ⟨hu, b, rfl⟩
    refine ⟨by simp [cbtChild], ?_⟩
    apply Subtype.ext
    ext1
    · simp [cbtParent, cbtChild]
    · funext j
      simp only [cbtParent, cbtChild, Nat.add_pos_right, Nat.zero_lt_one, ↓reduceDIte,
        Nat.add_sub_cancel]
      by_cases hjeq : j = ⟨u.1.1.1, hu⟩
      · rw [hjeq, Function.update_self, u.2 ⟨u.1.1.1, hu⟩ le_rfl]
      · simp [hjeq]
  · rintro ⟨hv, rfl⟩
    have hv2 : v.1.1.1 < k + 1 := v.1.1.2
    have hu : (cbtParent k v).1.1.1 < k := by
      simp only [cbtParent, hv, ↓reduceDIte]
      omega
    refine ⟨hu, v.1.2 ⟨v.1.1.1 - 1, by omega⟩, ?_⟩
    apply Subtype.ext
    ext1
    · simp only [cbtChild, cbtParent, hv, ↓reduceDIte]
      ext
      dsimp only
      omega
    · funext j
      simp only [cbtChild, cbtParent, hv, ↓reduceDIte]
      by_cases hjeq : j = ⟨v.1.1.1 - 1, by omega⟩
      · rw [hjeq]; simp
      · simp [hjeq]

private lemma cbtTree_isAcyclic (k : ℕ) : (cbtTree k).IsAcyclic := by
  intro v hv
  have hlt : ∀ a b : CompleteBinaryVertex k, TransGen (cbtTree k).Adj a b →
      a.1.1.1 < b.1.1.1 := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨_, _, rfl⟩ := (cbtTree_adj_iff_child _ _).mp h
      simp [cbtChild]
    | @tail _ c _ hbc ih =>
      obtain ⟨_, _, rfl⟩ := (cbtTree_adj_iff_child _ _).mp hbc
      simp only [cbtChild]
      omega
  exact lt_irrefl _ (hlt v v hv)

private lemma walk_exists_last_adj {V : Type*} {G : SimpleGraph V} {x z : V}
    (p : G.Walk x z) (hne : p.length ≠ 0) :
    ∃ y ∈ p.support, G.Adj y z ∧ s(y, z) ∈ p.edges := by
  induction p with
  | nil => simp at hne
  | @cons u w v huw q ih =>
    cases hq : q with
    | nil =>
      exact ⟨u, SimpleGraph.Walk.start_mem_support _, huw,
        SimpleGraph.Walk.edges_cons _ _ ▸ List.mem_cons_self ..⟩
    | @cons _ b _ hwb q' =>
      obtain ⟨y, hy_supp, hyv, hy_edge⟩ := ih (by simp [hq])
      rw [← hq]
      exact ⟨y, List.mem_cons_of_mem _ hy_supp, hyv,
        SimpleGraph.Walk.edges_cons _ _ ▸ List.mem_cons_of_mem _ hy_edge⟩

private lemma walk_exists_two_neighbors_of_interior {V : Type*} {G : SimpleGraph V} {x z m : V}
    (p : G.Walk x z) (hnodup : p.support.Nodup) (hm : m ∈ p.support)
    (hmx : m ≠ x) (hmz : m ≠ z) :
    ∃ a ∈ p.support, ∃ c ∈ p.support, G.Adj a m ∧ G.Adj m c ∧ a ≠ c := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hm
    exact (hmx hm).elim
  | @cons u w v huw q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm_q
    · exact (hmx rfl).elim
    · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      by_cases hmw : m = w
      · subst hmw
        cases hq : q with
        | nil => exact (hmz rfl).elim
        | @cons _ c _ hmc q' =>
          refine ⟨u, List.mem_cons_self .., c,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)),
            huw, hmc, ?_⟩
          intro huc
          rw [huc, hq, SimpleGraph.Walk.support_cons] at hnodup
          exact hnodup.1
            (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))
      · obtain ⟨a, ha_q, c, hc_q, ham, hmc, hac⟩ := ih hnodup.2 hm_q hmw hmz
        exact ⟨a, List.mem_cons_of_mem _ ha_q, c, List.mem_cons_of_mem _ hc_q, ham, hmc, hac⟩

private lemma cbtTree_no_cycle {k : ℕ} {v : CompleteBinaryVertex k}
    (w : (cbtTree k).toSimpleGraphInclusive.Walk v v) (hw : w.IsCycle) : False := by
  have hne_nil : w ≠ SimpleGraph.Walk.nil := hw.ne_nil
  cases hwalk : w with
  | nil => exact hne_nil hwalk
  | @cons _ b _ hvb p =>
    subst hwalk
    have hnodup : p.support.Nodup := hw.support_nodup
    have hedges_nodup : (s(v, b) :: p.edges).Nodup := by
      simpa [SimpleGraph.Walk.edges_cons] using hw.edges_nodup
    have hv_p : v ∈ p.support := SimpleGraph.Walk.end_mem_support p
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image
      p.support.toFinset (fun x : CompleteBinaryVertex k ↦ x.1.1.1)
      ⟨v, List.mem_toFinset.mpr hv_p⟩
    have hm_supp : m ∈ p.support := List.mem_toFinset.mp hm_mem
    have hadj_par : ∀ x : CompleteBinaryVertex k,
        (cbtTree k).toSimpleGraphInclusive.Adj x m → x.1.1.1 ≤ m.1.1.1 → x = cbtParent k m := by
      intro x hxm hx_le
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxm
      obtain ⟨_, h1 | h2⟩ := hxm
      · exact ((cbtTree_adj_iff_parent x m).mp h1).2
      · obtain ⟨_, _, rfl⟩ := (cbtTree_adj_iff_child _ _).mp h2
        simp only [cbtChild] at hx_le
        omega
    by_cases hmv : m = v
    · subst hmv
      have hp_len : p.length ≠ 0 := by
        have h3 := hw.three_le_length
        simp only [SimpleGraph.Walk.length_cons] at h3
        omega
      obtain ⟨y, hy_supp, hyv, hy_edge⟩ := walk_exists_last_adj p hp_len
      have hb_supp : b ∈ p.support := SimpleGraph.Walk.start_mem_support p
      have hb_le : b.1.1.1 ≤ m.1.1.1 := hm_max b (List.mem_toFinset.mpr hb_supp)
      have hy_le : y.1.1.1 ≤ m.1.1.1 := hm_max y (List.mem_toFinset.mpr hy_supp)
      have hb_eq : b = cbtParent k m := hadj_par b hvb.symm hb_le
      have hy_eq : y = cbtParent k m := hadj_par y hyv hy_le
      have hby : b = y := hb_eq.trans hy_eq.symm
      subst hby
      rw [List.nodup_cons] at hedges_nodup
      exact hedges_nodup.1 (Sym2.eq_swap ▸ hy_edge)
    · by_cases hmb : m = b
      · subst hmb
        cases hp : p with
        | nil => exact hmv rfl
        | @cons _ c _ hbc p' =>
          have hv_le : v.1.1.1 ≤ m.1.1.1 := hm_max v (List.mem_toFinset.mpr hv_p)
          have hc_supp : c ∈ (SimpleGraph.Walk.cons hbc p').support :=
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          rw [← hp] at hc_supp
          have hc_le : c.1.1.1 ≤ m.1.1.1 := hm_max c (List.mem_toFinset.mpr hc_supp)
          have hv_eq : v = cbtParent k m := hadj_par v hvb hv_le
          have hc_eq : c = cbtParent k m := hadj_par c hbc.symm hc_le
          have hvc : v = c := hv_eq.trans hc_eq.symm
          subst hvc
          rw [List.nodup_cons, hp, SimpleGraph.Walk.edges_cons] at hedges_nodup
          exact hedges_nodup.1 (Sym2.eq_swap ▸ List.mem_cons_self ..)
      · obtain ⟨a, ha_supp, c, hc_supp, ham, hmc, hac⟩ :=
          walk_exists_two_neighbors_of_interior p hnodup hm_supp hmb hmv
        have ha_le : a.1.1.1 ≤ m.1.1.1 := hm_max a (List.mem_toFinset.mpr ha_supp)
        have hc_le : c.1.1.1 ≤ m.1.1.1 := hm_max c (List.mem_toFinset.mpr hc_supp)
        have ha_eq : a = cbtParent k m := hadj_par a ham ha_le
        have hc_eq : c = cbtParent k m := hadj_par c hmc.symm hc_le
        exact hac (ha_eq.trans hc_eq.symm)

private lemma cbtTree_undirected_isAcyclic (k : ℕ) :
    (cbtTree k).toSimpleGraphInclusive.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem huv]
  exact fun _ p hp _ ↦ cbtTree_no_cycle p hp

private lemma cbtTree_inDegree_eq {k : ℕ} (v : CompleteBinaryVertex k) :
    (cbtTree k).inDegree v = if v.1.1.1 = 0 then 0 else 1 := by
  by_cases hv0 : v.1.1.1 = 0
  · simp only [hv0, ↓reduceIte]
    rw [Digraph.inDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
    ext u
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hadj
    obtain ⟨hv_pos, _⟩ := (cbtTree_adj_iff_parent u v).mp hadj
    omega
  · simp only [hv0, ↓reduceIte]
    rw [Digraph.inDegree_def]
    have hset : (cbtTree k).inNeighborSet v = {cbtParent k v} := by
      ext u
      simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        cbtTree_adj_iff_parent]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨by omega, rfl⟩
    rw [hset, Set.ncard_singleton]

private lemma cbtTree_outDegree_eq {k : ℕ} (u : CompleteBinaryVertex k) :
    (cbtTree k).outDegree u = if u.1.1.1 < k then 2 else 0 := by
  by_cases huk : u.1.1.1 < k
  · simp only [huk, ↓reduceIte]
    rw [Digraph.outDegree_def]
    have hset : (cbtTree k).outNeighborSet u =
        {cbtChild k u huk false, cbtChild k u huk true} := by
      ext v
      simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, cbtTree_adj_iff_child]
      constructor
      · rintro ⟨_, b, rfl⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨huk, false, rfl⟩
        · exact ⟨huk, true, rfl⟩
    rw [hset, Set.ncard_pair (cbtChild_ne u huk)]
  · simp only [huk, ↓reduceIte]
    rw [Digraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
    ext v
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hadj
    obtain ⟨hu_lt, _, _⟩ := (cbtTree_adj_iff_child u v).mp hadj
    omega

private theorem cbtTree_isBinaryTree {k : ℕ} (hk : 1 ≤ k) : IsBinaryTree (cbtTree k) := by
  have h0k : 0 < k := hk
  refine ⟨⟨cbtTree_isAcyclic k, Or.inr ⟨?_, ?_⟩⟩, cbtTree_undirected_isAcyclic k⟩
  · refine ⟨cbtRoot k, ?_, ?_⟩
    · simp only [cbtRoot, cbtTree_inDegree_eq, cbtTree_outDegree_eq, h0k, ↓reduceIte]; decide
    · intro y ⟨hy_in, _⟩
      rw [cbtTree_inDegree_eq] at hy_in
      have hy0 : y.1.1.1 = 0 := by split_ifs at hy_in with h; omega
      apply Subtype.ext
      ext1
      · exact Fin.ext hy0
      · funext j
        exact y.2 j (by omega)
  · intro v
    rw [cbtTree_inDegree_eq, cbtTree_outDegree_eq]
    by_cases hv0 : v.1.1.1 = 0
    · simp only [hv0, h0k, ↓reduceIte]; decide
    · by_cases hvk : v.1.1.1 < k
      · simp [hv0, hvk]
      · simp [hv0, hvk]

private lemma cbtTree_hasNoSubdivisionNodes {k : ℕ} :
    HasNoSubdivisionNodes (cbtTree k) := by
  rw [hasNoSubdivisionNodes_iff]
  intro v ⟨_, hout⟩
  rw [cbtTree_outDegree_eq] at hout
  split_ifs at hout; omega

private lemma cbtTree_mem_leaves_iff {k : ℕ} (hk : 1 ≤ k) (v : CompleteBinaryVertex k) :
    v ∈ networkLeaves (cbtTree k) ↔ v.1.1.1 = k := by
  have h0k : 0 < k := hk
  have hcard : Fintype.card (CompleteBinaryVertex k) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (CompleteBinaryVertex k) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    have hne : cbtRoot k ≠ cbtChild k (cbtRoot k) (by simp [cbtRoot]; omega) false := by
      intro heq
      have h0 : (cbtRoot k).1.1.1 =
          (cbtChild k (cbtRoot k) (by simp [cbtRoot]; omega) false).1.1.1 :=
        congrArg (fun x ↦ x.1.1.1) heq
      simp [cbtRoot, cbtChild] at h0
    exact hne (Subsingleton.elim _ _)
  rw [mem_networkLeaves_iff_of_card_ne_one hcard, cbtTree_inDegree_eq, cbtTree_outDegree_eq]
  have hv_le : v.1.1.1 ≤ k := Nat.lt_succ_iff.mp v.1.1.2
  by_cases hv0 : v.1.1.1 = 0
  · simp only [hv0, h0k, ↓reduceIte]; omega
  · by_cases hvk : v.1.1.1 < k
    · simp [hv0, hvk]; omega
    · simp [hv0, hvk]; omega

/-- Pre-labeling of `cbtTree k` from Lemma 11: vertex `(i, f)` possesses
character `c : Fin k` iff `f c = true`. -/
def cbtPreLabel (k : ℕ) : CharLabeling (CompleteBinaryVertex k) (Fin k) :=
  fun v ↦ Finset.univ.filter fun c : Fin k ↦ v.1.2 c = true

private lemma mem_cbtPreLabel_iff {k : ℕ} {v : CompleteBinaryVertex k} {c : Fin k} :
    c ∈ cbtPreLabel k v ↔ v.1.2 c = true := by
  simp [cbtPreLabel]

private lemma cbtPreLabel_isNoLoss (k : ℕ) : IsNoLoss (cbtTree k) (cbtPreLabel k) := by
  intro u v huv c hcu
  rw [mem_cbtPreLabel_iff] at hcu ⊢
  obtain ⟨hu, b, rfl⟩ := (cbtTree_adj_iff_child _ _).mp huv
  have hne : c ≠ ⟨u.1.1.1, hu⟩ := by
    intro h; subst h
    have hfalse := u.2 ⟨u.1.1.1, hu⟩ le_rfl
    rw [hcu] at hfalse
    cases hfalse
  simp [cbtChild, hne, hcu]

private lemma cbtPreLabel_firstAppearance_iff {k : ℕ} (v : CompleteBinaryVertex k) (c : Fin k) :
    IsFirstAppearance (cbtTree k) (cbtPreLabel k) c v ↔
      v.1.1.1 = c.1 + 1 ∧ v.1.2 c = true := by
  constructor
  · rintro ⟨⟨p, hpv, hcp⟩, hv_all⟩
    have hcv : v.1.2 c = true := mem_cbtPreLabel_iff.mp (hv_all v ReflTransGen.refl)
    obtain ⟨hp, b, rfl⟩ := (cbtTree_adj_iff_child _ _).mp hpv
    have hceq : c = ⟨p.1.1.1, hp⟩ := by
      by_contra hne
      apply hcp
      rw [mem_cbtPreLabel_iff]
      simp only [cbtChild, Function.update_of_ne hne] at hcv
      exact hcv
    subst hceq
    exact ⟨by simp [cbtChild], hcv⟩
  · rintro ⟨hv, htrue⟩
    have hv2 : v.1.1.1 < k + 1 := v.1.1.2
    refine ⟨⟨cbtParent k v, ?_, ?_⟩, ?_⟩
    · exact (cbtTree_adj_iff_parent _ v).mpr ⟨by omega, rfl⟩
    · rw [mem_cbtPreLabel_iff]
      have hc_eq : c = ⟨v.1.1.1 - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hc_eq]
      simp [cbtParent, show 0 < v.1.1.1 by omega]
    · intro w hvw
      have hcv : c ∈ cbtPreLabel k v := mem_cbtPreLabel_iff.mpr htrue
      exact (cbtPreLabel_isNoLoss k).subset_of_reflTransGen hvw hcv

private lemma cbtPreLabel_firstAppearance_card (k : ℕ) (c : Fin k) :
    (firstAppearanceFinset (cbtTree k) (cbtPreLabel k) c).card = 2 ^ c.1 := by
  have hc_lt : c.1 < k := c.2
  let toVert : (Fin c.1 → Bool) → CompleteBinaryVertex k := fun g ↦
    ⟨(⟨c.1 + 1, by omega⟩, fun j : Fin k ↦
      if hj : j.1 < c.1 then g ⟨j.1, hj⟩ else decide (j.1 = c.1)), by
      intro j hj
      dsimp only at hj ⊢
      have hnot_lt : ¬ j.1 < c.1 := by omega
      have hne : j.1 ≠ c.1 := by omega
      simp [hnot_lt, hne]⟩
  let emb : (Fin c.1 → Bool) ↪ CompleteBinaryVertex k := {
    toFun := toVert
    inj' := fun g₁ g₂ heq ↦ by
      funext m
      have hm := congrArg (fun x : CompleteBinaryVertex k ↦ x.1.2 ⟨m.1, by omega⟩) heq
      simpa [toVert, m.2] using hm }
  have hset : firstAppearanceFinset (cbtTree k) (cbtPreLabel k) c = Finset.univ.map emb := by
    ext v
    simp only [mem_firstAppearanceFinset_iff, cbtPreLabel_firstAppearance_iff,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, htrue⟩
      refine ⟨fun m ↦ v.1.2 ⟨m.1, by omega⟩, ?_⟩
      apply Subtype.ext
      ext1
      · exact Fin.ext hv.symm
      · funext j
        change (if hj : j.1 < c.1 then v.1.2 ⟨j.1, by omega⟩ else decide (j.1 = c.1)) = v.1.2 j
        split_ifs with hj1
        · rfl
        · by_cases hjeq : j.1 = c.1
          · have hjc : j = c := Fin.ext hjeq
            subst hjc
            simp [htrue]
          · simp [hjeq, v.2 j (by omega)]
    · rintro ⟨g, rfl⟩
      refine ⟨rfl, ?_⟩
      simp [emb, toVert]
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma two_pow_ge_succ (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private lemma sum_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ c : Fin k, (2 ^ c.1 - 1) = 2 ^ k - k - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have ihm := ih hm
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihm, Nat.pow_succ]
      have hpow_ge := two_pow_ge_succ m
      have h1 : 1 ≤ 2 ^ m := by omega
      omega

/-- Lemma 11 (`\label{fig:lemma16}`, powerset version): for any `k : ℕ`, there exists a
time-consistent tree-based network `G` with `G.transfer.arcCount ≤ 2 ^ k - k - 1` and a
`Fin k`-labeling `l` explaining `l` such that the leaves of `G` are in bijection with the full
powerset `2^𝒞 = Finset (Fin k)`. -/
theorem ptn_reconstruction_upper_bound_powerset (k : ℕ) :
    ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
      (l : CharLabeling (Fin n) (Fin k)),
      IsTimeConsistentMap G τ ∧
      G.transfer.arcCount ≤ 2 ^ k - k - 1 ∧
      Explains G l l ∧
      ∀ s : Finset (Fin k), ∃! u ∈ networkLeaves G.digraph, l u = s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let G0 : TreeBasedNetwork (Fin 1) := {
      support := ⊥
      transfer := ⊥
      disjoint_edges := disjoint_bot_left
      isBinaryNetwork_digraph := ⟨fun _ hv ↦ by
        obtain ⟨_, h, _⟩ := TransGen.head'_iff.mp hv
        exact h.elim id id, Or.inl rfl⟩
      no_subdivision_digraph := by
        rw [hasNoSubdivisionNodes_iff]
        intro v ⟨hin, _⟩
        have h0 : ((⊥ : Digraph (Fin 1)) ⊔ ⊥).inDegree v = 0 := by
          rw [Digraph.inDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
          ext u; simp [Digraph.inNeighborSet_def]
        omega
      isRootedTree_support := by
        rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff]
        refine ⟨⟨fun _ _ h _ ↦ h,
          ⟨{ nonempty := ⟨0⟩
             preconnected := fun u v ↦ by rw [Subsingleton.elim u v] }, ?_⟩⟩, fun _ _ h ↦ h.elim⟩
        rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
        intro u v huv
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
        rcases huv with ⟨hne, _⟩
        exact (hne (Subsingleton.elim u v)).elim
      leaves_eq := rfl }
    refine ⟨1, G0, fun _ ↦ 0, fun _ ↦ ∅,
      ⟨fun _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩, ?_, ?_, ?_⟩
    · rw [Digraph.arcCount_def]
      have hemp : G0.transfer.arcSet = ∅ := by ext ⟨u, v⟩; simp [G0, Digraph.arcSet_def]
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · refine ⟨fun _ _ ↦ rfl, fun _ _ _ c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c⟩
    · intro s
      have hs : s = ∅ := by ext c; exact Fin.elim0 c
      subst hs
      refine ⟨0, ⟨?_, rfl⟩, fun y _ ↦ Subsingleton.elim y 0⟩
      rw [networkLeaves_eq_univ_of_card_eq_one (Fintype.card_fin 1)]
      exact Set.mem_univ 0
  · obtain ⟨out, hbase, hτ, hpres, hexp_fn, harc⟩ :=
      exists_greedy_tree_completion (cbtTree_isBinaryTree hk) cbtTree_hasNoSubdivisionNodes
        (cbtPreLabel k) (cbtPreLabel k) (cbtPreLabel_isNoLoss k)
        (fun _ _ ↦ rfl)
        (fun c ↦ ⟨⟨(⟨k, Nat.lt_succ_self k⟩, fun _ ↦ true), by
            intro j hj; dsimp only at hj; have := j.2; omega⟩,
          mem_cbtPreLabel_iff.mpr rfl⟩)
    refine ⟨out.numVerts, out.net, out.timeMap, out.labeling, hτ, ?_, ?_, ?_⟩
    · calc
        out.net.transfer.arcCount ≤
            ∑ c : Fin k, ((firstAppearanceFinset (cbtTree k) (cbtPreLabel k) c).card - 1) := harc
        _ = ∑ c : Fin k, (2 ^ c.1 - 1) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [cbtPreLabel_firstAppearance_card k c]
        _ = 2 ^ k - k - 1 := sum_two_pow_sub_one hk
    · exact hexp_fn out.labeling (fun w _ ↦ hpres w)
    · intro s
      let w_s : CompleteBinaryVertex k :=
        ⟨(⟨k, Nat.lt_succ_self k⟩, fun c ↦ decide (c ∈ s)), by
          intro j hj; dsimp only at hj; have := j.2; omega⟩
      have hw_leaf : w_s ∈ networkLeaves (cbtTree k) := (cbtTree_mem_leaves_iff hk w_s).mpr rfl
      have h_emb_leaf : out.baseEmb w_s ∈ networkLeaves out.net.digraph := by
        rw [← out.net.leaves_eq]
        exact (hbase.2.2.1 w_s).mp hw_leaf
      have hl_ws : out.labeling (out.baseEmb w_s) = s := by
        rw [hpres w_s]
        ext c
        simp [mem_cbtPreLabel_iff, w_s]
      refine ⟨out.baseEmb w_s, ⟨h_emb_leaf, hl_ws⟩, ?_⟩
      rintro u ⟨hu_leaf, hlu⟩
      have hu_range : u ∈ Set.range out.baseEmb := by
        by_contra hnot
        have hsub := hbase.2.2.2.2 u hnot
        rw [mem_subdivisionNodes_iff] at hsub
        by_cases hcard1 : Fintype.card (Fin out.numVerts) = 1
        · have hsub1 : Subsingleton (Fin out.numVerts) :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
          exact hnot ⟨cbtRoot k, Subsingleton.elim _ _⟩
        · rw [mem_networkLeaves_iff_of_card_ne_one hcard1] at hu_leaf
          rcases hsub with ⟨_, hsub_out⟩
          rcases hu_leaf with ⟨_, hleaf_out⟩
          have hsupp_zero : out.net.support.outDegree u = 0 := by
            rw [Digraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
            rw [Digraph.outDegree_def, Set.ncard_eq_zero (Set.toFinite _)] at hleaf_out
            ext w
            simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            intro hadj
            have hadj' : out.net.digraph.Adj u w := Or.inl hadj
            have hmem : w ∈ out.net.digraph.outNeighborSet u := hadj'
            rw [hleaf_out] at hmem
            exact hmem
          omega
      obtain ⟨w, rfl⟩ := hu_range
      have hw_leaf' : w ∈ networkLeaves (cbtTree k) := by
        rw [← out.net.leaves_eq] at hu_leaf
        exact (hbase.2.2.1 w).mpr hu_leaf
      have hwi : w.1.1.1 = k := (cbtTree_mem_leaves_iff hk w).mp hw_leaf'
      have hw_eq : w = w_s := by
        apply Subtype.ext
        ext1
        · exact Fin.ext hwi
        · funext c
          have hmem : c ∈ out.labeling (out.baseEmb w) ↔ c ∈ s := by rw [hlu]
          rw [hpres, mem_cbtPreLabel_iff] at hmem
          cases hfc : w.1.2 c
          · have hnot : c ∉ s := fun hcs ↦ by
              have := hmem.mpr hcs
              rw [hfc] at this
              cases this
            simp [w_s, hnot]
          · simp [w_s, hmem.mp hfc]
      rw [hw_eq]

/-- Lemma 11: any non-empty set of taxa `S ⊆ 2^𝒞` on `k` characters in
which every character of `Fin k` appears in at least one taxon of `S` is explained by a
time-consistent tree-based network `G` with at most `2^k - k - 1` transfer edges whose leaf labels
biject onto `S`. -/
theorem ptn_reconstruction_upper_bound (k : ℕ) (S : Finset (Finset (Fin k)))
    (hS : S.Nonempty) (hchar : ∀ c : Fin k, ∃ s ∈ S, c ∈ s) :
    ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
      (l : CharLabeling (Fin n) (Fin k)),
      IsTimeConsistentMap G τ ∧
      G.transfer.arcCount ≤ 2 ^ k - k - 1 ∧
      Explains G l l ∧
      (∀ u ∈ networkLeaves G.digraph, l u ∈ S) ∧
      (∀ s ∈ S, ∃! u ∈ networkLeaves G.digraph, l u = s) :=
  exists_ptn_reconstruction_upper_bound_on_taxa k S hS hchar

/-- Corollary of Lemma 11 matching the literal display `2^k - (k - 1)` of
the paper statement (`2^k - k - 1 ≤ 2^k - (k - 1)` for every `k : ℕ`). -/
theorem ptn_reconstruction_upper_bound_paper_formula (k : ℕ) (S : Finset (Finset (Fin k)))
    (hS : S.Nonempty) (hchar : ∀ c : Fin k, ∃ s ∈ S, c ∈ s) :
    ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
      (l : CharLabeling (Fin n) (Fin k)),
      IsTimeConsistentMap G τ ∧
      G.transfer.arcCount ≤ 2 ^ k - (k - 1) ∧
      Explains G l l ∧
      (∀ u ∈ networkLeaves G.digraph, l u ∈ S) ∧
      (∀ s ∈ S, ∃! u ∈ networkLeaves G.digraph, l u = s) := by
  obtain ⟨n, G, τ, l, hτ, harc, hexp, hl_mem, hbij⟩ :=
    ptn_reconstruction_upper_bound k S hS hchar
  exact ⟨n, G, τ, l, hτ, by omega, hexp, hl_mem, hbij⟩

end ReconstructionUpperBound

section ReconstructionLowerBound

private lemma rootedTree_ancestors_comparable {V : Type*} {T : Digraph V} (hT : T.IsRootedTree)
    {u v z : V} (huz : ReflTransGen T.Adj u z) (hvz : ReflTransGen T.Adj v z) :
    ReflTransGen T.Adj u v ∨ ReflTransGen T.Adj v u := by
  induction hvz generalizing u with
  | refl => exact Or.inl huz
  | @tail y w hvy hyw ih =>
    by_cases huw : u = w
    · subst huw; exact Or.inr (hvy.tail hyw)
    · obtain ⟨x, hux, hxw⟩ := TransGen.tail'_iff.mp
        ((reflTransGen_iff_eq_or_transGen.mp huz).resolve_left (Ne.symm huw))
      have hxy : x = y := hT.isRootedForest.eq_of_adj_right hxw hyw
      subst x
      exact ih hux

private lemma binaryTree_exists_descendant_cherry {V : Type*} [Fintype V] {T : Digraph V}
    (hT : IsBinaryTree T) (hT_nosub : HasNoSubdivisionNodes T)
    (hcard : Fintype.card V ≠ 1) {w : V} (hw : T.outDegree w = 2) :
    ∃ u : V, ReflTransGen T.Adj w u ∧ T.outDegree u = 2 ∧
      ∀ z : V, T.Adj u z → z ∈ networkLeaves T := by
  classical
  have hrec : ∀ (m : ℕ) (x : V),
      (Finset.univ.filter fun y : V ↦ ReflTransGen T.Adj x y).card = m →
      T.outDegree x = 2 →
      ∃ u : V, ReflTransGen T.Adj x u ∧ T.outDegree u = 2 ∧
        ∀ z : V, T.Adj u z → z ∈ networkLeaves T := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hm hx2
      by_cases hall : ∀ z : V, T.Adj x z → z ∈ networkLeaves T
      · exact ⟨x, ReflTransGen.refl, hx2, hall⟩
      · push Not at hall
        obtain ⟨z, hxz, hz_not_leaf⟩ := hall
        have hz_in : T.inDegree z = 1 := by
          have hin_le := hT.isRootedTree.isRootedForest.inDegree_le_one z
          have hpos : 0 < T.inDegree z := Digraph.inDegree_pos_iff.mpr ⟨x, hxz⟩
          omega
        have hz_out : T.outDegree z = 2 := by
          rw [mem_networkLeaves_iff_of_card_ne_one hcard] at hz_not_leaf
          have hnosub := hasNoSubdivisionNodes_iff.mp hT_nosub z
          rcases hT.1.2 with h1 | ⟨_, hdeg⟩
          · exact (hcard h1).elim
          · rcases hdeg z with h0 | h1 | h2 | h3 | h4 <;> omega
        let Sx := Finset.univ.filter fun y : V ↦ ReflTransGen T.Adj x y
        let Sz := Finset.univ.filter fun y : V ↦ ReflTransGen T.Adj z y
        have hsub : Sz ⊂ Sx := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, ?_⟩
          · simp only [Sx, Sz, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ReflTransGen.head hxz hy
          · intro heq
            have hx_mem : x ∈ Sx := by
              simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ReflTransGen.refl
            rw [← heq] at hx_mem
            simp only [Sz, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
            exact hT.1.1 x (TransGen.head' hxz hx_mem)
        have hlt : Sz.card < m := hm ▸ Finset.card_lt_card hsub
        obtain ⟨u, hzu, hu2, hu_leaves⟩ := ih Sz.card hlt z rfl hz_out
        exact ⟨u, ReflTransGen.head hxz hzu, hu2, hu_leaves⟩
  exact hrec _ w rfl hw

/-- Lemma 12 (`\label{fig:markednodes}`, `markednodes.pdf`): for `k ≥ 1`, any finite tree-based
network `G` on any vertex type `W` that explains a leaf character assignment `leafChars` in
bijection with `2^𝒞 = Finset (Fin k)` satisfies `2^k ≤ 3 * k * (G.transfer.arcCount + 1)`, i.e.,
`G` has at least `2^k / (3k) - 1` transfer edges. -/
theorem ptn_reconstruction_lower_bound {W : Type*} [Fintype W] {k : ℕ} (hk : 1 ≤ k)
    (G : TreeBasedNetwork W)
    (leafChars : W → Finset (Fin k)) (l : CharLabeling W (Fin k))
    (hexp : Explains G leafChars l)
    (hbij : ∀ s : Finset (Fin k), ∃! u ∈ networkLeaves G.digraph, leafChars u = s) :
    2 ^ k ≤ 3 * k * (G.transfer.arcCount + 1) := by
  classical
  let V := KeptVerts G
  let T : Digraph V := suppressedTree G
  let emb : V → W := Subtype.val
  have hT : IsBinaryTree T := suppressedTree_isBinaryTree G
  have hT_nosub : HasNoSubdivisionNodes T := suppressedTree_hasNoSubdivisionNodes G
  let leafCharsT : V → Finset (Fin k) := fun w ↦ leafChars (emb w)
  let lam : CharLabeling V (Fin k) := fitchLabeling T leafCharsT
  let L : Finset V := (networkLeaves T).toFinset
  have hL_bij : ∀ s : Finset (Fin k), ∃! w ∈ L, leafCharsT w = s := by
    intro s
    obtain ⟨u, ⟨hu_leaf, hus⟩, hu_uniq⟩ := hbij s
    have hu_sup : u ∈ networkLeaves G.support := by rwa [G.leaves_eq]
    let w : V := ⟨u, mem_keptFinset_iff.mpr (Or.inr hu_sup)⟩
    have hw_L : w ∈ L := by
      simp only [L, Set.mem_toFinset]
      exact (suppressedTree_mem_leaves_iff G w).mpr hu_sup
    refine ⟨w, ⟨hw_L, hus⟩, ?_⟩
    rintro w' ⟨hw'_L, hw's⟩
    have hw'_leaf : emb w' ∈ networkLeaves G.digraph := by
      rw [← G.leaves_eq]
      exact (suppressedTree_mem_leaves_iff G w').mp (Set.mem_toFinset.mp hw'_L)
    exact Subtype.val_injective (hu_uniq (emb w') ⟨hw'_leaf, hw's⟩)
  have hL_card : L.card = 2 ^ k := by
    let e : L ≃ Finset (Fin k) :=
      Equiv.ofBijective (fun x : L ↦ leafCharsT x.1)
        ⟨fun x y hxy ↦ Subtype.ext ((hL_bij (leafCharsT x.1)).unique ⟨x.2, rfl⟩ ⟨y.2, hxy.symm⟩),
         fun s ↦ by
           obtain ⟨w, ⟨hw, hws⟩, _⟩ := hL_bij s
           exact ⟨⟨w, hw⟩, hws⟩⟩
    calc
      L.card = Fintype.card L := (Fintype.card_coe L).symm
      _ = Fintype.card (Finset (Fin k)) := Fintype.card_congr e
      _ = 2 ^ k := by simp
  have hL_inj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → leafCharsT x ≠ leafCharsT y := by
    intro x hx y hy hxy heq
    exact hxy ((hL_bij (leafCharsT x)).unique ⟨hx, rfl⟩ ⟨hy, heq.symm⟩)
  have hcardV : Fintype.card V ≠ 1 := by
    intro h1
    have hL_le : L.card ≤ Fintype.card V := Finset.card_le_univ L
    have hpow_ge : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hdegV : ∀ v : V,
      (v = networkRoot hT.1 ∧ T.inDegree v = 0 ∧ T.outDegree v = 2) ∨
      (v ≠ networkRoot hT.1 ∧ T.inDegree v = 1 ∧ (T.outDegree v = 0 ∨ T.outDegree v = 2)) := by
    intro v
    have hnosub := hasNoSubdivisionNodes_iff.mp hT_nosub v
    rcases hT.1.2 with h1 | ⟨_, hdeg⟩
    · exact (hcardV h1).elim
    · rcases hdeg v with h0 | h1 | h2 | h3 | h4
      · exact Or.inl ⟨eq_networkRoot_of_inDegree_eq_zero hT.1 h0.1, h0⟩
      · have hne : v ≠ networkRoot hT.1 := by
          intro hvr; rw [hvr, inDegree_networkRoot] at h1; omega
        exact Or.inr ⟨hne, h1.1, Or.inl h1.2⟩
      · have hne : v ≠ networkRoot hT.1 := by
          intro hvr; rw [hvr, inDegree_networkRoot] at h2; omega
        exact Or.inr ⟨hne, h2.1, Or.inr h2.2⟩
      · exfalso
        have hin_le := hT.isRootedTree.isRootedForest.inDegree_le_one v
        omega
      · exact (hnosub h4).elim
  have hL_iff : ∀ v : V, v ∈ L ↔ v ≠ networkRoot hT.1 ∧ T.outDegree v = 0 := by
    intro v
    simp only [L, Set.mem_toFinset, mem_networkLeaves_iff_of_card_ne_one hcardV]
    rcases hdegV v with ⟨rfl, hin, hout⟩ | ⟨hne, hin, hout⟩
    · simp [hin, hout]
    · simp [hne, hin]
  have hex_par : ∀ v : V, v ≠ networkRoot hT.1 → ∃ p : V, T.Adj p v := by
    intro v hv
    have hin : T.inDegree v = 1 := by
      rcases hdegV v with ⟨rfl, _, _⟩ | ⟨_, h1, _⟩
      · exact (hv rfl).elim
      · exact h1
    exact Digraph.inDegree_pos_iff.mp (by omega)
  let par : V → V := fun v ↦
    if hv : v ≠ networkRoot hT.1 then (hex_par v hv).choose else v
  have hpar_adj : ∀ {v : V}, v ≠ networkRoot hT.1 → T.Adj (par v) v := by
    intro v hv
    dsimp only [par]
    split_ifs
    exact (hex_par v hv).choose_spec
  have hpar_eq : ∀ {u v : V}, T.Adj u v → u = par v := by
    intro u v huv
    have hv : v ≠ networkRoot hT.1 := by
      intro hvr
      have hpos : 0 < T.inDegree v := Digraph.inDegree_pos_iff.mpr ⟨u, huv⟩
      rw [hvr, inDegree_networkRoot] at hpos
      omega
    exact hT.isRootedTree.isRootedForest.eq_of_adj_right huv (hpar_adj hv)
  have hex_ch : ∀ u : V, T.outDegree u = 2 →
      ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ T.outNeighborSet u = {c₁, c₂} := by
    intro u hu
    rw [Digraph.outDegree_def, Set.ncard_eq_two] at hu
    exact hu
  let ch1 : V → V := fun u ↦ if hu : T.outDegree u = 2 then (hex_ch u hu).choose else u
  let ch2 : V → V := fun u ↦
    if hu : T.outDegree u = 2 then (hex_ch u hu).choose_spec.choose else u
  have hch_ne : ∀ {u : V}, T.outDegree u = 2 → ch1 u ≠ ch2 u := by
    intro u hu
    simp only [ch1, ch2, hu, ↓reduceDIte]
    exact (hex_ch u hu).choose_spec.choose_spec.1
  have hch_set : ∀ {u : V}, T.outDegree u = 2 → T.outNeighborSet u = {ch1 u, ch2 u} := by
    intro u hu
    simp only [ch1, ch2, hu, ↓reduceDIte]
    exact (hex_ch u hu).choose_spec.choose_spec.2
  have hch_iff : ∀ {u v : V}, T.outDegree u = 2 → (T.Adj u v ↔ v = ch1 u ∨ v = ch2 u) := by
    intro u v hu
    change v ∈ T.outNeighborSet u ↔ v = ch1 u ∨ v = ch2 u
    rw [hch_set hu]
    simp
  -- Step 1: Cherries and `C ≤ (A_all ∩ L_cherry).card`
  let A_all : Finset V :=
    Finset.univ.filter fun v : V ↦ ∃ c : Fin k, IsFirstAppearance T lam c v
  let CherryParents : Finset V :=
    Finset.univ.filter fun u : V ↦ T.outDegree u = 2 ∧ ch1 u ∈ L ∧ ch2 u ∈ L
  let L_cherry : Finset V :=
    CherryParents.biUnion fun u ↦ {ch1 u, ch2 u}
  have hL_cherry_sub : L_cherry ⊆ L := by
    intro x hx
    simp only [L_cherry, CherryParents, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨u, ⟨_, hc1, hc2⟩, rfl | rfl⟩ := hx <;> assumption
  have hL_cherry_card : L_cherry.card = 2 * CherryParents.card := by
    dsimp only [L_cherry]
    rw [Finset.card_biUnion]
    · calc
        ∑ u ∈ CherryParents, ({ch1 u, ch2 u} : Finset V).card
            = ∑ u ∈ CherryParents, 2 := by
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.card_pair (hch_ne hu.1)
        _ = 2 * CherryParents.card := by simp [Nat.mul_comm]
    · intro u₁ hu₁ u₂ hu₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [CherryParents, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu₁ hu₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      have hadj₁ : T.Adj u₁ x := (hch_iff hu₁.1).mpr hx₁
      have hadj₂ : T.Adj u₂ x := (hch_iff hu₂.1).mpr hx₂
      exact hne ((hpar_eq hadj₁).trans (hpar_eq hadj₂).symm)
  have hL_cherry_iff : ∀ x ∈ L, x ∈ L_cherry ↔ par x ∈ CherryParents := by
    intro x hx
    have hx_ne : x ≠ networkRoot hT.1 := ((hL_iff x).mp hx).1
    have hadj_px : T.Adj (par x) x := hpar_adj hx_ne
    constructor
    · intro hxc
      simp only [L_cherry, CherryParents, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton] at hxc
      obtain ⟨u, hu, hxu⟩ := hxc
      have hu_eq : u = par x := hpar_eq ((hch_iff hu.1).mpr hxu)
      subst hu_eq
      simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    · intro hpx
      simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and] at hpx
      simp only [L_cherry, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨par x, by simp [CherryParents, hpx], (hch_iff hpx.1).mp hadj_px⟩
  have hcherry_fa : ∀ u ∈ CherryParents,
      ∃ z ∈ A_all ∩ L_cherry, par z = u := by
    intro u hu
    simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hu2, hc1L, hc2L⟩ := hu
    have hdiff : leafCharsT (ch1 u) ≠ leafCharsT (ch2 u) :=
      hL_inj (ch1 u) hc1L (ch2 u) hc2L (hch_ne hu2)
    have hex_c : ∃ c : Fin k, (c ∈ leafCharsT (ch1 u)) ↔ (c ∉ leafCharsT (ch2 u)) := by
      by_contra hall
      push Not at hall
      apply hdiff
      ext c
      have hc := hall c
      tauto
    obtain ⟨c, hc_iff⟩ := hex_c
    have hc1_leaf : ch1 u ∈ networkLeaves T := Set.mem_toFinset.mp hc1L
    have hc2_leaf : ch2 u ∈ networkLeaves T := Set.mem_toFinset.mp hc2L
    have hadj1 : T.Adj u (ch1 u) := (hch_iff hu2).mpr (Or.inl rfl)
    have hadj2 : T.Adj u (ch2 u) := (hch_iff hu2).mpr (Or.inr rfl)
    by_cases h1 : c ∈ leafCharsT (ch1 u)
    · have h2 : c ∉ leafCharsT (ch2 u) := hc_iff.mp h1
      have hcu_not : c ∉ lam u := by
        rw [mem_fitchLabeling_iff]
        intro hall2
        exact h2 (hall2 (ch2 u) hc2_leaf (ReflTransGen.single hadj2))
      have hc1_lam : c ∈ lam (ch1 u) := by
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT leafCharsT hc1_leaf]
        exact h1
      have hfa1 : IsFirstAppearance T lam c (ch1 u) :=
        ⟨⟨u, hadj1, hcu_not⟩, fun w hw ↦
          (fitchLabeling_isNoLoss T leafCharsT).subset_of_reflTransGen hw hc1_lam⟩
      refine ⟨ch1 u, Finset.mem_inter.mpr ⟨?_, ?_⟩, (hpar_eq hadj1).symm⟩
      · simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hfa1⟩
      · simp only [L_cherry, CherryParents, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨u, ⟨hu2, hc1L, hc2L⟩, Or.inl rfl⟩
    · have h2 : c ∈ leafCharsT (ch2 u) := by tauto
      have hcu_not : c ∉ lam u := by
        rw [mem_fitchLabeling_iff]
        intro hall1
        exact h1 (hall1 (ch1 u) hc1_leaf (ReflTransGen.single hadj1))
      have hc2_lam : c ∈ lam (ch2 u) := by
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT leafCharsT hc2_leaf]
        exact h2
      have hfa2 : IsFirstAppearance T lam c (ch2 u) :=
        ⟨⟨u, hadj2, hcu_not⟩, fun w hw ↦
          (fitchLabeling_isNoLoss T leafCharsT).subset_of_reflTransGen hw hc2_lam⟩
      refine ⟨ch2 u, Finset.mem_inter.mpr ⟨?_, ?_⟩, (hpar_eq hadj2).symm⟩
      · simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hfa2⟩
      · simp only [L_cherry, CherryParents, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨u, ⟨hu2, hc1L, hc2L⟩, Or.inr rfl⟩
  let f_cherry : CherryParents → V := fun u ↦ (hcherry_fa u.1 u.2).choose
  have hf_cherry_inj : Function.Injective f_cherry := by
    intro u₁ u₂ heq
    have hp₁ := (hcherry_fa u₁.1 u₁.2).choose_spec.2
    have hp₂ := (hcherry_fa u₂.1 u₂.2).choose_spec.2
    exact Subtype.ext (hp₁.symm.trans ((congrArg par heq).trans hp₂))
  have hC_le : CherryParents.card ≤ (A_all ∩ L_cherry).card := by
    have hmap_sub : Finset.univ.image f_cherry ⊆ A_all ∩ L_cherry := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨u, rfl⟩ := hz
      exact (hcherry_fa u.1 u.2).choose_spec.1
    calc
      CherryParents.card = (Finset.univ : Finset CherryParents).card := by simp
      _ = (Finset.univ.image f_cherry).card := (Finset.card_image_of_injective _ hf_cherry_inj).symm
      _ ≤ (A_all ∩ L_cherry).card := Finset.card_le_card hmap_sub
  -- Step 2: Non-cherry leaves `L_NA` and `N`
  let L_noncherry : Finset V := L \ L_cherry
  let L_NA : Finset V := L_noncherry.filter fun x ↦ x ∈ A_all
  let N : Finset V := L_noncherry.filter fun x ↦ x ∉ A_all
  have hL_NA_sub : L_NA ⊆ A_all ∩ (L \ L_cherry) := by
    intro x hx
    simp only [L_NA, L_noncherry, Finset.mem_filter, Finset.mem_inter] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  have hCNA_le : CherryParents.card + L_NA.card ≤ (A_all ∩ L).card := by
    have hdisj : Disjoint (A_all ∩ L_cherry) (A_all ∩ (L \ L_cherry)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2.2 hx1.2
    have hunion : (A_all ∩ L_cherry) ∪ (A_all ∩ (L \ L_cherry)) ⊆ A_all ∩ L := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · exact ⟨h1, hL_cherry_sub h2⟩
      · exact ⟨h1, h2⟩
    calc
      CherryParents.card + L_NA.card
          ≤ (A_all ∩ L_cherry).card + (A_all ∩ (L \ L_cherry)).card :=
            Nat.add_le_add hC_le (Finset.card_le_card hL_NA_sub)
      _ = ((A_all ∩ L_cherry) ∪ (A_all ∩ (L \ L_cherry))).card :=
            (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (A_all ∩ L).card := Finset.card_le_card hunion
  -- Step 3: Injectivity of `par` on `N`
  have hN_par_inj : ∀ x ∈ N, ∀ y ∈ N, par x = par y → x = y := by
    intro x hx y hy hpar_eq_xy
    simp only [N, L_noncherry, Finset.mem_filter, Finset.mem_sdiff] at hx hy
    have hx_ne : x ≠ networkRoot hT.1 := ((hL_iff x).mp hx.1.1).1
    have hy_ne : y ≠ networkRoot hT.1 := ((hL_iff y).mp hy.1.1).1
    have hadj_x : T.Adj (par x) x := hpar_adj hx_ne
    have hadj_y : T.Adj (par x) y := hpar_eq_xy ▸ hpar_adj hy_ne
    by_contra hxy_ne
    have hout_px : T.outDegree (par x) = 2 := by
      rcases hdegV (par x) with ⟨_, _, h2⟩ | ⟨_, _, h0 | h2⟩
      · exact h2
      · have hpos : 0 < T.outDegree (par x) := Digraph.outDegree_pos_iff.mpr ⟨x, hadj_x⟩
        omega
      · exact h2
    have hch_px := (hch_iff hout_px).mp hadj_x
    have hch_py := (hch_iff hout_px).mp hadj_y
    have hboth : ch1 (par x) ∈ L ∧ ch2 (par x) ∈ L := by
      rcases hch_px with hx1 | hx2 <;> rcases hch_py with hy1 | hy2
      · exact (hxy_ne (hx1.trans hy1.symm)).elim
      · exact ⟨hx1 ▸ hx.1.1, hy2 ▸ hy.1.1⟩
      · exact ⟨hy1 ▸ hy.1.1, hx2 ▸ hx.1.1⟩
      · exact (hxy_ne (hx2.trans hy2.symm)).elim
    apply hx.1.2
    rw [hL_cherry_iff x hx.1.1]
    simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hout_px, hboth⟩
  let M : Finset V := N.image par
  let N_M_set : Finset V := N.filter fun x ↦ ∃ m ∈ M, TransGen T.Adj (par x) m
  let N_X_set : Finset V := N.filter fun x ↦ ¬ ∃ m ∈ M, TransGen T.Adj (par x) m
  have hL_decomp : L.card = 2 * CherryParents.card + L_NA.card + N_M_set.card + N_X_set.card := by
    have h1 : L.card = L_cherry.card + L_noncherry.card :=
      (Finset.card_sdiff_add_card_eq_card hL_cherry_sub).symm.trans (Nat.add_comm _ _)
    have h2 : L_noncherry.card = L_NA.card + N.card :=
      (Finset.card_filter_add_card_filter_not (s := L_noncherry) (fun x ↦ x ∈ A_all)).symm
    have h3 : N.card = N_M_set.card + N_X_set.card :=
      (Finset.card_filter_add_card_filter_not (s := N)
        (fun x ↦ ∃ m ∈ M, TransGen T.Adj (par x) m)).symm
    rw [h1, hL_cherry_card, h2, h3]
    omega
  -- Step 4: `N_M_set.card ≤ (A_all \ L).card`
  have hNM_map : ∀ x ∈ N_M_set,
      ∃ (y : V) (z : V), y ∈ N ∧ z ∈ A_all \ L ∧
        TransGen T.Adj (par x) z ∧ ReflTransGen T.Adj z (par y) ∧
        ∀ m' ∈ M, TransGen T.Adj (par x) m' → ¬ TransGen T.Adj m' (par y) := by
    intro x hx
    simp only [N_M_set, Finset.mem_filter] at hx
    obtain ⟨hxN, m₀, hm₀M, hxm₀⟩ := hx
    let Dx := M.filter fun m ↦ TransGen T.Adj (par x) m
    have hDx_ne : Dx.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀M, hxm₀⟩⟩
    obtain ⟨my, hmy_Dx, hmy_min⟩ := Finset.exists_min_image Dx
      (fun m : V ↦ (Finset.univ.filter fun w : V ↦
        ReflTransGen T.Adj (par x) w ∧ ReflTransGen T.Adj w m).card) hDx_ne
    simp only [Dx, Finset.mem_filter, M, Finset.mem_image] at hmy_Dx
    obtain ⟨⟨y, hyN, rfl⟩, hx_py⟩ := hmy_Dx
    have hclosest : ∀ m' ∈ M, TransGen T.Adj (par x) m' → ¬ TransGen T.Adj m' (par y) := by
      intro m' hm' hxm' hm'y
      have hm'_Dx : m' ∈ Dx := Finset.mem_filter.mpr ⟨hm', hxm'⟩
      have hsub : (Finset.univ.filter fun w : V ↦
            ReflTransGen T.Adj (par x) w ∧ ReflTransGen T.Adj w m') ⊂
          (Finset.univ.filter fun w : V ↦
            ReflTransGen T.Adj (par x) w ∧ ReflTransGen T.Adj w (par y)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨hw.1, hw.2.trans (TransGen.to_reflTransGen hm'y)⟩
        · intro heq
          have hpy_mem : par y ∈ (Finset.univ.filter fun w : V ↦
              ReflTransGen T.Adj (par x) w ∧ ReflTransGen T.Adj w (par y)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨TransGen.to_reflTransGen hx_py, ReflTransGen.refl⟩
          rw [← heq] at hpy_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpy_mem
          obtain ⟨u, hm'u, hupy⟩ := TransGen.tail'_iff.mp hm'y
          exact hT.1.1 u (TransGen.head' hupy (hpy_mem.2.trans hm'u))
      have hlt := Finset.card_lt_card hsub
      have hle := hmy_min m' hm'_Dx
      omega
    have hxL : x ∈ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxN).1).1
    have hyL : y ∈ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyN).1).1
    have hx_not_A : x ∉ A_all := (Finset.mem_filter.mp hxN).2
    have hy_not_A : y ∉ A_all := (Finset.mem_filter.mp hyN).2
    have hxy_ne : x ≠ y := by
      intro hxy_eq
      subst hxy_eq
      exact hT.1.1 (par x) hx_py
    have hsub_chars : leafCharsT x ⊆ leafCharsT y := by
      intro c hcx
      have hcx_lam : c ∈ lam x := by
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT leafCharsT (Set.mem_toFinset.mp hxL)]
        exact hcx
      have hc_px : c ∈ lam (par x) := by
        by_contra hc_not_px
        apply hx_not_A
        simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨c, ⟨par x, hpar_adj ((hL_iff x).mp hxL).1, hc_not_px⟩, ?_⟩
        exact fun w hw ↦
          (fitchLabeling_isNoLoss T leafCharsT).subset_of_reflTransGen hw hcx_lam
      rw [mem_fitchLabeling_iff] at hc_px
      exact hc_px y (Set.mem_toFinset.mp hyL)
        ((TransGen.to_reflTransGen hx_py).tail (hpar_adj ((hL_iff y).mp hyL).1))
    have hex_c' : ∃ c' : Fin k, c' ∈ leafCharsT y ∧ c' ∉ leafCharsT x := by
      by_contra hall
      push Not at hall
      apply hL_inj x hxL y hyL hxy_ne
      ext c
      exact ⟨fun h ↦ hsub_chars h, fun h ↦ hall c h⟩
    obtain ⟨c', hc'y, hc'x_not⟩ := hex_c'
    have hc'_py : c' ∈ lam (par y) := by
      have hc'y_lam : c' ∈ lam y := by
        dsimp only [lam]
        rw [fitchLabeling_eq_on_leaves hT leafCharsT (Set.mem_toFinset.mp hyL)]
        exact hc'y
      by_contra hc'_not_py
      apply hy_not_A
      simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨c', ⟨par y, hpar_adj ((hL_iff y).mp hyL).1, hc'_not_py⟩, ?_⟩
      exact fun w hw ↦
        (fitchLabeling_isNoLoss T leafCharsT).subset_of_reflTransGen hw hc'y_lam
    have hc'_not_px : c' ∉ lam (par x) := by
      rw [mem_fitchLabeling_iff]
      intro hall
      exact hc'x_not (hall x (Set.mem_toFinset.mp hxL)
        (ReflTransGen.single (hpar_adj ((hL_iff x).mp hxL).1)))
    let Ic' := Finset.univ.filter fun z : V ↦
      TransGen T.Adj (par x) z ∧ ReflTransGen T.Adj z (par y) ∧ c' ∈ lam z
    have hIc'_ne : Ic'.Nonempty := by
      refine ⟨par y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_py, ReflTransGen.refl, hc'_py⟩⟩
    obtain ⟨z, hz_Ic', hz_min⟩ := Finset.exists_min_image Ic'
      (fun w : V ↦ (Finset.univ.filter fun u : V ↦
        ReflTransGen T.Adj (par x) u ∧ ReflTransGen T.Adj u w).card) hIc'_ne
    simp only [Ic', Finset.mem_filter, Finset.mem_univ, true_and] at hz_Ic'
    obtain ⟨hxz_tr, hzy_rtr, hc'z⟩ := hz_Ic'
    obtain ⟨pz, hpx_pz, hpz_z⟩ := TransGen.tail'_iff.mp hxz_tr
    have hpz_eq : pz = par z := hpar_eq hpz_z
    subst hpz_eq
    have hc'_not_pz : c' ∉ lam (par z) := by
      intro hc'_pz
      rcases reflTransGen_iff_eq_or_transGen.mp hpx_pz with heq_px | hpx_pz_tr
      · exact hc'_not_px (heq_px ▸ hc'_pz)
      · have hpz_Ic' : par z ∈ Ic' := by
          simp only [Ic', Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpx_pz_tr, ReflTransGen.head hpz_z hzy_rtr, hc'_pz⟩
        have hsub : (Finset.univ.filter fun u : V ↦
              ReflTransGen T.Adj (par x) u ∧ ReflTransGen T.Adj u (par z)) ⊂
            (Finset.univ.filter fun u : V ↦
              ReflTransGen T.Adj (par x) u ∧ ReflTransGen T.Adj u z) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact ⟨hu.1, hu.2.tail hpz_z⟩
          · intro heq
            have hz_mem : z ∈ (Finset.univ.filter fun u : V ↦
                ReflTransGen T.Adj (par x) u ∧ ReflTransGen T.Adj u z) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨TransGen.to_reflTransGen hxz_tr, ReflTransGen.refl⟩
            rw [← heq] at hz_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem
            exact hT.1.1 (par z) (TransGen.head' hpz_z hz_mem.2)
        have hlt := Finset.card_lt_card hsub
        have hle := hz_min (par z) hpz_Ic'
        omega
    have hz_A : z ∈ A_all := by
      simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨c', ⟨par z, hpz_z, hc'_not_pz⟩, ?_⟩
      exact fun w hw ↦
        (fitchLabeling_isNoLoss T leafCharsT).subset_of_reflTransGen hw hc'z
    have hz_not_L : z ∉ L := by
      rw [hL_iff]
      rintro ⟨_, hout_z⟩
      have hreach_y : ReflTransGen T.Adj z y :=
        hzy_rtr.tail (hpar_adj ((hL_iff y).mp hyL).1)
      rcases reflTransGen_iff_eq_or_transGen.mp hreach_y with rfl | htr
      · exact hT.1.1 (par y) (TransGen.head' (hpar_adj ((hL_iff y).mp hyL).1) hzy_rtr)
      · obtain ⟨w, hzw, _⟩ := TransGen.head'_iff.mp htr
        have hpos : 0 < T.outDegree z := Digraph.outDegree_pos_iff.mpr ⟨w, hzw⟩
        omega
    exact ⟨y, z, hyN, Finset.mem_sdiff.mpr ⟨hz_A, hz_not_L⟩, hxz_tr, hzy_rtr, hclosest⟩
  let f_M : N_M_set → V := fun x ↦ (hNM_map x.1 x.2).choose_spec.choose
  have hf_M_inj : Function.Injective f_M := by
    intro x₁ x₂ heq
    have hx₁N : x₁.1 ∈ N := (Finset.mem_filter.mp x₁.2).1
    have hx₂N : x₂.1 ∈ N := (Finset.mem_filter.mp x₂.2).1
    obtain ⟨_, _, htr₁, hrtr₁, hcl₁⟩ := (hNM_map x₁.1 x₁.2).choose_spec.choose_spec
    obtain ⟨_, _, htr₂, hrtr₂, hcl₂⟩ := (hNM_map x₂.1 x₂.2).choose_spec.choose_spec
    have heq' : (hNM_map x₁.1 x₁.2).choose_spec.choose =
        (hNM_map x₂.1 x₂.2).choose_spec.choose := heq
    rw [← heq'] at htr₂ hrtr₂
    have hcomp := rootedTree_ancestors_comparable hT.isRootedTree
      (TransGen.to_reflTransGen htr₁) (TransGen.to_reflTransGen htr₂)
    have hpar_eq12 : par x₁.1 = par x₂.1 := by
      rcases hcomp with h12 | h21
      · rcases reflTransGen_iff_eq_or_transGen.mp h12 with h | htr12
        · exact h.symm
        · exfalso
          have hpx₂M : par x₂.1 ∈ M := Finset.mem_image.mpr ⟨x₂.1, hx₂N, rfl⟩
          have htr2_py₁ : TransGen T.Adj (par x₂.1) (par (hNM_map x₁.1 x₁.2).choose) := by
            rcases reflTransGen_iff_eq_or_transGen.mp hrtr₁ with heq_zy₁ | hzy₁
            · rw [heq_zy₁]; exact htr₂
            · exact htr₂.trans hzy₁
          exact hcl₁ (par x₂.1) hpx₂M htr12 htr2_py₁
      · rcases reflTransGen_iff_eq_or_transGen.mp h21 with h | htr21
        · exact h
        · exfalso
          have hpx₁M : par x₁.1 ∈ M := Finset.mem_image.mpr ⟨x₁.1, hx₁N, rfl⟩
          have htr1_py₂ : TransGen T.Adj (par x₁.1) (par (hNM_map x₂.1 x₂.2).choose) := by
            rcases reflTransGen_iff_eq_or_transGen.mp hrtr₂ with heq_zy₂ | hzy₂
            · rw [heq_zy₂]; exact htr₁
            · exact htr₁.trans hzy₂
          exact hcl₂ (par x₁.1) hpx₁M htr21 htr1_py₂
    exact Subtype.ext (hN_par_inj x₁.1 hx₁N x₂.1 hx₂N hpar_eq12)
  have hNM_le : N_M_set.card ≤ (A_all \ L).card := by
    have hsub : Finset.univ.image f_M ⊆ A_all \ L := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨x, rfl⟩ := hz
      exact (hNM_map x.1 x.2).choose_spec.choose_spec.2.1
    calc
      N_M_set.card = (Finset.univ : Finset N_M_set).card := by simp
      _ = (Finset.univ.image f_M).card := (Finset.card_image_of_injective _ hf_M_inj).symm
      _ ≤ (A_all \ L).card := Finset.card_le_card hsub
  -- Step 5: `N_X_set.card ≤ CherryParents.card`
  have hNX_cherry : ∀ x ∈ N_X_set, ∃ u ∈ CherryParents, TransGen T.Adj (par x) u := by
    intro x hx
    simp only [N_X_set, N, L_noncherry, Finset.mem_filter, Finset.mem_sdiff] at hx
    obtain ⟨⟨⟨hxL, hx_not_ch⟩, _⟩, _⟩ := hx
    have hadj_px : T.Adj (par x) x := hpar_adj ((hL_iff x).mp hxL).1
    have hout_px : T.outDegree (par x) = 2 := by
      rcases hdegV (par x) with ⟨_, _, h2⟩ | ⟨_, _, h0 | h2⟩
      · exact h2
      · have hpos : 0 < T.outDegree (par x) := Digraph.outDegree_pos_iff.mpr ⟨x, hadj_px⟩
        omega
      · exact h2
    have hpx_not_cp : par x ∉ CherryParents := by
      intro hcp
      exact hx_not_ch ((hL_cherry_iff x hxL).mpr hcp)
    simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and, hout_px] at hpx_not_cp
    have hex_sib : ∃ w : V, T.Adj (par x) w ∧ w ∉ L := by
      rcases (hch_iff hout_px).mp hadj_px with h1 | h2
      · refine ⟨ch2 (par x), (hch_iff hout_px).mpr (Or.inr rfl), fun hwL ↦ ?_⟩
        exact hpx_not_cp ⟨h1 ▸ hxL, hwL⟩
      · refine ⟨ch1 (par x), (hch_iff hout_px).mpr (Or.inl rfl), fun hwL ↦ ?_⟩
        exact hpx_not_cp ⟨hwL, h2 ▸ hxL⟩
    obtain ⟨w, hpx_w, hw_not_L⟩ := hex_sib
    have hw_out2 : T.outDegree w = 2 := by
      rcases hdegV w with ⟨rfl, _, _⟩ | ⟨hne_w, _, h0 | h2⟩
      · exfalso
        have hpos : 0 < T.inDegree (networkRoot hT.1) :=
          Digraph.inDegree_pos_iff.mpr ⟨par x, hpx_w⟩
        rw [inDegree_networkRoot] at hpos
        omega
      · exfalso; exact hw_not_L ((hL_iff w).mpr ⟨hne_w, h0⟩)
      · exact h2
    obtain ⟨u, hwu, hu2, hu_leaves⟩ :=
      binaryTree_exists_descendant_cherry hT hT_nosub hcardV hw_out2
    refine ⟨u, ?_, TransGen.head' hpx_w hwu⟩
    simp only [CherryParents, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu2,
      Set.mem_toFinset.mpr (hu_leaves (ch1 u) ((hch_iff hu2).mpr (Or.inl rfl))),
      Set.mem_toFinset.mpr (hu_leaves (ch2 u) ((hch_iff hu2).mpr (Or.inr rfl)))⟩
  let f_X : N_X_set → CherryParents := fun x ↦ ⟨(hNX_cherry x.1 x.2).choose,
    (hNX_cherry x.1 x.2).choose_spec.1⟩
  have hf_X_inj : Function.Injective f_X := by
    intro x₁ x₂ heq
    have hx₁_filter := Finset.mem_filter.mp x₁.2
    have hx₂_filter := Finset.mem_filter.mp x₂.2
    have htr₁ : TransGen T.Adj (par x₁.1) (f_X x₁).1 := (hNX_cherry x₁.1 x₁.2).choose_spec.2
    have htr₂ : TransGen T.Adj (par x₂.1) (f_X x₂).1 := (hNX_cherry x₂.1 x₂.2).choose_spec.2
    rw [← heq] at htr₂
    have hcomp := rootedTree_ancestors_comparable hT.isRootedTree
      (TransGen.to_reflTransGen htr₁) (TransGen.to_reflTransGen htr₂)
    have hpar_eq12 : par x₁.1 = par x₂.1 := by
      rcases hcomp with h12 | h21
      · rcases reflTransGen_iff_eq_or_transGen.mp h12 with h | htr12
        · exact h.symm
        · exfalso
          apply hx₁_filter.2
          exact ⟨par x₂.1, Finset.mem_image.mpr ⟨x₂.1, hx₂_filter.1, rfl⟩, htr12⟩
      · rcases reflTransGen_iff_eq_or_transGen.mp h21 with h | htr21
        · exact h
        · exfalso
          apply hx₂_filter.2
          exact ⟨par x₁.1, Finset.mem_image.mpr ⟨x₁.1, hx₁_filter.1, rfl⟩, htr21⟩
    exact Subtype.ext (hN_par_inj x₁.1 hx₁_filter.1 x₂.1 hx₂_filter.1 hpar_eq12)
  have hNX_le : N_X_set.card ≤ CherryParents.card := by
    calc
      N_X_set.card = (Finset.univ : Finset N_X_set).card := by simp
      _ ≤ (Finset.univ : Finset CherryParents).card := Fintype.card_le_of_injective f_X hf_X_inj
      _ = CherryParents.card := by simp
  -- Step 6: Combine inequalities and pigeonhole over `c : Fin k`
  have hA_all_card : A_all.card = (A_all ∩ L).card + (A_all \ L).card :=
    (Finset.card_sdiff_add_card_inter A_all L).symm.trans (Nat.add_comm _ _)
  have h2k_le_3A : 2 ^ k ≤ 3 * A_all.card := by
    omega
  have hA_sub_union :
      A_all ⊆ Finset.univ.biUnion fun c : Fin k ↦ firstAppearanceFinset T lam c := by
    intro v hv
    simp only [A_all, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨c, hfc⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_firstAppearanceFinset_iff]
    exact ⟨c, hfc⟩
  have hA_le_sum : A_all.card ≤ ∑ c : Fin k, (firstAppearanceFinset T lam c).card := by
    calc
      A_all.card ≤ (Finset.univ.biUnion fun c : Fin k ↦ firstAppearanceFinset T lam c).card :=
        Finset.card_le_card hA_sub_union
      _ ≤ ∑ c : Fin k, (firstAppearanceFinset T lam c).card := Finset.card_biUnion_le
  have hk_pos : 0 < k := by omega
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    exact Finset.univ_nonempty
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun c : Fin k ↦ (firstAppearanceFinset T lam c).card) huniv_ne
  have hA_le_kc₀ : A_all.card ≤ k * (firstAppearanceFinset T lam c₀).card := by
    calc
      A_all.card ≤ ∑ c : Fin k, (firstAppearanceFinset T lam c).card := hA_le_sum
      _ ≤ ∑ _c : Fin k, (firstAppearanceFinset T lam c₀).card :=
        Finset.sum_le_sum fun c _ ↦ hc₀_max c (Finset.mem_univ c)
      _ = k * (firstAppearanceFinset T lam c₀).card := by simp
  have hc₀_le_arc : (firstAppearanceFinset T lam c₀).card ≤ G.transfer.arcCount + 1 := by
    have hbound := min_transfers_completion_lower_bound_of_outDegree_le_one
      hT leafCharsT G emb Subtype.val_injective
      (suppressedTree_mem_leaves_iff G) (suppressedTree_reflTransGen_iff G)
      (support_outDegree_le_one_of_notMem_range_kept G)
      leafChars l hexp (fun _ _ ↦ rfl) c₀
    dsimp only [lam]
    omega
  calc
    2 ^ k ≤ 3 * A_all.card := h2k_le_3A
    _ ≤ 3 * (k * (firstAppearanceFinset T lam c₀).card) := Nat.mul_le_mul_left 3 hA_le_kc₀
    _ = 3 * k * (firstAppearanceFinset T lam c₀).card := by ring
    _ ≤ 3 * k * (G.transfer.arcCount + 1) := Nat.mul_le_mul_left (3 * k) hc₀_le_arc

/-- Division-form corollary of Lemma 12: any finite PTN `G` explaining
a leaf assignment in bijection with `Finset (Fin k)` (`k ≥ 1`) has at least `2^k / (3k) - 1`
transfer edges. -/
theorem ptn_reconstruction_lower_bound_div {W : Type*} [Fintype W] {k : ℕ} (hk : 1 ≤ k)
    (G : TreeBasedNetwork W)
    (leafChars : W → Finset (Fin k)) (l : CharLabeling W (Fin k))
    (hexp : Explains G leafChars l)
    (hbij : ∀ s : Finset (Fin k), ∃! u ∈ networkLeaves G.digraph, leafChars u = s) :
    2 ^ k / (3 * k) - 1 ≤ G.transfer.arcCount := by
  have hmul := ptn_reconstruction_lower_bound hk G leafChars l hexp hbij
  have hdiv : 2 ^ k / (3 * k) ≤ G.transfer.arcCount + 1 :=
    Nat.div_le_of_le_mul hmul
  omega

/-- Explicit `IsPTNTaxa` formulation of Lemma 12: for `k ≥ 1`, any
finite tree-based network `G` on `W` with leaf bijection
`σ : networkLeaves G.digraph ≃ Finset (Fin k)`
satisfying `IsPTNTaxa G σ id` requires at least `2^k / (3k) - 1` transfer edges. -/
theorem ptnTaxa_reconstruction_lower_bound {W : Type*} [Fintype W] {k : ℕ} (hk : 1 ≤ k)
    (G : TreeBasedNetwork W)
    (σ : networkLeaves G.digraph ≃ Finset (Fin k))
    (hptn : IsPTNTaxa G σ id) :
    2 ^ k ≤ 3 * k * (G.transfer.arcCount + 1) ∧
    2 ^ k / (3 * k) - 1 ≤ G.transfer.arcCount := by
  classical
  obtain ⟨l, hexp_taxa⟩ := hptn
  let leafChars : W → Finset (Fin k) :=
    fun v ↦ if hv : v ∈ networkLeaves G.digraph then σ ⟨v, hv⟩ else ∅
  have hbij : ∀ s : Finset (Fin k), ∃! u ∈ networkLeaves G.digraph, leafChars u = s := by
    intro s
    let u₀ := σ.symm s
    refine ⟨u₀.1, ⟨u₀.2, ?_⟩, ?_⟩
    · dsimp only [leafChars]
      rw [dite_eq_left u₀.2]
      exact σ.apply_symm_apply s
    · rintro u ⟨hu_leaf, hus⟩
      dsimp only [leafChars] at hus
      rw [dite_eq_left hu_leaf] at hus
      have heq_sub : (⟨u, hu_leaf⟩ : networkLeaves G.digraph) = u₀ :=
        σ.injective (hus.trans (σ.apply_symm_apply s).symm)
      exact congrArg Subtype.val heq_sub
  exact ⟨ptn_reconstruction_lower_bound hk G leafChars l hexp_taxa hbij,
    ptn_reconstruction_lower_bound_div hk G leafChars l hexp_taxa hbij⟩

end ReconstructionLowerBound

end Papers.arxiv_2312_02962
