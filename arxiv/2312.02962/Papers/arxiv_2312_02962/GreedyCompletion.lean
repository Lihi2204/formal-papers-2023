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

public import Papers.arxiv_2312_02962.GreedyStep

/-!
# Greedy Pre-labeled Tree Completion (Algorithm 2 and Theorem 8)

Formalizes the greedy tree-completion algorithm (`TransferAdditionGreedy`)
of López Sánchez and Lafond (`arXiv:2312.02962v1`, Section 4) and proves its correctness and
worst-case complexity bounds:

- `Papers.arxiv_2312_02962.GreedyCompletionOutput`: output network `G`, `C`-labeling `l`,
  time-consistent map `τ`, and base-tree embedding `V(T) ↪ V(G)`.
- `Papers.arxiv_2312_02962.exists_leafZero_timeMap`: existence of a time-consistent map on a
  binary tree `T` assigning `0` to all leaves.
- `Papers.arxiv_2312_02962.binaryTree_card_verts_add_one_eq_two_mul_leaves`,
  `Papers.arxiv_2312_02962.firstAppearanceFinset_card_le_leaves`: exact vertex-leaf identity
  `|V(T)| + 1 = 2 |L(T)|` and leaf-partition bound `|A_c| ≤ |L(T)|` used in Theorem 8.
- `Papers.arxiv_2312_02962.exists_greedy_tree_completion`: Algorithm 2
  and Theorem 8: given a finite binary tree `T` with a no-loss
  pre-labeling `λ` matching leaf characters, produces a time-consistent PTN `G` with base tree
  `T`, a `C`-labeling `l` explaining the leaves and extending `λ`, and at most
  `∑ c, (|A_c| - 1)` transfer edges (executable step-counted trace proved in
  `Papers.arxiv_2312_02962.GreedyCompletionExec`).

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section 4:
  Algorithm 2 `\label{alg:greedy}`, Lemma 6 `\label{lem:timec}`, Lemma 7 `\label{lem:ok-labeling}`,
  Theorem 8 `\label{thm:greedyalg-is-ok}`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section GreedyCompletionComplexity

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Output bundle returned by `transferAdditionGreedy`: a finite vertex
index `n`, a tree-based network `net` on `Fin n`, a `C`-labeling `labeling`, a time-consistent
map `timeMap : Fin n → ℝ`, and an embedding `baseEmb : V → Fin n` of the input tree `T`. -/
structure GreedyCompletionOutput (V C : Type*) where
  /-- Number of vertices in the completed network. -/
  numVerts : ℕ
  /-- The constructed tree-based network `G`. -/
  net : TreeBasedNetwork (Fin numVerts)
  /-- The constructed `C`-labeling `l` of `G`. -/
  labeling : CharLabeling (Fin numVerts) C
  /-- The time-consistent map `τ : V(G) → ℝ`. -/
  timeMap : Fin numVerts → ℝ
  /-- The base-tree embedding `V(T) ↪ V(G)`. -/
  baseEmb : V → Fin numVerts

/-- Existence of a time-consistent map on any finite binary tree `T` assigning `0` to all
leaves and strictly increasing from children to parents (`\label{alg:greedy}`, line 618). -/
theorem exists_leafZero_timeMap {T : Digraph V} (hT : IsBinaryTree T) :
    ∃ τ : V → ℝ,
      (∀ ⦃u v : V⦄, T.Adj u v → τ v < τ u) ∧
      (∀ v ∈ networkLeaves T, τ v = 0) ∧
      (∀ v : V, 0 ≤ τ v) := by
  classical
  let τ : V → ℝ := fun u ↦
    ((Finset.univ.filter fun w ↦ ReflTransGen T.Adj u w ∧ w ∉ networkLeaves T).card : ℝ)
  refine ⟨τ, ?_, ?_, fun v ↦ Nat.cast_nonneg _⟩
  · intro u v huv
    have hu_not_leaf : u ∉ networkLeaves T := by
      by_cases hcard : Fintype.card V = 1
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
        exact (hT.1.1.isLoopless u (Subsingleton.elim v u ▸ huv)).elim
      · rw [mem_networkLeaves_iff_of_card_ne_one hcard]
        have hpos : 0 < T.outDegree u := Digraph.outDegree_pos_iff.mpr ⟨v, huv⟩
        omega
    let Su := Finset.univ.filter fun w ↦ ReflTransGen T.Adj u w ∧ w ∉ networkLeaves T
    let Sv := Finset.univ.filter fun w ↦ ReflTransGen T.Adj v w ∧ w ∉ networkLeaves T
    have hsub : Sv ⊂ Su := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, ?_⟩
      · simp only [Su, Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨ReflTransGen.head huv hw.1, hw.2⟩
      · intro heq
        have hu_mem : u ∈ Su := by
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ReflTransGen.refl, hu_not_leaf⟩
        rw [← heq] at hu_mem
        simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
        exact hT.1.1 u (TransGen.head' huv hu_mem.1)
    have hlt : Sv.card < Su.card := Finset.card_lt_card hsub
    exact Nat.cast_lt.mpr hlt
  · intro v hv
    have hemp : (Finset.univ.filter fun w ↦ ReflTransGen T.Adj v w ∧ w ∉ networkLeaves T) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, not_not]
      intro hvw
      by_cases hcard : Fintype.card V = 1
      · rw [networkLeaves_eq_univ_of_card_eq_one hcard]; exact Set.mem_univ w
      · rw [mem_networkLeaves_iff_of_card_ne_one hcard] at hv
        have hsink : T.IsSink v := Digraph.isSink_iff_outDegree_eq_zero.mpr hv.2
        rcases reflTransGen_iff_eq_or_transGen.mp hvw with rfl | htr
        · rw [mem_networkLeaves_iff_of_card_ne_one hcard]; exact hv
        · obtain ⟨z, hvz, _⟩ := TransGen.head'_iff.mp htr
          exact (hsink z hvz).elim
    simp [τ, hemp]

private lemma rootedTree_comparable_of_common_descendant {W : Type*} {R : Digraph W}
    (hR : R.IsRootedTree) {u v w : W}
    (huw : ReflTransGen R.Adj u w) (hvw : ReflTransGen R.Adj v w) :
    ReflTransGen R.Adj u v ∨ ReflTransGen R.Adj v u := by
  induction hvw generalizing u with
  | refl => exact Or.inl huw
  | @tail y z hvy hyz ih =>
    by_cases huz : u = z
    · subst huz
      exact Or.inr (hvy.tail hyz)
    · obtain ⟨x, hux, hxz⟩ := TransGen.tail'_iff.mp
        ((reflTransGen_iff_eq_or_transGen.mp huw).resolve_left (Ne.symm huz))
      have hxy : x = y := hR.isRootedForest.eq_of_adj_right hxz hyz
      subst x
      exact ih hux

private lemma rootedTree_exists_leaf_reachable {W : Type*} [Fintype W] {R : Digraph W}
    (hR : R.IsRootedTree) (v : W) :
    ∃ w ∈ networkLeaves R, ReflTransGen R.Adj v w := by
  obtain ⟨w, hwsink, hvw⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen hR.isAcyclic v
  refine ⟨w, ?_, hvw⟩
  by_cases hcard : Fintype.card W = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one hcard]
    exact Set.mem_univ w
  · rw [mem_networkLeaves_iff_of_card_ne_one hcard]
    refine ⟨?_, Digraph.isSink_iff_outDegree_eq_zero.mp hwsink⟩
    have hle1 : R.inDegree w ≤ 1 := hR.isRootedForest.inDegree_le_one w
    by_cases h0 : R.inDegree w = 0
    · exfalso
      have : Nonempty W := ⟨v⟩
      obtain ⟨r, hr_root, _⟩ := hR.existsUnique_root
      have hrw : r = w := by
        rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 w) with h_eq | htr_w
        · exact h_eq.symm
        · exfalso
          obtain ⟨p, _, hpw⟩ := TransGen.tail'_iff.mp htr_w
          have hpos : 0 < R.inDegree w := Digraph.inDegree_pos_iff.mpr ⟨p, hpw⟩
          omega
      subst hrw
      have hcard_le : Fintype.card W ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        have ha : r = a := by
          rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 a) with h_eq | htr
          · exact h_eq.symm
          · obtain ⟨z, hrz, _⟩ := TransGen.head'_iff.mp htr
            exact (hwsink z hrz).elim
        have hb : r = b := by
          rcases reflTransGen_iff_eq_or_transGen.mp (hr_root.2 b) with h_eq | htr
          · exact h_eq.symm
          · obtain ⟨z, hrz, _⟩ := TransGen.head'_iff.mp htr
            exact (hwsink z hrz).elim
        exact ha.symm.trans hb
      have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    · omega

/-- Every finite binary tree `T` without subdivision nodes satisfies `|V(T)| + 1 = 2 |L(T)|`
(hence `1 ≤ |L(T)|` and `|V(T)| ≤ 2 |L(T)|`, justifying `|V(T)| ∈ O(|𝒮|)` in Theorem 8). -/
theorem binaryTree_card_verts_add_one_eq_two_mul_leaves
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T) :
    Fintype.card V + 1 = 2 * (networkLeaves T).ncard := by
  classical
  by_cases hcard1 : Fintype.card V = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one hcard1, Set.ncard_univ, Nat.card_eq_fintype_card,
      hcard1]
  · have harc : T.arcCount + 1 = Fintype.card V :=
      hT.isRootedTree.isOrientedTree.arcCount_add_one_eq_card
    have hsum : ∑ u : V, T.outDegree u = T.arcCount := Digraph.sum_outDegree_eq_arcCount T
    have hout_deg : ∀ u : V, T.outDegree u = if u ∈ networkLeaves T then 0 else 2 := by
      intro u
      by_cases hu_leaf : u ∈ networkLeaves T
      · rw [ite_eq_left hu_leaf]
        exact ((mem_networkLeaves_iff_of_card_ne_one hcard1).mp hu_leaf).2
      · rw [ite_eq_right hu_leaf]
        rw [mem_networkLeaves_iff_of_card_ne_one hcard1] at hu_leaf
        have hnosub := hasNoSubdivisionNodes_iff.mp hT_noSub u
        have hin_le := hT.isRootedTree.isRootedForest.inDegree_le_one u
        rcases hT.1.2 with h1 | ⟨_, hdeg⟩
        · exact (hcard1 h1).elim
        · rcases hdeg u with h0 | h1 | h2 | h3 | h4
          · exact h0.2
          · exact (hu_leaf h1).elim
          · exact h2.2
          · omega
          · exact (hnosub h4).elim
    let Lf : Finset V := Finset.univ.filter fun u : V ↦ u ∈ networkLeaves T
    let If : Finset V := Finset.univ.filter fun u : V ↦ u ∉ networkLeaves T
    have hpart : Lf.card + If.card = Fintype.card V := by
      simpa [Lf, If] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (fun u : V ↦ u ∈ networkLeaves T)
    have hsum_eq : ∑ u : V, T.outDegree u = 2 * If.card := by
      calc
        ∑ u : V, T.outDegree u
            = ∑ u : V, (if u ∈ networkLeaves T then 0 else 2) :=
              Finset.sum_congr rfl fun u _ ↦ hout_deg u
        _ = ∑ u ∈ If, 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases h : u ∈ networkLeaves T
              · simp [h]
              · simp [h]
        _ = 2 * If.card := by
              simp [Nat.mul_comm]
    have hLf_ncard : Lf.card = (networkLeaves T).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp [Lf]
    omega

omit [Fintype C] in
/-- In any finite binary tree `T`, the first-appearance nodes of any character `c` have pairwise
disjoint leaf-descendant subtrees and therefore satisfy `|A_c| ≤ |L(T)|` (Theorem 8, line 759). -/
theorem firstAppearanceFinset_card_le_leaves
    {T : Digraph V} (hT : IsBinaryTree T) (lam : CharLabeling V C) (c : C) :
    (firstAppearanceFinset T lam c).card ≤ (networkLeaves T).ncard := by
  classical
  let Ac := firstAppearanceFinset T lam c
  have hex : ∀ a : V, ∃ w ∈ networkLeaves T, ReflTransGen T.Adj a w :=
    rootedTree_exists_leaf_reachable hT.isRootedTree
  let leafOf : V → V := fun a ↦ (hex a).choose
  have hleaf_mem : ∀ a : V, leafOf a ∈ networkLeaves T := fun a ↦ (hex a).choose_spec.1
  have hleaf_reach : ∀ a : V, ReflTransGen T.Adj a (leafOf a) := fun a ↦ (hex a).choose_spec.2
  have hinj : Set.InjOn leafOf Ac := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hfa₁ := mem_firstAppearanceFinset_iff.mp ha₁
    have hfa₂ := mem_firstAppearanceFinset_iff.mp ha₂
    have hr₁ : ReflTransGen T.Adj a₁ (leafOf a₁) := hleaf_reach a₁
    have hr₂ : ReflTransGen T.Adj a₂ (leafOf a₁) := heq ▸ hleaf_reach a₂
    have hcomp := rootedTree_comparable_of_common_descendant hT.isRootedTree hr₁ hr₂
    have hincomp := firstAppearance_pairwise_incomparable hT.isRootedTree.isRootedForest
      hfa₁ hfa₂ hne
    rcases hcomp with h12 | h21
    · exact hincomp.1 h12
    · exact hincomp.2 h21
  have hsub : ((Ac.image leafOf : Finset V) : Set V) ⊆ networkLeaves T := by
    rintro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨a, _, rfl⟩ := hw
    exact hleaf_mem a
  calc
    Ac.card = (Ac.image leafOf).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((Ac.image leafOf : Finset V) : Set V).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (networkLeaves T).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

end GreedyCompletionComplexity

section GreedyCompletionMain

/-- Decidability instance for the total order induced by `timeOrder`. -/
noncomputable local instance instDecidableRelTimeOrder' {n : ℕ} (τ : Fin n → ℝ) :
    DecidableRel (timeOrder τ) := fun x y ↦
  inferInstanceAs (Decidable (τ y < τ x ∨ (τ y = τ x ∧ x ≤ y)))

local instance instIsTransTimeOrder' {n : ℕ} (τ : Fin n → ℝ) :
    IsTrans (Fin n) (timeOrder τ) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨e1, l1⟩ <;> rcases hyz with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩

local instance instStdAntisymmTimeOrder' {n : ℕ} (τ : Fin n → ℝ) :
    Std.Antisymm (timeOrder τ) where
  antisymm x y hxy hyx := by
    rcases hxy with h1 | ⟨e1, l1⟩ <;> rcases hyx with h2 | ⟨_, l2⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm l1 l2

local instance instStdTotalTimeOrder' {n : ℕ} (τ : Fin n → ℝ) :
    Std.Total (timeOrder τ) where
  total x y := by
    rcases lt_trichotomy (τ y) (τ x) with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h2, hxy⟩)
      · exact Or.inr (Or.inr ⟨h2.symm, hyx⟩)
    · exact Or.inr (Or.inl h3)

/-- Inner loop of Algorithm 2 (`\label{alg:greedy}`, lines 624–643) over the remaining
time-sorted first-appearance nodes `rem` of character `c`. -/
private lemma greedyInnerLoop {V C : Type*} [Fintype V] [DecidableEq C]
    {T : Digraph V} {lam : CharLabeling V C} {n : ℕ}
    (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
    (done : Finset C) (c : C)
    (hc_not_done : c ∉ done) :
    ∀ (rem : List (Fin n)) (m : ℕ) (Gm : TreeBasedNetwork (Fin m)) (τm : Fin m → ℝ)
      (lm : CharLabeling (Fin m) C) (embm : V → Fin m) (rc aprev : Fin m)
      (lift : Fin n → Fin m),
      IsTimeConsistentMap Gm τm →
      (∀ u ∈ networkLeaves Gm.support, τm u = 0) →
      (∀ u : Fin m, 0 ≤ τm u) →
      IsBaseTreeEmbedding T Gm embm →
      (∀ v : V, lm (embm v) = lam v) →
      IsNoLoss Gm.support lm →
      (∀ d ∈ done, HasUniqueOrigin Gm.digraph (charVerts lm d)) →
      (∀ d ∉ insert c done, ∀ u : Fin m,
        d ∈ lm u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen Gm.support.Adj (embm v) u) →
      Function.Injective lift →
      (∀ x : Fin n, x ∈ networkLeaves G.support ↔ lift x ∈ networkLeaves Gm.support) →
      (∀ x : Fin n, τm (lift x) = τ x) →
      (hrc : c ∈ lm rc) →
      (haprev : IsFirstAppearance Gm.support lm c aprev) →
      ReflTransGen (Gm.digraph.induce (charVerts lm c)).Adj
        ⟨rc, hrc⟩ ⟨aprev, haprev.mem_self⟩ →
      (rc = aprev ∨ ∀ x ∈ rem, τm (lift x) < τm aprev) →
      (∀ x ∈ rem, IsFirstAppearance Gm.support lm c (lift x)) →
      (∀ x ∈ rem, lift x ≠ aprev) →
      (∀ x ∈ rem, τm (lift x) ≤ τm aprev) →
      rem.Nodup →
      rem.Pairwise (timeOrder τ) →
      (∀ u : Fin m, ∀ hu : c ∈ lm u,
        ReflTransGen (Gm.digraph.induce (charVerts lm c)).Adj ⟨rc, hrc⟩ ⟨u, hu⟩ ∨
        ∃ x ∈ rem, ReflTransGen Gm.support.Adj (lift x) u) →
      ∃ (m' : ℕ) (Gm' : TreeBasedNetwork (Fin m')) (τm' : Fin m' → ℝ)
        (lm' : CharLabeling (Fin m') C) (embm' : V → Fin m'),
        IsTimeConsistentMap Gm' τm' ∧
        (∀ u ∈ networkLeaves Gm'.support, τm' u = 0) ∧
        (∀ u : Fin m', 0 ≤ τm' u) ∧
        IsBaseTreeEmbedding T Gm' embm' ∧
        (∀ v : V, lm' (embm' v) = lam v) ∧
        IsNoLoss Gm'.support lm' ∧
        (∀ d ∈ insert c done, HasUniqueOrigin Gm'.digraph (charVerts lm' d)) ∧
        (∀ d ∉ insert c done, ∀ u : Fin m',
          d ∈ lm' u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen Gm'.support.Adj (embm' v) u) ∧
        Gm'.transfer.arcCount ≤ Gm.transfer.arcCount + rem.length := by
  classical
  intro rem
  induction rem with
  | nil =>
    intro m Gm τm lm embm rc aprev lift hτm hleaf0m hnonnegm hbasem hpresm hnoLossm
      hdonem hremm _ _ _ hrc _ _ _ _ _ _ _ _ hcovm
    refine ⟨m, Gm, τm, lm, embm, hτm, hleaf0m, hnonnegm, hbasem, hpresm, hnoLossm, ?_, ?_,
      by simp⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with hdc | hd_old
      · rw [hdc]
        refine ⟨rc, ⟨hrc, fun u hu ↦ ?_⟩, fun r' ⟨hr'_mem, hr'_reach⟩ ↦ ?_⟩
        · rcases hcovm u hu with hpath | ⟨_, hmem_nil, _⟩
          · exact hpath
          · cases hmem_nil
        · have hto_rc := hr'_reach rc hrc
          rcases reflTransGen_iff_eq_or_transGen.mp hto_rc with heq | htr
          · exact (congrArg Subtype.val heq).symm
          · have hfrom_rc := hcovm r' hr'_mem
            rcases hfrom_rc with hpath_r' | ⟨_, hmem_nil, _⟩
            · have hcyc_ind : TransGen (Gm.digraph.induce (charVerts lm c)).Adj
                  ⟨rc, hrc⟩ ⟨rc, hrc⟩ := by
                rcases reflTransGen_iff_eq_or_transGen.mp hpath_r' with heq_ab | htr_ab
                · exact heq_ab ▸ htr
                · exact htr_ab.trans htr
              have hcyc : TransGen Gm.digraph.Adj rc rc := by
                have hgen : ∀ a b : charVerts lm c,
                    TransGen (Gm.digraph.induce (charVerts lm c)).Adj a b →
                    TransGen Gm.digraph.Adj a.1 b.1 := by
                  intro a b hab
                  induction hab with
                  | single h => rw [Digraph.induce_adj] at h; exact TransGen.single h
                  | @tail _ _ _ hbc ih => rw [Digraph.induce_adj] at hbc; exact ih.tail hbc
                exact hgen _ _ hcyc_ind
              exact (Gm.isBinaryNetwork_digraph.isAcyclic rc hcyc).elim
            · cases hmem_nil
      · exact hdonem d hd_old
    · exact hremm
  | cons a_next rem' ih =>
    intro m Gm τm lm embm rc aprev lift hτm hleaf0m hnonnegm hbasem hpresm hnoLossm
      hdonem hremm hlift_inj hlift_leaf hlift_time hrc haprev hrc_to_aprev hrc_eq_or_lt
      hrem_fa hrem_ne hrem_le hrem_nodup hrem_sorted hcovm
    have ha_next_fa := hrem_fa a_next (by simp)
    have ha_next_ne := hrem_ne a_next (by simp)
    have ha_next_le := hrem_le a_next (by simp)
    obtain ⟨a'₁, a'₂, w', w, ha'₁a₁, _, ha'₂a₂, ha'₂_not, hw'w, haprev_w,
      hw'_gt, hw_le, hne_edge, hcw, hw'_iff⟩ :=
      exists_subdivide_edge_of_firstAppearance hτm hleaf0m hnonnegm hnoLossm
        ha_next_ne.symm haprev ha_next_fa ha_next_le
    have ha'₂_gt : τm (lift a_next) < τm a'₂ := hτm.1 ha'₂a₂
    have hrc_eq_of_w : w = aprev → rc = aprev := by
      intro hweq
      rcases hrc_eq_or_lt with hrceq | hlt_all
      · exact hrceq
      · exfalso
        have h1 := hlt_all a_next (by simp)
        rw [hweq] at hw_le
        linarith
    obtain ⟨htc_s, hleaf0_s, hnonneg_s, hbase_s, hpres_s, hnoLoss_s, hdone_s, hrem_s,
      hfa_true_s, hfa_other_s, hrc_s, hlift_c_s, hrc_new_s⟩ :=
      subdivideGreedyStep_invariants Gm τm lm embm done c
        hτm hleaf0m hnonnegm hbasem hpresm hnoLossm hdonem hremm hc_not_done
        hrc haprev ha_next_fa ha'₁a₁ ha'₂a₂ ha'₂_not hw'w haprev_w
        hw'_gt hw_le ha'₂_gt hne_edge hcw hw'_iff hrc_eq_of_w hrc_to_aprev
    let G_sub := subdivideNetwork Gm τm hτm hw'w ha'₂a₂ hne_edge hw'_gt hw_le ha'₂_gt
    let τ_sub : Fin m ⊕ Bool → ℝ := fun p ↦
      match p with
      | .inl x => τm x
      | .inr _ => (min (τm w') (τm a'₂) + τm (lift a_next)) / 2
    let l_sub : CharLabeling (Fin m ⊕ Bool) C := fun p ↦
      match p with
      | .inl x => lm x
      | .inr false => ((lm w ∩ lm w') ∪ {c} : Finset C)
      | .inr true => ((lm a'₂ ∩ lm (lift a_next)) ∪ {c} : Finset C)
    let rc_sub : Fin m ⊕ Bool := if w' = a'₁ then .inr false else .inl rc
    let m_next := Fintype.card (Fin m ⊕ Bool)
    let e_sub : (Fin m ⊕ Bool) ≃ Fin m_next := Fintype.equivFin (Fin m ⊕ Bool)
    let Gm_next := transportTreeBasedNetwork G_sub e_sub
    let τm_next : Fin m_next → ℝ := fun i ↦ τ_sub (e_sub.symm i)
    let lm_next : CharLabeling (Fin m_next) C := fun i ↦ l_sub (e_sub.symm i)
    let embm_next : V → Fin m_next := fun v ↦ e_sub (.inl (embm v))
    let lift_next : Fin n → Fin m_next := fun x ↦ e_sub (.inl (lift x))
    let rc_next : Fin m_next := e_sub rc_sub
    let aprev_next : Fin m_next := e_sub (.inr true)
    have hcard_sub_ne1 : Fintype.card (Fin m ⊕ Bool) ≠ 1 := by
      simp only [Fintype.card_sum, Fintype.card_bool]; omega
    have hleaf_sub_inl : ∀ x : Fin m,
        (.inl x : Fin m ⊕ Bool) ∈ networkLeaves G_sub.support ↔
          x ∈ networkLeaves Gm.support := by
      intro x
      have hcardm_ne1 : Fintype.card (Fin m) ≠ 1 := by
        intro h1
        have hsub : Subsingleton (Fin m) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact Gm.isRootedTree_support.isAcyclic.isLoopless w'
          (Subsingleton.elim w w' ▸ hw'w)
      rw [mem_networkLeaves_iff_of_card_ne_one hcard_sub_ne1,
        mem_networkLeaves_iff_of_card_ne_one hcardm_ne1]
      change (subdivideSupport Gm.support w' w a'₂ (lift a_next)).inDegree (.inl x) = 1 ∧
        (subdivideSupport Gm.support w' w a'₂ (lift a_next)).outDegree (.inl x) = 0 ↔
        Gm.support.inDegree x = 1 ∧ Gm.support.outDegree x = 0
      rw [subdivideSupport_inDegree_inl Gm hw'w ha'₂a₂ hne_edge,
        subdivideSupport_outDegree_inl Gm hw'w ha'₂a₂ hne_edge]
    have hlift_path_next : ∀ a b : charVerts l_sub c,
        ReflTransGen (G_sub.digraph.induce (charVerts l_sub c)).Adj a b →
        ReflTransGen (Gm_next.digraph.induce (charVerts lm_next c)).Adj
          ⟨e_sub a.1, by simp only [mem_charVerts_iff, lm_next, e_sub.symm_apply_apply]; exact a.2⟩
          ⟨e_sub b.1, by
            simp only [mem_charVerts_iff, lm_next, e_sub.symm_apply_apply]; exact b.2⟩ := by
      intro a b hab
      induction hab with
      | refl => exact ReflTransGen.refl
      | @tail u v _ huv ih =>
        rw [Digraph.induce_adj] at huv
        refine ih.tail ?_
        rw [Digraph.induce_adj]
        change G_sub.digraph.Adj (e_sub.symm (e_sub u.1)) (e_sub.symm (e_sub v.1))
        rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]; exact huv
    have hrc_next_mem : c ∈ lm_next rc_next := by
      simp only [lm_next, rc_next, e_sub.symm_apply_apply]; exact hrc_s
    have haprev_next_fa : IsFirstAppearance Gm_next.support lm_next c aprev_next := by
      obtain ⟨⟨p, hp_adj, hp_not⟩, hp_desc⟩ := hfa_true_s
      refine ⟨⟨e_sub p, ?_, ?_⟩, ?_⟩
      · change G_sub.support.Adj (e_sub.symm (e_sub p)) (e_sub.symm aprev_next)
        rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]; exact hp_adj
      · simp only [lm_next, e_sub.symm_apply_apply]; exact hp_not
      · intro q hq
        rw [transport_support_reach_iff, e_sub.symm_apply_apply] at hq
        simp only [lm_next]
        exact hp_desc _ hq
    have hrc_to_aprev_next : ReflTransGen (Gm_next.digraph.induce (charVerts lm_next c)).Adj
        ⟨rc_next, hrc_next_mem⟩ ⟨aprev_next, haprev_next_fa.mem_self⟩ := by
      obtain ⟨ht_mem, hpath⟩ := hrc_new_s (.inr true) (Or.inr (Or.inl rfl))
      exact hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inr true, ht_mem⟩ hpath
    have hlt_rem' : ∀ x ∈ rem', τm_next (lift_next x) < τm_next aprev_next := by
      intro x hx
      simp only [τm_next, lift_next, aprev_next, e_sub.symm_apply_apply, τ_sub]
      have hx_le : τm (lift x) ≤ τm (lift a_next) := by
        rw [hlift_time x, hlift_time a_next]
        exact timeOrder_le ((List.pairwise_cons.mp hrem_sorted).1 x hx)
      have hmin_gt : τm (lift a_next) < min (τm w') (τm a'₂) := lt_min hw'_gt ha'₂_gt
      linarith
    obtain ⟨m_fin, Gm_fin, τm_fin, lm_fin, embm_fin,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      ih m_next Gm_next τm_next lm_next embm_next rc_next aprev_next lift_next
        ⟨fun _ _ h ↦ htc_s.1 h, fun _ _ h ↦ htc_s.2 h⟩
        (fun u hu ↦ by
          rw [transport_mem_leaves_iff] at hu
          exact hleaf0_s _ hu)
        (fun u ↦ hnonneg_s _)
        ⟨hbase_s.1, e_sub.injective.comp hbase_s.2.1,
          fun w₀ ↦ by
            have h1 := hbase_s.2.2.1 w₀
            change w₀ ∈ networkLeaves T ↔ .inl (embm w₀) ∈ networkLeaves G_sub.support at h1
            exact h1.trans ((transport_mem_leaves_iff G_sub e_sub (e_sub (.inl (embm w₀)))).trans
              (by rw [e_sub.symm_apply_apply])).symm,
          fun x y ↦ by
            have h1 := hbase_s.2.2.2.1 x y
            change ReflTransGen T.Adj x y ↔
              ReflTransGen G_sub.support.Adj (.inl (embm x)) (.inl (embm y)) at h1
            exact h1.trans ((transport_support_reach_iff G_sub e_sub
              (e_sub (.inl (embm x))) (e_sub (.inl (embm y)))).trans
              (by rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply])).symm,
          fun i hi ↦ by
            have hnot : e_sub.symm i ∉ Set.range (Sum.inl ∘ embm) := by
              rintro ⟨v, hv⟩
              exact hi ⟨v, by
                dsimp [embm_next]
                change e_sub ((Sum.inl ∘ embm) v) = i
                rw [hv, e_sub.apply_symm_apply]⟩
            have hsub := hbase_s.2.2.2.2 (e_sub.symm i) hnot
            rw [mem_subdivisionNodes_iff] at hsub ⊢
            have hinSet : Gm_next.support.inNeighborSet i =
                e_sub '' G_sub.support.inNeighborSet (e_sub.symm i) := by
              refine Set.Subset.antisymm ?_ ?_
              · intro x hx
                exact ⟨e_sub.symm x, hx, e_sub.apply_symm_apply x⟩
              · rintro _ ⟨u, hu, rfl⟩
                change G_sub.support.Adj (e_sub.symm (e_sub u)) (e_sub.symm i)
                rw [e_sub.symm_apply_apply]; exact hu
            have houtSet : Gm_next.support.outNeighborSet i =
                e_sub '' G_sub.support.outNeighborSet (e_sub.symm i) := by
              refine Set.Subset.antisymm ?_ ?_
              · intro x hx
                exact ⟨e_sub.symm x, hx, e_sub.apply_symm_apply x⟩
              · rintro _ ⟨u, hu, rfl⟩
                change G_sub.support.Adj (e_sub.symm i) (e_sub.symm (e_sub u))
                rw [e_sub.symm_apply_apply]; exact hu
            rw [Digraph.inDegree_def, Digraph.outDegree_def, hinSet, houtSet,
              Set.ncard_image_of_injective _ e_sub.injective,
              Set.ncard_image_of_injective _ e_sub.injective,
              ← Digraph.inDegree_def, ← Digraph.outDegree_def]
            exact hsub⟩
        (fun v ↦ by
          dsimp only [lm_next, embm_next]
          rw [e_sub.symm_apply_apply]
          exact hpres_s v)
        (fun _ _ h ↦ hnoLoss_s h)
        (fun d hd ↦ transport_hasUniqueOrigin e_sub (hdone_s d hd))
        (fun d hd u ↦ by
          dsimp only [lm_next, embm_next, Gm_next]
          refine (hrem_s d hd (e_sub.symm u)).trans
            (exists_congr fun v ↦ and_congr_right fun _ ↦ ?_)
          rw [transport_support_reach_iff, e_sub.symm_apply_apply])
        (e_sub.injective.comp (Sum.inl_injective.comp hlift_inj))
        (fun x ↦ (hlift_leaf x).trans
          ((hleaf_sub_inl (lift x)).symm.trans
            ((transport_mem_leaves_iff G_sub e_sub (lift_next x)).trans
              (by simp only [lift_next, e_sub.symm_apply_apply])).symm))
        (fun x ↦ by
          dsimp only [τm_next, lift_next, τ_sub]
          rw [e_sub.symm_apply_apply]
          exact hlift_time x)
        hrc_next_mem haprev_next_fa hrc_to_aprev_next (Or.inr hlt_rem')
        (fun x hx ↦ by
          have hx_ne_aprev : lift x ≠ aprev := hrem_ne x (List.mem_cons_of_mem _ hx)
          have hx_ne_anext : lift x ≠ lift a_next := by
            intro heq
            have hxa : x = a_next := hlift_inj heq
            subst hxa
            exact (List.nodup_cons.mp hrem_nodup).1 hx
          obtain ⟨⟨p, hp_adj, hp_not⟩, hp_desc⟩ := hfa_other_s (lift x)
            (hrem_fa x (List.mem_cons_of_mem _ hx)) hx_ne_aprev hx_ne_anext
          refine ⟨⟨e_sub p, ?_, ?_⟩, ?_⟩
          · change G_sub.support.Adj (e_sub.symm (e_sub p)) (e_sub.symm (lift_next x))
            rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]; exact hp_adj
          · simp only [lm_next, e_sub.symm_apply_apply]; exact hp_not
          · intro q hq
            rw [transport_support_reach_iff, e_sub.symm_apply_apply] at hq
            simp only [lm_next]
            exact hp_desc _ hq)
        (fun x _ h ↦ absurd (e_sub.injective h) (by simp))
        (fun x hx ↦ le_of_lt (hlt_rem' x hx))
        (List.nodup_cons.mp hrem_nodup).2
        (List.pairwise_cons.mp hrem_sorted).2
        (fun u hu ↦ by
          have hu' : c ∈ l_sub (e_sub.symm u) := hu
          cases hsymm : e_sub.symm u with
          | inl y =>
            have hy_mem : c ∈ lm y := by
              have h1 : c ∈ l_sub (.inl y) := hsymm ▸ hu'
              exact h1
            rcases hcovm y hy_mem with hpath_y | ⟨x, hx_mem, hx_reach⟩
            · left
              have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inl y, hy_mem⟩
                (hlift_c_s y hy_mem hpath_y)
              have heq_u : (⟨e_sub (.inl y), by
                  simp only [mem_charVerts_iff, lm_next, e_sub.symm_apply_apply]
                  exact hy_mem⟩ : charVerts lm_next c) = ⟨u, hu⟩ :=
                Subtype.ext (by dsimp only; rw [← hsymm, e_sub.apply_symm_apply])
              rwa [heq_u] at hp1
            · rcases List.mem_cons.mp hx_mem with rfl | hx_rem'
              · left
                obtain ⟨hmem_y, hpath_y⟩ := hrc_new_s (.inl y)
                  (Or.inr (Or.inr ⟨y, rfl, hx_reach⟩))
                have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inl y, hmem_y⟩ hpath_y
                have heq_u : (⟨e_sub (.inl y), by
                    simp only [mem_charVerts_iff, lm_next, e_sub.symm_apply_apply]
                    exact hmem_y⟩ : charVerts lm_next c) = ⟨u, hu⟩ :=
                  Subtype.ext (by dsimp only; rw [← hsymm, e_sub.apply_symm_apply])
                rwa [heq_u] at hp1
              · right
                refine ⟨x, hx_rem', ?_⟩
                rw [transport_support_reach_iff, hsymm]
                dsimp [lift_next]
                rw [e_sub.symm_apply_apply]
                exact reflTransGen_subdivideSupport_inl hx_reach
          | inr b =>
            left
            have hor : e_sub.symm u = .inr false ∨ e_sub.symm u = .inr true ∨
                ∃ y, e_sub.symm u = .inl y ∧ ReflTransGen Gm.support.Adj (lift a_next) y := by
              cases b
              · exact Or.inl hsymm
              · exact Or.inr (Or.inl hsymm)
            obtain ⟨hmem_b, hpath_b⟩ := hrc_new_s (e_sub.symm u) hor
            have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨e_sub.symm u, hmem_b⟩ hpath_b
            have heq_u : (⟨e_sub (e_sub.symm u), by
                rw [e_sub.apply_symm_apply]
                exact hu⟩ : charVerts lm_next c) = ⟨u, hu⟩ :=
              Subtype.ext (e_sub.apply_symm_apply u)
            rwa [heq_u] at hp1)
    refine ⟨m_fin, Gm_fin, τm_fin, lm_fin, embm_fin, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    have harc_step : Gm_next.transfer.arcCount = Gm.transfer.arcCount + 1 := by
      rw [transport_arcCount]
      exact arcCount_subdivideTransferGraph Gm.transfer
    simp only [List.length_cons] at *
    omega

/-- Theorem 8, combining Algorithm 2,
Lemma 6, and Lemma 7: given a finite binary
tree `T` without subdivision nodes, a leaf character map `leafChars`, and a no-loss pre-labeling
`λ` agreeing with `leafChars` on all leaves of `T` (with every character of `C` present in at
least one vertex), there exists a time-consistent tree-based network `G` with base tree `T`,
a `C`-labeling `l` preserving `λ` on `V(T)` and explaining `leafChars`, and at most
`∑ c, (|A_c| - 1)` transfer arcs. -/
theorem exists_greedy_tree_completion {V C : Type*} [Fintype V] [Fintype C]
    {T : Digraph V} (hT : IsBinaryTree T) (hT_noSub : HasNoSubdivisionNodes T)
    (leafChars : V → Finset C) (lam : CharLabeling V C)
    (hnoLoss : IsNoLoss T lam) (hagree : ∀ v ∈ networkLeaves T, lam v = leafChars v)
    (hnonempty_char : ∀ c : C, ∃ v : V, c ∈ lam v) :
    ∃ out : GreedyCompletionOutput V C,
      IsBaseTreeEmbedding T out.net out.baseEmb ∧
      IsTimeConsistentMap out.net out.timeMap ∧
      (∀ v : V, out.labeling (out.baseEmb v) = lam v) ∧
      (∀ leafChars' : Fin out.numVerts → Finset C,
        (∀ w ∈ networkLeaves T, leafChars' (out.baseEmb w) = leafChars w) →
        Explains out.net leafChars' out.labeling) ∧
      out.net.transfer.arcCount ≤ ∑ c : C, ((firstAppearanceFinset T lam c).card - 1) := by
  classical
  have hT_root : ∀ x : V, ReflTransGen T.Adj (networkRoot hT.1) x := by
    intro x
    obtain ⟨s, hs, hsx⟩ := Digraph.IsAcyclic.exists_isSource_reflTransGen hT.1.1 x
    have hs0 : T.inDegree s = 0 := Digraph.isSource_iff_inDegree_eq_zero.mp hs
    rwa [eq_networkRoot_of_inDegree_eq_zero hT.1 hs0] at hsx
  have hstep_full :
      ∀ {n : ℕ} (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ) (l : CharLabeling (Fin n) C)
        (emb : V → Fin n) (done : Finset C) (c : C),
        IsTimeConsistentMap G τ →
        (∀ u ∈ networkLeaves G.support, τ u = 0) →
        (∀ u : Fin n, 0 ≤ τ u) →
        IsBaseTreeEmbedding T G emb →
        (∀ v : V, l (emb v) = lam v) →
        IsNoLoss G.support l →
        (∀ d ∈ done, HasUniqueOrigin G.digraph (charVerts l d)) →
        (∀ d ∉ done, ∀ u : Fin n,
          d ∈ l u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G.support.Adj (emb v) u) →
        c ∉ done →
        ∃ (n' : ℕ) (G' : TreeBasedNetwork (Fin n')) (τ' : Fin n' → ℝ)
          (l' : CharLabeling (Fin n') C) (emb' : V → Fin n'),
          IsTimeConsistentMap G' τ' ∧
          (∀ u ∈ networkLeaves G'.support, τ' u = 0) ∧
          (∀ u : Fin n', 0 ≤ τ' u) ∧
          IsBaseTreeEmbedding T G' emb' ∧
          (∀ v : V, l' (emb' v) = lam v) ∧
          IsNoLoss G'.support l' ∧
          (∀ d ∈ insert c done, HasUniqueOrigin G'.digraph (charVerts l' d)) ∧
          (∀ d ∉ insert c done, ∀ u : Fin n',
            d ∈ l' u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G'.support.Adj (emb' v) u) ∧
          G'.transfer.arcCount ≤
            G.transfer.arcCount + ((firstAppearanceFinset T lam c).card - 1) := by
    intro n G τ l emb done c hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone hrem hc_not_done
    have hfa_card : (firstAppearanceFinset G.support l c).card =
        (firstAppearanceFinset T lam c).card := by
      have himg : firstAppearanceFinset G.support l c =
          (firstAppearanceFinset T lam c).image emb := by
        ext u
        simp only [mem_firstAppearanceFinset_iff, Finset.mem_image]
        constructor
        · intro hu
          obtain ⟨q, hqu, hq_not⟩ := hu.1
          obtain ⟨v, hcv, hvu⟩ := (hrem c hc_not_done u).mp hu.mem_self
          have hu_eq : u = emb v := by
            rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | htr
            · rfl
            · obtain ⟨p, hvp, hpu⟩ := TransGen.tail'_iff.mp htr
              have hcp : c ∈ l p := (hrem c hc_not_done p).mpr ⟨v, hcv, hvp⟩
              rw [G.isRootedTree_support.isRootedForest.eq_of_adj_right hpu hqu] at hcp
              exact (hq_not hcp).elim
          subst hu_eq
          refine ⟨v, ⟨?_, ?_⟩, rfl⟩
          · have hreach_r : ReflTransGen T.Adj (networkRoot hT.1) v := hT_root v
            rcases reflTransGen_iff_eq_or_transGen.mp hreach_r with heq | htr
            · exfalso
              have hroot_eq : emb v = networkRoot G.isBinaryNetwork_digraph := by
                apply eq_networkRoot_of_inDegree_eq_zero G.isBinaryNetwork_digraph
                by_contra hne0
                have hpos_sup : 0 < G.support.inDegree (emb v) :=
                  Digraph.inDegree_pos_iff.mpr ⟨q, hqu⟩
                obtain ⟨z, hzv⟩ := Digraph.inDegree_pos_iff.mp hpos_sup
                have hreach_z : ReflTransGen G.support.Adj
                    (networkRoot G.isBinaryNetwork_digraph) z :=
                  G.reflTransGen_support_networkRoot z
                have hnot_sub : networkRoot G.isBinaryNetwork_digraph ∉ Set.range emb := by
                  rintro ⟨w₀, hw₀⟩
                  have hvw₀ : ReflTransGen T.Adj v w₀ := heq ▸ hT_root w₀
                  have hw₀v : ReflTransGen T.Adj w₀ v :=
                    (hbase.2.2.2.1 w₀ v).mpr (hw₀ ▸ (hreach_z.tail hzv))
                  rcases reflTransGen_iff_eq_or_transGen.mp hw₀v with rfl | htr_w
                  · exact G.isRootedTree_support.isAcyclic z (TransGen.head' hzv (hw₀ ▸ hreach_z))
                  · rcases reflTransGen_iff_eq_or_transGen.mp hvw₀ with rfl | htr_vw
                    · exact hT.1.1 w₀ htr_w
                    · exact hT.1.1 w₀ (htr_w.trans htr_vw)
                have hsub := hbase.2.2.2.2 (networkRoot G.isBinaryNetwork_digraph) hnot_sub
                rw [mem_subdivisionNodes_iff] at hsub
                obtain ⟨p, hp⟩ := Digraph.inDegree_pos_iff.mp
                  (by omega : 0 < G.support.inDegree (networkRoot G.isBinaryNetwork_digraph))
                exact G.networkRoot_isSource_support p hp
              rw [hroot_eq] at hqu
              exact G.networkRoot_isSource_support q hqu
            · obtain ⟨v', _, hv'v⟩ := TransGen.tail'_iff.mp htr
              refine ⟨v', hv'v, fun hcv' ↦ ?_⟩
              have hreach_emb : ReflTransGen G.support.Adj (emb v') (emb v) :=
                (hbase.2.2.2.1 v' v).mp (ReflTransGen.single hv'v)
              rcases reflTransGen_iff_eq_or_transGen.mp hreach_emb with heq_emb | htr_emb
              · have hvv' : v = v' := hbase.2.1 heq_emb
                rw [hvv'] at hv'v
                exact hT.1.1 v' (TransGen.single hv'v)
              · obtain ⟨p, hp_reach, hp_adj⟩ := TransGen.tail'_iff.mp htr_emb
                have hcp : c ∈ l p := (hrem c hc_not_done p).mpr ⟨v', hcv', hp_reach⟩
                rw [G.isRootedTree_support.isRootedForest.eq_of_adj_right hp_adj hqu] at hcp
                exact hq_not hcp
          · intro w hvw
            rw [← hpres w]
            exact hnoLoss_G.subset_of_reflTransGen ((hbase.2.2.2.1 v w).mp hvw) hu.mem_self
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨v', hv'v, hcv'_not⟩ := hv.1
          have hdesc_G : ∀ w : Fin n, ReflTransGen G.support.Adj (emb v) w → c ∈ l w :=
            fun w hvw ↦ (hrem c hc_not_done w).mpr ⟨v, hv.mem_self, hvw⟩
          have hreach_r : ReflTransGen G.support.Adj
              (networkRoot G.isBinaryNetwork_digraph) (emb v) :=
            G.reflTransGen_support_networkRoot (emb v)
          rcases reflTransGen_iff_eq_or_transGen.mp hreach_r with heq | htr
          · exfalso
            have hv_root : v = networkRoot hT.1 := by
              apply eq_networkRoot_of_inDegree_eq_zero hT.1
              by_contra hne0
              have hpos : 0 < T.inDegree v := by omega
              obtain ⟨z, hzv⟩ := Digraph.inDegree_pos_iff.mp hpos
              have hreach_z : ReflTransGen T.Adj (networkRoot hT.1) z := hT_root z
              have hreach_emb : ReflTransGen G.support.Adj
                  (emb (networkRoot hT.1)) (emb v) :=
                (hbase.2.2.2.1 (networkRoot hT.1) v).mp (hreach_z.tail hzv)
              rcases reflTransGen_iff_eq_or_transGen.mp hreach_emb with heq_e | htr_e
              · exact hT.1.1 z (TransGen.head' hzv (hbase.2.1 heq_e ▸ hreach_z))
              · obtain ⟨p, _, hp_adj⟩ := TransGen.tail'_iff.mp htr_e
                rw [heq] at hp_adj
                exact G.networkRoot_isSource_support p hp_adj
            rw [hv_root] at hv'v
            exact (Digraph.isSource_iff_inDegree_eq_zero.mpr
              (inDegree_networkRoot hT.1)) v' hv'v
          · obtain ⟨p, _, hp_adj⟩ := TransGen.tail'_iff.mp htr
            refine ⟨⟨p, hp_adj, fun hcp ↦ ?_⟩, hdesc_G⟩
            obtain ⟨v₀, hcv₀, hv₀_p⟩ := (hrem c hc_not_done p).mp hcp
            have hv₀_v : ReflTransGen T.Adj v₀ v :=
              (hbase.2.2.2.1 v₀ v).mpr (hv₀_p.tail hp_adj)
            rcases reflTransGen_iff_eq_or_transGen.mp hv₀_v with rfl | htr_T
            · exact G.isRootedTree_support.isAcyclic p (TransGen.head' hp_adj hv₀_p)
            · obtain ⟨v₁, hv₀_v₁, hv₁v⟩ := TransGen.tail'_iff.mp htr_T
              have hcv₁ : c ∈ lam v₁ := hnoLoss.subset_of_reflTransGen hv₀_v₁ hcv₀
              rw [hT.isRootedTree.isRootedForest.eq_of_adj_right hv₁v hv'v] at hcv₁
              exact hcv'_not hcv₁
      rw [himg, Finset.card_image_of_injective _ hbase.2.1]
    let Xc : List (Fin n) := (firstAppearanceFinset G.support l c).sort (timeOrder τ)
    have hXc_nodup : Xc.Nodup := Finset.sort_nodup _ _
    have hXc_mem : ∀ x : Fin n, x ∈ Xc ↔ IsFirstAppearance G.support l c x := by
      intro x; simp [Xc, Finset.mem_sort, mem_firstAppearanceFinset_iff]
    have hXc_sorted : Xc.Pairwise (timeOrder τ) := Finset.pairwise_sort _ _
    have hXc_len : Xc.length = (firstAppearanceFinset T lam c).card := by
      rw [← hfa_card]; exact Finset.length_sort _
    cases hXc_eq : Xc with
    | nil =>
      obtain ⟨v₀, hcv₀⟩ := hnonempty_char c
      let Anc : Finset (Fin n) := Finset.univ.filter fun u ↦
        ReflTransGen G.support.Adj u (emb v₀) ∧ c ∈ l u
      have hemb_mem : emb v₀ ∈ Anc :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl,
          (hrem c hc_not_done (emb v₀)).mpr ⟨v₀, hcv₀, ReflTransGen.refl⟩⟩
      let depth : Fin n → ℕ := fun u ↦
        (Finset.univ.filter fun z ↦ ReflTransGen G.support.Adj z u).card
      obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image Anc depth ⟨emb v₀, hemb_mem⟩
      simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_mem
      have ha₀_root : a₀ = networkRoot G.isBinaryNetwork_digraph := by
        have hreach_r : ReflTransGen G.support.Adj (networkRoot G.isBinaryNetwork_digraph) a₀ :=
          G.reflTransGen_support_networkRoot a₀
        rcases reflTransGen_iff_eq_or_transGen.mp hreach_r with heq | htr
        · exact heq
        · exfalso
          obtain ⟨p, _, hpa₀⟩ := TransGen.tail'_iff.mp htr
          have hcp_not : c ∉ l p := by
            intro hcp
            have hp_mem : p ∈ Anc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ReflTransGen.head hpa₀ ha₀_mem.1, hcp⟩
            have hle_d := ha₀_min p hp_mem
            have hlt_d : depth p < depth a₀ := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                exact hz.tail hpa₀
              · intro heq_s
                have ha_in : a₀ ∈ Finset.univ.filter fun z ↦ ReflTransGen G.support.Adj z a₀ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
                rw [← heq_s] at ha_in
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
                exact G.isRootedTree_support.isAcyclic p (TransGen.head' hpa₀ ha_in)
            omega
          have ha₀_fa : IsFirstAppearance G.support l c a₀ :=
            ⟨⟨p, hpa₀, hcp_not⟩, fun w haw ↦ hnoLoss_G.subset_of_reflTransGen haw ha₀_mem.2⟩
          have ha₀_in : a₀ ∈ Xc := (hXc_mem a₀).mpr ha₀_fa
          rw [hXc_eq] at ha₀_in; cases ha₀_in
      refine ⟨n, G, τ, l, emb, hτ, hleaf0, hnonneg, hbase, hpres, hnoLoss_G, ?_, ?_, by omega⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with hdc | hd_old
        · rw [hdc]
          have ha₀_to : ∀ u : Fin n, ∀ hu : c ∈ l u,
              ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨a₀, ha₀_mem.2⟩ ⟨u, hu⟩ := by
            intro u _
            have hreach : ReflTransGen G.support.Adj a₀ u :=
              ha₀_root ▸ G.reflTransGen_support_networkRoot u
            induction hreach with
            | refl => exact ReflTransGen.refl
            | @tail x y hax hxy ih =>
              have hcx : c ∈ l x := hnoLoss_G.subset_of_reflTransGen hax ha₀_mem.2
              refine (ih hcx).tail ?_
              rw [Digraph.induce_adj]; exact Or.inl hxy
          refine ⟨a₀, ⟨ha₀_mem.2, ha₀_to⟩, fun r' ⟨hr'_mem, hr'_reach⟩ ↦ ?_⟩
          have hto_r := hr'_reach a₀ ha₀_mem.2
          rcases reflTransGen_iff_eq_or_transGen.mp hto_r with heq | htr
          · exact (congrArg Subtype.val heq).symm
          · have hfrom_a₀ := ha₀_to r' hr'_mem
            have hcyc_ind : TransGen (G.digraph.induce (charVerts l c)).Adj
                ⟨a₀, ha₀_mem.2⟩ ⟨a₀, ha₀_mem.2⟩ := by
              rcases reflTransGen_iff_eq_or_transGen.mp hfrom_a₀ with heq_ab | htr_ab
              · exact heq_ab ▸ htr
              · exact htr_ab.trans htr
            have hcyc : TransGen G.digraph.Adj a₀ a₀ := by
              have hgen : ∀ a b : charVerts l c,
                  TransGen (G.digraph.induce (charVerts l c)).Adj a b →
                  TransGen G.digraph.Adj a.1 b.1 := by
                intro a b hab
                induction hab with
                | single h => rw [Digraph.induce_adj] at h; exact TransGen.single h
                | @tail _ _ _ hbc ih => rw [Digraph.induce_adj] at hbc; exact ih.tail hbc
              exact hgen _ _ hcyc_ind
            exact (G.isBinaryNetwork_digraph.isAcyclic a₀ hcyc).elim
        · exact hdone d hd_old
      · intro d hd_not u
        exact hrem d (fun h ↦ hd_not (Finset.mem_insert_of_mem h)) u
    | cons a₁ tail =>
      rw [hXc_eq] at hXc_nodup hXc_mem hXc_sorted hXc_len
      have ha₁_fa : IsFirstAppearance G.support l c a₁ := (hXc_mem a₁).mp (by simp)
      have htail_fa : ∀ x ∈ tail, IsFirstAppearance G.support l c x :=
        fun x hx ↦ (hXc_mem x).mp (by simp [hx])
      have htail_ne_a₁ : ∀ x ∈ tail, x ≠ a₁ := by
        intro x hx hxa; subst hxa; exact (List.nodup_cons.mp hXc_nodup).1 hx
      have htail_le_a₁ : ∀ x ∈ tail, τ x ≤ τ a₁ :=
        fun x hx ↦ timeOrder_le ((List.pairwise_cons.mp hXc_sorted).1 x hx)
      have htail_sorted : tail.Pairwise (timeOrder τ) := (List.pairwise_cons.mp hXc_sorted).2
      have htail_nodup : tail.Nodup := (List.nodup_cons.mp hXc_nodup).2
      have hcover_c : ∀ u : Fin n, c ∈ l u →
          ReflTransGen G.support.Adj a₁ u ∨ ∃ x ∈ tail, ReflTransGen G.support.Adj x u := by
        intro u hcu
        obtain ⟨v, hcv, hvu⟩ := (hrem c hc_not_done u).mp hcu
        let Anc : Finset (Fin n) := Finset.univ.filter fun z ↦
          ReflTransGen G.support.Adj z (emb v) ∧ c ∈ l z
        have hemb_mem : emb v ∈ Anc :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl,
            (hrem c hc_not_done (emb v)).mpr ⟨v, hcv, ReflTransGen.refl⟩⟩
        let depth : Fin n → ℕ := fun z ↦
          (Finset.univ.filter fun w ↦ ReflTransGen G.support.Adj w z).card
        obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image Anc depth ⟨emb v, hemb_mem⟩
        simp only [Anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
        have ha_fa : IsFirstAppearance G.support l c a := by
          have hreach_r : ReflTransGen G.support.Adj (networkRoot G.isBinaryNetwork_digraph) a :=
            G.reflTransGen_support_networkRoot a
          rcases reflTransGen_iff_eq_or_transGen.mp hreach_r with heq | htr
          · exfalso
            obtain ⟨p, _, hp_not⟩ := ha₁_fa.1
            have hcp : c ∈ l p := hnoLoss_G.subset_of_reflTransGen
              (heq ▸ G.reflTransGen_support_networkRoot p) ha_mem.2
            exact hp_not hcp
          · obtain ⟨p, _, hpa⟩ := TransGen.tail'_iff.mp htr
            refine ⟨⟨p, hpa, ?_⟩, fun w haw ↦ hnoLoss_G.subset_of_reflTransGen haw ha_mem.2⟩
            intro hcp
            have hp_mem : p ∈ Anc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ReflTransGen.head hpa ha_mem.1, hcp⟩
            have hle_d := ha_min p hp_mem
            have hlt_d : depth p < depth a := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                exact hz.tail hpa
              · intro heq_s
                have ha_in : a ∈ Finset.univ.filter fun z ↦ ReflTransGen G.support.Adj z a :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
                rw [← heq_s] at ha_in
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
                exact G.isRootedTree_support.isAcyclic p (TransGen.head' hpa ha_in)
            omega
        have ha_in_Xc : a ∈ a₁ :: tail := (hXc_mem a).mpr ha_fa
        have hau : ReflTransGen G.support.Adj a u := ha_mem.1.trans hvu
        rcases List.mem_cons.mp ha_in_Xc with rfl | ha_tail
        · exact Or.inl hau
        · exact Or.inr ⟨a, ha_tail, hau⟩
      have htail_len : tail.length = (firstAppearanceFinset T lam c).card - 1 := by
        simp only [List.length_cons] at hXc_len
        omega
      obtain ⟨n', G', τ', l', emb', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        greedyInnerLoop G τ done c hc_not_done
          tail n G τ l emb a₁ a₁ id hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone
          (fun d hd u ↦ hrem d (fun h ↦ hd (Finset.mem_insert_of_mem h)) u)
          Function.injective_id (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) ha₁_fa.mem_self ha₁_fa
          ReflTransGen.refl (Or.inl rfl) htail_fa htail_ne_a₁ htail_le_a₁ htail_nodup htail_sorted
          (fun u hu ↦ by
            rcases hcover_c u hu with ha₁u | ⟨x, hx_mem, hxu⟩
            · left
              induction ha₁u with
              | refl => exact ReflTransGen.refl
              | @tail d e had hde ih =>
                have hcd : c ∈ l d := hnoLoss_G.subset_of_reflTransGen had ha₁_fa.mem_self
                refine (ih hcd).tail ?_
                rw [Digraph.induce_adj]; exact Or.inl hde
            · exact Or.inr ⟨x, hx_mem, hxu⟩)
      rw [htail_len] at h9
      exact ⟨n', G', τ', l', emb', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have houter : ∀ done : Finset C,
      ∃ (n : ℕ) (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
        (l : CharLabeling (Fin n) C) (emb : V → Fin n),
        IsTimeConsistentMap G τ ∧
        (∀ u ∈ networkLeaves G.support, τ u = 0) ∧
        (∀ u : Fin n, 0 ≤ τ u) ∧
        IsBaseTreeEmbedding T G emb ∧
        (∀ v : V, l (emb v) = lam v) ∧
        IsNoLoss G.support l ∧
        (∀ d ∈ done, HasUniqueOrigin G.digraph (charVerts l d)) ∧
        (∀ d ∉ done, ∀ u : Fin n,
          d ∈ l u ↔ ∃ v : V, d ∈ lam v ∧ ReflTransGen G.support.Adj (emb v) u) ∧
        G.transfer.arcCount ≤ ∑ d ∈ done, ((firstAppearanceFinset T lam d).card - 1) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      let n₀ := Fintype.card V
      let e : V ≃ Fin n₀ := Fintype.equivFin V
      let G_raw : TreeBasedNetwork V := {
        support := T
        transfer := ⊥
        disjoint_edges := disjoint_bot_right
        isBinaryNetwork_digraph := by simpa [sup_bot_eq] using hT.1
        no_subdivision_digraph := by simpa [sup_bot_eq] using hT_noSub
        isRootedTree_support := hT.isRootedTree
        leaves_eq := by simp }
      obtain ⟨τ_T, hτ_adj, hτ_leaf, hτ_nn⟩ := exists_leafZero_timeMap hT
      let G₀ := transportTreeBasedNetwork G_raw e
      let τ₀ : Fin n₀ → ℝ := fun i ↦ τ_T (e.symm i)
      let l₀ : CharLabeling (Fin n₀) C := fun i ↦ lam (e.symm i)
      refine ⟨n₀, G₀, τ₀, l₀, e,
        ⟨fun _ _ h ↦ hτ_adj h, fun _ _ h ↦ h.elim⟩,
        fun u hu ↦ by
          rw [transport_mem_leaves_iff] at hu
          exact hτ_leaf _ hu,
        fun u ↦ hτ_nn _,
        ⟨hT, e.injective,
          fun w ↦ ((transport_mem_leaves_iff G_raw e (e w)).trans
            (by rw [e.symm_apply_apply])).symm,
          fun x y ↦ ((transport_support_reach_iff G_raw e (e x) (e y)).trans
            (by rw [e.symm_apply_apply, e.symm_apply_apply])).symm,
          fun i hi ↦ (hi ⟨e.symm i, e.apply_symm_apply i⟩).elim⟩,
        fun v ↦ by simp only [l₀, e.symm_apply_apply],
        fun _ _ h ↦ hnoLoss h,
        fun _ hd ↦ (Finset.notMem_empty _ hd).elim,
        fun d _ u ↦ by
          dsimp only [l₀]
          refine ⟨fun hdu ↦ ⟨e.symm u, hdu, by rw [e.apply_symm_apply]⟩,
            fun ⟨v, hdv, hvu⟩ ↦ ?_⟩
          rw [transport_support_reach_iff, e.symm_apply_apply] at hvu
          exact hnoLoss.subset_of_reflTransGen hvu hdv,
        by
          rw [Finset.sum_empty, transport_arcCount, Digraph.arcCount_def]
          simp [G_raw, Digraph.arcSet_def]⟩
    | @insert c done hc ih =>
      obtain ⟨n, G, τ, l, emb, hτ, hleaf0, hnonneg, hbase, hpres,
        hnoLoss_G, hdone, hrem, harc⟩ := ih
      obtain ⟨n', G', τ', l', emb', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        hstep_full G τ l emb done c hτ hleaf0 hnonneg hbase hpres hnoLoss_G hdone hrem hc
      refine ⟨n', G', τ', l', emb', h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
      rw [Finset.sum_insert hc]
      omega
  obtain ⟨n_fin, G_fin, τ_fin, l_fin, emb_fin,
    hτ_fin, _, _, hbase_fin, hpres_fin, hnoLoss_fin, hdone_fin, _, harc_fin⟩ := houter Finset.univ
  refine ⟨⟨n_fin, G_fin, l_fin, τ_fin, emb_fin⟩, hbase_fin, hτ_fin, hpres_fin, ?_, harc_fin⟩
  intro leafChars' hleaf_match
  refine ⟨?_, hnoLoss_fin, fun c ↦ hdone_fin c (Finset.mem_univ c)⟩
  intro u hu
  rw [← G_fin.leaves_eq] at hu
  have hu_range : u ∈ Set.range emb_fin := by
    by_contra hnot
    have hsub := hbase_fin.2.2.2.2 u hnot
    rw [mem_subdivisionNodes_iff] at hsub
    by_cases hcard1 : Fintype.card (Fin n_fin) = 1
    · have hsub1 : Subsingleton (Fin n_fin) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      let r₀ : V := networkRoot hT.1
      exact hnot ⟨r₀, Subsingleton.elim _ _⟩
    · rw [mem_networkLeaves_iff_of_card_ne_one hcard1] at hu
      omega
  obtain ⟨w, rfl⟩ := hu_range
  have hw_leaf : w ∈ networkLeaves T := (hbase_fin.2.2.1 w).mpr hu
  dsimp only
  rw [hpres_fin w, hagree w hw_leaf, hleaf_match w hw_leaf]

end GreedyCompletionMain

end Papers.arxiv_2312_02962
