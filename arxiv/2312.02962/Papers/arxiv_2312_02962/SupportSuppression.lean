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

public import PaperLib.Combinatorics.Digraph.InTree
public import Papers.arxiv_2312_02962.Defs

/-!
# Canonical Support-Tree Subdivision Suppression for Tree-Based Networks

Constructs the suppressed binary phylogenetic tree `suppressedTree G` directly from the support
tree `G.support` of any finite tree-based network `G : TreeBasedNetwork W` by contracting maximal
chains outside `keptFinset G = {v | G.support.outDegree v = 2 ∨ v ∈ networkLeaves G.support}`.

This eliminates external base-tree hypotheses in Lemma 12 (`ptn_reconstruction_lower_bound`) and
establishes that every time-consistent tree-based network canonically admits `suppressedTree G` as
its base tree (`IsBaseTreeOf (suppressedTree G) G`).

## Main declarations

- `Papers.arxiv_2312_02962.keptFinset`, `Papers.arxiv_2312_02962.KeptVerts`
- `Papers.arxiv_2312_02962.suppressedTree`
- `Papers.arxiv_2312_02962.suppressedTree_isBinaryTree`
- `Papers.arxiv_2312_02962.suppressedTree_hasNoSubdivisionNodes`
- `Papers.arxiv_2312_02962.suppressedTree_mem_leaves_iff`
- `Papers.arxiv_2312_02962.suppressedTree_reflTransGen_iff`
- `Papers.arxiv_2312_02962.support_outDegree_le_one_of_notMem_range_kept`
- `Papers.arxiv_2312_02962.isBaseTreeEmbedding_suppressedTree_of_isTimeConsistent`
- `Papers.arxiv_2312_02962.isBaseTreeOf_suppressedTree_of_isTimeConsistent`
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section SupportSuppression

variable {W : Type*} [Fintype W]

/-- Vertices of `G.support` retained when suppressing degree-1 chains: binary branching vertices
(`outDegree = 2`) together with support leaves (`networkLeaves G.support`). -/
noncomputable def keptFinset (G : TreeBasedNetwork W) : Finset W :=
  @Finset.filter W (fun v ↦ G.support.outDegree v = 2 ∨ v ∈ networkLeaves G.support)
    (Classical.decPred _) Finset.univ

/-- Subtype of retained vertices `{v : W // v ∈ keptFinset G}` of `G.support`. -/
abbrev KeptVerts (G : TreeBasedNetwork W) : Type _ := {v : W // v ∈ keptFinset G}

/-- Membership characterization for `keptFinset G`. -/
@[grind =]
theorem mem_keptFinset_iff {G : TreeBasedNetwork W} {v : W} :
    v ∈ keptFinset G ↔ G.support.outDegree v = 2 ∨ v ∈ networkLeaves G.support := by
  classical
  simp [keptFinset]

/-- The binary phylogenetic tree obtained from `G.support` by suppressing all vertices outside
`keptFinset G`: `(u, v)` is an arc iff `v` is a proper support-tree descendant of `u` with no
intermediate vertex in `keptFinset G`. -/
def suppressedTree (G : TreeBasedNetwork W) : Digraph (KeptVerts G) where
  Adj u v :=
    TransGen G.support.Adj u.1 v.1 ∧
      ∀ z : W, TransGen G.support.Adj u.1 z → TransGen G.support.Adj z v.1 → z ∉ keptFinset G

private lemma support_outDegree_le_two (G : TreeBasedNetwork W) (v : W) :
    G.support.outDegree v ≤ 2 := by
  have hsub : G.support.outNeighborSet v ⊆ (G.support ⊔ G.transfer).outNeighborSet v :=
    fun _ hw ↦ Or.inl hw
  have hle : G.support.outDegree v ≤ (G.support ⊔ G.transfer).outDegree v := by
    rw [Digraph.outDegree_def, Digraph.outDegree_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdig : (G.support ⊔ G.transfer).outDegree v ≤ 2 := by
    rcases G.isBinaryNetwork_digraph.2 with hcard | ⟨_, hdeg⟩
    · have hsub1 : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      have hout0 : (G.support ⊔ G.transfer).outDegree v = 0 :=
        Digraph.isSink_iff_outDegree_eq_zero.mp fun x hx ↦
          G.isBinaryNetwork_digraph.1.isLoopless v (Subsingleton.elim x v ▸ hx)
      omega
    · rcases hdeg v with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
  omega

private lemma support_outDegree_le_one_of_notMem (G : TreeBasedNetwork W) {v : W}
    (hv : v ∉ keptFinset G) : G.support.outDegree v ≤ 1 := by
  rw [mem_keptFinset_iff] at hv
  have hle2 := support_outDegree_le_two G v
  omega

/-- Every vertex of `G` outside the range of `Subtype.val : KeptVerts G → W` has out-degree at most
`1` in `G.support`. -/
theorem support_outDegree_le_one_of_notMem_range_kept (G : TreeBasedNetwork W) (v : W)
    (hv : v ∉ Set.range (Subtype.val : KeptVerts G → W)) :
    G.support.outDegree v ≤ 1 := by
  refine support_outDegree_le_one_of_notMem G fun hmem ↦ ?_
  exact hv ⟨⟨v, hmem⟩, rfl⟩

private lemma rootedTree_exists_leaf_from {R : Digraph W} (hR : R.IsRootedTree) (v : W) :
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
        · obtain ⟨p, _, hpw⟩ := TransGen.tail'_iff.mp htr_w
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

private lemma support_comparable_of_common_descendant (G : TreeBasedNetwork W) {u v w : W}
    (huw : ReflTransGen G.support.Adj u w) (hvw : ReflTransGen G.support.Adj v w) :
    ReflTransGen G.support.Adj u v ∨ ReflTransGen G.support.Adj v u := by
  induction hvw generalizing u with
  | refl => exact Or.inl huw
  | @tail y z hvy hyz ih =>
    by_cases huz : u = z
    · subst huz
      exact Or.inr (hvy.tail hyz)
    · obtain ⟨x, hux, hxz⟩ := TransGen.tail'_iff.mp
        ((reflTransGen_iff_eq_or_transGen.mp huw).resolve_left (Ne.symm huz))
      have hxy : x = y := G.isRootedTree_support.isRootedForest.eq_of_adj_right hxz hyz
      subst x
      exact ih hux

private lemma support_comparable_of_path_outDegree_le_one (G : TreeBasedNetwork W) {u a b : W}
    (hua : ReflTransGen G.support.Adj u a) (hub : ReflTransGen G.support.Adj u b)
    (hout : ∀ w : W, ReflTransGen G.support.Adj u w → TransGen G.support.Adj w a →
      G.support.outDegree w ≤ 1) :
    ReflTransGen G.support.Adj a b ∨ ReflTransGen G.support.Adj b a := by
  induction hub with
  | refl => exact Or.inr hua
  | @tail y z huy hyz ih =>
    rcases ih with hay | hya
    · exact Or.inl (hay.tail hyz)
    · rcases reflTransGen_iff_eq_or_transGen.mp hya with rfl | htr
      · exact Or.inl (ReflTransGen.single hyz)
      · obtain ⟨w, hyw, hwa⟩ := TransGen.head'_iff.mp htr
        have hzw : z = w := by
          by_contra hne
          have hsub : ({z, w} : Set W) ⊆ G.support.outNeighborSet y := by
            intro x hx
            rcases hx with rfl | rfl
            · exact hyz
            · exact hyw
          have hle : 2 ≤ G.support.outDegree y := by
            rw [Digraph.outDegree_def, ← Set.ncard_pair hne]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          have h1 := hout y huy htr
          omega
        subst hzw
        exact Or.inr hwa

private noncomputable def supportDepth (G : TreeBasedNetwork W) (v : W) : ℕ :=
  (@Finset.filter W (fun z ↦ ReflTransGen G.support.Adj z v)
    (Classical.decPred _) Finset.univ).card

private lemma supportDepth_strict_mono (G : TreeBasedNetwork W) {u v : W}
    (huv : TransGen G.support.Adj u v) :
    supportDepth G u < supportDepth G v := by
  classical
  dsimp only [supportDepth]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans huv.to_reflTransGen
  · intro heq
    have hv_in : v ∈ Finset.univ.filter (fun z ↦ ReflTransGen G.support.Adj z v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
    rw [← heq] at hv_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
    exact G.isRootedTree_support.isAcyclic u (TransGen.trans_left huv hv_in)

private lemma exists_first_kept_from (G : TreeBasedNetwork W) (x : W) :
    ∃ m : KeptVerts G,
      ReflTransGen G.support.Adj x m.1 ∧
      (∀ w : KeptVerts G, ReflTransGen G.support.Adj x w.1 →
        ReflTransGen G.support.Adj m.1 w.1) ∧
      (∀ z : W, ReflTransGen G.support.Adj x z → TransGen G.support.Adj z m.1 →
        z ∉ keptFinset G) := by
  classical
  let D : Finset (KeptVerts G) :=
    Finset.univ.filter fun w : KeptVerts G ↦ ReflTransGen G.support.Adj x w.1
  obtain ⟨l, hl_leaf, hxl⟩ := rootedTree_exists_leaf_from G.isRootedTree_support x
  have hD_ne : D.Nonempty :=
    ⟨⟨l, mem_keptFinset_iff.mpr (Or.inr hl_leaf)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩⟩
  obtain ⟨m, hm_in, hm_min⟩ :=
    Finset.exists_min_image D (fun w : KeptVerts G ↦ supportDepth G w.1) hD_ne
  have hxm : ReflTransGen G.support.Adj x m.1 := (Finset.mem_filter.mp hm_in).2
  have hno_between : ∀ z : W, ReflTransGen G.support.Adj x z → TransGen G.support.Adj z m.1 →
      z ∉ keptFinset G := by
    intro z hxz hzm hz_kept
    have hz_in : (⟨z, hz_kept⟩ : KeptVerts G) ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
    have hle := hm_min ⟨z, hz_kept⟩ hz_in
    dsimp only at hle
    have hlt := supportDepth_strict_mono G hzm
    omega
  refine ⟨m, hxm, fun w hxw ↦ ?_, hno_between⟩
  have hcomp := support_comparable_of_path_outDegree_le_one G hxm hxw
    fun z hxz hzm ↦ support_outDegree_le_one_of_notMem G (hno_between z hxz hzm)
  rcases hcomp with hmw | hwm
  · exact hmw
  · rcases reflTransGen_iff_eq_or_transGen.mp hwm with heq | htr
    · rw [heq]
    · exfalso
      have hw_in : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
      have hle : supportDepth G m.1 ≤ supportDepth G w.1 := hm_min w hw_in
      have hlt := supportDepth_strict_mono G htr
      omega

private noncomputable def suppressedRoot (G : TreeBasedNetwork W) : KeptVerts G :=
  (exists_first_kept_from G (networkRoot G.isBinaryNetwork_digraph)).choose

private lemma suppressedRoot_reach_all (G : TreeBasedNetwork W) (w : KeptVerts G) :
    ReflTransGen G.support.Adj (suppressedRoot G).1 w.1 :=
  (exists_first_kept_from G (networkRoot G.isBinaryNetwork_digraph)).choose_spec.2.1 w
    (G.reflTransGen_support_networkRoot w.1)

private lemma exists_suppressedParent (G : TreeBasedNetwork W) (v : KeptVerts G)
    (hv : v ≠ suppressedRoot G) :
    ∃ p : KeptVerts G,
      (suppressedTree G).Adj p v ∧
      ∀ q : KeptVerts G, TransGen G.support.Adj q.1 v.1 →
        ReflTransGen G.support.Adj q.1 p.1 := by
  classical
  let Anc : Finset (KeptVerts G) :=
    Finset.univ.filter fun u : KeptVerts G ↦ TransGen G.support.Adj u.1 v.1
  have hr_ne : v.1 ≠ (suppressedRoot G).1 := fun heq ↦ hv (Subtype.ext heq)
  have hr_tr : TransGen G.support.Adj (suppressedRoot G).1 v.1 :=
    (reflTransGen_iff_eq_or_transGen.mp (suppressedRoot_reach_all G v)).resolve_left hr_ne
  have hAnc_ne : Anc.Nonempty :=
    ⟨suppressedRoot G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_tr⟩⟩
  obtain ⟨p, hp_in, hp_max⟩ :=
    Finset.exists_max_image Anc (fun u : KeptVerts G ↦ supportDepth G u.1) hAnc_ne
  have hpv : TransGen G.support.Adj p.1 v.1 := (Finset.mem_filter.mp hp_in).2
  have hadj_pv : (suppressedTree G).Adj p v := by
    refine ⟨hpv, fun z hpz hzv hz_kept ↦ ?_⟩
    have hz_in : (⟨z, hz_kept⟩ : KeptVerts G) ∈ Anc :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv⟩
    have hle := hp_max ⟨z, hz_kept⟩ hz_in
    dsimp only at hle
    have hlt := supportDepth_strict_mono G hpz
    omega
  refine ⟨p, hadj_pv, fun q hqv ↦ ?_⟩
  have hq_in : q ∈ Anc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩
  have hcomp := support_comparable_of_common_descendant G hqv.to_reflTransGen hpv.to_reflTransGen
  rcases hcomp with hqp | hpq
  · exact hqp
  · rcases reflTransGen_iff_eq_or_transGen.mp hpq with heq | htr
    · rw [heq]
    · exfalso
      have hle : supportDepth G q.1 ≤ supportDepth G p.1 := hp_max q hq_in
      have hlt := supportDepth_strict_mono G htr
      omega

private noncomputable def suppressedParent (G : TreeBasedNetwork W) (v : KeptVerts G) :
    KeptVerts G := by
  classical
  exact if hv : v ≠ suppressedRoot G then
    (exists_suppressedParent G v hv).choose
  else
    suppressedRoot G

private lemma suppressedTree_adj_iff_parent (G : TreeBasedNetwork W) (u v : KeptVerts G) :
    (suppressedTree G).Adj u v ↔ v ≠ suppressedRoot G ∧ suppressedParent G v = u := by
  constructor
  · intro huv
    have hv_ne : v ≠ suppressedRoot G := by
      intro hvr
      have hrv : ReflTransGen G.support.Adj v.1 u.1 := hvr ▸ suppressedRoot_reach_all G u
      exact G.isRootedTree_support.isAcyclic u.1 (TransGen.trans_left huv.1 hrv)
    refine ⟨hv_ne, ?_⟩
    dsimp only [suppressedParent]
    rw [dite_eq_left hv_ne]
    set p := (exists_suppressedParent G v hv_ne).choose
    have hp_spec := (exists_suppressedParent G v hv_ne).choose_spec
    have hup : ReflTransGen G.support.Adj u.1 p.1 := hp_spec.2 u huv.1
    rcases reflTransGen_iff_eq_or_transGen.mp hup with heq | htr
    · exact Subtype.ext heq
    · exfalso
      exact huv.2 p.1 htr hp_spec.1.1 p.2
  · rintro ⟨hv_ne, rfl⟩
    dsimp only [suppressedParent]
    rw [dite_eq_left hv_ne]
    exact (exists_suppressedParent G v hv_ne).choose_spec.1

private lemma suppressedTree_isRootedTree_and_acyclic (G : TreeBasedNetwork W) :
    (suppressedTree G).IsRootedTree ∧
      (suppressedTree G).toSimpleGraphInclusive.IsAcyclic := by
  have hrev2 : (suppressedTree G).reverse.reverse.IsRootedTree := by
    refine Digraph.isRootedTree_reverse_of_parentMap
      (suppressedTree G).reverse (suppressedRoot G) (suppressedParent G)
      (fun u ↦ supportDepth G u.1) ?_ ?_
    · intro u v
      exact suppressedTree_adj_iff_parent G v u
    · intro u hu
      dsimp only [suppressedParent]
      rw [dite_eq_left hu]
      exact supportDepth_strict_mono G (exists_suppressedParent G u hu).choose_spec.1.1
  have hrt : (suppressedTree G).IsRootedTree := by simpa using hrev2
  exact ⟨hrt, hrt.isOrientedTree.2.2⟩

/-- Ancestor reachability in `suppressedTree G` agrees identically with support-tree reachability
in `G.support`. -/
theorem suppressedTree_reflTransGen_iff (G : TreeBasedNetwork W) (x y : KeptVerts G) :
    ReflTransGen (suppressedTree G).Adj x y ↔ ReflTransGen G.support.Adj x.1 y.1 := by
  constructor
  · intro hxy
    induction hxy with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans hbc.1.to_reflTransGen
  · intro hxy
    have hrec : ∀ (n : ℕ) (b : KeptVerts G),
        supportDepth G b.1 - supportDepth G x.1 = n →
        ReflTransGen G.support.Adj x.1 b.1 →
        ReflTransGen (suppressedTree G).Adj x b := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro b hdiff hxb
        rcases reflTransGen_iff_eq_or_transGen.mp hxb with heq | htr
        · exact (Subtype.ext heq.symm : x = b) ▸ ReflTransGen.refl
        · have hb_ne : b ≠ suppressedRoot G := by
            intro hbr
            have hrx : ReflTransGen G.support.Adj b.1 x.1 := hbr ▸ suppressedRoot_reach_all G x
            exact G.isRootedTree_support.isAcyclic x.1 (TransGen.trans_left htr hrx)
          have hadj_pb : (suppressedTree G).Adj (suppressedParent G b) b :=
            (suppressedTree_adj_iff_parent G _ _).mpr ⟨hb_ne, rfl⟩
          have hxp : ReflTransGen G.support.Adj x.1 (suppressedParent G b).1 := by
            dsimp only [suppressedParent]
            rw [dite_eq_left hb_ne]
            exact (exists_suppressedParent G b hb_ne).choose_spec.2 x htr
          have hlt_pb := supportDepth_strict_mono G hadj_pb.1
          have hle_xp : supportDepth G x.1 ≤ supportDepth G (suppressedParent G b).1 := by
            rcases reflTransGen_iff_eq_or_transGen.mp hxp with heq | htr_xp
            · rw [heq]
            · exact le_of_lt (supportDepth_strict_mono G htr_xp)
          have hsub_lt : supportDepth G (suppressedParent G b).1 - supportDepth G x.1 < n := by
            omega
          exact (ih _ hsub_lt (suppressedParent G b) rfl hxp).tail hadj_pb
    exact hrec _ y rfl hxy

private lemma suppressedTree_inDegree_root (G : TreeBasedNetwork W) :
    (suppressedTree G).inDegree (suppressedRoot G) = 0 := by
  rw [Digraph.inDegree_def, Set.ncard_eq_zero (Set.toFinite _)]
  ext u
  simp [suppressedTree_adj_iff_parent]

private lemma suppressedTree_inDegree_of_ne_root (G : TreeBasedNetwork W) {v : KeptVerts G}
    (hv : v ≠ suppressedRoot G) :
    (suppressedTree G).inDegree v = 1 := by
  have heq : (suppressedTree G).inNeighborSet v = {suppressedParent G v} := by
    ext u
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      suppressedTree_adj_iff_parent G u v]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hv, h.symm⟩⟩
  rw [Digraph.inDegree_def, heq, Set.ncard_singleton]

private lemma suppressedTree_outDegree_of_support_leaf (G : TreeBasedNetwork W)
    (hcardW : Fintype.card W ≠ 1) {u : KeptVerts G} (hu : u.1 ∈ networkLeaves G.support) :
    (suppressedTree G).outDegree u = 0 := by
  rw [mem_networkLeaves_iff_of_card_ne_one hcardW] at hu
  have hsink : G.support.IsSink u.1 := Digraph.isSink_iff_outDegree_eq_zero.mpr hu.2
  have hemp : (suppressedTree G).outNeighborSet u = ∅ := by
    ext v
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨htr, _⟩
    obtain ⟨z, huz, _⟩ := TransGen.head'_iff.mp htr
    exact hsink z huz
  rw [Digraph.outDegree_def, hemp, Set.ncard_empty]

private lemma suppressedTree_outDegree_of_outDegree_two (G : TreeBasedNetwork W)
    {u : KeptVerts G} (hu2 : G.support.outDegree u.1 = 2) :
    (suppressedTree G).outDegree u = 2 := by
  have hex2 : ∃ c₁ c₂ : W, c₁ ≠ c₂ ∧ G.support.outNeighborSet u.1 = {c₁, c₂} := by
    rwa [Digraph.outDegree_def, Set.ncard_eq_two] at hu2
  obtain ⟨c₁, c₂, hc_ne, hout_set⟩ := hex2
  have hadj_c₁ : G.support.Adj u.1 c₁ := by
    have hmem : c₁ ∈ G.support.outNeighborSet u.1 := by simp [hout_set]
    exact hmem
  have hadj_c₂ : G.support.Adj u.1 c₂ := by
    have hmem : c₂ ∈ G.support.outNeighborSet u.1 := by simp [hout_set]
    exact hmem
  obtain ⟨w₁, hcw₁, hw₁_min, hw₁_no⟩ := exists_first_kept_from G c₁
  obtain ⟨w₂, hcw₂, hw₂_min, hw₂_no⟩ := exists_first_kept_from G c₂
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have hcw₂' : ReflTransGen G.support.Adj c₂ w₁.1 := heq ▸ hcw₂
    have hcomp := support_comparable_of_common_descendant G hcw₁ hcw₂'
    rcases hcomp with hc12 | hc21
    · have htr12 : TransGen G.support.Adj c₁ c₂ :=
        (reflTransGen_iff_eq_or_transGen.mp hc12).resolve_left hc_ne.symm
      obtain ⟨q, hcq, hqc₂⟩ := TransGen.tail'_iff.mp htr12
      have hqu : q = u.1 :=
        G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₂ hadj_c₂
      exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₁ (hqu ▸ hcq))
    · have htr21 : TransGen G.support.Adj c₂ c₁ :=
        (reflTransGen_iff_eq_or_transGen.mp hc21).resolve_left hc_ne
      obtain ⟨q, hcq, hqc₁⟩ := TransGen.tail'_iff.mp htr21
      have hqu : q = u.1 :=
        G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₁ hadj_c₁
      exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₂ (hqu ▸ hcq))
  have hstep_from_u : ∀ z : W, TransGen G.support.Adj u.1 z ↔
      ReflTransGen G.support.Adj c₁ z ∨ ReflTransGen G.support.Adj c₂ z := by
    intro z
    constructor
    · intro htr
      obtain ⟨y, huy, hyz⟩ := TransGen.head'_iff.mp htr
      have hy_mem : y ∈ G.support.outNeighborSet u.1 := huy
      rw [hout_set] at hy_mem
      rcases hy_mem with rfl | rfl
      · exact Or.inl hyz
      · exact Or.inr hyz
    · rintro (hc1z | hc2z)
      · exact TransGen.head' hadj_c₁ hc1z
      · exact TransGen.head' hadj_c₂ hc2z
  have hadj_uw₁ : (suppressedTree G).Adj u w₁ := by
    refine ⟨TransGen.head' hadj_c₁ hcw₁, fun z huz hzw₁ ↦ ?_⟩
    rcases (hstep_from_u z).mp huz with hc1z | hc2z
    · exact hw₁_no z hc1z hzw₁
    · exfalso
      have hc2_w1 : ReflTransGen G.support.Adj c₂ w₁.1 := hc2z.trans hzw₁.to_reflTransGen
      have hcomp := support_comparable_of_common_descendant G hcw₁ hc2_w1
      rcases hcomp with hc12 | hc21
      · have htr12 : TransGen G.support.Adj c₁ c₂ :=
          (reflTransGen_iff_eq_or_transGen.mp hc12).resolve_left hc_ne.symm
        obtain ⟨q, hcq, hqc₂⟩ := TransGen.tail'_iff.mp htr12
        have hqu : q = u.1 :=
          G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₂ hadj_c₂
        exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₁ (hqu ▸ hcq))
      · have htr21 : TransGen G.support.Adj c₂ c₁ :=
          (reflTransGen_iff_eq_or_transGen.mp hc21).resolve_left hc_ne
        obtain ⟨q, hcq, hqc₁⟩ := TransGen.tail'_iff.mp htr21
        have hqu : q = u.1 :=
          G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₁ hadj_c₁
        exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₂ (hqu ▸ hcq))
  have hadj_uw₂ : (suppressedTree G).Adj u w₂ := by
    refine ⟨TransGen.head' hadj_c₂ hcw₂, fun z huz hzw₂ ↦ ?_⟩
    rcases (hstep_from_u z).mp huz with hc1z | hc2z
    · exfalso
      have hc1_w2 : ReflTransGen G.support.Adj c₁ w₂.1 := hc1z.trans hzw₂.to_reflTransGen
      have hcomp := support_comparable_of_common_descendant G hcw₂ hc1_w2
      rcases hcomp with hc21 | hc12
      · have htr21 : TransGen G.support.Adj c₂ c₁ :=
          (reflTransGen_iff_eq_or_transGen.mp hc21).resolve_left hc_ne
        obtain ⟨q, hcq, hqc₁⟩ := TransGen.tail'_iff.mp htr21
        have hqu : q = u.1 :=
          G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₁ hadj_c₁
        exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₂ (hqu ▸ hcq))
      · have htr12 : TransGen G.support.Adj c₁ c₂ :=
          (reflTransGen_iff_eq_or_transGen.mp hc12).resolve_left hc_ne.symm
        obtain ⟨q, hcq, hqc₂⟩ := TransGen.tail'_iff.mp htr12
        have hqu : q = u.1 :=
          G.isRootedTree_support.isRootedForest.eq_of_adj_right hqc₂ hadj_c₂
        exact G.isRootedTree_support.isAcyclic u.1 (TransGen.head' hadj_c₁ (hqu ▸ hcq))
    · exact hw₂_no z hc2z hzw₂
  have hout_sup : (suppressedTree G).outNeighborSet u = {w₁, w₂} := by
    ext y
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro huy
      rcases (hstep_from_u y.1).mp huy.1 with hc1y | hc2y
      · left
        have hwy := hw₁_min y hc1y
        rcases reflTransGen_iff_eq_or_transGen.mp hwy with heq | htr
        · exact Subtype.ext heq
        · exact (huy.2 w₁.1 (TransGen.head' hadj_c₁ hcw₁) htr w₁.2).elim
      · right
        have hwy := hw₂_min y hc2y
        rcases reflTransGen_iff_eq_or_transGen.mp hwy with heq | htr
        · exact Subtype.ext heq
        · exact (huy.2 w₂.1 (TransGen.head' hadj_c₂ hcw₂) htr w₂.2).elim
    · rintro (rfl | rfl)
      · exact hadj_uw₁
      · exact hadj_uw₂
  rw [Digraph.outDegree_def, hout_sup, Set.ncard_pair hw_ne]

private lemma card_verts_ne_one_of_kept_ne_one (G : TreeBasedNetwork W)
    (hcardK : Fintype.card (KeptVerts G) ≠ 1) :
    Fintype.card W ≠ 1 := by
  intro h1
  have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have hsubK : Subsingleton (KeptVerts G) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hneK : Nonempty (KeptVerts G) := ⟨suppressedRoot G⟩
  exact hcardK (Fintype.card_eq_one_iff.mpr ⟨suppressedRoot G, fun y ↦ Subsingleton.elim y _⟩)

/-- For any finite tree-based network `G`, `suppressedTree G` is a binary phylogenetic tree. -/
theorem suppressedTree_isBinaryTree (G : TreeBasedNetwork W) :
    IsBinaryTree (suppressedTree G) := by
  obtain ⟨hrt, hacyc_undir⟩ := suppressedTree_isRootedTree_and_acyclic G
  refine ⟨⟨hrt.isAcyclic, ?_⟩, hacyc_undir⟩
  by_cases hcardK : Fintype.card (KeptVerts G) = 1
  · exact Or.inl hcardK
  · right
    have hcardW : Fintype.card W ≠ 1 := card_verts_ne_one_of_kept_ne_one G hcardK
    have hroot_not_leaf : (suppressedRoot G).1 ∉ networkLeaves G.support := by
      intro hleaf
      rw [mem_networkLeaves_iff_of_card_ne_one hcardW] at hleaf
      have hsink : G.support.IsSink (suppressedRoot G).1 :=
        Digraph.isSink_iff_outDegree_eq_zero.mpr hleaf.2
      have hgt1 : 1 < Fintype.card (KeptVerts G) := by
        have hpos : 1 ≤ Fintype.card (KeptVerts G) :=
          Fintype.card_pos_iff.mpr ⟨suppressedRoot G⟩
        omega
      obtain ⟨y, hy_ne⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (suppressedRoot G)
      have hry := suppressedRoot_reach_all G y
      have hne_val : y.1 ≠ (suppressedRoot G).1 := fun heq ↦ hy_ne (Subtype.ext heq)
      obtain ⟨z, hrz, _⟩ :=
        TransGen.head'_iff.mp ((reflTransGen_iff_eq_or_transGen.mp hry).resolve_left hne_val)
      exact hsink z hrz
    have hroot_out2 : G.support.outDegree (suppressedRoot G).1 = 2 := by
      rcases (mem_keptFinset_iff.mp (suppressedRoot G).2) with h2 | hleaf
      · exact h2
      · exact (hroot_not_leaf hleaf).elim
    refine ⟨⟨suppressedRoot G,
      ⟨suppressedTree_inDegree_root G, suppressedTree_outDegree_of_outDegree_two G hroot_out2⟩,
      fun y ⟨hy_in, _⟩ ↦ ?_⟩, fun v ↦ ?_⟩
    · by_contra hy_ne
      have h1 := suppressedTree_inDegree_of_ne_root G hy_ne
      omega
    · by_cases hvr : v = suppressedRoot G
      · subst hvr
        exact Or.inl ⟨suppressedTree_inDegree_root G,
          suppressedTree_outDegree_of_outDegree_two G hroot_out2⟩
      · have hin1 := suppressedTree_inDegree_of_ne_root G hvr
        rcases mem_keptFinset_iff.mp v.2 with hv2 | hv_leaf
        · exact Or.inr (Or.inr (Or.inl ⟨hin1, suppressedTree_outDegree_of_outDegree_two G hv2⟩))
        · exact Or.inr (Or.inl ⟨hin1, suppressedTree_outDegree_of_support_leaf G hcardW hv_leaf⟩)

/-- `suppressedTree G` contains no subdivision nodes. -/
theorem suppressedTree_hasNoSubdivisionNodes (G : TreeBasedNetwork W) :
    HasNoSubdivisionNodes (suppressedTree G) := by
  rw [hasNoSubdivisionNodes_iff]
  rintro v ⟨hin1, hout1⟩
  by_cases hvr : v = suppressedRoot G
  · subst hvr
    have h0 := suppressedTree_inDegree_root G
    omega
  · by_cases hcardK : Fintype.card (KeptVerts G) = 1
    · have hsub : Subsingleton (KeptVerts G) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcardK)
      exact hvr (Subsingleton.elim v _)
    · have hcardW : Fintype.card W ≠ 1 := card_verts_ne_one_of_kept_ne_one G hcardK
      rcases mem_keptFinset_iff.mp v.2 with hv2 | hv_leaf
      · have h2 := suppressedTree_outDegree_of_outDegree_two G hv2
        omega
      · have h0 := suppressedTree_outDegree_of_support_leaf G hcardW hv_leaf
        omega

/-- The leaves of `suppressedTree G` correspond identically to the leaves of `G.support`. -/
theorem suppressedTree_mem_leaves_iff (G : TreeBasedNetwork W) (w : KeptVerts G) :
    w ∈ networkLeaves (suppressedTree G) ↔ w.1 ∈ networkLeaves G.support := by
  by_cases hcardK : Fintype.card (KeptVerts G) = 1
  · rw [networkLeaves_eq_univ_of_card_eq_one hcardK]
    simp only [Set.mem_univ, true_iff]
    obtain ⟨l, hl_leaf, _⟩ := rootedTree_exists_leaf_from G.isRootedTree_support w.1
    have hsub : Subsingleton (KeptVerts G) :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcardK)
    have heq : w = ⟨l, mem_keptFinset_iff.mpr (Or.inr hl_leaf)⟩ := Subsingleton.elim _ _
    exact (congrArg Subtype.val heq) ▸ hl_leaf
  · have hcardW : Fintype.card W ≠ 1 := card_verts_ne_one_of_kept_ne_one G hcardK
    rw [mem_networkLeaves_iff_of_card_ne_one hcardK]
    constructor
    · rintro ⟨hin1, hout0⟩
      rcases mem_keptFinset_iff.mp w.2 with hw2 | hw_leaf
      · have h2 := suppressedTree_outDegree_of_outDegree_two G hw2
        omega
      · exact hw_leaf
    · intro hw_leaf
      have hout0 := suppressedTree_outDegree_of_support_leaf G hcardW hw_leaf
      have hne_r : w ≠ suppressedRoot G := by
        intro hwr
        subst hwr
        rw [mem_networkLeaves_iff_of_card_ne_one hcardW] at hw_leaf
        have hsink : G.support.IsSink (suppressedRoot G).1 :=
          Digraph.isSink_iff_outDegree_eq_zero.mpr hw_leaf.2
        have hgt1 : 1 < Fintype.card (KeptVerts G) := by
          have hpos : 1 ≤ Fintype.card (KeptVerts G) :=
            Fintype.card_pos_iff.mpr ⟨suppressedRoot G⟩
          omega
        obtain ⟨y, hy_ne⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (suppressedRoot G)
        have hry := suppressedRoot_reach_all G y
        have hne_val : y.1 ≠ (suppressedRoot G).1 := fun heq ↦ hy_ne (Subtype.ext heq)
        obtain ⟨z, hrz, _⟩ :=
          TransGen.head'_iff.mp ((reflTransGen_iff_eq_or_transGen.mp hry).resolve_left hne_val)
        exact hsink z hrz
      exact ⟨suppressedTree_inDegree_of_ne_root G hne_r, hout0⟩

/-- Every time-consistent tree-based network `G` embeds `suppressedTree G` as its canonical base
tree via `Subtype.val`. -/
theorem isBaseTreeEmbedding_suppressedTree_of_isTimeConsistent {G : TreeBasedNetwork W}
    (htc : IsTimeConsistent G) :
    IsBaseTreeEmbedding (suppressedTree G) G Subtype.val := by
  obtain ⟨τ, hτ⟩ := htc
  refine ⟨suppressedTree_isBinaryTree G, Subtype.val_injective,
    suppressedTree_mem_leaves_iff G, suppressedTree_reflTransGen_iff G, fun v hv_not ↦ ?_⟩
  have hv_not_kept : v ∉ keptFinset G := fun hmem ↦ hv_not ⟨⟨v, hmem⟩, rfl⟩
  have hcardW : Fintype.card W ≠ 1 := by
    intro h1
    apply hv_not_kept
    rw [mem_keptFinset_iff, networkLeaves_eq_univ_of_card_eq_one h1]
    exact Or.inr (Set.mem_univ v)
  let r₀ := networkRoot G.isBinaryNetwork_digraph
  have htime_strict : ∀ {a b : W}, TransGen G.support.Adj a b → τ b < τ a := by
    intro a b hab
    induction hab with
    | single h => exact hτ.1 h
    | @tail _ c _ hbc ih => exact lt_trans (hτ.1 hbc) ih
  have hr₀_kept : r₀ ∈ keptFinset G := by
    rw [mem_keptFinset_iff]
    left
    have hno_trans : ∀ y : W, ¬ G.transfer.Adj r₀ y := by
      intro y hry
      have heq_t : τ r₀ = τ y := hτ.2 hry
      have hreach : ReflTransGen G.support.Adj r₀ y := G.reflTransGen_support_networkRoot y
      rcases reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htr
      · exact G.isBinaryNetwork_digraph.1.isLoopless r₀ (Or.inr hry)
      · have hlt := htime_strict htr
        linarith
    have hout_eq : G.support.outNeighborSet r₀ = (G.support ⊔ G.transfer).outNeighborSet r₀ := by
      ext y
      simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (hno_trans y)⟩
    have hdeg_eq : G.support.outDegree r₀ = (G.support ⊔ G.transfer).outDegree r₀ := by
      rw [Digraph.outDegree_def, Digraph.outDegree_def, hout_eq]
    rw [hdeg_eq]
    rcases networkRoot_spec G.isBinaryNetwork_digraph with ⟨h1, _, _⟩ | ⟨_, _, h2⟩
    · exact (hcardW h1).elim
    · exact h2
  have hv_ne_r₀ : v ≠ r₀ := fun heq ↦ hv_not_kept (heq ▸ hr₀_kept)
  have hrv : TransGen G.support.Adj r₀ v :=
    (reflTransGen_iff_eq_or_transGen.mp (G.reflTransGen_support_networkRoot v)).resolve_left
      hv_ne_r₀
  obtain ⟨p, _, hpv⟩ := TransGen.tail'_iff.mp hrv
  have hin1 : G.support.inDegree v = 1 := by
    have hle1 := G.isRootedTree_support.isRootedForest.inDegree_le_one v
    have hpos : 0 < G.support.inDegree v := Digraph.inDegree_pos_iff.mpr ⟨p, hpv⟩
    omega
  have hout_le1 : G.support.outDegree v ≤ 1 := support_outDegree_le_one_of_notMem G hv_not_kept
  have hout_ne0 : G.support.outDegree v ≠ 0 := by
    intro h0
    apply hv_not_kept
    rw [mem_keptFinset_iff]
    right
    rw [mem_networkLeaves_iff_of_card_ne_one hcardW]
    exact ⟨hin1, h0⟩
  rw [mem_subdivisionNodes_iff]
  omega

/-- Every time-consistent tree-based network `G` admits `suppressedTree G` as its base tree. -/
theorem isBaseTreeOf_suppressedTree_of_isTimeConsistent {G : TreeBasedNetwork W}
    (htc : IsTimeConsistent G) :
    IsBaseTreeOf (suppressedTree G) G :=
  ⟨Subtype.val, isBaseTreeEmbedding_suppressedTree_of_isTimeConsistent htc⟩

end SupportSuppression

end Papers.arxiv_2312_02962
