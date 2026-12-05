module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.TreeLength
public import Papers.arxiv_2306_13282.Metric

/-!
# Spanning-Tree Cycle-Distortion, Inner Diameter-Width, and the Farey Counterexample

This module establishes the forward bound from spanning-tree cycle-distortion to inner
diameter-width (`main.tex:761–763`) together with the combinatorial Farey-graph counterexample
(`main.tex:263–269, 768–798`) showing that bounded inner diameter-width
(`idw = 1`) does not imply bounded cycle-distortion for any spanning tree:

1. **Forward bound
   (`Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_isSpanningSubtree`,
   `Papers.arxiv_2306_13282.idw_le_two_mul_cycleDistortion`)**:
   If `G` admits a spanning subtree `T` with `cycleDistortion G T ≤ d`, then using `T` as the
   decomposition tree with closed `T`-balls `T.metricBall t d` as bags gives a tree decomposition
   of `G` with inner diameter at most `2 * d`, yielding `G.idw ≤ 2 * cycleDistortion G T`.
2. **Combinatorial Farey graphs (`Papers.arxiv_2306_13282.FareyWingInterior`,
   `Papers.arxiv_2306_13282.FareyGraphVertex`, `Papers.arxiv_2306_13282.wingGraph`,
   `Papers.arxiv_2306_13282.fareyGraph`)**:
   Recursively defined finite graphs where `fareyGraph d` (corresponding to $D_{d+1}$ in
   `main.tex:771–777`) glues three depth-`d` Farey wings `wingGraph d` onto the three edges of
   `K₃` on `Fin 3`. Every `fareyGraph d` is finite, connected (`fareyGraph_connected`), and chordal
   via 2-clique separation (`fareyGraph_isChordal`), hence satisfies `fareyGraph_idw_eq_one`.
3. **Spanning-tree distortion lower bound and main theorem
   (`Papers.arxiv_2306_13282.add_two_le_cycleDistortion_fareyGraph`,
   `Papers.arxiv_2306_13282.exists_finite_connected_idw_eq_one_le_cycleDistortion`)**:
   Using `IsTree.median` on the root triangle and inductively on separated wings, every spanning
   subtree `T` of `fareyGraph d` has `((d + 2 : ℕ) : ℕ∞) ≤ cycleDistortion (fareyGraph d) T`,
   refuting any converse to `idw ≤ 2 * cycleDistortion`.
4. **Concrete `[Nontrivial]` witnesses**: explicit witnesses on `⊤ : SimpleGraph (Fin 3)` with
   `pathGraph 3`, `fareyGraph 0` (3 vertices, `idw = 1`, distortion `2` achieved and `≥ 2` forced),
   and `fareyGraph 1` (6 vertices, `idw = 1`, distortion `≥ 3` forced).

## Main declarations

- `Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_isSpanningSubtree`,
  `Papers.arxiv_2306_13282.idw_le_two_mul_cycleDistortion`.
- `Papers.arxiv_2306_13282.FareyWingInterior`, `Papers.arxiv_2306_13282.FareyGraphVertex`,
  `Papers.arxiv_2306_13282.wingGraph`, `Papers.arxiv_2306_13282.fareyGraph`,
  `Papers.arxiv_2306_13282.fareyGraph_connected`,
  `Papers.arxiv_2306_13282.fareyGraph_isChordal`,
  `Papers.arxiv_2306_13282.fareyGraph_idw_eq_one`.
- `Papers.arxiv_2306_13282.add_two_le_cycleDistortion_fareyGraph`,
  `Papers.arxiv_2306_13282.add_one_le_cycleDistortion_fareyGraph`,
  `Papers.arxiv_2306_13282.exists_finite_connected_idw_eq_one_le_cycleDistortion`.
- `Papers.arxiv_2306_13282.idw_le_two_mul_cycleDistortion_witness_top_three`,
  `Papers.arxiv_2306_13282.fareyGraph_zero_witness`,
  `Papers.arxiv_2306_13282.fareyGraph_one_witness`.

## Source correspondence

- `main.tex` (Section 6, lines 761–763):
  `Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_isSpanningSubtree`,
  `Papers.arxiv_2306_13282.idw_le_two_mul_cycleDistortion`.
- `main.tex` (Section 1, lines 263–269; Section 6, lines 768–798):
  `Papers.arxiv_2306_13282.FareyWingInterior`, `Papers.arxiv_2306_13282.FareyGraphVertex`,
  `Papers.arxiv_2306_13282.wingGraph`, `Papers.arxiv_2306_13282.fareyGraph`,
  `Papers.arxiv_2306_13282.fareyGraph_connected`,
  `Papers.arxiv_2306_13282.fareyGraph_isChordal`,
  `Papers.arxiv_2306_13282.fareyGraph_idw_eq_one`,
  `Papers.arxiv_2306_13282.add_two_le_cycleDistortion_fareyGraph`,
  `Papers.arxiv_2306_13282.exists_finite_connected_idw_eq_one_le_cycleDistortion`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

universe u

/-! ### 1. Forward Bound: `idw ≤ 2 * cycleDistortion` -/

section ForwardBound

private lemma mem_metricBall_of_mem_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {t x w : V} {d : ℕ} (hx : x ∈ T.metricBall t d) (hw : w ∈ (hT.uniquePath t x).support) :
    w ∈ T.metricBall t d := by
  have hx_dist : T.dist t x ≤ d := (mem_metricBall_iff_dist.mp hx).2
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
  exact mem_metricBall_iff_dist.mpr ⟨hT.connected t w, by omega⟩

/-- If `G` admits a spanning subtree `T` with `cycleDistortion G T ≤ d`, then the tree
decomposition `(T, fun t ↦ T.metricBall t d)` witnesses
`G.HasInnerDiameterWidthLe ((2 * d : ℕ) : ℕ∞)`. -/
theorem hasInnerDiameterWidthLe_two_mul_of_isSpanningSubtree {V : Type u} {G T : SimpleGraph V}
    (hT : IsSpanningSubtree G T) {d : ℕ} (hd : cycleDistortion G T ≤ (d : ℕ∞)) :
    G.HasInnerDiameterWidthLe ((2 * d : ℕ) : ℕ∞) := by
  let X : V → Set V := fun t ↦ T.metricBall t d
  have hTD : G.IsTreeDecomposition T X := by
    rw [isTreeDecomposition_iff]
    refine ⟨hT.isTree, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨v, T.self_mem_metricBall v d⟩
    · intro u v hadj
      refine ⟨u, T.self_mem_metricBall u d, mem_metricBall_iff.mpr ?_⟩
      exact (cycleDistortion_le_iff G T d).mp hd hadj
    · intro v
      have hset : {t : V | v ∈ X t} = T.metricBall v d := by
        ext t
        simp only [Set.mem_ofPred_eq, X, mem_metricBall_iff, edist_comm]
      change (T.induce {t : V | v ∈ X t}).Preconnected
      rw [hset]
      exact preconnected_induce_metricBall_of_isTree hT.isTree v d
  have hinner : G.innerDiameter X ≤ ((2 * d : ℕ) : ℕ∞) := by
    rw [innerDiameter_le_iff]
    intro t
    rw [ediam_le_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    let p₁ := hT.isTree.uniquePath t u
    let p₂ := hT.isTree.uniquePath t v
    let p : T.Walk u v := p₁.reverse.append p₂
    have hsupp : ∀ w ∈ p.support, w ∈ X t := fun w hw ↦ by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      rcases hw with hw1 | hw2
      · exact mem_metricBall_of_mem_uniquePath hT.isTree hu hw1
      · exact mem_metricBall_of_mem_uniquePath hT.isTree hv hw2
    let ι : T.induce (X t) →g G.induce (X t) :=
      { toFun := id, map_rel' := @fun _ _ hadj ↦ hT.le hadj }
    let q : (G.induce (X t)).Walk ⟨u, hu⟩ ⟨v, hv⟩ := (p.induce (X t) hsupp).map ι
    have hq_len : q.length ≤ 2 * d := by
      have hu_dist : T.dist t u ≤ d := (mem_metricBall_iff_dist.mp hu).2
      have hv_dist : T.dist t v ≤ d := (mem_metricBall_iff_dist.mp hv).2
      have hp_len : p.length ≤ 2 * d := by
        rw [Walk.length_append, Walk.length_reverse, hT.isTree.uniquePath_length_eq_dist,
          hT.isTree.uniquePath_length_eq_dist]
        omega
      dsimp only [q]
      rw [Walk.length_map, ← (p.induce (X t) hsupp).length_map (Embedding.induce (X t)).toHom,
        Walk.map_induce]
      exact hp_len
    exact (edist_le q).trans (Nat.cast_le.mpr hq_len)
  exact hasInnerDiameterWidthLe_iff.mpr ⟨V, T, X, hTD, hinner⟩

/-- For every spanning subtree `T` of `G`, `G.idw ≤ 2 * cycleDistortion G T`. -/
theorem idw_le_two_mul_cycleDistortion {V : Type u} {G T : SimpleGraph V}
    (hT : IsSpanningSubtree G T) : G.idw ≤ 2 * cycleDistortion G T := by
  cases hcd : cycleDistortion G T with
  | top =>
    have htop : (2 : ℕ∞) * ⊤ = ⊤ := WithTop.mul_top (by decide : (2 : ℕ∞) ≠ 0)
    rw [htop]
    exact le_top
  | coe d =>
    have hle : G.idw ≤ ((2 * d : ℕ) : ℕ∞) :=
      idw_le_iff.mpr (hasInnerDiameterWidthLe_two_mul_of_isSpanningSubtree hT hcd.le)
    simpa [Nat.cast_mul] using hle

end ForwardBound

/-! ### 2. Clique-Separator Chordality and Tree-Median Separation Helpers -/

section SeparationHelpers

private lemma isChordless_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hv : v ∈ c.support) (hcl : c.IsChordless) :
    (c.rotate v hv).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges] at hcl ⊢
  intro a b ha hb hadj
  rw [c.mem_support_rotate_iff v hv] at ha hb
  exact (c.rotate_edges v hv).mem_iff.mpr (hcl ha hb hadj)

private lemma exists_mem_inter_of_walk_sep {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    {u v : V} (p : G.Walk u v) (huA : u ∈ A) (hvB : v ∈ B \ A) :
    ∃ w ∈ p.support, w ∈ A ∩ B := by
  induction p with
  | nil => exact (hvB.2 huA).elim
  | @cons a b _ hadj q ih =>
    by_cases haB : a ∈ B
    · exact ⟨a, Walk.start_mem_support _, huA, haB⟩
    · have hbA : b ∈ A := by
        rcases hsep hadj with ⟨_, hbA⟩ | ⟨haB', _⟩
        · exact hbA
        · exact (haB haB').elim
      obtain ⟨w, hw, hwAB⟩ := ih hbA hvB
      exact ⟨w, List.mem_cons_of_mem _ hw, hwAB⟩

private lemma isChordal_of_union_clique_sep {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : A ∪ B = Set.univ)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (hclique : G.IsClique (A ∩ B))
    (hA : (G.induce A).IsChordal) (hB : (G.induce B).IsChordal) : G.IsChordal := by
  classical
  rw [isChordal_iff]
  intro u c hc hlen hcl
  have not_subset (S : Set V) (hS : (G.induce S).IsChordal)
      (hsub : ∀ w ∈ c.support, w ∈ S) : False := by
    let ι : G.induce S ↪g G := Embedding.induce S
    let cS := c.induce S hsub
    have hmap : cS.map ι.toHom = c := Walk.map_induce c hsub
    have hcS : cS.IsCycle := Walk.IsCycle.of_map (hmap ▸ hc)
    have hlenS : 4 ≤ cS.length := by
      have h1 : (cS.map ι.toHom).length = c.length := congrArg Walk.length hmap
      rw [Walk.length_map] at h1
      omega
    have hclS : cS.IsChordless := by
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro a b ha hb hadj
      have hadjG : G.Adj a.1 b.1 := hadj
      have ha' : a.1 ∈ c.support := by
        have hm := List.mem_map_of_mem (f := ι.toHom) ha
        rwa [← Walk.support_map, hmap] at hm
      have hb' : b.1 ∈ c.support := by
        have hm := List.mem_map_of_mem (f := ι.toHom) hb
        rwa [← Walk.support_map, hmap] at hm
      have he : s(a.1, b.1) ∈ (cS.map ι.toHom).edges :=
        (congrArg Walk.edges hmap).symm ▸ hcl.mem_edges ha' hb' hadjG
      rw [Walk.edges_map, List.mem_map] at he
      obtain ⟨e, heS, heq⟩ := he
      induction e with | h x y =>
      have hxy : s(x, y) = s(a, b) := Sym2.map.injective Subtype.coe_injective heq
      exact hxy ▸ heS
    exact (isChordal_iff.mp hS) hcS hlenS hclS
  by_cases hx : ∃ x ∈ c.support, x ∈ A \ B
  · by_cases hy : ∃ y ∈ c.support, y ∈ B \ A
    · obtain ⟨x, hx_supp, hxAB⟩ := hx
      obtain ⟨y, hy_supp, hyBA⟩ := hy
      let c' := c.rotate x hx_supp
      have hc' : c'.IsCycle := hc.rotate hx_supp
      have hcl' : c'.IsChordless := isChordless_rotate hx_supp hcl
      have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx_supp).mpr hy_supp
      let k := (c'.takeUntil y hy').length
      have hk_eq : c'.getVert k = y := c'.getVert_length_takeUntil hy'
      have hxy_ne : x ≠ y := fun h ↦ hyBA.2 (h ▸ hxAB.1)
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        exact hxy_ne (by simpa [hk0'] using hk_eq)
      have hk_lt : k < c'.length := c'.length_takeUntil_lt_length hy' hxy_ne.symm
      obtain ⟨s₁, hs₁_supp, hs₁_AB⟩ :=
        exists_mem_inter_of_walk_sep hsep (c'.takeUntil y hy') hxAB.1 (hk_eq ▸ hyBA)
      obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hs₁_supp
      have hi_get : c'.getVert i = s₁ := by
        rw [← c'.getVert_takeUntil hy' hi_le, hi_eq]
      have hi_pos : 0 < i := by
        by_contra hi0
        have hi0' : i = 0 := by omega
        have hs1x : s₁ = x := by simpa [hi0'] using hi_get.symm
        exact hxAB.2 (hs1x ▸ hs₁_AB.2)
      have hi_lt_k : i < k := by
        by_contra hge
        have hik : i = k := by omega
        have hs1y : s₁ = y := by rw [← hi_get, hik, hk_eq]
        exact hyBA.2 (hs1y ▸ hs₁_AB.1)
      obtain ⟨s₂, hs₂_supp, hs₂_AB⟩ :=
        exists_mem_inter_of_walk_sep hsep (c'.dropUntil y hy').reverse hxAB.1 (hk_eq ▸ hyBA)
      rw [Walk.support_reverse, List.mem_reverse] at hs₂_supp
      obtain ⟨j', hj'_eq, hj'_le⟩ := Walk.mem_support_iff_exists_getVert.mp hs₂_supp
      let j := k + j'
      have hj_get : c'.getVert j = s₂ := by
        have hspec := c'.take_spec hy'
        have hget : c'.getVert j = (c'.dropUntil y hy').getVert j' := by
          conv_lhs => rw [← hspec]
          rw [Walk.getVert_append]
          split_ifs with hlt
          · exfalso
            change k + j' < k at hlt
            omega
          · have hsub : j - (c'.takeUntil y hy').length = j' := by
              change k + j' - k = j'
              omega
            rw [hsub]
        exact hget.trans hj'_eq
      have hj_le_len : j ≤ c'.length := by
        have hlen_drop := c'.length_dropUntil hy'
        have hlen_take := c'.length_takeUntil hy'
        have hidx : c'.support.idxOf y ≤ c'.length := by
          have hlt := List.idxOf_lt_length_of_mem hy'
          rw [Walk.length_support] at hlt
          omega
        change k + j' ≤ c'.length
        omega
      have hk_lt_j : k < j := by
        by_contra hle
        have hj0 : j' = 0 := by omega
        have hs2y : s₂ = y := by
          rw [← hj_get, show j = k by omega, hk_eq]
        exact hyBA.2 (hs2y ▸ hs₂_AB.1)
      have hj_lt_len : j < c'.length := by
        by_contra hge
        have hjlen : j = c'.length := by omega
        have hs2x : s₂ = x := by
          rw [← hj_get, hjlen, c'.getVert_length]
        exact hxAB.2 (hs2x ▸ hs₂_AB.2)
      have hs12_ne : s₁ ≠ s₂ := fun heq ↦ by
        have hij := hc'.getVert_injOn' (by simp; omega) (by simp; omega)
          (hi_get.trans (heq.trans hj_get.symm))
        omega
      have hs12_adj : G.Adj s₁ s₂ := hclique hs₁_AB hs₂_AB hs12_ne
      have hs12_mem : s(c'.getVert i, c'.getVert j) ∈ c'.edges := by
        rw [hi_get, hj_get]
        exact hcl'.mem_edges (hi_get ▸ c'.getVert_mem_support i)
          (hj_get ▸ c'.getVert_mem_support j) hs12_adj
      obtain ⟨m, hm_lt, hm_eq⟩ := c'.mk_mem_edges_iff_exists.mp hs12_mem
      rcases Sym2.eq_iff.mp hm_eq with ⟨hmi, hmj⟩ | ⟨hmj, hmi⟩
      · have hmi_eq : m = i := hc'.getVert_injOn' (by simp; omega) (by simp; omega) hmi
        have hmj_eq : m + 1 = j := hc'.getVert_injOn' (by simp; omega) (by simp; omega) hmj
        omega
      · have hmj_eq : m = j := hc'.getVert_injOn' (by simp; omega) (by simp; omega) hmj
        by_cases hlast : j + 1 = c'.length
        · have hm0 : c'.getVert (m + 1) = c'.getVert 0 := by
            rw [hmj_eq, hlast, c'.getVert_length, c'.getVert_zero]
          have h0i := hc'.getVert_injOn' (by simp) (by simp; omega) (hm0.symm.trans hmi)
          omega
        · have hji_eq : m + 1 = i := hc'.getVert_injOn' (by simp; omega) (by simp; omega) hmi
          omega
    · push Not at hy
      exact not_subset A hA fun w hw ↦ by
        have hw_univ : w ∈ A ∪ B := hAB.symm ▸ Set.mem_univ w
        rcases hw_univ with hwA | hwB
        · exact hwA
        · exact by_contra fun hnotA ↦ hy w hw ⟨hwB, hnotA⟩
  · push Not at hx
    exact not_subset B hB fun w hw ↦ by
      have hw_univ : w ∈ A ∪ B := hAB.symm ▸ Set.mem_univ w
      rcases hw_univ with hwA | hwB
      · exact by_contra fun hnotB ↦ hx w hw ⟨hwA, hnotB⟩
      · exact hwB

private lemma isChordal_induce_union_of_clique_sep {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hsep : ∀ ⦃x y : V⦄, x ∈ A ∪ B → y ∈ A ∪ B → G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (hclique : G.IsClique (A ∩ B))
    (hA : (G.induce A).IsChordal) (hB : (G.induce B).IsChordal) :
    (G.induce (A ∪ B)).IsChordal := by
  let U : Set V := A ∪ B
  let A' : Set U := Subtype.val ⁻¹' A
  let B' : Set U := Subtype.val ⁻¹' B
  have hAB' : A' ∪ B' = Set.univ := by
    ext ⟨x, hx⟩
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hx⟩
  have hsep' : ∀ ⦃x y : U⦄, (G.induce U).Adj x y →
      (x ∈ A' ∧ y ∈ A') ∨ (x ∈ B' ∧ y ∈ B') := fun x y hadj ↦
    hsep x.2 y.2 hadj
  have hcl' : (G.induce U).IsClique (A' ∩ B') := fun x hx y hy hne ↦
    hclique hx hy (Subtype.coe_injective.ne hne)
  let eA : (G.induce U).induce A' ≃g G.induce A :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  let eB : (G.induce U).induce B' ≃g G.induce B :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, Or.inr z.2⟩, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact isChordal_of_union_clique_sep hAB' hsep' hcl'
    (eA.isChordal_iff.mpr hA) (eB.isChordal_iff.mpr hB)

private lemma sep_union_of_interior {V : Type*} {G : SimpleGraph V} {S W S_in : Set V}
    (hS_in_sub : S_in ⊆ W)
    (hW_sub : ∀ w ∈ W, w ∉ S_in → w ∈ S)
    (hsep_in : ∀ ⦃a b : V⦄, a ∈ S_in → G.Adj a b → b ∈ W) :
    ∀ ⦃x y : V⦄, x ∈ S ∪ W → y ∈ S ∪ W → G.Adj x y →
      (x ∈ S ∧ y ∈ S) ∨ (x ∈ W ∧ y ∈ W) := by
  intro x y hx hy hadj
  by_cases hx_in : x ∈ S_in
  · exact .inr ⟨hS_in_sub hx_in, hsep_in hx_in hadj⟩
  · by_cases hy_in : y ∈ S_in
    · exact .inr ⟨hsep_in hy_in hadj.symm, hS_in_sub hy_in⟩
    · exact .inl ⟨hx.elim id fun h ↦ hW_sub x h hx_in, hy.elim id fun h ↦ hW_sub y h hy_in⟩

private lemma exists_mem_pair_of_walk_wing {V : Type*} {T : SimpleGraph V} {S : Set V} {u v : V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ S → T.Adj a b → b ∈ S ∪ {u, v})
    {x y : V} (p : T.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ w ∈ p.support, w = u ∨ w = v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons _ b _ hadj q ih =>
    rcases hsep hx hadj with hbS | hbu | hbv
    · obtain ⟨w, hw, hwuv⟩ := ih hbS hy
      exact ⟨w, List.mem_cons_of_mem _ hw, hwuv⟩
    · exact ⟨b, List.mem_cons_of_mem _ q.start_mem_support, Or.inl hbu⟩
    · exact ⟨b, List.mem_cons_of_mem _ q.start_mem_support, Or.inr hbv⟩

private lemma eq_of_mem_uniquePath_right_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b z : V} (hz : z ∈ (hT.uniquePath a b).support) (ha : a ∈ (hT.uniquePath z b).support) :
    z = a := by
  have happ := hT.uniquePath_append_of_mem_support hz
  have hnd := (hT.uniquePath_isPath a b).support_nodup
  rw [← happ, Walk.support_append] at hnd
  rw [← (hT.uniquePath z b).cons_tail_support, List.mem_cons] at ha
  rcases ha with rfl | ha_tail
  · rfl
  · exact ((List.nodup_append.mp hnd).2.2 a
      (hT.uniquePath a z).start_mem_support a ha_tail rfl).elim

private lemma median_eq_left_or_right_of_notMem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} {u v m : V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ S → T.Adj a b → b ∈ S ∪ {u, v})
    (hm : m ∈ S) (havoid : ∀ w ∈ (hT.uniquePath u v).support, w ∉ S) :
    hT.median u v m = u ∨ hT.median u v m = v := by
  let z := hT.median u v m
  have hzS : z ∉ S := havoid z (hT.median_mem_uniquePath_left u v m)
  obtain ⟨w, hw, hwu | hwv⟩ :=
    exists_mem_pair_of_walk_wing hsep (hT.uniquePath m z) hm hzS
  · left
    rw [hwu] at hw
    have hw_mem : u ∈ (hT.uniquePath z m).support := by
      rw [← hT.uniquePath_reverse m z, Walk.support_reverse, List.mem_reverse]
      exact hw
    exact eq_of_mem_uniquePath_right_of_mem hT (hT.median_mem_uniquePath_right u v m) hw_mem
  · right
    rw [hwv] at hw
    have hw_mem : v ∈ (hT.uniquePath z m).support := by
      rw [← hT.uniquePath_reverse m z, Walk.support_reverse, List.mem_reverse]
      exact hw
    exact eq_of_mem_uniquePath_right_of_mem hT (hT.median_mem_uniquePath_mid u v m) hw_mem

private lemma uniquePath_disjoint_of_mem_uniquePath_of_sep {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {S : Set V} {u v z : V}
    (huS : u ∉ S) (hvS : v ∉ S) (hz : z ∉ S) (hzu : z ≠ u) (hzv : z ≠ v)
    (hz_path : z ∈ (hT.uniquePath u v).support)
    (hsep : ∀ ⦃a b : V⦄, a ∈ S → T.Adj a b → b ∈ S ∪ {u, v}) :
    ∀ w ∈ (hT.uniquePath u v).support, w ∉ S := by
  classical
  have happ := hT.uniquePath_append_of_mem_support hz_path
  have hnd : ((hT.uniquePath u z).support ++ (hT.uniquePath z v).support.tail).Nodup := by
    rw [← Walk.support_append, happ]
    exact (hT.uniquePath_isPath u v).support_nodup
  have hv_notin_uz : v ∉ (hT.uniquePath u z).support := fun hv1 ↦ by
    have hv2 : v ∈ (hT.uniquePath z v).support.tail :=
      (hT.uniquePath z v).end_mem_tail_support (Walk.not_nil_of_ne hzv)
    exact (List.nodup_append.mp hnd).2.2 v hv1 v hv2 rfl
  have hu_notin_zv : u ∉ (hT.uniquePath z v).support := fun hu2 ↦ by
    rw [← (hT.uniquePath z v).cons_tail_support, List.mem_cons] at hu2
    rcases hu2 with rfl | hu2'
    · exact hzu rfl
    · exact (List.nodup_append.mp hnd).2.2 u (hT.uniquePath u z).start_mem_support u hu2' rfl
  intro w hw hwS
  rw [← happ, Walk.mem_support_append_iff] at hw
  rcases hw with hw1 | hw2
  · let q := (hT.uniquePath u z).dropUntil w hw1
    obtain ⟨a, ha_supp, hau | hav⟩ := exists_mem_pair_of_walk_wing hsep q hwS hz
    · rw [hau] at ha_supp
      have hw_ne_u : w ≠ u := fun h ↦ huS (h ▸ hwS)
      have hspec := (hT.uniquePath u z).take_spec hw1
      have hnd_uz := (hT.uniquePath_isPath u z).support_nodup
      rw [← hspec, Walk.support_append, List.nodup_append] at hnd_uz
      have hnot_u_qtail : u ∉ q.support.tail := fun hu_q ↦
        hnd_uz.2.2 u ((hT.uniquePath u z).takeUntil w hw1).start_mem_support u hu_q rfl
      rw [← q.cons_tail_support, List.mem_cons] at ha_supp
      exact hw_ne_u (ha_supp.resolve_right hnot_u_qtail).symm
    · rw [hav] at ha_supp
      exact hv_notin_uz ((hT.uniquePath u z).support_dropUntil_subset_support hw1 ha_supp)
  · let q := ((hT.uniquePath z v).takeUntil w hw2).reverse
    obtain ⟨a, ha_supp, hau | hav⟩ := exists_mem_pair_of_walk_wing hsep q hwS hz
    · rw [hau, Walk.support_reverse, List.mem_reverse] at ha_supp
      exact hu_notin_zv ((hT.uniquePath z v).support_takeUntil_subset_support hw2 ha_supp)
    · rw [hav, Walk.support_reverse, List.mem_reverse] at ha_supp
      have hw_ne_v : v ≠ w := fun h ↦ hvS (h ▸ hwS)
      exact Walk.endpoint_notMem_support_takeUntil (hT.uniquePath_isPath z v) hw2 hw_ne_v ha_supp

end SeparationHelpers

/-! ### 3. Combinatorial Farey Graphs: Construction, Connectedness, Chordality, and `idw = 1` -/

section FareyDefinition

/-- Interior vertex type of a depth-`d` Farey wing: empty at depth `0`, and recursively
`Unit ⊕ FareyWingInterior d ⊕ FareyWingInterior d` (an apex vertex plus two sub-wing interiors)
at depth `d + 1`. -/
@[expose]
def FareyWingInterior : ℕ → Type
  | 0 => Empty
  | d + 1 => Unit ⊕ FareyWingInterior d ⊕ FareyWingInterior d

/-- Finiteness of `FareyWingInterior d`. -/
instance instFiniteFareyWingInterior : ∀ d : ℕ, Finite (FareyWingInterior d)
  | 0 => inferInstanceAs (Finite Empty)
  | d + 1 =>
    have := instFiniteFareyWingInterior d
    inferInstanceAs (Finite (Unit ⊕ FareyWingInterior d ⊕ FareyWingInterior d))

/-- Vertex type of the depth-`d` combinatorial Farey graph (`main.tex:771–777`), consisting of a
root triangle `Fin 3` together with three depth-`d` Farey wing interiors. -/
abbrev FareyGraphVertex (d : ℕ) : Type :=
  Fin 3 ⊕ FareyWingInterior d ⊕ FareyWingInterior d ⊕ FareyWingInterior d

/-- Left-subwing inclusion map `Bool ⊕ FareyWingInterior d → Bool ⊕ FareyWingInterior (d + 1)`
attaching a depth-`d` wing onto `(false, apex)`. -/
def fareyWingLeftMap (d : ℕ) :
    Bool ⊕ FareyWingInterior d → Bool ⊕ FareyWingInterior (d + 1)
  | .inl false => .inl false
  | .inl true => .inr (.inl ())
  | .inr x => .inr (.inr (.inl x))

/-- Right-subwing inclusion map `Bool ⊕ FareyWingInterior d → Bool ⊕ FareyWingInterior (d + 1)`
attaching a depth-`d` wing onto `(apex, true)`. -/
def fareyWingRightMap (d : ℕ) :
    Bool ⊕ FareyWingInterior d → Bool ⊕ FareyWingInterior (d + 1)
  | .inl false => .inr (.inl ())
  | .inl true => .inl true
  | .inr x => .inr (.inr (.inr x))

/-- Definitional expansion of `fareyWingLeftMap`. -/
theorem fareyWingLeftMap_def (d : ℕ) :
    fareyWingLeftMap d = fun
      | .inl false => .inl false
      | .inl true => .inr (.inl ())
      | .inr x => .inr (.inr (.inl x)) := by
  unfold fareyWingLeftMap
  rfl

/-- Definitional expansion of `fareyWingRightMap`. -/
theorem fareyWingRightMap_def (d : ℕ) :
    fareyWingRightMap d = fun
      | .inl false => .inr (.inl ())
      | .inl true => .inl true
      | .inr x => .inr (.inr (.inr x)) := by
  unfold fareyWingRightMap
  rfl

/-- Left-subwing image of `false`. -/
@[simp, grind =] theorem fareyWingLeftMap_false (d : ℕ) :
    fareyWingLeftMap d (.inl false) = .inl false := by
  unfold fareyWingLeftMap
  rfl

/-- Left-subwing image of `true`. -/
@[simp, grind =] theorem fareyWingLeftMap_true (d : ℕ) :
    fareyWingLeftMap d (.inl true) = .inr (.inl ()) := by
  unfold fareyWingLeftMap
  rfl

/-- Left-subwing image of an interior vertex. -/
@[simp, grind =] theorem fareyWingLeftMap_inr (d : ℕ) (x : FareyWingInterior d) :
    fareyWingLeftMap d (.inr x) = .inr (.inr (.inl x)) := by
  unfold fareyWingLeftMap
  rfl

/-- Right-subwing image of `false`. -/
@[simp, grind =] theorem fareyWingRightMap_false (d : ℕ) :
    fareyWingRightMap d (.inl false) = .inr (.inl ()) := by
  unfold fareyWingRightMap
  rfl

/-- Right-subwing image of `true`. -/
@[simp, grind =] theorem fareyWingRightMap_true (d : ℕ) :
    fareyWingRightMap d (.inl true) = .inl true := by
  unfold fareyWingRightMap
  rfl

/-- Right-subwing image of an interior vertex. -/
@[simp, grind =] theorem fareyWingRightMap_inr (d : ℕ) (x : FareyWingInterior d) :
    fareyWingRightMap d (.inr x) = .inr (.inr (.inr x)) := by
  unfold fareyWingRightMap
  rfl

/-- Injectivity of `fareyWingLeftMap`. -/
theorem fareyWingLeftMap_injective (d : ℕ) : Function.Injective (fareyWingLeftMap d) := by
  rintro (a | x) (b | y) h
  · cases a <;> cases b <;> grind
  · cases a <;> grind
  · cases b <;> grind
  · grind

/-- Injectivity of `fareyWingRightMap`. -/
theorem fareyWingRightMap_injective (d : ℕ) : Function.Injective (fareyWingRightMap d) := by
  rintro (a | x) (b | y) h
  · cases a <;> cases b <;> grind
  · cases a <;> grind
  · cases b <;> grind
  · grind

private lemma fareyWingLeftMap_eq_rightMap_iff (d : ℕ)
    {x y : Bool ⊕ FareyWingInterior d} :
    fareyWingLeftMap d x = fareyWingRightMap d y ↔
      x = .inl true ∧ y = .inl false := by
  rcases x with (a | x) <;> rcases y with (b | y)
  · cases a <;> cases b <;> simp
  · cases a <;> grind
  · cases b <;> grind
  · grind

/-- Recursive adjacency relation for `wingGraph d`. -/
def wingAdj : ∀ d : ℕ, Bool ⊕ FareyWingInterior d → Bool ⊕ FareyWingInterior d → Prop
  | 0, .inl a, .inl b => a ≠ b
  | 0, .inr e, _ => e.elim
  | 0, _, .inr e => e.elim
  | d + 1, u, v =>
      (∃ a b : Bool, u = .inl a ∧ v = .inl b ∧ a ≠ b) ∨
      (∃ x y : Bool ⊕ FareyWingInterior d,
        fareyWingLeftMap d x = u ∧ fareyWingLeftMap d y = v ∧ wingAdj d x y) ∨
      (∃ x y : Bool ⊕ FareyWingInterior d,
        fareyWingRightMap d x = u ∧ fareyWingRightMap d y = v ∧ wingAdj d x y)

/-- Symmetry of `wingAdj`. -/
theorem wingAdj_symm : ∀ (d : ℕ) {u v : Bool ⊕ FareyWingInterior d},
    wingAdj d u v → wingAdj d v u
  | 0, .inl _, .inl _, h => h.symm
  | 0, .inr e, _, _ => e.elim
  | 0, _, .inr e, _ => e.elim
  | _ + 1, _, _, .inl ⟨a, b, rfl, rfl, h⟩ => .inl ⟨b, a, rfl, rfl, h.symm⟩
  | d + 1, _, _, .inr (.inl ⟨x, y, rfl, rfl, h⟩) => .inr (.inl ⟨y, x, rfl, rfl, wingAdj_symm d h⟩)
  | d + 1, _, _, .inr (.inr ⟨x, y, rfl, rfl, h⟩) =>
    .inr (.inr ⟨y, x, rfl, rfl, wingAdj_symm d h⟩)

/-- Irreflexivity of `wingAdj`. -/
theorem wingAdj_loopless : ∀ (d : ℕ) (u : Bool ⊕ FareyWingInterior d), ¬ wingAdj d u u
  | 0, .inl _, h => h rfl
  | 0, .inr e, _ => e.elim
  | d + 1, _, .inl ⟨a, b, ha, hb, h⟩ => by
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    exact h hab
  | d + 1, _, .inr (.inl ⟨x, y, hx, hy, h⟩) =>
    wingAdj_loopless d x ((fareyWingLeftMap_injective d (hx.trans hy.symm)) ▸ h)
  | d + 1, _, .inr (.inr ⟨x, y, hx, hy, h⟩) =>
    wingAdj_loopless d x ((fareyWingRightMap_injective d (hx.trans hy.symm)) ▸ h)

/-- The depth-`d` Farey wing graph on `Bool ⊕ FareyWingInterior d`, built by attaching a triangle
to `(false, true)` and gluing two depth-`d` sub-wings on `(false, apex)` and `(apex, true)`. -/
def wingGraph (d : ℕ) : SimpleGraph (Bool ⊕ FareyWingInterior d) where
  Adj := wingAdj d
  symm := ⟨fun _ _ h ↦ wingAdj_symm d h⟩
  loopless := ⟨fun u h ↦ wingAdj_loopless d u h⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.wingGraph` adjacency. -/
theorem wingGraph_adj_def (d : ℕ) (u v : Bool ⊕ FareyWingInterior d) :
    (wingGraph d).Adj u v = wingAdj d u v := by
  unfold wingGraph
  rfl

/-- Adjacency of base endpoints in `wingGraph 0`. -/
@[simp, grind =]
theorem wingGraph_zero_adj_inl_inl (a b : Bool) :
    (wingGraph 0).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  unfold wingGraph wingAdj
  exact Iff.rfl

/-- Base edge `(inl false, inl true)` of `wingGraph d`. -/
theorem wingGraph_adj_base (d : ℕ) : (wingGraph d).Adj (.inl false) (.inl true) := by
  rw [wingGraph_adj_def]
  cases d with
  | zero => exact Bool.false_ne_true
  | succ _ => exact .inl ⟨false, true, rfl, rfl, Bool.false_ne_true⟩

/-- Characterization of adjacency between base endpoints of `wingGraph d`. -/
theorem wingGraph_adj_inl_iff (d : ℕ) (a b : Bool) :
    (wingGraph d).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  refine ⟨fun h hadj ↦ ?_, fun hne ↦ ?_⟩
  · subst hadj; exact (wingGraph d).loopless.irrefl (.inl a) h
  · cases a <;> cases b
    · exact (hne rfl).elim
    · exact wingGraph_adj_base d
    · exact (wingGraph_adj_base d).symm
    · exact (hne rfl).elim

/-- Induced graph embedding of `wingGraph d` as the left sub-wing of `wingGraph (d + 1)`. -/
def fareyWingLeftEmb (d : ℕ) : wingGraph d ↪g wingGraph (d + 1) where
  toFun := fareyWingLeftMap d
  inj' := fareyWingLeftMap_injective d
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ .inr (.inl ⟨x, y, rfl, rfl, h⟩)⟩
    rcases h with ⟨a, b, hx, hy, hne⟩ | ⟨x', y', hx, hy, h⟩ | ⟨x', y', hx, hy, h⟩
    · have ha : a = false := by
        rcases x with (c | _) <;> [cases c; skip] <;> simp_all
      have hb : b = false := by
        rcases y with (c | _) <;> [cases c; skip] <;> simp_all
      exact (hne (ha.trans hb.symm)).elim
    · rwa [← fareyWingLeftMap_injective d hx, ← fareyWingLeftMap_injective d hy]
    · obtain ⟨_, hx'⟩ := (fareyWingLeftMap_eq_rightMap_iff d).mp hx.symm
      obtain ⟨_, hy'⟩ := (fareyWingLeftMap_eq_rightMap_iff d).mp hy.symm
      rw [hx', hy'] at h
      exact ((wingGraph d).loopless.irrefl _ h).elim

/-- Induced graph embedding of `wingGraph d` as the right sub-wing of `wingGraph (d + 1)`. -/
def fareyWingRightEmb (d : ℕ) : wingGraph d ↪g wingGraph (d + 1) where
  toFun := fareyWingRightMap d
  inj' := fareyWingRightMap_injective d
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ .inr (.inr ⟨x, y, rfl, rfl, h⟩)⟩
    rcases h with ⟨a, b, hx, hy, hne⟩ | ⟨x', y', hx, hy, h⟩ | ⟨x', y', hx, hy, h⟩
    · have ha : a = true := by
        rcases x with (c | _) <;> [cases c; skip] <;> simp_all
      have hb : b = true := by
        rcases y with (c | _) <;> [cases c; skip] <;> simp_all
      exact (hne (ha.trans hb.symm)).elim
    · obtain ⟨hx', _⟩ := (fareyWingLeftMap_eq_rightMap_iff d).mp hx
      obtain ⟨hy', _⟩ := (fareyWingLeftMap_eq_rightMap_iff d).mp hy
      rw [hx', hy'] at h
      exact ((wingGraph d).loopless.irrefl _ h).elim
    · rwa [← fareyWingRightMap_injective d hx, ← fareyWingRightMap_injective d hy]

/-- Evaluation of `fareyWingLeftEmb`. -/
@[simp, grind =] theorem fareyWingLeftEmb_apply (d : ℕ) (x : Bool ⊕ FareyWingInterior d) :
    fareyWingLeftEmb d x = fareyWingLeftMap d x := by
  unfold fareyWingLeftEmb
  rfl

/-- Evaluation of `fareyWingRightEmb`. -/
@[simp, grind =] theorem fareyWingRightEmb_apply (d : ℕ) (x : Bool ⊕ FareyWingInterior d) :
    fareyWingRightEmb d x = fareyWingRightMap d x := by
  unfold fareyWingRightEmb
  rfl

/-- Canonical embedding map of the `i`-th wing (`i : Fin 3`, attached to root edge `(i, i + 1)`)
into `FareyGraphVertex d`. -/
def fareyWingMap (d : ℕ) (i : Fin 3) : Bool ⊕ FareyWingInterior d → FareyGraphVertex d
  | .inl false => .inl i
  | .inl true => .inl (i + 1)
  | .inr x => match i with
    | 0 => .inr (.inl x)
    | 1 => .inr (.inr (.inl x))
    | 2 => .inr (.inr (.inr x))

/-- Definitional expansion of `fareyWingMap`. -/
theorem fareyWingMap_def (d : ℕ) (i : Fin 3) :
    fareyWingMap d i = fun
      | .inl false => .inl i
      | .inl true => .inl (i + 1)
      | .inr x => match i with
        | 0 => .inr (.inl x)
        | 1 => .inr (.inr (.inl x))
        | 2 => .inr (.inr (.inr x)) := by
  unfold fareyWingMap
  rfl

/-- Image of `false` under the `i`-th wing map. -/
@[simp, grind =] theorem fareyWingMap_false (d : ℕ) (i : Fin 3) :
    fareyWingMap d i (.inl false) = .inl i := by
  unfold fareyWingMap
  rfl

/-- Image of `true` under the `i`-th wing map. -/
@[simp, grind =] theorem fareyWingMap_true (d : ℕ) (i : Fin 3) :
    fareyWingMap d i (.inl true) = .inl (i + 1) := by
  unfold fareyWingMap
  rfl

private lemma fin3_add_one_ne (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- Injectivity of `fareyWingMap`. -/
theorem fareyWingMap_injective (d : ℕ) (i : Fin 3) :
    Function.Injective (fareyWingMap d i) := by
  rintro (a | x) (b | y) h
  · cases a <;> cases b
    · rfl
    · exact absurd (Sum.inl.inj h) (fin3_add_one_ne i)
    · exact absurd (Sum.inl.inj h).symm (fin3_add_one_ne i)
    · rfl
  · cases a <;> fin_cases i <;> simp_all [fareyWingMap]
  · cases b <;> fin_cases i <;> simp_all [fareyWingMap]
  · fin_cases i <;> simp_all [fareyWingMap]

private lemma fareyWingMap_inter_subsingleton {d : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {x x' y y' : Bool ⊕ FareyWingInterior d}
    (hx : fareyWingMap d i x = fareyWingMap d j x')
    (hy : fareyWingMap d i y = fareyWingMap d j y') :
    x = y := by
  rcases x with (a | x) <;> rcases x' with (a' | x')
  · rcases y with (b | y) <;> rcases y' with (b' | y')
    · cases a <;> cases a' <;> cases b <;> cases b' <;> fin_cases i <;> fin_cases j <;>
        simp_all [fareyWingMap]
    · fin_cases i <;> fin_cases j <;> cases b <;> simp_all [fareyWingMap]
    · fin_cases i <;> fin_cases j <;> cases b' <;> simp_all [fareyWingMap]
    · fin_cases i <;> fin_cases j <;> simp_all [fareyWingMap]
  · cases a <;> fin_cases i <;> fin_cases j <;> simp_all [fareyWingMap]
  · cases a' <;> fin_cases i <;> fin_cases j <;> simp_all [fareyWingMap]
  · fin_cases i <;> fin_cases j <;> simp_all [fareyWingMap]

/-- The depth-`d` combinatorial Farey graph `fareyGraph d` on `FareyGraphVertex d` (`D_{d+1}` in
`main.tex:771–777`), obtained by gluing a copy of `wingGraph d` onto each edge `(i, i + 1)` of
the root triangle `K₃` on `Fin 3`. -/
def fareyGraph (d : ℕ) : SimpleGraph (FareyGraphVertex d) where
  Adj u v :=
    (∃ a b : Fin 3, u = .inl a ∧ v = .inl b ∧ a ≠ b) ∨
    (∃ (i : Fin 3) (x y : Bool ⊕ FareyWingInterior d),
      fareyWingMap d i x = u ∧ fareyWingMap d i y = v ∧ (wingGraph d).Adj x y)
  symm := ⟨by
    rintro u v (⟨a, b, rfl, rfl, h⟩ | ⟨i, x, y, rfl, rfl, h⟩)
    · exact .inl ⟨b, a, rfl, rfl, h.symm⟩
    · exact .inr ⟨i, y, x, rfl, rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro u (⟨a, b, ha, hb, h⟩ | ⟨i, x, y, hx, hy, h⟩)
    · exact h (Sum.inl.inj (ha.symm.trans hb))
    · exact (wingGraph d).loopless.irrefl x ((fareyWingMap_injective d i (hx.trans hy.symm)) ▸ h)⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.fareyGraph` adjacency. -/
theorem fareyGraph_adj_def (d : ℕ) (u v : FareyGraphVertex d) :
    (fareyGraph d).Adj u v ↔
      (∃ a b : Fin 3, u = .inl a ∧ v = .inl b ∧ a ≠ b) ∨
      (∃ (i : Fin 3) (x y : Bool ⊕ FareyWingInterior d),
        fareyWingMap d i x = u ∧ fareyWingMap d i y = v ∧ (wingGraph d).Adj x y) := by
  unfold fareyGraph
  exact Iff.rfl

/-- Adjacency between root triangle vertices in `fareyGraph d`. -/
@[simp, grind =]
theorem fareyGraph_adj_inl_inl (d : ℕ) (a b : Fin 3) :
    (fareyGraph d).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ (fareyGraph_adj_def d _ _).mpr (.inl ⟨a, b, rfl, rfl, hne⟩)⟩
  subst heq
  exact (fareyGraph d).loopless.irrefl (.inl a) h

/-- Induced graph embedding of the `i`-th depth-`d` wing `wingGraph d` into `fareyGraph d`. -/
def fareyWingEmb (d : ℕ) (i : Fin 3) : wingGraph d ↪g fareyGraph d where
  toFun := fareyWingMap d i
  inj' := fareyWingMap_injective d i
  map_rel_iff' {x y} := by
    rw [fareyGraph_adj_def]
    refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨i, x, y, rfl, rfl, h⟩⟩
    rcases h with ⟨a, b, hx, hy, hne⟩ | ⟨j, x', y', hx, hy, h⟩
    · rcases x with (cx | x) <;> rcases y with (cy | y)
      · rw [wingGraph_adj_inl_iff]
        rintro rfl
        exact hne (Sum.inl.inj (hx.symm.trans hy))
      · fin_cases i <;> simp_all [fareyWingMap]
      · fin_cases i <;> simp_all [fareyWingMap]
      · fin_cases i <;> simp_all [fareyWingMap]
    · by_cases hij : i = j
      · subst hij
        have hx' : x' = x := fareyWingMap_injective d i hx
        have hy' : y' = y := fareyWingMap_injective d i hy
        rwa [← hx', ← hy']
      · have hxy : x = y := fareyWingMap_inter_subsingleton hij hx.symm hy.symm
        subst hxy
        exact ((wingGraph d).loopless.irrefl x |> fun _ ↦
          (fareyGraph d).loopless.irrefl (fareyWingMap d i x)
            ((fareyGraph_adj_def d _ _).mpr (.inr ⟨j, x', y', hx, hy, h⟩))).elim

/-- Evaluation of `fareyWingEmb`. -/
@[simp, grind =]
theorem fareyWingEmb_apply (d : ℕ) (i : Fin 3) (x : Bool ⊕ FareyWingInterior d) :
    fareyWingEmb d i x = fareyWingMap d i x := by
  unfold fareyWingEmb
  rfl

end FareyDefinition

/-! ### 4. Connectedness, Chordality, and `idw = 1` of `fareyGraph` -/

section FareyConnectedAndChordal

/-- Every depth-`d` Farey wing graph `wingGraph d` is connected. -/
theorem wingGraph_connected : ∀ d : ℕ, (wingGraph d).Connected
  | 0 => by
    refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨.inl false⟩⟩
    rcases u with (a | e) <;> [skip; exact e.elim]
    rcases v with (b | e) <;> [skip; exact e.elim]
    cases a <;> cases b
    · exact .refl _
    · exact (wingGraph_adj_base 0).reachable
    · exact (wingGraph_adj_base 0).symm.reachable
    · exact .refl _
  | d + 1 => by
    have ih := wingGraph_connected d
    have to_false : ∀ u : Bool ⊕ FareyWingInterior (d + 1),
        (wingGraph (d + 1)).Reachable (.inl false) u := fun u ↦ by
      rcases u with (a | u)
      · cases a
        · exact .refl _
        · exact (wingGraph_adj_base (d + 1)).reachable
      · rcases u with ⟨⟩ | x | x
        · exact (ih (.inl false) (.inl true)).map (fareyWingLeftEmb d).toHom
        · exact (ih (.inl false) (.inr x)).map (fareyWingLeftEmb d).toHom
        · have h1 : (wingGraph (d + 1)).Reachable (.inl false) (.inl true) :=
            (wingGraph_adj_base (d + 1)).reachable
          have h2 : (wingGraph (d + 1)).Reachable (.inl true) (.inr (.inr (.inr x))) :=
            (ih (.inl true) (.inr x)).map (fareyWingRightEmb d).toHom
          exact h1.trans h2
    exact (connected_iff _).mpr
      ⟨fun u v ↦ (to_false u).symm.trans (to_false v), ⟨.inl false⟩⟩

/-- Every depth-`d` combinatorial Farey graph `fareyGraph d` is connected. -/
theorem fareyGraph_connected (d : ℕ) : (fareyGraph d).Connected := by
  have to_zero : ∀ u : FareyGraphVertex d, (fareyGraph d).Reachable (.inl 0) u := fun u ↦ by
    rcases u with i | x | x | x
    · by_cases hi : i = 0
      · subst hi; exact .refl _
      · exact ((fareyGraph_adj_inl_inl d 0 i).mpr (Ne.symm hi)).reachable
    · exact ((wingGraph_connected d) (.inl false) (.inr x)).map (fareyWingEmb d 0).toHom
    · have h01 : (fareyGraph d).Reachable (.inl 0) (.inl 1) :=
        ((fareyGraph_adj_inl_inl d 0 1).mpr (by decide)).reachable
      have h1x : (fareyGraph d).Reachable (.inl 1) (.inr (.inr (.inl x))) :=
        ((wingGraph_connected d) (.inl false) (.inr x)).map (fareyWingEmb d 1).toHom
      exact h01.trans h1x
    · have h02 : (fareyGraph d).Reachable (.inl 0) (.inl 2) :=
        ((fareyGraph_adj_inl_inl d 0 2).mpr (by decide)).reachable
      have h2x : (fareyGraph d).Reachable (.inl 2) (.inr (.inr (.inr x))) :=
        ((wingGraph_connected d) (.inl false) (.inr x)).map (fareyWingEmb d 2).toHom
      exact h02.trans h2x
  exact (connected_iff _).mpr ⟨fun u v ↦ (to_zero u).symm.trans (to_zero v), ⟨.inl 0⟩⟩

private lemma wingGraph_left_sep (d : ℕ) :
    ∀ ⦃a b : Bool ⊕ FareyWingInterior (d + 1)⦄,
      a ∈ fareyWingLeftMap d '' Set.range Sum.inr → (wingGraph (d + 1)).Adj a b →
        b ∈ fareyWingLeftMap d '' Set.range Sum.inr ∪ {.inl false, .inr (.inl ())} := by
  rintro a b ⟨y, ⟨z, rfl⟩, rfl⟩ hadj
  rcases hadj with ⟨c₁, c₂, h1, _, _⟩ | ⟨x', y', _, hy, _⟩ | ⟨x', _, hx, _, _⟩
  · simp at h1
  · subst hy
    rcases y' with (c | w)
    · cases c
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · exact .inl ⟨.inr w, ⟨w, rfl⟩, rfl⟩
  · rcases x' with (c | w) <;> [cases c; skip] <;> grind

private lemma wingGraph_right_sep (d : ℕ) :
    ∀ ⦃a b : Bool ⊕ FareyWingInterior (d + 1)⦄,
      a ∈ fareyWingRightMap d '' Set.range Sum.inr → (wingGraph (d + 1)).Adj a b →
        b ∈ fareyWingRightMap d '' Set.range Sum.inr ∪ {.inr (.inl ()), .inl true} := by
  rintro a b ⟨y, ⟨z, rfl⟩, rfl⟩ hadj
  rcases hadj with ⟨c₁, c₂, h1, _, _⟩ | ⟨x', _, hx, _, _⟩ | ⟨x', y', _, hy, _⟩
  · simp at h1
  · rcases x' with (c | w) <;> [cases c; skip] <;> grind
  · subst hy
    rcases y' with (c | w)
    · cases c
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · exact .inl ⟨.inr w, ⟨w, rfl⟩, rfl⟩

/-- Every depth-`d` Farey wing graph `wingGraph d` is chordal. -/
theorem wingGraph_isChordal : ∀ d : ℕ, (wingGraph d).IsChordal
  | 0 => by
    let e : (⊤ : SimpleGraph (Fin 2)) ≃g wingGraph 0 :=
      { toEquiv :=
          { toFun := fun i ↦ if i = 0 then .inl false else .inl true
            invFun := fun | .inl false => 0 | .inl true => 1 | .inr e => e.elim
            left_inv := fun i ↦ by fin_cases i <;> rfl
            right_inv := fun
              | .inl false => rfl
              | .inl true => rfl
              | .inr e => e.elim }
        map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp }
    exact e.isChordal_iff.mp isChordal_top
  | d + 1 => by
    have ih := wingGraph_isChordal d
    let T₀ : Set (Bool ⊕ FareyWingInterior (d + 1)) :=
      {.inl false, .inl true, .inr (.inl ())}
    let L : Set (Bool ⊕ FareyWingInterior (d + 1)) := Set.range (fareyWingLeftMap d)
    let R : Set (Bool ⊕ FareyWingInterior (d + 1)) := Set.range (fareyWingRightMap d)
    have hT₀_top : (wingGraph (d + 1)).induce T₀ = ⊤ := by
      ext u v
      simp only [induce_adj, top_adj, ne_eq]
      refine ⟨fun h heq ↦ (wingGraph (d + 1)).ne_of_adj h (congrArg Subtype.val heq),
        fun hne ↦ ?_⟩
      have hune : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
      have hu := u.2; have hv := v.2
      simp only [T₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hft : (wingGraph (d + 1)).Adj (.inl false) (.inl true) := wingGraph_adj_base (d + 1)
      have hfm : (wingGraph (d + 1)).Adj (.inl false) (.inr (.inl ())) :=
        (fareyWingLeftEmb d).map_rel_iff.mpr (wingGraph_adj_base d)
      have hmt : (wingGraph (d + 1)).Adj (.inr (.inl ())) (.inl true) :=
        (fareyWingRightEmb d).map_rel_iff.mpr (wingGraph_adj_base d)
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv]
      exacts [(hune (hu.trans hv.symm)).elim, hft, hfm, hft.symm,
        (hune (hu.trans hv.symm)).elim, hmt.symm, hfm.symm, hmt,
        (hune (hu.trans hv.symm)).elim]
    have hT₀_ch : ((wingGraph (d + 1)).induce T₀).IsChordal := by
      rw [hT₀_top]
      exact isChordal_top
    have hL_ch : ((wingGraph (d + 1)).induce L).IsChordal :=
      (fareyWingLeftEmb d).isoInduceRange.isChordal_iff.mp ih
    have hR_ch : ((wingGraph (d + 1)).induce R).IsChordal :=
      (fareyWingRightEmb d).isoInduceRange.isChordal_iff.mp ih
    have hsep_TL : ∀ ⦃x y : Bool ⊕ FareyWingInterior (d + 1)⦄,
        x ∈ T₀ ∪ L → y ∈ T₀ ∪ L → (wingGraph (d + 1)).Adj x y →
          (x ∈ T₀ ∧ y ∈ T₀) ∨ (x ∈ L ∧ y ∈ L) := by
      refine sep_union_of_interior (S_in := fareyWingLeftMap d '' Set.range Sum.inr) ?_ ?_ ?_
      · rintro _ ⟨x', _, rfl⟩
        exact ⟨x', rfl⟩
      · rintro _ ⟨x', rfl⟩ hx_not
        rcases x' with (c | w)
        · cases c <;> simp [T₀]
        · exact (hx_not ⟨.inr w, ⟨w, rfl⟩, rfl⟩).elim
      · intro a b ha hadj
        rcases wingGraph_left_sep d ha hadj with ⟨y, _, rfl⟩ | (rfl | rfl)
        · exact ⟨y, rfl⟩
        · exact ⟨.inl false, rfl⟩
        · exact ⟨.inl true, rfl⟩
    have hcl_TL : (wingGraph (d + 1)).IsClique (T₀ ∩ L) := by
      intro x hx y hy hne
      rcases hx with ⟨hxT, x', rfl⟩
      rcases hy with ⟨hyT, y', rfl⟩
      rcases x' with (a | x') <;> rcases y' with (b | y')
      · cases a <;> cases b
        · exact (hne rfl).elim
        · exact (fareyWingLeftEmb d).map_rel_iff.mpr (wingGraph_adj_base d)
        · exact (fareyWingLeftEmb d).map_rel_iff.mpr (wingGraph_adj_base d).symm
        · exact (hne rfl).elim
      · simp [T₀] at hyT; grind
      · simp [T₀] at hxT; grind
      · simp [T₀] at hxT; grind
    have hTL_ch : ((wingGraph (d + 1)).induce (T₀ ∪ L)).IsChordal :=
      isChordal_induce_union_of_clique_sep hsep_TL hcl_TL hT₀_ch hL_ch
    have huniv : (T₀ ∪ L) ∪ R = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases u with (a | u)
      · cases a
        · exact .inl (.inl (by simp [T₀]))
        · exact .inr ⟨.inl true, rfl⟩
      · rcases u with ⟨⟩ | x | x
        · exact .inl (.inl (by simp [T₀]))
        · exact .inl (.inr ⟨.inr x, rfl⟩)
        · exact .inr ⟨.inr x, rfl⟩
    have hsep_TLR : ∀ ⦃x y : Bool ⊕ FareyWingInterior (d + 1)⦄,
        (wingGraph (d + 1)).Adj x y → (x ∈ T₀ ∪ L ∧ y ∈ T₀ ∪ L) ∨ (x ∈ R ∧ y ∈ R) := fun x y ↦ by
      refine sep_union_of_interior (S := T₀ ∪ L) (W := R)
        (S_in := fareyWingRightMap d '' Set.range Sum.inr) ?_ ?_ ?_
        (huniv.symm ▸ Set.mem_univ x) (huniv.symm ▸ Set.mem_univ y)
      · rintro _ ⟨x', _, rfl⟩
        exact ⟨x', rfl⟩
      · rintro _ ⟨x', rfl⟩ hx_not
        rcases x' with (c | w)
        · cases c <;> simp [T₀]
        · exact (hx_not ⟨.inr w, ⟨w, rfl⟩, rfl⟩).elim
      · intro a b ha hadj
        rcases wingGraph_right_sep d ha hadj with ⟨y, _, rfl⟩ | (rfl | rfl)
        · exact ⟨y, rfl⟩
        · exact ⟨.inl false, rfl⟩
        · exact ⟨.inl true, rfl⟩
    have hcl_TLR : (wingGraph (d + 1)).IsClique ((T₀ ∪ L) ∩ R) := by
      intro x hx y hy hne
      rcases hx with ⟨hxTL, x', rfl⟩
      rcases hy with ⟨hyTL, y', rfl⟩
      rcases x' with (a | x') <;> rcases y' with (b | y')
      · cases a <;> cases b
        · exact (hne rfl).elim
        · exact (fareyWingRightEmb d).map_rel_iff.mpr (wingGraph_adj_base d)
        · exact (fareyWingRightEmb d).map_rel_iff.mpr (wingGraph_adj_base d).symm
        · exact (hne rfl).elim
      · simp [T₀, L] at hyTL; grind
      · simp [T₀, L] at hxTL; grind
      · simp [T₀, L] at hxTL; grind
    exact isChordal_of_union_clique_sep huniv hsep_TLR hcl_TLR hTL_ch hR_ch

private lemma fareyGraph_wing_sep (d : ℕ) (i : Fin 3) :
    ∀ ⦃a b : FareyGraphVertex d⦄,
      a ∈ fareyWingMap d i '' Set.range Sum.inr → (fareyGraph d).Adj a b →
        b ∈ fareyWingMap d i '' Set.range Sum.inr ∪ {.inl i, .inl (i + 1)} := by
  rintro a b ⟨y, ⟨z, rfl⟩, rfl⟩ hadj
  rcases hadj with ⟨a₁, b₁, ha, _, _⟩ | ⟨j, x', y', ha, hb, _⟩
  · fin_cases i <;> simp [fareyWingMap] at ha
  · have hij : i = j := by
      rcases x' with (c | w)
      · cases c <;> fin_cases i <;> simp [fareyWingMap] at ha
      · fin_cases i <;> fin_cases j <;> simp_all [fareyWingMap]
    subst hij
    subst hb
    rcases y' with (c | w)
    · cases c
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · exact .inl ⟨.inr w, ⟨w, rfl⟩, rfl⟩

/-- Every depth-`d` combinatorial Farey graph `fareyGraph d` is chordal (`main.tex:779`). -/
theorem fareyGraph_isChordal (d : ℕ) : (fareyGraph d).IsChordal := by
  let K : Set (FareyGraphVertex d) := Set.range Sum.inl
  let W : Fin 3 → Set (FareyGraphVertex d) := fun i ↦ Set.range (fareyWingMap d i)
  have hK_top : (fareyGraph d).induce K = ⊤ := by
    ext u v
    simp only [induce_adj, top_adj, ne_eq]
    obtain ⟨a, ha⟩ := u.2
    obtain ⟨b, hb⟩ := v.2
    refine ⟨fun h heq ↦ (fareyGraph d).ne_of_adj h (congrArg Subtype.val heq), fun hne ↦ ?_⟩
    have hab : a ≠ b := fun h ↦ hne (Subtype.ext (ha.symm.trans (h ▸ hb)))
    rw [← ha, ← hb]
    exact (fareyGraph_adj_inl_inl d a b).mpr hab
  have hK_ch : ((fareyGraph d).induce K).IsChordal := by rw [hK_top]; exact isChordal_top
  have hW_ch : ∀ i : Fin 3, ((fareyGraph d).induce (W i)).IsChordal := fun i ↦
    (fareyWingEmb d i).isoInduceRange.isChordal_iff.mp (wingGraph_isChordal d)
  have hstep : ∀ (S : Set (FareyGraphVertex d)) (i : Fin 3),
      K ⊆ S → (∀ j : Fin 3, j ≠ i → Disjoint (fareyWingMap d i '' Set.range Sum.inr) S) →
      ((fareyGraph d).induce S).IsChordal → ((fareyGraph d).induce (S ∪ W i)).IsChordal := by
    intro S i hKS hdisj hS_ch
    have hsep : ∀ ⦃x y : FareyGraphVertex d⦄,
        x ∈ S ∪ W i → y ∈ S ∪ W i → (fareyGraph d).Adj x y →
          (x ∈ S ∧ y ∈ S) ∨ (x ∈ W i ∧ y ∈ W i) := by
      refine sep_union_of_interior (S_in := fareyWingMap d i '' Set.range Sum.inr) ?_ ?_ ?_
      · rintro _ ⟨x', _, rfl⟩
        exact ⟨x', rfl⟩
      · rintro _ ⟨x', rfl⟩ hx_not
        rcases x' with (c | w)
        · cases c <;> exact hKS ⟨_, rfl⟩
        · exact (hx_not ⟨.inr w, ⟨w, rfl⟩, rfl⟩).elim
      · intro a b ha hadj
        rcases fareyGraph_wing_sep d i ha hadj with ⟨y, _, rfl⟩ | (rfl | rfl)
        · exact ⟨y, rfl⟩
        · exact ⟨.inl false, rfl⟩
        · exact ⟨.inl true, rfl⟩
    have hcl : (fareyGraph d).IsClique (S ∩ W i) := by
      intro x hx y hy hne
      rcases hx with ⟨hxS, x', rfl⟩
      rcases hy with ⟨hyS, y', rfl⟩
      rcases x' with (a | x') <;> rcases y' with (b | y')
      · cases a <;> cases b
        · exact (hne rfl).elim
        · exact (fareyWingEmb d i).map_rel_iff.mpr (wingGraph_adj_base d)
        · exact (fareyWingEmb d i).map_rel_iff.mpr (wingGraph_adj_base d).symm
        · exact (hne rfl).elim
      · exact (Set.disjoint_left.mp (hdisj (i + 1) (fin3_add_one_ne i).symm)
          ⟨.inr y', ⟨y', rfl⟩, rfl⟩ hyS).elim
      · exact (Set.disjoint_left.mp (hdisj (i + 1) (fin3_add_one_ne i).symm)
          ⟨.inr x', ⟨x', rfl⟩, rfl⟩ hxS).elim
      · exact (Set.disjoint_left.mp (hdisj (i + 1) (fin3_add_one_ne i).symm)
          ⟨.inr x', ⟨x', rfl⟩, rfl⟩ hxS).elim
    exact isChordal_induce_union_of_clique_sep hsep hcl hS_ch (hW_ch i)
  have hS1 : ((fareyGraph d).induce (K ∪ W 0)).IsChordal := by
    refine hstep K 0 Set.Subset.rfl (fun _ _ ↦ Set.disjoint_left.mpr ?_) hK_ch
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ ⟨a, ha⟩
    simp [fareyWingMap] at ha
  have hS2 : ((fareyGraph d).induce ((K ∪ W 0) ∪ W 1)).IsChordal := by
    refine hstep (K ∪ W 0) 1 Set.subset_union_left (fun _ _ ↦ Set.disjoint_left.mpr ?_) hS1
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ (⟨a, ha⟩ | ⟨x', hx'⟩)
    · simp [fareyWingMap] at ha
    · rcases x' with (c | x') <;> [cases c; skip] <;> simp [fareyWingMap] at hx'
  have hS3 : ((fareyGraph d).induce (((K ∪ W 0) ∪ W 1) ∪ W 2)).IsChordal := by
    refine hstep ((K ∪ W 0) ∪ W 1) 2
      (Set.subset_union_left.trans Set.subset_union_left)
      (fun _ _ ↦ Set.disjoint_left.mpr ?_) hS2
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ ((⟨a, ha⟩ | ⟨x', hx'⟩) | ⟨x', hx'⟩)
    · simp [fareyWingMap] at ha
    · rcases x' with (c | x') <;> [cases c; skip] <;> simp [fareyWingMap] at hx'
    · rcases x' with (c | x') <;> [cases c; skip] <;> simp [fareyWingMap] at hx'
  have huniv : ((K ∪ W 0) ∪ W 1) ∪ W 2 = Set.univ := by
    ext u
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases u with i | x | x | x
    · exact .inl (.inl (.inl ⟨i, rfl⟩))
    · exact .inl (.inl (.inr ⟨.inr x, rfl⟩))
    · exact .inl (.inr ⟨.inr x, rfl⟩)
    · exact .inr ⟨.inr x, rfl⟩
  rw [huniv] at hS3
  let isoUniv : (fareyGraph d).induce (Set.univ : Set (FareyGraphVertex d)) ≃g fareyGraph d :=
    { toEquiv := Equiv.Set.univ _, map_rel_iff' := Iff.rfl }
  exact (isoUniv.isChordal_iff).mp hS3

/-- Every depth-`d` combinatorial Farey graph `fareyGraph d` has inner diameter-width `1`
(`main.tex:779–780`). -/
theorem fareyGraph_idw_eq_one (d : ℕ) : (fareyGraph d).idw = 1 := by
  apply le_antisymm (fareyGraph_isChordal d).idw_le_one
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, idw_eq_zero_iff]
  intro hbot
  have hadj : (fareyGraph d).Adj (.inl 0) (.inl 1) :=
    (fareyGraph_adj_inl_inl d 0 1).mpr (by decide)
  rw [hbot] at hadj
  exact hadj

end FareyConnectedAndChordal

/-! ### 5. Spanning-Tree Distortion Lower Bound and Main Counterexample -/

section FareyLowerBound

private lemma sep_comp_wing {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {f : wingGraph (d + 1) ↪g G}
    (hsep_G : ∀ ⦃a b : V⦄, a ∈ f '' Set.range Sum.inr → G.Adj a b →
      b ∈ f '' Set.range Sum.inr ∪ {f (.inl false), f (.inl true)})
    (e : wingGraph d ↪g wingGraph (d + 1))
    (he_sub : ∀ x : FareyWingInterior d, ∃ y : FareyWingInterior (d + 1), e (.inr x) = .inr y)
    (he_sep : ∀ ⦃a b : Bool ⊕ FareyWingInterior (d + 1)⦄,
      a ∈ e '' Set.range Sum.inr → (wingGraph (d + 1)).Adj a b →
        b ∈ e '' Set.range Sum.inr ∪ {e (.inl false), e (.inl true)}) :
    ∀ ⦃a b : V⦄, a ∈ (f.comp e) '' Set.range Sum.inr → G.Adj a b →
      b ∈ (f.comp e) '' Set.range Sum.inr ∪
        {(f.comp e) (.inl false), (f.comp e) (.inl true)} := by
  rintro a b ⟨x, ⟨y, rfl⟩, rfl⟩ hadj
  obtain ⟨y', hy'⟩ := he_sub y
  have ha_in : f (e (.inr y)) ∈ f '' Set.range Sum.inr := ⟨.inr y', ⟨y', rfl⟩, by rw [hy']⟩
  have hb_range : ∃ b' : Bool ⊕ FareyWingInterior (d + 1), f b' = b := by
    rcases hsep_G ha_in hadj with ⟨b', _, rfl⟩ | (rfl | rfl)
    exacts [⟨b', rfl⟩, ⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  obtain ⟨b', rfl⟩ := hb_range
  rcases he_sep ⟨.inr y, ⟨y, rfl⟩, rfl⟩ (f.map_rel_iff.mp hadj) with
    ⟨z, ⟨w, rfl⟩, rfl⟩ | (rfl | rfl)
  · exact .inl ⟨.inr w, ⟨w, rfl⟩, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private lemma wing_dist_ge {V : Type*} {G T : SimpleGraph V} (hT : IsSpanningSubtree G T) :
    ∀ (d : ℕ) (f : wingGraph d ↪g G),
      (∀ ⦃a b : V⦄, a ∈ f '' Set.range Sum.inr → G.Adj a b →
        b ∈ f '' Set.range Sum.inr ∪ {f (.inl false), f (.inl true)}) →
      (∀ w ∈ (hT.isTree.uniquePath (f (.inl false)) (f (.inl true))).support,
        w ∉ f '' Set.range Sum.inr) →
      ∃ a b : V, G.Adj a b ∧ T.dist (f (.inl false)) (f (.inl true)) + d ≤ T.dist a b
  | 0, f, _, _ =>
    ⟨f (.inl false), f (.inl true), f.map_rel_iff.mpr (wingGraph_adj_base 0), by omega⟩
  | d + 1, f, hsep_G, havoid => by
    let u := f (.inl false)
    let v := f (.inl true)
    let m := f (.inr (.inl ()))
    let S_in := f '' Set.range Sum.inr
    have hm_mem : m ∈ S_in := ⟨.inr (.inl ()), ⟨.inl (), rfl⟩, rfl⟩
    have hu_notin : u ∉ S_in := by
      rintro ⟨x, ⟨y, rfl⟩, hx⟩
      cases f.injective hx
    have hv_notin : v ∉ S_in := by
      rintro ⟨x, ⟨y, rfl⟩, hx⟩
      cases f.injective hx
    have hsep_T : ∀ ⦃a b : V⦄, a ∈ S_in → T.Adj a b → b ∈ S_in ∪ {u, v} :=
      fun _ _ ha hadj ↦ hsep_G ha (hT.le hadj)
    have hz_uv : hT.isTree.median u v m = u ∨ hT.isTree.median u v m = v :=
      median_eq_left_or_right_of_notMem hT.isTree hsep_T hm_mem havoid
    have hu_ne_v : u ≠ v := f.injective.ne (by simp)
    have hm_ne_u : m ≠ u := f.injective.ne (by simp)
    have hm_ne_v : m ≠ v := f.injective.ne (by simp)
    rcases hz_uv with hz_eq | hz_eq
    · let fR : wingGraph d ↪g G := f.comp (fareyWingRightEmb d)
      let S_R := fR '' Set.range Sum.inr
      have hS_R_sub : S_R ⊆ S_in := by
        rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
        exact ⟨.inr (.inr (.inr y)), ⟨.inr (.inr y), rfl⟩, rfl⟩
      have hu_notin_R : u ∉ S_R := fun h ↦ hu_notin (hS_R_sub h)
      have hm_notin_R : m ∉ S_R := by
        rintro ⟨x, ⟨y, rfl⟩, hx⟩
        cases f.injective hx
      have hv_notin_R : v ∉ S_R := fun h ↦ hv_notin (hS_R_sub h)
      have hsep_R : ∀ ⦃a b : V⦄, a ∈ S_R → G.Adj a b →
          b ∈ S_R ∪ {fR (.inl false), fR (.inl true)} :=
        sep_comp_wing hsep_G (fareyWingRightEmb d) (fun y ↦ ⟨.inr (.inr y), rfl⟩)
          (wingGraph_right_sep d)
      have hsep_RT : ∀ ⦃a b : V⦄, a ∈ S_R → T.Adj a b → b ∈ S_R ∪ {m, v} :=
        fun _ _ ha hadj ↦ hsep_R ha (hT.le hadj)
      have hu_mem_mv : u ∈ (hT.isTree.uniquePath m v).support := by
        rw [← hT.isTree.uniquePath_reverse v m, Walk.support_reverse, List.mem_reverse, ← hz_eq]
        exact hT.isTree.median_mem_uniquePath_mid u v m
      have havoid_R : ∀ w ∈ (hT.isTree.uniquePath m v).support, w ∉ S_R :=
        uniquePath_disjoint_of_mem_uniquePath_of_sep hT.isTree hm_notin_R hv_notin_R hu_notin_R
          hm_ne_u.symm hu_ne_v hu_mem_mv hsep_RT
      have hadd := hT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hu_mem_mv
      have hpos : 1 ≤ T.dist m u := hT.isTree.connected.pos_dist_of_ne hm_ne_u
      obtain ⟨a, b, hadj, hdist⟩ := wing_dist_ge hT d fR hsep_R havoid_R
      have hdist' : T.dist m v + d ≤ T.dist a b := hdist
      refine ⟨a, b, hadj, ?_⟩
      change T.dist u v + (d + 1) ≤ T.dist a b
      omega
    · let fL : wingGraph d ↪g G := f.comp (fareyWingLeftEmb d)
      let S_L := fL '' Set.range Sum.inr
      have hS_L_sub : S_L ⊆ S_in := by
        rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
        exact ⟨.inr (.inr (.inl y)), ⟨.inr (.inl y), rfl⟩, rfl⟩
      have hv_notin_L : v ∉ S_L := fun h ↦ hv_notin (hS_L_sub h)
      have hu_notin_L : u ∉ S_L := fun h ↦ hu_notin (hS_L_sub h)
      have hm_notin_L : m ∉ S_L := by
        rintro ⟨x, ⟨y, rfl⟩, hx⟩
        cases f.injective hx
      have hsep_L : ∀ ⦃a b : V⦄, a ∈ S_L → G.Adj a b →
          b ∈ S_L ∪ {fL (.inl false), fL (.inl true)} :=
        sep_comp_wing hsep_G (fareyWingLeftEmb d) (fun y ↦ ⟨.inr (.inl y), rfl⟩)
          (wingGraph_left_sep d)
      have hsep_LT : ∀ ⦃a b : V⦄, a ∈ S_L → T.Adj a b → b ∈ S_L ∪ {u, m} :=
        fun _ _ ha hadj ↦ hsep_L ha (hT.le hadj)
      have hv_mem_um : v ∈ (hT.isTree.uniquePath u m).support := by
        rw [← hz_eq]
        exact hT.isTree.median_mem_uniquePath_right u v m
      have havoid_L : ∀ w ∈ (hT.isTree.uniquePath u m).support, w ∉ S_L :=
        uniquePath_disjoint_of_mem_uniquePath_of_sep hT.isTree hu_notin_L hm_notin_L hv_notin_L
          hu_ne_v.symm hm_ne_v.symm hv_mem_um hsep_LT
      have hadd := hT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hv_mem_um
      have hpos : 1 ≤ T.dist v m := hT.isTree.connected.pos_dist_of_ne hm_ne_v.symm
      obtain ⟨a, b, hadj, hdist⟩ := wing_dist_ge hT d fL hsep_L havoid_L
      have hdist' : T.dist u m + d ≤ T.dist a b := hdist
      refine ⟨a, b, hadj, ?_⟩
      change T.dist u v + (d + 1) ≤ T.dist a b
      omega

/-- For every spanning subtree `T` of `fareyGraph d`, its cycle-distortion is at least `d + 2`
(`main.tex:777`). -/
theorem add_two_le_cycleDistortion_fareyGraph (d : ℕ)
    {T : SimpleGraph (FareyGraphVertex d)} (hT : IsSpanningSubtree (fareyGraph d) T) :
    (d + 2 : ℕ∞) ≤ cycleDistortion (fareyGraph d) T := by
  let z₀ := hT.isTree.median (.inl (0 : Fin 3)) (.inl 1) (.inl 2)
  have hz_choice : ∃ i : Fin 3,
      z₀ ∉ fareyWingMap d i '' Set.range Sum.inr ∪ {.inl i, .inl (i + 1)} := by
    rcases hz : z₀ with j | x | x | x
    · fin_cases j
      · exact ⟨1, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
      · exact ⟨2, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
      · exact ⟨0, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
    · exact ⟨1, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
    · exact ⟨2, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
    · exact ⟨0, by rintro (⟨y, ⟨w, rfl⟩, hy⟩ | h) <;> [simp [fareyWingMap] at hy; simp at h]⟩
  obtain ⟨i, hi_notin⟩ := hz_choice
  let f := fareyWingEmb d i
  let u := f (.inl false)
  let v := f (.inl true)
  let S := f '' Set.range Sum.inr
  have hu_eq : u = .inl i := rfl
  have hv_eq : v = .inl (i + 1) := rfl
  have hz_mem : z₀ ∈ (hT.isTree.uniquePath u v).support := by
    rw [hu_eq, hv_eq]
    fin_cases i
    · exact hT.isTree.median_mem_uniquePath_left (.inl 0) (.inl 1) (.inl 2)
    · exact hT.isTree.median_mem_uniquePath_mid (.inl 0) (.inl 1) (.inl 2)
    · change z₀ ∈ (hT.isTree.uniquePath (.inl 2) (.inl 0)).support
      rw [← hT.isTree.uniquePath_reverse (.inl 0) (.inl 2), Walk.support_reverse, List.mem_reverse]
      exact hT.isTree.median_mem_uniquePath_right (.inl 0) (.inl 1) (.inl 2)
  have hu_notin : u ∉ S := by
    rintro ⟨y, ⟨w, rfl⟩, hy⟩
    cases f.injective hy
  have hv_notin : v ∉ S := by
    rintro ⟨y, ⟨w, rfl⟩, hy⟩
    cases f.injective hy
  have hz_notinS : z₀ ∉ S := fun h ↦ hi_notin (.inl h)
  have hz_ne_u : z₀ ≠ u := fun h ↦ hi_notin (.inr (.inl h))
  have hz_ne_v : z₀ ≠ v := fun h ↦ hi_notin (.inr (.inr h))
  have hsep_G : ∀ ⦃a b : FareyGraphVertex d⦄,
      a ∈ S → (fareyGraph d).Adj a b → b ∈ S ∪ {u, v} := fun _ _ ha hadj ↦
    fareyGraph_wing_sep d i ha hadj
  have hsep_T : ∀ ⦃a b : FareyGraphVertex d⦄,
      a ∈ S → T.Adj a b → b ∈ S ∪ {u, v} := fun _ _ ha hadj ↦
    hsep_G ha (hT.le hadj)
  have havoid : ∀ w ∈ (hT.isTree.uniquePath u v).support, w ∉ S :=
    uniquePath_disjoint_of_mem_uniquePath_of_sep hT.isTree hu_notin hv_notin hz_notinS
      hz_ne_u hz_ne_v hz_mem hsep_T
  have hadd := hT.isTree.dist_add_dist_eq_of_mem_uniquePath_support hz_mem
  have h1 : 1 ≤ T.dist u z₀ := hT.isTree.connected.pos_dist_of_ne hz_ne_u.symm
  have h2 : 1 ≤ T.dist z₀ v := hT.isTree.connected.pos_dist_of_ne hz_ne_v
  obtain ⟨a, b, hadj, hdist⟩ := wing_dist_ge hT d f hsep_G havoid
  have hdist' : T.dist u v + d ≤ T.dist a b := hdist
  have hle_dist : d + 2 ≤ T.dist a b := by omega
  have hed : ((d + 2 : ℕ) : ℕ∞) ≤ T.edist a b := by
    rw [← (hT.isTree.connected a b).coe_dist_eq_edist, Nat.cast_le]
    exact hle_dist
  calc
    (d + 2 : ℕ∞) = ((d + 2 : ℕ) : ℕ∞) := by norm_cast
    _ ≤ T.edist a b := hed
    _ ≤ cycleDistortion (fareyGraph d) T := edist_le_cycleDistortion_of_adj hadj

/-- Corollary of `add_two_le_cycleDistortion_fareyGraph`: every spanning subtree `T` of
`fareyGraph d` has cycle-distortion at least `d + 1`. -/
theorem add_one_le_cycleDistortion_fareyGraph (d : ℕ)
    {T : SimpleGraph (FareyGraphVertex d)} (hT : IsSpanningSubtree (fareyGraph d) T) :
    (d + 1 : ℕ∞) ≤ cycleDistortion (fareyGraph d) T :=
  le_trans (by simp) (add_two_le_cycleDistortion_fareyGraph d hT)

/-- **Counterexample Theorem (`\label{counterex}`, `main.tex:267–269, 768–798`)**: for every
natural number `k`, there exists a finite connected simple graph `G` with `G.idw = 1` such that
every spanning subtree `T` of `G` has cycle-distortion at least `k`. -/
theorem exists_finite_connected_idw_eq_one_le_cycleDistortion :
    ∀ k : ℕ, ∃ (V : Type) (G : SimpleGraph V), Finite V ∧
      G.Connected ∧ G.idw = 1 ∧
        ∀ T : SimpleGraph V, IsSpanningSubtree G T → (k : ℕ∞) ≤ cycleDistortion G T := by
  intro k
  refine ⟨FareyGraphVertex k, fareyGraph k, inferInstance, fareyGraph_connected k,
    fareyGraph_idw_eq_one k, fun T hT ↦ ?_⟩
  exact le_trans (by norm_cast; omega) (add_two_le_cycleDistortion_fareyGraph k hT)

end FareyLowerBound

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for
`Papers.arxiv_2306_13282.idw_le_two_mul_cycleDistortion` on `⊤ : SimpleGraph (Fin 3)` with
spanning path `pathGraph 3`. -/
theorem idw_le_two_mul_cycleDistortion_witness_top_three :
    (⊤ : SimpleGraph (Fin 3)).idw = 1 ∧
      IsSpanningSubtree (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) ∧
      (⊤ : SimpleGraph (Fin 3)).idw ≤
        2 * cycleDistortion (⊤ : SimpleGraph (Fin 3)) (pathGraph 3) :=
  ⟨idw_top, isSpanningSubtree_witnesses.1,
    idw_le_two_mul_cycleDistortion isSpanningSubtree_witnesses.1⟩

/-- Concrete `[Nontrivial]` witness on `fareyGraph 0` (`K₃`): connected with `idw = 1`, admitting a
spanning subtree of cycle-distortion `2`, and forcing cycle-distortion `≥ 2` on every spanning
subtree. -/
theorem fareyGraph_zero_witness :
    (fareyGraph 0).Connected ∧ (fareyGraph 0).idw = 1 ∧
      (∃ T : SimpleGraph (FareyGraphVertex 0),
        IsSpanningSubtree (fareyGraph 0) T ∧ cycleDistortion (fareyGraph 0) T = 2) ∧
      ∀ T : SimpleGraph (FareyGraphVertex 0),
        IsSpanningSubtree (fareyGraph 0) T → (2 : ℕ∞) ≤ cycleDistortion (fareyGraph 0) T := by
  refine ⟨fareyGraph_connected 0, fareyGraph_idw_eq_one 0, ?_, fun T hT ↦ ?_⟩
  · let e : Fin 3 ≃ FareyGraphVertex 0 :=
      { toFun := Sum.inl
        invFun := fun | .inl i => i | .inr x => by rcases x with h | h | h <;> exact h.elim
        left_inv := fun _ ↦ rfl
        right_inv := fun | .inl _ => rfl | .inr x => by rcases x with h | h | h <;> exact h.elim }
    let T : SimpleGraph (FareyGraphVertex 0) := (pathGraph 3).comap e.symm
    let eIso : pathGraph 3 ≃g T :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by simp [T] }
    have hT_sub : T ≤ fareyGraph 0 := fun u v hadj ↦ by
      rcases u with a | x <;> [skip; rcases x with h | h | h <;> exact h.elim]
      rcases v with b | x <;> [skip; rcases x with h | h | h <;> exact h.elim]
      exact (fareyGraph_adj_inl_inl 0 a b).mpr (eIso.symm.map_adj_iff.mpr hadj).ne
    have hT_span : IsSpanningSubtree (fareyGraph 0) T :=
      isSpanningSubtree_iff.mpr ⟨hT_sub, eIso.isTree_iff.mp (isTree_pathGraph_add_one 2)⟩
    have hcd_le : cycleDistortion (fareyGraph 0) T ≤ 2 := by
      rw [cycleDistortion_le_iff]
      intro u v _
      rcases u with a | x <;> [skip; rcases x with h | h | h <;> exact h.elim]
      rcases v with b | x <;> [skip; rcases x with h | h | h <;> exact h.elim]
      have hed : T.edist (e a) (e b) = (pathGraph 3).edist a b := eIso.edist_eq a b
      have h1_le_2 : (1 : ℕ∞) ≤ 2 := by decide
      have h2 : (pathGraph 3).edist a b ≤ 2 := by
        fin_cases a <;> fin_cases b
        · simp
        · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 0 1)).le.trans h1_le_2
        · exact edist_le (Walk.cons (by decide : (pathGraph 3).Adj 0 1)
            (Walk.cons (by decide : (pathGraph 3).Adj 1 2) .nil))
        · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 0)).le.trans h1_le_2
        · simp
        · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 2)).le.trans h1_le_2
        · exact edist_le (Walk.cons (by decide : (pathGraph 3).Adj 2 1)
            (Walk.cons (by decide : (pathGraph 3).Adj 1 0) .nil))
        · exact (edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 2 1)).le.trans h1_le_2
        · simp
      exact hed.le.trans h2
    have hcd_ge : (2 : ℕ∞) ≤ cycleDistortion (fareyGraph 0) T := by
      simpa using add_two_le_cycleDistortion_fareyGraph 0 hT_span
    exact ⟨T, hT_span, le_antisymm hcd_le hcd_ge⟩
  · simpa using add_two_le_cycleDistortion_fareyGraph 0 hT

/-- Concrete `[Nontrivial]` witness on `fareyGraph 1` (6 vertices): connected with `idw = 1`, and
forcing cycle-distortion `≥ 3` on every spanning subtree. -/
theorem fareyGraph_one_witness :
    (fareyGraph 1).Connected ∧ (fareyGraph 1).idw = 1 ∧
      ∀ T : SimpleGraph (FareyGraphVertex 1),
        IsSpanningSubtree (fareyGraph 1) T → (3 : ℕ∞) ≤ cycleDistortion (fareyGraph 1) T :=
  ⟨fareyGraph_connected 1, fareyGraph_idw_eq_one 1, fun _ hT ↦ by
    have h := add_two_le_cycleDistortion_fareyGraph 1 hT
    norm_num at h ⊢
    exact h⟩

end Witnesses

end Papers.arxiv_2306_13282
