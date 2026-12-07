module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.RawMapping
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf-Preservation Repair and Full `RawMapping` Normalization

Completes the normalization of unvalidated ancestor-preserving mappings (`RawMapping`) into
contraction-valid `DeformationMapping`s without increasing cost (`arXiv:2308.08484`, Section 2).

## Main results

* `RawMapping.exists_deformationMapping_le`: every `RawMapping T₁ T₂` admits a contraction-valid
  `DeformationMapping T₁ T₂` of cost at most `M.cost`.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

namespace RawMapping

private theorem canonicalPathSet_replace_leaf {T : EdgeMergeTree V} {K : Finset V}
    (hsub : K ⊆ T.verts) (hr : T.root ∈ K) {a b : V}
    (haK : a ∈ K) (har : a ≠ T.root)
    (ha_leaf_K : (T.restrictRooted K hsub hr).IsLeaf a)
    (hbV : b ∈ T.verts) (hab : T.IsStrictAncestor a b) :
    let K' := insert b (K.erase a)
    (b ∉ K) ∧
    (T.canonicalPathSet K' b =
      T.canonicalPathSet K a ∪
        ((T.verts.erase T.root).filter fun w ↦ T.IsStrictAncestor a w ∧ T.IsAncestor w b)) ∧
    (Disjoint (T.canonicalPathSet K a)
      ((T.verts.erase T.root).filter fun w ↦ T.IsStrictAncestor a w ∧ T.IsAncestor w b)) ∧
    (∀ v ∈ K'.erase T.root, v ≠ b → T.canonicalPathSet K' v = T.canonicalPathSet K v) ∧
    (T.delCost K' +
      ∑ w ∈ (T.verts.erase T.root).filter (fun w ↦ T.IsStrictAncestor a w ∧ T.IsAncestor w b),
        T.weight w = T.delCost K) := by
  classical
  intro K'
  have hno_desc_a : ∀ z ∈ K, ¬ T.IsStrictAncestor a z := by
    intro z hzK haz
    have haz_r : (T.restrictRooted K hsub hr).IsStrictAncestor a z :=
      ⟨(T.restrictRooted_isAncestor_iff hsub hr haK hzK).mpr haz.1, haz.2⟩
    exact RootedTree.not_isStrictAncestor_of_isLeaf ha_leaf_K haz_r
  have hbK : b ∉ K := fun h ↦ hno_desc_a b h hab
  have hba : b ≠ a := hab.2.symm
  have hbr : b ≠ T.root := by
    rintro rfl
    have := hab.depth_lt; rw [T.depth_root] at this; omega
  have hisPr_ab : ∀ x, T.IsStrictAncestor a x → T.IsStrictAncestor x b → T.IsPruned K' x := by
    intro x hax hxb
    have hxV : x ∈ T.verts := (RootedTree.isAncestor_iff.mp hax.1).2.1
    have hxK : x ∉ K := fun h ↦ hno_desc_a x h hax
    have hxK' : x ∉ K' := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hxb.2 rfl
      · exact hxK (Finset.mem_erase.mp h).2
    obtain ⟨cx, hcx_ch, hcx_anc, _⟩ := T.exists_unique_child_isAncestor hxb
    refine ⟨hxV, hxK', ?_⟩
    rw [RootedTree.activeBranchCount_eq_card]
    have hcx_act : cx ∈ T.activeChildren K' x :=
      RootedTree.mem_activeChildren.mpr ⟨hcx_ch, b, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hcx_anc, Finset.mem_insert_self b _⟩⟩
    have hsub_act : T.activeChildren K' x ⊆ {cx} := by
      intro ch hch
      have hchm := RootedTree.mem_activeChildren.mp hch
      obtain ⟨y, hy⟩ := hchm.2
      have hym := Finset.mem_inter.mp hy
      have hch_y := RootedTree.mem_descendants.mp hym.1
      have hch_ch := RootedTree.mem_children.mp hchm.1
      have hxy : T.IsStrictAncestor x y := by
        have h1 : T.IsStrictAncestor x ch := T.isStrictAncestor_iff_parent.mpr
          ⟨hch_ch.1, hch_ch.2.1, by rw [hch_ch.2.2]; exact T.isAncestor_refl hxV⟩
        exact ⟨h1.1.trans hch_y, fun h ↦ by
          have hd1 := h1.depth_lt; have hd2 := hch_y.depth_le; rw [h] at hd1; omega⟩
      have hay : T.IsStrictAncestor a y :=
        ⟨hax.1.trans hxy.1, fun h ↦ by
          have hd1 := hax.depth_lt; have hd2 := hxy.depth_lt; rw [h] at hd1; omega⟩
      rcases Finset.mem_insert.mp hym.2 with rfl | hyK
      · obtain ⟨c0, _, _, huniq⟩ := T.exists_unique_child_isAncestor hxb
        exact Finset.mem_singleton.mpr
          ((huniq ch hchm.1 hch_y).trans (huniq cx hcx_ch hcx_anc).symm)
      · exact absurd hay (hno_desc_a y (Finset.mem_erase.mp hyK).2)
    rw [Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hcx_act),
      Finset.card_singleton]
  have ha_pruned' : T.IsPruned K' a := by
    have haK' : a ∉ K' := fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | h
      · exact hba heq.symm
      · exact (Finset.mem_erase.mp h).1 rfl
    obtain ⟨ca, hca_ch, hca_anc, _⟩ := T.exists_unique_child_isAncestor hab
    refine ⟨hsub haK, haK', ?_⟩
    rw [RootedTree.activeBranchCount_eq_card]
    have hca_act : ca ∈ T.activeChildren K' a :=
      RootedTree.mem_activeChildren.mpr ⟨hca_ch, b, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hca_anc, Finset.mem_insert_self b _⟩⟩
    have hsub_act : T.activeChildren K' a ⊆ {ca} := by
      intro ch hch
      have hchm := RootedTree.mem_activeChildren.mp hch
      obtain ⟨y, hy⟩ := hchm.2
      have hym := Finset.mem_inter.mp hy
      have hch_y := RootedTree.mem_descendants.mp hym.1
      have hch_ch := RootedTree.mem_children.mp hchm.1
      have hay : T.IsStrictAncestor a y := by
        have h1 : T.IsStrictAncestor a ch := T.isStrictAncestor_iff_parent.mpr
          ⟨hch_ch.1, hch_ch.2.1, by rw [hch_ch.2.2]; exact T.isAncestor_refl (hsub haK)⟩
        exact ⟨h1.1.trans hch_y, fun h ↦ by
          have hd1 := h1.depth_lt; have hd2 := hch_y.depth_le; rw [h] at hd1; omega⟩
      rcases Finset.mem_insert.mp hym.2 with rfl | hyK
      · obtain ⟨c0, _, _, huniq⟩ := T.exists_unique_child_isAncestor hab
        exact Finset.mem_singleton.mpr
          ((huniq ch hchm.1 hch_y).trans (huniq ca hca_ch hca_anc).symm)
      · exact absurd hay (hno_desc_a y (Finset.mem_erase.mp hyK).2)
    rw [Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hca_act),
      Finset.card_singleton]
  have hisPr_not_below : ∀ x, ¬ T.IsAncestor a x → (T.IsPruned K' x ↔ T.IsPruned K x) := by
    intro x hnax
    have hxa : x ≠ a := fun h ↦ hnax (by rw [h]; exact T.isAncestor_refl (hsub haK))
    have hxb : x ≠ b := fun h ↦ hnax (h ▸ hab.1)
    have hx_nmem : x ∉ K' ↔ x ∉ K := by
      simp [K', Finset.mem_insert, Finset.mem_erase, hxb, hxa]
    simp only [RootedTree.isPruned_iff, hx_nmem, RootedTree.activeBranchCount_eq_card]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hact : T.activeChildren K' x = T.activeChildren K x := by
      ext ch
      simp only [RootedTree.mem_activeChildren, Finset.nonempty_iff_ne_empty, ne_eq]
      refine and_congr_right fun hch_mem ↦ ?_
      have hch_m := RootedTree.mem_children.mp hch_mem
      constructor
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        rcases Finset.mem_insert.mp hym.2 with rfl | hyK
        · have hch_b := RootedTree.mem_descendants.mp hym.1
          rcases T.isAncestor_total_of_isAncestor hch_b hab.1 with h1 | h1
          · exact he a (Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr h1, haK⟩)
          · by_cases hach : a = ch
            · subst hach
              exact he a (Finset.mem_inter.mpr
                ⟨RootedTree.mem_descendants.mpr (T.isAncestor_refl (hsub haK)), haK⟩)
            · have hap : T.IsAncestor a (T.parent ch) :=
                (T.isStrictAncestor_iff_parent.mp ⟨h1, hach⟩).2.2
              rw [hch_m.2.2] at hap
              exact absurd hap hnax
        · exact he y (Finset.mem_inter.mpr ⟨hym.1, (Finset.mem_erase.mp hyK).2⟩)
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        by_cases hya : y = a
        · subst hya
          exact he b (Finset.mem_inter.mpr
            ⟨RootedTree.mem_descendants.mpr ((RootedTree.mem_descendants.mp hym.1).trans hab.1),
              Finset.mem_insert_self b _⟩)
        · exact he y (Finset.mem_inter.mpr
            ⟨hym.1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hya, hym.2⟩)⟩)
    rw [hact]
  let P_ab : Finset V :=
    (T.verts.erase T.root).filter fun w ↦ T.IsStrictAncestor a w ∧ T.IsAncestor w b
  have hcan_b : T.canonicalPathSet K' b = T.canonicalPathSet K a ∪ P_ab := by
    ext w
    rw [Finset.mem_union, RootedTree.mem_canonicalPathSet, RootedTree.mem_canonicalPathSet,
      Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hwV, hwr, hwb, hcan⟩
      rcases T.isAncestor_total_of_isAncestor hwb hab.1 with hwa | haw
      · left
        refine ⟨hwV, hwr, hwa, fun x hxV hwx hxa ↦ ?_⟩
        have hxb : T.IsStrictAncestor x b :=
          ⟨hxa.1.trans hab.1, fun h ↦ by
            have hd1 := hxa.depth_lt; have hd2 := hab.depth_lt; rw [h] at hd1; omega⟩
        have hnax : ¬ T.IsAncestor a x := fun h ↦ hxa.2 (h.antisymm hxa.1).symm
        exact (hisPr_not_below x hnax).mp (hcan x hxV hwx hxb)
      · by_cases hwa_eq : w = a
        · subst hwa_eq
          exact Or.inl ⟨hwV, hwr, T.isAncestor_refl hwV, fun x _ hwx hxa ↦
            absurd (hwx.antisymm hxa.1) (Ne.symm hxa.2)⟩
        · right
          exact ⟨⟨hwr, hwV⟩, ⟨haw, Ne.symm hwa_eq⟩, hwb⟩
    · rintro (⟨hwV, hwr, hwa, hcan⟩ | ⟨⟨hwr, hwV⟩, haw, hwb⟩)
      · refine ⟨hwV, hwr, hwa.trans hab.1, fun x hxV hwx hxb ↦ ?_⟩
        by_cases hxa : x = a
        · subst hxa; exact ha_pruned'
        · rcases T.isAncestor_total_of_isAncestor hxb.1 hab.1 with h_le | h_le
          · have hxa_s : T.IsStrictAncestor x a := ⟨h_le, hxa⟩
            have hnax : ¬ T.IsAncestor a x := fun h ↦ hxa (h.antisymm h_le).symm
            exact (hisPr_not_below x hnax).mpr (hcan x hxV hwx hxa_s)
          · have hax : T.IsStrictAncestor a x := ⟨h_le, Ne.symm hxa⟩
            exact hisPr_ab x hax hxb
      · refine ⟨hwV, hwr, hwb, fun x hxV hwx hxb ↦ ?_⟩
        have hax : T.IsStrictAncestor a x :=
          ⟨haw.1.trans hwx, fun h ↦ by
            have hd1 := haw.depth_lt; have hd2 := hwx.depth_le; rw [h] at hd1; omega⟩
        exact hisPr_ab x hax hxb
  have hdisj : Disjoint (T.canonicalPathSet K a) P_ab := by
    rw [Finset.disjoint_left]
    intro w hwa hwp
    have hwam := RootedTree.mem_canonicalPathSet.mp hwa
    have hwpm := Finset.mem_filter.mp hwp
    exact hwpm.2.1.2 (hwpm.2.1.1.antisymm hwam.2.2.1)
  have hcan_other : ∀ v ∈ K'.erase T.root, v ≠ b →
      T.canonicalPathSet K' v = T.canonicalPathSet K v := by
    intro v hv hvb
    have hvm := Finset.mem_erase.mp hv
    have hvK : v ∈ K := by
      rcases Finset.mem_insert.mp hvm.2 with rfl | hv'
      · exact absurd rfl hvb
      · exact (Finset.mem_erase.mp hv').2
    have hnav : ¬ T.IsStrictAncestor a v := hno_desc_a v hvK
    ext w
    constructor
    · intro hw
      obtain ⟨hwV, hwr, hwv, hmid⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      have hnax : ¬ T.IsAncestor a x := fun hax ↦
        hnav ⟨hax.trans hxv.1, fun heq ↦ by
          have hd1 := hax.depth_le; have hd2 := hxv.depth_lt; rw [heq] at hd1; omega⟩
      exact (hisPr_not_below x hnax).mp (hmid x hxV hwx hxv)
    · intro hw
      obtain ⟨hwV, hwr, hwv, hmid⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      have hnax : ¬ T.IsAncestor a x := fun hax ↦
        hnav ⟨hax.trans hxv.1, fun heq ↦ by
          have hd1 := hax.depth_le; have hd2 := hxv.depth_lt; rw [heq] at hd1; omega⟩
      exact (hisPr_not_below x hnax).mpr (hmid x hxV hwx hxv)
  have hdel : T.delCost K' + ∑ w ∈ P_ab, T.weight w = T.delCost K := by
    rw [EdgeMergeTree.delCost_eq_sub, EdgeMergeTree.delCost_eq_sub]
    have hker1 : K'.erase T.root = insert b ((K.erase T.root).erase a) := by
      ext x; simp only [K', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, rfl | ⟨hxa, hxK⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxa, hxr, hxK⟩
      · rintro (rfl | ⟨hxa, hxr, hxK⟩)
        · exact ⟨hbr, Or.inl rfl⟩
        · exact ⟨hxr, Or.inr ⟨hxa, hxK⟩⟩
    have hker0 : K.erase T.root = insert a ((K.erase T.root).erase a) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro hx; by_cases hxa : x = a <;> [exact Or.inl hxa; exact Or.inr ⟨hxa, hx⟩]
      · rintro (rfl | hx)
        · exact ⟨har, haK⟩
        · exact hx.2
    have hb_nmem : b ∉ (K.erase T.root).erase a := fun h ↦
      hbK (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have ha_nmem : a ∉ (K.erase T.root).erase a := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hsum1 : ∑ v ∈ K'.erase T.root, T.inducedWeight K' v =
        T.inducedWeight K' b + ∑ v ∈ (K.erase T.root).erase a, T.inducedWeight K' v := by
      conv_lhs => rw [hker1]
      rw [Finset.sum_insert hb_nmem]
    have hsum2 : ∑ v ∈ K.erase T.root, T.inducedWeight K v =
        T.inducedWeight K a + ∑ v ∈ (K.erase T.root).erase a, T.inducedWeight K v := by
      conv_lhs => rw [hker0]
      rw [Finset.sum_insert ha_nmem]
    have hwb : T.inducedWeight K' b = T.inducedWeight K a + ∑ w ∈ P_ab, T.weight w := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum, hcan_b,
        Finset.sum_union hdisj]
    have hrest : ∑ v ∈ (K.erase T.root).erase a, T.inducedWeight K' v =
        ∑ v ∈ (K.erase T.root).erase a, T.inducedWeight K v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : v ∈ K'.erase T.root := by
        rw [hker1]; exact Finset.mem_insert_of_mem hv
      have hv2 : v ≠ b := fun h ↦ hb_nmem (h ▸ hv)
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        hcan_other v hv1 hv2]
    linarith
  exact ⟨hbK, hcan_b, hdisj, hcan_other, hdel⟩

private noncomputable def badLeafCount
    (T : EdgeMergeTree V) (K : Finset V) (hsub : K ⊆ T.verts) (hr : T.root ∈ K) : ℕ :=
  (K.filter fun a ↦ (T.restrictRooted K hsub hr).IsLeaf a ∧ ¬ T.IsLeaf a).card

private theorem replaceLeafStep₁ {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂)
    (hroot1 : M.K₁.card = 1 ∨ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1)
    (hroot2 : M.K₂.card = 1 ∨ (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root = 1)
    (hinner1 : ∀ u ∈ M.K₁, u ≠ T₁.root → (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg u ≠ 1)
    (hinner2 : ∀ v ∈ M.K₂, v ≠ T₂.root → (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg v ≠ 1)
    {a : V} (haK : a ∈ M.K₁)
    (ha_leaf_K : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsLeaf a)
    (ha_not_leaf : ¬ T₁.IsLeaf a) :
    ∃ M' : RawMapping T₁ T₂,
      badLeafCount T₁ M'.K₁ M'.hsub₁ M'.hr₁ < badLeafCount T₁ M.K₁ M.hsub₁ M.hr₁ ∧
      M'.K₂ = M.K₂ ∧
      (M'.K₁.card = 1 ∨ (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg T₁.root = 1) ∧
      (M'.K₂.card = 1 ∨ (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg T₂.root = 1) ∧
      (∀ u ∈ M'.K₁, u ≠ T₁.root → (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg u ≠ 1) ∧
      (∀ v ∈ M'.K₂, v ≠ T₂.root → (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg v ≠ 1) ∧
      M'.cost ≤ M.cost := by
  classical
  have har : a ≠ T₁.root := by simpa only [restrictRooted_root] using ha_leaf_K.2.1
  have haV : a ∈ T₁.verts := M.hsub₁ haK
  have ha_deg_pos : T₁.deg a ≠ 0 := fun h0 ↦ ha_not_leaf ⟨haV, har, h0⟩
  rw [RootedTree.deg_eq_card_children] at ha_deg_pos
  obtain ⟨ch, hch⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha_deg_pos)
  have hch_m := RootedTree.mem_children.mp hch
  obtain ⟨b, hb_leaf, hch_b⟩ := T₁.exists_leaf_descendant hch_m.1 hch_m.2.1
  have hab : T₁.IsStrictAncestor a b := by
    have h1 : T₁.IsStrictAncestor a ch := T₁.isStrictAncestor_iff_parent.mpr
      ⟨hch_m.1, hch_m.2.1, by rw [hch_m.2.2]; exact T₁.isAncestor_refl haV⟩
    exact ⟨h1.1.trans hch_b, fun h ↦ by
      have hd1 := h1.depth_lt; have hd2 := hch_b.depth_le; rw [h] at hd1; omega⟩
  have hbV : b ∈ T₁.verts := hb_leaf.1
  have hrep := canonicalPathSet_replace_leaf M.hsub₁ M.hr₁ haK har ha_leaf_K hbV hab
  have hbK : b ∉ M.K₁ := hrep.1
  let K₁' := insert b (M.K₁.erase a)
  have hsub₁' : K₁' ⊆ T₁.verts := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbV
    · exact M.hsub₁ (Finset.mem_erase.mp hx).2
  have hr₁' : T₁.root ∈ K₁' :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har.symm, M.hr₁⟩)
  have hno_desc_a : ∀ z ∈ M.K₁, ¬ T₁.IsStrictAncestor a z := by
    intro z hzK haz
    have haz_r : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsStrictAncestor a z :=
      ⟨(T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ haK hzK).mpr haz.1, haz.2⟩
    exact RootedTree.not_isStrictAncestor_of_isLeaf ha_leaf_K haz_r
  have hanc_l : ∀ x ∈ M.K₁.erase a, T₁.IsAncestor x b ↔ T₁.IsAncestor x a := by
    intro x hx
    have hxm := Finset.mem_erase.mp hx
    constructor
    · intro hxb
      rcases T₁.isAncestor_total_of_isAncestor hxb hab.1 with hxa | hax
      · exact hxa
      · exfalso; exact hno_desc_a x hxm.2 ⟨hax, hxm.1.symm⟩
    · intro hxa; exact hxa.trans hab.1
  have hanc_r : ∀ x ∈ M.K₁.erase a, T₁.IsAncestor b x ↔ T₁.IsAncestor a x := by
    intro x hx
    have hxm := Finset.mem_erase.mp hx
    constructor
    · intro hbx
      exfalso
      have hxb : x ≠ b := fun h ↦ hbK (h ▸ hxm.2)
      exact RootedTree.not_isStrictAncestor_of_isLeaf hb_leaf ⟨hbx, hxb.symm⟩
    · intro hax
      exfalso; exact hno_desc_a x hxm.2 ⟨hax, hxm.1.symm⟩
  let f1 : V → V := fun x ↦ if x = a then b else x
  let g1 : V → V := fun y ↦ if y = b then a else y
  let hiso1 : TreeIso (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁)
      (T₁.restrictRooted K₁' hsub₁' hr₁') := by
    refine TreeIso.ofIsAncestorIff f1 g1 ?_ ?_ ?_ ?_ ?_ ?_
    · intro v hv; rw [restrictRooted_verts] at hv ⊢
      by_cases hva : v = a
      · simp [f1, hva, K₁']
      · simp only [f1, hva, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩)
    · intro w hw; rw [restrictRooted_verts] at hw ⊢
      by_cases hwb : w = b
      · simp [g1, hwb, haK]
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · simp [g1, hwb, (Finset.mem_erase.mp hw).2]
    · intro v hv; rw [restrictRooted_verts] at hv
      by_cases hva : v = a
      · simp [f1, g1, hva]
      · have hvb : v ≠ b := fun h ↦ hbK (h ▸ hv)
        simp [f1, g1, hva, hvb]
    · intro w hw; rw [restrictRooted_verts] at hw
      by_cases hwb : w = b
      · simp [f1, g1, hwb]
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · simp [f1, g1, hwb, (Finset.mem_erase.mp hw).1]
    · simp [f1, har.symm]
    · intro u hu v hv
      rw [restrictRooted_verts] at hu hv
      have hfu : f1 u ∈ K₁' := by
        by_cases hua : u = a
        · simp [f1, hua, K₁']
        · simp only [f1, hua, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hua, hu⟩)
      have hfv : f1 v ∈ K₁' := by
        by_cases hva : v = a
        · simp [f1, hva, K₁']
        · simp only [f1, hva, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩)
      rw [T₁.restrictRooted_isAncestor_iff hsub₁' hr₁' hfu hfv,
        T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hu hv]
      by_cases hua : u = a <;> by_cases hva : v = a
      · subst hua; subst hva; simp [f1, T₁.isAncestor_refl hbV, T₁.isAncestor_refl haV]
      · subst hua; simp only [f1, ↓reduceIte, hva]
        exact hanc_r v (Finset.mem_erase.mpr ⟨hva, hv⟩)
      · subst hva; simp only [f1, ↓reduceIte, hua]
        exact hanc_l u (Finset.mem_erase.mpr ⟨hua, hu⟩)
      · simp [f1, hua, hva]
  let M' : RawMapping T₁ T₂ :=
    { K₁ := K₁', K₂ := M.K₂, hsub₁ := hsub₁', hsub₂ := M.hsub₂, hr₁ := hr₁', hr₂ := M.hr₂,
      iso := hiso1.symm.trans M.iso }
  have hroot1' : M'.K₁.card = 1 ∨ (T₁.restrictRooted K₁' hsub₁' hr₁').deg T₁.root = 1 := by
    have hcard_eq : K₁'.card = M.K₁.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hbK (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem haK, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, haK⟩)]
    rcases hroot1 with h1 | h1
    · left; exact hcard_eq.trans h1
    · right
      have hdeg := hiso1.deg_eq (by rw [restrictRooted_verts]; exact M.hr₁)
      have hmr : hiso1.toFun T₁.root = T₁.root := by
        simpa [restrictRooted_root] using hiso1.map_root
      rw [hmr] at hdeg
      exact hdeg.trans h1
  have hinner1' : ∀ u ∈ K₁', u ≠ T₁.root → (T₁.restrictRooted K₁' hsub₁' hr₁').deg u ≠ 1 := by
    intro w hw hwr
    have hgw : hiso1.invFun w ∈ M.K₁ := by
      simpa [restrictRooted_verts] using hiso1.inv_mem w (by rw [restrictRooted_verts]; exact hw)
    have hgw_ne : hiso1.invFun w ≠ T₁.root := by
      intro hr
      have := congrArg hiso1.toFun hr
      rw [hiso1.right_inv w (by rw [restrictRooted_verts]; exact hw)] at this
      have hmr : hiso1.toFun T₁.root = T₁.root := by
        simpa [restrictRooted_root] using hiso1.map_root
      rw [hmr] at this
      exact hwr this
    have hdeg := hiso1.deg_eq (by rw [restrictRooted_verts]; exact hgw)
    rw [hiso1.right_inv w (by rw [restrictRooted_verts]; exact hw)] at hdeg
    rw [hdeg]
    exact hinner1 _ hgw hgw_ne
  have hbad_lt : badLeafCount T₁ K₁' hsub₁' hr₁' < badLeafCount T₁ M.K₁ M.hsub₁ M.hr₁ := by
    unfold badLeafCount
    have hsub_bad :
        (K₁'.filter fun w ↦ (T₁.restrictRooted K₁' hsub₁' hr₁').IsLeaf w ∧ ¬ T₁.IsLeaf w) ⊆
          (M.K₁.filter fun u ↦
            (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsLeaf u ∧ ¬ T₁.IsLeaf u).erase a := by
      intro w hw
      have hwm := Finset.mem_filter.mp hw
      have hwb : w ≠ b := fun h ↦ hwm.2.2 (h ▸ hb_leaf)
      have hwK : w ∈ M.K₁ := by
        rcases Finset.mem_insert.mp hwm.1 with rfl | h'
        · exact absurd rfl hwb
        · exact (Finset.mem_erase.mp h').2
      have hwa : w ≠ a := by
        rcases Finset.mem_insert.mp hwm.1 with rfl | h'
        · exact absurd rfl hwb
        · exact (Finset.mem_erase.mp h').1
      have hw_leaf_M : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsLeaf w := by
        have hiff := hiso1.map_isLeaf_iff (by rw [restrictRooted_verts]; exact hwK)
        have hfw_eq : hiso1.toFun w = w := by simp [hiso1, f1, hwa]
        rw [hfw_eq] at hiff
        exact hiff.mp hwm.2.1
      exact Finset.mem_erase.mpr ⟨hwa, Finset.mem_filter.mpr ⟨hwK, hw_leaf_M, hwm.2.2⟩⟩
    have ha_in : a ∈ M.K₁.filter
        fun u ↦ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsLeaf u ∧ ¬ T₁.IsLeaf u :=
      Finset.mem_filter.mpr ⟨haK, ha_leaf_K, ha_not_leaf⟩
    exact (Finset.card_le_card hsub_bad).trans_lt (Finset.card_erase_lt_of_mem ha_in)
  have hcost : M'.cost ≤ M.cost := by
    rw [cost_eq, cost_eq, relabelCost_eq_sum, relabelCost_eq_sum]
    let P_ab : Finset V :=
      (T₁.verts.erase T₁.root).filter fun w ↦ T₁.IsStrictAncestor a w ∧ T₁.IsAncestor w b
    let δ : ℝ := ∑ w ∈ P_ab, T₁.weight w
    have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun w hw ↦ by
      have hm := Finset.mem_erase.mp (Finset.mem_filter.mp hw).1
      exact le_of_lt (T₁.weight_pos w hm.2 hm.1)
    have hb_ne_root : b ≠ T₁.root := fun h ↦ hbK (h ▸ M.hr₁)
    have hker1 : K₁'.erase T₁.root = insert b ((M.K₁.erase T₁.root).erase a) := by
      ext x; simp only [K₁', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, rfl | ⟨hxa, hxK⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxa, hxr, hxK⟩
      · rintro (rfl | ⟨hxa, hxr, hxK⟩)
        · exact ⟨hb_ne_root, Or.inl rfl⟩
        · exact ⟨hxr, Or.inr ⟨hxa, hxK⟩⟩
    have hker0 : M.K₁.erase T₁.root = insert a ((M.K₁.erase T₁.root).erase a) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro hx; by_cases hxa : x = a <;> [exact Or.inl hxa; exact Or.inr ⟨hxa, hx⟩]
      · rintro (rfl | hx)
        · exact ⟨har, haK⟩
        · exact hx.2
    have hb_nmem : b ∉ (M.K₁.erase T₁.root).erase a := fun h ↦
      hbK (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    have ha_nmem : a ∉ (M.K₁.erase T₁.root).erase a := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hfb : M'.iso.toFun b = M.iso.toFun a := by
      change M.iso.toFun (hiso1.symm.toFun b) = M.iso.toFun a
      simp [hiso1, g1]
    have hfv_eq : ∀ v ∈ (M.K₁.erase T₁.root).erase a, M'.iso.toFun v = M.iso.toFun v := by
      intro v hv
      have hvm := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h ↦ hbK (h ▸ (Finset.mem_erase.mp hvm.2).2)
      change M.iso.toFun (hiso1.symm.toFun v) = M.iso.toFun v
      simp [hiso1, g1, hvb]
    have hwb : T₁.inducedWeight K₁' b = T₁.inducedWeight M.K₁ a + δ := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum, hrep.2.1,
        Finset.sum_union hrep.2.2.1]
    have hrest : ∑ v ∈ (M.K₁.erase T₁.root).erase a,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight M.K₂ (M'.iso.toFun v)| =
        ∑ v ∈ (M.K₁.erase T₁.root).erase a,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : v ∈ K₁'.erase T₁.root := by rw [hker1]; exact Finset.mem_insert_of_mem hv
      have hv2 : v ≠ b := fun h ↦ hb_nmem (h ▸ hv)
      rw [hfv_eq v hv, EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        EdgeMergeTree.inducedWeight_eq_sum, hrep.2.2.2.1 v hv1 hv2]
    have htri : |T₁.inducedWeight M.K₁ a + δ - T₂.inducedWeight M.K₂ (M.iso.toFun a)| - δ ≤
        |T₁.inducedWeight M.K₁ a - T₂.inducedWeight M.K₂ (M.iso.toFun a)| := by
      rw [sub_le_iff_le_add, abs_le]
      have h1 := le_abs_self (T₁.inducedWeight M.K₁ a - T₂.inducedWeight M.K₂ (M.iso.toFun a))
      have h2 := neg_le_abs (T₁.inducedWeight M.K₁ a - T₂.inducedWeight M.K₂ (M.iso.toFun a))
      constructor <;> linarith
    have hs1 : ∑ v ∈ K₁'.erase T₁.root,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight M.K₂ (M'.iso.toFun v)| =
        |T₁.inducedWeight K₁' b - T₂.inducedWeight M.K₂ (M'.iso.toFun b)| +
          ∑ v ∈ (M.K₁.erase T₁.root).erase a,
            |T₁.inducedWeight K₁' v - T₂.inducedWeight M.K₂ (M'.iso.toFun v)| := by
      conv_lhs => rw [hker1]
      rw [Finset.sum_insert hb_nmem]
    have hs0 : ∑ v ∈ M.K₁.erase T₁.root,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| =
        |T₁.inducedWeight M.K₁ a - T₂.inducedWeight M.K₂ (M.iso.toFun a)| +
          ∑ v ∈ (M.K₁.erase T₁.root).erase a,
            |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      conv_lhs => rw [hker0]
      rw [Finset.sum_insert ha_nmem]
    change T₁.delCost K₁' +
        (∑ v ∈ K₁'.erase T₁.root,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight M.K₂ (M'.iso.toFun v)|) +
        T₂.delCost M.K₂ ≤
      T₁.delCost M.K₁ +
        (∑ v ∈ M.K₁.erase T₁.root,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) +
        T₂.delCost M.K₂
    rw [hs1, hs0, hfb, hwb, hrest]
    linarith [hrep.2.2.2.2]
  exact ⟨M', hbad_lt, rfl, hroot1', hroot2, hinner1', hinner2, hcost⟩

private theorem repairLeafPreserving {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂)
    (hroot1 : M.K₁.card = 1 ∨ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1)
    (hroot2 : M.K₂.card = 1 ∨ (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root = 1)
    (hinner1 : ∀ u ∈ M.K₁, u ≠ T₁.root → (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg u ≠ 1)
    (hinner2 : ∀ v ∈ M.K₂, v ≠ T₂.root → (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg v ≠ 1) :
    ∃ M' : DeformationMapping T₁ T₂, M'.cost ≤ M.cost := by
  classical
  have main : ∀ n : ℕ, ∀ M₀ : RawMapping T₁ T₂,
      badLeafCount T₁ M₀.K₁ M₀.hsub₁ M₀.hr₁ + badLeafCount T₂ M₀.K₂ M₀.hsub₂ M₀.hr₂ = n →
      (M₀.K₁.card = 1 ∨ (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).deg T₁.root = 1) →
      (M₀.K₂.card = 1 ∨ (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).deg T₂.root = 1) →
      (∀ u ∈ M₀.K₁, u ≠ T₁.root → (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).deg u ≠ 1) →
      (∀ v ∈ M₀.K₂, v ≠ T₂.root → (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).deg v ≠ 1) →
      ∃ M' : DeformationMapping T₁ T₂, M'.cost ≤ M₀.cost := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M₀ hn hr1 hr2 hi1 hi2
      by_cases h1 : 0 < badLeafCount T₁ M₀.K₁ M₀.hsub₁ M₀.hr₁
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
        have ham := Finset.mem_filter.mp ha
        obtain ⟨M₁, hbad_lt, hK2_eq, hr1', hr2', hi1', hi2', hle1⟩ :=
          replaceLeafStep₁ M₀ hr1 hr2 hi1 hi2 ham.1 ham.2.1 ham.2.2
        have hbad2 : badLeafCount T₂ M₁.K₂ M₁.hsub₂ M₁.hr₂ =
            badLeafCount T₂ M₀.K₂ M₀.hsub₂ M₀.hr₂ := by
          simp only [hK2_eq]
        obtain ⟨M', hle2⟩ := ih
          (badLeafCount T₁ M₁.K₁ M₁.hsub₁ M₁.hr₁ + badLeafCount T₂ M₁.K₂ M₁.hsub₂ M₁.hr₂)
          (by omega) M₁ rfl hr1' hr2' hi1' hi2'
        exact ⟨M', hle2.trans hle1⟩
      · by_cases h2 : 0 < badLeafCount T₂ M₀.K₂ M₀.hsub₂ M₀.hr₂
        · obtain ⟨b, hb⟩ := Finset.card_pos.mp h2
          have hbm := Finset.mem_filter.mp hb
          obtain ⟨M₁, hbad_lt, hK2_eq, hr2', hr1', hi2', hi1', hle1⟩ :=
            replaceLeafStep₁ M₀.symm hr2 hr1 hi2 hi1 hbm.1 hbm.2.1 hbm.2.2
          have h1' : badLeafCount T₁ M₁.symm.K₁ M₁.symm.hsub₁ M₁.symm.hr₁ =
              badLeafCount T₁ M₀.K₁ M₀.hsub₁ M₀.hr₁ := by
            simp only [symm, hK2_eq]
          have h2' : badLeafCount T₂ M₁.symm.K₂ M₁.symm.hsub₂ M₁.symm.hr₂ <
              badLeafCount T₂ M₀.K₂ M₀.hsub₂ M₀.hr₂ := hbad_lt
          obtain ⟨M', hle2⟩ := ih
            (badLeafCount T₁ M₁.symm.K₁ M₁.symm.hsub₁ M₁.symm.hr₁ +
              badLeafCount T₂ M₁.symm.K₂ M₁.symm.hsub₂ M₁.symm.hr₂)
            (by omega) M₁.symm rfl hr1' hr2' hi1' hi2'
          rw [cost_symm] at hle1
          rw [cost_symm] at hle2
          exact ⟨M', hle2.trans hle1⟩
        · have hlp1 : ∀ v ∈ M₀.K₁, (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).IsLeaf v →
              T₁.IsLeaf v := by
            intro v hvK hvl
            by_contra hn_l
            have : v ∈ M₀.K₁.filter fun a ↦
                (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).IsLeaf a ∧ ¬ T₁.IsLeaf a :=
              Finset.mem_filter.mpr ⟨hvK, hvl, hn_l⟩
            have hpos := Finset.card_pos.mpr ⟨v, this⟩
            exact absurd hpos (by change ¬ 0 < badLeafCount T₁ M₀.K₁ M₀.hsub₁ M₀.hr₁; omega)
          have hlp2 : ∀ v ∈ M₀.K₂, (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).IsLeaf v →
              T₂.IsLeaf v := by
            intro v hvK hvl
            by_contra hn_l
            have : v ∈ M₀.K₂.filter fun a ↦
                (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).IsLeaf a ∧ ¬ T₂.IsLeaf a :=
              Finset.mem_filter.mpr ⟨hvK, hvl, hn_l⟩
            have hpos := Finset.card_pos.mpr ⟨v, this⟩
            exact absurd hpos (by change ¬ 0 < badLeafCount T₂ M₀.K₂ M₀.hsub₂ M₀.hr₂; omega)
          have hK₁ : T₁.ValidSubset M₀.K₁ := ⟨M₀.hsub₁, M₀.hr₁, hr1, hi1, hlp1⟩
          have hK₂ : T₂.ValidSubset M₀.K₂ := ⟨M₀.hsub₂, M₀.hr₂, hr2, hi2, hlp2⟩
          let M_def : DeformationMapping T₁ T₂ :=
            { K₁ := M₀.K₁
              K₂ := M₀.K₂
              hK₁ := hK₁
              hK₂ := hK₂
              iso :=
                { toFun := M₀.iso.toFun
                  invFun := M₀.iso.invFun
                  map_mem := fun v hv ↦ by
                    have hv' : v ∈ (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).verts := by
                      rw [← restrict_toRootedTree]; exact hv
                    have hm := M₀.iso.map_mem v hv'
                    rwa [← congrArg RootedTree.verts (T₂.restrict_toRootedTree M₀.K₂ hK₂)] at hm
                  inv_mem := fun w hw ↦ by
                    have hw' : w ∈ (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).verts := by
                      rw [← restrict_toRootedTree]; exact hw
                    have hm := M₀.iso.inv_mem w hw'
                    rwa [← congrArg RootedTree.verts (T₁.restrict_toRootedTree M₀.K₁ hK₁)] at hm
                  left_inv := fun v hv ↦ by
                    have hv' : v ∈ (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).verts := by
                      rw [← restrict_toRootedTree]; exact hv
                    exact M₀.iso.left_inv v hv'
                  right_inv := fun w hw ↦ by
                    have hw' : w ∈ (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).verts := by
                      rw [← restrict_toRootedTree]; exact hw
                    exact M₀.iso.right_inv w hw'
                  map_root := by
                    have hr1' := congrArg RootedTree.root (T₁.restrict_toRootedTree M₀.K₁ hK₁)
                    have hr2' := congrArg RootedTree.root (T₂.restrict_toRootedTree M₀.K₂ hK₂)
                    rw [hr1', hr2']
                    exact M₀.iso.map_root
                  map_parent := fun v hv ↦ by
                    have hv' : v ∈ (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).verts := by
                      rw [← restrict_toRootedTree]; exact hv
                    have hp1' := congrArg RootedTree.parent (T₁.restrict_toRootedTree M₀.K₁ hK₁)
                    have hp2' := congrArg RootedTree.parent (T₂.restrict_toRootedTree M₀.K₂ hK₂)
                    rw [hp1', hp2']
                    exact M₀.iso.map_parent v hv' } }
          have hcost_eq : M_def.cost = M₀.cost := by
            rw [DeformationMapping.cost_eq, RawMapping.cost_eq,
              DeformationMapping.relabelCost_eq_sum, RawMapping.relabelCost_eq_sum]
          exact ⟨M_def, hcost_eq.le⟩
  exact main (badLeafCount T₁ M.K₁ M.hsub₁ M.hr₁ + badLeafCount T₂ M.K₂ M.hsub₂ M.hr₂) M rfl
    hroot1 hroot2 hinner1 hinner2

/-- Every unvalidated `RawMapping T₁ T₂` is dominated in cost by a contraction-valid
`DeformationMapping T₁ T₂`. -/
theorem exists_deformationMapping_le {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    ∃ M' : DeformationMapping T₁ T₂, M'.cost ≤ M.cost := by
  obtain ⟨M₁, hr1, hr2, hle1⟩ := repairRootDeg M
  obtain ⟨M₂, hr1', hr2', hi1, hi2, hle2⟩ := repairInnerDeg M₁ hr1 hr2
  obtain ⟨M', hle3⟩ := repairLeafPreserving M₂ hr1' hr2' hi1 hi2
  exact ⟨M', hle3.trans (hle2.trans hle1)⟩

end RawMapping

end Papers.arxiv_2308_08484
