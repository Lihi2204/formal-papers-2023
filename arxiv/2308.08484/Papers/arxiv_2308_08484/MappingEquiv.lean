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

public import Papers.arxiv_2308_08484.MappingSteps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Equivalence Between Edit Distance and Deformation Mappings

Completes the one-step triangle inequality (leaf contraction case) and proves the exact equivalence
`editDist T₁ T₂ = mapDist T₁ T₂` between unconstrained deformation-based edit sequences and static
deformation mappings, together with minimum attainment, identity of indiscernibles, and integrality
for natural-number edge weights.

## Main results

* `exists_deformationMapping_step`: one-step triangle inequality for all four edit operations.
* `editDist_eq_mapDist`: exact equality `editDist T₁ T₂ = mapDist T₁ T₂`.
* `exists_min_deformationMapping_editDist`, `exists_min_editReach`: attainment of the minimum.
* `editDist_eq_zero_iff_iso`: `editDist T₁ T₂ = 0` iff `T₁` and `T₂` are edge-labeled isomorphic.
* `editDist_nat_of_natWeights`: integer-weighted merge trees have natural-number edit distance.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V : Type*} [DecidableEq V]

/-- Case C (Subcase 3c): contracting a leaf `c ∈ M.K₂` (`T₂.IsLeaf c`). -/
private theorem exists_deformationMapping_contract_leaf {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : T₂.CanContract c)
    (hcK : c ∈ M.K₂) (hleaf : T₂.IsLeaf c) :
    ∃ M' : DeformationMapping T₁ (T₂.contract c hc), M'.cost ≤ M.cost + T₂.weight c := by
  set p := T₂.parent c
  have hpV : p ∈ T₂.verts := T₂.parent_mem c hc.1
  have hwpos : 0 < T₂.weight c := T₂.weight_pos c hc.1 hc.2.1
  by_cases hpr_r : p = T₂.root
  · -- Case C0: `T₂.parent c = T₂.root`, so `V(T₂) = {root, c}` and `T₂.contract c hc` is singleton.
    have hK₂_sub : M.K₂ ⊆ {T₂.root, c} := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxr : x = T₂.root
      · exact Or.inl hxr
      · right
        have hT₂_ne1 : T₂.verts.card ≠ 1 := by
          intro h1
          have h2 : 2 ≤ T₂.verts.card := by
            calc 2 = ({T₂.root, c} : Finset V).card := (Finset.card_pair hc.2.1.symm).symm
              _ ≤ T₂.verts.card := Finset.card_le_card (by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact T₂.root_mem
                · exact hc.1)
          omega
        have hrdeg : (T₂.children T₂.root).card = 1 := by
          rw [← RootedTree.deg_eq_card_children]; exact T₂.root_deg.resolve_left hT₂_ne1
        obtain ⟨ch, hch, hchx, _⟩ :=
          T₂.exists_unique_child_isAncestor ⟨T₂.root_isAncestor (M.hK₂.subset hx), Ne.symm hxr⟩
        have hc_ch : c ∈ T₂.children T₂.root := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, hpr_r⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrdeg
        rw [hz, Finset.mem_singleton] at hch hc_ch
        rw [hch.trans hc_ch.symm] at hchx
        by_contra hxc
        exact not_isStrictAncestor_of_isLeaf hleaf ⟨hchx, Ne.symm hxc⟩
    have hK₂_eq : M.K₂ = {T₂.root, c} :=
      Finset.Subset.antisymm hK₂_sub (by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact M.hK₂.root_mem
        · exact hcK)
    have hK₂_er : M.K₂.erase T₂.root = {c} := by
      rw [hK₂_eq, Finset.erase_insert (by simp [hc.2.1.symm])]
    have hc_not_pr : ¬ T₂.IsPruned M.K₂ T₂.root := fun h ↦ h.2.1 M.hK₂.root_mem
    have hp_not_pr : ¬ T₂.IsPruned M.K₂ (T₂.parent c) := by
      change ¬ T₂.IsPruned M.K₂ p; rwa [hpr_r]
    have hind_c : T₂.inducedWeight M.K₂ c = T₂.weight c :=
      T₂.inducedWeight_eq_weight_of_not_isPruned_parent hc.1 hc.2.1 hp_not_pr
    have hM_sw : M.savedWeight ≤ T₂.weight c := by
      have h1 : M.savedWeight ≤
        ∑ v ∈ M.K₁.erase T₁.root, T₂.inducedWeight M.K₂ (M.iso.toFun v) := by
        rw [DeformationMapping.savedWeight_eq_sum]
        exact Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      rw [← M.sum_inducedWeight_right, hK₂_er, Finset.sum_singleton, hind_c] at h1
      exact h1
    let M' := DeformationMapping.trivial T₁ (T₂.contract c hc)
    refine ⟨M', ?_⟩
    rw [DeformationMapping.cost_trivial, M.cost_eq_totalPersistence_sub_two_savedWeight]
    have htp := T₂.contract_totalPersistence c hc
    linarith
  · -- `p ≠ T₂.root`.
    by_cases hpr_p : T₂.IsPruned M.K₂ p
    · -- Case C1: `p` is pruned in `M.K₂`; replace leaf `c` by a leaf `z` in another child of `p`.
      have hp_not_K : p ∉ M.K₂ := hpr_p.2.1
      have hc_ch : c ∈ T₂.children p := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
      have hp_deg2 : 2 ≤ (T₂.children p).card := by
        rw [← RootedTree.deg_eq_card_children]
        have hne1 := T₂.inner_deg p hpV hpr_r
        have hpos : 0 < (T₂.children p).card := Finset.card_pos.mpr ⟨c, hc_ch⟩
        rw [← RootedTree.deg_eq_card_children] at hpos
        omega
      have her_ne : ((T₂.children p).erase c).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc_ch]; omega)
      obtain ⟨d, hd_er⟩ := her_ne
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_er).1
      have hd_ch : d ∈ T₂.children p := (Finset.mem_erase.mp hd_er).2
      have hdm := RootedTree.mem_children.mp hd_ch
      have hc_act : c ∈ T₂.activeChildren M.K₂ p :=
        RootedTree.mem_activeChildren.mpr ⟨hc_ch, c, Finset.mem_inter.mpr
          ⟨RootedTree.mem_descendants.mpr (T₂.isAncestor_refl hc.1), hcK⟩⟩
      have hact_p_eq : T₂.activeChildren M.K₂ p = {c} := by
        have hcard : (T₂.activeChildren M.K₂ p).card = 1 := by
          rw [← RootedTree.activeBranchCount_eq_card]; exact hpr_p.2.2
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
        have hzc : c = z := by rw [hz, Finset.mem_singleton] at hc_act; exact hc_act
        rw [hz, hzc]
      have hd_inact : T₂.descendants d ∩ M.K₂ = ∅ := by
        by_contra hne
        have hd_act : d ∈ T₂.activeChildren M.K₂ p :=
          RootedTree.mem_activeChildren.mpr ⟨hd_ch, Finset.nonempty_iff_ne_empty.mpr hne⟩
        rw [hact_p_eq, Finset.mem_singleton] at hd_act
        exact hdc hd_act
      obtain ⟨z, hz_leaf, hdz⟩ := T₂.exists_leaf_descendant hdm.1 hdm.2.1
      have hz_not_K : z ∉ M.K₂ := fun hzK ↦ by
        have : z ∈ T₂.descendants d ∩ M.K₂ :=
          Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hdz, hzK⟩
        rw [hd_inact] at this; exact Finset.notMem_empty z this
      have hpz_s : T₂.IsStrictAncestor p z :=
        ⟨(by rw [← hdm.2.2]; exact T₂.parent_isAncestor hdm.1 : T₂.IsAncestor p d).trans hdz,
          fun h ↦ by
            have h1 := hdz.depth_le
            have h2 := T₂.depth_eq_succ_parent hdm.1 hdm.2.1
            rw [hdm.2.2] at h2; rw [h] at h2; omega⟩
      have hzp : z ≠ p := hpz_s.2.symm
      have hzc : z ≠ c := fun h ↦ by
        rw [h] at hdz
        have hpc := T₂.parent_isAncestor hc.1
        obtain ⟨u, _, _, hu_u⟩ := T₂.exists_unique_child_isAncestor
          ⟨hpc, T₂.parent_ne_self hc.1 hc.2.1⟩
        exact hdc ((hu_u d hd_ch hdz).trans (hu_u c hc_ch (T₂.isAncestor_refl hc.1)).symm)
      -- No vertex in `M.K₂.erase c` is below `p`.
      have hno_below_p : ∀ x ∈ M.K₂.erase c, ¬ T₂.IsAncestor p x := by
        intro x hx hpx
        have hxm := Finset.mem_erase.mp hx
        have hpx_s : T₂.IsStrictAncestor p x := ⟨hpx, fun h ↦ hp_not_K (h ▸ hxm.2)⟩
        obtain ⟨ch, hch, hchx, _⟩ := T₂.exists_unique_child_isAncestor hpx_s
        have hch_act : ch ∈ T₂.activeChildren M.K₂ p :=
          RootedTree.mem_activeChildren.mpr
            ⟨hch, x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchx, hxm.2⟩⟩
        rw [hact_p_eq, Finset.mem_singleton] at hch_act
        rw [hch_act] at hchx
        exact not_isStrictAncestor_of_isLeaf hleaf ⟨hchx, hxm.1.symm⟩
      have hanc_l : ∀ x ∈ M.K₂.erase c, T₂.IsAncestor x z ↔ T₂.IsAncestor x c := by
        intro x hx
        have hxm := Finset.mem_erase.mp hx
        constructor
        · intro hxz
          rcases T₂.isAncestor_total_of_isAncestor hxz hpz_s.1 with hxp | hpx
          · exact hxp.trans (T₂.parent_isAncestor hc.1)
          · exact absurd hpx (hno_below_p x hx)
        · intro hxc
          exact ((T₂.isStrictAncestor_iff_parent.mp ⟨hxc, hxm.1⟩).2.2).trans hpz_s.1
      have hanc_r : ∀ x ∈ M.K₂.erase c, T₂.IsAncestor z x ↔ T₂.IsAncestor c x := by
        intro x hx
        have hxm := Finset.mem_erase.mp hx
        constructor
        · intro hzx
          have hzx_eq : z = x := by
            by_contra hne; exact not_isStrictAncestor_of_isLeaf hz_leaf ⟨hzx, hne⟩
          exact absurd (hzx_eq ▸ hxm.2) hz_not_K
        · intro hcx
          exact absurd ⟨hcx, hxm.1.symm⟩ (not_isStrictAncestor_of_isLeaf hleaf)
      set K₂' : Finset V := insert z (M.K₂.erase c)
      have hK₂' : T₂.ValidSubset K₂' :=
        T₂.validSubset_replace_vertex M.hK₂ hcK hc.2.1 hz_leaf.1 hz_not_K hanc_l hanc_r
          (fun _ ↦ hz_leaf)
      let hiso := T₂.replaceVertexTreeIso M.hK₂ hcK hc.2.1 hz_leaf.1 hz_not_K hanc_l hanc_r hK₂'
      let M₀ : DeformationMapping T₁ T₂ :=
        { K₁ := M.K₁
          K₂ := K₂'
          hK₁ := M.hK₁
          hK₂ := hK₂'
          iso := M.iso.trans hiso }
      -- For every `y` not strictly below `p`, `desc y ∩ K₂'` is nonempty iff `desc y ∩ M.K₂` is.
      have hdesc_iff : ∀ y ∈ T₂.verts, ¬ T₂.IsStrictAncestor p y →
          ((T₂.descendants y ∩ K₂').Nonempty ↔ (T₂.descendants y ∩ M.K₂).Nonempty) := by
        intro y _ hnot_py
        constructor
        · rintro ⟨x, hx⟩
          rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
          rcases Finset.mem_insert.mp hx.2 with rfl | hx_er
          · rcases T₂.isAncestor_total_of_isAncestor hx.1 hpz_s.1 with hyp | hpy
            · exact ⟨c, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
                (hyp.trans (T₂.parent_isAncestor hc.1)), hcK⟩⟩
            · by_cases heq : p = y
              · subst heq
                exact ⟨c, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
                  (T₂.parent_isAncestor hc.1), hcK⟩⟩
              · exact absurd ⟨hpy, heq⟩ hnot_py
          · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
              (Finset.mem_erase.mp hx_er).2⟩⟩
        · rintro ⟨x, hx⟩
          rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
          by_cases hxc : x = c
          · subst hxc
            rcases T₂.isAncestor_total_of_isAncestor hx.1 (T₂.parent_isAncestor hc.1) with hyp | hpy
            · exact ⟨z, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
                (hyp.trans hpz_s.1), Finset.mem_insert_self z _⟩⟩
            · by_cases heq : p = y
              · subst heq
                exact ⟨z, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hpz_s.1,
                  Finset.mem_insert_self z _⟩⟩
              · exact absurd ⟨hpy, heq⟩ hnot_py
          · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxc, hx.2⟩)⟩⟩
      have hact_eq_not_below : ∀ x ∈ T₂.verts, ¬ T₂.IsAncestor p x →
          T₂.activeBranchCount K₂' x = T₂.activeBranchCount M.K₂ x := by
        intro x _ hnot_px
        rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
        congr 1; ext ch; simp only [RootedTree.mem_activeChildren]
        refine and_congr_right fun hch ↦ ?_
        have hchm := RootedTree.mem_children.mp hch
        refine hdesc_iff ch hchm.1 fun hpc ↦ ?_
        have hpx : T₂.IsAncestor p x := by
          have := (T₂.isStrictAncestor_iff_parent.mp hpc).2.2; rwa [hchm.2.2] at this
        exact hnot_px hpx
      -- Every vertex `x` with `p ≤ x < z` is pruned in `K₂'`.
      have hpr_p_z : ∀ x ∈ T₂.verts, T₂.IsAncestor p x → T₂.IsStrictAncestor x z →
          T₂.IsPruned K₂' x := by
        intro x hxV hpx hxz
        have hx_not_K' : x ∉ K₂' := fun hxK' ↦ by
          rcases Finset.mem_insert.mp hxK' with rfl | hx_er
          · exact hxz.2 rfl
          · exact hno_below_p x hx_er hpx
        refine ⟨hxV, hx_not_K', ?_⟩
        obtain ⟨ch, hch, hchz, hch_u⟩ := T₂.exists_unique_child_isAncestor hxz
        have hact_sub : T₂.activeChildren K₂' x ⊆ {ch} := by
          intro ch' hch'
          obtain ⟨hch'_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch'
          rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
          have hyz : y = z := by
            rcases Finset.mem_insert.mp hy.2 with rfl | hy_er
            · rfl
            · have hcm' := RootedTree.mem_children.mp hch'_m
              have hxch' : T₂.IsAncestor x ch' := by
                rw [← hcm'.2.2]; exact T₂.parent_isAncestor hcm'.1
              have hpy : T₂.IsAncestor p y := hpx.trans (hxch'.trans hy.1)
              exact absurd hpy (hno_below_p y hy_er)
          rw [hyz] at hy
          rw [Finset.mem_singleton]
          exact hch_u ch' hch'_m hy.1
        have hch_in : ch ∈ T₂.activeChildren K₂' x :=
          RootedTree.mem_activeChildren.mpr ⟨hch, z, Finset.mem_inter.mpr
            ⟨RootedTree.mem_descendants.mpr hchz, Finset.mem_insert_self z _⟩⟩
        rw [RootedTree.activeBranchCount_eq_card,
          Finset.Subset.antisymm hact_sub (Finset.singleton_subset_iff.mpr hch_in),
          Finset.card_singleton]
      have hcz_sub : (T₂.canonicalPathSet M.K₂ c).erase c ⊆ T₂.canonicalPathSet K₂' z := by
        intro w hw
        have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
        rcases RootedTree.mem_canonicalPathSet.mp (Finset.mem_erase.mp hw).2 with ⟨hwV, hwr, hwc_a,
          hcan⟩
        have hwp : T₂.IsAncestor w p := (T₂.isStrictAncestor_iff_parent.mp ⟨hwc_a, hwc⟩).2.2
        refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwp.trans hpz_s.1,
          fun x hxV hwx hxz ↦ ?_⟩
        by_cases hpx : T₂.IsAncestor p x
        · exact hpr_p_z x hxV hpx hxz
        · rcases T₂.isAncestor_total_of_isAncestor hxz.1 hpz_s.1 with hxp | hpx'
          · have hxp_ne : x ≠ p := fun h ↦ hpx (by rw [h]; exact T₂.isAncestor_refl hpV)
            have hxc : T₂.IsStrictAncestor x c :=
              ⟨hxp.trans (T₂.parent_isAncestor hc.1), fun h ↦ by
                have h1 := RootedTree.IsStrictAncestor.depth_lt ⟨hxp, hxp_ne⟩
                have h2 : T₂.depth c = T₂.depth p + 1 := T₂.depth_eq_succ_parent hc.1 hc.2.1
                rw [h] at h1; omega⟩
            have hxpr := hcan x hxV hwx hxc
            refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq_not_below x hxV hpx]; exact hxpr.2.2⟩
            rcases Finset.mem_insert.mp hxK' with rfl | hx_er
            · exact hxz.2 rfl
            · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
          · exact absurd hpx' hpx
      have hother_sub : ∀ v ∈ M.K₂.erase T₂.root, v ≠ c →
          T₂.canonicalPathSet M.K₂ v ⊆ T₂.canonicalPathSet K₂' v := by
        intro v hv hvc w hw
        have hvK : v ∈ M.K₂ := (Finset.mem_erase.mp hv).2
        rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwv, hcan⟩
        refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
        have hxpr := hcan x hxV hwx hxv
        have hnot_px : ¬ T₂.IsAncestor p x := fun hpx ↦
          hno_below_p v (Finset.mem_erase.mpr ⟨hvc, hvK⟩) (hpx.trans hxv.1)
        refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq_not_below x hxV hnot_px]; exact hxpr.2.2⟩
        rcases Finset.mem_insert.mp hxK' with rfl | hx_er
        · exact absurd hpz_s.1 hnot_px
        · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
      have hcz_le : T₂.inducedWeight M.K₂ c - T₂.weight c ≤ T₂.inducedWeight K₂' z := by
        have hc_in : c ∈ T₂.canonicalPathSet M.K₂ c :=
          RootedTree.mem_canonicalPathSet.mpr
            ⟨hc.1, hc.2.1, T₂.isAncestor_refl hc.1,
              fun x _ h1 h2 ↦ absurd (h1.antisymm h2.1) h2.2.symm⟩
        have h1 : T₂.inducedWeight M.K₂ c - T₂.weight c =
            ∑ w ∈ (T₂.canonicalPathSet M.K₂ c).erase c, T₂.weight w := by
          rw [inducedWeight_eq_sum, ← Finset.add_sum_erase _ _ hc_in]; ring
        rw [h1, inducedWeight_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hcz_sub fun w hw _ ↦
          le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
            (RootedTree.mem_canonicalPathSet.mp hw).2.1)
      have hM₀_cost : M₀.cost ≤ M.cost + 2 * T₂.weight c := by
        rw [M₀.cost_eq_totalPersistence_sub_two_savedWeight,
          M.cost_eq_totalPersistence_sub_two_savedWeight]
        let u₀ := M.iso.invFun c
        have hu₀ : u₀ ∈ M.K₁.erase T₁.root := by
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hr
            have := congrArg M.iso.toFun hr
            rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this
            have hmr : M.iso.toFun T₁.root = T₂.root := by
              simpa [restrict_root] using M.iso.map_root
            rw [hmr] at this
            exact hc.2.1 this
          · simpa [restrict_verts] using M.iso.inv_mem c (by rw [restrict_verts]; exact hcK)
        have hsw_diff : M.savedWeight - M₀.savedWeight ≤ T₂.weight c := by
          rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
          rw [← Finset.add_sum_erase _ _ hu₀, ← Finset.add_sum_erase _ _ hu₀]
          have hrest : ∑ v ∈ (M.K₁.erase T₁.root).erase u₀,
              min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) ≤
              ∑ v ∈ (M.K₁.erase T₁.root).erase u₀,
              min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight K₂' (M₀.iso.toFun v)) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hvm := Finset.mem_erase.mp hv
            have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvm.2).2
            have hne_c : M.iso.toFun v ≠ c := fun h ↦ by
              have := congrArg M.iso.invFun h
              rw [M.iso.left_inv v (by rw [restrict_verts]; exact hvK)] at this
              exact hvm.1 this
            have hfv_er : M.iso.toFun v ∈ M.K₂.erase T₂.root := by
              refine Finset.mem_erase.mpr ⟨?_, ?_⟩
              · intro hr
                have hmr : M.iso.toFun T₁.root = T₂.root := by
                  simpa [restrict_root] using M.iso.map_root
                rw [← hmr] at hr
                exact (Finset.mem_erase.mp hvm.2).1 (M.iso.injOn (by rw [restrict_verts]; exact hvK)
                  (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
              · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
            have hf0 : M₀.iso.toFun v = M.iso.toFun v := by
              have h1 := T₂.replaceVertexTreeIso_toFun M.hK₂ hcK hc.2.1 hz_leaf.1 hz_not_K
                hanc_l hanc_r hK₂' (M.iso.toFun v)
              change hiso.toFun (M.iso.toFun v) = M.iso.toFun v
              rw [h1]; simp [hne_c]
            rw [hf0]
            refine min_le_min_left _ ?_
            rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (hother_sub _ hfv_er hne_c) fun w hw _ ↦
              le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
                (RootedTree.mem_canonicalPathSet.mp hw).2.1)
          have hf0_u₀ : M₀.iso.toFun u₀ = z := by
            have h1 := T₂.replaceVertexTreeIso_toFun M.hK₂ hcK hc.2.1 hz_leaf.1 hz_not_K
              hanc_l hanc_r hK₂' (M.iso.toFun u₀)
            change hiso.toFun (M.iso.toFun u₀) = z
            rw [h1, M.iso.right_inv c (by rw [restrict_verts]; exact hcK)]; simp
          rw [hf0_u₀, M.iso.right_inv c (by rw [restrict_verts]; exact hcK)]
          have hbd := min_sub_min_le_of_sub_le (a := T₁.inducedWeight M.K₁ u₀) (le_of_lt hwpos)
            hcz_le
          linarith
        linarith
      have hc_not_K₂' : c ∉ K₂' := fun h ↦ by
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact hzc h1.symm
        · exact (Finset.mem_erase.mp h1).1 rfl
      have hp_not_K₂' : p ∉ K₂' := fun h ↦ by
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact hzp h1.symm
        · exact hp_not_K (Finset.mem_erase.mp h1).2
      have hKsub : K₂' ⊆ (T₂.contract c hc).verts := by
        rw [contract_verts]
        split_ifs
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hp_not_K₂' (by change T₂.parent c ∈ K₂'; rwa [← h]),
            Finset.mem_erase.mpr ⟨fun h ↦ hc_not_K₂' (h ▸ hx), hK₂'.subset hx⟩⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hc_not_K₂' (h ▸ hx), hK₂'.subset hx⟩
      have hncov : c ∉ T₂.coveredEdges K₂' := by
        intro hmem
        obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
        exact not_isStrictAncestor_of_isLeaf hleaf
          ⟨(RootedTree.mem_canonicalPathSet.mp hcv).2.2.1,
            fun h ↦ hc_not_K₂' (h ▸ (Finset.mem_erase.mp hv).2)⟩
      obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub
      exact ⟨M', by rw [hM'_eq hncov]; linarith⟩
    · -- Case C2: `¬ T₂.IsPruned M.K₂ p`, so `inducedWeight M.K₂ c = T₂.weight c`.
      have hind_c : T₂.inducedWeight M.K₂ c = T₂.weight c :=
        T₂.inducedWeight_eq_weight_of_not_isPruned_parent hc.1 hc.2.1 hpr_p
      set q := T₂.parentIn M.K₂ c
      have hq_ne_r : q ≠ T₂.root :=
        parentIn_ne_root_of_not_isPruned_parent M.hK₂ hcK hc.2.1 hpr_r hpr_p
      have hqK : q ∈ M.K₂ := (T₂.parentIn_spec M.hK₂.root_mem hc.1 hc.2.1).1
      have hqc_s : T₂.IsStrictAncestor q c := (T₂.parentIn_spec M.hK₂.root_mem hc.1 hc.2.1).2.1
      have hq_degK : 2 ≤ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg q := by
        have hne1 := M.hK₂.inner_deg q hqK hq_ne_r
        have hpos : 0 < ((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q).card :=
          Finset.card_pos.mpr ⟨c, RootedTree.mem_children.mpr
            ⟨by rw [restrictRooted_verts]; exact hcK, by rw [restrictRooted_root]; exact hc.2.1,
              by rw [restrictRooted_parent]⟩⟩
        rw [← RootedTree.deg_eq_card_children] at hpos
        omega
      let c₁ := M.iso.invFun c
      have hc₁K : c₁ ∈ M.K₁ := by
        simpa [restrict_verts] using M.iso.inv_mem c (by rw [restrict_verts]; exact hcK)
      have hc₁r : c₁ ≠ T₁.root := by
        intro hr
        have := congrArg M.iso.toFun hr
        rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [hmr] at this; exact hc.2.1 this
      have hc₁_leafK : (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf c₁ := by
        have hc_leafK : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).IsLeaf c := by
          refine ⟨by rw [restrictRooted_verts]; exact hcK,
            by rw [restrictRooted_root]; exact hc.2.1, ?_⟩
          rw [RootedTree.deg_eq_card_children, Finset.card_eq_zero]
          ext x
          simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
            restrictRooted_parent, Finset.notMem_empty, iff_false]
          rintro ⟨hxK, hxr, hpx⟩
          have hcx := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hxK) hxr).2.1
          rw [hpx] at hcx
          exact not_isStrictAncestor_of_isLeaf hleaf hcx
        have hiff := M.iso.map_isLeaf_iff (by rw [restrict_verts]; exact hc₁K)
        rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at hiff
        have h1 : (T₂.restrict M.K₂ M.hK₂).toRootedTree.IsLeaf c := by
          rw [T₂.restrict_toRootedTree]; exact hc_leafK
        have h2 := hiff.mp h1
        rwa [T₁.restrict_toRootedTree] at h2
      have hc₁_leaf : T₁.IsLeaf c₁ := M.hK₁.leaf_preserving c₁ hc₁K hc₁_leafK
      set q₁ := T₁.parentIn M.K₁ c₁
      have hq₁_eq : M.iso.toFun q₁ = q := by
        have hmp := M.iso.map_parent c₁ (by rw [restrict_verts]; exact hc₁K)
        rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at hmp
        have hp1 : (T₁.restrict M.K₁ M.hK₁).parent c₁ = q₁ := by
          rw [T₁.restrict_toRootedTree, restrictRooted_parent]
        have hp2 : (T₂.restrict M.K₂ M.hK₂).parent c = q := by
          rw [T₂.restrict_toRootedTree, restrictRooted_parent]
        rwa [hp1, hp2] at hmp
      have hq₁K : q₁ ∈ M.K₁ := (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hc₁K) hc₁r).1
      have hq₁_ne_r : q₁ ≠ T₁.root := by
        intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [hr, hmr] at hq₁_eq
        exact hq_ne_r hq₁_eq.symm
      have hq₁_degK : (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).deg q₁ =
          (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg q := by
        have hdeg := M.iso.deg_eq (by rw [restrict_verts]; exact hq₁K)
        rw [hq₁_eq, T₁.restrict_toRootedTree, T₂.restrict_toRootedTree] at hdeg
        exact hdeg.symm
      by_cases hdeg3 : 3 ≤ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg q
      · -- Case C2a: `deg_K(q) ≥ 3`; drop leaf `c` and leaf `c₁`.
        have hdrop_leaf : ∀ (S : EdgeMergeTree V) {K : Finset V}
            (hK : S.ValidSubset K) {a : V} (haK : a ∈ K) (har : a ≠ S.root)
            (hal : S.IsLeaf a)
            (hdeg : 3 ≤ (S.restrictRooted K hK.subset hK.root_mem).deg (S.parentIn K a)),
            S.ValidSubset (K.erase a) := by
          intro S K hK a haK har hal hdeg
          set K' := K.erase a
          have hsub' : K' ⊆ S.verts := (Finset.erase_subset a K).trans hK.subset
          have hr' : S.root ∈ K' := Finset.mem_erase.mpr ⟨har.symm, hK.root_mem⟩
          set b := S.parentIn K a
          have hpar_eq : ∀ v ∈ K', S.parentIn K' v = S.parentIn K v := by
            intro v hvK'
            have hvm := Finset.mem_erase.mp hvK'
            by_cases hvr : v = S.root
            · subst hvr; rw [S.parentIn_root, S.parentIn_root]
            · have hsp := S.parentIn_spec hK.root_mem (hK.subset hvm.2) hvr
              have hsp' := S.parentIn_spec hr' (hsub' hvK') hvr
              have hp_ne_a : S.parentIn K v ≠ a := fun h ↦
                not_isStrictAncestor_of_isLeaf hal (h ▸ hsp.2.1)
              have hp_inK' : S.parentIn K v ∈ K' := Finset.mem_erase.mpr ⟨hp_ne_a, hsp.1⟩
              exact (hsp.2.2 _ (Finset.mem_erase.mp hsp'.1).2 hsp'.2.1).antisymm
                (hsp'.2.2 _ hp_inK' hsp.2.1)
          have hch_eq : ∀ v ∈ K',
              (S.restrictRooted K' hsub' hr').children v =
              ((S.restrictRooted K hK.subset hK.root_mem).children v).erase a := by
            intro v hvK'
            ext x
            simp only [Finset.mem_erase, RootedTree.mem_children, restrictRooted_verts,
              restrictRooted_root, restrictRooted_parent]
            constructor
            · rintro ⟨hxK', hxr, hpx⟩
              rw [hpar_eq x hxK'] at hpx
              exact ⟨(Finset.mem_erase.mp hxK').1, (Finset.mem_erase.mp hxK').2, hxr, hpx⟩
            · rintro ⟨hxa, hxK, hxr, hpx⟩
              have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxa, hxK⟩
              exact ⟨hxK', hxr, by rw [hpar_eq x hxK']; exact hpx⟩
          have hba : b ≠ a := (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.1.2
          have hb_ne_r : b ≠ S.root := by
            intro hr
            rw [hr] at hdeg
            have hK_ne1 : K.card ≠ 1 := by
              intro h1
              have h2 : 2 ≤ K.card := by
                calc 2 = ({S.root, a} : Finset V).card := (Finset.card_pair har.symm).symm
                  _ ≤ K.card := Finset.card_le_card (by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact hK.root_mem
                    · exact haK)
              omega
            have := hK.root_deg.resolve_left hK_ne1
            omega
          refine ⟨hsub', hr', ?_, ?_, ?_⟩
          · right
            rw [RootedTree.deg_eq_card_children, hch_eq S.root hr',
              Finset.erase_eq_of_notMem (by
                intro hmem; have hm := RootedTree.mem_children.mp hmem
                rw [restrictRooted_parent] at hm; exact hb_ne_r hm.2.2),
              ← RootedTree.deg_eq_card_children]
            have hK_ne1 : K.card ≠ 1 := by
              intro h1
              have h2 : 2 ≤ K.card := by
                calc 2 = ({S.root, a} : Finset V).card := (Finset.card_pair har.symm).symm
                  _ ≤ K.card := Finset.card_le_card (by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact hK.root_mem
                    · exact haK)
              omega
            exact hK.root_deg.resolve_left hK_ne1
          · intro v hvK' hvr
            rw [RootedTree.deg_eq_card_children, hch_eq v hvK']
            by_cases hvb : v = b
            · subst hvb
              have ha_ch : a ∈ (S.restrictRooted K hK.subset hK.root_mem).children b :=
                RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact haK,
                  by rw [restrictRooted_root]; exact har, by rw [restrictRooted_parent]⟩
              rw [Finset.card_erase_of_mem ha_ch, ← RootedTree.deg_eq_card_children]
              omega
            · rw [Finset.erase_eq_of_notMem (by
                intro hmem; have hm := RootedTree.mem_children.mp hmem
                rw [restrictRooted_parent] at hm; exact hvb hm.2.2.symm),
                ← RootedTree.deg_eq_card_children]
              exact hK.inner_deg v (Finset.mem_erase.mp hvK').2 hvr
          · intro v hvK' hvleaf
            have hvK := (Finset.mem_erase.mp hvK').2
            by_cases hvb : v = b
            · subst hvb
              have h0 := hvleaf.2.2
              rw [RootedTree.deg_eq_card_children, hch_eq b hvK'] at h0
              have ha_ch : a ∈ (S.restrictRooted K hK.subset hK.root_mem).children b :=
                RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact haK,
                  by rw [restrictRooted_root]; exact har, by rw [restrictRooted_parent]⟩
              rw [Finset.card_erase_of_mem ha_ch, ← RootedTree.deg_eq_card_children] at h0
              omega
            · refine hK.leaf_preserving v hvK ⟨by rw [restrictRooted_verts]; exact hvK,
                by simpa [restrictRooted_root] using hvleaf.2.1, ?_⟩
              have h0 := hvleaf.2.2
              rw [RootedTree.deg_eq_card_children, hch_eq v hvK',
                Finset.erase_eq_of_notMem (by
                  intro hmem; have hm := RootedTree.mem_children.mp hmem
                  rw [restrictRooted_parent] at hm; exact hvb hm.2.2.symm),
                ← RootedTree.deg_eq_card_children] at h0
              exact h0
        have hK₁' : T₁.ValidSubset (M.K₁.erase c₁) :=
          hdrop_leaf T₁ M.hK₁ hc₁K hc₁r hc₁_leaf
            (by change 3 ≤ (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).deg q₁; omega)
        have hK₂' : T₂.ValidSubset (M.K₂.erase c) :=
          hdrop_leaf T₂ M.hK₂ hcK hc.2.1 hleaf hdeg3
        let hiso' : TreeIso (T₁.restrict (M.K₁.erase c₁) hK₁').toRootedTree
            (T₂.restrict (M.K₂.erase c) hK₂').toRootedTree := by
          refine TreeIso.of_isAncestor_iff M.iso.toFun M.iso.invFun ?_ ?_ ?_ ?_ ?_ ?_
          · intro v hv
            rw [restrict_verts, Finset.mem_erase] at hv ⊢
            refine ⟨fun h ↦ hv.1 (by
              have := congrArg M.iso.invFun h
              rwa [M.iso.left_inv v (by rw [restrict_verts]; exact hv.2)] at this),
              by simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2)⟩
          · intro w hw
            rw [restrict_verts, Finset.mem_erase] at hw ⊢
            refine ⟨fun h ↦ hw.1 (by
              have := congrArg M.iso.toFun h
              rwa [M.iso.right_inv w (by rw [restrict_verts]; exact hw.2),
                M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this),
              by simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hw.2)⟩
          · intro v hv
            rw [restrict_verts] at hv
            exact M.iso.left_inv v (by rw [restrict_verts]; exact (Finset.mem_erase.mp hv).2)
          · intro w hw
            rw [restrict_verts] at hw
            exact M.iso.right_inv w (by rw [restrict_verts]; exact (Finset.mem_erase.mp hw).2)
          · simpa [restrict_root] using M.iso.map_root
          · intro u hu v hv
            rw [restrict_verts] at hu hv
            have huK : u ∈ M.K₁ := (Finset.mem_erase.mp hu).2
            have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
            have hfu : M.iso.toFun u ∈ M.K₂.erase c := by
              refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1 (by
                have := congrArg M.iso.invFun h
                rwa [M.iso.left_inv u (by rw [restrict_verts]; exact huK)] at this),
                by simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact huK)⟩
            have hfv : M.iso.toFun v ∈ M.K₂.erase c := by
              refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (by
                have := congrArg M.iso.invFun h
                rwa [M.iso.left_inv v (by rw [restrict_verts]; exact hvK)] at this),
                by simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)⟩
            rw [T₂.restrict_toRootedTree (M.K₂.erase c) hK₂',
              T₁.restrict_toRootedTree (M.K₁.erase c₁) hK₁',
              T₂.restrictRooted_isAncestor_iff hK₂'.subset hK₂'.root_mem hfu hfv,
              T₁.restrictRooted_isAncestor_iff hK₁'.subset hK₁'.root_mem hu hv]
            have h1 := M.iso.map_isAncestor_iff (by rw [restrict_verts]; exact huK)
              (by rw [restrict_verts]; exact hvK)
            have hl : ∀ a b, a ∈ M.K₂ → b ∈ M.K₂ →
                ((T₂.restrict M.K₂ M.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
              fun a b ha hb ↦ by
                rw [T₂.restrict_toRootedTree]
                exact T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem ha hb
            have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u v ↔
              T₁.IsAncestor u v := by
              rw [T₁.restrict_toRootedTree]
              exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem huK hvK
            exact ((hl _ _ (Finset.mem_erase.mp hfu).2 (Finset.mem_erase.mp hfv).2).symm.trans
              h1).trans hr'
        let M₀ : DeformationMapping T₁ T₂ :=
          { K₁ := M.K₁.erase c₁
            K₂ := M.K₂.erase c
            hK₁ := hK₁'
            hK₂ := hK₂'
            iso := hiso' }
        have hM₀_cost : M₀.cost ≤ M.cost + 2 * T₂.weight c := by
          rw [M₀.cost_eq_totalPersistence_sub_two_savedWeight,
            M.cost_eq_totalPersistence_sub_two_savedWeight]
          have hc₁_er : c₁ ∈ M.K₁.erase T₁.root := Finset.mem_erase.mpr ⟨hc₁r, hc₁K⟩
          have hset_eq : (M.K₁.erase c₁).erase T₁.root = (M.K₁.erase T₁.root).erase c₁ :=
            Finset.erase_right_comm
          have hsw_le : M.savedWeight - M₀.savedWeight ≤ T₂.weight c := by
            rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
            rw [hset_eq, ← Finset.add_sum_erase _ _ hc₁_er]
            have hrest : ∑ v ∈ (M.K₁.erase T₁.root).erase c₁,
                min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) ≤
                ∑ v ∈ (M.K₁.erase T₁.root).erase c₁,
                min (T₁.inducedWeight (M.K₁.erase c₁) v)
                  (T₂.inducedWeight (M.K₂.erase c) (M₀.iso.toFun v)) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hvm := Finset.mem_erase.mp hv
              have hvK' : v ∈ M.K₁.erase c₁ :=
                Finset.mem_erase.mpr ⟨hvm.1, (Finset.mem_erase.mp hvm.2).2⟩
              have hfvK' : M.iso.toFun v ∈ M.K₂.erase c := by
                simpa [hiso', restrict_verts] using
                  hiso'.map_mem v (by rw [restrict_verts]; exact hvK')
              exact min_le_min
                (T₁.inducedWeight_le_of_subset (Finset.erase_subset _ _) hvK')
                (T₂.inducedWeight_le_of_subset (Finset.erase_subset _ _) hfvK')
            have hmin_le : min (T₁.inducedWeight M.K₁ c₁) (T₂.inducedWeight M.K₂ (M.iso.toFun c₁)) ≤
                T₂.weight c := by
              rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK), hind_c]
              exact min_le_right _ _
            linarith
          linarith
        -- If `T₂.IsPrunedByContract c` and `p ∈ M₀.K₂`, apply Case A first to avoid `p`.
        by_cases hneedA : T₂.IsPrunedByContract c ∧ p ∈ M₀.K₂
        · obtain ⟨M₁, hKsub₁, hncov₁, hM₁_le⟩ :=
            exists_deformationMapping_avoid_prunedParent M₀ c hc (Finset.notMem_erase c M.K₂)
              hneedA.1 hneedA.2
          obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₁ c hc hKsub₁
          exact ⟨M', by rw [hM'_eq hncov₁]; linarith⟩
        · have hKsub : M₀.K₂ ⊆ (T₂.contract c hc).verts := by
            rw [contract_verts]
            by_cases hpr : T₂.IsPrunedByContract c
            · simp only [hpr, ↓reduceIte]
              have hp_not : p ∉ M₀.K₂ := fun hp ↦ hneedA ⟨hpr, hp⟩
              intro x hx
              exact Finset.mem_erase.mpr ⟨fun h ↦ hp_not (by change T₂.parent c ∈ M₀.K₂; rwa [← h]),
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hK₂'.subset hx⟩⟩
            · simp only [hpr, ↓reduceIte]
              exact Finset.erase_subset_erase c M.hK₂.subset
          have hncov : c ∉ T₂.coveredEdges M₀.K₂ := by
            intro hmem
            obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
            have hc_not : c ∉ M₀.K₂ := Finset.notMem_erase c M.K₂
            exact not_isStrictAncestor_of_isLeaf hleaf
              ⟨(RootedTree.mem_canonicalPathSet.mp hcv).2.2.1,
                fun h ↦ hc_not (h ▸ (Finset.mem_erase.mp hv).2)⟩
          obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub
          exact ⟨M', by rw [hM'_eq hncov]; linarith⟩
      · -- Case C2b: `deg_K(q) = 2`; drop both `(c, q)` from `M.K₂` and `(c₁, q₁)` from `M.K₁`.
        have hq_deg2 : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg q = 2 := by omega
        have hq₁_deg2 : (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).deg q₁ = 2 := by omega
        -- Helper: dropping leaf `a` and its degree-2 parent `b ≠ root` preserves `ValidSubset`
        -- and merges `b`'s canonical path into `b`'s unique other child `u` in `K`.
        have hdrop_pair : ∀ (S : EdgeMergeTree V) {K : Finset V}
            (hK : S.ValidSubset K) {a : V} (haK : a ∈ K) (har : a ≠ S.root) (hal : S.IsLeaf a)
            (hb_ne_r : S.parentIn K a ≠ S.root)
            (hb_deg : (S.restrictRooted K hK.subset hK.root_mem).deg (S.parentIn K a) = 2),
            ∃ u ∈ (K.erase a).erase (S.parentIn K a),
              S.parentIn K u = S.parentIn K a ∧
              S.ValidSubset ((K.erase a).erase (S.parentIn K a)) ∧
              S.inducedWeight K (S.parentIn K a) + S.inducedWeight K u ≤
                S.inducedWeight ((K.erase a).erase (S.parentIn K a)) u := by
          intro S K hK a haK har hal hb_ne_r hb_deg
          set b := S.parentIn K a
          have hbK : b ∈ K := (S.parentIn_spec hK.root_mem (hK.subset haK) har).1
          have hba : b ≠ a := (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.1.2
          have ha_ch : a ∈ (S.restrictRooted K hK.subset hK.root_mem).children b :=
            RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact haK,
              by rw [restrictRooted_root]; exact har, by rw [restrictRooted_parent]⟩
          have her_card : (((S.restrictRooted K hK.subset hK.root_mem).children b).erase a).card =
            1 := by
            rw [Finset.card_erase_of_mem ha_ch, ← RootedTree.deg_eq_card_children, hb_deg]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her_card
          have hu_er : u ∈ ((S.restrictRooted K hK.subset hK.root_mem).children b).erase a := by
            rw [hu_eq]; exact Finset.mem_singleton_self u
          have hua : u ≠ a := (Finset.mem_erase.mp hu_er).1
          have hu_ch : u ∈ (S.restrictRooted K hK.subset hK.root_mem).children b :=
            (Finset.mem_erase.mp hu_er).2
          have hum := RootedTree.mem_children.mp hu_ch
          rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hum
          have hbu_s : S.IsStrictAncestor b u := by
            have := (S.parentIn_spec hK.root_mem (hK.subset hum.1) hum.2.1).2.1
            rwa [hum.2.2] at this
          have hub : u ≠ b := hbu_s.2.symm
          set K' := (K.erase a).erase b
          have huK' : u ∈ K' := Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hum.1⟩⟩
          have hsub' : K' ⊆ S.verts :=
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hK.subset
          have hr' : S.root ∈ K' :=
            Finset.mem_erase.mpr ⟨hb_ne_r.symm, Finset.mem_erase.mpr ⟨har.symm, hK.root_mem⟩⟩
          set g := S.parentIn K b
          have hgK : g ∈ K := (S.parentIn_spec hK.root_mem (hK.subset hbK) hb_ne_r).1
          have hgb_s : S.IsStrictAncestor g b :=
            (S.parentIn_spec hK.root_mem (hK.subset hbK) hb_ne_r).2.1
          have hga : g ≠ a := fun h ↦ not_isStrictAncestor_of_isLeaf hal (h ▸ hgb_s)
          have hgK' : g ∈ K' := Finset.mem_erase.mpr ⟨hgb_s.2, Finset.mem_erase.mpr ⟨hga, hgK⟩⟩
          -- `parentIn K' v`: equals `g` when `v = u`, otherwise `parentIn K v`.
          have hpar_eq : ∀ v ∈ K', S.parentIn K' v = if v = u then g else S.parentIn K v := by
            intro v hvK'
            have hvb : v ≠ b := (Finset.mem_erase.mp hvK').1
            have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hvK').2).1
            have hvK : v ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hvK').2).2
            by_cases hvr : v = S.root
            · subst hvr; rw [S.parentIn_root, S.parentIn_root]; simp [hum.2.1.symm]
            · have hsp := S.parentIn_spec hK.root_mem (hK.subset hvK) hvr
              have hsp' := S.parentIn_spec hr' (hsub' hvK') hvr
              by_cases hvu : v = u
              · rw [hvu] at hsp hsp' ⊢; simp only [↓reduceIte]
                have hgu : S.IsStrictAncestor g u :=
                  ⟨hgb_s.1.trans hbu_s.1, fun h ↦ by
                    have h1 := hgb_s.depth_lt; have h2 := hbu_s.depth_lt; rw [h] at h1; omega⟩
                have h1 := hsp'.2.2 g hgK' hgu
                have h_inK : S.parentIn K' u ∈ K :=
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hsp'.1).2).2
                have h_ne_b : S.parentIn K' u ≠ b := (Finset.mem_erase.mp hsp'.1).1
                have hle_b : S.IsAncestor (S.parentIn K' u) b := by
                  rw [← hum.2.2]; exact hsp.2.2 _ h_inK hsp'.2.1
                have h2 := (S.parentIn_spec hK.root_mem (hK.subset hbK) hb_ne_r).2.2 _ h_inK
                  ⟨hle_b, h_ne_b⟩
                exact h2.antisymm h1
              · simp only [hvu, ↓reduceIte]
                have hp_ne_a : S.parentIn K v ≠ a := fun h ↦
                  not_isStrictAncestor_of_isLeaf hal (h ▸ hsp.2.1)
                have hp_ne_b : S.parentIn K v ≠ b := fun h ↦ by
                  have hv_ch : v ∈ (S.restrictRooted K hK.subset hK.root_mem).children b :=
                    RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact hvK,
                      by rw [restrictRooted_root]; exact hvr,
                        by rw [restrictRooted_parent]; exact h⟩
                  have hv_er :
                      v ∈ ((S.restrictRooted K hK.subset hK.root_mem).children b).erase a :=
                    Finset.mem_erase.mpr ⟨hva, hv_ch⟩
                  rw [hu_eq, Finset.mem_singleton] at hv_er
                  exact hvu hv_er
                have hp_inK' : S.parentIn K v ∈ K' :=
                  Finset.mem_erase.mpr ⟨hp_ne_b, Finset.mem_erase.mpr ⟨hp_ne_a, hsp.1⟩⟩
                exact (hsp.2.2 _ (Finset.mem_erase.mp (Finset.mem_erase.mp hsp'.1).2).2
                  hsp'.2.1).antisymm (hsp'.2.2 _ hp_inK' hsp.2.1)
          have hch_ne : ∀ v ∈ K', v ≠ g →
              (S.restrictRooted K' hsub' hr').children v =
              (S.restrictRooted K hK.subset hK.root_mem).children v := by
            intro v hvK' hvg
            ext x
            simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
              restrictRooted_parent]
            constructor
            · rintro ⟨hxK', hxr, hpx⟩
              rw [hpar_eq x hxK'] at hpx
              by_cases hxu : x = u
              · simp only [hxu, ↓reduceIte] at hpx; exact absurd hpx.symm hvg
              · simp only [hxu, ↓reduceIte] at hpx
                exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hxK').2).2, hxr, hpx⟩
            · rintro ⟨hxK, hxr, hpx⟩
              have hxa : x ≠ a := fun h ↦ (Finset.mem_erase.mp hvK').1 (hpx.symm.trans (by rw [h]))
              have hxb : x ≠ b := fun h ↦ hvg (hpx.symm.trans (by rw [h]))
              have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxK⟩⟩
              have hxu : x ≠ u := fun h ↦ (Finset.mem_erase.mp hvK').1
                (hpx.symm.trans (by rw [h]; exact hum.2.2))
              refine ⟨hxK', hxr, ?_⟩
              rw [hpar_eq x hxK']; simp [hxu, hpx]
          have hch_g : (S.restrictRooted K' hsub' hr').children g =
              insert u (((S.restrictRooted K hK.subset hK.root_mem).children g).erase b) := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_erase, RootedTree.mem_children,
              restrictRooted_verts, restrictRooted_root, restrictRooted_parent]
            constructor
            · rintro ⟨hxK', hxr, hpx⟩
              rw [hpar_eq x hxK'] at hpx
              by_cases hxu : x = u
              · exact Or.inl hxu
              · right; simp only [hxu, ↓reduceIte] at hpx
                exact ⟨(Finset.mem_erase.mp hxK').1,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hxK').2).2, hxr, hpx⟩
            · rintro (hxu | ⟨hxb, hxK, hxr, hpx⟩)
              · rw [hxu]; exact ⟨huK', hum.2.1, by rw [hpar_eq u huK']; simp⟩
              · have hxa : x ≠ a := fun h ↦ hgb_s.2 (hpx.symm.trans (by rw [h]))
                have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxK⟩⟩
                have hxu : x ≠ u := fun h ↦ hgb_s.2 (hpx.symm.trans (by rw [h]; exact hum.2.2))
                exact ⟨hxK', hxr, by rw [hpar_eq x hxK']; simp [hxu, hpx]⟩
          have hdeg_g : (S.restrictRooted K' hsub' hr').deg g =
              (S.restrictRooted K hK.subset hK.root_mem).deg g := by
            rw [RootedTree.deg_eq_card_children, RootedTree.deg_eq_card_children, hch_g]
            have hu_not : u ∉ ((S.restrictRooted K hK.subset hK.root_mem).children g).erase b := by
              intro hmem
              have hm := RootedTree.mem_children.mp (Finset.mem_erase.mp hmem).2
              rw [restrictRooted_parent] at hm
              exact hgb_s.2 (hm.2.2.symm.trans hum.2.2)
            have hb_ch : b ∈ (S.restrictRooted K hK.subset hK.root_mem).children g :=
              RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact hbK,
                by rw [restrictRooted_root]; exact hb_ne_r, by rw [restrictRooted_parent]⟩
            rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hb_ch,
              Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hb_ch⟩)]
          have hdeg_all : ∀ v ∈ K', (S.restrictRooted K' hsub' hr').deg v =
              (S.restrictRooted K hK.subset hK.root_mem).deg v := by
            intro v hvK'
            by_cases hvg : v = g
            · subst hvg; exact hdeg_g
            · rw [RootedTree.deg_eq_card_children, hch_ne v hvK' hvg,
                ← RootedTree.deg_eq_card_children]
          have hK' : S.ValidSubset K' := by
            refine ⟨hsub', hr', ?_, ?_, ?_⟩
            · right
              rw [hdeg_all S.root hr']
              have hK_ne1 : K.card ≠ 1 := by
                intro h1
                have h2 : 2 ≤ K.card := by
                  calc 2 = ({S.root, a} : Finset V).card := (Finset.card_pair har.symm).symm
                    _ ≤ K.card := Finset.card_le_card (by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl
                      · exact hK.root_mem
                      · exact haK)
                omega
              exact hK.root_deg.resolve_left hK_ne1
            · intro v hvK' hvr
              rw [hdeg_all v hvK']
              exact hK.inner_deg v (Finset.mem_erase.mp (Finset.mem_erase.mp hvK').2).2 hvr
            · intro v hvK' hvleaf
              have hvK := (Finset.mem_erase.mp (Finset.mem_erase.mp hvK').2).2
              refine hK.leaf_preserving v hvK ⟨by rw [restrictRooted_verts]; exact hvK,
                by simpa [restrictRooted_root] using hvleaf.2.1, ?_⟩
              rw [← hdeg_all v hvK']; exact hvleaf.2.2
          -- Every `y ∈ K'` strictly below `b` descends from `u`.
          have hbelow_b : ∀ y ∈ K', S.IsStrictAncestor b y → S.IsAncestor u y := by
            intro y hyK' hby
            have hyK : y ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hyK').2).2
            have hbyK : (S.restrictRooted K hK.subset hK.root_mem).IsStrictAncestor b y :=
              ⟨(S.restrictRooted_isAncestor_iff hK.subset hK.root_mem hbK hyK).mpr hby.1, hby.2⟩
            obtain ⟨ch, hch, hchy, _⟩ :=
              (S.restrictRooted K hK.subset hK.root_mem).exists_unique_child_isAncestor hbyK
            have hchK : ch ∈ K := by
              have hm := RootedTree.mem_children.mp hch
              rw [restrictRooted_verts] at hm; exact hm.1
            have hchy_S : S.IsAncestor ch y :=
              (S.restrictRooted_isAncestor_iff hK.subset hK.root_mem hchK hyK).mp hchy
            have hch_ne_a : ch ≠ a := fun h ↦ by
              rw [h] at hchy_S
              exact not_isStrictAncestor_of_isLeaf hal
                ⟨hchy_S, fun heq ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hyK').2).1 heq.symm⟩
            have hch_er : ch ∈ ((S.restrictRooted K hK.subset hK.root_mem).children b).erase a :=
              Finset.mem_erase.mpr ⟨hch_ne_a, hch⟩
            rw [hu_eq, Finset.mem_singleton] at hch_er
            rwa [← hch_er]
          -- Hence every `x` with `b ≤ x < u` is pruned in `K'`, so `canonicalPathSet K b ⊆
          -- canonicalPathSet K' u`.
          have hpath_b_sub : S.canonicalPathSet K b ⊆ S.canonicalPathSet K' u := by
            intro w hw
            rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwb, hcan⟩
            refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwb.trans hbu_s.1,
              fun x hxV hwx hxu ↦ ?_⟩
            by_cases hbx : S.IsAncestor b x
            · have hx_not_K' : x ∉ K' := fun hxK' ↦ by
                by_cases hxb : x = b
                · subst hxb; exact (Finset.notMem_erase _ _) hxK'
                · have hxK : x ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hxK').2).2
                  have hle := (S.parentIn_spec hK.root_mem (hK.subset hum.1) hum.2.1).2.2 x hxK hxu
                  rw [hum.2.2] at hle
                  exact hxb (hle.antisymm hbx)
              refine ⟨hxV, hx_not_K', ?_⟩
              obtain ⟨ch, hch, hchu, hch_u⟩ := S.exists_unique_child_isAncestor hxu
              have hact_sub : S.activeChildren K' x ⊆ {ch} := by
                intro ch' hch'
                obtain ⟨hch'_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch'
                rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
                have hcm' := RootedTree.mem_children.mp hch'_m
                have hxch' : S.IsAncestor x ch' := by
                  rw [← hcm'.2.2]; exact S.parent_isAncestor hcm'.1
                have hby : S.IsStrictAncestor b y :=
                  ⟨hbx.trans (hxch'.trans hy.1), fun h ↦ (Finset.notMem_erase _ _) (h ▸ hy.2)⟩
                have huy : S.IsAncestor u y := hbelow_b y hy.2 hby
                have hxy : S.IsStrictAncestor x y :=
                  ⟨hxu.1.trans huy, fun h ↦ hx_not_K' (h ▸ hy.2)⟩
                obtain ⟨d, _, _, hd_u⟩ := S.exists_unique_child_isAncestor hxy
                rw [Finset.mem_singleton]
                exact (hd_u ch' hch'_m hy.1).trans (hd_u ch hch (hchu.trans huy)).symm
              have hch_in : ch ∈ S.activeChildren K' x :=
                RootedTree.mem_activeChildren.mpr ⟨hch, u, Finset.mem_inter.mpr
                  ⟨RootedTree.mem_descendants.mpr hchu, huK'⟩⟩
              rw [RootedTree.activeBranchCount_eq_card,
                Finset.Subset.antisymm hact_sub (Finset.singleton_subset_iff.mpr hch_in),
                Finset.card_singleton]
            · rcases S.isAncestor_total_of_isAncestor hxu.1 hbu_s.1 with hxb | hbx'
              · have hxb_ne : x ≠ b := fun h ↦
                  hbx (by rw [h]; exact S.isAncestor_refl (hK.subset hbK))
                have hxpr := hcan x hxV hwx ⟨hxb, hxb_ne⟩
                have hK'sub : K' ⊆ K := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
                refine ⟨hxV, fun hxK' ↦ hxpr.2.1 (hK'sub hxK'), ?_⟩
                have hle1 : S.activeBranchCount K' x ≤ S.activeBranchCount K x := by
                  rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
                  refine Finset.card_le_card fun ch hch ↦ ?_
                  obtain ⟨hch_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch
                  rw [Finset.mem_inter] at hy
                  exact RootedTree.mem_activeChildren.mpr
                    ⟨hch_m, y, Finset.mem_inter.mpr ⟨hy.1, hK'sub hy.2⟩⟩
                have hge1 : 1 ≤ S.activeBranchCount K' x := by
                  obtain ⟨ch, hch, hchu, _⟩ := S.exists_unique_child_isAncestor hxu
                  rw [RootedTree.activeBranchCount_eq_card]
                  exact Finset.card_pos.mpr ⟨ch, RootedTree.mem_activeChildren.mpr
                    ⟨hch, u, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchu, huK'⟩⟩⟩
                have hx1 : S.activeBranchCount K x = 1 := hxpr.2.2
                omega
              · exact absurd hbx' hbx
          have hK'sub : K' ⊆ K := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          have hpath_u_sub : S.canonicalPathSet K u ⊆ S.canonicalPathSet K' u :=
            S.canonicalPathSet_subset_of_subset hK'sub huK'
          have hdisj_bu : Disjoint (S.canonicalPathSet K b) (S.canonicalPathSet K u) :=
            S.canonicalPathSet_disjoint hbK hum.1 hub.symm
          have hind_le : S.inducedWeight K b + S.inducedWeight K u ≤ S.inducedWeight K' u := by
            rw [inducedWeight_eq_sum, inducedWeight_eq_sum, inducedWeight_eq_sum]
            rw [← Finset.sum_union hdisj_bu]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.union_subset hpath_b_sub hpath_u_sub)
              fun w hw _ ↦ le_of_lt (S.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
                (RootedTree.mem_canonicalPathSet.mp hw).2.1)
          exact ⟨u, huK', hum.2.2, hK', hind_le⟩
        obtain ⟨u₁, hu₁K', hu₁_par, hK₁', hind₁⟩ :=
          hdrop_pair T₁ M.hK₁ hc₁K hc₁r hc₁_leaf hq₁_ne_r hq₁_deg2
        obtain ⟨u₂, hu₂K', hu₂_par, hK₂', hind₂⟩ :=
          hdrop_pair T₂ M.hK₂ hcK hc.2.1 hleaf hq_ne_r hq_deg2
        -- `M.iso.toFun u₁ = u₂` (both are the unique non-`c`/`c₁` child of `q`/`q₁`).
        have hu₁_map : M.iso.toFun u₁ = u₂ := by
          have hu₁K : u₁ ∈ M.K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁K').2).2
          have hu₁_ne_c₁ : u₁ ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁K').2).1
          have hu₁_ne_q₁ : u₁ ≠ q₁ := (Finset.mem_erase.mp hu₁K').1
          have hu₁r : u₁ ≠ T₁.root := by
            rintro rfl
            rw [T₁.parentIn_root] at hu₁_par
            exact hq₁_ne_r hu₁_par.symm
          have hmp := M.iso.map_parent u₁ (by rw [restrict_verts]; exact hu₁K)
          have hp1 : (T₁.restrict M.K₁ M.hK₁).parent u₁ = q₁ := by
            rw [T₁.restrict_toRootedTree, restrictRooted_parent]; exact hu₁_par
          have hp2_all : ∀ w, (T₂.restrict M.K₂ M.hK₂).parent w = T₂.parentIn M.K₂ w :=
            fun w ↦ by rw [T₂.restrict_toRootedTree, restrictRooted_parent]
          have hp2 := hp2_all (M.iso.toFun u₁)
          rw [hp1, hp2, hq₁_eq] at hmp
          have hfu₁_ch :
              M.iso.toFun u₁ ∈ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q := by
            refine RootedTree.mem_children.mpr
              ⟨?_, ?_, by rw [restrictRooted_parent]; exact hmp.symm⟩
            · rw [restrictRooted_verts]
              simpa [restrict_verts] using M.iso.map_mem u₁ (by rw [restrict_verts]; exact hu₁K)
            · rw [restrictRooted_root]
              intro hr
              have hmr : M.iso.toFun T₁.root = T₂.root := by
                simpa [restrict_root] using M.iso.map_root
              rw [← hmr] at hr
              exact hu₁r (M.iso.injOn (by rw [restrict_verts]; exact hu₁K)
                (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
          have hfu₁_ne_c : M.iso.toFun u₁ ≠ c := fun h ↦ hu₁_ne_c₁ (by
            have := congrArg M.iso.invFun h
            rwa [M.iso.left_inv u₁ (by rw [restrict_verts]; exact hu₁K)] at this)
          have hu₂K : u₂ ∈ M.K₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂K').2).2
          have hu₂_ne_c : u₂ ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂K').2).1
          have hu₂r : u₂ ≠ T₂.root := by
            rintro rfl; rw [T₂.parentIn_root] at hu₂_par; exact hq_ne_r hu₂_par.symm
          have hu₂_ch : u₂ ∈ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q :=
            RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact hu₂K,
              by rw [restrictRooted_root]; exact hu₂r, by rw [restrictRooted_parent]; exact hu₂_par⟩
          have hc_ch : c ∈ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q :=
            RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact hcK,
              by rw [restrictRooted_root]; exact hc.2.1, by rw [restrictRooted_parent]⟩
          have her_card :
              (((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q).erase c).card =
                1 := by
            rw [Finset.card_erase_of_mem hc_ch, ← RootedTree.deg_eq_card_children, hq_deg2]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp her_card
          have h1 :
              M.iso.toFun u₁ ∈
                ((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q).erase c :=
            Finset.mem_erase.mpr ⟨hfu₁_ne_c, hfu₁_ch⟩
          have h2 :
              u₂ ∈ ((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children q).erase c :=
            Finset.mem_erase.mpr ⟨hu₂_ne_c, hu₂_ch⟩
          rw [hz, Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        let hiso' : TreeIso (T₁.restrict ((M.K₁.erase c₁).erase q₁) hK₁').toRootedTree
            (T₂.restrict ((M.K₂.erase c).erase q) hK₂').toRootedTree := by
          refine TreeIso.of_isAncestor_iff M.iso.toFun M.iso.invFun ?_ ?_ ?_ ?_ ?_ ?_
          · intro v hv
            rw [restrict_verts, Finset.mem_erase, Finset.mem_erase] at hv ⊢
            refine ⟨fun h ↦ hv.1 (M.iso.injOn (by rw [restrict_verts]; exact hv.2.2)
              (by rw [restrict_verts]; exact hq₁K) (h.trans hq₁_eq.symm)),
              fun h ↦ hv.2.1 (by
                have := congrArg M.iso.invFun h
                rwa [M.iso.left_inv v (by rw [restrict_verts]; exact hv.2.2)] at this), ?_⟩
            simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2.2)
          · intro w hw
            rw [restrict_verts, Finset.mem_erase, Finset.mem_erase] at hw ⊢
            refine ⟨fun h ↦ hw.1 (by
              have := congrArg M.iso.toFun h
              rwa [M.iso.right_inv w (by rw [restrict_verts]; exact hw.2.2), hq₁_eq] at this),
              fun h ↦ hw.2.1 (by
                have := congrArg M.iso.toFun h
                rwa [M.iso.right_inv w (by rw [restrict_verts]; exact hw.2.2),
                  M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this), ?_⟩
            simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hw.2.2)
          · intro v hv
            rw [restrict_verts] at hv
            exact M.iso.left_inv v
              (by rw [restrict_verts]; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2)
          · intro w hw
            rw [restrict_verts] at hw
            exact M.iso.right_inv w
              (by rw [restrict_verts]; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2)
          · simpa [restrict_root] using M.iso.map_root
          · intro u hu v hv
            rw [restrict_verts] at hu hv
            have huK : u ∈ M.K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
            have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
            have hfu : M.iso.toFun u ∈ (M.K₂.erase c).erase q := by
              refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hu).1
                (M.iso.injOn (by rw [restrict_verts]; exact huK)
                  (by rw [restrict_verts]; exact hq₁K)
                  (h.trans hq₁_eq.symm)), Finset.mem_erase.mpr ⟨fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (by
                  have := congrArg M.iso.invFun h
                  rwa [M.iso.left_inv u (by rw [restrict_verts]; exact huK)] at this), ?_⟩⟩
              simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact huK)
            have hfv : M.iso.toFun v ∈ (M.K₂.erase c).erase q := by
              refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1
                (M.iso.injOn (by rw [restrict_verts]; exact hvK)
                  (by rw [restrict_verts]; exact hq₁K)
                  (h.trans hq₁_eq.symm)), Finset.mem_erase.mpr ⟨fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (by
                  have := congrArg M.iso.invFun h
                  rwa [M.iso.left_inv v (by rw [restrict_verts]; exact hvK)] at this), ?_⟩⟩
              simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
            rw [T₂.restrict_toRootedTree ((M.K₂.erase c).erase q) hK₂',
              T₁.restrict_toRootedTree ((M.K₁.erase c₁).erase q₁) hK₁',
              T₂.restrictRooted_isAncestor_iff hK₂'.subset hK₂'.root_mem hfu hfv,
              T₁.restrictRooted_isAncestor_iff hK₁'.subset hK₁'.root_mem hu hv]
            have h1 := M.iso.map_isAncestor_iff (by rw [restrict_verts]; exact huK)
              (by rw [restrict_verts]; exact hvK)
            have hl : ∀ a b, a ∈ M.K₂ → b ∈ M.K₂ →
                ((T₂.restrict M.K₂ M.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
              fun a b ha hb ↦ by
                rw [T₂.restrict_toRootedTree]
                exact T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem ha hb
            have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u v ↔
              T₁.IsAncestor u v := by
              rw [T₁.restrict_toRootedTree]
              exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem huK hvK
            exact ((hl _ _ (Finset.mem_erase.mp (Finset.mem_erase.mp hfu).2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hfv).2).2).symm.trans h1).trans hr'
        let M₀ : DeformationMapping T₁ T₂ :=
          { K₁ := (M.K₁.erase c₁).erase q₁
            K₂ := (M.K₂.erase c).erase q
            hK₁ := hK₁'
            hK₂ := hK₂'
            iso := hiso' }
        have hM₀_cost : M₀.cost ≤ M.cost + 2 * T₂.weight c := by
          rw [M₀.cost_eq_totalPersistence_sub_two_savedWeight,
            M.cost_eq_totalPersistence_sub_two_savedWeight]
          have hc₁_er : c₁ ∈ M.K₁.erase T₁.root := Finset.mem_erase.mpr ⟨hc₁r, hc₁K⟩
          have hq₁_ne_c₁ : q₁ ≠ c₁ :=
            (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hc₁K) hc₁r).2.1.2
          have hq₁_er : q₁ ∈ (M.K₁.erase T₁.root).erase c₁ :=
            Finset.mem_erase.mpr ⟨hq₁_ne_c₁, Finset.mem_erase.mpr ⟨hq₁_ne_r, hq₁K⟩⟩
          have hu₁r : u₁ ≠ T₁.root := by
            rintro rfl; rw [T₁.parentIn_root] at hu₁_par; exact hq₁_ne_r hu₁_par.symm
          have hu₁_er : u₁ ∈ ((M.K₁.erase T₁.root).erase c₁).erase q₁ :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu₁K').1,
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hu₁K').2).1,
                Finset.mem_erase.mpr ⟨hu₁r, (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁K').2).2⟩⟩⟩
          have hset_eq : ((M.K₁.erase c₁).erase q₁).erase T₁.root =
              ((M.K₁.erase T₁.root).erase c₁).erase q₁ := by
            ext x; simp only [Finset.mem_erase]; tauto
          have hsw_le : M.savedWeight - M₀.savedWeight ≤ T₂.weight c := by
            rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
            rw [hset_eq, ← Finset.add_sum_erase _ _ hc₁_er, ← Finset.add_sum_erase _ _ hq₁_er,
              ← Finset.add_sum_erase _ _ hu₁_er, ← Finset.add_sum_erase _ _ hu₁_er]
            have hrest : ∑ v ∈ (((M.K₁.erase T₁.root).erase c₁).erase q₁).erase u₁,
                min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) ≤
                ∑ v ∈ (((M.K₁.erase T₁.root).erase c₁).erase q₁).erase u₁,
                min (T₁.inducedWeight ((M.K₁.erase c₁).erase q₁) v)
                  (T₂.inducedWeight ((M.K₂.erase c).erase q) (M₀.iso.toFun v)) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hv' : v ∈ (M.K₁.erase c₁).erase q₁ := by
                have := (Finset.mem_erase.mp hv).2
                rw [← hset_eq] at this
                exact (Finset.mem_erase.mp this).2
              have hfv' : M.iso.toFun v ∈ (M.K₂.erase c).erase q := by
                simpa [hiso', restrict_verts] using
                  hiso'.map_mem v (by rw [restrict_verts]; exact hv')
              exact min_le_min
                (T₁.inducedWeight_le_of_subset
                  ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hv')
                (T₂.inducedWeight_le_of_subset
                  ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hfv')
            have hu_comb :
                min (T₁.inducedWeight M.K₁ q₁) (T₂.inducedWeight M.K₂ (M.iso.toFun q₁)) +
                min (T₁.inducedWeight M.K₁ u₁) (T₂.inducedWeight M.K₂ (M.iso.toFun u₁)) ≤
                min (T₁.inducedWeight ((M.K₁.erase c₁).erase q₁) u₁)
                  (T₂.inducedWeight ((M.K₂.erase c).erase q) (M₀.iso.toFun u₁)) := by
              have hfm : M₀.iso.toFun u₁ = u₂ := hu₁_map
              rw [hfm, hq₁_eq, hu₁_map]
              exact (min_add_ge_min_add_min _ _ _ _).trans (min_le_min hind₁ hind₂)
            have hmin_c : min (T₁.inducedWeight M.K₁ c₁) (T₂.inducedWeight M.K₂ (M.iso.toFun c₁)) ≤
                T₂.weight c := by
              rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK), hind_c]
              exact min_le_right _ _
            linarith
          linarith
        -- Note `p ∉ M₀.K₂`: if `p ∈ M.K₂` then `p = q`, which was erased!
        have hp_not_M₀ : p ∉ M₀.K₂ := by
          intro hp0
          have hpK : p ∈ M.K₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp0).2).2
          have hp_eq_q : p = q := by
            have h1 := (T₂.parentIn_spec M.hK₂.root_mem hc.1 hc.2.1).2.2 p hpK
              ⟨T₂.parent_isAncestor hc.1, T₂.parent_ne_self hc.1 hc.2.1⟩
            have h2 := (T₂.isStrictAncestor_iff_parent.mp hqc_s).2.2
            exact h1.antisymm h2
          exact (Finset.mem_erase.mp hp0).1 hp_eq_q
        have hc_not_M₀ : c ∉ M₀.K₂ := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hKsub : M₀.K₂ ⊆ (T₂.contract c hc).verts := by
          rw [contract_verts]
          split_ifs
          · intro x hx
            exact Finset.mem_erase.mpr
              ⟨fun h ↦ hp_not_M₀ (by change T₂.parent c ∈ M₀.K₂; rwa [← h]),
                Finset.mem_erase.mpr ⟨fun h ↦ hc_not_M₀ (h ▸ hx), hK₂'.subset hx⟩⟩
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun h ↦ hc_not_M₀ (h ▸ hx), hK₂'.subset hx⟩
        have hncov : c ∉ T₂.coveredEdges M₀.K₂ := by
          intro hmem
          obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
          exact not_isStrictAncestor_of_isLeaf hleaf
            ⟨(RootedTree.mem_canonicalPathSet.mp hcv).2.2.1,
              fun h ↦ hc_not_M₀ (h ▸ (Finset.mem_erase.mp hv).2)⟩
        obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub
        exact ⟨M', by rw [hM'_eq hncov]; linarith⟩

/-- **One-Step Triangle Inequality**: any single edit step `EditStep T₂ T₃ r` increases the
minimum deformation-mapping cost from `T₁` by at most `r`. -/
theorem exists_deformationMapping_step {T₁ T₂ T₃ : EdgeMergeTree V} {r : ℝ}
    (M : DeformationMapping T₁ T₂) (hstep : EditStep T₂ T₃ r) :
    ∃ M' : DeformationMapping T₁ T₃, M'.cost ≤ M.cost + r := by
  cases hstep with
  | iso e => exact exists_deformationMapping_iso M e
  | relabel c hc hcr w hw => exact exists_deformationMapping_relabel M c hc hcr w hw
  | insert c hc h => exact exists_deformationMapping_insert M c hc h
  | contract c hc =>
    by_cases hsub : M.K₂ ⊆ (T₂.contract c hc).verts
    · obtain ⟨M', hle, _⟩ := exists_deformationMapping_contract_subset M c hc hsub
      exact ⟨M', hle⟩
    · by_cases hcK : c ∈ M.K₂
      · by_cases hleaf : T₂.IsLeaf c
        · exact exists_deformationMapping_contract_leaf M c hc hcK hleaf
        · exact exists_deformationMapping_contract_inner M c hc hcK hleaf
      · -- `c ∉ M.K₂` and `¬ M.K₂ ⊆ (T₂.contract c hc).verts` forces `IsPrunedByContract c`.
        have hpr_p : T₂.IsPrunedByContract c ∧ T₂.parent c ∈ M.K₂ := by
          by_contra hnot
          apply hsub
          intro x hx
          rw [contract_verts]
          by_cases hpr : T₂.IsPrunedByContract c
          · simp only [hpr, ↓reduceIte]
            have hp_not : T₂.parent c ∉ M.K₂ := fun hp ↦ hnot ⟨hpr, hp⟩
            exact Finset.mem_erase.mpr ⟨fun h ↦ hp_not (h ▸ hx),
              Finset.mem_erase.mpr ⟨fun h ↦ hcK (h ▸ hx), M.hK₂.subset hx⟩⟩
          · simp only [hpr, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨fun h ↦ hcK (h ▸ hx), M.hK₂.subset hx⟩
        obtain ⟨M₀, hKsub₀, hncov₀, hM₀_le⟩ :=
          exists_deformationMapping_avoid_prunedParent M c hc hcK hpr_p.1 hpr_p.2
        obtain ⟨M', hle', _⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub₀
        exact ⟨M', by linarith⟩

/-- Induction along any finite edit sequence `EditReach T₂ T₃ r`. -/
theorem exists_deformationMapping_of_reach {T₁ T₂ T₃ : EdgeMergeTree V} {r : ℝ}
    (M : DeformationMapping T₁ T₂) (hreach : EditReach T₂ T₃ r) :
    ∃ M' : DeformationMapping T₁ T₃, M'.cost ≤ M.cost + r := by
  induction hreach with
  | refl => exact ⟨M, by linarith⟩
  | step hst _ ih =>
    obtain ⟨M₁, h1⟩ := exists_deformationMapping_step M hst
    obtain ⟨M₂, h2⟩ := ih M₁
    exact ⟨M₂, by linarith⟩

/-- Every edit sequence `EditReach T₁ T₂ r` is dominated by a static `DeformationMapping T₁ T₂`
of cost `≤ r`. -/
theorem exists_deformationMapping_le_of_editReach {T₁ T₂ : EdgeMergeTree V} {r : ℝ}
    (hreach : EditReach T₁ T₂ r) :
    ∃ M : DeformationMapping T₁ T₂, M.cost ≤ r := by
  obtain ⟨M, hM⟩ := exists_deformationMapping_of_reach (DeformationMapping.id T₁) hreach
  rw [DeformationMapping.cost_id, zero_add] at hM
  exact ⟨M, hM⟩

/-! ### Exact Edit-Mapping Equivalence and Corollaries -/

/-- **Main Structural Equivalence**: the unconstrained deformation-based edit distance `editDist`
equals the minimum static deformation-mapping cost `mapDist`. -/
theorem editDist_eq_mapDist (T₁ T₂ : EdgeMergeTree V) : editDist T₁ T₂ = mapDist T₁ T₂ := by
  refine le_antisymm (editDist_le_mapDist T₁ T₂) ?_
  refine le_editDist_of_forall fun r hr ↦ ?_
  obtain ⟨M, hM⟩ := exists_deformationMapping_le_of_editReach hr
  exact (mapDist_le M).trans hM

/-- `editDist` is always attained by a concrete optimal `DeformationMapping`. -/
theorem exists_min_deformationMapping_editDist (T₁ T₂ : EdgeMergeTree V) :
    ∃ M : DeformationMapping T₁ T₂, M.cost = editDist T₁ T₂ := by
  rw [editDist_eq_mapDist]
  exact exists_min_deformationMapping T₁ T₂

/-- `editDist` is always attained by a finite edit sequence `EditReach`. -/
theorem exists_min_editReach (T₁ T₂ : EdgeMergeTree V) :
    EditReach T₁ T₂ (editDist T₁ T₂) := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist T₁ T₂
  rw [← hM]
  exact exists_editReach_of_deformationMapping M

/-- **Identity of Indiscernibles**: `editDist T₁ T₂ = 0` iff `T₁` and `T₂` are isomorphic as
edge-labeled merge trees. -/
theorem editDist_eq_zero_iff_iso (T₁ T₂ : EdgeMergeTree V) :
    editDist T₁ T₂ = 0 ↔ Nonempty (EdgeMergeTree.Iso T₁ T₂) := by
  constructor
  · intro h0
    obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist T₁ T₂
    rw [h0] at hM
    rw [DeformationMapping.cost_eq, DeformationMapping.relabelCost_eq_sum] at hM
    have hd1 : 0 ≤ T₁.delCost M.K₁ := T₁.delCost_nonneg M.K₁
    have hd2 : 0 ≤ T₂.delCost M.K₂ := T₂.delCost_nonneg M.K₂
    have hrel : 0 ≤ ∑ v ∈ M.K₁.erase T₁.root,
        |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK₁_eq : M.K₁ = T₁.verts :=
      T₁.eq_verts_of_delCost_eq_zero M.hK₁.subset M.hK₁.root_mem (by linarith)
    have hK₂_eq : M.K₂ = T₂.verts :=
      T₂.eq_verts_of_delCost_eq_zero M.hK₂.subset M.hK₂.root_mem (by linarith)
    have hrel0 : ∑ v ∈ M.K₁.erase T₁.root,
        |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| = 0 := by linarith
    have hw_eq : ∀ v ∈ T₁.verts, v ≠ T₁.root →
        T₂.weight (M.iso.toFun v) = T₁.weight v := by
      intro v hv hvr
      have hv_er : v ∈ M.K₁.erase T₁.root := Finset.mem_erase.mpr ⟨hvr, hK₁_eq ▸ hv⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hrel0 v hv_er
      have heq : T₁.inducedWeight M.K₁ v = T₂.inducedWeight M.K₂ (M.iso.toFun v) :=
        sub_eq_zero.mp (abs_eq_zero.mp hterm)
      have hfv_mem : M.iso.toFun v ∈ T₂.verts := by
        rw [← hK₂_eq]
        simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts, hK₁_eq]; exact hv)
      have hfv_ne : M.iso.toFun v ≠ T₂.root := by
        intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hvr (M.iso.injOn (by rw [restrict_verts, hK₁_eq]; exact hv)
          (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
      have hw1 : T₁.inducedWeight M.K₁ v = T₁.weight v := by
        rw [hK₁_eq]; exact T₁.inducedWeight_verts_self hv hvr
      have hw2_all : ∀ w ∈ T₂.verts, w ≠ T₂.root → T₂.inducedWeight M.K₂ w = T₂.weight w :=
        fun w hw hwr ↦ by rw [hK₂_eq]; exact T₂.inducedWeight_verts_self hw hwr
      have hw2 := hw2_all (M.iso.toFun v) hfv_mem hfv_ne
      rw [hw1, hw2] at heq
      exact heq.symm
    refine ⟨{
      toFun := M.iso.toFun
      invFun := M.iso.invFun
      map_mem := fun v hv ↦ by
        rw [← hK₂_eq]
        simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts, hK₁_eq]; exact hv)
      inv_mem := fun w hw ↦ by
        rw [← hK₁_eq]
        simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts, hK₂_eq]; exact hw)
      left_inv := fun v hv ↦ M.iso.left_inv v (by rw [restrict_verts, hK₁_eq]; exact hv)
      right_inv := fun w hw ↦ M.iso.right_inv w (by rw [restrict_verts, hK₂_eq]; exact hw)
      map_root := by simpa [restrict_root] using M.iso.map_root
      map_parent := fun v hv ↦ by
        have hmp := M.iso.map_parent v (by rw [restrict_verts, hK₁_eq]; exact hv)
        have h1 : (T₁.restrict M.K₁ M.hK₁).parent v = T₁.parent v := by
          rw [T₁.restrict_toRootedTree, restrictRooted_parent, hK₁_eq, T₁.parentIn_verts_self hv]
        have hfv : M.iso.toFun v ∈ T₂.verts := by
          rw [← hK₂_eq]
          simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts, hK₁_eq]; exact hv)
        have h2_all : ∀ w ∈ T₂.verts, (T₂.restrict M.K₂ M.hK₂).parent w = T₂.parent w :=
          fun w hw ↦ by
            rw [T₂.restrict_toRootedTree, restrictRooted_parent, hK₂_eq, T₂.parentIn_verts_self hw]
        have h2 := h2_all (M.iso.toFun v) hfv
        rwa [h1, h2] at hmp
      map_weight := hw_eq }⟩
  · rintro ⟨e⟩
    exact editDist_eq_zero_of_iso e

/-- If all edge weights of `T₁` and `T₂` are natural numbers, then `editDist T₁ T₂` is a natural
number (needed for the integer decision problem in Section 3). -/
theorem editDist_nat_of_natWeights (T₁ T₂ : EdgeMergeTree V)
    (w₁ : V → ℕ) (hw₁ : ∀ v ∈ T₁.verts, v ≠ T₁.root → T₁.weight v = (w₁ v : ℝ))
    (w₂ : V → ℕ) (hw₂ : ∀ v ∈ T₂.verts, v ≠ T₂.root → T₂.weight v = (w₂ v : ℝ)) :
    ∃ n : ℕ, editDist T₁ T₂ = (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist T₁ T₂
  have hdel₁ : ∃ d₁ : ℕ, T₁.delCost M.K₁ = (d₁ : ℝ) := by
    refine ⟨∑ x ∈ (T₁.verts.erase T₁.root) \ T₁.coveredEdges M.K₁, w₁ x, ?_⟩
    rw [T₁.delCost_eq_sum_uncovered M.K₁, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
    exact hw₁ x hxm.2 hxm.1
  have hdel₂ : ∃ d₂ : ℕ, T₂.delCost M.K₂ = (d₂ : ℝ) := by
    refine ⟨∑ x ∈ (T₂.verts.erase T₂.root) \ T₂.coveredEdges M.K₂, w₂ x, ?_⟩
    rw [T₂.delCost_eq_sum_uncovered M.K₂, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxm := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
    exact hw₂ x hxm.2 hxm.1
  have hrel : ∃ r : ℕ, M.relabelCost = (r : ℝ) := by
    classical
    let f : V → ℕ := fun v ↦
      if hv : v ∈ M.K₁.erase T₁.root then
        let a := ∑ x ∈ T₁.canonicalPathSet M.K₁ v, w₁ x
        let b := ∑ x ∈ T₂.canonicalPathSet M.K₂ (M.iso.toFun v), w₂ x
        if a ≤ b then b - a else a - b
      else 0
    refine ⟨∑ v ∈ M.K₁.erase T₁.root, f v, ?_⟩
    rw [DeformationMapping.relabelCost_eq_sum]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [f, hv, ↓reduceDIte]
    have ha : T₁.inducedWeight M.K₁ v = ((∑ x ∈ T₁.canonicalPathSet M.K₁ v, w₁ x : ℕ) : ℝ) := by
      rw [inducedWeight_eq_sum]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun x hx ↦
        hw₁ x (RootedTree.mem_canonicalPathSet.mp hx).1 (RootedTree.mem_canonicalPathSet.mp hx).2.1
    have hb : T₂.inducedWeight M.K₂ (M.iso.toFun v) =
        ((∑ x ∈ T₂.canonicalPathSet M.K₂ (M.iso.toFun v), w₂ x : ℕ) : ℝ) := by
      rw [inducedWeight_eq_sum]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun x hx ↦
        hw₂ x (RootedTree.mem_canonicalPathSet.mp hx).1 (RootedTree.mem_canonicalPathSet.mp hx).2.1
    rw [ha, hb]
    set a := ∑ x ∈ T₁.canonicalPathSet M.K₁ v, w₁ x
    set b := ∑ x ∈ T₂.canonicalPathSet M.K₂ (M.iso.toFun v), w₂ x
    split_ifs with hle
    · rw [abs_of_nonpos (by exact_mod_cast (show (a : ℤ) - b ≤ 0 by omega)),
        Nat.cast_sub hle]; ring
    · have hge : b ≤ a := by omega
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ a - b by omega)),
        Nat.cast_sub hge]
  obtain ⟨d₁, hd₁⟩ := hdel₁
  obtain ⟨d₂, hd₂⟩ := hdel₂
  obtain ⟨r, hr⟩ := hrel
  refine ⟨d₁ + r + d₂, ?_⟩
  rw [← hM]; rw [DeformationMapping.cost_eq]
  rw [hd₁, hr, hd₂]; push_cast; ring

end Papers.arxiv_2308_08484

