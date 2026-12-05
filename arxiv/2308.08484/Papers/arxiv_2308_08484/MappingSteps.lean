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

public import Papers.arxiv_2308_08484.Mapping
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deformation Mapping Step Lemmas (Isomorphism, Relabel, Insert, Inner Contraction)

Proves the one-step cost bounds for `DeformationMapping` under isomorphism, relabel, insertion,
subset contraction, pruned-parent avoidance, and inner-node contraction steps.

## Main results

* `exists_deformationMapping_iso`, `exists_deformationMapping_relabel`,
  `exists_deformationMapping_insert`: one-step bounds for isomorphism, relabel, and insertion.
* `exists_deformationMapping_contract_subset`: contraction preserving `M.K₂ ⊆ V(T₂.contract c)`.
* `exists_deformationMapping_avoid_prunedParent`: avoiding a pruned parent `p ∈ M.K₂`.
* `exists_deformationMapping_contract_inner`: contracting an inner node `c ∈ M.K₂`.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V : Type*} [DecidableEq V]

theorem exists_deformationMapping_iso {T₁ T₂ T₃ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (e : EdgeMergeTree.Iso T₂ T₃) :
    ∃ M' : DeformationMapping T₁ T₃, M'.cost ≤ M.cost + 0 := by
  let K₃ : Finset V := M.K₂.image e.toFun
  have hsub₃ : K₃ ⊆ T₃.verts := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact e.map_mem v (M.hK₂.subset hv)
  have hr₃ : T₃.root ∈ K₃ := by
    rw [← e.map_root]; exact Finset.mem_image_of_mem e.toFun M.hK₂.root_mem
  have he_anc : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts,
      T₃.IsAncestor (e.toFun u) (e.toFun v) ↔ T₂.IsAncestor u v := by
    intro u hu v hv
    constructor
    · intro h
      rcases RootedTree.isAncestor_iff.mp h with ⟨_, _, k, hk⟩
      refine RootedTree.isAncestor_iff.mpr ⟨hu, hv, k, ?_⟩
      rw [← e.toTreeIso.map_iterate_parent hv k] at hk
      exact e.toTreeIso.injOn (T₂.iterate_parent_mem hv k) hu hk
    · intro h
      rcases RootedTree.isAncestor_iff.mp h with ⟨_, _, k, hk⟩
      refine RootedTree.isAncestor_iff.mpr ⟨e.map_mem u hu, e.map_mem v hv, k, ?_⟩
      rw [← e.toTreeIso.map_iterate_parent hv k, hk]
  let hiso23 : TreeIso (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem)
      (T₃.restrictRooted K₃ hsub₃ hr₃) :=
    TreeIso.of_isAncestor_iff e.toFun e.invFun
      (fun v hv ↦ by rw [restrictRooted_verts] at hv ⊢; exact Finset.mem_image_of_mem e.toFun hv)
      (fun w hw ↦ by
        rw [restrictRooted_verts] at hw ⊢
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [e.left_inv v (M.hK₂.subset hv)]; exact hv)
      (fun v hv ↦ e.left_inv v (M.hK₂.subset (by rw [restrictRooted_verts] at hv; exact hv)))
      (fun w hw ↦ e.right_inv w (hsub₃ (by rw [restrictRooted_verts] at hw; exact hw)))
      (by simp [restrictRooted_root, e.map_root])
      (fun u hu v hv ↦ by
        rw [restrictRooted_verts] at hu hv
        rw [T₃.restrictRooted_isAncestor_iff hsub₃ hr₃ (Finset.mem_image_of_mem _ hu)
          (Finset.mem_image_of_mem _ hv),
          T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem hu hv]
        exact he_anc u (M.hK₂.subset hu) v (M.hK₂.subset hv))
  have hK₃ : T₃.ValidSubset K₃ := by
    refine ⟨hsub₃, hr₃, ?_, ?_, ?_⟩
    · have hcard : K₃.card = M.K₂.card :=
        Finset.card_image_of_injOn (fun a ha b hb h ↦
          e.toTreeIso.injOn (M.hK₂.subset ha) (M.hK₂.subset hb) h)
      rcases M.hK₂.root_deg with h1 | h1
      · left; exact hcard.trans h1
      · right
        have hdeg := hiso23.deg_eq (by rw [restrictRooted_verts]; exact M.hK₂.root_mem)
        have hfr : hiso23.toFun T₂.root = T₃.root := e.map_root
        rw [hfr] at hdeg
        exact hdeg.trans h1
    · intro w hw hwr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hvr : v ≠ T₂.root := by rintro rfl; exact hwr e.map_root
      have hdeg := hiso23.deg_eq (by rw [restrictRooted_verts]; exact hv)
      exact hdeg.symm ▸ M.hK₂.inner_deg v hv hvr
    · intro w hw hleaf
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have hv_leaf := (hiso23.map_isLeaf_iff (by rw [restrictRooted_verts]; exact hv)).mp hleaf
      exact (e.toTreeIso.map_isLeaf_iff (M.hK₂.subset hv)).mpr (M.hK₂.leaf_preserving v hv hv_leaf)
  have hact_eq : ∀ x ∈ T₂.verts, T₃.activeBranchCount K₃ (e.toFun x) =
    T₂.activeBranchCount M.K₂ x := by
    intro x hx
    rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
    symm
    refine Finset.card_bij (fun ch _ ↦ e.toFun ch) (fun ch hch ↦ ?_)
      (fun _ ha _ hb h ↦ e.toTreeIso.injOn
        (T₂.children_subset x (T₂.activeChildren_subset M.K₂ x ha))
        (T₂.children_subset x (T₂.activeChildren_subset M.K₂ x hb)) h)
      (fun d hd ↦ ?_)
    · obtain ⟨hch_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch
      have hcm := RootedTree.mem_children.mp hch_m
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
      refine RootedTree.mem_activeChildren.mpr ⟨RootedTree.mem_children.mpr
        ⟨e.map_mem ch hcm.1, fun hr ↦ hcm.2.1 (e.toTreeIso.injOn hcm.1 T₂.root_mem
          (hr.trans e.map_root.symm)), by rw [← e.map_parent ch hcm.1, hcm.2.2]⟩,
        e.toFun y, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
          ((he_anc ch hcm.1 y (M.hK₂.subset hy.2)).mpr hy.1), Finset.mem_image_of_mem _ hy.2⟩⟩
    · obtain ⟨hd_m, z, hz⟩ := RootedTree.mem_activeChildren.mp hd
      have hdm := RootedTree.mem_children.mp hd_m
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hz
      obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hz.2
      refine ⟨e.invFun d, RootedTree.mem_activeChildren.mpr ⟨RootedTree.mem_children.mpr
        ⟨e.inv_mem d hdm.1, fun hr ↦ hdm.2.1 (by
          have := congrArg e.toFun hr; rwa [e.right_inv d hdm.1, e.map_root] at this),
          by
            have h1 := e.toTreeIso.symm.map_parent d hdm.1
            rw [hdm.2.2] at h1
            simpa [TreeIso.symm_toFun, e.left_inv x hx] using h1.symm⟩,
        y, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
          ((he_anc (e.invFun d) (e.inv_mem d hdm.1) y (M.hK₂.subset hyK)).mp
            (by rw [e.right_inv d hdm.1]; exact hz.1)), hyK⟩⟩,
        e.right_inv d hdm.1⟩
  have hind_eq : ∀ v ∈ M.K₂.erase T₂.root,
      T₃.inducedWeight K₃ (e.toFun v) = T₂.inducedWeight M.K₂ v := by
    intro v hv
    have hvK : v ∈ M.K₂ := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ T₂.root := (Finset.mem_erase.mp hv).1
    rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
    symm
    refine Finset.sum_bij (fun w _ ↦ e.toFun w) (fun w hw ↦ ?_)
      (fun _ ha _ hb h ↦ e.toTreeIso.injOn (RootedTree.mem_canonicalPathSet.mp ha).1
        (RootedTree.mem_canonicalPathSet.mp hb).1 h)
      (fun z hz ↦ ?_) (fun w hw ↦ by
        have hwm := RootedTree.mem_canonicalPathSet.mp hw
        exact (e.map_weight w hwm.1 hwm.2.1).symm)
    · rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwv, hcan⟩
      refine RootedTree.mem_canonicalPathSet.mpr ⟨e.map_mem w hwV,
        fun hr ↦ hwr (e.toTreeIso.injOn hwV T₂.root_mem (hr.trans e.map_root.symm)),
        (he_anc w hwV v (M.hK₂.subset hvK)).mpr hwv, fun z hzV hwz hzv ↦ ?_⟩
      have hxV : e.invFun z ∈ T₂.verts := e.inv_mem z hzV
      have hwx : T₂.IsAncestor w (e.invFun z) :=
        (he_anc w hwV _ hxV).mp (by rwa [e.right_inv z hzV])
      have hxv : T₂.IsStrictAncestor (e.invFun z) v :=
        ⟨(he_anc _ hxV v (M.hK₂.subset hvK)).mp (by rw [e.right_inv z hzV]; exact hzv.1),
          fun h ↦ hzv.2 (by rw [← h, e.right_inv z hzV])⟩
      have hxpr := hcan _ hxV hwx hxv
      refine ⟨hzV, fun hzK ↦ ?_, by rw [← e.right_inv z hzV, hact_eq _ hxV]; exact hxpr.2.2⟩
      obtain ⟨y, hyK, hyz⟩ := Finset.mem_image.mp hzK
      have hy_eq : y = e.invFun z := by
        have := congrArg e.invFun hyz; rwa [e.left_inv y (M.hK₂.subset hyK)] at this
      exact hxpr.2.1 (hy_eq ▸ hyK)
    · rcases RootedTree.mem_canonicalPathSet.mp hz with ⟨hzV, hzr, hzv, hcan⟩
      have hwV : e.invFun z ∈ T₂.verts := e.inv_mem z hzV
      refine ⟨e.invFun z, RootedTree.mem_canonicalPathSet.mpr ⟨hwV,
        fun hr ↦ hzr (by have := congrArg e.toFun hr; rwa [e.right_inv z hzV, e.map_root] at this),
        (he_anc _ hwV v (M.hK₂.subset hvK)).mp (by rwa [e.right_inv z hzV]),
        fun x hxV hwx hxv ↦ ?_⟩, e.right_inv z hzV⟩
      have hzx : T₃.IsAncestor z (e.toFun x) := by
        rw [← e.right_inv z hzV]; exact (he_anc _ hwV x hxV).mpr hwx
      have hxv3 : T₃.IsStrictAncestor (e.toFun x) (e.toFun v) :=
        ⟨(he_anc x hxV v (M.hK₂.subset hvK)).mpr hxv.1,
          fun h ↦ hxv.2 (e.toTreeIso.injOn hxV (M.hK₂.subset hvK) h)⟩
      have hxpr := hcan _ (e.map_mem x hxV) hzx hxv3
      exact ⟨hxV, fun hxK ↦ hxpr.2.1 (Finset.mem_image_of_mem _ hxK),
        by rw [← hact_eq x hxV]; exact hxpr.2.2⟩
  let hiso23' : TreeIso (T₂.restrict M.K₂ M.hK₂).toRootedTree
      (T₃.restrict K₃ hK₃).toRootedTree :=
    TreeIso.of_isAncestor_iff e.toFun e.invFun
      (fun v hv ↦ by rw [restrict_verts] at hv ⊢; exact Finset.mem_image_of_mem e.toFun hv)
      (fun w hw ↦ by
        rw [restrict_verts] at hw ⊢
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        rw [e.left_inv v (M.hK₂.subset hv)]; exact hv)
      (fun v hv ↦ e.left_inv v (M.hK₂.subset (by rw [restrict_verts] at hv; exact hv)))
      (fun w hw ↦ e.right_inv w (hsub₃ (by rw [restrict_verts] at hw; exact hw)))
      (by simp [e.map_root])
      (fun u hu v hv ↦ by
        rw [restrict_verts] at hu hv
        rw [restrict_toRootedTree, restrict_toRootedTree,
          T₃.restrictRooted_isAncestor_iff hsub₃ hr₃ (Finset.mem_image_of_mem _ hu)
            (Finset.mem_image_of_mem _ hv),
          T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem hu hv]
        exact he_anc u (M.hK₂.subset hu) v (M.hK₂.subset hv))
  let M' : DeformationMapping T₁ T₃ :=
    { K₁ := M.K₁
      K₂ := K₃
      hK₁ := M.hK₁
      hK₂ := hK₃
      iso := M.iso.trans hiso23' }
  refine ⟨M', ?_⟩
  rw [M'.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight, ← e.totalPersistence_eq]
  have hsw : M'.savedWeight = M.savedWeight := by
    rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ T₁.root := (Finset.mem_erase.mp hv).1
    have hfv_mem : M.iso.toFun v ∈ M.K₂.erase T₂.root := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hvr (M.iso.injOn (by rw [restrict_verts]; exact hvK)
          (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
      · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
    have hf' : M'.iso.toFun v = e.toFun (M.iso.toFun v) := rfl
    rw [hf', hind_eq _ hfv_mem]
  rw [hsw, add_zero]

/-- Step case 2: relabeling a single edge of `T₂` changes mapping cost by at most `|w - ℓ|`. -/
theorem exists_deformationMapping_relabel {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : c ∈ T₂.verts) (hcr : c ≠ T₂.root)
    (w : ℝ) (hw : 0 < w) :
    ∃ M' : DeformationMapping T₁ (T₂.relabel c w hw),
      M'.cost ≤ M.cost + |T₂.weight c - w| := by
  set T₃ := T₂.relabel c w hw
  have hT₃_tree : T₃.toRootedTree = T₂.toRootedTree := T₂.relabel_toRootedTree c w hw
  have hK₃ : T₃.ValidSubset M.K₂ := by
    rcases M.hK₂ with ⟨hs, hr, hrd, hid, hlp⟩
    exact ⟨by rwa [T₂.relabel_verts], by rwa [T₂.relabel_root],
      by simpa [hT₃_tree] using hrd, by simpa [hT₃_tree] using hid, by simpa [hT₃_tree] using hlp⟩
  let hiso23 : TreeIso (T₂.restrict M.K₂ M.hK₂).toRootedTree
      (T₃.restrict M.K₂ hK₃).toRootedTree :=
    TreeIso.of_isAncestor_iff id id
      (fun _ h ↦ by simpa [restrict_verts] using h)
      (fun _ h ↦ by simpa [restrict_verts] using h)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [T₃])
      (fun u hu v hv ↦ by
        rw [restrict_verts] at hu hv
        simp only [id_eq]
        rw [restrict_toRootedTree, restrict_toRootedTree,
          T₃.restrictRooted_isAncestor_iff hK₃.subset hK₃.root_mem hu hv,
          T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem hu hv, hT₃_tree])
  let M' : DeformationMapping T₁ T₃ :=
    { K₁ := M.K₁
      K₂ := M.K₂
      hK₁ := M.hK₁
      hK₂ := hK₃
      iso := M.iso.trans hiso23 }
  refine ⟨M', ?_⟩
  rw [M'.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight]
  have htp : T₃.totalPersistence + T₂.weight c = T₂.totalPersistence + w :=
    T₂.relabel_totalPersistence hc hcr w hw
  have hcan_eq : ∀ v, T₃.canonicalPathSet M.K₂ v = T₂.canonicalPathSet M.K₂ v := fun v ↦ by
    rw [hT₃_tree]
  have hind_case : ∀ v ∈ M.K₂.erase T₂.root,
      T₃.inducedWeight M.K₂ v = T₂.inducedWeight M.K₂ v +
        (if c ∈ T₂.canonicalPathSet M.K₂ v then w - T₂.weight c else 0) := by
    intro v hv
    rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
    rw [hcan_eq v]
    by_cases hcv : c ∈ T₂.canonicalPathSet M.K₂ v
    · simp only [hcv, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hcv, ← Finset.add_sum_erase _ _ hcv]
      have hwc : T₃.weight c = w := by simp [T₃, relabel_weight]
      have hother : ∑ x ∈ (T₂.canonicalPathSet M.K₂ v).erase c, T₃.weight x =
          ∑ x ∈ (T₂.canonicalPathSet M.K₂ v).erase c, T₂.weight x :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [T₃, relabel_weight, (Finset.mem_erase.mp hx).1]
      rw [hwc, hother]; ring
    · simp only [hcv, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxc : x ≠ c := fun h ↦ hcv (h ▸ hx)
      simp [T₃, relabel_weight, hxc]
  have hfv_mem : ∀ v ∈ M.K₁.erase T₁.root, M.iso.toFun v ∈ M.K₂.erase T₂.root := fun v hv ↦ by
    rw [Finset.mem_erase] at hv ⊢
    refine ⟨?_, ?_⟩
    · intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [← hmr] at hr
      exact hv.1 (M.iso.injOn (by rw [restrict_verts]; exact hv.2)
        (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
    · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2)
  by_cases hex : ∃ v₀ ∈ M.K₁.erase T₁.root, c ∈ T₂.canonicalPathSet M.K₂ (M.iso.toFun v₀)
  · obtain ⟨v₀, hv₀, hcv₀⟩ := hex
    have huniq : ∀ v ∈ M.K₁.erase T₁.root, v ≠ v₀ →
        c ∉ T₂.canonicalPathSet M.K₂ (M.iso.toFun v) := by
      intro v hv hne hcv
      have hne₂ : M.iso.toFun v ≠ M.iso.toFun v₀ := fun h ↦
        hne (M.iso.injOn (by rw [restrict_verts]; exact (Finset.mem_erase.mp hv).2)
          (by rw [restrict_verts]; exact (Finset.mem_erase.mp hv₀).2) h)
      exact Finset.disjoint_left.mp
        (T₂.canonicalPathSet_disjoint (Finset.mem_erase.mp (hfv_mem v hv)).2
          (Finset.mem_erase.mp (hfv_mem v₀ hv₀)).2 hne₂)
        hcv hcv₀
    have hsw_diff : M.savedWeight - M'.savedWeight =
        min (T₁.inducedWeight M.K₁ v₀) (T₂.inducedWeight M.K₂ (M.iso.toFun v₀)) -
        min (T₁.inducedWeight M.K₁ v₀) (T₃.inducedWeight M.K₂ (M.iso.toFun v₀)) := by
      rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
      rw [← Finset.add_sum_erase _ _ hv₀, ← Finset.add_sum_erase _ _ hv₀]
      have hrest : ∑ v ∈ (M.K₁.erase T₁.root).erase v₀,
          min (T₁.inducedWeight M.K₁ v) (T₃.inducedWeight M.K₂ (M'.iso.toFun v)) =
          ∑ v ∈ (M.K₁.erase T₁.root).erase v₀,
          min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvm := Finset.mem_erase.mp hv
        have hfv : M'.iso.toFun v = M.iso.toFun v := rfl
        rw [hfv, hind_case _ (hfv_mem v hvm.2)]
        simp [huniq v hvm.2 hvm.1]
      have hfv₀ : M'.iso.toFun v₀ = M.iso.toFun v₀ := rfl
      rw [hfv₀, hrest]; ring
    have hwv₀ : T₃.inducedWeight M.K₂ (M.iso.toFun v₀) =
        T₂.inducedWeight M.K₂ (M.iso.toFun v₀) + (w - T₂.weight c) := by
      rw [hind_case _ (hfv_mem v₀ hv₀)]; simp [hcv₀]
    rw [hwv₀] at hsw_diff
    rcases le_total w (T₂.weight c) with hle | hle
    · have hbd : M.savedWeight - M'.savedWeight ≤ T₂.weight c - w := by
        rw [hsw_diff]
        exact min_sub_min_le_of_sub_le (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith : 0 ≤ T₂.weight c - w)]
      linarith
    · have hbd : M.savedWeight - M'.savedWeight ≤ 0 := by
        rw [hsw_diff]
        have := min_le_min_left (T₁.inducedWeight M.K₁ v₀) (by linarith :
          T₂.inducedWeight M.K₂ (M.iso.toFun v₀) ≤
            T₂.inducedWeight M.K₂ (M.iso.toFun v₀) + (w - T₂.weight c))
        linarith
      rw [abs_of_nonpos (by linarith : T₂.weight c - w ≤ 0)]
      linarith
  · push Not at hex
    have hsw : M'.savedWeight = M.savedWeight := by
      rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hfv : M'.iso.toFun v = M.iso.toFun v := rfl
      rw [hfv, hind_case _ (hfv_mem v hv)]
      simp only [hex v hv, ↓reduceIte, add_zero]
      rfl
    rw [hsw]
    have habs : w - T₂.weight c ≤ |T₂.weight c - w| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith

/-- Step case 3: insertion step (`T₂ = T₃.contract c hc`). -/
theorem exists_deformationMapping_insert {T₁ T₂ T₃ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : T₃.CanContract c)
    (h : T₂ = T₃.contract c hc) :
    ∃ M' : DeformationMapping T₁ T₃, M'.cost ≤ M.cost + T₃.weight c := by
  subst h
  have hKsub : M.K₂ ⊆ (T₃.contract c hc).verts := M.hK₂.subset
  have hK₃ : T₃.ValidSubset M.K₂ := (T₃.contract_validSubset_iff c hc hKsub).mp M.hK₂
  let M' : DeformationMapping T₁ T₃ :=
    { K₁ := M.K₁
      K₂ := M.K₂
      hK₁ := M.hK₁
      hK₂ := hK₃
      iso := M.iso.trans (T₃.contract_restrictTreeIso c hc hKsub M.hK₂ hK₃) }
  refine ⟨M', ?_⟩
  rw [M'.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight]
  have htp := T₃.contract_totalPersistence c hc
  have hcases := T₃.contract_inducedWeight_cases c hc hKsub
  have hle_ind : ∀ v ∈ M.K₂.erase T₃.root,
      (T₃.contract c hc).inducedWeight M.K₂ v ≤ T₃.inducedWeight M.K₂ v := by
    intro v hv
    rcases hcases with ⟨hall, _⟩ | ⟨v₀, _, _, hv₀_eq, hother, _⟩
    · rw [hall v hv]
    · by_cases hvv₀ : v = v₀
      · subst hvv₀
        have hwpos : 0 < T₃.weight c := T₃.weight_pos c hc.1 hc.2.1
        linarith
      · rw [hother v hv hvv₀]
  have hsw : M.savedWeight ≤ M'.savedWeight := by
    rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hfv : M'.iso.toFun v = M.iso.toFun v := by
      change (T₃.contract_restrictTreeIso c hc hKsub M.hK₂ hK₃).toFun (M.iso.toFun v) = _
      rw [T₃.contract_restrictTreeIso_toFun]
    rw [hfv]
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ T₁.root := (Finset.mem_erase.mp hv).1
    have hmv : M.iso.toFun v ∈ M.K₂.erase T₃.root := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hr
        have hmr : M.iso.toFun T₁.root = T₃.root := by
          simpa [restrict_root, T₃.contract_root c hc] using M.iso.map_root
        rw [← hmr] at hr
        exact hvr (M.iso.injOn (by rw [restrict_verts]; exact hvK)
          (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
      · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
    exact min_le_min_left _ (hle_ind _ hmv)
  linarith

/-- Subcase 3a: contracting `c` when `M.K₂ ⊆ (T₂.contract c hc).verts` gives exact cost
`M.cost - T₂.weight c` if `c ∉ T₂.coveredEdges M.K₂`, and `≤ M.cost + T₂.weight c` in general. -/
theorem exists_deformationMapping_contract_subset {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : T₂.CanContract c)
    (hKsub : M.K₂ ⊆ (T₂.contract c hc).verts) :
    ∃ M' : DeformationMapping T₁ (T₂.contract c hc),
      M'.cost ≤ M.cost + T₂.weight c ∧
      (c ∉ T₂.coveredEdges M.K₂ → M'.cost = M.cost - T₂.weight c) := by
  have hK₃ : (T₂.contract c hc).ValidSubset M.K₂ :=
    (T₂.contract_validSubset_iff c hc hKsub).mpr M.hK₂
  let M' : DeformationMapping T₁ (T₂.contract c hc) :=
    { K₁ := M.K₁
      K₂ := M.K₂
      hK₁ := M.hK₁
      hK₂ := hK₃
      iso := M.iso.trans (T₂.contract_restrictTreeIso c hc hKsub hK₃ M.hK₂).symm }
  refine ⟨M', ?_⟩
  have hfv_eq : ∀ v, M'.iso.toFun v = M.iso.toFun v := fun v ↦ by
    change (T₂.contract_restrictTreeIso c hc hKsub hK₃ M.hK₂).invFun (M.iso.toFun v) = _
    rw [T₂.contract_restrictTreeIso_invFun]; rfl
  have hfv_mem : ∀ v ∈ M.K₁.erase T₁.root, M.iso.toFun v ∈ M.K₂.erase T₂.root := fun v hv ↦ by
    rw [Finset.mem_erase] at hv ⊢
    refine ⟨?_, ?_⟩
    · intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [← hmr] at hr
      exact hv.1 (M.iso.injOn (by rw [restrict_verts]; exact hv.2)
        (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
    · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2)
  rw [M'.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight]
  have htp := T₂.contract_totalPersistence c hc
  have hwpos : 0 < T₂.weight c := T₂.weight_pos c hc.1 hc.2.1
  rcases T₂.contract_inducedWeight_cases c hc hKsub with
    ⟨hall, _⟩ | ⟨v₀, hv₀, hcv₀, hv₀_eq, hother, _⟩
  · have hsw : M'.savedWeight = M.savedWeight := by
      rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
      refine Finset.sum_congr rfl fun v hv ↦ by rw [hfv_eq v, hall _ (hfv_mem v hv)]
    rw [hsw]
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · have hcov : c ∈ T₂.coveredEdges M.K₂ := RootedTree.mem_coveredEdges.mpr ⟨v₀, hv₀, hcv₀⟩
    refine ⟨?_, fun hncov ↦ absurd hcov hncov⟩
    let u₀ := M.iso.invFun v₀
    have hv₀K : v₀ ∈ M.K₂ := (Finset.mem_erase.mp hv₀).2
    have hu₀ : u₀ ∈ M.K₁.erase T₁.root := by
      refine Finset.mem_erase.mpr ⟨?_,
        by simpa [restrict_verts] using M.iso.inv_mem v₀ (by rw [restrict_verts]; exact hv₀K)⟩
      intro hr
      have := congrArg M.iso.toFun hr
      rw [M.iso.right_inv v₀ (by rw [restrict_verts]; exact hv₀K)] at this
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hmr] at this
      exact (Finset.mem_erase.mp hv₀).1 this
    have hsw_diff : M.savedWeight - M'.savedWeight ≤ T₂.weight c := by
      rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
      rw [← Finset.add_sum_erase _ _ hu₀, ← Finset.add_sum_erase _ _ hu₀]
      have hrest : ∑ v ∈ (M.K₁.erase T₁.root).erase u₀,
          min (T₁.inducedWeight M.K₁ v) ((T₂.contract c hc).inducedWeight M.K₂ (M'.iso.toFun v)) =
          ∑ v ∈ (M.K₁.erase T₁.root).erase u₀,
          min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvm := Finset.mem_erase.mp hv
        have hne₂ : M.iso.toFun v ≠ v₀ := fun h ↦ by
          have := congrArg M.iso.invFun h
          have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvm.2).2
          rw [M.iso.left_inv v (by rw [restrict_verts]; exact hvK)] at this
          exact hvm.1 this
        rw [hfv_eq v, hother _ (hfv_mem v hvm.2) hne₂]
      rw [hrest, hfv_eq u₀, M.iso.right_inv v₀ (by rw [restrict_verts]; exact hv₀K)]
      have hbd := min_sub_min_le_of_sub_le (a := T₁.inducedWeight M.K₁ u₀) (le_of_lt hwpos)
        (by linarith :
          T₂.inducedWeight M.K₂ v₀ - T₂.weight c ≤ (T₂.contract c hc).inducedWeight M.K₂ v₀)
      linarith
    linarith


/-- Case A (Subcase 3d): if `c ∉ M.K₂`, `p = T₂.parent c ∈ M.K₂`, and `T₂.IsPrunedByContract c`,
we can replace `p` by the unique other child `u ≠ c` of `p` on `T₂`, obtaining a mapping `M₀`
with `M₀.K₂ ⊆ (T₂.contract c hc).verts`, `c ∉ T₂.coveredEdges M₀.K₂`, and `M₀.cost ≤ M.cost`. -/
theorem exists_deformationMapping_avoid_prunedParent {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : T₂.CanContract c)
    (hcK : c ∉ M.K₂) (hpr : T₂.IsPrunedByContract c) (hpK : T₂.parent c ∈ M.K₂) :
    ∃ M₀ : DeformationMapping T₁ T₂,
      M₀.K₂ ⊆ (T₂.contract c hc).verts ∧ c ∉ T₂.coveredEdges M₀.K₂ ∧ M₀.cost ≤ M.cost := by
  set p := T₂.parent c
  have hpV : p ∈ T₂.verts := T₂.parent_mem c hc.1
  have hpr_ne : p ≠ T₂.root := hpr.2.1
  have hch_card : (T₂.children p).card = 2 := by
    rw [← RootedTree.deg_eq_card_children]; exact hpr.2.2
  have hc_ch : c ∈ T₂.children p := RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩
  have her : ((T₂.children p).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc_ch, hch_card]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her
  have hu_er : u ∈ (T₂.children p).erase c := by rw [hu_eq]; exact Finset.mem_singleton_self u
  have huc : u ≠ c := (Finset.mem_erase.mp hu_er).1
  have hu_ch : u ∈ T₂.children p := (Finset.mem_erase.mp hu_er).2
  have hum := RootedTree.mem_children.mp hu_ch
  have hup : u ≠ p := fun h ↦ T₂.parent_ne_self hum.1 hum.2.1 (hum.2.2.trans h.symm)
  have hp_nleaf : ¬ T₂.IsLeaf p := fun hl ↦ by
    have h0 : (T₂.children p).card = 0 := by rw [← RootedTree.deg_eq_card_children]; exact hl.2.2
    omega
  have hp_degK : 2 ≤ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg p := by
    have hne1 := M.hK₂.inner_deg p hpK hpr_ne
    have hne0 : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg p ≠ 0 :=
      fun h0 ↦ hp_nleaf (M.hK₂.leaf_preserving p hpK ⟨by rw [restrictRooted_verts]; exact hpK,
        by rw [restrictRooted_root]; exact hpr_ne, h0⟩)
    omega
  have hdesc_u : ∀ x ∈ M.K₂.erase p, T₂.IsAncestor p x → T₂.IsAncestor u x := by
    intro x hx hpx
    have hxm := Finset.mem_erase.mp hx
    obtain ⟨ch, hch, hchx, _⟩ := T₂.exists_unique_child_isAncestor ⟨hpx, hxm.1.symm⟩
    have hch_ne_c : ch ≠ c := fun heq ↦
      not_isStrictAncestor_of_isLeaf hpr.1 ⟨heq ▸ hchx, fun h ↦ hcK (h ▸ hxm.2)⟩
    have hcher : ch ∈ (T₂.children p).erase c := Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
    rw [hu_eq, Finset.mem_singleton] at hcher
    rwa [← hcher]
  have hu_not_K : u ∉ M.K₂ := by
    intro huK
    have hch_sub : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children p ⊆ {u} := by
      intro x hx
      have hxm := RootedTree.mem_children.mp hx
      rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hxm
      have hpx : T₂.IsStrictAncestor p x := by
        have := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hxm.1) hxm.2.1).2.1
        rwa [hxm.2.2] at this
      have hux : T₂.IsAncestor u x := hdesc_u x (Finset.mem_erase.mpr ⟨hpx.2.symm, hxm.1⟩) hpx.1
      rw [Finset.mem_singleton]
      by_contra hxu
      have hle := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hxm.1) hxm.2.1).2.2
        u huK ⟨hux, Ne.symm hxu⟩
      rw [hxm.2.2] at hle
      have hpu : T₂.IsStrictAncestor p u :=
        ⟨by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1, hup.symm⟩
      exact hpu.2 (hpu.1.antisymm hle)
    have hle1 : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg p ≤ 1 := by
      rw [RootedTree.deg_eq_card_children]
      exact (Finset.card_le_card hch_sub).trans (by simp)
    omega
  obtain ⟨x₁, hx₁_ch, x₂, hx₂_ch, hx12⟩ := Finset.one_lt_card.mp
    (by rw [← RootedTree.deg_eq_card_children]; omega :
      1 < ((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children p).card)
  have hx₁m := RootedTree.mem_children.mp hx₁_ch
  have hx₂m := RootedTree.mem_children.mp hx₂_ch
  rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hx₁m hx₂m
  have hpx₁ : T₂.IsStrictAncestor p x₁ := by
    have := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hx₁m.1) hx₁m.2.1).2.1
    rwa [hx₁m.2.2] at this
  have hpx₂ : T₂.IsStrictAncestor p x₂ := by
    have := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hx₂m.1) hx₂m.2.1).2.1
    rwa [hx₂m.2.2] at this
  have hux₁ : T₂.IsStrictAncestor u x₁ :=
    ⟨hdesc_u x₁ (Finset.mem_erase.mpr ⟨hpx₁.2.symm, hx₁m.1⟩) hpx₁.1, fun h ↦ hu_not_K (h ▸ hx₁m.1)⟩
  have hux₂ : T₂.IsStrictAncestor u x₂ :=
    ⟨hdesc_u x₂ (Finset.mem_erase.mpr ⟨hpx₂.2.symm, hx₂m.1⟩) hpx₂.1, fun h ↦ hu_not_K (h ▸ hx₂m.1)⟩
  have hanc_l : ∀ x ∈ M.K₂.erase p, T₂.IsAncestor x u ↔ T₂.IsAncestor x p := by
    intro x hx
    have hxm := Finset.mem_erase.mp hx
    constructor
    · intro hxu
      have hne_xu : x ≠ u := fun h ↦ hu_not_K (h ▸ hxm.2)
      have h1 := (T₂.isStrictAncestor_iff_parent.mp ⟨hxu, hne_xu⟩).2.2
      rwa [hum.2.2] at h1
    · intro hxp
      exact hxp.trans (by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1)
  have hanc_r : ∀ x ∈ M.K₂.erase p, T₂.IsAncestor u x ↔ T₂.IsAncestor p x := by
    intro x hx
    constructor
    · intro hux
      exact (by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1 : T₂.IsAncestor p u).trans hux
    · exact hdesc_u x hx
  set K₂' : Finset V := insert u (M.K₂.erase p)
  have hK₂' : T₂.ValidSubset K₂' :=
    T₂.validSubset_replace_vertex M.hK₂ hpK hpr_ne hum.1 hu_not_K hanc_l hanc_r
      (fun hl ↦ absurd hl hp_nleaf)
  let hiso := T₂.replaceVertexTreeIso M.hK₂ hpK hpr_ne hum.1 hu_not_K hanc_l hanc_r hK₂'
  let M₀ : DeformationMapping T₁ T₂ :=
    { K₁ := M.K₁
      K₂ := K₂'
      hK₁ := M.hK₁
      hK₂ := hK₂'
      iso := M.iso.trans hiso }
  have hdesc_iff : ∀ z ∈ T₂.verts,
      (T₂.descendants z ∩ K₂').Nonempty ↔ (T₂.descendants z ∩ M.K₂).Nonempty := by
    intro z _
    constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
      rcases Finset.mem_insert.mp hx.2 with rfl | hx_er
      · exact ⟨x₁, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr (hx.1.trans hux₁.1),
        hx₁m.1⟩⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
        (Finset.mem_erase.mp hx_er).2⟩⟩
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
      by_cases hxp : x = p
      · subst hxp
        exact ⟨u, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
          (hx.1.trans (by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1)),
          Finset.mem_insert_self u _⟩⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxp, hx.2⟩)⟩⟩
  have hact_eq : ∀ x ∈ T₂.verts, T₂.activeBranchCount K₂' x = T₂.activeBranchCount M.K₂ x := by
    intro x _
    rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
    congr 1
    ext ch
    simp only [RootedTree.mem_activeChildren]
    refine and_congr_right fun hch ↦ hdesc_iff ch (RootedTree.mem_children.mp hch).1
  have hp_act1 : T₂.activeBranchCount K₂' p = 1 := by
    rw [RootedTree.activeBranchCount_eq_card]
    have hact_p : T₂.activeChildren K₂' p = {u} := by
      ext ch
      rw [RootedTree.mem_activeChildren, Finset.mem_singleton]
      constructor
      · rintro ⟨hch, y, hy⟩
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
        have hch_ne_c : ch ≠ c := by
          intro hchc
          rw [hchc] at hy
          have hyc : y = c := by
            by_contra hne
            exact not_isStrictAncestor_of_isLeaf hpr.1 ⟨hy.1, Ne.symm hne⟩
          rw [hyc] at hy
          rcases Finset.mem_insert.mp hy.2 with h | h
          · exact huc h.symm
          · exact hcK (Finset.mem_erase.mp h).2
        have hcher : ch ∈ (T₂.children p).erase c := Finset.mem_erase.mpr ⟨hch_ne_c, hch⟩
        rwa [hu_eq, Finset.mem_singleton] at hcher
      · intro hchu
        rw [hchu]
        exact ⟨hu_ch, u, Finset.mem_inter.mpr
          ⟨RootedTree.mem_descendants.mpr (T₂.isAncestor_refl hum.1), Finset.mem_insert_self u _⟩⟩
    rw [hact_p, Finset.card_singleton]
  have hp_sub_u : T₂.canonicalPathSet M.K₂ p ⊆ T₂.canonicalPathSet K₂' u := by
    intro w hw
    rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwp, hcan⟩
    have hpu : T₂.IsAncestor p u := by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1
    refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwp.trans hpu, fun x hxV hwx hxu ↦ ?_⟩
    have hxp : T₂.IsAncestor x p := by
      have := (T₂.isStrictAncestor_iff_parent.mp hxu).2.2
      rwa [hum.2.2] at this
    by_cases heq : x = p
    · subst heq
      exact ⟨hpV, fun h ↦ by
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact hup h1.symm
        · exact (Finset.mem_erase.mp h1).1 rfl, hp_act1⟩
    · have hxpr := hcan x hxV hwx ⟨hxp, heq⟩
      refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq x hxV]; exact hxpr.2.2⟩
      rcases Finset.mem_insert.mp hxK' with rfl | hx_er
      · exact hxu.2 rfl
      · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
  have hother_sub : ∀ v ∈ M.K₂.erase T₂.root, v ≠ p →
      T₂.canonicalPathSet M.K₂ v ⊆ T₂.canonicalPathSet K₂' v := by
    intro v hv hvp w hw
    have hvK : v ∈ M.K₂ := (Finset.mem_erase.mp hv).2
    rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwv, hcan⟩
    refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
    have hxpr := hcan x hxV hwx hxv
    refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq x hxV]; exact hxpr.2.2⟩
    rcases Finset.mem_insert.mp hxK' with hxu | hx_er
    · rw [hxu] at hwx hxv
      exact not_isAncestor_of_mem_canonicalPathSet_of_branching hum.1 hu_not_K hx₁m.1 hx₂m.1
        hux₁ hux₂ (fun y hyK huy ↦ children_restrict_incomp M.hK₂.subset M.hK₂.root_mem
          hx₁_ch hx₂_ch hx12 y hyK ⟨(by rw [← hum.2.2]; exact T₂.parent_isAncestor hum.1 :
            T₂.IsAncestor p u).trans huy.1, fun h ↦ by
              have h1 := huy.depth_lt
              have h2 := T₂.depth_eq_succ_parent hum.1 hum.2.1
              rw [hum.2.2] at h2; rw [← h] at h1; omega⟩)
        hvK hw hwx hxv.1
    · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
  have hKsub : K₂' ⊆ (T₂.contract c hc).verts := by
    rw [contract_verts]; simp only [hpr, ↓reduceIte]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_er
    · exact Finset.mem_erase.mpr ⟨hup, Finset.mem_erase.mpr ⟨huc, hum.1⟩⟩
    · have hxm := Finset.mem_erase.mp hx_er
      exact Finset.mem_erase.mpr ⟨hxm.1, Finset.mem_erase.mpr
        ⟨fun h ↦ hcK (h ▸ hxm.2), M.hK₂.subset hxm.2⟩⟩
  have hncov : c ∉ T₂.coveredEdges K₂' := by
    intro hmem
    obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
    have hvK' : v ∈ K₂' := (Finset.mem_erase.mp hv).2
    have hc_not_K' : c ∉ K₂' := fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact huc h1.symm
      · exact hcK (Finset.mem_erase.mp h1).2
    exact not_isStrictAncestor_of_isLeaf hpr.1
      ⟨(RootedTree.mem_canonicalPathSet.mp hcv).2.2.1, fun h ↦ hc_not_K' (h ▸ hvK')⟩
  refine ⟨M₀, hKsub, hncov, ?_⟩
  rw [M₀.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight]
  have hsw : M.savedWeight ≤ M₀.savedWeight := by
    rw [DeformationMapping.savedWeight_eq_sum, DeformationMapping.savedWeight_eq_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ T₁.root := (Finset.mem_erase.mp hv).1
    have hfv_er : M.iso.toFun v ∈ M.K₂.erase T₂.root := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hvr (M.iso.injOn (by rw [restrict_verts]; exact hvK)
          (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
      · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
    have hf0 : M₀.iso.toFun v = if M.iso.toFun v = p then u else M.iso.toFun v :=
      T₂.replaceVertexTreeIso_toFun M.hK₂ hpK hpr_ne hum.1 hu_not_K hanc_l hanc_r hK₂' _
    rw [hf0]
    refine min_le_min_left _ ?_
    by_cases hfp : M.iso.toFun v = p
    · rw [hfp]; simp only [↓reduceIte]
      rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hp_sub_u fun w hw _ ↦
        le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
          (RootedTree.mem_canonicalPathSet.mp hw).2.1)
    · simp only [hfp, ↓reduceIte]
      rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hother_sub _ hfv_er hfp) fun w hw _ ↦
        le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
          (RootedTree.mem_canonicalPathSet.mp hw).2.1)
  linarith

/-- Case B (Subcase 3b): contracting an inner node `c ∈ M.K₂` (`¬ T₂.IsLeaf c`). -/
theorem exists_deformationMapping_contract_inner {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) (c : V) (hc : T₂.CanContract c)
    (hcK : c ∈ M.K₂) (hnleaf : ¬ T₂.IsLeaf c) :
    ∃ M' : DeformationMapping T₁ (T₂.contract c hc), M'.cost ≤ M.cost + T₂.weight c := by
  set p := T₂.parent c
  have hpV : p ∈ T₂.verts := T₂.parent_mem c hc.1
  have hp_ne : p ≠ T₂.root := fun hr ↦ hnleaf (hc.2.2 hr)
  have hnpr_c : ¬ T₂.IsPrunedByContract c := fun h ↦ hnleaf h.1
  have hT₃_verts : (T₂.contract c hc).verts = T₂.verts.erase c := by
    rw [contract_verts]; simp [hnpr_c]
  have hc_degK : 2 ≤ (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg c := by
    have hne1 := M.hK₂.inner_deg c hcK hc.2.1
    have hne0 : (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).deg c ≠ 0 :=
      fun h0 ↦ hnleaf (M.hK₂.leaf_preserving c hcK ⟨by rw [restrictRooted_verts]; exact hcK,
        by rw [restrictRooted_root]; exact hc.2.1, h0⟩)
    omega
  obtain ⟨x₁, hx₁_ch, x₂, hx₂_ch, hx12⟩ := Finset.one_lt_card.mp
    (by rw [← RootedTree.deg_eq_card_children]; omega :
      1 < ((T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).children c).card)
  have hx₁m := RootedTree.mem_children.mp hx₁_ch
  have hx₂m := RootedTree.mem_children.mp hx₂_ch
  rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hx₁m hx₂m
  have hcx₁ : T₂.IsStrictAncestor c x₁ := by
    have := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hx₁m.1) hx₁m.2.1).2.1
    rwa [hx₁m.2.2] at this
  have hcx₂ : T₂.IsStrictAncestor c x₂ := by
    have := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hx₂m.1) hx₂m.2.1).2.1
    rwa [hx₂m.2.2] at this
  have hwpos : 0 < T₂.weight c := T₂.weight_pos c hc.1 hc.2.1
  by_cases hpr_p : T₂.IsPruned M.K₂ p
  · -- Case B1: `p` is pruned in `M.K₂`; replace `c` with `p` on `T₂`, then contract `c`.
    have hp_not_K : p ∉ M.K₂ := hpr_p.2.1
    have hc_act : c ∈ T₂.activeChildren M.K₂ p :=
      RootedTree.mem_activeChildren.mpr ⟨RootedTree.mem_children.mpr ⟨hc.1, hc.2.1, rfl⟩,
        c, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr (T₂.isAncestor_refl hc.1), hcK⟩⟩
    have hact_p_eq : T₂.activeChildren M.K₂ p = {c} := by
      have hcard : (T₂.activeChildren M.K₂ p).card = 1 := by
        rw [← RootedTree.activeBranchCount_eq_card]; exact hpr_p.2.2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hzc : c = z := by rw [hz, Finset.mem_singleton] at hc_act; exact hc_act
      rw [hz, hzc]
    have hanc_l : ∀ x ∈ M.K₂.erase c, T₂.IsAncestor x p ↔ T₂.IsAncestor x c := by
      intro x hx
      have hxm := Finset.mem_erase.mp hx
      constructor
      · intro hxp; exact hxp.trans (T₂.parent_isAncestor hc.1)
      · intro hxc; exact (T₂.isStrictAncestor_iff_parent.mp ⟨hxc, hxm.1⟩).2.2
    have hanc_r : ∀ x ∈ M.K₂.erase c, T₂.IsAncestor p x ↔ T₂.IsAncestor c x := by
      intro x hx
      have hxm := Finset.mem_erase.mp hx
      constructor
      · intro hpx
        have hpx_s : T₂.IsStrictAncestor p x := ⟨hpx, fun h ↦ hp_not_K (h ▸ hxm.2)⟩
        obtain ⟨ch, hch, hchx, _⟩ := T₂.exists_unique_child_isAncestor hpx_s
        have hch_act : ch ∈ T₂.activeChildren M.K₂ p :=
          RootedTree.mem_activeChildren.mpr
            ⟨hch, x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchx, hxm.2⟩⟩
        rw [hact_p_eq, Finset.mem_singleton] at hch_act
        rwa [← hch_act]
      · intro hcx; exact (T₂.parent_isAncestor hc.1).trans hcx
    set K₂' : Finset V := insert p (M.K₂.erase c)
    have hK₂' : T₂.ValidSubset K₂' :=
      T₂.validSubset_replace_vertex M.hK₂ hcK hc.2.1 hpV hp_not_K hanc_l hanc_r
        (fun hl ↦ absurd hl hnleaf)
    let hiso := T₂.replaceVertexTreeIso M.hK₂ hcK hc.2.1 hpV hp_not_K hanc_l hanc_r hK₂'
    let M₀ : DeformationMapping T₁ T₂ :=
      { K₁ := M.K₁
        K₂ := K₂'
        hK₁ := M.hK₁
        hK₂ := hK₂'
        iso := M.iso.trans hiso }
    have hdesc_iff : ∀ z ∈ T₂.verts,
        (T₂.descendants z ∩ K₂').Nonempty ↔ (T₂.descendants z ∩ M.K₂).Nonempty := by
      intro z _
      constructor
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
        rcases Finset.mem_insert.mp hx.2 with rfl | hx_er
        · exact ⟨c, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
            (hx.1.trans (T₂.parent_isAncestor hc.1)), hcK⟩⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
          (Finset.mem_erase.mp hx_er).2⟩⟩
      · rintro ⟨x, hx⟩
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hx
        by_cases hxc : x = c
        · subst hxc
          exact ⟨x₁, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr (hx.1.trans hcx₁.1),
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcx₁.2.symm, hx₁m.1⟩)⟩⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hx.1,
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxc, hx.2⟩)⟩⟩
    have hact_eq : ∀ x ∈ T₂.verts, T₂.activeBranchCount K₂' x = T₂.activeBranchCount M.K₂ x := by
      intro x _
      rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
      congr 1; ext ch; simp only [RootedTree.mem_activeChildren]
      exact and_congr_right fun hch ↦ hdesc_iff ch (RootedTree.mem_children.mp hch).1
    have hpc_sub : (T₂.canonicalPathSet M.K₂ c).erase c ⊆ T₂.canonicalPathSet K₂' p := by
      intro w hw
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      rcases RootedTree.mem_canonicalPathSet.mp (Finset.mem_erase.mp hw).2 with ⟨hwV, hwr, hwc_a,
        hcan⟩
      have hwp : T₂.IsAncestor w p := (T₂.isStrictAncestor_iff_parent.mp ⟨hwc_a, hwc⟩).2.2
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwp, fun x hxV hwx hxp ↦ ?_⟩
      have hxc : T₂.IsStrictAncestor x c :=
        ⟨hxp.1.trans (T₂.parent_isAncestor hc.1), fun h ↦ by
          have h1 := hxp.depth_lt
          have h2 : T₂.depth c = T₂.depth p + 1 := T₂.depth_eq_succ_parent hc.1 hc.2.1
          rw [h] at h1; omega⟩
      have hxpr := hcan x hxV hwx hxc
      refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq x hxV]; exact hxpr.2.2⟩
      rcases Finset.mem_insert.mp hxK' with rfl | hx_er
      · exact hxp.2 rfl
      · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
    have hother_sub : ∀ v ∈ M.K₂.erase T₂.root, v ≠ c →
        T₂.canonicalPathSet M.K₂ v ⊆ T₂.canonicalPathSet K₂' v := by
      intro v hv hvc w hw
      have hvK : v ∈ M.K₂ := (Finset.mem_erase.mp hv).2
      rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwv, hcan⟩
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      have hxpr := hcan x hxV hwx hxv
      refine ⟨hxV, fun hxK' ↦ ?_, by rw [hact_eq x hxV]; exact hxpr.2.2⟩
      rcases Finset.mem_insert.mp hxK' with rfl | hx_er
      · have hcv : T₂.IsAncestor c v := (hanc_r v (Finset.mem_erase.mpr ⟨hvc, hvK⟩)).mp hxv.1
        exact (hcan c hc.1 (hwx.trans (T₂.parent_isAncestor hc.1)) ⟨hcv, hvc.symm⟩).2.1 hcK
      · exact hxpr.2.1 (Finset.mem_erase.mp hx_er).2
    have hcp_le : T₂.inducedWeight M.K₂ c - T₂.weight c ≤ T₂.inducedWeight K₂' p := by
      have hc_in : c ∈ T₂.canonicalPathSet M.K₂ c :=
        RootedTree.mem_canonicalPathSet.mpr
          ⟨hc.1, hc.2.1, T₂.isAncestor_refl hc.1,
            fun x _ h1 h2 ↦ absurd (h1.antisymm h2.1) h2.2.symm⟩
      have h1 : T₂.inducedWeight M.K₂ c - T₂.weight c =
          ∑ w ∈ (T₂.canonicalPathSet M.K₂ c).erase c, T₂.weight w := by
        rw [inducedWeight_eq_sum]
        rw [← Finset.add_sum_erase _ _ hc_in]; ring
      rw [h1]
      rw [inducedWeight_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpc_sub fun w hw _ ↦
        le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
          (RootedTree.mem_canonicalPathSet.mp hw).2.1)
    have hM₀_cost : M₀.cost ≤ M.cost + 2 * T₂.weight c := by
      rw [M₀.cost_eq_totalPersistence_sub_two_savedWeight,
        M.cost_eq_totalPersistence_sub_two_savedWeight]
      let u₀ := M.iso.invFun c
      have hu₀ : u₀ ∈ M.K₁.erase T₁.root := by
        refine Finset.mem_erase.mpr ⟨?_,
          by simpa [restrict_verts] using M.iso.inv_mem c (by rw [restrict_verts]; exact hcK)⟩
        intro hr
        have := congrArg M.iso.toFun hr
        rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [hmr] at this
        exact hc.2.1 this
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
            refine Finset.mem_erase.mpr ⟨?_,
              by simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)⟩
            intro hr
            have hmr : M.iso.toFun T₁.root = T₂.root := by
              simpa [restrict_root] using M.iso.map_root
            rw [← hmr] at hr
            exact (Finset.mem_erase.mp hvm.2).1 (M.iso.injOn (by rw [restrict_verts]; exact hvK)
              (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
          have hf0 : M₀.iso.toFun v = M.iso.toFun v := by
            have h1 := T₂.replaceVertexTreeIso_toFun M.hK₂ hcK hc.2.1 hpV hp_not_K hanc_l hanc_r
              hK₂' (M.iso.toFun v)
            change hiso.toFun (M.iso.toFun v) = M.iso.toFun v
            rw [h1]; simp [hne_c]
          rw [hf0]
          refine min_le_min_left _ ?_
          rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (hother_sub _ hfv_er hne_c) fun w hw _ ↦
            le_of_lt (T₂.weight_pos w (RootedTree.mem_canonicalPathSet.mp hw).1
              (RootedTree.mem_canonicalPathSet.mp hw).2.1)
        have hf0_u₀ : M₀.iso.toFun u₀ = p := by
          have h1 := T₂.replaceVertexTreeIso_toFun M.hK₂ hcK hc.2.1 hpV hp_not_K hanc_l hanc_r
            hK₂' (M.iso.toFun u₀)
          change hiso.toFun (M.iso.toFun u₀) = p
          rw [h1, M.iso.right_inv c (by rw [restrict_verts]; exact hcK)]; simp
        rw [hf0_u₀, M.iso.right_inv c (by rw [restrict_verts]; exact hcK)]
        have hbd := min_sub_min_le_of_sub_le (a := T₁.inducedWeight M.K₁ u₀) (le_of_lt hwpos) hcp_le
        linarith
      linarith
    have hc_not_K₂' : c ∉ K₂' := fun h ↦ by
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact T₂.parent_ne_self hc.1 hc.2.1 h1.symm
      · exact (Finset.mem_erase.mp h1).1 rfl
    have hKsub : K₂' ⊆ (T₂.contract c hc).verts := by
      rw [hT₃_verts]
      intro x hx; exact Finset.mem_erase.mpr ⟨fun h ↦ hc_not_K₂' (h ▸ hx), hK₂'.subset hx⟩
    have hncov : c ∉ T₂.coveredEdges K₂' := by
      intro hmem
      obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
      have hvK' : v ∈ K₂' := (Finset.mem_erase.mp hv).2
      have hcv_a : T₂.IsAncestor c v := (RootedTree.mem_canonicalPathSet.mp hcv).2.2.1
      have hx₁K' : x₁ ∈ K₂' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcx₁.2.symm, hx₁m.1⟩)
      have hx₂K' : x₂ ∈ K₂' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcx₂.2.symm, hx₂m.1⟩)
      exact not_isAncestor_of_mem_canonicalPathSet_of_branching hc.1 hc_not_K₂' hx₁K' hx₂K'
        hcx₁ hcx₂ (fun y hyK' hcy ↦ by
          have hyK : y ∈ M.K₂ := by
            rcases Finset.mem_insert.mp hyK' with rfl | hy_er
            · exfalso
              have h1 := hcy.depth_lt
              have h2 : T₂.depth c = T₂.depth p + 1 := T₂.depth_eq_succ_parent hc.1 hc.2.1
              omega
            · exact (Finset.mem_erase.mp hy_er).2
          exact children_restrict_incomp M.hK₂.subset M.hK₂.root_mem hx₁_ch hx₂_ch hx12 y hyK hcy)
        hvK' hcv (T₂.isAncestor_refl hc.1) hcv_a
    obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub
    exact ⟨M', by rw [hM'_eq hncov]; linarith⟩
  · -- Case B2: `¬ T₂.IsPruned M.K₂ p`; drop `c` from `M.K₂` and `c₁ = π⁻¹(c)` from `M.K₁`.
    have hind_c : T₂.inducedWeight M.K₂ c = T₂.weight c :=
      T₂.inducedWeight_eq_weight_of_not_isPruned_parent hc.1 hc.2.1 hpr_p
    have hpar_ne : T₂.parentIn M.K₂ c ≠ T₂.root :=
      parentIn_ne_root_of_not_isPruned_parent M.hK₂ hcK hc.2.1 hp_ne hpr_p
    let c₁ := M.iso.invFun c
    have hc₁K : c₁ ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem c (by rw [restrict_verts]; exact hcK)
    have hc₁r : c₁ ≠ T₁.root := by
      intro hr
      have := congrArg M.iso.toFun hr
      rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at this
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hmr] at this
      exact hc.2.1 this
    have hc₁_degK : 2 ≤ (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).deg c₁ := by
      have hdeg := M.iso.deg_eq (by rw [restrict_verts]; exact hc₁K)
      rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK),
        restrict_toRootedTree, restrict_toRootedTree] at hdeg
      omega
    have hpar₁_ne : T₁.parentIn M.K₁ c₁ ≠ T₁.root := by
      intro hr
      have hmp := M.iso.map_parent c₁ (by rw [restrict_verts]; exact hc₁K)
      rw [M.iso.right_inv c (by rw [restrict_verts]; exact hcK)] at hmp
      have hp1 : (T₁.restrict M.K₁ M.hK₁).parent c₁ = T₁.parentIn M.K₁ c₁ := by
        rw [restrict_toRootedTree, restrictRooted_parent]
      have hp2 : (T₂.restrict M.K₂ M.hK₂).parent c = T₂.parentIn M.K₂ c := by
        rw [restrict_toRootedTree, restrictRooted_parent]
      rw [hp1, hp2, hr] at hmp
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hmr] at hmp
      exact hpar_ne hmp.symm
    -- Dropping an inner node with `deg_K ≥ 2` and `parentIn K ≠ root` preserves `ValidSubset`.
    have hdrop_valid : ∀ (S : EdgeMergeTree V) {K : Finset V}
        (hK : S.ValidSubset K) {a : V} (haK : a ∈ K) (har : a ≠ S.root)
        (hdeg : 2 ≤ (S.restrictRooted K hK.subset hK.root_mem).deg a)
        (hpar : S.parentIn K a ≠ S.root), S.ValidSubset (K.erase a) := by
      intro S K hK a haK har hdeg hpar
      set K' := K.erase a
      have hsub' : K' ⊆ S.verts := (Finset.erase_subset a K).trans hK.subset
      have hr' : S.root ∈ K' := Finset.mem_erase.mpr ⟨har.symm, hK.root_mem⟩
      set q := S.parentIn K a
      have hqK : q ∈ K := (S.parentIn_spec hK.root_mem (hK.subset haK) har).1
      have hqa : q ≠ a := (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.1.2
      have hqK' : q ∈ K' := Finset.mem_erase.mpr ⟨hqa, hqK⟩
      have hpar_eq : ∀ v ∈ K', S.parentIn K' v =
          if S.parentIn K v = a then q else S.parentIn K v := by
        intro v hvK'
        have hvm := Finset.mem_erase.mp hvK'
        by_cases hvr : v = S.root
        · subst hvr; rw [S.parentIn_root, S.parentIn_root]; simp [har.symm]
        · have hsp := S.parentIn_spec hK.root_mem (hK.subset hvm.2) hvr
          have hsp' := S.parentIn_spec hr' (hsub' hvK') hvr
          by_cases hpva : S.parentIn K v = a
          · simp only [hpva, ↓reduceIte]
            have hqa_s : S.IsStrictAncestor q a :=
              (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.1
            have hqv : S.IsStrictAncestor q v :=
              ⟨hqa_s.1.trans (hpva ▸ hsp.2.1.1), fun h ↦ by
                have h1 := hqa_s.depth_lt; have h2 := hsp.2.1.depth_lt
                rw [hpva] at h2; rw [h] at h1; omega⟩
            have h1 := hsp'.2.2 q hqK' hqv
            have h2 : S.IsAncestor (S.parentIn K' v) q := by
              have h_inK : S.parentIn K' v ∈ K := (Finset.mem_erase.mp hsp'.1).2
              have h_ne_a : S.parentIn K' v ≠ a := (Finset.mem_erase.mp hsp'.1).1
              have hle_a : S.IsAncestor (S.parentIn K' v) a := by
                rw [← hpva]; exact hsp.2.2 _ h_inK hsp'.2.1
              exact (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.2 _ h_inK ⟨hle_a, h_ne_a⟩
            exact h2.antisymm h1
          · simp only [hpva, ↓reduceIte]
            have hp_inK' : S.parentIn K v ∈ K' := Finset.mem_erase.mpr ⟨hpva, hsp.1⟩
            have h1 := hsp'.2.2 _ hp_inK' hsp.2.1
            have h2 := hsp.2.2 _ (Finset.mem_erase.mp hsp'.1).2 hsp'.2.1
            exact h2.antisymm h1
      have hch_ne : ∀ v ∈ K', v ≠ q →
          (S.restrictRooted K' hsub' hr').children v =
          (S.restrictRooted K hK.subset hK.root_mem).children v := by
        intro v hvK' hvq
        ext x
        simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
          restrictRooted_parent]
        constructor
        · rintro ⟨hxK', hxr, hpx⟩
          rw [hpar_eq x hxK'] at hpx
          by_cases hpa : S.parentIn K x = a
          · simp only [hpa, ↓reduceIte] at hpx; exact absurd hpx.symm hvq
          · simp only [hpa, ↓reduceIte] at hpx
            exact ⟨(Finset.mem_erase.mp hxK').2, hxr, hpx⟩
        · rintro ⟨hxK, hxr, hpx⟩
          have hxa : x ≠ a := fun h ↦ hvq (hpx.symm.trans (by rw [h]))
          have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxa, hxK⟩
          refine ⟨hxK', hxr, ?_⟩
          rw [hpar_eq x hxK']
          have hpa : S.parentIn K x ≠ a := fun h ↦ (Finset.mem_erase.mp hvK').1 (hpx.symm.trans h)
          simp only [hpa, ↓reduceIte]; exact hpx
      have hch_q : (S.restrictRooted K' hsub' hr').children q =
          ((S.restrictRooted K hK.subset hK.root_mem).children q).erase a ∪
          (S.restrictRooted K hK.subset hK.root_mem).children a := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, RootedTree.mem_children,
          restrictRooted_verts, restrictRooted_root, restrictRooted_parent]
        constructor
        · rintro ⟨hxK', hxr, hpx⟩
          rw [hpar_eq x hxK'] at hpx
          by_cases hpa : S.parentIn K x = a
          · right; exact ⟨(Finset.mem_erase.mp hxK').2, hxr, hpa⟩
          · left; simp only [hpa, ↓reduceIte] at hpx
            exact ⟨(Finset.mem_erase.mp hxK').1, (Finset.mem_erase.mp hxK').2, hxr, hpx⟩
        · rintro (⟨hxa, hxK, hxr, hpx⟩ | ⟨hxK, hxr, hpx⟩)
          · have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxa, hxK⟩
            refine ⟨hxK', hxr, ?_⟩
            rw [hpar_eq x hxK']; simp [hpx, hqa]
          · have hxa : x ≠ a := by
              rintro rfl
              exact (S.parentIn_spec hK.root_mem (hK.subset haK) har).2.1.2 hpx
            have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨hxa, hxK⟩
            refine ⟨hxK', hxr, ?_⟩
            rw [hpar_eq x hxK']; simp [hpx]
      have hdisj_q : Disjoint (((S.restrictRooted K hK.subset hK.root_mem).children q).erase a)
          ((S.restrictRooted K hK.subset hK.root_mem).children a) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have h1m := RootedTree.mem_children.mp (Finset.mem_erase.mp h1).2
        have h2m := RootedTree.mem_children.mp h2
        rw [restrictRooted_parent] at h1m h2m
        exact hqa (h1m.2.2.symm.trans h2m.2.2)
      have ha_ch_q : a ∈ (S.restrictRooted K hK.subset hK.root_mem).children q :=
        RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact haK,
          by rw [restrictRooted_root]; exact har, by rw [restrictRooted_parent]⟩
      have hdeg_q : (S.restrictRooted K' hsub' hr').deg q ≥ 2 := by
        rw [RootedTree.deg_eq_card_children, hch_q, Finset.card_union_of_disjoint hdisj_q]
        rw [RootedTree.deg_eq_card_children] at hdeg
        omega
      refine ⟨hsub', hr', ?_, ?_, ?_⟩
      · right
        rw [RootedTree.deg_eq_card_children, hch_ne S.root hr' hpar.symm,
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
        by_cases hvq : v = q
        · subst hvq; omega
        · rw [RootedTree.deg_eq_card_children, hch_ne v hvK' hvq,
            ← RootedTree.deg_eq_card_children]
          exact hK.inner_deg v (Finset.mem_erase.mp hvK').2 hvr
      · intro v hvK' hleaf
        by_cases hvq : v = q
        · subst hvq; have := hleaf.2.2; omega
        · have hvK := (Finset.mem_erase.mp hvK').2
          refine hK.leaf_preserving v hvK ⟨by rw [restrictRooted_verts]; exact hvK,
            by simpa [restrictRooted_root] using hleaf.2.1, ?_⟩
          rw [RootedTree.deg_eq_card_children, ← hch_ne v hvK' hvq,
            ← RootedTree.deg_eq_card_children]
          exact hleaf.2.2
    have hK₁' : T₁.ValidSubset (M.K₁.erase c₁) := hdrop_valid T₁ M.hK₁ hc₁K hc₁r hc₁_degK hpar₁_ne
    have hK₂' : T₂.ValidSubset (M.K₂.erase c) := hdrop_valid T₂ M.hK₂ hcK hc.2.1 hc_degK hpar_ne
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
        have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u v ↔ T₁.IsAncestor u v := by
          rw [T₁.restrict_toRootedTree]
          exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem huK hvK
        exact ((hl _ _ (Finset.mem_erase.mp hfu).2 (Finset.mem_erase.mp hfv).2).symm.trans h1).trans
          hr'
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
    have hKsub : M.K₂.erase c ⊆ (T₂.contract c hc).verts := by
      rw [hT₃_verts]
      exact Finset.erase_subset_erase c M.hK₂.subset
    have hncov : c ∉ T₂.coveredEdges (M.K₂.erase c) := by
      intro hmem
      obtain ⟨v, hv, hcv⟩ := RootedTree.mem_coveredEdges.mp hmem
      have hvK' : v ∈ M.K₂.erase c := (Finset.mem_erase.mp hv).2
      have hcv_a : T₂.IsAncestor c v := (RootedTree.mem_canonicalPathSet.mp hcv).2.2.1
      have hx₁K' : x₁ ∈ M.K₂.erase c := Finset.mem_erase.mpr ⟨hcx₁.2.symm, hx₁m.1⟩
      have hx₂K' : x₂ ∈ M.K₂.erase c := Finset.mem_erase.mpr ⟨hcx₂.2.symm, hx₂m.1⟩
      exact not_isAncestor_of_mem_canonicalPathSet_of_branching hc.1 (Finset.notMem_erase c M.K₂)
        hx₁K' hx₂K' hcx₁ hcx₂
        (fun y hyK' hcy ↦ children_restrict_incomp M.hK₂.subset M.hK₂.root_mem hx₁_ch hx₂_ch hx12
          y (Finset.mem_erase.mp hyK').2 hcy)
        hvK' hcv (T₂.isAncestor_refl hc.1) hcv_a
    obtain ⟨M', _, hM'_eq⟩ := exists_deformationMapping_contract_subset M₀ c hc hKsub
    exact ⟨M', by rw [hM'_eq hncov]; linarith⟩


end Papers.arxiv_2308_08484
