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

public import Papers.arxiv_2308_08484.MappingEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Raw Ancestor-Preserving Mappings and Contraction-Validity Normalization

Formalizes unvalidated ancestor-preserving node mappings `RawMapping T₁ T₂` (corresponding to
feasible solutions of the Section 2 binary ILP of `arXiv:2308.08484`, `main.tex:540-586`, without
semantic `ValidSubset` constraints) and proves that every `RawMapping` can be normalized to a
contraction-valid `DeformationMapping` without increasing cost.

## Main definitions

* `RawMapping`: root-preserving, ancestor-preserving bijection between subsets `K₁ ⊆ V(T₁)` and
  `K₂ ⊆ V(T₂)` containing the roots.
* `RawMapping.cost`: the Section 2 cost formula `delCost₁ + relabelCost + delCost₂`.

## Main results

* `RawMapping.exists_deformationMapping_le`: every `RawMapping T₁ T₂` is dominated in cost by a
  contraction-valid `DeformationMapping T₁ T₂`.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Unvalidated root- and ancestor-preserving node mapping between `T₁` and `T₂`
(matching the feasible region of the Section 2 ILP in `main.tex:540-586`). -/
structure RawMapping (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) where
  /-- Kept vertex subset of `T₁`. -/
  K₁ : Finset V
  /-- Kept vertex subset of `T₂`. -/
  K₂ : Finset W
  /-- `K₁ ⊆ V(T₁)`. -/
  hsub₁ : K₁ ⊆ T₁.verts
  /-- `K₂ ⊆ V(T₂)`. -/
  hsub₂ : K₂ ⊆ T₂.verts
  /-- `T₁.root ∈ K₁`. -/
  hr₁ : T₁.root ∈ K₁
  /-- `T₂.root ∈ K₂`. -/
  hr₂ : T₂.root ∈ K₂
  /-- Rooted-tree isomorphism between the two induced rooted trees. -/
  iso : TreeIso (T₁.restrictRooted K₁ hsub₁ hr₁) (T₂.restrictRooted K₂ hsub₂ hr₂)

namespace RawMapping

/-- Relabeling cost component of a `RawMapping`. -/
noncomputable def relabelCost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : ℝ :=
  ∑ v ∈ M.K₁.erase T₁.root, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|

/-- Equation lemma for `RawMapping.relabelCost`. -/
theorem relabelCost_eq_sum {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    M.relabelCost =
      ∑ v ∈ M.K₁.erase T₁.root,
        |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
  unfold relabelCost; rfl

/-- Total cost of a `RawMapping` (`main.tex:561-563`). -/
noncomputable def cost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : ℝ :=
  T₁.delCost M.K₁ + M.relabelCost + T₂.delCost M.K₂

/-- Equation lemma for `RawMapping.cost`. -/
theorem cost_eq {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    M.cost = T₁.delCost M.K₁ + M.relabelCost + T₂.delCost M.K₂ := by
  unfold cost; rfl

/-- Symmetric `RawMapping`. -/
@[expose] noncomputable def symm {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : RawMapping T₂ T₁ where
  K₁ := M.K₂
  K₂ := M.K₁
  hsub₁ := M.hsub₂
  hsub₂ := M.hsub₁
  hr₁ := M.hr₂
  hr₂ := M.hr₁
  iso := M.iso.symm

/-- Reindexing `inducedWeight` along `M.iso`. -/
theorem sum_inducedWeight_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    ∑ w ∈ M.K₂.erase T₂.root, T₂.inducedWeight M.K₂ w =
      ∑ v ∈ M.K₁.erase T₁.root, T₂.inducedWeight M.K₂ (M.iso.toFun v) := by
  symm
  refine Finset.sum_bij (fun v _ ↦ M.iso.toFun v) (fun v hv ↦ ?_)
    (fun _ hu _ hv h ↦ M.iso.injOn (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hu).2)
      (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hv).2) h)
    (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hv ⊢
    refine ⟨?_, ?_⟩
    · intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by
        simpa [restrictRooted_root] using M.iso.map_root
      rw [← hmr] at hr
      exact hv.1 (M.iso.injOn (by rw [restrictRooted_verts]; exact hv.2)
        (by rw [restrictRooted_verts]; exact M.hr₁) hr)
    · simpa [restrictRooted_verts] using M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv.2)
  · rw [Finset.mem_erase] at hw
    have hinv : M.iso.invFun w ∈ M.K₁ := by
      simpa [restrictRooted_verts] using M.iso.inv_mem w (by rw [restrictRooted_verts]; exact hw.2)
    refine ⟨M.iso.invFun w, Finset.mem_erase.mpr ⟨?_, hinv⟩,
      M.iso.right_inv w (by rw [restrictRooted_verts]; exact hw.2)⟩
    intro hr
    have := congrArg M.iso.toFun hr
    rw [M.iso.right_inv w (by rw [restrictRooted_verts]; exact hw.2)] at this
    have hmr : M.iso.toFun T₁.root = T₂.root := by
      simpa [restrictRooted_root] using M.iso.map_root
    rw [hmr] at this
    exact hw.1 this

/-- Section 2 paper cost formula for `RawMapping`. -/
theorem cost_eq_paper_formula {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    M.cost = T₁.totalPersistence + T₂.totalPersistence +
      ∑ v ∈ M.K₁.erase T₁.root,
        (|T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| -
          T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by
  unfold cost relabelCost
  rw [EdgeMergeTree.delCost_eq_sub, EdgeMergeTree.delCost_eq_sub, M.sum_inducedWeight_right]
  have hsum :
      ∑ v ∈ M.K₁.erase T₁.root,
        (|T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| -
          T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)) =
      (∑ v ∈ M.K₁.erase T₁.root,
        |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) -
      (∑ v ∈ M.K₁.erase T₁.root, T₁.inducedWeight M.K₁ v) -
      (∑ v ∈ M.K₁.erase T₁.root, T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by
    simp only [Finset.sum_sub_distrib]
  linarith

/-- Symmetric `RawMapping`s have equal cost. -/
theorem cost_symm {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : M.symm.cost = M.cost := by
  have h1 : M.symm.relabelCost = M.relabelCost := by
    unfold relabelCost symm
    symm
    refine Finset.sum_bij (fun v _ ↦ M.iso.toFun v) (fun v hv ↦ ?_)
      (fun _ hu _ hv h ↦ M.iso.injOn
        (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hu).2)
        (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hv).2) h)
      (fun w hw ↦ ?_) (fun v hv ↦ ?_)
    · rw [Finset.mem_erase] at hv ⊢
      refine ⟨?_, ?_⟩
      · intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hv.1 (M.iso.injOn (by rw [restrictRooted_verts]; exact hv.2)
          (by rw [restrictRooted_verts]; exact M.hr₁) hr)
      · simpa [restrictRooted_verts] using
          M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv.2)
    · rw [Finset.mem_erase] at hw
      have hinv : M.iso.invFun w ∈ M.K₁ := by
        simpa [restrictRooted_verts] using
          M.iso.inv_mem w (by rw [restrictRooted_verts]; exact hw.2)
      refine ⟨M.iso.invFun w, Finset.mem_erase.mpr ⟨?_, hinv⟩,
        M.iso.right_inv w (by rw [restrictRooted_verts]; exact hw.2)⟩
      intro hr
      have := congrArg M.iso.toFun hr
      rw [M.iso.right_inv w (by rw [restrictRooted_verts]; exact hw.2)] at this
      have hmr : M.iso.toFun T₁.root = T₂.root := by
        simpa [restrictRooted_root] using M.iso.map_root
      rw [hmr] at this
      exact hw.1 this
    · have hvK := (Finset.mem_erase.mp hv).2
      simp only [TreeIso.symm_toFun]
      rw [M.iso.left_inv v (by rw [restrictRooted_verts]; exact hvK), abs_sub_comm]
  unfold cost
  rw [h1]
  simp only [symm]
  ring

end RawMapping

/-- Convert a contraction-valid `DeformationMapping` to a `RawMapping`. -/
noncomputable def DeformationMapping.toRawMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : RawMapping T₁ T₂ where
  K₁ := M.K₁
  K₂ := M.K₂
  hsub₁ := M.hK₁.subset
  hsub₂ := M.hK₂.subset
  hr₁ := M.hK₁.root_mem
  hr₂ := M.hK₂.root_mem
  iso :=
    { toFun := M.iso.toFun
      invFun := M.iso.invFun
      map_mem := fun v hv ↦ by
        have hv' : v ∈ (T₁.restrict M.K₁ M.hK₁).toRootedTree.verts := by
          rw [restrict_toRootedTree]; exact hv
        have hm := M.iso.map_mem v hv'
        rwa [congrArg RootedTree.verts (T₂.restrict_toRootedTree M.K₂ M.hK₂)] at hm
      inv_mem := fun w hw ↦ by
        have hw' : w ∈ (T₂.restrict M.K₂ M.hK₂).toRootedTree.verts := by
          rw [restrict_toRootedTree]; exact hw
        have hm := M.iso.inv_mem w hw'
        rwa [congrArg RootedTree.verts (T₁.restrict_toRootedTree M.K₁ M.hK₁)] at hm
      left_inv := fun v hv ↦ M.iso.left_inv v (by rw [restrict_toRootedTree]; exact hv)
      right_inv := fun w hw ↦ M.iso.right_inv w (by rw [restrict_toRootedTree]; exact hw)
      map_root := by
        have hr1 := congrArg RootedTree.root (T₁.restrict_toRootedTree M.K₁ M.hK₁)
        have hr2 := congrArg RootedTree.root (T₂.restrict_toRootedTree M.K₂ M.hK₂)
        rw [← hr1, ← hr2]
        exact M.iso.map_root
      map_parent := fun v hv ↦ by
        have hv' : v ∈ (T₁.restrict M.K₁ M.hK₁).toRootedTree.verts := by
          rw [restrict_toRootedTree]; exact hv
        have hp1 := congrArg RootedTree.parent (T₁.restrict_toRootedTree M.K₁ M.hK₁)
        have hp2 := congrArg RootedTree.parent (T₂.restrict_toRootedTree M.K₂ M.hK₂)
        rw [← hp1, ← hp2]
        exact M.iso.map_parent v hv' }

/-- `DeformationMapping.toRawMapping` preserves `cost`. -/
theorem DeformationMapping.cost_toRawMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : M.toRawMapping.cost = M.cost := by
  rw [RawMapping.cost, DeformationMapping.cost_eq, RawMapping.relabelCost,
    DeformationMapping.relabelCost_eq_sum]
  rfl

namespace RawMapping

/-! ### Step 1: Repairing root degree (`deg(root) = 1`) -/

private theorem exists_lca_for_root_deg {T : EdgeMergeTree V} {K : Finset V}
    (hsub : K ⊆ T.verts) (hr : T.root ∈ K) (hcard : 1 < K.card)
    (hdeg : (T.restrictRooted K hsub hr).deg T.root ≠ 1) :
    ∃ z ∈ T.verts, z ≠ T.root ∧ z ∉ K ∧ ¬ T.IsPruned K z ∧
      (∀ v ∈ K.erase T.root, T.IsStrictAncestor z v) ∧
      (∀ w ∈ T.verts, T.IsStrictAncestor T.root w → T.IsStrictAncestor w z →
        T.IsPruned K w) := by
  have hTcard : T.verts.card ≠ 1 := by
    intro h1
    have hle := Finset.card_le_card hsub
    omega
  have hTroot_deg : T.deg T.root = 1 := T.root_deg.resolve_left hTcard
  rw [RootedTree.deg_eq_card_children] at hTroot_deg
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hTroot_deg
  have hc₀_mem : c₀ ∈ T.children T.root := by rw [hc₀]; exact Finset.mem_singleton_self _
  have hc₀V : c₀ ∈ T.verts := (RootedTree.mem_children.mp hc₀_mem).1
  have hc₀r : c₀ ≠ T.root := (RootedTree.mem_children.mp hc₀_mem).2.1
  let A : Finset V := T.verts.filter fun z ↦
    z ≠ T.root ∧ ∀ v ∈ K.erase T.root, T.IsAncestor z v
  have hc₀A : c₀ ∈ A := by
    refine Finset.mem_filter.mpr ⟨hc₀V, hc₀r, fun v hv ↦ ?_⟩
    have hvm := Finset.mem_erase.mp hv
    have hrv : T.IsStrictAncestor T.root v := ⟨T.root_isAncestor (hsub hvm.2), hvm.1.symm⟩
    obtain ⟨c, hc_ch, hc_anc, _⟩ := T.exists_unique_child_isAncestor hrv
    rw [hc₀, Finset.mem_singleton] at hc_ch
    rwa [← hc_ch]
  have hAne : A.Nonempty := ⟨c₀, hc₀A⟩
  obtain ⟨z, hzA, hzmax⟩ := Finset.exists_max_image A T.depth hAne
  have hzm := Finset.mem_filter.mp hzA
  have hzV : z ∈ T.verts := hzm.1
  have hzr : z ≠ T.root := hzm.2.1
  have hz_anc : ∀ v ∈ K.erase T.root, T.IsAncestor z v := hzm.2.2
  have hzK : z ∉ K := by
    intro hzK
    have hch_sub : (T.restrictRooted K hsub hr).children T.root ⊆ {z} := by
      intro x hx
      rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root] at hx
      have hx_er : x ∈ K.erase T.root := Finset.mem_erase.mpr ⟨hx.2.1, hx.1⟩
      have hzx : T.IsAncestor z x := hz_anc x hx_er
      have hzx_r : (T.restrictRooted K hsub hr).IsAncestor z x :=
        (T.restrictRooted_isAncestor_iff hsub hr hzK hx.1).mpr hzx
      by_cases hzx_eq : z = x
      · exact Finset.mem_singleton.mpr hzx_eq.symm
      · exfalso
        have hpx_eq : (T.restrictRooted K hsub hr).parent x = T.root := hx.2.2
        have hanc_p : (T.restrictRooted K hsub hr).IsAncestor z
            ((T.restrictRooted K hsub hr).parent x) :=
          ((T.restrictRooted K hsub hr).isStrictAncestor_iff_parent.mp ⟨hzx_r, hzx_eq⟩).2.2
        rw [hpx_eq] at hanc_p
        have hzr_r : (T.restrictRooted K hsub hr).IsAncestor T.root z := by
          rw [← T.restrictRooted_root K hsub hr]
          exact (T.restrictRooted K hsub hr).root_isAncestor
            (by rw [restrictRooted_verts]; exact hzK)
        exact hzr (hzr_r.antisymm hanc_p).symm
    have hz_ch : z ∈ (T.restrictRooted K hsub hr).children T.root := by
      rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
        restrictRooted_parent]
      refine ⟨hzK, hzr, T.parentIn_eq_of_spec hr hzV hzr hr ⟨T.root_isAncestor hzV, hzr.symm⟩
        fun u huK huz ↦ ?_⟩
      by_cases hur : u = T.root
      · subst hur; exact T.isAncestor_refl T.root_mem
      · have hzu := hz_anc u (Finset.mem_erase.mpr ⟨hur, huK⟩)
        exact absurd (hzu.antisymm huz.1) huz.2.symm
    have hch_eq : (T.restrictRooted K hsub hr).children T.root = {z} :=
      Finset.Subset.antisymm hch_sub (Finset.singleton_subset_iff.mpr hz_ch)
    exact hdeg (by rw [RootedTree.deg_eq_card_children, hch_eq, Finset.card_singleton])
  have hz_sanc : ∀ v ∈ K.erase T.root, T.IsStrictAncestor z v := fun v hv ↦
    ⟨hz_anc v hv, fun h ↦ hzK (h ▸ (Finset.mem_erase.mp hv).2)⟩
  have hz_npr : ¬ T.IsPruned K z := by
    intro hpr
    have hpr_card : (T.activeChildren K z).card = 1 := by
      simpa only [RootedTree.activeBranchCount_eq_card] using hpr.2.2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hpr_card
    have hc_act : c ∈ T.activeChildren K z := by rw [hc]; exact Finset.mem_singleton_self _
    have hc_ch : c ∈ T.children z := (RootedTree.mem_activeChildren.mp hc_act).1
    have hcV : c ∈ T.verts := (RootedTree.mem_children.mp hc_ch).1
    have hcr : c ≠ T.root := (RootedTree.mem_children.mp hc_ch).2.1
    have hcA : c ∈ A := by
      refine Finset.mem_filter.mpr ⟨hcV, hcr, fun v hv ↦ ?_⟩
      obtain ⟨c', hc'_ch, hc'_anc, _⟩ := T.exists_unique_child_isAncestor (hz_sanc v hv)
      have hc'_act : c' ∈ T.activeChildren K z :=
        RootedTree.mem_activeChildren.mpr ⟨hc'_ch, v, Finset.mem_inter.mpr
          ⟨RootedTree.mem_descendants.mpr hc'_anc, (Finset.mem_erase.mp hv).2⟩⟩
      rw [hc, Finset.mem_singleton] at hc'_act
      rwa [← hc'_act]
    have hle := hzmax c hcA
    have hzc_s : T.IsStrictAncestor z c := T.isStrictAncestor_iff_parent.mpr
      ⟨hcV, hcr, by rw [(RootedTree.mem_children.mp hc_ch).2.2]; exact T.isAncestor_refl hzV⟩
    have hlt := hzc_s.depth_lt
    omega
  have hmid : ∀ w ∈ T.verts, T.IsStrictAncestor T.root w → T.IsStrictAncestor w z →
      T.IsPruned K w := by
    intro w hwV hrw hwz
    have hwr : w ≠ T.root := hrw.2.symm
    have hwK : w ∉ K := fun h ↦
      absurd ((hz_sanc w (Finset.mem_erase.mpr ⟨hwr, h⟩)).1.antisymm hwz.1) hwz.2.symm
    obtain ⟨cw, hcw_ch, hcw_anc, _⟩ := T.exists_unique_child_isAncestor hwz
    refine ⟨hwV, hwK, ?_⟩
    rw [RootedTree.activeBranchCount_eq_card]
    have hcw_act : cw ∈ T.activeChildren K w := by
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr]; omega)
      exact RootedTree.mem_activeChildren.mpr ⟨hcw_ch, v₀, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr (hcw_anc.trans (hz_anc v₀ hv₀)),
          (Finset.mem_erase.mp hv₀).2⟩⟩
    have hsub_act : T.activeChildren K w ⊆ {cw} := by
      intro c' hc'
      have hc'm := RootedTree.mem_activeChildren.mp hc'
      obtain ⟨x, hx⟩ := hc'm.2
      have hxm := Finset.mem_inter.mp hx
      have hx_anc := RootedTree.mem_descendants.mp hxm.1
      have hxr : x ≠ T.root := by
        rintro rfl
        have hc'r : c' ≠ T.root := (RootedTree.mem_children.mp hc'm.1).2.1
        have hwc' : T.IsStrictAncestor w c' := T.isStrictAncestor_iff_parent.mpr
          ⟨(RootedTree.mem_children.mp hc'm.1).1, hc'r, by
            rw [(RootedTree.mem_children.mp hc'm.1).2.2]; exact T.isAncestor_refl hwV⟩
        have h1 := hwc'.depth_lt
        have h2 := hrw.depth_lt
        have h3 := hx_anc.depth_le
        rw [T.depth_root] at h3
        omega
      have hzx := hz_anc x (Finset.mem_erase.mpr ⟨hxr, hxm.2⟩)
      have hcw_x : T.IsAncestor cw x := hcw_anc.trans hzx
      have hc'_m := RootedTree.mem_children.mp hc'm.1
      have hwx : T.IsStrictAncestor w x := by
        have hwc' : T.IsStrictAncestor w c' := T.isStrictAncestor_iff_parent.mpr
          ⟨hc'_m.1, hc'_m.2.1, by rw [hc'_m.2.2]; exact T.isAncestor_refl hwV⟩
        exact ⟨hwc'.1.trans hx_anc, fun h ↦ by
          have hd1 := hwc'.depth_lt; have hd2 := hx_anc.depth_le; rw [h] at hd1; omega⟩
      obtain ⟨cu, _, _, huniq⟩ := T.exists_unique_child_isAncestor hwx
      have h1 := huniq c' hc'm.1 hx_anc
      have h2 := huniq cw hcw_ch hcw_x
      exact Finset.mem_singleton.mpr (h1.trans h2.symm)
    rw [Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hcw_act),
      Finset.card_singleton]
  exact ⟨z, hzV, hzr, hzK, hz_npr, hz_sanc, hmid⟩

private theorem canonicalPathSet_insert_lca {T : EdgeMergeTree V} {K : Finset V}
    (_hsub : K ⊆ T.verts) (_hr : T.root ∈ K) (hne_er : (K.erase T.root).Nonempty) {z : V}
    (hzV : z ∈ T.verts) (hzr : z ≠ T.root) (hzK : z ∉ K) (hz_npr : ¬ T.IsPruned K z)
    (hz_sanc : ∀ v ∈ K.erase T.root, T.IsStrictAncestor z v)
    (hmid : ∀ w ∈ T.verts, T.IsStrictAncestor T.root w → T.IsStrictAncestor w z →
      T.IsPruned K w) :
    (∀ v ∈ K.erase T.root, T.canonicalPathSet (insert z K) v = T.canonicalPathSet K v) ∧
    (T.canonicalPathSet (insert z K) z =
      (T.verts.erase T.root).filter fun w ↦ T.IsAncestor w z) ∧
    (∀ v ∈ K.erase T.root,
      Disjoint (T.canonicalPathSet K v) (T.canonicalPathSet (insert z K) z)) ∧
    T.delCost (insert z K) + T.inducedWeight (insert z K) z = T.delCost K := by
  set K' : Finset V := insert z K
  have hisPr_eq : ∀ x ≠ z, T.IsPruned K' x ↔ T.IsPruned K x := by
    intro x hxz
    simp only [RootedTree.isPruned_iff, K', Finset.mem_insert, hxz, false_or,
      RootedTree.activeBranchCount_eq_card]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hact : T.activeChildren K' x = T.activeChildren K x := by
      ext c
      simp only [RootedTree.mem_activeChildren, Finset.nonempty_iff_ne_empty, ne_eq]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        rcases Finset.mem_insert.mp hym.2 with rfl | hyK
        · obtain ⟨v₀, hv₀⟩ := hne_er
          have hcz := RootedTree.mem_descendants.mp hym.1
          have hzv := (hz_sanc v₀ hv₀).1
          exact he v₀ (Finset.mem_inter.mpr
            ⟨RootedTree.mem_descendants.mpr (hcz.trans hzv), (Finset.mem_erase.mp hv₀).2⟩)
        · exact he y (Finset.mem_inter.mpr ⟨hym.1, hyK⟩)
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        exact he y (Finset.mem_inter.mpr ⟨hym.1, Finset.mem_insert_of_mem hym.2⟩)
    rw [hact]
  have hcan_v : ∀ v ∈ K.erase T.root, T.canonicalPathSet K' v = T.canonicalPathSet K v := by
    intro v hv
    ext w
    constructor
    · intro hw
      obtain ⟨hwV, hwr, hwv, hcp⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      by_cases hxz : x = z
      · subst hxz
        exact absurd (hcp x hxV hwx hxv).2.1 (fun hp ↦ hp (Finset.mem_insert_self x K))
      · exact (hisPr_eq x hxz).mp (hcp x hxV hwx hxv)
    · intro hw
      obtain ⟨hwV, hwr, hwv, hcp⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      by_cases hxz : x = z
      · subst hxz; exact absurd (hcp x hxV hwx hxv) hz_npr
      · exact (hisPr_eq x hxz).mpr (hcp x hxV hwx hxv)
  have hcan_z : T.canonicalPathSet K' z =
      (T.verts.erase T.root).filter fun w ↦ T.IsAncestor w z := by
    ext w
    rw [RootedTree.mem_canonicalPathSet, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hwV, hwr, hwz, _⟩
      exact ⟨⟨hwr, hwV⟩, hwz⟩
    · rintro ⟨⟨hwr, hwV⟩, hwz⟩
      refine ⟨hwV, hwr, hwz, fun x hxV hwx hxz ↦ ?_⟩
      have hxr : x ≠ T.root := by
        rintro rfl
        have h1 := hwx.depth_le
        have h2 := (T.depth_eq_zero_iff hwV).mp
        rw [T.depth_root] at h1
        exact hwr (h2 (Nat.eq_zero_of_le_zero h1))
      have hrx : T.IsStrictAncestor T.root x := ⟨T.root_isAncestor hxV, hxr.symm⟩
      exact (hisPr_eq x hxz.2).mpr (hmid x hxV hrx hxz)
  have hdisj : ∀ v ∈ K.erase T.root,
      Disjoint (T.canonicalPathSet K v) (T.canonicalPathSet K' z) := by
    intro v hv
    rw [Finset.disjoint_left]
    intro w hwv hwz
    have hwvm := RootedTree.mem_canonicalPathSet.mp hwv
    have hwzm := RootedTree.mem_canonicalPathSet.mp hwz
    have hzv := hz_sanc v hv
    exact hz_npr (hwvm.2.2.2 z hzV hwzm.2.2.1 hzv)
  have hdel : T.delCost K' + T.inducedWeight K' z = T.delCost K := by
    rw [EdgeMergeTree.delCost_eq_sub, EdgeMergeTree.delCost_eq_sub]
    have her : K'.erase T.root = insert z (K.erase T.root) := by
      ext x; simp only [K', Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr ⟨h1, h⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h ▸ hzr, Or.inl h⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
    have hzn : z ∉ K.erase T.root := fun h ↦ hzK (Finset.mem_erase.mp h).2
    have hsum : ∑ v ∈ K'.erase T.root, T.inducedWeight K' v =
        T.inducedWeight K' z + ∑ v ∈ K.erase T.root, T.inducedWeight K v := by
      rw [her, Finset.sum_insert hzn]
      congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum, hcan_v v hv]
    linarith
  exact ⟨hcan_v, hcan_z, hdisj, hdel⟩

/-- Repair `root_deg` on both `K₁` and `K₂` by inserting at most one LCA vertex on each side,
without increasing `cost`. -/
theorem repairRootDeg {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) :
    ∃ M' : RawMapping T₁ T₂,
      (M'.K₁.card = 1 ∨ (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg T₁.root = 1) ∧
      (M'.K₂.card = 1 ∨ (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg T₂.root = 1) ∧
      M'.cost ≤ M.cost := by
  classical
  have hcard_eq : M.K₁.card = M.K₂.card := by
    simpa only [restrictRooted_verts] using M.iso.card_verts_eq
  by_cases hcard : M.K₁.card = 1
  · have hcard2 : M.K₂.card = 1 := hcard_eq.symm.trans hcard
    exact ⟨M, Or.inl hcard, Or.inl hcard2, le_rfl⟩
  · have hcard1_gt : 1 < M.K₁.card :=
      Nat.lt_of_le_of_ne (Finset.card_pos.mpr ⟨T₁.root, M.hr₁⟩) (Ne.symm hcard)
    have hcard2_gt : 1 < M.K₂.card := by
      rw [← hcard_eq]; exact hcard1_gt
    have hdeg_eq : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root =
        (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root := by
      have h := M.iso.deg_eq (by rw [restrictRooted_verts]; exact M.hr₁)
      have hmr : M.iso.toFun T₁.root = T₂.root := by
        simpa [restrictRooted_root] using M.iso.map_root
      rw [hmr] at h
      exact h.symm
    by_cases hdeg1 : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1
    · exact ⟨M, Or.inr hdeg1, Or.inr (hdeg_eq.symm.trans hdeg1), le_rfl⟩
    · have hdeg2 : (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root ≠ 1 := by
        rw [← hdeg_eq]; exact hdeg1
      obtain ⟨z₁, hz₁V, hz₁r, hz₁K, hz₁_npr, hz₁_sanc, hmid₁⟩ :=
        exists_lca_for_root_deg M.hsub₁ M.hr₁ hcard1_gt hdeg1
      obtain ⟨z₂, hz₂V, hz₂r, hz₂K, hz₂_npr, hz₂_sanc, hmid₂⟩ :=
        exists_lca_for_root_deg M.hsub₂ M.hr₂ hcard2_gt hdeg2
      have hne_er1 : (M.K₁.erase T₁.root).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem M.hr₁]; omega)
      have hne_er2 : (M.K₂.erase T₂.root).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem M.hr₂]; omega)
      have hcan1 := canonicalPathSet_insert_lca M.hsub₁ M.hr₁ hne_er1 hz₁V hz₁r hz₁K hz₁_npr
        hz₁_sanc hmid₁
      have hcan2 := canonicalPathSet_insert_lca M.hsub₂ M.hr₂ hne_er2 hz₂V hz₂r hz₂K hz₂_npr
        hz₂_sanc hmid₂
      let K₁' := insert z₁ M.K₁
      let K₂' := insert z₂ M.K₂
      have hsub₁' : K₁' ⊆ T₁.verts := Finset.insert_subset_iff.mpr ⟨hz₁V, M.hsub₁⟩
      have hsub₂' : K₂' ⊆ T₂.verts := Finset.insert_subset_iff.mpr ⟨hz₂V, M.hsub₂⟩
      have hr₁' : T₁.root ∈ K₁' := Finset.mem_insert_of_mem M.hr₁
      have hr₂' : T₂.root ∈ K₂' := Finset.mem_insert_of_mem M.hr₂
      let f : V → W := fun x ↦ if x = z₁ then z₂ else M.iso.toFun x
      let g : W → V := fun y ↦ if y = z₂ then z₁ else M.iso.invFun y
      let iso' : TreeIso (T₁.restrictRooted K₁' hsub₁' hr₁')
          (T₂.restrictRooted K₂' hsub₂' hr₂') := by
        refine TreeIso.ofIsAncestorIff f g ?_ ?_ ?_ ?_ ?_ ?_
        · intro v hv
          rw [restrictRooted_verts] at hv ⊢
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp [f, K₂']
          · have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hv)
            simp only [f, hvz, ↓reduceIte]
            have hmem : M.iso.toFun v ∈ M.K₂ := by
              simpa [restrictRooted_verts] using
                M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv)
            exact Finset.mem_insert_of_mem hmem
        · intro w hw
          rw [restrictRooted_verts] at hw ⊢
          rcases Finset.mem_insert.mp hw with rfl | hw
          · simp [g, K₁']
          · have hwz : w ≠ z₂ := fun h ↦ hz₂K (h ▸ hw)
            simp only [g, hwz, ↓reduceIte]
            have hmem : M.iso.invFun w ∈ M.K₁ := by
              simpa [restrictRooted_verts] using
                M.iso.inv_mem w (by rw [restrictRooted_verts]; exact hw)
            exact Finset.mem_insert_of_mem hmem
        · intro v hv
          rw [restrictRooted_verts] at hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · simp [f, g]
          · have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hv)
            have hfvK : M.iso.toFun v ∈ M.K₂ := by
              simpa [restrictRooted_verts] using
                M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv)
            have hfvz : M.iso.toFun v ≠ z₂ := fun h ↦ hz₂K (h ▸ hfvK)
            simp only [f, g, hvz, hfvz, ↓reduceIte]
            exact M.iso.left_inv v (by rw [restrictRooted_verts]; exact hv)
        · intro w hw
          rw [restrictRooted_verts] at hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · simp [f, g]
          · have hwz : w ≠ z₂ := fun h ↦ hz₂K (h ▸ hw)
            have hgwK : M.iso.invFun w ∈ M.K₁ := by
              simpa [restrictRooted_verts] using
                M.iso.inv_mem w (by rw [restrictRooted_verts]; exact hw)
            have hgwz : M.iso.invFun w ≠ z₁ := fun h ↦ hz₁K (h ▸ hgwK)
            simp only [f, g, hwz, hgwz, ↓reduceIte]
            exact M.iso.right_inv w (by rw [restrictRooted_verts]; exact hw)
        · simp only [restrictRooted_root, f, hz₁r.symm, ↓reduceIte]
          simpa [restrictRooted_root] using M.iso.map_root
        · intro u hu v hv
          rw [restrictRooted_verts] at hu hv
          have hfu : f u ∈ K₂' := by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · simp [f, K₂']
            · have huz : u ≠ z₁ := fun h ↦ hz₁K (h ▸ hu)
              simp only [f, huz, ↓reduceIte]
              have hmem : M.iso.toFun u ∈ M.K₂ := by
                simpa [restrictRooted_verts] using
                  M.iso.map_mem u (by rw [restrictRooted_verts]; exact hu)
              exact Finset.mem_insert_of_mem hmem
          have hfv : f v ∈ K₂' := by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · simp [f, K₂']
            · have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hv)
              simp only [f, hvz, ↓reduceIte]
              have hmem : M.iso.toFun v ∈ M.K₂ := by
                simpa [restrictRooted_verts] using
                  M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv)
              exact Finset.mem_insert_of_mem hmem
          rw [T₂.restrictRooted_isAncestor_iff hsub₂' hr₂' hfu hfv,
            T₁.restrictRooted_isAncestor_iff hsub₁' hr₁' hu hv]
          rcases Finset.mem_insert.mp hu with hu_eq | hu <;>
            rcases Finset.mem_insert.mp hv with hv_eq | hv
          · rw [hu_eq, hv_eq]
            simp [f, T₂.isAncestor_refl hz₂V, T₁.isAncestor_refl hz₁V]
          · rw [hu_eq]
            have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hv)
            simp only [f, ↓reduceIte, hvz]
            by_cases hvr : v = T₁.root
            · subst hvr
              have hmr : M.iso.toFun T₁.root = T₂.root := by
                simpa [restrictRooted_root] using M.iso.map_root
              rw [hmr]
              constructor <;> intro h
              · exact absurd (T₂.root_isAncestor hz₂V |>.antisymm h) hz₂r.symm
              · exact absurd (T₁.root_isAncestor hz₁V |>.antisymm h) hz₁r.symm
            · have hfvK : M.iso.toFun v ∈ M.K₂ := by
                simpa [restrictRooted_verts] using
                  M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv)
              have hfvr : M.iso.toFun v ≠ T₂.root := by
                intro h
                have hmr : M.iso.toFun T₁.root = T₂.root := by
                  simpa [restrictRooted_root] using M.iso.map_root
                rw [← hmr] at h
                exact hvr (M.iso.injOn (by rw [restrictRooted_verts]; exact hv)
                  (by rw [restrictRooted_verts]; exact M.hr₁) h)
              have h1 := (hz₁_sanc v (Finset.mem_erase.mpr ⟨hvr, hv⟩)).1
              have h2 := (hz₂_sanc (M.iso.toFun v) (Finset.mem_erase.mpr ⟨hfvr, hfvK⟩)).1
              exact iff_of_true h2 h1
          · rw [hv_eq]
            have huz : u ≠ z₁ := fun h ↦ hz₁K (h ▸ hu)
            simp only [f, huz, ↓reduceIte]
            by_cases hur : u = T₁.root
            · subst hur
              have hmr : M.iso.toFun T₁.root = T₂.root := by
                simpa [restrictRooted_root] using M.iso.map_root
              rw [hmr]
              exact iff_of_true (T₂.root_isAncestor hz₂V) (T₁.root_isAncestor hz₁V)
            · have hfuK : M.iso.toFun u ∈ M.K₂ := by
                simpa [restrictRooted_verts] using
                  M.iso.map_mem u (by rw [restrictRooted_verts]; exact hu)
              have hfur : M.iso.toFun u ≠ T₂.root := by
                intro h
                have hmr : M.iso.toFun T₁.root = T₂.root := by
                  simpa [restrictRooted_root] using M.iso.map_root
                rw [← hmr] at h
                exact hur (M.iso.injOn (by rw [restrictRooted_verts]; exact hu)
                  (by rw [restrictRooted_verts]; exact M.hr₁) h)
              have h1 := hz₁_sanc u (Finset.mem_erase.mpr ⟨hur, hu⟩)
              have h2 := hz₂_sanc (M.iso.toFun u) (Finset.mem_erase.mpr ⟨hfur, hfuK⟩)
              constructor <;> intro h
              · exact absurd (h.antisymm h2.1) h2.2.symm
              · exact absurd (h.antisymm h1.1) h1.2.symm
          · have huz : u ≠ z₁ := fun h ↦ hz₁K (h ▸ hu)
            have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hv)
            simp only [f, huz, hvz, ↓reduceIte]
            have hfuK : M.iso.toFun u ∈ M.K₂ := by
              simpa [restrictRooted_verts] using
                M.iso.map_mem u (by rw [restrictRooted_verts]; exact hu)
            have hfvK : M.iso.toFun v ∈ M.K₂ := by
              simpa [restrictRooted_verts] using
                M.iso.map_mem v (by rw [restrictRooted_verts]; exact hv)
            rw [← T₂.restrictRooted_isAncestor_iff M.hsub₂ M.hr₂ hfuK hfvK,
              ← T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hu hv]
            exact M.iso.map_isAncestor_iff (by rw [restrictRooted_verts]; exact hu)
              (by rw [restrictRooted_verts]; exact hv)
      let M' : RawMapping T₁ T₂ :=
        { K₁ := K₁', K₂ := K₂', hsub₁ := hsub₁', hsub₂ := hsub₂', hr₁ := hr₁', hr₂ := hr₂',
          iso := iso' }
      have hch1 : (T₁.restrictRooted K₁' hsub₁' hr₁').children T₁.root = {z₁} := by
        ext x
        rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
          restrictRooted_parent, Finset.mem_singleton]
        constructor
        · rintro ⟨hxK', hxr, hpx⟩
          rcases Finset.mem_insert.mp hxK' with hx_eq | hxK
          · exact hx_eq
          · exfalso
            have hzx : T₁.IsStrictAncestor z₁ x := hz₁_sanc x (Finset.mem_erase.mpr ⟨hxr, hxK⟩)
            have hpx_eq : T₁.parentIn K₁' x = T₁.root := hpx
            have hanc := (T₁.parentIn_spec hr₁' (hsub₁' hxK') hxr).2.2 z₁
              (Finset.mem_insert_self z₁ M.K₁) hzx
            rw [hpx_eq] at hanc
            exact hz₁r (T₁.root_isAncestor hz₁V |>.antisymm hanc).symm
        · intro hx_eq
          rw [hx_eq]
          refine ⟨Finset.mem_insert_self z₁ M.K₁, hz₁r, ?_⟩
          refine T₁.parentIn_eq_of_spec hr₁' hz₁V hz₁r hr₁' ⟨T₁.root_isAncestor hz₁V, hz₁r.symm⟩
            fun u huK' huz₁ ↦ ?_
          rcases Finset.mem_insert.mp huK' with hu_eq | huK
          · exact absurd hu_eq huz₁.2
          · by_cases hur : u = T₁.root
            · subst hur; exact T₁.isAncestor_refl T₁.root_mem
            · exact absurd ((hz₁_sanc u (Finset.mem_erase.mpr ⟨hur, huK⟩)).1.antisymm huz₁.1)
                huz₁.2.symm
      have hdeg1' : (T₁.restrictRooted K₁' hsub₁' hr₁').deg T₁.root = 1 := by
        rw [RootedTree.deg_eq_card_children, hch1, Finset.card_singleton]
      have hdeg2' : (T₂.restrictRooted K₂' hsub₂' hr₂').deg T₂.root = 1 := by
        have h := iso'.deg_eq (by rw [restrictRooted_verts]; exact hr₁')
        have hmr : iso'.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using iso'.map_root
        rw [hmr] at h
        exact h.trans hdeg1'
      have hcost : M'.cost ≤ M.cost := by
        unfold cost
        have her1 : K₁'.erase T₁.root = insert z₁ (M.K₁.erase T₁.root) := by
          ext x; simp only [K₁', Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr ⟨h1, h⟩),
            fun h ↦ h.elim (fun h ↦ ⟨h ▸ hz₁r, Or.inl h⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
        have hzn1 : z₁ ∉ M.K₁.erase T₁.root := fun h ↦ hz₁K (Finset.mem_erase.mp h).2
        have hrel' : M'.relabelCost =
            |T₁.inducedWeight K₁' z₁ - T₂.inducedWeight K₂' z₂| + M.relabelCost := by
          change ∑ v ∈ K₁'.erase T₁.root,
              |T₁.inducedWeight K₁' v - T₂.inducedWeight K₂' (iso'.toFun v)| =
            |T₁.inducedWeight K₁' z₁ - T₂.inducedWeight K₂' z₂| + M.relabelCost
          rw [her1, Finset.sum_insert hzn1]
          have hfz1 : iso'.toFun z₁ = z₂ := by simp [iso', f]
          rw [hfz1]
          congr 1
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
          have hvz : v ≠ z₁ := fun h ↦ hz₁K (h ▸ hvK)
          have hfv : iso'.toFun v = M.iso.toFun v := by
            simp [iso', f, hvz]
          have hfvK : M.iso.toFun v ∈ M.K₂ := by
            simpa [restrictRooted_verts] using
              M.iso.map_mem v (by rw [restrictRooted_verts]; exact hvK)
          have hfvr : M.iso.toFun v ≠ T₂.root := by
            intro h
            have hmr : M.iso.toFun T₁.root = T₂.root := by
              simpa [restrictRooted_root] using M.iso.map_root
            rw [← hmr] at h
            exact (Finset.mem_erase.mp hv).1 (M.iso.injOn (by rw [restrictRooted_verts]; exact hvK)
              (by rw [restrictRooted_verts]; exact M.hr₁) h)
          rw [hfv, EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
            hcan1.1 v hv,
            EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
            hcan2.1 _ (Finset.mem_erase.mpr ⟨hfvr, hfvK⟩)]
        have hw1_nn : 0 ≤ T₁.inducedWeight K₁' z₁ :=
          le_of_lt (T₁.inducedWeight_pos hz₁V hz₁r)
        have hw2_nn : 0 ≤ T₂.inducedWeight K₂' z₂ :=
          le_of_lt (T₂.inducedWeight_pos hz₂V hz₂r)
        have habs : |T₁.inducedWeight K₁' z₁ - T₂.inducedWeight K₂' z₂| ≤
            T₁.inducedWeight K₁' z₁ + T₂.inducedWeight K₂' z₂ := by
          rw [abs_le]; constructor <;> linarith
        change T₁.delCost K₁' + M'.relabelCost + T₂.delCost K₂' ≤
          T₁.delCost M.K₁ + M.relabelCost + T₂.delCost M.K₂
        rw [hrel']
        linarith [hcan1.2.2.2, hcan2.2.2.2]
      exact ⟨M', Or.inr hdeg1', Or.inr hdeg2', hcost⟩

/-! ### Step 2: Repairing inner degrees (`deg(v) ≠ 1` for `v ≠ root`) -/

private theorem canonicalPathSet_erase_deg_one {T : EdgeMergeTree V} {K : Finset V}
    (hsub : K ⊆ T.verts) (hr : T.root ∈ K) {u c : V}
    (huK : u ∈ K) (hur : u ≠ T.root)
    (hch_u : (T.restrictRooted K hsub hr).children u = {c}) :
    (T.canonicalPathSet (K.erase u) c = T.canonicalPathSet K u ∪ T.canonicalPathSet K c) ∧
    (Disjoint (T.canonicalPathSet K u) (T.canonicalPathSet K c)) ∧
    (∀ v ∈ (K.erase u).erase T.root, v ≠ c →
      T.canonicalPathSet (K.erase u) v = T.canonicalPathSet K v) ∧
    T.delCost (K.erase u) = T.delCost K := by
  set K' : Finset V := K.erase u
  have hc_mem : c ∈ (T.restrictRooted K hsub hr).children u := by
    rw [hch_u]; exact Finset.mem_singleton_self c
  have hc_m := RootedTree.mem_children.mp hc_mem
  have hcK : c ∈ K := by rw [restrictRooted_verts] at hc_m; exact hc_m.1
  have hcr : c ≠ T.root := by rw [restrictRooted_root] at hc_m; exact hc_m.2.1
  have hpc : T.parentIn K c = u := by rw [restrictRooted_parent] at hc_m; exact hc_m.2.2
  have huc : T.IsStrictAncestor u c := by
    rw [← hpc]; exact (T.parentIn_spec hr (hsub hcK) hcr).2.1
  have hc_ne_u : c ≠ u := huc.2.symm
  have hcK' : c ∈ K' := Finset.mem_erase.mpr ⟨hc_ne_u, hcK⟩
  have hbelow_u : ∀ v ∈ K, T.IsStrictAncestor u v → T.IsAncestor c v := by
    intro v hvK huv
    have huv_r : (T.restrictRooted K hsub hr).IsStrictAncestor u v :=
      ⟨(T.restrictRooted_isAncestor_iff hsub hr huK hvK).mpr huv.1, huv.2⟩
    obtain ⟨c', hc'_ch, hc'_anc, _⟩ :=
      (T.restrictRooted K hsub hr).exists_unique_child_isAncestor huv_r
    rw [hch_u, Finset.mem_singleton] at hc'_ch
    subst hc'_ch
    exact (T.restrictRooted_isAncestor_iff hsub hr hcK hvK).mp hc'_anc
  have hu_pruned' : T.IsPruned K' u := by
    refine ⟨hsub huK, Finset.notMem_erase u K, ?_⟩
    rw [RootedTree.activeBranchCount_eq_card]
    obtain ⟨cu, hcu_ch, hcu_anc, _⟩ := T.exists_unique_child_isAncestor huc
    have hcu_act : cu ∈ T.activeChildren K' u :=
      RootedTree.mem_activeChildren.mpr ⟨hcu_ch, c, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hcu_anc, hcK'⟩⟩
    have hsub_act : T.activeChildren K' u ⊆ {cu} := by
      intro ch hch
      have hchm := RootedTree.mem_activeChildren.mp hch
      obtain ⟨v, hv⟩ := hchm.2
      have hvm := Finset.mem_inter.mp hv
      have hch_v := RootedTree.mem_descendants.mp hvm.1
      have hvK : v ∈ K := (Finset.mem_erase.mp hvm.2).2
      have hch_ch := RootedTree.mem_children.mp hchm.1
      have huv : T.IsStrictAncestor u v := by
        have h1 : T.IsStrictAncestor u ch := T.isStrictAncestor_iff_parent.mpr
          ⟨hch_ch.1, hch_ch.2.1, by rw [hch_ch.2.2]; exact T.isAncestor_refl (hsub huK)⟩
        exact ⟨h1.1.trans hch_v, fun h ↦ by
          have := h1.depth_lt; have := hch_v.depth_le; rw [← h] at this; omega⟩
      have hcv := hbelow_u v hvK huv
      obtain ⟨c0, _, _, huniq⟩ := T.exists_unique_child_isAncestor huv
      exact Finset.mem_singleton.mpr
        ((huniq ch hchm.1 hch_v).trans (huniq cu hcu_ch (hcu_anc.trans hcv)).symm)
    rw [Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hcu_act),
      Finset.card_singleton]
  have hisPr_ne : ∀ x ≠ u, T.IsPruned K' x ↔ T.IsPruned K x := by
    intro x hxu
    have hx_nmem : x ∉ K' ↔ x ∉ K := by simp [K', Finset.mem_erase, hxu]
    simp only [RootedTree.isPruned_iff, hx_nmem, RootedTree.activeBranchCount_eq_card]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hact : T.activeChildren K' x = T.activeChildren K x := by
      ext ch
      simp only [RootedTree.mem_activeChildren, Finset.nonempty_iff_ne_empty, ne_eq]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        exact he y (Finset.mem_inter.mpr ⟨hym.1, (Finset.mem_erase.mp hym.2).2⟩)
      · intro hne
        by_contra he
        rw [Finset.eq_empty_iff_forall_notMem] at he
        apply hne
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hym := Finset.mem_inter.mp hy
        by_cases hyu : y = u
        · subst hyu
          exact he c (Finset.mem_inter.mpr
            ⟨RootedTree.mem_descendants.mpr ((RootedTree.mem_descendants.mp hym.1).trans huc.1),
              hcK'⟩)
        · exact he y (Finset.mem_inter.mpr ⟨hym.1, Finset.mem_erase.mpr ⟨hyu, hym.2⟩⟩)
    rw [hact]
  have hmid_uc : ∀ x ∈ T.verts, T.IsStrictAncestor u x → T.IsStrictAncestor x c →
      T.IsPruned K x := by
    intro x hxV hux hxc
    have hxK : x ∉ K := by
      intro hxK
      have hcx := hbelow_u x hxK hux
      exact hxc.2 (hxc.1.antisymm hcx)
    obtain ⟨cx, hcx_ch, hcx_anc, _⟩ := T.exists_unique_child_isAncestor hxc
    refine ⟨hxV, hxK, ?_⟩
    rw [RootedTree.activeBranchCount_eq_card]
    have hcx_act : cx ∈ T.activeChildren K x :=
      RootedTree.mem_activeChildren.mpr ⟨hcx_ch, c, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hcx_anc, hcK⟩⟩
    have hsub_act : T.activeChildren K x ⊆ {cx} := by
      intro ch hch
      have hchm := RootedTree.mem_activeChildren.mp hch
      obtain ⟨v, hv⟩ := hchm.2
      have hvm := Finset.mem_inter.mp hv
      have hch_v := RootedTree.mem_descendants.mp hvm.1
      have hch_ch := RootedTree.mem_children.mp hchm.1
      have hxv : T.IsStrictAncestor x v := by
        have h1 : T.IsStrictAncestor x ch := T.isStrictAncestor_iff_parent.mpr
          ⟨hch_ch.1, hch_ch.2.1, by rw [hch_ch.2.2]; exact T.isAncestor_refl hxV⟩
        exact ⟨h1.1.trans hch_v, fun h ↦ by
          have := h1.depth_lt; have := hch_v.depth_le; rw [← h] at this; omega⟩
      have huv : T.IsStrictAncestor u v :=
        ⟨hux.1.trans hxv.1, fun h ↦ by
          have := hux.depth_lt; have := hxv.depth_lt; rw [← h] at this; omega⟩
      have hcv := hbelow_u v hvm.2 huv
      obtain ⟨c0, _, _, huniq⟩ := T.exists_unique_child_isAncestor hxv
      exact Finset.mem_singleton.mpr
        ((huniq ch hchm.1 hch_v).trans (huniq cx hcx_ch (hcx_anc.trans hcv)).symm)
    rw [Finset.Subset.antisymm hsub_act (Finset.singleton_subset_iff.mpr hcx_act),
      Finset.card_singleton]
  have hcan_c : T.canonicalPathSet K' c = T.canonicalPathSet K u ∪ T.canonicalPathSet K c := by
    ext w
    rw [Finset.mem_union, RootedTree.mem_canonicalPathSet, RootedTree.mem_canonicalPathSet,
      RootedTree.mem_canonicalPathSet]
    constructor
    · rintro ⟨hwV, hwr, hwc, hcan⟩
      rcases T.isAncestor_total_of_isAncestor hwc huc.1 with hwu | huw
      · left
        refine ⟨hwV, hwr, hwu, fun x hxV hwx hxu ↦ ?_⟩
        have hxc : T.IsStrictAncestor x c :=
          ⟨hxu.1.trans huc.1, fun h ↦ by
            have := hxu.depth_lt; have := huc.depth_lt; rw [← h] at this; omega⟩
        exact (hisPr_ne x hxu.2).mp (hcan x hxV hwx hxc)
      · by_cases hwu_eq : w = u
        · subst hwu_eq
          exact Or.inl ⟨hwV, hwr, T.isAncestor_refl hwV, fun x _ hwx hxu ↦
            absurd (hwx.antisymm hxu.1) hxu.2.symm⟩
        · right
          refine ⟨hwV, hwr, hwc, fun x hxV hwx hxc ↦ ?_⟩
          have hxu : x ≠ u := by
            rintro rfl
            exact hwu_eq (huw.antisymm hwx).symm
          exact (hisPr_ne x hxu).mp (hcan x hxV hwx hxc)
    · rintro (⟨hwV, hwr, hwu, hcan⟩ | ⟨hwV, hwr, hwc, hcan⟩)
      · refine ⟨hwV, hwr, hwu.trans huc.1, fun x hxV hwx hxc ↦ ?_⟩
        by_cases hxu : x = u
        · subst hxu; exact hu_pruned'
        · rcases T.isAncestor_total_of_isAncestor huc.1 hxc.1 with hu_le_x | hx_le_u
          · exact (hisPr_ne x hxu).mpr (hmid_uc x hxV ⟨hu_le_x, Ne.symm hxu⟩ hxc)
          · exact (hisPr_ne x hxu).mpr (hcan x hxV hwx ⟨hx_le_u, hxu⟩)
      · refine ⟨hwV, hwr, hwc, fun x hxV hwx hxc ↦ ?_⟩
        have hxu : x ≠ u := by
          intro hxu_eq
          rw [hxu_eq] at hwx
          exact (hcan u (hsub huK) hwx huc).2.1 huK
        exact (hisPr_ne x hxu).mpr (hcan x hxV hwx hxc)
  have hdisj : Disjoint (T.canonicalPathSet K u) (T.canonicalPathSet K c) :=
    T.canonicalPathSet_disjoint huK hcK hc_ne_u.symm
  have hcan_other : ∀ v ∈ K'.erase T.root, v ≠ c →
      T.canonicalPathSet K' v = T.canonicalPathSet K v := by
    intro v hv hvc
    have hvm := Finset.mem_erase.mp hv
    have hvK : v ∈ K := (Finset.mem_erase.mp hvm.2).2
    ext w
    constructor
    · intro hw
      obtain ⟨hwV, hwr, hwv, hmid⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      by_cases hxu : x = u
      · subst hxu
        have hcv := hbelow_u v hvK hxv
        have hcv_s : T.IsStrictAncestor c v := ⟨hcv, hvc.symm⟩
        have hwc : T.IsAncestor w c := hwx.trans huc.1
        exact absurd (hmid c (hsub hcK) hwc hcv_s).2.1 (fun hn ↦ hn hcK')
      · exact (hisPr_ne x hxu).mp (hmid x hxV hwx hxv)
    · intro hw
      obtain ⟨hwV, hwr, hwv, hmid⟩ := RootedTree.mem_canonicalPathSet.mp hw
      refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
      by_cases hxu : x = u
      · rw [hxu] at hwx hxv
        exact absurd (hmid u (hsub huK) hwx hxv).2.1 (fun hn ↦ hn huK)
      · exact (hisPr_ne x hxu).mpr (hmid x hxV hwx hxv)
  have hdel : T.delCost K' = T.delCost K := by
    rw [EdgeMergeTree.delCost_eq_sub, EdgeMergeTree.delCost_eq_sub]
    congr 1
    have hker : K'.erase T.root = insert c (((K.erase T.root).erase u).erase c) := by
      ext x; simp only [K', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, hxu, hxK⟩
        by_cases hxc : x = c
        · exact Or.inl hxc
        · exact Or.inr ⟨hxc, hxu, hxr, hxK⟩
      · rintro (rfl | ⟨_, hxu, hxr, hxK⟩)
        · exact ⟨hcr, hc_ne_u, hcK⟩
        · exact ⟨hxr, hxu, hxK⟩
    have hker0 : K.erase T.root = insert u (insert c (((K.erase T.root).erase u).erase c)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, hxK⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxc : x = c
          · exact Or.inr (Or.inl hxc)
          · exact Or.inr (Or.inr ⟨hxc, hxu, hxr, hxK⟩)
      · rintro (rfl | rfl | ⟨_, _, hxr, hxK⟩)
        · exact ⟨hur, huK⟩
        · exact ⟨hcr, hcK⟩
        · exact ⟨hxr, hxK⟩
    have hsum1 : ∑ v ∈ K'.erase T.root, T.inducedWeight K' v =
        T.inducedWeight K' c +
          ∑ v ∈ ((K.erase T.root).erase u).erase c, T.inducedWeight K' v := by
      conv_lhs => rw [hker]
      rw [Finset.sum_insert (by simp)]
    have hsum2 : ∑ v ∈ K.erase T.root, T.inducedWeight K v =
        T.inducedWeight K u + T.inducedWeight K c +
          ∑ v ∈ ((K.erase T.root).erase u).erase c, T.inducedWeight K v := by
      conv_lhs => rw [hker0]
      rw [Finset.sum_insert (by simp [hc_ne_u.symm]), Finset.sum_insert (by simp), add_assoc]
    have hwc : T.inducedWeight K' c = T.inducedWeight K u + T.inducedWeight K c := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        EdgeMergeTree.inducedWeight_eq_sum, hcan_c, Finset.sum_union hdisj]
    have hrest : ∑ v ∈ ((K.erase T.root).erase u).erase c, T.inducedWeight K' v =
        ∑ v ∈ ((K.erase T.root).erase u).erase c, T.inducedWeight K v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : v ∈ K'.erase T.root := by
        simp only [Finset.mem_erase, K'] at hv ⊢; exact ⟨hv.2.2.1, hv.2.1, hv.2.2.2⟩
      have hv2 : v ≠ c := (Finset.mem_erase.mp hv).1
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        hcan_other v hv1 hv2]
    linarith
  exact ⟨hcan_c, hdisj, hcan_other, hdel⟩

/-- Remove a single degree-`1` non-root vertex `u ∈ M.K₁` (and `M.iso.toFun u ∈ M.K₂`),
preserving `root_deg` and never increasing `cost`. -/
private theorem eraseDegOneStep {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂)
    (hroot1 : M.K₁.card = 1 ∨ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1)
    (_hroot2 : M.K₂.card = 1 ∨ (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root = 1)
    {u : V} (huK : u ∈ M.K₁) (hur : u ≠ T₁.root)
    (hdeg : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg u = 1) :
    ∃ M' : RawMapping T₁ T₂,
      M'.K₁.card < M.K₁.card ∧
      (M'.K₁.card = 1 ∨ (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg T₁.root = 1) ∧
      (M'.K₂.card = 1 ∨ (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg T₂.root = 1) ∧
      M'.cost ≤ M.cost := by
  classical
  rw [RootedTree.deg_eq_card_children] at hdeg
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdeg
  let u' := M.iso.toFun u
  let c' := M.iso.toFun c
  have hu'K : u' ∈ M.K₂ := by
    simpa [restrictRooted_verts] using M.iso.map_mem u (by rw [restrictRooted_verts]; exact huK)
  have hu'r : u' ≠ T₂.root := by
    intro h
    have hmr : M.iso.toFun T₁.root = T₂.root := by
      simpa [restrictRooted_root] using M.iso.map_root
    rw [← hmr] at h
    exact hur (M.iso.injOn (by rw [restrictRooted_verts]; exact huK)
      (by rw [restrictRooted_verts]; exact M.hr₁) h)
  have hc_mem : c ∈ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).children u := by
    rw [hc]; exact Finset.mem_singleton_self c
  have hcK : c ∈ M.K₁ := by
    rw [RootedTree.mem_children, restrictRooted_verts] at hc_mem; exact hc_mem.1
  have hcr : c ≠ T₁.root := by
    rw [RootedTree.mem_children, restrictRooted_root] at hc_mem; exact hc_mem.2.1
  have hpc : T₁.parentIn M.K₁ c = u := by
    rw [RootedTree.mem_children, restrictRooted_parent] at hc_mem; exact hc_mem.2.2
  have hc'K : c' ∈ M.K₂ := by
    simpa [restrictRooted_verts] using M.iso.map_mem c (by rw [restrictRooted_verts]; exact hcK)
  have hc'r : c' ≠ T₂.root := by
    intro h
    have hmr : M.iso.toFun T₁.root = T₂.root := by
      simpa [restrictRooted_root] using M.iso.map_root
    rw [← hmr] at h
    exact hcr (M.iso.injOn (by rw [restrictRooted_verts]; exact hcK)
      (by rw [restrictRooted_verts]; exact M.hr₁) h)
  have hch_u' : (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).children u' = {c'} := by
    ext y
    rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
      restrictRooted_parent, Finset.mem_singleton]
    constructor
    · rintro ⟨hyK, hyr, hpy⟩
      have hgyK : M.iso.invFun y ∈ M.K₁ := by
        simpa [restrictRooted_verts] using
          M.iso.inv_mem y (by rw [restrictRooted_verts]; exact hyK)
      have hgyr : M.iso.invFun y ≠ T₁.root := by
        intro h
        have := congrArg M.iso.toFun h
        rw [M.iso.right_inv y (by rw [restrictRooted_verts]; exact hyK)] at this
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using M.iso.map_root
        rw [hmr] at this
        exact hyr this
      have hpgy : T₁.parentIn M.K₁ (M.iso.invFun y) = u := by
        have hmp := M.iso.map_parent (M.iso.invFun y) (by rw [restrictRooted_verts]; exact hgyK)
        rw [restrictRooted_parent, restrictRooted_parent,
          M.iso.right_inv y (by rw [restrictRooted_verts]; exact hyK), hpy] at hmp
        have hcomp := congrArg M.iso.invFun hmp
        have hp_mem : T₁.parentIn M.K₁ (M.iso.invFun y) ∈
            (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).verts := by
          rw [← T₁.restrictRooted_parent M.K₁ M.hsub₁ M.hr₁]
          exact (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).parent_mem _
            (by rw [restrictRooted_verts]; exact hgyK)
        rw [M.iso.left_inv _ hp_mem,
          M.iso.left_inv u (by rw [restrictRooted_verts]; exact huK)] at hcomp
        exact hcomp
      have hmem1 : M.iso.invFun y ∈ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).children u :=
        RootedTree.mem_children.mpr ⟨by rw [restrictRooted_verts]; exact hgyK,
          by rw [restrictRooted_root]; exact hgyr,
          by rw [restrictRooted_parent]; exact hpgy⟩
      rw [hc, Finset.mem_singleton] at hmem1
      have hcomp := congrArg M.iso.toFun hmem1
      rwa [M.iso.right_inv y (by rw [restrictRooted_verts]; exact hyK)] at hcomp
    · intro hy_eq
      rw [hy_eq]
      refine ⟨hc'K, hc'r, ?_⟩
      have hmp := M.iso.map_parent c (by rw [restrictRooted_verts]; exact hcK)
      rw [restrictRooted_parent, restrictRooted_parent, hpc] at hmp
      exact hmp.symm
  let K₁' := M.K₁.erase u
  let K₂' := M.K₂.erase u'
  have hsub₁' : K₁' ⊆ T₁.verts := Finset.Subset.trans (Finset.erase_subset _ _) M.hsub₁
  have hsub₂' : K₂' ⊆ T₂.verts := Finset.Subset.trans (Finset.erase_subset _ _) M.hsub₂
  have hr₁' : T₁.root ∈ K₁' := Finset.mem_erase.mpr ⟨hur.symm, M.hr₁⟩
  have hr₂' : T₂.root ∈ K₂' := Finset.mem_erase.mpr ⟨hu'r.symm, M.hr₂⟩
  have hc_ne_u : c ≠ u := by
    intro hcu
    exact (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).parent_ne_self
      (by rw [restrictRooted_verts]; exact hcK) (by rw [restrictRooted_root]; exact hcr)
      (by rw [restrictRooted_parent, hpc, hcu])
  have hc'_ne_u' : c' ≠ u' := fun h ↦
    hc_ne_u (M.iso.injOn (by rw [restrictRooted_verts]; exact hcK)
      (by rw [restrictRooted_verts]; exact huK) h)
  have hcK' : c ∈ K₁' := Finset.mem_erase.mpr ⟨hc_ne_u, hcK⟩
  let iso' : TreeIso (T₁.restrictRooted K₁' hsub₁' hr₁')
      (T₂.restrictRooted K₂' hsub₂' hr₂') := by
    refine TreeIso.ofIsAncestorIff M.iso.toFun M.iso.invFun ?_ ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [restrictRooted_verts] at hv ⊢
      have hvm := Finset.mem_erase.mp hv
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        exact hvm.1 (M.iso.injOn (by rw [restrictRooted_verts]; exact hvm.2)
          (by rw [restrictRooted_verts]; exact huK) h)
      · simpa [restrictRooted_verts] using
          M.iso.map_mem v (by rw [restrictRooted_verts]; exact hvm.2)
    · intro w hw
      rw [restrictRooted_verts] at hw ⊢
      have hwm := Finset.mem_erase.mp hw
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        have := congrArg M.iso.toFun h
        rw [M.iso.right_inv w (by rw [restrictRooted_verts]; exact hwm.2)] at this
        exact hwm.1 this
      · simpa [restrictRooted_verts] using
          M.iso.inv_mem w (by rw [restrictRooted_verts]; exact hwm.2)
    · intro v hv
      rw [restrictRooted_verts] at hv
      exact M.iso.left_inv v (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hv).2)
    · intro w hw
      rw [restrictRooted_verts] at hw
      exact M.iso.right_inv w (by rw [restrictRooted_verts]; exact (Finset.mem_erase.mp hw).2)
    · simpa [restrictRooted_root] using M.iso.map_root
    · intro x hx y hy
      rw [restrictRooted_verts] at hx hy
      have hxK := (Finset.mem_erase.mp hx).2
      have hyK := (Finset.mem_erase.mp hy).2
      have hfxK : M.iso.toFun x ∈ M.K₂ := by
        simpa [restrictRooted_verts] using
          M.iso.map_mem x (by rw [restrictRooted_verts]; exact hxK)
      have hfyK : M.iso.toFun y ∈ M.K₂ := by
        simpa [restrictRooted_verts] using
          M.iso.map_mem y (by rw [restrictRooted_verts]; exact hyK)
      have hfxK' : M.iso.toFun x ∈ K₂' :=
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1
          (M.iso.injOn (by rw [restrictRooted_verts]; exact hxK)
            (by rw [restrictRooted_verts]; exact huK) h), hfxK⟩
      have hfyK' : M.iso.toFun y ∈ K₂' :=
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1
          (M.iso.injOn (by rw [restrictRooted_verts]; exact hyK)
            (by rw [restrictRooted_verts]; exact huK) h), hfyK⟩
      rw [T₂.restrictRooted_isAncestor_iff hsub₂' hr₂' hfxK' hfyK',
        T₁.restrictRooted_isAncestor_iff hsub₁' hr₁' hx hy,
        ← T₂.restrictRooted_isAncestor_iff M.hsub₂ M.hr₂ hfxK hfyK,
        ← T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hxK hyK]
      exact M.iso.map_isAncestor_iff (by rw [restrictRooted_verts]; exact hxK)
        (by rw [restrictRooted_verts]; exact hyK)
  let M' : RawMapping T₁ T₂ :=
    { K₁ := K₁', K₂ := K₂', hsub₁ := hsub₁', hsub₂ := hsub₂', hr₁ := hr₁', hr₂ := hr₂',
      iso := iso' }
  have hcard_lt : M'.K₁.card < M.K₁.card := Finset.card_erase_lt_of_mem huK
  have hroot1' : M'.K₁.card = 1 ∨ (T₁.restrictRooted K₁' hsub₁' hr₁').deg T₁.root = 1 := by
    have hdeg1_orig : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1 := by
      rcases hroot1 with h1 | h1
      · exfalso
        have h1_lt : 1 < M.K₁.card := Finset.one_lt_card.mpr ⟨T₁.root, M.hr₁, u, huK, hur.symm⟩
        omega
      · exact h1
    rw [RootedTree.deg_eq_card_children] at hdeg1_orig
    obtain ⟨r_ch, hr_ch⟩ := Finset.card_eq_one.mp hdeg1_orig
    have hr_ch_mem : r_ch ∈ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).children T₁.root := by
      rw [hr_ch]; exact Finset.mem_singleton_self _
    have hr_ch_m := RootedTree.mem_children.mp hr_ch_mem
    have hr_chK : r_ch ∈ M.K₁ := by rw [restrictRooted_verts] at hr_ch_m; exact hr_ch_m.1
    have hr_chr : r_ch ≠ T₁.root := by rw [restrictRooted_root] at hr_ch_m; exact hr_ch_m.2.1
    have htop_anc : ∀ v ∈ M.K₁, v ≠ T₁.root → T₁.IsAncestor r_ch v := by
      intro v hvK hvr
      have hrv : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsStrictAncestor T₁.root v :=
        ⟨(T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ M.hr₁ hvK).mpr
          (T₁.root_isAncestor (M.hsub₁ hvK)), hvr.symm⟩
      obtain ⟨ch, hch_ch, hch_anc, _⟩ :=
        (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).exists_unique_child_isAncestor hrv
      rw [hr_ch, Finset.mem_singleton] at hch_ch
      subst hch_ch
      exact (T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hr_chK hvK).mp hch_anc
    right
    by_cases hru : r_ch = u
    · subst hru
      have hch_eq : (T₁.restrictRooted K₁' hsub₁' hr₁').children T₁.root = {c} := by
        ext v
        rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
          restrictRooted_parent, Finset.mem_singleton]
        constructor
        · rintro ⟨hvK', hvr, hpv⟩
          have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvK').2
          have hvu : v ≠ r_ch := (Finset.mem_erase.mp hvK').1
          have huv : T₁.IsStrictAncestor r_ch v := ⟨htop_anc v hvK hvr, hvu.symm⟩
          have huv_r : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsStrictAncestor r_ch v :=
            ⟨(T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ huK hvK).mpr huv.1, hvu.symm⟩
          obtain ⟨ch, hch_ch, hch_anc, _⟩ :=
            (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).exists_unique_child_isAncestor huv_r
          rw [hc, Finset.mem_singleton] at hch_ch
          rw [hch_ch] at hch_anc
          have hcv : T₁.IsAncestor c v :=
            (T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hcK hvK).mp hch_anc
          by_contra hvc
          have hcv_s : T₁.IsStrictAncestor c v := ⟨hcv, Ne.symm hvc⟩
          have hanc := (T₁.parentIn_spec hr₁' (hsub₁' hvK') hvr).2.2 c hcK' hcv_s
          rw [hpv] at hanc
          exact hcr (T₁.root_isAncestor (hsub₁' hcK') |>.antisymm hanc).symm
        · intro hv_eq
          rw [hv_eq]
          refine ⟨hcK', hcr, T₁.parentIn_eq_of_spec hr₁' (hsub₁' hcK') hcr hr₁'
            ⟨T₁.root_isAncestor (hsub₁' hcK'), hcr.symm⟩ fun x hxK' hxc ↦ ?_⟩
          by_cases hxr : x = T₁.root
          · subst hxr; exact T₁.isAncestor_refl T₁.root_mem
          · exfalso
            have hxK := (Finset.mem_erase.mp hxK').2
            have hxu := (Finset.mem_erase.mp hxK').1
            have hux : T₁.IsStrictAncestor r_ch x := ⟨htop_anc x hxK hxr, hxu.symm⟩
            have hux_r : (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).IsStrictAncestor r_ch x :=
              ⟨(T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ huK hxK).mpr hux.1, hxu.symm⟩
            obtain ⟨ch, hch_ch, hch_anc, _⟩ :=
              (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).exists_unique_child_isAncestor hux_r
            rw [hc, Finset.mem_singleton] at hch_ch
            rw [hch_ch] at hch_anc
            have hcx : T₁.IsAncestor c x :=
              (T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hcK hxK).mp hch_anc
            exact hxc.2 (hxc.1.antisymm hcx)
      rw [RootedTree.deg_eq_card_children, hch_eq, Finset.card_singleton]
    · have hr_chK' : r_ch ∈ K₁' := Finset.mem_erase.mpr ⟨hru, hr_chK⟩
      have hch_eq : (T₁.restrictRooted K₁' hsub₁' hr₁').children T₁.root = {r_ch} := by
        ext v
        rw [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
          restrictRooted_parent, Finset.mem_singleton]
        constructor
        · rintro ⟨hvK', hvr, hpv⟩
          have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvK').2
          have hrv := htop_anc v hvK hvr
          by_contra hv_ne
          have hrv_s : T₁.IsStrictAncestor r_ch v := ⟨hrv, Ne.symm hv_ne⟩
          have hanc := (T₁.parentIn_spec hr₁' (hsub₁' hvK') hvr).2.2 r_ch hr_chK' hrv_s
          rw [hpv] at hanc
          exact hr_chr (T₁.root_isAncestor (hsub₁' hr_chK') |>.antisymm hanc).symm
        · intro hv_eq
          rw [hv_eq]
          refine ⟨hr_chK', hr_chr, T₁.parentIn_eq_of_spec hr₁' (hsub₁' hr_chK') hr_chr hr₁'
            ⟨T₁.root_isAncestor (hsub₁' hr_chK'), hr_chr.symm⟩ fun x hxK' hxrch ↦ ?_⟩
          by_cases hxr : x = T₁.root
          · subst hxr; exact T₁.isAncestor_refl T₁.root_mem
          · exfalso
            have hxK := (Finset.mem_erase.mp hxK').2
            exact hxrch.2 (hxrch.1.antisymm (htop_anc x hxK hxr))
      rw [RootedTree.deg_eq_card_children, hch_eq, Finset.card_singleton]
  have hroot2' : M'.K₂.card = 1 ∨ (T₂.restrictRooted K₂' hsub₂' hr₂').deg T₂.root = 1 := by
    have hdeg_eq : (T₁.restrictRooted K₁' hsub₁' hr₁').deg T₁.root =
        (T₂.restrictRooted K₂' hsub₂' hr₂').deg T₂.root := by
      have h := iso'.deg_eq (by rw [restrictRooted_verts]; exact hr₁')
      have hmr : iso'.toFun T₁.root = T₂.root := by
        simpa [restrictRooted_root] using iso'.map_root
      rw [hmr] at h; exact h.symm
    rcases hroot1' with h1 | h1
    · left
      have hcard_eq' : M'.K₁.card = M'.K₂.card := by
        simpa only [restrictRooted_verts] using iso'.card_verts_eq
      exact hcard_eq'.symm.trans h1
    · right; exact hdeg_eq.symm.trans h1
  have hcan1 := canonicalPathSet_erase_deg_one M.hsub₁ M.hr₁ huK hur hc
  have hcan2 := canonicalPathSet_erase_deg_one M.hsub₂ M.hr₂ hu'K hu'r hch_u'
  have hcost : M'.cost ≤ M.cost := by
    unfold cost relabelCost
    rw [hcan1.2.2.2, hcan2.2.2.2]
    have hker1 : K₁'.erase T₁.root = insert c (((M.K₁.erase T₁.root).erase u).erase c) := by
      ext x; simp only [K₁', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, hxu, hxK⟩
        by_cases hxc : x = c
        · exact Or.inl hxc
        · exact Or.inr ⟨hxc, hxu, hxr, hxK⟩
      · rintro (rfl | ⟨_, hxu, hxr, hxK⟩)
        · exact ⟨hcr, hc_ne_u, hcK⟩
        · exact ⟨hxr, hxu, hxK⟩
    have hker0 : M.K₁.erase T₁.root =
        insert u (insert c (((M.K₁.erase T₁.root).erase u).erase c)) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxr, hxK⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxc : x = c
          · exact Or.inr (Or.inl hxc)
          · exact Or.inr (Or.inr ⟨hxc, hxu, hxr, hxK⟩)
      · rintro (rfl | rfl | ⟨_, _, hxr, hxK⟩)
        · exact ⟨hur, huK⟩
        · exact ⟨hcr, hcK⟩
        · exact ⟨hxr, hxK⟩
    change T₁.delCost M.K₁ +
        (∑ v ∈ K₁'.erase T₁.root,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight K₂' (iso'.toFun v)|) +
        T₂.delCost M.K₂ ≤
      T₁.delCost M.K₁ +
        (∑ v ∈ M.K₁.erase T₁.root,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) +
        T₂.delCost M.K₂
    have hs1 : ∑ v ∈ K₁'.erase T₁.root,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight K₂' (iso'.toFun v)| =
        |T₁.inducedWeight K₁' c - T₂.inducedWeight K₂' (iso'.toFun c)| +
          ∑ v ∈ ((M.K₁.erase T₁.root).erase u).erase c,
            |T₁.inducedWeight K₁' v - T₂.inducedWeight K₂' (iso'.toFun v)| := by
      conv_lhs => rw [hker1]
      rw [Finset.sum_insert (by simp)]
    have hs0 : ∑ v ∈ M.K₁.erase T₁.root,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| =
        |T₁.inducedWeight M.K₁ u - T₂.inducedWeight M.K₂ u'| +
          (|T₁.inducedWeight M.K₁ c - T₂.inducedWeight M.K₂ c'| +
            ∑ v ∈ ((M.K₁.erase T₁.root).erase u).erase c,
              |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) := by
      conv_lhs => rw [hker0]
      rw [Finset.sum_insert (by simp [hc_ne_u.symm]), Finset.sum_insert (by simp)]
    have hrest : ∑ v ∈ ((M.K₁.erase T₁.root).erase u).erase c,
          |T₁.inducedWeight K₁' v - T₂.inducedWeight K₂' (iso'.toFun v)| =
        ∑ v ∈ ((M.K₁.erase T₁.root).erase u).erase c,
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : v ∈ K₁'.erase T₁.root := by
        simp only [Finset.mem_erase, K₁'] at hv ⊢; exact ⟨hv.2.2.1, hv.2.1, hv.2.2.2⟩
      have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
      have hfv_eq : iso'.toFun v = M.iso.toFun v := rfl
      have hvK : v ∈ M.K₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
      have hfvK : M.iso.toFun v ∈ M.K₂ := by
        simpa [restrictRooted_verts] using
          M.iso.map_mem v (by rw [restrictRooted_verts]; exact hvK)
      have hfvu' : M.iso.toFun v ≠ u' := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          (M.iso.injOn (by rw [restrictRooted_verts]; exact hvK)
            (by rw [restrictRooted_verts]; exact huK) h)
      have hfvc' : M.iso.toFun v ≠ c' := fun h ↦
        hvc (M.iso.injOn (by rw [restrictRooted_verts]; exact hvK)
          (by rw [restrictRooted_verts]; exact hcK) h)
      have hfvr : M.iso.toFun v ≠ T₂.root := by
        intro h
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using M.iso.map_root
        rw [← hmr] at h
        exact (Finset.mem_erase.mp hv1).1 (M.iso.injOn (by rw [restrictRooted_verts]; exact hvK)
          (by rw [restrictRooted_verts]; exact M.hr₁) h)
      have hfv_er' : M.iso.toFun v ∈ K₂'.erase T₂.root :=
        Finset.mem_erase.mpr ⟨hfvr, Finset.mem_erase.mpr ⟨hfvu', hfvK⟩⟩
      rw [hfv_eq, EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        hcan1.2.2.1 v hv1 hvc, EdgeMergeTree.inducedWeight_eq_sum,
        EdgeMergeTree.inducedWeight_eq_sum, hcan2.2.2.1 _ hfv_er' hfvc']
    have hw1c : T₁.inducedWeight K₁' c =
        T₁.inducedWeight M.K₁ u + T₁.inducedWeight M.K₁ c := by
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        EdgeMergeTree.inducedWeight_eq_sum, hcan1.1, Finset.sum_union hcan1.2.1]
    have hw2c : T₂.inducedWeight K₂' (iso'.toFun c) =
        T₂.inducedWeight M.K₂ u' + T₂.inducedWeight M.K₂ c' := by
      change T₂.inducedWeight K₂' c' = T₂.inducedWeight M.K₂ u' + T₂.inducedWeight M.K₂ c'
      rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum,
        EdgeMergeTree.inducedWeight_eq_sum, hcan2.1, Finset.sum_union hcan2.2.1]
    have htri : |T₁.inducedWeight M.K₁ u + T₁.inducedWeight M.K₁ c -
          (T₂.inducedWeight M.K₂ u' + T₂.inducedWeight M.K₂ c')| ≤
        |T₁.inducedWeight M.K₁ u - T₂.inducedWeight M.K₂ u'| +
          |T₁.inducedWeight M.K₁ c - T₂.inducedWeight M.K₂ c'| := by
      calc |T₁.inducedWeight M.K₁ u + T₁.inducedWeight M.K₁ c -
              (T₂.inducedWeight M.K₂ u' + T₂.inducedWeight M.K₂ c')|
          = |(T₁.inducedWeight M.K₁ u - T₂.inducedWeight M.K₂ u') +
              (T₁.inducedWeight M.K₁ c - T₂.inducedWeight M.K₂ c')| := by ring_nf
        _ ≤ |T₁.inducedWeight M.K₁ u - T₂.inducedWeight M.K₂ u'| +
              |T₁.inducedWeight M.K₁ c - T₂.inducedWeight M.K₂ c'| := abs_add_le _ _
    rw [hs1, hs0, hrest, hw1c, hw2c]
    linarith
  exact ⟨M', hcard_lt, hroot1', hroot2', hcost⟩

/-- Iteratively eliminate all degree-`1` non-root vertices from `M`, preserving `root_deg` and
never increasing `cost`. -/
theorem repairInnerDeg {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂)
    (hroot1 : M.K₁.card = 1 ∨ (T₁.restrictRooted M.K₁ M.hsub₁ M.hr₁).deg T₁.root = 1)
    (hroot2 : M.K₂.card = 1 ∨ (T₂.restrictRooted M.K₂ M.hsub₂ M.hr₂).deg T₂.root = 1) :
    ∃ M' : RawMapping T₁ T₂,
      (M'.K₁.card = 1 ∨ (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg T₁.root = 1) ∧
      (M'.K₂.card = 1 ∨ (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg T₂.root = 1) ∧
      (∀ u ∈ M'.K₁, u ≠ T₁.root → (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg u ≠ 1) ∧
      (∀ v ∈ M'.K₂, v ≠ T₂.root → (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg v ≠ 1) ∧
      M'.cost ≤ M.cost := by
  classical
  have main : ∀ n : ℕ, ∀ M₀ : RawMapping T₁ T₂, M₀.K₁.card = n →
      (M₀.K₁.card = 1 ∨ (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).deg T₁.root = 1) →
      (M₀.K₂.card = 1 ∨ (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).deg T₂.root = 1) →
      ∃ M' : RawMapping T₁ T₂,
        (M'.K₁.card = 1 ∨ (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg T₁.root = 1) ∧
        (M'.K₂.card = 1 ∨ (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg T₂.root = 1) ∧
        (∀ u ∈ M'.K₁, u ≠ T₁.root → (T₁.restrictRooted M'.K₁ M'.hsub₁ M'.hr₁).deg u ≠ 1) ∧
        (∀ v ∈ M'.K₂, v ≠ T₂.root → (T₂.restrictRooted M'.K₂ M'.hsub₂ M'.hr₂).deg v ≠ 1) ∧
        M'.cost ≤ M₀.cost := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M₀ hcard_n hr1 hr2
      by_cases hex : ∃ u ∈ M₀.K₁.erase T₁.root,
          (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).deg u = 1
      · obtain ⟨u, hu_er, hdeg⟩ := hex
        have hur : u ≠ T₁.root := (Finset.mem_erase.mp hu_er).1
        have huK : u ∈ M₀.K₁ := (Finset.mem_erase.mp hu_er).2
        obtain ⟨M₁, hlt, hr1', hr2', hle1⟩ := eraseDegOneStep M₀ hr1 hr2 huK hur hdeg
        obtain ⟨M', hr1'', hr2'', hi1, hi2, hle2⟩ :=
          ih M₁.K₁.card (hcard_n ▸ hlt) M₁ rfl hr1' hr2'
        exact ⟨M', hr1'', hr2'', hi1, hi2, hle2.trans hle1⟩
      · push Not at hex
        have hinner1 : ∀ u ∈ M₀.K₁, u ≠ T₁.root →
            (T₁.restrictRooted M₀.K₁ M₀.hsub₁ M₀.hr₁).deg u ≠ 1 :=
          fun u huK hur ↦ hex u (Finset.mem_erase.mpr ⟨hur, huK⟩)
        have hinner2 : ∀ v ∈ M₀.K₂, v ≠ T₂.root →
            (T₂.restrictRooted M₀.K₂ M₀.hsub₂ M₀.hr₂).deg v ≠ 1 := by
          intro v hvK hvr
          have hgvK : M₀.iso.invFun v ∈ M₀.K₁ := by
            simpa [restrictRooted_verts] using
              M₀.iso.inv_mem v (by rw [restrictRooted_verts]; exact hvK)
          have hgvr : M₀.iso.invFun v ≠ T₁.root := by
            intro h
            have := congrArg M₀.iso.toFun h
            rw [M₀.iso.right_inv v (by rw [restrictRooted_verts]; exact hvK)] at this
            have hmr : M₀.iso.toFun T₁.root = T₂.root := by
              simpa [restrictRooted_root] using M₀.iso.map_root
            rw [hmr] at this
            exact hvr this
          have hdeg := M₀.iso.deg_eq (by rw [restrictRooted_verts]; exact hgvK)
          rw [M₀.iso.right_inv v (by rw [restrictRooted_verts]; exact hvK)] at hdeg
          rw [hdeg]
          exact hinner1 _ hgvK hgvr
        exact ⟨M₀, hr1, hr2, hinner1, hinner2, le_rfl⟩
  exact main M.K₁.card M rfl hroot1 hroot2

end RawMapping

end Papers.arxiv_2308_08484
