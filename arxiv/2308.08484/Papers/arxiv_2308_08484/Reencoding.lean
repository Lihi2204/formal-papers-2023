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

public import Papers.arxiv_2308_08484.ReencodingTrees
import Papers.arxiv_2308_08484.RawMappingNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reencoding Lower Bounds

Formalizes both the unrestricted 3-part reencoding lower bound (Parts 1–3 of `main.tex:604-611`,
requiring no assumption on `s₁, s₂`) and the mapped-upper-endpoint 4-part reencoding lower bound
(`main.tex:603-615`) in recursive `mapDist` / `editDist` and persistence-difference forms.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem mapped_edge_props {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {e₁ : V} {e₂ : W}
    (he₁ : e₁ ∈ M.K₁.erase T₁.root) (he₂_eq : M.iso.toFun e₁ = e₂) :
    e₁ ∈ M.K₁ ∧ e₁ ∈ T₁.verts ∧ e₁ ≠ T₁.root ∧
      e₂ ∈ M.K₂ ∧ e₂ ∈ T₂.verts ∧ e₂ ≠ T₂.root := by
  have he₁K : e₁ ∈ M.K₁ := (Finset.mem_erase.mp he₁).2
  have he₁r : e₁ ≠ T₁.root := (Finset.mem_erase.mp he₁).1
  have he₂K : e₂ ∈ M.K₂ := he₂_eq ▸ M.map_mem_right he₁K
  exact ⟨he₁K, M.hK₁.subset he₁K, he₁r, he₂K, M.hK₂.subset he₂K,
    he₂_eq ▸ M.map_ne_root_right he₁K he₁r⟩

private theorem subtree_lower_bound_aux {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {e₁ : V} {e₂ : W}
    (he₁ : e₁ ∈ M.K₁.erase T₁.root) (he₂_eq : M.iso.toFun e₁ = e₂) :
    let K₁_below := (M.K₁.erase T₁.root).filter fun v ↦ T₁.IsStrictAncestor e₁ v
    mapDist (T₁.subtreeTree e₁ (M.hK₁.subset (Finset.mem_erase.mp he₁).2)
        (Finset.mem_erase.mp he₁).1)
      (T₂.subtreeTree e₂ (M.hK₂.subset (he₂_eq ▸ M.map_mem_right (Finset.mem_erase.mp he₁).2))
        (he₂_eq ▸ M.map_ne_root_right (Finset.mem_erase.mp he₁).2
          (Finset.mem_erase.mp he₁).1)) ≤
      T₁.edgeSetWeight (((T₁.descendants e₁).erase e₁) \ T₁.coveredEdges M.K₁) +
        ∑ v ∈ K₁_below, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| +
        T₂.edgeSetWeight (((T₂.descendants e₂).erase e₂) \ T₂.coveredEdges M.K₂) := by
  intro K₁_below
  obtain ⟨he₁K, he₁V, he₁r, he₂K, he₂V, he₂r⟩ := mapped_edge_props M he₁ he₂_eq
  let K₂_below := (M.K₂.erase T₂.root).filter fun w ↦ T₂.IsStrictAncestor e₂ w
  let K₁_sub : Finset (Option V) := insert none (insert (some e₁) (K₁_below.image some))
  let K₂_sub : Finset (Option W) := insert none (insert (some e₂) (K₂_below.image some))
  obtain ⟨hsub₁, hr₁, ⟨_, hind_e₁⟩, hcan₁, hdel₁⟩ :=
    T₁.subtree_proj_props M.hK₁.root_mem he₁K he₁V he₁r
  obtain ⟨hsub₂, hr₂, ⟨_, hind_e₂⟩, hcan₂, hdel₂⟩ :=
    T₂.subtree_proj_props M.hK₂.root_mem he₂K he₂V he₂r
  let f : Option V → Option W := Option.map M.iso.toFun
  let g : Option W → Option V := Option.map M.iso.invFun
  have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
  have hbelow_bij : ∀ v ∈ K₁_below, M.iso.toFun v ∈ K₂_below := by
    intro v hv
    have hvm := Finset.mem_filter.mp hv
    have hver := Finset.mem_erase.mp hvm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨M.map_ne_root_right hver.2 hver.1, M.map_mem_right hver.2⟩,
      ⟨he₂_eq ▸ (M.map_isAncestor_iff he₁K hver.2).mpr hvm.2.1,
        fun h ↦ hvm.2.2 (M.iso.injOn (by rw [restrict_verts]; exact he₁K)
          (by rw [restrict_verts]; exact hver.2) (he₂_eq.trans h))⟩⟩
  have hbelow_inv : ∀ w ∈ K₂_below, M.iso.invFun w ∈ K₁_below := by
    intro w hw
    have hwm := Finset.mem_filter.mp hw
    have hwer := Finset.mem_erase.mp hwm.1
    have hgwK : M.iso.invFun w ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hwer.2)
    have hfgw : M.iso.toFun (M.iso.invFun w) = w :=
      M.iso.right_inv w (by rw [restrict_verts]; exact hwer.2)
    have hgwr : M.iso.invFun w ≠ T₁.root := fun hr ↦
      hwer.1 (by rw [← hfgw, hr, hmr])
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hgwr, hgwK⟩,
      ⟨(M.map_isAncestor_iff he₁K hgwK).mp (by rw [he₂_eq, hfgw]; exact hwm.2.1),
        fun h ↦ hwm.2.2 (by rw [← he₂_eq, h, hfgw])⟩⟩
  have hmap_k1 : ∀ x ∈ K₁_sub, f x ∈ K₂_sub := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · have hf_se : f (some e₁) = some e₂ := congrArg some he₂_eq
        rw [hf_se]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (hbelow_bij v hv)))
  have hmap_k2 : ∀ y ∈ K₂_sub, g y ∈ K₁_sub := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hy1 with rfl | hy2
      · have hge : M.iso.invFun e₂ = e₁ := by
          rw [← he₂_eq]; exact M.iso.left_inv e₁ (by rw [restrict_verts]; exact he₁K)
        have hg_se : g (some e₂) = some e₁ := congrArg some hge
        rw [hg_se]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (hbelow_inv w hw)))
  have hmem_k1 : ∀ u : V, some u ∈ K₁_sub → u ∈ M.K₁ ∧ u ∈ T₁.descendants e₁ := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h | hx1
    · cases h
    · rcases Finset.mem_insert.mp hx1 with he | hb
      · rw [Option.some.inj he]
        exact ⟨he₁K, RootedTree.mem_descendants.mpr (T₁.isAncestor_refl he₁V)⟩
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hb
        rw [← Option.some.inj hae]
        exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2,
          RootedTree.mem_descendants.mpr (Finset.mem_filter.mp ha).2.1⟩
  have hmem_k2 : ∀ w : W, some w ∈ K₂_sub → w ∈ M.K₂ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | hy1
    · cases h
    · rcases Finset.mem_insert.mp hy1 with he | hb
      · rw [Option.some.inj he]; exact he₂K
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hb
        rw [← Option.some.inj hae]
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
  let M_sub : RawMapping (T₁.subtreeTree e₁ he₁V he₁r) (T₂.subtreeTree e₂ he₂V he₂r) :=
    { K₁ := K₁_sub
      K₂ := K₂_sub
      hsub₁ := hsub₁
      hsub₂ := hsub₂
      hr₁ := hr₁
      hr₂ := hr₂
      iso := TreeIso.ofIsAncestorIff f g
        (fun x hx ↦ by
          rw [restrictRooted_verts] at hx ⊢; exact hmap_k1 x hx)
        (fun y hy ↦ by
          rw [restrictRooted_verts] at hy ⊢; exact hmap_k2 y hy)
        (fun x hx ↦ by
          cases x with
          | none => rfl
          | some v =>
            rw [restrictRooted_verts] at hx
            simp [f, g, M.iso.left_inv v (by rw [restrict_verts]; exact (hmem_k1 v hx).1)])
        (fun y hy ↦ by
          cases y with
          | none => rfl
          | some w =>
            rw [restrictRooted_verts] at hy
            simp [f, g, M.iso.right_inv w (by rw [restrict_verts]; exact hmem_k2 w hy)])
        (by
          rw [restrictRooted_root, restrictRooted_root,
            EdgeMergeTree.subtreeTree_root, EdgeMergeTree.subtreeTree_root]
          rfl)
        (fun x hx y hy ↦ by
          rw [restrictRooted_verts] at hx hy
          rw [restrictRooted_isAncestor_iff _ hsub₁ hr₁ hx hy,
            restrictRooted_isAncestor_iff _ hsub₂ hr₂ (hmap_k1 x hx) (hmap_k1 y hy)]
          cases x with
          | none =>
            have h1 : (T₁.subtreeTree e₁ he₁V he₁r).IsAncestor none y := by
              rw [← EdgeMergeTree.subtreeTree_root T₁ he₁V he₁r]
              exact (T₁.subtreeTree e₁ he₁V he₁r).root_isAncestor (hsub₁ hy)
            have h2 : (T₂.subtreeTree e₂ he₂V he₂r).IsAncestor (f none) (f y) := by
              change (T₂.subtreeTree e₂ he₂V he₂r).IsAncestor none (f y)
              rw [← EdgeMergeTree.subtreeTree_root T₂ he₂V he₂r]
              exact (T₂.subtreeTree e₂ he₂V he₂r).root_isAncestor (hsub₂ (hmap_k1 y hy))
            exact iff_of_true h2 h1
          | some u =>
            cases y with
            | none =>
              have h1 : ¬ (T₁.subtreeTree e₁ he₁V he₁r).IsAncestor (some u) none := fun h ↦ by
                rw [← EdgeMergeTree.subtreeTree_root T₁ he₁V he₁r] at h
                have hrt := ((T₁.subtreeTree e₁ he₁V he₁r).root_isAncestor (hsub₁ hx)).antisymm h
                rw [EdgeMergeTree.subtreeTree_root] at hrt
                cases hrt
              have h2 : ¬ (T₂.subtreeTree e₂ he₂V he₂r).IsAncestor (f (some u)) (f none) :=
                fun h ↦ by
                  change (T₂.subtreeTree e₂ he₂V he₂r).IsAncestor (f (some u)) none at h
                  rw [← EdgeMergeTree.subtreeTree_root T₂ he₂V he₂r] at h
                  have hrt := ((T₂.subtreeTree e₂ he₂V he₂r).root_isAncestor
                    (hsub₂ (hmap_k1 _ hx))).antisymm h
                  rw [EdgeMergeTree.subtreeTree_root] at hrt
                  simp [f] at hrt
              exact iff_of_false h2 h1
            | some v =>
              have hu := hmem_k1 u hx
              have hv := hmem_k1 v hy
              have hfu_d : M.iso.toFun u ∈ T₂.descendants e₂ := by
                rw [RootedTree.mem_descendants, ← he₂_eq]
                exact (M.map_isAncestor_iff he₁K hu.1).mpr (RootedTree.mem_descendants.mp hu.2)
              have hfv_d : M.iso.toFun v ∈ T₂.descendants e₂ := by
                rw [RootedTree.mem_descendants, ← he₂_eq]
                exact (M.map_isAncestor_iff he₁K hv.1).mpr (RootedTree.mem_descendants.mp hv.2)
              have hiff1 : (T₁.subtreeTree e₁ he₁V he₁r).IsAncestor (some u) (some v) ↔
                  T₁.IsAncestor u v :=
                T₁.subtreeTree_isAncestor_some_iff he₁V he₁r hu.2 hv.2
              have hiff2 : (T₂.subtreeTree e₂ he₂V he₂r).IsAncestor (f (some u)) (f (some v)) ↔
                  T₂.IsAncestor (M.iso.toFun u) (M.iso.toFun v) :=
                T₂.subtreeTree_isAncestor_some_iff he₂V he₂r hfu_d hfv_d
              rw [hiff1, hiff2]
              exact M.map_isAncestor_iff hu.1 hv.1) }
  have hrel : M_sub.relabelCost =
      ∑ v ∈ K₁_below, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
    rw [RawMapping.relabelCost_eq_sum]
    have hker : M_sub.K₁.erase (T₁.subtreeTree e₁ he₁V he₁r).root =
        insert (some e₁) (K₁_below.image some) := by
      rw [EdgeMergeTree.subtreeTree_root]
      ext x
      simp only [M_sub, K₁_sub, Finset.mem_erase, ne_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hx0, rfl | h1⟩
        · exact absurd rfl hx0
        · exact h1
      · intro hx1
        refine ⟨?_, Or.inr hx1⟩
        rcases hx1 with rfl | h2
        · simp
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2; simp
    have hse_nmem : some e₁ ∉ K₁_below.image some := by
      intro h; obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hv).2.2 (Option.some.inj hv_eq).symm
    rw [hker, Finset.sum_insert hse_nmem,
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    have hf_se : M_sub.iso.toFun (some e₁) = some e₂ := by
      change f (some e₁) = some e₂; simp [f, he₂_eq]
    have hfirst : |(T₁.subtreeTree e₁ he₁V he₁r).inducedWeight M_sub.K₁ (some e₁) -
        (T₂.subtreeTree e₂ he₂V he₂r).inducedWeight M_sub.K₂ (M_sub.iso.toFun (some e₁))| = 0 := by
      rw [hf_se, hind_e₁, hind_e₂]; norm_num
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hf_v : M_sub.iso.toFun (some v) = some (M.iso.toFun v) := rfl
    rw [hf_v, (hcan₁ v hv).2, (hcan₂ (M.iso.toFun v) (hbelow_bij v hv)).2]
  obtain ⟨M', hM'⟩ := M_sub.exists_deformationMapping_le
  have hle := mapDist_le M' |>.trans hM'
  rw [RawMapping.cost_eq] at hle
  linarith [hdel₁, hdel₂, hrel]

private theorem outer_lower_bound_aux {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {s₁ : V} {s₂ : W}
    (hs₁K : s₁ ∈ M.K₁) (hs₂_eq : M.iso.toFun s₁ = s₂) :
    let K₁_out := (M.K₁.erase T₁.root).filter fun v ↦ ¬ T₁.IsStrictAncestor s₁ v
    let hs₁V : s₁ ∈ T₁.verts := M.hK₁.subset hs₁K
    let hs₂K : s₂ ∈ M.K₂ := hs₂_eq ▸ M.map_mem_right hs₁K
    let hs₂V : s₂ ∈ T₂.verts := M.hK₂.subset hs₂K
    mapDist (T₁.outerTree s₁ hs₁V) (T₂.outerTree s₂ hs₂V) ≤
      T₁.edgeSetWeight (((T₁.verts.erase T₁.root) \ ((T₁.descendants s₁).erase s₁)) \
        T₁.coveredEdges M.K₁) +
      ∑ v ∈ K₁_out, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| +
      T₂.edgeSetWeight (((T₂.verts.erase T₂.root) \ ((T₂.descendants s₂).erase s₂)) \
        T₂.coveredEdges M.K₂) := by
  intro K₁_out hs₁V hs₂K hs₂V
  let K₁_out_full := M.K₁.filter fun v ↦ ¬ T₁.IsStrictAncestor s₁ v
  let K₂_out_full := M.K₂.filter fun w ↦ ¬ T₂.IsStrictAncestor s₂ w
  obtain ⟨hsub₁, hr₁, her₁, hcan₁, hdel₁⟩ :=
    T₁.outer_proj_props M.hK₁.subset M.hK₁.root_mem hs₁K hs₁V
  obtain ⟨hsub₂, hr₂, her₂, hcan₂, hdel₂⟩ :=
    T₂.outer_proj_props M.hK₂.subset M.hK₂.root_mem hs₂K hs₂V
  have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
  have hmap_k1 : ∀ v ∈ K₁_out_full, M.iso.toFun v ∈ K₂_out_full := by
    intro v hv
    have hvm := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨M.map_mem_right hvm.1, ?_⟩
    rintro ⟨hanc, hne⟩
    rw [← hs₂_eq] at hanc hne
    exact hvm.2 ⟨(M.map_isAncestor_iff hs₁K hvm.1).mp hanc, fun h ↦ hne (congrArg M.iso.toFun h)⟩
  have hmap_k2 : ∀ w ∈ K₂_out_full, M.iso.invFun w ∈ K₁_out_full := by
    intro w hw
    have hwm := Finset.mem_filter.mp hw
    have hgwK : M.iso.invFun w ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hwm.1)
    have hfgw : M.iso.toFun (M.iso.invFun w) = w :=
      M.iso.right_inv w (by rw [restrict_verts]; exact hwm.1)
    refine Finset.mem_filter.mpr ⟨hgwK, ?_⟩
    rintro ⟨hanc, hne⟩
    exact hwm.2 ⟨by rw [← hs₂_eq, ← hfgw]; exact (M.map_isAncestor_iff hs₁K hgwK).mpr hanc,
      fun h ↦ hne (M.iso.injOn (by rw [restrict_verts]; exact hs₁K)
        (by rw [restrict_verts]; exact hgwK) (by rw [hs₂_eq, hfgw]; exact h))⟩
  let M_out : RawMapping (T₁.outerTree s₁ hs₁V) (T₂.outerTree s₂ hs₂V) :=
    { K₁ := K₁_out_full
      K₂ := K₂_out_full
      hsub₁ := hsub₁
      hsub₂ := hsub₂
      hr₁ := hr₁
      hr₂ := hr₂
      iso := TreeIso.ofIsAncestorIff M.iso.toFun M.iso.invFun
        (fun x hx ↦ by rw [restrictRooted_verts] at hx ⊢; exact hmap_k1 x hx)
        (fun y hy ↦ by rw [restrictRooted_verts] at hy ⊢; exact hmap_k2 y hy)
        (fun x hx ↦ M.iso.left_inv x (by
          rw [restrictRooted_verts] at hx
          rw [restrict_verts]; exact (Finset.mem_filter.mp hx).1))
        (fun y hy ↦ M.iso.right_inv y (by
          rw [restrictRooted_verts] at hy
          rw [restrict_verts]; exact (Finset.mem_filter.mp hy).1))
        (by
          rw [restrictRooted_root, restrictRooted_root,
            EdgeMergeTree.outerTree_root, EdgeMergeTree.outerTree_root]
          exact hmr)
        (fun x hx y hy ↦ by
          rw [restrictRooted_verts] at hx hy
          rw [restrictRooted_isAncestor_iff _ hsub₁ hr₁ hx hy,
            restrictRooted_isAncestor_iff _ hsub₂ hr₂ (hmap_k1 x hx) (hmap_k1 y hy),
            T₁.outerTree_isAncestor_iff hs₁V (hsub₁ hx) (hsub₁ hy),
            T₂.outerTree_isAncestor_iff hs₂V (hsub₂ (hmap_k1 x hx)) (hsub₂ (hmap_k1 y hy))]
          exact M.map_isAncestor_iff (Finset.mem_filter.mp hx).1
            (Finset.mem_filter.mp hy).1) }
  have hrel : M_out.relabelCost =
      ∑ v ∈ K₁_out, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
    rw [RawMapping.relabelCost_eq_sum]
    have hker : M_out.K₁.erase (T₁.outerTree s₁ hs₁V).root = K₁_out := her₁
    rw [hker]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_k2 : M.iso.toFun v ∈
        (M.K₂.erase T₂.root).filter fun w ↦ ¬ T₂.IsStrictAncestor s₂ w := by
      have hvm := Finset.mem_filter.mp hv
      have hver := Finset.mem_erase.mp hvm.1
      have hfk : M.iso.toFun v ∈ K₂_out_full :=
        hmap_k1 v (Finset.mem_filter.mpr ⟨hver.2, hvm.2⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨M.map_ne_root_right hver.2 hver.1, (Finset.mem_filter.mp hfk).1⟩,
        (Finset.mem_filter.mp hfk).2⟩
    have hf_eq : M_out.iso.toFun v = M.iso.toFun v := rfl
    rw [hf_eq, (hcan₁ v hv).2, (hcan₂ (M.iso.toFun v) hv_k2).2]
  obtain ⟨M', hM'⟩ := M_out.exists_deformationMapping_le
  have hle := mapDist_le M' |>.trans hM'
  rw [RawMapping.cost_eq] at hle
  linarith [hdel₁, hdel₂, hrel]

private theorem offPath_disjoint_covered {T : EdgeMergeTree V} {K : Finset V} {s e : V}
    (heK : e ∈ K) (hsp : ∀ x ∈ T.verts, T.IsStrictAncestor s x → T.IsStrictAncestor x e →
      T.IsPruned K x) :
    Disjoint (T.offPathEdges s e) (T.coveredEdges K) := by
  rw [Finset.disjoint_left]
  intro w hw hcov
  obtain ⟨_, x, hxV, hsx, hxe, hxw, hnot_ch⟩ := RootedTree.mem_offPathEdges.mp hw
  obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
  have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
  have hxpr : T.IsPruned K x := hsp x hxV hsx hxe
  obtain ⟨ce, hce_ch, hce_anc, _⟩ := T.exists_unique_child_isAncestor hxe
  obtain ⟨cw, hcw_ch, hcw_anc, _⟩ := T.exists_unique_child_isAncestor hxw
  have hne_c : cw ≠ ce := fun h ↦ hnot_ch ce hce_ch hce_anc (h ▸ hcw_anc)
  have hce_act : ce ∈ T.activeChildren K x :=
    RootedTree.mem_activeChildren.mpr ⟨hce_ch, e, Finset.mem_inter.mpr
      ⟨RootedTree.mem_descendants.mpr hce_anc, heK⟩⟩
  have hcw_act : cw ∈ T.activeChildren K x :=
    RootedTree.mem_activeChildren.mpr ⟨hcw_ch, v, Finset.mem_inter.mpr
      ⟨RootedTree.mem_descendants.mpr
        (hcw_anc.trans (RootedTree.mem_canonicalPathSet.mp hwv).2.2.1), hvK⟩⟩
  have hcard1 : (T.activeChildren K x).card = 1 := by
    rw [← RootedTree.activeBranchCount_eq_card]; exact hxpr.2.2
  exact hne_c (Finset.card_le_one.mp (le_of_eq hcard1) cw hcw_act ce hce_act)

private theorem offPath_disjoint_below {T : RootedTree V} (s e : V) :
    Disjoint (T.offPathEdges s e) ((T.descendants e).erase e) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  obtain ⟨_, x, _, _, hxe, hxw, hnot⟩ := RootedTree.mem_offPathEdges.mp h1
  have hwe : T.IsAncestor e w := RootedTree.mem_descendants.mp (Finset.mem_erase.mp h2).2
  obtain ⟨ce, hce_ch, hce_anc, _⟩ := T.exists_unique_child_isAncestor hxe
  exact hnot ce hce_ch hce_anc (hce_anc.trans hwe)

private theorem offPath_disjoint_out {T : RootedTree V} (s e : V) :
    Disjoint (T.offPathEdges s e) ((T.verts.erase T.root) \ ((T.descendants s).erase s)) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  obtain ⟨_, x, _, hsx, _, hxw, _⟩ := RootedTree.mem_offPathEdges.mp h1
  have hsw : T.IsStrictAncestor s w :=
    ⟨hsx.1.trans hxw.1, fun h ↦ by
      have ha := hsx.depth_lt; have hb := hxw.depth_lt; rw [h] at ha; omega⟩
  exact (Finset.mem_sdiff.mp h2).2
    (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)

private theorem below_disjoint_out {T : RootedTree V} {s e : V} (hse : T.IsStrictAncestor s e) :
    Disjoint ((T.descendants e).erase e)
      ((T.verts.erase T.root) \ ((T.descendants s).erase s)) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  have h1m := Finset.mem_erase.mp h1
  have hsw : T.IsStrictAncestor s w :=
    ⟨hse.1.trans (RootedTree.mem_descendants.mp h1m.2), fun h ↦ by
      have ha := hse.depth_lt; have hb := (RootedTree.mem_descendants.mp h1m.2).depth_le
      rw [h] at ha; omega⟩
  exact (Finset.mem_sdiff.mp h2).2
    (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)

private theorem offPath_subset_erase_root {T : RootedTree V} (s e : V) :
    T.offPathEdges s e ⊆ T.verts.erase T.root := fun w hw ↦ by
  obtain ⟨hwV, _, _, _, _, hxw, _⟩ := RootedTree.mem_offPathEdges.mp hw
  refine Finset.mem_erase.mpr ⟨?_, hwV⟩
  rintro rfl; have h1 := hxw.depth_lt; rw [T.depth_root] at h1; omega

private theorem below_subset_erase_root {T : RootedTree V} (e : V) :
    (T.descendants e).erase e ⊆ T.verts.erase T.root := fun w hw ↦ by
  have hm := Finset.mem_erase.mp hw
  have hanc := RootedTree.mem_descendants.mp hm.2
  refine Finset.mem_erase.mpr ⟨?_, (RootedTree.isAncestor_iff.mp hanc).2.1⟩
  rintro rfl
  have h1 := RootedTree.IsStrictAncestor.depth_lt ⟨hanc, hm.1.symm⟩
  rw [T.depth_root] at h1; omega

/-! ### Unconditional 3-Part & Mapped-Upper-Endpoint 4-Part Lower Bounds (`main.tex:603-615`) -/

/-- **Unconditional 3-Part Reencoding Lower Bound (recursive `mapDist` form, `main.tex:604-611`)**:
for any edge match `e₁ ↦ e₂` with imaginary parents `s₁, s₂` (with NO assumption that
`s₁ ∈ M.K₁` or `M.iso.toFun s₁ = s₂`), `M.cost` is bounded below by the sum of:
1. path relabeling `|ℓ(s₁...e₁) - ℓ(s₂...e₂)|`,
2. off-path deletions `w(offPath₁) + w(offPath₂)`, and
3. `mapDist` of the subtrees strictly below `e₁` and `e₂` (with unit dummy root edges). -/
theorem reencoding_three_part_lower_bound_exact {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ : V} {s₂ e₂ : W}
    (he₁ : e₁ ∈ M.K₁.erase T₁.root) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      mapDist (T₁.subtreeTree e₁ (M.hK₁.subset (Finset.mem_erase.mp he₁).2)
          (Finset.mem_erase.mp he₁).1)
        (T₂.subtreeTree e₂ (M.hK₂.subset (he₂_eq ▸ M.map_mem_right (Finset.mem_erase.mp he₁).2))
          (he₂_eq ▸ M.map_ne_root_right (Finset.mem_erase.mp he₁).2
            (Finset.mem_erase.mp he₁).1)) ≤ M.cost := by
  obtain ⟨he₁K, he₁V, he₁r, he₂K, he₂V, he₂r⟩ := mapped_edge_props M he₁ he₂_eq
  have hsp₁ := T₁.imaginaryParent_spec M.hK₁.root_mem he₁V he₁r
  have hsp₂ := T₂.imaginaryParent_spec M.hK₂.root_mem he₂V he₂r
  rw [← him₁] at hsp₁; rw [← him₂] at hsp₂
  have hpath1 : T₁.ancPathWeight s₁ e₁ = T₁.inducedWeight M.K₁ e₁ :=
    him₁ ▸ T₁.ancPathWeight_imaginaryParent M.hK₁.root_mem he₁V he₁r
  have hpath2 : T₂.ancPathWeight s₂ e₂ = T₂.inducedWeight M.K₂ e₂ :=
    him₂ ▸ T₂.ancPathWeight_imaginaryParent M.hK₂.root_mem he₂V he₂r
  have hoff1 := offPath_disjoint_covered (K := M.K₁) he₁K hsp₁.2.2.2
  have hoff2 := offPath_disjoint_covered (K := M.K₂) he₂K hsp₂.2.2.2
  have hsub_bd := subtree_lower_bound_aux M he₁ he₂_eq
  let K₁_below := (M.K₁.erase T₁.root).filter fun v ↦ T₁.IsStrictAncestor e₁ v
  have hdel1 : T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) +
      T₁.edgeSetWeight (((T₁.descendants e₁).erase e₁) \ T₁.coveredEdges M.K₁) ≤
      T₁.delCost M.K₁ := by
    rw [T₁.delCost_eq_sum_uncovered M.K₁, edgeSetWeight_eq_sum, edgeSetWeight_eq_sum]
    rw [(Finset.sdiff_eq_self_of_disjoint hoff1).symm,
      ← Finset.sum_union ((offPath_disjoint_below s₁ e₁).mono Finset.sdiff_subset
        Finset.sdiff_subset)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.sdiff_subset_sdiff (offPath_subset_erase_root s₁ e₁)
        Finset.Subset.rfl) (Finset.sdiff_subset_sdiff (below_subset_erase_root e₁)
        Finset.Subset.rfl))
      fun w hw _ ↦ le_of_lt (T₁.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
  have hdel2 : T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂) +
      T₂.edgeSetWeight (((T₂.descendants e₂).erase e₂) \ T₂.coveredEdges M.K₂) ≤
      T₂.delCost M.K₂ := by
    rw [T₂.delCost_eq_sum_uncovered M.K₂, edgeSetWeight_eq_sum, edgeSetWeight_eq_sum]
    rw [(Finset.sdiff_eq_self_of_disjoint hoff2).symm,
      ← Finset.sum_union ((offPath_disjoint_below s₂ e₂).mono Finset.sdiff_subset
        Finset.sdiff_subset)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.sdiff_subset_sdiff (offPath_subset_erase_root s₂ e₂)
        Finset.Subset.rfl) (Finset.sdiff_subset_sdiff (below_subset_erase_root e₂)
        Finset.Subset.rfl))
      fun w hw _ ↦ le_of_lt (T₂.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
  have hrel : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| +
      ∑ v ∈ K₁_below, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| ≤
      M.relabelCost := by
    rw [DeformationMapping.relabelCost_eq_sum]
    have hdisj : Disjoint ({e₁} : Finset V) K₁_below := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_filter.mp h).2.2 rfl
    have hsgl : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| =
        ∑ v ∈ ({e₁} : Finset V),
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      simp [he₂_eq]
    rw [hsgl, ← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.singleton_subset_iff.mpr he₁) (Finset.filter_subset _ _))
      fun _ _ _ ↦ abs_nonneg _
  rw [M.cost_eq, hpath1, hpath2]
  linarith

/-- **Unconditional 3-Part Reencoding Lower Bound (persistence-difference form,
`main.tex:604-611`)**: Parts 1–3 hold without any assumption on `s₁` or `s₂`. -/
theorem reencoding_three_part_lower_bound {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ : V} {s₂ e₂ : W}
    (he₁ : e₁ ∈ M.K₁.erase T₁.root) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      |T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
        T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂)| ≤ M.cost := by
  obtain ⟨_, he₁V, he₁r, _, he₂V, he₂r⟩ := mapped_edge_props M he₁ he₂_eq
  have hexact := reencoding_three_part_lower_bound_exact M he₁ he₂_eq him₁ him₂
  have hpers := abs_totalPersistence_sub_le_mapDist (T₁.subtreeTree e₁ he₁V he₁r)
    (T₂.subtreeTree e₂ he₂V he₂r)
  rw [EdgeMergeTree.totalPersistence_subtreeTree,
    EdgeMergeTree.totalPersistence_subtreeTree] at hpers
  have hsimp : |1 + T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
      (1 + T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂))| =
      |T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
        T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂)| := by ring_nf
  rw [hsimp] at hpers
  linarith

/-- **Unconditional 3-Part Reencoding Lower Bound (`editDist` form, `main.tex:604-611`)**. -/
theorem reencoding_three_part_lower_bound_editDist {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ s₂ e₂ : V}
    (he₁ : e₁ ∈ M.K₁.erase T₁.root) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      editDist (T₁.subtreeTree e₁ (M.hK₁.subset (Finset.mem_erase.mp he₁).2)
          (Finset.mem_erase.mp he₁).1)
        (T₂.subtreeTree e₂ (M.hK₂.subset (he₂_eq ▸ M.map_mem_right (Finset.mem_erase.mp he₁).2))
          (he₂_eq ▸ M.map_ne_root_right (Finset.mem_erase.mp he₁).2
            (Finset.mem_erase.mp he₁).1)) ≤ M.cost := by
  rw [editDist_eq_mapDist]
  exact reencoding_three_part_lower_bound_exact M he₁ he₂_eq him₁ him₂

/-- **Full 4-Part Reencoding Lower Bound (recursive `mapDist` form, `main.tex:603-615`)**: when the
upper endpoints are mapped (`hs₁K : s₁ ∈ M.K₁`, `hs₂_eq : M.iso.toFun s₁ = s₂`), `M.cost` is at
least the sum of Parts 1–2, `mapDist` of the subtrees strictly below `e₁, e₂`, and `mapDist` of
the outer trees outside `desc(s₁) \ {s₁}` and `desc(s₂) \ {s₂}`. -/
theorem reencoding_four_part_lower_bound_exact {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ : V} {s₂ e₂ : W}
    (hs₁K : s₁ ∈ M.K₁) (he₁ : e₁ ∈ M.K₁.erase T₁.root)
    (hs₂_eq : M.iso.toFun s₁ = s₂) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      mapDist (T₁.subtreeTree e₁ (M.hK₁.subset (Finset.mem_erase.mp he₁).2)
          (Finset.mem_erase.mp he₁).1)
        (T₂.subtreeTree e₂ (M.hK₂.subset (he₂_eq ▸ M.map_mem_right (Finset.mem_erase.mp he₁).2))
          (he₂_eq ▸ M.map_ne_root_right (Finset.mem_erase.mp he₁).2
            (Finset.mem_erase.mp he₁).1)) +
      mapDist (T₁.outerTree s₁ (M.hK₁.subset hs₁K))
        (T₂.outerTree s₂ (M.hK₂.subset (hs₂_eq ▸ M.map_mem_right hs₁K))) ≤ M.cost := by
  obtain ⟨he₁K, he₁V, he₁r, he₂K, he₂V, he₂r⟩ := mapped_edge_props M he₁ he₂_eq
  have hsp₁ := T₁.imaginaryParent_spec M.hK₁.root_mem he₁V he₁r
  have hsp₂ := T₂.imaginaryParent_spec M.hK₂.root_mem he₂V he₂r
  rw [← him₁] at hsp₁; rw [← him₂] at hsp₂
  have hpath1 : T₁.ancPathWeight s₁ e₁ = T₁.inducedWeight M.K₁ e₁ :=
    him₁ ▸ T₁.ancPathWeight_imaginaryParent M.hK₁.root_mem he₁V he₁r
  have hpath2 : T₂.ancPathWeight s₂ e₂ = T₂.inducedWeight M.K₂ e₂ :=
    him₂ ▸ T₂.ancPathWeight_imaginaryParent M.hK₂.root_mem he₂V he₂r
  have hoff1 := offPath_disjoint_covered (K := M.K₁) he₁K hsp₁.2.2.2
  have hoff2 := offPath_disjoint_covered (K := M.K₂) he₂K hsp₂.2.2.2
  have hsub_bd := subtree_lower_bound_aux M he₁ he₂_eq
  have hout_bd := outer_lower_bound_aux M hs₁K hs₂_eq
  let K₁_below := (M.K₁.erase T₁.root).filter fun v ↦ T₁.IsStrictAncestor e₁ v
  let K₁_out := (M.K₁.erase T₁.root).filter fun v ↦ ¬ T₁.IsStrictAncestor s₁ v
  let E₁_off := T₁.offPathEdges s₁ e₁
  let E₁_below := ((T₁.descendants e₁).erase e₁) \ T₁.coveredEdges M.K₁
  let E₁_out := ((T₁.verts.erase T₁.root) \ ((T₁.descendants s₁).erase s₁)) \ T₁.coveredEdges M.K₁
  let E₂_off := T₂.offPathEdges s₂ e₂
  let E₂_below := ((T₂.descendants e₂).erase e₂) \ T₂.coveredEdges M.K₂
  let E₂_out := ((T₂.verts.erase T₂.root) \ ((T₂.descendants s₂).erase s₂)) \ T₂.coveredEdges M.K₂
  have hdel1 : T₁.edgeSetWeight E₁_off + T₁.edgeSetWeight E₁_below + T₁.edgeSetWeight E₁_out ≤
      T₁.delCost M.K₁ := by
    rw [T₁.delCost_eq_sum_uncovered M.K₁, edgeSetWeight_eq_sum, edgeSetWeight_eq_sum,
      edgeSetWeight_eq_sum]
    dsimp only [E₁_off, E₁_below, E₁_out]
    rw [(Finset.sdiff_eq_self_of_disjoint hoff1).symm,
      ← Finset.sum_union ((offPath_disjoint_below s₁ e₁).mono Finset.sdiff_subset
        Finset.sdiff_subset),
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨(offPath_disjoint_out s₁ e₁).mono Finset.sdiff_subset Finset.sdiff_subset,
          (below_disjoint_out hsp₁.2.1).mono Finset.sdiff_subset Finset.sdiff_subset⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.union_subset (Finset.sdiff_subset_sdiff
          (offPath_subset_erase_root s₁ e₁) Finset.Subset.rfl)
        (Finset.sdiff_subset_sdiff (below_subset_erase_root e₁) Finset.Subset.rfl))
        (Finset.sdiff_subset_sdiff Finset.sdiff_subset Finset.Subset.rfl))
      fun w hw _ ↦ le_of_lt (T₁.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
  have hdel2 : T₂.edgeSetWeight E₂_off + T₂.edgeSetWeight E₂_below + T₂.edgeSetWeight E₂_out ≤
      T₂.delCost M.K₂ := by
    rw [T₂.delCost_eq_sum_uncovered M.K₂, edgeSetWeight_eq_sum, edgeSetWeight_eq_sum,
      edgeSetWeight_eq_sum]
    dsimp only [E₂_off, E₂_below, E₂_out]
    rw [(Finset.sdiff_eq_self_of_disjoint hoff2).symm,
      ← Finset.sum_union ((offPath_disjoint_below s₂ e₂).mono Finset.sdiff_subset
        Finset.sdiff_subset),
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨(offPath_disjoint_out s₂ e₂).mono Finset.sdiff_subset Finset.sdiff_subset,
          (below_disjoint_out hsp₂.2.1).mono Finset.sdiff_subset Finset.sdiff_subset⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.union_subset (Finset.sdiff_subset_sdiff
          (offPath_subset_erase_root s₂ e₂) Finset.Subset.rfl)
        (Finset.sdiff_subset_sdiff (below_subset_erase_root e₂) Finset.Subset.rfl))
        (Finset.sdiff_subset_sdiff Finset.sdiff_subset Finset.Subset.rfl))
      fun w hw _ ↦ le_of_lt (T₂.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
  have hrel : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| +
      (∑ v ∈ K₁_below, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) +
      (∑ v ∈ K₁_out, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) ≤
      M.relabelCost := by
    rw [DeformationMapping.relabelCost_eq_sum]
    have hdisj_eb : Disjoint ({e₁} : Finset V) K₁_below := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_filter.mp h).2.2 rfl
    have hdisj_eo : Disjoint ({e₁} : Finset V) K₁_out := by
      rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_filter.mp h).2 hsp₁.2.1
    have hdisj_bo : Disjoint K₁_below K₁_out := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have he₁v := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 ⟨hsp₁.2.1.1.trans he₁v.1, fun h ↦ by
        have ha := hsp₁.2.1.depth_lt; have hb := he₁v.depth_lt; rw [h] at ha; omega⟩
    have hsgl : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| =
        ∑ v ∈ ({e₁} : Finset V),
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      simp [he₂_eq]
    rw [hsgl, ← Finset.sum_union hdisj_eb,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_eo, hdisj_bo⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.union_subset (Finset.singleton_subset_iff.mpr he₁)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
      fun _ _ _ ↦ abs_nonneg _
  rw [M.cost_eq, hpath1, hpath2]
  linarith

/-- **Four-Part Reencoding Lower Bound (persistence-difference form, `main.tex:603-615`)**: when the
upper endpoints are mapped (`s₁ ∈ M.K₁`, `s₂ = π(s₁)`), `M.cost` is at least the sum of Parts 1–2
plus the persistence differences of the subtrees strictly below `e₁, e₂` and of the outer trees. -/
theorem reencoding_four_part_lower_bound {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ : V} {s₂ e₂ : W}
    (hs₁K : s₁ ∈ M.K₁) (he₁ : e₁ ∈ M.K₁.erase T₁.root)
    (hs₂_eq : M.iso.toFun s₁ = s₂) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      |T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
        T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂)| +
      |T₁.edgeSetWeight ((T₁.verts.erase T₁.root) \ ((T₁.descendants s₁).erase s₁)) -
        T₂.edgeSetWeight ((T₂.verts.erase T₂.root) \ ((T₂.descendants s₂).erase s₂))| ≤
      M.cost := by
  have hs₁V : s₁ ∈ T₁.verts := M.hK₁.subset hs₁K
  have hs₂K : s₂ ∈ M.K₂ := hs₂_eq ▸ M.map_mem_right hs₁K
  have hs₂V : s₂ ∈ T₂.verts := M.hK₂.subset hs₂K
  have he₁K : e₁ ∈ M.K₁ := (Finset.mem_erase.mp he₁).2
  have he₁V : e₁ ∈ T₁.verts := M.hK₁.subset he₁K
  have he₁r : e₁ ≠ T₁.root := (Finset.mem_erase.mp he₁).1
  have he₂K : e₂ ∈ M.K₂ := he₂_eq ▸ M.map_mem_right he₁K
  have he₂V : e₂ ∈ T₂.verts := M.hK₂.subset he₂K
  have he₂r : e₂ ≠ T₂.root := he₂_eq ▸ M.map_ne_root_right he₁K he₁r
  have hexact := reencoding_four_part_lower_bound_exact M hs₁K he₁ hs₂_eq he₂_eq him₁ him₂
  have hpers_sub := abs_totalPersistence_sub_le_mapDist (T₁.subtreeTree e₁ he₁V he₁r)
    (T₂.subtreeTree e₂ he₂V he₂r)
  rw [EdgeMergeTree.totalPersistence_subtreeTree,
    EdgeMergeTree.totalPersistence_subtreeTree] at hpers_sub
  have hsimp : |1 + T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
      (1 + T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂))| =
      |T₁.edgeSetWeight ((T₁.descendants e₁).erase e₁) -
        T₂.edgeSetWeight ((T₂.descendants e₂).erase e₂)| := by ring_nf
  rw [hsimp] at hpers_sub
  have hpers_out := abs_totalPersistence_sub_le_mapDist
    (T₁.outerTree s₁ hs₁V) (T₂.outerTree s₂ hs₂V)
  rw [EdgeMergeTree.totalPersistence_outerTree,
    EdgeMergeTree.totalPersistence_outerTree] at hpers_out
  linarith

/-- **Full 4-Part Reencoding Lower Bound (`editDist` form, `main.tex:603-615`)**. -/
theorem reencoding_four_part_lower_bound_editDist {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) {s₁ e₁ s₂ e₂ : V}
    (hs₁K : s₁ ∈ M.K₁) (he₁ : e₁ ∈ M.K₁.erase T₁.root)
    (hs₂_eq : M.iso.toFun s₁ = s₂) (he₂_eq : M.iso.toFun e₁ = e₂)
    (him₁ : s₁ = T₁.imaginaryParent M.K₁ e₁) (him₂ : s₂ = T₂.imaginaryParent M.K₂ e₂) :
    |T₁.ancPathWeight s₁ e₁ - T₂.ancPathWeight s₂ e₂| +
      (T₁.edgeSetWeight (T₁.offPathEdges s₁ e₁) + T₂.edgeSetWeight (T₂.offPathEdges s₂ e₂)) +
      editDist (T₁.subtreeTree e₁ (M.hK₁.subset (Finset.mem_erase.mp he₁).2)
          (Finset.mem_erase.mp he₁).1)
        (T₂.subtreeTree e₂ (M.hK₂.subset (he₂_eq ▸ M.map_mem_right (Finset.mem_erase.mp he₁).2))
          (he₂_eq ▸ M.map_ne_root_right (Finset.mem_erase.mp he₁).2
            (Finset.mem_erase.mp he₁).1)) +
      editDist (T₁.outerTree s₁ (M.hK₁.subset hs₁K))
        (T₂.outerTree s₂ (M.hK₂.subset (hs₂_eq ▸ M.map_mem_right hs₁K))) ≤ M.cost := by
  rw [editDist_eq_mapDist, editDist_eq_mapDist]
  exact reencoding_four_part_lower_bound_exact M hs₁K he₁ hs₂_eq he₂_eq him₁ him₂

end Papers.arxiv_2308_08484
