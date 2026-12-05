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

public import Papers.arxiv_2308_08484.Gadgets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Reduction Statistics and Forward Correctness

Develops the general `TreeIso` degree/depth/cardinality preservation lemmas, the pruned-vertex to
deleted-leaf injection, exact structural statistics of `redTree1` and `redTree2`, and the forward
direction of the Section 3 X3C reduction (`main.tex:857-861`).

## Main results

* `exists_inj_pruned_to_deleted_leaves`: for any contraction-valid subset `K`, pruned vertices
  inject into deleted leaves via strict descendance.
* `redTree1_verts_card`, `redTree2_verts_card`, `redTree1_leaves_card`, `redTree2_leaves_card`,
  `redTree2_depth_le_four`, `redTree2_deg_le_of_ne_mainRoot`: exact invariants of `T₁` and `T₂`.
* `editDist_redTree_eq_of_hasExactCover`: exact cover implies `editDist T₁ T₂ = 3n - 2k`.
-/

public section

namespace Papers.arxiv_2308_08484

/-! ### General `TreeIso` and pruned-vertex counting helpers -/

section GeneralHelpers

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- For any non-root `v ∈ T.verts`, `T.parent v` is a strict ancestor of `v`. -/
theorem RootedTree.parent_isStrictAncestor' (T : RootedTree V) {v : V} (hv : v ∈ T.verts)
    (hne : v ≠ T.root) : T.IsStrictAncestor (T.parent v) v :=
  (T.isStrictAncestor_iff_parent).mpr ⟨hv, hne, T.isAncestor_refl (T.parent_mem v hv)⟩

/-- A `TreeIso` maps the children of `v` bijectively to the children of `e.toFun v`. -/
theorem TreeIso.map_children {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) :
    T₂.children (e.toFun v) = (T₁.children v).image e.toFun := by
  ext w
  rw [RootedTree.mem_children, Finset.mem_image]
  constructor
  · rintro ⟨hwV, hwr, hpw⟩
    refine ⟨e.invFun w, RootedTree.mem_children.mpr ⟨e.inv_mem w hwV, ?_, ?_⟩, e.right_inv w hwV⟩
    · intro hr; apply hwr; rw [← e.right_inv w hwV, hr, e.map_root]
    · apply e.injOn (T₁.parent_mem _ (e.inv_mem w hwV)) hv
      rw [e.map_parent _ (e.inv_mem w hwV), e.right_inv w hwV, hpw]
  · rintro ⟨u, hu, rfl⟩
    have hum := RootedTree.mem_children.mp hu
    refine ⟨e.map_mem u hum.1, ?_, ?_⟩
    · intro hr; rw [← e.map_root] at hr
      exact hum.2.1 (e.injOn hum.1 T₁.root_mem hr)
    · rw [← e.map_parent u hum.1, hum.2.2]

/-- A `TreeIso` preserves vertex degrees. -/
theorem TreeIso.map_deg {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) : T₂.deg (e.toFun v) = T₁.deg v := by
  rw [RootedTree.deg_eq_card_children, RootedTree.deg_eq_card_children, e.map_children hv]
  exact Finset.card_image_of_injOn fun _ ha _ hb hab ↦
    e.injOn (RootedTree.mem_children.mp ha).1 (RootedTree.mem_children.mp hb).1 hab

/-- A `TreeIso` preserves vertex depths. -/
theorem TreeIso.map_depth {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂)
    {v : V} (hv : v ∈ T₁.verts) : T₂.depth (e.toFun v) = T₁.depth v := by
  suffices ∀ d : ℕ, ∀ u ∈ T₁.verts, T₁.depth u = d → T₂.depth (e.toFun u) = d from
    this (T₁.depth v) v hv rfl
  intro d
  induction d with
  | zero =>
    intro u hu hd
    have hur : u = T₁.root := (T₁.depth_eq_zero_iff hu).mp hd
    rw [hur, e.map_root, T₂.depth_root]
  | succ d ih =>
    intro u hu hd
    have hur : u ≠ T₁.root := by rintro rfl; rw [T₁.depth_root] at hd; omega
    have hfur : e.toFun u ≠ T₂.root := by
      intro hr; rw [← e.map_root] at hr; exact hur (e.injOn hu T₁.root_mem hr)
    have hd1 := T₁.depth_eq_succ_parent hu hur
    have hd2 := T₂.depth_eq_succ_parent (e.map_mem u hu) hfur
    rw [← e.map_parent u hu] at hd2
    have hih := ih (T₁.parent u) (T₁.parent_mem u hu) (by omega)
    omega

/-- A `TreeIso` preserves total vertex count. -/
theorem TreeIso.verts_card_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) :
    T₁.verts.card = T₂.verts.card := by
  have himg : T₁.verts.image e.toFun = T₂.verts := by
    ext w; rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact e.map_mem u hu
    · intro hw; exact ⟨e.invFun w, e.inv_mem w hw, e.right_inv w hw⟩
  rw [← himg]
  exact (Finset.card_image_of_injOn fun _ ha _ hb h ↦ e.injOn ha hb h).symm

/-- A `TreeIso` preserves the number of leaves. -/
theorem TreeIso.leaves_card_eq {T₁ : RootedTree V} {T₂ : RootedTree W} (e : TreeIso T₁ T₂) :
    (T₁.verts.filter T₁.IsLeaf).card = (T₂.verts.filter T₂.IsLeaf).card := by
  have himg : (T₁.verts.filter T₁.IsLeaf).image e.toFun = T₂.verts.filter T₂.IsLeaf := by
    ext w; rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hum := Finset.mem_filter.mp hu
      exact ⟨e.map_mem u hum.1, (e.map_isLeaf_iff hum.1).mpr hum.2⟩
    · rintro ⟨hw, hwl⟩
      refine ⟨e.invFun w, Finset.mem_filter.mpr ⟨e.inv_mem w hw, ?_⟩, e.right_inv w hw⟩
      rw [← e.map_isLeaf_iff (e.inv_mem w hw), e.right_inv w hw]
      exact hwl
  rw [← himg]
  exact (Finset.card_image_of_injOn fun _ ha _ hb hab ↦
    e.injOn (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab).symm

/-- For any `EdgeMergeTree T` and contraction-valid subset `K`, there is an injection from the
pruned vertices `P = {u ∈ V \ K | IsPruned K u}` to the deleted leaves
`Ldel = {ℓ ∈ V \ K | IsLeaf ℓ}` mapping each pruned vertex `u` to a strict leaf descendant of `u`.
-/
theorem exists_inj_pruned_to_deleted_leaves (T : EdgeMergeTree V) {K : Finset V}
    (hK : T.ValidSubset K) :
    ∃ f : V → V,
      (∀ u ∈ (T.verts \ K).filter (T.IsPruned K),
        f u ∈ (T.verts \ K).filter T.IsLeaf ∧ T.IsStrictAncestor u (f u)) ∧
      Set.InjOn f ↑((T.verts \ K).filter (T.IsPruned K)) := by
  classical
  let P := (T.verts \ K).filter (T.IsPruned K)
  let Ldel := (T.verts \ K).filter T.IsLeaf
  have hex : ∀ u ∈ P, ∃ c ∈ T.children u, (T.descendants c ∩ K = ∅) ∧
      ∃ ℓ ∈ Ldel, T.IsAncestor c ℓ := by
    intro u hu
    have hum := Finset.mem_filter.mp hu
    have huT : u ∈ T.verts := (Finset.mem_sdiff.mp hum.1).1
    have huK : u ∉ K := (Finset.mem_sdiff.mp hum.1).2
    have hur : u ≠ T.root := fun h ↦ huK (h ▸ hK.root_mem)
    have hact1 : (T.activeChildren K u).card = 1 := by
      rw [← RootedTree.activeBranchCount_eq_card]; exact hum.2.2.2
    have hsub_act : T.activeChildren K u ⊆ T.children u := T.activeChildren_subset K u
    have hch_ge2 : 2 ≤ (T.children u).card := by
      have hne1 := T.inner_deg u huT hur
      rw [RootedTree.deg_eq_card_children] at hne1
      have hle : (T.activeChildren K u).card ≤ (T.children u).card := Finset.card_le_card hsub_act
      omega
    have hdiff_ne : (T.children u \ T.activeChildren K u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub_act]
      omega
    obtain ⟨c, hc⟩ := hdiff_ne
    have hc_ch : c ∈ T.children u := (Finset.mem_sdiff.mp hc).1
    have hc_inact : c ∉ T.activeChildren K u := (Finset.mem_sdiff.mp hc).2
    have hc_disj : T.descendants c ∩ K = ∅ := by
      by_contra hne
      exact hc_inact (RootedTree.mem_activeChildren.mpr
        ⟨hc_ch, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    have hcm := RootedTree.mem_children.mp hc_ch
    obtain ⟨ℓ, hℓ_leaf, hcℓ⟩ := T.exists_leaf_descendant hcm.1 hcm.2.1
    have hℓK : ℓ ∉ K := by
      intro hmem
      have : ℓ ∈ T.descendants c ∩ K :=
        Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hcℓ, hmem⟩
      rw [hc_disj] at this; exact Finset.notMem_empty _ this
    exact ⟨c, hc_ch, hc_disj, ℓ,
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓ_leaf.1, hℓK⟩, hℓ_leaf⟩, hcℓ⟩
  let f : V → V := fun u ↦ if h : u ∈ P then (hex u h).choose_spec.2.2.choose else u
  refine ⟨f, fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_⟩
  · have huP : u ∈ P := hu
    have hf_eq : f u = (hex u huP).choose_spec.2.2.choose := by simp only [f, huP, ↓reduceDIte]
    rw [hf_eq]
    have hc_sp := (hex u huP).choose_spec
    have hℓ_sp := hc_sp.2.2.choose_spec
    have hcm := RootedTree.mem_children.mp hc_sp.1
    have huc : T.IsStrictAncestor u (hex u huP).choose := by
      have h := T.parent_isStrictAncestor' hcm.1 hcm.2.1
      rwa [hcm.2.2] at h
    exact ⟨hℓ_sp.1, ⟨huc.1.trans hℓ_sp.2, fun h ↦ by
      have h1 := huc.depth_lt; have h2 := hℓ_sp.2.depth_le
      have h3 := congrArg T.depth h; omega⟩⟩
  · by_contra hne
    have hu₁P : u₁ ∈ P := hu₁
    have hu₂P : u₂ ∈ P := hu₂
    have hf₁ : f u₁ = (hex u₁ hu₁P).choose_spec.2.2.choose := by simp only [f, hu₁P, ↓reduceDIte]
    have hf₂ : f u₂ = (hex u₂ hu₂P).choose_spec.2.2.choose := by simp only [f, hu₂P, ↓reduceDIte]
    rw [hf₁, hf₂] at heq
    set c₁ := (hex u₁ hu₁P).choose
    have hc₁ := (hex u₁ hu₁P).choose_spec
    set ℓ₁ := hc₁.2.2.choose
    have hℓ₁ := hc₁.2.2.choose_spec
    set c₂ := (hex u₂ hu₂P).choose
    have hc₂ := (hex u₂ hu₂P).choose_spec
    set ℓ₂ := hc₂.2.2.choose
    have hℓ₂ := hc₂.2.2.choose_spec
    have huc₁ : T.IsStrictAncestor u₁ c₁ := by
      have hm := RootedTree.mem_children.mp hc₁.1
      have h := T.parent_isStrictAncestor' hm.1 hm.2.1; rwa [hm.2.2] at h
    have huc₂ : T.IsStrictAncestor u₂ c₂ := by
      have hm := RootedTree.mem_children.mp hc₂.1
      have h := T.parent_isStrictAncestor' hm.1 hm.2.1; rwa [hm.2.2] at h
    have hu₁ℓ : T.IsAncestor u₁ ℓ₁ := huc₁.1.trans hℓ₁.2
    have hu₂ℓ : T.IsAncestor u₂ ℓ₁ := by rw [heq]; exact huc₂.1.trans hℓ₂.2
    have hcontra : ∀ (a b ca : V), a ∈ P → b ∈ P →
        ca ∈ T.children a → T.descendants ca ∩ K = ∅ →
        T.IsAncestor ca ℓ₁ → T.IsStrictAncestor a b → T.IsAncestor b ℓ₁ → False := by
      intro a b ca _ hbP hca_ch hca_disj hca_ℓ hab hbℓ
      obtain ⟨cb, hcb_ch, hcb_b, _⟩ := T.exists_unique_child_isAncestor hab
      have hcb_eq : cb = ca := by
        have hcb_ℓ : T.IsAncestor cb ℓ₁ := hcb_b.trans hbℓ
        have h1' := T.depth_eq_succ_parent (RootedTree.mem_children.mp hcb_ch).1
          (RootedTree.mem_children.mp hcb_ch).2.1
        have h2' := T.depth_eq_succ_parent (RootedTree.mem_children.mp hca_ch).1
          (RootedTree.mem_children.mp hca_ch).2.1
        rw [(RootedTree.mem_children.mp hcb_ch).2.2] at h1'
        rw [(RootedTree.mem_children.mp hca_ch).2.2] at h2'
        rcases T.isAncestor_total_of_descendant hcb_ℓ hca_ℓ with h | h
        · by_contra hne'
          have hd := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne'⟩; omega
        · by_contra hne'
          have hd := RootedTree.IsStrictAncestor.depth_lt ⟨h, Ne.symm hne'⟩; omega
      have hb_act : (T.activeChildren K b).Nonempty := by
        rw [← Finset.card_pos, ← RootedTree.activeBranchCount_eq_card]
        have := (Finset.mem_filter.mp hbP).2.2.2; omega
      obtain ⟨db, hdb⟩ := hb_act
      obtain ⟨hdb_ch, x, hx⟩ := RootedTree.mem_activeChildren.mp hdb
      have hx_mem := Finset.mem_inter.mp hx
      have hbx : T.IsAncestor b x := by
        have hm := RootedTree.mem_children.mp hdb_ch
        have h1 := T.parent_isStrictAncestor' hm.1 hm.2.1
        rw [hm.2.2] at h1
        exact h1.1.trans (RootedTree.mem_descendants.mp hx_mem.1)
      have hca_x : T.IsAncestor ca x := (hcb_eq ▸ hcb_b).trans hbx
      have : x ∈ T.descendants ca ∩ K :=
        Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hca_x, hx_mem.2⟩
      rw [hca_disj] at this; exact Finset.notMem_empty _ this
    rcases T.isAncestor_total_of_descendant hu₁ℓ hu₂ℓ with h12 | h21
    · exact hcontra u₁ u₂ c₁ hu₁P hu₂P hc₁.1 hc₁.2.1 hℓ₁.2 ⟨h12, hne⟩ hu₂ℓ
    · exact hcontra u₂ u₁ c₂ hu₂P hu₁P hc₂.1 hc₂.2.1 (heq ▸ hℓ₂.2) ⟨h21, Ne.symm hne⟩ hu₁ℓ

end GeneralHelpers

/-! ### Cardinality, leaf, depth, and degree characterizations for `T₁` and `T₂` -/

section TreeStats

/-- Leaf classification for `redTree1`. -/
theorem redTree1_isLeaf_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) (v : RedVert k n) :
    (redTree1 k n hk hn S).IsLeaf v ↔
      (∃ j s t, v = RedVert.elemLeaf j s t) ∨ (∃ j s, v = RedVert.elemSplitLeaf j s) := by
  let T₁ := redTree1 k n hk hn S
  change T₁.IsLeaf v ↔ _
  simp only [RootedTree.isLeaf_iff, RootedTree.deg_eq_card_children, Finset.card_eq_zero,
    T₁, redTree1_toRootedTree]
  cases v with
  | topRoot => simp
  | mainRoot =>
    have hne : (redTree1Rooted k n S).children RedVert.mainRoot ≠ ∅ := by
      rw [redTree1Rooted_children_mainRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.setRoot ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp [hne]
  | setRoot j =>
    have hne : (redTree1Rooted k n S).children (RedVert.setRoot j) ≠ ∅ := by
      rw [redTree1Rooted_children_setRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.elemRoot j 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp [hne]
  | elemRoot j s =>
    have hne : (redTree1Rooted k n S).children (RedVert.elemRoot j s) ≠ ∅ := by
      rw [redTree1Rooted_children_elemRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.elemSplit j s, Finset.mem_insert_self _ _⟩
    simp [hne]
  | elemSplit j s =>
    have hne : (redTree1Rooted k n S).children (RedVert.elemSplit j s) ≠ ∅ := by
      rw [redTree1Rooted_children_elemSplit, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.elemSplitLeaf j s, Finset.mem_insert_self _ _⟩
    simp [hne]
  | elemSplitLeaf j s =>
    rw [redTree1Rooted_children_elemSplitLeaf]; simp
  | elemLeaf j s t =>
    rw [redTree1Rooted_children_elemLeaf]; simp
  | _ => simp

/-- Leaf classification for `redTree2`. -/
theorem redTree2_isLeaf_iff {k n : ℕ} (hk : 1 ≤ k) (v : RedVert k n) :
    (redTree2 k n hk).IsLeaf v ↔
      (∃ i t, v = RedVert.t2ElemLeaf i t) ∨ (∃ i, v = RedVert.t2ElemSplitLeaf i) ∨
      (∃ d s t, v = RedVert.t2DummyElemLeaf d s t) := by
  let T₂ := redTree2 k n hk
  change T₂.IsLeaf v ↔ _
  simp only [RootedTree.isLeaf_iff, RootedTree.deg_eq_card_children, Finset.card_eq_zero,
    T₂, redTree2_toRootedTree]
  cases v with
  | topRoot => simp
  | mainRoot =>
    have hne : (redTree2Rooted k n).children RedVert.mainRoot ≠ ∅ := by
      rw [redTree2Rooted_children_mainRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.t2ElemRoot ⟨0, by omega⟩,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    simp [hne]
  | t2ElemRoot i =>
    have hne : (redTree2Rooted k n).children (RedVert.t2ElemRoot i) ≠ ∅ := by
      rw [redTree2Rooted_children_t2ElemRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.t2ElemSplit i, Finset.mem_insert_self _ _⟩
    simp [hne]
  | t2ElemSplit i =>
    have hne : (redTree2Rooted k n).children (RedVert.t2ElemSplit i) ≠ ∅ := by
      rw [redTree2Rooted_children_t2ElemSplit, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.t2ElemSplitLeaf i, Finset.mem_insert_self _ _⟩
    simp [hne]
  | t2ElemSplitLeaf i =>
    rw [redTree2Rooted_children_t2ElemSplitLeaf]; simp
  | t2ElemLeaf i t =>
    rw [redTree2Rooted_children_t2ElemLeaf]; simp
  | t2DummyRoot d =>
    have hne : (redTree2Rooted k n).children (RedVert.t2DummyRoot d) ≠ ∅ := by
      rw [redTree2Rooted_children_t2DummyRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.t2DummyElemRoot d 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp [hne]
  | t2DummyElemRoot d s =>
    have hne : (redTree2Rooted k n).children (RedVert.t2DummyElemRoot d s) ≠ ∅ := by
      rw [redTree2Rooted_children_t2DummyElemRoot, ← Finset.nonempty_iff_ne_empty]
      exact ⟨RedVert.t2DummyElemLeaf d s ⟨0, by omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp [hne]
  | t2DummyElemLeaf d s t =>
    rw [redTree2Rooted_children_t2DummyElemLeaf]; simp
  | _ => simp

/-- Exact vertex count of `redTree1`: `2 + 10n + 9nk`. -/
theorem redTree1_verts_card (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    (redTree1 k n hk hn S).verts.card = 2 + 10 * n + 9 * n * k := by
  rw [redTree1_verts]
  let A0 : Finset (RedVert k n) := {RedVert.topRoot, RedVert.mainRoot}
  let A1 : Finset (RedVert k n) := Finset.univ.image RedVert.setRoot
  let A2 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemRoot p.1 p.2)
  let A3 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin n × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.elemLeaf p.1.1 p.1.2 p.2)
  let A4 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplit p.1 p.2)
  let A5 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplitLeaf p.1 p.2)
  have heq : redTree1Verts k n = A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 := by
    ext v
    rw [mem_redTree1Verts]
    simp only [A0, A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or, exists_eq, exists_eq',
      RedVert.setRoot.injEq, RedVert.elemRoot.injEq, RedVert.elemLeaf.injEq,
      RedVert.elemSplit.injEq, RedVert.elemSplitLeaf.injEq, exists_and_left, exists_eq_left,
      exists_eq_left']
  rw [heq]
  have hd1 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at h1 h2
    rcases h2 with ⟨_, rfl⟩; rcases h1 with h1 | h1 <;> cases h1
  have hd2 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩; rcases h1 with (h1 | h1) | ⟨_, h1⟩ <;> cases h1
  have hd3 : Disjoint (A0 ∪ A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, _, rfl⟩
    rcases h1 with ((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩ <;> cases h1
  have hd4 : Disjoint (A0 ∪ A1 ∪ A2 ∪ A3) A4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, A4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, _, _, h1⟩ <;> cases h1
  have hd5 : Disjoint (A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4) A5 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [A0, A1, A2, A3, A4, A5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ((((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, _, _, h1⟩) | ⟨_, _, h1⟩ <;>
      cases h1
  rw [Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  have c0 : A0.card = 2 := Finset.card_pair (by simp)
  have c1 : A1.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.setRoot.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c2 : A2.card = 3 * n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.elemRoot.inj h).1 (RedVert.elemRoot.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have c3 : A3.card = 9 * n * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have hi := RedVert.elemLeaf.inj h
      exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; ring
  have c4 : A4.card = 3 * n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.elemSplit.inj h).1 (RedVert.elemSplit.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have c5 : A5.card = 3 * n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.elemSplitLeaf.inj h).1 (RedVert.elemSplitLeaf.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  omega

/-- Exact vertex count of `redTree2`: `2 + 4n + 5k + 9nk` (for `k ≤ n`). -/
theorem redTree2_verts_card (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (redTree2 k n hk).verts.card = 2 + 4 * n + 5 * k + 9 * n * k := by
  rw [redTree2_verts]
  let B0 : Finset (RedVert k n) := {RedVert.topRoot, RedVert.mainRoot}
  let B1 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemRoot
  let B2 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).image (fun p ↦ RedVert.t2ElemLeaf p.1 p.2)
  let B3 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemSplit
  let B4 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemSplitLeaf
  let B5 : Finset (RedVert k n) := Finset.univ.image RedVert.t2DummyRoot
  let B6 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin (n - k) × Fin 3)).image (fun p ↦ RedVert.t2DummyElemRoot p.1 p.2)
  let B7 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin (n - k) × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.t2DummyElemLeaf p.1.1 p.1.2 p.2)
  have heq : redTree2Verts k n = B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    ext v
    rw [mem_redTree2Verts]
    simp only [B0, B1, B2, B3, B4, B5, B6, B7, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or, exists_eq, exists_eq',
      RedVert.t2ElemRoot.injEq, RedVert.t2ElemLeaf.injEq, RedVert.t2ElemSplit.injEq,
      RedVert.t2ElemSplitLeaf.injEq, RedVert.t2DummyRoot.injEq, RedVert.t2DummyElemRoot.injEq,
      RedVert.t2DummyElemLeaf.injEq, exists_and_left, exists_eq_left, exists_eq_left']
  rw [heq]
  have hd1 : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at h1 h2
    rcases h2 with ⟨_, rfl⟩; rcases h1 with h1 | h1 <;> cases h1
  have hd2 : Disjoint (B0 ∪ B1) B2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩; rcases h1 with (h1 | h1) | ⟨_, h1⟩ <;> cases h1
  have hd3 : Disjoint (B0 ∪ B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩; rcases h1 with ((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩ <;> cases h1
  have hd4 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3) B4 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with (((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩ <;> cases h1
  have hd5 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4) B5 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with ((((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩ <;> cases h1
  have hd6 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, B6, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (((((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩ <;>
      cases h1
  have hd7 : Disjoint (B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [B0, B1, B2, B3, B4, B5, B6, B7, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, _, rfl⟩
    rcases h1 with ((((((h1 | h1) | ⟨_, h1⟩) | ⟨_, _, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) | ⟨_, h1⟩) |
      ⟨_, _, h1⟩ <;> cases h1
  rw [Finset.card_union_of_disjoint hd7, Finset.card_union_of_disjoint hd6,
    Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  have c0 : B0.card = 2 := Finset.card_pair (by simp)
  have c1 : B1.card = 3 * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2ElemRoot.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c2 : B2.card = 9 * k * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.t2ElemLeaf.inj h).1 (RedVert.t2ElemLeaf.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have c3 : B3.card = 3 * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2ElemSplit.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c4 : B4.card = 3 * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2ElemSplitLeaf.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c5 : B5.card = n - k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2DummyRoot.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c6 : B6.card = 3 * (n - k) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.t2DummyElemRoot.inj h).1 (RedVert.t2DummyElemRoot.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have c7 : B7.card = 9 * (n - k) * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have hi := RedVert.t2DummyElemLeaf.inj h
      exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; ring
  have hmul : 9 * k * k + 9 * (n - k) * k = 9 * n * k := by
    have : k + (n - k) = n := by omega
    calc 9 * k * k + 9 * (n - k) * k = 9 * (k + (n - k)) * k := by ring
      _ = 9 * n * k := by rw [this]
  omega

/-- Exact leaf count of `redTree1`: `3n + 9nk`. -/
theorem redTree1_leaves_card (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (S : Fin n → Fin 3 → Fin (3 * k)) :
    ((redTree1 k n hk hn S).verts.filter (redTree1 k n hk hn S).IsLeaf).card =
      3 * n + 9 * n * k := by
  let L1 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin n × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.elemLeaf p.1.1 p.1.2 p.2)
  let L2 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).image (fun p ↦ RedVert.elemSplitLeaf p.1 p.2)
  have heq : (redTree1 k n hk hn S).verts.filter (redTree1 k n hk hn S).IsLeaf = L1 ∪ L2 := by
    ext v
    rw [Finset.mem_filter, redTree1_verts, mem_redTree1Verts, redTree1_isLeaf_iff]
    simp only [L1, L2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or, exists_eq,
      exists_eq', and_false, true_and, RedVert.elemLeaf.injEq, RedVert.elemSplitLeaf.injEq,
      exists_and_left, exists_eq_left, exists_eq_left']
  have hdisj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [L1, L2, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  rw [heq, Finset.card_union_of_disjoint hdisj]
  have c1 : L1.card = 9 * n * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have hi := RedVert.elemLeaf.inj h
      exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; ring
  have c2 : L2.card = 3 * n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.elemSplitLeaf.inj h).1 (RedVert.elemSplitLeaf.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  omega

/-- Exact leaf count of `redTree2`: `3k + 9nk` (for `k ≤ n`). -/
theorem redTree2_leaves_card (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((redTree2 k n hk).verts.filter (redTree2 k n hk).IsLeaf).card = 3 * k + 9 * n * k := by
  let L1 : Finset (RedVert k n) :=
    (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).image (fun p ↦ RedVert.t2ElemLeaf p.1 p.2)
  let L2 : Finset (RedVert k n) := Finset.univ.image RedVert.t2ElemSplitLeaf
  let L3 : Finset (RedVert k n) :=
    (Finset.univ : Finset ((Fin (n - k) × Fin 3) × Fin (3 * k))).image
      (fun p ↦ RedVert.t2DummyElemLeaf p.1.1 p.1.2 p.2)
  have heq : (redTree2 k n hk).verts.filter (redTree2 k n hk).IsLeaf = L1 ∪ L2 ∪ L3 := by
    ext v
    rw [Finset.mem_filter, redTree2_verts, mem_redTree2Verts, redTree2_isLeaf_iff]
    simp only [L1, L2, L3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists]
    cases v <;> simp only [reduceCtorEq, exists_false, or_false, false_or, exists_eq,
      exists_eq', and_false, true_and, RedVert.t2ElemLeaf.injEq, RedVert.t2ElemSplitLeaf.injEq,
      RedVert.t2DummyElemLeaf.injEq, exists_and_left, exists_eq_left, exists_eq_left']
  have hd1 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [L1, L2, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  have hd2 : Disjoint (L1 ∪ L2) L3 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [L1, L2, L3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at h1 h2
    rcases h2 with ⟨_, _, _, rfl⟩; rcases h1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have c1 : L1.card = 9 * k * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (RedVert.t2ElemLeaf.inj h).1 (RedVert.t2ElemLeaf.inj h).2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have c2 : L2.card = 3 * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ RedVert.t2ElemSplitLeaf.inj h),
      Finset.card_univ, Fintype.card_fin]
  have c3 : L3.card = 9 * (n - k) * k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have hi := RedVert.t2DummyElemLeaf.inj h
      exact Prod.ext (Prod.ext hi.1 hi.2.1) hi.2.2),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; ring
  have hmul : 9 * k * k + 9 * (n - k) * k = 9 * n * k := by
    have : k + (n - k) = n := by omega
    calc 9 * k * k + 9 * (n - k) * k = 9 * (k + (n - k)) * k := by ring
      _ = 9 * n * k := by rw [this]
  omega

/-- Every vertex of `redTree2` has depth at most `4`. -/
theorem redTree2_depth_le_four {k n : ℕ} (hk : 1 ≤ k) {v : RedVert k n}
    (hv : v ∈ (redTree2 k n hk).verts) : (redTree2 k n hk).depth v ≤ 4 := by
  let T₂ := redTree2 k n hk
  have hiter : ∀ m : ℕ, T₂.parent^[m] v = T₂.root → T₂.depth v ≤ m := by
    intro m hm
    by_contra hgt
    push Not at hgt
    have h1 := T₂.depth_iterate_parent hv (le_of_lt hgt)
    rw [hm, T₂.depth_root] at h1
    omega
  cases v with
  | topRoot => exact (hiter 0 (by simp [T₂])).trans (by omega)
  | mainRoot => exact (hiter 1 (by simp [T₂])).trans (by omega)
  | t2ElemRoot i => exact (hiter 2 (by simp [T₂])).trans (by omega)
  | t2ElemSplit i => exact (hiter 3 (by simp [T₂])).trans (by omega)
  | t2ElemSplitLeaf i => exact hiter 4 (by simp [T₂])
  | t2ElemLeaf i t =>
    by_cases ht : t = i
    · exact hiter 4 (by simp [T₂, ht])
    · exact (hiter 3 (by simp [T₂, ht])).trans (by omega)
  | t2DummyRoot d => exact (hiter 2 (by simp [T₂])).trans (by omega)
  | t2DummyElemRoot d s => exact (hiter 3 (by simp [T₂])).trans (by omega)
  | t2DummyElemLeaf d s t => exact hiter 4 (by simp [T₂])
  | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv

/-- Every vertex of `redTree2` other than `mainRoot` has degree at most `3 * k`. -/
theorem redTree2_deg_le_of_ne_mainRoot {k n : ℕ} (hk : 1 ≤ k) {v : RedVert k n}
    (hv : v ∈ (redTree2 k n hk).verts) (hne : v ≠ RedVert.mainRoot) :
    (redTree2 k n hk).deg v ≤ 3 * k := by
  rw [RootedTree.deg_eq_card_children, redTree2_toRootedTree]
  cases v with
  | topRoot => rw [redTree2Rooted_children_topRoot, Finset.card_singleton]; omega
  | mainRoot => exact absurd rfl hne
  | t2ElemRoot i =>
    rw [redTree2Rooted_children_t2ElemRoot, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2ElemLeaf.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  | t2ElemSplit i => rw [redTree2Rooted_children_t2ElemSplit, Finset.card_pair (by simp)]; omega
  | t2ElemSplitLeaf i => rw [redTree2Rooted_children_t2ElemSplitLeaf, Finset.card_empty]; omega
  | t2ElemLeaf i t => rw [redTree2Rooted_children_t2ElemLeaf, Finset.card_empty]; omega
  | t2DummyRoot d =>
    rw [redTree2Rooted_children_t2DummyRoot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2DummyElemRoot.inj h).2),
      Finset.card_univ, Fintype.card_fin]; omega
  | t2DummyElemRoot d s =>
    rw [redTree2Rooted_children_t2DummyElemRoot,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (RedVert.t2DummyElemLeaf.inj h).2.2),
      Finset.card_univ, Fintype.card_fin]
  | t2DummyElemLeaf d s t =>
    rw [redTree2Rooted_children_t2DummyElemLeaf, Finset.card_empty]; omega
  | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv

end TreeStats

/-! ### Forward direction: `HasExactCover S → editDist T₁ T₂ = 3n - 2k` (`main.tex:857-861`) -/

/-- **Forward Reduction Correctness (`main.tex:857-861`)**: if `S` admits an exact 3-cover,
then `editDist T₁ T₂ = 3n - 2k`. -/
theorem editDist_redTree_eq_of_hasExactCover {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n)
    {S : Fin n → Fin 3 → Fin (3 * k)} (hcov : HasExactCover S) :
    editDist (redTree1 k n hk hn S) (redTree2 k n hk) = 3 * (n : ℝ) - 2 * (k : ℝ) := by
  classical
  let T₁ := redTree1 k n hk hn S
  let T₂ := redTree2 k n hk
  have hge : 3 * (n : ℝ) - 2 * (k : ℝ) ≤ editDist T₁ T₂ := by
    have h := abs_totalPersistence_sub_le_editDist T₁ T₂
    rw [totalPersistence_redTree1_sub_redTree2 k n hk hn hkn S] at h
    have hnn : 0 ≤ 3 * (n : ℝ) - 2 * (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [abs_of_nonneg hnn] at h
    exact h
  obtain ⟨C, hC_card, hC_cov⟩ := hcov
  have hcompl_card : Fintype.card { j : Fin n // j ∉ C } = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hC_card]
  let eDummy : { j : Fin n // j ∉ C } ≃ Fin (n - k) := Fintype.equivFinOfCardEq hcompl_card
  let K₁ : Finset (RedVert k n) := T₁.verts.filter fun v ↦ match v with
    | RedVert.setRoot j => j ∉ C
    | RedVert.elemSplit j _ => j ∈ C
    | RedVert.elemSplitLeaf j _ => j ∈ C
    | _ => True
  have hK₁_sub : K₁ ⊆ T₁.verts := Finset.filter_subset _ _
  have hK₁_root : T₁.root ∈ K₁ := by simp [K₁, T₁]
  have hparIn : ∀ v ∈ K₁, T₁.parentIn K₁ v = match v with
      | RedVert.topRoot => RedVert.topRoot
      | RedVert.mainRoot => RedVert.topRoot
      | RedVert.setRoot _ => RedVert.mainRoot
      | RedVert.elemRoot j _ => if j ∈ C then RedVert.mainRoot else RedVert.setRoot j
      | RedVert.elemSplit j s => RedVert.elemRoot j s
      | RedVert.elemSplitLeaf j s => RedVert.elemSplit j s
      | RedVert.elemLeaf j s t =>
          if j ∈ C then (if t = S j s then RedVert.elemSplit j s else RedVert.elemRoot j s)
          else RedVert.elemRoot j s
      | _ => RedVert.topRoot := by
    intro v hv
    have hvT : v ∈ T₁.verts := hK₁_sub hv
    have hanc1 : ∀ u w, u ∈ T₁.verts → u ≠ T₁.root → T₁.parent u = w → T₁.IsStrictAncestor w u :=
      fun u w hu hne hp ↦ hp ▸ T₁.parent_isStrictAncestor' hu hne
    have hmax_par : ∀ u, u ∈ T₁.verts → u ≠ T₁.root → T₁.parent u ∈ K₁ →
        T₁.parentIn K₁ u = T₁.parent u := fun u hu hne hpK ↦
      T₁.parentIn_eq_of_spec hK₁_root hu hne hpK (T₁.parent_isStrictAncestor' hu hne)
        fun _ _ hxu ↦ (T₁.isStrictAncestor_iff_parent.mp hxu).2.2
    cases v with
    | topRoot => simpa [T₁] using T₁.parentIn_root K₁
    | mainRoot =>
      simpa [T₁] using
        hmax_par RedVert.mainRoot hvT (by simp [T₁]) (by simp [K₁, T₁])
    | setRoot j =>
      simpa [T₁] using
        hmax_par (RedVert.setRoot j) hvT (by simp [T₁]) (by simp [K₁, T₁])
    | elemRoot j s =>
      by_cases hj : j ∈ C
      · simp only [hj, ↓reduceIte]
        have hpa : T₁.IsStrictAncestor RedVert.mainRoot (RedVert.elemRoot j s) := by
          have h1 := hanc1 (RedVert.elemRoot j s) (RedVert.setRoot j) hvT (by simp [T₁])
            (by simp [T₁])
          have h2 := hanc1 (RedVert.setRoot j) RedVert.mainRoot (by simp [T₁]) (by simp [T₁])
            (by simp [T₁])
          exact ⟨h2.1.trans h1.1, by simp⟩
        refine T₁.parentIn_eq_of_spec hK₁_root hvT (by simp [T₁]) (by simp [K₁, T₁]) hpa ?_
        intro x hxK hxu
        have hxp := (T₁.isStrictAncestor_iff_parent.mp hxu).2.2
        rw [redTree1_parent] at hxp
        change T₁.IsAncestor x (RedVert.setRoot j) at hxp
        by_cases hxe : x = RedVert.setRoot j
        · subst hxe; simp [K₁, hj] at hxK
        · have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨hxp, hxe⟩).2.2
          rwa [redTree1_parent] at h2
      · simp only [hj, ↓reduceIte]
        simpa [T₁] using
          hmax_par (RedVert.elemRoot j s) hvT (by simp [T₁])
            (by simp [K₁, T₁, hj])
    | elemSplit j s =>
      simpa [T₁] using
        hmax_par (RedVert.elemSplit j s) hvT (by simp [T₁]) (by simp [K₁, T₁])
    | elemSplitLeaf j s =>
      have hj : j ∈ C := by simpa [K₁, T₁] using hv
      simpa [T₁] using
        hmax_par (RedVert.elemSplitLeaf j s) hvT (by simp [T₁])
          (by simp [K₁, T₁, hj])
    | elemLeaf j s t =>
      by_cases hj : j ∈ C
      · simp only [hj, ↓reduceIte]
        by_cases ht : t = S j s
        · simp only [ht, ↓reduceIte]
          have hpK : T₁.parent (RedVert.elemLeaf j s t) ∈ K₁ := by
            simp [K₁, T₁, ht, hj]
          simpa [T₁, ht] using
            hmax_par (RedVert.elemLeaf j s t) hvT (by simp [T₁]) hpK
        · simp only [ht, ↓reduceIte]
          have hpK : T₁.parent (RedVert.elemLeaf j s t) ∈ K₁ := by
            simp [K₁, T₁, ht]
          simpa [T₁, ht] using
            hmax_par (RedVert.elemLeaf j s t) hvT (by simp [T₁]) hpK
      · simp only [hj, ↓reduceIte]
        by_cases ht : t = S j s
        · have hpa : T₁.IsStrictAncestor (RedVert.elemRoot j s) (RedVert.elemLeaf j s t) := by
            have h1 := hanc1 (RedVert.elemLeaf j s t) (RedVert.elemSplit j s) hvT (by simp [T₁])
              (by simp [T₁, ht])
            have h2 := hanc1 (RedVert.elemSplit j s) (RedVert.elemRoot j s)
              (by simp [T₁]) (by simp [T₁]) (by simp [T₁])
            exact ⟨h2.1.trans h1.1, by simp⟩
          refine T₁.parentIn_eq_of_spec hK₁_root hvT (by simp [T₁]) (by simp [K₁, T₁]) hpa ?_
          intro x hxK hxu
          have hxp := (T₁.isStrictAncestor_iff_parent.mp hxu).2.2
          have hpar_eq : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemSplit j s := by
            simp [T₁, ht]
          rw [hpar_eq] at hxp
          by_cases hxe : x = RedVert.elemSplit j s
          · subst hxe; simp [K₁, hj] at hxK
          · have h2 := (T₁.isStrictAncestor_iff_parent.mp ⟨hxp, hxe⟩).2.2
            rwa [redTree1_parent] at h2
        · have hpK : T₁.parent (RedVert.elemLeaf j s t) ∈ K₁ := by
            simp [K₁, T₁, ht]
          simpa [T₁, ht] using
            hmax_par (RedVert.elemLeaf j s t) hvT (by simp [T₁]) hpK
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT
  let f : RedVert k n → RedVert k n := fun v ↦ match v with
    | RedVert.topRoot => RedVert.topRoot
    | RedVert.mainRoot => RedVert.mainRoot
    | RedVert.setRoot j =>
        if h : j ∉ C then RedVert.t2DummyRoot (eDummy ⟨j, h⟩) else RedVert.topRoot
    | RedVert.elemRoot j s =>
        if h : j ∈ C then RedVert.t2ElemRoot (S j s)
        else RedVert.t2DummyElemRoot (eDummy ⟨j, h⟩) s
    | RedVert.elemLeaf j s t =>
        if h : j ∈ C then RedVert.t2ElemLeaf (S j s) t
        else RedVert.t2DummyElemLeaf (eDummy ⟨j, h⟩) s t
    | RedVert.elemSplit j s => RedVert.t2ElemSplit (S j s)
    | RedVert.elemSplitLeaf j s => RedVert.t2ElemSplitLeaf (S j s)
    | _ => RedVert.topRoot
  let covIdx (i : Fin (3 * k)) : Fin n × Fin 3 := (hC_cov i).choose
  have hcov_mem : ∀ i, (covIdx i).1 ∈ C := fun i ↦ (hC_cov i).choose_spec.1.1
  have hcov_eq : ∀ i, S (covIdx i).1 (covIdx i).2 = i := fun i ↦ (hC_cov i).choose_spec.1.2
  have hcov_uniq : ∀ (j : Fin n) (s : Fin 3), j ∈ C → covIdx (S j s) = (j, s) := by
    intro j s hj
    exact ((hC_cov (S j s)).choose_spec.2 (j, s) ⟨hj, rfl⟩).symm
  let g : RedVert k n → RedVert k n := fun w ↦ match w with
    | RedVert.topRoot => RedVert.topRoot
    | RedVert.mainRoot => RedVert.mainRoot
    | RedVert.t2ElemRoot i => RedVert.elemRoot (covIdx i).1 (covIdx i).2
    | RedVert.t2ElemLeaf i t => RedVert.elemLeaf (covIdx i).1 (covIdx i).2 t
    | RedVert.t2ElemSplit i => RedVert.elemSplit (covIdx i).1 (covIdx i).2
    | RedVert.t2ElemSplitLeaf i => RedVert.elemSplitLeaf (covIdx i).1 (covIdx i).2
    | RedVert.t2DummyRoot d => RedVert.setRoot (eDummy.symm d).1
    | RedVert.t2DummyElemRoot d s => RedVert.elemRoot (eDummy.symm d).1 s
    | RedVert.t2DummyElemLeaf d s t => RedVert.elemLeaf (eDummy.symm d).1 s t
    | _ => RedVert.topRoot
  let hisoR : TreeIso (T₁.restrictRooted K₁ hK₁_sub hK₁_root) T₂.toRootedTree :=
    { toFun := f
      invFun := g
      map_mem := fun v hv ↦ by
        rw [RootedTree.restrictRooted_verts] at hv
        have hvT := hK₁_sub hv
        cases v with
        | topRoot => simp [f, T₂]
        | mainRoot => simp [f, T₂]
        | setRoot j =>
          have hj : j ∉ C := by simpa [K₁, T₁] using hv
          simp [f, T₂, hj]
        | elemRoot j s => by_cases hj : j ∈ C <;> simp [f, T₂, hj]
        | elemLeaf j s t => by_cases hj : j ∈ C <;> simp [f, T₂, hj]
        | elemSplit j s => simp [f, T₂]
        | elemSplitLeaf j s => simp [f, T₂]
        | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT
      inv_mem := fun w hw ↦ by
        rw [RootedTree.restrictRooted_verts]
        cases w with
        | topRoot => simp [g, K₁, T₁]
        | mainRoot => simp [g, K₁, T₁]
        | t2ElemRoot i => simp [g, K₁, T₁]
        | t2ElemLeaf i t => simp [g, K₁, T₁]
        | t2ElemSplit i => simp [g, K₁, T₁, hcov_mem i]
        | t2ElemSplitLeaf i => simp [g, K₁, T₁, hcov_mem i]
        | t2DummyRoot d => simp [g, K₁, T₁, (eDummy.symm d).2]
        | t2DummyElemRoot d s => simp [g, K₁, T₁]
        | t2DummyElemLeaf d s t => simp [g, K₁, T₁]
        | _ => rw [redTree2_verts, mem_redTree2Verts] at hw; simp at hw
      left_inv := fun v hv ↦ by
        rw [RootedTree.restrictRooted_verts] at hv
        have hvT := hK₁_sub hv
        cases v with
        | topRoot => rfl
        | mainRoot => rfl
        | setRoot j =>
          have hj : j ∉ C := by simpa [K₁, T₁] using hv
          simp [f, g, hj]
        | elemRoot j s =>
          by_cases hj : j ∈ C
          · simp [f, g, hj, hcov_uniq j s hj]
          · simp [f, g, hj]
        | elemLeaf j s t =>
          by_cases hj : j ∈ C
          · simp [f, g, hj, hcov_uniq j s hj]
          · simp [f, g, hj]
        | elemSplit j s =>
          have hj : j ∈ C := by simpa [K₁, T₁] using hv
          simp [f, g, hcov_uniq j s hj]
        | elemSplitLeaf j s =>
          have hj : j ∈ C := by simpa [K₁, T₁] using hv
          simp [f, g, hcov_uniq j s hj]
        | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT
      right_inv := fun w hw ↦ by
        cases w with
        | topRoot => rfl
        | mainRoot => rfl
        | t2ElemRoot i => simp [f, g, hcov_mem i, hcov_eq i]
        | t2ElemLeaf i t => simp [f, g, hcov_mem i, hcov_eq i]
        | t2ElemSplit i => simp [f, g, hcov_eq i]
        | t2ElemSplitLeaf i => simp [f, g, hcov_eq i]
        | t2DummyRoot d => simp [f, g, (eDummy.symm d).2]
        | t2DummyElemRoot d s => simp [f, g, (eDummy.symm d).2]
        | t2DummyElemLeaf d s t => simp [f, g, (eDummy.symm d).2]
        | _ => rw [redTree2_verts, mem_redTree2Verts] at hw; simp at hw
      map_root := by simp [f, T₁, T₂]
      map_parent := fun v hv ↦ by
        rw [RootedTree.restrictRooted_verts] at hv
        rw [RootedTree.restrictRooted_parent, hparIn v hv]
        have hvT := hK₁_sub hv
        cases v with
        | topRoot => simp [f, T₂]
        | mainRoot => simp [f, T₂]
        | setRoot j =>
          have hj : j ∉ C := by simpa [K₁, T₁] using hv
          simp [f, T₂, hj]
        | elemRoot j s =>
          by_cases hj : j ∈ C <;> simp [f, T₂, hj]
        | elemSplit j s =>
          have hj : j ∈ C := by simpa [K₁, T₁] using hv
          simp [f, T₂, hj]
        | elemSplitLeaf j s => simp [f, T₂]
        | elemLeaf j s t =>
          by_cases hj : j ∈ C
          · by_cases ht : t = S j s <;> simp [f, T₂, hj, ht]
          · simp [f, T₂, hj]
        | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT }
  have hK₁_valid : T₁.ValidSubset K₁ :=
    { subset := hK₁_sub
      root_mem := hK₁_root
      root_deg := by
        right
        have hd := hisoR.map_deg (v := T₁.root)
          (by rw [RootedTree.restrictRooted_verts]; exact hK₁_root)
        have hT2_rdeg : T₂.deg T₂.root = 1 := by
          rw [RootedTree.deg_eq_card_children, redTree2_toRootedTree, redTree2Rooted_root,
            redTree2Rooted_children_topRoot, Finset.card_singleton]
        have hfr : hisoR.toFun T₁.root = T₂.root := by
          simpa [RootedTree.restrictRooted_root] using hisoR.map_root
        rw [hfr, hT2_rdeg] at hd
        exact hd.symm
      inner_deg := fun v hv hvr ↦ by
        have hd := hisoR.map_deg (v := v) (by rw [RootedTree.restrictRooted_verts]; exact hv)
        have hfv : hisoR.toFun v ∈ T₂.verts :=
          hisoR.map_mem v (by rw [RootedTree.restrictRooted_verts]; exact hv)
        have hfvr : hisoR.toFun v ≠ T₂.root := by
          intro hr
          have hfr : hisoR.toFun T₁.root = T₂.root := by
            simpa [RootedTree.restrictRooted_root] using hisoR.map_root
          rw [← hfr] at hr
          exact hvr (hisoR.injOn (by rw [RootedTree.restrictRooted_verts]; exact hv)
            (by rw [RootedTree.restrictRooted_verts]; exact hK₁_root) hr)
        have hne1 := T₂.inner_deg (hisoR.toFun v) hfv hfvr
        omega
      leaf_preserving := fun v hv hl ↦ by
        have hl2 : T₂.IsLeaf (f v) := (hisoR.map_isLeaf_iff
          (by rw [RootedTree.restrictRooted_verts]; exact hv)).mpr hl
        rw [redTree2_isLeaf_iff] at hl2
        rw [redTree1_isLeaf_iff]
        have hvT := hK₁_sub hv
        cases v with
        | elemLeaf j s t => exact Or.inl ⟨j, s, t, rfl⟩
        | elemSplitLeaf j s => exact Or.inr ⟨j, s, rfl⟩
        | setRoot j =>
          have hj : j ∉ C := by simpa [K₁, T₁] using hv
          simp [f, hj] at hl2
        | elemRoot j s => by_cases hj : j ∈ C <;> simp [f, hj] at hl2
        | topRoot => simp [f] at hl2
        | mainRoot => simp [f] at hl2
        | elemSplit j s => simp [f] at hl2
        | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT }
  let hisoM : TreeIso (T₁.restrict K₁ hK₁_valid).toRootedTree
      (T₂.restrict T₂.verts T₂.validSubset_verts).toRootedTree :=
    { toFun := f
      invFun := g
      map_mem := fun v hv ↦ by
        rw [T₂.restrict_verts]
        rw [T₁.restrict_verts] at hv
        exact hisoR.map_mem v (by rw [RootedTree.restrictRooted_verts]; exact hv)
      inv_mem := fun w hw ↦ by
        rw [T₁.restrict_verts]
        rw [T₂.restrict_verts] at hw
        simpa [RootedTree.restrictRooted_verts] using hisoR.inv_mem w hw
      left_inv := fun v hv ↦ by
        rw [T₁.restrict_verts] at hv
        exact hisoR.left_inv v (by rw [RootedTree.restrictRooted_verts]; exact hv)
      right_inv := fun w hw ↦ by
        rw [T₂.restrict_verts] at hw
        exact hisoR.right_inv w hw
      map_root := by
        rw [T₁.restrict_root, T₂.restrict_root]
        simpa [RootedTree.restrictRooted_root] using hisoR.map_root
      map_parent := fun v hv ↦ by
        rw [T₁.restrict_verts] at hv
        have hfv : f v ∈ T₂.verts :=
          hisoR.map_mem v (by rw [RootedTree.restrictRooted_verts]; exact hv)
        rw [T₁.restrict_toRootedTree, T₂.restrict_toRootedTree,
          RootedTree.restrictRooted_parent, RootedTree.restrictRooted_parent,
          T₂.parentIn_verts_self hfv]
        simpa [RootedTree.restrictRooted_parent] using
          hisoR.map_parent v (by rw [RootedTree.restrictRooted_verts]; exact hv) }
  let M : DeformationMapping T₁ T₂ :=
    { K₁ := K₁
      K₂ := T₂.verts
      hK₁ := hK₁_valid
      hK₂ := T₂.validSubset_verts
      iso := hisoM }
  have hind_ge : ∀ v ∈ M.K₁.erase T₁.root,
      T₂.inducedWeight M.K₂ (M.iso.toFun v) ≤ T₁.inducedWeight M.K₁ v := by
    intro v hv
    have hvK : v ∈ K₁ := (Finset.mem_erase.mp hv).2
    have hvr : v ≠ T₁.root := (Finset.mem_erase.mp hv).1
    change T₂.inducedWeight T₂.verts (f v) ≤ T₁.inducedWeight K₁ v
    have hfvV : f v ∈ T₂.verts :=
      hisoR.map_mem v (by rw [RootedTree.restrictRooted_verts]; exact hvK)
    have hfvr : f v ≠ T₂.root := by
      intro hr
      have hfr : hisoR.toFun T₁.root = T₂.root := by
        simpa [RootedTree.restrictRooted_root] using hisoR.map_root
      exact hvr (hisoR.injOn (by rw [RootedTree.restrictRooted_verts]; exact hvK)
        (by rw [RootedTree.restrictRooted_verts]; exact hK₁_root) (hr.trans hfr.symm))
    rw [T₂.inducedWeight_verts hfvV hfvr]
    have hv_self : T₁.weight v ≤ T₁.inducedWeight K₁ v := by
      rw [T₁.inducedWeight_eq_sum]
      exact Finset.single_le_sum (fun x hx ↦
        le_of_lt (T₁.weight_pos x (RootedTree.mem_canonicalPathSet.mp hx).1
          (RootedTree.mem_canonicalPathSet.mp hx).2.1))
        (T₁.self_mem_canonicalPathSet (hK₁_sub hvK) hvr)
    have hvT := hK₁_sub hvK
    cases v with
    | topRoot => simp [T₁] at hvr
    | mainRoot =>
      simpa [f, T₁, T₂] using hv_self
    | setRoot j =>
      have hj : j ∉ C := by simpa [K₁, T₁] using hvK
      simpa [f, hj, T₁, T₂] using hv_self
    | elemRoot j s =>
      by_cases hj : j ∈ C <;> simpa [f, hj, T₁, T₂] using hv_self
    | elemSplit j s =>
      simpa [f, T₁, T₂] using hv_self
    | elemSplitLeaf j s =>
      simpa [f, T₁, T₂] using hv_self
    | elemLeaf j s t =>
      by_cases hj : j ∈ C
      · by_cases ht : t = S j s <;>
          simpa [f, hj, ht, T₁, T₂] using hv_self
      · by_cases ht : t = S j s
        · have hsp_pr : T₁.IsPruned K₁ (RedVert.elemSplit j s) := by
            refine ⟨by simp [T₁], by simp [K₁, T₁, hj], ?_⟩
            rw [RootedTree.activeBranchCount_eq_card]
            have hact : T₁.activeChildren K₁ (RedVert.elemSplit j s) =
                {RedVert.elemLeaf j s (S j s)} := by
              ext ch
              rw [RootedTree.mem_activeChildren, redTree1_toRootedTree,
                redTree1Rooted_children_elemSplit, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, x, hx⟩
                · have hxm := Finset.mem_inter.mp hx
                  have hleaf : T₁.IsLeaf (RedVert.elemSplitLeaf j s) :=
                    (redTree1_isLeaf_iff hk hn S _).mpr (Or.inr ⟨j, s, rfl⟩)
                  have hxm1 : T₁.IsAncestor (RedVert.elemSplitLeaf j s) x := by
                    simpa [T₁, redTree1_toRootedTree] using hxm.1
                  have hx_eq : x = RedVert.elemSplitLeaf j s := by
                    rcases RootedTree.isAncestor_iff.mp hxm1 with ⟨_, hxV, m, hm⟩
                    cases m with
                    | zero => exact hm
                    | succ m' =>
                      have hdeg0 : T₁.deg (RedVert.elemSplitLeaf j s) = 0 := hleaf.2.2
                      have hmem_ch :
                          T₁.parent^[m'] x ∈ T₁.children (RedVert.elemSplitLeaf j s) := by
                        rw [RootedTree.mem_children]
                        refine ⟨T₁.iterate_parent_mem hxV m', ?_, ?_⟩
                        · intro hr
                          rw [Function.iterate_succ_apply', hr, T₁.parent_root] at hm
                          exact hleaf.2.1 hm.symm
                        · rwa [Function.iterate_succ_apply'] at hm
                      have hpos : 0 < T₁.deg (RedVert.elemSplitLeaf j s) := by
                        rw [RootedTree.deg_eq_card_children]
                        exact Finset.card_pos.mpr ⟨_, hmem_ch⟩
                      omega
                  rw [hx_eq] at hxm; simp [K₁, T₁, hj] at hxm
                · rfl
              · rintro rfl
                exact ⟨Or.inr rfl, RedVert.elemLeaf j s (S j s), Finset.mem_inter.mpr
                  ⟨RootedTree.mem_descendants.mpr (by
                    rw [← redTree1_toRootedTree (hk := hk) (hn := hn)]
                    exact T₁.isAncestor_refl (by simp [T₁])),
                    by simp [K₁, T₁]⟩⟩
            rw [hact, Finset.card_singleton]
          have hsp_mem :
              RedVert.elemSplit j s ∈ T₁.canonicalPathSet K₁ (RedVert.elemLeaf j s t) := by
            rw [RootedTree.mem_canonicalPathSet]
            have hanc : T₁.IsAncestor (RedVert.elemSplit j s) (RedVert.elemLeaf j s t) := by
              have h := T₁.parent_isStrictAncestor' hvT hvr
              have hp : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemSplit j s := by
                simp [T₁, ht]
              rw [hp] at h; exact h.1
            refine ⟨by simp [T₁], by simp [T₁], hanc, fun w _ hsw hwl ↦ ?_⟩
            have hpar : T₁.parent (RedVert.elemLeaf j s t) = RedVert.elemSplit j s := by
              simp [T₁, ht]
            have hw_le := (T₁.isStrictAncestor_iff_parent.mp hwl).2.2
            rw [hpar] at hw_le
            have hweq : w = RedVert.elemSplit j s := hw_le.antisymm hsw
            exact hweq ▸ hsp_pr
          have hpair : ({RedVert.elemLeaf j s t, RedVert.elemSplit j s} : Finset (RedVert k n)) ⊆
              T₁.canonicalPathSet K₁ (RedVert.elemLeaf j s t) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact T₁.self_mem_canonicalPathSet hvT hvr
            · rw [Finset.mem_singleton.mp hx]; exact hsp_mem
          have hsum_le : T₁.weight (RedVert.elemLeaf j s t) + T₁.weight (RedVert.elemSplit j s) ≤
              T₁.inducedWeight K₁ (RedVert.elemLeaf j s t) := by
            rw [T₁.inducedWeight_eq_sum]
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hpair fun x hx _ ↦
              le_of_lt (T₁.weight_pos x (RootedTree.mem_canonicalPathSet.mp hx).1
                (RootedTree.mem_canonicalPathSet.mp hx).2.1)
            rw [Finset.sum_pair (by simp)] at h1
            exact h1
          have hwt_eq : T₂.weight (f (RedVert.elemLeaf j s t)) =
              T₁.weight (RedVert.elemLeaf j s t) + T₁.weight (RedVert.elemSplit j s) := by
            simp only [f, hj, ↓reduceDIte, T₁, T₂, redTree1_weight, redTree2_weight,
              redTree1Weight_elemLeaf, redTree1Weight_elemSplit, redTree2Weight_t2DummyElemLeaf,
              ht, ↓reduceIte]
            subst ht; push_cast; ring
          linarith
        · simpa [f, hj, ht, T₁, T₂] using hv_self
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hvT; simp at hvT
  have hcost : M.cost = 3 * (n : ℝ) - 2 * (k : ℝ) := by
    rw [M.cost_eq_diff_add_two, totalPersistence_redTree1_sub_redTree2 k n hk hn hkn S]
    have hdel2 : T₂.delCost M.K₂ = 0 := T₂.delCost_verts
    have hsum0 : ∑ v ∈ M.K₁.erase T₁.root,
        max 0 (T₂.inducedWeight M.K₂ (M.iso.toFun v) - T₁.inducedWeight M.K₁ v) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ max_eq_left (sub_nonpos.mpr (hind_ge v hv))
    rw [hdel2, hsum0]; ring
  have hle : editDist T₁ T₂ ≤ 3 * (n : ℝ) - 2 * (k : ℝ) := hcost ▸ editDist_le_cost M
  exact le_antisymm hle hge

end Papers.arxiv_2308_08484
