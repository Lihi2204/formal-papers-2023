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

public import Papers.arxiv_2308_08484.EditDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deformation Mappings and Exact Edit-Distance Equivalence

Proves the central structural theorem linking deformation-based edit sequences (`EditReach` /
`editDist`) with static deformation mappings (`DeformationMapping` / `mapDist`) as used in
Sections 2 and 3 of Wetzels, Anders, and Garth (`arXiv:2308.08484`, `main.tex:529-564`).

## Main definitions

* `DeformationMapping`: a static deformation mapping between `T₁` and `T₂`, consisting of
  contraction-valid vertex subsets `K₁ ⊆ V(T₁)`, `K₂ ⊆ V(T₂)` together with a rooted-tree
  isomorphism `T₁|_{K₁} ≃ T₂|_{K₂}`.
* `DeformationMapping.cost`, `DeformationMapping.savedWeight`: mapping cost and saved weight
  satisfying `cost = ‖T₁‖ + ‖T₂‖ - 2 * savedWeight`.
* `mapDist`: minimum deformation-mapping cost `min_M M.cost`.

## Main results

* `editDist_eq_mapDist`: exact equality `editDist T₁ T₂ = mapDist T₁ T₂`.
* `exists_min_deformationMapping`, `exists_min_editReach`: attainment of the minimum edit distance.
* `editDist_eq_zero_iff_iso`: `editDist T₁ T₂ = 0` iff `T₁` and `T₂` are edge-labeled isomorphic.
* `editDist_nat_of_natWeights`: integer-weighted merge trees have natural-number edit distance.
* `DeformationMapping.cost_eq_paper_formula`, `DeformationMapping.cost_eq_diff_add_two`:
  exact Section 2 cost formula (`main.tex:561-563`) and persistence-difference decomposition.
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Ancestor-order and `ValidSubset` perturbation lemmas -/

/-- Any two ancestors of the same vertex `v` in a rooted tree are comparable. -/
theorem RootedTree.isAncestor_total_of_isAncestor (T : RootedTree V) {a b v : V}
    (ha : T.IsAncestor a v) (hb : T.IsAncestor b v) :
    T.IsAncestor a b ∨ T.IsAncestor b a := by
  rcases RootedTree.isAncestor_iff.mp ha with ⟨haV, hvV, k, hk⟩
  rcases RootedTree.isAncestor_iff.mp hb with ⟨hbV, _, m, hm⟩
  by_cases hkm : k ≤ m
  · right
    refine RootedTree.isAncestor_iff.mpr ⟨hbV, haV, m - k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkm, hm]
  · left
    refine RootedTree.isAncestor_iff.mpr ⟨haV, hbV, k - m, ?_⟩
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hk]

/-- Any root-preserving bijection between rooted trees that preserves `IsAncestor` is a
`TreeIso`. -/
@[expose] def TreeIso.of_isAncestor_iff {R₁ : RootedTree V} {R₂ : RootedTree W}
    (f : V → W) (g : W → V)
    (hmap : ∀ v ∈ R₁.verts, f v ∈ R₂.verts)
    (hinv : ∀ w ∈ R₂.verts, g w ∈ R₁.verts)
    (hleft : ∀ v ∈ R₁.verts, g (f v) = v)
    (hright : ∀ w ∈ R₂.verts, f (g w) = w)
    (hroot : f R₁.root = R₂.root)
    (hanc : ∀ u ∈ R₁.verts, ∀ v ∈ R₁.verts, R₂.IsAncestor (f u) (f v) ↔ R₁.IsAncestor u v) :
    TreeIso R₁ R₂ where
  toFun := f
  invFun := g
  map_mem := hmap
  inv_mem := hinv
  left_inv := hleft
  right_inv := hright
  map_root := hroot
  map_parent := fun v hv ↦ by
    by_cases hvr : v = R₁.root
    · subst hvr; rw [R₁.parent_root, hroot, R₂.parent_root]
    · have hfv : f v ∈ R₂.verts := hmap v hv
      have hfvr : f v ≠ R₂.root := by
        intro h; rw [← hroot] at h
        have := congrArg g h
        rw [hleft v hv, hleft R₁.root R₁.root_mem] at this
        exact hvr this
      have hp₁ : R₁.parent v ∈ R₁.verts := R₁.parent_mem v hv
      have hp₂ : R₂.parent (f v) ∈ R₂.verts := R₂.parent_mem (f v) hfv
      have h1_strict : R₂.IsStrictAncestor (f (R₁.parent v)) (f v) := by
        refine ⟨(hanc _ hp₁ v hv).mpr (R₁.parent_isAncestor hv), ?_⟩
        intro heq
        have := congrArg g heq
        rw [hleft _ hp₁, hleft v hv] at this
        exact R₁.parent_ne_self hv hvr this
      have hle1 : R₂.IsAncestor (f (R₁.parent v)) (R₂.parent (f v)) :=
        (R₂.isStrictAncestor_iff_parent.mp h1_strict).2.2
      have h2_strict : R₁.IsStrictAncestor (g (R₂.parent (f v))) v := by
        have hgp : g (R₂.parent (f v)) ∈ R₁.verts := hinv _ hp₂
        refine ⟨(hanc _ hgp v hv).mp ?_, ?_⟩
        · rw [hright _ hp₂]; exact R₂.parent_isAncestor hfv
        · intro heq
          have := congrArg f heq
          rw [hright _ hp₂] at this
          exact R₂.parent_ne_self hfv hfvr this
      have hle2_1 : R₁.IsAncestor (g (R₂.parent (f v))) (R₁.parent v) :=
        (R₁.isStrictAncestor_iff_parent.mp h2_strict).2.2
      have hle2 : R₂.IsAncestor (R₂.parent (f v)) (f (R₁.parent v)) := by
        have := (hanc _ (hinv _ hp₂) _ hp₁).mpr hle2_1
        rwa [hright _ hp₂] at this
      exact hle1.antisymm hle2

/-- Forward map of `TreeIso.of_isAncestor_iff` is `f`. -/
@[simp]
theorem TreeIso.of_isAncestor_iff_toFun {R₁ : RootedTree V} {R₂ : RootedTree W}
    (f : V → W) (g : W → V)
    (hmap : ∀ v ∈ R₁.verts, f v ∈ R₂.verts)
    (hinv : ∀ w ∈ R₂.verts, g w ∈ R₁.verts)
    (hleft : ∀ v ∈ R₁.verts, g (f v) = v)
    (hright : ∀ w ∈ R₂.verts, f (g w) = w)
    (hroot : f R₁.root = R₂.root)
    (hanc : ∀ u ∈ R₁.verts, ∀ v ∈ R₁.verts, R₂.IsAncestor (f u) (f v) ↔ R₁.IsAncestor u v)
    (v : V) :
    (TreeIso.of_isAncestor_iff f g hmap hinv hleft hright hroot hanc).toFun v = f v := rfl

/-- Inverse map of `TreeIso.of_isAncestor_iff` is `g`. -/
@[simp]
theorem TreeIso.of_isAncestor_iff_invFun {R₁ : RootedTree V} {R₂ : RootedTree W}
    (f : V → W) (g : W → V)
    (hmap : ∀ v ∈ R₁.verts, f v ∈ R₂.verts)
    (hinv : ∀ w ∈ R₂.verts, g w ∈ R₁.verts)
    (hleft : ∀ v ∈ R₁.verts, g (f v) = v)
    (hright : ∀ w ∈ R₂.verts, f (g w) = w)
    (hroot : f R₁.root = R₂.root)
    (hanc : ∀ u ∈ R₁.verts, ∀ v ∈ R₁.verts, R₂.IsAncestor (f u) (f v) ↔ R₁.IsAncestor u v)
    (w : W) :
    (TreeIso.of_isAncestor_iff f g hmap hinv hleft hright hroot hanc).invFun w = g w := rfl

/-- `T.restrictRooted T.verts` equals `T.toRootedTree` in `parentIn`. -/
theorem RootedTree.parentIn_verts_self (T : RootedTree V) {v : V} (hv : v ∈ T.verts) :
    T.parentIn T.verts v = T.parent v := by
  by_cases hvr : v = T.root
  · subst hvr; rw [T.parentIn_root, T.parent_root]
  · have hsp := T.parentIn_spec T.root_mem hv hvr
    have h1 := (T.isStrictAncestor_iff_parent.mp hsp.2.1).2.2
    have h2 := hsp.2.2 (T.parent v) (T.parent_mem v hv)
      ⟨T.parent_isAncestor hv, T.parent_ne_self hv hvr⟩
    exact h1.antisymm h2

/-- For `K = T.verts`, every non-root canonical path is the singleton `{v}`. -/
theorem RootedTree.canonicalPathSet_verts_self (T : RootedTree V) {v : V} (hv : v ∈ T.verts)
    (hvr : v ≠ T.root) : T.canonicalPathSet T.verts v = {v} := by
  ext w
  rw [RootedTree.mem_canonicalPathSet, Finset.mem_singleton]
  constructor
  · intro ⟨hwV, _, hwv, hpr⟩
    by_contra hne
    exact (hpr w hwV (T.isAncestor_refl hwV) ⟨hwv, hne⟩).2.1 hwV
  · rintro rfl
    exact ⟨hv, hvr, T.isAncestor_refl hv, fun x _ hvx hxv ↦ absurd (hvx.antisymm hxv.1) hxv.2.symm⟩

/-- For `K = T.verts`, `inducedWeight` recovers `T.weight`. -/
theorem EdgeMergeTree.inducedWeight_verts_self (T : EdgeMergeTree V) {v : V} (hv : v ∈ T.verts)
    (hvr : v ≠ T.root) : T.inducedWeight T.verts v = T.weight v := by
  rw [inducedWeight_eq_sum, T.canonicalPathSet_verts_self hv hvr, Finset.sum_singleton]

/-- For `K = T.verts`, `delCost` is `0`. -/
theorem EdgeMergeTree.delCost_verts_self (T : EdgeMergeTree V) : T.delCost T.verts = 0 :=
  T.delCost_verts

/-- For `K = {T.root}`, `delCost` equals `T.totalPersistence`. -/
theorem EdgeMergeTree.delCost_singleton_root (T : EdgeMergeTree V) :
    T.delCost {T.root} = T.totalPersistence := by
  rw [delCost_eq_sub]
  simp

/-- Shrinking the kept subset `K' ⊆ K` can only enlarge canonical path sets for surviving vertices
`v ∈ K' \ {root}`. -/
theorem RootedTree.canonicalPathSet_subset_of_subset (T : RootedTree V) {K' K : Finset V}
    (hsub : K' ⊆ K) {v : V} (hv : v ∈ K') :
    T.canonicalPathSet K v ⊆ T.canonicalPathSet K' v := by
  intro w hw
  rcases RootedTree.mem_canonicalPathSet.mp hw with ⟨hwV, hwr, hwv, hpr⟩
  refine RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
  have hxpr := hpr x hxV hwx hxv
  refine ⟨hxV, fun hxK' ↦ hxpr.2.1 (hsub hxK'), ?_⟩
  have hle1 : T.activeBranchCount K' x ≤ T.activeBranchCount K x := by
    rw [RootedTree.activeBranchCount_eq_card, RootedTree.activeBranchCount_eq_card]
    refine Finset.card_le_card fun ch hch ↦ ?_
    obtain ⟨hch_m, y, hy⟩ := RootedTree.mem_activeChildren.mp hch
    rw [Finset.mem_inter] at hy
    exact RootedTree.mem_activeChildren.mpr ⟨hch_m, y, Finset.mem_inter.mpr ⟨hy.1, hsub hy.2⟩⟩
  have hge1 : 1 ≤ T.activeBranchCount K' x := by
    obtain ⟨ch, hch, hchv, _⟩ := T.exists_unique_child_isAncestor hxv
    rw [RootedTree.activeBranchCount_eq_card]
    exact Finset.card_pos.mpr ⟨ch, RootedTree.mem_activeChildren.mpr
      ⟨hch, v, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hchv, hv⟩⟩⟩
  have hx1 : T.activeBranchCount K x = 1 := hxpr.2.2
  omega

/-- Shrinking the kept subset `K' ⊆ K` can only increase `inducedWeight` for surviving vertices. -/
theorem EdgeMergeTree.inducedWeight_le_of_subset (T : EdgeMergeTree V) {K' K : Finset V}
    (hsub : K' ⊆ K) {v : V} (hv : v ∈ K') :
    T.inducedWeight K v ≤ T.inducedWeight K' v := by
  rw [inducedWeight_eq_sum, inducedWeight_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (T.canonicalPathSet_subset_of_subset hsub hv) ?_
  intro w hw _
  have hwm := RootedTree.mem_canonicalPathSet.mp hw
  exact le_of_lt (T.weight_pos w hwm.1 hwm.2.1)

/-- If `T.parent c` is not pruned in `K` (and `T.parent c ≠ root`), then `c`'s canonical path
in `K` is the singleton `{c}`, so `inducedWeight K c = T.weight c`. -/
theorem EdgeMergeTree.inducedWeight_eq_weight_of_not_isPruned_parent (T : EdgeMergeTree V)
    {K : Finset V} {c : V} (hc : c ∈ T.verts) (hcr : c ≠ T.root)
    (hpr : ¬ T.IsPruned K (T.parent c)) :
    T.inducedWeight K c = T.weight c := by
  have hset : T.canonicalPathSet K c = {c} := by
    ext w
    rw [RootedTree.mem_canonicalPathSet, Finset.mem_singleton]
    constructor
    · intro ⟨hwV, _, hwc, hcan⟩
      by_contra hne
      have hwp : T.IsAncestor w (T.parent c) :=
        (T.isStrictAncestor_iff_parent.mp ⟨hwc, hne⟩).2.2
      exact hpr (hcan (T.parent c) (T.parent_mem c hc) hwp
        ⟨T.parent_isAncestor hc, T.parent_ne_self hc hcr⟩)
    · rintro rfl
      exact ⟨hc, hcr, T.isAncestor_refl hc,
        fun x _ hcx hxc ↦ absurd (hcx.antisymm hxc.1) hxc.2.symm⟩
  rw [inducedWeight_eq_sum, hset, Finset.sum_singleton]

/-- Replacing a single non-root vertex `a ∈ K` by `b ∈ T.verts \ K` that has the exact same
ancestor relations with `K \ {a}` (and is a leaf whenever `a` is a leaf) preserves `ValidSubset`
and yields a `TreeIso` between the induced rooted trees. -/
theorem EdgeMergeTree.validSubset_replace_vertex (T : EdgeMergeTree V) {K : Finset V}
    (hK : T.ValidSubset K) {a b : V} (haK : a ∈ K) (har : a ≠ T.root)
    (hbV : b ∈ T.verts) (hbK : b ∉ K)
    (hanc_l : ∀ x ∈ K.erase a, T.IsAncestor x b ↔ T.IsAncestor x a)
    (hanc_r : ∀ x ∈ K.erase a, T.IsAncestor b x ↔ T.IsAncestor a x)
    (hleaf : T.IsLeaf a → T.IsLeaf b) :
    T.ValidSubset (insert b (K.erase a)) := by
  set K' : Finset V := insert b (K.erase a)
  have hsub' : K' ⊆ T.verts := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbV
    · exact hK.subset (Finset.mem_erase.mp hx).2
  have hr' : T.root ∈ K' :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨har.symm, hK.root_mem⟩)
  let f : V → V := fun x ↦ if x = a then b else x
  let g : V → V := fun y ↦ if y = b then a else y
  have hba : b ≠ a := fun h ↦ hbK (h ▸ haK)
  let hiso : TreeIso (T.restrictRooted K hK.subset hK.root_mem)
      (T.restrictRooted K' hsub' hr') := by
    refine TreeIso.of_isAncestor_iff f g ?_ ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [restrictRooted_verts] at hv ⊢
      by_cases hva : v = a
      · simp [f, hva, K']
      · simp only [f, hva, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩)
    · intro w hw
      rw [restrictRooted_verts] at hw ⊢
      by_cases hwb : w = b
      · simp [g, hwb, haK]
      · simp only [g, hwb, ↓reduceIte]
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · exact (Finset.mem_erase.mp hw).2
    · intro v hv
      rw [restrictRooted_verts] at hv
      by_cases hva : v = a
      · simp [f, g, hva]
      · have hvb : v ≠ b := fun h ↦ hbK (h ▸ hv)
        simp [f, g, hva, hvb]
    · intro w hw
      rw [restrictRooted_verts] at hw
      by_cases hwb : w = b
      · simp [f, g, hwb]
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
          simp [f, g, hwb, hwa]
    · simp [f, har.symm]
    · intro u hu v hv
      rw [restrictRooted_verts] at hu hv
      have hfu : f u ∈ K' := by
        by_cases hua : u = a
        · simp [f, hua, K']
        · simp only [f, hua, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hua, hu⟩)
      have hfv : f v ∈ K' := by
        by_cases hva : v = a
        · simp [f, hva, K']
        · simp only [f, hva, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩)
      rw [T.restrictRooted_isAncestor_iff hsub' hr' hfu hfv,
        T.restrictRooted_isAncestor_iff hK.subset hK.root_mem hu hv]
      by_cases hua : u = a <;> by_cases hva : v = a
      · subst hua; subst hva
        simp [f, T.isAncestor_refl hbV, T.isAncestor_refl (hK.subset haK)]
      · subst hua
        simp only [f, ↓reduceIte, hva]
        exact hanc_r v (Finset.mem_erase.mpr ⟨hva, hv⟩)
      · subst hva
        simp only [f, ↓reduceIte, hua]
        exact hanc_l u (Finset.mem_erase.mpr ⟨hua, hu⟩)
      · simp [f, hua, hva]
  refine ⟨hsub', hr', ?_, ?_, ?_⟩
  · have hcard : K'.card = K.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hbK (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem haK, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, haK⟩)]
    rcases hK.root_deg with h1 | h1
    · left; exact hcard.trans h1
    · right
      have hdeg := hiso.deg_eq (by rw [restrictRooted_verts]; exact hK.root_mem)
      have hfr : hiso.toFun T.root = T.root := by
        simp [hiso, TreeIso.of_isAncestor_iff, f, har.symm]
      rw [hfr] at hdeg
      exact hdeg.trans h1
  · intro w hw hwr
    have hgw : hiso.invFun w ∈ K := by
      simpa [restrictRooted_verts] using hiso.inv_mem w (by rw [restrictRooted_verts]; exact hw)
    have hgw_ne : hiso.invFun w ≠ T.root := by
      intro hr
      have := congrArg hiso.toFun hr
      rw [hiso.right_inv w (by rw [restrictRooted_verts]; exact hw)] at this
      have hmr : hiso.toFun T.root = T.root := by
        simpa [restrictRooted_root] using hiso.map_root
      rw [hmr] at this
      exact hwr this
    have hdeg := hiso.deg_eq (by rw [restrictRooted_verts]; exact hgw)
    rw [hiso.right_inv w (by rw [restrictRooted_verts]; exact hw)] at hdeg
    rw [hdeg]
    exact hK.inner_deg _ hgw hgw_ne
  · intro w hw hwleaf
    have hgw : hiso.invFun w ∈ K := by
      simpa [restrictRooted_verts] using hiso.inv_mem w (by rw [restrictRooted_verts]; exact hw)
    have hgw_leaf : (T.restrictRooted K hK.subset hK.root_mem).IsLeaf (hiso.invFun w) := by
      have hiff := hiso.map_isLeaf_iff (by rw [restrictRooted_verts]; exact hgw)
      rw [hiso.right_inv w (by rw [restrictRooted_verts]; exact hw)] at hiff
      exact hiff.mp hwleaf
    have hgw_Tleaf : T.IsLeaf (hiso.invFun w) := hK.leaf_preserving _ hgw hgw_leaf
    by_cases hwb : w = b
    · subst hwb
      have hga : hiso.invFun w = a := by simp [hiso, TreeIso.of_isAncestor_iff, g]
      rw [hga] at hgw_Tleaf
      exact hleaf hgw_Tleaf
    · have hgw_eq : hiso.invFun w = w := by simp [hiso, TreeIso.of_isAncestor_iff, g, hwb]
      rwa [hgw_eq] at hgw_Tleaf

/-- The `TreeIso` induced by replacing a single vertex `a ∈ K` with `b ∉ K`. -/
noncomputable def EdgeMergeTree.replaceVertexTreeIso (T : EdgeMergeTree V) {K : Finset V}
    (hK : T.ValidSubset K) {a b : V} (haK : a ∈ K) (har : a ≠ T.root)
    (hbV : b ∈ T.verts) (hbK : b ∉ K)
    (hanc_l : ∀ x ∈ K.erase a, T.IsAncestor x b ↔ T.IsAncestor x a)
    (hanc_r : ∀ x ∈ K.erase a, T.IsAncestor b x ↔ T.IsAncestor a x)
    (hK' : T.ValidSubset (insert b (K.erase a))) :
    TreeIso (T.restrict K hK).toRootedTree (T.restrict (insert b (K.erase a)) hK').toRootedTree :=
  TreeIso.of_isAncestor_iff (fun x ↦ if x = a then b else x) (fun y ↦ if y = b then a else y)
    (fun v hv ↦ by
      rw [restrict_verts] at hv ⊢
      by_cases hva : v = a
      · simp [hva]
      · simp only [hva, ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩))
    (fun w hw ↦ by
      rw [restrict_verts] at hw ⊢
      by_cases hwb : w = b
      · simp [hwb, haK]
      · simp only [hwb, ↓reduceIte]
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · exact (Finset.mem_erase.mp hw).2)
    (fun v hv ↦ by
      rw [restrict_verts] at hv
      by_cases hva : v = a
      · simp [hva]
      · have hvb : v ≠ b := fun h ↦ hbK (h ▸ hv)
        simp [hva, hvb])
    (fun w hw ↦ by
      rw [restrict_verts] at hw
      by_cases hwb : w = b
      · simp [hwb]
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact absurd rfl hwb
        · have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
          simp [hwb, hwa])
    (by simp [har.symm])
    (fun u hu v hv ↦ by
      rw [restrict_verts] at hu hv
      have hfu : (if u = a then b else u) ∈ insert b (K.erase a) := by
        by_cases hua : u = a
        · simp [hua]
        · simp only [hua, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hua, hu⟩)
      have hfv : (if v = a then b else v) ∈ insert b (K.erase a) := by
        by_cases hva : v = a
        · simp [hva]
        · simp only [hva, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hva, hv⟩)
      rw [restrict_toRootedTree, restrict_toRootedTree,
        T.restrictRooted_isAncestor_iff hK'.subset hK'.root_mem hfu hfv,
        T.restrictRooted_isAncestor_iff hK.subset hK.root_mem hu hv]
      by_cases hua : u = a <;> by_cases hva : v = a
      · subst hua; subst hva
        simp [T.isAncestor_refl hbV, T.isAncestor_refl (hK.subset haK)]
      · subst hua; simp only [↓reduceIte, hva]
        exact hanc_r v (Finset.mem_erase.mpr ⟨hva, hv⟩)
      · subst hva; simp only [↓reduceIte, hua]
        exact hanc_l u (Finset.mem_erase.mpr ⟨hua, hu⟩)
      · simp [hua, hva])

/-- `toFun` of `replaceVertexTreeIso` replaces `a` by `b` and fixes all other vertices. -/
theorem EdgeMergeTree.replaceVertexTreeIso_toFun (T : EdgeMergeTree V) {K : Finset V}
    (hK : T.ValidSubset K) {a b : V} (haK : a ∈ K) (har : a ≠ T.root)
    (hbV : b ∈ T.verts) (hbK : b ∉ K)
    (hanc_l : ∀ x ∈ K.erase a, T.IsAncestor x b ↔ T.IsAncestor x a)
    (hanc_r : ∀ x ∈ K.erase a, T.IsAncestor b x ↔ T.IsAncestor a x)
    (hK' : T.ValidSubset (insert b (K.erase a))) (x : V) :
    (T.replaceVertexTreeIso hK haK har hbV hbK hanc_l hanc_r hK').toFun x =
      if x = a then b else x := by rfl

/-! ### Static deformation mappings (`main.tex:529-564`) -/

/-- A static deformation mapping between edge merge trees `T₁` and `T₂` (`main.tex:529-564`):
contraction-valid vertex subsets `K₁ ⊆ V(T₁)` and `K₂ ⊆ V(T₂)` together with a rooted-tree
isomorphism `T₁|_{K₁} ≃ T₂|_{K₂}`. -/
structure DeformationMapping
    (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) where
  /-- Kept vertex subset of `T₁`. -/
  K₁ : Finset V
  /-- Kept vertex subset of `T₂`. -/
  K₂ : Finset W
  /-- `K₁` is contraction-valid in `T₁`. -/
  hK₁ : T₁.ValidSubset K₁
  /-- `K₂` is contraction-valid in `T₂`. -/
  hK₂ : T₂.ValidSubset K₂
  /-- Rooted-tree isomorphism between the two induced trees. -/
  iso : TreeIso (T₁.restrict K₁ hK₁).toRootedTree (T₂.restrict K₂ hK₂).toRootedTree

namespace DeformationMapping

/-- The relabeling cost component of a deformation mapping. -/
noncomputable def relabelCost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : ℝ :=
  ∑ v ∈ M.K₁.erase T₁.root, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|

/-- The total deformation-mapping cost `c(M)` (`main.tex:561-563`): contraction costs on both
trees plus induced-edge relabeling costs. -/
noncomputable def cost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : ℝ :=
  T₁.delCost M.K₁ + M.relabelCost + T₂.delCost M.K₂

/-- Total shared (saved) weight `∑_{v ∈ K₁ \ {r₁}} min(ℓ₁(v), ℓ₂(π v))`. -/
noncomputable def savedWeight {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : ℝ :=
  ∑ v ∈ M.K₁.erase T₁.root, min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v))

/-- Equation lemma for `DeformationMapping.relabelCost`. -/
theorem relabelCost_eq_sum {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.relabelCost = ∑ v ∈ M.K₁.erase T₁.root,
      |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by rfl

/-- Equation lemma for `DeformationMapping.cost`. -/
theorem cost_eq {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.cost = T₁.delCost M.K₁ + M.relabelCost + T₂.delCost M.K₂ := by rfl

/-- Equation lemma for `DeformationMapping.savedWeight`. -/
theorem savedWeight_eq_sum {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.savedWeight = ∑ v ∈ M.K₁.erase T₁.root,
      min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by rfl

/-- Sum of `T₂.inducedWeight` over `K₂ \ {r₂}` reindexed along `M.iso`. -/
theorem sum_inducedWeight_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    ∑ w ∈ M.K₂.erase T₂.root, T₂.inducedWeight M.K₂ w =
      ∑ v ∈ M.K₁.erase T₁.root, T₂.inducedWeight M.K₂ (M.iso.toFun v) := by
  symm
  refine Finset.sum_bij (fun v _ ↦ M.iso.toFun v) (fun v hv ↦ ?_)
    (fun _ hu _ hv h ↦ M.iso.injOn (by rw [restrict_verts]; exact (Finset.mem_erase.mp hu).2)
      (by rw [restrict_verts]; exact (Finset.mem_erase.mp hv).2) h)
    (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hv ⊢
    refine ⟨?_, ?_⟩
    · intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [← hmr] at hr
      exact hv.1 (M.iso.injOn (by rw [restrict_verts]; exact hv.2)
        (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
    · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2)
  · rw [Finset.mem_erase] at hw
    have hinv : M.iso.invFun w ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hw.2)
    refine ⟨M.iso.invFun w, Finset.mem_erase.mpr ⟨?_, hinv⟩,
      M.iso.right_inv w (by rw [restrict_verts]; exact hw.2)⟩
    intro hr
    have := congrArg M.iso.toFun hr
    rw [M.iso.right_inv w (by rw [restrict_verts]; exact hw.2)] at this
    have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
    rw [hmr] at this
    exact hw.1 this

/-- Paper formula (`main.tex:561-563`):
`cost(M) = ‖T₁‖ + ‖T₂‖ + ∑_{v ∈ K₁ \ {r₁}} (|ℓ₁(v) - ℓ₂(π v)| - ℓ₁(v) - ℓ₂(π v))`. -/
theorem cost_eq_paper_formula {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.cost = T₁.totalPersistence + T₂.totalPersistence +
      ∑ v ∈ M.K₁.erase T₁.root,
        (|T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| -
          T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)) := by
  unfold cost relabelCost
  rw [delCost_eq_sub, delCost_eq_sub, M.sum_inducedWeight_right]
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

/-- Key algebraic identity: `cost(M) = ‖T₁‖ + ‖T₂‖ - 2 * savedWeight(M)`. -/
theorem cost_eq_totalPersistence_sub_two_savedWeight {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.cost = T₁.totalPersistence + T₂.totalPersistence - 2 * M.savedWeight := by
  rw [M.cost_eq_paper_formula]
  unfold savedWeight
  rw [Finset.mul_sum]
  have hterm : ∀ a b : ℝ, |a - b| - a - b = -(2 * min a b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hsum :
      ∑ v ∈ M.K₁.erase T₁.root,
        (|T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| -
          T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)) =
      -(∑ v ∈ M.K₁.erase T₁.root,
        2 * min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ hterm _ _
  linarith

/-- Persistence-difference decomposition used in Section 3 (X3C reduction):
`cost(M) = (‖T₁‖ - ‖T₂‖) + 2 * delCost(T₂, K₂) + 2 * ∑_{v ∈ K₁ \ {r₁}} max(0, ℓ₂(π v) - ℓ₁(v))`. -/
theorem cost_eq_diff_add_two {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) :
    M.cost = (T₁.totalPersistence - T₂.totalPersistence) + 2 * T₂.delCost M.K₂ +
      2 * ∑ v ∈ M.K₁.erase T₁.root,
        max 0 (T₂.inducedWeight M.K₂ (M.iso.toFun v) - T₁.inducedWeight M.K₁ v) := by
  rw [M.cost_eq_totalPersistence_sub_two_savedWeight]
  unfold savedWeight
  rw [delCost_eq_sub, M.sum_inducedWeight_right]
  have hterm : ∀ a b : ℝ, min a b + max 0 (b - a) = b := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]; ring
  have hsum :
      (∑ v ∈ M.K₁.erase T₁.root,
        min (T₁.inducedWeight M.K₁ v) (T₂.inducedWeight M.K₂ (M.iso.toFun v))) +
      (∑ v ∈ M.K₁.erase T₁.root,
        max 0 (T₂.inducedWeight M.K₂ (M.iso.toFun v) - T₁.inducedWeight M.K₁ v)) =
      ∑ v ∈ M.K₁.erase T₁.root, T₂.inducedWeight M.K₂ (M.iso.toFun v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hterm _ _
  linarith

/-- Every deformation mapping has nonnegative cost. -/
theorem cost_nonneg {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : 0 ≤ M.cost := by
  unfold cost relabelCost
  have h1 : 0 ≤ T₁.delCost M.K₁ := T₁.delCost_nonneg M.K₁
  have h2 : 0 ≤ T₂.delCost M.K₂ := T₂.delCost_nonneg M.K₂
  have h3 : 0 ≤ ∑ v ∈ M.K₁.erase T₁.root,
      |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- The identity deformation mapping from `T` to `T` (keeping all vertices). -/
noncomputable def id (T : EdgeMergeTree V) : DeformationMapping T T where
  K₁ := T.verts
  K₂ := T.verts
  hK₁ := T.validSubset_verts
  hK₂ := T.validSubset_verts
  iso := TreeIso.refl _

/-- The identity deformation mapping has cost `0`. -/
@[simp]
theorem cost_id (T : EdgeMergeTree V) : (DeformationMapping.id T).cost = 0 := by
  unfold cost relabelCost
  simp [id, T.delCost_verts_self]

/-- The trivial root-only deformation mapping between any two merge trees. -/
noncomputable def trivial (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    DeformationMapping T₁ T₂ where
  K₁ := {T₁.root}
  K₂ := {T₂.root}
  hK₁ := T₁.validSubset_singleton_root
  hK₂ := T₂.validSubset_singleton_root
  iso :=
    { toFun := fun _ ↦ T₂.root
      invFun := fun _ ↦ T₁.root
      map_mem := fun _ _ ↦ by simp
      inv_mem := fun _ _ ↦ by simp
      left_inv := fun v hv ↦ by
        rw [restrict_verts, Finset.mem_singleton] at hv; exact hv.symm
      right_inv := fun w hw ↦ by
        rw [restrict_verts, Finset.mem_singleton] at hw; exact hw.symm
      map_root := by simp
      map_parent := fun _ _ ↦ by simp }

/-- The trivial root-only mapping has cost `‖T₁‖ + ‖T₂‖`. -/
@[simp]
theorem cost_trivial (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    (DeformationMapping.trivial T₁ T₂).cost = T₁.totalPersistence + T₂.totalPersistence := by
  unfold cost relabelCost
  simp [trivial, T₁.delCost_singleton_root, T₂.delCost_singleton_root]

/-- Symmetry of deformation mappings. -/
noncomputable def symm {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : DeformationMapping T₂ T₁ where
  K₁ := M.K₂
  K₂ := M.K₁
  hK₁ := M.hK₂
  hK₂ := M.hK₁
  iso := M.iso.symm

/-- Symmetric deformation mappings have equal cost. -/
@[simp]
theorem cost_symm {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : M.symm.cost = M.cost := by
  rw [M.symm.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight]
  have hsw : M.symm.savedWeight = M.savedWeight := by
    unfold savedWeight
    refine Finset.sum_bij (fun w _ ↦ M.iso.invFun w) (fun w hw ↦ ?_)
      (fun _ hu _ hv h ↦ M.iso.symm.injOn
        (by rw [restrict_verts]; exact (Finset.mem_erase.mp hu).2)
        (by rw [restrict_verts]; exact (Finset.mem_erase.mp hv).2) h)
      (fun v hv ↦ ?_) (fun w hw ↦ ?_)
    · rw [Finset.mem_erase] at hw ⊢
      have hinv : M.iso.invFun w ∈ M.K₁ := by
        simpa [restrict_verts] using M.iso.inv_mem w (by rw [restrict_verts]; exact hw.2)
      refine ⟨?_, hinv⟩
      intro hr
      have := congrArg M.iso.toFun hr
      rw [M.iso.right_inv w (by rw [restrict_verts]; exact hw.2)] at this
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hmr] at this
      exact hw.1 this
    · rw [Finset.mem_erase] at hv
      have hfv : M.iso.toFun v ∈ M.K₂ := by
        simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv.2)
      refine ⟨M.iso.toFun v, Finset.mem_erase.mpr ⟨?_, hfv⟩,
        M.iso.left_inv v (by rw [restrict_verts]; exact hv.2)⟩
      intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [← hmr] at hr
      exact hv.1 (M.iso.injOn (by rw [restrict_verts]; exact hv.2)
        (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
    · rw [Finset.mem_erase] at hw
      simp only [symm, TreeIso.symm_toFun, M.iso.right_inv w (by rw [restrict_verts]; exact hw.2),
        min_comm]
  rw [hsw]; ring

end DeformationMapping

/-- Minimum cost over all static deformation mappings between `T₁` and `T₂`. -/
noncomputable def mapDist (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) : ℝ :=
  sInf { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c }

/-- The set of costs realized by deformation mappings between `T₁` and `T₂` is finite. -/
theorem finite_deformationMapping_costs (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c }.Finite := by
  classical
  let α := Σ (K₁ : T₁.verts.powerset) (K₂ : T₂.verts.powerset), (K₁.1 → K₂.1)
  have : Finite α := inferInstance
  let costOf : α → ℝ := fun ⟨K₁, K₂, f⟩ ↦
    T₁.totalPersistence + T₂.totalPersistence -
      2 * ∑ v ∈ K₁.1.attach,
        if v.1 = T₁.root then 0
        else min (T₁.inducedWeight K₁.1 v.1) (T₂.inducedWeight K₂.1 (f v).1)
  refine (Set.finite_range costOf).subset ?_
  rintro c ⟨M, rfl⟩
  let f : M.K₁ → M.K₂ := fun v ↦
    ⟨M.iso.toFun v.1, by
      simpa [restrict_verts] using M.iso.map_mem v.1 (by rw [restrict_verts]; exact v.2)⟩
  refine ⟨⟨⟨M.K₁, Finset.mem_powerset.mpr M.hK₁.subset⟩,
    ⟨M.K₂, Finset.mem_powerset.mpr M.hK₂.subset⟩, f⟩, ?_⟩
  rw [M.cost_eq_totalPersistence_sub_two_savedWeight]
  simp only [costOf, DeformationMapping.savedWeight]
  congr 2
  have hsum :
      ∑ v ∈ M.K₁.attach,
        (if v.1 = T₁.root then (0 : ℝ)
         else min (T₁.inducedWeight M.K₁ v.1) (T₂.inducedWeight M.K₂ (f v).1)) =
      ∑ v ∈ M.K₁.attach.filter (fun v ↦ v.1 ≠ T₁.root),
        min (T₁.inducedWeight M.K₁ v.1) (T₂.inducedWeight M.K₂ (f v).1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ by by_cases h : v.1 = T₁.root <;> simp [h]
  rw [hsum]
  refine Finset.sum_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hv
    exact Finset.mem_erase.mpr ⟨hv.2, v.2⟩
  · rw [Finset.mem_erase] at hv
    exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv.1⟩, rfl⟩

/-- `mapDist` is always attained by an optimal `DeformationMapping`. -/
theorem exists_min_deformationMapping (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    ∃ M : DeformationMapping T₁ T₂, M.cost = mapDist T₁ T₂ := by
  have hfin := finite_deformationMapping_costs T₁ T₂
  have hne : { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c }.Nonempty :=
    ⟨_, DeformationMapping.trivial T₁ T₂, rfl⟩
  have hSne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  let c₀ := hfin.toFinset.min' hSne
  have hc₀_mem : c₀ ∈ { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c } :=
    (Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem _ hSne)
  obtain ⟨M, hM⟩ := hc₀_mem
  refine ⟨M, ?_⟩
  have hbdd : BddBelow { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c } :=
    ⟨0, by rintro c ⟨N, rfl⟩; exact N.cost_nonneg⟩
  have heq : mapDist T₁ T₂ = c₀ :=
    le_antisymm (csInf_le hbdd ⟨M, hM⟩)
      (le_csInf hne fun c hc ↦ Finset.min'_le _ _ ((Set.Finite.mem_toFinset hfin).mpr hc))
  rw [heq, hM]

/-- `mapDist T₁ T₂ ≤ M.cost` for every deformation mapping `M`. -/
theorem mapDist_le {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : mapDist T₁ T₂ ≤ M.cost :=
  csInf_le (⟨0, by rintro c ⟨N, rfl⟩; exact N.cost_nonneg⟩ :
    BddBelow { c : ℝ | ∃ M : DeformationMapping T₁ T₂, M.cost = c }) ⟨M, rfl⟩

/-! ### Upper bound: `editDist ≤ mapDist` -/

/-- Every deformation mapping `M : DeformationMapping T₁ T₂` yields an edit sequence
`EditReach T₁ T₂ M.cost`. -/
theorem exists_editReach_of_deformationMapping {T₁ T₂ : EdgeMergeTree V}
    (M : DeformationMapping T₁ T₂) : EditReach T₁ T₂ M.cost := by
  have h1 : EditReach T₁ (T₁.restrict M.K₁ M.hK₁) (T₁.delCost M.K₁) :=
    exists_editReach_restrict T₁ M.K₁ M.hK₁
  have h2 : EditReach (T₁.restrict M.K₁ M.hK₁) (T₂.restrict M.K₂ M.hK₂) M.relabelCost := by
    have hre := exists_editReach_of_treeIso M.iso
    have heq :
        ∑ v ∈ (T₁.restrict M.K₁ M.hK₁).verts.erase (T₁.restrict M.K₁ M.hK₁).root,
          |(T₁.restrict M.K₁ M.hK₁).weight v - (T₂.restrict M.K₂ M.hK₂).weight (M.iso.toFun v)| =
        M.relabelCost := by
      unfold DeformationMapping.relabelCost
      simp only [restrict_verts, restrict_root, restrict_weight]
    rwa [heq] at hre
  have h3 : EditReach (T₂.restrict M.K₂ M.hK₂) T₂ (T₂.delCost M.K₂) :=
    (exists_editReach_restrict T₂ M.K₂ M.hK₂).symm
  exact (h1.trans h2).trans h3

/-- `editDist T₁ T₂ ≤ M.cost` for every deformation mapping `M`. -/
theorem editDist_le_cost {T₁ T₂ : EdgeMergeTree V} (M : DeformationMapping T₁ T₂) :
    editDist T₁ T₂ ≤ M.cost :=
  editDist_le_of_editReach (exists_editReach_of_deformationMapping M)

/-- Upper bound `editDist T₁ T₂ ≤ mapDist T₁ T₂`. -/
theorem editDist_le_mapDist (T₁ T₂ : EdgeMergeTree V) : editDist T₁ T₂ ≤ mapDist T₁ T₂ := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping T₁ T₂
  rw [← hM]
  exact editDist_le_cost M

/-! ### Perturbation and branching helpers for single edit steps -/

theorem min_sub_min_le_of_sub_le {a b b' d : ℝ} (hd : 0 ≤ d) (h : b - d ≤ b') :
    min a b - min a b' ≤ d := by
  rcases le_total a b with h1 | h1 <;> rcases le_total a b' with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; linarith
  · rw [min_eq_left h1, min_eq_right h2]; linarith
  · rw [min_eq_right h1, min_eq_left h2]; linarith
  · rw [min_eq_right h1, min_eq_right h2]; linarith

theorem min_add_ge_min_add_min (a b c d : ℝ) :
    min a c + min b d ≤ min (a + b) (c + d) := by
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

/-- If `u ∈ T.verts` is not in `K'`, and `x₁, x₂ ∈ K'` are strict descendants of `u` such that
every `v ∈ K'` strictly below `u` is incomparable with at least one of `x₁, x₂`, then no canonical
path `T.canonicalPathSet K' v` (`v ∈ K' \ {T.root}`) can pass through `u` (i.e., if `w ∈ path`
and `T.IsAncestor w u` then `¬ T.IsAncestor u v`). In particular, `u ∉ T.coveredEdges K'`. -/
theorem not_isAncestor_of_mem_canonicalPathSet_of_branching {T : RootedTree V}
    {K' : Finset V} {u x₁ x₂ : V} (huV : u ∈ T.verts) (huK' : u ∉ K')
    (hx₁K' : x₁ ∈ K') (hx₂K' : x₂ ∈ K')
    (hux₁ : T.IsStrictAncestor u x₁) (hux₂ : T.IsStrictAncestor u x₂)
    (hincomp : ∀ v ∈ K', T.IsStrictAncestor u v →
      (¬ T.IsAncestor x₁ v ∧ ¬ T.IsAncestor v x₁) ∨
      (¬ T.IsAncestor x₂ v ∧ ¬ T.IsAncestor v x₂))
    {v w : V} (hvK' : v ∈ K') (hw : w ∈ T.canonicalPathSet K' v)
    (hwu : T.IsAncestor w u) (huv : T.IsAncestor u v) : False := by
  have huv_s : T.IsStrictAncestor u v := ⟨huv, fun h ↦ huK' (h ▸ hvK')⟩
  have hpick : ∃ x₀ ∈ K', T.IsStrictAncestor u x₀ ∧
      ¬ T.IsAncestor x₀ v ∧ ¬ T.IsAncestor v x₀ := by
    rcases hincomp v hvK' huv_s with h1 | h2
    · exact ⟨x₁, hx₁K', hux₁, h1.1, h1.2⟩
    · exact ⟨x₂, hx₂K', hux₂, h2.1, h2.2⟩
  obtain ⟨x₀, hx₀K', hux₀, hnxv, hnvx⟩ := hpick
  let C := T.verts.filter fun z ↦ T.IsAncestor z v ∧ T.IsAncestor z x₀
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨huV, huv, hux₀.1⟩
  obtain ⟨z, hzC, hz_max⟩ := Finset.exists_max_image C T.depth ⟨u, huC⟩
  have hzm := Finset.mem_filter.mp hzC
  have huz : T.IsAncestor u z := by
    rcases T.isAncestor_total_of_isAncestor huv hzm.2.1 with h | h
    · exact h
    · have hd1 : T.depth z ≤ T.depth u := h.depth_le
      have hd2 : T.depth u ≤ T.depth z := hz_max u huC
      have heq : z = u := by
        by_contra hne
        have := RootedTree.IsStrictAncestor.depth_lt ⟨h, hne⟩
        omega
      subst heq; exact T.isAncestor_refl hzm.1
  have hzv : T.IsStrictAncestor z v := ⟨hzm.2.1, fun h ↦ hnvx (h ▸ hzm.2.2)⟩
  have hzx₀ : T.IsStrictAncestor z x₀ := ⟨hzm.2.2, fun h ↦ hnxv (h ▸ hzm.2.1)⟩
  obtain ⟨d₁, hd₁_ch, hd₁_anc, _⟩ := T.exists_unique_child_isAncestor hzv
  obtain ⟨d₂, hd₂_ch, hd₂_anc, _⟩ := T.exists_unique_child_isAncestor hzx₀
  have hd12 : d₁ ≠ d₂ := by
    rintro rfl
    have hd₁m := RootedTree.mem_children.mp hd₁_ch
    have hd₁C : d₁ ∈ C := Finset.mem_filter.mpr ⟨hd₁m.1, hd₁_anc, hd₂_anc⟩
    have hle := hz_max d₁ hd₁C
    have hdp := T.depth_eq_succ_parent hd₁m.1 hd₁m.2.1
    rw [hd₁m.2.2] at hdp; omega
  have hd₁_act : d₁ ∈ T.activeChildren K' z :=
    RootedTree.mem_activeChildren.mpr
      ⟨hd₁_ch, v, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hd₁_anc, hvK'⟩⟩
  have hd₂_act : d₂ ∈ T.activeChildren K' z :=
    RootedTree.mem_activeChildren.mpr
      ⟨hd₂_ch, x₀, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr hd₂_anc, hx₀K'⟩⟩
  have h2 : 2 ≤ T.activeBranchCount K' z := by
    rw [RootedTree.activeBranchCount_eq_card]
    calc 2 = ({d₁, d₂} : Finset V).card := (Finset.card_pair hd12).symm
      _ ≤ (T.activeChildren K' z).card := Finset.card_le_card (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hd₁_act
        · exact hd₂_act)
  have hzpr : T.IsPruned K' z :=
    (RootedTree.mem_canonicalPathSet.mp hw).2.2.2 z hzm.1 (hwu.trans huz) hzv
  have hz1 : T.activeBranchCount K' z = 1 := hzpr.2.2
  omega

/-- Helper: two distinct children `x₁ ≠ x₂` of `q` in `T.restrictRooted K` are incomparable, and
any `v ∈ K` strictly below `q` is incomparable with at least one of them. -/
theorem children_restrict_incomp {T : RootedTree V} {K : Finset V}
    (hsub : K ⊆ T.verts) (hr : T.root ∈ K) {q x₁ x₂ : V}
    (hx₁ : x₁ ∈ (T.restrictRooted K hsub hr).children q)
    (hx₂ : x₂ ∈ (T.restrictRooted K hsub hr).children q) (hx12 : x₁ ≠ x₂) :
    ∀ v ∈ K, T.IsStrictAncestor q v →
      (¬ T.IsAncestor x₁ v ∧ ¬ T.IsAncestor v x₁) ∨
      (¬ T.IsAncestor x₂ v ∧ ¬ T.IsAncestor v x₂) := by
  have hx₁m := RootedTree.mem_children.mp hx₁
  have hx₂m := RootedTree.mem_children.mp hx₂
  rw [restrictRooted_verts, restrictRooted_root, restrictRooted_parent] at hx₁m hx₂m
  have hno_above : ∀ {x v : V}, x ∈ K → x ≠ T.root → T.parentIn K x = q →
      v ∈ K → v ≠ x → T.IsStrictAncestor q v → ¬ T.IsAncestor v x := by
    intro x v hxK hxr hpx hvK hvx_ne hqv hvx
    have hsp := T.parentIn_spec hr (hsub hxK) hxr
    have hle := hsp.2.2 v hvK ⟨hvx, hvx_ne⟩
    rw [hpx] at hle
    exact hqv.2 (hqv.1.antisymm hle)
  have h12_incomp : ¬ T.IsAncestor x₁ x₂ ∧ ¬ T.IsAncestor x₂ x₁ := by
    have hqx₁ : T.IsStrictAncestor q x₁ := by
      have := (T.parentIn_spec hr (hsub hx₁m.1) hx₁m.2.1).2.1; rwa [hx₁m.2.2] at this
    have hqx₂ : T.IsStrictAncestor q x₂ := by
      have := (T.parentIn_spec hr (hsub hx₂m.1) hx₂m.2.1).2.1; rwa [hx₂m.2.2] at this
    exact ⟨hno_above hx₂m.1 hx₂m.2.1 hx₂m.2.2 hx₁m.1 hx12 hqx₁,
      hno_above hx₁m.1 hx₁m.2.1 hx₁m.2.2 hx₂m.1 hx12.symm hqx₂⟩
  intro v hvK hqv
  by_cases h1v : T.IsAncestor x₁ v
  · right
    have hv_ne₂ : v ≠ x₂ := fun h ↦ h12_incomp.1 (h ▸ h1v)
    refine ⟨fun h2v ↦ ?_, hno_above hx₂m.1 hx₂m.2.1 hx₂m.2.2 hvK hv_ne₂ hqv⟩
    rcases T.isAncestor_total_of_isAncestor h1v h2v with h | h
    · exact h12_incomp.1 h
    · exact h12_incomp.2 h
  · left
    have hv_ne₁ : v ≠ x₁ := fun h ↦ h1v (h ▸ T.isAncestor_refl (hsub hvK))
    exact ⟨h1v, hno_above hx₁m.1 hx₁m.2.1 hx₁m.2.2 hvK hv_ne₁ hqv⟩

/-- Helper: if `p = T.parent c` is not pruned in `K` (and `p ≠ T.root`), then
`T.parentIn K c ≠ T.root`. -/
theorem parentIn_ne_root_of_not_isPruned_parent {T : EdgeMergeTree V} {K : Finset V}
    (hK : T.ValidSubset K) {c : V} (hcK : c ∈ K) (hcr : c ≠ T.root)
    (hp_ne : T.parent c ≠ T.root) (hpr : ¬ T.IsPruned K (T.parent c)) :
    T.parentIn K c ≠ T.root := by
  intro hpar
  set p := T.parent c
  have hpV : p ∈ T.verts := T.parent_mem c (hK.subset hcK)
  have hp_not_K : p ∉ K := by
    intro hpK
    have hle := (T.parentIn_spec hK.root_mem (hK.subset hcK) hcr).2.2 p hpK
      ⟨T.parent_isAncestor (hK.subset hcK), T.parent_ne_self (hK.subset hcK) hcr⟩
    rw [hpar] at hle
    exact hp_ne (hle.antisymm (T.root_isAncestor hpV))
  have hc_act : c ∈ T.activeChildren K p :=
    RootedTree.mem_activeChildren.mpr ⟨RootedTree.mem_children.mpr ⟨hK.subset hcK, hcr, rfl⟩,
      c, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr (T.isAncestor_refl (hK.subset hcK)), hcK⟩⟩
  have hact_sub : T.activeChildren K p ⊆ {c} := by
    intro d hd
    obtain ⟨hd_ch, y, hy⟩ := RootedTree.mem_activeChildren.mp hd
    rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
    have hdm := RootedTree.mem_children.mp hd_ch
    have hyr : y ≠ T.root := by
      rintro rfl
      have h1 := hy.1.depth_le
      have h2 := T.depth_eq_succ_parent hdm.1 hdm.2.1
      rw [T.depth_root] at h1; omega
    have hK_ne1 : K.card ≠ 1 := by
      intro h1
      have h2 : 2 ≤ K.card := by
        calc 2 = ({T.root, c} : Finset V).card := (Finset.card_pair hcr.symm).symm
          _ ≤ K.card := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hK.root_mem
            · exact hcK)
      omega
    have hrdeg : ((T.restrictRooted K hK.subset hK.root_mem).children T.root).card = 1 := by
      rw [← RootedTree.deg_eq_card_children]; exact hK.root_deg.resolve_left hK_ne1
    obtain ⟨rK, hrK_eq⟩ := Finset.card_eq_one.mp hrdeg
    have hc_ch_r : c ∈ (T.restrictRooted K hK.subset hK.root_mem).children T.root :=
      RootedTree.mem_children.mpr
        ⟨by rw [restrictRooted_verts]; exact hcK, by rw [restrictRooted_root]; exact hcr,
          by rw [restrictRooted_parent]; exact hpar⟩
    have hrK_is_c : rK = c := by
      rw [hrK_eq, Finset.mem_singleton] at hc_ch_r; exact hc_ch_r.symm
    obtain ⟨ch, hch, hchy, _⟩ :=
      (T.restrictRooted K hK.subset hK.root_mem).exists_unique_child_isAncestor
      ⟨by rw [← T.restrictRooted_root K hK.subset hK.root_mem]
          exact (T.restrictRooted K hK.subset hK.root_mem).root_isAncestor
            (by rw [restrictRooted_verts]; exact hy.2),
        hyr.symm⟩
    rw [hrK_eq, hrK_is_c, Finset.mem_singleton] at hch
    rw [hch] at hchy
    have hcy : T.IsAncestor c y :=
      (T.restrictRooted_isAncestor_iff hK.subset hK.root_mem hcK hy.2).mp hchy
    have hpy : T.IsStrictAncestor p y :=
      ⟨(T.parent_isAncestor (hK.subset hcK)).trans hcy, fun h ↦ hp_not_K (h ▸ hy.2)⟩
    obtain ⟨u, _, _, hu_uniq⟩ := T.exists_unique_child_isAncestor hpy
    rw [Finset.mem_singleton]
    exact (hu_uniq d hd_ch hy.1).trans
      (hu_uniq c (RootedTree.mem_children.mpr ⟨hK.subset hcK, hcr, rfl⟩) hcy).symm
  have hact_eq : T.activeChildren K p = {c} :=
    Finset.Subset.antisymm hact_sub (Finset.singleton_subset_iff.mpr hc_act)
  exact hpr ⟨hpV, hp_not_K, by
    rw [RootedTree.activeBranchCount_eq_card, hact_eq, Finset.card_singleton]⟩


end Papers.arxiv_2308_08484
