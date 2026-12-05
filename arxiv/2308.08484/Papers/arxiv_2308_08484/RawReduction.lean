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

public import Papers.arxiv_2308_08484.RawTree
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time X3C Reduction Construction and Isomorphism Transport

Provides the infrastructure connecting the abstract Section 3 X3C gadget reduction
(`editDist_redTree_le_iff` on `EdgeMergeTree (RedVert k n)`) to the concrete binary-encoded
decision problem `MergeTreeEditDecision` on `RawMergeTree`:

* Cross-vertex-type isomorphism invariance `editDist_eq_of_iso_pair` via deformation-mapping
  transport.
* A generic validity-and-isomorphism constructor `rawMergeTree_valid_and_iso_of_bij` for explicit
  topologically ordered `RawMergeTree` lists.
* The explicit reduction `reduceX3C : List (List ℕ) → MergeTreeEditInstance` and a direct proof
  `computableInPolyTime_reduceX3C` in the multi-tape Turing machine model.

## Main definitions

* `isTripleBool`, `dedupList`, `elemIndex`: elementary list utilities for X3C input parsing.
* `yesMergeTreeInstance`, `noMergeTreeInstance`: constant decision-problem instances.
* `rawRedTree1`, `rawRedTree2`: topologically ordered `RawMergeTree` encodings of `T₁` and `T₂`.
* `reduceX3C`: explicit Section 3 polytime reduction `ThreeExactCover → MergeTreeEditDecision`.

## Main results

* `editDist_eq_of_iso_pair`: invariance of `editDist` under vertex-type isomorphisms.
* `rawMergeTree_valid_and_iso_of_bij`: validity and isomorphism from a topologically ordered
  bijection with an `EdgeMergeTree`.
* `computableInPolyTime_reduceX3C`: `reduceX3C` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2308_08484

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Cross-type isomorphism invariance of `editDist` -/

section IsoTransport

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem map_parentIn {T : RootedTree V} {T' : RootedTree W} (e : TreeIso T T')
    {K : Finset V} (hsub : K ⊆ T.verts) (hr : T.root ∈ K) {v : V} (hv : v ∈ K) :
    T'.parentIn (K.image e.toFun) (e.toFun v) = e.toFun (T.parentIn K v) := by
  have hr' : T'.root ∈ K.image e.toFun := e.map_root ▸ Finset.mem_image_of_mem e.toFun hr
  have hvV : v ∈ T.verts := hsub hv
  by_cases hvr : v = T.root
  · subst hvr
    rw [T.parentIn_root, e.map_root, T'.parentIn_root]
  · have hvr' : e.toFun v ≠ T'.root := by
      intro h; rw [← e.map_root] at h; exact hvr (e.injOn hvV T.root_mem h)
    have hsp := T.parentIn_spec hr hvV hvr
    refine T'.parentIn_eq_of_spec hr' (e.map_mem v hvV) hvr'
      (Finset.mem_image_of_mem e.toFun hsp.1) ?_ ?_
    · refine ⟨(e.map_isAncestor_iff (hsub hsp.1) hvV).mpr hsp.2.1.1, fun h ↦ ?_⟩
      exact hsp.2.1.2 (e.injOn (hsub hsp.1) hvV h)
    · intro w hwK hwv
      obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hwK
      have huv : T.IsStrictAncestor u v :=
        ⟨(e.map_isAncestor_iff (hsub huK) hvV).mp hwv.1, fun h ↦ hwv.2 (congrArg e.toFun h)⟩
      exact (e.map_isAncestor_iff (hsub huK) (hsub hsp.1)).mpr (hsp.2.2 u huK huv)

private def mapRestrictIso {T : RootedTree V} {T' : RootedTree W} (e : TreeIso T T')
    {K : Finset V} (hsub : K ⊆ T.verts) (hr : T.root ∈ K)
    (hsub' : K.image e.toFun ⊆ T'.verts) (hr' : T'.root ∈ K.image e.toFun) :
    TreeIso (T.restrictRooted K hsub hr) (T'.restrictRooted (K.image e.toFun) hsub' hr') where
  toFun := e.toFun
  invFun := e.invFun
  map_mem v hv := by
    rw [RootedTree.restrictRooted_verts] at hv ⊢
    exact Finset.mem_image_of_mem e.toFun hv
  inv_mem w hw := by
    rw [RootedTree.restrictRooted_verts] at hw ⊢
    obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hw
    rwa [e.left_inv v (hsub hvK)]
  left_inv v hv := by
    rw [RootedTree.restrictRooted_verts] at hv
    exact e.left_inv v (hsub hv)
  right_inv w hw := by
    rw [RootedTree.restrictRooted_verts] at hw
    exact e.right_inv w (hsub' hw)
  map_root := by
    rw [RootedTree.restrictRooted_root, RootedTree.restrictRooted_root]
    exact e.map_root
  map_parent v hv := by
    rw [RootedTree.restrictRooted_verts] at hv
    rw [RootedTree.restrictRooted_parent, RootedTree.restrictRooted_parent]
    exact (map_parentIn e hsub hr hv).symm

private theorem map_validSubset {T : EdgeMergeTree V} {T' : EdgeMergeTree W}
    (e : EdgeMergeTree.Iso T T') {K : Finset V} (hK : T.ValidSubset K) :
    T'.ValidSubset (K.image e.toFun) := by
  have hsub' : K.image e.toFun ⊆ T'.verts := fun w hw ↦ by
    obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hw
    exact e.map_mem v (hK.subset hvK)
  have hr' : T'.root ∈ K.image e.toFun :=
    e.map_root ▸ Finset.mem_image_of_mem e.toFun hK.root_mem
  let isoR := mapRestrictIso e.toTreeIso hK.subset hK.root_mem hsub' hr'
  refine
    { subset := hsub'
      root_mem := hr'
      root_deg := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h ↦
          e.toTreeIso.injOn (hK.subset ha) (hK.subset hb) h)]
        have hd := isoR.map_deg (v := T.root)
          (by rw [RootedTree.restrictRooted_verts]; exact hK.root_mem)
        have hfr : isoR.toFun T.root = T'.root := e.map_root
        rw [hfr] at hd
        rw [hd]
        exact hK.root_deg
      inner_deg := fun w hw hwr ↦ by
        obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hw
        have hvr : v ≠ T.root := fun h ↦ hwr (h ▸ e.map_root)
        have hd := isoR.map_deg (v := v)
          (by rw [RootedTree.restrictRooted_verts]; exact hvK)
        change (T'.restrictRooted _ hsub' hr').deg (e.toFun v) =
          (T.restrictRooted K hK.subset hK.root_mem).deg v at hd
        rw [hd]
        exact hK.inner_deg v hvK hvr
      leaf_preserving := fun w hw hl ↦ by
        obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hw
        have hl1 : (T.restrictRooted K hK.subset hK.root_mem).IsLeaf v :=
          (isoR.map_isLeaf_iff (by rw [RootedTree.restrictRooted_verts]; exact hvK)).mp hl
        exact (e.toTreeIso.map_isLeaf_iff (hK.subset hvK)).mpr (hK.leaf_preserving v hvK hl1) }

private theorem map_isPruned_iff {T : RootedTree V} {T' : RootedTree W} (e : TreeIso T T')
    {K : Finset V} (hsub : K ⊆ T.verts) {u : V} (hu : u ∈ T.verts) :
    T'.IsPruned (K.image e.toFun) (e.toFun u) ↔ T.IsPruned K u := by
  have hmem_iff : e.toFun u ∈ K.image e.toFun ↔ u ∈ K := by
    constructor
    · intro h
      obtain ⟨x, hxK, hxu⟩ := Finset.mem_image.mp h
      rwa [← e.injOn (hsub hxK) hu hxu]
    · exact Finset.mem_image_of_mem e.toFun
  have hact_eq : (T'.activeChildren (K.image e.toFun) (e.toFun u)).card =
      (T.activeChildren K u).card := by
    have himg : T'.activeChildren (K.image e.toFun) (e.toFun u) =
        (T.activeChildren K u).image e.toFun := by
      ext c'
      rw [RootedTree.mem_activeChildren, Finset.mem_image]
      constructor
      · rintro ⟨hc'_ch, y', hy'⟩
        rw [e.map_children hu] at hc'_ch
        obtain ⟨c, hc_ch, rfl⟩ := Finset.mem_image.mp hc'_ch
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hy'
        obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hy'.2
        refine ⟨c, RootedTree.mem_activeChildren.mpr ⟨hc_ch, y, Finset.mem_inter.mpr
          ⟨RootedTree.mem_descendants.mpr
            ((e.map_isAncestor_iff (T.children_subset u hc_ch) (hsub hyK)).mp hy'.1), hyK⟩⟩, rfl⟩
      · rintro ⟨c, hc_act, rfl⟩
        obtain ⟨hc_ch, y, hy⟩ := RootedTree.mem_activeChildren.mp hc_act
        rw [Finset.mem_inter, RootedTree.mem_descendants] at hy
        refine ⟨by rw [e.map_children hu]; exact Finset.mem_image_of_mem e.toFun hc_ch,
          e.toFun y, Finset.mem_inter.mpr ⟨RootedTree.mem_descendants.mpr
            ((e.map_isAncestor_iff (T.children_subset u hc_ch) (hsub hy.2)).mpr hy.1),
            Finset.mem_image_of_mem e.toFun hy.2⟩⟩
    rw [himg, Finset.card_image_of_injOn (fun a ha b hb h ↦
      e.injOn (T.children_subset u (T.activeChildren_subset K u ha))
        (T.children_subset u (T.activeChildren_subset K u hb)) h)]
  simp only [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card, hmem_iff, hact_eq,
    e.map_mem u hu, true_and, hu]

private theorem map_inducedWeight {T : EdgeMergeTree V} {T' : EdgeMergeTree W}
    (e : EdgeMergeTree.Iso T T') {K : Finset V} (hsub : K ⊆ T.verts)
    {v : V} (hv : v ∈ T.verts) :
    T'.inducedWeight (K.image e.toFun) (e.toFun v) = T.inducedWeight K v := by
  rw [EdgeMergeTree.inducedWeight_eq_sum, EdgeMergeTree.inducedWeight_eq_sum]
  have himg : T'.canonicalPathSet (K.image e.toFun) (e.toFun v) =
      (T.canonicalPathSet K v).image e.toFun := by
    ext w'
    rw [RootedTree.mem_canonicalPathSet, Finset.mem_image]
    constructor
    · rintro ⟨hw'V, hw'r, hw'v, hpr⟩
      let w := e.invFun w'
      have hwV : w ∈ T.verts := e.inv_mem w' hw'V
      have hew : e.toFun w = w' := e.right_inv w' hw'V
      have hwr : w ≠ T.root := fun h ↦ hw'r (by rw [← hew, h, e.map_root])
      have hwv : T.IsAncestor w v :=
        (e.toTreeIso.map_isAncestor_iff hwV hv).mp (hew.symm ▸ hw'v)
      refine ⟨w, RootedTree.mem_canonicalPathSet.mpr ⟨hwV, hwr, hwv, fun z hzV hwz hzv ↦ ?_⟩, hew⟩
      have h1 : T'.IsAncestor w' (e.toFun z) :=
        hew ▸ (e.toTreeIso.map_isAncestor_iff hwV hzV).mpr hwz
      have h2 : T'.IsStrictAncestor (e.toFun z) (e.toFun v) :=
        ⟨(e.toTreeIso.map_isAncestor_iff hzV hv).mpr hzv.1,
         fun h ↦ hzv.2 (e.toTreeIso.injOn hzV hv h)⟩
      exact (map_isPruned_iff e.toTreeIso hsub hzV).mp (hpr (e.toFun z) (e.map_mem z hzV) h1 h2)
    · rintro ⟨w, hw, rfl⟩
      rw [RootedTree.mem_canonicalPathSet] at hw
      refine ⟨e.map_mem w hw.1,
        fun h ↦ hw.2.1 (e.toTreeIso.injOn hw.1 T.root_mem (h.trans e.map_root.symm)),
        (e.toTreeIso.map_isAncestor_iff hw.1 hv).mpr hw.2.2.1, fun z' hz'V hwz' hz'v ↦ ?_⟩
      let z := e.invFun z'
      have hzV : z ∈ T.verts := e.inv_mem z' hz'V
      have hez : e.toFun z = z' := e.right_inv z' hz'V
      have hwz : T.IsAncestor w z :=
        (e.toTreeIso.map_isAncestor_iff hw.1 hzV).mp (hez.symm ▸ hwz')
      have hzv : T.IsStrictAncestor z v :=
        ⟨(e.toTreeIso.map_isAncestor_iff hzV hv).mp (hez.symm ▸ hz'v.1),
         fun h ↦ hz'v.2 (by rw [← hez, h])⟩
      rw [← hez]
      exact (map_isPruned_iff e.toTreeIso hsub hzV).mpr (hw.2.2.2 z hzV hwz hzv)
  rw [himg, Finset.sum_image (fun a ha b hb hab ↦
    e.toTreeIso.injOn (RootedTree.mem_canonicalPathSet.mp ha).1
      (RootedTree.mem_canonicalPathSet.mp hb).1 hab)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxm := RootedTree.mem_canonicalPathSet.mp hx
  exact e.map_weight x hxm.1 hxm.2.1

private theorem exists_transport_deformationMapping {T₁ T₂ : EdgeMergeTree V}
    {T₁' T₂' : EdgeMergeTree W} (e₁ : EdgeMergeTree.Iso T₁ T₁') (e₂ : EdgeMergeTree.Iso T₂ T₂')
    (M : DeformationMapping T₁ T₂) :
    ∃ M' : DeformationMapping T₁' T₂', M'.cost = M.cost := by
  have hK₁' := map_validSubset e₁ M.hK₁
  have hK₂' := map_validSubset e₂ M.hK₂
  let iso' : TreeIso (T₁'.restrict (M.K₁.image e₁.toFun) hK₁').toRootedTree
      (T₂'.restrict (M.K₂.image e₂.toFun) hK₂').toRootedTree :=
    { toFun := fun w₁ ↦ e₂.toFun (M.iso.toFun (e₁.invFun w₁))
      invFun := fun w₂ ↦ e₁.toFun (M.iso.invFun (e₂.invFun w₂))
      map_mem := fun w₁ hw₁ ↦ by
        rw [T₁'.restrict_verts] at hw₁
        rw [T₂'.restrict_verts]
        have hu : e₁.invFun w₁ ∈ M.K₁ := by
          obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hw₁
          rwa [e₁.left_inv u (M.hK₁.subset huK)]
        have hmu : M.iso.toFun (e₁.invFun w₁) ∈ M.K₂ := by
          simpa [EdgeMergeTree.restrict_verts] using
            M.iso.map_mem _ (by rw [EdgeMergeTree.restrict_verts]; exact hu)
        exact Finset.mem_image_of_mem e₂.toFun hmu
      inv_mem := fun w₂ hw₂ ↦ by
        rw [T₂'.restrict_verts] at hw₂
        rw [T₁'.restrict_verts]
        have hu : e₂.invFun w₂ ∈ M.K₂ := by
          obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hw₂
          rwa [e₂.left_inv u (M.hK₂.subset huK)]
        have hmu : M.iso.invFun (e₂.invFun w₂) ∈ M.K₁ := by
          simpa [EdgeMergeTree.restrict_verts] using
            M.iso.inv_mem _ (by rw [EdgeMergeTree.restrict_verts]; exact hu)
        exact Finset.mem_image_of_mem e₁.toFun hmu
      left_inv := fun w₁ hw₁ ↦ by
        rw [T₁'.restrict_verts] at hw₁
        obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hw₁
        have h1 : e₁.invFun (e₁.toFun u) = u := e₁.left_inv u (M.hK₁.subset huK)
        have hmu : M.iso.toFun u ∈ M.K₂ := by
          simpa [EdgeMergeTree.restrict_verts] using
            M.iso.map_mem u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
        rw [h1, e₂.left_inv _ (M.hK₂.subset hmu),
          M.iso.left_inv u (by rw [EdgeMergeTree.restrict_verts]; exact huK)]
      right_inv := fun w₂ hw₂ ↦ by
        rw [T₂'.restrict_verts] at hw₂
        obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hw₂
        have h1 : e₂.invFun (e₂.toFun u) = u := e₂.left_inv u (M.hK₂.subset huK)
        have hmu : M.iso.invFun u ∈ M.K₁ := by
          simpa [EdgeMergeTree.restrict_verts] using
            M.iso.inv_mem u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
        rw [h1, e₁.left_inv _ (M.hK₁.subset hmu),
          M.iso.right_inv u (by rw [EdgeMergeTree.restrict_verts]; exact huK)]
      map_root := by
        rw [T₁'.restrict_root, T₂'.restrict_root]
        have hr1 : e₁.invFun T₁'.root = T₁.root := by
          rw [← e₁.map_root, e₁.left_inv T₁.root T₁.root_mem]
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [EdgeMergeTree.restrict_root] using M.iso.map_root
        rw [hr1, hmr, e₂.map_root]
      map_parent := fun w₁ hw₁ ↦ by
        rw [T₁'.restrict_verts] at hw₁
        obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hw₁
        have hp1 : (T₁'.restrict _ hK₁').parent (e₁.toFun u) = e₁.toFun (T₁.parentIn M.K₁ u) := by
          rw [congrArg (fun R : RootedTree W ↦ R.parent (e₁.toFun u))
            (T₁'.restrict_toRootedTree _ hK₁'), RootedTree.restrictRooted_parent]
          exact map_parentIn e₁.toTreeIso M.hK₁.subset M.hK₁.root_mem huK
        have hpM : M.iso.toFun (T₁.parentIn M.K₁ u) = T₂.parentIn M.K₂ (M.iso.toFun u) := by
          have h := M.iso.map_parent u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
          rw [congrArg (fun R : RootedTree V ↦ M.iso.toFun (R.parent u))
            (T₁.restrict_toRootedTree M.K₁ M.hK₁),
            congrArg (fun R : RootedTree V ↦ R.parent (M.iso.toFun u))
            (T₂.restrict_toRootedTree M.K₂ M.hK₂),
            RootedTree.restrictRooted_parent, RootedTree.restrictRooted_parent] at h
          exact h
        have hmu : M.iso.toFun u ∈ M.K₂ := by
          simpa [EdgeMergeTree.restrict_verts] using
            M.iso.map_mem u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
        have hp2 : (T₂'.restrict _ hK₂').parent (e₂.toFun (M.iso.toFun u)) =
            e₂.toFun (T₂.parentIn M.K₂ (M.iso.toFun u)) := by
          rw [congrArg (fun R : RootedTree W ↦ R.parent (e₂.toFun (M.iso.toFun u)))
            (T₂'.restrict_toRootedTree _ hK₂'), RootedTree.restrictRooted_parent]
          exact map_parentIn e₂.toTreeIso M.hK₂.subset M.hK₂.root_mem hmu
        have hpK : T₁.parentIn M.K₁ u ∈ M.K₁ := by
          by_cases hur : u = T₁.root
          · subst hur; rw [T₁.parentIn_root]; exact M.hK₁.root_mem
          · exact (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset huK) hur).1
        rw [hp1, e₁.left_inv _ (M.hK₁.subset hpK), hpM, e₁.left_inv u (M.hK₁.subset huK), hp2] }
  let M' : DeformationMapping T₁' T₂' :=
    { K₁ := M.K₁.image e₁.toFun
      K₂ := M.K₂.image e₂.toFun
      hK₁ := hK₁'
      hK₂ := hK₂'
      iso := iso' }
  refine ⟨M', ?_⟩
  rw [M'.cost_eq_totalPersistence_sub_two_savedWeight,
    M.cost_eq_totalPersistence_sub_two_savedWeight,
    e₁.totalPersistence_eq, e₂.totalPersistence_eq]
  congr 1; congr 1
  rw [M'.savedWeight_eq_sum, M.savedWeight_eq_sum]
  have himg : (M.K₁.image e₁.toFun).erase T₁'.root = (M.K₁.erase T₁.root).image e₁.toFun := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hwr, u, huK, rfl⟩
      exact ⟨u, ⟨fun h ↦ hwr (h ▸ e₁.map_root), huK⟩, rfl⟩
    · rintro ⟨u, ⟨hur, huK⟩, rfl⟩
      exact ⟨fun h ↦ hur (e₁.toTreeIso.injOn (M.hK₁.subset huK) T₁.root_mem
        (h.trans e₁.map_root.symm)), u, huK, rfl⟩
  rw [himg, Finset.sum_image (fun a ha b hb hab ↦
    e₁.toTreeIso.injOn (M.hK₁.subset (Finset.mem_erase.mp ha).2)
      (M.hK₁.subset (Finset.mem_erase.mp hb).2) hab)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huK : u ∈ M.K₁ := (Finset.mem_erase.mp hu).2
  have hmu : M.iso.toFun u ∈ M.K₂ := by
    simpa [EdgeMergeTree.restrict_verts] using
      M.iso.map_mem u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
  have hfun : M'.iso.toFun (e₁.toFun u) = e₂.toFun (M.iso.toFun u) := by
    change e₂.toFun (M.iso.toFun (e₁.invFun (e₁.toFun u))) = e₂.toFun (M.iso.toFun u)
    rw [e₁.left_inv u (M.hK₁.subset huK)]
  rw [hfun, map_inducedWeight e₁ M.hK₁.subset (M.hK₁.subset huK),
    map_inducedWeight e₂ M.hK₂.subset (M.hK₂.subset hmu)]

private theorem editDist_le_of_iso_pair {T₁ T₂ : EdgeMergeTree V} {T₁' T₂' : EdgeMergeTree W}
    (e₁ : EdgeMergeTree.Iso T₁ T₁') (e₂ : EdgeMergeTree.Iso T₂ T₂') :
    editDist T₁' T₂' ≤ editDist T₁ T₂ := by
  obtain ⟨M, hM⟩ := exists_min_deformationMapping_editDist T₁ T₂
  obtain ⟨M', hM'⟩ := exists_transport_deformationMapping e₁ e₂ M
  calc editDist T₁' T₂' ≤ M'.cost := editDist_le_cost M'
    _ = M.cost := hM'
    _ = editDist T₁ T₂ := hM

/-- **Cross-type Isomorphism Invariance of `editDist`**: isomorphic pairs of edge merge trees on
possibly distinct vertex types have the exact same deformation-based edit distance. -/
theorem editDist_eq_of_iso_pair {T₁ T₂ : EdgeMergeTree V} {T₁' T₂' : EdgeMergeTree W}
    (e₁ : EdgeMergeTree.Iso T₁ T₁') (e₂ : EdgeMergeTree.Iso T₂ T₂') :
    editDist T₁ T₂ = editDist T₁' T₂' :=
  le_antisymm (editDist_le_of_iso_pair e₁.symm e₂.symm) (editDist_le_of_iso_pair e₁ e₂)

end IsoTransport

/-! ### Generic validity & isomorphism builder for explicit `RawMergeTree` constructions -/

section RawBijBuilder

/-- Any topologically ordered `RawMergeTree` list equipped with a structure-preserving bijection
onto an `EdgeMergeTree V` is automatically valid and isomorphic to `T`. -/
theorem rawMergeTree_valid_and_iso_of_bij {V : Type*} [DecidableEq V]
    (L : RawMergeTree) (T : EdgeMergeTree V) (f : V → ℕ) (g : ℕ → V)
    (hf_root : f T.root = 0)
    (hf_lt : ∀ v ∈ T.verts, f v < L.length + 1)
    (hg_mem : ∀ u < L.length + 1, g u ∈ T.verts)
    (hgf : ∀ v ∈ T.verts, g (f v) = v)
    (hfg : ∀ u < L.length + 1, f (g u) = u)
    (hpar_lt : ∀ v ∈ T.verts, v ≠ T.root → f (T.parent v) < f v)
    (hget : ∀ v ∈ T.verts, v ≠ T.root →
      ∃ hlt : f v - 1 < L.length,
        (L[f v - 1]'hlt).1 = f (T.parent v) ∧
        0 < (L[f v - 1]'hlt).2 ∧
        ((L[f v - 1]'hlt).2 : ℝ) = T.weight v) :
    ∃ hL : L.isValid = true, Nonempty (EdgeMergeTree.Iso (L.toEdgeMergeTree hL) T) := by
  have hfg0 : g 0 = T.root := by rw [← hf_root, hgf T.root T.root_mem]
  have hf_ne0 : ∀ v ∈ T.verts, v ≠ T.root → f v ≠ 0 := by
    intro v hv hne h0; exact hne (by rw [← hgf v hv, h0, hfg0])
  have hget_idx : ∀ (i : ℕ) (hi : i < L.length),
      L[i].1 = f (T.parent (g (i + 1))) ∧ L[i].1 < i + 1 ∧ 0 < L[i].2 ∧
      (L[i].2 : ℝ) = T.weight (g (i + 1)) := by
    intro i hi
    have hvV : g (i + 1) ∈ T.verts := hg_mem (i + 1) (by omega)
    have hfv : f (g (i + 1)) = i + 1 := hfg (i + 1) (by omega)
    have hvr : g (i + 1) ≠ T.root := by
      intro hr; rw [hr, hf_root] at hfv; omega
    obtain ⟨hlt, hp, hpos, hw⟩ := hget (g (i + 1)) hvV hvr
    have hplt := hpar_lt (g (i + 1)) hvV hvr
    have hidx : f (g (i + 1)) - 1 = i := by omega
    have hLeq : L[f (g (i + 1)) - 1]'hlt = L[i]'hi := by
      have h1 : L.getD (f (g (i + 1)) - 1) (0, 0) = L[f (g (i + 1)) - 1]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have h2 : L.getD i (0, 0) = L[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [← h1, hidx, h2]
    rw [← hLeq]
    exact ⟨hp, by omega, hpos, hw⟩
  have hdeg : ∀ u < L.length + 1, (L.filter fun e ↦ e.1 == u).length = T.deg (g u) := by
    intro u hu
    have hlen_zip : (L.filter fun e ↦ e.1 == u).length =
        ((Finset.range L.length).filter fun i ↦ (L.getD i (0, 0)).1 = u).card := by
      have h1 : (L.filter fun e ↦ e.1 == u).length =
          ((List.range L.length).filter fun i ↦ (L.getD i (0, 0)).1 == u).length := by
        have hmap : L = (List.range L.length).map (fun i ↦ L.getD i (0, 0)) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        conv_lhs => rw [hmap]
        rw [List.filter_map, List.length_map]
        rfl
      rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1
      ext i
      simp [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_range]
    rw [hlen_zip, RootedTree.deg_eq_card_children]
    refine Finset.card_bij (fun i _ ↦ g (i + 1)) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun v hv ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hi
      have hgd : (L.getD i (0, 0)).1 = L[i].1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some]
      have hg_i := hget_idx i hi.1
      rw [RootedTree.mem_children]
      refine ⟨hg_mem (i + 1) (by omega), fun hr ↦ ?_, ?_⟩
      · have := hfg (i + 1) (by omega); rw [hr, hf_root] at this; omega
      · have hpu : f (T.parent (g (i + 1))) = u := hg_i.1.symm.trans (hgd.symm.trans hi.2)
        have hpV : T.parent (g (i + 1)) ∈ T.verts := T.parent_mem _ (hg_mem (i + 1) (by omega))
        rw [← hgf _ hpV, hpu]
    · rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have h1 := congrArg f heq
      rw [hfg (i₁ + 1) (by omega), hfg (i₂ + 1) (by omega)] at h1
      omega
    · rw [RootedTree.mem_children] at hv
      have hfv_lt := hf_lt v hv.1
      have hfv_ne0 := hf_ne0 v hv.1 hv.2.1
      refine ⟨f v - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have hi : f v - 1 < L.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        obtain ⟨hlt, hp, _, _⟩ := hget v hv.1 hv.2.1
        rw [hp, hv.2.2, hfg u hu]
      · have h1 : f v - 1 + 1 = f v := by omega
        rw [h1, hgf v hv.1]
  have hL_valid : L.isValid = true := by
    refine RawMergeTree.isValid_of_forall (fun i hi ↦ ?_) (fun u hu ↦ ?_)
    · have hg_i := hget_idx i hi
      exact ⟨hg_i.2.1, hg_i.2.2.1⟩
    · dsimp only
      rw [hdeg u hu]
      by_cases hu0 : u = 0
      · subst hu0
        simp only [↓reduceIte, hfg0]
        rcases T.root_deg with h1 | h1
        · left
          have hcard : T.verts.card = L.length + 1 := by
            rw [← Finset.card_range (L.length + 1)]
            exact Finset.card_bij (fun v _ ↦ f v)
              (fun v hv ↦ Finset.mem_range.mpr (hf_lt v hv))
              (fun a ha b hb hab ↦ by rw [← hgf a ha, ← hgf b hb, hab])
              (fun x hx ↦ ⟨g x, hg_mem x (Finset.mem_range.mp hx),
                hfg x (Finset.mem_range.mp hx)⟩)
          apply List.eq_nil_of_length_eq_zero; omega
        · right; exact h1
      · simp only [hu0, ↓reduceIte]
        have hgr : g u ≠ T.root := fun hr ↦ hu0 (by rw [← hfg u hu, hr, hf_root])
        exact T.inner_deg (g u) (hg_mem u hu) hgr
  refine ⟨hL_valid, ⟨{
    toFun := g
    invFun := f
    map_mem := fun u hu ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hu
      exact hg_mem u hu
    inv_mem := fun v hv ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range]
      exact hf_lt v hv
    left_inv := fun u hu ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hu
      exact hfg u hu
    right_inv := fun v hv ↦ hgf v hv
    map_root := by rw [RawMergeTree.toEdgeMergeTree_root]; exact hfg0
    map_parent := fun u hu ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hu
      rw [RawMergeTree.toEdgeMergeTree_parent]
      cases u with
      | zero => rw [RawMergeTree.parentFn_zero, hfg0, T.parent_root]
      | succ i =>
        have hi : i < L.length := by omega
        rw [RawMergeTree.parentFn_succ L hi, (hget_idx i hi).1,
          hgf _ (T.parent_mem _ (hg_mem (i + 1) hu))]
    map_weight := fun u hu hne ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hu
      rw [RawMergeTree.toEdgeMergeTree_root] at hne
      rw [RawMergeTree.toEdgeMergeTree_weight]
      cases u with
      | zero => exact absurd rfl hne
      | succ i =>
        have hi : i < L.length := by omega
        rw [RawMergeTree.weightFn_succ L hi]
        exact (hget_idx i hi).2.2.2.symm }⟩⟩

end RawBijBuilder

/-! ### Explicit polynomial-time reduction `ThreeExactCover → MergeTreeEditDecision` -/

/-- Decidable check that a list has three pairwise distinct natural numbers. -/
@[expose] def isTripleBool (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

/-- Deduplicated universe list preserving first-occurrence order. -/
@[expose] def dedupList (l : List ℕ) : List ℕ :=
  (l.zipIdx.filter fun p ↦ l.idxOf p.1 == p.2).map Prod.fst

/-- Constant yes-instance `(([], []), 0)` (`δ_E(bot, bot) = 0 ≤ 0`). -/
@[expose] def yesMergeTreeInstance : MergeTreeEditInstance :=
  (([], []), 0)

/-- Constant no-instance `(([(0, 1)], []), 0)` (`δ_E(1-edge, bot) = 1 > 0`). -/
@[expose] def noMergeTreeInstance : MergeTreeEditInstance :=
  (([(0, 1)], []), 0)

/-- Compressed universe index of entry `(j, s)` in `C` relative to `U`. -/
@[expose] def elemIndex (C : List (List ℕ)) (U : List ℕ) (j s : ℕ) : ℕ :=
  U.idxOf ((C.getD j []).getD s 0)

/-- Topologically ordered `RawMergeTree` encoding the Section 3 reduction tree `T₁`. -/
@[expose] def rawRedTree1 (C : List (List ℕ)) (U : List ℕ) (k : ℕ) : RawMergeTree :=
  let n := C.length
  let m := 3 * k
  [(0, 1)] ++
  ((List.range n).map fun _ ↦ (1, 1)) ++
  ((List.range n).flatMap fun j ↦ (List.range 3).map fun _ ↦ (2 + j, 1)) ++
  ((List.range n).flatMap fun j ↦ (List.range 3).map fun s ↦
    (2 + n + 3 * j + s, elemIndex C U j s + 1)) ++
  ((List.range n).flatMap fun j ↦ (List.range 3).map fun s ↦
    (2 + 4 * n + 3 * j + s, 1)) ++
  ((List.range n).flatMap fun j ↦ (List.range 3).flatMap fun s ↦
    (List.range m).map fun t ↦
      let a := elemIndex C U j s
      if t == a then (2 + 4 * n + 3 * j + s, a + 1)
      else (2 + n + 3 * j + s, 2 * (t + 1)))

/-- Topologically ordered `RawMergeTree` encoding the Section 3 reduction tree `T₂`. -/
@[expose] def rawRedTree2 (k n : ℕ) : RawMergeTree :=
  let m := 3 * k
  let dCnt := n - k
  let offD := 2 + 3 * m + m * m
  [(0, 1)] ++
  ((List.range m).map fun _ ↦ (1, 1)) ++
  ((List.range m).map fun i ↦ (2 + i, i + 1)) ++
  ((List.range m).map fun i ↦ (2 + m + i, 1)) ++
  ((List.range m).flatMap fun i ↦ (List.range m).map fun t ↦
    if t == i then (2 + m + i, i + 1) else (2 + i, 2 * (t + 1))) ++
  ((List.range dCnt).map fun _ ↦ (1, 1)) ++
  ((List.range dCnt).flatMap fun d ↦ (List.range 3).map fun _ ↦ (offD + d, 1)) ++
  ((List.range dCnt).flatMap fun d ↦ (List.range 3).flatMap fun s ↦
    (List.range m).map fun t ↦ (offD + dCnt + 3 * d + s, 2 * (t + 1)))

/-- **Explicit Section 3 Reduction (`main.tex:838-854`)**: reduces an Exact Cover by 3-Sets
instance `C : List (List ℕ)` to a binary-encoded `MergeTreeEditInstance`. -/
@[expose] def reduceX3C (C : List (List ℕ)) : MergeTreeEditInstance :=
  if !(C.all isTripleBool) then noMergeTreeInstance
  else
    let U := dedupList C.flatten
    let m := U.length
    let n := C.length
    if m == 0 then yesMergeTreeInstance
    else if m % 3 != 0 then noMergeTreeInstance
    else
      let k := m / 3
      if k - n != 0 then noMergeTreeInstance
      else if n == 1 then yesMergeTreeInstance
      else ((rawRedTree1 C U k, rawRedTree2 k n), 3 * n - 2 * k)

/-- `isTripleBool S = true` iff `S` has length `3` and pairwise distinct elements. -/
theorem isTripleBool_iff (S : List ℕ) : isTripleBool S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  all_goals simp [isTripleBool, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

/-- `dedupList l` has the same elements as `l`. -/
theorem dedupList_mem_iff (l : List ℕ) (x : ℕ) : x ∈ dedupList l ↔ x ∈ l := by
  unfold dedupList
  simp only [List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, i, ⟨hmem, _⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    exact List.mem_of_getElem? hmem
  · intro hx
    have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    refine ⟨x, l.idxOf x, ⟨?_, rfl⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- `dedupList l` has no duplicate elements. -/
theorem dedupList_nodup (l : List ℕ) : (dedupList l).Nodup := by
  unfold dedupList
  have hzip_nd : l.zipIdx.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have h1 := congrArg Prod.snd hij
    simp only [List.getElem_zipIdx, Nat.zero_add] at h1
    exact Fin.ext h1
  have hnd : (l.zipIdx.filter fun p ↦ l.idxOf p.1 == p.2).Nodup := hzip_nd.filter _
  refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) hnd
  rw [List.mem_filter, beq_iff_eq] at hp₁ hp₂
  exact Prod.ext heq (hp₁.2.symm.trans (heq ▸ hp₂.2))

/-- `yesMergeTreeInstance` is a yes-instance of `MergeTreeEditDecision`. -/
theorem yesMergeTreeInstance_mem : yesMergeTreeInstance ∈ MergeTreeEditDecision := by
  refine ⟨by decide, by decide, ?_⟩
  simp [yesMergeTreeInstance, editDist_self]

/-- `noMergeTreeInstance` is a no-instance of `MergeTreeEditDecision`. -/
theorem noMergeTreeInstance_notMem : noMergeTreeInstance ∉ MergeTreeEditDecision := by
  rintro ⟨h1, h2, hle⟩
  dsimp only [noMergeTreeInstance] at h1 h2 hle
  have hdiff := abs_totalPersistence_sub_le_editDist
    (RawMergeTree.toEdgeMergeTree [(0, 1)] h1) (RawMergeTree.toEdgeMergeTree [] h2)
  have hp1 : (RawMergeTree.toEdgeMergeTree [(0, 1)] h1).totalPersistence = 1 := by
    rw [EdgeMergeTree.totalPersistence_eq_sum]
    have hverts : (RawMergeTree.toEdgeMergeTree [(0, 1)] h1).verts.erase
        (RawMergeTree.toEdgeMergeTree [(0, 1)] h1).root = {1} := by
      rw [RawMergeTree.toEdgeMergeTree_verts, RawMergeTree.toEdgeMergeTree_root]
      decide
    rw [hverts, Finset.sum_singleton, RawMergeTree.toEdgeMergeTree_weight]
    have hw : RawMergeTree.weightFn [(0, 1)] (0 + 1) = ([(0, 1)] : RawMergeTree)[0].2 :=
      RawMergeTree.weightFn_succ [(0, 1)] (i := 0) (by decide)
    simpa using congrArg ((↑) : ℕ → ℝ) hw
  have hp2 : (RawMergeTree.toEdgeMergeTree [] h2).totalPersistence = 0 := by
    rw [EdgeMergeTree.totalPersistence_eq_sum]
    have hverts : (RawMergeTree.toEdgeMergeTree [] h2).verts.erase
        (RawMergeTree.toEdgeMergeTree [] h2).root = ∅ := by
      rw [RawMergeTree.toEdgeMergeTree_verts, RawMergeTree.toEdgeMergeTree_root]
      decide
    rw [hverts, Finset.sum_empty]
  simp only [Nat.cast_zero] at hle
  rw [hp1, hp2, sub_zero, abs_one] at hdiff
  linarith

/-- On in-bounds `(j, s)`, `elemIndex C U j s` is the index of `C[j][s]` in `U`. -/
theorem elemIndex_getElem {C : List (List ℕ)} {U : List ℕ} {j s : ℕ}
    (hj : j < C.length) (hs : s < (C[j]'hj).length) :
    elemIndex C U j s = U.idxOf ((C[j]'hj)[s]'hs) := by
  unfold elemIndex
  have h1 : C.getD j [] = C[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]

/-- `reduceX3C` returns `noMergeTreeInstance` when some entry is not a valid triple. -/
theorem reduceX3C_of_not_all {C : List (List ℕ)} (h : C.all isTripleBool = false) :
    reduceX3C C = noMergeTreeInstance := by
  simp [reduceX3C, h]

/-- `reduceX3C` returns `yesMergeTreeInstance` when all entries are triples and `U` is empty. -/
theorem reduceX3C_of_zero {C : List (List ℕ)} (hall : C.all isTripleBool = true)
    (hm0 : (dedupList C.flatten).length = 0) :
    reduceX3C C = yesMergeTreeInstance := by
  simp [reduceX3C, hall, hm0]

/-- `reduceX3C` returns `noMergeTreeInstance` when `|U|` is nonzero and not divisible by `3`. -/
theorem reduceX3C_of_mod_ne_zero {C : List (List ℕ)} (hall : C.all isTripleBool = true)
    (hm0 : (dedupList C.flatten).length ≠ 0) (hmod : (dedupList C.flatten).length % 3 ≠ 0) :
    reduceX3C C = noMergeTreeInstance := by
  have h1 : ((dedupList C.flatten).length == 0) = false := beq_false_of_ne hm0
  have h2 : ((dedupList C.flatten).length % 3 != 0) = true := by simp [hmod]
  simp [reduceX3C, hall, h1, h2]

/-- `reduceX3C` returns `noMergeTreeInstance` when `|U| / 3 > C.length`. -/
theorem reduceX3C_of_gt {C : List (List ℕ)} (hall : C.all isTripleBool = true)
    (hm0 : (dedupList C.flatten).length ≠ 0) (hmod : (dedupList C.flatten).length % 3 = 0)
    (hlt : C.length < (dedupList C.flatten).length / 3) :
    reduceX3C C = noMergeTreeInstance := by
  have h1 : ((dedupList C.flatten).length == 0) = false := beq_false_of_ne hm0
  have h2 : ((dedupList C.flatten).length % 3 != 0) = false := by simp [hmod]
  have h3 : ((dedupList C.flatten).length / 3 - C.length != 0) = true := by
    simp only [bne_iff_ne, ne_eq]; omega
  simp [reduceX3C, hall, h1, h2, h3]

/-- `reduceX3C` returns `yesMergeTreeInstance` on a valid single-triple instance (`n = 1`). -/
theorem reduceX3C_of_one {C : List (List ℕ)} (hall : C.all isTripleBool = true)
    (hm0 : (dedupList C.flatten).length ≠ 0) (hmod : (dedupList C.flatten).length % 3 = 0)
    (hkn : (dedupList C.flatten).length / 3 ≤ C.length) (hn1 : C.length = 1) :
    reduceX3C C = yesMergeTreeInstance := by
  have h1 : ((dedupList C.flatten).length == 0) = false := beq_false_of_ne hm0
  have h2 : ((dedupList C.flatten).length % 3 != 0) = false := by simp [hmod]
  have h3 : ((dedupList C.flatten).length / 3 - C.length != 0) = false := by
    simp [Nat.sub_eq_zero_of_le hkn]
  have h4 : (C.length == 1) = true := by simp [hn1]
  simp [reduceX3C, hall, h1, h2, h3, h4]

/-- Main branch of `reduceX3C` for non-degenerate instances (`n ≥ 2`, `1 ≤ k ≤ n`). -/
theorem reduceX3C_main {C : List (List ℕ)} (hall : C.all isTripleBool = true)
    (hm0 : (dedupList C.flatten).length ≠ 0) (hmod : (dedupList C.flatten).length % 3 = 0)
    (hkn : (dedupList C.flatten).length / 3 ≤ C.length) (hn1 : C.length ≠ 1) :
    reduceX3C C =
      ((rawRedTree1 C (dedupList C.flatten) ((dedupList C.flatten).length / 3),
        rawRedTree2 ((dedupList C.flatten).length / 3) C.length),
        3 * C.length - 2 * ((dedupList C.flatten).length / 3)) := by
  have h1 : ((dedupList C.flatten).length == 0) = false := beq_false_of_ne hm0
  have h2 : ((dedupList C.flatten).length % 3 != 0) = false := by simp [hmod]
  have h3 : ((dedupList C.flatten).length / 3 - C.length != 0) = false := by
    simp [Nat.sub_eq_zero_of_le hkn]
  have h4 : (C.length == 1) = false := beq_false_of_ne hn1
  simp [reduceX3C, hall, h1, h2, h3, h4]

/-! ### Polynomial-time computability of `reduceX3C` -/

section PolyTimeReduction

private abbrev encRawUnary : RawMergeTree ↪ List Bool :=
  encList (encPair encUnary encUnary)

private abbrev Red1In := (List (List ℕ) × List ℕ) × ℕ

private abbrev encRed1In : Red1In ↪ List Bool :=
  encPair (encPair encNatSetList (encList encNat)) encUnary

private theorem poly_rawUnary_to_binary :
    ComputableInPolyTime (fun L : RawMergeTree ↦ L) encRawUnary encRawMergeTree := by
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p)
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hm := ComputableInPolyTime.map hpair
  have hmap_id : (List.map (fun p : ℕ × ℕ ↦ p)) = (fun L ↦ L) := funext fun L ↦ List.map_id L
  rw [hmap_id] at hm
  exact hm

private theorem poly_isTripleBool :
    ComputableInPolyTime isTripleBool (encList encNat) encBool := by
  unfold isTripleBool
  have hid := ComputableInPolyTime.id' (encIn := encList encNat)
  have hg0 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 0 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput hid (ComputableInPolyTime.const 0) 0
  have hg1 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 1 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput hid (ComputableInPolyTime.const 1) 0
  have hg2 : ComputableInPolyTime (fun S : List ℕ ↦ S.getD 2 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput hid (ComputableInPolyTime.const 2) 0
  refine ComputableInPolyTime.bool_and' ?_ (ComputableInPolyTime.bne (encB := encNat) hg1 hg2)
  refine ComputableInPolyTime.bool_and' ?_ (ComputableInPolyTime.bne (encB := encNat) hg0 hg2)
  refine ComputableInPolyTime.bool_and' ?_ (ComputableInPolyTime.bne (encB := encNat) hg0 hg1)
  exact ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.length_list encNat) (ComputableInPolyTime.const 3)

private theorem poly_dedupList :
    ComputableInPolyTime dedupList (encList encNat) (encList encNat) := by
  unfold dedupList
  refine (ComputableInPolyTime.map (encA := encPair encNat encUnary) (encB := encNat)
    (ComputableInPolyTime.fst _ _)).comp ?_
  refine ComputableInPolyTime.filterWithInput (encA := encPair encNat encUnary)
    (ComputableInPolyTime.zipIdx encNat) ?_
  have hl := ComputableInPolyTime.fst (encList encNat) (encPair encNat encUnary)
  have hp := ComputableInPolyTime.snd (encList encNat) (encPair encNat encUnary)
  have hp1 := (ComputableInPolyTime.fst encNat encUnary).comp hp
  have hp2 := (ComputableInPolyTime.snd encNat encUnary).comp hp
  exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.idxOfWithInput hl hp1) hp2

private theorem poly_elemIndex {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → List (List ℕ)} {U : γ → List ℕ} {j s : γ → ℕ}
    (hC : ComputableInPolyTime C encIn encNatSetList)
    (hU : ComputableInPolyTime U encIn (encList encNat))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x ↦ elemIndex (C x) (U x) (j x) (s x)) encIn encUnary := by
  unfold elemIndex
  exact ComputableInPolyTime.idxOfWithInput hU
    (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hC hj []) hs 0)

private theorem poly_listAppend {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f g : γ → List α}
    (hf : ComputableInPolyTime f encIn (encList encA))
    (hg : ComputableInPolyTime g encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ f x ++ g x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (hf.prod hg)

private theorem poly_range_unary {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (n x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hn

private theorem poly_r1_C : ComputableInPolyTime (fun p : Red1In ↦ p.1.1) encRed1In encNatSetList :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)

private theorem poly_r1_U :
    ComputableInPolyTime (fun p : Red1In ↦ p.1.2) encRed1In (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)

private theorem poly_r1_k : ComputableInPolyTime (fun p : Red1In ↦ p.2) encRed1In encUnary :=
  ComputableInPolyTime.snd _ _

private theorem poly_r1_n :
    ComputableInPolyTime (fun p : Red1In ↦ p.1.1.length) encRed1In encUnary :=
  (ComputableInPolyTime.length_list (encList encNat)).comp poly_r1_C

private theorem poly_r1_b3 :
    ComputableInPolyTime
      (fun p : Red1In ↦ (List.range p.1.1.length).flatMap fun j ↦ (List.range 3).map fun s ↦
        (2 + p.1.1.length + 3 * j + s, elemIndex p.1.1 p.1.2 j s + 1))
      encRed1In encRawUnary := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (poly_range_unary poly_r1_n) ?_
  let encPJ := encPair encRed1In encUnary
  let encPJS := encPair encPJ encUnary
  refine ComputableInPolyTime.mapWith (encP := encPJ) (encA := encUnary)
    (encB := encPair encUnary encUnary)
    (f := fun q : (Red1In × ℕ) × ℕ ↦
      (2 + q.1.1.1.1.length + 3 * q.1.2 + q.2, elemIndex q.1.1.1.1 q.1.1.1.2 q.1.2 q.2 + 1))
    (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (ComputableInPolyTime.const (List.range 3))
  have hp : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.1.1) encPJS encRed1In :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.1.2) encPJS encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.2) encPJS encUnary :=
    ComputableInPolyTime.snd _ _
  have hfst : ComputableInPolyTime
      (fun q : (Red1In × ℕ) × ℕ ↦ 2 + q.1.1.1.1.length + 3 * q.1.2 + q.2) encPJS encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) (poly_r1_n.comp hp))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hj)) hs
  have hsnd : ComputableInPolyTime
      (fun q : (Red1In × ℕ) × ℕ ↦ elemIndex q.1.1.1.1 q.1.1.1.2 q.1.2 q.2 + 1) encPJS encUnary :=
    ComputableInPolyTime.unary_add'
      (poly_elemIndex (poly_r1_C.comp hp) (poly_r1_U.comp hp) hj hs) (ComputableInPolyTime.const 1)
  exact hfst.prod hsnd

private theorem poly_r1_b4 :
    ComputableInPolyTime
      (fun p : Red1In ↦ (List.range p.1.1.length).flatMap fun j ↦ (List.range 3).map fun s ↦
        (2 + 4 * p.1.1.length + 3 * j + s, 1))
      encRed1In encRawUnary := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (poly_range_unary poly_r1_n) ?_
  let encPJ := encPair encRed1In encUnary
  let encPJS := encPair encPJ encUnary
  refine ComputableInPolyTime.mapWith (encP := encPJ) (encA := encUnary)
    (encB := encPair encUnary encUnary)
    (f := fun q : (Red1In × ℕ) × ℕ ↦ (2 + 4 * q.1.1.1.1.length + 3 * q.1.2 + q.2, 1))
    (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (ComputableInPolyTime.const (List.range 3))
  have hp : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.1.1) encPJS encRed1In :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.1.2) encPJS encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.2) encPJS encUnary :=
    ComputableInPolyTime.snd _ _
  have hfst : ComputableInPolyTime
      (fun q : (Red1In × ℕ) × ℕ ↦ 2 + 4 * q.1.1.1.1.length + 3 * q.1.2 + q.2) encPJS encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) (poly_r1_n.comp hp)))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hj)) hs
  exact hfst.prod (ComputableInPolyTime.const 1)

private theorem poly_r1_b5 :
    ComputableInPolyTime
      (fun p : Red1In ↦ (List.range p.1.1.length).flatMap fun j ↦ (List.range 3).flatMap fun s ↦
        (List.range (3 * p.2)).map fun t ↦
          let a := elemIndex p.1.1 p.1.2 j s
          if t == a then (2 + 4 * p.1.1.length + 3 * j + s, a + 1)
          else (2 + p.1.1.length + 3 * j + s, 2 * (t + 1)))
      encRed1In encRawUnary := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (poly_range_unary poly_r1_n) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (List.range 3)) ?_
  let encJS := encPair (encPair encRed1In encUnary) encUnary
  let encJST := encPair encJS encUnary
  have hpJS : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ q.1.1) encJS encRed1In :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hmJS : ComputableInPolyTime (fun q : (Red1In × ℕ) × ℕ ↦ 3 * q.1.1.2) encJS encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) (poly_r1_k.comp hpJS)
  refine ComputableInPolyTime.mapWith (encP := encJS) (encA := encUnary)
    (encB := encPair encUnary encUnary)
    (f := fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦
      let a := elemIndex q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2 q.1.2
      if q.2 == a then (2 + 4 * q.1.1.1.1.1.length + 3 * q.1.1.2 + q.1.2, a + 1)
      else (2 + q.1.1.1.1.1.length + 3 * q.1.1.2 + q.1.2, 2 * (q.2 + 1)))
    (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (poly_range_unary hmJS)
  have h1 : ComputableInPolyTime (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ q.1) encJST encJS :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ q.1.1.1) encJST encRed1In :=
    hpJS.comp h1
  have hj : ComputableInPolyTime (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encJST encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  have hs : ComputableInPolyTime (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ q.1.2) encJST encUnary :=
    (ComputableInPolyTime.snd _ _).comp h1
  have ht : ComputableInPolyTime (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ q.2) encJST encUnary :=
    ComputableInPolyTime.snd _ _
  have ha : ComputableInPolyTime
      (fun q : ((Red1In × ℕ) × ℕ) × ℕ ↦ elemIndex q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2 q.1.2)
      encJST encUnary :=
    poly_elemIndex (poly_r1_C.comp hp) (poly_r1_U.comp hp) hj hs
  refine ComputableInPolyTime.ite' (encC := encBool) (ComputableInPolyTime.unary_beq ht ha) ?_ ?_
  · refine (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) (poly_r1_n.comp hp)))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hj)) hs).prod
      (ComputableInPolyTime.unary_add' ha (ComputableInPolyTime.const 1))
  · refine (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) (poly_r1_n.comp hp))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hj)) hs).prod
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)))

private theorem poly_rawRedTree1_unary :
    ComputableInPolyTime (fun p : Red1In ↦ rawRedTree1 p.1.1 p.1.2 p.2)
      encRed1In encRawUnary := by
  unfold rawRedTree1
  have hb0 : ComputableInPolyTime (fun _ : Red1In ↦ [(0, 1)]) encRed1In encRawUnary :=
    ComputableInPolyTime.const [(0, 1)]
  have hb1 : ComputableInPolyTime
      (fun p : Red1In ↦ (List.range p.1.1.length).map fun _ ↦ (1, 1)) encRed1In encRawUnary :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun _ ↦ (1, 1)) (par := fun _ ↦ false)
      (ComputableInPolyTime.const (1, 1)) (ComputableInPolyTime.const false)
      (poly_range_unary poly_r1_n)
  have hb2 : ComputableInPolyTime
      (fun p : Red1In ↦ (List.range p.1.1.length).flatMap fun j ↦
        (List.range 3).map fun _ ↦ (2 + j, 1)) encRed1In encRawUnary := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (poly_range_unary poly_r1_n) ?_
    refine ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun q : ℕ × ℕ ↦ (2 + q.1, 1))
      (par := fun q : Red1In × ℕ ↦ q.2) ?_ (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const (List.range 3))
    exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.const 1)
  exact poly_listAppend (poly_listAppend (poly_listAppend (poly_listAppend
    (poly_listAppend hb0 hb1) hb2) poly_r1_b3) poly_r1_b4) poly_r1_b5

private abbrev encKN : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary

private theorem poly_r2_m : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 3 * p.1) encKN encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) (ComputableInPolyTime.fst _ _)

private theorem poly_r2_dCnt : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 - p.1) encKN encUnary :=
  ComputableInPolyTime.unary_sub' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

private theorem poly_r2_offD :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 + 3 * (3 * p.1) + (3 * p.1) * (3 * p.1))
      encKN encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) poly_r2_m))
    (ComputableInPolyTime.unary_mul' poly_r2_m poly_r2_m)

private theorem poly_r2_c4 :
    ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (3 * p.1)).flatMap fun i ↦ (List.range (3 * p.1)).map fun t ↦
        if t == i then (2 + 3 * p.1 + i, i + 1) else (2 + i, 2 * (t + 1)))
      encKN encRawUnary := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (poly_range_unary poly_r2_m) ?_
  let encPI := encPair encKN encUnary
  let encPIT := encPair encPI encUnary
  have hpPI : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1) encPI encKN :=
    ComputableInPolyTime.fst _ _
  refine ComputableInPolyTime.mapWith (encP := encPI) (encA := encUnary)
    (encB := encPair encUnary encUnary)
    (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ if q.2 == q.1.2 then (2 + 3 * q.1.1.1 + q.1.2, q.1.2 + 1)
      else (2 + q.1.2, 2 * (q.2 + 1)))
    (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (poly_range_unary (poly_r2_m.comp hpPI))
  have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1) encPIT encKN :=
    hpPI.comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) encPIT encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ht : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) encPIT encUnary :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.ite' (encC := encBool) (ComputableInPolyTime.unary_beq ht hi) ?_ ?_
  · exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) (poly_r2_m.comp hp)) hi).prod
      (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1))
  · exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hi).prod
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)))

private theorem poly_r2_c7 :
    ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (p.2 - p.1)).flatMap fun d ↦ (List.range 3).flatMap fun s ↦
        (List.range (3 * p.1)).map fun t ↦
          (2 + 3 * (3 * p.1) + (3 * p.1) * (3 * p.1) + (p.2 - p.1) + 3 * d + s, 2 * (t + 1)))
      encKN encRawUnary := by
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (poly_range_unary poly_r2_dCnt) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (List.range 3)) ?_
  let encDS := encPair (encPair encKN encUnary) encUnary
  let encDST := encPair encDS encUnary
  have hpDS : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1) encDS encKN :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.mapWith (encP := encDS) (encA := encUnary)
    (encB := encPair encUnary encUnary)
    (f := fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      (2 + 3 * (3 * q.1.1.1.1) + (3 * q.1.1.1.1) * (3 * q.1.1.1.1) + (q.1.1.1.2 - q.1.1.1.1) +
        3 * q.1.1.2 + q.1.2, 2 * (q.2 + 1)))
    (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (poly_range_unary (poly_r2_m.comp hpDS))
  have h1 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1) encDST encDS :=
    ComputableInPolyTime.fst _ _
  have hp : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1) encDST encKN :=
    hpDS.comp h1
  have hd : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encDST encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  have hs : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) encDST encUnary :=
    (ComputableInPolyTime.snd _ _).comp h1
  have ht : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) encDST encUnary :=
    ComputableInPolyTime.snd _ _
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (poly_r2_offD.comp hp) (poly_r2_dCnt.comp hp))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hd)) hs).prod
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)))

private theorem poly_rawRedTree2_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ rawRedTree2 p.1 p.2) encKN encRawUnary := by
  unfold rawRedTree2
  have hc0 : ComputableInPolyTime (fun _ : ℕ × ℕ ↦ [(0, 1)]) encKN encRawUnary :=
    ComputableInPolyTime.const [(0, 1)]
  have hc1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (List.range (3 * p.1)).map fun _ ↦ (1, 1))
      encKN encRawUnary :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun _ ↦ (1, 1)) (par := fun _ ↦ false)
      (ComputableInPolyTime.const (1, 1)) (ComputableInPolyTime.const false)
      (poly_range_unary poly_r2_m)
  have hc2 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (3 * p.1)).map fun i ↦ (2 + i, i + 1)) encKN encRawUnary := by
    refine ComputableInPolyTime.mapWith (encP := encBool) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun q : Bool × ℕ ↦ (2 + q.2, q.2 + 1))
      (par := fun _ ↦ false) ?_ (ComputableInPolyTime.const false) (poly_range_unary poly_r2_m)
    have hi := ComputableInPolyTime.snd encBool encUnary
    exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hi).prod
      (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1))
  have hc3 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (3 * p.1)).map fun i ↦ (2 + 3 * p.1 + i, 1))
      encKN encRawUnary := by
    refine ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun q : ℕ × ℕ ↦ (2 + q.1 + q.2, 1))
      (par := fun p ↦ 3 * p.1) ?_ poly_r2_m (poly_range_unary poly_r2_m)
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.const 1)
  have hc5 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (List.range (p.2 - p.1)).map fun _ ↦ (1, 1))
      encKN encRawUnary :=
    ComputableInPolyTime.mapWith (encP := encBool) (encA := encUnary)
      (encB := encPair encUnary encUnary) (f := fun _ ↦ (1, 1)) (par := fun _ ↦ false)
      (ComputableInPolyTime.const (1, 1)) (ComputableInPolyTime.const false)
      (poly_range_unary poly_r2_dCnt)
  have hc6 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (p.2 - p.1)).flatMap fun d ↦
        (List.range 3).map fun _ ↦ (2 + 3 * (3 * p.1) + (3 * p.1) * (3 * p.1) + d, 1))
      encKN encRawUnary := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (poly_range_unary poly_r2_dCnt) ?_
    let encPD := encPair encKN encUnary
    refine ComputableInPolyTime.mapWith (encP := encPD) (encA := encUnary)
      (encB := encPair encUnary encUnary)
      (f := fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (2 + 3 * (3 * q.1.1.1) + (3 * q.1.1.1) * (3 * q.1.1.1) + q.1.2, 1))
      (par := fun q ↦ q) ?_ ComputableInPolyTime.id' (ComputableInPolyTime.const (List.range 3))
    have hp := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encPD encUnary)
    have hd := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encPD encUnary)
    exact (ComputableInPolyTime.unary_add' (poly_r2_offD.comp hp) hd).prod
      (ComputableInPolyTime.const 1)
  exact poly_listAppend (poly_listAppend (poly_listAppend (poly_listAppend
    (poly_listAppend (poly_listAppend (poly_listAppend hc0 hc1) hc2) hc3) poly_r2_c4) hc5) hc6)
    poly_r2_c7

private theorem poly_red_U :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ dedupList C.flatten)
      encNatSetList (encList encNat) :=
  poly_dedupList.comp (ComputableInPolyTime.flatten encNat)

private theorem poly_red_m :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length)
      encNatSetList encUnary :=
  (ComputableInPolyTime.length_list encNat).comp poly_red_U

private theorem poly_red_n :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ C.length) encNatSetList encUnary :=
  ComputableInPolyTime.length_list (encList encNat)

private theorem poly_red_k :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ (dedupList C.flatten).length / 3)
      encNatSetList encUnary :=
  (ComputableInPolyTime.unary_div_const 3).comp poly_red_m

private theorem poly_red_all :
    ComputableInPolyTime (fun C : List (List ℕ) ↦ !(C.all isTripleBool))
      encNatSetList encBool :=
  (ComputableInPolyTime.of_finite (!·)).comp
    (ComputableInPolyTime.allWith (encP := encBool) (encA := encList encNat)
      (test := fun q : Bool × List ℕ ↦ isTripleBool q.2) (par := fun _ ↦ false)
      (poly_isTripleBool.comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id')

private theorem poly_red_base :
    ComputableInPolyTime
      (fun C : List (List ℕ) ↦
        ((rawRedTree1 C (dedupList C.flatten) ((dedupList C.flatten).length / 3),
          rawRedTree2 ((dedupList C.flatten).length / 3) C.length),
          3 * C.length - 2 * ((dedupList C.flatten).length / 3)))
      encNatSetList encMergeTreeEditInstance := by
  have hArg1 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((C, dedupList C.flatten), (dedupList C.flatten).length / 3))
      encNatSetList encRed1In :=
    ((ComputableInPolyTime.id' (encIn := encNatSetList)).prod poly_red_U).prod poly_red_k
  have hT1_u := poly_rawRedTree1_unary.comp' hArg1
  have hT1 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ rawRedTree1 C (dedupList C.flatten)
        ((dedupList C.flatten).length / 3))
      encNatSetList encRawMergeTree :=
    poly_rawUnary_to_binary.comp' hT1_u
  have hArg2 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ ((dedupList C.flatten).length / 3, C.length))
      encNatSetList encKN :=
    poly_red_k.prod poly_red_n
  have hT2_u := poly_rawRedTree2_unary.comp' hArg2
  have hT2 : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ rawRedTree2 ((dedupList C.flatten).length / 3) C.length)
      encNatSetList encRawMergeTree :=
    poly_rawUnary_to_binary.comp' hT2_u
  have hc : ComputableInPolyTime
      (fun C : List (List ℕ) ↦ 3 * C.length - 2 * ((dedupList C.flatten).length / 3))
      encNatSetList encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) poly_red_n)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) poly_red_k))
  exact (hT1.prod hT2).prod hc

/-- **Polynomial-time Computability of `reduceX3C` (`main.tex:844-846`)**. -/
theorem computableInPolyTime_reduceX3C :
    ComputableInPolyTime reduceX3C encNatSetList encMergeTreeEditInstance := by
  have h5 := ComputableInPolyTime.ite' (encC := encBool)
    (ComputableInPolyTime.unary_beq poly_red_n (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const (encOut := encMergeTreeEditInstance) yesMergeTreeInstance)
    poly_red_base
  have h4 := ComputableInPolyTime.ite' (encC := encBool)
    (ComputableInPolyTime.bne (encB := encUnary)
      (ComputableInPolyTime.unary_sub' poly_red_k poly_red_n) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const (encOut := encMergeTreeEditInstance) noMergeTreeInstance) h5
  have h3 := ComputableInPolyTime.ite' (encC := encBool)
    (ComputableInPolyTime.bne (encB := encUnary)
      (ComputableInPolyTime.unary_mod' poly_red_m (ComputableInPolyTime.const 3))
      (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const (encOut := encMergeTreeEditInstance) noMergeTreeInstance) h4
  have h2 := ComputableInPolyTime.ite' (encC := encBool)
    (ComputableInPolyTime.unary_beq poly_red_m (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const (encOut := encMergeTreeEditInstance) yesMergeTreeInstance) h3
  have h1 := ComputableInPolyTime.ite' (encC := encBool) poly_red_all
    (ComputableInPolyTime.const (encOut := encMergeTreeEditInstance) noMergeTreeInstance) h2
  have heq : (fun C : List (List ℕ) ↦
      if !(C.all isTripleBool) then noMergeTreeInstance
      else if (dedupList C.flatten).length == 0 then yesMergeTreeInstance
      else if (dedupList C.flatten).length % 3 != 0 then noMergeTreeInstance
      else if (dedupList C.flatten).length / 3 - C.length != 0 then noMergeTreeInstance
      else if C.length == 1 then yesMergeTreeInstance
      else ((rawRedTree1 C (dedupList C.flatten) ((dedupList C.flatten).length / 3),
        rawRedTree2 ((dedupList C.flatten).length / 3) C.length),
        3 * C.length - 2 * ((dedupList C.flatten).length / 3))) = reduceX3C := by
    funext C
    rfl
  rw [heq] at h1
  exact h1

end PolyTimeReduction

end Papers.arxiv_2308_08484
