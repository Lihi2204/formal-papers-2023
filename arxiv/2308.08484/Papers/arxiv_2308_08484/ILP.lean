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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Integer Linear Program, Reencoding Lower Bounds, and Symmetry Reductions

Formalizes the Section 2 binary integer linear programming (ILP) model, 4-part reencoding lower
bound, and leaf/root symmetry reductions of Wetzels, Anders, and Garth (`arXiv:2308.08484`,
`main.tex:540-636`).

## Main definitions

* `RootedTree.ancPathEdges`, `EdgeMergeTree.ancPathWeight`: edge set and persistence of the
  directed root-to-leaf path from an ancestor `u` to a descendant `v`.
* `RootedTree.imaginaryParent`: the least non-pruned strict ancestor of `v` (`main.tex:551-555`).
* `DeformationILP`: feasible binary variable assignment (`mapVar`, `delVar`, `subDelVar`,
  `prunedVar`, `parentVar`, linearized conjunction `pmVar`) and its linear objective
  `DeformationILP.objective` (`main.tex:540-586`).
* `RootedTree.offPathEdges`: off-path subtrees hanging from vertices strictly between `u` and `e`
  (`main.tex:605`).

## Main results

* `editDist_eq_sInf_ilpObjective`: the minimum ILP objective equals `editDist T₁ T₂`.
* `reencoding_four_part_lower_bound`: the 4-part reencoding cost approximation (`main.tex:603-614`)
  is a sound lower bound on `M.cost` for every mapping realizing path match `(s₁, e₁) ↦ (s₂, e₂)`.
* `leaf_symmetry_of_mapping`, `leaf_extension_cost_le`, `root_symmetry_of_mapping`: soundness of
  the leaf and root symmetry reductions (`main.tex:619-636`).
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Ancestor paths and imaginary parents (`main.tex:551-555`) -/

/-- Edge set (identified by lower endpoints) of the path from strict ancestor `u` to `v`. -/
def RootedTree.ancPathEdges (T : RootedTree V) (u v : V) : Finset V :=
  T.verts.filter fun w ↦ T.IsStrictAncestor u w ∧ T.IsAncestor w v

/-- Membership in `ancPathEdges`. -/
theorem RootedTree.mem_ancPathEdges {T : RootedTree V} {u v w : V} :
    w ∈ T.ancPathEdges u v ↔ w ∈ T.verts ∧ T.IsStrictAncestor u w ∧ T.IsAncestor w v := by
  simp [RootedTree.ancPathEdges]

/-- Total persistence (edge-length sum) of the path from `u` to `v`. -/
def EdgeMergeTree.ancPathWeight (T : EdgeMergeTree V) (u v : V) : ℝ :=
  ∑ w ∈ T.ancPathEdges u v, T.weight w

/-- Equation lemma for `ancPathWeight`. -/
theorem EdgeMergeTree.ancPathWeight_eq_sum (T : EdgeMergeTree V) (u v : V) :
    T.ancPathWeight u v = ∑ w ∈ T.ancPathEdges u v, T.weight w := by rfl

/-- `ancPathWeight` is nonnegative. -/
theorem EdgeMergeTree.ancPathWeight_nonneg (T : EdgeMergeTree V) (u v : V) :
    0 ≤ T.ancPathWeight u v := by
  rw [ancPathWeight_eq_sum]
  refine Finset.sum_nonneg fun w hw ↦ ?_
  have hwm := RootedTree.mem_ancPathEdges.mp hw
  have hwr : w ≠ T.root := by
    rintro rfl
    have h1 := hwm.2.1.depth_lt
    rw [T.depth_root] at h1; omega
  exact le_of_lt (T.weight_pos w hwm.1 hwr)

/-- Strict ancestors of `v` that are not pruned in `K`. -/
def RootedTree.nonPrunedStrictAncestors (T : RootedTree V) (K : Finset V) (v : V) : Finset V :=
  T.verts.filter fun u ↦ T.IsStrictAncestor u v ∧ ¬ T.IsPruned K u

/-- The imaginary parent of `v` in `K` (`main.tex:552`): the deepest (least) strict ancestor of `v`
that is not pruned in `K` (defaults to `T.root` at the root). -/
noncomputable def RootedTree.imaginaryParent (T : RootedTree V) (K : Finset V) (v : V) : V :=
  if h : (T.nonPrunedStrictAncestors K v).Nonempty then
    (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth h).choose
  else T.root

/-- Characterization of `imaginaryParent` for non-root `v ∈ T.verts` when `T.root ∈ K`. -/
theorem RootedTree.imaginaryParent_spec (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.imaginaryParent K v ∈ T.verts ∧
    T.IsStrictAncestor (T.imaginaryParent K v) v ∧
    ¬ T.IsPruned K (T.imaginaryParent K v) ∧
    ∀ w ∈ T.verts, T.IsStrictAncestor (T.imaginaryParent K v) w →
      T.IsStrictAncestor w v → T.IsPruned K w := by
  have hr_in : T.root ∈ T.nonPrunedStrictAncestors K v :=
    Finset.mem_filter.mpr ⟨T.root_mem, ⟨T.root_isAncestor hv, hvr.symm⟩, fun h ↦ h.2.1 hr⟩
  have hne : (T.nonPrunedStrictAncestors K v).Nonempty := ⟨T.root, hr_in⟩
  have hdef : T.imaginaryParent K v =
      (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth hne).choose := by
    unfold RootedTree.imaginaryParent; simp [hne]
  have hspec := (Finset.exists_max_image (T.nonPrunedStrictAncestors K v) T.depth hne).choose_spec
  rw [← hdef] at hspec
  have hm := Finset.mem_filter.mp hspec.1
  refine ⟨hm.1, hm.2.1, hm.2.2, fun w hwV huw hwv ↦ ?_⟩
  by_contra hnot
  have hw_in : w ∈ T.nonPrunedStrictAncestors K v := Finset.mem_filter.mpr ⟨hwV, hwv, hnot⟩
  have hle := hspec.2 w hw_in
  have hlt := huw.depth_lt
  omega

/-- Uniqueness of the imaginary parent (`main.tex:555`). -/
theorem RootedTree.imaginaryParent_eq_iff (T : RootedTree V) {K : Finset V} (hr : T.root ∈ K)
    {u v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    u = T.imaginaryParent K v ↔
      u ∈ T.verts ∧ T.IsStrictAncestor u v ∧ ¬ T.IsPruned K u ∧
      ∀ w ∈ T.verts, T.IsStrictAncestor u w → T.IsStrictAncestor w v → T.IsPruned K w := by
  have hsp := T.imaginaryParent_spec hr hv hvr
  constructor
  · rintro rfl; exact hsp
  · rintro ⟨huV, huv, hu_npr, hmid⟩
    rcases T.isAncestor_total_of_isAncestor huv.1 hsp.2.1.1 with h | h
    · by_contra hne
      exact hsp.2.2.1 (hmid _ hsp.1 ⟨h, hne⟩ hsp.2.1)
    · by_contra hne
      exact hu_npr (hsp.2.2.2 u huV ⟨h, Ne.symm hne⟩ huv)

/-- The canonical path of `v ∈ K \ {root}` equals `ancPathEdges (imaginaryParent K v) v`. -/
theorem RootedTree.ancPathEdges_imaginaryParent (T : RootedTree V) {K : Finset V}
    (hr : T.root ∈ K) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.ancPathEdges (T.imaginaryParent K v) v = T.canonicalPathSet K v := by
  have hsp := T.imaginaryParent_spec hr hv hvr
  ext w
  rw [RootedTree.mem_ancPathEdges, RootedTree.mem_canonicalPathSet]
  constructor
  · rintro ⟨hwV, huw, hwv⟩
    have hwr : w ≠ T.root := by
      rintro rfl; have h1 := huw.depth_lt; rw [T.depth_root] at h1; omega
    refine ⟨hwV, hwr, hwv, fun x hxV hwx hxv ↦ ?_⟩
    have hux : T.IsStrictAncestor (T.imaginaryParent K v) x :=
      ⟨huw.1.trans hwx, fun h ↦ by
        have h1 := huw.depth_lt; have h2 := hwx.depth_le; rw [h] at h1; omega⟩
    exact hsp.2.2.2 x hxV hux hxv
  · rintro ⟨hwV, _, hwv, hcan⟩
    refine ⟨hwV, ?_, hwv⟩
    rcases T.isAncestor_total_of_isAncestor hsp.2.1.1 hwv with h | h
    · refine ⟨h, fun heq ↦ ?_⟩
      have hwv_s : T.IsStrictAncestor w v := ⟨hwv, fun h2 ↦ hsp.2.1.2 (heq.trans h2)⟩
      exact hsp.2.2.1 (heq ▸ hcan w hwV (T.isAncestor_refl hwV) hwv_s)
    · exfalso
      exact hsp.2.2.1 (hcan _ hsp.1 h hsp.2.1)

/-- `ancPathWeight` from `imaginaryParent K v` to `v` equals `inducedWeight K v`. -/
theorem EdgeMergeTree.ancPathWeight_imaginaryParent (T : EdgeMergeTree V) {K : Finset V}
    (hr : T.root ∈ K) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ T.root) :
    T.ancPathWeight (T.imaginaryParent K v) v = T.inducedWeight K v := by
  rw [ancPathWeight_eq_sum, inducedWeight_eq_sum, T.ancPathEdges_imaginaryParent hr hv hvr]

/-! ### Binary ILP formulation (`main.tex:540-586`) -/

/-- A feasible binary integer linear program (ILP) solution for the deformation-based edit distance
between `T₁` and `T₂` (`main.tex:540-586`). -/
structure DeformationILP
    (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) where
  /-- Mapping indicator `m_{u,v} ∈ {0,1}` (`main.tex:568`). -/
  mapVar : V → W → Bool
  /-- Deletion indicator `d_u ∈ {0,1}` on `T₁`. -/
  delVar₁ : V → Bool
  /-- Subtree-deletion indicator `D_u ∈ {0,1}` on `T₁`. -/
  subDelVar₁ : V → Bool
  /-- Pruning indicator `p_u ∈ {0,1}` on `T₁` (`main.tex:549`). -/
  prunedVar₁ : V → Bool
  /-- Imaginary-parent indicator `P_{u,v} ∈ {0,1}` on `T₁` (`main.tex:554-555`). -/
  parentVar₁ : V → V → Bool
  /-- Deletion indicator `d_v ∈ {0,1}` on `T₂`. -/
  delVar₂ : W → Bool
  /-- Subtree-deletion indicator `D_v ∈ {0,1}` on `T₂`. -/
  subDelVar₂ : W → Bool
  /-- Pruning indicator `p_v ∈ {0,1}` on `T₂`. -/
  prunedVar₂ : W → Bool
  /-- Imaginary-parent indicator `P_{u,v} ∈ {0,1}` on `T₂`. -/
  parentVar₂ : W → W → Bool
  /-- Linearized path-matching variable `M_{u₁,v₁,u₂,v₂} = m_{v₁,v₂} ∧ P₁_{u₁,v₁} ∧ P₂_{u₂,v₂}`
  (`main.tex:580`). -/
  pmVar : V → V → W → W → Bool
  /-- Support of `mapVar` lies in `V(T₁) × V(T₂)`. -/
  map_mem : ∀ u v, mapVar u v = true → u ∈ T₁.verts ∧ v ∈ T₂.verts
  /-- One-to-one constraint on rows (`main.tex:571`). -/
  map_row_le_one : ∀ u ∈ T₁.verts, (T₂.verts.filter fun v ↦ mapVar u v).card ≤ 1
  /-- One-to-one constraint on columns (`main.tex:571`). -/
  map_col_le_one : ∀ v ∈ T₂.verts, (T₁.verts.filter fun u ↦ mapVar u v).card ≤ 1
  /-- Ancestor preservation (`main.tex:572`). -/
  map_anc : ∀ u v x y, mapVar u v = true → mapVar x y = true →
    (T₁.IsAncestor u x ↔ T₂.IsAncestor v y)
  /-- Root-to-root matching (`main.tex:631-635`). -/
  map_root : mapVar T₁.root T₂.root = true
  /-- Deletion indicator definition on `T₁`. -/
  del₁_iff : ∀ u ∈ T₁.verts, delVar₁ u = true ↔ ∀ v ∈ T₂.verts, mapVar u v = false
  /-- Deletion indicator definition on `T₂`. -/
  del₂_iff : ∀ v ∈ T₂.verts, delVar₂ v = true ↔ ∀ u ∈ T₁.verts, mapVar u v = false
  /-- Kept subset of `T₁` is contraction-valid. -/
  valid₁ : T₁.ValidSubset (T₁.verts.filter fun u ↦ !delVar₁ u)
  /-- Kept subset of `T₂` is contraction-valid. -/
  valid₂ : T₂.ValidSubset (T₂.verts.filter fun v ↦ !delVar₂ v)
  /-- Subtree-deletion indicator on `T₁`. -/
  subDel₁_iff : ∀ u ∈ T₁.verts, subDelVar₁ u = true ↔ ∀ x ∈ T₁.descendants u, delVar₁ x = true
  /-- Subtree-deletion indicator on `T₂`. -/
  subDel₂_iff : ∀ v ∈ T₂.verts, subDelVar₂ v = true ↔ ∀ y ∈ T₂.descendants v, delVar₂ y = true
  /-- Pruning indicator on `T₁` (`main.tex:549`, with `delVar₁ u = true`). -/
  pruned₁_iff : ∀ u ∈ T₁.verts, prunedVar₁ u = true ↔
    delVar₁ u = true ∧ ((T₁.children u).filter fun c ↦ !subDelVar₁ c).card = 1
  /-- Pruning indicator on `T₂`. -/
  pruned₂_iff : ∀ v ∈ T₂.verts, prunedVar₂ v = true ↔
    delVar₂ v = true ∧ ((T₂.children v).filter fun c ↦ !subDelVar₂ c).card = 1
  /-- Imaginary-parent indicator on `T₁` (`main.tex:555`). -/
  parent₁_iff : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts, parentVar₁ u v = true ↔
    delVar₁ v = false ∧ T₁.IsStrictAncestor u v ∧ prunedVar₁ u = false ∧
    ∀ w ∈ T₁.verts, T₁.IsStrictAncestor u w → T₁.IsStrictAncestor w v → prunedVar₁ w = true
  /-- Imaginary-parent indicator on `T₂`. -/
  parent₂_iff : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts, parentVar₂ u v = true ↔
    delVar₂ v = false ∧ T₂.IsStrictAncestor u v ∧ prunedVar₂ u = false ∧
    ∀ w ∈ T₂.verts, T₂.IsStrictAncestor u w → T₂.IsStrictAncestor w v → prunedVar₂ w = true
  /-- Linearized conjunction `pmVar` (`main.tex:580`). -/
  pm_iff : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts, ∀ u₂ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
    pmVar u₁ v₁ u₂ v₂ = true ↔
      mapVar v₁ v₂ = true ∧ parentVar₁ u₁ v₁ = true ∧ parentVar₂ u₂ v₂ = true

namespace DeformationILP

/-- Linearized ILP objective function (`main.tex:561-563, 578-581`). -/
def objective {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W} (S : DeformationILP T₁ T₂) : ℝ :=
  T₁.totalPersistence + T₂.totalPersistence +
    ∑ u₁ ∈ T₁.verts, ∑ v₁ ∈ T₁.verts, ∑ u₂ ∈ T₂.verts, ∑ v₂ ∈ T₂.verts,
      if S.pmVar u₁ v₁ u₂ v₂ then
        |T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂| -
          T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂
      else 0

/-- Construct a feasible `DeformationILP` from any `DeformationMapping`. -/
noncomputable def ofMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : DeformationILP T₁ T₂ := by
  classical
  let mapV : V → W → Bool := fun u v ↦ decide (u ∈ M.K₁ ∧ M.iso.toFun u = v)
  let del1 : V → Bool := fun u ↦ decide (u ∉ M.K₁)
  let del2 : W → Bool := fun v ↦ decide (v ∉ M.K₂)
  let sdel1 : V → Bool := fun u ↦ decide (T₁.descendants u ∩ M.K₁ = ∅)
  let sdel2 : W → Bool := fun v ↦ decide (T₂.descendants v ∩ M.K₂ = ∅)
  let pr1 : V → Bool := fun u ↦ decide (T₁.IsPruned M.K₁ u)
  let pr2 : W → Bool := fun v ↦ decide (T₂.IsPruned M.K₂ v)
  let par1 : V → V → Bool := fun u v ↦
    decide (v ∈ M.K₁ ∧ v ≠ T₁.root ∧ u = T₁.imaginaryParent M.K₁ v)
  let par2 : W → W → Bool := fun u v ↦
    decide (v ∈ M.K₂ ∧ v ≠ T₂.root ∧ u = T₂.imaginaryParent M.K₂ v)
  let pm : V → V → W → W → Bool := fun u₁ v₁ u₂ v₂ ↦ mapV v₁ v₂ && par1 u₁ v₁ && par2 u₂ v₂
  have hK1_eq : (T₁.verts.filter fun u ↦ !del1 u) = M.K₁ := by
    ext u; simp only [Finset.mem_filter, del1, Bool.not_eq_true', decide_eq_false_iff_not,
      not_not, and_iff_right_iff_imp]
    exact fun h ↦ M.hK₁.subset h
  have hK2_eq : (T₂.verts.filter fun v ↦ !del2 v) = M.K₂ := by
    ext v; simp only [Finset.mem_filter, del2, Bool.not_eq_true', decide_eq_false_iff_not,
      not_not, and_iff_right_iff_imp]
    exact fun h ↦ M.hK₂.subset h
  exact
    { mapVar := mapV
      delVar₁ := del1
      subDelVar₁ := sdel1
      prunedVar₁ := pr1
      parentVar₁ := par1
      delVar₂ := del2
      subDelVar₂ := sdel2
      prunedVar₂ := pr2
      parentVar₂ := par2
      pmVar := pm
      map_mem := fun u v h ↦ by
        simp only [mapV, decide_eq_true_eq] at h
        refine ⟨M.hK₁.subset h.1, M.hK₂.subset ?_⟩
        rw [← h.2]
        simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact h.1)
      map_row_le_one := fun u _ ↦ by
        refine (Finset.card_le_card (t := {M.iso.toFun u}) fun v hv ↦ ?_).trans (by simp)
        simp only [Finset.mem_filter, mapV, decide_eq_true_eq] at hv
        exact Finset.mem_singleton.mpr hv.2.2.symm
      map_col_le_one := fun v hv ↦ by
        refine (Finset.card_le_card (t := {M.iso.invFun v}) fun u hu ↦ ?_).trans (by simp)
        simp only [Finset.mem_filter, mapV, decide_eq_true_eq] at hu
        rw [Finset.mem_singleton, ← hu.2.2]
        exact (M.iso.left_inv u (by rw [restrict_verts]; exact hu.2.1)).symm
      map_anc := fun u v x y huv hxy ↦ by
        simp only [mapV, decide_eq_true_eq] at huv hxy
        rw [← huv.2, ← hxy.2]
        have h1 := M.iso.map_isAncestor_iff (by rw [restrict_verts]; exact huv.1)
          (by rw [restrict_verts]; exact hxy.1)
        have hl : ∀ a b, a ∈ M.K₂ → b ∈ M.K₂ →
            ((T₂.restrict M.K₂ M.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
          fun a b ha hb ↦ by
            rw [T₂.restrict_toRootedTree]
            exact T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem ha hb
        have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u x ↔ T₁.IsAncestor u x := by
          rw [T₁.restrict_toRootedTree]
          exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem huv.1 hxy.1
        have hfu : M.iso.toFun u ∈ M.K₂ := by
          simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact huv.1)
        have hfx : M.iso.toFun x ∈ M.K₂ := by
          simpa [restrict_verts] using M.iso.map_mem x (by rw [restrict_verts]; exact hxy.1)
        exact ((hr'.symm.trans h1.symm).trans (hl _ _ hfu hfx))
      map_root := by
        simp only [mapV, decide_eq_true_eq]
        exact ⟨M.hK₁.root_mem, by simpa [restrict_root] using M.iso.map_root⟩
      del₁_iff := fun u _ ↦ by
        simp only [del1, mapV, decide_eq_true_eq, decide_eq_false_iff_not, not_and]
        constructor
        · intro hu v _ h; exact absurd h hu
        · intro hall hu
          have hv : M.iso.toFun u ∈ T₂.verts :=
            M.hK₂.subset (by
              simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact hu))
          exact hall (M.iso.toFun u) hv hu rfl
      del₂_iff := fun v _ ↦ by
        simp only [del2, mapV, decide_eq_true_eq, decide_eq_false_iff_not, not_and]
        constructor
        · intro hv u _ hu h
          have hfv : M.iso.toFun u ∈ M.K₂ := by
            simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact hu)
          exact hv (h ▸ hfv)
        · intro hall hv
          have hu : M.iso.invFun v ∈ M.K₁ := by
            simpa [restrict_verts] using M.iso.inv_mem v (by rw [restrict_verts]; exact hv)
          exact hall (M.iso.invFun v) (M.hK₁.subset hu) hu
            (M.iso.right_inv v (by rw [restrict_verts]; exact hv))
      valid₁ := hK1_eq.symm ▸ M.hK₁
      valid₂ := hK2_eq.symm ▸ M.hK₂
      subDel₁_iff := fun u _ ↦ by
        simp only [sdel1, del1, decide_eq_true_eq, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_inter, not_and]
      subDel₂_iff := fun v _ ↦ by
        simp only [sdel2, del2, decide_eq_true_eq, Finset.eq_empty_iff_forall_notMem,
          Finset.mem_inter, not_and]
      pruned₁_iff := fun u hu ↦ by
        simp only [pr1, del1, sdel1, decide_eq_true_eq, RootedTree.isPruned_iff, hu, true_and]
        refine and_congr_right fun _ ↦ ?_
        rw [RootedTree.activeBranchCount_eq_card]
        refine iff_of_eq (congrArg (· = 1) (congrArg Finset.card ?_))
        ext ch
        simp only [RootedTree.mem_activeChildren, Finset.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not, Finset.nonempty_iff_ne_empty]
      pruned₂_iff := fun v hv ↦ by
        simp only [pr2, del2, sdel2, decide_eq_true_eq, RootedTree.isPruned_iff, hv, true_and]
        refine and_congr_right fun _ ↦ ?_
        rw [RootedTree.activeBranchCount_eq_card]
        refine iff_of_eq (congrArg (· = 1) (congrArg Finset.card ?_))
        ext ch
        simp only [RootedTree.mem_activeChildren, Finset.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not, Finset.nonempty_iff_ne_empty]
      parent₁_iff := fun u hu v hv ↦ by
        simp only [par1, del1, pr1, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨hvK, hvr, rfl⟩
          have hsp := T₁.imaginaryParent_spec M.hK₁.root_mem hv hvr
          exact ⟨hvK, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
        · rintro ⟨hvK, huv, hu_npr, hmid⟩
          have hvr : v ≠ T₁.root := by
            rintro rfl; have h1 := huv.depth_lt; rw [T₁.depth_root] at h1; omega
          exact ⟨hvK, hvr, (T₁.imaginaryParent_eq_iff M.hK₁.root_mem hv hvr).mpr
            ⟨hu, huv, hu_npr, hmid⟩⟩
      parent₂_iff := fun u hu v hv ↦ by
        simp only [par2, del2, pr2, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        constructor
        · rintro ⟨hvK, hvr, rfl⟩
          have hsp := T₂.imaginaryParent_spec M.hK₂.root_mem hv hvr
          exact ⟨hvK, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
        · rintro ⟨hvK, huv, hu_npr, hmid⟩
          have hvr : v ≠ T₂.root := by
            rintro rfl; have h1 := huv.depth_lt; rw [T₂.depth_root] at h1; omega
          exact ⟨hvK, hvr, (T₂.imaginaryParent_eq_iff M.hK₂.root_mem hv hvr).mpr
            ⟨hu, huv, hu_npr, hmid⟩⟩
      pm_iff := fun _ _ _ _ _ _ _ _ ↦ by
        simp [pm, Bool.and_eq_true, and_assoc] }

/-- The ILP objective of `ofMapping M` equals `M.cost`. -/
theorem objective_ofMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : (DeformationILP.ofMapping M).objective = M.cost := by
  classical
  rw [M.cost_eq_paper_formula]
  unfold objective
  congr 1
  -- Only `(u₁, v₁, u₂, v₂)` with `v₁ ∈ M.K₁ \ {r₁}`, `u₁ = imaginaryParent`, `v₂ = π v₁`, `u₂ =
  -- imaginaryParent` survive.
  have hinner : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts,
      (∑ u₂ ∈ T₂.verts, ∑ v₂ ∈ T₂.verts,
        if (DeformationILP.ofMapping M).pmVar u₁ v₁ u₂ v₂ then
          |T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂| -
            T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂
        else 0) =
      if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
        |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
          T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
      else 0 := by
    intro u₁ hu₁ v₁ hv₁
    by_cases hcond : v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁
    · rcases hcond with ⟨hv₁_er, rfl⟩
      simp only [hv₁_er, true_and, ↓reduceIte]
      have hv₁K : v₁ ∈ M.K₁ := (Finset.mem_erase.mp hv₁_er).2
      have hv₁r : v₁ ≠ T₁.root := (Finset.mem_erase.mp hv₁_er).1
      have hv₂K : M.iso.toFun v₁ ∈ M.K₂ := by
        simpa [restrict_verts] using M.iso.map_mem v₁ (by rw [restrict_verts]; exact hv₁K)
      have hv₂V : M.iso.toFun v₁ ∈ T₂.verts := M.hK₂.subset hv₂K
      have hv₂r : M.iso.toFun v₁ ≠ T₂.root := by
        intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hv₁r (M.iso.injOn (by rw [restrict_verts]; exact hv₁K)
          (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
      have hu₂V : T₂.imaginaryParent M.K₂ (M.iso.toFun v₁) ∈ T₂.verts :=
        (T₂.imaginaryParent_spec M.hK₂.root_mem hv₂V hv₂r).1
      rw [Finset.sum_eq_single (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁))]
      · rw [Finset.sum_eq_single (M.iso.toFun v₁)]
        · have hpm : (DeformationILP.ofMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁
              (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁)) (M.iso.toFun v₁) = true := by
            simp [ofMapping, hv₁K, hv₁r, hv₂K, hv₂r]
          simp only [hpm, ↓reduceIte,
            T₁.ancPathWeight_imaginaryParent M.hK₁.root_mem hv₁ hv₁r,
            T₂.ancPathWeight_imaginaryParent M.hK₂.root_mem hv₂V hv₂r]
        · intro v₂ _ hv₂_ne
          have hpm : (DeformationILP.ofMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁
              (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁)) v₂ = false := by
            simp [ofMapping, hv₂_ne.symm]
          simp [hpm]
        · intro h; exact absurd hv₂V h
      · intro u₂ _ hu₂_ne
        refine Finset.sum_eq_zero fun v₂ _ ↦ ?_
        have hpm : (DeformationILP.ofMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁ u₂ v₂ =
            false := by
          by_cases hv₂_eq : M.iso.toFun v₁ = v₂
          · subst hv₂_eq; simp [ofMapping, hu₂_ne]
          · simp [ofMapping, hv₂_eq]
        simp [hpm]
      · intro h; exact absurd hu₂V h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun u₂ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
      have hpm : (DeformationILP.ofMapping M).pmVar u₁ v₁ u₂ v₂ = false := by
        simp only [ofMapping, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hv₁K : v₁ ∈ M.K₁
        · by_cases hv₁r : v₁ = T₁.root
          · left; right; intro h; exact h.2.1 hv₁r
          · left; right; intro h; exact hcond ⟨Finset.mem_erase.mpr ⟨hv₁r, hv₁K⟩, h.2.2⟩
        · left; left; intro h; exact hv₁K h.1
      simp [hpm]
  trans ∑ v₁ ∈ T₁.verts, ∑ u₁ ∈ T₁.verts,
    (if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
      |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
        T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
    else 0)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v₁ hv₁ ↦ Finset.sum_congr rfl fun u₁ hu₁ ↦ hinner u₁ hu₁ v₁ hv₁
  · have hstep : ∀ v₁ ∈ T₁.verts,
        (∑ u₁ ∈ T₁.verts,
          if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
            |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
              T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
          else 0) =
        if v₁ ∈ M.K₁.erase T₁.root then
          |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
            T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
        else 0 := by
      intro v₁ hv₁
      by_cases hv₁m : v₁ ∈ M.K₁.erase T₁.root
      · simp only [hv₁m, true_and, ↓reduceIte]
        have hu₁V : T₁.imaginaryParent M.K₁ v₁ ∈ T₁.verts :=
          (T₁.imaginaryParent_spec M.hK₁.root_mem hv₁ (Finset.mem_erase.mp hv₁m).1).1
        rw [Finset.sum_eq_single (T₁.imaginaryParent M.K₁ v₁)]
        · simp
        · intro u₁ _ hne; simp [hne]
        · intro h; exact absurd hu₁V h
      · simp [hv₁m]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
    have hfilt : T₁.verts.filter (fun v₁ ↦ v₁ ∈ M.K₁.erase T₁.root) = M.K₁.erase T₁.root := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_right_iff_imp]
      exact fun h ↦ M.hK₁.subset h.2
    rw [hfilt]

private theorem exists_mapVar_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) {u : V} (hu : u ∈ T₁.verts.filter fun u ↦ !S.delVar₁ u) :
    ∃ v ∈ T₂.verts.filter fun v ↦ !S.delVar₂ v, S.mapVar u v = true := by
  have hm := Finset.mem_filter.mp hu
  have hnd : S.delVar₁ u ≠ true := by simpa using hm.2
  have hnot : ¬ ∀ v ∈ T₂.verts, S.mapVar u v = false := mt (S.del₁_iff u hm.1).mpr hnd
  push Not at hnot
  obtain ⟨v, hvV, huv⟩ := hnot
  have huvt : S.mapVar u v = true := Bool.eq_true_of_not_eq_false huv
  have hv_nd : S.delVar₂ v = false := by
    by_contra h
    have hdt : S.delVar₂ v = true := Bool.eq_true_of_not_eq_false h
    have := (S.del₂_iff v hvV).mp hdt u hm.1
    rw [huvt] at this; exact Bool.noConfusion this
  exact ⟨v, Finset.mem_filter.mpr ⟨hvV, by simp [hv_nd]⟩, huvt⟩

private theorem exists_mapVar_left {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) {v : W} (hv : v ∈ T₂.verts.filter fun v ↦ !S.delVar₂ v) :
    ∃ u ∈ T₁.verts.filter fun u ↦ !S.delVar₁ u, S.mapVar u v = true := by
  have hm := Finset.mem_filter.mp hv
  have hnd : S.delVar₂ v ≠ true := by simpa using hm.2
  have hnot : ¬ ∀ u ∈ T₁.verts, S.mapVar u v = false := mt (S.del₂_iff v hm.1).mpr hnd
  push Not at hnot
  obtain ⟨u, huV, huv⟩ := hnot
  have huvt : S.mapVar u v = true := Bool.eq_true_of_not_eq_false huv
  have hu_nd : S.delVar₁ u = false := by
    by_contra h
    have hdt : S.delVar₁ u = true := Bool.eq_true_of_not_eq_false h
    have := (S.del₁_iff u huV).mp hdt v hm.1
    rw [huvt] at this; exact Bool.noConfusion this
  exact ⟨u, Finset.mem_filter.mpr ⟨huV, by simp [hu_nd]⟩, huvt⟩

/-- Extract the underlying `DeformationMapping` from any feasible `DeformationILP`. -/
noncomputable def toMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : DeformationMapping T₁ T₂ := by
  classical
  let K₁ := T₁.verts.filter fun u ↦ !S.delVar₁ u
  let K₂ := T₂.verts.filter fun v ↦ !S.delVar₂ v
  have huniq_r : ∀ u ∈ T₁.verts, ∀ v₁ v₂,
      S.mapVar u v₁ = true → S.mapVar u v₂ = true → v₁ = v₂ := by
    intro u hu v₁ v₂ h1 h2
    have hv1 : v₁ ∈ T₂.verts.filter (fun v ↦ S.mapVar u v) :=
      Finset.mem_filter.mpr ⟨(S.map_mem u v₁ h1).2, h1⟩
    have hv2 : v₂ ∈ T₂.verts.filter (fun v ↦ S.mapVar u v) :=
      Finset.mem_filter.mpr ⟨(S.map_mem u v₂ h2).2, h2⟩
    exact Finset.card_le_one.mp (S.map_row_le_one u hu) v₁ hv1 v₂ hv2
  have huniq_l : ∀ v ∈ T₂.verts, ∀ u₁ u₂,
      S.mapVar u₁ v = true → S.mapVar u₂ v = true → u₁ = u₂ := by
    intro v hv u₁ u₂ h1 h2
    have hu1 : u₁ ∈ T₁.verts.filter (fun u ↦ S.mapVar u v) :=
      Finset.mem_filter.mpr ⟨(S.map_mem u₁ v h1).1, h1⟩
    have hu2 : u₂ ∈ T₁.verts.filter (fun u ↦ S.mapVar u v) :=
      Finset.mem_filter.mpr ⟨(S.map_mem u₂ v h2).1, h2⟩
    exact Finset.card_le_one.mp (S.map_col_le_one v hv) u₁ hu1 u₂ hu2
  let f : V → W := fun u ↦ if h : u ∈ K₁ then (S.exists_mapVar_right h).choose else T₂.root
  let g : W → V := fun v ↦ if h : v ∈ K₂ then (S.exists_mapVar_left h).choose else T₁.root
  have hf_map : ∀ u ∈ K₁, S.mapVar u (f u) = true := fun u hu ↦ by
    simp only [f, hu, ↓reduceDIte]; exact (S.exists_mapVar_right hu).choose_spec.2
  have hf_mem : ∀ u ∈ K₁, f u ∈ K₂ := fun u hu ↦ by
    simp only [f, hu, ↓reduceDIte]; exact (S.exists_mapVar_right hu).choose_spec.1
  have hg_map : ∀ v ∈ K₂, S.mapVar (g v) v = true := fun v hv ↦ by
    simp only [g, hv, ↓reduceDIte]; exact (S.exists_mapVar_left hv).choose_spec.2
  have hg_mem : ∀ v ∈ K₂, g v ∈ K₁ := fun v hv ↦ by
    simp only [g, hv, ↓reduceDIte]; exact (S.exists_mapVar_left hv).choose_spec.1
  refine
    { K₁ := K₁
      K₂ := K₂
      hK₁ := S.valid₁
      hK₂ := S.valid₂
      iso := TreeIso.of_isAncestor_iff f g
        (fun u hu ↦ by rw [restrict_verts] at hu ⊢; exact hf_mem u hu)
        (fun v hv ↦ by rw [restrict_verts] at hv ⊢; exact hg_mem v hv)
        (fun u hu ↦ by
          rw [restrict_verts] at hu
          exact huniq_l (f u) (S.valid₂.subset (hf_mem u hu)) _ u
            (hg_map (f u) (hf_mem u hu)) (hf_map u hu))
        (fun v hv ↦ by
          rw [restrict_verts] at hv
          exact huniq_r (g v) (S.valid₁.subset (hg_mem v hv)) _ v
            (hf_map (g v) (hg_mem v hv)) (hg_map v hv))
        (by
          rw [restrict_root, restrict_root]
          exact huniq_r T₁.root T₁.root_mem _ T₂.root
            (hf_map T₁.root S.valid₁.root_mem) S.map_root)
        (fun u hu v hv ↦ by
          rw [restrict_verts] at hu hv
          rw [T₂.restrict_toRootedTree, T₁.restrict_toRootedTree,
            T₂.restrictRooted_isAncestor_iff S.valid₂.subset S.valid₂.root_mem
              (hf_mem u hu) (hf_mem v hv),
            T₁.restrictRooted_isAncestor_iff S.valid₁.subset S.valid₁.root_mem hu hv]
          exact (S.map_anc u (f u) v (f v) (hf_map u hu) (hf_map v hv)).symm) }

/-- Every feasible ILP solution has objective equal to the cost of its extracted mapping. -/
theorem objective_eq_toMapping_cost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : S.objective = S.toMapping.cost := by
  have hobj_eq : S.objective = (DeformationILP.ofMapping S.toMapping).objective := by
    unfold objective
    congr 1
    refine Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦
      Finset.sum_congr rfl fun u₂ hu₂ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    have hpm_eq : S.pmVar u₁ v₁ u₂ v₂ =
      (DeformationILP.ofMapping S.toMapping).pmVar u₁ v₁ u₂ v₂ := by
      have hK1 : S.toMapping.K₁ = T₁.verts.filter fun u ↦ !S.delVar₁ u := rfl
      have hK2 : S.toMapping.K₂ = T₂.verts.filter fun v ↦ !S.delVar₂ v := rfl
      have hmap_iff : ∀ u ∈ T₁.verts, ∀ v ∈ T₂.verts,
          S.mapVar u v = true ↔ u ∈ S.toMapping.K₁ ∧ S.toMapping.iso.toFun u = v := by
        intro u hu v hv
        constructor
        · intro huv
          have hdu : S.delVar₁ u = false := by
            by_contra h
            have h1 := (S.del₁_iff u hu).mp (Bool.eq_true_of_not_eq_false h) v hv
            rw [huv] at h1; exact Bool.noConfusion h1
          have huK : u ∈ S.toMapping.K₁ := Finset.mem_filter.mpr ⟨hu, by simp [hdu]⟩
          refine ⟨huK, ?_⟩
          have h1 : S.mapVar u (S.toMapping.iso.toFun u) = true := by
            have huK' : u ∈ T₁.verts.filter fun u ↦ !S.delVar₁ u := huK
            change S.mapVar u (if h : u ∈ T₁.verts.filter (fun u ↦ !S.delVar₁ u) then
              (S.exists_mapVar_right h).choose else T₂.root) = true
            simp only [huK', ↓reduceDIte]
            exact (S.exists_mapVar_right huK').choose_spec.2
          have hv1 : S.toMapping.iso.toFun u ∈ T₂.verts.filter (fun w ↦ S.mapVar u w) :=
            Finset.mem_filter.mpr ⟨(S.map_mem u _ h1).2, h1⟩
          have hv2 : v ∈ T₂.verts.filter (fun w ↦ S.mapVar u w) := Finset.mem_filter.mpr ⟨hv, huv⟩
          exact Finset.card_le_one.mp (S.map_row_le_one u hu) _ hv1 v hv2
        · rintro ⟨huK, rfl⟩
          have huK' : u ∈ T₁.verts.filter fun u ↦ !S.delVar₁ u := huK
          change S.mapVar u (if h : u ∈ T₁.verts.filter (fun u ↦ !S.delVar₁ u) then
            (S.exists_mapVar_right h).choose else T₂.root) = true
          simp only [huK', ↓reduceDIte]
          exact (S.exists_mapVar_right huK').choose_spec.2
      have hpr1_iff : ∀ u ∈ T₁.verts, S.prunedVar₁ u = true ↔ T₁.IsPruned S.toMapping.K₁ u := by
        intro u hu
        rw [S.pruned₁_iff u hu, RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
        have hdel : S.delVar₁ u = true ↔ u ∉ S.toMapping.K₁ := by
          rw [hK1, Finset.mem_filter]; simp [hu]
        have hfilt : (T₁.children u).filter (fun c ↦ !S.subDelVar₁ c) =
            T₁.activeChildren S.toMapping.K₁ u := by
          ext ch
          rw [Finset.mem_filter, RootedTree.mem_activeChildren]
          refine and_congr_right fun hch ↦ ?_
          have hchV := (RootedTree.mem_children.mp hch).1
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, S.subDel₁_iff ch hchV]
          simp only [Finset.Nonempty, Finset.mem_inter, hK1, Finset.mem_filter]
          constructor
          · intro h; push Not at h
            obtain ⟨x, hx, hnx⟩ := h
            exact ⟨x, hx, (RootedTree.isAncestor_iff.mp (T₁.mem_descendants.mp hx)).2.1,
              by simp [Bool.eq_false_iff.mpr hnx]⟩
          · rintro ⟨x, hx, _, hxK⟩ hall
            have := hall x hx; simp [this] at hxK
        rw [hdel, hfilt]; exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩
      have hpr2_iff : ∀ v ∈ T₂.verts, S.prunedVar₂ v = true ↔ T₂.IsPruned S.toMapping.K₂ v := by
        intro v hv
        rw [S.pruned₂_iff v hv, RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
        have hdel : S.delVar₂ v = true ↔ v ∉ S.toMapping.K₂ := by
          rw [hK2, Finset.mem_filter]; simp [hv]
        have hfilt : (T₂.children v).filter (fun c ↦ !S.subDelVar₂ c) =
            T₂.activeChildren S.toMapping.K₂ v := by
          ext ch
          rw [Finset.mem_filter, RootedTree.mem_activeChildren]
          refine and_congr_right fun hch ↦ ?_
          have hchV := (RootedTree.mem_children.mp hch).1
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, S.subDel₂_iff ch hchV]
          simp only [Finset.Nonempty, Finset.mem_inter, hK2, Finset.mem_filter]
          constructor
          · intro h; push Not at h
            obtain ⟨y, hy, hny⟩ := h
            exact ⟨y, hy, (RootedTree.isAncestor_iff.mp (T₂.mem_descendants.mp hy)).2.1,
              by simp [Bool.eq_false_iff.mpr hny]⟩
          · rintro ⟨y, hy, _, hyK⟩ hall
            have := hall y hy; simp [this] at hyK
        rw [hdel, hfilt]; exact ⟨fun h ↦ ⟨hv, h⟩, fun h ↦ h.2⟩
      have hpar1_iff : S.parentVar₁ u₁ v₁ = true ↔
          v₁ ∈ S.toMapping.K₁ ∧ v₁ ≠ T₁.root ∧ u₁ = T₁.imaginaryParent S.toMapping.K₁ v₁ := by
        rw [S.parent₁_iff u₁ hu₁ v₁ hv₁]
        have hdel : S.delVar₁ v₁ = false ↔ v₁ ∈ S.toMapping.K₁ := by
          rw [hK1, Finset.mem_filter]; simp [hv₁]
        constructor
        · rintro ⟨hd, huv, hnu, hmid⟩
          have hvK : v₁ ∈ S.toMapping.K₁ := hdel.mp hd
          have hvr : v₁ ≠ T₁.root := by
            rintro rfl; have h1 := huv.depth_lt; rw [T₁.depth_root] at h1; omega
          refine ⟨hvK, hvr, (T₁.imaginaryParent_eq_iff S.toMapping.hK₁.root_mem hv₁ hvr).mpr ?_⟩
          exact ⟨hu₁, huv,
            fun hp ↦ by rw [(hpr1_iff u₁ hu₁).mpr hp] at hnu; exact Bool.noConfusion hnu,
            fun w hwV huw hwv ↦ (hpr1_iff w hwV).mp (hmid w hwV huw hwv)⟩
        · rintro ⟨hvK, hvr, rfl⟩
          have hsp := T₁.imaginaryParent_spec S.toMapping.hK₁.root_mem hv₁ hvr
          refine ⟨hdel.mpr hvK, hsp.2.1, ?_,
            fun w hwV huw hwv ↦ (hpr1_iff w hwV).mpr (hsp.2.2.2 w hwV huw hwv)⟩
          exact Bool.eq_false_iff.mpr fun h ↦ hsp.2.2.1 ((hpr1_iff _ hsp.1).mp h)
      have hpar2_iff : S.parentVar₂ u₂ v₂ = true ↔
          v₂ ∈ S.toMapping.K₂ ∧ v₂ ≠ T₂.root ∧ u₂ = T₂.imaginaryParent S.toMapping.K₂ v₂ := by
        rw [S.parent₂_iff u₂ hu₂ v₂ hv₂]
        have hdel : S.delVar₂ v₂ = false ↔ v₂ ∈ S.toMapping.K₂ := by
          rw [hK2, Finset.mem_filter]; simp [hv₂]
        constructor
        · rintro ⟨hd, huv, hnu, hmid⟩
          have hvK : v₂ ∈ S.toMapping.K₂ := hdel.mp hd
          have hvr : v₂ ≠ T₂.root := by
            rintro rfl; have h1 := huv.depth_lt; rw [T₂.depth_root] at h1; omega
          refine ⟨hvK, hvr, (T₂.imaginaryParent_eq_iff S.toMapping.hK₂.root_mem hv₂ hvr).mpr ?_⟩
          exact ⟨hu₂, huv,
            fun hp ↦ by rw [(hpr2_iff u₂ hu₂).mpr hp] at hnu; exact Bool.noConfusion hnu,
            fun w hwV huw hwv ↦ (hpr2_iff w hwV).mp (hmid w hwV huw hwv)⟩
        · rintro ⟨hvK, hvr, rfl⟩
          have hsp := T₂.imaginaryParent_spec S.toMapping.hK₂.root_mem hv₂ hvr
          refine ⟨hdel.mpr hvK, hsp.2.1, ?_,
            fun w hwV huw hwv ↦ (hpr2_iff w hwV).mpr (hsp.2.2.2 w hwV huw hwv)⟩
          exact Bool.eq_false_iff.mpr fun h ↦ hsp.2.2.1 ((hpr2_iff _ hsp.1).mp h)
      apply Bool.eq_iff_iff.mpr
      rw [S.pm_iff u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂, hmap_iff v₁ hv₁ v₂ hv₂, hpar1_iff, hpar2_iff]
      simp [ofMapping, Bool.and_eq_true, and_assoc]
    rw [hpm_eq]
  rw [hobj_eq, objective_ofMapping]

end DeformationILP

/-- **Section 2 ILP Soundness and Completeness (general vertex types, `main.tex:566-586`)**: the
minimum ILP objective over trees on arbitrary vertex types equals `mapDist T₁ T₂`. -/
theorem mapDist_eq_sInf_ilpObjective (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    mapDist T₁ T₂ = sInf { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } := by
  obtain ⟨M₀, hM₀⟩ := exists_min_deformationMapping T₁ T₂
  have hne : { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c }.Nonempty :=
    ⟨M₀.cost, DeformationILP.ofMapping M₀, DeformationILP.objective_ofMapping M₀⟩
  have hbdd : BddBelow { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } :=
    ⟨mapDist T₁ T₂, fun c ⟨S, hc⟩ ↦ hc ▸ S.objective_eq_toMapping_cost ▸ mapDist_le S.toMapping⟩
  apply le_antisymm
  · exact le_csInf hne fun c ⟨S, hc⟩ ↦ hc ▸ S.objective_eq_toMapping_cost ▸ mapDist_le S.toMapping
  · rw [← hM₀]
    exact csInf_le hbdd ⟨DeformationILP.ofMapping M₀, DeformationILP.objective_ofMapping M₀⟩

/-- **Section 2 ILP Soundness and Completeness (`main.tex:566-586`)**: the optimal objective of the
binary ILP equals the unconstrained deformation-based edit distance `editDist T₁ T₂`. -/
theorem editDist_eq_sInf_ilpObjective (T₁ T₂ : EdgeMergeTree V) :
    editDist T₁ T₂ = sInf { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } := by
  rw [editDist_eq_mapDist, mapDist_eq_sInf_ilpObjective]

/-! ### Symmetry reductions (`main.tex:619-636`) -/

/-- **Leaf Symmetry Reduction (`main.tex:621-627`)**: every deformation mapping maps leaves of `T₁`
strictly to leaves of `T₂` (and non-leaves to non-leaves). -/
theorem leaf_symmetry_of_mapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {v : V} (hv : v ∈ M.K₁) :
    T₁.IsLeaf v ↔ T₂.IsLeaf (M.iso.toFun v) := by
  have hfvK : M.iso.toFun v ∈ M.K₂ := by
    simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv)
  have h1 : T₁.IsLeaf v ↔ (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf v := by
    constructor
    · intro hl
      refine ⟨by rw [restrictRooted_verts]; exact hv, by rw [restrictRooted_root]; exact hl.2.1, ?_⟩
      rw [RootedTree.deg_eq_card_children, Finset.card_eq_zero]
      ext x
      simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
        restrictRooted_parent, Finset.notMem_empty, iff_false]
      rintro ⟨hxK, hxr, hpx⟩
      have hvx := (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hxK) hxr).2.1
      rw [hpx] at hvx
      exact not_isStrictAncestor_of_isLeaf hl hvx
    · exact M.hK₁.leaf_preserving v hv
  have h2 : T₂.IsLeaf (M.iso.toFun v) ↔
      (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).IsLeaf (M.iso.toFun v) := by
    constructor
    · intro hl
      refine ⟨by rw [restrictRooted_verts]; exact hfvK,
        by rw [restrictRooted_root]; exact hl.2.1, ?_⟩
      rw [RootedTree.deg_eq_card_children, Finset.card_eq_zero]
      ext x
      simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
        restrictRooted_parent, Finset.notMem_empty, iff_false]
      rintro ⟨hxK, hxr, hpx⟩
      have hvx := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hxK) hxr).2.1
      rw [hpx] at hvx
      exact not_isStrictAncestor_of_isLeaf hl hvx
    · exact M.hK₂.leaf_preserving (M.iso.toFun v) hfvK
  have h3 := M.iso.map_isLeaf_iff (by rw [restrict_verts]; exact hv)
  have h3l : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsLeaf v ↔
      (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf v := by
    rw [T₁.restrict_toRootedTree]
  have h3r : ∀ w, (T₂.restrict M.K₂ M.hK₂).toRootedTree.IsLeaf w ↔
      (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).IsLeaf w :=
    fun w ↦ by rw [T₂.restrict_toRootedTree]
  exact h1.trans (h3l.symm.trans (h3.symm.trans ((h3r _).trans h2.symm)))

/-- **Leaf Extension Monotonicity (`main.tex:625-626`)**: replacing a non-leaf target `v₂` (whose
entire proper subtree is deleted) by any leaf descendant `z₂` increases the matched path length by
`ancPathWeight T₂ v₂ z₂ ≥ 0` and therefore never increases the mapping cost contribution
`|ℓ₁ - ℓ₂| - ℓ₁ - ℓ₂`. -/
theorem leaf_extension_cost_le (T₂ : EdgeMergeTree W) (ℓ₁ ℓ₂ : ℝ) (v₂ z₂ : W) :
    |ℓ₁ - (ℓ₂ + T₂.ancPathWeight v₂ z₂)| - ℓ₁ - (ℓ₂ + T₂.ancPathWeight v₂ z₂) ≤
      |ℓ₁ - ℓ₂| - ℓ₁ - ℓ₂ := by
  have hnn : 0 ≤ T₂.ancPathWeight v₂ z₂ := T₂.ancPathWeight_nonneg v₂ z₂
  have h1 : ∀ a b : ℝ, |a - b| - a - b = -(2 * min a b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [h1, h1]
  have hmin : min ℓ₁ ℓ₂ ≤ min ℓ₁ (ℓ₂ + T₂.ancPathWeight v₂ z₂) :=
    min_le_min_left ℓ₁ (by linarith)
  linarith

/-- **Root Symmetry Reduction (`main.tex:631-635`)**: every deformation mapping matches `T₁.root`
to `T₂.root`. -/
theorem root_symmetry_of_mapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : M.iso.toFun T₁.root = T₂.root := by
  simpa [restrict_root] using M.iso.map_root

/-! ### Four-part reencoding lower bound (`main.tex:603-614`) -/

/-- Off-path edges hanging off vertices strictly between `s` and `e` (`main.tex:605`): edges
strictly below some interior vertex `x` (`s < x < e`) outside the branch leading to `e`. -/
def RootedTree.offPathEdges (T : RootedTree V) (s e : V) : Finset V :=
  T.verts.filter fun w ↦
    ∃ x ∈ T.verts, T.IsStrictAncestor s x ∧ T.IsStrictAncestor x e ∧
      T.IsStrictAncestor x w ∧ ∀ c ∈ T.children x, T.IsAncestor c e → ¬ T.IsAncestor c w

/-- Total persistence of a subset of edges `E ⊆ T.verts \ {T.root}`. -/
def EdgeMergeTree.edgeSetWeight (T : EdgeMergeTree V) (E : Finset V) : ℝ :=
  ∑ w ∈ E, T.weight w

/-- **Four-Part Reencoding Lower Bound (`main.tex:603-614`)**: if a deformation mapping `M` matches
the ancestor-descendant path `(s₁ ... e₁)` to `(s₂ ... e₂)` (with `s₁ ∈ M.K₁`, `s₂ = π(s₁)`,
`e₁ ∈ M.K₁ \ {r₁}`, `e₂ = π(e₁)`, `s₁ = imaginaryParent M.K₁ e₁`, `s₂ = imaginaryParent M.K₂ e₂`),
then `M.cost` is at least the sum of:
1. the path relabel cost `|ℓ(s₁...e₁) - ℓ(s₂...e₂)|`,
2. the off-path subtree deletion costs `w(offPath₁) + w(offPath₂)`,
3. the persistence difference of the subtrees strictly below `e₁` and `e₂`, and
4. the persistence difference of the outer trees outside `desc(s₁) \ {s₁}` and `desc(s₂) \ {s₂}`. -/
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
  have he₁K : e₁ ∈ M.K₁ := (Finset.mem_erase.mp he₁).2
  have he₁r : e₁ ≠ T₁.root := (Finset.mem_erase.mp he₁).1
  have he₂K : e₂ ∈ M.K₂ := by
    rw [← he₂_eq]
    simpa [restrict_verts] using M.iso.map_mem e₁ (by rw [restrict_verts]; exact he₁K)
  have hs₂K : s₂ ∈ M.K₂ := by
    rw [← hs₂_eq]
    simpa [restrict_verts] using M.iso.map_mem s₁ (by rw [restrict_verts]; exact hs₁K)
  have he₂r : e₂ ≠ T₂.root := by
    intro hr
    have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
    rw [← he₂_eq, ← hmr] at hr
    exact he₁r (M.iso.injOn (by rw [restrict_verts]; exact he₁K)
      (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
  have hsp₁ := T₁.imaginaryParent_spec M.hK₁.root_mem (M.hK₁.subset he₁K) he₁r
  have hsp₂ := T₂.imaginaryParent_spec M.hK₂.root_mem (M.hK₂.subset he₂K) he₂r
  rw [← him₁] at hsp₁
  rw [← him₂] at hsp₂
  -- Helper: ancestor equivalence along `M.iso`.
  have hanc_iso : ∀ u ∈ M.K₁, ∀ v ∈ M.K₁,
      T₂.IsAncestor (M.iso.toFun u) (M.iso.toFun v) ↔ T₁.IsAncestor u v := by
    intro u hu v hv
    have h1 := M.iso.map_isAncestor_iff (by rw [restrict_verts]; exact hu)
      (by rw [restrict_verts]; exact hv)
    have hl : ∀ a b, a ∈ M.K₂ → b ∈ M.K₂ →
        ((T₂.restrict M.K₂ M.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
      fun a b ha hb ↦ by
        rw [T₂.restrict_toRootedTree]
        exact T₂.restrictRooted_isAncestor_iff M.hK₂.subset M.hK₂.root_mem ha hb
    have hr' : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsAncestor u v ↔ T₁.IsAncestor u v := by
      rw [T₁.restrict_toRootedTree]
      exact T₁.restrictRooted_isAncestor_iff M.hK₁.subset M.hK₁.root_mem hu hv
    have hfu : M.iso.toFun u ∈ M.K₂ := by
      simpa [restrict_verts] using M.iso.map_mem u (by rw [restrict_verts]; exact hu)
    have hfv : M.iso.toFun v ∈ M.K₂ := by
      simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv)
    exact (hl _ _ hfu hfv).symm.trans (h1.trans hr')
  -- 1. Path weight equality.
  have hpath1 : T₁.ancPathWeight s₁ e₁ = T₁.inducedWeight M.K₁ e₁ := by
    rw [him₁]; exact T₁.ancPathWeight_imaginaryParent M.hK₁.root_mem (M.hK₁.subset he₁K) he₁r
  have hpath2 : T₂.ancPathWeight s₂ e₂ = T₂.inducedWeight M.K₂ e₂ := by
    rw [him₂]; exact T₂.ancPathWeight_imaginaryParent M.hK₂.root_mem (M.hK₂.subset he₂K) he₂r
  -- Define the 3 disjoint subsets of `M.K₁.erase T₁.root`: `{e₁}`, `K₁_below`, `K₁_out`.
  let K₁_below := (M.K₁.erase T₁.root).filter fun v ↦ T₁.IsStrictAncestor e₁ v
  let K₁_out := (M.K₁.erase T₁.root).filter fun v ↦ ¬ T₁.IsStrictAncestor s₁ v
  -- Define the 4 pairwise disjoint edge sets in `T₁` and `T₂`.
  let E₁_off := T₁.offPathEdges s₁ e₁
  let E₁_below := (T₁.descendants e₁).erase e₁
  let E₁_out := (T₁.verts.erase T₁.root) \ ((T₁.descendants s₁).erase s₁)
  let E₂_off := T₂.offPathEdges s₂ e₂
  let E₂_below := (T₂.descendants e₂).erase e₂
  let E₂_out := (T₂.verts.erase T₂.root) \ ((T₂.descendants s₂).erase s₂)
  -- Helper: canonical paths of `K₁_below` stay in `E₁_below`, and `K₁_out` stay in `E₁_out`.
  have hsub_below₁ : ∀ v ∈ K₁_below, T₁.canonicalPathSet M.K₁ v ⊆ E₁_below := by
    intro v hv w hw
    have hvm := Finset.mem_filter.mp hv
    have hwm := RootedTree.mem_canonicalPathSet.mp hw
    refine Finset.mem_erase.mpr ⟨?_, RootedTree.mem_descendants.mpr ?_⟩
    · intro hwe
      rw [hwe] at hwm
      exact (hwm.2.2.2 e₁ (M.hK₁.subset he₁K) (T₁.isAncestor_refl (M.hK₁.subset he₁K)) hvm.2).2.1
        he₁K
    · rcases T₁.isAncestor_total_of_isAncestor hvm.2.1 hwm.2.2.1 with h | h
      · exact h
      · exact absurd (hwm.2.2.2 e₁ (M.hK₁.subset he₁K) h hvm.2).2.1 (by exact fun h' ↦ h' he₁K)
  have hsub_out₁ : ∀ v ∈ K₁_out, T₁.canonicalPathSet M.K₁ v ⊆ E₁_out := by
    intro v hv w hw
    have hvm := Finset.mem_filter.mp hv
    have hwm := RootedTree.mem_canonicalPathSet.mp hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwm.2.1, hwm.1⟩, fun hmem ↦ ?_⟩
    have hm := Finset.mem_erase.mp hmem
    have hs₁w : T₁.IsStrictAncestor s₁ w := ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩
    exact hvm.2 ⟨hs₁w.1.trans hwm.2.2.1, fun h ↦ by
      have h1 := hs₁w.depth_lt; have h2 := hwm.2.2.1.depth_le; rw [h] at h1; omega⟩
  have hsub_below₂ : ∀ v ∈ K₁_below, T₂.canonicalPathSet M.K₂ (M.iso.toFun v) ⊆ E₂_below := by
    intro v hv w hw
    have hvm := Finset.mem_filter.mp hv
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvm.1).2
    have he₂v : T₂.IsStrictAncestor e₂ (M.iso.toFun v) :=
      ⟨by rw [← he₂_eq]; exact (hanc_iso e₁ he₁K v hvK).mpr hvm.2.1, fun h ↦ hvm.2.2
        (M.iso.injOn (by rw [restrict_verts]; exact he₁K) (by rw [restrict_verts]; exact hvK)
          (he₂_eq.trans h))⟩
    have hwm := RootedTree.mem_canonicalPathSet.mp hw
    refine Finset.mem_erase.mpr ⟨?_, RootedTree.mem_descendants.mpr ?_⟩
    · intro hwe
      rw [hwe] at hwm
      exact (hwm.2.2.2 e₂ (M.hK₂.subset he₂K) (T₂.isAncestor_refl (M.hK₂.subset he₂K)) he₂v).2.1
        he₂K
    · rcases T₂.isAncestor_total_of_isAncestor he₂v.1 hwm.2.2.1 with h | h
      · exact h
      · exact absurd (hwm.2.2.2 e₂ (M.hK₂.subset he₂K) h he₂v).2.1 (by exact fun h' ↦ h' he₂K)
  have hsub_out₂ : ∀ v ∈ K₁_out, T₂.canonicalPathSet M.K₂ (M.iso.toFun v) ⊆ E₂_out := by
    intro v hv w hw
    have hvm := Finset.mem_filter.mp hv
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hvm.1).2
    have hns₂v : ¬ T₂.IsStrictAncestor s₂ (M.iso.toFun v) := by
      rintro ⟨hanc, hne⟩
      rw [← hs₂_eq] at hanc hne
      exact hvm.2 ⟨(hanc_iso s₁ hs₁K v hvK).mp hanc, fun h ↦ hne (congrArg M.iso.toFun h)⟩
    have hwm := RootedTree.mem_canonicalPathSet.mp hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwm.2.1, hwm.1⟩, fun hmem ↦ ?_⟩
    have hm := Finset.mem_erase.mp hmem
    have hs₂w : T₂.IsStrictAncestor s₂ w := ⟨RootedTree.mem_descendants.mp hm.2, hm.1.symm⟩
    exact hns₂v ⟨hs₂w.1.trans hwm.2.2.1, fun h ↦ by
      have h1 := hs₂w.depth_lt; have h2 := hwm.2.2.1.depth_le; rw [h] at h1; omega⟩
  -- Helper: off-path edges are uncovered in `T₁` and `T₂`.
  have hoff_uncov₁ : Disjoint E₁_off (T₁.coveredEdges M.K₁) := by
    rw [Finset.disjoint_left]
    intro w hw hcov
    obtain ⟨hwV, x, hxV, hsx, hxe, hxw, hnot_ch⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
    have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp hv).2
    have hxpr : T₁.IsPruned M.K₁ x := hsp₁.2.2.2 x hxV hsx hxe
    obtain ⟨ce, hce_ch, hce_anc, _⟩ := T₁.exists_unique_child_isAncestor hxe
    obtain ⟨cw, hcw_ch, hcw_anc, _⟩ := T₁.exists_unique_child_isAncestor hxw
    have hne_c : cw ≠ ce := fun h ↦ hnot_ch ce hce_ch hce_anc (h ▸ hcw_anc)
    have hce_act : ce ∈ T₁.activeChildren M.K₁ x :=
      RootedTree.mem_activeChildren.mpr ⟨hce_ch, e₁, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hce_anc, he₁K⟩⟩
    have hcw_act : cw ∈ T₁.activeChildren M.K₁ x :=
      RootedTree.mem_activeChildren.mpr ⟨hcw_ch, v, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr
          (hcw_anc.trans (RootedTree.mem_canonicalPathSet.mp hwv).2.2.1), hvK⟩⟩
    have hcard1 : (T₁.activeChildren M.K₁ x).card = 1 := by
      rw [← RootedTree.activeBranchCount_eq_card]; exact hxpr.2.2
    exact hne_c (Finset.card_le_one.mp (le_of_eq hcard1) cw hcw_act ce hce_act)
  have hoff_uncov₂ : Disjoint E₂_off (T₂.coveredEdges M.K₂) := by
    rw [Finset.disjoint_left]
    intro w hw hcov
    obtain ⟨hwV, x, hxV, hsx, hxe, hxw, hnot_ch⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hcov
    have hvK : v ∈ M.K₂ := (Finset.mem_erase.mp hv).2
    have hxpr : T₂.IsPruned M.K₂ x := hsp₂.2.2.2 x hxV hsx hxe
    obtain ⟨ce, hce_ch, hce_anc, _⟩ := T₂.exists_unique_child_isAncestor hxe
    obtain ⟨cw, hcw_ch, hcw_anc, _⟩ := T₂.exists_unique_child_isAncestor hxw
    have hne_c : cw ≠ ce := fun h ↦ hnot_ch ce hce_ch hce_anc (h ▸ hcw_anc)
    have hce_act : ce ∈ T₂.activeChildren M.K₂ x :=
      RootedTree.mem_activeChildren.mpr ⟨hce_ch, e₂, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr hce_anc, he₂K⟩⟩
    have hcw_act : cw ∈ T₂.activeChildren M.K₂ x :=
      RootedTree.mem_activeChildren.mpr ⟨hcw_ch, v, Finset.mem_inter.mpr
        ⟨RootedTree.mem_descendants.mpr
          (hcw_anc.trans (RootedTree.mem_canonicalPathSet.mp hwv).2.2.1), hvK⟩⟩
    have hcard1 : (T₂.activeChildren M.K₂ x).card = 1 := by
      rw [← RootedTree.activeBranchCount_eq_card]; exact hxpr.2.2
    exact hne_c (Finset.card_le_one.mp (le_of_eq hcard1) cw hcw_act ce hce_act)
  -- Helper: `E₁_off`, `E₁_below`, `E₁_out` are pairwise disjoint subsets of `T₁.verts.erase
  -- T₁.root`.
  have hE1_off_sub : E₁_off ⊆ T₁.verts.erase T₁.root := fun w hw ↦ by
    obtain ⟨hwV, x, _, hsx, _, hxw, _⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hwV⟩
    rintro rfl; have h1 := hxw.depth_lt; rw [T₁.depth_root] at h1; omega
  have hE1_below_sub : E₁_below ⊆ T₁.verts.erase T₁.root := fun w hw ↦ by
    have hm := Finset.mem_erase.mp hw
    have hanc := RootedTree.mem_descendants.mp hm.2
    refine Finset.mem_erase.mpr ⟨?_, (RootedTree.isAncestor_iff.mp hanc).2.1⟩
    rintro rfl
    have h1 := RootedTree.IsStrictAncestor.depth_lt ⟨hanc, hm.1.symm⟩
    rw [T₁.depth_root] at h1; omega
  have hE1_out_sub : E₁_out ⊆ T₁.verts.erase T₁.root := Finset.sdiff_subset
  have hE2_off_sub : E₂_off ⊆ T₂.verts.erase T₂.root := fun w hw ↦ by
    obtain ⟨hwV, x, _, hsx, _, hxw, _⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hwV⟩
    rintro rfl; have h1 := hxw.depth_lt; rw [T₂.depth_root] at h1; omega
  have hE2_below_sub : E₂_below ⊆ T₂.verts.erase T₂.root := fun w hw ↦ by
    have hm := Finset.mem_erase.mp hw
    have hanc := RootedTree.mem_descendants.mp hm.2
    refine Finset.mem_erase.mpr ⟨?_, (RootedTree.isAncestor_iff.mp hanc).2.1⟩
    rintro rfl
    have h1 := RootedTree.IsStrictAncestor.depth_lt ⟨hanc, hm.1.symm⟩
    rw [T₂.depth_root] at h1; omega
  have hE2_out_sub : E₂_out ⊆ T₂.verts.erase T₂.root := Finset.sdiff_subset
  -- Disjointness of `(E₁_off, E₁_below, E₁_out)` and of `(E₂_off, E₂_below, E₂_out)`.
  have hdisj1_ob : Disjoint E₁_off E₁_below := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨_, x, _, _, hxe, hxw, hnot⟩ := Finset.mem_filter.mp h1
    have hwe : T₁.IsAncestor e₁ w := RootedTree.mem_descendants.mp (Finset.mem_erase.mp h2).2
    obtain ⟨ce, hce_ch, hce_anc, _⟩ := T₁.exists_unique_child_isAncestor hxe
    exact hnot ce hce_ch hce_anc (hce_anc.trans hwe)
  have hdisj1_oo : Disjoint E₁_off E₁_out := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨_, x, _, hsx, _, hxw, _⟩ := Finset.mem_filter.mp h1
    have hsw : T₁.IsStrictAncestor s₁ w :=
      ⟨hsx.1.trans hxw.1, fun h ↦ by
        have h1 := hsx.depth_lt; have h2 := hxw.depth_lt; rw [h] at h1; omega⟩
    exact (Finset.mem_sdiff.mp h2).2
      (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)
  have hdisj1_bo : Disjoint E₁_below E₁_out := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have h1m := Finset.mem_erase.mp h1
    have hsw : T₁.IsStrictAncestor s₁ w :=
      ⟨hsp₁.2.1.1.trans (RootedTree.mem_descendants.mp h1m.2), fun h ↦ by
        have ha := hsp₁.2.1.depth_lt
        have hb := (RootedTree.mem_descendants.mp h1m.2).depth_le
        rw [h] at ha; omega⟩
    exact (Finset.mem_sdiff.mp h2).2
      (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)
  have hdisj2_ob : Disjoint E₂_off E₂_below := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨_, x, _, _, hxe, hxw, hnot⟩ := Finset.mem_filter.mp h1
    have hwe : T₂.IsAncestor e₂ w := RootedTree.mem_descendants.mp (Finset.mem_erase.mp h2).2
    obtain ⟨ce, hce_ch, hce_anc, _⟩ := T₂.exists_unique_child_isAncestor hxe
    exact hnot ce hce_ch hce_anc (hce_anc.trans hwe)
  have hdisj2_oo : Disjoint E₂_off E₂_out := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨_, x, _, hsx, _, hxw, _⟩ := Finset.mem_filter.mp h1
    have hsw : T₂.IsStrictAncestor s₂ w :=
      ⟨hsx.1.trans hxw.1, fun h ↦ by
        have h1 := hsx.depth_lt; have h2 := hxw.depth_lt; rw [h] at h1; omega⟩
    exact (Finset.mem_sdiff.mp h2).2
      (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)
  have hdisj2_bo : Disjoint E₂_below E₂_out := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have h1m := Finset.mem_erase.mp h1
    have hsw : T₂.IsStrictAncestor s₂ w :=
      ⟨hsp₂.2.1.1.trans (RootedTree.mem_descendants.mp h1m.2), fun h ↦ by
        have ha := hsp₂.2.1.depth_lt
        have hb := (RootedTree.mem_descendants.mp h1m.2).depth_le
        rw [h] at ha; omega⟩
    exact (Finset.mem_sdiff.mp h2).2
      (Finset.mem_erase.mpr ⟨hsw.2.symm, RootedTree.mem_descendants.mpr hsw.1⟩)
  -- Region-level triangle-inequality helper: for any region `(E₁, E₂)` and subset `S ⊆ K₁ \ {r₁}`
  -- whose canonical paths stay inside `E₁` and `E₂`, `|w(E₁) - w(E₂)|` is bounded by the uncovered
  -- edges in `E₁` and `E₂` plus the relabel costs on `S`.
  have hregion : ∀ (E₁ : Finset V) (E₂ : Finset W) (S : Finset V),
      S ⊆ M.K₁.erase T₁.root →
      E₁ ⊆ T₁.verts.erase T₁.root → E₂ ⊆ T₂.verts.erase T₂.root →
      (∀ v ∈ S, T₁.canonicalPathSet M.K₁ v ⊆ E₁) →
      (∀ v ∈ S, T₂.canonicalPathSet M.K₂ (M.iso.toFun v) ⊆ E₂) →
      |T₁.edgeSetWeight E₁ - T₂.edgeSetWeight E₂| ≤
        T₁.edgeSetWeight (E₁ \ T₁.coveredEdges M.K₁) +
        T₂.edgeSetWeight (E₂ \ T₂.coveredEdges M.K₂) +
        ∑ v ∈ S, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| +
        T₁.edgeSetWeight ((E₁ ∩ T₁.coveredEdges M.K₁) \ S.biUnion (T₁.canonicalPathSet M.K₁)) +
        T₂.edgeSetWeight ((E₂ ∩ T₂.coveredEdges M.K₂) \
          S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v))) := by
    intro E₁ E₂ S hSK hE1 hE2 hS1 hS2
    have hwt_nn1 : ∀ w ∈ T₁.verts.erase T₁.root, 0 ≤ T₁.weight w := fun w hw ↦
      le_of_lt (T₁.weight_pos w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
    have hwt_nn2 : ∀ w ∈ T₂.verts.erase T₂.root, 0 ≤ T₂.weight w := fun w hw ↦
      le_of_lt (T₂.weight_pos w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
    have hS1_sub : S.biUnion (T₁.canonicalPathSet M.K₁) ⊆ E₁ ∩ T₁.coveredEdges M.K₁ := by
      intro w hw
      obtain ⟨v, hvS, hwv⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_inter.mpr ⟨hS1 v hvS hwv, RootedTree.mem_coveredEdges.mpr ⟨v, hSK hvS, hwv⟩⟩
    have hS2_sub : S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v)) ⊆
        E₂ ∩ T₂.coveredEdges M.K₂ := by
      intro w hw
      obtain ⟨v, hvS, hwv⟩ := Finset.mem_biUnion.mp hw
      have hvK : v ∈ M.K₁ := (Finset.mem_erase.mp (hSK hvS)).2
      have hfv_er : M.iso.toFun v ∈ M.K₂.erase T₂.root := by
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hr
          have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
          rw [← hmr] at hr
          exact (Finset.mem_erase.mp (hSK hvS)).1 (M.iso.injOn (by rw [restrict_verts]; exact hvK)
            (by rw [restrict_verts]; exact M.hK₁.root_mem) hr)
        · simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hvK)
      exact Finset.mem_inter.mpr
        ⟨hS2 v hvS hwv, RootedTree.mem_coveredEdges.mpr ⟨_, hfv_er, hwv⟩⟩
    have hsum1 : T₁.edgeSetWeight E₁ =
        T₁.edgeSetWeight (E₁ \ T₁.coveredEdges M.K₁) +
        T₁.edgeSetWeight ((E₁ ∩ T₁.coveredEdges M.K₁) \ S.biUnion (T₁.canonicalPathSet M.K₁)) +
        ∑ v ∈ S, T₁.inducedWeight M.K₁ v := by
      unfold edgeSetWeight
      have hbi : ∑ v ∈ S, T₁.inducedWeight M.K₁ v =
          ∑ w ∈ S.biUnion (T₁.canonicalPathSet M.K₁), T₁.weight w := by
        rw [Finset.sum_biUnion]
        · exact Finset.sum_congr rfl fun v _ ↦ T₁.inducedWeight_eq_sum M.K₁ v
        · intro a ha b hb hab
          exact T₁.canonicalPathSet_disjoint (Finset.mem_erase.mp (hSK ha)).2
            (Finset.mem_erase.mp (hSK hb)).2 hab
      rw [hbi, add_assoc, Finset.sum_sdiff hS1_sub,
        ← Finset.sdiff_inter_self_left E₁ (T₁.coveredEdges M.K₁),
        Finset.sum_sdiff Finset.inter_subset_left]
    have hsum2 : T₂.edgeSetWeight E₂ =
        T₂.edgeSetWeight (E₂ \ T₂.coveredEdges M.K₂) +
        T₂.edgeSetWeight ((E₂ ∩ T₂.coveredEdges M.K₂) \
          S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v))) +
        ∑ v ∈ S, T₂.inducedWeight M.K₂ (M.iso.toFun v) := by
      unfold edgeSetWeight
      have hbi : ∑ v ∈ S, T₂.inducedWeight M.K₂ (M.iso.toFun v) =
          ∑ w ∈ S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v)), T₂.weight w := by
        rw [Finset.sum_biUnion]
        · exact Finset.sum_congr rfl fun v _ ↦ T₂.inducedWeight_eq_sum M.K₂ _
        · intro a ha b hb hab
          have haK := (Finset.mem_erase.mp (hSK ha)).2
          have hbK := (Finset.mem_erase.mp (hSK hb)).2
          have hfaK : M.iso.toFun a ∈ M.K₂ := by
            simpa [restrict_verts] using M.iso.map_mem a (by rw [restrict_verts]; exact haK)
          have hfbK : M.iso.toFun b ∈ M.K₂ := by
            simpa [restrict_verts] using M.iso.map_mem b (by rw [restrict_verts]; exact hbK)
          have hne : M.iso.toFun a ≠ M.iso.toFun b := fun h ↦
            hab (M.iso.injOn (by rw [restrict_verts]; exact haK)
              (by rw [restrict_verts]; exact hbK) h)
          exact T₂.canonicalPathSet_disjoint hfaK hfbK hne
      rw [hbi, add_assoc, Finset.sum_sdiff hS2_sub,
        ← Finset.sdiff_inter_self_left E₂ (T₂.coveredEdges M.K₂),
        Finset.sum_sdiff Finset.inter_subset_left]
    -- Every extra uncovered/unmatched edge set has nonnegative weight, so use `abs_sub_le` +
    -- `Finset.abs_sum_le_sum_abs`.
    have hnn_a1 : 0 ≤ T₁.edgeSetWeight (E₁ \ T₁.coveredEdges M.K₁) :=
      Finset.sum_nonneg fun w hw ↦ hwt_nn1 w (hE1 (Finset.mem_sdiff.mp hw).1)
    have hnn_a2 : 0 ≤ T₂.edgeSetWeight (E₂ \ T₂.coveredEdges M.K₂) :=
      Finset.sum_nonneg fun w hw ↦ hwt_nn2 w (hE2 (Finset.mem_sdiff.mp hw).1)
    have hnn_b1 : 0 ≤ T₁.edgeSetWeight ((E₁ ∩ T₁.coveredEdges M.K₁) \
        S.biUnion (T₁.canonicalPathSet M.K₁)) :=
      Finset.sum_nonneg fun w hw ↦
        hwt_nn1 w (hE1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).1)
    have hnn_b2 : 0 ≤ T₂.edgeSetWeight ((E₂ ∩ T₂.coveredEdges M.K₂) \
        S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v))) :=
      Finset.sum_nonneg fun w hw ↦
        hwt_nn2 w (hE2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).1)
    have habs_s : |∑ v ∈ S, T₁.inducedWeight M.K₁ v -
        ∑ v ∈ S, T₂.inducedWeight M.K₂ (M.iso.toFun v)| ≤
        ∑ v ∈ S, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    rw [hsum1, hsum2]
    set a1 := T₁.edgeSetWeight (E₁ \ T₁.coveredEdges M.K₁)
    set a2 := T₂.edgeSetWeight (E₂ \ T₂.coveredEdges M.K₂)
    set b1 := T₁.edgeSetWeight ((E₁ ∩ T₁.coveredEdges M.K₁) \ S.biUnion (T₁.canonicalPathSet M.K₁))
    set b2 := T₂.edgeSetWeight ((E₂ ∩ T₂.coveredEdges M.K₂) \
      S.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v)))
    set s1 := ∑ v ∈ S, T₁.inducedWeight M.K₁ v
    set s2 := ∑ v ∈ S, T₂.inducedWeight M.K₂ (M.iso.toFun v)
    have htri : |(a1 + b1 + s1) - (a2 + b2 + s2)| ≤ |s1 - s2| + (a1 + a2 + b1 + b2) := by
      rw [abs_le]
      have hle := abs_le.mp (le_refl |s1 - s2|)
      constructor <;> linarith
    linarith
  -- Actually, in `E₁_below` and `E₁_out`, EVERY covered edge belongs to `K₁_below` or `K₁_out`!
  have hcov_below₁ : E₁_below ∩ T₁.coveredEdges M.K₁ ⊆ K₁_below.biUnion (T₁.canonicalPathSet M.K₁)
    := by
    intro w hw
    have hm := Finset.mem_inter.mp hw
    obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hm.2
    have hwm := RootedTree.mem_canonicalPathSet.mp hwv
    have he₁w : T₁.IsStrictAncestor e₁ w :=
      ⟨RootedTree.mem_descendants.mp (Finset.mem_erase.mp hm.1).2,
        (Finset.mem_erase.mp hm.1).1.symm⟩
    have he₁v : T₁.IsStrictAncestor e₁ v :=
      ⟨he₁w.1.trans hwm.2.2.1, fun h ↦ by
        have h1 := he₁w.depth_lt; have h2 := hwm.2.2.1.depth_le; rw [h] at h1; omega⟩
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, he₁v⟩, hwv⟩
  have hcov_out₁ : E₁_out ∩ T₁.coveredEdges M.K₁ ⊆ K₁_out.biUnion (T₁.canonicalPathSet M.K₁) := by
    intro w hw
    have hm := Finset.mem_inter.mp hw
    obtain ⟨v, hv, hwv⟩ := RootedTree.mem_coveredEdges.mp hm.2
    have hwm := RootedTree.mem_canonicalPathSet.mp hwv
    have hns₁v : ¬ T₁.IsStrictAncestor s₁ v := by
      intro hs₁v
      rcases T₁.isAncestor_total_of_isAncestor hs₁v.1 hwm.2.2.1 with h | h
      · by_cases hsw : s₁ = w
        · subst hsw
          exact (hwm.2.2.2 s₁ (M.hK₁.subset hs₁K) (T₁.isAncestor_refl (M.hK₁.subset hs₁K)) hs₁v).2.1
            hs₁K
        · exact (Finset.mem_sdiff.mp hm.1).2
            (Finset.mem_erase.mpr ⟨Ne.symm hsw, RootedTree.mem_descendants.mpr h⟩)
      · exact (hwm.2.2.2 s₁ (M.hK₁.subset hs₁K) h hs₁v).2.1 hs₁K
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hns₁v⟩, hwv⟩
  have hcov_below₂ : E₂_below ∩ T₂.coveredEdges M.K₂ ⊆
      K₁_below.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v)) := by
    intro w hw
    have hm := Finset.mem_inter.mp hw
    obtain ⟨v₂, hv₂, hwv⟩ := RootedTree.mem_coveredEdges.mp hm.2
    have hv₂K : v₂ ∈ M.K₂ := (Finset.mem_erase.mp hv₂).2
    have hwm := RootedTree.mem_canonicalPathSet.mp hwv
    have he₂w : T₂.IsStrictAncestor e₂ w :=
      ⟨RootedTree.mem_descendants.mp (Finset.mem_erase.mp hm.1).2,
        (Finset.mem_erase.mp hm.1).1.symm⟩
    have he₂v₂ : T₂.IsStrictAncestor e₂ v₂ :=
      ⟨he₂w.1.trans hwm.2.2.1, fun h ↦ by
        have h1 := he₂w.depth_lt; have h2 := hwm.2.2.1.depth_le; rw [h] at h1; omega⟩
    let v₁ := M.iso.invFun v₂
    have hv₁K : v₁ ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem v₂ (by rw [restrict_verts]; exact hv₂K)
    have hfv₁ : M.iso.toFun v₁ = v₂ := M.iso.right_inv v₂ (by rw [restrict_verts]; exact hv₂K)
    have hv₁_er : v₁ ∈ M.K₁.erase T₁.root := by
      refine Finset.mem_erase.mpr ⟨?_, hv₁K⟩
      intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hr, hmr] at hfv₁
      exact (Finset.mem_erase.mp hv₂).1 hfv₁.symm
    have he₁v₁ : T₁.IsStrictAncestor e₁ v₁ :=
      ⟨(hanc_iso e₁ he₁K v₁ hv₁K).mp (by rw [he₂_eq, hfv₁]; exact he₂v₂.1),
        fun h ↦ he₂v₂.2 (by rw [← he₂_eq, h, hfv₁])⟩
    exact Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_filter.mpr ⟨hv₁_er, he₁v₁⟩, by rwa [hfv₁]⟩
  have hcov_out₂ : E₂_out ∩ T₂.coveredEdges M.K₂ ⊆
      K₁_out.biUnion (fun v ↦ T₂.canonicalPathSet M.K₂ (M.iso.toFun v)) := by
    intro w hw
    have hm := Finset.mem_inter.mp hw
    obtain ⟨v₂, hv₂, hwv⟩ := RootedTree.mem_coveredEdges.mp hm.2
    have hv₂K : v₂ ∈ M.K₂ := (Finset.mem_erase.mp hv₂).2
    have hwm := RootedTree.mem_canonicalPathSet.mp hwv
    have hns₂v₂ : ¬ T₂.IsStrictAncestor s₂ v₂ := by
      intro hs₂v₂
      rcases T₂.isAncestor_total_of_isAncestor hs₂v₂.1 hwm.2.2.1 with h | h
      · by_cases hsw : s₂ = w
        · subst hsw
          exact (hwm.2.2.2 s₂ (M.hK₂.subset hs₂K)
            (T₂.isAncestor_refl (M.hK₂.subset hs₂K)) hs₂v₂).2.1
            hs₂K
        · exact (Finset.mem_sdiff.mp hm.1).2
            (Finset.mem_erase.mpr ⟨Ne.symm hsw, RootedTree.mem_descendants.mpr h⟩)
      · exact (hwm.2.2.2 s₂ (M.hK₂.subset hs₂K) h hs₂v₂).2.1 hs₂K
    let v₁ := M.iso.invFun v₂
    have hv₁K : v₁ ∈ M.K₁ := by
      simpa [restrict_verts] using M.iso.inv_mem v₂ (by rw [restrict_verts]; exact hv₂K)
    have hfv₁ : M.iso.toFun v₁ = v₂ := M.iso.right_inv v₂ (by rw [restrict_verts]; exact hv₂K)
    have hv₁_er : v₁ ∈ M.K₁.erase T₁.root := by
      refine Finset.mem_erase.mpr ⟨?_, hv₁K⟩
      intro hr
      have hmr : M.iso.toFun T₁.root = T₂.root := by simpa [restrict_root] using M.iso.map_root
      rw [hr, hmr] at hfv₁
      exact (Finset.mem_erase.mp hv₂).1 hfv₁.symm
    have hns₁v₁ : ¬ T₁.IsStrictAncestor s₁ v₁ := by
      rintro ⟨hanc, hne⟩
      exact hns₂v₂ ⟨by rw [← hs₂_eq, ← hfv₁]; exact (hanc_iso s₁ hs₁K v₁ hv₁K).mpr hanc,
        fun h ↦ hne (M.iso.injOn (by rw [restrict_verts]; exact hs₁K)
          (by rw [restrict_verts]; exact hv₁K) (by rw [hs₂_eq, hfv₁]; exact h))⟩
    exact Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_filter.mpr ⟨hv₁_er, hns₁v₁⟩, by rwa [hfv₁]⟩
  -- Apply `hregion` to `(E₁_below, E₂_below, K₁_below)` and `(E₁_out, E₂_out, K₁_out)`.
  have hbd_below := hregion E₁_below E₂_below K₁_below (Finset.filter_subset _ _)
    hE1_below_sub hE2_below_sub hsub_below₁ hsub_below₂
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hcov_below₁,
    Finset.sdiff_eq_empty_iff_subset.mpr hcov_below₂] at hbd_below
  simp only [edgeSetWeight, Finset.sum_empty, add_zero] at hbd_below
  have hbd_out := hregion E₁_out E₂_out K₁_out (Finset.filter_subset _ _)
    hE1_out_sub hE2_out_sub hsub_out₁ hsub_out₂
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hcov_out₁,
    Finset.sdiff_eq_empty_iff_subset.mpr hcov_out₂] at hbd_out
  simp only [edgeSetWeight, Finset.sum_empty, add_zero] at hbd_out
  -- Bound the sum of the 3 disjoint uncovered parts in `T₁` by `T₁.delCost M.K₁` (and same for
  -- `T₂`).
  have hdel1_ge : T₁.edgeSetWeight E₁_off + T₁.edgeSetWeight (E₁_below \ T₁.coveredEdges M.K₁) +
      T₁.edgeSetWeight (E₁_out \ T₁.coveredEdges M.K₁) ≤ T₁.delCost M.K₁ := by
    rw [T₁.delCost_eq_sum_uncovered M.K₁]
    unfold edgeSetWeight
    have hoff_eq : E₁_off = E₁_off \ T₁.coveredEdges M.K₁ :=
      (Finset.sdiff_eq_self_of_disjoint hoff_uncov₁).symm
    rw [hoff_eq, ← Finset.sum_union (hdisj1_ob.mono Finset.sdiff_subset Finset.sdiff_subset),
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨hdisj1_oo.mono Finset.sdiff_subset Finset.sdiff_subset,
          hdisj1_bo.mono Finset.sdiff_subset Finset.sdiff_subset⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w hw _ ↦
      le_of_lt (T₁.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
    exact Finset.union_subset
      (Finset.union_subset (Finset.sdiff_subset_sdiff hE1_off_sub Finset.Subset.rfl)
        (Finset.sdiff_subset_sdiff hE1_below_sub Finset.Subset.rfl))
      (Finset.sdiff_subset_sdiff hE1_out_sub Finset.Subset.rfl)
  have hdel2_ge : T₂.edgeSetWeight E₂_off + T₂.edgeSetWeight (E₂_below \ T₂.coveredEdges M.K₂) +
      T₂.edgeSetWeight (E₂_out \ T₂.coveredEdges M.K₂) ≤ T₂.delCost M.K₂ := by
    rw [T₂.delCost_eq_sum_uncovered M.K₂]
    unfold edgeSetWeight
    have hoff_eq : E₂_off = E₂_off \ T₂.coveredEdges M.K₂ :=
      (Finset.sdiff_eq_self_of_disjoint hoff_uncov₂).symm
    rw [hoff_eq, ← Finset.sum_union (hdisj2_ob.mono Finset.sdiff_subset Finset.sdiff_subset),
      ← Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨hdisj2_oo.mono Finset.sdiff_subset Finset.sdiff_subset,
          hdisj2_bo.mono Finset.sdiff_subset Finset.sdiff_subset⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w hw _ ↦
      le_of_lt (T₂.weight_pos w (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1)
    exact Finset.union_subset
      (Finset.union_subset (Finset.sdiff_subset_sdiff hE2_off_sub Finset.Subset.rfl)
        (Finset.sdiff_subset_sdiff hE2_below_sub Finset.Subset.rfl))
      (Finset.sdiff_subset_sdiff hE2_out_sub Finset.Subset.rfl)
  -- Bound the sum of the 3 disjoint relabel sets (`{e₁}`, `K₁_below`, `K₁_out`) by `M.relabelCost`.
  have hdisj_eb : Disjoint ({e₁} : Finset V) K₁_below := by
    rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_filter.mp h).2.2 rfl
  have hdisj_eo : Disjoint ({e₁} : Finset V) K₁_out := by
    rw [Finset.disjoint_singleton_left]; intro h; exact (Finset.mem_filter.mp h).2 hsp₁.2.1
  have hdisj_bo_K : Disjoint K₁_below K₁_out := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have he₁v := (Finset.mem_filter.mp h1).2
    exact (Finset.mem_filter.mp h2).2 ⟨hsp₁.2.1.1.trans he₁v.1, fun h ↦ by
      have ha := hsp₁.2.1.depth_lt; have hb := he₁v.depth_lt; rw [h] at ha; omega⟩
  have hrel_ge : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| +
      (∑ v ∈ K₁_below, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) +
      (∑ v ∈ K₁_out, |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)|) ≤
      M.relabelCost := by
    rw [DeformationMapping.relabelCost_eq_sum]
    have hsgl : |T₁.inducedWeight M.K₁ e₁ - T₂.inducedWeight M.K₂ e₂| =
        ∑ v ∈ ({e₁} : Finset V),
          |T₁.inducedWeight M.K₁ v - T₂.inducedWeight M.K₂ (M.iso.toFun v)| := by
      simp [he₂_eq]
    rw [hsgl, ← Finset.sum_union hdisj_eb,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_eo, hdisj_bo_K⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    exact Finset.union_subset
      (Finset.union_subset (Finset.singleton_subset_iff.mpr he₁) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  rw [M.cost_eq, hpath1, hpath2]
  unfold edgeSetWeight at hdel1_ge hdel2_ge ⊢
  linarith

end Papers.arxiv_2308_08484
