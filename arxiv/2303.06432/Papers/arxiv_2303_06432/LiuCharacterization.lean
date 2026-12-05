module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06432.WeightCenter
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Tactic.Ring

/-!
# Liu's Branch Relation, Theorem 2.1, and Singleton-Center Bounds

Formalizes Liu's (2008) `w`-rooted branch relation and Theorem 2.1 from
Section 2 of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio
number* (`arXiv:2303.06432`), directly on the canonical `PaperLib` carriers
`SimpleGraph.radioNumber`, `SimpleGraph.IsRadioLabeling`, `SimpleGraph.graphWeight`,
`SimpleGraph.weightCenterSet`, `SimpleGraph.centroidDist`, and `SimpleGraph.totalCentroidDist`:

1. **Liu's `w`-rooted branches (`InSameBranch`, `InDifferentBranches`)**: retains Liu's branch
   relations rooted at a fixed center `w` and bridges them to `SimpleGraph.IsTree.InSameBranch`
   and `SimpleGraph.IsTree.commonAncestorLevel` from `PaperLib.Combinatorics.TreeCentroid.Basic`.
   When `|W(T)| = 2` (`W(T) = {w, w'}`), fixing `w` merges the entire `w'`-side
   `T.bridgeReachSet w' w = hT.sector w w'` into one `w`-branch, whereas
   `SimpleGraph.IsTree.InDifferentBranches` and `SimpleGraph.IsTree.InOppositeBranches` root
   branches at all weight centers in `T.weightCenterSet`.
2. **Liu's Theorem 2.1 (, `IsLiuLowerBoundOrder`,
   `IsTree.liu_lowerBound_eq_iff`)**: proves the full `iff` characterization for any nontrivial
   finite tree (`Nontrivial V`, `n ≥ 2`), unifying `T.diam = 1` (`K₂`) and `2 ≤ T.diam` via
   `IsTree.radioNumber_eq_treeRadioLowerBound_iff`.
3. **Diameter-free singleton-center bounds**: establishes
   `IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one` (requiring only `1 ≤ T.diam`),
   `two_le_diam_of_singleton_weightCenter_of_isLowerBoundOrder`, and
   `two_mul_totalCentroidDist_le_of_singleton_lowerBound` for downstream Theorems 3.2–3.4.

## Main declarations

- `Papers.arxiv_2303_06432.IsTree.isChild_root_iff_adj`,
  `Papers.arxiv_2303_06432.IsTree.mem_sector_iff_isChild`,
  `Papers.arxiv_2303_06432.InSameBranch`,
  `Papers.arxiv_2303_06432.inSameBranch_def`,
  `Papers.arxiv_2303_06432.InDifferentBranches`,
  `Papers.arxiv_2303_06432.inDifferentBranches_def`,
  `Papers.arxiv_2303_06432.IsTree.inDifferentBranches_iff_ne_and_not_inSameBranch`,
  `Papers.arxiv_2303_06432.IsTree.dist_eq_add_of_inDifferentBranches`,
  `Papers.arxiv_2303_06432.IsTree.dist_eq_add_of_not_inSameBranch`,
  `Papers.arxiv_2303_06432.IsTree.inSameBranch_iff_of_weightCenterSet_eq_singleton`,
  `Papers.arxiv_2303_06432.IsTree.inDifferentBranches_iff_commonAncestorLevel_eq_zero`
- `Papers.arxiv_2303_06432.IsLiuLowerBoundOrder`,
  `Papers.arxiv_2303_06432.isLiuLowerBoundOrder_iff`,
  `Papers.arxiv_2303_06432.IsTree.liu_lowerBound_eq_iff`,
  `Papers.arxiv_2303_06432.IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one`,
  `Papers.arxiv_2303_06432.two_le_diam_of_singleton_weightCenter_of_isLowerBoundOrder`,
  `Papers.arxiv_2303_06432.two_mul_totalCentroidDist_le_of_singleton_lowerBound`

## Source correspondence & errata

`NCETDM_Paper_DM-275.tex`, Section 2; standard Lean axioms. See
`README.md#formalization-notes` for the `n ≥ 2` (`K₁`) boundary condition on Theorem 2.1
(`NCETDM_Paper_DM-275.tex:123`).
-/

public section

namespace SimpleGraph

section TreeCentroidBasic

variable {V : Type*}

/-- A vertex `c` is a branch root if it is not a weight center and is adjacent to some weight
center. -/
def IsTree.IsBranchRoot [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree) (c : V) : Prop :=
  c ∉ T.weightCenterSet ∧ ∃ w ∈ T.weightCenterSet, T.Adj w c

/-- Definitional expansion of `IsTree.IsBranchRoot`. -/
theorem IsTree.isBranchRoot_def [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    hT.IsBranchRoot c ↔ c ∉ T.weightCenterSet ∧ ∃ w ∈ T.weightCenterSet, T.Adj w c := by rfl

private theorem exists_nearestWeightCenter [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) : ∃ w ∈ T.weightCenterSet, T.dist v w = T.centroidDist v := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨w₀, hw₀⟩ := T.nonempty_weightCenterSet
  simp_rw [T.centroidDist_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ x ∈ T.weightCenterSet, T.dist v x = k})
    ⟨T.dist v w₀, w₀, hw₀, rfl⟩

/-- The unique nearest weight center to `v` in a finite tree `T`. -/
noncomputable def IsTree.nearestWeightCenter [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) : V :=
  (exists_nearestWeightCenter hT v).choose

/-- `hT.nearestWeightCenter v` belongs to `T.weightCenterSet`. -/
theorem IsTree.nearestWeightCenter_mem [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    hT.nearestWeightCenter v ∈ T.weightCenterSet :=
  (exists_nearestWeightCenter hT v).choose_spec.1

/-- Distance from `v` to `hT.nearestWeightCenter v` equals `T.centroidDist v`. -/
theorem IsTree.dist_nearestWeightCenter_eq_centroidDist [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) :
    T.dist v (hT.nearestWeightCenter v) = T.centroidDist v :=
  (exists_nearestWeightCenter hT v).choose_spec.2

/-- When `T.weightCenterSet = {w}`, `hT.nearestWeightCenter v = w`. -/
theorem IsTree.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w}) (v : V) :
    hT.nearestWeightCenter v = w := by
  have hmem := hT.nearestWeightCenter_mem v
  rw [hw, Set.mem_singleton_iff] at hmem
  exact hmem

/-- In a bicentral tree with weight centers `w₁ ≠ w₂`, if `hT.nearestWeightCenter v = w₁` then
`v ∈ T.bridgeReachSet w₁ w₂`. -/
theorem IsTree.mem_bridgeReachSet_of_nearestWeightCenter_eq [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {w₁ w₂ v : V} (hw₁ : w₁ ∈ T.weightCenterSet) (hw₂ : w₂ ∈ T.weightCenterSet)
    (hne : w₁ ≠ w₂) (hv : hT.nearestWeightCenter v = w₁) :
    v ∈ T.bridgeReachSet w₁ w₂ := by
  have hadj : T.Adj w₁ w₂ := by
    rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨a, b, _, hab, hW⟩
    · rw [hW, Set.mem_singleton_iff] at hw₁ hw₂
      exact absurd (hw₁.trans hw₂.symm) hne
    · rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hab
      · exact hab.symm
      · exact absurd rfl hne
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap w₁ w₂ v with h | h
  · exact h
  · exfalso
    have hd := (hT.isBridge_of_adj hadj.symm).dist_eq_add_one_add_of_adj hadj.symm h
      (T.self_mem_bridgeReachSet w₁ w₂)
    rw [dist_self, add_zero] at hd
    have hcd : T.dist v w₁ = T.centroidDist v := by
      rw [← hv, hT.dist_nearestWeightCenter_eq_centroidDist]
    have hle : T.centroidDist v ≤ T.dist v w₂ := by
      rw [T.centroidDist_def]
      exact Nat.sInf_le ⟨w₂, hw₂, rfl⟩
    omega

/-- Branch rooted at `c`: the side of edge `c ~ nearestWeightCenter c` containing `c`. -/
noncomputable def IsTree.branchSet [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    Set V :=
  T.bridgeReachSet c (hT.nearestWeightCenter c)

/-- Definitional expansion of `IsTree.branchSet`. -/
theorem IsTree.branchSet_def [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c : V) :
    hT.branchSet c = T.bridgeReachSet c (hT.nearestWeightCenter c) := by rfl

/-- Two vertices lie in the same weight-center branch if some branch root's `branchSet` contains
both. -/
def IsTree.InSameBranch [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : Prop :=
  ∃ c : V, hT.IsBranchRoot c ∧ u ∈ hT.branchSet c ∧ v ∈ hT.branchSet c

/-- Definitional expansion of `IsTree.InSameBranch`. -/
theorem IsTree.inSameBranch_def [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    hT.InSameBranch u v ↔ ∃ c : V, hT.IsBranchRoot c ∧ u ∈ hT.branchSet c ∧ v ∈ hT.branchSet c :=
  by rfl

/-- Two vertices lie on opposite sides of a bicentral tree if they have different nearest weight
centers. -/
def IsTree.InOppositeSides [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : Prop :=
  hT.nearestWeightCenter u ≠ hT.nearestWeightCenter v

/-- Definitional expansion of `IsTree.InOppositeSides`. -/
theorem IsTree.inOppositeSides_def [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    hT.InOppositeSides u v ↔ hT.nearestWeightCenter u ≠ hT.nearestWeightCenter v := by rfl

/-- Indicator (`1` or `0`) of whether the unique path between `u` and `v` crosses the edge between
two weight centers. -/
noncomputable def IsTree.crossesWeightCenterEdge [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : ℕ := by
  classical
  exact if hT.InOppositeSides u v then 1 else 0

/-- `crossesWeightCenterEdge` is at most `1`. -/
theorem IsTree.crossesWeightCenterEdge_le_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : hT.crossesWeightCenterEdge u v ≤ 1 := by
  classical
  dsimp [IsTree.crossesWeightCenterEdge]
  split_ifs <;> omega

/-- `crossesWeightCenterEdge u v = 1` iff `u` and `v` lie on opposite sides. -/
theorem IsTree.crossesWeightCenterEdge_eq_one_iff_inOppositeSides [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) :
    hT.crossesWeightCenterEdge u v = 1 ↔ hT.InOppositeSides u v := by
  classical
  dsimp [IsTree.crossesWeightCenterEdge]
  split_ifs with h <;> simp [h]

/-- When `T.weightCenterSet.ncard = 1`, `crossesWeightCenterEdge u v = 0`. -/
theorem IsTree.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : T.weightCenterSet.ncard = 1) (u v : V) :
    hT.crossesWeightCenterEdge u v = 0 := by
  classical
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
  have hu : hT.nearestWeightCenter u = w :=
    hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hw u
  have hv : hT.nearestWeightCenter v = w :=
    hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hw v
  have hnot : ¬hT.InOppositeSides u v := by
    rw [hT.inOppositeSides_def, hu, hv]
    exact not_not.mpr rfl
  simp [IsTree.crossesWeightCenterEdge, hnot]

/-- Level of the deepest common ancestor of `u` and `v` relative to their shared nearest weight
center (`0` if they have different nearest weight centers). -/
noncomputable def IsTree.commonAncestorLevel [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : ℕ := by
  classical
  exact if hT.nearestWeightCenter u = hT.nearestWeightCenter v then
    (hT.ancestorFinset (hT.nearestWeightCenter u) u ∩
      hT.ancestorFinset (hT.nearestWeightCenter u) v).card - 1
  else 0

private theorem exists_lca_rooted [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (o u v : V) :
    ∃ a : V, hT.IsAncestor o a u ∧ hT.IsAncestor o a v ∧
      hT.ancestorFinset o u ∩ hT.ancestorFinset o v = hT.ancestorFinset o a ∧
      T.dist u v = T.dist a u + T.dist a v := by
  let S := hT.ancestorFinset o u ∩ hT.ancestorFinset o v
  have ho_mem : o ∈ S := by
    rw [Finset.mem_inter, hT.mem_ancestorFinset_iff, hT.mem_ancestorFinset_iff]
    exact ⟨hT.isAncestor_root o u, hT.isAncestor_root o v⟩
  obtain ⟨a, haS, ha_max⟩ := Finset.exists_max_image S (fun x ↦ T.dist o x) ⟨o, ho_mem⟩
  have hau : hT.IsAncestor o a u := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp haS).1
  have hav : hT.IsAncestor o a v := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp haS).2
  have hanc_eq : S = hT.ancestorFinset o a := by
    ext x
    rw [Finset.mem_inter, hT.mem_ancestorFinset_iff, hT.mem_ancestorFinset_iff,
      hT.mem_ancestorFinset_iff]
    constructor
    · intro ⟨hxu, hxv⟩
      have hx_le : T.dist o x ≤ T.dist o a :=
        ha_max x (Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr hxu,
          (hT.mem_ancestorFinset_iff).mpr hxv⟩)
      have htot : hT.IsAncestor o x a ∨ hT.IsAncestor o a x := by
        let p := hT.uniquePath o u
        have hxp : x ∈ p.support := hxu
        have hap : a ∈ p.support := hau
        have hdecomp := Walk.take_spec p hap
        have hmem_app : x ∈ (p.takeUntil a hap).support ∨ x ∈ (p.dropUntil a hap).support := by
          rw [← Walk.mem_support_append_iff, hdecomp]
          exact hxp
        rcases hmem_app with h1 | h2
        · left
          have hpath : (p.takeUntil a hap).IsPath := (hT.uniquePath_isPath o u).takeUntil hap
          have heq : hT.uniquePath o a = p.takeUntil a hap :=
            (hT.uniquePath_eq_of_isPath hpath).symm
          rw [hT.isAncestor_def, heq]
          exact h1
        · right
          have hpath_ox : (hT.uniquePath o a).append ((p.dropUntil a hap).takeUntil x h2) =
              hT.uniquePath o x := by
            have h1 := hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath o u).takeUntil hap)
            have hcat : (p.takeUntil a hap).append ((p.dropUntil a hap).takeUntil x h2) =
                p.takeUntil x hxp := by
              have hlen1 := Walk.take_spec (p.dropUntil a hap) h2
              have hfull : ((p.takeUntil a hap).append
                  ((p.dropUntil a hap).takeUntil x h2)).append
                  ((p.dropUntil a hap).dropUntil x h2) = p := by
                rw [← Walk.append_assoc, hlen1, hdecomp]
              have hpath_sub : ((p.takeUntil a hap).append
                  ((p.dropUntil a hap).takeUntil x h2)).IsPath := by
                have hp_is : p.IsPath := hT.uniquePath_isPath o u
                rw [← hfull] at hp_is
                exact hp_is.of_append_left
              have hx_path := (hT.uniquePath_isPath o u).takeUntil hxp
              exact (hT.uniquePath_eq_of_isPath hpath_sub).trans
                (hT.uniquePath_eq_of_isPath hx_path).symm
            rw [← h1, hcat]
            exact hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath o u).takeUntil hxp)
          rw [hT.isAncestor_def, ← hpath_ox, Walk.mem_support_append_iff]
          exact Or.inl (hT.uniquePath o a).end_mem_support
      rcases htot with hxa | hax
      · exact hxa
      · have hxa_eq : x = a := by
          by_contra hne
          have hlt := hT.vertexLength_lt_of_isAncestor_ne hax (Ne.symm hne)
          simp only [vertexLength_def] at hlt
          omega
        subst hxa_eq
        exact hT.isAncestor_refl o x
    · intro hxa
      exact ⟨hT.isAncestor_trans hxa hau, hT.isAncestor_trans hxa hav⟩
  refine ⟨a, hau, hav, hanc_eq, ?_⟩
  by_cases hua : u = a
  · subst hua; simp
  · by_cases hva : v = a
    · subst hva; simp [dist_comm]
    · obtain ⟨c₁, ⟨hc₁, hu₁⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := a) (v := u)).mp ⟨hau, hua⟩
      obtain ⟨c₂, ⟨hc₂, hv₂⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := a) (v := v)).mp ⟨hav, hva⟩
      have hc_ne : c₁ ≠ c₂ := by
        rintro rfl
        have hc_in : c₁ ∈ S := Finset.mem_inter.mpr
          ⟨(hT.mem_ancestorFinset_iff).mpr (hT.mem_sector_iff.mp hu₁),
           (hT.mem_ancestorFinset_iff).mpr (hT.mem_sector_iff.mp hv₂)⟩
        have hle := ha_max c₁ hc_in
        have hlen := hc₁.vertexLength_eq
        simp only [vertexLength_def] at hlen
        omega
      have hu_br : u ∈ T.bridgeReachSet c₁ a := by
        rw [hT.bridgeReachSet_eq_sector hc₁.adj, hT.mem_sector_iff,
          hT.isAncestor_iff_dist_add_dist_eq]
        have hu_anc := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hu₁)
        have ha_anc := hT.isAncestor_iff_dist_add_dist_eq.mp hau
        have hc₁_len := hc₁.vertexLength_eq
        simp only [vertexLength_def] at hc₁_len
        have hac₁ : T.dist a c₁ = 1 := dist_eq_one_iff_adj.mpr hc₁.adj
        have htri := hT.connected.dist_triangle (u := a) (v := c₁) (w := u)
        omega
      have hv_br : v ∈ T.bridgeReachSet c₂ a := by
        rw [hT.bridgeReachSet_eq_sector hc₂.adj, hT.mem_sector_iff,
          hT.isAncestor_iff_dist_add_dist_eq]
        have hv_anc := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hv₂)
        have ha_anc := hT.isAncestor_iff_dist_add_dist_eq.mp hav
        have hc₂_len := hc₂.vertexLength_eq
        simp only [vertexLength_def] at hc₂_len
        have hac₂ : T.dist a c₂ = 1 := dist_eq_one_iff_adj.mpr hc₂.adj
        have htri := hT.connected.dist_triangle (u := a) (v := c₂) (w := v)
        omega
      have hd := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor
        hc₁.adj hc₂.adj hc_ne hu_br hv_br
      have hu_ac : T.dist a u = 1 + T.dist c₁ u := by
        have := (hT.isBridge_of_adj hc₁.adj).dist_eq_add_one_add_of_adj hc₁.adj
          (T.self_mem_bridgeReachSet a c₁) hu_br
        rw [dist_self, zero_add] at this
        exact this
      have hv_ac : T.dist a v = 1 + T.dist c₂ v := by
        have := (hT.isBridge_of_adj hc₂.adj).dist_eq_add_one_add_of_adj hc₂.adj
          (T.self_mem_bridgeReachSet a c₂) hv_br
        rw [dist_self, zero_add] at this
        exact this
      rw [dist_comm (u := u) (v := c₁)] at hd
      omega

/-- Fundamental tree distance decomposition:
`T.dist u v + 2 * hT.commonAncestorLevel u v =`
`T.centroidDist u + T.centroidDist v + hT.crossesWeightCenterEdge u v`. -/
theorem IsTree.dist_add_two_mul_commonAncestorLevel [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) :
    T.dist u v + 2 * hT.commonAncestorLevel u v =
      T.centroidDist u + T.centroidDist v + hT.crossesWeightCenterEdge u v := by
  classical
  by_cases hsame : hT.nearestWeightCenter u = hT.nearestWeightCenter v
  · have hcross : hT.crossesWeightCenterEdge u v = 0 := by
      simp [IsTree.crossesWeightCenterEdge, IsTree.InOppositeSides, hsame]
    rw [hcross, add_zero]
    dsimp [IsTree.commonAncestorLevel]
    rw [ite_eq_left hsame]
    set o := hT.nearestWeightCenter u
    obtain ⟨a, hau, hav, hanc_eq, hduv⟩ := exists_lca_rooted hT o u v
    rw [hanc_eq, hT.card_ancestorFinset o a, Nat.add_sub_cancel, vertexLength_def]
    have hdu : T.dist o u = T.centroidDist u := by
      rw [dist_comm, hT.dist_nearestWeightCenter_eq_centroidDist]
    have hdv : T.dist o v = T.centroidDist v := by
      rw [dist_comm, hsame, hT.dist_nearestWeightCenter_eq_centroidDist]
    have hau' := hT.isAncestor_iff_dist_add_dist_eq.mp hau
    have hav' := hT.isAncestor_iff_dist_add_dist_eq.mp hav
    omega
  · have hcross : hT.crossesWeightCenterEdge u v = 1 := by
      simp [IsTree.crossesWeightCenterEdge, IsTree.InOppositeSides, hsame]
    have hcal : hT.commonAncestorLevel u v = 0 := by
      dsimp [IsTree.commonAncestorLevel]
      rw [ite_eq_right hsame]
    rw [hcross, hcal, mul_zero, add_zero]
    set w₁ := hT.nearestWeightCenter u
    set w₂ := hT.nearestWeightCenter v
    have hw₁ : w₁ ∈ T.weightCenterSet := hT.nearestWeightCenter_mem u
    have hw₂ : w₂ ∈ T.weightCenterSet := hT.nearestWeightCenter_mem v
    have hadj : T.Adj w₁ w₂ := by
      rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨a, b, _, hab, hW⟩
      · rw [hW, Set.mem_singleton_iff] at hw₁ hw₂
        exact absurd (hw₁.trans hw₂.symm) hsame
      · rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
        rcases hw₁ with h1 | h1 <;> rcases hw₂ with h2 | h2
        · exact absurd (h1.trans h2.symm) hsame
        · rw [h1, h2]; exact hab
        · rw [h1, h2]; exact hab.symm
        · exact absurd (h1.trans h2.symm) hsame
    have hu_br : u ∈ T.bridgeReachSet w₁ w₂ :=
      hT.mem_bridgeReachSet_of_nearestWeightCenter_eq hw₁ hw₂ hsame rfl
    have hv_br : v ∈ T.bridgeReachSet w₂ w₁ :=
      hT.mem_bridgeReachSet_of_nearestWeightCenter_eq hw₂ hw₁ (Ne.symm hsame) rfl
    have hd := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj hu_br hv_br
    rw [hT.dist_nearestWeightCenter_eq_centroidDist u, dist_comm (u := w₂) (v := v),
      hT.dist_nearestWeightCenter_eq_centroidDist v] at hd
    omega

/-- `hT.commonAncestorLevel u v = 0` iff `u` and `v` do not lie in the same branch. -/
theorem IsTree.commonAncestorLevel_eq_zero_iff_not_inSameBranch [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) :
    hT.commonAncestorLevel u v = 0 ↔ ¬hT.InSameBranch u v := by
  classical
  have hbranch_nwc : ∀ {c x : V}, hT.IsBranchRoot c → x ∈ hT.branchSet c →
      hT.nearestWeightCenter x = hT.nearestWeightCenter c := by
    intro c x hc hx
    rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
    · rw [hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hW x,
        hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hW c]
    · have hnc_mem := hT.nearestWeightCenter_mem c
      have hnx_mem := hT.nearestWeightCenter_mem x
      rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hnc_mem hnx_mem
      have hcc_adj : T.Adj (hT.nearestWeightCenter c) c := by
        obtain ⟨hc_not, w, hw, hwc⟩ := hc
        have hwc_eq : hT.nearestWeightCenter c = w := by
          by_contra hne_w
          have hc_br := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq
            (hT.nearestWeightCenter_mem c) hw hne_w rfl
          have hw_adj : T.Adj (hT.nearestWeightCenter c) w := by
            rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hnc_mem with h1 | h1 <;> rcases hw with rfl | rfl
            · exact absurd h1 hne_w
            · rw [h1]; exact hadj
            · rw [h1]; exact hadj.symm
            · exact absurd h1 hne_w
          have hd := (hT.isBridge_of_adj hw_adj).dist_eq_add_one_add_of_adj hw_adj
            hc_br (T.self_mem_bridgeReachSet w (hT.nearestWeightCenter c))
          rw [dist_self, add_zero, dist_eq_one_iff_adj.mpr hwc.symm] at hd
          have hc_eq : c = hT.nearestWeightCenter c :=
            hT.connected.dist_eq_zero_iff.mp (by omega)
          exact hc_not (hc_eq ▸ hT.nearestWeightCenter_mem c)
        rwa [hwc_eq]
      have hsub_side : ∀ {a b : V}, a ∈ T.weightCenterSet → b ∈ T.weightCenterSet → a ≠ b →
          hT.nearestWeightCenter c = a → x ∈ T.bridgeReachSet a b := by
        intro a b ha hb hab hca
        have hc_br : c ∈ T.bridgeReachSet a b :=
          hT.mem_bridgeReachSet_of_nearestWeightCenter_eq ha hb hab hca
        have hab_adj : T.Adj a b := by
          rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj
          · exact hadj.symm
          · exact absurd rfl hab
        have hx_br : x ∈ T.bridgeReachSet c a := by simpa [IsTree.branchSet, hca] using hx
        have hca_adj : T.Adj a c := hca ▸ hcc_adj
        have hnot_b : c ≠ b := fun h ↦ hc.1 (h ▸ hb)
        have hbr_sub : T.bridgeReachSet c a ⊆ T.bridgeReachSet a b := by
          intro z hz
          rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hab_adj]
          right
          simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
          exact ⟨c, ⟨hca_adj, hnot_b⟩, hz⟩
        exact hbr_sub hx_br
      rcases hnc_mem with hc1 | hc2
      · have hx1 : x ∈ T.bridgeReachSet w₁ w₂ :=
          hsub_side (by simp [hW]) (by simp [hW]) hne hc1
        rcases hnx_mem with hx1' | hx2'
        · exact hx1'.trans hc1.symm
        · exfalso
          have hx2 := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq
            (by simp [hW]) (by simp [hW]) hne.symm hx2'
          exact Set.disjoint_left.mp (hT.isBridge_of_adj hadj).disjoint_bridgeReachSet hx1 hx2
      · have hx2 : x ∈ T.bridgeReachSet w₂ w₁ :=
          hsub_side (by simp [hW]) (by simp [hW]) hne.symm hc2
        rcases hnx_mem with hx1' | hx2'
        · exfalso
          have hx1 := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq
            (by simp [hW]) (by simp [hW]) hne hx1'
          exact Set.disjoint_left.mp (hT.isBridge_of_adj hadj).disjoint_bridgeReachSet hx1 hx2
        · exact hx2'.trans hc2.symm
  by_cases hsame : hT.nearestWeightCenter u = hT.nearestWeightCenter v
  · dsimp [IsTree.commonAncestorLevel]
    rw [ite_eq_left hsame]
    set o := hT.nearestWeightCenter u
    obtain ⟨a, hau, hav, hanc_eq, _⟩ := exists_lca_rooted hT o u v
    rw [hanc_eq, hT.card_ancestorFinset o a, Nat.add_sub_cancel, vertexLength_def]
    constructor
    · intro ha0 ⟨c, hc, huc, hvc⟩
      have ha_eq : a = o := (hT.connected.dist_eq_zero_iff.mp ha0).symm
      have hnc : hT.nearestWeightCenter c = o := (hbranch_nwc hc huc).symm
      have hoc : T.Adj o c := by
        obtain ⟨hc_not, w, hw, hwc⟩ := hc
        have hwo : w = o := by
          by_contra hne_w
          have hc_br := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq
            (hT.nearestWeightCenter_mem c) hw (by rw [hnc]; exact Ne.symm hne_w) rfl
          rw [hnc] at hc_br
          have how_adj : T.Adj o w := by
            rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨z, hW⟩ | ⟨x, y, _, hxy, hW⟩
            · have ho_mem : o ∈ T.weightCenterSet := hT.nearestWeightCenter_mem u
              rw [hW, Set.mem_singleton_iff] at ho_mem hw
              exact absurd (hw.trans ho_mem.symm) hne_w
            · have ho_mem : o ∈ T.weightCenterSet := hT.nearestWeightCenter_mem u
              rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at ho_mem hw
              rcases ho_mem with h1 | h1 <;> rcases hw with h2 | h2
              · exact absurd (h2.trans h1.symm) hne_w
              · rw [h1, h2]; exact hxy
              · rw [h1, h2]; exact hxy.symm
              · exact absurd (h2.trans h1.symm) hne_w
          have hd := (hT.isBridge_of_adj how_adj).dist_eq_add_one_add_of_adj how_adj
            hc_br (T.self_mem_bridgeReachSet w o)
          rw [dist_self, add_zero, dist_eq_one_iff_adj.mpr hwc.symm] at hd
          have hc_eq : c = o := hT.connected.dist_eq_zero_iff.mp (by omega)
          exact hc_not (hc_eq ▸ hT.nearestWeightCenter_mem u)
        rwa [← hwo]
      have huc' : u ∈ hT.sector o c := by
        rw [← hT.bridgeReachSet_eq_sector hoc]
        simpa [IsTree.branchSet, hnc] using huc
      have hvc' : v ∈ hT.sector o c := by
        rw [← hT.bridgeReachSet_eq_sector hoc]
        simpa [IsTree.branchSet, hnc] using hvc
      have hc_mem : c ∈ hT.ancestorFinset o a := by
        rw [← hanc_eq, Finset.mem_inter, hT.mem_ancestorFinset_iff, hT.mem_ancestorFinset_iff]
        exact ⟨hT.mem_sector_iff.mp huc', hT.mem_sector_iff.mp hvc'⟩
      rw [ha_eq, hT.ancestorFinset_root, Finset.mem_singleton] at hc_mem
      exact hoc.ne hc_mem.symm
    · intro hnot
      by_contra hne0
      have ha_ne : a ≠ o := fun h ↦ hne0 (by subst h; exact dist_self)
      obtain ⟨c, ⟨hc_child, ha_in⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := o) (v := a)).mp
          ⟨hT.isAncestor_root o a, ha_ne⟩
      have hoc : T.Adj o c := hc_child.adj
      have hcu : hT.IsAncestor o c u := hT.isAncestor_trans (hT.mem_sector_iff.mp ha_in) hau
      have hcv : hT.IsAncestor o c v := hT.isAncestor_trans (hT.mem_sector_iff.mp ha_in) hav
      have hc_not_w : c ∉ T.weightCenterSet := by
        intro hc_w
        have hu_br : u ∈ T.bridgeReachSet c o := (hT.bridgeReachSet_eq_sector hoc).symm ▸ hcu
        have ho_mem : o ∈ T.weightCenterSet := hT.nearestWeightCenter_mem u
        have hu_o := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq ho_mem hc_w hoc.ne rfl
        exact Set.disjoint_left.mp (hT.isBridge_of_adj hoc).disjoint_bridgeReachSet hu_o hu_br
      have hnc : hT.nearestWeightCenter c = o := by
        rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
        · rw [hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hW c,
            ← hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hW u]
        · have ho_mem : o ∈ T.weightCenterSet := hT.nearestWeightCenter_mem u
          by_contra hne_co
          have hnc_mem := hT.nearestWeightCenter_mem c
          have how_adj : T.Adj o (hT.nearestWeightCenter c) := by
            rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at ho_mem hnc_mem
            rcases ho_mem with h1 | h1 <;> rcases hnc_mem with h2 | h2
            · exact absurd (h2.trans h1.symm) hne_co
            · rw [h1, h2]; exact hadj
            · rw [h1, h2]; exact hadj.symm
            · exact absurd (h2.trans h1.symm) hne_co
          have hc_br := hT.mem_bridgeReachSet_of_nearestWeightCenter_eq hnc_mem ho_mem hne_co rfl
          have hd := (hT.isBridge_of_adj how_adj).dist_eq_add_one_add_of_adj how_adj
            (T.self_mem_bridgeReachSet o (hT.nearestWeightCenter c)) hc_br
          rw [dist_self, zero_add, dist_eq_one_iff_adj.mpr hoc] at hd
          have hc_eq : c = hT.nearestWeightCenter c :=
            (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
          exact hc_not_w (hc_eq ▸ hnc_mem)
      have hc_root : hT.IsBranchRoot c := ⟨hc_not_w, o, hT.nearestWeightCenter_mem u, hoc⟩
      have huc : u ∈ hT.branchSet c := by
        rw [hT.branchSet_def, hnc, hT.bridgeReachSet_eq_sector hoc]
        exact hcu
      have hvc : v ∈ hT.branchSet c := by
        rw [hT.branchSet_def, hnc, hT.bridgeReachSet_eq_sector hoc]
        exact hcv
      exact hnot ⟨c, hc_root, huc, hvc⟩
  · have hcal : hT.commonAncestorLevel u v = 0 := by
      dsimp [IsTree.commonAncestorLevel]
      rw [ite_eq_right hsame]
    rw [hcal]
    refine iff_of_true rfl ?_
    rintro ⟨c, hc, huc, hvc⟩
    exact hsame ((hbranch_nwc hc huc).trans (hbranch_nwc hc hvc).symm)

end TreeCentroidBasic

end SimpleGraph

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Liu's `w`-Rooted Branches and Distance Additivity -/

section Branches

variable {V : Type*}

/-- At the root `w` of a tree, `c` is a child of `w` if and only if `T.Adj w c`. -/
theorem IsTree.isChild_root_iff_adj {T : SimpleGraph V} (hT : T.IsTree) {w c : V} :
    hT.IsChild w w c ↔ T.Adj w c := by
  rw [hT.isChild_def]
  exact and_iff_left (hT.isAncestor_root w c)

/-- Across an edge `T.Adj w c`, `z ∈ hT.sector w c` iff `hT.IsChild z c w`. -/
theorem IsTree.mem_sector_iff_isChild {T : SimpleGraph V} (hT : T.IsTree) {w c z : V}
    (hadj : T.Adj w c) : z ∈ hT.sector w c ↔ hT.IsChild z c w := by
  rw [hT.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, hT.isChild_iff_adj_and_dist_eq]
  have hwc : T.dist w c = 1 := dist_eq_one_iff_adj.mpr hadj
  rw [hwc, dist_comm (u := w) (v := z), dist_comm (u := c) (v := z)]
  exact ⟨fun h ↦ ⟨hadj.symm, by omega⟩, fun h ↦ by omega⟩

/-- Two vertices `u, v` lie in the **same branch** of the `w`-rooted tree `(T, w)` (Liu 2008)
if some neighbor `c` of `w` satisfies `u ∈ hT.sector w c` and `v ∈ hT.sector w c`.

Unlike `SimpleGraph.IsTree.InSameBranch` in `PaperLib.Combinatorics.TreeCentroid.Basic`
(which roots branches at every weight center in `T.weightCenterSet`), Liu's `w`-rooted definition
fixes a single vertex `w`; hence when `T.weightCenterSet = {w, w'}` (`|W(T)| = 2`), it merges
the entire `w'`-side `T.bridgeReachSet w' w = hT.sector w w'` (including `w'` and all subbranches
attached at `w'`) into the single `w`-branch `hT.sector w w'`. -/
def InSameBranch {T : SimpleGraph V} (hT : T.IsTree) (w u v : V) : Prop :=
  ∃ c : V, T.Adj w c ∧ u ∈ hT.sector w c ∧ v ∈ hT.sector w c

/-- Definitional expansion of `InSameBranch`. -/
theorem inSameBranch_def {T : SimpleGraph V} (hT : T.IsTree) (w u v : V) :
    InSameBranch hT w u v ↔ ∃ c : V, T.Adj w c ∧ u ∈ hT.sector w c ∧ v ∈ hT.sector w c :=
  Iff.rfl

/-- Two vertices `u, v` lie in **different branches** of the `w`-rooted tree `(T, w)` (Liu 2008)
if they belong to sectors `hT.sector w c₁` and `hT.sector w c₂` of distinct neighbors `c₁ ≠ c₂`
of `w`.

When `T.weightCenterSet = {w, w'}` (`|W(T)| = 2`), Liu's `w`-rooted predicate treats the whole
`w'`-side `T.bridgeReachSet w' w = hT.sector w w'` as one branch at `w`, whereas
`SimpleGraph.IsTree.InDifferentBranches` and `SimpleGraph.IsTree.InOppositeBranches` in
`PaperLib.Combinatorics.TreeCentroid.Basic` further decompose vertices on the `w'`-side into
branches attached to `w'`. -/
def InDifferentBranches {T : SimpleGraph V} (hT : T.IsTree) (w u v : V) : Prop :=
  ∃ c₁ c₂ : V, T.Adj w c₁ ∧ T.Adj w c₂ ∧ c₁ ≠ c₂ ∧ u ∈ hT.sector w c₁ ∧ v ∈ hT.sector w c₂

/-- Definitional expansion of `InDifferentBranches`. -/
theorem inDifferentBranches_def {T : SimpleGraph V} (hT : T.IsTree) (w u v : V) :
    InDifferentBranches hT w u v ↔
      ∃ c₁ c₂ : V, T.Adj w c₁ ∧ T.Adj w c₂ ∧ c₁ ≠ c₂ ∧
        u ∈ hT.sector w c₁ ∧ v ∈ hT.sector w c₂ :=
  Iff.rfl

/-- For vertices distinct from `w`, `InDifferentBranches hT w u v ↔ ¬InSameBranch hT w u v`. -/
theorem IsTree.inDifferentBranches_iff_ne_and_not_inSameBranch {T : SimpleGraph V}
    (hT : T.IsTree) {w u v : V} (hu : u ≠ w) (hv : v ≠ w) :
    InDifferentBranches hT w u v ↔ ¬InSameBranch hT w u v := by
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hne, hu₁, hv₂⟩ ⟨c, hc, huc, hvc⟩
    have hc_eq : ∀ {a x}, T.Adj w a → x ∈ hT.sector w a → x ∈ hT.sector w c → a = c := by
      intro a x ha hxa hxc
      by_contra hne'
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        ((IsTree.isChild_root_iff_adj hT).mpr ha)
        ((IsTree.isChild_root_iff_adj hT).mpr hc) hne') hxa hxc
    exact hne ((hc_eq hc₁ hu₁ huc).trans (hc_eq hc₂ hv₂ hvc).symm)
  · intro hnot
    obtain ⟨c₁, ⟨hc₁, hu₁⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child
      (o := w) (u := w) (v := u)).mp ⟨hT.isAncestor_root w u, hu⟩
    obtain ⟨c₂, ⟨hc₂, hv₂⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child
      (o := w) (u := w) (v := v)).mp ⟨hT.isAncestor_root w v, hv⟩
    exact ⟨c₁, c₂, hc₁.adj, hc₂.adj, by rintro rfl; exact hnot ⟨c₁, hc₁.adj, hu₁, hv₂⟩, hu₁, hv₂⟩

/-- If `u` and `v` lie in sectors of distinct children `c₁ ≠ c₂` of `w`, then
`T.dist u v = T.dist u w + T.dist w v`. -/
theorem IsTree.dist_eq_add_of_inDifferentBranches {T : SimpleGraph V} (hT : T.IsTree)
    {w c₁ c₂ u v : V} (hc₁ : hT.IsChild w w c₁) (hc₂ : hT.IsChild w w c₂) (hne : c₁ ≠ c₂)
    (hu : u ∈ hT.sector w c₁) (hv : v ∈ hT.sector w c₂) :
    T.dist u v = T.dist u w + T.dist w v := by
  have hu_br : u ∈ T.bridgeReachSet c₁ w := (hT.bridgeReachSet_eq_sector hc₁.adj).symm ▸ hu
  have hv_br : v ∈ T.bridgeReachSet c₂ w := (hT.bridgeReachSet_eq_sector hc₂.adj).symm ▸ hv
  have hdist := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor
    hc₁.adj hc₂.adj hne hu_br hv_br
  have hu_anc := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hu)
  have hv_anc := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.mem_sector_iff.mp hv)
  have hwc₁ : T.dist w c₁ = 1 := dist_eq_one_iff_adj.mpr hc₁.adj
  have hwc₂ : T.dist w c₂ = 1 := dist_eq_one_iff_adj.mpr hc₂.adj
  rw [dist_comm (u := u) (v := c₁)] at hdist
  rw [dist_comm (u := u) (v := w)]
  omega

/-- If `u ≠ w`, `v ≠ w`, and no neighbor sector at `w` contains both `u` and `v`, then
`T.dist u v = T.dist u w + T.dist w v`. -/
theorem IsTree.dist_eq_add_of_not_inSameBranch {T : SimpleGraph V} (hT : T.IsTree) {w u v : V}
    (hu : u ≠ w) (hv : v ≠ w)
    (hnot : ∀ c : V, T.Adj w c → ¬(u ∈ hT.sector w c ∧ v ∈ hT.sector w c)) :
    T.dist u v = T.dist u w + T.dist w v := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hne, hu₁, hv₂⟩ :=
    (IsTree.inDifferentBranches_iff_ne_and_not_inSameBranch hT hu hv).mpr
      fun ⟨c, hc, h⟩ ↦ hnot c hc h
  exact IsTree.dist_eq_add_of_inDifferentBranches hT ((IsTree.isChild_root_iff_adj hT).mpr hc₁)
    ((IsTree.isChild_root_iff_adj hT).mpr hc₂) hne hu₁ hv₂

/-- When a finite tree has a unique weight center `T.weightCenterSet = {w}`, Liu's `InSameBranch`
coincides with `SimpleGraph.IsTree.InSameBranch`. -/
theorem IsTree.inSameBranch_iff_of_weightCenterSet_eq_singleton [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w}) (u v : V) :
    InSameBranch hT w u v ↔ hT.InSameBranch u v := by
  have hbr_iff : ∀ c : V, hT.IsBranchRoot c ↔ T.Adj w c := fun c ↦ by
    rw [hT.isBranchRoot_def, hw]
    refine ⟨fun ⟨_, w₀, hw₀, hwc⟩ ↦ ?_, fun hwc ↦ ⟨hwc.ne.symm, w, Set.mem_singleton w, hwc⟩⟩
    rw [Set.mem_singleton_iff] at hw₀
    rwa [← hw₀]
  have hset_eq : ∀ {c : V}, T.Adj w c → hT.branchSet c = hT.sector w c := fun {c} hwc ↦ by
    rw [hT.branchSet_def, hT.nearestWeightCenter_eq_of_weightCenterSet_eq_singleton hw c,
      hT.bridgeReachSet_eq_sector hwc]
  rw [inSameBranch_def, hT.inSameBranch_def]
  constructor
  · rintro ⟨c, hwc, hu, hv⟩
    exact ⟨c, (hbr_iff c).mpr hwc, (hset_eq hwc).symm ▸ hu, (hset_eq hwc).symm ▸ hv⟩
  · rintro ⟨c, hc, hu, hv⟩
    have hwc := (hbr_iff c).mp hc
    exact ⟨c, hwc, (hset_eq hwc) ▸ hu, (hset_eq hwc) ▸ hv⟩

/-- When a finite tree has a unique weight center `T.weightCenterSet = {w}`, two non-center
vertices `u ≠ w` and `v ≠ w` lie in different branches iff `hT.commonAncestorLevel u v = 0`. -/
theorem IsTree.inDifferentBranches_iff_commonAncestorLevel_eq_zero [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w})
    {u v : V} (hu : u ≠ w) (hv : v ≠ w) :
    InDifferentBranches hT w u v ↔ hT.commonAncestorLevel u v = 0 := by
  rw [IsTree.inDifferentBranches_iff_ne_and_not_inSameBranch hT hu hv,
    IsTree.inSameBranch_iff_of_weightCenterSet_eq_singleton hT hw u v,
    ← hT.commonAncestorLevel_eq_zero_iff_not_inSameBranch u v]

end Branches

/-! ### 2. Liu's Theorem 2.1 (`eq:lb0`) and Singleton-Center Bounds -/

section LiuTheorem

variable {V : Type*}

/-- Liu's (2008) characterization condition relative to weight center `w`:
strictly increasing labels starting at `0`, consecutive vertices in different `w`-branches
(unless equal to `w`), endpoints `{w, v}` with `T.dist w v = 1`, and exact step increments
`f (u (t + 1)) = f (u t) + T.diam + 1 - T.dist w (u t) - T.dist w (u (t + 1))`. -/
def IsLiuLowerBoundOrder [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (u : Fin (Fintype.card V) ≃ V) (f : V → ℕ) : Prop :=
  ∃ h0 : 0 < Fintype.card V, StrictMono (f ∘ u) ∧ f (u ⟨0, h0⟩) = 0 ∧
    (∀ (t : ℕ) (ht : t + 1 < Fintype.card V), u ⟨t, by omega⟩ = w ∨ u ⟨t + 1, ht⟩ = w ∨
      InDifferentBranches hT w (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)) ∧
    (∃ v : V, T.dist w v = 1 ∧
      ({u ⟨0, h0⟩, u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩} : Set V) = {w, v}) ∧
    (∀ (t : ℕ) (ht : t + 1 < Fintype.card V), f (u ⟨t + 1, ht⟩) =
      f (u ⟨t, by omega⟩) + T.diam + 1 - T.dist w (u ⟨t, by omega⟩) -
        T.dist w (u ⟨t + 1, ht⟩))

/-- Equivalence expansion of `IsLiuLowerBoundOrder`. -/
theorem isLiuLowerBoundOrder_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (u : Fin (Fintype.card V) ≃ V) (f : V → ℕ) :
    IsLiuLowerBoundOrder hT w u f ↔ ∃ h0 : 0 < Fintype.card V,
      StrictMono (f ∘ u) ∧ f (u ⟨0, h0⟩) = 0 ∧
      (∀ (t : ℕ) (ht : t + 1 < Fintype.card V), u ⟨t, by omega⟩ = w ∨ u ⟨t + 1, ht⟩ = w ∨
        InDifferentBranches hT w (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)) ∧
      (∃ v : V, T.dist w v = 1 ∧
        ({u ⟨0, h0⟩, u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩} : Set V) = {w, v}) ∧
      (∀ (t : ℕ) (ht : t + 1 < Fintype.card V), f (u ⟨t + 1, ht⟩) =
        f (u ⟨t, by omega⟩) + T.diam + 1 - T.dist w (u ⟨t, by omega⟩) -
          T.dist w (u ⟨t + 1, ht⟩)) :=
  Iff.rfl

private theorem labelingOfOrder_apply_mk [Fintype V] (T : SimpleGraph V)
    (u : Fin (Fintype.card V) ≃ V) {t : ℕ} (ht : t < Fintype.card V) :
    labelingOfOrder T u (u ⟨t, ht⟩) = labelingValueAtIndex T u t := by
  rw [labelingOfOrder_def]
  exact congrArg (fun k : Fin (Fintype.card V) ↦ labelingValueAtIndex T u k.1)
    (u.symm_apply_apply ⟨t, ht⟩)

private theorem sum_consecutive_add_endpoints [Fintype V] (g : V → ℕ)
    (u : Fin (Fintype.card V) ≃ V) (h0 : 0 < Fintype.card V) :
    (∑ t ∈ Finset.range (Fintype.card V - 1),
      (if h : t + 1 < Fintype.card V then g (u ⟨t, by omega⟩) + g (u ⟨t + 1, h⟩) else 0)) +
      g (u ⟨0, h0⟩) + g (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) =
      2 * ∑ x : V, g x := by
  have htot : ∑ x : V, g x = ∑ t ∈ Finset.range ((Fintype.card V - 1) + 1),
      (if h : t < Fintype.card V then g (u ⟨t, h⟩) else 0) := by
    rw [(Equiv.sum_comp u g).symm, Finset.sum_fin_eq_sum_range,
      congrArg Finset.range (by omega : Fintype.card V = (Fintype.card V - 1) + 1)]
  have h1 := htot
  rw [Finset.sum_range_succ, dite_eq_left (Nat.sub_lt h0 one_pos)] at h1
  have h2 := htot
  rw [Finset.sum_range_succ', dite_eq_left h0] at h2
  have hsum : ∑ t ∈ Finset.range (Fintype.card V - 1),
      (if h : t + 1 < Fintype.card V then g (u ⟨t, by omega⟩) + g (u ⟨t + 1, h⟩) else 0) =
      (∑ t ∈ Finset.range (Fintype.card V - 1),
        (if h : t < Fintype.card V then g (u ⟨t, h⟩) else 0)) +
      (∑ t ∈ Finset.range (Fintype.card V - 1),
        (if h : t + 1 < Fintype.card V then g (u ⟨t + 1, h⟩) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : t + 1 < Fintype.card V := by rw [Finset.mem_range] at ht; omega
    have ht0 : t < Fintype.card V := by omega
    rw [dite_eq_left ht1, dite_eq_left ht0, dite_eq_left ht1]
  omega

private theorem strictMono_labelingOfOrder [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    StrictMono (labelingOfOrder T u ∘ u) := by
  have hb := ((isLowerBoundOrder_def T u).mp hu).2
  have hstep : ∀ t : ℕ, (ht : t + 1 < Fintype.card V) →
      T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) + 1 ≤
        T.diam + centerParity T := fun t ht ↦ by
    have h1 := (isLowerBoundOrderDist_def T u).mp hb ⟨t, by omega⟩ ⟨t + 1, ht⟩
      (Fin.mk_lt_mk.mpr (by omega))
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left ht,
      Nat.add_sub_cancel_left, one_mul] at h1
    have : Nonempty V := ⟨u ⟨t, by omega⟩⟩
    have := T.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
      (u := u ⟨t, by omega⟩) (v := u ⟨t + 1, ht⟩)
    omega
  have hstrict_nat : ∀ i j : ℕ, i < j → j < Fintype.card V →
      labelingValueAtIndex T u i < labelingValueAtIndex T u j := fun i j hij hj ↦ by
    induction j with
    | zero => omega
    | succ m ih =>
      have := hstep m hj
      rw [labelingValueAtIndex_succ T u hj]
      by_cases him : i = m
      · subst him; omega
      · have := ih (by omega) (by omega); omega
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only [Function.comp_apply]
  rw [labelingOfOrder_apply_mk, labelingOfOrder_apply_mk]
  exact hstrict_nat i j hij hj

private theorem liu_forward_pair [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u)
    {w w' : V} (hadj : T.Adj w w') (hW : T.weightCenterSet = {w, w'}) :
    IsLiuLowerBoundOrder hT w u (labelingOfOrder T u) := by
  classical
  have h0 : 0 < Fintype.card V := hT.connected.nonempty.elim fun x ↦ Fintype.card_pos_iff.mpr ⟨x⟩
  have hmono := strictMono_labelingOfOrder hT hu
  have hcp := centerParity_eq_zero_of_weightCenterSet_eq_pair hW hadj.ne
  obtain ⟨ha, hb⟩ := (isLowerBoundOrder_def T u).mp hu
  obtain ⟨_, _, ha2⟩ := (isLowerBoundOrderEndpoints_def T u).mp ha
  have hw_mem : w ∈ T.weightCenterSet := by simp [hW]
  have hw'_mem : w' ∈ T.weightCenterSet := by simp [hW]
  have hside_info : ∀ {a b : V}, hT.nearestWeightCenter a = w →
      hT.nearestWeightCenter b = w' →
      (a = w ∨ InDifferentBranches hT w a b) ∧
        T.dist w a + T.dist w b = T.centroidDist a + T.centroidDist b + 1 := by
    intro a b hna hnb
    have ha_br : a ∈ T.bridgeReachSet w w' :=
      hT.mem_bridgeReachSet_of_nearestWeightCenter_eq hw_mem hw'_mem hadj.ne hna
    have hb_br : b ∈ T.bridgeReachSet w' w :=
      hT.mem_bridgeReachSet_of_nearestWeightCenter_eq hw'_mem hw_mem hadj.ne.symm hnb
    have hbranch : a = w ∨ InDifferentBranches hT w a b := by
      by_cases haw : a = w
      · exact Or.inl haw
      · rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hadj] at ha_br
        rcases Set.mem_insert_iff.mp ha_br with rfl | hmem
        · exact absurd rfl haw
        · simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet,
            Set.mem_singleton_iff] at hmem
          obtain ⟨c₁, ⟨hc₁, hc₁ne⟩, hac₁⟩ := hmem
          exact Or.inr ⟨c₁, w', hc₁, hadj, hc₁ne,
            (hT.bridgeReachSet_eq_sector hc₁).symm ▸ hac₁,
            (hT.bridgeReachSet_eq_sector hadj).symm ▸ hb_br⟩
    have hda : T.dist w a = T.centroidDist a := by
      rw [dist_comm, ← hna, hT.dist_nearestWeightCenter_eq_centroidDist]
    have hdb : T.dist w b = T.centroidDist b + 1 := by
      have hd := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj
        (T.self_mem_bridgeReachSet w w') hb_br
      rw [dist_self, zero_add, dist_comm (u := w') (v := b), ← hnb,
        hT.dist_nearestWeightCenter_eq_centroidDist] at hd
      omega
    exact ⟨hbranch, by omega⟩
  have hopp : ∀ (t : ℕ) (ht : t + 1 < Fintype.card V),
      (hT.nearestWeightCenter (u ⟨t, by omega⟩) = w ∧
        hT.nearestWeightCenter (u ⟨t + 1, ht⟩) = w') ∨
      (hT.nearestWeightCenter (u ⟨t, by omega⟩) = w' ∧
        hT.nearestWeightCenter (u ⟨t + 1, ht⟩) = w) := fun t ht ↦ by
    have hb1 := (isLowerBoundOrderDist_def T u).mp hb ⟨t, by omega⟩ ⟨t + 1, ht⟩
      (Fin.mk_lt_mk.mpr (by omega))
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left ht,
      Nat.add_sub_cancel_left, one_mul, hcp, add_zero] at hb1
    have hdecomp := hT.dist_add_two_mul_commonAncestorLevel
      (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
    have hcross_le := hT.crossesWeightCenterEdge_le_one (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
    have hcross1 : hT.crossesWeightCenterEdge (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩) = 1 := by omega
    have hne := (hT.crossesWeightCenterEdge_eq_one_iff_inOppositeSides _ _).mp hcross1
    rw [hT.inOppositeSides_def] at hne
    have hmem₁ := hT.nearestWeightCenter_mem (u ⟨t, by omega⟩)
    have hmem₂ := hT.nearestWeightCenter_mem (u ⟨t + 1, ht⟩)
    rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂
    rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨h0, hmono, by rw [labelingOfOrder_apply_mk, labelingValueAtIndex_zero], fun t ht ↦ ?_,
    ⟨w', dist_eq_one_iff_adj.mpr hadj, ha2 w w' hadj hW⟩, fun t ht ↦ ?_⟩
  · rcases hopp t ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · rcases (hside_info ht1 ht2).1 with h1 | hdiff
      · exact Or.inl h1
      · exact Or.inr (Or.inr hdiff)
    · rcases (hside_info ht2 ht1).1 with h2 | ⟨c₁, c₂, hc₁, hc₂, hne, hm1, hm2⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨c₂, c₁, hc₂, hc₁, hne.symm, hm2, hm1⟩)
  · have hsum_dist : T.dist w (u ⟨t, by omega⟩) + T.dist w (u ⟨t + 1, ht⟩) =
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) + 1 := by
      rcases hopp t ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact (hside_info ht1 ht2).2
      · have h := (hside_info ht2 ht1).2; omega
    have hlt : labelingOfOrder T u (u ⟨t, by omega⟩) < labelingOfOrder T u (u ⟨t + 1, ht⟩) :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    rw [labelingOfOrder_apply_mk, labelingOfOrder_apply_mk,
      labelingValueAtIndex_succ T u ht, hcp, add_zero] at hlt ⊢
    omega

/-- **Theorem 2.1 (, Liu 2008)**: for any finite nontrivial tree `T`,
`T.radioNumber T.diam = (n - 1)(d + 1) + 1 - 2 w(T)` holds iff for every weight center `w*`
there exist a radio labeling `f` and an ordering `u` satisfying `IsLiuLowerBoundOrder hT w* u f`. -/
theorem IsTree.liu_lowerBound_eq_iff [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.radioNumber T.diam = (Fintype.card V - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight ↔
      ∀ w ∈ T.weightCenterSet, ∃ (u : Fin (Fintype.card V) ≃ V) (f : V → ℕ),
        T.IsRadioLabeling T.diam f ∧ IsLiuLowerBoundOrder hT w u f := by
  classical
  constructor
  · intro hrn w hw
    have : Nonempty V := hT.connected.nonempty
    rw [IsTree.liu_lowerBound_eq_treeRadioLowerBound hT] at hrn
    obtain ⟨u, hu⟩ := (IsTree.radioNumber_eq_treeRadioLowerBound_iff hT).mp hrn
    let f := labelingOfOrder T u
    have hf_rad := (IsTree.isRadioLabeling_of_lowerBoundOrder hT hu).1
    rcases hT.exists_eq_singleton_or_pair_weightCenterSet with
        ⟨w₀, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
    · have hweq : w = w₀ := by rw [hW, Set.mem_singleton_iff] at hw; exact hw
      subst hweq
      have h0 : 0 < Fintype.card V := Fintype.card_pos
      have hmono := strictMono_labelingOfOrder hT hu
      obtain ⟨ha, hb⟩ := (isLowerBoundOrder_def T u).mp hu
      obtain ⟨_, ha1, _⟩ := (isLowerBoundOrderEndpoints_def T u).mp ha
      obtain ⟨hu0, hun⟩ := ha1 w hW
      have hcp := centerParity_eq_one_of_weightCenterSet_eq_singleton hW
      have hlev := centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW
      refine ⟨u, f, hf_rad, h0, hmono, by
        dsimp only [f]; rw [labelingOfOrder_apply_mk, labelingValueAtIndex_zero],
        fun t ht ↦ if htw : u ⟨t, by omega⟩ = w then Or.inl htw else
          if htw1 : u ⟨t + 1, ht⟩ = w then Or.inr (Or.inl htw1) else Or.inr (Or.inr (by
            have hb1 := (isLowerBoundOrderDist_def T u).mp hb ⟨t, by omega⟩ ⟨t + 1, ht⟩
              (Fin.mk_lt_mk.mpr (by omega))
            simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left ht,
              Nat.add_sub_cancel_left, one_mul, hcp] at hb1
            have hdecomp := hT.dist_add_two_mul_commonAncestorLevel
              (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
            have hcross := hT.crossesWeightCenterEdge_eq_zero_of_ncard_eq_one
              (by rw [hW, Set.ncard_singleton]) (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
            exact (IsTree.inDifferentBranches_iff_commonAncestorLevel_eq_zero hT hW
              htw htw1).mpr (by omega))),
        ⟨u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩,
          dist_eq_one_iff_adj.mpr hun, by rw [hu0]⟩, fun t ht ↦ ?_⟩
      dsimp only [f]
      rw [labelingOfOrder_apply_mk, labelingOfOrder_apply_mk,
        labelingValueAtIndex_succ T u ht, hcp, hlev, hlev,
        dist_comm (u := u ⟨t, by omega⟩) (v := w),
        dist_comm (u := u ⟨t + 1, ht⟩) (v := w)]
      omega
    · have hw_cases : w = w₁ ∨ w = w₂ := by
        rw [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hw; exact hw
      rcases hw_cases with rfl | rfl
      · exact ⟨u, f, hf_rad, liu_forward_pair hT hu hadj hW⟩
      · exact ⟨u, f, hf_rad, liu_forward_pair hT hu hadj.symm (by rw [hW, Set.pair_comm])⟩
  · intro hliu
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨w, hw⟩ := T.nonempty_weightCenterSet
    obtain ⟨u, f, hf_rad, h0, hmono, hf0, _, ⟨v, hdv, hpair⟩, hstep⟩ := hliu w hw
    have := IsTree.liu_lowerBound_le_radioNumber hT
    have := radioNumber_le_maxLabel hf_rad
    have hspan := maxLabel_eq_apply_last hmono
    have hsum_step : ∀ m : ℕ, (hm : m < Fintype.card V) →
        f (u ⟨m, hm⟩) + (∑ t ∈ Finset.range m, (if h : t + 1 < Fintype.card V then
          T.dist w (u ⟨t, by omega⟩) + T.dist w (u ⟨t + 1, h⟩) else 0)) =
          f (u ⟨0, h0⟩) + m * (T.diam + 1) := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have := hstep m hm
        have : f (u ⟨m, by omega⟩) < f (u ⟨m + 1, hm⟩) := hmono (Fin.mk_lt_mk.mpr (by omega))
        have := ih (by omega)
        rw [Finset.sum_range_succ, dite_eq_left hm]
        have : (m + 1) * (T.diam + 1) = m * (T.diam + 1) + (T.diam + 1) := by ring
        omega
    have hsum_f := hsum_step (Fintype.card V - 1) (Nat.sub_lt h0 one_pos)
    have hsum_d := sum_consecutive_add_endpoints (fun x ↦ T.dist w x) u h0
    have hw_sum : ∑ x : V, T.dist w x = T.graphWeight := by
      rw [← T.mem_weightCenterSet_iff.mp hw, T.distWeight_def]
    have hne_end : u ⟨0, h0⟩ ≠ u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ := by
      have : 2 ≤ Fintype.card V := Fintype.one_lt_card
      exact u.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ Fintype.card V - 1 by omega))
    have hend_dist : T.dist w (u ⟨0, h0⟩) +
        T.dist w (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) = 1 := by
      rcases (hpair ▸ Set.mem_insert _ _ : u ⟨0, h0⟩ ∈ ({w, v} : Set V)) with h0w | h0v <;>
        rcases (hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _) :
          u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ ∈ ({w, v} : Set V)) with hnw | hnv
      · exact absurd (h0w.trans hnw.symm) hne_end
      · rw [h0w, hnv, dist_self, zero_add, hdv]
      · rw [h0v, hnw, dist_self, add_zero, hdv]
      · exact absurd (h0v.trans hnv.symm) hne_end
    rw [← hspan] at hsum_f
    omega

/-- **Key bound for Theorem 3.2**: if `T` is a finite tree with unique weight center
`T.weightCenterSet = {w}` and `IsLowerBoundOrder T u`, then `2 * T.centroidDist v ≤ T.diam + 1`
for every `v : V`. Only `1 ≤ T.diam` is required, which follows immediately from `T.Adj w (u last)`.
-/
theorem IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w})
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    ∀ v : V, 2 * T.centroidDist v ≤ T.diam + 1 := by
  intro v
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨ha, hb⟩ := (isLowerBoundOrder_def T u).mp hu
  obtain ⟨h0, ha1, -⟩ := (isLowerBoundOrderEndpoints_def T u).mp ha
  obtain ⟨hu0, hun⟩ := ha1 w hw
  have hd1 : 1 ≤ T.diam := by
    have h1 : T.dist w (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) = 1 :=
      dist_eq_one_iff_adj.mpr hun
    have hle := T.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
      (u := w) (v := u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩)
    omega
  have hcp := centerParity_eq_one_of_weightCenterSet_eq_singleton hw
  let k := u.symm v
  have huv : u k = v := u.apply_symm_apply v
  rw [← huv]
  by_cases hk0 : k.1 = 0
  · rw [show k = ⟨0, h0⟩ from Fin.ext hk0, hu0,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw, dist_self]
    omega
  · by_cases hkn : k.1 = Fintype.card V - 1
    · rw [show k = ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ from Fin.ext hkn,
        centroidDist_eq_dist_of_weightCenterSet_eq_singleton hw,
        dist_comm (u := _) (v := w), dist_eq_one_iff_adj.mpr hun]
      omega
    · have hk_lt : k.1 + 1 < Fintype.card V := by have := k.isLt; omega
      let i : Fin (Fintype.card V) := ⟨k.1 - 1, by omega⟩
      let j : Fin (Fintype.card V) := ⟨k.1 + 1, hk_lt⟩
      have hbi := (isLowerBoundOrderDist_def T u).mp hb i j (Fin.mk_lt_mk.mpr (by omega))
      have hIco : Finset.Ico i.1 j.1 = {k.1 - 1, k.1} := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        change k.1 - 1 ≤ m ∧ m < k.1 + 1 ↔ m = k.1 - 1 ∨ m = k.1
        omega
      have hsum_ico : (∑ t ∈ Finset.Ico i.1 j.1, (if h : t + 1 < Fintype.card V then
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) =
          T.centroidDist (u i) + 2 * T.centroidDist (u k) + T.centroidDist (u j) := by
        rw [hIco, Finset.sum_pair (by omega : k.1 - 1 ≠ k.1), dite_eq_left (by omega),
          dite_eq_left hk_lt, show (⟨k.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = k from
            Fin.ext (by change k.1 - 1 + 1 = k.1; omega), Fin.eta k k.isLt,
          show (⟨k.1 - 1, by omega⟩ : Fin (Fintype.card V)) = i from rfl,
          show (⟨k.1 + 1, hk_lt⟩ : Fin (Fintype.card V)) = j from rfl]
        omega
      have hdist := IsTree.dist_le_centroidDist_add_centroidDist_add_one_sub_centerParity hT
        (u i) (u j)
      have hji : j.1 - i.1 = 2 := by change (k.1 + 1) - (k.1 - 1) = 2; omega
      rw [hsum_ico, hji, hcp] at hbi
      rw [hcp] at hdist
      omega

/-- Any finite tree with unique weight center `T.weightCenterSet = {w}` and a lower-bound
ordering `IsLowerBoundOrder T u` has diameter `2 ≤ T.diam`. -/
theorem two_le_diam_of_singleton_weightCenter_of_isLowerBoundOrder [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w})
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    2 ≤ T.diam := by
  classical
  have : Nontrivial V := hu.nontrivial hT
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hne2 : Fintype.card V ≠ 2 := by
    intro hcard2
    have htop : T = ⊤ := by
      ext a b
      refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
      by_contra hnadj
      have hgt : 1 < T.dist a b := hT.connected.one_lt_dist_of_ne_of_not_adj hab hnadj
      set p := hT.uniquePath a b
      have hp : p.IsPath := hT.uniquePath_isPath a b
      have hlen : 1 < p.length := by rw [hT.uniquePath_length_eq_dist]; exact hgt
      set y := p.getVert 1
      have hya : y ≠ a := fun h ↦ by
        have hinj := hp.getVert_injOn (Set.mem_ofPred_eq.mpr (by omega))
          (Set.mem_ofPred_eq.mpr (by omega)) (h.trans p.getVert_zero.symm)
        omega
      have hyb : y ≠ b := fun h ↦ by
        have hinj := hp.getVert_injOn (Set.mem_ofPred_eq.mpr (by omega))
          (Set.mem_ofPred_eq.mpr le_rfl) (h.trans p.getVert_length.symm)
        omega
      have h3 : 2 < Fintype.card V := Fintype.two_lt_card_iff.mpr ⟨a, b, y, hab, hya.symm, hyb.symm⟩
      omega
    rw [htop, SimpleGraph.weightCenterSet_top] at hw
    obtain ⟨x, hxw⟩ := exists_ne w
    exact hxw (Set.mem_singleton_iff.mp (hw ▸ Set.mem_univ x))
  have h3 : 2 < Fintype.card V := by omega
  by_contra hlt
  have hd1 : T.diam ≤ 1 := by omega
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h3
  have hadj : ∀ {x y : V}, x ≠ y → T.Adj x y := fun {x y} hxy ↦ by
    have hpos : 0 < T.dist x y := hT.connected.pos_dist_of_ne hxy
    have hle : T.dist x y ≤ T.diam :=
      T.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
    exact dist_eq_one_iff_adj.mp (by omega)
  exact hT.isAcyclic.cliqueFree_three ({a, b, c} : Finset V)
    (is3Clique_triple_iff.mpr ⟨hadj hab, hadj hac, hadj hbc⟩)

/-- In any lower-bound tree with unique weight center `T.weightCenterSet = {w}`, the total
centroid distance satisfies `2 * T.totalCentroidDist ≤ (Fintype.card V - 1) * (T.diam + 1)`. -/
theorem two_mul_totalCentroidDist_le_of_singleton_lowerBound [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {w : V} (hw : T.weightCenterSet = {w})
    (hrn : T.radioNumber T.diam = treeRadioLowerBound T) :
    2 * T.totalCentroidDist ≤ (Fintype.card V - 1) * (T.diam + 1) := by
  classical
  have : Nontrivial V := IsLowerBoundTree.nontrivial ((isLowerBoundTree_def T).mpr ⟨hT, hrn⟩)
  obtain ⟨u, hu⟩ := (IsTree.radioNumber_eq_treeRadioLowerBound_iff hT).mp hrn
  have h2L := IsLowerBoundOrder.two_mul_centroidDist_le_diam_add_one hT hw hu
  have hw0 : T.centroidDist w = 0 := T.centroidDist_eq_zero_of_mem (by simp [hw])
  calc
    2 * T.totalCentroidDist = ∑ v : V, 2 * T.centroidDist v := by
      rw [T.totalCentroidDist_def, Finset.mul_sum]
    _ = 2 * T.centroidDist w + ∑ v ∈ Finset.univ.erase w, 2 * T.centroidDist v := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ 2 * T.centroidDist v) (Finset.mem_univ w)]
    _ = ∑ v ∈ Finset.univ.erase w, 2 * T.centroidDist v := by rw [hw0, mul_zero, zero_add]
    _ ≤ ∑ _v ∈ Finset.univ.erase w, (T.diam + 1) := Finset.sum_le_sum fun v _ ↦ h2L v
    _ = (Fintype.card V - 1) * (T.diam + 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, smul_eq_mul]

end LiuTheorem

end Papers.arxiv_2303_06432
