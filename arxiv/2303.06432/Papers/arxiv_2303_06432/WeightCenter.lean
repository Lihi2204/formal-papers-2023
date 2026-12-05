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

public import Papers.arxiv_2303_06432.RadioLabeling
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Weight-Center Lower Bound and Bantva–Vaidya–Zhou Characterization

This module formalizes Section 2 (Preliminaries) of Bantva and Vihol, *Some techniques to find
large lower bound trees for the radio number* (`arXiv:2303.06432`), directly on the canonical
`PaperLib` tree-centroid carriers `SimpleGraph.distWeight`, `SimpleGraph.graphWeight`,
`SimpleGraph.weightCenterSet`, `SimpleGraph.centroidDist`, and `SimpleGraph.totalCentroidDist`:

1. **Centroid distance helpers and center parity (`centroidDist_eq_*`, `centerParity`,
   `treeRadioLowerBound`, `IsLowerBoundTree`)**: specialization of `T.centroidDist` and
   `T.totalCentroidDist` to one-center and two-center trees, center indicator `ε(T) ∈ {0, 1}`,
   lower bound `lb(T) = (n - 1)(d + ε(T)) + ε(T) - 2 L(T)`, and `IsLowerBoundTree` (`𝒯_{lb}`).
2. **Bicentral identity and Liu equivalence (`IsTree.two_mul_totalCentroidDist_add_card_eq_of_pair`,
   `IsTree.liu_lowerBound_eq_treeRadioLowerBound`)**: proves `2 L(T) + n = 2 w(T)` when
   `W(T) = {w₁, w₂}` (correcting the source prose sign typo `L(T) = w(T) + n/2`) and shows that
   Liu's `(n - 1)(d + 1) + 1 - 2 w(T)` equals `treeRadioLowerBound T` on every nonempty tree.
3. **Tree lower-bound and characterization theorems (`thm:lb`, `thm:ub`)**:
   - `IsTree.treeRadioLowerBound_le_radioNumber` & `IsTree.liu_lowerBound_le_radioNumber`:
     `lb(T) ≤ T.radioNumber T.diam` for every nontrivial finite tree (`K₁` excluded; see
     `README.md#formalization-notes`).
   - `IsTree.isRadioLabeling_of_lowerBoundOrder` & `IsTree.radioNumber_eq_treeRadioLowerBound_iff`:
     necessary and sufficient ordering conditions `(a)` and `(b)` for `rn(T) = lb(T)` together
     with the explicit optimal radio labeling construction `labelingOfOrder`.

## Main declarations

- `Papers.arxiv_2303_06432.centerParity`, `Papers.arxiv_2303_06432.treeRadioLowerBound`,
  `Papers.arxiv_2303_06432.IsLowerBoundTree`,
  `Papers.arxiv_2303_06432.IsLowerBoundTree.nontrivial`
- `Papers.arxiv_2303_06432.IsTree.two_mul_totalCentroidDist_add_card_eq_of_pair`,
  `Papers.arxiv_2303_06432.IsTree.liu_lowerBound_eq_treeRadioLowerBound`
- `Papers.arxiv_2303_06432.IsTree.treeRadioLowerBound_le_radioNumber`,
  `Papers.arxiv_2303_06432.IsTree.liu_lowerBound_le_radioNumber`
- `Papers.arxiv_2303_06432.IsLowerBoundOrderEndpoints`,
  `Papers.arxiv_2303_06432.IsLowerBoundOrderDist`,
  `Papers.arxiv_2303_06432.IsLowerBoundOrder`,
  `Papers.arxiv_2303_06432.labelingValueAtIndex`,
  `Papers.arxiv_2303_06432.labelingOfOrder`,
  `Papers.arxiv_2303_06432.IsTree.isRadioLabeling_of_lowerBoundOrder`,
  `Papers.arxiv_2303_06432.IsTree.radioNumber_eq_treeRadioLowerBound_iff`

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 2:
  Theorem 2.1, Theorem 2.2, and
  Theorem 2.3.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2303_06432/Errata.lean` for the
`n ≥ 2` (`K₁`) boundary condition on Theorems 2.1–2.2 (`:123, :156`), the sign typo in the
bicentral identity `L(T) = w(T) + n/2` (`:163`), and the `P₃ ∈ 𝒯_{lb}` statement (`:188`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Centroid-Distance Helpers, Center Parity, and Lower Bound -/

section LevelAndLowerBound

variable {V : Type*} [Fintype V]

/-- If `G.weightCenterSet = {w}`, then `w` has strictly smaller distance weight than any `v ≠ w`. -/
theorem distWeight_lt_of_weightCenterSet_eq_singleton {G : SimpleGraph V} {w v : V}
    (hW : G.weightCenterSet = {w}) (hv : v ≠ w) :
    G.distWeight w < G.distWeight v := by
  have hw : G.distWeight w = G.graphWeight := by
    have : w ∈ G.weightCenterSet := by simp [hW]
    exact G.mem_weightCenterSet_iff.mp this
  have hv_not : v ∉ G.weightCenterSet := by simp [hW, hv]
  rw [hw]
  exact G.graphWeight_lt_distWeight_of_notMem hv_not

/-- When `G.weightCenterSet = {w}`, `G.centroidDist v = G.dist v w`. -/
theorem centroidDist_eq_dist_of_weightCenterSet_eq_singleton {G : SimpleGraph V} {w : V}
    (hW : G.weightCenterSet = {w}) (v : V) :
    G.centroidDist v = G.dist v w := by
  rw [G.centroidDist_def, hW]
  have hset : {k : ℕ | ∃ x ∈ ({w} : Set V), G.dist v x = k} = {G.dist v w} := by
    ext k
    simp [eq_comm]
  rw [hset, csInf_singleton]

/-- When `G.weightCenterSet = {w₁, w₂}`, `G.centroidDist v = min (G.dist v w₁) (G.dist v w₂)`. -/
theorem centroidDist_eq_min_of_weightCenterSet_eq_pair {G : SimpleGraph V} {w₁ w₂ : V}
    (hW : G.weightCenterSet = {w₁, w₂}) (v : V) :
    G.centroidDist v = min (G.dist v w₁) (G.dist v w₂) := by
  rw [G.centroidDist_def, hW]
  have hset : {k : ℕ | ∃ x ∈ ({w₁, w₂} : Set V), G.dist v x = k} =
      ({G.dist v w₁, G.dist v w₂} : Set ℕ) := by
    ext k
    simp [eq_comm]
  rw [hset]
  exact le_antisymm
    (le_min (Nat.sInf_le (Set.mem_insert _ _)) (Nat.sInf_le (Set.mem_insert_of_mem _ rfl)))
    (le_csInf (Set.insert_nonempty _ _) (by rintro z (rfl | rfl) <;> simp))

/-- When `G.weightCenterSet = {w}`, `G.totalCentroidDist = G.graphWeight`. -/
theorem totalCentroidDist_eq_graphWeight_of_weightCenterSet_eq_singleton {G : SimpleGraph V} {w : V}
    (hW : G.weightCenterSet = {w}) :
    G.totalCentroidDist = G.graphWeight := by
  rw [G.totalCentroidDist_def]
  simp_rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW]
  have hw : G.distWeight w = G.graphWeight := by
    have : w ∈ G.weightCenterSet := by simp [hW]
    exact G.mem_weightCenterSet_iff.mp this
  rw [← hw, G.distWeight_def]
  exact Finset.sum_congr rfl fun u _ ↦ dist_comm

/-- The **center parity** `ε(G)`, equal to `1` when `G.weightCenterSet` is a subsingleton
(unique weight center for nonempty trees) and `0` otherwise. -/
noncomputable def centerParity (G : SimpleGraph V) : ℕ :=
  by classical exact if G.weightCenterSet.Subsingleton then 1 else 0

/-- Definitional expansion of `centerParity`. -/
theorem centerParity_def (G : SimpleGraph V) [Decidable G.weightCenterSet.Subsingleton] :
    centerParity G = if G.weightCenterSet.Subsingleton then 1 else 0 := by
  classical
  dsimp [centerParity]
  congr 1

/-- When `G.weightCenterSet = {w}`, `centerParity G = 1`. -/
theorem centerParity_eq_one_of_weightCenterSet_eq_singleton {G : SimpleGraph V} {w : V}
    (hW : G.weightCenterSet = {w}) :
    centerParity G = 1 := by
  classical
  simp [centerParity, hW]

/-- When `G.weightCenterSet = {w₁, w₂}` with `w₁ ≠ w₂`, `centerParity G = 0`. -/
theorem centerParity_eq_zero_of_weightCenterSet_eq_pair {G : SimpleGraph V} {w₁ w₂ : V}
    (hW : G.weightCenterSet = {w₁, w₂}) (hne : w₁ ≠ w₂) :
    centerParity G = 0 := by
  classical
  have hnot : ¬G.weightCenterSet.Subsingleton := by
    rw [hW, Set.not_subsingleton_iff]
    exact ⟨w₁, by simp, w₂, by simp, hne⟩
  simp [centerParity, hnot]

/-- Upper bound `centerParity G ≤ 1`. -/
theorem centerParity_le_one (G : SimpleGraph V) : centerParity G ≤ 1 := by
  classical
  dsimp [centerParity]
  split_ifs <;> omega

/-- The Bantva–Vaidya–Zhou tree radio-number lower bound
`lb(G) = (|V| - 1)(diam(G) + ε(G)) + ε(G) - 2 L(G)`. -/
noncomputable def treeRadioLowerBound (G : SimpleGraph V) : ℕ :=
  (Fintype.card V - 1) * (G.diam + centerParity G) + centerParity G - 2 * G.totalCentroidDist

/-- Definitional expansion of `treeRadioLowerBound`. -/
theorem treeRadioLowerBound_def (G : SimpleGraph V) :
    treeRadioLowerBound G =
      (Fintype.card V - 1) * (G.diam + centerParity G) + centerParity G -
        2 * G.totalCentroidDist := by rfl

/-- A finite simple graph `T` is a **lower bound tree** (`T ∈ 𝒯_{lb}`) if `T` is a tree and
`T.radioNumber T.diam = treeRadioLowerBound T`. -/
def IsLowerBoundTree (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ T.radioNumber T.diam = treeRadioLowerBound T

/-- Definitional expansion of `IsLowerBoundTree`. -/
theorem isLowerBoundTree_def (T : SimpleGraph V) :
    IsLowerBoundTree T ↔ T.IsTree ∧ T.radioNumber T.diam = treeRadioLowerBound T := by rfl

/-- Every lower bound tree has at least two vertices (`K₁` fails `0 = 1`). -/
theorem IsLowerBoundTree.nontrivial {T : SimpleGraph V} (h : IsLowerBoundTree T) :
    Nontrivial V := by
  by_contra hnot
  have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
  have : Nonempty V := h.1.connected.nonempty
  let _ : Unique V := ⟨⟨Classical.arbitrary V⟩, fun x ↦ Subsingleton.elim x _⟩
  have hcard : Fintype.card V = 1 := Fintype.card_unique
  have hgw0 : T.graphWeight = 0 := Nat.eq_zero_of_le_zero
    (by simpa using T.graphWeight_le_distWeight (Classical.arbitrary V))
  have hw_univ : T.weightCenterSet = Set.univ := by
    ext v
    simp [T.mem_weightCenterSet_iff, hgw0]
  have hcp : centerParity T = 1 := by
    have hsing : T.weightCenterSet = {Classical.arbitrary V} := by
      ext v
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by rw [hw_univ]; exact Set.mem_univ v⟩
    exact centerParity_eq_one_of_weightCenterSet_eq_singleton hsing
  have htot : T.totalCentroidDist = 0 := by
    rw [T.totalCentroidDist_def]
    exact Finset.sum_eq_zero fun u _ ↦
      T.centroidDist_eq_zero_of_mem (by rw [hw_univ]; exact Set.mem_univ u)
  have hlb : treeRadioLowerBound T = 1 := by
    rw [treeRadioLowerBound_def, hcard, hcp, htot]
    simp
  have hrn : T.radioNumber T.diam = 0 := by
    refine Nat.eq_zero_of_le_zero
      (SimpleGraph.radioNumber_le_iff.mpr ⟨fun _ ↦ 0, ?_, fun _ ↦ le_rfl⟩)
    rw [SimpleGraph.isRadioLabeling_iff]
    intro x y hxy
    exact False.elim (hxy (Subsingleton.elim x y))
  have heq := h.2
  omega

/-- When `W(T) = {w₁, w₂}` with `T.Adj w₁ w₂` in a tree `T`, `2 * L(T) + |V| = 2 * w(T)`. -/
theorem IsTree.two_mul_totalCentroidDist_add_card_eq_of_pair {T : SimpleGraph V} (hT : T.IsTree)
    {w₁ w₂ : V} (hadj : T.Adj w₁ w₂) (hW : T.weightCenterSet = {w₁, w₂}) :
    2 * T.totalCentroidDist + Fintype.card V = 2 * T.graphWeight := by
  classical
  have hbr : T.IsBridge s(w₁, w₂) := hT.isBridge_of_adj hadj
  have hbr' : T.IsBridge s(w₂, w₁) := by rwa [Sym2.eq_swap]
  have hdisj : Disjoint (T.edgeSide w₁ w₂) (T.edgeSide w₂ w₁) := hbr.disjoint_edgeSide
  have hunion : T.edgeSide w₁ w₂ ∪ T.edgeSide w₂ w₁ = Finset.univ := by
    rw [← hbr.compl_edgeSide hT.connected.preconnected, Finset.union_compl]
  have hw1 : T.distWeight w₁ = T.graphWeight := by
    have : w₁ ∈ T.weightCenterSet := by simp [hW]
    exact T.mem_weightCenterSet_iff.mp this
  have hw2 : T.distWeight w₂ = T.graphWeight := by
    have : w₂ ∈ T.weightCenterSet := by simp [hW]
    exact T.mem_weightCenterSet_iff.mp this
  have hstep := hT.distWeight_add_card_edgeSide hadj
  have hcard_eq : (T.edgeSide w₁ w₂).card = (T.edgeSide w₂ w₁).card := by omega
  have hcard_sum := hT.connected.card_edgeSide_add_swap hbr
  have hd12 : ∀ z ∈ T.edgeSide w₁ w₂, T.dist z w₂ = T.dist z w₁ + 1 := fun z hz ↦ by
    have hz' : z ∈ T.bridgeReachSet w₁ w₂ := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hz
    have hdist := hbr.dist_eq_add_one_add_of_adj hadj hz' (T.self_mem_bridgeReachSet w₂ w₁)
    rw [dist_self, add_zero] at hdist
    exact hdist
  have hd21 : ∀ z ∈ T.edgeSide w₂ w₁, T.dist z w₁ = T.dist z w₂ + 1 := fun z hz ↦ by
    have hz' : z ∈ T.bridgeReachSet w₂ w₁ := by simpa [← coe_edgeSide_eq_bridgeReachSet] using hz
    have hdist := hbr'.dist_eq_add_one_add_of_adj hadj.symm hz' (T.self_mem_bridgeReachSet w₁ w₂)
    rw [dist_self, add_zero] at hdist
    exact hdist
  have hsum : T.totalCentroidDist =
      (∑ z ∈ T.edgeSide w₁ w₂, T.centroidDist z) +
        (∑ z ∈ T.edgeSide w₂ w₁, T.centroidDist z) := by
    rw [T.totalCentroidDist_def, ← Finset.sum_union hdisj, hunion]
  have hs1 : ∑ z ∈ T.edgeSide w₁ w₂, T.centroidDist z =
      ∑ z ∈ T.edgeSide w₁ w₂, T.dist z w₁ := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [centroidDist_eq_min_of_weightCenterSet_eq_pair hW, hd12 z hz]
    omega
  have hs2 : ∑ z ∈ T.edgeSide w₂ w₁, T.centroidDist z =
      ∑ z ∈ T.edgeSide w₂ w₁, T.dist z w₂ := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [centroidDist_eq_min_of_weightCenterSet_eq_pair hW, hd21 z hz]
    omega
  have hw1_split : T.distWeight w₁ =
      (∑ z ∈ T.edgeSide w₁ w₂, T.dist z w₁) +
        (∑ z ∈ T.edgeSide w₂ w₁, T.dist z w₂) + (T.edgeSide w₂ w₁).card := by
    have h1 : T.distWeight w₁ =
        (∑ z ∈ T.edgeSide w₁ w₂, T.dist w₁ z) + (∑ z ∈ T.edgeSide w₂ w₁, T.dist w₁ z) := by
      rw [T.distWeight_def, ← Finset.sum_union hdisj, hunion]
    have h1a : ∑ z ∈ T.edgeSide w₁ w₂, T.dist w₁ z = ∑ z ∈ T.edgeSide w₁ w₂, T.dist z w₁ :=
      Finset.sum_congr rfl fun z _ ↦ dist_comm
    have h1b : ∑ z ∈ T.edgeSide w₂ w₁, T.dist w₁ z =
        (∑ z ∈ T.edgeSide w₂ w₁, T.dist z w₂) + (T.edgeSide w₂ w₁).card := by
      have hcongr : ∑ z ∈ T.edgeSide w₂ w₁, T.dist w₁ z =
          ∑ z ∈ T.edgeSide w₂ w₁, (T.dist z w₂ + 1) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [dist_comm, hd21 z hz]
      rw [hcongr, Finset.sum_add_distrib]
      simp
    omega
  omega

/-- Equivalence of Liu's lower bound `(n - 1)(d + 1) + 1 - 2 w(T)` and Bantva–Vaidya–Zhou's
`treeRadioLowerBound T` on any nonempty finite tree `T`. -/
theorem IsTree.liu_lowerBound_eq_treeRadioLowerBound [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (Fintype.card V - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight = treeRadioLowerBound T := by
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
  · rw [treeRadioLowerBound_def, centerParity_eq_one_of_weightCenterSet_eq_singleton hW,
      totalCentroidDist_eq_graphWeight_of_weightCenterSet_eq_singleton hW]
  · rw [treeRadioLowerBound_def, centerParity_eq_zero_of_weightCenterSet_eq_pair hW hne]
    simp only [add_zero]
    have hrel := IsTree.two_mul_totalCentroidDist_add_card_eq_of_pair hT hadj hW
    have hleft : (Fintype.card V - 1) * (T.diam + 1) + 1 =
        (Fintype.card V - 1) * T.diam + Fintype.card V := by
      cases hc : Fintype.card V with
      | zero => exact False.elim (Fintype.card_ne_zero hc)
      | succ m => simp; ring
    omega

/-- Fundamental distance-level upper bound in a tree: for all vertices `u, v`,
`T.dist u v ≤ T.centroidDist u + T.centroidDist v + 1 - centerParity T`. -/
theorem IsTree.dist_le_centroidDist_add_centroidDist_add_one_sub_centerParity
    {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    T.dist u v ≤ T.centroidDist u + T.centroidDist v + 1 - centerParity T := by
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
  · rw [centerParity_eq_one_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW u,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW v]
    have htri : T.dist u v ≤ T.dist u w + T.dist w v := hT.connected.dist_triangle
    rw [dist_comm (u := w) (v := v)] at htri
    omega
  · rw [centerParity_eq_zero_of_weightCenterSet_eq_pair hW hne,
      centroidDist_eq_min_of_weightCenterSet_eq_pair hW u,
      centroidDist_eq_min_of_weightCenterSet_eq_pair hW v]
    have hw12 : T.dist w₁ w₂ = 1 := dist_eq_one_iff_adj.mpr hadj
    have hw21 : T.dist w₂ w₁ = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have h11 : T.dist u v ≤ T.dist u w₁ + T.dist v w₁ + 1 := by
      have := hT.connected.dist_triangle (u := u) (v := w₁) (w := v)
      rw [dist_comm (u := w₁) (v := v)] at this
      omega
    have h12 : T.dist u v ≤ T.dist u w₁ + T.dist v w₂ + 1 := by
      calc
        T.dist u v ≤ T.dist u w₁ + T.dist w₁ v := hT.connected.dist_triangle
        _ ≤ T.dist u w₁ + (T.dist w₁ w₂ + T.dist w₂ v) :=
          Nat.add_le_add_left hT.connected.dist_triangle _
        _ = T.dist u w₁ + T.dist v w₂ + 1 := by rw [hw12, dist_comm (u := w₂) (v := v)]; omega
    have h21 : T.dist u v ≤ T.dist u w₂ + T.dist v w₁ + 1 := by
      calc
        T.dist u v ≤ T.dist u w₂ + T.dist w₂ v := hT.connected.dist_triangle
        _ ≤ T.dist u w₂ + (T.dist w₂ w₁ + T.dist w₁ v) :=
          Nat.add_le_add_left hT.connected.dist_triangle _
        _ = T.dist u w₂ + T.dist v w₁ + 1 := by rw [hw21, dist_comm (u := w₁) (v := v)]; omega
    have h22 : T.dist u v ≤ T.dist u w₂ + T.dist v w₂ + 1 := by
      have := hT.connected.dist_triangle (u := u) (v := w₂) (w := v)
      rw [dist_comm (u := w₂) (v := v)] at this
      omega
    omega

/-- Boundary endpoint centroid-distance lower bound: for any distinct vertices `a ≠ b` in a
tree `T`, `centerParity T ≤ T.centroidDist a + T.centroidDist b`. -/
theorem IsTree.centerParity_le_centroidDist_add_centroidDist {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hab : a ≠ b) :
    centerParity T ≤ T.centroidDist a + T.centroidDist b := by
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, _, hW⟩
  · rw [centerParity_eq_one_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW a,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW b]
    by_cases haw : a = w
    · subst a
      have hpos : 0 < T.dist b w := hT.connected.pos_dist_of_ne hab.symm
      omega
    · have hpos : 0 < T.dist a w := hT.connected.pos_dist_of_ne haw
      omega
  · rw [centerParity_eq_zero_of_weightCenterSet_eq_pair hW hne]
    omega

end LevelAndLowerBound

/-! ### 2. Proof of Theorem 2.2 (Lower Bound) and Theorem 2.3 (Characterization) -/

section TreeCharacterization

variable {V : Type*} [Fintype V]

private theorem sum_centroidDist_consecutive_add_endpoints (T : SimpleGraph V)
    (u : Fin (Fintype.card V) ≃ V) (h0 : 0 < Fintype.card V) :
    (∑ t ∈ Finset.range (Fintype.card V - 1),
      (if h : t + 1 < Fintype.card V then
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) +
      T.centroidDist (u ⟨0, h0⟩) +
      T.centroidDist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) =
      2 * T.totalCentroidDist := by
  have hsplit : ∑ t ∈ Finset.range (Fintype.card V - 1),
      (if h : t + 1 < Fintype.card V then
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0) =
      (∑ t ∈ Finset.range (Fintype.card V - 1),
        (if h : t < Fintype.card V then T.centroidDist (u ⟨t, h⟩) else 0)) +
      (∑ t ∈ Finset.range (Fintype.card V - 1),
        (if h : t + 1 < Fintype.card V then T.centroidDist (u ⟨t + 1, h⟩) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t + 1 < Fintype.card V := by rw [Finset.mem_range] at ht; omega
    rw [dite_eq_left ht', dite_eq_left (by omega : t < Fintype.card V), dite_eq_left ht']
  have htot : T.totalCentroidDist = ∑ i : Fin (Fintype.card V), T.centroidDist (u i) := by
    rw [T.totalCentroidDist_def]
    exact (Equiv.sum_comp u T.centroidDist).symm
  have htot_range : T.totalCentroidDist =
      ∑ t ∈ Finset.range (Fintype.card V),
        (if h : t < Fintype.card V then T.centroidDist (u ⟨t, h⟩) else 0) := by
    rw [htot, Finset.sum_fin_eq_sum_range]
  have hn_eq : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  have h1 : (∑ t ∈ Finset.range (Fintype.card V - 1),
        (if h : t < Fintype.card V then T.centroidDist (u ⟨t, h⟩) else 0)) +
      T.centroidDist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) = T.totalCentroidDist := by
    rw [htot_range, show Finset.range (Fintype.card V) = Finset.range ((Fintype.card V - 1) + 1)
      from congrArg Finset.range hn_eq, Finset.sum_range_succ,
      dite_eq_left (Nat.sub_lt h0 one_pos)]
  have h2 : (∑ t ∈ Finset.range (Fintype.card V - 1),
      (if h : t + 1 < Fintype.card V then T.centroidDist (u ⟨t + 1, h⟩) else 0)) +
      T.centroidDist (u ⟨0, h0⟩) = T.totalCentroidDist := by
    rw [htot_range, show Finset.range (Fintype.card V) = Finset.range ((Fintype.card V - 1) + 1)
      from congrArg Finset.range hn_eq, Finset.sum_range_succ', dite_eq_left h0]
  omega

/-- **Theorem 2.2 (`thm:lb`)**: For every nontrivial finite tree `T`,
`treeRadioLowerBound T ≤ T.radioNumber T.diam`. -/
theorem IsTree.treeRadioLowerBound_le_radioNumber [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    treeRadioLowerBound T ≤ T.radioNumber T.diam := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨f, hf_opt⟩ := exists_isOptimalRadioLabeling T
  obtain ⟨hf, hf_span⟩ := (isOptimalRadioLabeling_def T f).mp hf_opt
  obtain ⟨u, hu_mono⟩ := exists_sorted_equiv_of_isRadioLabeling hT.connected hf
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hstep : ∀ t : ℕ, (ht : t + 1 < Fintype.card V) →
      T.diam + centerParity T ≤
        (f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩)) +
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) := by
    intro t ht
    have hlt_idx : (⟨t, by omega⟩ : Fin (Fintype.card V)) < ⟨t + 1, ht⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hne : u ⟨t, by omega⟩ ≠ u ⟨t + 1, ht⟩ := u.injective.ne (ne_of_lt hlt_idx)
    have hfl : f (u ⟨t, by omega⟩) < f (u ⟨t + 1, ht⟩) := hu_mono hlt_idx
    have hrad := dist_add_natAbs_ge_of_isRadioLabeling hT.connected hf hne
    have hdist := IsTree.dist_le_centroidDist_add_centroidDist_add_one_sub_centerParity hT
      (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
    have hcp := centerParity_le_one T
    have habs : Int.natAbs ((f (u ⟨t, by omega⟩) : ℤ) - (f (u ⟨t + 1, ht⟩) : ℤ)) =
        f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩) := by omega
    omega
  have hsum_step : ∀ m : ℕ, (hm : m < Fintype.card V) →
      m * (T.diam + centerParity T) +
        (∑ t ∈ Finset.range m, (if h : t + 1 < Fintype.card V then
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) ≤
        (f (u ⟨m, hm⟩) - f (u ⟨0, by omega⟩)) +
          2 * (∑ t ∈ Finset.range m, (if h : t + 1 < Fintype.card V then
            T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < Fintype.card V := by omega
      have ih' := ih hm'
      have hs := hstep m hm
      have hfl0 : f (u ⟨0, by omega⟩) ≤ f (u ⟨m, hm'⟩) :=
        hu_mono.monotone (Fin.le_def.mpr (Nat.zero_le m))
      have hfl : f (u ⟨m, hm'⟩) ≤ f (u ⟨m + 1, hm⟩) :=
        (hu_mono (Fin.mk_lt_mk.mpr (by omega : m < m + 1))).le
      rw [Finset.sum_range_succ, dite_eq_left hm]
      have hmul : (m + 1) * (T.diam + centerParity T) =
          m * (T.diam + centerParity T) + (T.diam + centerParity T) := by ring
      omega
  have htel := sum_centroidDist_consecutive_add_endpoints T u (by omega : 0 < Fintype.card V)
  have hmain := hsum_step (Fintype.card V - 1) (by omega)
  have hne_end : u ⟨0, by omega⟩ ≠ u ⟨Fintype.card V - 1, by omega⟩ :=
    u.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ Fintype.card V - 1 by omega))
  have hend := IsTree.centerParity_le_centroidDist_add_centroidDist hT hne_end
  have hspan : f (u ⟨Fintype.card V - 1, by omega⟩) = T.radioNumber T.diam := by
    rw [← hf_span]
    exact (maxLabel_eq_apply_last hu_mono).symm
  have hfl_end : f (u ⟨0, by omega⟩) ≤ f (u ⟨Fintype.card V - 1, by omega⟩) :=
    hu_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
  rw [treeRadioLowerBound_def]
  omega

/-- **Theorem 2.1 (`eq:lb0`)**: Liu's lower bound
`(n - 1)(d + 1) + 1 - 2 w(T) ≤ T.radioNumber T.diam` for every nontrivial finite tree `T`. -/
theorem IsTree.liu_lowerBound_le_radioNumber [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    (Fintype.card V - 1) * (T.diam + 1) + 1 - 2 * T.graphWeight ≤ T.radioNumber T.diam := by
  have : Nonempty V := hT.connected.nonempty
  rw [IsTree.liu_lowerBound_eq_treeRadioLowerBound hT]
  exact IsTree.treeRadioLowerBound_le_radioNumber hT

/-- Condition `(a)` of Theorem 2.3 on a linear ordering `u : Fin n ≃ V`:
- when `W(T) = {w}`, `u 0 = w` and `T.Adj w (u (n - 1))`;
- when `W(T) = {w₁, w₂}`, `{u 0, u (n - 1)} = {w₁, w₂}`. -/
def IsLowerBoundOrderEndpoints (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) : Prop :=
  ∃ (h0 : 0 < Fintype.card V),
    (∀ w : V, T.weightCenterSet = {w} →
      u ⟨0, h0⟩ = w ∧ T.Adj w (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩)) ∧
    (∀ w₁ w₂ : V, T.Adj w₁ w₂ → T.weightCenterSet = {w₁, w₂} →
      ({u ⟨0, h0⟩, u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩} : Set V) = {w₁, w₂})

/-- Definitional expansion of `IsLowerBoundOrderEndpoints`. -/
theorem isLowerBoundOrderEndpoints_def (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) :
    IsLowerBoundOrderEndpoints T u ↔
      ∃ (h0 : 0 < Fintype.card V),
        (∀ w : V, T.weightCenterSet = {w} →
          u ⟨0, h0⟩ = w ∧ T.Adj w (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩)) ∧
        (∀ w₁ w₂ : V, T.Adj w₁ w₂ → T.weightCenterSet = {w₁, w₂} →
          ({u ⟨0, h0⟩, u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩} : Set V) = {w₁, w₂}) := by
  rfl

/-- Condition `(b)` of Theorem 2.3 on a linear ordering `u : Fin n ≃ V`:
for all `0 ≤ i < j ≤ n - 1`,
`∑_{t = i}^{j - 1} (L_T(u_t) + L_T(u_{t+1})) + (d + 1) ≤ d_T(u_i, u_j) + (j - i)(d + ε(T))`. -/
noncomputable def IsLowerBoundOrderDist (T : SimpleGraph V)
    (u : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i j : Fin (Fintype.card V), i < j →
    (∑ t ∈ Finset.Ico i.1 j.1,
      (if h : t + 1 < Fintype.card V then
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩)
      else 0)) + (T.diam + 1) ≤
      T.dist (u i) (u j) + (j.1 - i.1) * (T.diam + centerParity T)

/-- Definitional expansion of `IsLowerBoundOrderDist`. -/
theorem isLowerBoundOrderDist_def (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) :
    IsLowerBoundOrderDist T u ↔
      ∀ i j : Fin (Fintype.card V), i < j →
        (∑ t ∈ Finset.Ico i.1 j.1,
          (if h : t + 1 < Fintype.card V then
            T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩)
          else 0)) + (T.diam + 1) ≤
          T.dist (u i) (u j) + (j.1 - i.1) * (T.diam + centerParity T) := by rfl

/-- Combined condition of Theorem 2.3 for a linear ordering `u : Fin n ≃ V`. -/
def IsLowerBoundOrder (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) : Prop :=
  IsLowerBoundOrderEndpoints T u ∧ IsLowerBoundOrderDist T u

/-- Definitional expansion of `IsLowerBoundOrder`. -/
theorem isLowerBoundOrder_def (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) :
    IsLowerBoundOrder T u ↔ IsLowerBoundOrderEndpoints T u ∧ IsLowerBoundOrderDist T u := by rfl

/-- Any tree admitting a lower-bound ordering is nontrivial. -/
theorem IsLowerBoundOrder.nontrivial {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) : Nontrivial V := by
  obtain ⟨h0, ha1, -⟩ := hu.1
  have : Nonempty V := Fintype.card_pos_iff.mp h0
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, _, _⟩
  · exact ⟨⟨w, u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩, (ha1 w hW).2.ne⟩⟩
  · exact ⟨⟨w₁, w₂, hne⟩⟩

/-- The explicit labeling `f` constructed from a vertex ordering `u : Fin n ≃ V` via equations
`\eqref{eq:f0}` and `\eqref{eq:f}`: `f(u₀) = 0` and
`f(u_{t+1}) = f(u_t) + (d + ε(T)) - L_T(u_t) - L_T(u_{t+1})`. -/
noncomputable def labelingValueAtIndex (T : SimpleGraph V)
    (u : Fin (Fintype.card V) ≃ V) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if h : t + 1 < Fintype.card V then
      labelingValueAtIndex T u t + (T.diam + centerParity T) -
        (T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩))
    else 0

/-- The vertex labeling `f : V → ℕ` induced by `labelingValueAtIndex T u` along `u : Fin n ≃ V`. -/
noncomputable def labelingOfOrder (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) (v : V) : ℕ :=
  labelingValueAtIndex T u (u.symm v).1

/-- Definitional expansion of `labelingOfOrder`. -/
theorem labelingOfOrder_def (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) (v : V) :
    labelingOfOrder T u v = labelingValueAtIndex T u (u.symm v).1 := by rfl

theorem labelingValueAtIndex_zero (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V) :
    labelingValueAtIndex T u 0 = 0 := by rfl

theorem labelingValueAtIndex_succ (T : SimpleGraph V) (u : Fin (Fintype.card V) ≃ V)
    {t : ℕ} (ht : t + 1 < Fintype.card V) :
    labelingValueAtIndex T u (t + 1) =
      labelingValueAtIndex T u t + (T.diam + centerParity T) -
        (T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩)) := by
  simp [labelingValueAtIndex, dite_eq_left ht]

private theorem IsLowerBoundOrderDist.level_pair_le {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hb : IsLowerBoundOrderDist T u)
    {t : ℕ} (ht : t + 1 < Fintype.card V) :
    T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) + 1 ≤
      T.diam + centerParity T := by
  have h1 := (isLowerBoundOrderDist_def T u).mp hb ⟨t, by omega⟩ ⟨t + 1, ht⟩
    (Fin.mk_lt_mk.mpr (by omega))
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, dite_eq_left ht,
    Nat.add_sub_cancel_left, one_mul] at h1
  have : Nonempty V := ⟨u ⟨t, by omega⟩⟩
  have hd : T.dist (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩) ≤ T.diam :=
    T.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected)
  omega

private theorem labelingValueAtIndex_diff {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hb : IsLowerBoundOrderDist T u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < Fintype.card V) :
    labelingValueAtIndex T u j +
      (∑ t ∈ Finset.Ico i j, (if h : t + 1 < Fintype.card V then
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) =
      labelingValueAtIndex T u i + (j - i) * (T.diam + centerParity T) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'
      simp
    · have hij_le : i ≤ j := by omega
      have ih' := ih hij_le (by omega)
      have hstep := hb.level_pair_le hT hj
      rw [Finset.sum_Ico_succ_top hij_le, dite_eq_left hj, labelingValueAtIndex_succ T u hj]
      have hmul : (j + 1 - i) * (T.diam + centerParity T) =
          (j - i) * (T.diam + centerParity T) + (T.diam + centerParity T) := by
        have : j + 1 - i = (j - i) + 1 := by omega
        rw [this]
        ring
      omega

private theorem IsLowerBoundOrderEndpoints.level_sum_eq {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (ha : IsLowerBoundOrderEndpoints T u) :
    ∃ h0 : 0 < Fintype.card V,
      T.centroidDist (u ⟨0, h0⟩) +
        T.centroidDist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) =
        centerParity T := by
  obtain ⟨h0, ha1, ha2⟩ := (isLowerBoundOrderEndpoints_def T u).mp ha
  refine ⟨h0, ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp h0
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
  · obtain ⟨hu0, hun⟩ := ha1 w hW
    rw [centerParity_eq_one_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW, hu0, dist_self, zero_add,
      dist_comm]
    exact dist_eq_one_iff_adj.mpr hun
  · have hpair := ha2 w₁ w₂ hadj hW
    rw [centerParity_eq_zero_of_weightCenterSet_eq_pair hW hne]
    have hmem0 : u ⟨0, h0⟩ ∈ ({w₁, w₂} : Set V) := by
      rw [← hpair]
      simp
    have hmemn : u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ ∈ ({w₁, w₂} : Set V) := by
      rw [← hpair]
      simp
    have hlev : ∀ x ∈ ({w₁, w₂} : Set V), T.centroidDist x = 0 := by
      rintro x (rfl | rfl) <;> simp [centroidDist_eq_min_of_weightCenterSet_eq_pair hW]
    rw [hlev _ hmem0, hlev _ hmemn]

/-- **Theorem 2.3 (`thm:ub`, sufficiency)**: If a linear ordering `u : Fin n ≃ V` satisfies
`IsLowerBoundOrder T u`, then `labelingOfOrder T u` is an optimal radio labeling of `T`,
`maxLabel (labelingOfOrder T u) = treeRadioLowerBound T`, and
`T.radioNumber T.diam = treeRadioLowerBound T`. -/
theorem IsTree.isRadioLabeling_of_lowerBoundOrder {T : SimpleGraph V} (hT : T.IsTree)
    {u : Fin (Fintype.card V) ≃ V} (hu : IsLowerBoundOrder T u) :
    T.IsRadioLabeling T.diam (labelingOfOrder T u) ∧
      maxLabel (labelingOfOrder T u) = treeRadioLowerBound T ∧
      T.radioNumber T.diam = treeRadioLowerBound T := by
  have : Nontrivial V := hu.nontrivial hT
  obtain ⟨ha, hb⟩ := (isLowerBoundOrder_def T u).mp hu
  obtain ⟨h0, hend⟩ := ha.level_sum_eq hT
  have : Nonempty V := Fintype.card_pos_iff.mp h0
  have hstrict_nat : ∀ i j : ℕ, i < j → j < Fintype.card V →
      labelingValueAtIndex T u i < labelingValueAtIndex T u j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ m ih =>
      have hstep := hb.level_pair_le hT hj
      rw [labelingValueAtIndex_succ T u hj]
      by_cases him : i = m
      · subst him
        omega
      · have ih' := ih (by omega) (by omega)
        omega
  have hstrict : StrictMono
      (labelingValueAtIndex T u ∘ (Fin.val : Fin (Fintype.card V) → ℕ)) :=
    fun i j hij ↦ hstrict_nat i.1 j.1 hij j.isLt
  have hstrict_v : StrictMono (labelingOfOrder T u ∘ u) := by
    intro i j hij
    simp only [Function.comp_apply, labelingOfOrder_def, Equiv.symm_apply_apply]
    exact hstrict hij
  have hrad : T.IsRadioLabeling T.diam (labelingOfOrder T u) := by
    rw [isRadioLabeling_diam_iff_dist hT.connected]
    intro x y hxy
    have hne_idx : u.symm x ≠ u.symm y := u.symm.injective.ne hxy
    suffices hord : ∀ i j : Fin (Fintype.card V), i < j →
        T.diam + 1 ≤ T.dist (u i) (u j) +
          Int.natAbs ((labelingOfOrder T u (u i) : ℤ) - (labelingOfOrder T u (u j) : ℤ)) by
      have habs_symm : ∀ a b : ℕ,
          Int.natAbs ((a : ℤ) - (b : ℤ)) = Int.natAbs ((b : ℤ) - (a : ℤ)) := fun a b ↦ by omega
      rcases lt_trichotomy (u.symm x) (u.symm y) with hlt | heq | hgt
      · simpa using hord (u.symm x) (u.symm y) hlt
      · exact absurd heq hne_idx
      · rw [dist_comm, habs_symm]
        simpa using hord (u.symm y) (u.symm x) hgt
    intro i j hij
    simp only [labelingOfOrder_def, Equiv.symm_apply_apply]
    have hfl : labelingValueAtIndex T u i.1 < labelingValueAtIndex T u j.1 := hstrict hij
    have habs : Int.natAbs ((labelingValueAtIndex T u i.1 : ℤ) -
        (labelingValueAtIndex T u j.1 : ℤ)) =
        labelingValueAtIndex T u j.1 - labelingValueAtIndex T u i.1 := by omega
    rw [habs]
    have hdiff := labelingValueAtIndex_diff hT hb (Nat.le_of_lt hij) j.isLt
    have hdist := (isLowerBoundOrderDist_def T u).mp hb i j hij
    omega
  have hspan_last := maxLabel_eq_apply_last hstrict_v
  simp only [labelingOfOrder_def, Equiv.symm_apply_apply] at hspan_last
  have htot_ico :
      (∑ t ∈ Finset.Ico 0 (Fintype.card V - 1), (if h : t + 1 < Fintype.card V then
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) +
      (T.centroidDist (u ⟨0, h0⟩) +
        T.centroidDist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩)) =
      2 * T.totalCentroidDist := by
    rw [Nat.Ico_zero_eq_range, ← add_assoc]
    exact sum_centroidDist_consecutive_add_endpoints T u h0
  have hdiff_full := labelingValueAtIndex_diff hT hb (Nat.zero_le (Fintype.card V - 1))
    (Nat.sub_lt h0 one_pos)
  rw [labelingValueAtIndex_zero, zero_add, Nat.sub_zero] at hdiff_full
  have hspan_eq : maxLabel (labelingOfOrder T u) = treeRadioLowerBound T := by
    rw [hspan_last, treeRadioLowerBound_def]
    omega
  have hrn_eq : T.radioNumber T.diam = treeRadioLowerBound T :=
    le_antisymm (hspan_eq ▸ radioNumber_le_maxLabel hrad)
      (IsTree.treeRadioLowerBound_le_radioNumber hT)
  exact ⟨hrad, hspan_eq, hrn_eq⟩

/-- **Theorem 2.3 (`thm:ub`, full iff characterization)**: A nontrivial finite tree `T` achieves
`T.radioNumber T.diam = treeRadioLowerBound T` if and only if there exists a linear ordering
`u : Fin (Fintype.card V) ≃ V` satisfying `IsLowerBoundOrder T u`. -/
theorem IsTree.radioNumber_eq_treeRadioLowerBound_iff [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.radioNumber T.diam = treeRadioLowerBound T ↔
      ∃ u : Fin (Fintype.card V) ≃ V, IsLowerBoundOrder T u := by
  refine ⟨fun hrn ↦ ?_, fun ⟨u, hu⟩ ↦ (IsTree.isRadioLabeling_of_lowerBoundOrder hT hu).2.2⟩
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨f, hf_opt⟩ := exists_isOptimalRadioLabeling T
  obtain ⟨hf, hf_span⟩ := (isOptimalRadioLabeling_def T f).mp hf_opt
  have hspan_f : maxLabel f = treeRadioLowerBound T := hf_span.trans hrn
  obtain ⟨u, hu_mono⟩ := exists_sorted_equiv_of_isRadioLabeling hT.connected hf
  have h0 : 0 < Fintype.card V := Fintype.card_pos
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hf0 : f (u ⟨0, h0⟩) = 0 := by
    obtain ⟨v₀, hv₀⟩ := hf_opt.exists_apply_eq_zero
    by_contra hne0
    have hlt : (⟨0, h0⟩ : Fin (Fintype.card V)) < u.symm v₀ :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne0 (by
        have hidx : (⟨0, h0⟩ : Fin (Fintype.card V)) = u.symm v₀ := Fin.ext h.symm
        rw [hidx, Equiv.apply_symm_apply, hv₀]))
    have hmono := hu_mono hlt
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hv₀] at hmono
    omega
  have hfn : f (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) = treeRadioLowerBound T := by
    rw [← hspan_f]
    exact (maxLabel_eq_apply_last hu_mono).symm
  have hpos_span : 0 < treeRadioLowerBound T := by
    rw [← hfn]
    calc
      0 = f (u ⟨0, h0⟩) := hf0.symm
      _ < f (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) :=
        hu_mono (Fin.lt_def.mpr (by simp; omega))
  have hstep : ∀ t : ℕ, (ht : t + 1 < Fintype.card V) →
      T.diam + centerParity T ≤
        (f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩)) +
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) := by
    intro t ht
    have hlt_idx : (⟨t, by omega⟩ : Fin (Fintype.card V)) < ⟨t + 1, ht⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hne : u ⟨t, by omega⟩ ≠ u ⟨t + 1, ht⟩ := u.injective.ne (ne_of_lt hlt_idx)
    have hfl : f (u ⟨t, by omega⟩) < f (u ⟨t + 1, ht⟩) := hu_mono hlt_idx
    have hrad := dist_add_natAbs_ge_of_isRadioLabeling hT.connected hf hne
    have hdist := IsTree.dist_le_centroidDist_add_centroidDist_add_one_sub_centerParity hT
      (u ⟨t, by omega⟩) (u ⟨t + 1, ht⟩)
    have hcp := centerParity_le_one T
    have habs : Int.natAbs ((f (u ⟨t, by omega⟩) : ℤ) - (f (u ⟨t + 1, ht⟩) : ℤ)) =
        f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩) := by omega
    omega
  have hsum_step : ∀ m : ℕ, (hm : m < Fintype.card V) →
      m * (T.diam + centerParity T) ≤
        (f (u ⟨m, hm⟩) - f (u ⟨0, h0⟩)) +
          (∑ t ∈ Finset.range m, (if h : t + 1 < Fintype.card V then
            T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < Fintype.card V := by omega
      have ih' := ih hm'
      have hs := hstep m hm
      have hfl0 : f (u ⟨0, h0⟩) ≤ f (u ⟨m, hm'⟩) :=
        hu_mono.monotone (Fin.le_def.mpr (Nat.zero_le m))
      have hfl : f (u ⟨m, hm'⟩) ≤ f (u ⟨m + 1, hm⟩) :=
        (hu_mono (Fin.mk_lt_mk.mpr (by omega : m < m + 1))).le
      rw [Finset.sum_range_succ, dite_eq_left hm]
      have hmul : (m + 1) * (T.diam + centerParity T) =
          m * (T.diam + centerParity T) + (T.diam + centerParity T) := by ring
      omega
  have htel := sum_centroidDist_consecutive_add_endpoints T u h0
  have hne_end : u ⟨0, h0⟩ ≠ u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ :=
    u.injective.ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ Fintype.card V - 1 by omega))
  have hend_ge := IsTree.centerParity_le_centroidDist_add_centroidDist hT hne_end
  have hfull := hsum_step (Fintype.card V - 1) (Nat.sub_lt h0 one_pos)
  rw [hf0, hfn, Nat.sub_zero, treeRadioLowerBound_def] at hfull
  rw [treeRadioLowerBound_def] at hpos_span
  have hend_eq : T.centroidDist (u ⟨0, h0⟩) +
      T.centroidDist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) = centerParity T := by
    omega
  have hstep_eq : ∀ t : ℕ, (ht : t + 1 < Fintype.card V) →
      (f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩)) +
        T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) =
        T.diam + centerParity T := by
    intro t ht
    by_contra hneq
    have hgt : T.diam + centerParity T + 1 ≤
        (f (u ⟨t + 1, ht⟩) - f (u ⟨t, by omega⟩)) +
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, ht⟩) := by
      have := hstep t ht; omega
    have hsum_gt : ∀ m : ℕ, (hm : m < Fintype.card V) → t + 1 ≤ m →
        m * (T.diam + centerParity T) + 1 ≤
          (f (u ⟨m, hm⟩) - f (u ⟨0, h0⟩)) +
            (∑ s ∈ Finset.range m, (if h : s + 1 < Fintype.card V then
              T.centroidDist (u ⟨s, by omega⟩) + T.centroidDist (u ⟨s + 1, h⟩) else 0)) := by
      intro m hm htm
      induction m with
      | zero => omega
      | succ m ih =>
        have hfl : f (u ⟨m, by omega⟩) ≤ f (u ⟨m + 1, hm⟩) :=
          (hu_mono (Fin.mk_lt_mk.mpr (by omega : m < m + 1))).le
        have hfl0 : f (u ⟨0, h0⟩) ≤ f (u ⟨m, by omega⟩) :=
          hu_mono.monotone (Fin.le_def.mpr (Nat.zero_le m))
        rw [Finset.sum_range_succ, dite_eq_left hm]
        have hmul : (m + 1) * (T.diam + centerParity T) =
            m * (T.diam + centerParity T) + (T.diam + centerParity T) := by ring
        by_cases htm' : t + 1 ≤ m
        · have ih' := ih (by omega) htm'
          have hs := hstep m hm
          omega
        · have hmeq : m = t := by omega
          subst hmeq
          have ih0 := hsum_step m (by omega)
          omega
    have hcontra := hsum_gt (Fintype.card V - 1) (Nat.sub_lt h0 one_pos) (by omega)
    rw [hf0, hfn, Nat.sub_zero, treeRadioLowerBound_def] at hcontra
    omega
  have hb_u : IsLowerBoundOrderDist T u := by
    rw [isLowerBoundOrderDist_def]
    intro i j hij
    have htel_ij : ∀ m : ℕ, i.1 ≤ m → (hm : m < Fintype.card V) →
        (∑ t ∈ Finset.Ico i.1 m, (if h : t + 1 < Fintype.card V then
          T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) +
        (f (u ⟨m, hm⟩) - f (u i)) =
        (m - i.1) * (T.diam + centerParity T) := by
      intro m him hm
      induction m with
      | zero =>
        have hi0 : i.1 = 0 := by omega
        have hi_eq : i = ⟨0, h0⟩ := Fin.ext hi0
        subst hi_eq
        simp
      | succ m ih =>
        by_cases him' : i.1 = m + 1
        · have hi_eq : i = ⟨m + 1, hm⟩ := Fin.ext him'
          subst hi_eq
          simp
        · have ih' := ih (by omega) (by omega)
          have hfl1 : f (u i) ≤ f (u ⟨m, by omega⟩) :=
            hu_mono.monotone (Fin.le_def.mpr (show i.1 ≤ m by omega))
          have hfl2 : f (u ⟨m, by omega⟩) ≤ f (u ⟨m + 1, hm⟩) :=
            (hu_mono (Fin.mk_lt_mk.mpr (by omega : m < m + 1))).le
          have hs := hstep_eq m hm
          rw [Finset.sum_Ico_succ_top (by omega : i.1 ≤ m), dite_eq_left hm]
          have hmul : (m + 1 - i.1) * (T.diam + centerParity T) =
              (m - i.1) * (T.diam + centerParity T) + (T.diam + centerParity T) := by
            have : m + 1 - i.1 = (m - i.1) + 1 := by omega
            rw [this]
            ring
          omega
    have htel_j := htel_ij j.1 (Nat.le_of_lt hij) j.isLt
    have hj_eta : (⟨j.1, j.isLt⟩ : Fin (Fintype.card V)) = j := Fin.eta j j.isLt
    rw [hj_eta] at htel_j
    have hrad := dist_add_natAbs_ge_of_isRadioLabeling hT.connected hf
      (u.injective.ne (ne_of_lt hij))
    have hfl : f (u i) < f (u j) := hu_mono hij
    have habs : Int.natAbs ((f (u i) : ℤ) - (f (u j) : ℤ)) = f (u j) - f (u i) := by omega
    omega
  rcases hT.exists_eq_singleton_or_pair_weightCenterSet with ⟨w, hW⟩ | ⟨w₁, w₂, hne, hadj, hW⟩
  · rw [centerParity_eq_one_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW,
      centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW] at hend_eq
    have hpair_ne : ∀ w' : V, T.weightCenterSet = {w'} → w' = w := by
      intro w' hW'
      have : w' ∈ T.weightCenterSet := by simp [hW']
      rw [hW, Set.mem_singleton_iff] at this
      exact this
    have hnot_pair : ∀ a b : V, T.Adj a b → T.weightCenterSet ≠ {a, b} := by
      intro a b hab hW'
      have ha_mem : a ∈ T.weightCenterSet := by simp [hW']
      have hb_mem : b ∈ T.weightCenterSet := by simp [hW']
      rw [hW, Set.mem_singleton_iff] at ha_mem hb_mem
      exact hab.ne (ha_mem.trans hb_mem.symm)
    by_cases hu0 : u ⟨0, h0⟩ = w
    · refine ⟨u, (isLowerBoundOrder_def T u).mpr ⟨(isLowerBoundOrderEndpoints_def T u).mpr
          ⟨h0, fun w' hW' ↦ ?_, fun a b hab hW' ↦ absurd hW' (hnot_pair a b hab)⟩, hb_u⟩⟩
      rw [hpair_ne w' hW']
      have hdist1 : T.dist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) w = 1 := by
        rw [hu0, dist_self] at hend_eq
        omega
      rw [dist_comm] at hdist1
      exact ⟨hu0, dist_eq_one_iff_adj.mp hdist1⟩
    · have hun_eq : u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ = w := by
        have hpos0 : 0 < T.dist (u ⟨0, h0⟩) w := hT.connected.pos_dist_of_ne hu0
        have hdn0 : T.dist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) w = 0 := by omega
        exact hT.connected.dist_eq_zero_iff.mp hdn0
      let u' : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans u
      have hu'0 : u' ⟨0, h0⟩ = w := by
        have hrev0 : Fin.revPerm (0 : Fin (Fintype.card V)) =
            ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ := by
          ext; simp [Fin.rev]
        dsimp [u']
        rw [hrev0]
        exact hun_eq
      have hu'n : u' ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ = u ⟨0, h0⟩ := by
        have hrevn : Fin.revPerm ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ =
            (0 : Fin (Fintype.card V)) := by
          ext; simp [Fin.rev]; omega
        dsimp [u']
        rw [hrevn]
      have hadj' : T.Adj w (u' ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) := by
        rw [hu'n]
        have hdist1 : T.dist (u ⟨0, h0⟩) w = 1 := by
          rw [hun_eq, dist_self] at hend_eq
          omega
        rw [dist_comm] at hdist1
        exact dist_eq_one_iff_adj.mp hdist1
      refine ⟨u', (isLowerBoundOrder_def T u').mpr ⟨(isLowerBoundOrderEndpoints_def T u').mpr
          ⟨h0, fun w' hW' ↦ ?_, fun a b hab hW' ↦ absurd hW' (hnot_pair a b hab)⟩, ?_⟩⟩
      · rw [hpair_ne w' hW']
        exact ⟨hu'0, hadj'⟩
      · rw [isLowerBoundOrderDist_def]
        intro i j hij
        have hrev_lt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
        have hdist_rev := (isLowerBoundOrderDist_def T u).mp hb_u j.rev i.rev hrev_lt
        have hsum_rev :
            (∑ t ∈ Finset.Ico i.1 j.1, (if h : t + 1 < Fintype.card V then
              T.centroidDist (u' ⟨t, by omega⟩) + T.centroidDist (u' ⟨t + 1, h⟩) else 0)) =
            (∑ t ∈ Finset.Ico j.rev.1 i.rev.1, (if h : t + 1 < Fintype.card V then
              T.centroidDist (u ⟨t, by omega⟩) + T.centroidDist (u ⟨t + 1, h⟩) else 0)) := by
          refine Finset.sum_bij (fun t ht ↦ Fintype.card V - 2 - t) ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_Ico] at ht ⊢
            simp only [Fin.val_rev]
            have := j.isLt
            omega
          · intro t₁ ht₁ t₂ ht₂ heq
            rw [Finset.mem_Ico] at ht₁ ht₂
            have := j.isLt
            omega
          · intro s hs
            rw [Finset.mem_Ico] at hs
            simp only [Fin.val_rev] at hs
            have := j.isLt
            refine ⟨Fintype.card V - 2 - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro t ht
            rw [Finset.mem_Ico] at ht
            have := j.isLt
            rw [dite_eq_left (by omega : t + 1 < Fintype.card V),
              dite_eq_left (by omega : Fintype.card V - 2 - t + 1 < Fintype.card V)]
            have ha_eq : u' ⟨t, by omega⟩ = u ⟨Fintype.card V - 2 - t + 1, by omega⟩ := by
              simp only [u', Equiv.trans_apply, Fin.revPerm_apply]
              congr 1
              ext
              simp only [Fin.val_rev]
              omega
            have hb_eq : u' ⟨t + 1, by omega⟩ = u ⟨Fintype.card V - 2 - t, by omega⟩ := by
              simp only [u', Equiv.trans_apply, Fin.revPerm_apply]
              congr 1
              ext
              simp only [Fin.val_rev]
              omega
            rw [ha_eq, hb_eq, add_comm]
        have hlen_rev : i.rev.1 - j.rev.1 = j.1 - i.1 := by
          simp only [Fin.val_rev]
          have := j.isLt
          omega
        have hu'_i : u' i = u i.rev := rfl
        have hu'_j : u' j = u j.rev := rfl
        rw [hsum_rev, hu'_i, hu'_j, dist_comm, ← hlen_rev]
        exact hdist_rev
  · rw [centerParity_eq_zero_of_weightCenterSet_eq_pair hW hne,
      centroidDist_eq_min_of_weightCenterSet_eq_pair hW,
      centroidDist_eq_min_of_weightCenterSet_eq_pair hW] at hend_eq
    have hnot_sing : ∀ w : V, T.weightCenterSet ≠ {w} := by
      intro w hW'
      have h1 : w₁ ∈ T.weightCenterSet := by simp [hW]
      have h2 : w₂ ∈ T.weightCenterSet := by simp [hW]
      rw [hW', Set.mem_singleton_iff] at h1 h2
      exact hne (h1.trans h2.symm)
    have hm0 : u ⟨0, h0⟩ ∈ ({w₁, w₂} : Set V) := by
      have : min (T.dist (u ⟨0, h0⟩) w₁) (T.dist (u ⟨0, h0⟩) w₂) = 0 := by omega
      rcases min_eq_iff.mp this with ⟨h, _⟩ | ⟨h, _⟩
      · left; exact hT.connected.dist_eq_zero_iff.mp h
      · right; exact hT.connected.dist_eq_zero_iff.mp h
    have hmn : u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩ ∈ ({w₁, w₂} : Set V) := by
      have : min (T.dist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) w₁)
          (T.dist (u ⟨Fintype.card V - 1, Nat.sub_lt h0 one_pos⟩) w₂) = 0 := by omega
      rcases min_eq_iff.mp this with ⟨h, _⟩ | ⟨h, _⟩
      · left; exact hT.connected.dist_eq_zero_iff.mp h
      · right; exact hT.connected.dist_eq_zero_iff.mp h
    refine ⟨u, (isLowerBoundOrder_def T u).mpr ⟨(isLowerBoundOrderEndpoints_def T u).mpr
        ⟨h0, fun w hW' ↦ absurd hW' (hnot_sing w), fun a b _ hW' ↦ ?_⟩, hb_u⟩⟩
    rw [hW] at hW'
    rw [← hW']
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact hm0
      · exact hmn
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hmn
      rcases hm0 with h0w | h0w <;> rcases hmn with hnw | hnw
      · exfalso; exact hne_end (h0w.trans hnw.symm)
      · rw [h0w, hnw]; exact hx
      · rw [h0w, hnw]; exact hx.symm
      · exfalso; exact hne_end (h0w.trans hnw.symm)

end TreeCharacterization

end Papers.arxiv_2303_06432
