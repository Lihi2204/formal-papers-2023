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

public import Papers.arxiv_2303_06432.LeafAttach
import Mathlib.Tactic.Ring

/-!
# Diameter, Weight Center, and Centroid-Distance Bounds for `T_{S_k}`, `T_{D_k}`, `S_k`, and `D_k`

This module formalizes Observation 3.1 `(b)`, `(c)`, `(d)`, `(e)` for `starTree` (`T_{S_k}`) and
`doubleStarTree` (`T_{D_k}`), together with the standing Section 3 facts that `S_k ∈ 𝒯_{lb}`
(`2 ≤ k`) and `D_k ∈ 𝒯_{lb}` (`1 ≤ k`), from Bantva and Vihol, *Some techniques to find large
lower bound trees for the radio number* (`arXiv:2303.06432`).

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2303_06432/Errata.lean` for Observation
3.1(d)–(e) (`NCETDM_Paper_DM-275.tex:205–206` omitting center vertices `w` and `w₁, w₂` where
`centroidDist = 0 ≠ 1`).
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 1. Diameter Bounds for `starTree` and `doubleStarTree` -/

section DiamBounds

variable {V : Type*}

private theorem leafAttach_dist_add_le_diam {V' : Type*} [Finite V'] [Finite V]
    {T' : SimpleGraph V'} {T : SimpleGraph V} (hT' : T'.Connected) (hT : T.IsTree)
    {l₀ l₁ : T'.leafSet} (hne : l₀ ≠ l₁) (w₀ u v : V) :
    T.dist u w₀ + T'.dist l₀.1 l₁.1 + T.dist v w₀ ≤ (leafAttach T' T w₀).diam := by
  have : Finite (LeafAttachVert T' w₀) := Finite.of_equiv _ (leafAttachVertEquiv T' w₀).symm
  have : Nonempty (LeafAttachVert T' w₀) := ⟨.inl l₀.1⟩
  have hed : (leafAttach T' T w₀).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (leafAttach_connected hT' hT.connected)
  have hle := (leafAttach T' T w₀).dist_le_diam hed
    (u := leafAttachEmbed l₀ u) (v := leafAttachEmbed l₁ v)
  rwa [leafAttach_dist_diff hT' hT.connected (w₀ := w₀) hne u v] at hle

private theorem starTree_dist_add_two_le_diam [Finite V] {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ u v : V) :
    T.dist u w₀ + 2 + T.dist v w₀ ≤ (starTree k T w₀).diam := by
  have hs : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hle := leafAttach_dist_add_le_diam (connected_starGraph (none : Option (Fin k))) hT
    (l₀ := ⟨some ⟨0, by omega⟩, starGraph_isLeaf_some k _⟩)
    (l₁ := ⟨some ⟨1, by omega⟩, starGraph_isLeaf_some k _⟩)
    (fun h ↦ hs (Option.some.inj (congrArg Subtype.val h))) w₀ u v
  rwa [starGraph_dist_some_ne hs] at hle

private theorem doubleStarTree_dist_add_three_le_diam [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ u v : V) :
    T.dist u w₀ + 3 + T.dist v w₀ ≤ (doubleStarTree k T w₀).diam := by
  have hle := leafAttach_dist_add_le_diam (isTree_doubleStar k k).connected hT
    (l₀ := ⟨.inl (some ⟨0, hk⟩), isLeaf_doubleStar_inl_some k k _⟩)
    (l₁ := ⟨.inr (some ⟨0, hk⟩), isLeaf_doubleStar_inr_some k k _⟩)
    (fun h ↦ by have := congrArg Subtype.val h; simp at this) w₀ u v
  rwa [doubleStar_dist_inl_inr k ⟨0, hk⟩ ⟨0, hk⟩] at hle

private theorem diam_add_le_of_dist_add {T : SimpleGraph V} (hT : T.IsTree)
    (w₀ : V) (c d : ℕ) (h : ∀ u v, T.dist u w₀ + c + T.dist v w₀ ≤ d) : T.diam + c ≤ d := by
  have : Nonempty V := ⟨w₀⟩; obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  have := h u v; have ht := hT.connected.dist_triangle (u := u) (v := w₀) (w := v)
  rw [SimpleGraph.dist_comm (u := w₀) (v := v)] at ht; omega

/-- Observation 3.1 `(b)` for `T_{S_k}`: `diam(T) + 2 ≤ diam(T_{S_k})` for `2 ≤ k`. -/
theorem diam_add_two_le_starTree [Finite V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : T.diam + 2 ≤ (starTree k T w₀).diam :=
  diam_add_le_of_dist_add hT w₀ 2 _ (starTree_dist_add_two_le_diam hk hT w₀)

/-- Centroid-distance diameter inequality for `T_{S_k}`:
`2 * T.dist v w₀ + 2 ≤ diam(T_{S_k})`. -/
theorem two_mul_dist_add_two_le_starTree [Finite V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ v : V) : 2 * T.dist v w₀ + 2 ≤ (starTree k T w₀).diam := by
  have := starTree_dist_add_two_le_diam hk hT w₀ v v; omega

/-- Centroid-distance diameter inequality for `T_{S_k}` when `W(T) = {w₀}`. -/
theorem two_mul_centroidDist_add_two_le_diam_starTree [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀}) (v : V) :
    2 * T.centroidDist v + 2 ≤ (starTree k T w₀).diam :=
  centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW v ▸
    two_mul_dist_add_two_le_starTree hk hT w₀ v

/-- Every `T_{S_k}` with `2 ≤ k` has diameter at least `2`. -/
theorem two_le_diam_starTree [Finite V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : 2 ≤ (starTree k T w₀).diam := by
  have := diam_add_two_le_starTree hk hT w₀; omega

/-- Observation 3.1 `(b)` for `T_{D_k}`: `diam(T) + 3 ≤ diam(T_{D_k})` for `1 ≤ k`. -/
theorem diam_add_three_le_doubleStarTree [Finite V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : T.diam + 3 ≤ (doubleStarTree k T w₀).diam :=
  diam_add_le_of_dist_add hT w₀ 3 _ (doubleStarTree_dist_add_three_le_diam hk hT w₀)

/-- Centroid-distance diameter inequality for `T_{D_k}`:
`2 * T.dist v w₀ + 3 ≤ diam(T_{D_k})`. -/
theorem two_mul_dist_add_three_le_doubleStarTree [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ v : V) :
    2 * T.dist v w₀ + 3 ≤ (doubleStarTree k T w₀).diam := by
  have := doubleStarTree_dist_add_three_le_diam hk hT w₀ v v; omega

/-- Centroid-distance diameter inequality for `T_{D_k}` when `W(T) = {w₀}`. -/
theorem two_mul_centroidDist_add_three_le_diam_doubleStarTree [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀}) (v : V) :
    2 * T.centroidDist v + 3 ≤ (doubleStarTree k T w₀).diam :=
  centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW v ▸
    two_mul_dist_add_three_le_doubleStarTree hk hT w₀ v

/-- Every `T_{D_k}` with `1 ≤ k` has diameter at least `3`. -/
theorem three_le_diam_doubleStarTree [Finite V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : 3 ≤ (doubleStarTree k T w₀).diam := by
  have := diam_add_three_le_doubleStarTree hk hT w₀; omega

end DiamBounds

/-! ### 2. General Leaf-Attachment Weight & Centroid-Distance Helpers, and `starTree` -/

section StarTreeWeightCenter

variable {V : Type*}

private theorem sum_add_const_univ {α : Type*} [Fintype α] (f : α → ℕ) (c : ℕ) :
    (∑ x : α, (f x + c)) = (∑ x : α, f x) + Fintype.card α * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem weightCenterSet_eq_singleton_of_lt {W : Type*} [Fintype W] {G : SimpleGraph W}
    {r : W} (hlt : ∀ u, u ≠ r → G.distWeight r < G.distWeight u) :
    G.weightCenterSet = {r} := by
  have : Nonempty W := ⟨r⟩
  have hr_gw : G.distWeight r = G.graphWeight := by
    obtain ⟨m, hm⟩ := G.exists_distWeight_eq_graphWeight
    by_cases hmr : m = r
    · rwa [← hmr]
    · have := hlt m hmr
      have hle := G.graphWeight_le_distWeight r
      omega
  ext u
  rw [SimpleGraph.mem_weightCenterSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ by_contra fun hu_ne ↦ ?_, fun hu ↦ hu ▸ hr_gw⟩
  have := hlt u hu_ne
  omega

private theorem weightCenterSet_eq_pair_of_lt {W : Type*} [Fintype W] {G : SimpleGraph W}
    {r₁ r₂ : W} (heq : G.distWeight r₂ = G.distWeight r₁)
    (hlt : ∀ u, u ≠ r₁ → u ≠ r₂ → G.distWeight r₁ < G.distWeight u) :
    G.weightCenterSet = {r₁, r₂} := by
  have : Nonempty W := ⟨r₁⟩
  have hr1_gw : G.distWeight r₁ = G.graphWeight := by
    obtain ⟨m, hm⟩ := G.exists_distWeight_eq_graphWeight
    by_cases h1 : m = r₁
    · rwa [← h1]
    · by_cases h2 : m = r₂
      · rwa [h2, heq] at hm
      · have := hlt m h1 h2
        have hle := G.graphWeight_le_distWeight r₁
        omega
  have hr2_gw : G.distWeight r₂ = G.graphWeight := heq.trans hr1_gw
  ext u
  rw [SimpleGraph.mem_weightCenterSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ by_contra fun hnot ↦ ?_, by rintro (rfl | rfl); exacts [hr1_gw, hr2_gw]⟩
  push Not at hnot
  have := hlt u hnot.1 hnot.2
  omega

private theorem leafAttach_eq_embed_of_not_nonLeaf {V' : Type*} {T' : SimpleGraph V'} {w₀ : V}
    {u : LeafAttachVert T' w₀} (h : ∀ x : V', ¬ T'.IsLeaf x → u ≠ .inl x) :
    ∃ l : T'.leafSet, ∃ v : V, u = leafAttachEmbed l v := by
  let e := leafAttachVertSplitEquiv T' w₀; cases hu : e u with
  | inl x => have hux := (e.symm_apply_eq.mpr hu.symm).symm
             rw [leafAttachVertSplitEquiv_symm_inl] at hux; exact absurd hux (h x.1 x.2)
  | inr p => have hup := (e.symm_apply_eq.mpr hu.symm).symm
             rw [leafAttachVertSplitEquiv_symm_inr] at hup; exact ⟨p.1, p.2, hup⟩

private theorem totalCentroidDist_leafAttach_of_root_zero {V' : Type*} [Fintype V'] [Fintype V]
    {T' : SimpleGraph V'} {T : SimpleGraph V} {w₀ : V}
    (hroot : ∀ x : V', ¬ T'.IsLeaf x → (leafAttach T' T w₀).centroidDist (.inl x) = 0)
    (hembed : ∀ (l : T'.leafSet) (u : V),
      (leafAttach T' T w₀).centroidDist (leafAttachEmbed l u) = T.centroidDist u + 1) :
    (leafAttach T' T w₀).totalCentroidDist =
      T'.leafSet.ncard * (T.totalCentroidDist + Fintype.card V) := by
  classical
  rw [SimpleGraph.totalCentroidDist_def,
    ← Equiv.sum_comp (leafAttachVertSplitEquiv T' w₀).symm,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [leafAttachVertSplitEquiv_symm_inl, leafAttachVertSplitEquiv_symm_inr]
  have hbase :
      ∑ x : {x : V' // ¬ T'.IsLeaf x}, (leafAttach T' T w₀).centroidDist (.inl x.1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hroot x.1 x.2
  have hcopy : ∀ l : T'.leafSet,
      (∑ u : V, (leafAttach T' T w₀).centroidDist (leafAttachEmbed l u)) =
        T.totalCentroidDist + Fintype.card V := fun l ↦ by
    rw [Finset.sum_congr rfl fun u _ ↦ hembed l u, sum_add_const_univ, mul_one,
      SimpleGraph.totalCentroidDist_def]
  rw [hbase, zero_add, Finset.sum_congr rfl fun l _ ↦ hcopy l, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem distWeight_leafAttach_base_lt_embed {V' : Type*} [Fintype V'] [Fintype V]
    {T' : SimpleGraph V'} {T : SimpleGraph V} (hT' : T'.Connected) (hT : T.Connected) (w₀ : V)
    (l : T'.leafSet) (r : V') (hr_nl : ¬ T'.IsLeaf r) (hadj : T'.Adj r l.1)
    (hl_card : 2 ≤ T'.leafSet.ncard) (v : V) :
    (leafAttach T' T w₀).distWeight (.inl r) <
      (leafAttach T' T w₀).distWeight (leafAttachEmbed l v) := by
  classical
  let G := leafAttach T' T w₀; let u := leafAttachEmbed (T' := T') (w₀ := w₀) l v
  let d := G.dist (.inl r) u; have hconn := leafAttach_connected (w₀ := w₀) hT' hT
  have hd_eq : d = 1 + T.dist v w₀ := by
    dsimp [d, G, u]; rw [leafAttach_dist_base_copy hT' hT r l v, dist_eq_one_iff_adj.mpr hadj]
  have hsplit : ∀ a, G.distWeight a = (∑ x : {x : V' // ¬ T'.IsLeaf x}, G.dist a (.inl x.1)) +
      ((∑ y : V, G.dist a (leafAttachEmbed l y)) +
        ∑ l' ∈ Finset.univ.erase l, ∑ y : V, G.dist a (leafAttachEmbed l' y)) := fun a ↦ by
    rw [SimpleGraph.distWeight_def,
      ← Equiv.sum_comp (leafAttachVertSplitEquiv T' w₀).symm (fun z ↦ G.dist a z),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [leafAttachVertSplitEquiv_symm_inl, leafAttachVertSplitEquiv_symm_inr]
    congr 1; exact (Finset.add_sum_erase Finset.univ
      (fun l' : T'.leafSet ↦ ∑ y : V, G.dist a (leafAttachEmbed l' y)) (Finset.mem_univ l)).symm
  have hbase : ∑ x : {x : V' // ¬ T'.IsLeaf x}, G.dist u (.inl x.1) =
      (∑ x : {x : V' // ¬ T'.IsLeaf x}, G.dist (.inl r) (.inl x.1)) +
        Fintype.card {x : V' // ¬ T'.IsLeaf x} * d := by
    rw [← sum_add_const_univ]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdl := dist_leaf_eq_one_add hT' l.2 hadj (x := x.1) fun h ↦ x.2 (h ▸ l.2)
    dsimp [u, G]; rw [SimpleGraph.dist_comm, leafAttach_dist_base_copy hT' hT x.1 l v,
      SimpleGraph.dist_comm (u := x.1) (v := l.1), hdl, leafAttach_dist_base hT' hT r x.1,
      hd_eq]; omega
  have hother : ∑ l' ∈ Finset.univ.erase l, ∑ y : V, G.dist u (leafAttachEmbed l' y) =
      (∑ l' ∈ Finset.univ.erase l, ∑ y : V, G.dist (.inl r) (leafAttachEmbed l' y)) +
        (Finset.univ.erase l).card * Fintype.card V * d := by
    have hsum_l : ∀ l' ∈ Finset.univ.erase l, (∑ y : V, G.dist u (leafAttachEmbed l' y)) =
        (∑ y : V, G.dist (.inl r) (leafAttachEmbed l' y)) + Fintype.card V * d := fun l' hl' ↦ by
      have hne := (Finset.mem_erase.mp hl').1
      have hdl := dist_leaf_eq_one_add hT' l.2 hadj (Subtype.coe_ne_coe.mpr hne)
      rw [← sum_add_const_univ]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [u, G]; rw [leafAttach_dist_diff hT' hT hne.symm v y, hdl,
        leafAttach_dist_base_copy hT' hT r l' y, hd_eq]; omega
    rw [Finset.sum_congr rfl hsum_l, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_assoc]
  have hsame : ∑ y : V, G.dist (.inl r) (leafAttachEmbed l y) ≤
      Fintype.card V * d + ∑ y : V, G.dist u (leafAttachEmbed l y) :=
    (Finset.sum_le_sum fun y _ ↦ hconn.dist_triangle).trans (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hr_pos : 1 ≤ Fintype.card {x : V' // ¬ T'.IsLeaf x} := Fintype.card_pos_iff.mpr ⟨⟨r, hr_nl⟩⟩
  have hcard_l : 1 ≤ (Finset.univ.erase l).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
  have hmul := Nat.mul_lt_mul_of_pos_right (by
    have := Nat.le_mul_of_pos_left (Fintype.card V) hcard_l; omega :
    Fintype.card V < Fintype.card {x : V' // ¬ T'.IsLeaf x} +
      (Finset.univ.erase l).card * Fintype.card V) (by omega : 0 < d)
  rw [Nat.add_mul] at hmul; rw [hsplit (.inl r), hsplit u, hbase, hother]; omega

private theorem starGraph_adj_leaf {k : ℕ} (hk : 2 ≤ k)
    (l : (starGraph (none : Option (Fin k))).leafSet) :
    (starGraph (none : Option (Fin k))).Adj none l.1 := by
  rcases hl : l.1 with _ | s
  · have hl2 := l.2; rw [hl] at hl2; exact absurd hl2 (starGraph_not_isLeaf_none hk)
  · exact starGraph_center_adj (by simp)

/-- The unique weight center of `starTree k T w₀` (`2 ≤ k`) is the star center `.inl none`. -/
theorem weightCenterSet_starTree [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : (starTree k T w₀).weightCenterSet = {.inl none} := by
  refine weightCenterSet_eq_singleton_of_lt fun u hur ↦ ?_
  obtain ⟨l, v, hlu⟩ := leafAttach_eq_embed_of_not_nonLeaf (u := u) fun x hx ↦ by
    rcases x with _ | s <;> [exact hur; exact absurd (starGraph_isLeaf_some k s) hx]
  subst hlu
  exact distWeight_leafAttach_base_lt_embed (connected_starGraph none) hT.connected w₀ l none
    (starGraph_not_isLeaf_none hk) (starGraph_adj_leaf hk l)
    (by rw [ncard_leafSet_starGraph hk]; exact hk) v

/-- Center parity of `T_{S_k}` (`2 ≤ k`) is `1`. -/
theorem centerParity_starTree [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : centerParity (starTree k T w₀) = 1 :=
  centerParity_eq_one_of_weightCenterSet_eq_singleton (weightCenterSet_starTree hk hT w₀)

/-- The root `.inl none` of `T_{S_k}` has centroid distance `0`. -/
theorem centroidDist_starTree_root [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : (starTree k T w₀).centroidDist (.inl none) = 0 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starTree hk hT w₀),
    SimpleGraph.dist_self]

/-- Observation 3.1 `(d)` for non-root vertices: for `W(T) = {w₀}`, every embedded copy vertex
`leafAttachEmbed l u` in `T_{S_k}` has centroid distance `T.centroidDist u + 1`. -/
theorem centroidDist_starTree_embed [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀})
    (l : (starGraph (none : Option (Fin k))).leafSet) (u : V) :
    (starTree k T w₀).centroidDist (leafAttachEmbed l u) = T.centroidDist u + 1 := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starTree hk hT w₀),
    SimpleGraph.dist_comm,
    leafAttach_dist_base_copy (connected_starGraph none) hT.connected none l u,
    centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW u,
    dist_eq_one_iff_adj.mpr (starGraph_adj_leaf hk l)]; omega

/-- Total centroid distance of `T_{S_k}` (`2 ≤ k`) when `W(T) = {w₀}`:
`L(T_{S_k}) = k * (L(T) + |V|)`. -/
theorem totalCentroidDist_starTree [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀}) :
    (starTree k T w₀).totalCentroidDist = k * (T.totalCentroidDist + Fintype.card V) := by
  rw [totalCentroidDist_leafAttach_of_root_zero (fun x hx ↦ ?_)
      (centroidDist_starTree_embed hk hT hW),
    ncard_leafSet_starGraph hk]
  rcases x with _ | s <;> [exact centroidDist_starTree_root hk hT w₀;
    exact absurd (starGraph_isLeaf_some k s) hx]

end StarTreeWeightCenter

/-! ### 3. Symmetry, Weight Centers, and Centroid Distances for `doubleStarTree` -/

section DoubleStarTreeWeightCenter

variable {V : Type*}

private theorem not_isLeaf_doubleStar_none {k : ℕ} (hk : 1 ≤ k) :
    ¬ (doubleStar k k).IsLeaf (.inl none) ∧ ¬ (doubleStar k k).IsLeaf (.inr none) := by
  rw [isLeaf_iff_degree_eq_one, isLeaf_iff_degree_eq_one,
    degree_doubleStar_inl_none, degree_doubleStar_inr_none]; omega

private def doubleStarTreeCommFun (k : ℕ) (w₀ : V) :
    LeafAttachVert (doubleStar k k) w₀ → LeafAttachVert (doubleStar k k) w₀
  | .inl x => .inl (doubleStarCommIso k k x)
  | .inr (l, v) =>
    .inr (⟨doubleStarCommIso k k l.1, ((doubleStarCommIso k k).isLeaf_iff l.1).mp l.2⟩, v)

private theorem doubleStarTreeCommFun_invol (k : ℕ) (w₀ : V)
    (a : LeafAttachVert (doubleStar k k) w₀) :
    doubleStarTreeCommFun k w₀ (doubleStarTreeCommFun k w₀ a) = a := by
  rcases a with x | ⟨l, v⟩ <;> dsimp only [doubleStarTreeCommFun]
  · exact congrArg LeafAttachVert.inl
      (by rw [← doubleStarCommIso_symm k k]; exact (doubleStarCommIso k k).symm_apply_apply x)
  · refine congrArg (fun l' ↦ LeafAttachVert.inr (l', v)) (Subtype.ext ?_); dsimp only
    rw [← doubleStarCommIso_symm k k]; exact (doubleStarCommIso k k).symm_apply_apply l.1

private def doubleStarTreeCommIso (k : ℕ) (T : SimpleGraph V) (w₀ : V) :
    doubleStarTree k T w₀ ≃g doubleStarTree k T w₀ where
  toFun := doubleStarTreeCommFun k w₀; invFun := doubleStarTreeCommFun k w₀
  left_inv := doubleStarTreeCommFun_invol k w₀; right_inv := doubleStarTreeCommFun_invol k w₀
  map_rel_iff' {a b} := by
    rcases a with x | ⟨la, ua⟩ <;> rcases b with y | ⟨lb, vb⟩ <;>
      simp [doubleStarTreeCommFun, (doubleStarCommIso k k).map_rel_iff,
        (doubleStarCommIso k k).injective.eq_iff, Subtype.ext_iff]

private theorem doubleStarTreeCommIso_embed (k : ℕ) (T : SimpleGraph V) (w₀ : V)
    (l : (doubleStar k k).leafSet) (v : V) :
    doubleStarTreeCommIso k T w₀ (leafAttachEmbed l v) =
      leafAttachEmbed ⟨doubleStarCommIso k k l.1,
        ((doubleStarCommIso k k).isLeaf_iff l.1).mp l.2⟩ v := by
  classical
  by_cases hv : v = w₀
  · subst hv; simp [doubleStarTreeCommIso, doubleStarTreeCommFun]
  · rw [leafAttachEmbed_of_ne l hv, leafAttachEmbed_of_ne _ hv]; rfl

/-- The two weight centers of `doubleStarTree k T w₀` (`1 ≤ k`) are `.inl (.inl none)` and
`.inl (.inr none)`. -/
theorem weightCenterSet_doubleStarTree [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) :
    (doubleStarTree k T w₀).weightCenterSet = {.inl (.inl none), .inl (.inr none)} := by
  have hwt_eq : (doubleStarTree k T w₀).distWeight (.inl (.inr none)) =
      (doubleStarTree k T w₀).distWeight (.inl (.inl none)) :=
    (doubleStarTreeCommIso k T w₀).distWeight_eq (.inl (.inl none))
  have hlt_inl : ∀ (l : (doubleStar k k).leafSet) (s : Fin k), l.1 = .inl (some s) → ∀ v : V,
      (doubleStarTree k T w₀).distWeight (.inl (.inl none)) <
        (doubleStarTree k T w₀).distWeight (leafAttachEmbed l v) := fun l s hl v ↦
    distWeight_leafAttach_base_lt_embed (isTree_doubleStar k k).connected hT.connected w₀ l
      (.inl none) (not_isLeaf_doubleStar_none hk).1 (by rw [hl]; simp)
      (by rw [ncard_leafSet_doubleStar hk hk]; omega) v
  refine weightCenterSet_eq_pair_of_lt hwt_eq fun u hu1 hu2 ↦ ?_
  obtain ⟨l, v, hlu⟩ := leafAttach_eq_embed_of_not_nonLeaf (u := u) fun x hx ↦ by
    rcases x with (_ | s) | (_ | s) <;> [exact hu1;
      exact absurd (isLeaf_doubleStar_inl_some k k s) hx;
      exact hu2; exact absurd (isLeaf_doubleStar_inr_some k k s) hx]
  subst hlu; rcases hl1 : l.1 with (_ | s) | (_ | s)
  · have hl2 := l.2; rw [hl1] at hl2; exact absurd hl2 (not_isLeaf_doubleStar_none hk).1
  · exact hlt_inl l s hl1 v
  · have hl2 := l.2; rw [hl1] at hl2; exact absurd hl2 (not_isLeaf_doubleStar_none hk).2
  · let l' : (doubleStar k k).leafSet :=
      ⟨doubleStarCommIso k k l.1, ((doubleStarCommIso k k).isLeaf_iff l.1).mp l.2⟩
    rw [← (doubleStarTreeCommIso k T w₀).distWeight_eq (leafAttachEmbed l v),
      doubleStarTreeCommIso_embed]; exact hlt_inl l' s (by simp [l', hl1]) v

/-- Center parity of `T_{D_k}` (`1 ≤ k`) is `0`. -/
theorem centerParity_doubleStarTree [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) (w₀ : V) : centerParity (doubleStarTree k T w₀) = 0 :=
  centerParity_eq_zero_of_weightCenterSet_eq_pair (weightCenterSet_doubleStarTree hk hT w₀)
    (by simp)

/-- The left center `.inl (.inl none)` of `T_{D_k}` has centroid distance `0`. -/
theorem centroidDist_doubleStarTree_root_left [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ : V) :
    (doubleStarTree k T w₀).centroidDist (.inl (.inl none)) = 0 := by
  rw [centroidDist_eq_min_of_weightCenterSet_eq_pair (weightCenterSet_doubleStarTree hk hT w₀),
    SimpleGraph.dist_self]; simp

/-- The right center `.inl (.inr none)` of `T_{D_k}` has centroid distance `0`. -/
theorem centroidDist_doubleStarTree_root_right [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {T : SimpleGraph V} (hT : T.IsTree) (w₀ : V) :
    (doubleStarTree k T w₀).centroidDist (.inl (.inr none)) = 0 := by
  rw [centroidDist_eq_min_of_weightCenterSet_eq_pair (weightCenterSet_doubleStarTree hk hT w₀),
    SimpleGraph.dist_self]; simp

/-- Observation 3.1 `(e)` for non-root vertices: for `W(T) = {w₀}`, every embedded copy vertex
`leafAttachEmbed l u` in `T_{D_k}` has centroid distance `T.centroidDist u + 1`. -/
theorem centroidDist_doubleStarTree_embed [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀})
    (l : (doubleStar k k).leafSet) (u : V) :
    (doubleStarTree k T w₀).centroidDist (leafAttachEmbed l u) = T.centroidDist u + 1 := by
  have hconn := (isTree_doubleStar k k).connected
  rw [centroidDist_eq_min_of_weightCenterSet_eq_pair (weightCenterSet_doubleStarTree hk hT w₀),
    SimpleGraph.dist_comm (u := leafAttachEmbed l u),
    leafAttach_dist_base_copy hconn hT.connected (.inl none) l u,
    SimpleGraph.dist_comm (u := leafAttachEmbed l u),
    leafAttach_dist_base_copy hconn hT.connected (.inr none) l u,
    centroidDist_eq_dist_of_weightCenterSet_eq_singleton hW u]
  rcases hl1 : l.1 with (_ | s) | (_ | s)
  · have hl2 := l.2; rw [hl1] at hl2; exact absurd hl2 (not_isLeaf_doubleStar_none hk).1
  · have := dist_eq_one_iff_adj.mpr (by simp : (doubleStar k k).Adj (.inl none) (.inl (some s)))
    have := hconn.pos_dist_of_ne (by simp : (.inr none : Option (Fin k) ⊕ Option (Fin k)) ≠
      .inl (some s)); omega
  · have hl2 := l.2; rw [hl1] at hl2; exact absurd hl2 (not_isLeaf_doubleStar_none hk).2
  · have := dist_eq_one_iff_adj.mpr (by simp : (doubleStar k k).Adj (.inr none) (.inr (some s)))
    have := hconn.pos_dist_of_ne (by simp : (.inl none : Option (Fin k) ⊕ Option (Fin k)) ≠
      .inr (some s)); omega

/-- Total centroid distance of `T_{D_k}` (`1 ≤ k`) when `W(T) = {w₀}`:
`L(T_{D_k}) = 2 * k * (L(T) + |V|)`. -/
theorem totalCentroidDist_doubleStarTree [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    (hT : T.IsTree) {w₀ : V} (hW : T.weightCenterSet = {w₀}) :
    (doubleStarTree k T w₀).totalCentroidDist =
      2 * k * (T.totalCentroidDist + Fintype.card V) := by
  rw [totalCentroidDist_leafAttach_of_root_zero (fun x hx ↦ ?_)
      (centroidDist_doubleStarTree_embed hk hT hW),
    ncard_leafSet_doubleStar hk hk]; · ring
  · rcases x with (_ | s) | (_ | s) <;> [exact centroidDist_doubleStarTree_root_left hk hT w₀;
      exact absurd (isLeaf_doubleStar_inl_some k k s) hx;
      exact centroidDist_doubleStarTree_root_right hk hT w₀;
      exact absurd (isLeaf_doubleStar_inr_some k k s) hx]

end DoubleStarTreeWeightCenter

/-! ### 4. Stars `S_k` and Double Stars `D_k` in `𝒯_{lb}` -/

section StarAndDoubleStarLowerBound

/-- Diameter of the `k`-star `S_k` (`2 ≤ k`) is `2`. -/
theorem diam_starGraph {k : ℕ} (hk : 2 ≤ k) : (starGraph (none : Option (Fin k))).diam = 2 := by
  have hed : (starGraph (none : Option (Fin k))).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (connected_starGraph none)
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (starGraph (none : Option (Fin k))).exists_dist_eq_diam; rw [← huv]
    rcases u with _ | s₁ <;> rcases v with _ | s₂ <;> [simp;
      (rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj (by simp))]; omega);
      (rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))]; omega);
      (by_cases hs : s₁ = s₂ <;> [exact (by subst hs; simp); exact (starGraph_dist_some_ne hs).le])]
  · have hs : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hle := (starGraph (none : Option (Fin k))).dist_le_diam hed
      (u := some ⟨0, by omega⟩) (v := some ⟨1, by omega⟩)
    rwa [starGraph_dist_some_ne hs] at hle

/-- Weight center set of `S_k` (`2 ≤ k`) is `{none}`. -/
theorem weightCenterSet_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).weightCenterSet = {none} := by
  let G := starGraph (none : Option (Fin k))
  have hnone : G.distWeight none = k := by
    rw [SimpleGraph.distWeight_def, Fintype.sum_option, SimpleGraph.dist_self, zero_add,
      Finset.sum_congr rfl fun s _ ↦ dist_eq_one_iff_adj.mpr (starGraph_center_adj (by simp))]
    simp
  have hsome : ∀ s : Fin k, G.distWeight (some s) = 1 + 2 * (k - 1) := fun s ↦ by
    rw [SimpleGraph.distWeight_def, Fintype.sum_option,
      dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), SimpleGraph.dist_self, zero_add]
    have h2 : ∀ t ∈ Finset.univ.erase s, G.dist (some s) (some t) = 2 :=
      fun t ht ↦ starGraph_dist_some_ne (Finset.mem_erase.mp ht).1.symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  refine weightCenterSet_eq_singleton_of_lt fun x hx ↦ ?_
  rcases x with _ | s <;> [exact absurd rfl hx; (rw [hnone, hsome s]; omega)]

/-- Total centroid distance of `S_k` (`2 ≤ k`) is `k`. -/
theorem totalCentroidDist_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).totalCentroidDist = k := by
  rw [SimpleGraph.totalCentroidDist_def, Fintype.sum_option,
    centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk),
    SimpleGraph.dist_self, zero_add]
  have h1 : ∀ s : Fin k, (starGraph (none : Option (Fin k))).centroidDist (some s) = 1 :=
      fun s ↦ by
    rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk),
      dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))]
  rw [Finset.sum_congr rfl fun s _ ↦ h1 s]; simp

/-- Lower bound `treeRadioLowerBound (starGraph none) = k + 1` for `2 ≤ k`. -/
theorem treeRadioLowerBound_starGraph {k : ℕ} (hk : 2 ≤ k) :
    treeRadioLowerBound (starGraph (none : Option (Fin k))) = k + 1 := by
  rw [treeRadioLowerBound_def,
    centerParity_eq_one_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk),
    diam_starGraph hk, totalCentroidDist_starGraph hk, Fintype.card_option, Fintype.card_fin]
  omega

private def starGraphOrderEquiv (k : ℕ) : Fin (k + 1) ≃ Option (Fin k) where
  toFun i := if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
  invFun | none => 0 | some s => ⟨s.1 + 1, by omega⟩
  left_inv i := by dsimp only; split_ifs <;> exact Fin.ext (by dsimp; omega)
  right_inv | none => by simp | some s => by simp

/-- The `k`-star `S_k` (`2 ≤ k`) achieves its lower bound (`S_k ∈ 𝒯_{lb}`),
with `rn(S_k) = k + 1`. -/
theorem radioNumber_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (none : Option (Fin k))).radioNumber
      (starGraph (none : Option (Fin k))).diam = k + 1 := by
  let G := starGraph (none : Option (Fin k))
  have hcard : Fintype.card (Option (Fin k)) = k + 1 := by simp
  let u := (finCongr hcard).trans (starGraphOrderEquiv k)
  have h0 : 0 < Fintype.card (Option (Fin k)) := by simp
  have hu0 : u ⟨0, h0⟩ = none := rfl
  have hu_pos : ∀ {t : ℕ} (ht : t < Fintype.card (Option (Fin k))), 0 < t →
      u ⟨t, ht⟩ = some ⟨t - 1, by omega⟩ := fun {t} ht _ ↦ by
    simp [u, starGraphOrderEquiv, show t ≠ 0 by omega]
  have hlev_none : G.centroidDist none = 0 := by
    rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk),
      SimpleGraph.dist_self]
  have hlev_some : ∀ s : Fin k, G.centroidDist (some s) = 1 := fun s ↦ by
    rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk),
      dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))]
  have ha : IsLowerBoundOrderEndpoints G u := (isLowerBoundOrderEndpoints_def G u).mpr
    ⟨h0, fun w hW ↦ by
      have hm := Set.singleton_eq_singleton_iff.mp (hW.symm.trans (weightCenterSet_starGraph hk))
      subst hm; refine ⟨hu0, ?_⟩
      rw [hu_pos (Nat.sub_lt h0 one_pos) (by omega)]; exact starGraph_center_adj (by simp),
    fun w₁ w₂ hadj hW ↦ by
      rw [weightCenterSet_starGraph hk] at hW
      have h1 : w₁ = none := Set.mem_singleton_iff.mp (hW ▸ Set.mem_insert w₁ {w₂})
      have h2 : w₂ = none := Set.mem_singleton_iff.mp (hW ▸ Set.mem_insert_of_mem w₁ rfl)
      exact absurd (h1.trans h2.symm) hadj.ne⟩
  have hb : IsLowerBoundOrderDist G u := (isLowerBoundOrderDist_def G u).mpr fun i j hij ↦ by
    rw [diam_starGraph hk,
      centerParity_eq_one_of_weightCenterSet_eq_singleton (weightCenterSet_starGraph hk)]
    let term : ℕ → ℕ := fun t ↦ if h : t + 1 < Fintype.card (Option (Fin k)) then
      G.centroidDist (u ⟨t, by omega⟩) + G.centroidDist (u ⟨t + 1, h⟩) else 0
    change (∑ t ∈ Finset.Ico i.1 j.1, term t) + (2 + 1) ≤ G.dist (u i) (u j) + (j.1 - i.1) * (2 + 1)
    have hlev_le : ∀ x : Option (Fin k), G.centroidDist x ≤ 1 := by
      rintro (_ | s)
      · rw [hlev_none]; omega
      · rw [hlev_some s]
    have hsum_le : ∀ a b : ℕ, ∑ t ∈ Finset.Ico a b, term t ≤ 2 * (b - a) := fun a b ↦
      (Finset.sum_le_sum fun t _ ↦ by
        dsimp only [term]
        split_ifs <;> [exact Nat.add_le_add (hlev_le _) (hlev_le _); omega]).trans
        (by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega)
    by_cases hi0 : i.1 = 0
    · have hterm_0 : term 0 = 1 := by
        simp only [term, Nat.zero_add]; rw [dite_eq_left (by omega), hu0,
          hu_pos (by omega) one_pos, hlev_none, hlev_some]
      have hdist : 1 ≤ G.dist (u i) (u j) :=
        (connected_starGraph none).pos_dist_of_ne (u.injective.ne hij.ne)
      rw [hi0, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j.1), Nat.zero_add, hterm_0]
      have := hsum_le 1 j.1; omega
    · have hdist : G.dist (u i) (u j) = 2 := by
        rw [show i = ⟨i.1, i.isLt⟩ from rfl, show j = ⟨j.1, j.isLt⟩ from rfl,
          hu_pos i.isLt (by omega), hu_pos j.isLt (by omega)]
        exact starGraph_dist_some_ne fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have := hsum_le i.1 j.1; omega
  have hres := IsTree.isRadioLabeling_of_lowerBoundOrder (isTree_starGraph none)
    ((isLowerBoundOrder_def _ _).mpr ⟨ha, hb⟩)
  rw [hres.2.2, treeRadioLowerBound_starGraph hk]

/-- Every `k`-star `S_k` (`2 ≤ k`) is a lower bound tree (`S_k ∈ 𝒯_{lb}`). -/
theorem isLowerBoundTree_starGraph {k : ℕ} (hk : 2 ≤ k) :
    IsLowerBoundTree (starGraph (none : Option (Fin k))) :=
  (isLowerBoundTree_def _).mpr ⟨isTree_starGraph none,
    by rw [radioNumber_starGraph hk, treeRadioLowerBound_starGraph hk]⟩

private theorem doubleStar_dist_inl_none_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inl none) (.inl (some s)) = 1 := dist_eq_one_iff_adj.mpr (by simp)

private theorem doubleStar_dist_inr_none_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inr none) (.inr (some s)) = 1 := dist_eq_one_iff_adj.mpr (by simp)

private theorem doubleStar_dist_inl_none_inr_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inl none) (.inr (some s)) = 2 := by
  have hconn := (isTree_doubleStar k k).connected
  refine le_antisymm ((hconn.dist_triangle (v := .inr none)).trans (by
    rw [dist_eq_one_iff_adj.mpr (by simp), doubleStar_dist_inr_none_some])) ?_
  have := hconn.one_lt_dist_of_ne_of_not_adj (by simp)
    (by simp : ¬ (doubleStar k k).Adj (.inl none) (.inr (some s))); omega

private theorem doubleStar_dist_inr_none_inl_some (k : ℕ) (s : Fin k) :
    (doubleStar k k).dist (.inr none) (.inl (some s)) = 2 := by
  rw [← doubleStarCommIso_apply_inl k k none, ← doubleStarCommIso_apply_inr k k (some s),
    (doubleStarCommIso k k).dist_eq]; exact doubleStar_dist_inl_none_inr_some k s

private theorem doubleStar_dist_inl_some_ne {k : ℕ} {s₁ s₂ : Fin k} (hne : s₁ ≠ s₂) :
    (doubleStar k k).dist (.inl (some s₁)) (.inl (some s₂)) = 2 := by
  have hconn := (isTree_doubleStar k k).connected; apply le_antisymm
  · have h1 : (doubleStar k k).dist (.inl (some s₁)) (.inl none) = 1 := by
      rw [SimpleGraph.dist_comm]; exact doubleStar_dist_inl_none_some k s₁
    exact (hconn.dist_triangle (v := .inl none)).trans (by rw [h1, doubleStar_dist_inl_none_some])
  · have := hconn.one_lt_dist_of_ne_of_not_adj (by simp [hne])
      (by simp : ¬ (doubleStar k k).Adj (.inl (some s₁)) (.inl (some s₂))); omega

/-- Diameter of the `k`-double star `D_k` (`1 ≤ k`) is `3`. -/
theorem diam_doubleStar {k : ℕ} (hk : 1 ≤ k) : (doubleStar k k).diam = 3 := by
  have hconn := (isTree_doubleStar k k).connected
  have hed := SimpleGraph.connected_iff_ediam_ne_top.mp hconn; apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (doubleStar k k).exists_dist_eq_diam; rw [← huv]
    have hle1 : ∀ a : Option (Fin k), (doubleStar k k).dist (.inl none) (.inl a) ≤ 1 := by
      rintro (_ | s) <;> [simp; rw [doubleStar_dist_inl_none_some]]
    have hinl : ∀ a b : Option (Fin k), (doubleStar k k).dist (.inl a) (.inl b) ≤ 2 := fun a b ↦ by
      have h1 : (doubleStar k k).dist (.inl a) (.inl none) ≤ 1 := by
        rw [SimpleGraph.dist_comm]; exact hle1 a
      have := hconn.dist_triangle (u := .inl a) (v := .inl none) (w := .inl b)
      have := hle1 b; omega
    have hinl_inr : ∀ a b : Option (Fin k), (doubleStar k k).dist (.inl a) (.inr b) ≤ 3 := by
      intro a b; have h1 : (doubleStar k k).dist (.inl a) (.inl none) ≤ 1 := by
        rw [SimpleGraph.dist_comm]; exact hle1 a
      have h2 : (doubleStar k k).dist (.inl none) (.inr b) ≤ 2 := by
        rcases b with _ | s <;> [exact (by rw [dist_eq_one_iff_adj.mpr (by simp)]; omega);
          rw [doubleStar_dist_inl_none_inr_some]]
      have := hconn.dist_triangle (u := .inl a) (v := .inl none) (w := .inr b); omega
    rcases u with a | a <;> rcases v with b | b <;> [exact (hinl a b).trans (by omega);
      exact hinl_inr a b; (rw [SimpleGraph.dist_comm]; exact hinl_inr b a);
      (rw [← doubleStarCommIso_apply_inl k k a, ← doubleStarCommIso_apply_inl k k b,
        (doubleStarCommIso k k).dist_eq]; exact (hinl a b).trans (by omega))]
  · have hle := (doubleStar k k).dist_le_diam hed
      (u := .inl (some ⟨0, hk⟩)) (v := .inr (some ⟨0, hk⟩))
    rwa [doubleStar_dist_inl_inr k ⟨0, hk⟩ ⟨0, hk⟩] at hle

/-- Weight center set of `D_k` (`1 ≤ k`) is `{.inl none, .inr none}`. -/
theorem weightCenterSet_doubleStar {k : ℕ} (hk : 1 ≤ k) :
    (doubleStar k k).weightCenterSet = {.inl none, .inr none} := by
  let G := doubleStar k k
  have hcomm_wt : ∀ x, G.distWeight (doubleStarCommIso k k x) = G.distWeight x :=
    fun x ↦ (doubleStarCommIso k k).distWeight_eq x
  have hwt_inl_none : G.distWeight (.inl none) = 3 * k + 1 := by
    rw [SimpleGraph.distWeight_def, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
      SimpleGraph.dist_self, zero_add,
      dist_eq_one_iff_adj.mpr (by dsimp [G]; simp : G.Adj (.inl none) (.inr none))]
    have h1 : ∀ i : Fin k, G.dist (.inl none) (.inl (some i)) = 1 :=
      fun i ↦ doubleStar_dist_inl_none_some k i
    have h2 : ∀ j : Fin k, G.dist (.inl none) (.inr (some j)) = 2 :=
      fun j ↦ doubleStar_dist_inl_none_inr_some k j
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_congr rfl fun j _ ↦ h2 j]; simp; ring
  have hwt_inl_some : ∀ s : Fin k, G.distWeight (.inl (some s)) = 5 * k + 1 := fun s ↦ by
    have h01 : G.dist (.inl (some s)) (.inl none) = 1 := by
      rw [SimpleGraph.dist_comm]; exact doubleStar_dist_inl_none_some k s
    have h02 : G.dist (.inl (some s)) (.inr none) = 2 := by
      rw [SimpleGraph.dist_comm]; exact doubleStar_dist_inr_none_inl_some k s
    rw [SimpleGraph.distWeight_def, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
      h01, h02, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      SimpleGraph.dist_self, zero_add]
    have h1 : ∀ i ∈ Finset.univ.erase s, G.dist (.inl (some s)) (.inl (some i)) = 2 :=
      fun i hi ↦ doubleStar_dist_inl_some_ne (Finset.mem_erase.mp hi).1.symm
    have h3 : ∀ j : Fin k, G.dist (.inl (some s)) (.inr (some j)) = 3 :=
      fun j ↦ doubleStar_dist_inl_inr k s j
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_congr rfl fun j _ ↦ h3 j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  refine weightCenterSet_eq_pair_of_lt (hcomm_wt (.inl none)) fun x hx1 hx2 ↦ ?_
  rcases x with (_ | s) | (_ | s)
  · exact absurd rfl hx1
  · rw [hwt_inl_none, hwt_inl_some s]; omega
  · exact absurd rfl hx2
  · rw [← doubleStarCommIso_apply_inl k k (some s), hcomm_wt, hwt_inl_none, hwt_inl_some s]; omega

private theorem centroidDist_doubleStar_eq {k : ℕ} (hk : 1 ≤ k)
    (v : Option (Fin k) ⊕ Option (Fin k)) :
    (doubleStar k k).centroidDist v = match v with
      | .inl none | .inr none => 0 | .inl (some _) | .inr (some _) => 1 := by
  rw [centroidDist_eq_min_of_weightCenterSet_eq_pair (weightCenterSet_doubleStar hk)]
  rcases v with (_ | s) | (_ | s)
  · simp only [SimpleGraph.dist_self, Nat.zero_min]
  · rw [SimpleGraph.dist_comm, doubleStar_dist_inl_none_some,
      SimpleGraph.dist_comm, doubleStar_dist_inr_none_inl_some]; simp
  · simp only [SimpleGraph.dist_self, Nat.min_zero]
  · rw [SimpleGraph.dist_comm, doubleStar_dist_inl_none_inr_some,
      SimpleGraph.dist_comm, doubleStar_dist_inr_none_some]; simp

/-- Total centroid distance of `D_k` (`1 ≤ k`) is `2 * k`. -/
theorem totalCentroidDist_doubleStar {k : ℕ} (hk : 1 ≤ k) :
    (doubleStar k k).totalCentroidDist = 2 * k := by
  rw [SimpleGraph.totalCentroidDist_def, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_option]
  simp [centroidDist_doubleStar_eq hk]; ring

/-- Lower bound `treeRadioLowerBound (doubleStar k k) = 2 * k + 3` for `1 ≤ k`. -/
theorem treeRadioLowerBound_doubleStar {k : ℕ} (hk : 1 ≤ k) :
    treeRadioLowerBound (doubleStar k k) = 2 * k + 3 := by
  rw [treeRadioLowerBound_def,
    centerParity_eq_zero_of_weightCenterSet_eq_pair (weightCenterSet_doubleStar hk) (by simp),
    diam_doubleStar hk, totalCentroidDist_doubleStar hk, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin]; omega

private def doubleStarOrderEquiv (k : ℕ) :
    Fin (2 * k + 2) ≃ Option (Fin k) ⊕ Option (Fin k) where
  toFun i :=
    if h0 : i.1 = 0 then .inl none
    else if hlast : i.1 = 2 * k + 1 then .inr none
    else if hodd : i.1 % 2 = 1 then .inr (some ⟨(i.1 - 1) / 2, by omega⟩)
    else .inl (some ⟨(i.1 - 2) / 2, by omega⟩)
  invFun
    | .inl none => ⟨0, by omega⟩ | .inr none => ⟨2 * k + 1, by omega⟩
    | .inr (some s) => ⟨2 * s.1 + 1, by omega⟩ | .inl (some s) => ⟨2 * s.1 + 2, by omega⟩
  left_inv i := by dsimp only; split_ifs <;> exact Fin.ext (by dsimp; omega)
  right_inv
    | .inl none => by simp | .inr none => by simp
    | .inr (some s) => by
      dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (Sum.inr ∘ some) (Fin.ext (by dsimp; omega))
    | .inl (some s) => by
      dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg (Sum.inl ∘ some) (Fin.ext (by dsimp; omega))

private theorem doubleStarOrderEquiv_centroidDist {k : ℕ} (hk : 1 ≤ k) {t : ℕ}
    (ht : t < 2 * k + 2) :
    (doubleStar k k).centroidDist (doubleStarOrderEquiv k ⟨t, ht⟩) =
      if t = 0 ∨ t = 2 * k + 1 then 0 else 1 := by
  rw [centroidDist_doubleStar_eq hk]; simp only [doubleStarOrderEquiv, Equiv.coe_fn_mk]
  split_ifs <;> simp_all

private theorem doubleStarOrderEquiv_dist_succ {k : ℕ} (hk : 1 ≤ k) {t : ℕ}
    (ht : t + 1 < 2 * k + 2) :
    (doubleStar k k).dist (doubleStarOrderEquiv k ⟨t, by omega⟩)
      (doubleStarOrderEquiv k ⟨t + 1, ht⟩) = if t = 0 ∨ t = 2 * k then 2 else 3 := by
  simp only [doubleStarOrderEquiv, Equiv.coe_fn_mk]
  rcases (by omega : t = 0 ∨ t = 2 * k ∨ (0 < t ∧ t < 2 * k)) with rfl | rfl | ⟨h1, h2⟩
  · simp [show k ≠ 0 by omega, doubleStar_dist_inl_none_inr_some]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
      SimpleGraph.dist_comm, doubleStar_dist_inr_none_inl_some]
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    simp only [show t ≠ 0 by omega, show t ≠ 2 * k + 1 by omega, show t + 1 ≠ 0 by omega,
      show t + 1 ≠ 2 * k + 1 by omega, ↓reduceDIte]
    by_cases hodd : t % 2 = 1
    · rw [dite_eq_left hodd, dite_eq_right (by omega), SimpleGraph.dist_comm]
      exact doubleStar_dist_inl_inr k _ _
    · rw [dite_eq_right hodd, dite_eq_left (by omega)]; exact doubleStar_dist_inl_inr k _ _

private theorem doubleStarOrderEquiv_isLeaf {k t : ℕ} (ht : t < 2 * k + 2)
    (h1 : 0 < t) (h2 : t < 2 * k + 1) :
    (doubleStar k k).IsLeaf (doubleStarOrderEquiv k ⟨t, ht⟩) := by
  simp only [doubleStarOrderEquiv, Equiv.coe_fn_mk]
  split_ifs <;> [omega; omega; exact isLeaf_doubleStar_inr_some k k _;
    exact isLeaf_doubleStar_inl_some k k _]

/-- The `k`-double star `D_k` (`1 ≤ k`) achieves its lower bound (`D_k ∈ 𝒯_{lb}`), with
`rn(D_k) = 2 * k + 3`. -/
theorem radioNumber_doubleStar {k : ℕ} (hk : 1 ≤ k) :
    (doubleStar k k).radioNumber (doubleStar k k).diam = 2 * k + 3 := by
  let G := doubleStar k k
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k)) = 2 * k + 2 := by simp; ring
  let u := (finCongr hcard).trans (doubleStarOrderEquiv k)
  have h0 : 0 < Fintype.card (Option (Fin k) ⊕ Option (Fin k)) := by omega
  have hu_eq : ∀ {t : ℕ} (ht : t < Fintype.card (Option (Fin k) ⊕ Option (Fin k))),
      u ⟨t, ht⟩ = doubleStarOrderEquiv k ⟨t, by omega⟩ :=
    fun ht ↦ congrArg (doubleStarOrderEquiv k) (Fin.ext rfl)
  have hW := weightCenterSet_doubleStar hk
  have ha : IsLowerBoundOrderEndpoints G u := (isLowerBoundOrderEndpoints_def G u).mpr
    ⟨h0, fun w hW' ↦ by
      have hl : .inl none ∈ G.weightCenterSet := by rw [hW]; simp
      have hr : .inr none ∈ G.weightCenterSet := by rw [hW]; simp
      rw [hW', Set.mem_singleton_iff] at hl hr; exact absurd (hl.trans hr.symm) (by simp),
    fun _ _ _ hW' ↦ by
      have hlast : (⟨Fintype.card (Option (Fin k) ⊕ Option (Fin k)) - 1,
          Nat.sub_lt h0 one_pos⟩ : Fin _) = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hlast, hu_eq, hu_eq, show doubleStarOrderEquiv k ⟨0, by omega⟩ = .inl none by
          simp [doubleStarOrderEquiv],
        show doubleStarOrderEquiv k ⟨2 * k + 1, by omega⟩ = .inr none by
          simp [doubleStarOrderEquiv], ← hW, hW']⟩
  have hb : IsLowerBoundOrderDist G u := (isLowerBoundOrderDist_def G u).mpr fun i j hij ↦ by
    rw [diam_doubleStar hk, centerParity_eq_zero_of_weightCenterSet_eq_pair hW (by simp)]
    have hconn := (isTree_doubleStar k k).connected
    let term : ℕ → ℕ := fun t ↦ if h : t + 1 < Fintype.card (Option (Fin k) ⊕ Option (Fin k)) then
      G.centroidDist (u ⟨t, by omega⟩) + G.centroidDist (u ⟨t + 1, h⟩) else 0
    change (∑ t ∈ Finset.Ico i.1 j.1, term t) + (3 + 1) ≤ G.dist (u i) (u j) + (j.1 - i.1) * (3 + 0)
    have hterm_eq : ∀ {t : ℕ} (ht : t + 1 < 2 * k + 2),
        term t = G.centroidDist (doubleStarOrderEquiv k ⟨t, by omega⟩) +
          G.centroidDist (doubleStarOrderEquiv k ⟨t + 1, ht⟩) := fun {t} ht ↦ by
      dsimp only [term]; rw [dite_eq_left (by omega), hu_eq, hu_eq]
    have hterm_le : ∀ t : ℕ, term t ≤ 2 := fun t ↦ by
      by_cases ht : t + 1 < 2 * k + 2
      · rw [hterm_eq ht, doubleStarOrderEquiv_centroidDist hk, doubleStarOrderEquiv_centroidDist hk]
        split_ifs <;> omega
      · dsimp only [term]; rw [dite_eq_right (by omega)]; omega
    have hterm_end : ∀ {t : ℕ}, t = 0 ∨ t = 2 * k → term t = 1 := by
      rintro t (rfl | rfl) <;>
        (rw [hterm_eq (by omega), doubleStarOrderEquiv_centroidDist hk,
          doubleStarOrderEquiv_centroidDist hk]
         simp [show k ≠ 0 by omega])
    have hsum_ico : ∀ a b : ℕ, ∑ t ∈ Finset.Ico a b, term t ≤ 2 * (b - a) := fun a b ↦
      (Finset.sum_le_sum fun t _ ↦ hterm_le t).trans (by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega)
    by_cases hstep : j.1 = i.1 + 1
    · rw [show Finset.Ico i.1 j.1 = {i.1} from by rw [hstep, Nat.Ico_succ_singleton],
        Finset.sum_singleton, hterm_eq (by omega), doubleStarOrderEquiv_centroidDist hk,
        doubleStarOrderEquiv_centroidDist hk]
      have hdist : G.dist (u i) (u j) = if i.1 = 0 ∨ i.1 = 2 * k then 2 else 3 := by
        rw [show i = ⟨i.1, i.isLt⟩ from rfl, show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hstep,
          hu_eq, hu_eq]; exact doubleStarOrderEquiv_dist_succ hk (by omega)
      rw [hdist]; split_ifs <;> omega
    · have hne_uv : u i ≠ u j := u.injective.ne hij.ne
      by_cases hend : i.1 = 0 ∨ j.1 = 2 * k + 1
      · have hs : ∑ t ∈ Finset.Ico i.1 j.1, term t ≤ 2 * (j.1 - i.1) - 1 := by
          rcases hend with hi0 | hj_last
          · rw [hi0, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j.1), Nat.zero_add,
              hterm_end (Or.inl rfl)]; have := hsum_ico 1 j.1; omega
          · rw [hj_last, Finset.sum_Ico_succ_top (by omega : i.1 ≤ 2 * k),
              hterm_end (Or.inr rfl)]; have := hsum_ico i.1 (2 * k); omega
        have : 1 ≤ G.dist (u i) (u j) := hconn.pos_dist_of_ne hne_uv; omega
      · have h3card : 3 ≤ Nat.card (Option (Fin k) ⊕ Option (Fin k)) := by
          rw [Nat.card_eq_fintype_card, hcard]; omega
        have hnadj : ¬ G.Adj (u i) (u j) := hconn.not_adj_of_isLeaf_of_isLeaf h3card
          (by rw [show i = ⟨i.1, i.isLt⟩ from rfl, hu_eq]
              exact doubleStarOrderEquiv_isLeaf _ (by omega) (by omega))
          (by rw [show j = ⟨j.1, j.isLt⟩ from rfl, hu_eq]
              exact doubleStarOrderEquiv_isLeaf _ (by omega) (by omega))
        have hdist : 2 ≤ G.dist (u i) (u j) := by
          have := hconn.one_lt_dist_of_ne_of_not_adj hne_uv hnadj; dsimp only [G]; omega
        have := hsum_ico i.1 j.1; omega
  have hres := IsTree.isRadioLabeling_of_lowerBoundOrder (isTree_doubleStar k k)
    ((isLowerBoundOrder_def _ _).mpr ⟨ha, hb⟩)
  rw [hres.2.2, treeRadioLowerBound_doubleStar hk]

/-- Every `k`-double star `D_k` (`1 ≤ k`) is a lower bound tree (`D_k ∈ 𝒯_{lb}`). -/
theorem isLowerBoundTree_doubleStar {k : ℕ} (hk : 1 ≤ k) :
    IsLowerBoundTree (doubleStar k k) :=
  (isLowerBoundTree_def _).mpr ⟨isTree_doubleStar k k,
    by rw [radioNumber_doubleStar hk, treeRadioLowerBound_doubleStar hk]⟩

end StarAndDoubleStarLowerBound

end Papers.arxiv_2303_06432
