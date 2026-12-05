module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import Papers.arxiv_2309_15196.MetricProperties
public import Papers.arxiv_2309_15196.TreeLowerBounds

/-!
# Exact Sierpiński Metric Dimension of Path-Tree Products

This module formalizes Theorem 2.6 of Section 2 of Henning, Klavžar, and Yero
(`arXiv:2309.15196v1`) under standard Lean axioms, together with a concrete intended-domain
evaluation on $(P_3, K_{1,3})$:

1. **Exact Sierpiński metric dimension when the first factor is a path (Theorem 2.6)**:
   `sierpinskiMetricDim_pathGraph_of_isTree` and
   `sierpinskiMetricDim_of_iso_pathGraph_of_not_iso_pathGraph`
   ($\dim_{\mathrm{S}}(P_n, T_2) = n(\dim(T_2) - 2) + 2$ for $n \ge 2$ and any finite non-path tree
   $T_2$).
2. **Concrete witness**: `sierpinskiMetricDim_pathGraph_three_starGraph_fin_four` evaluating
   $\dim_{\mathrm{S}}(P_3, K_{1,3}) = 2$.

## Main declarations

* `Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph_of_isTree`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_of_iso_pathGraph_of_not_iso_pathGraph`.
* `Papers.arxiv_2309_15196.sierpinskiMetricDim_pathGraph_three_starGraph_fin_four`.

## Source correspondence

* Section 2, Theorem 2.6:
  `sierpinskiMetricDim_pathGraph_of_isTree`,
  `sierpinskiMetricDim_of_iso_pathGraph_of_not_iso_pathGraph`,
  `sierpinskiMetricDim_pathGraph_three_starGraph_fin_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_15196

open SimpleGraph
open scoped Papers.arxiv_2309_15196

/-! ### 1. Exact Sierpiński Metric Dimension of Path-Tree Products -/

section PathTreeProducts

variable {V₁ V₂ : Type*}

/-- Every vertex in `pathGraph m` has degree at most `2`. -/
private lemma pathGraph_degree_le_two (m : ℕ) (j : Fin m) : (pathGraph m).degree j ≤ 2 := by
  rw [← (pathGraph m).card_neighborFinset_eq_degree j]
  by_contra hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < ((pathGraph m).neighborFinset j).card)
  rw [mem_neighborFinset, pathGraph_adj] at ha hb hc
  have := Fin.val_ne_of_ne hab
  have := Fin.val_ne_of_ne hac
  have := Fin.val_ne_of_ne hbc
  omega

/-- An endpoint `j` (`j.1 = 0` or `j.1 = m - 1`) of `pathGraph m` has degree at most `1`. -/
private lemma pathGraph_degree_le_one_of_eq_zero_or_sub_one {m : ℕ} (j : Fin m)
    (hj : j.1 = 0 ∨ j.1 = m - 1) : (pathGraph m).degree j ≤ 1 := by
  rw [← (pathGraph m).card_neighborFinset_eq_degree j]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [mem_neighborFinset, pathGraph_adj] at ha hb
  have := a.isLt
  have := b.isLt
  exact Fin.ext (by omega)

/-- Under a period-`4` two-valued map `f : Fin n → α` (`f i = u₁` when `i.1 % 4 < 2` and `u₂`
otherwise, with `u₁ ≠ u₂`), at most one neighbor `j` of `i` in `pathGraph n` takes any prescribed
value `w`. -/
private lemma card_filter_neighborFinset_pathGraph_mod_four_le_one {α : Type*} [DecidableEq α]
    {n : ℕ} {u₁ u₂ : α} (hu : u₁ ≠ u₂) (i : Fin n) (w : α) :
    (((pathGraph n).neighborFinset i).filter
      fun j : Fin n ↦ (if j.1 % 4 < 2 then u₁ else u₂) = w).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨ha_adj, ha_eq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb_adj, hb_eq⟩ := Finset.mem_filter.mp hb
  rw [mem_neighborFinset, pathGraph_adj] at ha_adj hb_adj
  by_contra hab
  have hval_ne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  have hpar : (a.1 % 4 < 2) ↔ ¬ (b.1 % 4 < 2) := by omega
  have heq : (if a.1 % 4 < 2 then u₁ else u₂) = (if b.1 % 4 < 2 then u₁ else u₂) :=
    ha_eq.trans hb_eq.symm
  by_cases ha4 : a.1 % 4 < 2
  · have hb4 : ¬ (b.1 % 4 < 2) := hpar.mp ha4
    simp only [ha4, hb4, ↓reduceIte] at heq
    exact hu heq
  · have hb4 : b.1 % 4 < 2 := by_contra fun hb4 ↦ ha4 (hpar.mpr hb4)
    simp only [ha4, hb4, ↓reduceIte] at heq
    exact hu heq.symm

/-- On `Fin n` with `2 ≤ n`, the indicator of the two distinct endpoints `0` and `n - 1` sums to
`2`. -/
private lemma sum_fin_endpoints_ite {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin n, if i = ⟨0, by omega⟩ ∨ i = ⟨n - 1, by omega⟩ then (1 : ℕ) else 0) = 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i = i₀ ∨ i = i₁) = {i₀, i₁} := by
    ext i; simp
  rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_pair hne]

/-- Every finite tree `T` possessing a branch vertex admits two distinct leaves `u₁ ≠ u₂` such
that every exterior branch vertex of `T` retains at least one terminal leaf outside `{u₁, u₂}`. -/
private lemma exists_leaf_pair_retaining_exteriorBranch [Finite V₂] {T : SimpleGraph V₂}
    (hT : T.IsTree) (hb : ∃ v : V₂, T.IsBranchVertex v) :
    ∃ u₁ u₂ : V₂, T.IsLeaf u₁ ∧ T.IsLeaf u₂ ∧ u₁ ≠ u₂ ∧
      ∀ b ∈ T.exteriorBranchSet, ∃ u ∈ T.terminalLeafSet b, u ≠ u₁ ∧ u ≠ u₂ := by
  classical
  have exists_pair_of_two_le_ncard : ∀ {S : Set V₂}, 2 ≤ S.ncard →
      ∃ a b : V₂, a ∈ S ∧ b ∈ S ∧ a ≠ b := by
    intro S hS
    rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)] at hS
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Finset.one_lt_card_iff (s := (Set.toFinite S).toFinset) |>.mp (by omega)
    exact ⟨a, b, (Set.Finite.mem_toFinset _).mp ha, (Set.Finite.mem_toFinset _).mp hb, hab⟩
  rcases hT.exists_two_exteriorBranch_ge_two_or_unique_branch hb with
    ⟨v₁, v₂, hv_ne, _, hd₁, _, hd₂⟩ | ⟨v, hv_uniq, _, hd₃⟩
  · rw [terminalDegree_def] at hd₁ hd₂
    obtain ⟨u₁, w₁, hu₁, hw₁, huw₁⟩ := exists_pair_of_two_le_ncard hd₁
    obtain ⟨u₂, w₂, hu₂, hw₂, huw₂⟩ := exists_pair_of_two_le_ncard hd₂
    have hdisj12 : Disjoint (T.terminalLeafSet v₁) (T.terminalLeafSet v₂) :=
      disjoint_terminalLeafSet_of_ne hv_ne
    have hu12 : u₁ ≠ u₂ := fun h ↦ Set.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₂)
    refine ⟨u₁, u₂, hu₁.isLeaf, hu₂.isLeaf, hu12, fun b hb_ext ↦ ?_⟩
    by_cases hbv₁ : b = v₁
    · subst hbv₁
      exact ⟨w₁, hw₁, huw₁.symm, fun h ↦ Set.disjoint_left.mp hdisj12 hw₁ (h ▸ hu₂)⟩
    · by_cases hbv₂ : b = v₂
      · subst hbv₂
        exact ⟨w₂, hw₂, fun h ↦ Set.disjoint_right.mp hdisj12 hw₂ (h ▸ hu₁), huw₂.symm⟩
      · obtain ⟨u, hu⟩ := isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mp hb_ext
        exact ⟨u, hu,
          fun h ↦ Set.disjoint_left.mp (disjoint_terminalLeafSet_of_ne hbv₁) hu (h ▸ hu₁),
          fun h ↦ Set.disjoint_left.mp (disjoint_terminalLeafSet_of_ne hbv₂) hu (h ▸ hu₂)⟩
  · rw [terminalDegree_def] at hd₃
    obtain ⟨u₁, hu₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (T.terminalLeafSet v).ncard ≠ 0)
    have hsub1 : ({u₁} : Set V₂) ⊆ T.terminalLeafSet v := Set.singleton_subset_iff.mpr hu₁
    have hncard_diff : 2 ≤ (T.terminalLeafSet v \ {u₁}).ncard := by
      rw [Set.ncard_sdiff hsub1 (Set.toFinite _), Set.ncard_singleton]
      omega
    obtain ⟨u₂, u₃, ⟨hu₂, hu21⟩, ⟨hu₃, hu31⟩, hu23⟩ := exists_pair_of_two_le_ncard hncard_diff
    rw [Set.mem_singleton_iff] at hu21 hu31
    refine ⟨u₁, u₂, hu₁.isLeaf, hu₂.isLeaf, Ne.symm hu21, fun b hb_ext ↦ ?_⟩
    obtain rfl : b = v := (hv_uniq b).mp hb_ext.isBranchVertex
    exact ⟨u₃, hu₃, hu31, hu23.symm⟩

/-- Leaf, branch-vertex, and exterior-branch characterizations in
`sierpinskiProd (pathGraph n) T₂ (fun i ↦ if i.1 % 4 < 2 then u₁ else u₂)` when `u₁ ≠ u₂` are
leaves of a finite tree `T₂` such that every exterior branch vertex of `T₂` retains a terminal leaf
outside `{u₁, u₂}`. -/
private lemma leaf_and_exteriorBranch_sierpinskiProd_pathGraph_mod_four [Finite V₂] {n : ℕ}
    (hn : 2 ≤ n) {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) (hb : ∃ v : V₂, T₂.IsBranchVertex v)
    {u₁ u₂ : V₂} (hu₁ : T₂.IsLeaf u₁) (hu₂ : T₂.IsLeaf u₂) (hu_ne : u₁ ≠ u₂)
    (hext_keep : ∀ b ∈ T₂.exteriorBranchSet, ∃ u ∈ T₂.terminalLeafSet b, u ≠ u₁ ∧ u ≠ u₂) :
    let f : Fin n → V₂ := fun i ↦ if i.1 % 4 < 2 then u₁ else u₂
    let X := sierpinskiProd (pathGraph n) T₂ f
    (∀ (i : Fin n) (w : V₂),
      X.IsLeaf (i, w) ↔ T₂.IsLeaf w ∧ ∀ j : Fin n, (pathGraph n).Adj i j → f j ≠ w) ∧
    (∀ (i : Fin n) (w : V₂), X.IsBranchVertex (i, w) ↔ T₂.IsBranchVertex w) ∧
    X.exteriorBranchSet = Set.univ ×ˢ T₂.exteriorBranchSet := by
  classical
  dsimp only
  let f : Fin n → V₂ := fun i ↦ if i.1 % 4 < 2 then u₁ else u₂
  let X := sierpinskiProd (pathGraph n) T₂ f
  have hf_leaf : ∀ j : Fin n, T₂.IsLeaf (f j) := fun j ↦ by
    dsimp [f]; split_ifs; exacts [hu₁, hu₂]
  have hnt₂ : Nontrivial V₂ := ⟨⟨u₁, u₂, hu_ne⟩⟩
  have hnb_pos : ∀ w : V₂, 1 ≤ (T₂.neighborSet w).ncard := by
    intro w
    obtain ⟨z, hzw⟩ := exists_ne w
    obtain ⟨p⟩ := hT₂.connected w z
    cases p with
    | nil => exact (hzw rfl).elim
    | @cons _ y _ hwy _ =>
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hwy⟩
  have hc_le_one : ∀ (i : Fin n) (w : V₂),
      {j ∈ (pathGraph n).neighborSet i | f j = w}.ncard ≤ 1 := by
    intro i w
    have hset : ({j ∈ (pathGraph n).neighborSet i | f j = w} : Set (Fin n)) =
        (((pathGraph n).neighborFinset i).filter fun j ↦ f j = w : Finset (Fin n)) := by
      ext j; simp
    rw [hset, Set.ncard_coe_finset]
    exact card_filter_neighborFinset_pathGraph_mod_four_le_one hu_ne i w
  have hc_eq_zero_of_ne : ∀ (i : Fin n) {w : V₂}, w ≠ u₁ → w ≠ u₂ →
      {j ∈ (pathGraph n).neighborSet i | f j = w}.ncard = 0 := by
    intro i w hw₁ hw₂
    have hempty : ({j ∈ (pathGraph n).neighborSet i | f j = w} : Set (Fin n)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun j ⟨_, hfj⟩ ↦ ?_
      dsimp [f] at hfj
      split_ifs at hfj
      · exact hw₁ hfj.symm
      · exact hw₂ hfj.symm
    rw [hempty, Set.ncard_empty]
  have hleaf_iff : ∀ (i : Fin n) (w : V₂),
      X.IsLeaf (i, w) ↔ T₂.IsLeaf w ∧ ∀ j : Fin n, (pathGraph n).Adj i j → f j ≠ w := by
    intro i w
    rw [isLeaf_iff_ncard_neighborSet_eq_one, isLeaf_iff_ncard_neighborSet_eq_one,
      ncard_neighborSet_sierpinskiProd]
    dsimp only
    have hpos := hnb_pos w
    constructor
    · intro h1
      have hc0 : {j ∈ (pathGraph n).neighborSet i | f j = w}.ncard = 0 := by omega
      have hempty := (Set.ncard_eq_zero (s := {j ∈ (pathGraph n).neighborSet i | f j = w})
        (Set.toFinite _)).mp hc0
      exact ⟨by omega, fun j hij hfj ↦ Set.eq_empty_iff_forall_notMem.mp hempty j ⟨hij, hfj⟩⟩
    · rintro ⟨hw1, hno⟩
      have hempty : ({j ∈ (pathGraph n).neighborSet i | f j = w} : Set (Fin n)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun j ⟨hij, hfj⟩ ↦ hno j hij hfj
      rw [hw1, hempty, Set.ncard_empty]
  have hbr_iff : ∀ (i : Fin n) (w : V₂), X.IsBranchVertex (i, w) ↔ T₂.IsBranchVertex w := by
    intro i w
    rw [isBranchVertex_iff_three_le_ncard_neighborSet (Set.toFinite _),
      isBranchVertex_iff_three_le_ncard_neighborSet (Set.toFinite _),
      ncard_neighborSet_sierpinskiProd]
    dsimp only
    by_cases hw : w = u₁ ∨ w = u₂
    · have hwl : T₂.IsLeaf w := hw.elim (fun h ↦ h ▸ hu₁) (fun h ↦ h ▸ hu₂)
      have hw1 : (T₂.neighborSet w).ncard = 1 := isLeaf_iff_ncard_neighborSet_eq_one.mp hwl
      have hc1 := hc_le_one i w
      rw [hw1]
      omega
    · push Not at hw
      rw [hc_eq_zero_of_ne i hw.1 hw.2, add_zero]
  have hterm_of : ∀ (i : Fin n) {b₀ u : V₂},
      T₂.IsTerminalLeafOf b₀ u → X.IsLeaf (i, u) → X.IsTerminalLeafOf (i, b₀) (i, u) := by
    intro i b₀ u hbu huX
    rw [isTerminalLeafOf_iff]
    refine ⟨(hbr_iff i b₀).mpr hbu.isBranchVertex, huX, ?_⟩
    rintro ⟨j, b'⟩ hb' hne
    have hb'₂ : T₂.IsBranchVertex b' := (hbr_iff j b').mp hb'
    rw [dist_sierpinskiProd_same_fst]
    by_cases hji : j = i
    · subst hji
      rw [dist_sierpinskiProd_same_fst]
      exact hbu.dist_lt hb'₂ fun h ↦ hne (Prod.ext rfl h)
    · obtain ⟨k₁, _, L, hk₁, -, hL, hgate⟩ :=
        exists_gate_dist_sierpinskiProd_of_ne (isTree_pathGraph.mpr (by omega : n ≠ 0))
          hT₂.connected f (Ne.symm hji)
      rw [hgate u b']
      have hfk₁_ne : f k₁ ≠ u := ((hleaf_iff i u).mp huX).2 k₁ hk₁
      obtain ⟨y, ⟨hy_adj, hu_mem⟩, -⟩ :=
        hT₂.existsUnique_adj_mem_bridgeReachSet_of_isTerminalLeafOf hbu
      have hfk₁_not : f k₁ ∉ T₂.bridgeReachSet y b₀ := fun hmem ↦
        hfk₁_ne ((hT₂.isLeaf_iff_eq_of_mem_terminal_bridgeReachSet hbu hy_adj hu_mem hmem).mp
          (hf_leaf k₁))
      have hbr_yb₀ : T₂.IsBridge s(y, b₀) := hT₂.isBridge_of_adj hy_adj.symm
      have hfk₁_swap : f k₁ ∈ T₂.bridgeReachSet b₀ y :=
        (hT₂.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_yb₀ (f k₁)).mpr hfk₁_not
      have hd_ufk₁ := hbr_yb₀.dist_eq_add_one_add_of_adj hy_adj.symm hu_mem hfk₁_swap
      have hd_ub₀ := hbr_yb₀.dist_eq_add_one_add_of_adj hy_adj.symm hu_mem
        (T₂.self_mem_bridgeReachSet b₀ y)
      rw [dist_self, add_zero] at hd_ub₀
      omega
  refine ⟨hleaf_iff, hbr_iff, ?_⟩
  ext ⟨i, b⟩
  rw [mem_exteriorBranchSet_iff, isExteriorBranchVertex_iff_nonempty_terminalLeafSet,
    Set.mem_prod]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, u⟩, hterm⟩
    have hu₂_l : T₂.IsLeaf u := ((hleaf_iff j u).mp hterm.isLeaf).1
    obtain ⟨b₀, hb₀, -⟩ := hT₂.existsUnique_isTerminalLeafOf hb hu₂_l
    have heq := hterm.eq_of_isTerminalLeafOf (hterm_of j hb₀ hterm.isLeaf)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact isExteriorBranchVertex_iff_nonempty_terminalLeafSet.mpr ⟨u, hb₀⟩
  · intro hb_ext
    obtain ⟨u, hub, hu1, hu2⟩ := hext_keep b hb_ext
    have huX : X.IsLeaf (i, u) := (hleaf_iff i u).mpr ⟨hub.isLeaf, fun j _ hfj ↦ by
      dsimp [f] at hfj
      split_ifs at hfj
      · exact hu1 hfj.symm
      · exact hu2 hfj.symm⟩
    exact ⟨(i, u), hterm_of i hub huX⟩

/-- Upper bound in Theorem 2.6: for `2 ≤ n` and any finite tree `T₂` with a branch vertex, the
alternating leaf-pair connection map yields a Sierpiński product
`sierpinskiProd (pathGraph n) T₂ f` of metric dimension `n * (T₂.metricDim - 2) + 2`. -/
private lemma exists_metricDim_sierpinskiProd_pathGraph_eq [Finite V₂] {n : ℕ} (hn : 2 ≤ n)
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) (hb : ∃ v : V₂, T₂.IsBranchVertex v) :
    ∃ f : Fin n → V₂,
      (sierpinskiProd (pathGraph n) T₂ f).metricDim = n * (T₂.metricDim - 2) + 2 := by
  classical
  have : Fintype V₂ := Fintype.ofFinite V₂
  obtain ⟨u₁, u₂, hu₁, hu₂, hu_ne, hext_keep⟩ := exists_leaf_pair_retaining_exteriorBranch hT₂ hb
  obtain ⟨hleaf_iff, hbr_iff, hext_eq⟩ :=
    leaf_and_exteriorBranch_sierpinskiProd_pathGraph_mod_four hn hT₂ hb hu₁ hu₂ hu_ne hext_keep
  let f : Fin n → V₂ := fun i ↦ if i.1 % 4 < 2 then u₁ else u₂
  let X := sierpinskiProd (pathGraph n) T₂ f
  have hX_tree : X.IsTree := isTree_sierpinskiProd (isTree_pathGraph.mpr (by omega)) hT₂ f
  have hf_leaf : ∀ j : Fin n, T₂.IsLeaf (f j) := fun j ↦ by
    dsimp [f]; split_ifs; exacts [hu₁, hu₂]
  have hleaf_ge_two : 2 ≤ T₂.leafSet.ncard := by
    have hle := Set.ncard_le_ncard (Set.pair_subset (s := T₂.leafSet) hu₁ hu₂) (Set.toFinite _)
    rwa [Set.ncard_pair hu_ne] at hle
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hfib_leaf_card : ∀ i : Fin n,
      (X.leafFinset.filter fun p ↦ p.1 = i).card =
        (T₂.leafSet.ncard - 2) + (if i = i₀ ∨ i = i₁ then 1 else 0) := by
    intro i
    let Di : Finset V₂ := ((pathGraph n).neighborFinset i).image f
    have hDi_sub : Di ⊆ T₂.leafFinset := fun w hw ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact mem_leafFinset.mpr (hf_leaf j)
    have hbij : (X.leafFinset.filter fun p ↦ p.1 = i).card = (T₂.leafFinset \ Di).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        (fun w hw ↦ ?_)
      · obtain ⟨hp_leaf, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hw_l, hw_no⟩ := (hleaf_iff p.1 p.2).mp (mem_leafFinset.mp hp_leaf)
        refine Finset.mem_sdiff.mpr ⟨mem_leafFinset.mpr hw_l, fun hmem ↦ ?_⟩
        obtain ⟨j, hj_nb, hfj⟩ := Finset.mem_image.mp hmem
        exact hw_no j ((pathGraph n).mem_neighborFinset p.1 j |>.mp hj_nb) hfj
      · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · obtain ⟨hw_l, hw_not⟩ := Finset.mem_sdiff.mp hw
        refine ⟨(i, w), Finset.mem_filter.mpr ⟨mem_leafFinset.mpr ((hleaf_iff i w).mpr
          ⟨mem_leafFinset.mp hw_l, fun j hij hfj ↦ hw_not (Finset.mem_image.mpr
            ⟨j, (pathGraph n).mem_neighborFinset i j |>.mpr hij, hfj⟩)⟩), rfl⟩, rfl⟩
    have hDi_card : Di.card = if i = i₀ ∨ i = i₁ then 1 else 2 := by
      by_cases hi : i = i₀ ∨ i = i₁
      · simp only [hi, ↓reduceIte]
        rcases hi with rfl | rfl
        · have hnb : (pathGraph n).neighborFinset i₀ = {⟨1, by omega⟩} := by
            ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
              i₀]; omega
          rw [show Di = {f ⟨1, by omega⟩} by simp [Di, hnb], Finset.card_singleton]
        · have hnb : (pathGraph n).neighborFinset i₁ = {⟨n - 2, by omega⟩} := by
            ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff,
              i₁]; have := j.isLt; omega
          rw [show Di = {f ⟨n - 2, by omega⟩} by simp [Di, hnb], Finset.card_singleton]
      · simp only [hi, ↓reduceIte]; push Not at hi
        have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi.1 (Fin.ext h)
        have hi_lt : i.1 < n - 1 := by
          have := i.isLt; have : i.1 ≠ n - 1 := Fin.val_ne_of_ne hi.2; omega
        let jm : Fin n := ⟨i.1 - 1, by omega⟩
        let jp : Fin n := ⟨i.1 + 1, by omega⟩
        have hnb : (pathGraph n).neighborFinset i = {jm, jp} := by
          ext j; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, jm, jp]; omega
        have hfj_ne : f jm ≠ f jp := by
          dsimp [f, jm, jp]
          by_cases h4 : (i.1 - 1) % 4 < 2
          · have h4' : ¬ ((i.1 + 1) % 4 < 2) := by omega
            simp only [h4, h4', ↓reduceIte]; exact hu_ne
          · have h4' : (i.1 + 1) % 4 < 2 := by omega
            simp only [h4, h4', ↓reduceIte]; exact hu_ne.symm
        rw [show Di = {f jm, f jp} by simp [Di, hnb], Finset.card_pair hfj_ne]
    have hsdiff : (T₂.leafFinset \ Di).card + Di.card = T₂.leafFinset.card :=
      Finset.card_sdiff_add_card_eq_card hDi_sub
    rw [← hbij, card_leafFinset_eq_ncard_leafSet, hDi_card] at hsdiff
    by_cases hi : i = i₀ ∨ i = i₁ <;> simp only [hi, ↓reduceIte] at hsdiff ⊢ <;> omega
  have hX_leaf_ncard : X.leafSet.ncard = n * (T₂.leafSet.ncard - 2) + 2 := by
    rw [← card_leafFinset_eq_ncard_leafSet,
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun p _ ↦ Finset.mem_univ p.1)]
    calc ∑ i : Fin n, (X.leafFinset.filter fun p ↦ p.1 = i).card
        = ∑ i : Fin n, ((T₂.leafSet.ncard - 2) + (if i = i₀ ∨ i = i₁ then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hfib_leaf_card i
      _ = (∑ _i : Fin n, (T₂.leafSet.ncard - 2)) +
          ∑ i : Fin n, (if i = i₀ ∨ i = i₁ then 1 else 0) := Finset.sum_add_distrib
      _ = n * (T₂.leafSet.ncard - 2) + 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            sum_fin_endpoints_ite hn]
  have ⟨b₀, hb₀⟩ := hb
  have hbX : ∃ p : Fin n × V₂, X.IsBranchVertex p := ⟨(i₀, b₀), (hbr_iff i₀ b₀).mpr hb₀⟩
  refine ⟨f, ?_⟩
  rw [hX_tree.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hbX, hX_leaf_ncard,
    hext_eq, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
    hT₂.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb]
  have hdim_ge : 2 ≤ T₂.leafSet.ncard - T₂.exteriorBranchSet.ncard := by
    rw [← hT₂.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb]
    exact hT₂.two_le_metricDim_of_exists_isBranchVertex hb
  set E₂ := T₂.exteriorBranchSet.ncard
  let d := T₂.leafSet.ncard - E₂ - 2
  have hL₂ : T₂.leafSet.ncard = E₂ + 2 + d := by omega
  rw [hL₂, show E₂ + 2 + d - 2 = E₂ + d by omega, show E₂ + 2 + d - E₂ - 2 = d by omega,
    Nat.mul_add]
  omega

/-- For `2 ≤ n` and any finite tree `T₂` that is not isomorphic to
`pathGraph (Fintype.card V₂)`, the Sierpiński metric dimension of `pathGraph n` and `T₂` equals
`n * (T₂.metricDim - 2) + 2`. -/
theorem sierpinskiMetricDim_pathGraph_of_isTree [Fintype V₂]
    {n : ℕ} (hn : 2 ≤ n) {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree)
    (hpath : ¬ Nonempty (T₂ ≃g pathGraph (Fintype.card V₂))) :
    sierpinskiMetricDim (pathGraph n) T₂ = n * (T₂.metricDim - 2) + 2 := by
  classical
  have hb : ∃ v : V₂, T₂.IsBranchVertex v := by
    by_contra hnb
    exact hpath (hT₂.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph.mp hnb)
  have hd2 : 2 ≤ T₂.metricDim := hT₂.two_le_metricDim_of_exists_isBranchVertex hb
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ := exists_metricDim_sierpinskiProd_pathGraph_eq hn hT₂ hb
    exact (sierpinskiMetricDim_le _ _ f).trans_eq hf
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨n - 1, by omega⟩
    have hpt : ∀ i : Fin n,
        ((T₂.metricDim : ℤ) - 2) + (if i = i₀ ∨ i = i₁ then 1 else 0) ≤
          max (0 : ℤ) ((T₂.metricDim : ℤ) - ((pathGraph n).degree i : ℤ)) := by
      intro i
      by_cases hi : i = i₀ ∨ i = i₁
      · simp only [hi, ↓reduceIte]
        have hj : i.1 = 0 ∨ i.1 = n - 1 :=
          hi.imp (fun h ↦ by simp [h, i₀]) (fun h ↦ by simp [h, i₁])
        have hdeg := pathGraph_degree_le_one_of_eq_zero_or_sub_one i hj
        omega
      · simp only [hi, ↓reduceIte]
        have hdeg := pathGraph_degree_le_two n i
        omega
    have hsum_lb : ((n * (T₂.metricDim - 2) + 2 : ℕ) : ℤ) ≤
        ∑ i : Fin n, max (0 : ℤ) ((T₂.metricDim : ℤ) - ((pathGraph n).degree i : ℤ)) := by
      have hite_z : (∑ i : Fin n, if i = i₀ ∨ i = i₁ then (1 : ℤ) else 0) = 2 := by
        have hnat := sum_fin_endpoints_ite hn
        exact_mod_cast hnat
      calc ((n * (T₂.metricDim - 2) + 2 : ℕ) : ℤ)
          = (n : ℤ) * ((T₂.metricDim : ℤ) - 2) + 2 := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd2, Nat.cast_ofNat]
        _ = (∑ _i : Fin n, ((T₂.metricDim : ℤ) - 2)) +
            ∑ i : Fin n, (if i = i₀ ∨ i = i₁ then (1 : ℤ) else 0) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hite_z]
        _ = ∑ i : Fin n, (((T₂.metricDim : ℤ) - 2) +
            (if i = i₀ ∨ i = i₁ then 1 else 0)) := Finset.sum_add_distrib.symm
        _ ≤ ∑ i : Fin n, max (0 : ℤ) ((T₂.metricDim : ℤ) - ((pathGraph n).degree i : ℤ)) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
    have hle_z := hsum_lb.trans
      (sum_max_metricDim_sub_degree_le_sierpinskiMetricDim
        (isTree_pathGraph.mpr (by omega)) hT₂)
    exact Int.ofNat_le.mp hle_z

/-- Isomorphism-invariant form: if `T₁` on a nontrivial finite type `V₁` is isomorphic to
`pathGraph (Fintype.card V₁)` and `T₂` is a finite tree not isomorphic to
`pathGraph (Fintype.card V₂)`, then
`sierpinskiMetricDim T₁ T₂ = Fintype.card V₁ * (T₂.metricDim - 2) + 2`. -/
theorem sierpinskiMetricDim_of_iso_pathGraph_of_not_iso_pathGraph
    [Fintype V₁] [Fintype V₂] [Nontrivial V₁] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hp₁ : Nonempty (T₁ ≃g pathGraph (Fintype.card V₁)))
    (hT₂ : T₂.IsTree) (hpath₂ : ¬ Nonempty (T₂ ≃g pathGraph (Fintype.card V₂))) :
    sierpinskiMetricDim T₁ T₂ = Fintype.card V₁ * (T₂.metricDim - 2) + 2 := by
  obtain ⟨e₁⟩ := hp₁
  have hn : 2 ≤ Fintype.card V₁ := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
  exact (sierpinskiMetricDim_eq_of_iso e₁ Iso.refl).trans
    (sierpinskiMetricDim_pathGraph_of_isTree hn hT₂ hpath₂)

end PathTreeProducts

/-! ### 2. Concrete Intended-Domain Witness -/

section Witnesses

/-- Concrete intended-domain witness for `sierpinskiMetricDim_pathGraph_of_isTree` on the path
`pathGraph 3` and the non-path claw `starGraph (0 : Fin 4)` ($K_{1,3}$):
`sierpinskiMetricDim (pathGraph 3) (starGraph (0 : Fin 4)) = 2`. -/
theorem sierpinskiMetricDim_pathGraph_three_starGraph_fin_four :
    sierpinskiMetricDim (pathGraph 3) (starGraph (0 : Fin 4)) = 2 := by
  have hst : (starGraph (0 : Fin 4)).IsTree := isTree_starGraph 0
  have hnot_path : ¬ Nonempty (starGraph (0 : Fin 4) ≃g pathGraph (Fintype.card (Fin 4))) :=
    fun hp ↦ (hst.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph.mpr hp)
      ⟨0, isTree_and_metricDim_starGraph_fin_four.2.1⟩
  rw [sierpinskiMetricDim_pathGraph_of_isTree (by decide) hst hnot_path,
    isTree_and_metricDim_starGraph_fin_four.2.2]

end Witnesses

end Papers.arxiv_2309_15196
