module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14663.WeightedInterDisk
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inter-center weighted disk Dijkstra (`arXiv:2307.14663`, Section 4.1(b))

This module formalizes Section 4.1(b) of `arXiv:2307.14663` (`main.tex:706-858`):
1. The balanced search tree data structures `T_U` and `T_R` (`DiskTree`, `searchSuffix`,
   `queryUTree`, `queryRTree`) with canonical suffix decompositions of size `≤ height + 1`.
2. **Lemma 2** (`lem:Utree`, `main.tex:760-762`) and full constrained nearest-neighbor optimality
   of `queryUTree`.
3. **Lemma 3** (`lem:Rtree`, `main.tex:807-809`) and full constrained `δ`-weighted nearest-neighbor
   optimality of `queryRTree`.
4. The dynamic constrained bichromatic closest-pair specification `constrainedBCPSpec` and
   shortest-path-tree Dijkstra client `dijkstraInterCenter` for arbitrary (not necessarily
   disjoint) disks, together with **Theorem 4** (`thm:weight2`, `main.tex:846-849`, `O(n log^6 n)`
   `CostHoare` bound composing dynamic `Vor₁, Vor₂`, balanced trees `T_U, T_R`, and Chan's
   `O(log n)` NN-to-BCP overhead).

## Main definitions

* `Papers.arxiv_2307_14663.DiskTree`, `DiskTree.searchSuffix`, `queryUTree`, `queryRTree`:
  balanced binary search trees `T_U` and `T_R` over dynamic Voronoi diagrams.
* `Papers.arxiv_2307_14663.ConstrainedBCPOp`, `constrainedBCPSpec`, `dijkstraInterCenter`:
  constrained BCP specification and inter-center shortest-path-tree Dijkstra client.

## Main results

* `Papers.arxiv_2307_14663.lem_Utree`, `queryUTree_spec`: Lemma 2 (`main.tex:760-762`).
* `Papers.arxiv_2307_14663.lem_Rtree`, `queryRTree_spec`: Lemma 3 (`main.tex:807-809`).
* `Papers.arxiv_2307_14663.weight2`: Theorem 4 (`thm:weight2`, `main.tex:846-849`).
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Balanced binary search trees `T_U` and `T_R` (`main.tex:727-835`) -/

/-- A nonempty binary search tree storing disk indices of `Fin n` at its leaves (`T_U` and `T_R`
in `main.tex:727-804`). -/
inductive DiskTree (n : ℕ) where
  /-- Leaf storing a single disk index `i`. -/
  | leaf (i : Fin n)
  /-- Internal node with left and right subtrees. -/
  | node (left right : DiskTree n)

namespace DiskTree

/-- In-order list of disk indices stored at the leaves of `t`. -/
def leaves {n : ℕ} : DiskTree n → List (Fin n)
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- Finite set of disk indices stored at the leaves of `t`. -/
def leafSet {n : ℕ} (t : DiskTree n) : Finset (Fin n) :=
  t.leaves.toFinset

/-- Height of `t` (number of edges on a longest root-to-leaf path). -/
def height {n : ℕ} : DiskTree n → ℕ
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- The leaves of `t` are sorted in nondecreasing order of `key`. -/
def SortedBy {n : ℕ} (key : Fin n → ℝ) (t : DiskTree n) : Prop :=
  t.leaves.Pairwise (fun a b => key a ≤ key b)

/-- Union of leaf sets over a list of canonical subtrees. -/
def unionLeafSets {n : ℕ} (ts : List (DiskTree n)) : Finset (Fin n) :=
  ts.foldr (fun t acc => t.leafSet ∪ acc) ∅

/-- Search for the leftmost leaf satisfying `pred` (tested on subtree leaf sets via `Vor₁`) and
collect the canonical suffix decomposition of all leaves to its right, including the leaf itself
(`main.tex:735-758, 794-804`). -/
def searchSuffix {n : ℕ} (pred : Finset (Fin n) → Bool) :
    DiskTree n → Option (Fin n × List (DiskTree n))
  | .leaf i => if pred {i} then some (i, [.leaf i]) else none
  | .node l r =>
    if pred l.leafSet then
      match l.searchSuffix pred with
      | some (w₀, ts) => some (w₀, ts ++ [r])
      | none => none
    else
      r.searchSuffix pred

/-- Leaf set of a leaf node is a singleton. -/
@[simp] theorem leafSet_leaf {n : ℕ} (i : Fin n) : (DiskTree.leaf i).leafSet = {i} := by
  simp [leafSet, leaves]

/-- Leaf set of an internal node is the union of its children's leaf sets. -/
@[simp] theorem leafSet_node {n : ℕ} (l r : DiskTree n) :
    (DiskTree.node l r).leafSet = l.leafSet ∪ r.leafSet := by
  simp [leafSet, leaves]

/-- `unionLeafSets` distributes over list append. -/
theorem unionLeafSets_append {n : ℕ} (ts₁ ts₂ : List (DiskTree n)) :
    unionLeafSets (ts₁ ++ ts₂) = unionLeafSets ts₁ ∪ unionLeafSets ts₂ := by
  induction ts₁ with
  | nil => simp [unionLeafSets]
  | cons t ts ih =>
    simp only [unionLeafSets, List.cons_append, List.foldr_cons]
    change t.leafSet ∪ unionLeafSets (ts ++ ts₂) =
      (t.leafSet ∪ unionLeafSets ts) ∪ unionLeafSets ts₂
    rw [ih, Finset.union_assoc]

/-- Membership in `unionLeafSets` means membership in the leaf set of some canonical subtree. -/
theorem mem_unionLeafSets_iff {n : ℕ} {ts : List (DiskTree n)} {x : Fin n} :
    x ∈ unionLeafSets ts ↔ ∃ sub ∈ ts, x ∈ sub.leafSet := by
  induction ts with
  | nil => simp [unionLeafSets]
  | cons t tl ih =>
    simp only [unionLeafSets, List.foldr_cons, Finset.mem_union, List.mem_cons]
    change x ∈ t.leafSet ∨ x ∈ unionLeafSets tl ↔ ∃ sub, (sub = t ∨ sub ∈ tl) ∧ x ∈ sub.leafSet
    rw [ih]
    constructor
    · rintro (h | ⟨sub, hsub, hx⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨sub, Or.inr hsub, hx⟩
    · rintro ⟨sub, rfl | hsub, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨sub, hsub, hx⟩

/-- Exact specification of `searchSuffix`: finds the leftmost leaf satisfying `p` and decomposes
its suffix into at most `t.height + 1` canonical subtrees whose union contains all leaves
satisfying `p` and has every element `≥ key w₀`. -/
theorem searchSuffix_spec {n : ℕ} (key : Fin n → ℝ) (p : Fin n → Prop)
    (pred : Finset (Fin n) → Bool)
    (hpred : ∀ S : Finset (Fin n), pred S = true ↔ ∃ x ∈ S, p x) :
    ∀ t : DiskTree n, t.SortedBy key →
      (t.searchSuffix pred = none ↔ ∀ x ∈ t.leafSet, ¬ p x) ∧
      ∀ w₀ ts, t.searchSuffix pred = some (w₀, ts) →
        w₀ ∈ t.leafSet ∧ p w₀ ∧ ts.length ≤ t.height + 1 ∧
        w₀ ∈ unionLeafSets ts ∧ unionLeafSets ts ⊆ t.leafSet ∧
        (∀ x ∈ unionLeafSets ts, key w₀ ≤ key x) ∧
        (∀ x ∈ t.leafSet, p x → x ∈ unionLeafSets ts) := by
  intro t
  induction t with
  | leaf i =>
    intro _
    simp only [searchSuffix, leafSet_leaf, height]
    by_cases h : pred {i} = true
    · obtain ⟨x, hx, hpx⟩ := (hpred {i}).mp h
      rcases Finset.mem_singleton.mp hx with rfl
      simp only [h, ↓reduceIte, Option.some_ne_none, false_iff, not_forall, not_not,
        Option.some.injEq, Prod.mk.injEq]
      refine ⟨⟨x, Finset.mem_singleton_self x, hpx⟩, ?_⟩
      rintro w₀ ts ⟨rfl, rfl⟩
      refine ⟨Finset.mem_singleton_self _, hpx, by simp, ?_, ?_, ?_, ?_⟩
      · simp [unionLeafSets]
      · simp [unionLeafSets]
      · intro y hy
        simp only [unionLeafSets, List.foldr_cons, List.foldr_nil, leafSet_leaf,
          Finset.union_empty, Finset.mem_singleton] at hy
        subst hy; exact le_rfl
      · intro y hy _; simp [unionLeafSets, Finset.mem_singleton.mp hy]
    · have hf : pred {i} = false := Bool.eq_false_iff.mpr h
      have hnp : ¬ p i := fun hpi => h ((hpred {i}).mpr ⟨i, Finset.mem_singleton_self i, hpi⟩)
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [hnp], fun _ _ h => by cases h⟩
  | node l r ihl ihr =>
    intro hsort
    have hpair := List.pairwise_append.mp hsort
    have hsortL : l.SortedBy key := hpair.1
    have hsortR : r.SortedBy key := hpair.2.1
    have hcross : ∀ a ∈ l.leafSet, ∀ b ∈ r.leafSet, key a ≤ key b := by
      intro a ha b hb
      exact hpair.2.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
    obtain ⟨hnoneL, hsomeL⟩ := ihl hsortL
    obtain ⟨hnoneR, hsomeR⟩ := ihr hsortR
    simp only [searchSuffix, leafSet_node, height]
    by_cases hl : pred l.leafSet = true
    · obtain ⟨x₀, hx₀L, hpx₀⟩ := (hpred l.leafSet).mp hl
      have hneL : l.searchSuffix pred ≠ none := fun h => (hnoneL.mp h) x₀ hx₀L hpx₀
      cases hls : l.searchSuffix pred with
      | none => exact absurd hls hneL
      | some res =>
        rcases res with ⟨w₀, ts⟩
        obtain ⟨hwL, hpw, hlen, hwU, hsub, hkey, hcov⟩ := hsomeL w₀ ts hls
        simp only [hl, ↓reduceIte, Option.some_ne_none, false_iff, not_forall, not_not,
          Option.some.injEq, Prod.mk.injEq]
        refine ⟨⟨x₀, Finset.mem_union_left _ hx₀L, hpx₀⟩, ?_⟩
        rintro w₁ ts₁ ⟨rfl, rfl⟩
        have hunion : unionLeafSets (ts ++ [r]) = unionLeafSets ts ∪ r.leafSet := by
          rw [unionLeafSets_append]; simp [unionLeafSets]
        refine ⟨Finset.mem_union_left _ hwL, hpw, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          have : l.height ≤ max l.height r.height := le_max_left _ _
          omega
        · rw [hunion]; exact Finset.mem_union_left _ hwU
        · rw [hunion]; exact Finset.union_subset_union hsub Finset.Subset.rfl
        · intro x hx
          rw [hunion, Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact hkey x hx
          · exact hcross w₀ hwL x hx
        · intro x hx hpx
          rw [hunion]
          rcases Finset.mem_union.mp hx with hxL | hxR
          · exact Finset.mem_union_left _ (hcov x hxL hpx)
          · exact Finset.mem_union_right _ hxR
    · have hlf : pred l.leafSet = false := Bool.eq_false_iff.mpr hl
      have hnoL : ∀ x ∈ l.leafSet, ¬ p x := fun x hx hpx => hl ((hpred l.leafSet).mpr ⟨x, hx, hpx⟩)
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [hnoneR]
        constructor
        · intro hR x hx
          rcases Finset.mem_union.mp hx with hxL | hxR
          · exact hnoL x hxL
          · exact hR x hxR
        · intro hLR x hxR
          exact hLR x (Finset.mem_union_right _ hxR)
      · intro w₀ ts hrs
        obtain ⟨hwR, hpw, hlen, hwU, hsub, hkey, hcov⟩ := hsomeR w₀ ts hrs
        refine ⟨Finset.mem_union_right _ hwR, hpw, ?_, hwU,
          hsub.trans Finset.subset_union_right, hkey, ?_⟩
        · have : r.height ≤ max l.height r.height := le_max_right _ _
          omega
        · intro x hx hpx
          rcases Finset.mem_union.mp hx with hxL | hxR
          · exact absurd hpx (hnoL x hxL)
          · exact hcov x hxR hpx

end DiskTree

/-! ### Lemmas 2 & 3 (`lem:Utree`, `lem:Rtree`, `main.tex:760-835`) -/

/-- **Lemma 2** (`lem:Utree`, `main.tex:760-762`): If `D'_0` is the disk at the leftmost leaf `w_0`
of `T_U` with `dist(D_q, D'_0) ≤ r`, and `D'` is any disk in `U_{w_0}^+` (so `ρ_{D'_0} ≤ ρ_{D'}`)
with `‖c_{D_q} - c_{D'}‖ ≤ ‖c_{D_q} - c_{D'_0}‖`, then `dist(D_q, D') ≤ r`. -/
theorem lem_Utree {D_q D'₀ D' : Disk} {r : ℝ}
    (hrho : (D'₀.radius : ℝ) ≤ (D'.radius : ℝ))
    (hdist : dist D_q.center D'.center ≤ dist D_q.center D'₀.center)
    (h0 : Disk.diskDist D_q D'₀ ≤ r) :
    Disk.diskDist D_q D' ≤ r := by
  rw [Disk.diskDist_eq_dist] at h0 ⊢
  linarith

/-- **Lemma 3** (`lem:Rtree`, `main.tex:807-809`): If `D_0` is the disk at the leftmost leaf `w_0`
of `T_R` with `dist(D_0, D'_q) ≤ r`, and `D` is any disk in `R_{w_0}^+` (so
`δ(D_0) + ρ_{D_0} ≤ δ(D) + ρ_D`) with `δ(D) + ‖c_D - c_{D'_q}‖ ≤ δ(D_0) + ‖c_{D_0} - c_{D'_q}‖`,
then `dist(D, D'_q) ≤ r`. -/
theorem lem_Rtree {D₀ D D'_q : Disk} {δ₀ δD r : ℝ}
    (hkey : δ₀ + (D₀.radius : ℝ) ≤ δD + (D.radius : ℝ))
    (hdist : δD + dist D.center D'_q.center ≤ δ₀ + dist D₀.center D'_q.center)
    (h0 : Disk.diskDist D₀ D'_q ≤ r) :
    Disk.diskDist D D'_q ≤ r := by
  rw [Disk.diskDist_eq_dist] at h0 ⊢
  linarith

/-- Query `T_U` with a disk `D_q ∈ R`: finds the leftmost leaf `w_0` via `Vor₁` queries and
returns the inter-center nearest neighbor of `D_q` across the `≤ height + 1` canonical suffix
subtrees via `Vor₂` queries (`main.tex:735-758`). -/
noncomputable def queryUTree {n : ℕ} (D : Fin n → Disk) (r : ℝ)
    (t : DiskTree n) (D_q : Disk) : Option (Fin n) :=
  let vor1Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun j => dist D_q.center (D j).center - (D j).radius) with
    | none => false
    | some j =>
      @decide (dist D_q.center (D j).center - (D j).radius ≤ D_q.radius + r)
        (Classical.propDecidable _)
  match t.searchSuffix vor1Pred with
  | none => none
  | some (_, ts) =>
    let cands : Finset (Fin n) :=
      (ts.filterMap (fun sub => minByFinset sub.leafSet (fun j => dist D_q.center (D j).center)))
        |>.toFinset
    minByFinset cands (fun j => dist D_q.center (D j).center)

/-- Full correctness and optimality of `queryUTree` (applying Lemma 2, `lem:Utree`):
returns `none` iff no disk `D_j` in `T_U` satisfies `dist(D_q, D_j) ≤ r`; otherwise returns an
exact constrained inter-center nearest neighbor `j* ∈ T_U` satisfying `dist(D_q, D_{j*}) ≤ r`. -/
theorem queryUTree_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (t : DiskTree n) (D_q : Disk)
    (hsort : t.SortedBy (fun j => (D j).radius)) :
    (queryUTree D r t D_q = none ↔ ∀ j ∈ t.leafSet, r < Disk.diskDist D_q (D j)) ∧
    ∀ jStar, queryUTree D r t D_q = some jStar →
      jStar ∈ t.leafSet ∧ Disk.diskDist D_q (D jStar) ≤ r ∧
      ∀ j ∈ t.leafSet, Disk.diskDist D_q (D j) ≤ r →
        dist D_q.center (D jStar).center ≤ dist D_q.center (D j).center := by
  let vor1Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun j => dist D_q.center (D j).center - (D j).radius) with
    | none => false
    | some j =>
      @decide (dist D_q.center (D j).center - (D j).radius ≤ D_q.radius + r)
        (Classical.propDecidable _)
  have hpred : ∀ S : Finset (Fin n),
      vor1Pred S = true ↔ ∃ j ∈ S, Disk.diskDist D_q (D j) ≤ r := by
    intro S
    dsimp only [vor1Pred]
    cases hmin : minByFinset S (fun j => dist D_q.center (D j).center - (D j).radius) with
    | none =>
      have hS : S = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      subst hS; simp
    | some j₀ =>
      have hj₀_mem : j₀ ∈ S := minByFinset_mem hmin
      simp only [decide_eq_true_eq]
      constructor
      · intro hle
        refine ⟨j₀, hj₀_mem, ?_⟩
        rw [Disk.diskDist_eq_dist]; linarith
      · rintro ⟨j, hjS, hle⟩
        have hmin_le := minByFinset_le hmin hjS
        rw [Disk.diskDist_eq_dist] at hle
        linarith
  obtain ⟨hnone, hsome⟩ :=
    DiskTree.searchSuffix_spec (fun j => (D j).radius)
      (fun j => Disk.diskDist D_q (D j) ≤ r) vor1Pred hpred t hsort
  dsimp only [queryUTree]
  cases hs : t.searchSuffix vor1Pred with
  | none =>
    have hall := hnone.mp hs
    refine ⟨⟨fun _ j hj => lt_of_not_ge (hall j hj), fun _ => rfl⟩,
      fun _ h => by cases h⟩
  | some res =>
    rcases res with ⟨w₀, ts⟩
    obtain ⟨hw₀_mem, hw₀_le, _, hw₀_inU, hsubU, hkeyU, hcovU⟩ := hsome w₀ ts hs
    set cands : Finset (Fin n) :=
      (ts.filterMap (fun sub => minByFinset sub.leafSet (fun j => dist D_q.center (D j).center)))
        |>.toFinset
    have hcands_sub : cands ⊆ DiskTree.unionLeafSets ts := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filterMap] at hx
      obtain ⟨sub, hsub_mem, hmin_sub⟩ := hx
      exact DiskTree.mem_unionLeafSets_iff.mpr ⟨sub, hsub_mem, minByFinset_mem hmin_sub⟩
    have hex_le_cand : ∀ x ∈ DiskTree.unionLeafSets ts,
        ∃ y ∈ cands, dist D_q.center (D y).center ≤ dist D_q.center (D x).center := by
      intro x hx
      obtain ⟨sub, hsub_mem, hx_sub⟩ := DiskTree.mem_unionLeafSets_iff.mp hx
      obtain ⟨y, _, hy_min, hy_le⟩ :=
        exists_minByFinset_of_nonempty ⟨x, hx_sub⟩ (fun j => dist D_q.center (D j).center)
      refine ⟨y, ?_, hy_le x hx_sub⟩
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨sub, hsub_mem, hy_min⟩
    obtain ⟨y₀, hy₀_cands, _⟩ := hex_le_cand w₀ hw₀_inU
    obtain ⟨jStar, hjStar_cands, hjStar_min, hjStar_le_cands⟩ :=
      exists_minByFinset_of_nonempty ⟨y₀, hy₀_cands⟩ (fun j => dist D_q.center (D j).center)
    dsimp only
    rw [hjStar_min]
    have hjStar_inU : jStar ∈ DiskTree.unionLeafSets ts := hcands_sub hjStar_cands
    have hjStar_le_allU : ∀ x ∈ DiskTree.unionLeafSets ts,
        dist D_q.center (D jStar).center ≤ dist D_q.center (D x).center := by
      intro x hx
      obtain ⟨y, hy_cands, hyx⟩ := hex_le_cand x hx
      exact (hjStar_le_cands y hy_cands).trans hyx
    have hjStar_disk : Disk.diskDist D_q (D jStar) ≤ r :=
      lem_Utree (hkeyU jStar hjStar_inU) (hjStar_le_allU w₀ hw₀_inU) hw₀_le
    refine ⟨⟨(fun h => by cases h),
      fun hall => absurd hw₀_le (not_le_of_gt (hall w₀ hw₀_mem))⟩, ?_⟩
    intro j' hj'
    cases Option.some.inj hj'
    exact ⟨hsubU hjStar_inU, hjStar_disk, fun j hj hle => hjStar_le_allU j (hcovU j hj hle)⟩

/-- Query `T_R` with a disk `D'_q ∈ U`: finds the leftmost leaf `w_0` via `Vor₁` queries and
returns the `δ`-weighted inter-center nearest neighbor of `D'_q` across the `≤ height + 1`
canonical suffix subtrees via `Vor₂` queries (`main.tex:794-804`). -/
noncomputable def queryRTree {n : ℕ} (D : Fin n → Disk) (δ : Fin n → ℝ) (r : ℝ)
    (t : DiskTree n) (D'_q : Disk) : Option (Fin n) :=
  let vor1Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun i => dist (D i).center D'_q.center - (D i).radius) with
    | none => false
    | some i =>
      @decide (dist (D i).center D'_q.center - (D i).radius ≤ D'_q.radius + r)
        (Classical.propDecidable _)
  match t.searchSuffix vor1Pred with
  | none => none
  | some (_, ts) =>
    let cands : Finset (Fin n) :=
      (ts.filterMap (fun sub =>
        minByFinset sub.leafSet (fun i => δ i + dist (D i).center D'_q.center))).toFinset
    minByFinset cands (fun i => δ i + dist (D i).center D'_q.center)

/-- Full correctness and optimality of `queryRTree` (applying Lemma 3, `lem:Rtree`):
returns `none` iff no disk `D_i` in `T_R` satisfies `dist(D_i, D'_q) ≤ r`; otherwise returns an
exact constrained `δ`-weighted inter-center nearest neighbor `i* ∈ T_R` satisfying
`dist(D_{i*}, D'_q) ≤ r`. -/
theorem queryRTree_spec {n : ℕ} (D : Fin n → Disk) (δ : Fin n → ℝ) (r : ℝ)
    (t : DiskTree n) (D'_q : Disk)
    (hsort : t.SortedBy (fun i => δ i + (D i).radius)) :
    (queryRTree D δ r t D'_q = none ↔ ∀ i ∈ t.leafSet, r < Disk.diskDist (D i) D'_q) ∧
    ∀ iStar, queryRTree D δ r t D'_q = some iStar →
      iStar ∈ t.leafSet ∧ Disk.diskDist (D iStar) D'_q ≤ r ∧
      ∀ i ∈ t.leafSet, Disk.diskDist (D i) D'_q ≤ r →
        δ iStar + dist (D iStar).center D'_q.center ≤ δ i + dist (D i).center D'_q.center := by
  let vor1Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun i => dist (D i).center D'_q.center - (D i).radius) with
    | none => false
    | some i =>
      @decide (dist (D i).center D'_q.center - (D i).radius ≤ D'_q.radius + r)
        (Classical.propDecidable _)
  have hpred : ∀ S : Finset (Fin n),
      vor1Pred S = true ↔ ∃ i ∈ S, Disk.diskDist (D i) D'_q ≤ r := by
    intro S
    dsimp only [vor1Pred]
    cases hmin : minByFinset S (fun i => dist (D i).center D'_q.center - (D i).radius) with
    | none =>
      have hS : S = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      subst hS; simp
    | some i₀ =>
      have hi₀_mem : i₀ ∈ S := minByFinset_mem hmin
      simp only [decide_eq_true_eq]
      constructor
      · intro hle
        refine ⟨i₀, hi₀_mem, ?_⟩
        rw [Disk.diskDist_eq_dist]; linarith
      · rintro ⟨i, hiS, hle⟩
        have hmin_le := minByFinset_le hmin hiS
        rw [Disk.diskDist_eq_dist] at hle
        linarith
  obtain ⟨hnone, hsome⟩ :=
    DiskTree.searchSuffix_spec (fun i => δ i + (D i).radius)
      (fun i => Disk.diskDist (D i) D'_q ≤ r) vor1Pred hpred t hsort
  dsimp only [queryRTree]
  cases hs : t.searchSuffix vor1Pred with
  | none =>
    have hall := hnone.mp hs
    refine ⟨⟨fun _ i hi => lt_of_not_ge (hall i hi), fun _ => rfl⟩,
      fun _ h => by cases h⟩
  | some res =>
    rcases res with ⟨w₀, ts⟩
    obtain ⟨hw₀_mem, hw₀_le, _, hw₀_inU, hsubU, hkeyU, hcovU⟩ := hsome w₀ ts hs
    set score : Fin n → ℝ := fun i => δ i + dist (D i).center D'_q.center
    set cands : Finset (Fin n) :=
      (ts.filterMap (fun sub => minByFinset sub.leafSet score)).toFinset
    have hcands_sub : cands ⊆ DiskTree.unionLeafSets ts := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filterMap] at hx
      obtain ⟨sub, hsub_mem, hmin_sub⟩ := hx
      exact DiskTree.mem_unionLeafSets_iff.mpr ⟨sub, hsub_mem, minByFinset_mem hmin_sub⟩
    have hex_le_cand : ∀ x ∈ DiskTree.unionLeafSets ts, ∃ y ∈ cands, score y ≤ score x := by
      intro x hx
      obtain ⟨sub, hsub_mem, hx_sub⟩ := DiskTree.mem_unionLeafSets_iff.mp hx
      obtain ⟨y, _, hy_min, hy_le⟩ := exists_minByFinset_of_nonempty ⟨x, hx_sub⟩ score
      refine ⟨y, ?_, hy_le x hx_sub⟩
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨sub, hsub_mem, hy_min⟩
    obtain ⟨y₀, hy₀_cands, _⟩ := hex_le_cand w₀ hw₀_inU
    obtain ⟨iStar, hiStar_cands, hiStar_min, hiStar_le_cands⟩ :=
      exists_minByFinset_of_nonempty ⟨y₀, hy₀_cands⟩ score
    dsimp only
    rw [hiStar_min]
    have hiStar_inU : iStar ∈ DiskTree.unionLeafSets ts := hcands_sub hiStar_cands
    have hiStar_le_allU : ∀ x ∈ DiskTree.unionLeafSets ts, score iStar ≤ score x := by
      intro x hx
      obtain ⟨y, hy_cands, hyx⟩ := hex_le_cand x hx
      exact (hiStar_le_cands y hy_cands).trans hyx
    have hiStar_disk : Disk.diskDist (D iStar) D'_q ≤ r :=
      lem_Rtree (hkeyU iStar hiStar_inU) (hiStar_le_allU w₀ hw₀_inU) hw₀_le
    refine ⟨⟨(fun h => by cases h),
      fun hall => absurd hw₀_le (not_le_of_gt (hall w₀ hw₀_mem))⟩, ?_⟩
    intro i' hi'
    cases Option.some.inj hi'
    exact ⟨hsubU hiStar_inU, hiStar_disk, fun i hi hle => hiStar_le_allU i (hcovU i hi hle)⟩

/-! ### Constrained BCP specification and Theorem 4 (`thm:weight2`, `main.tex:846-849`) -/

/-- Operations supported by the dynamic constrained bichromatic closest-pair structure on `R × U`
obtained by applying Chan's [Chan:bcp] reduction to `T_U` and `T_R` (`main.tex:714-725,
837-849`). -/
inductive ConstrainedBCPOp (n : ℕ) where
  /-- Insert newly settled disk `u` with label `val` into `R` (updating `T_R`). -/
  | insertR (u : Fin n) (val : ℝ)
  /-- Delete newly settled disk `v` from `U` (updating `T_U`). -/
  | deleteU (v : Fin n)
  /-- Query a closest pair `(u, v) ∈ R × U` subject to `dist(D_u, D_v) ≤ r`, minimizing
  `δ(u) + ‖c_u - c_v‖`. -/
  | closestPair

/-- Return type of each `ConstrainedBCPOp` operation. -/
@[expose] def ConstrainedBCPOp.Result {n : ℕ} : ConstrainedBCPOp n → Type
  | .insertR _ _ => Unit
  | .deleteU _ => Unit
  | .closestPair => Option (Fin n × Fin n)

/-- Pure transition function for the constrained BCP structure on `D : Fin n → Disk` with
threshold `r`. -/
noncomputable def constrainedBCPStep {n : ℕ} (D : Fin n → Disk) (r : ℝ) (st : DynBCPState n) :
    (o : ConstrainedBCPOp n) → DynBCPState n × o.Result
  | .insertR u val => (⟨insert u st.R, st.U, Function.update st.δ u val⟩, ())
  | .deleteU v => (⟨st.R, st.U.erase v, st.δ⟩, ())
  | .closestPair =>
    let validPairs := (st.R ×ˢ st.U).filter
      (fun p => @decide (Disk.diskDist (D p.1) (D p.2) ≤ r) (Classical.propDecidable _))
    (st, minByFinset validPairs (fun p => st.δ p.1 + dist (D p.1).center (D p.2).center))

/-- Dynamic constrained BCP `StateTransitionSpec` for inter-center weighted proximity graphs. -/
noncomputable abbrev constrainedBCPSpec {n : ℕ} (D : Fin n → Disk) (r : ℝ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (constrainedBCPStep D r)

/-- Functional-transition instance for `constrainedBCPSpec D r`. -/
noncomputable instance instHasStepFnConstrainedBCPSpec {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    (constrainedBCPSpec D r).HasStepFn (constrainedBCPStep D r) :=
  StateTransitionSpec.instHasStepFnOfFn (constrainedBCPStep D r) _

/-- Main Dijkstra loop under inter-center weights (`main.tex:723-725`): repeatedly extracts the
closest constrained pair `(u, v) ∈ R × U` with `dist(D_u, D_v) ≤ r`, moves `v` from `U` to `R`
with label `δ(u) + ‖c_u - c_v‖` and predecessor `u`, and stops when no crossing edge remains. -/
noncomputable def dijkstraInterCenterLoop {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    ℕ → Finset (Fin n) → (Fin n → ℝ) → (Fin n → Option (Fin n)) →
    (constrainedBCPSpec D r).Client (SPTResult n)
  | 0, settled, δ, prev => .pure ⟨settled, δ, prev⟩
  | fuel + 1, settled, δ, prev =>
    .liftBind .closestPair fun ans =>
      match ans with
      | none => .pure ⟨settled, δ, prev⟩
      | some (u, v) =>
        let dv := δ u + dist (D u).center (D v).center
        .liftBind (.deleteU v) fun _ =>
          .liftBind (.insertR v dv) fun _ =>
            dijkstraInterCenterLoop D r fuel (insert v settled)
              (Function.update δ v dv) (Function.update prev v (some u))

/-- Full single-source shortest-path tree Dijkstra client for arbitrary-disk proximity graphs
under inter-center weights (`main.tex:723-725`). -/
noncomputable def dijkstraInterCenter {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n) :
    (constrainedBCPSpec D r).Client (SPTResult n) :=
  .liftBind (.deleteU s) fun _ =>
    .liftBind (.insertR s 0) fun _ =>
      dijkstraInterCenterLoop D r n {s} (fun _ => 0) (fun _ => none)

private structure InterCenterInv {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (st : DynBCPState n) (settled : Finset (Fin n)) (δ : Fin n → ℝ)
    (prev : Fin n → Option (Fin n)) (rank : Fin n → ℕ) : Prop where
  δ_eq : st.δ = δ
  R_eq : st.R = settled
  s_mem : s ∈ settled
  U_eq : st.U = Finset.univ \ settled
  exact_dist : ∀ u ∈ settled,
    0 ≤ δ u ∧ ENNReal.ofReal (δ u) = optDist (proximityGraph D r) (centerWeightNN D) s u
  prev_s : prev s = none
  prev_tree : ∀ v ∈ settled, v ≠ s →
    ∃ p ∈ settled, prev v = some p ∧ (proximityGraph D r).Adj p v ∧
      δ v = δ p + dist (D p).center (D v).center ∧ rank p < rank v
  rank_lt : ∀ v ∈ settled, rank v < settled.card

private theorem centerWeightNN_coe_ennreal {n : ℕ} (D : Fin n → Disk) (u v : Fin n) :
    ((centerWeightNN D u v : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (dist (D u).center (D v).center) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_centerWeightNN]

private theorem dijkstraInterCenterLoop_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n) :
    ∀ (fuel : ℕ) (st : DynBCPState n) (settled : Finset (Fin n)) (δ : Fin n → ℝ)
      (prev : Fin n → Option (Fin n)) (rank : Fin n → ℕ),
      InterCenterInv D r s st settled δ prev rank →
      st.U.card ≤ fuel →
      let res := (constrainedBCPSpec D r).clientResult st
        (dijkstraInterCenterLoop D r fuel settled δ prev)
      let hist := (constrainedBCPSpec D r).clientHistory st
        (dijkstraInterCenterLoop D r fuel settled δ prev)
      (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
      (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
        ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (centerWeightNN D) s v) ∧
      res.prev s = none ∧
      (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
        ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
          res.dist v = res.dist p + dist (D p).center (D v).center ∧ rk p < rk v) ∧
      hist.length ≤ 3 * st.U.card + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st settled δ prev rank hinv hfuel
    have hU0 : st.U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have hset_univ : settled = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hnv
      have : v ∈ st.U := by rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩
      rw [hU0] at this; exact Finset.notMem_empty v this
    have hreach : ∀ v : Fin n, v ∈ settled ↔ (proximityGraph D r).Reachable s v := by
      intro v
      rw [hset_univ]; simp only [Finset.mem_univ, true_iff]
      have hne_top : optDist (proximityGraph D r) (centerWeightNN D) s v ≠ ⊤ := by
        rw [← (hinv.exact_dist v (by rw [hset_univ]; exact Finset.mem_univ v)).2]
        exact ENNReal.ofReal_ne_top
      exact (optDist_ne_top_iff_reachable _ _ _ _).mp hne_top
    refine ⟨hreach, hinv.exact_dist, hinv.prev_s, ⟨rank, hinv.prev_tree⟩, ?_⟩
    simp [dijkstraInterCenterLoop, StateTransitionSpec.clientHistory]
  | succ fuel ih =>
    intro st settled δ prev rank hinv hfuel
    set G := proximityGraph D r
    set w := centerWeightNN D
    set validPairs := (st.R ×ˢ st.U).filter
      (fun p => @decide (Disk.diskDist (D p.1) (D p.2) ≤ r) (Classical.propDecidable _))
    set score : Fin n × Fin n → ℝ := fun p => st.δ p.1 + dist (D p.1).center (D p.2).center
    cases hmin : minByFinset validPairs score with
    | none =>
      have hv_empty : validPairs = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      have hno_cross : ∀ a ∈ settled, ∀ b ∉ settled, ¬ G.Adj a b := by
        intro a ha b hb hadj
        have hle := ((proximityGraph_adj_iff D r a b).mp hadj).2
        have haR : a ∈ st.R := hinv.R_eq.symm ▸ ha
        have hbU : b ∈ st.U := by
          rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
        have hmem : (a, b) ∈ validPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haR, hbU⟩, by simpa using hle⟩
        rw [hv_empty] at hmem
        exact Finset.notMem_empty _ hmem
      have hreach : ∀ v : Fin n, v ∈ settled ↔ G.Reachable s v := by
        intro v
        constructor
        · intro hv
          have hne_top : optDist G w s v ≠ ⊤ := by
            rw [← (hinv.exact_dist v hv).2]; exact ENNReal.ofReal_ne_top
          exact (optDist_ne_top_iff_reachable G w s v).mp hne_top
        · intro ⟨p⟩
          by_contra hv
          obtain ⟨a, b, ha, hb, hab, _⟩ :=
            exists_cut_edge_from_source w settled hinv.s_mem hv p
          exact hno_cross a ha b hb hab
      have hrun : (constrainedBCPSpec D r).runClient st
            (dijkstraInterCenterLoop D r (fuel + 1) settled δ prev) =
          (⟨settled, δ, prev⟩, st, [.closestPair]) := by
        simp only [dijkstraInterCenterLoop, StateTransitionSpec.runClient, constrainedBCPStep,
          validPairs, score] at hmin ⊢
        rw [hmin]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [StateTransitionSpec.clientResult, hrun] using hreach
      · simpa [StateTransitionSpec.clientResult, hrun] using hinv.exact_dist
      · simpa [StateTransitionSpec.clientResult, hrun] using hinv.prev_s
      · refine ⟨rank, ?_⟩
        simpa [StateTransitionSpec.clientResult, hrun] using hinv.prev_tree
      · simp [StateTransitionSpec.clientHistory, hrun]
    | some p =>
      rcases p with ⟨u, v⟩
      have huv_mem : (u, v) ∈ validPairs := minByFinset_mem hmin
      have huv_prod := (Finset.mem_filter.mp huv_mem).1
      have huv_disk : Disk.diskDist (D u) (D v) ≤ r := by
        simpa [decide_eq_true_eq] using (Finset.mem_filter.mp huv_mem).2
      have huR : u ∈ st.R := (Finset.mem_product.mp huv_prod).1
      have hvU : v ∈ st.U := (Finset.mem_product.mp huv_prod).2
      have huS : u ∈ settled := hinv.R_eq ▸ huR
      have hv_notS : v ∉ settled := by
        rw [hinv.U_eq] at hvU; exact (Finset.mem_sdiff.mp hvU).2
      have huv_ne : u ≠ v := fun h => hv_notS (h ▸ huS)
      have hv_ne_s : v ≠ s := fun h => hv_notS (h ▸ hinv.s_mem)
      have hG_uv : G.Adj u v := (proximityGraph_adj_iff D r u v).mpr ⟨huv_ne, huv_disk⟩
      set dv := δ u + dist (D u).center (D v).center
      set st' : DynBCPState n := ⟨insert v st.R, st.U.erase v, Function.update st.δ v dv⟩
      set settled' := insert v settled
      set δ' := Function.update δ v dv
      set prev' := Function.update prev v (some u)
      set rank' := Function.update rank v settled.card
      have hdv_nonneg : 0 ≤ dv := add_nonneg (hinv.exact_dist u huS).1 dist_nonneg
      have hdv_opt : ENNReal.ofReal dv = optDist G w s v := by
        refine le_antisymm ?_ ?_
        · refine le_optDist_of_forall_walk w fun walk => ?_
          obtain ⟨a, b, haS, hbS, hab, hcut⟩ :=
            exists_cut_edge_from_source w settled hinv.s_mem hv_notS walk
          have haR : a ∈ st.R := hinv.R_eq.symm ▸ haS
          have hbU : b ∈ st.U := by
            rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbS⟩
          have hab_disk : Disk.diskDist (D a) (D b) ≤ r :=
            ((proximityGraph_adj_iff D r a b).mp hab).2
          have hab_valid : (a, b) ∈ validPairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haR, hbU⟩, by simpa using hab_disk⟩
          have hmin_le : dv ≤ δ a + dist (D a).center (D b).center := by
            have := minByFinset_le hmin hab_valid
            simpa [score, hinv.δ_eq, dv] using this
          have hle_ab : ENNReal.ofReal dv ≤ optDist G w s a + (w a b : ℝ≥0∞) := by
            rw [← (hinv.exact_dist a haS).2, centerWeightNN_coe_ennreal,
              ← ENNReal.ofReal_add (hinv.exact_dist a haS).1 dist_nonneg]
            exact ENNReal.ofReal_le_ofReal hmin_le
          exact hle_ab.trans hcut
        · have h1 := optDist_le_add_edge (s := s) w hG_uv
          rw [← (hinv.exact_dist u huS).2, centerWeightNN_coe_ennreal,
            ← ENNReal.ofReal_add (hinv.exact_dist u huS).1 dist_nonneg] at h1
          exact h1
      have hinv' : InterCenterInv D r s st' settled' δ' prev' rank' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [st', δ', hinv.δ_eq]
        · simp [st', settled', hinv.R_eq]
        · exact Finset.mem_insert_of_mem hinv.s_mem
        · ext x
          simp only [st', settled', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, true_and, not_or, hinv.U_eq]
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · simpa [δ'] using ⟨hdv_nonneg, hdv_opt⟩
          · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
            simpa [δ', hxv] using hinv.exact_dist x hxS
        · simp [prev', hv_ne_s.symm, hinv.prev_s]
        · intro x hx hxs
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · refine ⟨u, Finset.mem_insert_of_mem huS, by simp [prev'], hG_uv, ?_, ?_⟩
            · simp [δ', huv_ne, dv]
            · simp [rank', huv_ne, hinv.rank_lt u huS]
          · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
            obtain ⟨p, hpS, hpx, hadj_px, hd_px, hrk_px⟩ := hinv.prev_tree x hxS hxs
            have hpv : p ≠ v := fun h => hv_notS (h ▸ hpS)
            exact ⟨p, Finset.mem_insert_of_mem hpS, by simp [prev', hxv, hpx], hadj_px,
              by simp [δ', hxv, hpv, hd_px], by simp [rank', hxv, hpv, hrk_px]⟩
        · intro x hx
          have hcard_ins : settled'.card = settled.card + 1 := Finset.card_insert_of_notMem hv_notS
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · simp [rank', hcard_ins]
          · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
            have := hinv.rank_lt x hxS
            simp [rank', hxv, hcard_ins]; omega
      have hcard_U' : st'.U.card + 1 = st.U.card := by
        have h1 : st'.U.card = st.U.card - 1 := Finset.card_erase_of_mem hvU
        have h2 : 1 ≤ st.U.card := Finset.one_le_card.mpr ⟨v, hvU⟩
        omega
      have hih := ih st' settled' δ' prev' rank' hinv' (by omega)
      have hstep_run :
          (constrainedBCPSpec D r).runClient st
            (dijkstraInterCenterLoop D r (fuel + 1) settled δ prev) =
          ((constrainedBCPSpec D r).clientResult st'
              (dijkstraInterCenterLoop D r fuel settled' δ' prev'),
            (constrainedBCPSpec D r).clientState st'
              (dijkstraInterCenterLoop D r fuel settled' δ' prev'),
            .closestPair :: .deleteU v :: .insertR v dv ::
              (constrainedBCPSpec D r).clientHistory st'
                (dijkstraInterCenterLoop D r fuel settled' δ' prev')) := by
        simp only [dijkstraInterCenterLoop, StateTransitionSpec.runClient, constrainedBCPStep,
          validPairs, score] at hmin ⊢
        rw [hmin]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.1
      · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.1
      · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.1
      · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.2.1
      · have hlen := hih.2.2.2.2
        have hhist_eq : (constrainedBCPSpec D r).clientHistory st
            (dijkstraInterCenterLoop D r (fuel + 1) settled δ prev) =
          .closestPair :: .deleteU v :: .insertR v dv ::
            (constrainedBCPSpec D r).clientHistory st'
              (dijkstraInterCenterLoop D r fuel settled' δ' prev') := by
          simp only [StateTransitionSpec.clientHistory, hstep_run]
        rw [hhist_eq]
        simp only [List.length_cons]
        omega

/-- Full functional specification of `dijkstraInterCenter` for arbitrary (not necessarily disjoint)
disks: computes exact reachability, exact shortest-path distances under inter-center weights, an
acyclic shortest-path predecessor tree, and issues at most `3 * n + 3` constrained BCP ops. -/
theorem dijkstraInterCenter_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n) :
    let res := (constrainedBCPSpec D r).clientResult (dynBCPInit n) (dijkstraInterCenter D r s)
    let hist := (constrainedBCPSpec D r).clientHistory (dynBCPInit n) (dijkstraInterCenter D r s)
    (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
    (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
      ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (centerWeightNN D) s v) ∧
    res.prev s = none ∧
    (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
      ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
        res.dist v = res.dist p + dist (D p).center (D v).center ∧ rk p < rk v) ∧
    hist.length ≤ 3 * n + 3 := by
  set st₁ : DynBCPState n := ⟨{s}, Finset.univ.erase s, fun _ => 0⟩
  have hinv₁ : InterCenterInv D r s st₁ {s} (fun _ => 0) (fun _ => none) (fun _ => 0) := by
    refine ⟨rfl, rfl, Finset.mem_singleton_self s, ?_, ?_, rfl, ?_, ?_⟩
    · ext x; simp [st₁]
    · intro u hu
      rcases Finset.mem_singleton.mp hu with rfl
      simp [optDist_self]
    · intro v hv hvs; exact absurd (Finset.mem_singleton.mp hv) hvs
    · intro v _; simp
  have hU₁ : st₁.U.card ≤ n := by
    have : st₁.U.card = n - 1 := by simp [st₁]
    omega
  have hloop := dijkstraInterCenterLoop_spec D r s n st₁ {s}
    (fun _ => 0) (fun _ => none) (fun _ => 0) hinv₁ hU₁
  have hδ_upd : Function.update (fun _ : Fin n => (0 : ℝ)) s 0 = fun _ => 0 := by
    ext x; by_cases hx : x = s <;> simp [hx]
  have hrun : (constrainedBCPSpec D r).runClient (dynBCPInit n) (dijkstraInterCenter D r s) =
      ((constrainedBCPSpec D r).clientResult st₁
          (dijkstraInterCenterLoop D r n {s} (fun _ => 0) (fun _ => none)),
        (constrainedBCPSpec D r).clientState st₁
          (dijkstraInterCenterLoop D r n {s} (fun _ => 0) (fun _ => none)),
        .deleteU s :: .insertR s 0 ::
          (constrainedBCPSpec D r).clientHistory st₁
            (dijkstraInterCenterLoop D r n {s} (fun _ => 0) (fun _ => none))) := by
    simp only [dijkstraInterCenter, StateTransitionSpec.runClient, constrainedBCPStep,
      dynBCPInit_eq, hδ_upd]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.2.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.2.2.1
  · have hlen := hloop.2.2.2.2
    have hhist_eq : (constrainedBCPSpec D r).clientHistory (dynBCPInit n)
        (dijkstraInterCenter D r s) =
      .deleteU s :: .insertR s 0 ::
        (constrainedBCPSpec D r).clientHistory st₁
          (dijkstraInterCenterLoop D r n {s} (fun _ => 0) (fun _ => none)) := by
      simp only [StateTransitionSpec.clientHistory, hrun]
    rw [hhist_eq]
    simp only [List.length_cons]
    omega

/-- `CostHoare` triple for `dijkstraInterCenter` under any per-operation charge bound `T`. -/
theorem costHoare_dijkstraInterCenter {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (charge : DynBCPState n → ConstrainedBCPOp n → ℕ) {T : ℕ} (hT : ∀ st o, charge st o ≤ T) :
    (constrainedBCPSpec D r).CostHoare charge (· = dynBCPInit n) (dijkstraInterCenter D r s)
      (fun res _ =>
        (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
        (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
          ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (centerWeightNN D) s v) ∧
        res.prev s = none ∧
        (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
          ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
            res.dist v = res.dist p + dist (D p).center (D v).center ∧ rk p < rk v))
      (fun _ => (3 * n + 3) * T) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hspec := dijkstraInterCenter_spec D r s
  refine ⟨fun st hst => ?_, fun st hst => ?_⟩
  · subst hst
    exact ⟨(constrainedBCPSpec D r).validHistory_of_forall_valid (fun _ _ => trivial) _ _,
      ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩⟩
  · subst hst
    have hvalid := (constrainedBCPSpec D r).validHistory_of_forall_valid
      (fun _ _ => trivial) (dynBCPInit n)
      ((constrainedBCPSpec D r).clientHistory (dynBCPInit n) (dijkstraInterCenter D r s))
    have hcost := (constrainedBCPSpec D r).totalCost_le_length_mul charge T
      (fun st o _ => hT st o) hvalid
    exact hcost.trans (Nat.mul_le_mul_right T hspec.2.2.2.2)

/-- **Theorem 4** (`thm:weight2`, `main.tex:846-849`): The shortest-path tree from any starting
disk `D_s` in the proximity graph `G_r` of `n` disks of arbitrary radii in the plane, under
inter-center distance weights, is constructed in `O(n log^6 n)` time whenever each constrained
BCP operation has (amortized) charge `O(log^6 n)` (obtained from `O(log^4 n)` dynamic Voronoi
structures [Liu], `O(log n)` depth of `T_U`/`T_R`, and Chan's `O(log n)` NN-to-BCP overhead). -/
theorem weight2 (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * (Nat.log 2 n : ℝ) ^ 6) ∧
      ∀ (n : ℕ) (D : Fin n → Disk) (r : ℝ) (s : Fin n)
        (charge : DynBCPState n → ConstrainedBCPOp n → ℕ),
        (∀ st o, charge st o ≤ C * (Nat.log 2 n + 1) ^ 6) →
        (constrainedBCPSpec D r).CostHoare charge (· = dynBCPInit n) (dijkstraInterCenter D r s)
          (fun res _ =>
            (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
            (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
              ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (centerWeightNN D) s v) ∧
            res.prev s = none ∧
            (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
              ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
                res.dist v = res.dist p + dist (D p).center (D v).center ∧ rk p < rk v))
          (fun _ => f n) := by
  let f : ℕ → ℕ := fun n => (3 * n + 3) * (C * (Nat.log 2 n + 1) ^ 6)
  refine ⟨f, ?_, ?_, fun n D r s charge hcharge => ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 b + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hab) 1
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog 6))
  · refine IsBigO.of_bound (384 * (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
    have hpow : (Nat.log 2 n + 1) ^ 6 ≤ 64 * (Nat.log 2 n) ^ 6 := by
      calc (Nat.log 2 n + 1) ^ 6
          ≤ (2 * Nat.log 2 n) ^ 6 := Nat.pow_le_pow_left hL2 6
        _ = 64 * (Nat.log 2 n) ^ 6 := by ring
    have h3n : 3 * n + 3 ≤ 6 * n := by omega
    have hnat : f n ≤ 384 * C * (n * (Nat.log 2 n) ^ 6) := by
      simp only [f]
      calc (3 * n + 3) * (C * (Nat.log 2 n + 1) ^ 6)
          ≤ (6 * n) * (C * (64 * (Nat.log 2 n) ^ 6)) :=
            Nat.mul_le_mul h3n (Nat.mul_le_mul_left C hpow)
        _ = 384 * C * (n * (Nat.log 2 n) ^ 6) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hnat
  · exact costHoare_dijkstraInterCenter D r s charge hcharge

end Papers.arxiv_2307_14663
