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

public import Papers.arxiv_2307_14663.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Lemma 4, `UPDATE(B, C)`, and balanced tree `Q` (`arXiv:2307.14663`, Section 5.2)

This module formalizes the geometric relaxation primitives for Section 5.2 of `arXiv:2307.14663`
(`main.tex:1018-1201`):
1. **Lemma 4** (`lem:near`, `main.tex:1146-1160`): both over `ℝ` (`lem_near`) and over `ℝ≥0∞`
   (`lem_near_ennreal`).
2. The exact label-relaxation operator `updateDist` (`main.tex:1022`) and Step (2) Voronoi
   implementation `step2VorUpdate`, proved equivalent via Lemma 4 (`step2VorUpdate_eq_updateDist`).
3. The balanced binary search tree `QTree` storing `U_{τ_v}` sorted by distance labels, its
   `O(log^2 n)` suffix query `queryQTree` (`main.tex:1176-1201`), exactness `queryQTree_spec`,
   and balanced midpoint construction `buildBalancedQ` of height `≤ Nat.clog 2 |S|`.

## Main definitions

* `Papers.arxiv_2307_14663.updateDist`, `step2VorUpdate`: exact `UPDATE(B, C)` and Step (2)
  additively-weighted Voronoi relaxation.
* `Papers.arxiv_2307_14663.QTree`, `queryQTree`, `buildBalancedQ`: balanced binary search tree
  `Q` for Step (3).

## Main results

* `Papers.arxiv_2307_14663.lem_near`, `lem_near_ennreal`: Lemma 4 (`main.tex:1146-1160`).
* `Papers.arxiv_2307_14663.step2VorUpdate_eq_updateDist`: Step (2) exactness via Lemma 4.
* `Papers.arxiv_2307_14663.queryQTree_spec`, `buildBalancedQ_spec`: Step (3) exactness and
  height bound.
-/

public section

namespace Papers.arxiv_2307_14663

open scoped NNReal ENNReal

/-! ### Lemma 4 (`lem:near`, `main.tex:1146-1160`) -/

/-- **Lemma 4** (`lem:near`, `main.tex:1146-1150`): Let `q` be a query point and `A ⊆ Fin n` be a
subset whose minimum-label point `u ∈ A` satisfies `‖q - P u‖ ≤ r`. Then any additively-weighted
Voronoi nearest neighbor `w ∈ A` of `q` also satisfies `‖q - P w‖ ≤ r`. -/
theorem lem_near {n : ℕ} (P : Fin n → Point2D) (d : Fin n → ℝ) (q : Point2D) (r : ℝ)
    {A : Finset (Fin n)} {u w : Fin n} (huA : u ∈ A) (hwA : w ∈ A)
    (hmin : ∀ a ∈ A, d u ≤ d a)
    (hu_r : dist q (P u) ≤ r)
    (hw_opt : ∀ a ∈ A, d w + dist q (P w) ≤ d a + dist q (P a)) :
    dist q (P w) ≤ r := by
  by_contra hgt
  push Not at hgt
  have h1 : d u ≤ d w := hmin w hwA
  have h2 : d w + dist q (P w) ≤ d u + dist q (P u) := hw_opt u huA
  linarith

/-- Extended-nonnegative (`ℝ≥0∞`) version of Lemma 4 (`lem:near`) for Dijkstra distance labels:
if `u ∈ A` has finite label `d u ≠ ⊤`, `d u ≤ d a` for all `a ∈ A`, and `‖q - P u‖ ≤ r`, then any
weighted Voronoi nearest neighbor `w ∈ A` of `q` also satisfies `‖q - P w‖ ≤ r`. -/
theorem lem_near_ennreal {n : ℕ} (P : Fin n → Point2D) (d : Fin n → ℝ≥0∞) (q : Point2D) (r : ℝ)
    {A : Finset (Fin n)} {u w : Fin n} (huA : u ∈ A) (hwA : w ∈ A)
    (hu_fin : d u ≠ ⊤) (hmin : ∀ a ∈ A, d u ≤ d a)
    (hu_r : dist q (P u) ≤ r)
    (hw_opt : ∀ a ∈ A,
      d w + (nndist q (P w) : ℝ≥0∞) ≤ d a + (nndist q (P a) : ℝ≥0∞)) :
    dist q (P w) ≤ r := by
  by_contra hgt
  push Not at hgt
  have hdist_lt : dist q (P u) < dist q (P w) := lt_of_le_of_lt hu_r hgt
  have hnn_lt : (nndist q (P u) : ℝ≥0∞) < (nndist q (P w) : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, coe_nndist]
    exact hdist_lt
  have hlt : d u + (nndist q (P u) : ℝ≥0∞) < d w + (nndist q (P w) : ℝ≥0∞) :=
    ENNReal.add_lt_add_of_le_of_lt hu_fin (hmin w hwA) hnn_lt
  exact not_lt_of_ge (hw_opt u huA) hlt

/-! ### Exact `UPDATE(B, C)` operator and Step (2) Voronoi equivalence -/

/-- Exact label-relaxation operator `UPDATE(B, C)` (`main.tex:1022`): for each `a ∈ B`, sets
`d'(a) = min(d(a), min { d(b) + ‖P a - P b‖ | b ∈ C, ‖P a - P b‖ ≤ r })`, leaving `a ∉ B`
unchanged. -/
noncomputable def updateDist {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) (a : Fin n) : ℝ≥0∞ :=
  if a ∈ B then
    min (d a) (⨅ b ∈ C.filter (fun b => dist (P a) (P b) ≤ r),
      d b + (pointWeightNN P a b : ℝ≥0∞))
  else d a

/-- `updateDist` never increases any label. -/
theorem updateDist_le_self {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) (a : Fin n) :
    updateDist P r d B C a ≤ d a := by
  unfold updateDist
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- `updateDist` leaves points outside `B` unchanged. -/
theorem updateDist_eq_of_notMem {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {a : Fin n} (ha : a ∉ B) :
    updateDist P r d B C a = d a := by
  simp [updateDist, ha]

/-- `updateDist` relaxes every `a ∈ B` along every `b ∈ C` with `‖P a - P b‖ ≤ r`. -/
theorem updateDist_le_of_mem {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ B) (hb : b ∈ C) (hdist : dist (P a) (P b) ≤ r) :
    updateDist P r d B C a ≤ d b + (pointWeightNN P a b : ℝ≥0∞) := by
  simp only [updateDist, ha, ↓reduceIte]
  refine (min_le_right _ _).trans ?_
  have hmem : b ∈ C.filter (fun x => dist (P a) (P x) ≤ r) :=
    Finset.mem_filter.mpr ⟨hb, hdist⟩
  exact iInf₂_le b hmem

/-- If no point in `C` lies within distance `r` of `P a`, `updateDist` leaves `d a` unchanged. -/
theorem updateDist_eq_of_forall_gt {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {a : Fin n}
    (hgt : ∀ b ∈ C, r < dist (P a) (P b)) :
    updateDist P r d B C a = d a := by
  unfold updateDist
  split_ifs with ha
  · have hfilt : C.filter (fun b => dist (P a) (P b) ≤ r) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      exact hgt b
    rw [hfilt]
    simp
  · rfl

/-- If `a ∈ B` and `bStar ∈ C` attains the minimum of `d b + ‖P a - P b‖` over `r`-neighbors of
`P a` in `C`, then `updateDist` equals `min (d a) (d bStar + ‖P a - P bStar‖)`. -/
theorem updateDist_eq_of_min {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {a bStar : Fin n}
    (ha : a ∈ B) (hbStar : bStar ∈ C) (hr : dist (P a) (P bStar) ≤ r)
    (hmin : ∀ b ∈ C, dist (P a) (P b) ≤ r →
      d bStar + (pointWeightNN P a bStar : ℝ≥0∞) ≤ d b + (pointWeightNN P a b : ℝ≥0∞)) :
    updateDist P r d B C a = min (d a) (d bStar + (pointWeightNN P a bStar : ℝ≥0∞)) := by
  simp only [updateDist, ha, ↓reduceIte]
  congr 1
  refine le_antisymm ?_ ?_
  · exact iInf₂_le bStar (Finset.mem_filter.mpr ⟨hbStar, hr⟩)
  · refine le_iInf₂ fun b hb => ?_
    exact hmin b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2

/-- `updateDist` preserves the upper-bound invariant `optDist ≤ d`. -/
theorem optDist_le_updateDist {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (s : Fin n)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n))
    (hle : ∀ x : Fin n, optDist (unitDiskGraph P r) (pointWeightNN P) s x ≤ d x) :
    ∀ a : Fin n, optDist (unitDiskGraph P r) (pointWeightNN P) s a ≤ updateDist P r d B C a := by
  intro a
  unfold updateDist
  split_ifs with ha
  · refine le_min (hle a) (le_iInf₂ fun b hb => ?_)
    have hdist : dist (P a) (P b) ≤ r := (Finset.mem_filter.mp hb).2
    by_cases hba : b = a
    · subst hba
      exact (hle b).trans le_self_add
    · have hadj : (unitDiskGraph P r).Adj b a :=
        (unitDiskGraph_adj_iff P r b a).mpr ⟨hba, by rwa [dist_comm]⟩
      have htri := optDist_le_add_edge (s := s) (pointWeightNN P) hadj
      rw [pointWeightNN_comm P b a] at htri
      exact htri.trans (add_le_add_left (hle b) _)
  · exact hle a

/-- Coercion bridge: `(nndist (P a) (P b) : ℝ≥0∞) = (pointWeightNN P a b : ℝ≥0∞)`. -/
theorem nndist_coe_eq_pointWeightNN {n : ℕ} (P : Fin n → Point2D) (a b : Fin n) :
    (nndist (P a) (P b) : ℝ≥0∞) = (pointWeightNN P a b : ℝ≥0∞) := by
  congr 1
  ext
  rw [coe_nndist, coe_pointWeightNN]

/-- Step (2) Voronoi implementation of `UPDATE(B, C)` (`main.tex:1133-1137`): queries the
unconstrained additively-weighted Voronoi diagram `Vor(C)` for each `a ∈ B`. -/
noncomputable def step2VorUpdate {n : ℕ} (P : Fin n → Point2D)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) (a : Fin n) : ℝ≥0∞ :=
  if a ∈ B then
    match minByFinset C (fun b => d b + (nndist (P a) (P b) : ℝ≥0∞)) with
    | none => d a
    | some b => min (d a) (d b + (pointWeightNN P a b : ℝ≥0∞))
  else d a

/-- Correctness of Step (2) via Lemma 4 (`main.tex:1139-1165`): if `v ∈ C` minimizes `d` over `C`
and satisfies `‖P a - P v‖ ≤ r` for all `a ∈ B`, then unconstrained Voronoi relaxation
`step2VorUpdate` equals the exact constrained `updateDist`. -/
theorem step2VorUpdate_eq_updateDist {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {v : Fin n} (hvC : v ∈ C)
    (hv_min : ∀ b ∈ C, d v ≤ d b) (hBv : ∀ a ∈ B, dist (P a) (P v) ≤ r) :
    ∀ a : Fin n, step2VorUpdate P d B C a = updateDist P r d B C a := by
  intro a
  unfold step2VorUpdate updateDist
  by_cases ha : a ∈ B
  · simp only [ha, ↓reduceIte]
    obtain ⟨bStar, hbStarC, hbStar_min, hbStar_le⟩ :=
      exists_minByFinset_of_nonempty ⟨v, hvC⟩ (fun b => d b + (nndist (P a) (P b) : ℝ≥0∞))
    rw [hbStar_min]
    dsimp only
    by_cases hv_top : d v = ⊤
    · have hall_top : ∀ b ∈ C, d b = ⊤ := fun b hb =>
        top_le_iff.mp (hv_top ▸ hv_min b hb)
      have h1 : d bStar + (pointWeightNN P a bStar : ℝ≥0∞) = ⊤ := by
        rw [hall_top bStar hbStarC, top_add]
      have h2 : (⨅ b ∈ C.filter (fun b => dist (P a) (P b) ≤ r),
          d b + (pointWeightNN P a b : ℝ≥0∞)) = ⊤ := by
        refine top_le_iff.mp (le_iInf₂ fun b hb => ?_)
        rw [hall_top b (Finset.mem_filter.mp hb).1, top_add]
      rw [h1, h2]
    · have hbStar_r : dist (P a) (P bStar) ≤ r :=
        lem_near_ennreal P d (P a) r hvC hbStarC hv_top hv_min (hBv a ha) hbStar_le
      congr 1
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun b hb => ?_
        have hle := hbStar_le b (Finset.mem_filter.mp hb).1
        simpa only [nndist_coe_eq_pointWeightNN] using hle
      · exact iInf₂_le bStar (Finset.mem_filter.mpr ⟨hbStarC, hbStar_r⟩)
  · simp only [ha, ↓reduceIte]

/-- Direct Step (2) Voronoi query equation against `updateDist` when `a ∈ B` and `bStar` is
returned by `Vor(C)`. -/
theorem updateDist_eq_step2_minByFinset {n : ℕ} (P : Fin n → Point2D) (r : ℝ)
    (d : Fin n → ℝ≥0∞) (B C : Finset (Fin n)) {v : Fin n} (hvC : v ∈ C)
    (hv_min : ∀ b ∈ C, d v ≤ d b) (hBv : ∀ a ∈ B, dist (P a) (P v) ≤ r) (a : Fin n) :
    (if a ∈ B then
      match minByFinset C (fun b => d b + (nndist (P a) (P b) : ℝ≥0∞)) with
      | none => d a
      | some b => min (d a) (d b + (pointWeightNN P a b : ℝ≥0∞))
    else d a) = updateDist P r d B C a :=
  step2VorUpdate_eq_updateDist P r d B C hvC hv_min hBv a

/-! ### Balanced binary search tree `Q` for Step (3) (`main.tex:1171-1201`) -/

/-- Nonempty binary search tree `Q` storing point indices of `Fin n` at its leaves
(`main.tex:1176-1180`). -/
inductive QTree (n : ℕ) where
  /-- Leaf storing a single point index `i`. -/
  | leaf (i : Fin n)
  /-- Internal node with left and right subtrees. -/
  | node (left right : QTree n)

namespace QTree

/-- In-order list of point indices stored at the leaves of `t`. -/
def leaves {n : ℕ} : QTree n → List (Fin n)
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- Finite set of point indices stored at the leaves of `t`. -/
def leafSet {n : ℕ} (t : QTree n) : Finset (Fin n) :=
  t.leaves.toFinset

/-- Height of `t` (edges on a longest root-to-leaf path). -/
def height {n : ℕ} : QTree n → ℕ
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

/-- The leaves of `t` are sorted in nondecreasing order of `key : Fin n → ℝ≥0∞`. -/
def SortedBy {n : ℕ} (key : Fin n → ℝ≥0∞) (t : QTree n) : Prop :=
  t.leaves.Pairwise (fun a b => key a ≤ key b)

/-- Union of leaf sets over a list of canonical subtrees. -/
def unionLeafSets {n : ℕ} (ts : List (QTree n)) : Finset (Fin n) :=
  ts.foldr (fun t acc => t.leafSet ∪ acc) ∅

/-- Search for the leftmost leaf satisfying `pred` (tested on subtree leaf sets via `Vor_0`) and
collect the canonical suffix decomposition of all leaves to its right, including the leaf itself
(`main.tex:1182-1193`). -/
def searchSuffix {n : ℕ} (pred : Finset (Fin n) → Bool) :
    QTree n → Option (Fin n × List (QTree n))
  | .leaf i => if pred {i} then some (i, [.leaf i]) else none
  | .node l r =>
    if pred l.leafSet then
      match l.searchSuffix pred with
      | some (w₀, ts) => some (w₀, ts ++ [r])
      | none => none
    else
      r.searchSuffix pred

/-- Leaf set of a single leaf. -/
@[simp] theorem leafSet_leaf {n : ℕ} (i : Fin n) : (QTree.leaf i).leafSet = {i} := by
  simp [leafSet, leaves]

/-- Leaf set of an internal node. -/
@[simp] theorem leafSet_node {n : ℕ} (l r : QTree n) :
    (QTree.node l r).leafSet = l.leafSet ∪ r.leafSet := by
  simp [leafSet, leaves]

/-- `unionLeafSets` distributes over list append. -/
theorem unionLeafSets_append {n : ℕ} (ts₁ ts₂ : List (QTree n)) :
    unionLeafSets (ts₁ ++ ts₂) = unionLeafSets ts₁ ∪ unionLeafSets ts₂ := by
  induction ts₁ with
  | nil => simp [unionLeafSets]
  | cons t ts ih =>
    simp only [unionLeafSets, List.cons_append, List.foldr_cons]
    change t.leafSet ∪ unionLeafSets (ts ++ ts₂) =
      (t.leafSet ∪ unionLeafSets ts) ∪ unionLeafSets ts₂
    rw [ih, Finset.union_assoc]

/-- Membership in `unionLeafSets`. -/
theorem mem_unionLeafSets_iff {n : ℕ} {ts : List (QTree n)} {x : Fin n} :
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

/-- Exact specification of `QTree.searchSuffix` on a `QTree` sorted by `key : Fin n → ℝ≥0∞`. -/
theorem searchSuffix_spec {n : ℕ} (key : Fin n → ℝ≥0∞) (p : Fin n → Prop)
    (pred : Finset (Fin n) → Bool)
    (hpred : ∀ S : Finset (Fin n), pred S = true ↔ ∃ x ∈ S, p x) :
    ∀ t : QTree n, t.SortedBy key →
      (t.searchSuffix pred = none ↔ ∀ x ∈ t.leafSet, ¬ p x) ∧
      ∀ w₀ ts, t.searchSuffix pred = some (w₀, ts) →
        w₀ ∈ t.leafSet ∧ p w₀ ∧ ts.length ≤ t.height + 1 ∧
        QTree.leaf w₀ ∈ ts ∧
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
      refine ⟨Finset.mem_singleton_self _, hpx, by simp, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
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
        obtain ⟨hwL, hpw, hlen, hleaf, hwU, hsub, hkey, hcov⟩ := hsomeL w₀ ts hls
        simp only [hl, ↓reduceIte, Option.some_ne_none, false_iff, not_forall, not_not,
          Option.some.injEq, Prod.mk.injEq]
        refine ⟨⟨x₀, Finset.mem_union_left _ hx₀L, hpx₀⟩, ?_⟩
        rintro w₁ ts₁ ⟨rfl, rfl⟩
        have hunion : unionLeafSets (ts ++ [r]) = unionLeafSets ts ∪ r.leafSet := by
          rw [unionLeafSets_append]; simp [unionLeafSets]
        refine ⟨Finset.mem_union_left _ hwL, hpw, ?_, List.mem_append_left [r] hleaf,
          ?_, ?_, ?_, ?_⟩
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
      have hnoL : ∀ x ∈ l.leafSet, ¬ p x :=
        fun x hx hpx => hl ((hpred l.leafSet).mpr ⟨x, hx, hpx⟩)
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
        obtain ⟨hwR, hpw, hlen, hleaf, hwU, hsub, hkey, hcov⟩ := hsomeR w₀ ts hrs
        refine ⟨Finset.mem_union_right _ hwR, hpw, ?_, hleaf, hwU,
          hsub.trans Finset.subset_union_right, hkey, ?_⟩
        · have : r.height ≤ max l.height r.height := le_max_right _ _
          omega
        · intro x hx hpx
          rcases Finset.mem_union.mp hx with hxL | hxR
          · exact absurd hpx (hnoL x hxL)
          · exact hcov x hxR hpx

/-- Construct a balanced `QTree` from a nonempty list by recursive midpoint splitting. -/
def ofList {n : ℕ} : (l : List (Fin n)) → l ≠ [] → QTree n
  | [a], _ => .leaf a
  | a :: b :: rest, _ =>
    have hlt1 : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length <
        (a :: b :: rest).length := by
      simp only [List.length_take, List.length_cons]
      omega
    have hlt2 : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length <
        (a :: b :: rest).length := by
      simp only [List.length_drop, List.length_cons]
      omega
    have hl1_ne : (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_cons, List.length_nil] at this
      omega
    have hl2_ne : (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_cons, List.length_nil] at this
      omega
    .node (ofList ((a :: b :: rest).take ((a :: b :: rest).length / 2)) hl1_ne)
      (ofList ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) hl2_ne)
termination_by l => l.length
decreasing_by
  · exact hlt1
  · exact hlt2

private theorem ofList_leaves {n : ℕ} :
    ∀ (l : List (Fin n)) (hl : l ≠ []), (ofList l hl).leaves = l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl
    match l with
    | [] => exact absurd rfl hl
    | [a] => simp [ofList, leaves]
    | a :: b :: rest =>
      simp only [ofList, leaves]
      have hlen' : (a :: b :: rest).length = m := hlen
      have hm2 : 2 ≤ m := by
        have : 2 ≤ (a :: b :: rest).length := by simp
        omega
      have hlt1 : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length < m := by
        simp only [List.length_take, hlen']; omega
      have hlt2 : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length < m := by
        simp only [List.length_drop, hlen']; omega
      rw [ih _ hlt1 _ rfl _, ih _ hlt2 _ rfl _, List.take_append_drop]

private theorem ofList_height_le {n : ℕ} :
    ∀ (l : List (Fin n)) (hl : l ≠ []), (ofList l hl).height ≤ Nat.clog 2 l.length := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl
    match l with
    | [] => exact absurd rfl hl
    | [a] => simp [ofList, height]
    | a :: b :: rest =>
      simp only [ofList, height]
      have hlen' : (a :: b :: rest).length = m := hlen
      have hm2 : 2 ≤ m := by
        have : 2 ≤ (a :: b :: rest).length := by simp
        omega
      have hlt1 : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length < m := by
        simp only [List.length_take, hlen']; omega
      have hlt2 : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length < m := by
        simp only [List.length_drop, hlen']; omega
      have h1 := ih _ hlt1 _ rfl (by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_nil, hlen'] at this; omega)
      have h2 := ih _ hlt2 _ rfl (by
        intro h; have := congrArg List.length h
        simp only [List.length_drop, List.length_nil, hlen'] at this; omega)
      have hclog : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 := by
        rw [Nat.clog_of_one_lt (by norm_num) (by omega), show m + 2 - 1 = m + 1 by omega]
      have hl1_le : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length ≤ (m + 1) / 2 := by
        simp only [List.length_take, hlen']; omega
      have hl2_le : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length ≤ (m + 1) / 2 := by
        simp only [List.length_drop, hlen']; omega
      rw [hclog]
      have h1' := h1.trans (Nat.clog_mono_right 2 hl1_le)
      have h2' := h2.trans (Nat.clog_mono_right 2 hl2_le)
      omega

end QTree

/-- Step (3) balanced-tree query `queryQTree` (`main.tex:1182-1198`): finds the leftmost leaf `w`
in `Q` with `‖q - P w‖ ≤ r` via unweighted `Vor_0` queries, queries the additively-weighted Voronoi
diagram `Vor(U^{(ξ)})` on each of the `≤ height + 1` canonical suffix subtrees, retains only
candidates at distance `≤ r` from `q`, and returns the surviving candidate minimizing
`d(b) + ‖q - P b‖`. -/
noncomputable def queryQTree {n : ℕ} (P : Fin n → Point2D) (d : Fin n → ℝ≥0∞) (r : ℝ)
    (t : QTree n) (q : Point2D) : Option (Fin n) :=
  let vor0Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun b => dist q (P b)) with
    | none => false
    | some b => @decide (dist q (P b) ≤ r) (Classical.propDecidable _)
  match t.searchSuffix vor0Pred with
  | none => none
  | some (_, ts) =>
    let rawCands : Finset (Fin n) :=
      (ts.filterMap (fun sub =>
        minByFinset sub.leafSet (fun b => d b + (nndist q (P b) : ℝ≥0∞)))).toFinset
    let surviving : Finset (Fin n) :=
      rawCands.filter (fun b => @decide (dist q (P b) ≤ r) (Classical.propDecidable _))
    minByFinset surviving (fun b => d b + (nndist q (P b) : ℝ≥0∞))

/-- Full correctness of `queryQTree` (`main.tex:1190-1200`, applying Lemma 4 `lem_near_ennreal`):
returns `none` iff no point `b ∈ t.leafSet` satisfies `‖q - P b‖ ≤ r`; otherwise returns an exact
constrained additively-weighted nearest neighbor `b* ∈ t.leafSet` with `‖q - P b*‖ ≤ r`. -/
theorem queryQTree_spec {n : ℕ} (P : Fin n → Point2D) (d : Fin n → ℝ≥0∞) (r : ℝ)
    (t : QTree n) (q : Point2D) (hsort : t.SortedBy d) :
    (queryQTree P d r t q = none ↔ ∀ b ∈ t.leafSet, r < dist q (P b)) ∧
    ∀ bStar, queryQTree P d r t q = some bStar →
      bStar ∈ t.leafSet ∧ dist q (P bStar) ≤ r ∧
      ∀ b ∈ t.leafSet, dist q (P b) ≤ r →
        d bStar + (nndist q (P bStar) : ℝ≥0∞) ≤ d b + (nndist q (P b) : ℝ≥0∞) := by
  let vor0Pred : Finset (Fin n) → Bool := fun S =>
    match minByFinset S (fun b => dist q (P b)) with
    | none => false
    | some b => @decide (dist q (P b) ≤ r) (Classical.propDecidable _)
  have hpred : ∀ S : Finset (Fin n), vor0Pred S = true ↔ ∃ b ∈ S, dist q (P b) ≤ r := by
    intro S
    dsimp only [vor0Pred]
    cases hmin : minByFinset S (fun b => dist q (P b)) with
    | none =>
      have hS : S = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      subst hS; simp
    | some b₀ =>
      have hb₀ : b₀ ∈ S := minByFinset_mem hmin
      simp only [decide_eq_true_eq]
      constructor
      · intro hle; exact ⟨b₀, hb₀, hle⟩
      · rintro ⟨b, hbS, hle⟩; exact (minByFinset_le hmin hbS).trans hle
  obtain ⟨hnone, hsome⟩ :=
    QTree.searchSuffix_spec d (fun b => dist q (P b) ≤ r) vor0Pred hpred t hsort
  dsimp only [queryQTree]
  cases hs : t.searchSuffix vor0Pred with
  | none =>
    have hall := hnone.mp hs
    refine ⟨⟨fun _ b hb => lt_of_not_ge (hall b hb), fun _ => rfl⟩,
      fun _ h => by cases h⟩
  | some res =>
    rcases res with ⟨w₀, ts⟩
    obtain ⟨hw₀_mem, hw₀_le, _, hleaf_w₀, hw₀_inU, hsubU, hkeyU, hcovU⟩ := hsome w₀ ts hs
    set score : Fin n → ℝ≥0∞ := fun b => d b + (nndist q (P b) : ℝ≥0∞)
    set rawCands : Finset (Fin n) :=
      (ts.filterMap (fun sub => minByFinset sub.leafSet score)).toFinset
    set surviving : Finset (Fin n) :=
      rawCands.filter (fun b => @decide (dist q (P b) ≤ r) (Classical.propDecidable _))
    have hraw_sub : rawCands ⊆ QTree.unionLeafSets ts := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filterMap] at hx
      obtain ⟨sub, hsub_mem, hmin_sub⟩ := hx
      exact QTree.mem_unionLeafSets_iff.mpr ⟨sub, hsub_mem, minByFinset_mem hmin_sub⟩
    have hw₀_raw : w₀ ∈ rawCands := by
      rw [List.mem_toFinset, List.mem_filterMap]
      refine ⟨QTree.leaf w₀, hleaf_w₀, ?_⟩
      obtain ⟨x, hx, hx_min, _⟩ :=
        exists_minByFinset_of_nonempty (⟨w₀, by simp⟩ : (QTree.leaf w₀).leafSet.Nonempty) score
      simp only [QTree.leafSet_leaf, Finset.mem_singleton] at hx
      subst hx
      exact hx_min
    have hw₀_surv : w₀ ∈ surviving :=
      Finset.mem_filter.mpr ⟨hw₀_raw, by simp only [decide_eq_true_eq]; exact hw₀_le⟩
    obtain ⟨bStar, hbStar_surv, hbStar_min, hbStar_le_surv⟩ :=
      exists_minByFinset_of_nonempty ⟨w₀, hw₀_surv⟩ score
    dsimp only
    rw [hbStar_min]
    have hbStar_raw : bStar ∈ rawCands := (Finset.mem_filter.mp hbStar_surv).1
    have hbStar_r : dist q (P bStar) ≤ r := by
      have := (Finset.mem_filter.mp hbStar_surv).2
      simpa only [decide_eq_true_eq] using this
    have hbStar_inU : bStar ∈ QTree.unionLeafSets ts := hraw_sub hbStar_raw
    refine ⟨⟨(fun h => by cases h),
      fun hall => absurd hw₀_le (not_le_of_gt (hall w₀ hw₀_mem))⟩, ?_⟩
    intro b' hb'
    cases Option.some.inj hb'
    refine ⟨hsubU hbStar_inU, hbStar_r, fun b hb hbr => ?_⟩
    have hb_inU : b ∈ QTree.unionLeafSets ts := hcovU b hb hbr
    by_cases hw₀_top : d w₀ = ⊤
    · have hb_top : d b = ⊤ := top_le_iff.mp (hw₀_top ▸ hkeyU b hb_inU)
      simp only [hb_top, top_add, le_top]
    · have hex_le_raw : ∀ x ∈ QTree.unionLeafSets ts, ∃ y ∈ rawCands, score y ≤ score x := by
        intro x hx
        obtain ⟨sub, hsub_mem, hx_sub⟩ := QTree.mem_unionLeafSets_iff.mp hx
        obtain ⟨y, _, hy_min, hy_le⟩ := exists_minByFinset_of_nonempty ⟨x, hx_sub⟩ score
        refine ⟨y, ?_, hy_le x hx_sub⟩
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨sub, hsub_mem, hy_min⟩
      obtain ⟨yBest, hyBest_raw, _, hyBest_le_raw⟩ :=
        exists_minByFinset_of_nonempty ⟨w₀, hw₀_raw⟩ score
      have hyBest_inU : yBest ∈ QTree.unionLeafSets ts := hraw_sub hyBest_raw
      have hyBest_le_allU : ∀ x ∈ QTree.unionLeafSets ts, score yBest ≤ score x := by
        intro x hx
        obtain ⟨y, hy_raw, hyx⟩ := hex_le_raw x hx
        exact (hyBest_le_raw y hy_raw).trans hyx
      have hyBest_r : dist q (P yBest) ≤ r :=
        lem_near_ennreal P d q r hw₀_inU hyBest_inU hw₀_top hkeyU hw₀_le hyBest_le_allU
      have hyBest_surv : yBest ∈ surviving :=
        Finset.mem_filter.mpr ⟨hyBest_raw, by simp only [decide_eq_true_eq]; exact hyBest_r⟩
      exact (hbStar_le_surv yBest hyBest_surv).trans (hyBest_le_allU b hb_inU)

/-! ### Balanced tree construction `buildBalancedQ` -/

private noncomputable def insertByENNReal {n : ℕ} (d : Fin n → ℝ≥0∞) (a : Fin n) :
    List (Fin n) → List (Fin n)
  | [] => [a]
  | x :: xs =>
    if d a ≤ d x then a :: x :: xs
    else x :: insertByENNReal d a xs

private noncomputable def sortByENNReal {n : ℕ} (d : Fin n → ℝ≥0∞) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertByENNReal d x (sortByENNReal d xs)

private theorem insertByENNReal_perm {n : ℕ} (d : Fin n → ℝ≥0∞) (a : Fin n) (l : List (Fin n)) :
    (insertByENNReal d a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [insertByENNReal]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap a x xs)

private theorem sortByENNReal_perm {n : ℕ} (d : Fin n → ℝ≥0∞) (l : List (Fin n)) :
    (sortByENNReal d l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertByENNReal_perm d x _).trans (List.Perm.cons x ih)

private theorem insertByENNReal_pairwise {n : ℕ} (d : Fin n → ℝ≥0∞) (a : Fin n) :
    ∀ l : List (Fin n), l.Pairwise (fun u v => d u ≤ d v) →
      (insertByENNReal d a l).Pairwise (fun u v => d u ≤ d v) := by
  intro l
  induction l with
  | nil => intro _; simp [insertByENNReal]
  | cons x xs ih =>
    intro hpair
    simp only [insertByENNReal]
    split_ifs with hle
    · rw [List.pairwise_cons] at hpair ⊢
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hpair⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hle
      · exact hle.trans (hpair.1 y hy)
    · have hxa : d x ≤ d a := le_of_lt (lt_of_not_ge hle)
      rw [List.pairwise_cons] at hpair ⊢
      refine ⟨fun y hy => ?_, ih hpair.2⟩
      have hy' := (insertByENNReal_perm d a xs).subset hy
      rcases List.mem_cons.mp hy' with rfl | hyxs
      · exact hxa
      · exact hpair.1 y hyxs

private theorem sortByENNReal_pairwise {n : ℕ} (d : Fin n → ℝ≥0∞) (l : List (Fin n)) :
    (sortByENNReal d l).Pairwise (fun u v => d u ≤ d v) := by
  induction l with
  | nil => simp [sortByENNReal]
  | cons x xs ih => exact insertByENNReal_pairwise d x _ ih

/-- Build the balanced binary tree `Q` storing `S` sorted in nondecreasing order of `d`
(`main.tex:1176-1180`), returning `none` iff `S = ∅`. -/
noncomputable def buildBalancedQ {n : ℕ} (S : Finset (Fin n)) (d : Fin n → ℝ≥0∞) :
    Option (QTree n) :=
  if h : sortByENNReal d S.toList = [] then none
  else some (QTree.ofList (sortByENNReal d S.toList) h)

/-- Specification of `buildBalancedQ`: returns `none` iff `S = ∅`; when `S` is nonempty, returns
a balanced `QTree` whose `leafSet` equals `S`, sorted by `d`, of height `≤ Nat.clog 2 S.card`. -/
theorem buildBalancedQ_spec {n : ℕ} (S : Finset (Fin n)) (d : Fin n → ℝ≥0∞) :
    (buildBalancedQ S d = none ↔ S = ∅) ∧
    ∀ t, buildBalancedQ S d = some t →
      t.leafSet = S ∧ t.SortedBy d ∧ t.height ≤ Nat.clog 2 S.card := by
  unfold buildBalancedQ
  set sorted := sortByENNReal d S.toList
  have hperm : sorted.Perm S.toList := sortByENNReal_perm d S.toList
  have hlen : sorted.length = S.card := by
    rw [hperm.length_eq, Finset.length_toList]
  split_ifs with h
  · have hcard : S.card = 0 := by rw [← hlen, h, List.length_nil]
    exact ⟨⟨fun _ => Finset.card_eq_zero.mp hcard, fun _ => rfl⟩, fun _ ht => by cases ht⟩
  · have hne : S ≠ ∅ := by
      intro hS
      apply h
      rw [← List.length_eq_zero_iff, hlen, hS, Finset.card_empty]
    refine ⟨⟨(fun ht => by cases ht), fun hS => absurd hS hne⟩, ?_⟩
    intro t ht
    cases Option.some.inj ht
    refine ⟨?_, ?_, ?_⟩
    · ext x
      simp only [QTree.leafSet, QTree.ofList_leaves, List.mem_toFinset, hperm.mem_iff,
        Finset.mem_toList]
    · rw [QTree.SortedBy, QTree.ofList_leaves]
      exact sortByENNReal_pairwise d S.toList
    · rw [← hlen]
      exact QTree.ofList_height_le sorted h

end Papers.arxiv_2307_14663
