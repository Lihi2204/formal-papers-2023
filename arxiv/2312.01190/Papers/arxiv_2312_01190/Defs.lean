module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.OutDegree
public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.LabeledTree.RootedPrufer
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Twin Subtrees, Out-Degree Counts, and Total Twin-Pair Enumeration

This module defines twin pairs of rooted fringe subtrees in labeled Cayley trees on `Fin n`,
establishes Stanley's out-degree count sequence enumeration `MCount`, defines the twin-subtree
counts `twinCountDegLT` ($N_{< d}(k)$) and `twinCount` ($N(k)$), and proves the exact
combinatorial decomposition formula for `totalTwinPairsDegLT` ($S_{< d, n}(k)$), `totalTwinPairs`
($S_n(k)$), and `expectedTwins` ($m_n(k)$).

## Main declarations

* `subtreeOutDegreeCount`, `subtreeOutDegreeCount_eq_outDegreeCounts`, `IsTwinPair`,
  `ncard_subtreeVerts_eq_of_isTwinPair`, `disjoint_subtreeVerts_of_isTwinPair`,
  `ne_root_of_isTwinPair`, `maxOutDegreeLT`:
  twin pairs of rooted subtrees, disjointness, non-rootness, and bounded out-degree.
* `seqOfFin`, `validCountFinset`, `validCountFinsetDegLT`, `MCount`, `MCount_eq_stanley`,
  `MCount_mul_denom`, `MCount_real_eq`:
  valid out-degree count sequences and Stanley's enumeration formula.
* `twinCountDegLT`, `twinCount`, `twinCountDegLT_eq_twinCount`, `twinCountDegLT_le_twinCount`,
  `twinCountDegLT_eq_natCard`:
  paired rooted-tree counts $N_{< d}(k)$ and $N(k)$.
* `twinPairCountDegLT`, `totalTwinPairsDegLT`, `totalTwinPairs`,
  `totalTwinPairsDegLT_eq_zero_of_le`, `totalTwinPairsDegLT_eq`, `totalTwinPairs_eq`,
  `expectedTwinsDegLT`, `expectedTwins`, `expectedTwins_eq_formula`,
  `expectedTwins_eq_zero_of_le`, `expectedTwinsDegLT_le_expectedTwins`, `expectedTwins_eq_avg`:
  exact enumeration of twin subtree pairs in all rooted trees on `Fin n` and expectations.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Section 1, line 106 and Eq. `\eqref{1}`–`\eqref{????}`: `IsTwinPair`, `MCount`,
    `MCount_eq_stanley`, `MCount_mul_denom`, `MCount_real_eq`.
  * Eq. `\eqref{3}` and Note (lines 136–139): `twinCount`, `twinCountDegLT`,
    `twinCountDegLT_eq_natCard`.
  * Eq. `\eqref{4}` and lines 141–145: `totalTwinPairsDegLT`, `totalTwinPairs`,
    `totalTwinPairsDegLT_eq`, `totalTwinPairs_eq`, `expectedTwins`, `expectedTwins_eq_formula`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### 1. Twin Subtrees in a Rooted Tree -/

section TwinSubtrees

/-- Number of vertices `w` in the rooted subtree at `u` inside `(T, r)` whose out-degree equals
`j`. -/
noncomputable def subtreeOutDegreeCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) (j : ℕ) : ℕ :=
  ({w : Fin n | w ∈ SimpleGraph.subtreeVerts T hT r u ∧ hT.outDegree r w = j}).ncard

/-- Definitional expansion of `subtreeOutDegreeCount`. -/
theorem subtreeOutDegreeCount_def {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) (j : ℕ) :
    subtreeOutDegreeCount hT r u j =
      ({w : Fin n | w ∈ SimpleGraph.subtreeVerts T hT r u ∧ hT.outDegree r w = j}).ncard := by
  rfl

/-- `subtreeOutDegreeCount hT r u j` coincides with `outDegreeCounts` of the induced subtree
graph rooted at `u`. -/
theorem subtreeOutDegreeCount_eq_outDegreeCounts {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (r u : Fin n) (j : ℕ)
    [Fintype (SimpleGraph.subtreeVerts T hT r u)] :
    subtreeOutDegreeCount hT r u j =
      (hT.isTree_subtreeGraph r u).outDegreeCounts
        ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩ j := by
  classical
  rw [subtreeOutDegreeCount_def, SimpleGraph.IsTree.outDegreeCounts_def]
  have hcard_eq :
      (Finset.univ.filter fun w : SimpleGraph.subtreeVerts T hT r u ↦
        (hT.isTree_subtreeGraph r u).outDegree
          ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩ w = j).card =
      (Finset.univ.filter fun w : Fin n ↦
        w ∈ SimpleGraph.subtreeVerts T hT r u ∧ hT.outDegree r w = j).card := by
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, w.2, (hT.outDegree_subtreeGraph_eq r u w).symm.trans
          (Finset.mem_filter.mp hw).2⟩) (fun _ _ _ _ ↦ Subtype.ext) fun w hw ↦ ?_
    obtain ⟨hw_mem, hdeg⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨⟨w, hw_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hT.outDegree_subtreeGraph_eq r u ⟨w, hw_mem⟩).trans hdeg⟩, rfl⟩
  rw [hcard_eq, ← Set.ncard_coe_finset]; congr 1; ext w; simp

/-- Summing `subtreeOutDegreeCount hT r u j` over `j < n` recovers the number of vertices in the
subtree at `u`. -/
theorem sum_range_subtreeOutDegreeCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) :
    ∑ j ∈ Finset.range n, subtreeOutDegreeCount hT r u j =
      (SimpleGraph.subtreeVerts T hT r u).ncard := by
  classical
  let _ : Fintype (SimpleGraph.subtreeVerts T hT r u) := Fintype.ofFinite _
  let u₀ : SimpleGraph.subtreeVerts T hT r u := ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩
  have hle : Fintype.card (SimpleGraph.subtreeVerts T hT r u) ≤ n :=
    (Fintype.card_le_of_injective (Subtype.val : SimpleGraph.subtreeVerts T hT r u → Fin n)
      Subtype.val_injective).trans_eq (Fintype.card_fin n)
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j ↦ (hT.isTree_subtreeGraph r u).outDegreeCounts u₀ j) hle
  have htail : ∑ j ∈ Finset.Ico (Fintype.card (SimpleGraph.subtreeVerts T hT r u)) n,
      (hT.isTree_subtreeGraph r u).outDegreeCounts u₀ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (hT.isTree_subtreeGraph r u).outDegreeCounts_eq_zero_of_le
      u₀ (Finset.mem_Ico.mp hj).1
  rw [(hT.isTree_subtreeGraph r u).sum_range_outDegreeCounts u₀, htail, add_zero] at hsplit
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hsplit]
  exact Finset.sum_congr rfl fun j _ ↦ subtreeOutDegreeCount_eq_outDegreeCounts hT r u j

/-- Two distinct vertices `u ≠ v` form a twin pair in `(T, r)` if their rooted subtrees have the
same count of vertices of every out-degree `j`. -/
def IsTwinPair {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u v : Fin n) : Prop :=
  u ≠ v ∧ ∀ j : ℕ, subtreeOutDegreeCount hT r u j = subtreeOutDegreeCount hT r v j

/-- Definitional expansion of `IsTwinPair`. -/
theorem isTwinPair_def {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u v : Fin n) :
    IsTwinPair hT r u v =
      (u ≠ v ∧ ∀ j : ℕ, subtreeOutDegreeCount hT r u j = subtreeOutDegreeCount hT r v j) := by
  rfl

/-- Characterization of `IsTwinPair`. -/
@[simp, grind =]
theorem isTwinPair_iff {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u v : Fin n) :
    IsTwinPair hT r u v ↔
      u ≠ v ∧ ∀ j : ℕ, subtreeOutDegreeCount hT r u j = subtreeOutDegreeCount hT r v j := by
  rw [isTwinPair_def]

/-- `IsTwinPair` is symmetric in `u` and `v`. -/
theorem isTwinPair_symm {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r u v : Fin n}
    (h : IsTwinPair hT r u v) : IsTwinPair hT r v u := ⟨h.1.symm, fun j ↦ (h.2 j).symm⟩

/-- Twin subtrees have the same number of vertices. -/
theorem ncard_subtreeVerts_eq_of_isTwinPair {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r u v : Fin n} (h : IsTwinPair hT r u v) :
    (SimpleGraph.subtreeVerts T hT r u).ncard = (SimpleGraph.subtreeVerts T hT r v).ncard := by
  rw [← sum_range_subtreeOutDegreeCount hT r u, ← sum_range_subtreeOutDegreeCount hT r v]
  exact Finset.sum_congr rfl fun j _ ↦ h.2 j

/-- Twin subtrees are vertex-disjoint. -/
theorem disjoint_subtreeVerts_of_isTwinPair {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r u v : Fin n} (h : IsTwinPair hT r u v) :
    Disjoint (SimpleGraph.subtreeVerts T hT r u) (SimpleGraph.subtreeVerts T hT r v) :=
  hT.disjoint_subtreeVerts_of_ncard_eq r h.1 (ncard_subtreeVerts_eq_of_isTwinPair h)

/-- Neither root of a twin pair can coincide with the ambient root `r`. -/
theorem ne_root_of_isTwinPair {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree} {r u v : Fin n}
    (h : IsTwinPair hT r u v) : u ≠ r ∧ v ≠ r :=
  ⟨hT.ne_root_of_ncard_subtreeVerts_eq h.1 (ncard_subtreeVerts_eq_of_isTwinPair h),
    hT.ne_root_of_ncard_subtreeVerts_eq h.1.symm (ncard_subtreeVerts_eq_of_isTwinPair h).symm⟩

/-- Predicate asserting that every vertex in the rooted subtree at `u` has out-degree strictly
less than `d`. -/
def maxOutDegreeLT {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u : Fin n) (d : ℕ) :
    Prop :=
  ∀ w ∈ SimpleGraph.subtreeVerts T hT r u, hT.outDegree r w < d

/-- Definitional expansion of `maxOutDegreeLT`. -/
theorem maxOutDegreeLT_def {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u : Fin n)
    (d : ℕ) :
    maxOutDegreeLT hT r u d =
      (∀ w ∈ SimpleGraph.subtreeVerts T hT r u, hT.outDegree r w < d) := by rfl

/-- Characterization of `maxOutDegreeLT`. -/
@[simp, grind =]
theorem maxOutDegreeLT_iff {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u : Fin n)
    (d : ℕ) :
    maxOutDegreeLT hT r u d ↔
      ∀ w ∈ SimpleGraph.subtreeVerts T hT r u, hT.outDegree r w < d := by rw [maxOutDegreeLT_def]

/-- Every subtree of a tree on `Fin n` automatically satisfies `maxOutDegreeLT hT r u n`. -/
theorem maxOutDegreeLT_card {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r u : Fin n) :
    maxOutDegreeLT hT r u n := fun w _ ↦
  (hT.outDegree_lt_card r w).trans_eq (Fintype.card_fin n)

/-- Equivalence between `maxOutDegreeLT hT r u d` and vanishing of `subtreeOutDegreeCount` for
all `j ≥ d`. -/
theorem maxOutDegreeLT_iff_subtreeOutDegreeCount {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (r u : Fin n) (d : ℕ) :
    maxOutDegreeLT hT r u d ↔ ∀ j : ℕ, d ≤ j → subtreeOutDegreeCount hT r u j = 0 := by
  classical
  refine ⟨fun h j hj ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [subtreeOutDegreeCount_def, Set.ncard_eq_zero (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hdeg⟩; exact absurd (hdeg ▸ h w hw) (not_lt_of_ge hj)
  · by_contra hlt
    have hzero := h (hT.outDegree r w) (not_lt.mp hlt)
    rw [subtreeOutDegreeCount_def, Set.ncard_eq_zero (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem] at hzero
    exact hzero w ⟨hw, rfl⟩

/-- Twin subtrees share the same `maxOutDegreeLT` bound. -/
theorem maxOutDegreeLT_congr_of_isTwinPair {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r u v : Fin n} (h : IsTwinPair hT r u v) (d : ℕ) :
    maxOutDegreeLT hT r u d ↔ maxOutDegreeLT hT r v d := by
  simp only [maxOutDegreeLT_iff_subtreeOutDegreeCount, h.2]

end TwinSubtrees

/-! ### 2. Valid Out-Degree Count Sequences and Stanley's `MCount` -/

section OutDegreeCountSequences

/-- Extend a finite tuple `a : Fin k → ℕ` by zero to an infinite sequence `ℕ → ℕ`. -/
def seqOfFin {k : ℕ} (a : Fin k → ℕ) (j : ℕ) : ℕ := if h : j < k then a ⟨j, h⟩ else 0

/-- Definitional expansion of `seqOfFin`. -/
theorem seqOfFin_def {k : ℕ} (a : Fin k → ℕ) (j : ℕ) :
    seqOfFin a j = if h : j < k then a ⟨j, h⟩ else 0 := by rfl

/-- Evaluation of `seqOfFin a j` for `j < k`. -/
@[simp, grind =]
theorem seqOfFin_of_lt {k : ℕ} (a : Fin k → ℕ) {j : ℕ} (hj : j < k) :
    seqOfFin a j = a ⟨j, hj⟩ := by rw [seqOfFin_def]; split_ifs; rfl

/-- Evaluation of `seqOfFin a j` for `k ≤ j`. -/
@[simp, grind =]
theorem seqOfFin_of_le {k : ℕ} (a : Fin k → ℕ) {j : ℕ} (hj : k ≤ j) :
    seqOfFin a j = 0 := by
  rw [seqOfFin_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hj)

/-- `seqOfFin` is injective on `Fin k → ℕ`. -/
theorem seqOfFin_injective {k : ℕ} : Function.Injective (seqOfFin (k := k)) := fun _ _ h ↦
  funext fun j ↦ by simpa [seqOfFin_of_lt _ j.2] using congrFun h j.1

/-- Finite set of all tuples `a : Fin k → ℕ` whose zero-extension is a valid out-degree count
sequence on `k` vertices. -/
noncomputable def validCountFinset (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun a ↦
    SimpleGraph.IsOutDegreeCountSeq k (seqOfFin a)

/-- Definitional expansion of `validCountFinset`. -/
theorem validCountFinset_def (k : ℕ) :
    validCountFinset k = (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun a ↦
      SimpleGraph.IsOutDegreeCountSeq k (seqOfFin a) := by rfl

/-- Membership characterization for `validCountFinset`. -/
@[simp, grind =]
theorem mem_validCountFinset_iff {k : ℕ} {a : Fin k → ℕ} :
    a ∈ validCountFinset k ↔ SimpleGraph.IsOutDegreeCountSeq k (seqOfFin a) := by
  rw [validCountFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ha ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, ha⟩⟩
  have hsum := (SimpleGraph.isOutDegreeCountSeq_iff k (seqOfFin a)).mp ha |>.1
  have hle : a j ≤ ∑ i ∈ Finset.range k, seqOfFin a i := by
    simpa [seqOfFin_of_lt _ j.2] using Finset.single_le_sum (f := seqOfFin a)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr j.2)
  omega

/-- Finite set of valid out-degree count tuples on `k` vertices with maximum out-degree `< d`. -/
noncomputable def validCountFinsetDegLT (d k : ℕ) : Finset (Fin k → ℕ) :=
  (validCountFinset k).filter fun a ↦ ∀ j : Fin k, d ≤ j.1 → a j = 0

/-- Definitional expansion of `validCountFinsetDegLT`. -/
theorem validCountFinsetDegLT_def (d k : ℕ) :
    validCountFinsetDegLT d k =
      (validCountFinset k).filter fun a ↦ ∀ j : Fin k, d ≤ j.1 → a j = 0 := by rfl

/-- Membership characterization for `validCountFinsetDegLT`. -/
@[simp, grind =]
theorem mem_validCountFinsetDegLT_iff {d k : ℕ} {a : Fin k → ℕ} :
    a ∈ validCountFinsetDegLT d k ↔
      SimpleGraph.IsOutDegreeCountSeq k (seqOfFin a) ∧ ∀ j : Fin k, d ≤ j.1 → a j = 0 := by
  rw [validCountFinsetDegLT_def, Finset.mem_filter, mem_validCountFinset_iff]

/-- `validCountFinsetDegLT d k` is a subset of `validCountFinset k`. -/
theorem validCountFinsetDegLT_subset (d k : ℕ) : validCountFinsetDegLT d k ⊆ validCountFinset k :=
  Finset.filter_subset _ _

/-- When `k ≤ d`, the degree bound `< d` is vacuous on `k` vertices. -/
theorem validCountFinsetDegLT_eq_validCountFinset {d k : ℕ} (hkd : k ≤ d) :
    validCountFinsetDegLT d k = validCountFinset k := by
  ext a; simp only [mem_validCountFinsetDegLT_iff, mem_validCountFinset_iff,
    and_iff_left_iff_imp]; exact fun _ j hj ↦ by omega

/-- Number of rooted trees on `Fin k` whose out-degree count sequence equals `c`. -/
noncomputable def MCount (k : ℕ) (c : ℕ → ℕ) : ℕ :=
  Nat.card {p : Fin k × SimpleGraph (Fin k) //
    ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j}

/-- Definitional expansion of `MCount`. -/
theorem MCount_def (k : ℕ) (c : ℕ → ℕ) :
    MCount k c = Nat.card {p : Fin k × SimpleGraph (Fin k) //
      ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j} := by rfl

/-- **Stanley's formula** for `MCount`: when `1 ≤ k`, `MCount k c` equals
`((k - 1)! * k!) / outDegreeCountDenom k c` if `c` is a valid out-degree count sequence, and `0`
otherwise. -/
theorem MCount_eq_stanley {k : ℕ} (hk : 1 ≤ k) (c : ℕ → ℕ) :
    MCount k c =
      if SimpleGraph.IsOutDegreeCountSeq k c then
        ((k - 1)! * k !) / SimpleGraph.outDegreeCountDenom k c
      else 0 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; rw [MCount_def]
  have h := SimpleGraph.natCard_isTree_rooted_outDegreeCounts_eq (V := Fin k) c
  rwa [Fintype.card_fin] at h

/-- Exact multiplicative form of Stanley's formula for `MCount`. -/
theorem MCount_mul_denom {k : ℕ} (hk : 1 ≤ k) (c : ℕ → ℕ) :
    SimpleGraph.outDegreeCountDenom k c * MCount k c =
      if SimpleGraph.IsOutDegreeCountSeq k c then (k - 1)! * k ! else 0 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; rw [MCount_def]
  have h := SimpleGraph.natCard_isTree_rooted_outDegreeCounts_mul_denom (V := Fin k) c
  rwa [Fintype.card_fin] at h

/-- Real-valued division form of Stanley's formula for valid out-degree count sequences. -/
theorem MCount_real_eq {k : ℕ} (hk : 1 ≤ k) {c : ℕ → ℕ}
    (hc : SimpleGraph.IsOutDegreeCountSeq k c) :
    (MCount k c : ℝ) =
      ((k - 1)! * k ! : ℝ) /
        ((∏ j ∈ Finset.range k, ((j ! : ℝ) ^ c j)) * (∏ j ∈ Finset.range k, ((c j)! : ℝ))) := by
  have hmul := MCount_mul_denom hk c; rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hmul
  have hdenR : (SimpleGraph.outDegreeCountDenom k c : ℝ) =
      (∏ j ∈ Finset.range k, ((j ! : ℝ) ^ c j)) * (∏ j ∈ Finset.range k, ((c j)! : ℝ)) := by
    rw [SimpleGraph.outDegreeCountDenom_def]; push_cast; rfl
  rw [← hdenR]
  exact eq_div_of_mul_eq (by exact_mod_cast (SimpleGraph.outDegreeCountDenom_pos k c).ne')
    (by rw [mul_comm]; exact_mod_cast hmul)

end OutDegreeCountSequences

/-! ### 3. Twin-Tree Pair Counts `twinCountDegLT` and `twinCount` -/

section TwinCounts

/-- Number of ordered pairs of rooted trees on `Fin k` having identical out-degree counts and
all out-degrees strictly less than `d`, denoted $N_{< d}(k)$. -/
noncomputable def twinCountDegLT (d k : ℕ) : ℕ :=
  ∑ a ∈ validCountFinsetDegLT d k, (MCount k (seqOfFin a)) ^ 2

/-- Definitional expansion of `twinCountDegLT`. -/
theorem twinCountDegLT_def (d k : ℕ) :
    twinCountDegLT d k = ∑ a ∈ validCountFinsetDegLT d k, (MCount k (seqOfFin a)) ^ 2 := by rfl

/-- Total number of ordered pairs of rooted trees on `Fin k` having identical out-degree counts,
denoted $N(k)$. -/
noncomputable def twinCount (k : ℕ) : ℕ := ∑ a ∈ validCountFinset k, (MCount k (seqOfFin a)) ^ 2

/-- Definitional expansion of `twinCount`. -/
theorem twinCount_def (k : ℕ) :
    twinCount k = ∑ a ∈ validCountFinset k, (MCount k (seqOfFin a)) ^ 2 := by rfl

/-- For `k ≤ d`, `twinCountDegLT d k = twinCount k`. -/
theorem twinCountDegLT_eq_twinCount {d k : ℕ} (hkd : k ≤ d) :
    twinCountDegLT d k = twinCount k := by
  rw [twinCountDegLT_def, twinCount_def, validCountFinsetDegLT_eq_validCountFinset hkd]

/-- Monotonicity: `twinCountDegLT d k ≤ twinCount k`. -/
theorem twinCountDegLT_le_twinCount (d k : ℕ) : twinCountDegLT d k ≤ twinCount k :=
  Finset.sum_le_sum_of_subset (validCountFinsetDegLT_subset d k)

/-- Combinatorial interpretation of `twinCountDegLT d k` as the number of ordered pairs of
rooted trees `(p₁, p₂)` on `Fin k` sharing identical out-degree counts and having all out-degrees
strictly below `d`. -/
theorem twinCountDegLT_eq_natCard {d k : ℕ} (hk : 1 ≤ k) :
    twinCountDegLT d k =
      Nat.card
        {q : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree} ×
            {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree} //
          (∀ j : ℕ, q.1.2.outDegreeCounts q.1.1.1 j = q.2.2.outDegreeCounts q.2.1.1 j) ∧
          (∀ w : Fin k, q.1.2.outDegree q.1.1.1 w < d) ∧
          (∀ w : Fin k, q.2.2.outDegree q.2.1.1 w < d)} := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Rooted := {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}
  let Pair := {q : Rooted × Rooted //
    (∀ j : ℕ, q.1.2.outDegreeCounts q.1.1.1 j = q.2.2.outDegreeCounts q.2.1.1 j) ∧
    (∀ w : Fin k, q.1.2.outDegree q.1.1.1 w < d) ∧ (∀ w : Fin k, q.2.2.outDegree q.2.1.1 w < d)}
  let Fiber (a : Fin k → ℕ) := {p : Fin k × SimpleGraph (Fin k) //
    ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = seqOfFin a j}
  have hdeg_iff : ∀ p : Rooted, (∀ w : Fin k, p.2.outDegree p.1.1 w < d) ↔
      (∀ j : Fin k, d ≤ j.1 → p.2.outDegreeCounts p.1.1 j.1 = 0) := fun p ↦
    ⟨fun h j hj ↦ by
      rw [SimpleGraph.IsTree.outDegreeCounts_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun w _ ↦ ne_of_lt (lt_of_lt_of_le (h w) hj),
    fun h w ↦ by
      by_contra hlt
      have hw_lt := (p.2.outDegree_lt_card p.1.1 w).trans_eq (Fintype.card_fin k)
      have hzero := h ⟨_, hw_lt⟩ (not_lt.mp hlt)
      rw [SimpleGraph.IsTree.outDegreeCounts_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hzero
      exact hzero (Finset.mem_univ w) rfl⟩
  have hseq_eq : ∀ p : Rooted,
      seqOfFin (fun j : Fin k ↦ p.2.outDegreeCounts p.1.1 j.1) = p.2.outDegreeCounts p.1.1 :=
    fun p ↦ funext fun j ↦ by
      by_cases hj : j < k
      · exact seqOfFin_of_lt _ hj
      · rw [seqOfFin_of_le _ (not_lt.mp hj)]
        exact (p.2.outDegreeCounts_eq_zero_of_le p.1.1
          (by simpa [Fintype.card_fin] using not_lt.mp hj)).symm
  let eqv : Pair ≃ Σ a : validCountFinsetDegLT d k, Fiber a.1 × Fiber a.1 :=
    { toFun := fun q ↦
        let a : Fin k → ℕ := fun j ↦ q.1.1.2.outDegreeCounts q.1.1.1.1 j.1
        have ha_mem : a ∈ validCountFinsetDegLT d k := by
          rw [mem_validCountFinsetDegLT_iff, hseq_eq q.1.1]
          exact ⟨by simpa [Fintype.card_fin] using
            q.1.1.2.isOutDegreeCountSeq_outDegreeCounts q.1.1.1.1, (hdeg_iff q.1.1).mp q.2.2.1⟩
        ⟨⟨a, ha_mem⟩, ⟨q.1.1.1, q.1.1.2, fun j ↦ congrFun (hseq_eq q.1.1).symm j⟩,
          ⟨q.1.2.1, q.1.2.2, fun j ↦ (q.2.1 j).symm.trans (congrFun (hseq_eq q.1.1).symm j)⟩⟩
      invFun := fun ⟨a, p₁, p₂⟩ ↦
        let r₁ : Rooted := ⟨p₁.1, p₁.2.choose⟩; let r₂ : Rooted := ⟨p₂.1, p₂.2.choose⟩
        have ha_lt := (mem_validCountFinsetDegLT_iff.mp a.2).2
        ⟨(r₁, r₂), fun j ↦ (p₁.2.choose_spec j).trans (p₂.2.choose_spec j).symm,
          (hdeg_iff r₁).mpr fun j hj ↦ (p₁.2.choose_spec j.1).trans
            (by rw [seqOfFin_of_lt _ j.2]; exact ha_lt j hj),
          (hdeg_iff r₂).mpr fun j hj ↦ (p₂.2.choose_spec j.1).trans
            (by rw [seqOfFin_of_lt _ j.2]; exact ha_lt j hj)⟩
      left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨a, p₁, p₂⟩ ↦ by
        have ha : (fun j : Fin k ↦ p₁.2.choose.outDegreeCounts p₁.1.1 j.1) = a.1 :=
          funext fun j ↦ (p₁.2.choose_spec j.1).trans (seqOfFin_of_lt _ j.2)
        have haux (a' : validCountFinsetDegLT d k) (ha' : a' = a) (q₁ q₂ : Fiber a'.1)
            (h1 : q₁.1 = p₁.1) (h2 : q₂.1 = p₂.1) : HEq (q₁, q₂) (p₁, p₂) := by
          subst ha'; exact heq_of_eq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        exact Sigma.ext (Subtype.ext ha) (haux _ (Subtype.ext ha) _ _ rfl rfl) }
  change twinCountDegLT d k = Nat.card Pair
  rw [Nat.card_congr eqv, Nat.card_sigma, twinCountDegLT_def,
    ← Finset.sum_attach (validCountFinsetDegLT d k) fun a ↦ (MCount k (seqOfFin a)) ^ 2]
  exact (Finset.sum_congr rfl fun a _ ↦ by rw [Nat.card_prod, ← sq, MCount_def]).symm

end TwinCounts

/-! ### 4. Total Twin-Pair Counts and Combinatorial Decomposition -/

section TotalTwinPairs

section TransportHelpers

private lemma iso_neighborSet_image {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (x : V₁) : e '' G₁.neighborSet x = G₂.neighborSet (e x) := by
  ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
  exact ⟨fun ⟨w, hxw, hw⟩ ↦ hw ▸ e.map_rel_iff.mpr hxw, fun hy ↦
    ⟨e.symm y, e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hy), e.apply_symm_apply y⟩⟩

private lemma iso_outDegree_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (hG₁ : G₁.IsTree)
    (hG₂ : G₂.IsTree) {r₁ : V₁} {r₂ : V₂} (hr : e r₁ = r₂) (w : V₁) :
    hG₂.outDegree r₂ (e w) = hG₁.outDegree r₁ w := by
  have hncard : (G₂.neighborSet (e w)).ncard = (G₁.neighborSet w).ncard := by
    rw [← iso_neighborSet_image e w, Set.ncard_image_of_injective _ e.injective]
  by_cases hw : w = r₁
  · subst hw; rw [hr, hG₂.outDegree_root_eq_ncard_neighborSet,
      hG₁.outDegree_root_eq_ncard_neighborSet, ← hr, hncard]
  · have h1 := hG₂.outDegree_add_one_eq_ncard_neighborSet
      fun h ↦ hw (e.injective (h.trans hr.symm))
    have h2 := hG₁.outDegree_add_one_eq_ncard_neighborSet hw; omega

private lemma iso_outDegreeCounts_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (hG₁ : G₁.IsTree)
    (hG₂ : G₂.IsTree) {r₁ : V₁} {r₂ : V₂} (hr : e r₁ = r₂) (j : ℕ) :
    hG₂.outDegreeCounts r₂ j = hG₁.outDegreeCounts r₁ j := by
  rw [SimpleGraph.IsTree.outDegreeCounts_def, SimpleGraph.IsTree.outDegreeCounts_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _ _ h ↦ e.symm.injective h) fun w hw ↦
    ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (iso_outDegree_eq e hG₁ hG₂ hr w).trans (Finset.mem_filter.mp hw).2⟩, e.symm_apply_apply w⟩
  have h' := iso_outDegree_eq e hG₁ hG₂ hr (e.symm w); rw [e.apply_symm_apply] at h'
  exact h'.symm.trans (Finset.mem_filter.mp hw).2

private lemma iso_rootParent_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {r₁ : V₁} {r₂ : V₂} (hr : e r₁ = r₂)
    (w : V₁) : hG₂.rootParent r₂ (e w) = e (hG₁.rootParent r₁ w) := by
  by_cases hw : w = r₁
  · subst hw; rw [hr, hG₂.rootParent_self, hG₁.rootParent_self, hr]
  · rw [hG₂.rootParent_eq_iff]
    exact Or.inr ⟨fun h ↦ hw (e.injective (h.trans hr.symm)),
      e.map_rel_iff.mpr (hG₁.adj_rootParent_of_ne hw),
      by rw [← hr, e.dist_eq, e.dist_eq]; have hd := hG₁.dist_rootParent_add_one hw; omega⟩

private lemma parent_isChild_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r z : V}
    (hz : z ≠ r) : hT.IsChild r (hT.rootParent r z) z := by
  rw [hT.isChild_iff_adj_and_dist_eq]; exact ⟨(hT.adj_rootParent_of_ne hz).symm,
    by simpa only [SimpleGraph.dist_comm] using (hT.dist_rootParent_add_one hz).symm⟩

private lemma rootParent_eq_treeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r v : V} (hv : v ≠ r) : hT.rootParent r v = hT.treeParent r v :=
  (hT.isAncestor_treeParent_of_isChild (parent_isChild_of_ne hT hv)).symm

private lemma mem_subtreeVerts_iff_eq_or_rootParent {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r u x : V} (hx : x ≠ r) :
    x ∈ SimpleGraph.subtreeVerts T hT r u ↔
      x = u ∨ hT.rootParent r x ∈ SimpleGraph.subtreeVerts T hT r u := by
  rw [SimpleGraph.subtreeVerts_eq_sector, hT.mem_sector_iff, hT.mem_sector_iff,
    hT.isAncestor_iff_eq_or_isAncestor_treeParent hx, ← rootParent_eq_treeParent hT hx, eq_comm]

end TransportHelpers

/-- Number of ordered twin pairs `(u, v)` of size `k` and max out-degree `< d` in a single
rooted tree `p` on `Fin n`. -/
noncomputable def twinPairCountDegLT (d : ℕ) {n : ℕ}
    (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) (k : ℕ) : ℕ :=
  Nat.card {uv : Fin n × Fin n //
    IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
    (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k ∧
    maxOutDegreeLT p.2 p.1.1 uv.1 d}

/-- Definitional expansion of `twinPairCountDegLT`. -/
theorem twinPairCountDegLT_def (d : ℕ) {n : ℕ}
    (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) (k : ℕ) :
    twinPairCountDegLT d p k = Nat.card {uv : Fin n × Fin n //
      IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
      (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k ∧
      maxOutDegreeLT p.2 p.1.1 uv.1 d} := by rfl

/-- Total number of ordered size-`k` twin pairs of max out-degree `< d` summed over all rooted
trees on `Fin n`, denoted $S_{< d, n}(k)$. -/
noncomputable def totalTwinPairsDegLT (d n k : ℕ) : ℕ :=
  let _ := Fintype.ofFinite {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}
  ∑ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}, twinPairCountDegLT d p k

/-- `totalTwinPairsDegLT` expressed as a sum over any `Fintype` instance on rooted trees. -/
theorem totalTwinPairsDegLT_eq_sum (d n k : ℕ)
    [inst : Fintype {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}] :
    totalTwinPairsDegLT d n k =
      ∑ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}, twinPairCountDegLT d p k := by
  rw [totalTwinPairsDegLT, Subsingleton.elim (Fintype.ofFinite _) inst]

/-- `totalTwinPairsDegLT` as `Nat.card` of the dependent sigma type of rooted trees paired with
their twin pairs. -/
theorem totalTwinPairsDegLT_eq_natCard (d n k : ℕ) :
    totalTwinPairsDegLT d n k = Nat.card (Σ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
      {uv : Fin n × Fin n //
        IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
        (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k ∧
        maxOutDegreeLT p.2 p.1.1 uv.1 d}) := by
  classical
  rw [totalTwinPairsDegLT_eq_sum, Nat.card_sigma]; rfl

/-- Total number of ordered size-`k` twin pairs across all rooted trees on `Fin n`, denoted
$S_n(k)$. -/
noncomputable def totalTwinPairs (n k : ℕ) : ℕ := totalTwinPairsDegLT n n k

/-- Definitional expansion of `totalTwinPairs`. -/
theorem totalTwinPairs_def (n k : ℕ) : totalTwinPairs n k = totalTwinPairsDegLT n n k := by rfl

/-- At `d = n`, `twinPairCountDegLT n p k` drops the `< n` out-degree condition because every
vertex in `Fin n` has out-degree `< n`. -/
theorem twinPairCountDegLT_n_eq {n : ℕ}
    (p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}) (k : ℕ) :
    twinPairCountDegLT n p k = Nat.card {uv : Fin n × Fin n //
      IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
      (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k} := by
  rw [twinPairCountDegLT_def]; exact Nat.card_congr (Equiv.subtypeEquivRight fun uv ↦
    ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, maxOutDegreeLT_card p.2 p.1.1 uv.1⟩⟩)

/-- `totalTwinPairs n k` equals the unrestricted sum over all rooted trees on `Fin n`. -/
theorem totalTwinPairs_eq_sum (n k : ℕ)
    [Fintype {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}] :
    totalTwinPairs n k = ∑ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
      Nat.card {uv : Fin n × Fin n //
        IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
        (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k} := by
  rw [totalTwinPairs_def, totalTwinPairsDegLT_eq_sum]
  exact Finset.sum_congr rfl fun p _ ↦ twinPairCountDegLT_n_eq p k

/-- Monotonicity: `totalTwinPairsDegLT d n k ≤ totalTwinPairs n k`. -/
theorem totalTwinPairsDegLT_le_totalTwinPairs (d n k : ℕ) :
    totalTwinPairsDegLT d n k ≤ totalTwinPairs n k := by
  classical
  rw [totalTwinPairsDegLT_eq_sum, totalTwinPairs_eq_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [twinPairCountDegLT_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun y ↦ y.1) h)

/-- No size-`k` twin pairs can exist in a tree of size `n ≤ 2 * k`. -/
theorem totalTwinPairsDegLT_eq_zero_of_le {d n k : ℕ} (hk : 1 ≤ k) (hle : n ≤ 2 * k) :
    totalTwinPairsDegLT d n k = 0 := by
  by_cases hk0 : k = 0
  · omega
  classical
  rw [totalTwinPairsDegLT_eq_natCard]
  suffices IsEmpty (Σ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
      {uv : Fin n × Fin n // IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
        (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k ∧
        maxOutDegreeLT p.2 p.1.1 uv.1 d}) from Nat.card_of_isEmpty
  refine ⟨fun ⟨⟨⟨r, T⟩, hT⟩, ⟨⟨u, v⟩, htwin, hcard_u, _⟩⟩ ↦ ?_⟩
  let A := (SimpleGraph.subtreeVerts T hT r u).toFinset
  let B := (SimpleGraph.subtreeVerts T hT r v).toFinset
  have hA_card : A.card = k := by simpa [A, ← Nat.card_coe_set_eq, Set.ncard_def] using hcard_u
  have hB_card : B.card = k := by
    simpa [B, ← Nat.card_coe_set_eq, Set.ncard_def] using
      (ncard_subtreeVerts_eq_of_isTwinPair htwin).symm.trans hcard_u
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hxA hxB ↦
    Set.disjoint_left.mp (disjoint_subtreeVerts_of_isTwinPair htwin)
      ((Set.mem_toFinset).mp hxA) ((Set.mem_toFinset).mp hxB)
  have hne := ne_root_of_isTwinPair htwin
  have hrA : r ∉ A := fun hr ↦ hne.1 ((hT.isAncestor_root_iff).mp ((Set.mem_toFinset).mp hr))
  have hrB : r ∉ B := fun hr ↦ hne.2 ((hT.isAncestor_root_iff).mp ((Set.mem_toFinset).mp hr))
  have hcard_le := Finset.card_le_card (Finset.subset_univ (insert r (A ∪ B)))
  rw [Finset.card_insert_of_notMem (by simp [hrA, hrB]), Finset.card_union_of_disjoint hAB,
    hA_card, hB_card, Finset.card_univ, Fintype.card_fin] at hcard_le; omega

section BijectionHelpers

private abbrev TwinRootedPair (d n k : ℕ) : Type :=
  Σ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
    {uv : Fin n × Fin n //
      IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
      (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k ∧
      maxOutDegreeLT p.2 p.1.1 uv.1 d}

private abbrev TwinSubPairTrees (d k : ℕ) : Type :=
  {q : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree} ×
      {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree} //
    (∀ j : ℕ, q.1.2.outDegreeCounts q.1.1.1 j = q.2.2.outDegreeCounts q.2.1.1 j) ∧
    (∀ w : Fin k, q.1.2.outDegree q.1.1.1 w < d) ∧ (∀ w : Fin k, q.2.2.outDegree q.2.1.1 w < d)}

private abbrev complFinset {n : ℕ} (A B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (A ∪ B)

private noncomputable def twinSubFinset {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) : Finset (Fin n) := by
  classical
  exact (SimpleGraph.subtreeVerts T hT r u).toFinset

private lemma mem_twinSubFinset {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u x : Fin n} : x ∈ twinSubFinset hT r u ↔ x ∈ SimpleGraph.subtreeVerts T hT r u := by
  classical
  rw [twinSubFinset, Set.mem_toFinset]

private lemma coe_twinSubFinset {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) : (twinSubFinset hT r u : Set (Fin n)) = SimpleGraph.subtreeVerts T hT r u := by
  ext x; exact Finset.mem_coe.trans (mem_twinSubFinset hT)

private noncomputable abbrev twinCompl {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u v : Fin n) : Finset (Fin n) := complFinset (twinSubFinset hT r u) (twinSubFinset hT r v)

private abbrev TwinDecomp (d n k : ℕ) : Type :=
  Σ AB : (Σ A : (Finset.univ : Finset (Fin n)).powersetCard k,
      (Finset.univ \ A.1).powersetCard k),
    TwinSubPairTrees d k ×
    {p : ↥(complFinset AB.1.1 AB.2.1) × SimpleGraph ↥(complFinset AB.1.1 AB.2.1) //
      p.2.IsTree} ×
    ↥(complFinset AB.1.1 AB.2.1) × ↥(complFinset AB.1.1 AB.2.1)

private lemma twinDecomp_ext {d n k : ℕ} {x₁ x₂ : TwinDecomp d n k}
    (hA : x₁.1.1.1 = x₂.1.1.1) (hB : x₁.1.2.1 = x₂.1.2.1) (hq : x₁.2.1 = x₂.2.1)
    (hr3 : x₁.2.2.1.1.1.1 = x₂.2.2.1.1.1.1)
    (hT3 : ∀ a b : Fin n, ∀ ha₁ : a ∈ complFinset x₁.1.1.1 x₁.1.2.1,
      ∀ hb₁ : b ∈ complFinset x₁.1.1.1 x₁.1.2.1, ∀ ha₂ : a ∈ complFinset x₂.1.1.1 x₂.1.2.1,
      ∀ hb₂ : b ∈ complFinset x₂.1.1.1 x₂.1.2.1,
      x₁.2.2.1.1.2.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔ x₂.2.2.1.1.2.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩)
    (hpu : x₁.2.2.2.1.1 = x₂.2.2.2.1.1) (hpv : x₁.2.2.2.2.1 = x₂.2.2.2.2.1) : x₁ = x₂ := by
  rcases x₁ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, ⟨⟨⟨_, _⟩, T₁⟩, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases x₂ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, ⟨⟨⟨_, _⟩, T₂⟩, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only at hA hB hq hr3 hpu hpv; subst hA hB hq hr3 hpu hpv
  obtain rfl : T₁ = T₂ :=
    SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext (hT3 u.1 v.1 _ _ _ _)); rfl

private lemma twinRootedPair_ext {d n k : ℕ} {y₁ y₂ : TwinRootedPair d n k}
    (hr : y₁.1.1.1 = y₂.1.1.1) (hT : y₁.1.1.2 = y₂.1.1.2)
    (hu : y₁.2.1.1 = y₂.2.1.1) (hv : y₁.2.1.2 = y₂.2.1.2) : y₁ = y₂ := by
  rcases y₁ with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rcases y₂ with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩
  dsimp only at hr hT hu hv; subst hr hT hu hv; rfl

private lemma subtreeGraph_rootParent_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r u : Fin n) (x : SimpleGraph.subtreeVerts T hT r u) (hx : x.1 ≠ u) :
    ((hT.isTree_subtreeGraph r u).rootParent
      ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩ x).1 = hT.rootParent r x.1 := by
  let u₀ : SimpleGraph.subtreeVerts T hT r u := ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩
  have hchildT := (hT.isChild_subtreeGraph_iff r u
    ((hT.isTree_subtreeGraph r u).rootParent u₀ x) x).mp
    (parent_isChild_of_ne (hT.isTree_subtreeGraph r u) fun h ↦ hx (congrArg Subtype.val h))
  rw [rootParent_eq_treeParent hT hchildT.ne_root, hT.isAncestor_treeParent_of_isChild hchildT]

private noncomputable def subParent {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}) (pu y : Fin n) (hy : y ∈ A) : Fin n :=
  let e := A.orderIsoOfFin hA
  if y = (e p.1.1).1 then pu else (e (p.2.rootParent p.1.1 (e.symm ⟨y, hy⟩))).1

private lemma subParent_root {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}) (pu : Fin n)
    (hy : ((A.orderIsoOfFin hA) p.1.1).1 ∈ A) :
    subParent hA p pu ((A.orderIsoOfFin hA) p.1.1).1 hy = pu := by
  dsimp only [subParent]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma subParent_ne {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}) (pu : Fin n) {z : Fin k}
    (hz : z ≠ p.1.1) (hy : ((A.orderIsoOfFin hA) z).1 ∈ A) :
    subParent hA p pu ((A.orderIsoOfFin hA) z).1 hy =
      ((A.orderIsoOfFin hA) (p.2.rootParent p.1.1 z)).1 := by
  let e := A.orderIsoOfFin hA; dsimp only [subParent]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (e.injective (Subtype.ext h)) hz]
  exact congrArg (fun t ↦ (e (p.2.rootParent p.1.1 t)).1) (e.symm_apply_apply z)

private lemma subParent_mem_or {n k : ℕ} {A : Finset (Fin n)} (hA : A.card = k)
    (p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}) (pu y : Fin n) (hy : y ∈ A) :
    subParent hA p pu y hy = pu ∨ subParent hA p pu y hy ∈ A := by
  dsimp only [subParent]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr ((A.orderIsoOfFin hA) _).2

private noncomputable def parentMapOfTwinDecomp {d n k : ℕ} (x : TwinDecomp d n k)
    (y : Fin n) : Fin n :=
  if hyA : y ∈ x.1.1.1 then
    subParent (Finset.mem_powersetCard.mp x.1.1.2).2 x.2.1.1.1 x.2.2.2.1.1 y hyA
  else if hyB : y ∈ x.1.2.1 then
    subParent (Finset.mem_powersetCard.mp x.1.2.2).2 x.2.1.1.2 x.2.2.2.2.1 y hyB
  else (x.2.2.1.2.rootParent x.2.2.1.1.1 ⟨y, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ y, fun h ↦ (Finset.mem_union.mp h).elim hyA hyB⟩⟩).1

private lemma disjoint_of_twinDecomp {d n k : ℕ} (x : TwinDecomp d n k) :
    Disjoint x.1.1.1 x.1.2.1 :=
  Finset.disjoint_left.mpr fun _ hyA hyB ↦
    (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp x.1.2.2).1 hyB)).2 hyA

private lemma parentMapOfTwinDecomp_u {d n k : ℕ} (x : TwinDecomp d n k) :
    parentMapOfTwinDecomp x
      ((x.1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.1.2).2) x.2.1.1.1.1.1).1 =
      x.2.2.2.1.1 := by
  dsimp only [parentMapOfTwinDecomp]
  rw [dite_eq_left_of_eq_true (eq_true ((x.1.1.1.orderIsoOfFin _) _).2), subParent_root]

private lemma parentMapOfTwinDecomp_eA_ne {d n k : ℕ} (x : TwinDecomp d n k) {z : Fin k}
    (hz : z ≠ x.2.1.1.1.1.1) :
    parentMapOfTwinDecomp x
      ((x.1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.1.2).2) z).1 =
      ((x.1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.1.2).2)
        (x.2.1.1.1.2.rootParent x.2.1.1.1.1.1 z)).1 := by
  dsimp only [parentMapOfTwinDecomp]
  rw [dite_eq_left_of_eq_true (eq_true ((x.1.1.1.orderIsoOfFin _) z).2), subParent_ne _ _ _ hz]

private lemma parentMapOfTwinDecomp_v {d n k : ℕ} (x : TwinDecomp d n k) :
    parentMapOfTwinDecomp x
      ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2) x.2.1.1.2.1.1).1 =
      x.2.2.2.2.1 := by
  have hvB := ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2) x.2.1.1.2.1.1).2
  dsimp only [parentMapOfTwinDecomp]
  rw [dite_eq_right_of_eq_false (eq_false (Finset.disjoint_right.mp (disjoint_of_twinDecomp x)
    hvB)), dite_eq_left_of_eq_true (eq_true hvB), subParent_root]

private lemma parentMapOfTwinDecomp_eB_ne {d n k : ℕ} (x : TwinDecomp d n k) {z : Fin k}
    (hz : z ≠ x.2.1.1.2.1.1) :
    parentMapOfTwinDecomp x
      ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2) z).1 =
      ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2)
        (x.2.1.1.2.2.rootParent x.2.1.1.2.1.1 z)).1 := by
  have hzB := ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2) z).2
  dsimp only [parentMapOfTwinDecomp]
  rw [dite_eq_right_of_eq_false (eq_false (Finset.disjoint_right.mp (disjoint_of_twinDecomp x)
    hzB)), dite_eq_left_of_eq_true (eq_true hzB), subParent_ne _ _ _ hz]

private lemma parentMapOfTwinDecomp_mem_C {d n k : ℕ} (x : TwinDecomp d n k)
    (z : ↥(complFinset x.1.1.1 x.1.2.1)) :
    parentMapOfTwinDecomp x z.1 = (x.2.2.1.2.rootParent x.2.2.1.1.1 z).1 := by
  have hz := Finset.notMem_union.mp (Finset.mem_sdiff.mp z.2).2
  dsimp only [parentMapOfTwinDecomp]
  rw [dite_eq_right_of_eq_false (eq_false hz.1), dite_eq_right_of_eq_false (eq_false hz.2)]

private lemma parentMapOfTwinDecomp_self {d n k : ℕ} (x : TwinDecomp d n k) :
    parentMapOfTwinDecomp x x.2.2.1.1.1.1 = x.2.2.1.1.1.1 := by
  rw [parentMapOfTwinDecomp_mem_C x x.2.2.1.1.1, x.2.2.1.2.rootParent_self]

private lemma parentMapOfTwinDecomp_notMem_left {d n k : ℕ} (x : TwinDecomp d n k) {z : Fin n}
    (hz : z ∉ x.1.1.1) : parentMapOfTwinDecomp x z ∉ x.1.1.1 := by
  dsimp only [parentMapOfTwinDecomp]; rw [dite_eq_right_of_eq_false (eq_false hz)]
  split_ifs with hzB
  · rcases subParent_mem_or _ x.2.1.1.2 x.2.2.2.2.1 z hzB with h | h
    · exact fun h' ↦ (Finset.mem_sdiff.mp x.2.2.2.2.2).2 (Finset.mem_union_left _ (h ▸ h'))
    · exact Finset.disjoint_right.mp (disjoint_of_twinDecomp x) h
  · exact fun h ↦ (Finset.mem_sdiff.mp (x.2.2.1.2.rootParent x.2.2.1.1.1 _).2).2
      (Finset.mem_union_left _ h)

private lemma parentMapOfTwinDecomp_notMem_right {d n k : ℕ} (x : TwinDecomp d n k) {z : Fin n}
    (hz : z ∉ x.1.2.1) : parentMapOfTwinDecomp x z ∉ x.1.2.1 := by
  dsimp only [parentMapOfTwinDecomp]
  by_cases hzA : z ∈ x.1.1.1
  · rw [dite_eq_left_of_eq_true (eq_true hzA)]
    rcases subParent_mem_or _ x.2.1.1.1 x.2.2.2.1.1 z hzA with h | h
    · exact fun h' ↦ (Finset.mem_sdiff.mp x.2.2.2.1.2).2 (Finset.mem_union_right _ (h ▸ h'))
    · exact Finset.disjoint_left.mp (disjoint_of_twinDecomp x) h
  · rw [dite_eq_right_of_eq_false (eq_false hzA), dite_eq_right_of_eq_false (eq_false hz)]
    exact fun h ↦ (Finset.mem_sdiff.mp (x.2.2.1.2.rootParent x.2.2.1.1.1 _).2).2
      (Finset.mem_union_right _ h)

private lemma exists_iterate_parent_sub {n k : ℕ} {P : Fin n → Fin n}
    {A : Finset (Fin n)} (hA : A.card = k) {p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}}
    (hstep : ∀ z : Fin k, z ≠ p.1.1 →
      P ((A.orderIsoOfFin hA) z).1 = ((A.orderIsoOfFin hA) (p.2.rootParent p.1.1 z)).1)
    {y : Fin n} (hy : y ∈ A) : ∃ m : ℕ, P^[m] y = ((A.orderIsoOfFin hA) p.1.1).1 := by
  let e := A.orderIsoOfFin hA
  have aux (m : ℕ) (z : Fin k) (hz : p.1.2.dist z p.1.1 = m) :
      ∃ m' : ℕ, P^[m'] (e z).1 = (e p.1.1).1 := by
    induction m generalizing z with
    | zero => exact ⟨0, by rw [Function.iterate_zero_apply, p.2.connected.dist_eq_zero_iff.mp hz]⟩
    | succ m ih =>
      have hzp : z ≠ p.1.1 := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hz; exact Nat.zero_ne_add_one m hz
      have hd := p.2.dist_rootParent_add_one hzp
      obtain ⟨m', hm'⟩ := ih (p.2.rootParent p.1.1 z) (by omega)
      exact ⟨m' + 1, by rw [Function.iterate_succ_apply, hstep z hzp]; exact hm'⟩
  obtain ⟨m', hm'⟩ := aux (p.1.2.dist (e.symm ⟨y, hy⟩) p.1.1) (e.symm ⟨y, hy⟩) rfl
  rw [congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)] at hm'; exact ⟨m', hm'⟩

private lemma exists_iterate_parentMapOfTwinDecomp {d n k : ℕ} (x : TwinDecomp d n k)
    (y : Fin n) : ∃ m : ℕ, (parentMapOfTwinDecomp x)^[m] y = x.2.2.1.1.1.1 := by
  let p₃ := x.2.2.1
  have hC_iter (m : ℕ) (z : ↥(complFinset x.1.1.1 x.1.2.1)) :
      (parentMapOfTwinDecomp x)^[m] z.1 = ((p₃.2.rootParent p₃.1.1)^[m] z).1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        parentMapOfTwinDecomp_mem_C]
  have hC_reach (z : ↥(complFinset x.1.1.1 x.1.2.1)) :
      ∃ m : ℕ, (parentMapOfTwinDecomp x)^[m] z.1 = p₃.1.1.1 :=
    ⟨p₃.1.2.dist z p₃.1.1, by rw [hC_iter, p₃.2.iterate_rootParent_dist]⟩
  by_cases hyA : y ∈ x.1.1.1
  · obtain ⟨mA, hmA⟩ := exists_iterate_parent_sub (Finset.mem_powersetCard.mp x.1.1.2).2
      (fun _ hz ↦ parentMapOfTwinDecomp_eA_ne x hz) hyA
    obtain ⟨mC, hmC⟩ := hC_reach x.2.2.2.1
    exact ⟨mC + (mA + 1), by rw [Function.iterate_add_apply, Function.iterate_succ_apply', hmA,
      parentMapOfTwinDecomp_u]; exact hmC⟩
  · by_cases hyB : y ∈ x.1.2.1
    · obtain ⟨mB, hmB⟩ := exists_iterate_parent_sub (Finset.mem_powersetCard.mp x.1.2.2).2
        (fun _ hz ↦ parentMapOfTwinDecomp_eB_ne x hz) hyB
      obtain ⟨mC, hmC⟩ := hC_reach x.2.2.2.2
      exact ⟨mC + (mB + 1), by rw [Function.iterate_add_apply, Function.iterate_succ_apply', hmB,
        parentMapOfTwinDecomp_v]; exact hmC⟩
    · exact hC_reach ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦
        (Finset.mem_union.mp h).elim hyA hyB⟩⟩

private lemma rootParent_graphOfParentMap {V : Type*} {r : V} {P : V → V}
    (hP0 : P r = r) (hP : ∀ z : V, ∃ m, P^[m] z = r) :
    (SimpleGraph.isTree_graphOfParentMap hP0 hP).rootParent r = P :=
  congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap r).right_inv ⟨P, hP0, hP⟩)

private lemma mem_subtreeVerts_of_iterate_parent {V : Type*} {r u : V} {P : V → V}
    (hP0 : P r = r) (hP : ∀ z : V, ∃ m, P^[m] z = r) (hur : u ≠ r) :
    ∀ (m : ℕ) (z : V), P^[m] z = u → z ∈ SimpleGraph.subtreeVerts
      (SimpleGraph.graphOfParentMap P) (SimpleGraph.isTree_graphOfParentMap hP0 hP) r u := by
  let hT := SimpleGraph.isTree_graphOfParentMap hP0 hP
  have hrp : hT.rootParent r = P := rootParent_graphOfParentMap hP0 hP
  intro m; induction m with
  | zero => intro z hz; rw [Function.iterate_zero_apply] at hz; subst hz
            exact SimpleGraph.self_mem_subtreeVerts hT r z
  | succ m ih =>
    intro z hz
    by_cases hzu : z = u
    · subst hzu; exact SimpleGraph.self_mem_subtreeVerts hT r z
    · have hzr : z ≠ r := fun h ↦ by rw [h, Function.iterate_fixed hP0] at hz; exact hur hz.symm
      rw [mem_subtreeVerts_iff_eq_or_rootParent hT hzr, hrp]
      exact Or.inr (ih (P z) (Function.iterate_succ_apply P m z ▸ hz))

private lemma notMem_subtreeVerts_of_invariant {V : Type*} {r u : V} {P : V → V}
    (hP0 : P r = r) (hP : ∀ z : V, ∃ m, P^[m] z = r) (S : V → Prop)
    (hSu : ¬ S u) (hSP : ∀ z, S z → S (P z)) (z : V) (hSz : S z) :
    z ∉ SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap P)
      (SimpleGraph.isTree_graphOfParentMap hP0 hP) r u := by
  let hT := SimpleGraph.isTree_graphOfParentMap hP0 hP
  have hrp : hT.rootParent r = P := rootParent_graphOfParentMap hP0 hP
  have aux (m : ℕ) (w : V) (hw : (SimpleGraph.graphOfParentMap P).dist w r = m) (hSw : S w) :
      w ∉ SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap P) hT r u := by
    induction m generalizing w with
    | zero => intro hmem; rw [hT.connected.dist_eq_zero_iff.mp hw] at hmem hSw
              exact hSu ((hT.isAncestor_root_iff.mp hmem) ▸ hSw)
    | succ m ih =>
      intro hmem
      have hwr : w ≠ r := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hw; exact Nat.zero_ne_add_one m hw
      rw [mem_subtreeVerts_iff_eq_or_rootParent hT hwr, hrp] at hmem
      rcases hmem with rfl | hpar
      · exact hSu hSw
      · have hd := hT.dist_rootParent_add_one hwr; rw [hrp] at hd
        exact ih (P w) (by omega) (hSP w hSw) hpar
  exact aux ((SimpleGraph.graphOfParentMap P).dist z r) z rfl hSz

private lemma subtreeVerts_of_parentMap {n k : ℕ} {r : Fin n} {P : Fin n → Fin n}
    (hP0 : P r = r) (hP : ∀ z : Fin n, ∃ m, P^[m] z = r)
    {A : Finset (Fin n)} (hA : A.card = k)
    {p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree}} (hrA : r ∉ A)
    (hstep : ∀ z : Fin k, z ≠ p.1.1 →
      P ((A.orderIsoOfFin hA) z).1 = ((A.orderIsoOfFin hA) (p.2.rootParent p.1.1 z)).1)
    (hP_out : ∀ z : Fin n, z ∉ A → P z ∉ A) :
    SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap P)
      (SimpleGraph.isTree_graphOfParentMap hP0 hP) r ((A.orderIsoOfFin hA) p.1.1).1 =
      (A : Set (Fin n)) := by
  have huA := ((A.orderIsoOfFin hA) p.1.1).2
  ext y; rw [Finset.mem_coe]
  refine ⟨fun hy ↦ Classical.byContradiction fun hyA ↦ notMem_subtreeVerts_of_invariant hP0 hP
    (fun z ↦ z ∉ A) (fun h ↦ h huA) hP_out y hyA hy, fun hyA ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_iterate_parent_sub hA hstep hyA
  exact mem_subtreeVerts_of_iterate_parent hP0 hP (fun h ↦ hrA (h ▸ huA)) m y hm

private lemma subtreeVerts_twinDecomp_left {d n k : ℕ} (x : TwinDecomp d n k) :
    SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap (parentMapOfTwinDecomp x))
      (SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
        (exists_iterate_parentMapOfTwinDecomp x))
      x.2.2.1.1.1.1 ((x.1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.1.2).2)
        x.2.1.1.1.1.1).1 = (x.1.1.1 : Set (Fin n)) :=
  subtreeVerts_of_parentMap (parentMapOfTwinDecomp_self x)
    (exists_iterate_parentMapOfTwinDecomp x) (Finset.mem_powersetCard.mp x.1.1.2).2
    (fun h ↦ (Finset.mem_sdiff.mp x.2.2.1.1.1.2).2 (Finset.mem_union_left _ h))
    (fun _ hz ↦ parentMapOfTwinDecomp_eA_ne x hz)
    (fun _ hz ↦ parentMapOfTwinDecomp_notMem_left x hz)

private lemma subtreeVerts_twinDecomp_right {d n k : ℕ} (x : TwinDecomp d n k) :
    SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap (parentMapOfTwinDecomp x))
      (SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
        (exists_iterate_parentMapOfTwinDecomp x))
      x.2.2.1.1.1.1 ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2)
        x.2.1.1.2.1.1).1 = (x.1.2.1 : Set (Fin n)) :=
  subtreeVerts_of_parentMap (parentMapOfTwinDecomp_self x)
    (exists_iterate_parentMapOfTwinDecomp x) (Finset.mem_powersetCard.mp x.1.2.2).2
    (fun h ↦ (Finset.mem_sdiff.mp x.2.2.1.1.1.2).2 (Finset.mem_union_right _ h))
    (fun _ hz ↦ parentMapOfTwinDecomp_eB_ne x hz)
    (fun _ hz ↦ parentMapOfTwinDecomp_notMem_right x hz)

private noncomputable def isoSubtreeOfParentMap {n k : ℕ} {r : Fin n} {P : Fin n → Fin n}
    (hP0 : P r = r) (hP : ∀ z : Fin n, ∃ m, P^[m] z = r)
    {A : Finset (Fin n)} (hA : A.card = k)
    (p : {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree})
    (hsub : SimpleGraph.subtreeVerts (SimpleGraph.graphOfParentMap P)
      (SimpleGraph.isTree_graphOfParentMap hP0 hP) r ((A.orderIsoOfFin hA) p.1.1).1 =
      (A : Set (Fin n)))
    (hPA_root : P ((A.orderIsoOfFin hA) p.1.1).1 ∉ A)
    (hstep : ∀ z : Fin k, z ≠ p.1.1 →
      P ((A.orderIsoOfFin hA) z).1 = ((A.orderIsoOfFin hA) (p.2.rootParent p.1.1 z)).1) :
    p.1.2 ≃g SimpleGraph.subtreeGraph (SimpleGraph.graphOfParentMap P)
      (SimpleGraph.isTree_graphOfParentMap hP0 hP) r ((A.orderIsoOfFin hA) p.1.1).1 :=
  let e := A.orderIsoOfFin hA
  { toFun := fun i ↦ ⟨(e i).1, (Set.ext_iff.mp hsub (e i).1).mpr (Finset.mem_coe.mpr (e i).2)⟩
    invFun := fun w ↦ e.symm ⟨w.1, Finset.mem_coe.mp ((Set.ext_iff.mp hsub w.1).mp w.2)⟩
    left_inv := fun i ↦ (congrArg e.symm (Subtype.ext rfl)).trans (e.symm_apply_apply i)
    right_inv := fun w ↦ by
      have h : (e (e.symm ⟨w.1, Finset.mem_coe.mp ((Set.ext_iff.mp hsub w.1).mp w.2)⟩)).1 =
          w.1 := congrArg Subtype.val (e.apply_symm_apply _)
      exact Subtype.ext h
    map_rel_iff' := fun {i j} ↦ by
      rw [SimpleGraph.induce_adj, SimpleGraph.graphOfParentMap_adj,
        p.2.adj_iff_rootParent p.1.1]
      simp only [Equiv.coe_fn_mk]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
        have hpar : ∀ a b : Fin k, a ≠ b →
            (P (e a).1 = (e b).1 ↔ p.2.rootParent p.1.1 a = b) := fun a b hab ↦ by
          by_cases ha : a = p.1.1
          · subst ha; rw [p.2.rootParent_self]
            exact ⟨fun h ↦ False.elim (hPA_root (h ▸ (e b).2)), fun h ↦ absurd h hab⟩
          · rw [hstep a ha]; exact ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        simp only [hne, hij, ne_eq, not_false_eq_true, true_and, hpar i j hij,
          hpar j i (Ne.symm hij)] }

private noncomputable def isoSubtreeTwinDecompLeft {d n k : ℕ} (x : TwinDecomp d n k) :
    x.2.1.1.1.1.2 ≃g SimpleGraph.subtreeGraph (SimpleGraph.graphOfParentMap
        (parentMapOfTwinDecomp x))
      (SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
        (exists_iterate_parentMapOfTwinDecomp x))
      x.2.2.1.1.1.1 ((x.1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.1.2).2)
        x.2.1.1.1.1.1).1 :=
  isoSubtreeOfParentMap (parentMapOfTwinDecomp_self x) (exists_iterate_parentMapOfTwinDecomp x)
    (Finset.mem_powersetCard.mp x.1.1.2).2 x.2.1.1.1 (subtreeVerts_twinDecomp_left x)
    (by rw [parentMapOfTwinDecomp_u x]
        exact fun h ↦ (Finset.mem_sdiff.mp x.2.2.2.1.2).2 (Finset.mem_union_left _ h))
    (fun _ hz ↦ parentMapOfTwinDecomp_eA_ne x hz)

private noncomputable def isoSubtreeTwinDecompRight {d n k : ℕ} (x : TwinDecomp d n k) :
    x.2.1.1.2.1.2 ≃g SimpleGraph.subtreeGraph (SimpleGraph.graphOfParentMap
        (parentMapOfTwinDecomp x))
      (SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
        (exists_iterate_parentMapOfTwinDecomp x))
      x.2.2.1.1.1.1 ((x.1.2.1.orderIsoOfFin (Finset.mem_powersetCard.mp x.1.2.2).2)
        x.2.1.1.2.1.1).1 :=
  isoSubtreeOfParentMap (parentMapOfTwinDecomp_self x) (exists_iterate_parentMapOfTwinDecomp x)
    (Finset.mem_powersetCard.mp x.1.2.2).2 x.2.1.1.2 (subtreeVerts_twinDecomp_right x)
    (by rw [parentMapOfTwinDecomp_v x]
        exact fun h ↦ (Finset.mem_sdiff.mp x.2.2.2.2.2).2 (Finset.mem_union_right _ h))
    (fun _ hz ↦ parentMapOfTwinDecomp_eB_ne x hz)

private lemma orderIsoOfFin_congr {n k : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂)
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) (i : Fin k) :
    ((S₁.orderIsoOfFin h₁) i).1 = ((S₂.orderIsoOfFin h₂) i).1 := by subst h; rfl

private lemma orderIsoOfFin_symm_congr {n k : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂)
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) {a : Fin n} (ha₁ : a ∈ S₁) (ha₂ : a ∈ S₂) :
    (S₁.orderIsoOfFin h₁).symm ⟨a, ha₁⟩ = (S₂.orderIsoOfFin h₂).symm ⟨a, ha₂⟩ := by subst h; rfl

private lemma rootParent_notMem_subtreeVerts {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r w : Fin n} (hw : w ≠ r) : hT.rootParent r w ∉ SimpleGraph.subtreeVerts T hT r w := by
  intro hmem; have hd1 := hT.dist_rootParent_add_one hw
  have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp ((hT.mem_sector_iff).mp hmem)
  rw [SimpleGraph.dist_comm (u := r) (v := w), SimpleGraph.dist_comm (u := r)] at hd2; omega

private lemma rootParent_eq_of_eq_graphOfParentMap {V : Type*} {r : V} {P : V → V}
    {G : SimpleGraph V} (hG : G.IsTree) (hEq : G = SimpleGraph.graphOfParentMap P)
    (hP0 : P r = r) (hP : ∀ z : V, ∃ m, P^[m] z = r) : hG.rootParent r = P := by
  subst hEq; exact rootParent_graphOfParentMap hP0 hP

private noncomputable def subtreeFinEquiv {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k) :
    Fin k ≃ SimpleGraph.subtreeVerts T hT r w :=
  let e := (twinSubFinset hT r w).orderIsoOfFin hw_card
  { toFun := fun i ↦ ⟨(e i).1, (mem_twinSubFinset hT).mp (e i).2⟩
    invFun := fun z ↦ e.symm ⟨z.1, (mem_twinSubFinset hT).mpr z.2⟩
    left_inv := fun i ↦ (congrArg e.symm (Subtype.ext rfl)).trans (e.symm_apply_apply i)
    right_inv := fun z ↦ by
      have h : (e (e.symm ⟨z.1, (mem_twinSubFinset hT).mpr z.2⟩)).1 = z.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨z.1, (mem_twinSubFinset hT).mpr z.2⟩)
      exact Subtype.ext h }

private noncomputable def subtreeRooted {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k) :
    {p : Fin k × SimpleGraph (Fin k) // p.2.IsTree} :=
  let f := subtreeFinEquiv hT r w hw_card
  ⟨(f.symm ⟨w, SimpleGraph.self_mem_subtreeVerts hT r w⟩,
      (SimpleGraph.subtreeGraph T hT r w).comap f),
    (SimpleGraph.Iso.comap f (SimpleGraph.subtreeGraph T hT r w)).isTree_iff.mpr
      (hT.isTree_subtreeGraph r w)⟩

private noncomputable def subtreeRootedIso {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k) :
    (subtreeRooted hT r w hw_card).1.2 ≃g SimpleGraph.subtreeGraph T hT r w :=
  ⟨subtreeFinEquiv hT r w hw_card, Iff.rfl⟩

private lemma subtreeRootedIso_root {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k) :
    subtreeRootedIso hT r w hw_card (subtreeRooted hT r w hw_card).1.1 =
      ⟨w, SimpleGraph.self_mem_subtreeVerts hT r w⟩ :=
  (subtreeFinEquiv hT r w hw_card).apply_symm_apply _

private lemma subtreeRooted_outDegreeCounts {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k) (j : ℕ) :
    (subtreeRooted hT r w hw_card).2.outDegreeCounts (subtreeRooted hT r w hw_card).1.1 j =
      subtreeOutDegreeCount hT r w j := by
  classical
  exact (iso_outDegreeCounts_eq (subtreeRootedIso hT r w hw_card) (subtreeRooted hT r w hw_card).2
    (hT.isTree_subtreeGraph r w) (subtreeRootedIso_root hT r w hw_card) j).symm.trans
    (subtreeOutDegreeCount_eq_outDegreeCounts hT r w j).symm

private lemma subtreeRooted_outDegree_lt {n k d : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k)
    (hdeg : maxOutDegreeLT hT r w d) (z : Fin k) :
    (subtreeRooted hT r w hw_card).2.outDegree (subtreeRooted hT r w hw_card).1.1 z < d := by
  rw [← iso_outDegree_eq (subtreeRootedIso hT r w hw_card) (subtreeRooted hT r w hw_card).2
      (hT.isTree_subtreeGraph r w) (subtreeRootedIso_root hT r w hw_card) z,
    hT.outDegree_subtreeGraph_eq]; exact hdeg _ (subtreeRootedIso hT r w hw_card z).2

private lemma subtreeRooted_rootParent {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r w : Fin n) (hw_card : (twinSubFinset hT r w).card = k)
    {z : Fin k} (hz : z ≠ (subtreeRooted hT r w hw_card).1.1) :
    (((twinSubFinset hT r w).orderIsoOfFin hw_card)
      ((subtreeRooted hT r w hw_card).2.rootParent (subtreeRooted hT r w hw_card).1.1 z)).1 =
      hT.rootParent r (((twinSubFinset hT r w).orderIsoOfFin hw_card) z).1 := by
  let iso := subtreeRootedIso hT r w hw_card
  have hne : (iso z).1 ≠ w := fun h ↦ hz <| iso.injective
    (Subtype.ext (h.trans (congrArg Subtype.val (subtreeRootedIso_root hT r w hw_card).symm)))
  have happ (t : Fin k) : (iso t).1 = (((twinSubFinset hT r w).orderIsoOfFin hw_card) t).1 := rfl
  rw [← happ, ← happ]
  exact (congrArg Subtype.val (iso_rootParent_eq iso (subtreeRooted hT r w hw_card).2
    (hT.isTree_subtreeGraph r w) (subtreeRootedIso_root hT r w hw_card) z)).symm.trans
    (subtreeGraph_rootParent_eq hT r w (iso z) hne)

private lemma subtreeRooted_root_eq_of_eq {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u : Fin n} {A : Finset (Fin n)} (hA_eq : twinSubFinset hT r u = A)
    (hA' : (twinSubFinset hT r u).card = k) (hA : A.card = k)
    {i₀ : Fin k} (hu : ((A.orderIsoOfFin hA) i₀).1 = u) :
    (subtreeRooted hT r u hA').1.1 = i₀ := by
  dsimp only [subtreeRooted, subtreeFinEquiv]
  rw [Equiv.coe_fn_symm_mk, orderIsoOfFin_symm_congr hA_eq hA' hA _
    (hu ▸ ((A.orderIsoOfFin hA) i₀).2)]
  exact (A.orderIsoOfFin hA).symm_apply_eq.mpr (Subtype.ext hu.symm)

private lemma subtreeRooted_graph_eq_of_iso {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u : Fin n} {A : Finset (Fin n)} (hA_eq : twinSubFinset hT r u = A)
    (hA' : (twinSubFinset hT r u).card = k) (hA : A.card = k)
    {G : SimpleGraph (Fin k)} (iso : G ≃g SimpleGraph.subtreeGraph T hT r u)
    (hiso : ∀ i : Fin k, (iso i).1 = ((A.orderIsoOfFin hA) i).1) :
    (subtreeRooted hT r u hA').1.2 = G := by
  refine SimpleGraph.ext (funext fun i ↦ funext fun j ↦ propext ?_)
  dsimp only [subtreeRooted, subtreeFinEquiv]
  change T.Adj (((twinSubFinset hT r u).orderIsoOfFin hA') i).1
    (((twinSubFinset hT r u).orderIsoOfFin hA') j).1 ↔ G.Adj i j
  rw [orderIsoOfFin_congr hA_eq hA' hA i, orderIsoOfFin_congr hA_eq hA' hA j,
    ← hiso i, ← hiso j]
  simpa only [SimpleGraph.induce_adj] using iso.map_rel_iff

private lemma rootParent_mem_compl {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u v : Fin n} (hr : r ∈ twinCompl hT r u v) (z : ↥(twinCompl hT r u v)) :
    hT.rootParent r z.1 ∈ twinCompl hT r u v := by
  by_cases hzr : z.1 = r
  · rw [hzr, hT.rootParent_self]; exact hr
  · have hc := parent_isChild_of_ne hT hzr
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_union.mp h).elim
      (fun hpA ↦ (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_left _
        ((mem_twinSubFinset hT).mpr
          (hT.mem_subtreeVerts_of_isChild ((mem_twinSubFinset hT).mp hpA) hc))))
      (fun hpB ↦ (Finset.mem_sdiff.mp z.2).2 (Finset.mem_union_right _
        ((mem_twinSubFinset hT).mpr
          (hT.mem_subtreeVerts_of_isChild ((mem_twinSubFinset hT).mp hpB) hc))))⟩

private lemma complParentMap_iter {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u v : Fin n} (hr : r ∈ twinCompl hT r u v) (z : ↥(twinCompl hT r u v)) :
    ∃ m : ℕ, (fun w : ↥(twinCompl hT r u v) ↦
      (⟨hT.rootParent r w.1, rootParent_mem_compl hT hr w⟩ :
        ↥(twinCompl hT r u v)))^[m] z = ⟨r, hr⟩ := by
  let P₃ : ↥(twinCompl hT r u v) → ↥(twinCompl hT r u v) :=
    fun w ↦ ⟨hT.rootParent r w.1, rootParent_mem_compl hT hr w⟩
  have hval (m : ℕ) : (P₃^[m] z).1 = (hT.rootParent r)^[m] z.1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  exact ⟨T.dist z.1 r, Subtype.ext (by rw [hval, hT.iterate_rootParent_dist])⟩

private lemma subtype_adj_iff_val {V : Type*} {P : V → Prop} {f : Subtype P → Subtype P}
    {g : V → V} (hf : ∀ z : Subtype P, (f z).1 = g z.1) (a b : Subtype P) :
    (a.1 ≠ b.1 ∧ (g a.1 = b.1 ∨ g b.1 = a.1)) ↔ (a ≠ b ∧ (f a = b ∨ f b = a)) :=
  ⟨fun ⟨hab, h⟩ ↦ ⟨fun h' ↦ hab (congrArg Subtype.val h'),
      h.elim (fun h1 ↦ Or.inl (Subtype.ext ((hf a).trans h1)))
        (fun h2 ↦ Or.inr (Subtype.ext ((hf b).trans h2)))⟩,
    fun ⟨hab, h⟩ ↦ ⟨fun h' ↦ hab (Subtype.ext h'),
      h.elim (fun h1 ↦ Or.inl ((hf a).symm.trans (congrArg Subtype.val h1)))
        (fun h2 ↦ Or.inr ((hf b).symm.trans (congrArg Subtype.val h2)))⟩⟩

private lemma induce_compl_eq_graphOfParentMap {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r u v : Fin n} (hr : r ∈ twinCompl hT r u v) :
    T.induce (twinCompl hT r u v : Set (Fin n)) =
      SimpleGraph.graphOfParentMap (fun w : ↥(twinCompl hT r u v) ↦
        (⟨hT.rootParent r w.1, rootParent_mem_compl hT hr w⟩ : ↥(twinCompl hT r u v))) := by
  ext a b; rw [SimpleGraph.induce_adj, SimpleGraph.graphOfParentMap_adj, hT.adj_iff_rootParent r]
  exact subtype_adj_iff_val (P := fun x ↦ x ∈ twinCompl hT r u v)
    (f := fun w ↦ ⟨hT.rootParent r w.1, rootParent_mem_compl hT hr w⟩)
    (g := hT.rootParent r) (fun _ ↦ rfl) a b

private lemma rootParent_mem_twinCompl {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r a b : Fin n} (ha : a ≠ r)
    (hdisj : Disjoint (SimpleGraph.subtreeVerts T hT r a) (SimpleGraph.subtreeVerts T hT r b)) :
    hT.rootParent r a ∈ twinCompl hT r a b :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_union.mp h).elim
    (fun hA ↦ rootParent_notMem_subtreeVerts hT ha ((mem_twinSubFinset hT).mp hA))
    (fun hB ↦ Set.disjoint_left.mp hdisj (SimpleGraph.self_mem_subtreeVerts hT r a)
      (hT.mem_subtreeVerts_of_isChild ((mem_twinSubFinset hT).mp hB)
        (parent_isChild_of_ne hT ha)))⟩

private noncomputable def twinRootedPairToDecomp (d n k : ℕ) :
    TwinRootedPair d n k → TwinDecomp d n k
  | ⟨⟨⟨r, T⟩, hT⟩, ⟨⟨u, v⟩, htwin, hcard_u, hdeg_u⟩⟩ =>
    let A := twinSubFinset hT r u
    let B := twinSubFinset hT r v
    have hA_card : A.card = k := by rw [← Set.ncard_coe_finset, coe_twinSubFinset]; exact hcard_u
    have hB_card : B.card = k := by
      rw [← Set.ncard_coe_finset, coe_twinSubFinset, ← ncard_subtreeVerts_eq_of_isTwinPair htwin,
        hcard_u]
    have hdisj := disjoint_subtreeVerts_of_isTwinPair htwin
    have hne := ne_root_of_isTwinPair htwin
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hzA hzB ↦
      Set.disjoint_left.mp hdisj ((mem_twinSubFinset hT).mp hzA) ((mem_twinSubFinset hT).mp hzB)
    have hA_mem : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA_card⟩
    have hB_mem : B ∈ (Finset.univ \ A).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨fun _ hz ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hzA ↦ Finset.disjoint_left.mp hAB hzA hz⟩, hB_card⟩
    let p₁ := subtreeRooted hT r u hA_card; let p₂ := subtreeRooted hT r v hB_card
    have hq : (∀ j : ℕ, p₁.2.outDegreeCounts p₁.1.1 j = p₂.2.outDegreeCounts p₂.1.1 j) ∧
        (∀ w : Fin k, p₁.2.outDegree p₁.1.1 w < d) ∧
        (∀ w : Fin k, p₂.2.outDegree p₂.1.1 w < d) :=
      ⟨fun j ↦ (subtreeRooted_outDegreeCounts hT r u hA_card j).trans
          ((htwin.2 j).trans (subtreeRooted_outDegreeCounts hT r v hB_card j).symm),
        fun w ↦ subtreeRooted_outDegree_lt hT r u hA_card hdeg_u w,
        fun w ↦ subtreeRooted_outDegree_lt hT r v hB_card
          ((maxOutDegreeLT_congr_of_isTwinPair htwin d).mp hdeg_u) w⟩
    have hrC : r ∈ complFinset A B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      (Finset.mem_union.mp h).elim
        (fun hrA ↦ hne.1 ((hT.isAncestor_root_iff).mp ((mem_twinSubFinset hT).mp hrA)))
        (fun hrB ↦ hne.2 ((hT.isAncestor_root_iff).mp ((mem_twinSubFinset hT).mp hrB)))⟩
    have hT₃ : (T.induce (complFinset A B : Set (Fin n))).IsTree := by
      rw [induce_compl_eq_graphOfParentMap hT hrC]
      exact SimpleGraph.isTree_graphOfParentMap (Subtype.ext (hT.rootParent_self r))
        (complParentMap_iter hT hrC)
    have hpv : hT.rootParent r v ∈ complFinset A B := by
      simpa only [twinCompl, complFinset, Finset.union_comm] using
        rootParent_mem_twinCompl hT hne.2 hdisj.symm
    ⟨⟨⟨A, hA_mem⟩, ⟨B, hB_mem⟩⟩, ⟨(p₁, p₂), hq⟩,
      ⟨(⟨r, hrC⟩, T.induce (complFinset A B : Set (Fin n))), hT₃⟩,
      ⟨hT.rootParent r u, rootParent_mem_twinCompl hT hne.1 hdisj⟩, ⟨hT.rootParent r v, hpv⟩⟩

private noncomputable def twinDecompToRootedPair (d n k : ℕ) :
    TwinDecomp d n k → TwinRootedPair d n k := fun x ↦ by
  let hA : x.1.1.1.card = k := (Finset.mem_powersetCard.mp x.1.1.2).2
  let hB : x.1.2.1.card = k := (Finset.mem_powersetCard.mp x.1.2.2).2
  let T := SimpleGraph.graphOfParentMap (parentMapOfTwinDecomp x)
  let hT := SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
    (exists_iterate_parentMapOfTwinDecomp x)
  let r := x.2.2.1.1.1.1
  let u := ((x.1.1.1.orderIsoOfFin hA) x.2.1.1.1.1.1).1
  let v := ((x.1.2.1.orderIsoOfFin hB) x.2.1.1.2.1.1).1
  let isoL := isoSubtreeTwinDecompLeft x; let isoR := isoSubtreeTwinDecompRight x
  have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (disjoint_of_twinDecomp x)
    ((x.1.1.1.orderIsoOfFin hA) x.2.1.1.1.1.1).2
    (by change u ∈ x.1.2.1; rw [h]; exact ((x.1.2.1.orderIsoOfFin hB) x.2.1.1.2.1.1).2)
  have hru : isoL x.2.1.1.1.1.1 = ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩ := Subtype.ext rfl
  have hrv : isoR x.2.1.1.2.1.1 = ⟨v, SimpleGraph.self_mem_subtreeVerts hT r v⟩ := Subtype.ext rfl
  have htwin : IsTwinPair hT r u v := ⟨huv, fun j ↦ by
    classical
    rw [subtreeOutDegreeCount_eq_outDegreeCounts hT r u j,
      subtreeOutDegreeCount_eq_outDegreeCounts hT r v j,
      iso_outDegreeCounts_eq isoL x.2.1.1.1.2 (hT.isTree_subtreeGraph r u) hru j,
      iso_outDegreeCounts_eq isoR x.2.1.1.2.2 (hT.isTree_subtreeGraph r v) hrv j]
    exact x.2.1.2.1 j⟩
  have hcard_u : (SimpleGraph.subtreeVerts T hT r u).ncard = k := by
    rw [subtreeVerts_twinDecomp_left x, Set.ncard_coe_finset]; exact hA
  have hdeg_u : maxOutDegreeLT hT r u d := fun w hw ↦ by
    have hdeg := iso_outDegree_eq isoL x.2.1.1.1.2 (hT.isTree_subtreeGraph r u) hru
      (isoL.symm ⟨w, hw⟩)
    rw [isoL.apply_symm_apply ⟨w, hw⟩, hT.outDegree_subtreeGraph_eq] at hdeg
    exact hdeg ▸ x.2.1.2.2.1 (isoL.symm ⟨w, hw⟩)
  exact ⟨⟨(r, T), hT⟩, ⟨(u, v), htwin, hcard_u, hdeg_u⟩⟩

private lemma parentMap_eq_rootParent_on_sub {n k : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {r w : Fin n} {P : Fin n → Fin n}
    (hA_card : (twinSubFinset hT r w).card = k)
    (hroot : P (((twinSubFinset hT r w).orderIsoOfFin hA_card)
      (subtreeRooted hT r w hA_card).1.1).1 = hT.rootParent r w)
    (hstep : ∀ z : Fin k, z ≠ (subtreeRooted hT r w hA_card).1.1 →
      P (((twinSubFinset hT r w).orderIsoOfFin hA_card) z).1 =
        (((twinSubFinset hT r w).orderIsoOfFin hA_card)
          ((subtreeRooted hT r w hA_card).2.rootParent
            (subtreeRooted hT r w hA_card).1.1 z)).1)
    {z : Fin n} (hz : z ∈ twinSubFinset hT r w) :
    P z = hT.rootParent r z := by
  let e := (twinSubFinset hT r w).orderIsoOfFin hA_card
  let p := subtreeRooted hT r w hA_card
  have hw_eq : (e p.1.1).1 = w := congrArg Subtype.val
    ((subtreeFinEquiv hT r w hA_card).apply_symm_apply
      ⟨w, SimpleGraph.self_mem_subtreeVerts hT r w⟩)
  by_cases hzw : z = w
  · subst hzw; exact (congrArg P hw_eq).symm.trans hroot
  · have hne : e.symm ⟨z, hz⟩ ≠ p.1.1 := fun h ↦
      hzw ((congrArg Subtype.val ((e.symm_apply_eq).mp h)).trans hw_eq)
    have hez : (e (e.symm ⟨z, hz⟩)).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    exact (congrArg P hez.symm).trans <| (hstep _ hne).trans <|
      (subtreeRooted_rootParent hT r w hA_card hne).trans (congrArg (hT.rootParent r) hez)

private noncomputable def twinRootedPairEquivTwinDecomp (d n k : ℕ) :
    TwinRootedPair d n k ≃ TwinDecomp d n k where
  toFun := twinRootedPairToDecomp d n k
  invFun := twinDecompToRootedPair d n k
  left_inv y := by
    rcases y with ⟨⟨⟨r, T⟩, hT⟩, ⟨⟨u, v⟩, htwin, hcard_u, hdeg_u⟩⟩
    let x := twinRootedPairToDecomp d n k ⟨⟨(r, T), hT⟩, ⟨(u, v), htwin, hcard_u, hdeg_u⟩⟩
    have hA_card : (twinSubFinset hT r u).card = k := by
      rw [← Set.ncard_coe_finset, coe_twinSubFinset]; exact hcard_u
    have hB_card : (twinSubFinset hT r v).card = k := by
      rw [← Set.ncard_coe_finset, coe_twinSubFinset]
      exact (ncard_subtreeVerts_eq_of_isTwinPair htwin).symm.trans hcard_u
    have hpar_eq : parentMapOfTwinDecomp x = hT.rootParent r := funext fun z ↦ by
      by_cases hzA : z ∈ twinSubFinset hT r u
      · exact parentMap_eq_rootParent_on_sub hT hA_card (parentMapOfTwinDecomp_u x)
          (fun _ hz ↦ parentMapOfTwinDecomp_eA_ne x hz) hzA
      · by_cases hzB : z ∈ twinSubFinset hT r v
        · exact parentMap_eq_rootParent_on_sub hT hB_card (parentMapOfTwinDecomp_v x)
            (fun _ hz ↦ parentMapOfTwinDecomp_eB_ne x hz) hzB
        · have hzC : z ∈ twinCompl hT r u v := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ z, fun h ↦ (Finset.mem_union.mp h).elim hzA hzB⟩
          have hrC : r ∈ twinCompl hT r u v := x.2.2.1.1.1.2
          have hrp₃ := rootParent_eq_of_eq_graphOfParentMap x.2.2.1.2
            (induce_compl_eq_graphOfParentMap hT hrC) (Subtype.ext (hT.rootParent_self r))
            (complParentMap_iter hT hrC)
          exact (parentMapOfTwinDecomp_mem_C x ⟨z, hzC⟩).trans
            (congrArg (fun f ↦ (f ⟨z, hzC⟩).1) hrp₃)
    exact twinRootedPair_ext rfl
      (by dsimp only [twinDecompToRootedPair]; rw [hpar_eq]
          exact congrArg Subtype.val
            ((SimpleGraph.rootedTreeEquivParentMap r).left_inv ⟨T, hT⟩))
      (congrArg Subtype.val ((subtreeFinEquiv hT r u hA_card).apply_symm_apply
        ⟨u, SimpleGraph.self_mem_subtreeVerts hT r u⟩))
      (congrArg Subtype.val ((subtreeFinEquiv hT r v hB_card).apply_symm_apply
        ⟨v, SimpleGraph.self_mem_subtreeVerts hT r v⟩))
  right_inv x := by
    let y := twinDecompToRootedPair d n k x
    let T := SimpleGraph.graphOfParentMap (parentMapOfTwinDecomp x)
    let hT := SimpleGraph.isTree_graphOfParentMap (parentMapOfTwinDecomp_self x)
      (exists_iterate_parentMapOfTwinDecomp x)
    let r := x.2.2.1.1.1.1
    have hA_x : x.1.1.1.card = k := (Finset.mem_powersetCard.mp x.1.1.2).2
    have hB_x : x.1.2.1.card = k := (Finset.mem_powersetCard.mp x.1.2.2).2
    let u := ((x.1.1.1.orderIsoOfFin hA_x) x.2.1.1.1.1.1).1
    let v := ((x.1.2.1.orderIsoOfFin hB_x) x.2.1.1.2.1.1).1
    have hA : twinSubFinset hT r u = x.1.1.1 :=
      Finset.coe_inj.mp <| (coe_twinSubFinset hT r u).trans (subtreeVerts_twinDecomp_left x)
    have hB : twinSubFinset hT r v = x.1.2.1 :=
      Finset.coe_inj.mp <| (coe_twinSubFinset hT r v).trans (subtreeVerts_twinDecomp_right x)
    have hq : (twinRootedPairToDecomp d n k y).2.1 = x.2.1 :=
      Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext (subtreeRooted_root_eq_of_eq hT hA (hA ▸ hA_x) hA_x rfl)
          (subtreeRooted_graph_eq_of_iso hT hA (hA ▸ hA_x) hA_x (isoSubtreeTwinDecompLeft x)
            fun _ ↦ rfl)))
        (Subtype.ext (Prod.ext (subtreeRooted_root_eq_of_eq hT hB (hB ▸ hB_x) hB_x rfl)
          (subtreeRooted_graph_eq_of_iso hT hB (hB ▸ hB_x) hB_x (isoSubtreeTwinDecompRight x)
            fun _ ↦ rfl))))
    have hrp := rootParent_graphOfParentMap (parentMapOfTwinDecomp_self x)
      (exists_iterate_parentMapOfTwinDecomp x)
    refine twinDecomp_ext hA hB hq rfl ?_ ((congrFun hrp u).trans (parentMapOfTwinDecomp_u x))
      ((congrFun hrp v).trans (parentMapOfTwinDecomp_v x))
    intro a b _ _ ha₂ hb₂
    change T.Adj a b ↔ x.2.2.1.1.2.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩; dsimp only [T]
    rw [SimpleGraph.graphOfParentMap_adj, x.2.2.1.2.adj_iff_rootParent x.2.2.1.1.1]
    exact subtype_adj_iff_val (fun z ↦ (parentMapOfTwinDecomp_mem_C x z).symm) ⟨a, ha₂⟩ ⟨b, hb₂⟩

end BijectionHelpers

/-- **Main Combinatorial Formula (bounded degree)**: for `1 ≤ k` and `2 * k < n`, the total
number of ordered size-`k` twin subtree pairs of maximum out-degree `< d` across all rooted trees
on `Fin n`, denoted $S_{< d, n}(k)$, equals
$\binom{n}{k}\binom{n-k}{k} N_{< d}(k) (n - 2k)^{n - 2k - 1} (n - 2k)^2$. -/
theorem totalTwinPairsDegLT_eq {d n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    totalTwinPairsDegLT d n k =
      Nat.choose n k * Nat.choose (n - k) k * twinCountDegLT d k *
        (n - 2 * k) ^ (n - 2 * k - 1) * (n - 2 * k) ^ 2 := by
  classical
  rw [totalTwinPairsDegLT_eq_natCard, Nat.card_congr (twinRootedPairEquivTwinDecomp d n k),
    Nat.card_sigma]
  have hfiber : ∀ AB : (Σ A : (Finset.univ : Finset (Fin n)).powersetCard k,
      (Finset.univ \ A.1).powersetCard k),
      Nat.card (TwinSubPairTrees d k ×
        {p : ↥(complFinset AB.1.1 AB.2.1) × SimpleGraph ↥(complFinset AB.1.1 AB.2.1) //
          p.2.IsTree} ×
        ↥(complFinset AB.1.1 AB.2.1) × ↥(complFinset AB.1.1 AB.2.1)) =
        twinCountDegLT d k * ((n - 2 * k) ^ (n - 2 * k - 1) * (n - 2 * k) ^ 2) := by
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    rw [Finset.mem_powersetCard] at hA hB
    have hAB : Disjoint A B :=
      Finset.disjoint_left.mpr fun _ hzA hzB ↦ (Finset.mem_sdiff.mp (hB.1 hzB)).2 hzA
    have hC_card : (complFinset A B).card = n - 2 * k := by
      rw [complFinset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_union_of_disjoint hAB, hA.2, hB.2]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (complFinset A B).card)
    let _ : Nonempty ↥(complFinset A B) := ⟨⟨z, hz⟩⟩
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, ← twinCountDegLT_eq_natCard hk,
      SimpleGraph.natCard_rootedTree ↥(complFinset A B), Nat.card_eq_fintype_card,
      Fintype.card_coe, hC_card, ← sq]
  have hB_card (A : (Finset.univ : Finset (Fin n)).powersetCard k) :
      Fintype.card ((Finset.univ \ A.1).powersetCard k) = Nat.choose (n - k) k := by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp A.2).2]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul,
    hB_card, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Main Combinatorial Formula**: for `1 ≤ k`, the total number of ordered size-`k` twin
subtree pairs across all rooted trees on `Fin n`, denoted $S_n(k)$, equals
$\binom{n}{k}\binom{n-k}{k} N(k) (n - 2k)^{n - 2k - 1} (n - 2k)^2$. -/
theorem totalTwinPairs_eq {n k : ℕ} (hk : 1 ≤ k) :
    totalTwinPairs n k =
      Nat.choose n k * Nat.choose (n - k) k * twinCount k *
        (n - 2 * k) ^ (n - 2 * k - 1) * (n - 2 * k) ^ 2 := by
  by_cases hkn : 2 * k < n
  · rw [totalTwinPairs_def, totalTwinPairsDegLT_eq hk hkn,
      twinCountDegLT_eq_twinCount (by omega : k ≤ n)]
  · rw [totalTwinPairs_def, totalTwinPairsDegLT_eq_zero_of_le hk (not_lt.mp hkn),
      Nat.sub_eq_zero_of_le (not_lt.mp hkn)]; simp

end TotalTwinPairs

/-! ### 5. Expected Number of Twin Pairs -/

section Expectation

/-- Expected number of ordered size-`k` twin subtree pairs of maximum out-degree `< d` in a
uniformly random rooted Cayley tree on `Fin n`, defined as $S_{< d, n}(k) / n^{n - 1}$. -/
noncomputable def expectedTwinsDegLT (d n k : ℕ) : ℝ :=
  (totalTwinPairsDegLT d n k : ℝ) / (n : ℝ) ^ (n - 1)

/-- Definitional expansion of `expectedTwinsDegLT`. -/
theorem expectedTwinsDegLT_def (d n k : ℕ) :
    expectedTwinsDegLT d n k = (totalTwinPairsDegLT d n k : ℝ) / (n : ℝ) ^ (n - 1) := by rfl

/-- Expected number of ordered size-`k` twin subtree pairs in a uniformly random rooted Cayley
tree on `Fin n`, denoted $m_n(k) = S_n(k) / n^{n - 1}$. -/
noncomputable def expectedTwins (n k : ℕ) : ℝ := (totalTwinPairs n k : ℝ) / (n : ℝ) ^ (n - 1)

/-- Definitional expansion of `expectedTwins`. -/
theorem expectedTwins_def (n k : ℕ) :
    expectedTwins n k = (totalTwinPairs n k : ℝ) / (n : ℝ) ^ (n - 1) := by rfl

/-- Exact formula for `expectedTwinsDegLT d n k` when `1 ≤ k` and `2 * k < n`. -/
theorem expectedTwinsDegLT_eq_formula {d n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    expectedTwinsDegLT d n k =
      ((Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) * (twinCountDegLT d k : ℝ) *
        ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1)) / (n : ℝ) ^ (n - 1) := by
  rw [expectedTwinsDegLT_def, totalTwinPairsDegLT_eq hk hkn, mul_assoc _ ((n - 2 * k) ^ _),
    ← pow_add, show n - 2 * k - 1 + 2 = n - 2 * k + 1 by omega]; push_cast; ring

/-- Exact formula for `expectedTwins n k` when `1 ≤ k` and `2 * k < n`. -/
theorem expectedTwins_eq_formula {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    expectedTwins n k =
      ((Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) * (twinCount k : ℝ) *
        ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1)) / (n : ℝ) ^ (n - 1) := by
  rw [expectedTwins_def, totalTwinPairs_eq hk, mul_assoc _ ((n - 2 * k) ^ _), ← pow_add,
    show n - 2 * k - 1 + 2 = n - 2 * k + 1 by omega]; push_cast; ring

/-- Vanishing of `expectedTwinsDegLT d n k` for `1 ≤ k` and `n ≤ 2 * k`. -/
theorem expectedTwinsDegLT_eq_zero_of_le {d n k : ℕ} (hk : 1 ≤ k) (hle : n ≤ 2 * k) :
    expectedTwinsDegLT d n k = 0 := by
  rw [expectedTwinsDegLT_def, totalTwinPairsDegLT_eq_zero_of_le hk hle]; simp

/-- Vanishing of `expectedTwins n k` for `1 ≤ k` and `n ≤ 2 * k`. -/
theorem expectedTwins_eq_zero_of_le {n k : ℕ} (hk : 1 ≤ k) (hle : n ≤ 2 * k) :
    expectedTwins n k = 0 := by
  rw [expectedTwins_def, totalTwinPairs_eq hk, Nat.sub_eq_zero_of_le hle]; simp

/-- Monotonicity: `expectedTwinsDegLT d n k ≤ expectedTwins n k`. -/
theorem expectedTwinsDegLT_le_expectedTwins (d n k : ℕ) :
    expectedTwinsDegLT d n k ≤ expectedTwins n k := div_le_div_of_nonneg_right
  (Nat.cast_le.mpr (totalTwinPairsDegLT_le_totalTwinPairs d n k)) (by positivity)

/-- `expectedTwins n k` equals the average number of size-`k` twin pairs over all rooted trees on
`Fin n`. -/
theorem expectedTwins_eq_avg {n k : ℕ} (hn : 1 ≤ n)
    [Fintype {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree}] :
    expectedTwins n k =
      (∑ p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree},
        (Nat.card {uv : Fin n × Fin n // IsTwinPair p.2 p.1.1 uv.1 uv.2 ∧
          (SimpleGraph.subtreeVerts p.1.2 p.2 p.1.1 uv.1).ncard = k} : ℝ)) /
        (Nat.card {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [expectedTwins_def, totalTwinPairs_eq_sum n k, SimpleGraph.natCard_rootedTree (Fin n),
    Nat.card_eq_fintype_card, Fintype.card_fin]; push_cast; rfl

end Expectation

end Papers.arxiv_2312_01190
