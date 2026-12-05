module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut

/-!
# Complete Rooted $w$-ary Trees of Height $h$

This module formalizes the canonical complete rooted $w$-ary trees of height $h$ used in
Definition 3.2, Claim 3.3.1, and Claim 3.3.2 of `arXiv_20230223.tex`:

1. **Canonical word-tree realization (`completeAryTree w h`)**: on
   `CompleteAryTreeVertex w h := {l : List (Fin w) // l.length ≤ h}` rooted at the empty word
   `completeAryTreeRoot w h`, together with computable `Fintype`, `DecidableRel`, tree structure,
   exact root distances, child and rooted-leaf characterizations, rooted full $w$-ary tree
   property, and exact height `h` (for `0 < w`).
2. **Non-leaf degree lower bounds and root-deleted path-length upper bounds**: non-leaf degree
   bound `w ≤ (completeAryTree w h).degree v` and root-deleted path-length upper bound
   `p.length < 2 * h` (for `1 ≤ h`).
3. **Disjoint non-root non-leaf branch paths (`completeAryTreeBranchPath`)**: the family of `w`
   pairwise vertex-disjoint branch paths of `h - 1` vertices from children of the root to parents
   of leaves (for `0 < w` and `2 ≤ h`).

## Main declarations

* `Papers.arxiv_2302_12106.CompleteAryTreeVertex`,
  `Papers.arxiv_2302_12106.completeAryTreeRoot`,
  `Papers.arxiv_2302_12106.CompleteAryTreeVertex.depth`,
  `Papers.arxiv_2302_12106.completeAryTree`,
  `Papers.arxiv_2302_12106.isTree_completeAryTree`,
  `Papers.arxiv_2302_12106.dist_completeAryTreeRoot`,
  `Papers.arxiv_2302_12106.isChild_completeAryTree_iff`,
  `Papers.arxiv_2302_12106.isRootedFullKaryTree_completeAryTree`,
  `Papers.arxiv_2302_12106.isRootedKaryTree_completeAryTree`,
  `Papers.arxiv_2302_12106.isLeaf_completeAryTree_iff`,
  `Papers.arxiv_2302_12106.height_completeAryTree`
* `Papers.arxiv_2302_12106.le_ncard_neighborSet_completeAryTree_of_not_isLeaf`,
  `Papers.arxiv_2302_12106.le_degree_completeAryTree_of_not_isLeaf`,
  `Papers.arxiv_2302_12106.length_le_two_mul_sub_one_of_isPath_completeAryTree_notMem_root`,
  `Papers.arxiv_2302_12106.length_lt_two_mul_of_isPath_completeAryTree_notMem_root`
* `Papers.arxiv_2302_12106.completeAryTreeChild`,
  `Papers.arxiv_2302_12106.completeAryTreeLeafParent`,
  `Papers.arxiv_2302_12106.completeAryTreeBranchPath`,
  `Papers.arxiv_2302_12106.isPath_completeAryTreeBranchPath`,
  `Papers.arxiv_2302_12106.length_support_completeAryTreeBranchPath`,
  `Papers.arxiv_2302_12106.ne_root_and_not_isLeaf_of_mem_completeAryTreeBranchPath`,
  `Papers.arxiv_2302_12106.disjoint_support_completeAryTreeBranchPath`
* `Papers.arxiv_2302_12106.card_completeAryTreeVertex_two_two`

## Source correspondence

Corresponds to `arXiv_20230223.tex`:

* `\label{dfn:construction}` — `CompleteAryTreeVertex`, `completeAryTreeRoot`,
  `CompleteAryTreeVertex.depth`, `completeAryTree`, `isTree_completeAryTree`,
  `dist_completeAryTreeRoot`, `isChild_completeAryTree_iff`, `isRootedFullKaryTree_completeAryTree`,
  `isRootedKaryTree_completeAryTree`, `isLeaf_completeAryTree_iff`, `height_completeAryTree`,
  `card_completeAryTreeVertex_two_two`.
* `\label{claim:left}` — `le_ncard_neighborSet_completeAryTree_of_depth_lt`,
  `le_degree_completeAryTree_of_depth_lt`, `le_ncard_neighborSet_completeAryTree_of_not_isLeaf`,
  `le_degree_completeAryTree_of_not_isLeaf`.
* `\label{claim:children}` —
  `length_le_two_mul_sub_one_of_isPath_completeAryTree_notMem_root`,
  `length_lt_two_mul_of_isPath_completeAryTree_notMem_root`,
  `completeAryTreeChild`, `completeAryTreeLeafParent`, `completeAryTreeBranchPath`,
  `isPath_completeAryTreeBranchPath`, `length_support_completeAryTreeBranchPath`,
  `ne_root_and_not_isLeaf_of_mem_completeAryTreeBranchPath`,
  `disjoint_support_completeAryTreeBranchPath`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### 1. Carrier, Adjacency, and Rooted Tree API -/

section CompleteAryTree

/-- Vertex type of the complete rooted `w`-ary tree of height `h`, modeled canonically as words
over `Fin w` of length at most `h` (with letters prepended when moving from parent to child). -/
abbrev CompleteAryTreeVertex (w h : ℕ) : Type :=
  { l : List (Fin w) // l.length ≤ h }

/-- Definitional expansion of `CompleteAryTreeVertex`. -/
theorem completeAryTreeVertex_def (w h : ℕ) :
    CompleteAryTreeVertex w h = { l : List (Fin w) // l.length ≤ h } := rfl

/-- Computable enumeration of all vertices in `CompleteAryTreeVertex w h` by recursion on `h`. -/
def completeAryTreeVertexList (w : ℕ) : (h : ℕ) → List (CompleteAryTreeVertex w h)
  | 0 => [⟨[], Nat.zero_le 0⟩]
  | h + 1 =>
    ⟨[], Nat.zero_le (h + 1)⟩ ::
      (List.finRange w).flatMap fun a ↦
        (completeAryTreeVertexList w h).map fun u ↦ ⟨a :: u.1, Nat.succ_le_succ u.2⟩

/-- Every vertex of `CompleteAryTreeVertex w h` appears in `completeAryTreeVertexList w h`. -/
theorem mem_completeAryTreeVertexList {w h : ℕ} (v : CompleteAryTreeVertex w h) :
    v ∈ completeAryTreeVertexList w h := by
  induction h with
  | zero =>
    rcases v with ⟨l, hl⟩
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hl0
    exact List.mem_singleton_self _
  | succ h ih =>
    rcases v with ⟨_ | ⟨a, xs⟩, hl⟩
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩)
      exact List.mem_map.mpr
        ⟨⟨xs, Nat.le_of_succ_le_succ hl⟩, ih ⟨xs, Nat.le_of_succ_le_succ hl⟩, rfl⟩

/-- Computable `Fintype` instance on `CompleteAryTreeVertex w h`. -/
instance instFintypeCompleteAryTreeVertex (w h : ℕ) : Fintype (CompleteAryTreeVertex w h) where
  elems := (completeAryTreeVertexList w h).toFinset
  complete v := List.mem_toFinset.mpr (mem_completeAryTreeVertexList v)

/-- The root vertex `⟨[], _⟩` of `completeAryTree w h`. -/
def completeAryTreeRoot (w h : ℕ) : CompleteAryTreeVertex w h :=
  ⟨[], Nat.zero_le h⟩

/-- Definitional expansion of `completeAryTreeRoot`. -/
theorem completeAryTreeRoot_def (w h : ℕ) : completeAryTreeRoot w h = ⟨[], Nat.zero_le h⟩ := rfl

@[simp, grind =]
theorem val_completeAryTreeRoot (w h : ℕ) : (completeAryTreeRoot w h).1 = [] := rfl

/-- `CompleteAryTreeVertex w h` is inhabited by `completeAryTreeRoot w h`. -/
instance instInhabitedCompleteAryTreeVertex (w h : ℕ) : Inhabited (CompleteAryTreeVertex w h) :=
  ⟨completeAryTreeRoot w h⟩

/-- Depth (word length) of a vertex in `CompleteAryTreeVertex w h`. -/
def CompleteAryTreeVertex.depth {w h : ℕ} (v : CompleteAryTreeVertex w h) : ℕ := v.1.length

/-- Definitional expansion of `CompleteAryTreeVertex.depth`. -/
theorem CompleteAryTreeVertex.depth_def {w h : ℕ} (v : CompleteAryTreeVertex w h) :
    v.depth = v.1.length := rfl

@[simp, grind =]
theorem CompleteAryTreeVertex.depth_mk {w h : ℕ} (l : List (Fin w)) (hl : l.length ≤ h) :
    CompleteAryTreeVertex.depth (⟨l, hl⟩ : CompleteAryTreeVertex w h) = l.length := rfl

@[simp, grind =]
theorem depth_completeAryTreeRoot (w h : ℕ) : (completeAryTreeRoot w h).depth = 0 := rfl

/-- Every vertex of `CompleteAryTreeVertex w h` has depth at most `h`. -/
theorem CompleteAryTreeVertex.depth_le {w h : ℕ} (v : CompleteAryTreeVertex w h) : v.depth ≤ h :=
  v.2

@[simp, grind =]
theorem CompleteAryTreeVertex.depth_eq_zero_iff {w h : ℕ} {v : CompleteAryTreeVertex w h} :
    v.depth = 0 ↔ v = completeAryTreeRoot w h := by
  rw [depth_def, List.length_eq_zero_iff]
  exact ⟨fun hv ↦ Subtype.ext hv, fun hv ↦ congrArg Subtype.val hv⟩

/-- The *complete rooted `w`-ary tree of height `h`*: two words of length `≤ h` over `Fin w` are
adjacent iff one is obtained from the other by prepending a single symbol `a : Fin w`. -/
def completeAryTree (w h : ℕ) : SimpleGraph (CompleteAryTreeVertex w h) where
  Adj u v := (∃ a : Fin w, v.1 = a :: u.1) ∨ (∃ a : Fin w, u.1 = a :: v.1)
  symm := ⟨fun _ _ hadj ↦ hadj.symm⟩
  loopless := ⟨fun u hadj ↦ by
    rcases hadj with ⟨a, h1⟩ | ⟨a, h1⟩ <;>
      have hlen := congrArg List.length h1 <;> simp at hlen⟩

/-- Definitional expansion of adjacency in `completeAryTree`. -/
theorem completeAryTree_def (w h : ℕ) :
    (completeAryTree w h).Adj = fun u v ↦
      (∃ a : Fin w, v.1 = a :: u.1) ∨ (∃ a : Fin w, u.1 = a :: v.1) := rfl

@[simp, grind =]
theorem completeAryTree_adj {w h : ℕ} {u v : CompleteAryTreeVertex w h} :
    (completeAryTree w h).Adj u v ↔
      (∃ a : Fin w, v.1 = a :: u.1) ∨ (∃ a : Fin w, u.1 = a :: v.1) := Iff.rfl

/-- Decidable adjacency on `completeAryTree w h`. -/
instance instDecidableRelCompleteAryTreeAdj (w h : ℕ) :
    DecidableRel (completeAryTree w h).Adj :=
  fun _ _ ↦ decidable_of_iff' _ completeAryTree_adj

private lemma exists_isPath_completeAryTreeRoot {w h : ℕ} (v : CompleteAryTreeVertex w h) :
    ∃ p : (completeAryTree w h).Walk (completeAryTreeRoot w h) v,
      p.IsPath ∧ p.length = v.depth ∧ ∀ z ∈ p.support, z.depth ≤ v.depth := by
  rcases v with ⟨l, hl⟩
  induction l with
  | nil =>
    refine ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ ?_⟩
    change z ∈ [completeAryTreeRoot w h] at hz
    rw [List.mem_singleton] at hz
    subst hz
    exact le_rfl
  | cons a xs ih =>
    have hxs : xs.length ≤ h := Nat.le_of_succ_le hl
    obtain ⟨p, hp, hlen, hsupp⟩ := ih hxs
    let u : CompleteAryTreeVertex w h := ⟨xs, hxs⟩
    let v' : CompleteAryTreeVertex w h := ⟨a :: xs, hl⟩
    have hadj : (completeAryTree w h).Adj u v' := completeAryTree_adj.mpr (Or.inl ⟨a, rfl⟩)
    have hnotMem : v' ∉ p.support := fun hmem ↦ by
      have hle := hsupp v' hmem
      simp only [v', CompleteAryTreeVertex.depth_mk, List.length_cons] at hle
      omega
    refine ⟨p.concat hadj, hp.concat hnotMem hadj, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.length_concat, hlen]
      simp
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hsupp z hz).trans (Nat.le_succ _)
      · exact le_rfl

/-- For every `w h : ℕ`, `completeAryTree w h` is a tree. -/
theorem isTree_completeAryTree (w h : ℕ) : (completeAryTree w h).IsTree := by
  refine ⟨?_, ?_⟩
  · refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨completeAryTreeRoot w h⟩⟩
    obtain ⟨pu, -, -, -⟩ := exists_isPath_completeAryTreeRoot u
    obtain ⟨pv, -, -, -⟩ := exists_isPath_completeAryTreeRoot v
    exact ⟨pu.reverse.append pv⟩
  · intro x c hc
    let s : Finset (CompleteAryTreeVertex w h) := c.support.toFinset
    obtain ⟨m, hm_s, hm_max⟩ :=
      s.exists_max_image CompleteAryTreeVertex.depth ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_s
    let cr := c.rotate m hm
    have hcr : cr.IsCycle := hc.rotate hm
    have hadj1 : (completeAryTree w h).Adj m cr.snd := cr.adj_snd hcr.not_nil
    have hadj2 : (completeAryTree w h).Adj m cr.penultimate := (cr.adj_penultimate hcr.not_nil).symm
    obtain ⟨nrot, hrot⟩ := c.support_rotate m hm
    have mem_s_of_mem_cr {z : CompleteAryTreeVertex w h} (hz : z ∈ cr.support) : z ∈ s := by
      rw [← cr.cons_tail_support, List.mem_cons] at hz
      rcases hz with rfl | hztail
      · exact hm_s
      · rw [← List.mem_rotate (n := nrot), hrot] at hztail
        exact List.mem_toFinset.mpr (List.mem_of_mem_tail hztail)
    have eq_tail_of_adj {y : CompleteAryTreeVertex w h} (hadj : (completeAryTree w h).Adj m y)
        (hle : y.depth ≤ m.depth) : y.1 = m.1.tail := by
      rcases completeAryTree_adj.mp hadj with ⟨a, hy⟩ | ⟨a, hm_eq⟩
      · have hlen := congrArg List.length hy
        rw [CompleteAryTreeVertex.depth_def, CompleteAryTreeVertex.depth_def] at hle
        simp only [List.length_cons] at hlen
        omega
      · rw [hm_eq, List.tail_cons]
    have h1 := eq_tail_of_adj hadj1 (hm_max cr.snd (mem_s_of_mem_cr (cr.getVert_mem_support 1)))
    have h2 := eq_tail_of_adj hadj2
      (hm_max cr.penultimate (mem_s_of_mem_cr (cr.getVert_mem_support (cr.length - 1))))
    exact hcr.snd_ne_penultimate (Subtype.ext (h1.trans h2.symm))

/-- Graph distance from `completeAryTreeRoot w h` to `v` in `completeAryTree w h` equals
`v.depth`. -/
@[simp, grind =]
theorem dist_completeAryTreeRoot {w h : ℕ} (v : CompleteAryTreeVertex w h) :
    (completeAryTree w h).dist (completeAryTreeRoot w h) v = v.depth := by
  obtain ⟨p, hp, hlen, -⟩ := exists_isPath_completeAryTreeRoot v
  have hT := isTree_completeAryTree w h
  rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp, hlen]

@[simp, grind =]
theorem vertexLength_completeAryTreeRoot {w h : ℕ} (v : CompleteAryTreeVertex w h) :
    (completeAryTree w h).vertexLength (completeAryTreeRoot w h) v = v.depth := by
  rw [vertexLength_def, dist_completeAryTreeRoot]

/-- In `completeAryTree w h` rooted at `completeAryTreeRoot w h`, `v` is a child of `u` iff
`v.1 = a :: u.1` for some `a : Fin w`. -/
@[simp, grind =]
theorem isChild_completeAryTree_iff {w h : ℕ} {u v : CompleteAryTreeVertex w h} :
    (isTree_completeAryTree w h).IsChild (completeAryTreeRoot w h) u v ↔
      ∃ a : Fin w, v.1 = a :: u.1 := by
  rw [(isTree_completeAryTree w h).isChild_iff_adj_and_dist_eq, dist_completeAryTreeRoot,
    dist_completeAryTreeRoot, completeAryTree_adj]
  refine ⟨fun ⟨hadj, hdepth⟩ ↦ ?_, fun ⟨a, hv⟩ ↦ ⟨Or.inl ⟨a, hv⟩, ?_⟩⟩
  · rcases hadj with hchild | ⟨a, hu⟩
    · exact hchild
    · have hlen := congrArg List.length hu
      rw [CompleteAryTreeVertex.depth_def, CompleteAryTreeVertex.depth_def] at hdepth
      simp only [List.length_cons] at hlen
      omega
  · rw [CompleteAryTreeVertex.depth_def, CompleteAryTreeVertex.depth_def, hv, List.length_cons]

/-- Every vertex of depth strictly less than `h` in `completeAryTree w h` has exactly `w` children
relative to `completeAryTreeRoot w h`. -/
theorem ncard_children_completeAryTree_of_depth_lt {w h : ℕ} {u : CompleteAryTreeVertex w h}
    (hu : u.depth < h) :
    ((isTree_completeAryTree w h).children (completeAryTreeRoot w h) u).ncard = w := by
  let f : Fin w → CompleteAryTreeVertex w h := fun a ↦
    ⟨a :: u.1, by rw [List.length_cons, ← CompleteAryTreeVertex.depth_def]; omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    List.cons.inj (congrArg Subtype.val hab) |>.1
  have hset : (isTree_completeAryTree w h).children (completeAryTreeRoot w h) u = Set.range f := by
    ext v
    rw [IsTree.mem_children_iff, isChild_completeAryTree_iff, Set.mem_range]
    exact ⟨fun ⟨a, hv⟩ ↦ ⟨a, Subtype.ext hv.symm⟩,
      fun ⟨a, hv⟩ ↦ ⟨a, congrArg Subtype.val hv.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every vertex of depth `h` in `completeAryTree w h` has no children relative to
`completeAryTreeRoot w h`. -/
theorem children_completeAryTree_eq_empty_of_depth_eq {w h : ℕ} {u : CompleteAryTreeVertex w h}
    (hu : u.depth = h) :
    (isTree_completeAryTree w h).children (completeAryTreeRoot w h) u = ∅ := by
  ext v
  simp only [IsTree.mem_children_iff, isChild_completeAryTree_iff, Set.mem_empty_iff_false,
    iff_false, not_exists]
  intro a hv
  have hlen := congrArg List.length hv
  have hv_le := v.depth_le
  rw [CompleteAryTreeVertex.depth_def] at hu hv_le
  simp only [List.length_cons] at hlen
  omega

/-- `completeAryTree w h` rooted at `completeAryTreeRoot w h` is a rooted full `w`-ary tree. -/
theorem isRootedFullKaryTree_completeAryTree (w h : ℕ) :
    (completeAryTree w h).IsRootedFullKaryTree (completeAryTreeRoot w h) w := by
  rw [isRootedFullKaryTree_iff]
  refine ⟨isTree_completeAryTree w h, fun u ↦ ?_⟩
  rcases eq_or_lt_of_le u.depth_le with heq | hlt
  · exact Or.inl (children_completeAryTree_eq_empty_of_depth_eq heq)
  · exact Or.inr ⟨Set.toFinite _, ncard_children_completeAryTree_of_depth_lt hlt⟩

/-- `completeAryTree w h` rooted at `completeAryTreeRoot w h` is a rooted `w`-ary tree. -/
theorem isRootedKaryTree_completeAryTree (w h : ℕ) :
    (completeAryTree w h).IsRootedKaryTree (completeAryTreeRoot w h) w :=
  (isRootedFullKaryTree_completeAryTree w h).isRootedKaryTree

/-- For `0 < w`, a vertex `u` of `completeAryTree w h` is a rooted leaf relative to
`completeAryTreeRoot w h` iff `u.depth = h`. -/
theorem isLeaf_completeAryTree_iff {w h : ℕ} (hw : 0 < w) (u : CompleteAryTreeVertex w h) :
    (isTree_completeAryTree w h).IsLeaf (completeAryTreeRoot w h) u ↔ u.depth = h := by
  rw [(isTree_completeAryTree w h).isLeaf_def]
  refine ⟨fun hempty ↦ ?_, children_completeAryTree_eq_empty_of_depth_eq⟩
  rcases eq_or_lt_of_le u.depth_le with heq | hlt
  · exact heq
  · have hcard := ncard_children_completeAryTree_of_depth_lt hlt
    rw [hempty, Set.ncard_empty] at hcard
    omega

/-- For `0 < w`, the rooted height of `completeAryTree w h` at `completeAryTreeRoot w h` equals
`h`. -/
theorem height_completeAryTree {w : ℕ} (hw : 0 < w) (h : ℕ) :
    (isTree_completeAryTree w h).height (completeAryTreeRoot w h) = h := by
  have hT := isTree_completeAryTree w h
  refine le_antisymm ?_ ?_
  · rw [hT.height_le_iff]
    intro v
    rw [vertexLength_completeAryTreeRoot]
    exact v.depth_le
  · let v₀ : CompleteAryTreeVertex w h := ⟨List.replicate h ⟨0, hw⟩, by simp⟩
    calc
      h = (completeAryTree w h).vertexLength (completeAryTreeRoot w h) v₀ := by
        rw [vertexLength_completeAryTreeRoot]
        simp [v₀]
      _ ≤ hT.height (completeAryTreeRoot w h) :=
        hT.vertexLength_le_height (completeAryTreeRoot w h) v₀

/-! ### 2. Non-Leaf Degree Lower Bounds and Root-Deleted Path-Length Upper Bounds -/

/-- Every vertex `v` of depth strictly less than `h` in `completeAryTree w h` has at least `w`
neighbors (`w ≤ ((completeAryTree w h).neighborSet v).ncard`). -/
theorem le_ncard_neighborSet_completeAryTree_of_depth_lt {w h : ℕ}
    {v : CompleteAryTreeVertex w h} (hv : v.depth < h) :
    w ≤ ((completeAryTree w h).neighborSet v).ncard :=
  calc
    w = ((isTree_completeAryTree w h).children (completeAryTreeRoot w h) v).ncard :=
      (ncard_children_completeAryTree_of_depth_lt hv).symm
    _ ≤ ((completeAryTree w h).neighborSet v).ncard :=
      Set.ncard_le_ncard
        ((isTree_completeAryTree w h).children_subset_neighborSet (completeAryTreeRoot w h) v)
        (Set.toFinite _)

/-- Every vertex `v` of depth strictly less than `h` in `completeAryTree w h` has degree at least
`w`. -/
theorem le_degree_completeAryTree_of_depth_lt {w h : ℕ} {v : CompleteAryTreeVertex w h}
    (hv : v.depth < h) : w ≤ (completeAryTree w h).degree v := by
  rw [← ncard_neighborSet]
  exact le_ncard_neighborSet_completeAryTree_of_depth_lt hv

/-- Every non-leaf vertex `v` of `completeAryTree w h` (relative to `completeAryTreeRoot w h`) has
at least `w` neighbors. -/
theorem le_ncard_neighborSet_completeAryTree_of_not_isLeaf {w h : ℕ}
    {v : CompleteAryTreeVertex w h}
    (hv : ¬ (isTree_completeAryTree w h).IsLeaf (completeAryTreeRoot w h) v) :
    w ≤ ((completeAryTree w h).neighborSet v).ncard := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Nat.zero_le _
  · rw [isLeaf_completeAryTree_iff hw v] at hv
    exact le_ncard_neighborSet_completeAryTree_of_depth_lt (lt_of_le_of_ne v.depth_le hv)

/-- Every non-leaf vertex `v` of `completeAryTree w h` (relative to `completeAryTreeRoot w h`) has
degree at least `w`. -/
theorem le_degree_completeAryTree_of_not_isLeaf {w h : ℕ} {v : CompleteAryTreeVertex w h}
    (hv : ¬ (isTree_completeAryTree w h).IsLeaf (completeAryTreeRoot w h) v) :
    w ≤ (completeAryTree w h).degree v := by
  rw [← ncard_neighborSet]
  exact le_ncard_neighborSet_completeAryTree_of_not_isLeaf hv

private lemma mem_sector_of_adj_ne_root_tree {w h : ℕ}
    {u₁ a b : CompleteAryTreeVertex w h}
    (hu₁ : (isTree_completeAryTree w h).IsChild (completeAryTreeRoot w h)
      (completeAryTreeRoot w h) u₁)
    (ha : a ∈ (isTree_completeAryTree w h).sector (completeAryTreeRoot w h) u₁)
    (hb : b ≠ completeAryTreeRoot w h) (hadj : (completeAryTree w h).Adj a b) :
    b ∈ (isTree_completeAryTree w h).sector (completeAryTreeRoot w h) u₁ := by
  let hT := isTree_completeAryTree w h
  let r := completeAryTreeRoot w h
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
  · exact hT.isAncestor_trans ha hab.isAncestor
  · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hba.ne_root).mp ha with rfl | hpar
    · exact (hb (hba.unique_parent hu₁)).elim
    · rwa [hT.isAncestor_treeParent_of_isChild hba] at hpar

private lemma mem_sector_of_walk_notMem_root_tree {w h : ℕ}
    {u₁ x y : CompleteAryTreeVertex w h}
    (hu₁ : (isTree_completeAryTree w h).IsChild (completeAryTreeRoot w h)
      (completeAryTreeRoot w h) u₁)
    (p : (completeAryTree w h).Walk x y) (hr : completeAryTreeRoot w h ∉ p.support)
    (hx : x ∈ (isTree_completeAryTree w h).sector (completeAryTreeRoot w h) u₁) :
    y ∈ (isTree_completeAryTree w h).sector (completeAryTreeRoot w h) u₁ := by
  induction p with
  | nil => exact hx
  | @cons a b c hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hr
    have hb_ne : b ≠ completeAryTreeRoot w h := fun hbr ↦ hr.2 (hbr ▸ rest.start_mem_support)
    exact ih hr.2 (mem_sector_of_adj_ne_root_tree hu₁ hx hb_ne hadj)

/-- Any path `p` in `completeAryTree w h` avoiding `completeAryTreeRoot w h` has length at most
`2 * (h - 1)`. -/
theorem length_le_two_mul_sub_one_of_isPath_completeAryTree_notMem_root {w h : ℕ}
    {x y : CompleteAryTreeVertex w h} {p : (completeAryTree w h).Walk x y} (hp : p.IsPath)
    (hroot : completeAryTreeRoot w h ∉ p.support) : p.length ≤ 2 * (h - 1) := by
  let hT := isTree_completeAryTree w h
  let r := completeAryTreeRoot w h
  obtain ⟨u₁, ⟨hu₁, hx_sec⟩, -⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := x)).mp
      ⟨hT.isAncestor_root r x, fun hxr ↦ hroot (hxr ▸ p.start_mem_support)⟩
  have hy_sec : y ∈ hT.sector r u₁ := mem_sector_of_walk_notMem_root_tree hu₁ p hroot hx_sec
  have hru₁ : (completeAryTree w h).dist r u₁ = 1 := by
    have hc := hu₁.vertexLength_eq
    rwa [vertexLength_def, vertexLength_self] at hc
  have hdx : 1 + (completeAryTree w h).dist u₁ x ≤ h := by
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hx_sec
    rw [hru₁, dist_completeAryTreeRoot] at hadd
    have := x.depth_le
    omega
  have hdy : 1 + (completeAryTree w h).dist u₁ y ≤ h := by
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hy_sec
    rw [hru₁, dist_completeAryTreeRoot] at hadd
    have := y.depth_le
    omega
  have htri : (completeAryTree w h).dist x y ≤
      (completeAryTree w h).dist u₁ x + (completeAryTree w h).dist u₁ y := by
    rw [(completeAryTree w h).dist_comm (u := u₁) (v := x)]
    exact hT.connected.dist_triangle
  have hplen : p.length = (completeAryTree w h).dist x y := by
    rw [hT.uniquePath_eq_of_isPath hp, hT.uniquePath_length_eq_dist]
  omega

/-- For `1 ≤ h`, any path `p` in `completeAryTree w h` avoiding `completeAryTreeRoot w h` has
length strictly less than `2 * h`. -/
theorem length_lt_two_mul_of_isPath_completeAryTree_notMem_root {w h : ℕ} (hh : 1 ≤ h)
    {x y : CompleteAryTreeVertex w h} {p : (completeAryTree w h).Walk x y} (hp : p.IsPath)
    (hroot : completeAryTreeRoot w h ∉ p.support) : p.length < 2 * h := by
  have hle := length_le_two_mul_sub_one_of_isPath_completeAryTree_notMem_root hp hroot
  omega

/-! ### 3. The $w$ Vertex-Disjoint Non-Root Non-Leaf Branch Paths -/

/-- The `i`-th first-level child `⟨[i], _⟩` of `completeAryTreeRoot w h` in `completeAryTree w h`
when `1 ≤ h`. -/
def completeAryTreeChild {w h : ℕ} (hh : 1 ≤ h) (i : Fin w) : CompleteAryTreeVertex w h :=
  ⟨[i], by simpa using hh⟩

/-- Definitional expansion of `completeAryTreeChild`. -/
theorem completeAryTreeChild_def {w h : ℕ} (hh : 1 ≤ h) (i : Fin w) :
    completeAryTreeChild hh i = ⟨[i], by simpa using hh⟩ := rfl

@[simp, grind =]
theorem val_completeAryTreeChild {w h : ℕ} (hh : 1 ≤ h) (i : Fin w) :
    (completeAryTreeChild hh i).1 = [i] := rfl

@[simp, grind =]
theorem depth_completeAryTreeChild {w h : ℕ} (hh : 1 ≤ h) (i : Fin w) :
    (completeAryTreeChild hh i).depth = 1 := rfl

/-- `completeAryTreeChild hh i` is a child of `completeAryTreeRoot w h` in
`completeAryTree w h`. -/
theorem isChild_completeAryTreeChild {w h : ℕ} (hh : 1 ≤ h) (i : Fin w) :
    (isTree_completeAryTree w h).IsChild (completeAryTreeRoot w h) (completeAryTreeRoot w h)
      (completeAryTreeChild hh i) :=
  isChild_completeAryTree_iff.mpr ⟨i, rfl⟩

/-- Distinct indices `i₁ ≠ i₂` yield distinct children `completeAryTreeChild hh i₁ ≠
completeAryTreeChild hh i₂`. -/
theorem completeAryTreeChild_injective {w h : ℕ} (hh : 1 ≤ h) :
    Function.Injective (completeAryTreeChild (w := w) hh) := fun _ _ heq ↦
  List.cons.inj (congrArg Subtype.val heq) |>.1

/-- A depth-`(h - 1)` descendant `⟨List.replicate (h - 2) ⟨0, hw⟩ ++ [i], _⟩` of the `i`-th root
child in `completeAryTree w h` (for `0 < w` and `2 ≤ h`), which is the parent of a leaf. -/
def completeAryTreeLeafParent {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    CompleteAryTreeVertex w h :=
  ⟨List.replicate (h - 2) ⟨0, hw⟩ ++ [i], by simp; omega⟩

/-- Definitional expansion of `completeAryTreeLeafParent`. -/
theorem completeAryTreeLeafParent_def {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    completeAryTreeLeafParent hw hh i =
      ⟨List.replicate (h - 2) ⟨0, hw⟩ ++ [i], by simp; omega⟩ := rfl

@[simp, grind =]
theorem val_completeAryTreeLeafParent {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTreeLeafParent hw hh i).1 = List.replicate (h - 2) ⟨0, hw⟩ ++ [i] := rfl

@[simp, grind =]
theorem depth_completeAryTreeLeafParent {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTreeLeafParent hw hh i).depth = h - 1 := by
  rw [CompleteAryTreeVertex.depth_def, val_completeAryTreeLeafParent, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

/-- `completeAryTreeLeafParent hw hh i` has a child in `completeAryTree w h` that is a rooted leaf
relative to `completeAryTreeRoot w h`. -/
theorem exists_isLeaf_isChild_completeAryTreeLeafParent {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h)
    (i : Fin w) :
    ∃ z : CompleteAryTreeVertex w h,
      (isTree_completeAryTree w h).IsChild (completeAryTreeRoot w h)
        (completeAryTreeLeafParent hw hh i) z ∧
      (isTree_completeAryTree w h).IsLeaf (completeAryTreeRoot w h) z := by
  let z : CompleteAryTreeVertex w h :=
    ⟨⟨0, hw⟩ :: (completeAryTreeLeafParent hw hh i).1, by simp; omega⟩
  refine ⟨z, isChild_completeAryTree_iff.mpr ⟨⟨0, hw⟩, rfl⟩,
    (isLeaf_completeAryTree_iff hw z).mpr ?_⟩
  change (⟨0, hw⟩ :: (completeAryTreeLeafParent hw hh i).1).length = h
  rw [List.length_cons, val_completeAryTreeLeafParent, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

/-- Intermediate vertex `⟨List.replicate d ⟨0, hw⟩ ++ [i], _⟩` at step `d ≤ h - 2` along the `i`-th
branch path of `completeAryTree w h`. -/
def completeAryTreeBranchVert {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) (d : ℕ)
    (hd : d ≤ h - 2) : CompleteAryTreeVertex w h :=
  ⟨List.replicate d ⟨0, hw⟩ ++ [i], by simp; omega⟩

/-- Prefix walk of length `k ≤ h - 2` along the `i`-th branch path of `completeAryTree w h`. -/
def completeAryTreeBranchWalk {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (k : ℕ) → (hk : k ≤ h - 2) →
      (completeAryTree w h).Walk (completeAryTreeBranchVert hw hh i 0 (Nat.zero_le _))
        (completeAryTreeBranchVert hw hh i k hk)
  | 0, _ => .nil
  | k + 1, hk =>
    have hadj : (completeAryTree w h).Adj
        (completeAryTreeBranchVert hw hh i k (Nat.le_of_succ_le hk))
        (completeAryTreeBranchVert hw hh i (k + 1) hk) :=
      completeAryTree_adj.mpr (Or.inl ⟨⟨0, hw⟩, rfl⟩)
    (completeAryTreeBranchWalk hw hh i k (Nat.le_of_succ_le hk)).concat hadj

private lemma exists_eq_branchVert_of_mem_branchWalk {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h)
    (i : Fin w) (k : ℕ) (hk : k ≤ h - 2) {v : CompleteAryTreeVertex w h}
    (hv : v ∈ (completeAryTreeBranchWalk hw hh i k hk).support) :
    ∃ (d : ℕ) (hd : d ≤ k), v = completeAryTreeBranchVert hw hh i d (hd.trans hk) := by
  induction k with
  | zero =>
    rw [completeAryTreeBranchWalk, Walk.support_nil, List.mem_singleton] at hv
    exact ⟨0, le_rfl, hv⟩
  | succ k ih =>
    rw [completeAryTreeBranchWalk, Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hprev | rfl
    · obtain ⟨d, hd, rfl⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨d, Nat.le_succ_of_le hd, rfl⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

private lemma isPath_branchWalk {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) (k : ℕ)
    (hk : k ≤ h - 2) : (completeAryTreeBranchWalk hw hh i k hk).IsPath := by
  induction k with
  | zero => exact Walk.IsPath.nil
  | succ k ih =>
    refine (ih (Nat.le_of_succ_le hk)).concat ?_ _
    intro hmem
    obtain ⟨d, hd, heq⟩ := exists_eq_branchVert_of_mem_branchWalk hw hh i k
      (Nat.le_of_succ_le hk) hmem
    have hlen := congrArg (fun x ↦ x.1.length) heq
    simp only [completeAryTreeBranchVert, List.length_append, List.length_replicate,
      List.length_singleton] at hlen
    omega

private lemma length_branchWalk {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) (k : ℕ)
    (hk : k ≤ h - 2) : (completeAryTreeBranchWalk hw hh i k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [completeAryTreeBranchWalk, Walk.length_concat, ih (Nat.le_of_succ_le hk)]

/-- The `i`-th vertical branch path in `completeAryTree w h` (for `0 < w` and `2 ≤ h`) from the
first-level child `completeAryTreeChild (Nat.one_le_of_lt hh) i` down to the leaf-parent
`completeAryTreeLeafParent hw hh i`. -/
def completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTree w h).Walk (completeAryTreeChild (Nat.one_le_of_lt hh) i)
      (completeAryTreeLeafParent hw hh i) :=
  completeAryTreeBranchWalk hw hh i (h - 2) le_rfl

/-- Definitional expansion of `completeAryTreeBranchPath`. -/
theorem completeAryTreeBranchPath_def {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    completeAryTreeBranchPath hw hh i = completeAryTreeBranchWalk hw hh i (h - 2) le_rfl := rfl

/-- Every branch walk `completeAryTreeBranchPath hw hh i` is a simple path. -/
theorem isPath_completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTreeBranchPath hw hh i).IsPath :=
  isPath_branchWalk hw hh i (h - 2) le_rfl

/-- The edge length of `completeAryTreeBranchPath hw hh i` equals `h - 2`. -/
@[simp, grind =]
theorem length_completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTreeBranchPath hw hh i).length = h - 2 :=
  length_branchWalk hw hh i (h - 2) le_rfl

/-- The number of vertices on `completeAryTreeBranchPath hw hh i` equals `h - 1`. -/
@[grind =]
theorem length_support_completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (i : Fin w) :
    (completeAryTreeBranchPath hw hh i).support.length = h - 1 := by
  rw [Walk.length_support, length_completeAryTreeBranchPath]
  omega

/-- Every vertex along `completeAryTreeBranchPath hw hh i` is neither `completeAryTreeRoot w h` nor
a rooted leaf of `completeAryTree w h`. -/
theorem ne_root_and_not_isLeaf_of_mem_completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w)
    (hh : 2 ≤ h) (i : Fin w) {v : CompleteAryTreeVertex w h}
    (hv : v ∈ (completeAryTreeBranchPath hw hh i).support) :
    v ≠ completeAryTreeRoot w h ∧
      ¬ (isTree_completeAryTree w h).IsLeaf (completeAryTreeRoot w h) v := by
  obtain ⟨d, hd, rfl⟩ := exists_eq_branchVert_of_mem_branchWalk hw hh i (h - 2) le_rfl hv
  have hdepth : (completeAryTreeBranchVert hw hh i d (hd.trans le_rfl)).depth = d + 1 := by
    rw [CompleteAryTreeVertex.depth_def]
    simp [completeAryTreeBranchVert]
  refine ⟨fun hroot ↦ ?_, ?_⟩
  · rw [hroot, depth_completeAryTreeRoot] at hdepth
    omega
  · rw [isLeaf_completeAryTree_iff hw, hdepth]
    omega

/-- For distinct `i₁ ≠ i₂`, the vertex sets of `completeAryTreeBranchPath hw hh i₁` and
`completeAryTreeBranchPath hw hh i₂` are disjoint. -/
theorem disjoint_support_completeAryTreeBranchPath {w h : ℕ} (hw : 0 < w) (hh : 2 ≤ h)
    {i₁ i₂ : Fin w} (hne : i₁ ≠ i₂) :
    Disjoint {v | v ∈ (completeAryTreeBranchPath hw hh i₁).support}
      {v | v ∈ (completeAryTreeBranchPath hw hh i₂).support} := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨d₁, hd₁, heq₁⟩ := exists_eq_branchVert_of_mem_branchWalk hw hh i₁ (h - 2) le_rfl hv₁
  obtain ⟨d₂, hd₂, heq₂⟩ := exists_eq_branchVert_of_mem_branchWalk hw hh i₂ (h - 2) le_rfl hv₂
  have hlast₁ : v.1.reverse.head? = some i₁ := by simp [heq₁, completeAryTreeBranchVert]
  have hlast₂ : v.1.reverse.head? = some i₂ := by simp [heq₂, completeAryTreeBranchVert]
  exact hne (Option.some.inj (hlast₁.symm.trans hlast₂))

/-- The complete binary tree of height `2` has `1 + 2 + 4 = 7` vertices. -/
theorem card_completeAryTreeVertex_two_two : Fintype.card (CompleteAryTreeVertex 2 2) = 7 := by
  decide

end CompleteAryTree

end Papers.arxiv_2302_12106

end
