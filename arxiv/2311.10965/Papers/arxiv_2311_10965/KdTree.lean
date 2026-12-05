module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Abdul Hamid, "(Nearest) Neighbors
   You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq",
   arXiv:2311.10965, https://arxiv.org/abs/2311.10965. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2311_10965.Quickselect
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.SplitIfs

/-!
# k-d Trees, Bounding Boxes, and Manhattan Distance (`arXiv:2311.10965`, Sections 3.2–3.3 & 4.2)

This module formalizes $k$-d tree construction, axis-aligned bounding boxes, closest enclosed point
computation, and Manhattan distance from Nadeem Abdul Hamid,
*(Nearest) Neighbors You Can Rely On: Formally Verified k-d Tree Construction and Search in Coq*
(`arXiv:2311.10965`, Figures `fig:buildkdtree`, Sections 3.2–3.3, Section 4.2, and Appendix A).

## Main definitions

- `Datapt`: $k$-dimensional point represented as `List ℕ`.
- `KdTree`, `InKdTree`, `ContentsKdTree`: binary space-partitioning trees and their membership and
  contents relations.
- `nextDepth`, `ithLeb`, `buildKdTreeAux`, `buildKdTree`: median-partitioning $k$-d tree builder.
- `BBox`, `bbSplit`, `bbContains`, `kdtreeBounded`: axis-aligned bounding boxes with $\pm\infty$
  endpoints represented by `none` and recursive tree-boundedness checking.
- `cep`, `closestEdgePoint`, `sumDist`: coordinate-wise median clamping and Manhattan distance.

## Main results

- `in_kdtree_bounded_bb_contains` (Appendix A): every point in a bounded $k$-d tree lies in the
  root bounding box.
- `build_kdtree_bounded` (`prop:build_kdtree_bounded`): `buildKdTree k data` is bounded by the
  unconstrained $k$-dimensional box `⟨replicate k none, replicate k none⟩` (strictly generalizing
  the paper's `0 < k` hypothesis to all `k : ℕ`).
- `cep_min_dist` (`prop:cep_min_dist`): `cep` minimizes Manhattan distance among all points in a
  bounding box.
- `build_kdtree_contents_perm_gen` (`prop:build_kdtree_contents_perm_gen`) and
  `build_kdtree_contents_perm`: the contents of `buildKdTree` form a permutation of the input list
  (strictly generalizing the paper's `0 < k` and `depth_mod < k` hypotheses).
-/

public section

namespace Papers.arxiv_2311_10965

/-- A $k$-dimensional data point represented as a list of natural-number coordinates
(`datapt`, Section 3.2). -/
abbrev Datapt : Type := List ℕ

/-- A binary space-partitioning $k$-d tree storing a splitting axis index and a data point at each
internal node (`kdtree`, Section 3.2). -/
inductive KdTree where
  /-- Empty tree (`mt_tree`). -/
  | mtTree : KdTree
  /-- Internal node with splitting axis `ax`, data point `pt`, and left/right subtrees (`node`). -/
  | node : ℕ → Datapt → KdTree → KdTree → KdTree
  deriving DecidableEq

/-- Inductive membership predicate for data points stored in a `KdTree` (`In_kdtree`,
Appendix A). -/
inductive InKdTree (v : Datapt) : KdTree → Prop where
  /-- `v` is stored at the root of `node ax v lft rgt`. -/
  | here (ax : ℕ) (lft rgt : KdTree) : InKdTree v (.node ax v lft rgt)
  /-- `v` occurs in the left subtree. -/
  | left (ax : ℕ) (pt : Datapt) (lft rgt : KdTree) :
      InKdTree v lft → InKdTree v (.node ax pt lft rgt)
  /-- `v` occurs in the right subtree. -/
  | right (ax : ℕ) (pt : Datapt) (lft rgt : KdTree) :
      InKdTree v rgt → InKdTree v (.node ax pt lft rgt)

/-- Inductive relation associating a `KdTree` with the list of all data points stored in its nodes
(`Contents_kdtree`, Section 4.1 & Appendix A). -/
inductive ContentsKdTree : KdTree → List Datapt → Prop where
  /-- The empty tree has empty contents. -/
  | mt : ContentsKdTree .mtTree []
  /-- A node's contents consist of its point followed by the contents of its left and right
  subtrees. -/
  | node (ax : ℕ) (pt : Datapt) (lft rgt : KdTree) (ll lr : List Datapt) :
      ContentsKdTree lft ll → ContentsKdTree rgt lr →
      ContentsKdTree (.node ax pt lft rgt) (pt :: (ll ++ lr))

/-- Every `KdTree` has a contents list. -/
theorem contentsKdTree_exists (t : KdTree) : ∃ data, ContentsKdTree t data := by
  induction t with
  | mtTree => exact ⟨[], .mt⟩
  | node ax pt lft rgt ihl ihr =>
    rcases ihl with ⟨ll, hll⟩
    rcases ihr with ⟨lr, hlr⟩
    exact ⟨pt :: (ll ++ lr), .node ax pt lft rgt ll lr hll hlr⟩

/-- Membership in `ContentsKdTree t data` is equivalent to `InKdTree v t`. -/
theorem contentsKdTree_mem_iff_inKdTree {t : KdTree} {data : List Datapt}
    (hc : ContentsKdTree t data) (v : Datapt) : v ∈ data ↔ InKdTree v t := by
  induction hc with
  | mt =>
    constructor
    · intro h; simp at h
    · intro h; cases h
  | node ax pt lft rgt ll lr _ _ ihl ihr =>
    constructor
    · intro h
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with rfl | hl | hr
      · exact .here ax lft rgt
      · exact .left ax pt lft rgt (ihl.mp hl)
      · exact .right ax pt lft rgt (ihr.mp hr)
    · intro h
      cases h with
      | here => simp
      | left _ _ _ _ hl =>
        simp only [List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (ihl.mpr hl))
      | right _ _ _ _ hr =>
        simp only [List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (ihr.mpr hr))

/-- Next splitting axis cycling modulo `k` (`next_depth`, Section 3.2). -/
@[expose] def nextDepth (k depthMod : ℕ) : ℕ := (depthMod + 1) % k

/-- Coordinate comparison on axis `i`, defaulting missing coordinates to `0`
(`ith_leb`, Section 3.2). -/
@[expose] def ithLeb (i : ℕ) (p1 p2 : Datapt) : Bool :=
  Nat.ble (p1.getD i 0) (p2.getD i 0)

/-- Characterization of `ithLeb i p1 p2 = true` in terms of `≤` on `ℕ`. -/
theorem ithLeb_eq_true_iff (i : ℕ) (p1 p2 : Datapt) :
    ithLeb i p1 p2 = true ↔ p1.getD i 0 ≤ p2.getD i 0 := by
  simp [ithLeb, Nat.ble_eq]

/-- `ithLeb i` is transitive and total (`leProps`). -/
theorem ithLeb_leProps (i : ℕ) : leProps (ithLeb i) := by
  constructor
  · intro a b c hab hbc
    rw [ithLeb_eq_true_iff] at hab hbc ⊢
    exact Nat.le_trans hab hbc
  · intro a b
    rw [ithLeb_eq_true_iff, ithLeb_eq_true_iff]
    exact Nat.le_total _ _

/-- Fuel-indexed $k$-d tree builder (`build_kdtree_`, Figure `fig:buildkdtree`). -/
@[expose] def buildKdTreeAux (fuel k : ℕ) (data : List Datapt) (depthMod : ℕ) : KdTree :=
  match fuel with
  | 0 => .mtTree
  | fuel' + 1 =>
    match data with
    | [] => .mtTree
    | _ =>
      match medianPartition data (ithLeb depthMod) with
      | none => .mtTree
      | some (sm, pvt, lg) =>
        .node depthMod pvt
          (buildKdTreeAux fuel' k sm (nextDepth k depthMod))
          (buildKdTreeAux fuel' k lg (nextDepth k depthMod))

/-- Build a balanced $k$-d tree from `data` in dimension `k` (`build_kdtree`,
Figure `fig:buildkdtree`). -/
@[expose] def buildKdTree (k : ℕ) (data : List Datapt) : KdTree :=
  buildKdTreeAux data.length k data 0

/-- An axis-aligned bounding box specified by lower (`min`) and upper (`max`) coordinate bounds,
where `none` denotes $-\infty$ (in `min`) or $+\infty$ (in `max`) (`bbox`, Section 3.3). -/
@[ext]
structure BBox where
  /-- Lower coordinate bounds (`none` represents $-\infty$). -/
  min : List (Option ℕ)
  /-- Upper coordinate bounds (`none` represents $+\infty$). -/
  max : List (Option ℕ)
  deriving DecidableEq

/-- Split a bounding box along dimension `d` at value `v` into left (upper-bounded by `v`) and
right (lower-bounded by `v`) child boxes (`bb_split`, Section 3.3 & Appendix A). -/
@[expose] def bbSplit (bb : BBox) (d v : ℕ) : BBox × BBox :=
  (⟨bb.min, bb.max.set d (some v)⟩, ⟨bb.min.set d (some v), bb.max⟩)

/-- Lower-bound test for a single coordinate: `none` represents $-\infty$. -/
@[expose] def optMinLe (lo : Option ℕ) (x : ℕ) : Bool :=
  match lo with
  | none => true
  | some m => Nat.ble m x

/-- Upper-bound test for a single coordinate: `none` represents $+\infty$. -/
@[expose] def optMaxGe (hi : Option ℕ) (x : ℕ) : Bool :=
  match hi with
  | none => true
  | some M => Nat.ble x M

/-- Coordinate-wise containment check for lower bounds `mins`, upper bounds `maxs`, and point `pt`.
Requires all three lists to have equal length. -/
@[expose] def bbContainsAux : List (Option ℕ) → List (Option ℕ) → List ℕ → Bool
  | [], [], [] => true
  | lo :: los, hi :: his, x :: xs =>
      optMinLe lo x && optMaxGe hi x && bbContainsAux los his xs
  | _, _, _ => false

/-- Check whether `pt` is contained in bounding box `bb` (`bb_contains`, Section 3.3). -/
@[expose] def bbContains (bb : BBox) (pt : Datapt) : Bool :=
  bbContainsAux bb.min bb.max pt

private theorem bbContainsAux_replicate_none (k : ℕ) (pt : Datapt) (hlen : pt.length = k) :
    bbContainsAux (List.replicate k none) (List.replicate k none) pt = true := by
  induction k generalizing pt with
  | zero =>
    cases pt with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases pt with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons] at hlen
      simp only [List.replicate_succ, bbContainsAux, optMinLe, optMaxGe, Bool.true_and]
      exact ih xs (by omega)

private theorem bbContainsAux_set_max_sub {mins maxs : List (Option ℕ)} {pt v : Datapt} {ax : ℕ}
    (hpt : bbContainsAux mins maxs pt = true)
    (hv : bbContainsAux mins (maxs.set ax (some (pt.getD ax 0))) v = true) :
    bbContainsAux mins maxs v = true := by
  induction mins generalizing maxs pt v ax with
  | nil =>
    cases maxs <;> cases pt <;> cases v <;> simp [bbContainsAux] at hpt hv ⊢
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hpt
    | cons hi his =>
      cases pt with
      | nil => simp [bbContainsAux] at hpt
      | cons p ps =>
        cases v with
        | nil =>
          cases ax <;> simp [bbContainsAux] at hv
        | cons x xs =>
          simp only [bbContainsAux, Bool.and_eq_true] at hpt
          cases ax with
          | zero =>
            simp only [List.set_cons_zero, List.getD_cons_zero, bbContainsAux,
              Bool.and_eq_true] at hv
            simp only [bbContainsAux, Bool.and_eq_true]
            refine ⟨⟨hv.1.1, ?_⟩, hv.2⟩
            cases hi with
            | none => rfl
            | some M =>
              simp only [optMaxGe, Nat.ble_eq] at hpt hv ⊢
              exact Nat.le_trans hv.1.2 hpt.1.2
          | succ ax' =>
            simp only [List.set_cons_succ, List.getD_cons_succ, bbContainsAux,
              Bool.and_eq_true] at hv
            simp only [bbContainsAux, Bool.and_eq_true]
            exact ⟨hv.1, ih hpt.2 hv.2⟩

private theorem bbContainsAux_set_min_sub {mins maxs : List (Option ℕ)} {pt v : Datapt} {ax : ℕ}
    (hpt : bbContainsAux mins maxs pt = true)
    (hv : bbContainsAux (mins.set ax (some (pt.getD ax 0))) maxs v = true) :
    bbContainsAux mins maxs v = true := by
  induction mins generalizing maxs pt v ax with
  | nil =>
    cases maxs <;> cases pt <;> cases v <;> simp [bbContainsAux] at hpt hv ⊢
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hpt
    | cons hi his =>
      cases pt with
      | nil => simp [bbContainsAux] at hpt
      | cons p ps =>
        cases v with
        | nil =>
          cases ax <;> simp [bbContainsAux] at hv
        | cons x xs =>
          simp only [bbContainsAux, Bool.and_eq_true] at hpt
          cases ax with
          | zero =>
            simp only [List.set_cons_zero, List.getD_cons_zero, bbContainsAux,
              Bool.and_eq_true] at hv
            simp only [bbContainsAux, Bool.and_eq_true]
            refine ⟨⟨?_, hv.1.2⟩, hv.2⟩
            cases lo with
            | none => rfl
            | some m =>
              simp only [optMinLe, Nat.ble_eq] at hpt hv ⊢
              exact Nat.le_trans hpt.1.1 hv.1.1
          | succ ax' =>
            simp only [List.set_cons_succ, List.getD_cons_succ, bbContainsAux,
              Bool.and_eq_true] at hv
            simp only [bbContainsAux, Bool.and_eq_true]
            exact ⟨hv.1, ih hpt.2 hv.2⟩

private theorem bbContainsAux_set_max_of_le {mins maxs : List (Option ℕ)} {pt x : Datapt} {ax : ℕ}
    (hx : bbContainsAux mins maxs x = true)
    (hle : x.getD ax 0 ≤ pt.getD ax 0) :
    bbContainsAux mins (maxs.set ax (some (pt.getD ax 0))) x = true := by
  induction mins generalizing maxs pt x ax with
  | nil =>
    cases maxs <;> cases x <;> simp [bbContainsAux] at hx ⊢
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hx
    | cons hi his =>
      cases x with
      | nil => simp [bbContainsAux] at hx
      | cons y ys =>
        simp only [bbContainsAux, Bool.and_eq_true] at hx
        cases ax with
        | zero =>
          simp only [List.set_cons_zero, bbContainsAux, Bool.and_eq_true]
          refine ⟨⟨hx.1.1, ?_⟩, hx.2⟩
          simp only [optMaxGe, Nat.ble_eq]
          simpa [List.getD_cons_zero] using hle
        | succ ax' =>
          simp only [List.set_cons_succ, bbContainsAux, Bool.and_eq_true]
          refine ⟨hx.1, ?_⟩
          cases pt with
          | nil =>
            simp only [List.getD_nil, List.getD_cons_succ] at hle ⊢
            exact ih (pt := []) hx.2 (by simpa [List.getD_nil] using hle)
          | cons p ps =>
            simp only [List.getD_cons_succ] at hle ⊢
            exact ih hx.2 hle

private theorem bbContainsAux_set_min_of_le {mins maxs : List (Option ℕ)} {pt x : Datapt} {ax : ℕ}
    (hx : bbContainsAux mins maxs x = true)
    (hle : pt.getD ax 0 ≤ x.getD ax 0) :
    bbContainsAux (mins.set ax (some (pt.getD ax 0))) maxs x = true := by
  induction mins generalizing maxs pt x ax with
  | nil =>
    cases maxs <;> cases x <;> simp [bbContainsAux] at hx ⊢
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hx
    | cons hi his =>
      cases x with
      | nil => simp [bbContainsAux] at hx
      | cons y ys =>
        simp only [bbContainsAux, Bool.and_eq_true] at hx
        cases ax with
        | zero =>
          simp only [List.set_cons_zero, bbContainsAux, Bool.and_eq_true]
          refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
          simp only [optMinLe, Nat.ble_eq]
          simpa [List.getD_cons_zero] using hle
        | succ ax' =>
          simp only [List.set_cons_succ, bbContainsAux, Bool.and_eq_true]
          refine ⟨hx.1, ?_⟩
          cases pt with
          | nil =>
            simp only [List.getD_nil] at hle ⊢
            exact ih (pt := []) hx.2 (by simp)
          | cons p ps =>
            simp only [List.getD_cons_succ] at hle ⊢
            exact ih hx.2 hle

/-- Computational check that `tree` is recursively constrained by bounding box `bb`
(`kdtree_bounded`, Section 4.2 & Appendix A). -/
@[expose] def kdtreeBounded (tree : KdTree) (bb : BBox) : Bool :=
  match tree with
  | .mtTree => true
  | .node ax pt lft rgt =>
    bbContains bb pt &&
    kdtreeBounded lft (bbSplit bb ax (pt.getD ax 0)).1 &&
    kdtreeBounded rgt (bbSplit bb ax (pt.getD ax 0)).2

/-- Semantic characterization of `kdtreeBounded` at an internal node. -/
theorem kdtreeBounded_node_iff (ax : ℕ) (pt : Datapt) (lft rgt : KdTree) (bb : BBox) :
    kdtreeBounded (.node ax pt lft rgt) bb = true ↔
      bbContains bb pt = true ∧
      kdtreeBounded lft (bbSplit bb ax (pt.getD ax 0)).1 = true ∧
      kdtreeBounded rgt (bbSplit bb ax (pt.getD ax 0)).2 = true := by
  simp [kdtreeBounded, Bool.and_eq_true, and_assoc]

/-- Lemma `In_kdtree_bounded_bb_contains` (Appendix A): if `kdtreeBounded tree bb = true` and
`InKdTree v tree`, then `bbContains bb v = true`. -/
theorem in_kdtree_bounded_bb_contains (tree : KdTree) (bb : BBox) (v : Datapt)
    (hb : kdtreeBounded tree bb = true) (hin : InKdTree v tree) :
    bbContains bb v = true := by
  induction tree generalizing bb with
  | mtTree => cases hin
  | node ax pt lft rgt ihl ihr =>
    simp only [kdtreeBounded, Bool.and_eq_true] at hb
    cases hin with
    | here => exact hb.1.1
    | left _ _ _ _ hl =>
      have hsub := ihl _ hb.1.2 hl
      exact bbContainsAux_set_max_sub hb.1.1 hsub
    | right _ _ _ _ hr =>
      have hsub := ihr _ hb.2 hr
      exact bbContainsAux_set_min_sub hb.1.1 hsub

/-- Generalized bounding-box preservation for `buildKdTreeAux`. -/
theorem build_kdtree_aux_bounded (fuel k : ℕ) (data : List Datapt) (depthMod : ℕ) (bb : BBox)
    (hdata : ∀ v' ∈ data, bbContains bb v' = true) :
    kdtreeBounded (buildKdTreeAux fuel k data depthMod) bb = true := by
  induction fuel generalizing data depthMod bb with
  | zero => rfl
  | succ fuel' ih =>
    cases data with
    | nil => rfl
    | cons d ds =>
      simp only [buildKdTreeAux]
      cases hmed : medianPartition (d :: ds) (ithLeb depthMod) with
      | none => rfl
      | some res =>
        rcases res with ⟨sm, pvt, lg⟩
        simp only [kdtreeBounded, Bool.and_eq_true]
        have hperm := quick_select_permutation ((d :: ds).length / 2) (d :: ds)
          (ithLeb depthMod) hmed
        have hsm := qsp_all_smaller (d :: ds).length ((d :: ds).length / 2) (d :: ds)
          (ithLeb depthMod) (ithLeb_leProps depthMod) hmed
        have hlg := qsp_all_larger (d :: ds).length ((d :: ds).length / 2) (d :: ds)
          (ithLeb depthMod) (ithLeb_leProps depthMod) hmed
        have hpvt_mem : pvt ∈ d :: ds := hperm.mem_iff.mpr (by simp)
        refine ⟨⟨hdata pvt hpvt_mem, ?_⟩, ?_⟩
        · apply ih
          intro x hx
          have hx_mem : x ∈ d :: ds := hperm.mem_iff.mpr (by simp [hx])
          have hle : x.getD depthMod 0 ≤ pvt.getD depthMod 0 :=
            (ithLeb_eq_true_iff depthMod x pvt).mp (hsm x hx)
          exact bbContainsAux_set_max_of_le (hdata x hx_mem) hle
        · apply ih
          intro x hx
          have hx_mem : x ∈ d :: ds := hperm.mem_iff.mpr (by simp [hx])
          have hle : pvt.getD depthMod 0 ≤ x.getD depthMod 0 :=
            (ithLeb_eq_true_iff depthMod pvt x).mp (hlg x hx)
          exact bbContainsAux_set_min_of_le (hdata x hx_mem) hle

/-- Lemma `build_kdtree_bounded` (`prop:build_kdtree_bounded`, Section 4.2 & Appendix A):
every $k$-d tree built from $k$-dimensional points is bounded by the unconstrained box
`⟨replicate k none, replicate k none⟩`. This strictly generalizes the paper's statement by
removing the unneeded `0 < k` hypothesis. -/
theorem build_kdtree_bounded (k : ℕ) (data : List Datapt)
    (hdim : ∀ v' ∈ data, v'.length = k) :
    kdtreeBounded (buildKdTree k data) ⟨List.replicate k none, List.replicate k none⟩ = true := by
  apply build_kdtree_aux_bounded
  intro v' hv'
  exact bbContainsAux_replicate_none k v' (hdim v' hv')

/-- Clamp coordinate `q` into the interval `[lo, hi]` where `none` represents $\pm\infty$;
equivalently, the median of `(q, lo, hi)` when `lo ≤ hi`. -/
@[expose] def clampOpt (q : ℕ) (lo hi : Option ℕ) : ℕ :=
  let q1 := match lo with | none => q | some a => max q a
  match hi with | none => q1 | some b => min q1 b

/-- Closest enclosed point coordinate-wise computation (`cep`, Section 3.3 & Appendix A). -/
@[expose] def cep : List ℕ → List (Option ℕ) → List (Option ℕ) → List ℕ
  | q :: qs, lo :: los, hi :: his => clampOpt q lo hi :: cep qs los his
  | _, _, _ => []

/-- Closest point to `q` enclosed in bounding box `bb` (`closest_edge_point`, Figure 5). -/
@[expose] def closestEdgePoint (q : Datapt) (bb : BBox) : Datapt :=
  cep q bb.min bb.max

/-- Manhattan ($\ell_1$) distance between two data points (`sum_dist`, Section 3.3). -/
@[expose] def sumDist : Datapt → Datapt → ℕ
  | x :: xs, y :: ys => Nat.dist x y + sumDist xs ys
  | _, _ => 0

/-- Symmetry of Manhattan distance `sumDist`. -/
theorem sumDist_symm (p1 p2 : Datapt) : sumDist p1 p2 = sumDist p2 p1 := by
  induction p1 generalizing p2 with
  | nil => cases p2 <;> rfl
  | cons x xs ih =>
    cases p2 with
    | nil => rfl
    | cons y ys =>
      simp only [sumDist, Nat.dist_comm, ih]

/-- If `q` lies inside `bb`, then `closestEdgePoint q bb = q` (Section 3.3). -/
theorem closestEdgePoint_eq_self_of_bbContains {q : Datapt} {bb : BBox}
    (hq : bbContains bb q = true) : closestEdgePoint q bb = q := by
  rcases bb with ⟨mins, maxs⟩
  simp only [closestEdgePoint, bbContains] at hq ⊢
  induction mins generalizing maxs q with
  | nil =>
    cases maxs <;> cases q <;> simp [bbContainsAux, cep] at hq ⊢
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hq
    | cons hi his =>
      cases q with
      | nil => simp [bbContainsAux] at hq
      | cons x xs =>
        simp only [bbContainsAux, Bool.and_eq_true] at hq
        simp only [cep, ih his hq.2, List.cons.injEq, and_true]
        cases lo with
        | none =>
          cases hi with
          | none => rfl
          | some b =>
            simp only [optMaxGe, Nat.ble_eq] at hq
            simp only [clampOpt]
            omega
        | some a =>
          cases hi with
          | none =>
            simp only [optMinLe, Nat.ble_eq] at hq
            simp only [clampOpt]
            omega
          | some b =>
            simp only [optMinLe, optMaxGe, Nat.ble_eq] at hq
            simp only [clampOpt]
            omega

private theorem dist_clampOpt_le {q p : ℕ} {lo hi : Option ℕ}
    (hlo : optMinLe lo p = true) (hhi : optMaxGe hi p = true) :
    Nat.dist q (clampOpt q lo hi) ≤ Nat.dist q p := by
  cases lo with
  | none =>
    cases hi with
    | none => simp [clampOpt, Nat.dist]
    | some b =>
      simp only [optMaxGe, Nat.ble_eq] at hhi
      simp only [clampOpt, Nat.dist]
      omega
  | some a =>
    cases hi with
    | none =>
      simp only [optMinLe, Nat.ble_eq] at hlo
      simp only [clampOpt, Nat.dist]
      omega
    | some b =>
      simp only [optMinLe, optMaxGe, Nat.ble_eq] at hlo hhi
      simp only [clampOpt, Nat.dist]
      omega

/-- Lemma `cep_min_dist` (`prop:cep_min_dist`, Section 4.2 & Appendix A):
for every point `pt` contained in `⟨mins, maxs⟩`, the Manhattan distance from `vs` to
`cep vs mins maxs` is at most the distance from `vs` to `pt`. -/
theorem cep_min_dist (vs : Datapt) (mins maxs : List (Option ℕ)) (ws : Datapt)
    (hcep : cep vs mins maxs = ws) (pt : Datapt)
    (hpt : bbContains ⟨mins, maxs⟩ pt = true) :
    sumDist vs ws ≤ sumDist vs pt := by
  subst hcep
  simp only [bbContains] at hpt
  induction mins generalizing vs maxs pt with
  | nil =>
    cases maxs <;> cases pt <;> simp [bbContainsAux] at hpt
    cases vs <;> simp [cep, sumDist]
  | cons lo los ih =>
    cases maxs with
    | nil => simp [bbContainsAux] at hpt
    | cons hi his =>
      cases pt with
      | nil => simp [bbContainsAux] at hpt
      | cons p ps =>
        simp only [bbContainsAux, Bool.and_eq_true] at hpt
        cases vs with
        | nil => simp [sumDist]
        | cons q qs =>
          simp only [cep, sumDist]
          exact Nat.add_le_add (dist_clampOpt_le hpt.1.1 hpt.1.2) (ih qs his ps hpt.2)

/-- Lemma `build_kdtree_contents_perm_gen` (`prop:build_kdtree_contents_perm_gen`, Section 4.2 &
Appendix A): when `data.length ≤ fuel`, the contents of `buildKdTreeAux fuel k data depthMod`
exist and form a permutation of `data`. This strictly generalizes the paper's statement by
removing the unneeded `0 < k` and `depthMod < k` hypotheses. -/
theorem build_kdtree_contents_perm_gen (fuel k : ℕ) (data : List Datapt) (depthMod : ℕ)
    (hfuel : data.length ≤ fuel) :
    ∃ lst, ContentsKdTree (buildKdTreeAux fuel k data depthMod) lst ∧ data.Perm lst := by
  induction fuel generalizing data depthMod with
  | zero =>
    cases data with
    | nil => exact ⟨[], .mt, .nil⟩
    | cons _ _ => simp at hfuel
  | succ fuel' ih =>
    cases data with
    | nil => exact ⟨[], .mt, .nil⟩
    | cons d ds =>
      simp only [buildKdTreeAux]
      have hdiv : (d :: ds).length / 2 < (d :: ds).length := by
        simp only [List.length_cons]; omega
      rcases quick_select_always_some ((d :: ds).length / 2) (d :: ds) (ithLeb depthMod) hdiv with
        ⟨sm, pvt, lg, hmed⟩
      have hmed' : medianPartition (d :: ds) (ithLeb depthMod) = some (sm, pvt, lg) := hmed
      rw [hmed']
      have hperm := quick_select_permutation ((d :: ds).length / 2) (d :: ds) (ithLeb depthMod) hmed
      have hlen : (d :: ds).length = sm.length + 1 + lg.length := by
        have h := hperm.length_eq
        rw [List.length_append, List.length_cons (a := pvt)] at h
        omega
      have hsm_fuel : sm.length ≤ fuel' := by omega
      have hlg_fuel : lg.length ≤ fuel' := by omega
      rcases ih sm (nextDepth k depthMod) hsm_fuel with ⟨ll, hcl, hpl⟩
      rcases ih lg (nextDepth k depthMod) hlg_fuel with ⟨lr, hcr, hpr⟩
      refine ⟨pvt :: (ll ++ lr), .node depthMod pvt _ _ ll lr hcl hcr, ?_⟩
      have h1 : (sm ++ pvt :: lg).Perm (pvt :: (sm ++ lg)) :=
        List.perm_middle (a := pvt) (l₁ := sm) (l₂ := lg)
      have h2 : (pvt :: (sm ++ lg)).Perm (pvt :: (ll ++ lr)) :=
        (hpl.append hpr).cons pvt
      exact (hperm.trans h1).trans h2

/-- Lemma `build_kdtree_contents_perm` (Appendix A): the contents of `buildKdTree k data` form a
permutation of `data`. Strictly generalizes the paper's statement by removing the unneeded `0 < k`
hypothesis. -/
theorem build_kdtree_contents_perm (k : ℕ) (data : List Datapt) :
    ∃ lst, ContentsKdTree (buildKdTree k data) lst ∧ data.Perm lst :=
  build_kdtree_contents_perm_gen data.length k data 0 (Nat.le_refl _)

/-- Concrete bounding-box splitting example from Section 3.3. -/
theorem bb_split_example :
    bbSplit ⟨[some 10, none, some 4], [none, some 30, some 20]⟩ 1 11 =
      (⟨[some 10, none, some 4], [none, some 11, some 20]⟩,
       ⟨[some 10, some 11, some 4], [none, some 30, some 20]⟩) := rfl

end Papers.arxiv_2311_10965

end
