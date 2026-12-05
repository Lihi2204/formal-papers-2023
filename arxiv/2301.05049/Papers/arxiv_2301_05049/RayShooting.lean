module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.HullMerge
public import Papers.arxiv_2301_05049.FractionalCascading
public import Papers.arxiv_2301_05049.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Space, Linear-Time, Logarithmic-Query 1.5D Terrain Ray Shooting

This module builds an `O(n)`-time, `O(n)`-space, `O(log n)`-query ray-shooting data structure
(`RayShooter`) for a 1.5D terrain `T`:

* Pass 1 (`Terrain.buildHullSegTree`): bottom-up balanced segment tree merging AVL `HullTree`s via
  `Terrain.mergeHulls` in `O(n)` total time with exact edge conservation
  `rawEdges + (|H(root)| - 1) = n - 1`.
* Pass 2 (`Terrain.attachFC`): fractional-cascading catalog attachment on the discarded concave
  tails in `O(n)` time and `≤ 2 * n` total FC entries.
* `O(log n)` queries: `Terrain.firstAboveFrom`, `Terrain.lastAboveUpTo`, and `Terrain.evalHeightM`.

## Main definitions

* `RawHullNode`, `RSTree`, `RayShooter`, `Terrain.buildRayShooter`, `Terrain.firstAboveFrom`,
  `Terrain.lastAboveUpTo`, `Terrain.evalHeightM`.

## Main results

* `Terrain.buildRayShooter_spec`: `O(n)` build time and `O(n)` space.
* `Terrain.firstAboveFrom_spec`, `Terrain.lastAboveUpTo_spec`: exact `O(log n)` extreme-vertex
  queries above a query line.
* `Terrain.evalHeightM_spec`: exact `O(log n)` terrain height evaluation.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

/-! ### Pass-1 Segment Tree and Pass-2 Fractional-Cascaded Tree Types -/

/-- Pass-1 balanced segment tree storing bridge endpoints and discarded concave tails `dL`, `dR`. -/
inductive RawHullNode (n : ℕ) where
  | leaf (lo : ℕ) (hlo : lo < n) : RawHullNode n
  | node (lo mid hi : ℕ) (bridgeL bridgeR : Fin n) (dL dR : Array (Fin n))
      (left right : RawHullNode n) : RawHullNode n

namespace RawHullNode

variable {n : ℕ}

/-- Total number of stored discarded-chain edges across a `RawHullNode` subtree. -/
def rawEdges : RawHullNode n → ℕ
  | leaf _ _ => 0
  | node _ _ _ _ _ dL dR l r => (dL.size - 1) + (dR.size - 1) + l.rawEdges + r.rawEdges

/-- Total number of nodes in a `RawHullNode` subtree. -/
def numNodes : RawHullNode n → ℕ
  | leaf _ _ => 1
  | node _ _ _ _ _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Maximum root-to-leaf edge depth of a `RawHullNode` subtree. -/
def depth : RawHullNode n → ℕ
  | leaf _ _ => 0
  | node _ _ _ _ _ _ _ l r => max l.depth r.depth + 1

@[simp] theorem rawEdges_leaf (lo : ℕ) (hlo : lo < n) : (leaf lo hlo).rawEdges = 0 := by
  simp [rawEdges]

@[simp] theorem rawEdges_node (lo mid hi : ℕ) (bL bR : Fin n) (dL dR : Array (Fin n))
    (l r : RawHullNode n) :
    (node lo mid hi bL bR dL dR l r).rawEdges =
      (dL.size - 1) + (dR.size - 1) + l.rawEdges + r.rawEdges := by simp [rawEdges]

@[simp] theorem numNodes_leaf (lo : ℕ) (hlo : lo < n) : (leaf lo hlo).numNodes = 1 := by
  simp [numNodes]

@[simp] theorem numNodes_node (lo mid hi : ℕ) (bL bR : Fin n) (dL dR : Array (Fin n))
    (l r : RawHullNode n) :
    (node lo mid hi bL bR dL dR l r).numNodes = 1 + l.numNodes + r.numNodes := by simp [numNodes]

@[simp] theorem depth_leaf (lo : ℕ) (hlo : lo < n) : (leaf lo hlo).depth = 0 := by simp [depth]

@[simp] theorem depth_node (lo mid hi : ℕ) (bL bR : Fin n) (dL dR : Array (Fin n))
    (l r : RawHullNode n) :
    (node lo mid hi bL bR dL dR l r).depth = max l.depth r.depth + 1 := by simp [depth]

end RawHullNode

/-- Pass-2 fractional-cascaded ray-shooting tree (`O(n)` total space). -/
inductive RSTree (n : ℕ) where
  | leaf (lo : ℕ) (hlo : lo < n) (ownVerts : Array (Fin n)) (cat : FCCatalog) : RSTree n
  | node (lo mid hi : ℕ) (bridgeL bridgeR : Fin n) (ownVerts : Array (Fin n)) (cat : FCCatalog)
      (left right : RSTree n) : RSTree n

namespace RSTree

variable {n : ℕ}

/-- Leftmost terrain vertex index covered by an `RSTree` node. -/
def lo : RSTree n → ℕ
  | leaf l _ _ _ => l
  | node l _ _ _ _ _ _ _ _ => l

/-- Rightmost terrain vertex index covered by an `RSTree` node. -/
def hi : RSTree n → ℕ
  | leaf l _ _ _ => l
  | node _ _ h _ _ _ _ _ _ => h

/-- Upper-hull vertices owned directly by an `RSTree` node. -/
def ownVerts : RSTree n → Array (Fin n)
  | leaf _ _ v _ => v
  | node _ _ _ _ _ v _ _ _ => v

/-- Fractional-cascading slope catalog stored at an `RSTree` node. -/
def cat : RSTree n → FCCatalog
  | leaf _ _ _ c => c
  | node _ _ _ _ _ _ c _ _ => c

/-- Maximum root-to-leaf edge depth of an `RSTree`. -/
def depth : RSTree n → ℕ
  | leaf _ _ _ _ => 0
  | node _ _ _ _ _ _ _ l r => max l.depth r.depth + 1

/-- Total number of nodes in an `RSTree`. -/
def numNodes : RSTree n → ℕ
  | leaf _ _ _ _ => 1
  | node _ _ _ _ _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Total number of fractional-cascading catalog entries across an `RSTree`. -/
def totalEntries : RSTree n → ℕ
  | leaf _ _ _ c => c.entries.size
  | node _ _ _ _ _ _ c l r => c.entries.size + l.totalEntries + r.totalEntries

/-- Total number of owned upper-hull vertices stored across an `RSTree`. -/
def totalOwnVerts : RSTree n → ℕ
  | leaf _ _ v _ => v.size
  | node _ _ _ _ _ v _ l r => v.size + l.totalOwnVerts + r.totalOwnVerts

@[simp] theorem lo_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).lo = l := by simp [lo]
@[simp] theorem lo_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).lo = l := by simp [lo]
@[simp] theorem hi_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).hi = l := by simp [hi]
@[simp] theorem hi_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).hi = h := by simp [hi]
@[simp] theorem ownVerts_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).ownVerts = v := by simp [ownVerts]
@[simp] theorem ownVerts_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).ownVerts = v := by simp [ownVerts]
@[simp] theorem cat_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).cat = c := by simp [cat]
@[simp] theorem cat_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).cat = c := by simp [cat]
@[simp] theorem depth_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).depth = 0 := by simp [depth]
@[simp] theorem depth_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).depth = max tl.depth tr.depth + 1 := by
  simp [depth]
@[simp] theorem numNodes_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).numNodes = 1 := by simp [numNodes]
@[simp] theorem numNodes_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) : (node l m h bL bR v c tl tr).numNodes = 1 + tl.numNodes + tr.numNodes := by
  simp [numNodes]
@[simp] theorem totalEntries_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).totalEntries = c.entries.size := by simp [totalEntries]
@[simp] theorem totalEntries_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) :
    (node l m h bL bR v c tl tr).totalEntries =
      c.entries.size + tl.totalEntries + tr.totalEntries := by simp [totalEntries]
@[simp] theorem totalOwnVerts_leaf (l : ℕ) (hl : l < n) (v : Array (Fin n)) (c : FCCatalog) :
    (leaf l hl v c).totalOwnVerts = v.size := by simp [totalOwnVerts]
@[simp] theorem totalOwnVerts_node (l m h : ℕ) (bL bR : Fin n) (v : Array (Fin n)) (c : FCCatalog)
    (tl tr : RSTree n) :
    (node l m h bL bR v c tl tr).totalOwnVerts =
      v.size + tl.totalOwnVerts + tr.totalOwnVerts := by simp [totalOwnVerts]

/-- Total space footprint of an `RSTree`: nodes + stored vertices + FC catalog entries. -/
def space (t : RSTree n) : ℕ :=
  t.numNodes + t.totalOwnVerts + t.totalEntries

end RSTree

/-- Bidirectional `O(n)`-space ray shooter storing forward (`T`) and reflected (`T.reflect`)
fractional-cascaded upper-hull trees. -/
structure RayShooter (n : ℕ) where
  /-- Forward ray-shooting tree on `T`. -/
  fwd : RSTree n
  /-- Reflected ray-shooting tree on `T.reflect`. -/
  rev : RSTree n

/-- Total space footprint of a `RayShooter`. -/
def RayShooter.space {n : ℕ} (rs : RayShooter n) : ℕ :=
  rs.fwd.space + rs.rev.space

namespace Terrain

variable {n : ℕ}

/-! ### Concave Chain, Slope, and Height-Evaluation Helpers -/

private theorem pairwise_lt_fin_length_le {l : List (Fin n)} (hpw : l.Pairwise (· < ·))
    {lo hi : ℕ} (hbnd : ∀ v ∈ l, lo ≤ v.1 ∧ v.1 ≤ hi) : l.length ≤ hi - lo + 1 := by
  induction l generalizing lo with
  | nil => simp
  | cons x xs ih =>
    have hcons := List.pairwise_cons.mp hpw
    have hx := hbnd x (List.mem_cons_self ..)
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxy : x.1 < y.1 := hcons.1 y (List.mem_cons_self ..)
      have hy := hbnd y (List.mem_cons_of_mem x (List.mem_cons_self ..))
      have hxs : ∀ v ∈ y :: ys, x.1 + 1 ≤ v.1 ∧ v.1 ≤ hi := fun v hv ↦
        ⟨Nat.succ_le_of_lt (hcons.1 v hv), (hbnd v (List.mem_cons_of_mem x hv)).2⟩
      have hih := ih hcons.2 hxs
      simp only [List.length_cons] at hih ⊢
      omega

/-- On a strictly concave chain `H`, any intermediate vertex `m` (`a < m < b`) lies above the
chord `(a, b)`, so its linear functional `y - s * x` is at least `min (f a) (f b)`. -/
private theorem concave_between_ge (T : Terrain n) {H : List (Fin n)} (hc : IsConcaveHull T H)
    {a m b : Fin n} (ha : a ∈ H) (hm : m ∈ H) (hb : b ∈ H) (ham : a < m) (hmb : m < b) (s : ℝ) :
    (T.y a - s * T.x a ≤ T.y b - s * T.x b → T.y a - s * T.x a ≤ T.y m - s * T.x m) ∧
    (T.y b - s * T.x b ≤ T.y a - s * T.x a → T.y b - s * T.x b ≤ T.y m - s * T.x m) := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨im, him, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have hiam : ia < im := hc.idx_lt_of_getElem_lt hia him ham
  have himb : im < ib := hc.idx_lt_of_getElem_lt him hib hmb
  have hslope_mono : ∀ (i j : ℕ) (hi : i + 1 < H.length) (hj : j + 1 < H.length), i ≤ j →
      (T.y H[j + 1] - T.y H[j]) / (T.x H[j + 1] - T.x H[j]) ≤
        (T.y H[i + 1] - T.y H[i]) / (T.x H[i + 1] - T.x H[i]) := by
    intro i j hi hj hij
    induction j with
    | zero =>
      have h0 : i = 0 := by omega
      subst h0; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (le_of_lt (hc.2.2 j hj)) (ih (by omega) (by omega))
  set M := (T.y H[im] - T.y (H[im - 1]'(by omega))) / (T.x H[im] - T.x (H[im - 1]'(by omega)))
  have hleft : ∀ k, ia ≤ k → ∀ (hk : k ≤ im),
      M * (T.x (H[k]'(by omega)) - T.x H[ia]) ≤ T.y (H[k]'(by omega)) - T.y H[ia] := by
    intro k hak hk
    induction k with
    | zero =>
      have : ia = 0 := by omega
      subst this; simp
    | succ k ih =>
      rcases eq_or_lt_of_le hak with rfl | hlt
      · simp
      · have hprev := ih (by omega) (by omega)
        have hdx : 0 < T.x (H[k + 1]'(by omega)) - T.x (H[k]'(by omega)) :=
          sub_pos.mpr (T.x_strictMono (hc.2.1 k (by omega)))
        have hsl : M ≤ (T.y (H[k + 1]'(by omega)) - T.y (H[k]'(by omega))) /
            (T.x (H[k + 1]'(by omega)) - T.x (H[k]'(by omega))) := by
          have := hslope_mono k (im - 1) (by omega) (by omega) (by omega)
          have h1 : im - 1 + 1 = im := by omega
          simpa only [M, h1] using this
        have hstep := (le_div_iff₀ hdx).mp hsl
        linarith
  have hright : ∀ k, im ≤ k → ∀ (hk : k ≤ ib),
      T.y (H[k]'(by omega)) - T.y H[im] ≤ M * (T.x (H[k]'(by omega)) - T.x H[im]) := by
    intro k hmk hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp
      · have hprev := ih (by omega) (by omega)
        have hdx : 0 < T.x (H[k + 1]'(by omega)) - T.x (H[k]'(by omega)) :=
          sub_pos.mpr (T.x_strictMono (hc.2.1 k (by omega)))
        have hsl : (T.y (H[k + 1]'(by omega)) - T.y (H[k]'(by omega))) /
            (T.x (H[k + 1]'(by omega)) - T.x (H[k]'(by omega))) ≤ M := by
          have := hslope_mono (im - 1) k (by omega) (by omega) (by omega)
          have h1 : im - 1 + 1 = im := by omega
          simpa only [M, h1] using this
        have hstep := (div_le_iff₀ hdx).mp hsl
        linarith
  have hL := hleft im (le_of_lt hiam) le_rfl
  have hR := hright ib (le_of_lt himb) le_rfl
  have hdx1 : 0 < T.x H[im] - T.x H[ia] := sub_pos.mpr (T.x_strictMono ham)
  have hdx2 : 0 < T.x H[ib] - T.x H[im] := sub_pos.mpr (T.x_strictMono hmb)
  have hdx : 0 < T.x H[ib] - T.x H[ia] := by linarith
  have hchord : (T.y H[ib] - T.y H[ia]) * (T.x H[im] - T.x H[ia]) ≤
      (T.y H[im] - T.y H[ia]) * (T.x H[ib] - T.x H[ia]) := by nlinarith
  constructor <;> intro hcmp
  · have h1 : ((T.y H[im] - s * T.x H[im]) - (T.y H[ia] - s * T.x H[ia])) *
        (T.x H[ib] - T.x H[ia]) =
      ((T.y H[im] - T.y H[ia]) * (T.x H[ib] - T.x H[ia]) -
        (T.y H[ib] - T.y H[ia]) * (T.x H[im] - T.x H[ia])) +
      ((T.y H[ib] - s * T.x H[ib]) - (T.y H[ia] - s * T.x H[ia])) *
        (T.x H[im] - T.x H[ia]) := by ring
    nlinarith
  · have h1 : ((T.y H[im] - s * T.x H[im]) - (T.y H[ib] - s * T.x H[ib])) *
        (T.x H[ib] - T.x H[ia]) =
      ((T.y H[im] - T.y H[ia]) * (T.x H[ib] - T.x H[ia]) -
        (T.y H[ib] - T.y H[ia]) * (T.x H[im] - T.x H[ia])) +
      ((T.y H[ia] - s * T.x H[ia]) - (T.y H[ib] - s * T.x H[ib])) *
        (T.x H[ib] - T.x H[im]) := by ring
    nlinarith

/-- Compute consecutive edge slopes of a vertex array in linear time. -/
noncomputable def computeSlopes (T : Terrain n) (verts : Array (Fin n)) : TimeM ℕ (Array ℝ) :=
  TimeM.tick (verts.size - 1) >>= fun _ ↦
    pure <| Array.ofFn fun i : Fin (verts.size - 1) ↦
      (T.y (verts[i.1 + 1]'(by omega)) - T.y (verts[i.1]'(by omega))) /
        (T.x (verts[i.1 + 1]'(by omega)) - T.x (verts[i.1]'(by omega)))

theorem computeSlopes_spec (T : Terrain n) (verts : Array (Fin n))
    (hc : IsConcaveHull T verts.toList) :
    (T.computeSlopes verts).time = verts.size - 1 ∧
    (T.computeSlopes verts).ret.size = verts.size - 1 ∧
    IsAntitoneArray (T.computeSlopes verts).ret ∧
    (∀ (a : ℝ) (idx : ℕ) (dflt : Fin n),
      IsDecSplit (T.computeSlopes verts).ret a idx →
      idx < verts.size ∧
      verts.getD idx dflt ∈ verts.toList ∧
      ∀ v ∈ verts.toList, T.y v - a * T.x v ≤
        T.y (verts.getD idx dflt) - a * T.x (verts.getD idx dflt)) := by
  have hpos : 0 < verts.size := by
    rw [← Array.length_toList]; exact List.length_pos_iff.mpr hc.1
  have hret_sz : (T.computeSlopes verts).ret.size = verts.size - 1 := by
    simp [computeSlopes]
  have hget : ∀ (i : ℕ) (hi : i < (T.computeSlopes verts).ret.size),
      (T.computeSlopes verts).ret[i] =
        (T.y (verts[i + 1]'(by omega)) - T.y (verts[i]'(by omega))) /
          (T.x (verts[i + 1]'(by omega)) - T.x (verts[i]'(by omega))) := by
    intro i hi; simp [computeSlopes]
  have hdec : ∀ (i : ℕ) (hi : i + 2 < verts.size),
      (T.y (verts[i + 2]'hi) - T.y (verts[i + 1]'(by omega))) /
          (T.x (verts[i + 2]'hi) - T.x (verts[i + 1]'(by omega))) <
        (T.y (verts[i + 1]'(by omega)) - T.y (verts[i]'(by omega))) /
          (T.x (verts[i + 1]'(by omega)) - T.x (verts[i]'(by omega))) := by
    intro i hi
    have h := hc.2.2 i (by rw [Array.length_toList]; exact hi)
    simp only [Array.getElem_toList] at h
    exact h
  refine ⟨by simp [computeSlopes], hret_sz, ?_, ?_⟩
  · intro i j hi hj hij
    rw [hget i hi, hget j hj]
    have hj' : j + 1 < verts.size := by omega
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (le_of_lt (hdec j hj')) (ih (by omega) (by omega) (by omega))
  · intro a idx dflt hsp
    have hidx : idx < verts.size := by have := hsp.1; omega
    have hgetD : verts.getD idx dflt = verts[idx]'hidx := by simp [Array.getD, hidx]
    refine ⟨hidx, by rw [hgetD]; exact Array.mem_def.mp (Array.getElem_mem hidx), fun v hv ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr hv)
    rw [hgetD]
    have hinc : ∀ (i : ℕ) (hi : i + 1 < verts.size), verts[i] < verts[i + 1] := fun i hi ↦ by
      have h := hc.2.1 i (by rw [Array.length_toList]; exact hi)
      simp only [Array.getElem_toList] at h
      exact h
    have hL : ∀ (r : ℕ) (hr : r + 1 < verts.size), r < idx →
        a ≤ (T.y verts[r + 1] - T.y verts[r]) / (T.x verts[r + 1] - T.x verts[r]) :=
      fun r hr hri ↦ by
        have h1 := hsp.2.1 r (by omega) hri
        rwa [hget r (by omega)] at h1
    have hR : ∀ (r : ℕ) (hr : r + 1 < verts.size), idx ≤ r →
        (T.y verts[r + 1] - T.y verts[r]) / (T.x verts[r + 1] - T.x verts[r]) < a :=
      fun r hr hir ↦ by
        have h1 := hsp.2.2 r (by omega) hir
        rwa [hget r (by omega)] at h1
    have hmax := T.concave_subchain_max verts hinc hidx hL hR
      (p := 0) (q := verts.size - 1) (u := u) (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
    have hcl : max 0 (min (verts.size - 1) idx) = idx := by omega
    simpa only [hcl] using hmax

/-- Binary search locating the terrain edge index `k ∈ [0, n - 2]` containing `t ∈ T.domain`
in `≤ Nat.clog 2 n` ticks. -/
noncomputable def findEdgeAux (T : Terrain n) (t : ℝ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if lo < hi then
    let mid := (lo + hi) / 2
    TimeM.tick 1 >>= fun _ ↦
      if hmid : mid + 1 < n then
        by
          classical
          exact if T.x ⟨mid + 1, hmid⟩ ≤ t then
            T.findEdgeAux t (mid + 1) hi
          else
            T.findEdgeAux t lo mid
      else pure lo
  else pure lo
termination_by hi - lo

/-- Evaluate `T.height t` for `t ∈ T.domain` in `O(log n)` time. -/
noncomputable def evalHeightM (T : Terrain n) (t : ℝ) : TimeM ℕ ℝ :=
  T.findEdgeAux t 0 (n - 2) >>= fun k ↦
    TimeM.tick 1 >>= fun _ ↦
      if hk : k + 1 < n then pure (T.edgeLine k hk t) else pure 0

private theorem findEdgeAux_spec (T : Terrain n) {t : ℝ} :
    ∀ (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi + 1 < n),
      T.x ⟨lo, by omega⟩ ≤ t → t ≤ T.x ⟨hi + 1, hhi⟩ →
      (T.findEdgeAux t lo hi).time ≤ Nat.clog 2 (hi - lo + 1) ∧
      ∃ hk : (T.findEdgeAux t lo hi).ret + 1 < n,
        T.x ⟨(T.findEdgeAux t lo hi).ret, by omega⟩ ≤ t ∧
        t ≤ T.x ⟨(T.findEdgeAux t lo hi).ret + 1, hk⟩ := by
  intro lo hi hle hhi hxlo hxhi
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold findEdgeAux
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid1 : (lo + hi) / 2 + 1 < n := by omega
      simp only [hlt, ↓reduceIte, hmid1, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick,
        TimeM.ret_bind]
      have hclog : Nat.clog 2 ((hi - lo) / 2 + 1) + 1 ≤ Nat.clog 2 (hi - lo + 1) := by
        conv_rhs => rw [Nat.clog_of_one_lt (by decide) (by omega)]
        exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
      by_cases hcmp : T.x ⟨(lo + hi) / 2 + 1, hmid1⟩ ≤ t
      · simp only [hcmp, ↓reduceIte]
        have hih := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi
          (by simpa [mid] using hcmp) hxhi rfl
        have hc' : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
          Nat.clog_mono_right 2 (by omega)
        have htm : (T.findEdgeAux t ((lo + hi) / 2 + 1) hi).time ≤
            Nat.clog 2 (hi - (mid + 1) + 1) := hih.1
        rw [← hd]
        exact ⟨by omega, hih.2⟩
      · simp only [hcmp, ↓reduceIte]
        have hih := ih (mid - lo) (by omega) lo mid (by omega) (by omega) hxlo
          (le_of_lt (not_le.mp (by simpa [mid] using hcmp))) rfl
        have hc' : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo) / 2 + 1) :=
          Nat.clog_mono_right 2 (by omega)
        have htm : (T.findEdgeAux t lo ((lo + hi) / 2)).time ≤
            Nat.clog 2 (mid - lo + 1) := hih.1
        rw [← hd]
        exact ⟨by omega, hih.2⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [hlt, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, Nat.zero_le, true_and]
      exact ⟨hhi, hxlo, hxhi⟩

theorem evalHeightM_spec (T : Terrain n) {t : ℝ} (ht : t ∈ T.domain) :
    (T.evalHeightM t).time ≤ Nat.clog 2 n + 1 ∧ (T.evalHeightM t).ret = T.height t := by
  have hn := T.hn
  have hdom := T.mem_domain_iff.mp ht
  have hx0 : T.x ⟨0, by omega⟩ ≤ t := by
    have h0 : (⟨0, by omega⟩ : Fin n) = T.firstIdx := by ext; simp [firstIdx_val]
    rw [h0, ← T.xMin_eq]; exact hdom.1
  have hxn : t ≤ T.x ⟨n - 2 + 1, by omega⟩ := by
    have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = T.lastIdx := by
      ext; simp [lastIdx_val]; omega
    rw [hidx, ← T.xMax_eq]; exact hdom.2
  obtain ⟨htm, hk, hlo, hhi⟩ := T.findEdgeAux_spec 0 (n - 2) (Nat.zero_le _) (by omega) hx0 hxn
  have hclog : Nat.clog 2 (n - 2 - 0 + 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
  simp only [evalHeightM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, hk, ↓reduceDIte,
    TimeM.time_pure, TimeM.ret_pure]
  exact ⟨by omega, (T.height_eq_edgeLine hk hlo hhi).symm⟩

/-! ### Pass 1: Linear-Time Balanced Hull Segment Tree (`buildHullSegTree`) -/

/-- Build the Pass-1 segment tree of upper hulls and discarded concave tails in `O(n)` time. -/
noncomputable def buildHullSegTree (T : Terrain n) (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi < n) :
    TimeM ℕ (RawHullNode n × HullTree n) :=
  if h : lo = hi then
    TimeM.tick 1 >>= fun _ ↦ pure (.leaf lo (by omega), HullTree.singleton ⟨lo, by omega⟩)
  else
    let mid := (lo + hi) / 2
    T.buildHullSegTree lo mid (by omega) (by omega) >>= fun resL ↦
      T.buildHullSegTree (mid + 1) hi (by omega) hhi >>= fun resR ↦
        T.mergeHulls (T.x ⟨mid, by omega⟩) resL.2 resR.2 >>= fun m ↦
          pure (.node lo mid hi m.bridgeL m.bridgeR m.dL m.dR resL.1 resR.1, m.merged)
termination_by hi - lo

/-- Semantic validity invariant for Pass-1 `RawHullNode` relative to hull list `H` on `[lo, hi]`. -/
@[expose]
def RawHullValid (T : Terrain n) : RawHullNode n → ℕ → ℕ → List (Fin n) → Prop
  | .leaf l hl, lo, hi, H =>
      lo = l ∧ hi = l ∧ hi < n ∧ H = [⟨l, hl⟩]
  | .node l m h bL bR dL dR left right, lo, hi, H =>
      l = lo ∧ h = hi ∧ lo ≤ m ∧ m < hi ∧ hi < n ∧
      IsConcaveHull T H ∧
      (∀ v ∈ H, lo ≤ v.1 ∧ v.1 ≤ hi) ∧
      (∀ (s c : ℝ),
        ((∀ v ∈ H, T.y v < s * T.x v + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j < s * T.x j + c) ∧
        ((∀ v ∈ H, T.y v ≤ s * T.x v + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j ≤ s * T.x j + c)) ∧
      ∃ HL HR : List (Fin n),
        RawHullValid T left lo m HL ∧
        RawHullValid T right (m + 1) hi HR ∧
        IsConcaveHull T dL.toList ∧ IsConcaveHull T dR.toList ∧
        bL < bR ∧
        (∃ h0 : 0 < dL.size, dL[0]'h0 = bL) ∧
        (∃ h0 : 0 < dR.size, dR[dR.size - 1]'(by omega) = bR) ∧
        (∀ v ∈ HL, (v ≤ bL → v ∈ H) ∧ (bL ≤ v → v ∈ dL.toList)) ∧
        (∀ w ∈ HR, (bR ≤ w → w ∈ H) ∧ (w ≤ bR → w ∈ dR.toList)) ∧
        (∀ v ∈ H, v ≤ bL ∨ bR ≤ v) ∧
        (∀ v ∈ dL.toList, v ∈ HL) ∧ (∀ w ∈ dR.toList, w ∈ HR) ∧
        (∀ v ∈ H, (v ≤ bL → v ∈ HL) ∧ (bR ≤ v → v ∈ HR))

private theorem rawHullValid_basic (T : Terrain n) {raw : RawHullNode n} {lo hi : ℕ}
    {H : List (Fin n)} (hv : RawHullValid T raw lo hi H) :
    lo ≤ hi ∧ hi < n ∧ IsConcaveHull T H ∧ (∀ v ∈ H, lo ≤ v.1 ∧ v.1 ≤ hi) ∧
    (∀ (s c : ℝ),
      ((∀ v ∈ H, T.y v < s * T.x v + c) →
        ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j < s * T.x j + c) ∧
      ((∀ v ∈ H, T.y v ≤ s * T.x v + c) →
        ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j ≤ s * T.x j + c)) := by
  cases raw with
  | leaf l hl =>
    rcases hv with ⟨hl_eq, hh_eq, hhi, hH⟩
    subst lo hi hH
    refine ⟨le_rfl, hhi, ⟨by simp, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩,
      fun v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv; exact ⟨le_rfl, le_rfl⟩, fun s c ↦ ⟨?_, ?_⟩⟩
    · intro hall j h1 h2
      have hj : j = ⟨l, hl⟩ := by ext; simp only; omega
      rw [hj]; exact hall _ (List.mem_singleton_self _)
    · intro hall j h1 h2
      have hj : j = ⟨l, hl⟩ := by ext; simp only; omega
      rw [hj]; exact hall _ (List.mem_singleton_self _)
  | node l m h bL bR dL dR left right =>
    rcases hv with ⟨hl_eq, hh_eq, h1, h2, hhi, hc, hbnd, hdom, _⟩
    exact ⟨by omega, hhi, hc, hbnd, hdom⟩

private theorem buildHullSegTree_spec_aux (T : Terrain n) :
    ∀ (d : ℕ) (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi < n), hi - lo = d →
      let res := T.buildHullSegTree lo hi hle hhi
      let L := hi - lo + 1
      let r := Nat.log 2 L
      res.time + 65 * (r ^ 2 + 8 * r + 18) ≤ 1171 * L + 2 * res.ret.1.rawEdges ∧
      res.ret.2.Valid ∧
      RawHullValid T res.ret.1 lo hi res.ret.2.toList ∧
      res.ret.1.rawEdges + (res.ret.2.toList.length - 1) = hi - lo ∧
      res.ret.1.numNodes = 2 * (hi - lo) + 1 ∧
      res.ret.1.depth ≤ Nat.clog 2 L := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi hle hhi hd
    unfold buildHullSegTree
    split_ifs with heq
    · subst heq
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
        TimeM.ret_pure, RawHullNode.rawEdges_leaf, RawHullNode.numNodes_leaf,
        RawHullNode.depth_leaf, Nat.sub_self, Nat.zero_add, Nat.log_one_right, Nat.clog_one_right]
      refine ⟨by norm_num, HullTree.valid_singleton _, ⟨rfl, rfl, hhi, by simp⟩,
        by simp, trivial, le_rfl⟩
    · set mid := (lo + hi) / 2
      have hL1 : lo ≤ mid := by omega
      have hL2 : mid < hi := by omega
      have hihL := ih (mid - lo) (by omega) lo mid hL1 (by omega) rfl
      have hihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi rfl
      dsimp only at hihL hihR
      set resL := T.buildHullSegTree lo mid hL1 (by omega)
      set resR := T.buildHullSegTree (mid + 1) hi (by omega) hhi
      obtain ⟨htL, hvL, hrL, hedL, hndL, hdpL⟩ := hihL
      obtain ⟨htR, hvR, hrR, hedR, hndR, hdpR⟩ := hihR
      have hbL := T.rawHullValid_basic hrL
      have hbR := T.rawHullValid_basic hrR
      have hsepL : ∀ v ∈ resL.ret.2.toList, T.x v ≤ T.x ⟨mid, by omega⟩ := fun v hv ↦
        T.x_strictMono.monotone (show v ≤ ⟨mid, by omega⟩ from (hbL.2.2.2.1 v hv).2)
      have hsepR : ∀ w ∈ resR.ret.2.toList, T.x ⟨mid, by omega⟩ < T.x w := fun w hw ↦
        T.x_strictMono (show ⟨mid, by omega⟩ < w from Nat.lt_of_succ_le (hbR.2.2.2.1 w hw).1)
      set M := T.mergeHulls (T.x ⟨mid, by omega⟩) resL.ret.2 resR.ret.2
      have hm := T.mergeHulls_spec hvL hvR hbL.2.2.1 hbR.2.2.1 hsepL hsepR
      dsimp only at hm
      obtain ⟨hm_tm, hm_v, hm_c, hm_cL, hm_cR, hm_ab, hm_dL0, hm_dR0, hm_cons, hm_pL, hm_pR,
        hm_lr, hm_subL, hm_subR, hm_Hsub, hm_dom⟩ := hm
      -- Height and log bounds for the O(n) potential argument
      set L := hi - lo + 1
      set L1 := mid - lo + 1
      set L2 := hi - (mid + 1) + 1
      set r := Nat.log 2 L
      set r1 := Nat.log 2 L1
      set r2 := Nat.log 2 L2
      have hL_eq : L = L1 + L2 := by omega
      have hL_ge2 : 2 ≤ L := by omega
      have hr_pos : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow_le : 2 ^ r ≤ L := Nat.pow_log_le_self 2 (by omega)
      have hpow_half : 2 ^ (r - 1) ≤ L2 := by
        have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr_pos, Nat.pow_succ]
          ring
        omega
      have hr1_ge : r - 1 ≤ r1 := Nat.le_log_of_pow_le (by decide) (by omega)
      have hr2_ge : r - 1 ≤ r2 := Nat.le_log_of_pow_le (by decide) hpow_half
      have hlenL : resL.ret.2.toList.length ≤ L1 :=
        pairwise_lt_fin_length_le (HullTree.toList_pairwise_lt hvL) hbL.2.2.2.1
      have hlenR : resR.ret.2.toList.length ≤ L2 :=
        pairwise_lt_fin_length_le (HullTree.toList_pairwise_lt hvR) hbR.2.2.2.1
      have hhL_le : resL.ret.2.height ≤ 2 * r + 3 := by
        have h1 := HullTree.height_le_two_mul_log hvL
        have h2 : Nat.log 2 (resL.ret.2.toList.length + 1) ≤ Nat.log 2 (2 * L) :=
          Nat.log_mono_right (by omega)
        have h3 : Nat.log 2 (2 * L) = r + 1 := by
          rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
        omega
      have hhR_le : resR.ret.2.height ≤ 2 * r + 3 := by
        have h1 := HullTree.height_le_two_mul_log hvR
        have h2 : Nat.log 2 (resR.ret.2.toList.length + 1) ≤ Nat.log 2 (2 * L) :=
          Nat.log_mono_right (by omega)
        have h3 : Nat.log 2 (2 * L) = r + 1 := by
          rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
        omega
      have hdL_pos : 0 < M.ret.dL.size := hm_dL0.1
      have hdR_pos : 0 < M.ret.dR.size := hm_dR0.1
      have hM_time : M.time ≤
          64 * (r + 2) ^ 2 + 2 * ((M.ret.dL.size - 1) + (M.ret.dR.size - 1)) + 4 := by
        have h1 : resL.ret.2.height + resR.ret.2.height + 2 ≤ 4 * (r + 2) := by omega
        have h2 : (resL.ret.2.height + resR.ret.2.height + 2) ^ 2 ≤ (4 * (r + 2)) ^ 2 :=
          Nat.pow_le_pow_left h1 2
        have hsq : (4 * (r + 2)) ^ 2 = 16 * (r + 2) ^ 2 := by ring
        have htm' : M.time ≤ 4 * (resL.ret.2.height + resR.ret.2.height + 2) ^ 2 +
            2 * (M.ret.dL.size + M.ret.dR.size) := hm_tm
        omega
      have hpot_id : 2 * ((r - 1) ^ 2 + 8 * (r - 1) + 18) =
          (r ^ 2 + 8 * r + 18) + (r + 2) ^ 2 := by
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
        rw [hr']; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
      have hq1 : (r - 1) ^ 2 + 8 * (r - 1) + 18 ≤ r1 ^ 2 + 8 * r1 + 18 := by
        have hsq : (r - 1) ^ 2 ≤ r1 ^ 2 := Nat.pow_le_pow_left hr1_ge 2
        omega
      have hq2 : (r - 1) ^ 2 + 8 * (r - 1) + 18 ≤ r2 ^ 2 + 8 * r2 + 18 := by
        have hsq : (r - 1) ^ 2 ≤ r2 ^ 2 := Nat.pow_le_pow_left hr2_ge 2
        omega
      have hrbnd : 4 ≤ (r + 2) ^ 2 := by
        have hsq : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have htime_total : resL.time + (resR.time + (M.time + 0)) + 65 * (r ^ 2 + 8 * r + 18) ≤
          1171 * L + 2 * ((M.ret.dL.size - 1) + (M.ret.dR.size - 1) +
            resL.ret.1.rawEdges + resR.ret.1.rawEdges) := by
        have hL' : resL.time + 65 * ((r - 1) ^ 2 + 8 * (r - 1) + 18) ≤
            1171 * L1 + 2 * resL.ret.1.rawEdges :=
          le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 65 hq1) _) htL
        have hR' : resR.time + 65 * ((r - 1) ^ 2 + 8 * (r - 1) + 18) ≤
            1171 * L2 + 2 * resR.ret.1.rawEdges :=
          le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 65 hq2) _) htR
        have haux : ∀ (tL tR tM eL eR eM qm q p a b : ℕ),
            tL + 65 * qm ≤ 1171 * a + 2 * eL →
            tR + 65 * qm ≤ 1171 * b + 2 * eR →
            tM ≤ 64 * p + 2 * eM + 4 →
            2 * qm = q + p → 4 ≤ p →
            tL + (tR + (tM + 0)) + 65 * q ≤ 1171 * (a + b) + 2 * (eM + eL + eR) := by
          intros; omega
        rw [hL_eq]
        simpa only [Nat.add_assoc] using haux resL.time resR.time M.time
          resL.ret.1.rawEdges resR.ret.1.rawEdges ((M.ret.dL.size - 1) + (M.ret.dR.size - 1))
          ((r - 1) ^ 2 + 8 * (r - 1) + 18) (r ^ 2 + 8 * r + 18) ((r + 2) ^ 2) L1 L2
          hL' hR' hM_time hpot_id hrbnd
      have hmerged_bnd : ∀ v ∈ M.ret.merged.toList, lo ≤ v.1 ∧ v.1 ≤ hi := fun v hv ↦ by
        rcases hm_lr v hv with hle' | hge'
        · have hvL' := (hm_Hsub v hv).1 hle'
          have := hbL.2.2.2.1 v hvL'; omega
        · have hvR' := (hm_Hsub v hv).2 hge'
          have := hbR.2.2.2.1 v hvR'; omega
      have hmerged_dom : ∀ (s c : ℝ),
          ((∀ v ∈ M.ret.merged.toList, T.y v < s * T.x v + c) →
            ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j < s * T.x j + c) ∧
          ((∀ v ∈ M.ret.merged.toList, T.y v ≤ s * T.x v + c) →
            ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j ≤ s * T.x j + c) := by
        intro s c
        constructor
        · intro hall j hj1 hj2
          obtain ⟨h1, h2⟩ := (hm_dom s c).1 hall
          by_cases hjm : j.1 ≤ mid
          · exact (hbL.2.2.2.2 s c).1 h1 j hj1 hjm
          · exact (hbR.2.2.2.2 s c).1 h2 j (by omega) hj2
        · intro hall j hj1 hj2
          obtain ⟨h1, h2⟩ := (hm_dom s c).2 hall
          by_cases hjm : j.1 ≤ mid
          · exact (hbL.2.2.2.2 s c).2 h1 j hj1 hjm
          · exact (hbR.2.2.2.2 s c).2 h2 j (by omega) hj2
      have hclog_step : max resL.ret.1.depth resR.ret.1.depth + 1 ≤ Nat.clog 2 L := by
        rw [Nat.clog_of_one_lt (by decide) (by omega)]
        have hdiv : (L + 2 - 1) / 2 = (L + 1) / 2 := by omega
        rw [hdiv]
        have hc1 : Nat.clog 2 L1 ≤ Nat.clog 2 ((L + 1) / 2) := Nat.clog_mono_right 2 (by omega)
        have hc2 : Nat.clog 2 L2 ≤ Nat.clog 2 ((L + 1) / 2) := Nat.clog_mono_right 2 (by omega)
        omega
      have hed_eq : ((M.ret.dL.size - 1) + (M.ret.dR.size - 1) +
            resL.ret.1.rawEdges + resR.ret.1.rawEdges) +
          (M.ret.merged.toList.length - 1) = hi - lo := by
        have hcons : (M.ret.merged.toList.length - 1) + (M.ret.dL.size - 1) +
            (M.ret.dR.size - 1) =
            (resL.ret.2.toList.length - 1) + (resR.ret.2.toList.length - 1) + 1 := hm_cons
        omega
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
        RawHullNode.rawEdges_node, RawHullNode.numNodes_node, RawHullNode.depth_node]
      refine ⟨htime_total, hm_v,
        ⟨rfl, rfl, hL1, hL2, hhi, hm_c, hmerged_bnd, hmerged_dom,
          resL.ret.2.toList, resR.ret.2.toList, hrL, hrR, hm_cL, hm_cR,
          hm_ab, hm_dL0, hm_dR0, hm_pL, hm_pR, hm_lr, hm_subL, hm_subR, hm_Hsub⟩,
        hed_eq, ?_, hclog_step⟩
      change 1 + resL.ret.1.numNodes + resR.ret.1.numNodes = 2 * (hi - lo) + 1
      omega

/-! ### Pass 2: Fractional-Cascaded Tree Attachment (`attachFC`) -/

/-- Attach fractional-cascading slope catalogs bottom-up to a Pass-1 `RawHullNode` in `O(n)`. -/
noncomputable def attachFC (T : Terrain n) (ownVerts : Array (Fin n)) :
    RawHullNode n → TimeM ℕ (RSTree n)
  | .leaf lo hlo =>
      T.computeSlopes ownVerts >>= fun ownSlopes ↦
        buildFCCatalog ownSlopes #[] #[] >>= fun cat ↦
          pure (.leaf lo hlo ownVerts cat)
  | .node lo mid hi bL bR dL dR left right =>
      T.computeSlopes ownVerts >>= fun ownSlopes ↦
        T.attachFC dL left >>= fun tL ↦
          T.attachFC dR right >>= fun tR ↦
            buildFCCatalog ownSlopes tL.cat.vals tR.cat.vals >>= fun cat ↦
              pure (.node lo mid hi bL bR ownVerts cat tL tR)

/-- Full semantic validity of a Pass-2 `RSTree` for interval `[lo, hi]` and upper hull `H`. -/
@[expose]
def RSValid (T : Terrain n) : RSTree n → ℕ → ℕ → List (Fin n) → Prop
  | .leaf l hl ownVerts cat, lo, hi, H =>
      lo = l ∧ hi = l ∧ hi < n ∧ H = [⟨l, hl⟩] ∧
      IsConcaveHull T ownVerts.toList ∧
      ValidFCCatalog (T.computeSlopes ownVerts).ret #[] #[] cat
  | .node l m h bL bR ownVerts cat tL tR, lo, hi, H =>
      l = lo ∧ h = hi ∧ lo ≤ m ∧ m < hi ∧ hi < n ∧
      IsConcaveHull T H ∧
      IsConcaveHull T ownVerts.toList ∧
      (∀ v ∈ H, lo ≤ v.1 ∧ v.1 ≤ hi) ∧
      (∀ (s c : ℝ),
        ((∀ v ∈ H, T.y v < s * T.x v + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j < s * T.x j + c) ∧
        ((∀ v ∈ H, T.y v ≤ s * T.x v + c) →
          ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j ≤ s * T.x j + c)) ∧
      ValidFCCatalog (T.computeSlopes ownVerts).ret tL.cat.vals tR.cat.vals cat ∧
      ∃ HL HR : List (Fin n),
        RSValid T tL lo m HL ∧
        RSValid T tR (m + 1) hi HR ∧
        bL < bR ∧
        (∃ h0 : 0 < tL.ownVerts.size, tL.ownVerts[0]'h0 = bL) ∧
        (∃ h0 : 0 < tR.ownVerts.size, tR.ownVerts[tR.ownVerts.size - 1]'(by omega) = bR) ∧
        (∀ v ∈ HL, (v ≤ bL → v ∈ H) ∧ (bL ≤ v → v ∈ tL.ownVerts.toList)) ∧
        (∀ w ∈ HR, (bR ≤ w → w ∈ H) ∧ (w ≤ bR → w ∈ tR.ownVerts.toList)) ∧
        (∀ v ∈ H, v ≤ bL ∨ bR ≤ v) ∧
        (∀ v ∈ tL.ownVerts.toList, v ∈ HL) ∧ (∀ w ∈ tR.ownVerts.toList, w ∈ HR) ∧
        (∀ v ∈ H, (v ≤ bL → v ∈ HL) ∧ (bR ≤ v → v ∈ HR))

private theorem rsValid_basic (T : Terrain n) {t : RSTree n} {lo hi : ℕ} {H : List (Fin n)}
    (hv : RSValid T t lo hi H) :
    t.lo = lo ∧ t.hi = hi ∧ lo ≤ hi ∧ hi < n ∧
    IsConcaveHull T H ∧ IsConcaveHull T t.ownVerts.toList ∧
    IsAntitoneArray t.cat.vals ∧
    (∀ (a : ℝ) (pos : ℕ), IsDecSplit t.cat.vals a pos →
      IsDecSplit (T.computeSlopes t.ownVerts).ret a (t.cat.getOwn pos)) ∧
    (∀ v ∈ H, lo ≤ v.1 ∧ v.1 ≤ hi) ∧
    (∀ (s c : ℝ),
      ((∀ v ∈ H, T.y v < s * T.x v + c) →
        ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j < s * T.x j + c) ∧
      ((∀ v ∈ H, T.y v ≤ s * T.x v + c) →
        ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → T.y j ≤ s * T.x j + c)) := by
  cases t with
  | leaf l hl ov cat =>
    rcases hv with ⟨hl_eq, hh_eq, hhi, hH, hcO, hfc⟩
    subst lo hi hH
    refine ⟨rfl, rfl, le_rfl, hhi,
      ⟨by simp, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩, hcO,
      hfc.1, fun a pos hpos ↦ hfc.2.2.2.2.2.1 a pos hpos,
      fun v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv; exact ⟨le_rfl, le_rfl⟩, fun s c ↦ ⟨?_, ?_⟩⟩
    · intro hall j h1 h2; have hj : j = ⟨l, hl⟩ := by ext; simp only; omega
      rw [hj]; exact hall _ (List.mem_singleton_self _)
    · intro hall j h1 h2; have hj : j = ⟨l, hl⟩ := by ext; simp only; omega
      rw [hj]; exact hall _ (List.mem_singleton_self _)
  | node l m h bL bR ov cat tL tR =>
    rcases hv with ⟨hl_eq, hh_eq, h1, h2, hhi, hcH, hcO, hbnd, hdom, hfc, _⟩
    exact ⟨hl_eq, hh_eq, by omega, hhi, hcH, hcO, hfc.1,
      fun a pos hpos ↦ hfc.2.2.2.2.2.1 a pos hpos, hbnd, hdom⟩

private theorem attachFC_spec (T : Terrain n) (raw : RawHullNode n) :
    ∀ (ownVerts : Array (Fin n)) (lo hi : ℕ) (H : List (Fin n)),
      RawHullValid T raw lo hi H →
      IsConcaveHull T ownVerts.toList →
      let res := T.attachFC ownVerts raw
      let S := (ownVerts.size - 1) + raw.rawEdges
      res.time + 4 * res.ret.cat.entries.size ≤ 9 * S ∧
      res.ret.totalEntries + res.ret.cat.entries.size ≤ 2 * S ∧
      res.ret.totalOwnVerts = S + raw.numNodes ∧
      res.ret.numNodes = raw.numNodes ∧
      res.ret.depth = raw.depth ∧
      res.ret.ownVerts = ownVerts ∧
      RSValid T res.ret lo hi H := by
  induction raw with
  | leaf l hl =>
    intro ownVerts lo hi H hrv hcO
    rcases hrv with ⟨hl_eq, hh_eq, hhi, hH⟩
    have hsl := T.computeSlopes_spec ownVerts hcO
    have hemp : IsAntitoneArray #[] := fun i _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _)
    have hfc := buildFCCatalog_spec (T.computeSlopes ownVerts).ret #[] #[] hsl.2.2.1 hemp hemp
    have hsz_eq : (buildFCCatalog (T.computeSlopes ownVerts).ret #[] #[]).ret.entries.size =
        ownVerts.size - 1 := by
      have h1 := hfc.2.2.2.2.2.1
      simp only [Array.size_empty, Nat.zero_div, Nat.add_zero] at h1
      omega
    have hov_pos : 0 < ownVerts.size := by
      rw [← Array.length_toList]; exact List.length_pos_iff.mpr hcO.1
    simp only [attachFC, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      RawHullNode.rawEdges_leaf, RawHullNode.numNodes_leaf, RawHullNode.depth_leaf,
      RSTree.cat_leaf, RSTree.totalEntries_leaf, RSTree.totalOwnVerts_leaf, RSTree.numNodes_leaf,
      RSTree.depth_leaf, RSTree.ownVerts_leaf]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, ⟨hl_eq, hh_eq, hhi, hH, hcO, hfc.2⟩⟩
    · have := hfc.1; simp only [Array.size_empty] at this; omega
    · omega
    · omega
  | node l m h bL bR dL dR left right ihL ihR =>
    intro ownVerts lo hi H hrv hcO
    rcases hrv with ⟨hl_eq, hh_eq, h1, h2, hhi, hcH, hbnd, hdom,
      HL, HR, hrL, hrR, hcL, hcR, hbLR, hdL0, hdR0, hpartL, hpartR, hmemLR,
      hdLsub, hdRsub, hHsub⟩
    have hsl := T.computeSlopes_spec ownVerts hcO
    have hL := ihL dL lo m HL hrL hcL
    have hR := ihR dR (m + 1) hi HR hrR hcR
    dsimp only at hL hR
    set tL := (T.attachFC dL left).ret
    set tR := (T.attachFC dR right).ret
    have hantiL := (T.rsValid_basic hL.2.2.2.2.2.2).2.2.2.2.2.2.1
    have hantiR := (T.rsValid_basic hR.2.2.2.2.2.2).2.2.2.2.2.2.1
    have hfc := buildFCCatalog_spec (T.computeSlopes ownVerts).ret tL.cat.vals tR.cat.vals
      hsl.2.2.1 hantiL hantiR
    set cat := (buildFCCatalog (T.computeSlopes ownVerts).ret tL.cat.vals tR.cat.vals).ret
    have hcat_sz : cat.entries.size =
        (ownVerts.size - 1) + tL.cat.entries.size / 2 + tR.cat.entries.size / 2 := by
      have h1' := hfc.2.2.2.2.2.1
      simp only [FCCatalog.vals_size] at h1'
      omega
    have hcat_tm : (buildFCCatalog (T.computeSlopes ownVerts).ret tL.cat.vals tR.cat.vals).time ≤
        4 * (ownVerts.size - 1) + 2 * tL.cat.entries.size + 2 * tR.cat.entries.size := by
      have h1' := hfc.1
      simp only [FCCatalog.vals_size] at h1'
      omega
    have hov_pos : 0 < ownVerts.size := by
      rw [← Array.length_toList]; exact List.length_pos_iff.mpr hcO.1
    have hovL : tL.ownVerts = dL := hL.2.2.2.2.2.1
    have hovR : tR.ownVerts = dR := hR.2.2.2.2.2.1
    simp only [attachFC, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
      RawHullNode.rawEdges_node, RawHullNode.numNodes_node, RawHullNode.depth_node,
      RSTree.cat_node, RSTree.totalEntries_node, RSTree.totalOwnVerts_node, RSTree.numNodes_node,
      RSTree.depth_node, RSTree.ownVerts_node]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · change (T.computeSlopes ownVerts).time +
        ((T.attachFC dL left).time + ((T.attachFC dR right).time +
          ((buildFCCatalog (T.computeSlopes ownVerts).ret tL.cat.vals tR.cat.vals).time + 0))) +
        4 * cat.entries.size ≤ _
      have := hL.1; have := hR.1; omega
    · change (cat.entries.size + tL.totalEntries + tR.totalEntries) + cat.entries.size ≤ _
      have := hL.2.1; have := hR.2.1; omega
    · change ownVerts.size + tL.totalOwnVerts + tR.totalOwnVerts = _
      have := hL.2.2.1; have := hR.2.2.1; omega
    · change 1 + tL.numNodes + tR.numNodes = _
      have := hL.2.2.2.1; have := hR.2.2.2.1; omega
    · change max tL.depth tR.depth + 1 = _
      have := hL.2.2.2.2.1; have := hR.2.2.2.2.1; omega
    · exact ⟨hl_eq, hh_eq, h1, h2, hhi, hcH, hcO, hbnd, hdom, hfc.2,
        HL, HR, hL.2.2.2.2.2.2, hR.2.2.2.2.2.2, hbLR,
        by change ∃ h0 : 0 < tL.ownVerts.size, tL.ownVerts[0]'h0 = bL; simp only [hovL]; exact hdL0,
        by change ∃ h0 : 0 < tR.ownVerts.size, tR.ownVerts[tR.ownVerts.size - 1]'(by omega) = bR
           simp only [hovR]; exact hdR0,
        by change ∀ v ∈ HL, (v ≤ bL → v ∈ H) ∧ (bL ≤ v → v ∈ tL.ownVerts.toList)
           rw [hovL]; exact hpartL,
        by change ∀ w ∈ HR, (bR ≤ w → w ∈ H) ∧ (w ≤ bR → w ∈ tR.ownVerts.toList)
           rw [hovR]; exact hpartR,
        hmemLR,
        by change ∀ v ∈ tL.ownVerts.toList, v ∈ HL; rw [hovL]; exact hdLsub,
        by change ∀ w ∈ tR.ownVerts.toList, w ∈ HR; rw [hovR]; exact hdRsub,
        hHsub⟩

/-! ### `O(log n)` Line-Threshold Queries with `O(1)` Fractional-Cascading Transfer -/

/-- Vertex `v` lies above (strictly if `strict = true`, weakly if `false`) `y = a * x + b`. -/
@[expose]
def aboveLine (T : Terrain n) (a b : ℝ) (strict : Bool) (v : Fin n) : Prop :=
  if strict then a * T.x v + b < T.y v else a * T.x v + b ≤ T.y v

theorem aboveLine_true_iff (T : Terrain n) (a b : ℝ) (v : Fin n) :
    T.aboveLine a b true v ↔ a * T.x v + b < T.y v := Iff.rfl

theorem aboveLine_false_iff (T : Terrain n) (a b : ℝ) (v : Fin n) :
    T.aboveLine a b false v ↔ a * T.x v + b ≤ T.y v := Iff.rfl

/-- Decidable `Bool` test for `aboveLine`. -/
noncomputable def isAboveLine (T : Terrain n) (a b : ℝ) (strict : Bool) (v : Fin n) : Bool := by
  classical
  exact if T.aboveLine a b strict v then true else false

private theorem isAboveLine_eq_true (T : Terrain n) (a b : ℝ) (strict : Bool) (v : Fin n) :
    T.isAboveLine a b strict v = true ↔ T.aboveLine a b strict v := by
  classical simp [isAboveLine]

private theorem isAboveLine_eq_false (T : Terrain n) (a b : ℝ) (strict : Bool) (v : Fin n) :
    T.isAboveLine a b strict v = false ↔ ¬ T.aboveLine a b strict v := by
  classical simp [isAboveLine]

/-- `O(1)` downward transfer of `(pos, w*)` to the left child. -/
noncomputable def stepLeft (tL : RSTree n) (cat : FCCatalog) (bridgeL : Fin n)
    (a : ℝ) (pos : ℕ) (wStar : Fin n) : TimeM ℕ (ℕ × Fin n) :=
  fcTransfer tL.cat a (cat.getLeft pos) >>= fun posL ↦
    let idx := tL.cat.getOwn posL
    let vDL := tL.ownVerts.getD idx bridgeL
    pure (posL, if wStar ≤ bridgeL then wStar else vDL)

/-- `O(1)` downward transfer of `(pos, w*)` to the right child. -/
noncomputable def stepRight (tR : RSTree n) (cat : FCCatalog) (bridgeR : Fin n)
    (a : ℝ) (pos : ℕ) (wStar : Fin n) : TimeM ℕ (ℕ × Fin n) :=
  fcTransfer tR.cat a (cat.getRight pos) >>= fun posR ↦
    let idx := tR.cat.getOwn posR
    let vDR := tR.ownVerts.getD idx bridgeR
    pure (posR, if bridgeR ≤ wStar then wStar else vDR)

private theorem stepLeft_spec (T : Terrain n) {lo mid hi : ℕ} {bL bR : Fin n}
    {ov : Array (Fin n)} {cat : FCCatalog} {tL tR : RSTree n} {H : List (Fin n)}
    (hv : RSValid T (.node lo mid hi bL bR ov cat tL tR) lo hi H)
    {a : ℝ} {pos : ℕ} {wStar : Fin n}
    (hpos : IsDecSplit cat.vals a pos)
    (hwH : wStar ∈ H)
    (hwMax : ∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar) :
    ∃ HL, RSValid T tL lo mid HL ∧
      (stepLeft tL cat bL a pos wStar).time ≤ 2 ∧
      IsDecSplit tL.cat.vals a (stepLeft tL cat bL a pos wStar).ret.1 ∧
      (stepLeft tL cat bL a pos wStar).ret.2 ∈ HL ∧
      ∀ v ∈ HL, T.y v - a * T.x v ≤
        T.y (stepLeft tL cat bL a pos wStar).ret.2 -
          a * T.x (stepLeft tL cat bL a pos wStar).ret.2 := by
  rcases hv with ⟨_, _, _, _, _, hcH, _, _, hdom, hfc, HL, HR, hvL, _, _, hdL0, _,
    hpartL, _, _, hdLsub, _, hHsub⟩
  obtain ⟨posL, hposL, hloL, hhiL, hbndL⟩ := hfc.2.2.2.2.2.2.1 a pos hpos
  have htr := fcTransfer_spec tL.cat a hposL hloL hhiL hbndL
  have hbasL := T.rsValid_basic hvL
  have hownL : IsDecSplit (T.computeSlopes tL.ownVerts).ret a (tL.cat.getOwn posL) :=
    hbasL.2.2.2.2.2.2.2.1 a posL hposL
  have hcsL := (T.computeSlopes_spec tL.ownVerts hbasL.2.2.2.2.2.1).2.2.2 a (tL.cat.getOwn posL)
    bL hownL
  set vDL := tL.ownVerts.getD (tL.cat.getOwn posL) bL
  refine ⟨HL, hvL, ?_, ?_, ?_, ?_⟩
  · simp only [stepLeft, TimeM.time_bind, TimeM.time_pure]; omega
  · simp only [stepLeft, TimeM.ret_bind, TimeM.ret_pure, htr.2]; exact hposL
  · simp only [stepLeft, TimeM.ret_bind, TimeM.ret_pure, htr.2]
    split_ifs with hle
    · exact (hHsub wStar hwH).1 hle
    · exact hdLsub vDL hcsL.2.1
  · intro v hv_HL
    simp only [stepLeft, TimeM.ret_bind, TimeM.ret_pure, htr.2]
    split_ifs with hle
    · have hv_bnd := hbasL.2.2.2.2.2.2.2.2.1 v hv_HL
      have hdom_all := (hdom a (T.y wStar - a * T.x wStar)).2
        (fun u hu ↦ by linarith [hwMax u hu]) v hv_bnd.1 (by omega)
      linarith
    · have hlt : bL < wStar := lt_of_not_ge hle
      rcases le_or_gt bL v with hbv | hvb
      · exact hcsL.2.2 v ((hpartL v hv_HL).2 hbv)
      · have hbL_ov : bL ∈ tL.ownVerts.toList := by
          obtain ⟨h0, heq⟩ := hdL0
          rw [← heq]; exact Array.mem_def.mp (Array.getElem_mem h0)
        have hbL_HL : bL ∈ HL := hdLsub bL hbL_ov
        have hbL_H : bL ∈ H := (hpartL bL hbL_HL).1 le_rfl
        have hv_H : v ∈ H := (hpartL v hv_HL).1 (le_of_lt hvb)
        have h1 := (T.concave_between_ge hcH hv_H hbL_H hwH hvb hlt a).1 (hwMax v hv_H)
        exact le_trans h1 (hcsL.2.2 bL hbL_ov)

private theorem stepRight_spec (T : Terrain n) {lo mid hi : ℕ} {bL bR : Fin n}
    {ov : Array (Fin n)} {cat : FCCatalog} {tL tR : RSTree n} {H : List (Fin n)}
    (hv : RSValid T (.node lo mid hi bL bR ov cat tL tR) lo hi H)
    {a : ℝ} {pos : ℕ} {wStar : Fin n}
    (hpos : IsDecSplit cat.vals a pos)
    (hwH : wStar ∈ H)
    (hwMax : ∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar) :
    ∃ HR, RSValid T tR (mid + 1) hi HR ∧
      (stepRight tR cat bR a pos wStar).time ≤ 2 ∧
      IsDecSplit tR.cat.vals a (stepRight tR cat bR a pos wStar).ret.1 ∧
      (stepRight tR cat bR a pos wStar).ret.2 ∈ HR ∧
      ∀ w ∈ HR, T.y w - a * T.x w ≤
        T.y (stepRight tR cat bR a pos wStar).ret.2 -
          a * T.x (stepRight tR cat bR a pos wStar).ret.2 := by
  rcases hv with ⟨_, _, _, _, _, hcH, _, _, hdom, hfc, HL, HR, _, hvR, _, _, hdR0,
    _, hpartR, _, _, hdRsub, hHsub⟩
  obtain ⟨posR, hposR, hloR, hhiR, hbndR⟩ := hfc.2.2.2.2.2.2.2 a pos hpos
  have htr := fcTransfer_spec tR.cat a hposR hloR hhiR hbndR
  have hbasR := T.rsValid_basic hvR
  have hownR : IsDecSplit (T.computeSlopes tR.ownVerts).ret a (tR.cat.getOwn posR) :=
    hbasR.2.2.2.2.2.2.2.1 a posR hposR
  have hcsR := (T.computeSlopes_spec tR.ownVerts hbasR.2.2.2.2.2.1).2.2.2 a (tR.cat.getOwn posR)
    bR hownR
  set vDR := tR.ownVerts.getD (tR.cat.getOwn posR) bR
  refine ⟨HR, hvR, ?_, ?_, ?_, ?_⟩
  · simp only [stepRight, TimeM.time_bind, TimeM.time_pure]; omega
  · simp only [stepRight, TimeM.ret_bind, TimeM.ret_pure, htr.2]; exact hposR
  · simp only [stepRight, TimeM.ret_bind, TimeM.ret_pure, htr.2]
    split_ifs with hge
    · exact (hHsub wStar hwH).2 hge
    · exact hdRsub vDR hcsR.2.1
  · intro w hw_HR
    simp only [stepRight, TimeM.ret_bind, TimeM.ret_pure, htr.2]
    split_ifs with hge
    · have hw_bnd := hbasR.2.2.2.2.2.2.2.2.1 w hw_HR
      have hdom_all := (hdom a (T.y wStar - a * T.x wStar)).2
        (fun u hu ↦ by linarith [hwMax u hu]) w (by omega) hw_bnd.2
      linarith
    · have hlt : wStar < bR := lt_of_not_ge hge
      rcases le_or_gt w bR with hwb | hbw
      · exact hcsR.2.2 w ((hpartR w hw_HR).2 hwb)
      · have hbR_ov : bR ∈ tR.ownVerts.toList := by
          obtain ⟨h0, heq⟩ := hdR0
          rw [← heq]; exact Array.mem_def.mp (Array.getElem_mem (by omega))
        have hbR_HR : bR ∈ HR := hdRsub bR hbR_ov
        have hbR_H : bR ∈ H := (hpartR bR hbR_HR).1 le_rfl
        have hw_H : w ∈ H := (hpartR w hw_HR).1 (le_of_lt hbw)
        have h1 := (T.concave_between_ge hcH hwH hbR_H hw_H hlt hbw a).2 (hwMax w hw_H)
        exact le_trans h1 (hcsR.2.2 bR hbR_ov)

/-- Find the leftmost vertex in `t`'s interval `[lo, hi]` satisfying `aboveLine` in `O(depth)`. -/
noncomputable def firstIn (T : Terrain n) (a b : ℝ) (strict : Bool) :
    RSTree n → ℕ → Fin n → TimeM ℕ (Option (Fin n))
  | .leaf lo hlo _ _, _, _ =>
      TimeM.tick 1 >>= fun _ ↦
        let v : Fin n := ⟨lo, hlo⟩
        pure (if T.isAboveLine a b strict v then some v else none)
  | .node _ _ _ bL bR _ cat tL tR, pos, wStar =>
      TimeM.tick 1 >>= fun _ ↦
        if T.isAboveLine a b strict wStar then
          stepLeft tL cat bL a pos wStar >>= fun pL ↦
            if T.isAboveLine a b strict pL.2 then
              T.firstIn a b strict tL pL.1 pL.2
            else
              stepRight tR cat bR a pos wStar >>= fun pR ↦
                T.firstIn a b strict tR pR.1 pR.2
        else
          pure none

private theorem aboveLine_iff_max (T : Terrain n) {lo hi : ℕ} {H : List (Fin n)} {t : RSTree n}
    (hv : RSValid T t lo hi H) {a b : ℝ} {strict : Bool} {wStar : Fin n}
    (hwH : wStar ∈ H) (hwMax : ∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar) :
    (∃ j : Fin n, lo ≤ j.1 ∧ j.1 ≤ hi ∧ T.aboveLine a b strict j) ↔
      T.aboveLine a b strict wStar := by
  have hbas := T.rsValid_basic hv
  constructor
  · rintro ⟨j, hj1, hj2, hjab⟩
    have hdom := (hbas.2.2.2.2.2.2.2.2.2 a (T.y wStar - a * T.x wStar)).2
      (fun u hu ↦ by linarith [hwMax u hu]) j hj1 hj2
    cases strict <;> simp only [aboveLine, Bool.false_eq_true, ↓reduceIte] at hjab ⊢ <;> linarith
  · intro hwab
    exact ⟨wStar, (hbas.2.2.2.2.2.2.2.2.1 wStar hwH).1,
      (hbas.2.2.2.2.2.2.2.2.1 wStar hwH).2, hwab⟩

private theorem firstIn_spec (T : Terrain n) (a b : ℝ) (strict : Bool) :
    ∀ (t : RSTree n) (lo hi : ℕ) (H : List (Fin n)) (pos : ℕ) (wStar : Fin n),
      RSValid T t lo hi H →
      IsDecSplit t.cat.vals a pos →
      wStar ∈ H →
      (∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar) →
      let res := T.firstIn a b strict t pos wStar
      (res.ret = none → res.time ≤ 1) ∧
      res.time ≤ 5 * t.depth + 1 ∧
      (match res.ret with
        | none => ∀ j : Fin n, lo ≤ j.1 → j.1 ≤ hi → ¬ T.aboveLine a b strict j
        | some v => lo ≤ v.1 ∧ v.1 ≤ hi ∧ T.aboveLine a b strict v ∧
            ∀ j : Fin n, lo ≤ j.1 → j < v → ¬ T.aboveLine a b strict j) := by
  intro t
  induction t with
  | leaf l hl ov cat =>
    intro lo hi H pos wStar hv _ _ _
    dsimp only
    rcases hv with ⟨hl_eq, hh_eq, _, hH, _, _⟩
    subst lo hi hH
    simp only [firstIn, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
      TimeM.ret_pure, RSTree.depth_leaf]
    by_cases hab : T.isAboveLine a b strict ⟨l, hl⟩ = true
    · simp only [hab, ↓reduceIte]
      refine ⟨by simp, by omega, le_rfl, le_rfl, (T.isAboveLine_eq_true ..).mp hab,
        fun j hj1 hj2 ↦ by change j.1 < l at hj2; omega⟩
    · simp only [Bool.eq_false_iff.mpr hab, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ ↦ by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
      have hj : j = ⟨l, hl⟩ := by ext; simp only; omega
      rw [hj]; exact (T.isAboveLine_eq_false ..).mp (Bool.eq_false_iff.mpr hab)
  | node l m h bL bR ov cat tL tR ihL ihR =>
    intro lo hi H pos wStar hv hpos hwH hwMax
    dsimp only
    have hbas := T.rsValid_basic hv
    rcases hbas with ⟨hl_eq, hh_eq, _, _, _, _, _, _, _, _⟩
    simp only [RSTree.lo_node, RSTree.hi_node] at hl_eq hh_eq
    subst hl_eq hh_eq
    have hlo_m : l ≤ m := hv.2.2.1
    have hm_hi : m < h := hv.2.2.2.1
    simp only [firstIn, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, RSTree.depth_node]
    by_cases hwab : T.isAboveLine a b strict wStar = true
    · simp only [hwab, ↓reduceIte]
      obtain ⟨HL, hvL, htL, hposL, hwL_H, hwL_max⟩ := T.stepLeft_spec hv hpos hwH hwMax
      set pL := (stepLeft tL cat bL a pos wStar).ret
      by_cases hLab : T.isAboveLine a b strict pL.2 = true
      · simp only [show (stepLeft tL cat bL a pos wStar).ret = pL from rfl, hLab, ↓reduceIte,
          TimeM.time_bind, TimeM.ret_bind]
        have hrec := ihL l m HL pL.1 pL.2 hvL hposL hwL_H hwL_max
        dsimp only at hrec
        have hex : ∃ j : Fin n, l ≤ j.1 ∧ j.1 ≤ m ∧ T.aboveLine a b strict j :=
          (T.aboveLine_iff_max hvL hwL_H hwL_max).mpr ((T.isAboveLine_eq_true ..).mp hLab)
        cases hres : (T.firstIn a b strict tL pL.1 pL.2).ret with
        | none =>
          rw [hres] at hrec
          obtain ⟨j, hj1, hj2, hjab⟩ := hex
          exact absurd hjab (hrec.2.2 j hj1 hj2)
        | some v =>
          rw [hres] at hrec
          refine ⟨by simp, by have := hrec.2.1; omega, hrec.2.2.1, by omega, hrec.2.2.2.2.1,
            hrec.2.2.2.2.2⟩
      · simp only [show (stepLeft tL cat bL a pos wStar).ret = pL from rfl,
          Bool.eq_false_iff.mpr hLab, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
          TimeM.ret_bind]
        obtain ⟨HR, hvR, htR, hposR, hwR_H, hwR_max⟩ := T.stepRight_spec hv hpos hwH hwMax
        set pR := (stepRight tR cat bR a pos wStar).ret
        have hnoL : ∀ j : Fin n, l ≤ j.1 → j.1 ≤ m → ¬ T.aboveLine a b strict j := by
          intro j hj1 hj2 hjab
          have := (T.aboveLine_iff_max hvL hwL_H hwL_max).mp ⟨j, hj1, hj2, hjab⟩
          exact (T.isAboveLine_eq_false ..).mp (Bool.eq_false_iff.mpr hLab) this
        have hrec := ihR (m + 1) h HR pR.1 pR.2 hvR hposR hwR_H hwR_max
        dsimp only at hrec
        cases hres : (T.firstIn a b strict tR pR.1 pR.2).ret with
        | none =>
          rw [hres] at hrec
          obtain ⟨j, hj1, hj2, hjab⟩ :=
            (T.aboveLine_iff_max hv hwH hwMax).mpr ((T.isAboveLine_eq_true ..).mp hwab)
          by_cases hjm : j.1 ≤ m
          · exact absurd hjab (hnoL j hj1 hjm)
          · exact absurd hjab (hrec.2.2 j (by omega) hj2)
        | some v =>
          rw [hres] at hrec
          refine ⟨by simp, by have := hrec.2.1; omega, by omega, hrec.2.2.2.1,
            hrec.2.2.2.2.1, fun j hj1 hjv ↦ ?_⟩
          by_cases hjm : j.1 ≤ m
          · exact hnoL j hj1 hjm
          · exact hrec.2.2.2.2.2 j (by omega) hjv
    · simp only [Bool.eq_false_iff.mpr hwab, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure,
        TimeM.ret_pure]
      refine ⟨fun _ ↦ le_rfl, by omega, fun j hj1 hj2 hjab ↦ ?_⟩
      have := (T.aboveLine_iff_max hv hwH hwMax).mp ⟨j, hj1, hj2, hjab⟩
      exact (T.isAboveLine_eq_false ..).mp (Bool.eq_false_iff.mpr hwab) this

/-- Find the leftmost vertex `j ∈ [lo, hi]` with `loBound ≤ j.1` satisfying `aboveLine` in
`O(depth)` time. -/
noncomputable def firstFrom (T : Terrain n) (a b : ℝ) (strict : Bool) (loBound : ℕ) :
    RSTree n → ℕ → Fin n → TimeM ℕ (Option (Fin n))
  | t, pos, wStar =>
      TimeM.tick 1 >>= fun _ ↦
        if loBound ≤ t.lo then
          T.firstIn a b strict t pos wStar
        else if t.hi < loBound then
          pure none
        else
          match t with
          | .leaf _ _ _ _ => pure none
          | .node _ mid _ bL bR _ cat tL tR =>
              if loBound ≤ mid then
                stepLeft tL cat bL a pos wStar >>= fun pL ↦
                  T.firstFrom a b strict loBound tL pL.1 pL.2 >>= fun rL ↦
                    match rL with
                    | some v => pure (some v)
                    | none =>
                        stepRight tR cat bR a pos wStar >>= fun pR ↦
                          T.firstIn a b strict tR pR.1 pR.2
              else
                stepRight tR cat bR a pos wStar >>= fun pR ↦
                  T.firstFrom a b strict loBound tR pR.1 pR.2

private theorem firstFrom_spec (T : Terrain n) (a b : ℝ) (strict : Bool) (loBound : ℕ) :
    ∀ (t : RSTree n) (lo hi : ℕ) (H : List (Fin n)) (pos : ℕ) (wStar : Fin n),
      RSValid T t lo hi H →
      IsDecSplit t.cat.vals a pos →
      wStar ∈ H →
      (∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar) →
      let res := T.firstFrom a b strict loBound t pos wStar
      (res.ret = none → res.time ≤ 6 * t.depth + 2) ∧
      res.time ≤ 12 * t.depth + 2 ∧
      (match res.ret with
        | none => ∀ j : Fin n, max lo loBound ≤ j.1 → j.1 ≤ hi → ¬ T.aboveLine a b strict j
        | some v => max lo loBound ≤ v.1 ∧ v.1 ≤ hi ∧ T.aboveLine a b strict v ∧
            ∀ j : Fin n, max lo loBound ≤ j.1 → j < v → ¬ T.aboveLine a b strict j) := by
  intro t
  induction t with
  | leaf l hl ov cat =>
    intro lo hi H pos wStar hv hpos hwH hwMax
    dsimp only
    rcases hv with ⟨hl_eq, hh_eq, hhi, hH, hcO, hfc⟩
    subst lo hi hH
    have hv' : RSValid T (.leaf l hl ov cat) l l [⟨l, hl⟩] := ⟨rfl, rfl, hhi, rfl, hcO, hfc⟩
    unfold firstFrom
    simp only [RSTree.lo_leaf, RSTree.hi_leaf, RSTree.depth_leaf, TimeM.time_bind,
      TimeM.time_tick, TimeM.ret_bind]
    by_cases h1 : loBound ≤ l
    · simp only [h1, ↓reduceIte]
      have hfi := T.firstIn_spec a b strict (.leaf l hl ov cat) l l [⟨l, hl⟩] pos wStar
        hv' hpos hwH hwMax
      dsimp only at hfi
      simp only [RSTree.depth_leaf] at hfi
      cases hres : (T.firstIn a b strict (.leaf l hl ov cat) pos wStar).ret with
      | none =>
        rw [hres] at hfi
        exact ⟨fun _ ↦ by have := hfi.1 rfl; omega, by have := hfi.2.1; omega,
          fun j hj1 hj2 ↦ hfi.2.2 j (by omega) hj2⟩
      | some v =>
        rw [hres] at hfi
        exact ⟨by simp, by have := hfi.2.1; omega, by omega, hfi.2.2.2.1, hfi.2.2.2.2.1,
          fun j hj1 hjv ↦ hfi.2.2.2.2.2 j (by omega) hjv⟩
    · have h2 : l < loBound := lt_of_not_ge h1
      simp only [h1, h2, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      exact ⟨fun _ ↦ by omega, by omega, fun j hj1 hj2 ↦ by omega⟩
  | node l m h bL bR ov cat tL tR ihL ihR =>
    intro lo hi H pos wStar hv hpos hwH hwMax
    dsimp only
    have hbas := T.rsValid_basic hv
    rcases hbas with ⟨hl_eq, hh_eq, _, _, _, _, _, _, _, _⟩
    simp only [RSTree.lo_node, RSTree.hi_node] at hl_eq hh_eq
    subst hl_eq hh_eq
    have hlo_m : l ≤ m := hv.2.2.1
    have hm_hi : m < h := hv.2.2.2.1
    unfold firstFrom
    simp only [RSTree.lo_node, RSTree.hi_node, RSTree.depth_node, TimeM.time_bind,
      TimeM.time_tick, TimeM.ret_bind]
    by_cases h1 : loBound ≤ l
    · simp only [h1, ↓reduceIte]
      have hfi := T.firstIn_spec a b strict (.node l m h bL bR ov cat tL tR) l h H pos wStar
        hv hpos hwH hwMax
      dsimp only at hfi
      simp only [RSTree.depth_node] at hfi
      cases hres : (T.firstIn a b strict (.node l m h bL bR ov cat tL tR) pos wStar).ret with
      | none =>
        rw [hres] at hfi
        exact ⟨fun _ ↦ by have := hfi.1 rfl; omega, by have := hfi.2.1; omega,
          fun j hj1 hj2 ↦ hfi.2.2 j (by omega) hj2⟩
      | some v =>
        rw [hres] at hfi
        exact ⟨by simp, by have := hfi.2.1; omega, by omega, hfi.2.2.2.1, hfi.2.2.2.2.1,
          fun j hj1 hjv ↦ hfi.2.2.2.2.2 j (by omega) hjv⟩
    · by_cases h2 : h < loBound
      · simp only [h1, h2, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        exact ⟨fun _ ↦ by omega, by omega, fun j hj1 hj2 ↦ by omega⟩
      · by_cases h3 : loBound ≤ m
        · simp only [h1, h2, h3, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          obtain ⟨HL, hvL, htL, hposL, hwL_H, hwL_max⟩ := T.stepLeft_spec hv hpos hwH hwMax
          set pL := (stepLeft tL cat bL a pos wStar).ret
          have hrecL := ihL l m HL pL.1 pL.2 hvL hposL hwL_H hwL_max
          dsimp only at hrecL
          cases hresL : (T.firstFrom a b strict loBound tL pL.1 pL.2).ret with
          | some v =>
            rw [hresL] at hrecL
            simp only [TimeM.time_pure, TimeM.ret_pure]
            refine ⟨by simp, by have := hrecL.2.1; omega, by omega, by omega, hrecL.2.2.2.2.1,
              fun j hj1 hjv ↦ hrecL.2.2.2.2.2 j (by omega) hjv⟩
          | none =>
            rw [hresL] at hrecL
            simp only [TimeM.time_bind, TimeM.ret_bind]
            obtain ⟨HR, hvR, htR, hposR, hwR_H, hwR_max⟩ := T.stepRight_spec hv hpos hwH hwMax
            set pR := (stepRight tR cat bR a pos wStar).ret
            have hfiR := T.firstIn_spec a b strict tR (m + 1) h HR pR.1 pR.2 hvR hposR hwR_H hwR_max
            dsimp only at hfiR
            have ht_noneL := hrecL.1 rfl
            cases hresR : (T.firstIn a b strict tR pR.1 pR.2).ret with
            | none =>
              rw [hresR] at hfiR
              have ht_noneR := hfiR.1 rfl
              refine ⟨fun _ ↦ by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
              by_cases hjm : j.1 ≤ m
              · exact hrecL.2.2 j (by omega) hjm
              · exact hfiR.2.2 j (by omega) hj2
            | some v =>
              rw [hresR] at hfiR
              refine ⟨by simp, by have := hfiR.2.1; omega, by omega, hfiR.2.2.2.1, hfiR.2.2.2.2.1,
                fun j hj1 hjv ↦ ?_⟩
              by_cases hjm : j.1 ≤ m
              · exact hrecL.2.2 j (by omega) hjm
              · exact hfiR.2.2.2.2.2 j (by omega) hjv
        · simp only [h1, h2, h3, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          obtain ⟨HR, hvR, htR, hposR, hwR_H, hwR_max⟩ := T.stepRight_spec hv hpos hwH hwMax
          set pR := (stepRight tR cat bR a pos wStar).ret
          have hrecR := ihR (m + 1) h HR pR.1 pR.2 hvR hposR hwR_H hwR_max
          dsimp only at hrecR
          cases hresR : (T.firstFrom a b strict loBound tR pR.1 pR.2).ret with
          | none =>
            rw [hresR] at hrecR
            exact ⟨fun _ ↦ by have := hrecR.1 rfl; omega, by have := hrecR.2.1; omega,
              fun j hj1 hj2 ↦ hrecR.2.2 j (by omega) hj2⟩
          | some v =>
            rw [hresR] at hrecR
            exact ⟨by simp, by have := hrecR.2.1; omega, by omega, hrecR.2.2.2.1, hrecR.2.2.2.2.1,
              fun j hj1 hjv ↦ hrecR.2.2.2.2.2 j (by omega) hjv⟩

/-! ### Top-Level `RayShooter` Construction and Bidirectional `O(log n)` Queries -/

/-- Build a single-direction fractional-cascaded `RSTree` on `T` in `O(n)` time and `O(n)` space. -/
noncomputable def buildRSTree (T : Terrain n) : TimeM ℕ (RSTree n) :=
  T.buildHullSegTree 0 (n - 1) (Nat.zero_le _) (by have := T.hn; omega) >>= fun res ↦
    res.2.toListM >>= fun rootHull ↦
      T.attachFC rootHull.toArray res.1

private theorem buildRSTree_spec (T : Terrain n) :
    (T.buildRSTree).time ≤ 1200 * n ∧
    (T.buildRSTree).ret.space ≤ 7 * n ∧
    (T.buildRSTree).ret.depth ≤ Nat.clog 2 n ∧
    (T.buildRSTree).ret.cat.entries.size ≤ 2 * n ∧
    ∃ H, RSValid T (T.buildRSTree).ret 0 (n - 1) H ∧
      (T.buildRSTree).ret.ownVerts.toList = H := by
  have hn := T.hn
  have h1 := T.buildHullSegTree_spec_aux (n - 1) 0 (n - 1) (Nat.zero_le _) (by omega) rfl
  dsimp only at h1
  set res := T.buildHullSegTree 0 (n - 1) (Nat.zero_le _) (by omega)
  obtain ⟨ht1, hv1, hr1, hed1, hnd1, hdp1⟩ := h1
  have htm := HullTree.toListM_spec res.ret.2
  have hb1 := T.rawHullValid_basic hr1
  have hc_arr : IsConcaveHull T res.ret.2.toListM.ret.toArray.toList := by
    simpa [htm.2] using hb1.2.2.1
  have h2 := T.attachFC_spec res.ret.1 res.ret.2.toListM.ret.toArray 0 (n - 1)
    res.ret.2.toList hr1 hc_arr
  dsimp only at h2
  have hlen_le : res.ret.2.toList.length ≤ n := by
    have := pairwise_lt_fin_length_le (HullTree.toList_pairwise_lt hv1) hb1.2.2.2.1
    omega
  have hS_eq : (res.ret.2.toListM.ret.toArray.size - 1) + res.ret.1.rawEdges = n - 1 := by
    simp only [List.size_toArray, htm.2]; omega
  simp only [buildRSTree, TimeM.time_bind, TimeM.ret_bind]
  refine ⟨?_, ?_, ?_, ?_, res.ret.2.toList, h2.2.2.2.2.2.2, ?_⟩
  · change res.time + (res.ret.2.toListM.time +
      (T.attachFC res.ret.2.toListM.ret.toArray res.ret.1).time) ≤ _
    have := h2.1; omega
  · change (T.attachFC res.ret.2.toListM.ret.toArray res.ret.1).ret.space ≤ _
    simp only [RSTree.space]
    have := h2.2.1; have := h2.2.2.1; have := h2.2.2.2.1; omega
  · change (T.attachFC res.ret.2.toListM.ret.toArray res.ret.1).ret.depth ≤ _
    rw [h2.2.2.2.2.1]; simpa [show n - 1 + 1 = n by omega] using hdp1
  · change (T.attachFC res.ret.2.toListM.ret.toArray res.ret.1).ret.cat.entries.size ≤ _
    have := h2.2.1; omega
  · change (T.attachFC res.ret.2.toListM.ret.toArray res.ret.1).ret.ownVerts.toList = _
    rw [h2.2.2.2.2.2.1]; simp [htm.2]

/-- Validity of a `RayShooter` with respect to terrain `T`. -/
@[expose]
def ValidRayShooter (T : Terrain n) (rs : RayShooter n) : Prop :=
  rs.space ≤ 14 * n ∧
  rs.fwd.depth ≤ Nat.clog 2 n ∧
  rs.rev.depth ≤ Nat.clog 2 n ∧
  rs.fwd.cat.entries.size ≤ 2 * n ∧
  rs.rev.cat.entries.size ≤ 2 * n ∧
  (∃ H, RSValid T rs.fwd 0 (n - 1) H ∧ rs.fwd.ownVerts.toList = H) ∧
  (∃ H, RSValid T.reflect rs.rev 0 (n - 1) H ∧ rs.rev.ownVerts.toList = H)

/-- Build the bidirectional `O(n)`-time, `O(n)`-space `RayShooter` for terrain `T`. -/
noncomputable def buildRayShooter (T : Terrain n) : TimeM ℕ (RayShooter n) :=
  T.buildRSTree >>= fun fwd ↦
    T.reflect.buildRSTree >>= fun rev ↦
      pure { fwd := fwd, rev := rev }

theorem buildRayShooter_spec (T : Terrain n) :
    (T.buildRayShooter).time ≤ 2400 * n ∧ T.ValidRayShooter (T.buildRayShooter).ret := by
  have h1 := T.buildRSTree_spec
  have h2 := T.reflect.buildRSTree_spec
  simp only [buildRayShooter, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure,
    ValidRayShooter, RayShooter.space]
  exact ⟨by omega, by omega, h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2⟩

/-- Query the leftmost vertex `v` with `loBound ≤ v.1` above `y = a * x + b` on an `RSTree`. -/
noncomputable def firstAboveTree (T : Terrain n) (t : RSTree n) (loBound : ℕ)
    (a b : ℝ) (strict : Bool) : TimeM ℕ (Option (Fin n)) :=
  fcBinarySearch t.cat a >>= fun pos ↦
    let idx := t.cat.getOwn pos
    let wStar := t.ownVerts.getD idx T.firstIdx
    T.firstFrom a b strict loBound t pos wStar

private theorem firstAboveTree_spec (T : Terrain n) {t : RSTree n} {H : List (Fin n)}
    (hv : RSValid T t 0 (n - 1) H) (hov : t.ownVerts.toList = H)
    (hdp : t.depth ≤ Nat.clog 2 n) (hcat : t.cat.entries.size ≤ 2 * n)
    (loBound : ℕ) (a b : ℝ) (strict : Bool) :
    let res := T.firstAboveTree t loBound a b strict
    res.time ≤ 13 * Nat.clog 2 n + 4 ∧
    (match res.ret with
      | none => ∀ j : Fin n, loBound ≤ j.1 → ¬ T.aboveLine a b strict j
      | some v => loBound ≤ v.1 ∧ T.aboveLine a b strict v ∧
          ∀ j : Fin n, loBound ≤ j.1 → j < v → ¬ T.aboveLine a b strict j) := by
  have hn := T.hn
  have hbas := T.rsValid_basic hv
  have hbs := fcBinarySearch_spec t.cat hbas.2.2.2.2.2.2.1 a
  set pos := (fcBinarySearch t.cat a).ret
  have hown := hbas.2.2.2.2.2.2.2.1 a pos hbs.2
  have hcs := (T.computeSlopes_spec t.ownVerts hbas.2.2.2.2.2.1).2.2.2 a (t.cat.getOwn pos)
    T.firstIdx hown
  set wStar := t.ownVerts.getD (t.cat.getOwn pos) T.firstIdx
  have hwH : wStar ∈ H := hov ▸ hcs.2.1
  have hwMax : ∀ v ∈ H, T.y v - a * T.x v ≤ T.y wStar - a * T.x wStar := fun v hv' ↦
    hcs.2.2 v (hov ▸ hv')
  have hff := T.firstFrom_spec a b strict loBound t 0 (n - 1) H pos wStar hv hbs.2 hwH hwMax
  dsimp only at hff
  have hclog_cat : Nat.clog 2 (t.cat.entries.size + 1) ≤ Nat.clog 2 n + 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide), Nat.pow_add]
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    omega
  simp only [firstAboveTree, TimeM.time_bind, TimeM.ret_bind]
  refine ⟨?_, ?_⟩
  · change (fcBinarySearch t.cat a).time + (T.firstFrom a b strict loBound t pos wStar).time ≤ _
    have := hbs.1; have := hff.2.1; omega
  · cases hres : (T.firstFrom a b strict loBound t pos wStar).ret with
    | none =>
      rw [hres] at hff
      exact fun j hj ↦ hff.2.2 j (by omega) (by omega)
    | some v =>
      rw [hres] at hff
      exact ⟨by omega, hff.2.2.2.2.1, fun j hj hjv ↦ hff.2.2.2.2.2 j (by omega) hjv⟩

/-- Query the leftmost vertex `v` with `loBound ≤ v.1` above `y = a * x + b` in `O(log n)`. -/
noncomputable def firstAboveFrom (T : Terrain n) (rs : RayShooter n) (loBound : ℕ)
    (a b : ℝ) (strict : Bool) : TimeM ℕ (Option (Fin n)) :=
  T.firstAboveTree rs.fwd loBound a b strict

theorem firstAboveFrom_spec (T : Terrain n) {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (loBound : ℕ) (a b : ℝ) (strict : Bool) :
    let res := T.firstAboveFrom rs loBound a b strict
    res.time ≤ 13 * Nat.clog 2 n + 4 ∧
    (match res.ret with
      | none => ∀ j : Fin n, loBound ≤ j.1 → ¬ T.aboveLine a b strict j
      | some v => loBound ≤ v.1 ∧ T.aboveLine a b strict v ∧
          ∀ j : Fin n, loBound ≤ j.1 → j < v → ¬ T.aboveLine a b strict j) := by
  obtain ⟨_, hdp, _, hcat, _, ⟨H, hv, hov⟩, _⟩ := hrs
  exact T.firstAboveTree_spec hv hov hdp hcat loBound a b strict

/-- Query the rightmost vertex `v` with `v.1 ≤ hiBound` above `y = a * x + b` in `O(log n)`. -/
noncomputable def lastAboveUpTo (T : Terrain n) (rs : RayShooter n) (hiBound : ℕ)
    (a b : ℝ) (strict : Bool) : TimeM ℕ (Option (Fin n)) :=
  T.reflect.firstAboveTree rs.rev (n - 1 - hiBound) (-a) b strict >>= fun opt ↦
    pure (opt.map Fin.rev)

theorem lastAboveUpTo_spec (T : Terrain n) {rs : RayShooter n} (hrs : T.ValidRayShooter rs)
    (hiBound : ℕ) (hhi : hiBound < n) (a b : ℝ) (strict : Bool) :
    let res := T.lastAboveUpTo rs hiBound a b strict
    res.time ≤ 13 * Nat.clog 2 n + 4 ∧
    (match res.ret with
      | none => ∀ j : Fin n, j.1 ≤ hiBound → ¬ T.aboveLine a b strict j
      | some v => v.1 ≤ hiBound ∧ T.aboveLine a b strict v ∧
          ∀ j : Fin n, j.1 ≤ hiBound → v < j → ¬ T.aboveLine a b strict j) := by
  obtain ⟨_, _, hdp, _, hcat, _, ⟨H, hv, hov⟩⟩ := hrs
  have hspec := T.reflect.firstAboveTree_spec hv hov hdp hcat (n - 1 - hiBound) (-a) b strict
  dsimp only at hspec
  have hab_iff : ∀ u : Fin n,
      T.reflect.aboveLine (-a) b strict u ↔ T.aboveLine a b strict u.rev := by
    intro u
    cases strict <;> simp [aboveLine, T.reflect_x, T.reflect_y]
  simp only [lastAboveUpTo, TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨by have := hspec.1; omega, ?_⟩
  cases hres : (T.reflect.firstAboveTree rs.rev (n - 1 - hiBound) (-a) b strict).ret with
  | none =>
    rw [hres] at hspec
    intro j hj
    have h1 := hspec.2 j.rev (by simp [Fin.val_rev]; omega)
    simpa [hab_iff j.rev] using h1
  | some u =>
    rw [hres] at hspec
    simp only [Option.map_some]
    refine ⟨by simp [Fin.val_rev]; omega, (hab_iff u).mp hspec.2.2.1, fun j hj hlt ↦ ?_⟩
    have h1 := hspec.2.2.2 j.rev (by simp [Fin.val_rev]; omega)
      (by simpa using Fin.rev_lt_rev.mpr hlt)
    simpa [hab_iff j.rev] using h1


end Terrain

end Papers.arxiv_2301_05049
