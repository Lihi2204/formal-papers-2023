module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2302_06776.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segments, Regions, $C$-Oriented Paths, and Problem Instances

This module defines $C$-oriented line segments, parametric closed sub-intervals, rays, lines,
pass-through semi-slabs `PT(a)`, single-turn regions `ψ(a, c_j)`, two-turn regions `Δ_a`,
$C$-oriented polygonal paths, minimum-link tours, input instances `ProblemInstance`, link distances
`l(e_i)`, and maximal reachable interval families `I(e_i, c_j)`, `I^+(e_i, c_j)`, and `δ(b)` from
Sections 1–3 of Geva–Katz–Mitchell–Packer (`arXiv:2302.06776`,
`main.tex`).

## Main definitions

* `OrientedSegment`, `SubInterval`: $C$-oriented segments in `Plane` and parametric sub-intervals.
* `Ray`, `Line`, `PT`, `psi`, `deltaRegion`: Geometric reachable regions (`main.tex:133-141`,
  `main.tex:486`).
* `Link`, `COrientedPath`, `PathPos`, `VisitsInOrder`, `IsTour`, `IsMinLinkTour`: $C$-oriented
  polygonal paths and minimum-link tours (`main.tex:110-113`).
* `ProblemInstance`, `ReachableIn`, `minLinkDist`, `IMax`, `IPlusMax`, `deltaSet`: Problem inputs,
  link distance `l(e_i)`, and maximal reachable intervals (`main.tex:129-141`).
-/

public section

namespace Papers.arxiv_2302_06776

/-- A `C`-oriented line segment in `Plane` parameterized as `{base + t • dir | 0 ≤ t ≤ len}`
(`main.tex:111`). Allowing `len = 0` also accommodates the start and target points `e_0 = {s}` and
`e_{n+1} = {t}`. -/
@[ext]
public structure OrientedSegment (C : OrientationSet) where
  /-- Base endpoint of the segment. -/
  base : Plane
  /-- Unit direction vector of the segment in `C`. -/
  dir : Plane
  /-- Length of the segment. -/
  len : ℝ
  /-- The segment's orientation belongs to `C`. -/
  dir_mem : dir ∈ C.dirs
  /-- Nonnegativity of segment length. -/
  len_nonneg : 0 ≤ len

namespace OrientedSegment

variable {C : OrientationSet}

/-- Point at parameter `t` along segment `e`. -/
@[expose]
public def point (e : OrientedSegment C) (t : ℝ) : Plane :=
  e.base + t • e.dir

/-- Coordinate-free formula for `e.point t`. -/
public theorem point_eq_add_smul (e : OrientedSegment C) (t : ℝ) :
    e.point t = e.base + t • e.dir := by rfl

/-- The underlying point set of `e` as a Mathlib closed `segment ℝ`. -/
public def toSet (e : OrientedSegment C) : Set Plane :=
  segment ℝ e.base (e.base + e.len • e.dir)

/-- Parametric membership characterization of `e.toSet`. -/
public theorem mem_toSet_iff (e : OrientedSegment C) {p : Plane} :
    p ∈ e.toSet ↔ ∃ t ∈ Set.Icc (0 : ℝ) e.len, p = e.point t := by
  unfold toSet point
  rw [segment_eq_image]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨s * e.len, ⟨mul_nonneg hs0 e.len_nonneg, by nlinarith [e.len_nonneg]⟩, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨t, ⟨ht0, htl⟩, rfl⟩
    by_cases hL : e.len = 0
    · have ht : t = 0 := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [ht, hL]
    · have hLpos : 0 < e.len := lt_of_le_of_ne e.len_nonneg (Ne.symm hL)
      refine ⟨t / e.len, ⟨div_nonneg ht0 (le_of_lt hLpos), (div_le_one hLpos).2 htl⟩, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hL]
      ring

/-- Injectivity of `e.point` (since `e.dir` is a unit vector). -/
public theorem point_injective (e : OrientedSegment C) : Function.Injective e.point := by
  intro t₁ t₂ h
  have hd : (t₁ - t₂) • e.dir = 0 := by
    have : e.base + t₁ • e.dir - (e.base + t₂ • e.dir) = 0 := sub_eq_zero.2 h
    simpa [sub_smul, add_sub_add_left_eq_sub] using this
  have hne : e.dir ≠ 0 := C.ne_zero_of_mem e.dir_mem
  have := (smul_eq_zero.1 hd).resolve_right hne
  linarith

/-- Recovering the parameter `t` from `e.point t` via `dot2`. -/
public theorem dot2_point_sub (e : OrientedSegment C) (t : ℝ) :
    dot2 e.dir (e.point t - e.base) = t := by
  simp only [point, add_sub_cancel_left, dot2_smul_right,
    dot2_self_of_norm_one (C.unit_mem e.dir e.dir_mem), mul_one]

/-- Every segment is nonempty (contains `e.base`). -/
public theorem base_mem_toSet (e : OrientedSegment C) : e.base ∈ e.toSet :=
  (e.mem_toSet_iff).2 ⟨0, ⟨le_rfl, e.len_nonneg⟩, by simp [point]⟩

/-- Every segment's point set is convex in `Plane`. -/
public theorem convex_toSet (e : OrientedSegment C) : Convex ℝ e.toSet :=
  convex_segment e.base (e.base + e.len • e.dir)

/-- Degenerate point segment `{p}` used for `e_0 = {s}` and `e_{n+1} = {t}` (`main.tex:179`). -/
public noncomputable def pointSegment (C : OrientationSet) (p : Plane) : OrientedSegment C where
  base := p
  dir := C.cwDir ⟨0, by have := C.two_le_halfCard; omega⟩
  len := 0
  dir_mem := C.cwDir_mem _
  len_nonneg := le_rfl

/-- `pointSegment C p` has underlying point set `{p}`. -/
public theorem toSet_pointSegment (C : OrientationSet) (p : Plane) :
    (pointSegment C p).toSet = {p} := by
  ext q
  rw [mem_toSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht : t = 0 := by simp [pointSegment] at ht1; linarith
    simp [point, pointSegment, ht]
  · rintro rfl
    exact ⟨0, ⟨le_rfl, le_rfl⟩, by simp [point, pointSegment]⟩

end OrientedSegment

/-- A closed sub-interval `[lo, hi] ⊆ [0, L]` parameterizing an interval on a segment of
length `L`. -/
@[ext]
public structure SubInterval (L : ℝ) where
  /-- Left parameter endpoint. -/
  lo : ℝ
  /-- Right parameter endpoint. -/
  hi : ℝ
  /-- `0 ≤ lo`. -/
  lo_nonneg : 0 ≤ lo
  /-- `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi
  /-- `hi ≤ L`. -/
  hi_le : hi ≤ L

namespace SubInterval

/-- The full interval `[0, L]` on a segment of length `L ≥ 0`. -/
public def full {L : ℝ} (hL : 0 ≤ L) : SubInterval L :=
  ⟨0, L, le_rfl, hL, le_rfl⟩

@[simp]
public theorem full_lo {L : ℝ} (hL : 0 ≤ L) : (full hL).lo = 0 := by rfl

@[simp]
public theorem full_hi {L : ℝ} (hL : 0 ≤ L) : (full hL).hi = L := by rfl

/-- The real closed interval `Set.Icc iv.lo iv.hi`. -/
public def toIcc {L : ℝ} (iv : SubInterval L) : Set ℝ :=
  Set.Icc iv.lo iv.hi

/-- The geometric point set of `iv` on an oriented segment `e`. -/
public def toSet {C : OrientationSet} (e : OrientedSegment C) (iv : SubInterval e.len) :
    Set Plane :=
  e.point '' iv.toIcc

/-- Membership in `iv.toSet e`. -/
public theorem mem_toSet_iff {C : OrientationSet} (e : OrientedSegment C)
    (iv : SubInterval e.len) {p : Plane} :
    p ∈ iv.toSet e ↔ ∃ t ∈ Set.Icc iv.lo iv.hi, p = e.point t := by
  simp only [toSet, toIcc, Set.mem_image, eq_comm]

/-- `iv.toSet e` is a subset of `e.toSet`. -/
public theorem toSet_subset {C : OrientationSet} (e : OrientedSegment C)
    (iv : SubInterval e.len) : iv.toSet e ⊆ e.toSet := by
  intro p hp
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := (iv.mem_toSet_iff e).1 hp
  exact (e.mem_toSet_iff).2 ⟨t, ⟨le_trans iv.lo_nonneg ht1, le_trans ht2 iv.hi_le⟩, rfl⟩

/-- Every `SubInterval` is nonempty on `e` (contains `e.point iv.lo`). -/
public theorem point_lo_mem_toSet {C : OrientationSet} (e : OrientedSegment C)
    (iv : SubInterval e.len) : e.point iv.lo ∈ iv.toSet e :=
  (iv.mem_toSet_iff e).2 ⟨iv.lo, ⟨le_rfl, iv.lo_le_hi⟩, rfl⟩

/-- `iv.toSet e` equals Mathlib's `segment ℝ (e.point iv.lo) (e.point iv.hi)`. -/
public theorem toSet_eq_segment {C : OrientationSet} (e : OrientedSegment C)
    (iv : SubInterval e.len) :
    iv.toSet e = segment ℝ (e.point iv.lo) (e.point iv.hi) := by
  ext p
  rw [iv.mem_toSet_iff, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases heq : iv.lo = iv.hi
    · have ht : t = iv.lo := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [ht, heq]
    · have hpos : 0 < iv.hi - iv.lo := lt_of_le_of_ne (sub_nonneg.2 iv.lo_le_hi)
        (fun h ↦ heq (by linarith))
      refine ⟨(t - iv.lo) / (iv.hi - iv.lo),
        ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      ext i
      simp only [OrientedSegment.point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hpos]
      ring
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨(1 - s) * iv.lo + s * iv.hi,
      ⟨by nlinarith [iv.lo_le_hi], by nlinarith [iv.lo_le_hi]⟩, ?_⟩
    ext i
    simp only [OrientedSegment.point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The full interval on `e` has point set `e.toSet`. -/
public theorem full_toSet {C : OrientationSet} (e : OrientedSegment C) :
    (full e.len_nonneg).toSet e = e.toSet := by
  ext p
  rw [mem_toSet_iff, e.mem_toSet_iff]
  rfl

/-- Subset inclusion of sub-intervals matches coordinate bounds. -/
public theorem toSet_subset_iff {C : OrientationSet} (e : OrientedSegment C)
    (iv₁ iv₂ : SubInterval e.len) :
    iv₁.toSet e ⊆ iv₂.toSet e ↔ iv₂.lo ≤ iv₁.lo ∧ iv₁.hi ≤ iv₂.hi := by
  constructor
  · intro hsub
    have hlo : e.point iv₁.lo ∈ iv₂.toSet e := hsub (iv₁.point_lo_mem_toSet e)
    have hhi : e.point iv₁.hi ∈ iv₂.toSet e :=
      hsub ((iv₁.mem_toSet_iff e).2 ⟨iv₁.hi, ⟨iv₁.lo_le_hi, le_rfl⟩, rfl⟩)
    obtain ⟨t₁, ⟨ht1l, _⟩, heq1⟩ := (iv₂.mem_toSet_iff e).1 hlo
    obtain ⟨t₂, ⟨_, ht2h⟩, heq2⟩ := (iv₂.mem_toSet_iff e).1 hhi
    rw [← e.point_injective heq1] at ht1l
    rw [← e.point_injective heq2] at ht2h
    exact ⟨ht1l, ht2h⟩
  · rintro ⟨hlo, hhi⟩ p hp
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := (iv₁.mem_toSet_iff e).1 hp
    exact (iv₂.mem_toSet_iff e).2 ⟨t, ⟨le_trans hlo ht1, le_trans ht2 hhi⟩, rfl⟩

end SubInterval

/-- The ray `Ray(p, c)` emanating from `p` in orientation `c` (`main.tex:133`). -/
public def Ray (p c : Plane) : Set Plane :=
  { q : Plane | ∃ t : ℝ, 0 ≤ t ∧ q = p + t • c }

/-- The line `Line(p, c)` through `p` parallel to `c` (`main.tex:133`). -/
public def Line (p c : Plane) : Set Plane :=
  { q : Plane | ∃ t : ℝ, q = p + t • c }

/-- The pass-through semi-slab `PT(a)` for a set `a ⊆ Plane` and orientation `c`
(`main.tex:137`). -/
public def PT (a : Set Plane) (c : Plane) : Set Plane :=
  { q : Plane | ∃ p ∈ a, q ∈ Ray p c }

/-- The single-turn reachable region `ψ(a, c_j) = ⋃_{q ∈ PT(a)} Ray(q, c_j)`
(`main.tex:138-139`). -/
public def psi (a : Set Plane) (c_a c_j : Plane) : Set Plane :=
  { r : Plane | ∃ q ∈ PT a c_a, r ∈ Ray q c_j }

/-- The region `Δ_a = ψ(a, (-c_a)_{+1}) ∪ ψ(a, (-c_a)_{-1})` of points reachable by passing
through `a` and turning in any orientation `c ≠ -c_a` (`main.tex:486`). -/
public noncomputable def deltaRegion (C : OrientationSet) (a : Set Plane) (c_a : Plane) :
    Set Plane :=
  psi a c_a (C.cwNext (-c_a)) ∪ psi a c_a (C.cwPrev (-c_a))

/-- Membership in `Ray p c`. -/
public theorem mem_Ray_iff {p c q : Plane} :
    q ∈ Ray p c ↔ ∃ t : ℝ, 0 ≤ t ∧ q = p + t • c := by
  simp only [Ray, Set.mem_ofPred_eq]

/-- Membership in `deltaRegion C a c_a`. -/
public theorem mem_deltaRegion_iff {C : OrientationSet} {a : Set Plane} {c_a q : Plane} :
    q ∈ deltaRegion C a c_a ↔
      q ∈ psi a c_a (C.cwNext (-c_a)) ∨ q ∈ psi a c_a (C.cwPrev (-c_a)) := by
  rfl

/-- Membership in `PT a c`. -/
public theorem mem_PT_iff {a : Set Plane} {c q : Plane} :
    q ∈ PT a c ↔ ∃ p ∈ a, ∃ t : ℝ, 0 ≤ t ∧ q = p + t • c := by
  simp only [PT, Ray, Set.mem_ofPred_eq]

/-- Membership in `psi a c_a c_j`. -/
public theorem mem_psi_iff {a : Set Plane} {c_a c_j r : Plane} :
    r ∈ psi a c_a c_j ↔ ∃ p ∈ a, ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ r = p + t₁ • c_a + t₂ • c_j := by
  constructor
  · rintro ⟨q, ⟨p, hp, t₁, ht₁, rfl⟩, t₂, ht₂, rfl⟩
    exact ⟨p, hp, t₁, t₂, ht₁, ht₂, rfl⟩
  · rintro ⟨p, hp, t₁, t₂, ht₁, ht₂, rfl⟩
    exact ⟨p + t₁ • c_a, ⟨p, hp, t₁, ht₁, rfl⟩, t₂, ht₂, rfl⟩

/-- `a ⊆ PT a c`. -/
public theorem subset_PT {a : Set Plane} {c : Plane} : a ⊆ PT a c :=
  fun p hp ↦ ⟨p, hp, 0, le_rfl, by simp⟩

/-- `PT a c_a ⊆ psi a c_a c_j`. -/
public theorem PT_subset_psi {a : Set Plane} {c_a c_j : Plane} : PT a c_a ⊆ psi a c_a c_j :=
  fun q hq ↦ ⟨q, hq, 0, le_rfl, by simp⟩

/-- Monotonicity of `PT` in `a`. -/
public theorem PT_mono {a b : Set Plane} (hab : a ⊆ b) (c : Plane) : PT a c ⊆ PT b c :=
  fun _ ⟨p, hp, hr⟩ ↦ ⟨p, hab hp, hr⟩

/-- Monotonicity of `psi` in `a`. -/
public theorem psi_mono {a b : Set Plane} (hab : a ⊆ b) (c_a c_j : Plane) :
    psi a c_a c_j ⊆ psi b c_a c_j :=
  fun _ ⟨q, hq, hr⟩ ↦ ⟨q, PT_mono hab c_a hq, hr⟩

/-- A single directed link (edge) of a `C`-oriented polygonal path. -/
@[ext]
public structure Link (C : OrientationSet) where
  /-- Orientation of the link in `C`. -/
  dir : Plane
  /-- Nonnegative Euclidean length of the link (length `0` represents a turn without extending,
  as used in Lemma 3.1, Lemma 4.2, and Claim 5). -/
  len : ℝ
  /-- Orientation belongs to `C`. -/
  dir_mem : dir ∈ C.dirs
  /-- Link length is nonnegative. -/
  len_nonneg : 0 ≤ len

/-- A `C`-oriented polygonal path in `Plane` whose consecutive links have distinct orientations
(`main.tex:111`). -/
@[ext]
public structure COrientedPath (C : OrientationSet) where
  /-- Starting point of the path. -/
  start : Plane
  /-- Ordered list of directed links. -/
  links : List (Link C)
  /-- Consecutive links have distinct orientations. -/
  adj_ne : ∀ i : ℕ, (h : i + 1 < links.length) → (links[i]'(by omega)).dir ≠ (links[i + 1]'h).dir

namespace COrientedPath

variable {C : OrientationSet}

/-- Number of links (edges) in `π`. -/
public abbrev length (π : COrientedPath C) : ℕ := π.links.length

/-- Displacement summed over a list of links. -/
@[expose]
public def linksDisplacement : List (Link C) → Plane
  | [] => 0
  | l :: ls => l.len • l.dir + linksDisplacement ls

@[simp]
public theorem linksDisplacement_nil : linksDisplacement ([] : List (Link C)) = 0 := rfl

@[simp]
public theorem linksDisplacement_cons (l : Link C) (ls : List (Link C)) :
    linksDisplacement (l :: ls) = l.len • l.dir + linksDisplacement ls := rfl

/-- Additivity of `linksDisplacement` under list append. -/
public theorem linksDisplacement_append (ls₁ ls₂ : List (Link C)) :
    linksDisplacement (ls₁ ++ ls₂) = linksDisplacement ls₁ + linksDisplacement ls₂ := by
  induction ls₁ with
  | nil => simp
  | cons l ls ih => simp [ih, add_assoc]

/-- The `k`-th vertex of `π` (for `k ≤ π.length`). -/
public def vertex (π : COrientedPath C) (k : ℕ) : Plane :=
  π.start + linksDisplacement (π.links.take k)

/-- Terminal endpoint of `π`. -/
public def endpoint (π : COrientedPath C) : Plane :=
  π.start + linksDisplacement π.links

@[simp]
public theorem vertex_zero (π : COrientedPath C) : π.vertex 0 = π.start := by
  simp [vertex]

/-- `π.vertex π.length = π.endpoint`. -/
public theorem vertex_length (π : COrientedPath C) : π.vertex π.length = π.endpoint := by
  simp [vertex, endpoint]

/-- Recurrence for consecutive vertices along `π`. -/
public theorem vertex_succ (π : COrientedPath C) {k : ℕ} (hk : k < π.length) :
    π.vertex (k + 1) = π.vertex k + (π.links[k]'hk).len • (π.links[k]'hk).dir := by
  unfold vertex
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    linksDisplacement_append]
  simp [add_assoc]

/-- Orientation of the last link of a nonempty path `π`. -/
public def lastDir (π : COrientedPath C) (h : π.links ≠ []) : Plane :=
  (π.links.getLast h).dir

/-- `π.lastDir h` belongs to `C.dirs`. -/
public theorem lastDir_mem (π : COrientedPath C) (h : π.links ≠ []) :
    π.lastDir h ∈ C.dirs :=
  (π.links.getLast h).dir_mem

/-- A position along a `C`-oriented polygonal path `π`: either `(0, 0)` on an empty path,
or `(idx, t)` with `idx < π.length` and `0 ≤ t ≤ π.links[idx].len`. -/
@[ext]
public structure PathPos (π : COrientedPath C) where
  /-- Link index (or `0` when `π.length = 0`). -/
  idx : ℕ
  /-- Parameter along link `idx`. -/
  param : ℝ
  /-- Index bound: either `idx < π.length` or `π.length = 0 ∧ idx = 0`. -/
  idx_bound : idx < π.length ∨ (π.length = 0 ∧ idx = 0)
  /-- Parameter is nonnegative. -/
  param_nonneg : 0 ≤ param
  /-- Parameter does not exceed the link's length (or `0` on an empty path). -/
  param_le : ∀ h : idx < π.length, param ≤ (π.links[idx]'h).len
  /-- On an empty path, parameter is `0`. -/
  param_zero_of_empty : π.length = 0 → param = 0

/-- Linear preorder (lexicographic) on positions along `π`. -/
public def PathPos.le {π : COrientedPath C} (p₁ p₂ : PathPos π) : Prop :=
  p₁.idx < p₂.idx ∨ (p₁.idx = p₂.idx ∧ p₁.param ≤ p₂.param)

/-- Evaluation of a path position to a point in `Plane`. -/
public def evalPos {π : COrientedPath C} (pos : PathPos π) : Plane :=
  if h : pos.idx < π.length then
    π.vertex pos.idx + pos.param • (π.links[pos.idx]'h).dir
  else
    π.start

/-- `PathPos.le` is reflexive. -/
public theorem PathPos.le_refl {π : COrientedPath C} (p : PathPos π) : PathPos.le p p :=
  Or.inr ⟨rfl, le_rfl⟩

/-- `PathPos.le` is transitive. -/
public theorem PathPos.le_trans {π : COrientedPath C} {p₁ p₂ p₃ : PathPos π}
    (h12 : PathPos.le p₁ p₂) (h23 : PathPos.le p₂ p₃) : PathPos.le p₁ p₃ := by
  rcases h12 with h12 | ⟨e12, l12⟩ <;> rcases h23 with h23 | ⟨e23, l23⟩
  · exact Or.inl (lt_trans h12 h23)
  · exact Or.inl (e23 ▸ h12)
  · exact Or.inl (e12 ▸ h23)
  · exact Or.inr ⟨e12.trans e23, _root_.le_trans l12 l23⟩

/-- The final position of any path `π` (evaluating to `π.endpoint`). -/
public def endPos (π : COrientedPath C) : PathPos π :=
  if h : 0 < π.links.length then
    { idx := π.links.length - 1
      param := (π.links[π.links.length - 1]'(by omega)).len
      idx_bound := Or.inl (by change π.links.length - 1 < π.links.length; omega)
      param_nonneg := (π.links[π.links.length - 1]'(by omega)).len_nonneg
      param_le := fun _ ↦ le_rfl
      param_zero_of_empty := fun h0 ↦ by change π.links.length = 0 at h0; omega }
  else
    { idx := 0
      param := 0
      idx_bound := Or.inr ⟨by change π.links.length = 0; omega, rfl⟩
      param_nonneg := le_rfl
      param_le := fun h' ↦ by change 0 < π.links.length at h'; omega
      param_zero_of_empty := fun _ ↦ rfl }

/-- `evalPos π.endPos = π.endpoint`. -/
public theorem evalPos_endPos (π : COrientedPath C) : π.evalPos π.endPos = π.endpoint := by
  unfold evalPos endPos
  by_cases h : 0 < π.links.length
  · simp only [h, ↓reduceDIte]
    have hlt : π.links.length - 1 < π.length := by change π.links.length - 1 < π.links.length; omega
    simp only [hlt, ↓reduceDIte]
    have hsucc : π.links.length - 1 + 1 = π.length := by
      change π.links.length - 1 + 1 = π.links.length; omega
    rw [← π.vertex_succ hlt, hsucc, π.vertex_length]
  · simp only [h, ↓reduceDIte]
    have hnil : π.links = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [endpoint, hnil]

/-- Every position along `π` precedes `π.endPos`. -/
public theorem PathPos.le_endPos {π : COrientedPath C} (pos : PathPos π) :
    PathPos.le pos π.endPos := by
  unfold endPos PathPos.le
  split_ifs with h
  · rcases pos.idx_bound with hlt | ⟨h0, _⟩
    · change pos.idx < π.links.length at hlt
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with heq | hlt'
      · right; refine ⟨heq, ?_⟩
        have := pos.param_le hlt
        simpa [heq] using this
      · left; exact hlt'
    · change π.links.length = 0 at h0; omega
  · rcases pos.idx_bound with hlt | ⟨h0, hidx⟩
    · change pos.idx < π.links.length at hlt; omega
    · right; exact ⟨hidx, le_of_eq (pos.param_zero_of_empty h0)⟩

/-- A path `π` visits a sequence of `m` segments `segs` in order (`main.tex:111`). -/
public def VisitsInOrder {m : ℕ} (π : COrientedPath C) (segs : Fin m → OrientedSegment C) : Prop :=
  ∃ pos : Fin m → PathPos π,
    (∀ i j : Fin m, i ≤ j → PathPos.le (pos i) (pos j)) ∧
    ∀ i : Fin m, π.evalPos (pos i) ∈ (segs i).toSet

/-- A `C`-oriented tour of `segs` from `s` to `t` (`main.tex:111`). -/
public def IsTour {n : ℕ} (s t : Plane) (segs : Fin n → OrientedSegment C)
    (π : COrientedPath C) : Prop :=
  π.start = s ∧ π.endpoint = t ∧ π.VisitsInOrder segs

/-- A minimum-link `C`-oriented tour of `segs` from `s` to `t` (`main.tex:112`). -/
public def IsMinLinkTour {n : ℕ} (s t : Plane) (segs : Fin n → OrientedSegment C)
    (π : COrientedPath C) : Prop :=
  π.IsTour s t segs ∧ ∀ π' : COrientedPath C, π'.IsTour s t segs → π.length ≤ π'.length

/-- A path has strictly positive link lengths (no degenerate zero-length links). -/
public def AllLinksPos (π : COrientedPath C) : Prop :=
  ∀ l ∈ π.links, 0 < l.len

/-- Append a link `l` to `π`, merging it into the last link when it shares the same orientation. -/
public noncomputable def pushLink (π : COrientedPath C) (l : Link C) : COrientedPath C :=
  if hne : π.links ≠ [] then
    let _ := Classical.propDecidable ((π.links.getLast hne).dir = l.dir)
    if heq : (π.links.getLast hne).dir = l.dir then
      let merged : Link C :=
        ⟨(π.links.getLast hne).dir, (π.links.getLast hne).len + l.len,
          (π.links.getLast hne).dir_mem,
          add_nonneg (π.links.getLast hne).len_nonneg l.len_nonneg⟩
      { start := π.start
        links := π.links.dropLast ++ [merged]
        adj_ne := by
          intro i hi
          have hlen : (π.links.dropLast ++ [merged]).length = π.links.length := by
            simp only [List.length_append, List.length_dropLast, List.length_cons,
              List.length_nil, zero_add]
            exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)
          have hi' : i + 1 < π.links.length := by omega
          have hi_dl : i < π.links.dropLast.length := by
            rw [List.length_dropLast]; omega
          rw [List.getElem_append_left hi_dl, List.getElem_dropLast]
          by_cases hlast : i + 1 < π.links.dropLast.length
          · rw [List.getElem_append_left hlast, List.getElem_dropLast]
            exact π.adj_ne i hi'
          · rw [List.getElem_append_right (le_of_not_gt hlast)]
            have h0 : i + 1 - π.links.dropLast.length = 0 := by
              rw [List.length_dropLast]; omega
            simp only [h0, List.getElem_singleton, merged]
            have hidx : i + 1 = π.links.length - 1 := by
              rw [List.length_dropLast] at hlast; omega
            have hget : π.links.getLast hne = π.links[i + 1]'hi' := by
              rw [List.getLast_eq_getElem]; congr 1; exact hidx.symm
            rw [hget]
            exact π.adj_ne i hi' }
    else
      { start := π.start
        links := π.links ++ [l]
        adj_ne := by
          intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < π.links.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact π.adj_ne i hlt
          · have hi_eq : i = π.links.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : i + 1 - π.links.length = 0 := by omega
            simp only [h0, List.getElem_singleton]
            have hget : π.links[i]'(by omega) = π.links.getLast hne := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [hget]
            exact heq }
  else
    { start := π.start
      links := [l]
      adj_ne := fun i hi ↦ by simp at hi }

/-- `pushLink` preserves the starting point. -/
public theorem pushLink_start (π : COrientedPath C) (l : Link C) :
    (π.pushLink l).start = π.start := by
  unfold pushLink
  split_ifs <;> rfl

/-- `pushLink` advances the endpoint by `l.len • l.dir`. -/
public theorem pushLink_endpoint (π : COrientedPath C) (l : Link C) :
    (π.pushLink l).endpoint = π.endpoint + l.len • l.dir := by
  unfold pushLink
  split_ifs with hne heq
  · simp only [endpoint, linksDisplacement_append, linksDisplacement_cons,
      linksDisplacement_nil, add_zero]
    have hsplit : π.links = π.links.dropLast ++ [π.links.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    conv_rhs => rw [hsplit]
    simp only [linksDisplacement_append, linksDisplacement_cons, linksDisplacement_nil,
      add_zero, heq, add_smul, add_assoc]
  · simp [endpoint, linksDisplacement_append, add_assoc]
  · push Not at hne
    simp [endpoint, hne]

/-- `pushLink` produces a nonempty path. -/
public theorem pushLink_links_ne_nil (π : COrientedPath C) (l : Link C) :
    (π.pushLink l).links ≠ [] := by
  unfold pushLink
  split_ifs <;> simp

/-- `pushLink` ends with direction `l.dir`. -/
public theorem pushLink_lastDir (π : COrientedPath C) (l : Link C) :
    (π.pushLink l).lastDir (π.pushLink_links_ne_nil l) = l.dir := by
  unfold lastDir pushLink
  split_ifs with hne heq
  · simp [heq]
  · simp
  · simp

/-- `pushLink` increases length by at most `1`. -/
public theorem pushLink_length_le (π : COrientedPath C) (l : Link C) :
    (π.pushLink l).length ≤ π.length + 1 := by
  unfold pushLink length
  split_ifs with hne heq
  · simp only [List.length_append, List.length_dropLast, List.length_singleton]
    have := List.length_pos_of_ne_nil hne
    omega
  · simp
  · simp

/-- `pushLink` never decreases length. -/
public theorem length_le_pushLink (π : COrientedPath C) (l : Link C) :
    π.length ≤ (π.pushLink l).length := by
  unfold pushLink length
  split_ifs with hne heq
  · simp only [List.length_append, List.length_dropLast, List.length_singleton]
    have := List.length_pos_of_ne_nil hne
    omega
  · simp
  · push Not at hne; simp [hne]

/-- `pushLink` preserves `VisitsInOrder`. -/
public theorem pushLink_visitsInOrder {m : ℕ} (π : COrientedPath C) (l : Link C)
    (segs : Fin m → OrientedSegment C) (hvis : π.VisitsInOrder segs) :
    (π.pushLink l).VisitsInOrder segs := by
  obtain ⟨pos, hmono, hmem⟩ := hvis
  have hlen_le : π.links.length ≤ (π.pushLink l).links.length := π.length_le_pushLink l
  have hlift : ∀ j : Fin m, ∃ pos' : PathPos (π.pushLink l),
      pos'.idx = (pos j).idx ∧ pos'.param = (pos j).param ∧
      (π.pushLink l).evalPos pos' = π.evalPos (pos j) := by
    intro j
    rcases (pos j).idx_bound with hlt | ⟨h0, hidx⟩
    · change (pos j).idx < π.links.length at hlt
      have hne : π.links ≠ [] := by
        intro hnil; simp [hnil] at hlt
      have hlt' : (pos j).idx < (π.pushLink l).links.length := lt_of_lt_of_le hlt hlen_le
      have htake : (π.pushLink l).links.take (pos j).idx = π.links.take (pos j).idx := by
        unfold pushLink
        split_ifs
        · have h1 : (pos j).idx ≤ π.links.dropLast.length := by
            rw [List.length_dropLast]; omega
          rw [List.take_append_of_le_length h1, List.dropLast_eq_take, List.take_take]
          have : min (pos j).idx (π.links.length - 1) = (pos j).idx := Nat.min_eq_left (by omega)
          rw [this]
        · exact List.take_append_of_le_length (le_of_lt hlt)
      have hdir : ((π.pushLink l).links[(pos j).idx]'hlt').dir =
          (π.links[(pos j).idx]'hlt).dir := by
        unfold pushLink
        split_ifs
        · by_cases hlast : (pos j).idx < π.links.dropLast.length
          · rw [List.getElem_append_left hlast, List.getElem_dropLast]
          · rw [List.getElem_append_right (le_of_not_gt hlast)]
            have h0' : (pos j).idx - π.links.dropLast.length = 0 := by
              rw [List.length_dropLast]; omega
            simp only [h0', List.getElem_singleton]
            have hidx_eq : (pos j).idx = π.links.length - 1 := by
              rw [List.length_dropLast] at hlast; omega
            have hget : π.links.getLast hne = π.links[(pos j).idx]'hlt := by
              rw [List.getLast_eq_getElem]; congr 1; exact hidx_eq.symm
            rw [hget]
        · rw [List.getElem_append_left hlt]
      have hlen_link : (π.links[(pos j).idx]'hlt).len ≤
          ((π.pushLink l).links[(pos j).idx]'hlt').len := by
        unfold pushLink
        split_ifs
        · by_cases hlast : (pos j).idx < π.links.dropLast.length
          · rw [List.getElem_append_left hlast, List.getElem_dropLast]
          · rw [List.getElem_append_right (le_of_not_gt hlast)]
            have h0' : (pos j).idx - π.links.dropLast.length = 0 := by
              rw [List.length_dropLast]; omega
            simp only [h0', List.getElem_singleton]
            have hidx_eq : (pos j).idx = π.links.length - 1 := by
              rw [List.length_dropLast] at hlast; omega
            have hget : π.links.getLast hne = π.links[(pos j).idx]'hlt := by
              rw [List.getLast_eq_getElem]; congr 1; exact hidx_eq.symm
            rw [hget]; linarith [l.len_nonneg]
        · rw [List.getElem_append_left hlt]
      refine ⟨{
        idx := (pos j).idx
        param := (pos j).param
        idx_bound := Or.inl hlt'
        param_nonneg := (pos j).param_nonneg
        param_le := fun _ ↦ _root_.le_trans ((pos j).param_le hlt) hlen_link
        param_zero_of_empty := fun he ↦ by change (π.pushLink l).links.length = 0 at he; omega },
        rfl, rfl, ?_⟩
      simp only [evalPos, hlt, hlt', ↓reduceDIte, vertex, pushLink_start, htake, hdir]
    · have hp0 : (pos j).param = 0 := (pos j).param_zero_of_empty h0
      have hpos_len : 0 < (π.pushLink l).links.length :=
        List.length_pos_of_ne_nil (π.pushLink_links_ne_nil l)
      refine ⟨{
        idx := 0
        param := 0
        idx_bound := Or.inl hpos_len
        param_nonneg := le_rfl
        param_le := fun h' ↦ ((π.pushLink l).links[0]'h').len_nonneg
        param_zero_of_empty := fun _ ↦ rfl }, hidx.symm, hp0.symm, ?_⟩
      change π.links.length = 0 at h0
      have hnot : ¬ (pos j).idx < π.length := by change ¬ (pos j).idx < π.links.length; omega
      simp only [evalPos, hpos_len, hnot, ↓reduceDIte, vertex_zero, zero_smul, add_zero,
        pushLink_start]
  choose pos' hidx' hparam' heval' using hlift
  refine ⟨pos', fun i j hij ↦ ?_, fun i ↦ by rw [heval' i]; exact hmem i⟩
  have hm := hmono i j hij
  unfold PathPos.le at hm ⊢
  rw [hidx' i, hidx' j, hparam' i, hparam' j]
  exact hm

/-- Length of `pushLink π l` when `l.dir` differs from `π.lastDir`. -/
public theorem pushLink_length_of_ne (π : COrientedPath C) (l : Link C)
    (hne : π.links ≠ []) (hdir : π.lastDir hne ≠ l.dir) :
    (π.pushLink l).length = π.length + 1 := by
  unfold pushLink length
  unfold lastDir at hdir
  split_ifs
  simp

/-- Length of `pushLink π l` when `l.dir` equals `π.lastDir`. -/
public theorem pushLink_length_of_eq (π : COrientedPath C) (l : Link C)
    (hne : π.links ≠ []) (hdir : π.lastDir hne = l.dir) :
    (π.pushLink l).length = π.length := by
  unfold pushLink length
  unfold lastDir at hdir
  split_ifs
  simp only [List.length_append, List.length_dropLast, List.length_singleton]
  exact Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)

/-- Characterization of `vertex` via `linksDisplacement`. -/
public theorem vertex_eq_add_take (π : COrientedPath C) (k : ℕ) :
    π.vertex k = π.start + linksDisplacement (π.links.take k) := by rfl

/-- Characterization of `endpoint` via `linksDisplacement`. -/
public theorem endpoint_eq_add_displacement (π : COrientedPath C) :
    π.endpoint = π.start + linksDisplacement π.links := by rfl

/-- Characterization of `lastDir` via `List.getLast`. -/
public theorem lastDir_eq_getLast (π : COrientedPath C) (h : π.links ≠ []) :
    π.lastDir h = (π.links.getLast h).dir := by rfl

/-- Characterization of `PathPos.le`. -/
public theorem PathPos.le_iff {π : COrientedPath C} (p₁ p₂ : PathPos π) :
    PathPos.le p₁ p₂ ↔ p₁.idx < p₂.idx ∨ (p₁.idx = p₂.idx ∧ p₁.param ≤ p₂.param) := by rfl

/-- Evaluation of `evalPos` on a valid link index. -/
public theorem evalPos_of_lt {π : COrientedPath C} (pos : PathPos π)
    (h : pos.idx < π.links.length) :
    π.evalPos pos = π.vertex pos.idx + pos.param • (π.links[pos.idx]'h).dir := by
  unfold evalPos; simp [h]

/-- Evaluation of `evalPos` on an empty path. -/
public theorem evalPos_of_not_lt {π : COrientedPath C} (pos : PathPos π)
    (h : ¬ pos.idx < π.links.length) :
    π.evalPos pos = π.start := by
  unfold evalPos; simp [h]

/-- Index of `endPos` is bounded by `π.links.length`. -/
public theorem endPos_idx_le (π : COrientedPath C) : π.endPos.idx ≤ π.links.length := by
  unfold endPos; split_ifs <;> dsimp only <;> omega

/-- Characterization of `VisitsInOrder`. -/
public theorem visitsInOrder_iff {m : ℕ} (π : COrientedPath C)
    (segs : Fin m → OrientedSegment C) :
    π.VisitsInOrder segs ↔
      ∃ pos : Fin m → PathPos π,
        (∀ i j : Fin m, i ≤ j → PathPos.le (pos i) (pos j)) ∧
        ∀ i : Fin m, π.evalPos (pos i) ∈ (segs i).toSet := by rfl

/-- Characterization of `IsTour`. -/
public theorem isTour_iff {n : ℕ} (s t : Plane) (segs : Fin n → OrientedSegment C)
    (π : COrientedPath C) :
    π.IsTour s t segs ↔ π.start = s ∧ π.endpoint = t ∧ π.VisitsInOrder segs := by rfl

/-- Characterization of `IsMinLinkTour`. -/
public theorem isMinLinkTour_iff {n : ℕ} (s t : Plane) (segs : Fin n → OrientedSegment C)
    (π : COrientedPath C) :
    π.IsMinLinkTour s t segs ↔
      π.IsTour s t segs ∧ ∀ π' : COrientedPath C, π'.IsTour s t segs → π.length ≤ π'.length := by
  rfl

/-- Characterization of `AllLinksPos`. -/
public theorem allLinksPos_iff (π : COrientedPath C) :
    π.AllLinksPos ↔ ∀ l ∈ π.links, 0 < l.len := by rfl

/-- Link list of `pushLink` when `π` is empty. -/
public theorem pushLink_links_of_nil (π : COrientedPath C) (l : Link C) (hnil : π.links = []) :
    (π.pushLink l).links = [l] := by
  unfold pushLink; simp [hnil]

/-- Link list of `pushLink` when `l.dir` differs from `π.lastDir`. -/
public theorem pushLink_links_of_ne (π : COrientedPath C) (l : Link C) (hne : π.links ≠ [])
    (hdir : (π.links.getLast hne).dir ≠ l.dir) :
    (π.pushLink l).links = π.links ++ [l] := by
  unfold pushLink; split_ifs; rfl

/-- Link list of `pushLink` when `l.dir` equals `π.lastDir`. -/
public theorem pushLink_links_of_eq (π : COrientedPath C) (l : Link C) (hne : π.links ≠ [])
    (hdir : (π.links.getLast hne).dir = l.dir) :
    (π.pushLink l).links = π.links.dropLast ++
      [⟨(π.links.getLast hne).dir, (π.links.getLast hne).len + l.len,
        (π.links.getLast hne).dir_mem,
        add_nonneg (π.links.getLast hne).len_nonneg l.len_nonneg⟩] := by
  unfold pushLink; split_ifs; rfl

/-- Lift a single position across `pushLink`, keeping exact `idx`, `param`, and `evalPos`. -/
public theorem exists_liftPos_pushLink (π : COrientedPath C) (l : Link C) (p : PathPos π) :
    ∃ p' : PathPos (π.pushLink l),
      p'.idx = p.idx ∧ p'.param = p.param ∧ (π.pushLink l).evalPos p' = π.evalPos p := by
  have hlen_le : π.links.length ≤ (π.pushLink l).links.length := π.length_le_pushLink l
  rcases p.idx_bound with hlt | ⟨h0, hidx⟩
  · change p.idx < π.links.length at hlt
    have hne : π.links ≠ [] := fun hnil ↦ by simp [hnil] at hlt
    have hlt' : p.idx < (π.pushLink l).links.length := lt_of_lt_of_le hlt hlen_le
    have htake : (π.pushLink l).links.take p.idx = π.links.take p.idx := by
      unfold pushLink; split_ifs
      · have h1 : p.idx ≤ π.links.dropLast.length := by rw [List.length_dropLast]; omega
        rw [List.take_append_of_le_length h1, List.dropLast_eq_take, List.take_take]
        have : min p.idx (π.links.length - 1) = p.idx := Nat.min_eq_left (by omega)
        rw [this]
      · exact List.take_append_of_le_length (le_of_lt hlt)
    have hdir : ((π.pushLink l).links[p.idx]'hlt').dir = (π.links[p.idx]'hlt).dir := by
      unfold pushLink; split_ifs
      · by_cases hlast : p.idx < π.links.dropLast.length
        · rw [List.getElem_append_left hlast, List.getElem_dropLast]
        · rw [List.getElem_append_right (le_of_not_gt hlast)]
          have h0' : p.idx - π.links.dropLast.length = 0 := by rw [List.length_dropLast]; omega
          simp only [h0', List.getElem_singleton]
          have hidx_eq : p.idx = π.links.length - 1 := by rw [List.length_dropLast] at hlast; omega
          have hget : π.links.getLast hne = π.links[p.idx]'hlt := by
            rw [List.getLast_eq_getElem]; congr 1; exact hidx_eq.symm
          rw [hget]
      · rw [List.getElem_append_left hlt]
    have hlen_link : (π.links[p.idx]'hlt).len ≤ ((π.pushLink l).links[p.idx]'hlt').len := by
      unfold pushLink; split_ifs
      · by_cases hlast : p.idx < π.links.dropLast.length
        · rw [List.getElem_append_left hlast, List.getElem_dropLast]
        · rw [List.getElem_append_right (le_of_not_gt hlast)]
          have h0' : p.idx - π.links.dropLast.length = 0 := by rw [List.length_dropLast]; omega
          simp only [h0', List.getElem_singleton]
          have hidx_eq : p.idx = π.links.length - 1 := by rw [List.length_dropLast] at hlast; omega
          have hget : π.links.getLast hne = π.links[p.idx]'hlt := by
            rw [List.getLast_eq_getElem]; congr 1; exact hidx_eq.symm
          rw [hget]; linarith [l.len_nonneg]
      · rw [List.getElem_append_left hlt]
    refine ⟨{
      idx := p.idx, param := p.param, idx_bound := Or.inl hlt',
      param_nonneg := p.param_nonneg,
      param_le := fun _ ↦ _root_.le_trans (p.param_le hlt) hlen_link,
      param_zero_of_empty := fun he ↦ by change (π.pushLink l).links.length = 0 at he; omega },
      rfl, rfl, ?_⟩
    simp only [evalPos, hlt, hlt', ↓reduceDIte, vertex, pushLink_start, htake, hdir]
  · have hp0 : p.param = 0 := p.param_zero_of_empty h0
    have hpos_len : 0 < (π.pushLink l).links.length :=
      List.length_pos_of_ne_nil (π.pushLink_links_ne_nil l)
    refine ⟨{
      idx := 0, param := 0, idx_bound := Or.inl hpos_len,
      param_nonneg := le_rfl,
      param_le := fun h' ↦ ((π.pushLink l).links[0]'h').len_nonneg,
      param_zero_of_empty := fun _ ↦ rfl }, hidx.symm, hp0.symm, ?_⟩
    change π.links.length = 0 at h0
    have hnot : ¬ p.idx < π.length := by change ¬ p.idx < π.links.length; omega
    simp only [evalPos, hpos_len, hnot, ↓reduceDIte, vertex_zero, zero_smul, add_zero,
      pushLink_start]

end COrientedPath

/-- An input instance of the Minimum-Link `C`-Oriented Tour problem (`main.tex:110-112`):
a sequence of `n` pairwise disjoint `C`-oriented segments `e_1, ..., e_n` and points `s, t`
not belonging to any segment in `E`. -/
public structure ProblemInstance (C : OrientationSet) (n : ℕ) where
  /-- Start point `s`. -/
  s : Plane
  /-- Target point `t`. -/
  t : Plane
  /-- Sequence of `n` `C`-oriented segments `e_1, ..., e_n`. -/
  segs : Fin n → OrientedSegment C
  /-- Segments in `E` are pairwise disjoint. -/
  pairwise_disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (segs i).toSet (segs j).toSet
  /-- `s` does not belong to any segment in `E`. -/
  s_not_mem : ∀ i : Fin n, s ∉ (segs i).toSet
  /-- `t` does not belong to any segment in `E`. -/
  t_not_mem : ∀ i : Fin n, t ∉ (segs i).toSet

namespace ProblemInstance

variable {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)

/-- Extended sequence of `n + 2` segments `e_0, e_1, ..., e_n, e_{n+1}` with `e_0 = {s}` and
`e_{n+1} = {t}` (`main.tex:179`). -/
public noncomputable def extSeg (i : Fin (n + 2)) : OrientedSegment C :=
  if _h0 : i.1 = 0 then
    OrientedSegment.pointSegment C inst.s
  else if h1 : i.1 ≤ n then
    inst.segs ⟨i.1 - 1, by omega⟩
  else
    OrientedSegment.pointSegment C inst.t

/-- `inst.extSeg ⟨0, _⟩` has point set `{s}`. -/
public theorem extSeg_zero_toSet :
    (inst.extSeg ⟨0, by omega⟩).toSet = {inst.s} := by
  simp [extSeg, OrientedSegment.toSet_pointSegment]

/-- `inst.extSeg ⟨n + 1, _⟩` has point set `{t}`. -/
public theorem extSeg_last_toSet :
    (inst.extSeg ⟨n + 1, by omega⟩).toSet = {inst.t} := by
  simp [extSeg, OrientedSegment.toSet_pointSegment]

/-- For `i : Fin n`, `inst.extSeg ⟨i.1 + 1, _⟩ = inst.segs i`. -/
public theorem extSeg_succ_cast (i : Fin n) :
    inst.extSeg ⟨i.1 + 1, by omega⟩ = inst.segs i := by
  simp [extSeg, show i.1 + 1 ≤ n by omega]

/-- Consecutive extended segments `e_i` and `e_{i+1}` are disjoint for `0 ≤ i ≤ n`
(provided `s ≠ t` when `n = 0`). -/
public theorem consecutive_disjoint (hne : n = 0 → inst.s ≠ inst.t) (i : ℕ) (hi : i ≤ n) :
    Disjoint (inst.extSeg ⟨i, by omega⟩).toSet (inst.extSeg ⟨i + 1, by omega⟩).toSet := by
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hn0 : n = 0
    · subst hn0
      simp only [extSeg, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.not_le.2 Nat.zero_lt_one, OrientedSegment.toSet_pointSegment]
      exact Set.disjoint_singleton.2 (hne rfl)
    · have h1le : 1 ≤ n := by omega
      simp only [extSeg, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1le,
        OrientedSegment.toSet_pointSegment, Set.disjoint_singleton_left]
      exact inst.s_not_mem ⟨0, by omega⟩
  · by_cases hin : i = n
    · have h1 : ¬ (i + 1 ≤ n) := by omega
      have heq_l : inst.extSeg ⟨i, by omega⟩ = inst.segs ⟨i - 1, by omega⟩ := by
        simp [extSeg, hi0, hi]
      have heq_r : inst.extSeg ⟨i + 1, by omega⟩ = OrientedSegment.pointSegment C inst.t := by
        simp [extSeg, h1]
      rw [heq_l, heq_r, OrientedSegment.toSet_pointSegment, Set.disjoint_singleton_right]
      exact inst.t_not_mem ⟨i - 1, by omega⟩
    · simp only [extSeg, hi0, ↓reduceDIte, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show i + 1 ≤ n by omega]
      apply inst.pairwise_disjoint
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega

/-- Prefix of `k` segments `e_1, ..., e_k` (`k ≤ n + 1`). -/
public noncomputable def prefixSegs (k : ℕ) (hk : k ≤ n + 1) : Fin k → OrientedSegment C :=
  fun j ↦ inst.extSeg ⟨j.1 + 1, by omega⟩

/-- Point `p` on `e_i` (`1 ≤ i ≤ n + 1`) is reachable from `s` by a `C`-oriented path of length `k`
visiting `e_1, ..., e_i` in order and ending at `p` with last link orientation `c`
(`main.tex:130`). -/
public def ReachableIn (i : ℕ) (hi : i ≤ n + 1) (k : ℕ) (p c : Plane) : Prop :=
  ∃ π : COrientedPath C,
    π.start = inst.s ∧
    π.endpoint = p ∧
    π.length = k ∧
    π.VisitsInOrder (inst.prefixSegs i hi) ∧
    ∃ hne : π.links ≠ [], π.lastDir hne = c

/-- Existence of a `C`-oriented path from `s` visiting `e_1, ..., e_i` (`0 ≤ i ≤ n + 1`). -/
public theorem exists_path_to_extSeg (i : ℕ) (hi : i ≤ n + 1) :
    ∃ k : ℕ, ∃ p ∈ (inst.extSeg ⟨i, by omega⟩).toSet,
      ∃ π : COrientedPath C, π.start = inst.s ∧ π.endpoint = p ∧
        π.length = k ∧ π.VisitsInOrder (inst.prefixSegs i hi) := by
  induction i with
  | zero =>
    refine ⟨0, inst.s, by rw [extSeg_zero_toSet]; exact Set.mem_singleton _,
      ⟨inst.s, [], fun _ h ↦ by simp at h⟩, rfl, by simp [COrientedPath.endpoint], rfl, ?_⟩
    exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨_, p, _, π, hstart, hend, _, hvis⟩ := ih (by omega)
    let q := (inst.extSeg ⟨m + 1, by omega⟩).base
    obtain ⟨c₁, c₂, t₁, t₂, hc₁, hc₂, ht₁, ht₂, hq⟩ := C.spans p q
    let l₁ : Link C := ⟨c₁, t₁, hc₁, ht₁⟩
    let l₂ : Link C := ⟨c₂, t₂, hc₂, ht₂⟩
    let π₂ := (π.pushLink l₁).pushLink l₂
    have hvis₂ : π₂.VisitsInOrder (inst.prefixSegs m (by omega)) :=
      (π.pushLink l₁).pushLink_visitsInOrder l₂ _ (π.pushLink_visitsInOrder l₁ _ hvis)
    obtain ⟨pos, hmono, hmem⟩ := hvis₂
    refine ⟨π₂.length, q, (inst.extSeg ⟨m + 1, by omega⟩).base_mem_toSet, π₂,
      by rw [COrientedPath.pushLink_start, COrientedPath.pushLink_start, hstart],
      by rw [COrientedPath.pushLink_endpoint, COrientedPath.pushLink_endpoint, hend, hq],
      rfl, ?_⟩
    refine ⟨fun j ↦ if hj : j.1 < m then pos ⟨j.1, hj⟩ else π₂.endPos, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with hi' hj' hj'
      · exact hmono ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (by exact hij)
      · exact COrientedPath.PathPos.le_endPos _
      · exfalso; have : i.1 ≤ j.1 := hij; omega
      · exact COrientedPath.PathPos.le_refl _
    · intro j
      dsimp only
      split_ifs with hj
      · exact hmem ⟨j.1, hj⟩
      · have hj_eq : j.1 = m := by omega
        rw [COrientedPath.evalPos_endPos, COrientedPath.pushLink_endpoint,
          COrientedPath.pushLink_endpoint, hend, ← hq]
        have : inst.prefixSegs (m + 1) hi j = inst.extSeg ⟨m + 1, by omega⟩ := by
          simp [prefixSegs, hj_eq]
        rw [this]
        exact (inst.extSeg ⟨m + 1, by omega⟩).base_mem_toSet

/-- Minimum link distance `l(e_i)` from `s` to `e_i` visiting `e_1, ..., e_i` in order,
with `l(e_0) = 0` (`main.tex:130`, `main.tex:155`). -/
public noncomputable def minLinkDist (i : ℕ) (hi : i ≤ n + 1) : ℕ := by
  classical
  exact Nat.find (inst.exists_path_to_extSeg i hi)

/-- `l(e_0) = 0` (`main.tex:155`). -/
public theorem minLinkDist_zero : inst.minLinkDist 0 (Nat.zero_le _) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  refine ⟨inst.s, by rw [extSeg_zero_toSet]; exact Set.mem_singleton _,
    ⟨inst.s, [], fun _ h ↦ by simp at h⟩, rfl, by simp [COrientedPath.endpoint], rfl, ?_⟩
  exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩

/-- Lower bound property of `minLinkDist`: no path visiting `e_1, ..., e_i` has fewer than
`l(e_i)` links. -/
public theorem minLinkDist_le_of_path {i : ℕ} (hi : i ≤ n + 1) (π : COrientedPath C)
    (hstart : π.start = inst.s) (hend : π.endpoint ∈ (inst.extSeg ⟨i, by omega⟩).toSet)
    (hvis : π.VisitsInOrder (inst.prefixSegs i hi)) :
    inst.minLinkDist i hi ≤ π.length := by
  classical
  exact Nat.find_min' (inst.exists_path_to_extSeg i hi)
    ⟨π.endpoint, hend, π, hstart, rfl, rfl, hvis⟩

/-- Existence of a minimum-link path achieving `l(e_i)`. -/
public theorem exists_minLinkDist_path {i : ℕ} (hi : i ≤ n + 1) :
    ∃ p ∈ (inst.extSeg ⟨i, by omega⟩).toSet,
      ∃ π : COrientedPath C, π.start = inst.s ∧ π.endpoint = p ∧
        π.length = inst.minLinkDist i hi ∧ π.VisitsInOrder (inst.prefixSegs i hi) := by
  classical
  exact Nat.find_spec (inst.exists_path_to_extSeg i hi)

/-- For `1 ≤ i ≤ n + 1`, `1 ≤ l(e_i)` (assuming `s ≠ t` if `n = 0`). -/
public theorem one_le_minLinkDist (hne : n = 0 → inst.s ≠ inst.t) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) : 1 ≤ inst.minLinkDist i hi2 := by
  by_contra h0
  have hzero : inst.minLinkDist i hi2 = 0 := by omega
  obtain ⟨_, _, π, hstart, _, hlen, hvis⟩ := inst.exists_minLinkDist_path hi2
  rw [hzero] at hlen
  have hnil : π.links = [] := List.eq_nil_of_length_eq_zero hlen
  obtain ⟨pos, _, hmem⟩ := hvis
  have hmem0 := hmem ⟨0, by omega⟩
  have hev0 : π.evalPos (pos ⟨0, by omega⟩) = inst.s := by
    unfold COrientedPath.evalPos
    have hnot : ¬ ((pos ⟨0, by omega⟩).idx < π.length) := by
      change ¬ ((pos ⟨0, by omega⟩).idx < π.links.length)
      simp [hnil]
    simp [hnot, hstart]
  rw [hev0] at hmem0
  simp only [prefixSegs] at hmem0
  by_cases hn0 : n = 0
  · subst hn0
    have he1 : inst.extSeg ⟨1, by omega⟩ = OrientedSegment.pointSegment C inst.t := by
      simp [extSeg]
    rw [he1, OrientedSegment.toSet_pointSegment, Set.mem_singleton_iff] at hmem0
    exact hne rfl hmem0
  · have h1le : 1 ≤ n := by omega
    have he1 : inst.extSeg ⟨1, by omega⟩ = inst.segs ⟨0, by omega⟩ := by
      simp [extSeg, h1le]
    rw [he1] at hmem0
    exact inst.s_not_mem ⟨0, by omega⟩ hmem0

/-- The set of points on `e_i` reachable in exactly `k` links with last link orientation `c`. -/
public def reachableSet (i : ℕ) (hi : i ≤ n + 1) (k : ℕ) (c : Plane) : Set Plane :=
  { p ∈ (inst.extSeg ⟨i, by omega⟩).toSet | inst.ReachableIn i hi k p c }

/-- A sub-interval `iv` on `e` is a maximal interval (connected component) of `S ⊆ e.toSet`
(`main.tex:130`). -/
public def IsMaxIntervalOn {e : OrientedSegment C} (S : Set Plane) (iv : SubInterval e.len) :
    Prop :=
  iv.toSet e ⊆ S ∧
  ∀ iv' : SubInterval e.len, iv'.toSet e ⊆ S → iv.toSet e ⊆ iv'.toSet e → iv' = iv

/-- Exact family `I(e_i, c)` of maximal intervals on `e_i` formed by all paths of length `l(e_i)`
with last link orientation `c` (`main.tex:130`). -/
public def IMax (i : ℕ) (hi : i ≤ n + 1) (c : Plane) :
    Set (SubInterval (inst.extSeg ⟨i, by omega⟩).len) :=
  { iv | IsMaxIntervalOn (inst.reachableSet i hi (inst.minLinkDist i hi) c) iv }

/-- Exact family `I^+(e_i, c)` of maximal intervals on `e_i` formed by all paths of length
`l(e_i) + 1` with last link orientation `c` (`main.tex:130`). -/
public def IPlusMax (i : ℕ) (hi : i ≤ n + 1) (c : Plane) :
    Set (SubInterval (inst.extSeg ⟨i, by omega⟩).len) :=
  { iv | IsMaxIntervalOn (inst.reachableSet i hi (inst.minLinkDist i hi + 1) c) iv }

/-- For an interval `b` on `e_i`, `δ(b)` is the collection of `(c, a)` with `a ∈ I(e_i, c)` and
`a ⊆ b` (`main.tex:141`). -/
public def deltaSet {i : ℕ} (hi : i ≤ n + 1)
    (b : SubInterval (inst.extSeg ⟨i, by omega⟩).len) :
    Set (Plane × SubInterval (inst.extSeg ⟨i, by omega⟩).len) :=
  { ca | ca.1 ∈ C.dirs ∧ ca.2 ∈ inst.IMax i hi ca.1 ∧
    ca.2.toSet (inst.extSeg ⟨i, by omega⟩) ⊆ b.toSet (inst.extSeg ⟨i, by omega⟩) }

/-- Characterization of `prefixSegs`. -/
public theorem prefixSegs_apply (k : ℕ) (hk : k ≤ n + 1) (j : Fin k) :
    inst.prefixSegs k hk j = inst.extSeg ⟨j.1 + 1, by omega⟩ := by rfl

/-- Characterization of `ReachableIn`. -/
public theorem reachableIn_iff (i : ℕ) (hi : i ≤ n + 1) (k : ℕ) (p c : Plane) :
    inst.ReachableIn i hi k p c ↔
      ∃ π : COrientedPath C, π.start = inst.s ∧ π.endpoint = p ∧ π.length = k ∧
        π.VisitsInOrder (inst.prefixSegs i hi) ∧ ∃ hne : π.links ≠ [], π.lastDir hne = c := by
  rfl

/-- Characterization of `reachableSet`. -/
public theorem mem_reachableSet_iff (i : ℕ) (hi : i ≤ n + 1) (k : ℕ) (c p : Plane) :
    p ∈ inst.reachableSet i hi k c ↔
      p ∈ (inst.extSeg ⟨i, by omega⟩).toSet ∧ inst.ReachableIn i hi k p c := by
  rfl

/-- Characterization of `IsMaxIntervalOn`. -/
public theorem isMaxIntervalOn_iff {e : OrientedSegment C} (S : Set Plane)
    (iv : SubInterval e.len) :
    IsMaxIntervalOn S iv ↔
      iv.toSet e ⊆ S ∧
      ∀ iv' : SubInterval e.len, iv'.toSet e ⊆ S → iv.toSet e ⊆ iv'.toSet e → iv' = iv := by
  rfl

end ProblemInstance

end Papers.arxiv_2302_06776
