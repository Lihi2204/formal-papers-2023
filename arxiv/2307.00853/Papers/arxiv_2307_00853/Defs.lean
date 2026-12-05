module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import PaperLib.Geometry.Euclidean.PointVisibility.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Short Flip Sequences to Untangle Segments in the Plane

Core geometric and combinatorial definitions for formalizing
*Short Flip Sequences to Untangle Segments in the Plane* (`arXiv:2307.00853`, Section 1.3):
planar segments (`Sym2 Point`), proper segment crossings (`SegCross`), affine lines (`IsLine`),
line-segment crossings (`LineCrossSeg`), line potential (`linePotential`), separation
(`LineSeparates`, `SegSeparates`), planar multigraphs in general position (`IsValidMultigraph`),
matchings (`IsMatching`), flip outcomes (`IsFlipOutcome`), single flip steps (`FlipStep`),
and the three flip-choice untangling games:
* both removal and insertion choices (`ReachableRI`, `UntangleRI`),
* removal choice only (`ReachableR`, `UntangleR`),
* insertion choice only (`ReachableI`, `UntangleI`).

## Main definitions

* `Papers.arxiv_2307_00853.Point`
* `Papers.arxiv_2307_00853.orient`, `Papers.arxiv_2307_00853.ProperCross`
* `Papers.arxiv_2307_00853.SegCross`
* `Papers.arxiv_2307_00853.IsLine`, `Papers.arxiv_2307_00853.LineCrossSeg`
* `Papers.arxiv_2307_00853.linePotential`
* `Papers.arxiv_2307_00853.IsValidMultigraph`, `Papers.arxiv_2307_00853.IsMatching`
* `Papers.arxiv_2307_00853.CrossingFree`, `Papers.arxiv_2307_00853.IsUncrossable`
* `Papers.arxiv_2307_00853.IsFlipOutcome`, `Papers.arxiv_2307_00853.FlipStep`
* `Papers.arxiv_2307_00853.ReachableRI`, `Papers.arxiv_2307_00853.UntangleRI`
* `Papers.arxiv_2307_00853.ReachableR`, `Papers.arxiv_2307_00853.UntangleR`
* `Papers.arxiv_2307_00853.ReachableI`, `Papers.arxiv_2307_00853.UntangleI`
* `Papers.arxiv_2307_00853.IsConvexUntangleBoundR`
-/

public section

namespace Papers.arxiv_2307_00853

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Segments, Orientations, and Crossings -/

/-- The closed line segment in `ℝ²` determined by an unordered pair of endpoints. -/
def segSet (s : Sym2 Point) : Set Point :=
  Sym2.lift ⟨fun a b ↦ segment ℝ a b, fun a b ↦ segment_symm ℝ a b⟩ s

/-- Closed segment evaluation on an unordered pair `s(a, b)`. -/
@[simp]
theorem segSet_mk (a b : Point) : segSet s(a, b) = segment ℝ a b := by rfl

/-- The open line segment in `ℝ²` determined by an unordered pair of endpoints. -/
def openSegSet (s : Sym2 Point) : Set Point :=
  Sym2.lift ⟨fun a b ↦ openSegment ℝ a b, fun a b ↦ openSegment_symm ℝ a b⟩ s

/-- Open segment evaluation on an unordered pair `s(a, b)`. -/
@[simp]
theorem openSegSet_mk (a b : Point) : openSegSet s(a, b) = openSegment ℝ a b := by rfl

/-- Twice the signed area of triangle `(a, b, c)`, defined via `EuclideanGeometry.planarCross`. -/
def orient (a b c : Point) : ℝ :=
  EuclideanGeometry.planarCross (b - a) (c - a)

/-- Coordinate expansion of `orient`. -/
theorem orient_eq (a b c : Point) :
    orient a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp [orient, EuclideanGeometry.planarCross_def]

/-- Swapping the first two vertices negates `orient`. -/
theorem orient_swap_left (a b c : Point) : orient b a c = -orient a b c := by
  simp only [orient_eq]; ring

/-- Swapping the last two vertices negates `orient`. -/
theorem orient_swap_right (a b c : Point) : orient a c b = -orient a b c := by
  simp only [orient_eq]; ring

/-- Cyclic permutation preserves `orient`. -/
theorem orient_cycle (a b c : Point) : orient b c a = orient a b c := by
  simp only [orient_eq]; ring

/-- Repeated first and third vertices give `orient = 0`. -/
@[simp]
theorem orient_self_left (a b : Point) : orient a b a = 0 := by
  simp only [orient_eq]; ring

/-- Repeated second and third vertices give `orient = 0`. -/
@[simp]
theorem orient_self_right (a b : Point) : orient a b b = 0 := by
  simp only [orient_eq]; ring

/-- Repeated first and second vertices give `orient = 0`. -/
@[simp]
theorem orient_self_fst (a c : Point) : orient a a c = 0 := by
  simp only [orient_eq]; ring

/-- Two ordered planar segments `[a, b]` and `[c, d]` cross properly iff `c, d` lie strictly on
opposite sides of line `ab` and `a, b` lie strictly on opposite sides of line `cd`. -/
def ProperCross (a b c d : Point) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

/-- Expansion of `ProperCross`. -/
theorem properCross_iff {a b c d : Point} :
    ProperCross a b c d ↔
      orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 :=
  Iff.rfl

/-- First orientation-sign conjunct of `ProperCross`. -/
theorem ProperCross.left_lt {a b c d : Point} (h : ProperCross a b c d) :
    orient a b c * orient a b d < 0 :=
  h.1

/-- Second orientation-sign conjunct of `ProperCross`. -/
theorem ProperCross.right_lt {a b c d : Point} (h : ProperCross a b c d) :
    orient c d a * orient c d b < 0 :=
  h.2

/-- Swapping the first segment's endpoints preserves `ProperCross`. -/
theorem ProperCross.swap_left {a b c d : Point} (h : ProperCross a b c d) :
    ProperCross b a c d := by
  refine ⟨?_, by rw [mul_comm]; exact h.2⟩
  rw [orient_swap_left a b c, orient_swap_left a b d, neg_mul_neg]
  exact h.1

/-- Symmetry of `ProperCross` in the two segments. -/
theorem ProperCross.symm {a b c d : Point} (h : ProperCross a b c d) :
    ProperCross c d a b :=
  ⟨h.2, h.1⟩

/-- Swapping the second segment's endpoints preserves `ProperCross`. -/
theorem ProperCross.swap_right {a b c d : Point} (h : ProperCross a b c d) :
    ProperCross a b d c :=
  h.symm.swap_left.symm

/-- Two unordered planar segments cross properly iff their endpoints lie strictly on opposite sides
of each other's supporting lines (equivalently, their closed segments meet at a single point that
is not an endpoint of either segment). -/
def SegCross (s₁ s₂ : Sym2 Point) : Prop :=
  Sym2.lift₂
    ⟨fun a b c d ↦ ProperCross a b c d,
      fun _ _ _ _ ↦
        ⟨propext ⟨ProperCross.swap_left, ProperCross.swap_left⟩,
         propext ⟨ProperCross.swap_right, ProperCross.swap_right⟩⟩⟩ s₁ s₂

/-- Characterization of `SegCross` on explicit pairs `s(a, b)` and `s(c, d)`. -/
@[simp]
theorem segCross_mk (a b c d : Point) :
    SegCross s(a, b) s(c, d) ↔ ProperCross a b c d := by
  rfl

/-- Segment crossing is symmetric. -/
theorem SegCross.symm {s₁ s₂ : Sym2 Point} (h : SegCross s₁ s₂) : SegCross s₂ s₁ := by
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  exact ProperCross.symm h

/-- Symmetry equivalence for `SegCross`. -/
theorem segCross_comm (s₁ s₂ : Sym2 Point) : SegCross s₁ s₂ ↔ SegCross s₂ s₁ :=
  ⟨SegCross.symm, SegCross.symm⟩

/-- No segment crosses itself. -/
@[simp]
theorem not_segCross_self (s : Sym2 Point) : ¬ SegCross s s := by
  induction s using Sym2.ind with | _ a b =>
  intro h
  have h1 := h.1
  rw [orient_self_left, zero_mul] at h1
  exact lt_irrefl 0 h1

/-- Two crossing segments are distinct. -/
theorem SegCross.ne {s₁ s₂ : Sym2 Point} (h : SegCross s₁ s₂) : s₁ ≠ s₂ := by
  rintro rfl
  exact not_segCross_self s₁ h

/-- Two segments sharing an endpoint cannot cross. -/
theorem not_segCross_of_shared_endpoint {s₁ s₂ : Sym2 Point} {p : Point}
    (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) : ¬ SegCross s₁ s₂ := by
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  intro h
  simp only [Sym2.mem_iff] at hp₁ hp₂
  rcases h with ⟨h1, _⟩
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
  · rw [orient_self_left, zero_mul] at h1; exact lt_irrefl 0 h1
  · rw [orient_self_left, mul_zero] at h1; exact lt_irrefl 0 h1
  · rw [orient_self_right, zero_mul] at h1; exact lt_irrefl 0 h1
  · rw [orient_self_right, mul_zero] at h1; exact lt_irrefl 0 h1

/-- Crossing segments are non-degenerate (distinct endpoints). -/
theorem SegCross.not_isDiag_left {s₁ s₂ : Sym2 Point} (h : SegCross s₁ s₂) : ¬ s₁.IsDiag := by
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  intro hdiag
  have hab : a = b := Sym2.mk_isDiag_iff.mp hdiag
  subst hab
  have h1 := h.1
  rw [orient_self_fst, zero_mul] at h1
  exact lt_irrefl 0 h1

/-- Crossing segments are non-degenerate on the right as well. -/
theorem SegCross.not_isDiag_right {s₁ s₂ : Sym2 Point} (h : SegCross s₁ s₂) : ¬ s₂.IsDiag :=
  h.symm.not_isDiag_left

/-! ### Lines, Line Crossings, Separation, and Line Potential -/

/-- A subset of `ℝ²` represented as a `1`-dimensional nonempty affine subspace is a planar line. -/
def IsLine (L : AffineSubspace ℝ Point) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ (L : Set Point).Nonempty

/-- Characterization of `IsLine`. -/
theorem isLine_iff {L : AffineSubspace ℝ Point} :
    IsLine L ↔ Module.finrank ℝ L.direction = 1 ∧ (L : Set Point).Nonempty :=
  Iff.rfl

/-- A line `L` crosses a segment `s` if they intersect at a single point that is not an endpoint of
`s`. -/
def LineCrossSeg (L : AffineSubspace ℝ Point) (s : Sym2 Point) : Prop :=
  (∃! x : Point, x ∈ (L : Set Point) ∩ segSet s) ∧ ∀ p ∈ s, p ∉ L

/-- Characterization of `LineCrossSeg`. -/
theorem lineCrossSeg_iff {L : AffineSubspace ℝ Point} {s : Sym2 Point} :
    LineCrossSeg L s ↔ (∃! x : Point, x ∈ (L : Set Point) ∩ segSet s) ∧ ∀ p ∈ s, p ∉ L :=
  Iff.rfl

/-- A line `L` separates a finite point set `P` if `P` partitions into two nonempty parts `P₁, P₂`
such that every segment `p₁p₂` with `p₁ ∈ P₁` and `p₂ ∈ P₂` crosses `L`. -/
def LineSeparates (L : AffineSubspace ℝ Point) (P : Finset Point) : Prop :=
  ∃ P₁ P₂ : Finset Point, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧
    ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₂, LineCrossSeg L s(p₁, p₂)

/-- Characterization of `LineSeparates`. -/
theorem lineSeparates_iff {L : AffineSubspace ℝ Point} {P : Finset Point} :
    LineSeparates L P ↔
      ∃ P₁ P₂ : Finset Point, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧
        ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₂, LineCrossSeg L s(p₁, p₂) :=
  Iff.rfl

/-- A segment `s` separates a finite point set `P` if `P` partitions into two nonempty parts
`P₁, P₂` such that every segment `p₁p₂` with `p₁ ∈ P₁` and `p₂ ∈ P₂` crosses `s`. -/
def SegSeparates (s : Sym2 Point) (P : Finset Point) : Prop :=
  ∃ P₁ P₂ : Finset Point, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧
    ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₂, SegCross s s(p₁, p₂)

/-- Characterization of `SegSeparates`. -/
theorem segSeparates_iff {s : Sym2 Point} {P : Finset Point} :
    SegSeparates s P ↔
      ∃ P₁ P₂ : Finset Point, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧
        ∀ p₁ ∈ P₁, ∀ p₂ ∈ P₂, SegCross s s(p₁, p₂) :=
  Iff.rfl

/-- The line potential `λ(L, S)` counts the number of segments in the multiset `S` crossed by
`L`. -/
noncomputable def linePotential (L : AffineSubspace ℝ Point) (S : Multiset (Sym2 Point)) : ℕ := by
  classical exact (S.filter (fun s ↦ LineCrossSeg L s)).card

/-- `linePotential` of the empty multiset is `0`. -/
@[simp]
theorem linePotential_zero (L : AffineSubspace ℝ Point) : linePotential L 0 = 0 := by
  classical simp [linePotential]

/-- `linePotential` is additive on multisets. -/
theorem linePotential_add (L : AffineSubspace ℝ Point) (S₁ S₂ : Multiset (Sym2 Point)) :
    linePotential L (S₁ + S₂) = linePotential L S₁ + linePotential L S₂ := by
  classical simp [linePotential, Multiset.filter_add]

/-- `linePotential` on `cons` adds `1` if `L` crosses `s` and `0` otherwise. -/
theorem linePotential_cons (L : AffineSubspace ℝ Point) (s : Sym2 Point)
    (S : Multiset (Sym2 Point)) [Decidable (LineCrossSeg L s)] :
    linePotential L (s ::ₘ S) = (if LineCrossSeg L s then 1 else 0) + linePotential L S := by
  classical
  simp only [linePotential, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- `linePotential L S = 0` iff no segment in `S` crosses `L`. -/
theorem linePotential_eq_zero_iff {L : AffineSubspace ℝ Point} {S : Multiset (Sym2 Point)} :
    linePotential L S = 0 ↔ ∀ s ∈ S, ¬ LineCrossSeg L s := by
  classical
  simp [linePotential, Multiset.filter_eq_nil]

/-- `linePotential` is at most the cardinality of `S`. -/
theorem linePotential_le_card (L : AffineSubspace ℝ Point) (S : Multiset (Sym2 Point)) :
    linePotential L S ≤ S.card := by
  classical
  have hle : S.filter (fun s ↦ LineCrossSeg L s) ≤ S := Multiset.filter_le _ S
  simpa [linePotential] using Multiset.card_le_card hle

/-! ### Planar Multigraphs, Degrees, Matchings, and Crossing-Freeness -/

/-- A geometric multigraph `(P, S)` consists of a finite set of planar endpoints `P` in affine
general position and a multiset `S` of non-degenerate segments with endpoints in `P`. -/
def IsValidMultigraph (P : Finset Point) (S : Multiset (Sym2 Point)) : Prop :=
  EuclideanSpace.InAffineGeneralPosition (P : Set Point) ∧
    ∀ s ∈ S, ¬ s.IsDiag ∧ ∀ p ∈ s, p ∈ P

/-- Characterization of `IsValidMultigraph`. -/
theorem isValidMultigraph_iff {P : Finset Point} {S : Multiset (Sym2 Point)} :
    IsValidMultigraph P S ↔
      EuclideanSpace.InAffineGeneralPosition (P : Set Point) ∧
        ∀ s ∈ S, ¬ s.IsDiag ∧ ∀ p ∈ s, p ∈ P :=
  Iff.rfl

/-- General-position projection of `IsValidMultigraph`. -/
theorem IsValidMultigraph.generalPosition {P : Finset Point} {S : Multiset (Sym2 Point)}
    (h : IsValidMultigraph P S) : EuclideanSpace.InAffineGeneralPosition (P : Set Point) :=
  h.1

/-- Non-degeneracy of segments in a valid multigraph. -/
theorem IsValidMultigraph.not_isDiag {P : Finset Point} {S : Multiset (Sym2 Point)}
    (h : IsValidMultigraph P S) {s : Sym2 Point} (hs : s ∈ S) : ¬ s.IsDiag :=
  (h.2 s hs).1

/-- Endpoint membership for segments in a valid multigraph. -/
theorem IsValidMultigraph.mem_endpoints {P : Finset Point} {S : Multiset (Sym2 Point)}
    (h : IsValidMultigraph P S) {s : Sym2 Point} (hs : s ∈ S) {p : Point} (hp : p ∈ s) :
    p ∈ P :=
  (h.2 s hs).2 p hp

/-- Enlarging the vertex set while preserving general position preserves `IsValidMultigraph`. -/
theorem IsValidMultigraph.mono_vertices {P P' : Finset Point} {S : Multiset (Sym2 Point)}
    (h : IsValidMultigraph P S) (hsub : P ⊆ P')
    (hgen : EuclideanSpace.InAffineGeneralPosition (P' : Set Point)) :
    IsValidMultigraph P' S :=
  ⟨hgen, fun s hs ↦ ⟨(h.2 s hs).1, fun p hp ↦ hsub ((h.2 s hs).2 p hp)⟩⟩

/-- Passing to a sub-multiset of segments preserves `IsValidMultigraph`. -/
theorem IsValidMultigraph.mono_segments {P : Finset Point} {S S' : Multiset (Sym2 Point)}
    (h : IsValidMultigraph P S) (hsub : S' ≤ S) : IsValidMultigraph P S' :=
  ⟨h.1, fun s hs ↦ h.2 s (Multiset.mem_of_le hsub hs)⟩

/-- A multiset `S` of segments is a matching if no two segments in `S` share an endpoint (counting
multiplicity, so no segment appears twice either). -/
def IsMatching (S : Multiset (Sym2 Point)) : Prop :=
  ∀ R s₁ s₂, S = s₁ ::ₘ s₂ ::ₘ R → ∀ p : Point, ¬ (p ∈ s₁ ∧ p ∈ s₂)

/-- The degree of a point `p` in `S`, i.e., the number of segments in `S` incident to `p`. -/
noncomputable def vertexDegree (S : Multiset (Sym2 Point)) (p : Point) : ℕ := by
  classical exact (S.filter (fun s ↦ p ∈ s)).card

/-- `vertexDegree` of the empty multiset is `0`. -/
@[simp]
theorem vertexDegree_zero (p : Point) : vertexDegree 0 p = 0 := by
  classical simp [vertexDegree]

/-- `vertexDegree` is additive on multisets. -/
theorem vertexDegree_add (S₁ S₂ : Multiset (Sym2 Point)) (p : Point) :
    vertexDegree (S₁ + S₂) p = vertexDegree S₁ p + vertexDegree S₂ p := by
  classical simp [vertexDegree, Multiset.filter_add]

/-- `vertexDegree` on `cons`. -/
theorem vertexDegree_cons (s : Sym2 Point) (S : Multiset (Sym2 Point)) (p : Point)
    [Decidable (p ∈ s)] :
    vertexDegree (s ::ₘ S) p = (if p ∈ s then 1 else 0) + vertexDegree S p := by
  classical
  simp only [vertexDegree, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- A segment multiset is a matching iff every vertex has degree at most `1`. -/
theorem isMatching_iff_vertexDegree_le_one {S : Multiset (Sym2 Point)} :
    IsMatching S ↔ ∀ p : Point, vertexDegree S p ≤ 1 := by
  classical
  constructor
  · intro hM p
    by_contra hgt
    push Not at hgt
    have hcard : 2 ≤ (S.filter (fun s ↦ p ∈ s)).card := hgt
    have hpos₁ : 0 < (S.filter (fun s ↦ p ∈ s)).card := by omega
    obtain ⟨s₁, hs₁⟩ := Multiset.card_pos_iff_exists_mem.mp hpos₁
    have hcons₁ : S.filter (fun s ↦ p ∈ s) = s₁ ::ₘ (S.filter (fun s ↦ p ∈ s)).erase s₁ :=
      (Multiset.cons_erase hs₁).symm
    have hcard₂ : 0 < ((S.filter (fun s ↦ p ∈ s)).erase s₁).card := by
      rw [hcons₁, Multiset.card_cons] at hcard; omega
    obtain ⟨s₂, hs₂⟩ := Multiset.card_pos_iff_exists_mem.mp hcard₂
    have hsub : ({s₁, s₂} : Multiset (Sym2 Point)) ≤ S := by
      have h1 : s₁ ::ₘ s₂ ::ₘ 0 ≤ S.filter (fun s ↦ p ∈ s) := by
        rw [hcons₁]
        exact Multiset.cons_le_cons s₁ (Multiset.singleton_le.mpr hs₂)
      exact h1.trans (Multiset.filter_le _ S)
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hsub
    have hEq : S = s₁ ::ₘ s₂ ::ₘ R := by
      rw [hR]; simp
    have hp₁ : p ∈ s₁ := (Multiset.mem_filter.mp hs₁).2
    have hp₂ : p ∈ s₂ := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hs₂)).2
    exact hM R s₁ s₂ hEq p ⟨hp₁, hp₂⟩
  · intro hdeg R s₁ s₂ hEq p ⟨hp₁, hp₂⟩
    have hle := hdeg p
    rw [hEq, vertexDegree_cons, vertexDegree_cons] at hle
    simp [hp₁, hp₂] at hle

/-- The number of `T`-segments in `S`, i.e., segments having at least one endpoint in `T`. -/
noncomputable def tSegCount (T : Finset Point) (S : Multiset (Sym2 Point)) : ℕ := by
  classical exact (S.filter (fun s ↦ ∃ q ∈ T, q ∈ s)).card

/-- `tSegCount` is additive on multisets. -/
theorem tSegCount_add (T : Finset Point) (S₁ S₂ : Multiset (Sym2 Point)) :
    tSegCount T (S₁ + S₂) = tSegCount T S₁ + tSegCount T S₂ := by
  classical simp [tSegCount, Multiset.filter_add]

/-- `tSegCount` of the empty multiset is `0`. -/
@[simp]
theorem tSegCount_zero (T : Finset Point) : tSegCount T 0 = 0 := by
  classical simp [tSegCount]

/-- `tSegCount` on `cons`. -/
theorem tSegCount_cons (T : Finset Point) (s : Sym2 Point) (S : Multiset (Sym2 Point))
    [Decidable (∃ q ∈ T, q ∈ s)] :
    tSegCount T (s ::ₘ S) = (if ∃ q ∈ T, q ∈ s then 1 else 0) + tSegCount T S := by
  classical
  simp only [tSegCount, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- `tSegCount` is monotone in the point set `T`. -/
theorem tSegCount_mono_left {T₁ T₂ : Finset Point} (hsub : T₁ ⊆ T₂)
    (S : Multiset (Sym2 Point)) : tSegCount T₁ S ≤ tSegCount T₂ S := by
  classical
  simp only [tSegCount]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro s
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (let ⟨q, hq, hqs⟩ := h1; ⟨q, hsub hq, hqs⟩) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- `tSegCount` is at most the cardinality of `S`. -/
theorem tSegCount_le_card (T : Finset Point) (S : Multiset (Sym2 Point)) :
    tSegCount T S ≤ S.card := by
  classical
  have hle : S.filter (fun s ↦ ∃ q ∈ T, q ∈ s) ≤ S := Multiset.filter_le _ S
  simpa [tSegCount] using Multiset.card_le_card hle

/-- The sum of the degrees in `S` of all points in `T` (counting `TT`-segments twice and
`CT`-segments once). -/
noncomputable def degSum (T : Finset Point) (S : Multiset (Sym2 Point)) : ℕ :=
  ∑ q ∈ T, vertexDegree S q

/-- `degSum` is additive on multisets. -/
theorem degSum_add (T : Finset Point) (S₁ S₂ : Multiset (Sym2 Point)) :
    degSum T (S₁ + S₂) = degSum T S₁ + degSum T S₂ := by
  simp only [degSum, vertexDegree_add, Finset.sum_add_distrib]

/-- `degSum` of the empty multiset is `0`. -/
@[simp]
theorem degSum_zero (T : Finset Point) : degSum T 0 = 0 := by
  simp [degSum]

/-- `degSum` on `cons`. -/
theorem degSum_cons (T : Finset Point) (s : Sym2 Point) (S : Multiset (Sym2 Point))
    [∀ q, Decidable (q ∈ s)] :
    degSum T (s ::ₘ S) = (∑ q ∈ T, if q ∈ s then 1 else 0) + degSum T S := by
  classical
  simp only [degSum, vertexDegree_cons, Finset.sum_add_distrib]

/-- `tSegCount T S ≤ degSum T S`. -/
theorem tSegCount_le_degSum (T : Finset Point) (S : Multiset (Sym2 Point)) :
    tSegCount T S ≤ degSum T S := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    have hstep : tSegCount T (s ::ₘ S) ≤ tSegCount T S + ∑ q ∈ T, (if q ∈ s then 1 else 0) := by
      simp only [tSegCount, Multiset.filter_cons]
      split_ifs with h
      · obtain ⟨q, hqT, hqs⟩ := h
        rw [Multiset.card_add, Multiset.card_singleton]
        have hpos : 1 ≤ ∑ r ∈ T, (if r ∈ s then 1 else 0) := by
          calc 1 = (if q ∈ s then 1 else 0) := by simp [hqs]
            _ ≤ ∑ r ∈ T, (if r ∈ s then 1 else 0) :=
              Finset.single_le_sum (f := fun r ↦ if r ∈ s then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hqT
        omega
      · rw [zero_add]
        exact Nat.le_add_right _ _
    have hdeg : degSum T (s ::ₘ S) = (∑ q ∈ T, (if q ∈ s then 1 else 0)) + degSum T S := by
      simp only [degSum, vertexDegree_cons, Finset.sum_add_distrib]
    omega

/-- A multiset `S` of segments is crossing-free if no two segments in `S` cross. -/
def CrossingFree (S : Multiset (Sym2 Point)) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ SegCross s₁ s₂

/-- Characterization of `CrossingFree`. -/
theorem crossingFree_iff {S : Multiset (Sym2 Point)} :
    CrossingFree S ↔ ∀ s₁ ∈ S, ∀ s₂ ∈ S, ¬ SegCross s₁ s₂ :=
  Iff.rfl

/-- The empty multiset is crossing-free. -/
@[simp]
theorem crossingFree_zero : CrossingFree 0 := by
  intro s₁ hs₁; simp at hs₁

/-- A singleton multiset is crossing-free. -/
@[simp]
theorem crossingFree_singleton (s : Sym2 Point) : CrossingFree {s} := by
  intro s₁ hs₁ s₂ hs₂
  rw [Multiset.mem_singleton] at hs₁ hs₂
  subst hs₁; subst hs₂
  exact not_segCross_self _

/-- Any multiset of at most one segment is crossing-free. -/
theorem crossingFree_of_card_le_one {S : Multiset (Sym2 Point)} (h : S.card ≤ 1) :
    CrossingFree S := by
  induction S using Multiset.induction_on with
  | empty => exact crossingFree_zero
  | cons s R _ =>
    rw [Multiset.card_cons] at h
    have hR : R = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hR
    exact crossingFree_singleton s

/-- Crossing-freeness is hereditary under sub-multisets. -/
theorem CrossingFree.mono {S₁ S₂ : Multiset (Sym2 Point)} (h : CrossingFree S₂) (hle : S₁ ≤ S₂) :
    CrossingFree S₁ :=
  fun s₁ hs₁ s₂ hs₂ ↦ h s₁ (Multiset.mem_of_le hle hs₁) s₂ (Multiset.mem_of_le hle hs₂)

/-- A segment `s` is uncrossable with respect to vertex set `P` if no segment between points of `P`
crosses `s`. -/
def IsUncrossable (P : Finset Point) (s : Sym2 Point) : Prop :=
  ∀ p₁ ∈ P, ∀ p₂ ∈ P, ¬ SegCross s s(p₁, p₂)

/-- Characterization of `IsUncrossable`. -/
theorem isUncrossable_iff {P : Finset Point} {s : Sym2 Point} :
    IsUncrossable P s ↔ ∀ p₁ ∈ P, ∀ p₂ ∈ P, ¬ SegCross s s(p₁, p₂) :=
  Iff.rfl

/-! ### Flips and Untangling Games (RI, R, and I) -/

/-- `(t₁, t₂)` is one of the two valid flip outcomes of crossing segments `(s₁, s₂)`: replacing
`{ab, cd}` by `{ac, bd}` or `{ad, bc}`. -/
def IsFlipOutcome (s₁ s₂ t₁ t₂ : Sym2 Point) : Prop :=
  SegCross s₁ s₂ ∧ ∃ a b c d : Point, s₁ = s(a, b) ∧ s₂ = s(c, d) ∧
    (({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, c), s(b, d)} ∨
      ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, d), s(b, c)})

/-- Characterization of `IsFlipOutcome`. -/
theorem isFlipOutcome_iff {s₁ s₂ t₁ t₂ : Sym2 Point} :
    IsFlipOutcome s₁ s₂ t₁ t₂ ↔
      SegCross s₁ s₂ ∧ ∃ a b c d : Point, s₁ = s(a, b) ∧ s₂ = s(c, d) ∧
        (({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, c), s(b, d)} ∨
          ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, d), s(b, c)}) :=
  Iff.rfl

/-- The two input segments of a flip cross each other. -/
theorem IsFlipOutcome.segCross {s₁ s₂ t₁ t₂ : Sym2 Point} (h : IsFlipOutcome s₁ s₂ t₁ t₂) :
    SegCross s₁ s₂ :=
  h.1

/-- Symmetry of `IsFlipOutcome` in the output pair. -/
theorem IsFlipOutcome.swap_out {s₁ s₂ t₁ t₂ : Sym2 Point} (h : IsFlipOutcome s₁ s₂ t₁ t₂) :
    IsFlipOutcome s₁ s₂ t₂ t₁ := by
  rcases h with ⟨hcr, a, b, c, d, hs₁, hs₂, hout⟩
  refine ⟨hcr, a, b, c, d, hs₁, hs₂, ?_⟩
  have hpair : ({t₂, t₁} : Multiset (Sym2 Point)) = {t₁, t₂} := Multiset.pair_comm t₂ t₁
  rwa [hpair]

/-- Symmetry of `IsFlipOutcome` in the input pair. -/
theorem IsFlipOutcome.symm_in {s₁ s₂ t₁ t₂ : Sym2 Point} (h : IsFlipOutcome s₁ s₂ t₁ t₂) :
    IsFlipOutcome s₂ s₁ t₁ t₂ := by
  rcases h with ⟨hcr, a, b, c, d, hs₁, hs₂, hout⟩
  refine ⟨hcr.symm, c, d, a, b, hs₂, hs₁, ?_⟩
  rcases hout with h1 | h2
  · left
    simpa [Sym2.eq_swap] using h1
  · right
    rw [h2, Sym2.eq_swap (a := a) (b := d), Sym2.eq_swap (a := b) (b := c), Multiset.pair_comm]

/-- Explicit constructor for the first flip outcome of `s(a, b)` and `s(c, d)`. -/
theorem isFlipOutcome_left {a b c d : Point} (h : SegCross s(a, b) s(c, d)) :
    IsFlipOutcome s(a, b) s(c, d) s(a, c) s(b, d) :=
  ⟨h, a, b, c, d, rfl, rfl, Or.inl rfl⟩

/-- Explicit constructor for the second flip outcome of `s(a, b)` and `s(c, d)`. -/
theorem isFlipOutcome_right {a b c d : Point} (h : SegCross s(a, b) s(c, d)) :
    IsFlipOutcome s(a, b) s(c, d) s(a, d) s(b, c) :=
  ⟨h, a, b, c, d, rfl, rfl, Or.inr rfl⟩

/-- Every flip outcome of `s(a, b)` and `s(c, d)` has unordered pair equal to `{s(a, c), s(b, d)}`
or `{s(a, d), s(b, c)}`. -/
theorem IsFlipOutcome.pair_eq {a b c d : Point} {t₁ t₂ : Sym2 Point}
    (h : IsFlipOutcome s(a, b) s(c, d) t₁ t₂) :
    ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, c), s(b, d)} ∨
      ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, d), s(b, c)} := by
  rcases h with ⟨_, a', b', c', d', hs₁, hs₂, hout⟩
  rw [Sym2.eq_iff] at hs₁ hs₂
  rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hout
  · rcases hout with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · rcases hout with h1 | h2
    · right; rw [h1, Multiset.pair_comm]
    · left; rw [h2, Multiset.pair_comm]
  · rcases hout with h1 | h2
    · left; rw [h1, Multiset.pair_comm]
    · right; rw [h2, Multiset.pair_comm]

/-- Any inserted segment of a flip outcome is non-degenerate and its endpoints belong to the
endpoints of the two removed segments. -/
theorem IsFlipOutcome.out_nondeg_and_mem {s₁ s₂ t₁ t₂ : Sym2 Point}
    (h : IsFlipOutcome s₁ s₂ t₁ t₂) {t : Sym2 Point} (ht : t = t₁ ∨ t = t₂) :
    ¬ t.IsDiag ∧ ∀ p ∈ t, p ∈ s₁ ∨ p ∈ s₂ := by
  rcases h with ⟨hcr, a, b, c, d, rfl, rfl, hout⟩
  have hac : a ≠ c := fun heq ↦
    not_segCross_of_shared_endpoint (p := a) (by simp) (by simp [heq]) hcr
  have had : a ≠ d := fun heq ↦
    not_segCross_of_shared_endpoint (p := a) (by simp) (by simp [heq]) hcr
  have hbc : b ≠ c := fun heq ↦
    not_segCross_of_shared_endpoint (p := b) (by simp) (by simp [heq]) hcr
  have hbd : b ≠ d := fun heq ↦
    not_segCross_of_shared_endpoint (p := b) (by simp) (by simp [heq]) hcr
  have htmem : t ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by
    rcases ht with rfl | rfl <;> simp
  rcases hout with h1 | h2
  · rw [h1] at htmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at htmem
    rcases htmem with rfl | rfl
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hac, fun p hp ↦ by
        simp only [Sym2.mem_iff] at hp ⊢; rcases hp with rfl | rfl <;> simp⟩
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hbd, fun p hp ↦ by
        simp only [Sym2.mem_iff] at hp ⊢; rcases hp with rfl | rfl <;> simp⟩
  · rw [h2] at htmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at htmem
    rcases htmem with rfl | rfl
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr had, fun p hp ↦ by
        simp only [Sym2.mem_iff] at hp ⊢; rcases hp with rfl | rfl <;> simp⟩
    · exact ⟨Sym2.mk_isDiag_iff.not.mpr hbc, fun p hp ↦ by
        simp only [Sym2.mem_iff] at hp ⊢; rcases hp with rfl | rfl <;> simp⟩

/-- `vertexDegree` on a singleton multiset. -/
theorem vertexDegree_singleton (s : Sym2 Point) (p : Point) [Decidable (p ∈ s)] :
    vertexDegree {s} p = if p ∈ s then 1 else 0 := by
  classical
  rw [← Multiset.cons_zero, vertexDegree_cons, vertexDegree_zero, add_zero]

/-- A flip preserves the degree of every point `p` in the plane. -/
theorem IsFlipOutcome.vertexDegree_eq {s₁ s₂ t₁ t₂ : Sym2 Point}
    (h : IsFlipOutcome s₁ s₂ t₁ t₂) (R : Multiset (Sym2 Point)) (p : Point) :
    vertexDegree (t₁ ::ₘ t₂ ::ₘ R) p = vertexDegree (s₁ ::ₘ s₂ ::ₘ R) p := by
  classical
  rcases h with ⟨hcr, a, b, c, d, rfl, rfl, hout⟩
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hcr.not_isDiag_left
  have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp hcr.not_isDiag_right
  have hac : a ≠ c := fun heq ↦
    not_segCross_of_shared_endpoint (p := a) (by simp) (by simp [heq]) hcr
  have had : a ≠ d := fun heq ↦
    not_segCross_of_shared_endpoint (p := a) (by simp) (by simp [heq]) hcr
  have hbc : b ≠ c := fun heq ↦
    not_segCross_of_shared_endpoint (p := b) (by simp) (by simp [heq]) hcr
  have hbd : b ≠ d := fun heq ↦
    not_segCross_of_shared_endpoint (p := b) (by simp) (by simp [heq]) hcr
  have hcons : t₁ ::ₘ t₂ ::ₘ R = ({t₁, t₂} : Multiset (Sym2 Point)) + R := by simp
  have hcons' : s(a, b) ::ₘ s(c, d) ::ₘ R = ({s(a, b), s(c, d)} : Multiset (Sym2 Point)) + R := by
    simp
  rw [hcons, hcons', vertexDegree_add, vertexDegree_add]
  congr 1
  rcases hout with h1 | h2
  · rw [h1]
    simp only [Multiset.insert_eq_cons, vertexDegree_cons, vertexDegree_singleton, Sym2.mem_iff]
    by_cases hpa : p = a <;> by_cases hpb : p = b <;>
      by_cases hpc : p = c <;> by_cases hpd : p = d <;> simp_all
  · rw [h2]
    simp only [Multiset.insert_eq_cons, vertexDegree_cons, vertexDegree_singleton, Sym2.mem_iff]
    by_cases hpa : p = a <;> by_cases hpb : p = b <;>
      by_cases hpc : p = c <;> by_cases hpd : p = d <;> simp_all

/-- A flip preserves `IsValidMultigraph P`. -/
theorem IsFlipOutcome.validMultigraph {P : Finset Point} {R : Multiset (Sym2 Point)}
    {s₁ s₂ t₁ t₂ : Sym2 Point} (hval : IsValidMultigraph P (s₁ ::ₘ s₂ ::ₘ R))
    (hflip : IsFlipOutcome s₁ s₂ t₁ t₂) :
    IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) := by
  refine ⟨hval.1, fun s hs ↦ ?_⟩
  rcases Multiset.mem_cons.mp hs with rfl | hs'
  · obtain ⟨hnd, hmem⟩ := hflip.out_nondeg_and_mem (Or.inl rfl)
    refine ⟨hnd, fun p hp ↦ ?_⟩
    rcases hmem p hp with h1 | h2
    · exact (hval.2 s₁ (by simp)).2 p h1
    · exact (hval.2 s₂ (by simp)).2 p h2
  · rcases Multiset.mem_cons.mp hs' with rfl | hs''
    · obtain ⟨hnd, hmem⟩ := hflip.out_nondeg_and_mem (Or.inr rfl)
      refine ⟨hnd, fun p hp ↦ ?_⟩
      rcases hmem p hp with h1 | h2
      · exact (hval.2 s₁ (by simp)).2 p h1
      · exact (hval.2 s₂ (by simp)).2 p h2
    · exact hval.2 s (by simp [hs''])

/-- A flip preserves `IsMatching`. -/
theorem IsFlipOutcome.isMatching {R : Multiset (Sym2 Point)} {s₁ s₂ t₁ t₂ : Sym2 Point}
    (hM : IsMatching (s₁ ::ₘ s₂ ::ₘ R)) (hflip : IsFlipOutcome s₁ s₂ t₁ t₂) :
    IsMatching (t₁ ::ₘ t₂ ::ₘ R) := by
  rw [isMatching_iff_vertexDegree_le_one] at hM ⊢
  intro p
  rw [hflip.vertexDegree_eq R p]
  exact hM p

/-- A single valid flip step transforming multiset `S` into `S'`. -/
def FlipStep (S S' : Multiset (Sym2 Point)) : Prop :=
  ∃ R s₁ s₂ t₁ t₂, S = s₁ ::ₘ s₂ ::ₘ R ∧ S' = t₁ ::ₘ t₂ ::ₘ R ∧ IsFlipOutcome s₁ s₂ t₁ t₂

/-- Characterization of `FlipStep`. -/
theorem flipStep_iff {S S' : Multiset (Sym2 Point)} :
    FlipStep S S' ↔
      ∃ R s₁ s₂ t₁ t₂, S = s₁ ::ₘ s₂ ::ₘ R ∧ S' = t₁ ::ₘ t₂ ::ₘ R ∧ IsFlipOutcome s₁ s₂ t₁ t₂ :=
  Iff.rfl

/-- A flip step preserves the number of segments. -/
theorem FlipStep.card_eq {S S' : Multiset (Sym2 Point)} (h : FlipStep S S') :
    S'.card = S.card := by
  rcases h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, _⟩
  simp

/-- A flip step preserves the degree of every vertex. -/
theorem FlipStep.vertexDegree_eq {S S' : Multiset (Sym2 Point)} (h : FlipStep S S') (p : Point) :
    vertexDegree S' p = vertexDegree S p := by
  rcases h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hflip⟩
  exact hflip.vertexDegree_eq R p

/-- A flip step preserves `degSum T`. -/
theorem FlipStep.degSum_eq {S S' : Multiset (Sym2 Point)} (h : FlipStep S S') (T : Finset Point) :
    degSum T S' = degSum T S := by
  simp only [degSum, h.vertexDegree_eq]

/-- A flip step preserves `IsValidMultigraph P`. -/
theorem FlipStep.validMultigraph {P : Finset Point} {S S' : Multiset (Sym2 Point)}
    (hval : IsValidMultigraph P S) (h : FlipStep S S') : IsValidMultigraph P S' := by
  rcases h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hflip⟩
  exact hflip.validMultigraph hval

/-- A flip step preserves `IsMatching`. -/
theorem FlipStep.isMatching {S S' : Multiset (Sym2 Point)}
    (hM : IsMatching S) (h : FlipStep S S') : IsMatching S' := by
  rcases h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hflip⟩
  exact hflip.isMatching hM

/-- Adding untouched segments preserves a flip step. -/
theorem FlipStep.add_right {S S' : Multiset (Sym2 Point)} (h : FlipStep S S')
    (U : Multiset (Sym2 Point)) : FlipStep (S + U) (S' + U) := by
  rcases h with ⟨R, s₁, s₂, t₁, t₂, rfl, rfl, hflip⟩
  exact ⟨R + U, s₁, s₂, t₁, t₂, by simp, by simp, hflip⟩

/-- Reachability of predicate `Q` from `S` in at most `k` flips using **both removal and insertion
choices** (RI). -/
inductive ReachableRI (Q : Multiset (Sym2 Point) → Prop) : Multiset (Sym2 Point) → ℕ → Prop
  | done {S : Multiset (Sym2 Point)} {k : ℕ} (hQ : Q S) : ReachableRI Q S k
  | step {S S' : Multiset (Sym2 Point)} {k : ℕ} (hflip : FlipStep S S')
      (hnext : ReachableRI Q S' k) : ReachableRI Q S (k + 1)

/-- `S` can be untangled in at most `k` flips using both removal and insertion choices (RI). -/
abbrev UntangleRI (S : Multiset (Sym2 Point)) (k : ℕ) : Prop :=
  ReachableRI CrossingFree S k

/-- Monotonicity of `ReachableRI` in the step budget. -/
theorem ReachableRI.mono_budget {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k₁ k₂ : ℕ} (h : ReachableRI Q S k₁) (hle : k₁ ≤ k₂) : ReachableRI Q S k₂ := by
  induction h generalizing k₂ with
  | done hQ => exact ReachableRI.done hQ
  | @step S S' k hflip _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsucc : k + 1 + m = (k + m) + 1 := by omega
    rw [hsucc]
    exact ReachableRI.step hflip (ih (by omega))

/-- Monotonicity of `ReachableRI` in the target predicate. -/
theorem ReachableRI.mono_pred {Q₁ Q₂ : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k : ℕ} (h : ReachableRI Q₁ S k) (himp : ∀ S', Q₁ S' → Q₂ S') : ReachableRI Q₂ S k := by
  induction h with
  | done hQ => exact ReachableRI.done (himp _ hQ)
  | step hflip _ ih => exact ReachableRI.step hflip ih

/-- Sequential composition of `ReachableRI` phases. -/
theorem ReachableRI.trans {Q₁ Q₂ : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k₁ k₂ : ℕ} (h₁ : ReachableRI Q₁ S k₁) (h₂ : ∀ S', Q₁ S' → ReachableRI Q₂ S' k₂) :
    ReachableRI Q₂ S (k₁ + k₂) := by
  induction h₁ with
  | done hQ => exact (h₂ _ hQ).mono_budget (Nat.le_add_left k₂ _)
  | step hflip _ ih =>
    rw [Nat.succ_add]
    exact ReachableRI.step hflip ih

/-- Reachability of predicate `Q` from `S` in at most `k` flips using **only removal choice** (R):
the strategy picks a crossing pair `(s₁, s₂)` and must succeed for **both** insertion outcomes. -/
inductive ReachableR (Q : Multiset (Sym2 Point) → Prop) : Multiset (Sym2 Point) → ℕ → Prop
  | done {S : Multiset (Sym2 Point)} {k : ℕ} (hQ : Q S) : ReachableR Q S k
  | step {S R : Multiset (Sym2 Point)} {s₁ s₂ : Sym2 Point} {k : ℕ}
      (hS : S = s₁ ::ₘ s₂ ::ₘ R) (hcr : SegCross s₁ s₂)
      (hnext : ∀ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ → ReachableR Q (t₁ ::ₘ t₂ ::ₘ R) k) :
      ReachableR Q S (k + 1)

/-- `S` can be untangled in at most `k` flips using only removal choice (R). -/
abbrev UntangleR (S : Multiset (Sym2 Point)) (k : ℕ) : Prop :=
  ReachableR CrossingFree S k

/-- Monotonicity of `ReachableR` in the step budget. -/
theorem ReachableR.mono_budget {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k₁ k₂ : ℕ} (h : ReachableR Q S k₁) (hle : k₁ ≤ k₂) : ReachableR Q S k₂ := by
  induction h generalizing k₂ with
  | done hQ => exact ReachableR.done hQ
  | @step S R s₁ s₂ k hS hcr _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsucc : k + 1 + m = (k + m) + 1 := by omega
    rw [hsucc]
    exact ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ih t₁ t₂ hf (by omega))

/-- Monotonicity of `ReachableR` in the target predicate. -/
theorem ReachableR.mono_pred {Q₁ Q₂ : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k : ℕ} (h : ReachableR Q₁ S k) (himp : ∀ S', Q₁ S' → Q₂ S') : ReachableR Q₂ S k := by
  induction h with
  | done hQ => exact ReachableR.done (himp _ hQ)
  | step hS hcr _ ih => exact ReachableR.step hS hcr ih

/-- Sequential composition of `ReachableR` phases. -/
theorem ReachableR.trans {Q₁ Q₂ : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k₁ k₂ : ℕ} (h₁ : ReachableR Q₁ S k₁) (h₂ : ∀ S', Q₁ S' → ReachableR Q₂ S' k₂) :
    ReachableR Q₂ S (k₁ + k₂) := by
  induction h₁ with
  | done hQ => exact (h₂ _ hQ).mono_budget (Nat.le_add_left k₂ _)
  | step hS hcr _ ih =>
    rw [Nat.succ_add]
    exact ReachableR.step hS hcr ih

/-- Any removal-choice strategy also yields a removal-and-insertion-choice sequence of the same
length. -/
theorem ReachableR.toRI {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (h : ReachableR Q S k) : ReachableRI Q S k := by
  induction h with
  | done hQ => exact ReachableRI.done hQ
  | @step S R s₁ s₂ k hS hcr _ ih =>
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hf : IsFlipOutcome s(a, b) s(c, d) s(a, c) s(b, d) := isFlipOutcome_left hcr
    exact ReachableRI.step ⟨R, s(a, b), s(c, d), s(a, c), s(b, d), hS, rfl, hf⟩ (ih _ _ hf)

/-- Reachability of predicate `Q` from `S` in at most `k` flips using **only insertion choice** (I):
for **every** crossing pair `(s₁, s₂)` removed by an adversary, the strategy chooses an insertion
outcome `(t₁, t₂)` that reaches `Q` within the remaining budget. -/
def ReachableI (Q : Multiset (Sym2 Point) → Prop) : Multiset (Sym2 Point) → ℕ → Prop
  | S, 0 => Q S
  | S, k + 1 =>
    Q S ∨ ∀ R s₁ s₂, S = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧ ReachableI Q (t₁ ::ₘ t₂ ::ₘ R) k

/-- `S` can be untangled in at most `k` flips using only insertion choice (I). -/
abbrev UntangleI (S : Multiset (Sym2 Point)) (k : ℕ) : Prop :=
  ReachableI CrossingFree S k

/-- Base characterization of `ReachableI` at step budget `0`. -/
@[simp]
theorem reachableI_zero_iff {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} :
    ReachableI Q S 0 ↔ Q S :=
  Iff.rfl

/-- Recursive characterization of `ReachableI` at step budget `k + 1`. -/
theorem reachableI_succ_iff {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ} :
    ReachableI Q S (k + 1) ↔
      Q S ∨ ∀ R s₁ s₂, S = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
        ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧ ReachableI Q (t₁ ::ₘ t₂ ::ₘ R) k :=
  Iff.rfl

/-- Base constructor for `ReachableI`. -/
theorem ReachableI.done {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (hQ : Q S) : ReachableI Q S k := by
  cases k with
  | zero => exact hQ
  | succ k => exact Or.inl hQ

/-- Step constructor for `ReachableI`. -/
theorem ReachableI.step {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (h : ∀ R s₁ s₂, S = s₁ ::ₘ s₂ ::ₘ R → SegCross s₁ s₂ →
      ∃ t₁ t₂, IsFlipOutcome s₁ s₂ t₁ t₂ ∧ ReachableI Q (t₁ ::ₘ t₂ ::ₘ R) k) :
    ReachableI Q S (k + 1) :=
  Or.inr h

/-- Monotonicity of `ReachableI` in the step budget. -/
theorem ReachableI.mono_budget {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)}
    {k₁ k₂ : ℕ} (h : ReachableI Q S k₁) (hle : k₁ ≤ k₂) : ReachableI Q S k₂ := by
  induction k₁ generalizing S k₂ with
  | zero => exact ReachableI.done h
  | succ k₁ ih =>
    rcases h with hQ | hstep
    · exact ReachableI.done hQ
    · obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
      refine ReachableI.step (fun R s₁ s₂ hS hcr ↦ ?_)
      obtain ⟨t₁, t₂, hf, hnext⟩ := hstep R s₁ s₂ hS hcr
      exact ⟨t₁, t₂, hf, ih hnext (by omega)⟩

/-- Any insertion-choice untangle strategy yields a removal-and-insertion-choice untangle sequence
of the same length. -/
theorem UntangleI.toRI {S : Multiset (Sym2 Point)} {k : ℕ} (h : UntangleI S k) :
    UntangleRI S k := by
  induction k generalizing S with
  | zero => exact ReachableRI.done h
  | succ k ih =>
    rcases h with hcf | hstep
    · exact ReachableRI.done hcf
    · classical
      by_cases hcf : CrossingFree S
      · exact ReachableRI.done hcf
      · unfold CrossingFree at hcf
        push Not at hcf
        obtain ⟨s₁, hs₁, s₂, hs₂, hcr⟩ := hcf
        have hne : s₁ ≠ s₂ := hcr.ne
        have hs₂' : s₂ ∈ S.erase s₁ := (Multiset.mem_erase_of_ne hne.symm).mpr hs₂
        have hS : S = s₁ ::ₘ s₂ ::ₘ (S.erase s₁).erase s₂ := by
          rw [Multiset.cons_erase hs₂', Multiset.cons_erase hs₁]
        obtain ⟨t₁, t₂, hf, hnext⟩ := hstep _ s₁ s₂ hS hcr
        exact ReachableRI.step ⟨(S.erase s₁).erase s₂, s₁, s₂, t₁, t₂, hS, rfl, hf⟩ (ih hnext)

/-- A function `d : ℕ → ℕ` is a convex untangling bound under removal choice (`d_conv` in
Theorems 3.4, 3.5, and 3.7) if every multigraph of at most `n` segments with endpoints in convex
position can be untangled in at most `d n` flips using only removal choice. -/
def IsConvexUntangleBoundR (d : ℕ → ℕ) : Prop :=
  ∀ (C : Finset Point) (S : Multiset (Sym2 Point)),
    EuclideanGeometry.IsInConvexPosition C →
    IsValidMultigraph C S →
    ∀ n : ℕ, S.card ≤ n → UntangleR S (d n)

/-- `tSegCount` on a singleton `{q}` equals `vertexDegree S q`. -/
theorem tSegCount_singleton (q : Point) (S : Multiset (Sym2 Point)) :
    tSegCount {q} S = vertexDegree S q := by
  classical
  simp only [tSegCount, vertexDegree]
  congr 1
  apply Multiset.filter_congr
  intro s _
  simp

/-- `vertexDegree` as filtered multiset cardinality. -/
theorem vertexDegree_eq_card_filter (S : Multiset (Sym2 Point)) (p : Point)
    [DecidablePred (fun s : Sym2 Point ↦ p ∈ s)] :
    vertexDegree S p = (S.filter (fun s ↦ p ∈ s)).card := by
  simp only [vertexDegree]
  congr 1
  ext s
  simp [Multiset.count_filter]

/-- `tSegCount` as filtered multiset cardinality. -/
theorem tSegCount_eq_card_filter (T : Finset Point) (S : Multiset (Sym2 Point))
    [DecidablePred (fun s : Sym2 Point ↦ ∃ q ∈ T, q ∈ s)] :
    tSegCount T S = (S.filter (fun s ↦ ∃ q ∈ T, q ∈ s)).card := by
  simp only [tSegCount]
  congr 1
  ext s
  simp [Multiset.count_filter]

/-- `degSum` as a finite sum of vertex degrees. -/
theorem degSum_eq_sum (T : Finset Point) (S : Multiset (Sym2 Point)) :
    degSum T S = ∑ q ∈ T, vertexDegree S q := by
  rfl

/-- Applying a convex untangling bound `IsConvexUntangleBoundR d`. -/
theorem IsConvexUntangleBoundR.untangleR {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {C : Finset Point} {S : Multiset (Sym2 Point)}
    (hconv : EuclideanGeometry.IsInConvexPosition C) (hv : IsValidMultigraph C S)
    {n : ℕ} (hcard : S.card ≤ n) : UntangleR S (d n) :=
  hd C S hconv hv n hcard

/-- Characterization of `IsConvexUntangleBoundR`. -/
theorem isConvexUntangleBoundR_iff {d : ℕ → ℕ} :
    IsConvexUntangleBoundR d ↔
      ∀ (C : Finset Point) (S : Multiset (Sym2 Point)),
        EuclideanGeometry.IsInConvexPosition C →
        IsValidMultigraph C S →
        ∀ n : ℕ, S.card ≤ n → UntangleR S (d n) :=
  Iff.rfl

/-- Unordered-pair characterization of `IsFlipOutcome` for concrete endpoints `s(a, b)` and
`s(c, d)`. -/
theorem isFlipOutcome_pair_eq {a b c d : Point} {t₁ t₂ : Sym2 Point}
    (h : IsFlipOutcome s(a, b) s(c, d) t₁ t₂) :
    ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, c), s(b, d)} ∨
    ({t₁, t₂} : Multiset (Sym2 Point)) = {s(a, d), s(b, c)} := by
  rcases h with ⟨_, a', b', c', d', hs₁, hs₂, hout⟩
  have hswap : ∀ x y : Sym2 Point, ({x, y} : Multiset (Sym2 Point)) = {y, x} := fun x y ↦ by
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_swap x y 0
  rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hout with h1 | h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inl h2
  · exact Or.inr (by rw [h1, hswap, Sym2.eq_swap (a := b) (b := c), Sym2.eq_swap (a := a) (b := d)])
  · exact Or.inl (by rw [h2, hswap, Sym2.eq_swap (a := b) (b := d), Sym2.eq_swap (a := a) (b := c)])
  · exact Or.inl (by rw [h1, hswap, Sym2.eq_swap (a := b) (b := d), Sym2.eq_swap (a := a) (b := c)])
  · exact Or.inr (by rw [h2, hswap, Sym2.eq_swap (a := b) (b := c), Sym2.eq_swap (a := a) (b := d)])

end Papers.arxiv_2307_00853
