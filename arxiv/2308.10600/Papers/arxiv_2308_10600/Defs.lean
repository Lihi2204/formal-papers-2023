module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polygonal.Reverse
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2308_10600.Geometry

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Right-Angle Crossing (RAC) Graph Drawings

Formalizes polyline drawings of simple graphs on top of `Cslib.Polygonal.Route`, right-angle
crossing (RAC) drawings, $b$-bend $\beta$-restricted RAC drawings (`PolylineDrawing.IsBRAC`,
`HasBRACDrawing`), straight-line RAC drawings (`StraightLineDrawing`, `HasStraightLineRACDrawing`),
the bridge to `PaperLib`'s topological planarity (`SimpleGraph.IsTopologicallyPlanar`), and the
structural graph parameters `vcn` (vertex cover number) and `feedbackEdgeNum` (feedback edge
number).

Corresponds to Section 2 (`Preliminaries`, `main.tex:186-277`) of arXiv:2308.10600.

## Main definitions

* `NoCollinearBend`, `routeInterior`, `PolylineDrawing`, `PolylineDrawing.IsRAC`,
  `PolylineDrawing.IsBRAC`, `HasBRACDrawing`: $b$-bend $\beta$-restricted RAC drawings.
* `StraightLineDrawing`, `StraightLineDrawing.IsRAC`, `HasStraightLineRACDrawing`: straight-line
  RAC drawings.
* `vcn`: finite vertex cover number `G.vertexCoverNum.toNat`.
* `IsFeedbackEdgeSet`, `feedbackEdgeNum`: feedback edge sets and feedback edge number `fe(G)`.

## Main results

* `hasStraightLineRACDrawing_iff_hasBRACDrawing_zero`: straight-line RAC drawings coincide with
  $0$-bend $\beta$-restricted RAC drawings.
* `StraightLineDrawing.isTopologicallyPlanar_of_noCrossings`: crossing-free straight-line drawings
  are topologically planar (`SimpleGraph.IsTopologicallyPlanar`).
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

/-! ### 1. Polyline Drawings, RAC Drawings, and `BRAC` -/

/-- The direction vector of the `i`-th straight-line segment of a polygonal route. -/
def segVec (p : Route) (i : Fin p.segments) : ℂ :=
  p.point i.succ - p.point i.castSucc

/-- Evaluation formula for `segVec`. -/
theorem segVec_eq (p : Route) (i : Fin p.segments) :
    segVec p i = p.point i.succ - p.point i.castSucc := by rfl

/-- No consecutive segments of `p` form a `180°` straight-through angle (matching `main.tex:210`).
Together with `p.IsSimple`, this ensures every bend is a genuine non-straight corner. -/
def NoCollinearBend (p : Route) : Prop :=
  ∀ i : Fin p.bends,
    let v₁ := p.point i.succ.castSucc - p.point i.castSucc.castSucc
    let v₂ := p.point i.succ.succ - p.point i.succ.castSucc
    ¬ (cross2 v₁ v₂ = 0 ∧ 0 < dot2 v₁ v₂)

/-- Semantic characterization of `NoCollinearBend`. -/
theorem noCollinearBend_iff (p : Route) :
    NoCollinearBend p ↔
      ∀ i : Fin p.bends,
        ¬ (cross2 (p.point i.succ.castSucc - p.point i.castSucc.castSucc)
            (p.point i.succ.succ - p.point i.succ.castSucc) = 0 ∧
          0 < dot2 (p.point i.succ.castSucc - p.point i.castSucc.castSucc)
            (p.point i.succ.succ - p.point i.succ.castSucc)) := by rfl

/-- A single-segment route vacuously has no collinear bends. -/
theorem noCollinearBend_line (a b : ℂ) : NoCollinearBend (Route.line a b) :=
  fun i => Fin.elim0 i

/-- Reversing a route preserves `NoCollinearBend`. -/
theorem NoCollinearBend.reverse {p : Route} (h : NoCollinearBend p) :
    NoCollinearBend p.reverse := by
  intro i
  let j : Fin p.bends := i
  have hrev := h j.rev
  dsimp only [Route.reverse] at *
  intro ⟨hc, hd⟩
  apply hrev
  have hp0 : j.castSucc.castSucc.rev = j.rev.succ.succ := by
    ext; simp [Fin.rev]; omega
  have hp1 : j.succ.castSucc.rev = j.rev.succ.castSucc := by
    ext; simp [Fin.rev]; omega
  have hp2 : j.succ.succ.rev = j.rev.castSucc.castSucc := by
    ext; simp [Fin.rev]
  rw [hp0, hp1, hp2] at hc hd
  set a := p.point j.rev.succ.castSucc - p.point j.rev.castSucc.castSucc
  set b := p.point j.rev.succ.succ - p.point j.rev.succ.castSucc
  have hc' : cross2 (-b) (-a) = 0 := by
    convert hc using 2 <;> ring
  have hd' : 0 < dot2 (-b) (-a) := by
    convert hd using 2 <;> ring
  rw [cross2_neg_left, cross2_neg_right, neg_neg, cross2_antisymm] at hc'
  rw [dot2_neg_left, dot2_neg_right, neg_neg, dot2_comm] at hd'
  exact ⟨by linarith, hd'⟩

/-- The topological interior `int(δ(e))` of a polygonal route: all points attained at strictly
internal global parameters (`0 < position < segments`). -/
def routeInterior (p : Route) : Set ℂ :=
  {z | ∃ (i : Fin p.segments) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬ p.AtEnd i t false ∧ ¬ p.AtEnd i t true ∧ p.eval i t = z}

/-- Semantic membership characterization of `routeInterior`. -/
theorem mem_routeInterior_iff (p : Route) (z : ℂ) :
    z ∈ routeInterior p ↔
      ∃ (i : Fin p.segments) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧
        ¬ p.AtEnd i t false ∧ ¬ p.AtEnd i t true ∧ p.eval i t = z := by rfl

/-- Every point of `routeInterior p` belongs to `p.support`. -/
theorem routeInterior_subset_support (p : Route) : routeInterior p ⊆ p.support := by
  rintro z ⟨i, t, ht, -, -, rfl⟩
  exact p.at_mem_support i ht

/-- For a simple route, `routeInterior p` equals `p.support \ {p.start, p.finish}`. -/
theorem routeInterior_eq_support_diff {p : Route} (hp : p.IsSimple) :
    routeInterior p = p.support \ {p.start, p.finish} := by
  ext z
  constructor
  · rintro ⟨i, t, ht, h0, h1, rfl⟩
    refine ⟨p.at_mem_support i ht, ?_⟩
    rintro (hs | hf)
    · have hstart : p.eval 0 0 = p.start := by simp [Route.eval, Route.start]
      rcases hp i 0 t 0 ht (Set.left_mem_Icc.mpr zero_le_one) (hs.trans hstart.symm) with
        heq | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact h0 (by simpa [Route.AtEnd, Route.position] using heq)
      · exact h0 ha
      · exact h1 ha
    · have hfin : p.eval (Fin.last p.bends) 1 = p.finish := by
        simp [Route.eval, Route.finish, Route.segments]
      rcases hp i (Fin.last p.bends) t 1 ht (Set.right_mem_Icc.mpr zero_le_one)
          (hf.trans hfin.symm) with heq | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact h1 (by simpa [Route.AtEnd, Route.position, Route.segments] using heq)
      · exact h0 ha
      · exact h1 ha
  · rintro ⟨hz, hnot⟩
    obtain ⟨i, t, ht, rfl⟩ := (p.mem_support_iff z).mp hz
    refine ⟨i, t, ht, ?_, ?_, rfl⟩
    · intro h0; exact hnot (Or.inl (p.at_eq_start i ht h0))
    · intro h1; exact hnot (Or.inr (p.at_eq_finish i ht h1))

/-- Reversing a route preserves `routeInterior`. -/
@[simp]
theorem routeInterior_reverse (p : Route) : routeInterior p.reverse = routeInterior p := by
  have hsub : ∀ r : Route, routeInterior r.reverse ⊆ routeInterior r := by
    intro r z ⟨i, t, ht, h0, h1, heq⟩
    refine ⟨i.rev, 1 - t, Set.Icc.one_sub_mem ht, ?_, ?_,
      (Route.eval_reverse r i t).symm.trans heq⟩
    · intro ha
      apply h1
      change r.reverse.position i t = (r.reverse.segments : ℝ)
      rw [Route.position_reverse]
      change r.position i.rev (1 - t) = 0 at ha
      rw [ha, sub_zero]
      rfl
    · intro ha
      apply h0
      change r.reverse.position i t = 0
      rw [Route.position_reverse]
      change r.position i.rev (1 - t) = (r.segments : ℝ) at ha
      linarith
  exact Set.Subset.antisymm (hsub p) (by simpa [Route.reverse_reverse] using hsub p.reverse)

/-- The interior of a single-segment route `Route.line a b` is the open segment. -/
theorem mem_routeInterior_line_iff {a b z : ℂ} :
    z ∈ routeInterior (Route.line a b) ↔ OnOpenSeg a b z := by
  rw [onOpenSeg_iff]
  constructor
  · rintro ⟨i, t, ⟨ht0, ht1⟩, h0, h1, rfl⟩
    have hi : i = (0 : Fin (Route.line a b).segments) := by
      have hlt : i.val < 1 := by simpa [Route.segments, Route.line] using i.isLt
      have h0v : (0 : Fin (Route.line a b).segments).val = 0 := rfl
      exact Fin.ext (by omega)
    subst hi
    have h0' : t ≠ 0 := by
      intro ht; apply h0; simp [Route.AtEnd, Route.position, ht]
    have h1' : t ≠ 1 := by
      intro ht; apply h1; simp [Route.AtEnd, Route.position, Route.segments, Route.line, ht]
    exact ⟨t, ⟨lt_of_le_of_ne ht0 h0'.symm, lt_of_le_of_ne ht1 h1'⟩,
      segPt_eq_lineMap a b t |>.trans (Route.eval_line a b 0 t).symm⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨0, t, ⟨ht0.le, ht1.le⟩, ?_, ?_,
      (Route.eval_line a b 0 t).trans (segPt_eq_lineMap a b t).symm⟩
    · simp [Route.AtEnd, Route.position]; linarith
    · simp [Route.AtEnd, Route.position, Route.segments, Route.line]; linarith

/-- A polyline drawing of a simple undirected graph `G` in the Euclidean plane `ℂ`
(`main.tex:203-216`). -/
structure PolylineDrawing {V : Type*} (G : SimpleGraph V) where
  /-- Vertex placement in `ℂ`. -/
  vertex : V → ℂ
  /-- Polygonal route assigned to each oriented adjacency. -/
  route : ∀ ⦃u v : V⦄, G.Adj u v → Route
  /-- Distinct vertices map to distinct points. -/
  vertex_injective : Function.Injective vertex
  /-- Each edge route starts at its first endpoint. -/
  route_start : ∀ ⦃u v : V⦄ (h : G.Adj u v), (route h).start = vertex u
  /-- Each edge route ends at its second endpoint. -/
  route_finish : ∀ ⦃u v : V⦄ (h : G.Adj u v), (route h).finish = vertex v
  /-- Reversing an adjacency reverses the polygonal route. -/
  route_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), route h.symm = (route h).reverse
  /-- Each edge route is a simple polyline. -/
  route_simple : ∀ ⦃u v : V⦄ (h : G.Adj u v), (route h).IsSimple
  /-- No consecutive segments of an edge route form a `180°` angle. -/
  route_noCollinear : ∀ ⦃u v : V⦄ (h : G.Adj u v), NoCollinearBend (route h)
  /-- No vertex lies in the interior of any edge route. -/
  vertex_notMem_interior : ∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V),
    vertex w ∉ routeInterior (route h)

namespace PolylineDrawing

variable {V W : Type*} {G : SimpleGraph V}

/-- Every crossing between two distinct edges lies in the relative interiors of the intersecting
segments and meets at a right angle (`main.tex:221-222`). -/
def IsRAC (D : PolylineDrawing G) : Prop :=
  ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
    s(u, v) ≠ s(u', v') →
    ∀ (i : Fin (D.route h).segments) (j : Fin (D.route h').segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (D.route h).eval i s = (D.route h').eval j t →
      (D.route h).eval i s ∈ routeInterior (D.route h) →
      (D.route h').eval j t ∈ routeInterior (D.route h') →
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
        Orthogonal (segVec (D.route h) i) (segVec (D.route h') j)

/-- Semantic characterization of `PolylineDrawing.IsRAC`. -/
theorem isRAC_iff (D : PolylineDrawing G) :
    D.IsRAC ↔
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
        s(u, v) ≠ s(u', v') →
        ∀ (i : Fin (D.route h).segments) (j : Fin (D.route h').segments) (s t : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          (D.route h).eval i s = (D.route h').eval j t →
          (D.route h).eval i s ∈ routeInterior (D.route h) →
          (D.route h').eval j t ∈ routeInterior (D.route h') →
          s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
            Orthogonal (segVec (D.route h) i) (segVec (D.route h') j) := by rfl

/-- Number of bends on an undirected edge `e ∈ G.edgeSet`. -/
noncomputable def edgeBends (D : PolylineDrawing G) (e : G.edgeSet) : ℕ := by
  classical
  exact Sym2.lift ⟨fun u v => if h : G.Adj u v then (D.route h).bends else 0, by
    intro u v
    dsimp only
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ↓reduceDIte, D.route_symm h]; rfl
    · have h' : ¬ G.Adj v u := fun hs => h hs.symm
      simp only [h, h', ↓reduceDIte]⟩ e.1

/-- `edgeBends` at an adjacency `h : G.Adj u v` equals `(D.route h).bends`. -/
@[simp]
theorem edgeBends_mk (D : PolylineDrawing G) {u v : V} (h : G.Adj u v) :
    D.edgeBends ⟨s(u, v), h⟩ = (D.route h).bends := by
  classical
  simp [edgeBends, h]

/-- Total number of bends across all edges of a finite graph `G`. -/
noncomputable def totalBends [Finite V] (D : PolylineDrawing G) : ℕ := by
  classical
  let _ := Fintype.ofFinite V
  exact ∑ e : G.edgeSet, D.edgeBends e

/-- `totalBends` expressed with an explicit `Fintype G.edgeSet`. -/
theorem totalBends_eq_sum [Finite V] (D : PolylineDrawing G) [Fintype G.edgeSet] :
    D.totalBends = ∑ e : G.edgeSet, D.edgeBends e := by
  classical
  unfold totalBends
  exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

/-- `D` is a `b`-bend `β`-restricted RAC drawing of `G` (`main.tex:223-224`). -/
structure IsBRAC [Finite V] (D : PolylineDrawing G) (b : ℕ) (β : Sym2 V → Fin 4) : Prop where
  /-- Every crossing is a right-angle crossing in relative interiors. -/
  rac : D.IsRAC
  /-- Every edge `e` has at most `β e` bends. -/
  edge_le : ∀ ⦃u v : V⦄ (h : G.Adj u v), (D.route h).bends ≤ (β s(u, v) : ℕ)
  /-- Total number of bends across all edges is at most `b`. -/
  total_le : D.totalBends ≤ b

/-- Restrict a polyline drawing to a spanning subgraph `H ≤ G`. -/
def mono {H : SimpleGraph V} (hle : H ≤ G) (D : PolylineDrawing G) : PolylineDrawing H where
  vertex := D.vertex
  route := fun _ _ h => D.route (hle h)
  vertex_injective := D.vertex_injective
  route_start := fun _ _ h => D.route_start (hle h)
  route_finish := fun _ _ h => D.route_finish (hle h)
  route_symm := fun _ _ h => D.route_symm (hle h)
  route_simple := fun _ _ h => D.route_simple (hle h)
  route_noCollinear := fun _ _ h => D.route_noCollinear (hle h)
  vertex_notMem_interior := fun _ _ h => D.vertex_notMem_interior (hle h)

/-- Pulling back a polyline drawing along an injective graph homomorphism. -/
def comap {H : SimpleGraph W} (f : W → V) (hf : Function.Injective f)
    (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (D : PolylineDrawing G) : PolylineDrawing H where
  vertex := D.vertex ∘ f
  route := fun _ _ h => D.route (hm h)
  vertex_injective := D.vertex_injective.comp hf
  route_start := fun _ _ h => D.route_start (hm h)
  route_finish := fun _ _ h => D.route_finish (hm h)
  route_symm := fun _ _ h => D.route_symm (hm h)
  route_simple := fun _ _ h => D.route_simple (hm h)
  route_noCollinear := fun _ _ h => D.route_noCollinear (hm h)
  vertex_notMem_interior := fun _ _ h w => D.vertex_notMem_interior (hm h) (f w)

/-- `IsRAC` is preserved under pullback along injective graph homomorphisms. -/
theorem IsRAC.comap {H : SimpleGraph W} {f : W → V} (hf : Function.Injective f)
    (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    {D : PolylineDrawing G} (hD : D.IsRAC) : (D.comap f hf hm).IsRAC := by
  intro u v u' v' h h' hne i j s t hs ht heq hi hj
  apply hD (hm h) (hm h') _ i j s t hs ht heq hi hj
  intro hfeq
  exact hne (Sym2.map.injective hf hfeq)

/-- `totalBends` does not increase under pullback along an injective graph homomorphism. -/
theorem totalBends_comap_le [Finite V] [Finite W] {H : SimpleGraph W} {f : W → V}
    (hf : Function.Injective f) (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (D : PolylineDrawing G) : (D.comap f hf hm).totalBends ≤ D.totalBends := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  unfold totalBends
  let emb : H.edgeSet ↪ G.edgeSet :=
    ⟨fun e => ⟨Sym2.map f e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => exact hm he⟩,
      fun e₁ e₂ h => by
        apply Subtype.ext
        exact Sym2.map.injective hf (congrArg Subtype.val h)⟩
  calc ∑ e : H.edgeSet, (D.comap f hf hm).edgeBends e
      = ∑ e : H.edgeSet, D.edgeBends (emb e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have he' : H.Adj u v := he
          change (D.comap f hf hm).edgeBends ⟨s(u, v), he'⟩ = D.edgeBends ⟨s(f u, f v), hm he'⟩
          rw [edgeBends_mk, edgeBends_mk]
          rfl
    _ = ∑ e ∈ Finset.univ.map emb, D.edgeBends e := (Finset.sum_map _ emb _).symm
    _ ≤ ∑ e : G.edgeSet, D.edgeBends e :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- `IsBRAC` is preserved under pullback along an injective graph homomorphism. -/
theorem IsBRAC.comap [Finite V] [Finite W] {H : SimpleGraph W} {f : W → V}
    (hf : Function.Injective f) (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    {D : PolylineDrawing G} {b : ℕ} {β : Sym2 V → Fin 4} (hD : D.IsBRAC b β) :
    (D.comap f hf hm).IsBRAC b (fun e => β (Sym2.map f e)) where
  rac := hD.rac.comap hf hm
  edge_le := fun _ _ h => hD.edge_le (hm h)
  total_le := (D.totalBends_comap_le hf hm).trans hD.total_le

/-- `IsBRAC` is monotone under subgraph inclusion `H ≤ G`. -/
theorem IsBRAC.mono [Finite V] {H : SimpleGraph V} (hle : H ≤ G)
    {D : PolylineDrawing G} {b : ℕ} {β : Sym2 V → Fin 4} (hD : D.IsBRAC b β) :
    (D.mono hle).IsBRAC b β where
  rac := hD.rac.comap Function.injective_id (fun _ _ h => hle h)
  edge_le := fun _ _ h => hD.edge_le (hle h)
  total_le := (D.totalBends_comap_le Function.injective_id (fun _ _ h => hle h)).trans hD.total_le

end PolylineDrawing

/-- `G` admits a `b`-bend `β`-restricted RAC drawing (`main.tex:223-224, 237-240`). -/
def HasBRACDrawing {V : Type*} [Finite V] (G : SimpleGraph V) (b : ℕ)
    (β : Sym2 V → Fin 4) : Prop :=
  ∃ D : PolylineDrawing G, D.IsBRAC b β

/-- Semantic characterization of `HasBRACDrawing`. -/
theorem hasBRACDrawing_iff {V : Type*} [Finite V] (G : SimpleGraph V) (b : ℕ)
    (β : Sym2 V → Fin 4) :
    HasBRACDrawing G b β ↔ ∃ D : PolylineDrawing G, D.IsBRAC b β := by rfl

/-- `HasBRACDrawing` is preserved by graph isomorphisms. -/
theorem Iso.hasBRACDrawing_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (b : ℕ) (β : Sym2 W → Fin 4) :
    HasBRACDrawing G b (fun x => β (Sym2.map e x)) ↔ HasBRACDrawing H b β := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D.comap e.symm e.symm.injective (fun _ _ h => e.symm.map_rel_iff.mpr h), ?_⟩
    have hcomp := hD.comap e.symm.injective (fun _ _ h => e.symm.map_rel_iff.mpr h)
    have hβ : (fun x => β (Sym2.map e (Sym2.map e.symm x))) = β := by
      funext x
      induction x using Sym2.ind with
      | _ u v => simp
    rwa [hβ] at hcomp
  · rintro ⟨D, hD⟩
    exact ⟨D.comap e e.injective (fun _ _ h => e.map_rel_iff.mpr h),
      hD.comap e.injective (fun _ _ h => e.map_rel_iff.mpr h)⟩

/-- `HasBRACDrawing` is downward-closed under induced subgraphs. -/
theorem HasBRACDrawing.induce {V : Type*} [Finite V] {G : SimpleGraph V} {b : ℕ}
    {β : Sym2 V → Fin 4} (hG : HasBRACDrawing G b β) (S : Set V) :
    HasBRACDrawing (G.induce S) b (fun e => β (Sym2.map Subtype.val e)) :=
  let ⟨D, hD⟩ := hG
  ⟨D.comap Subtype.val Subtype.val_injective (fun _ _ h => h),
    hD.comap Subtype.val_injective (fun _ _ h => h)⟩

/-- `HasBRACDrawing` is monotonic in `b` and `β`. -/
theorem HasBRACDrawing.mono_bounds {V : Type*} [Finite V] {G : SimpleGraph V}
    {b₁ b₂ : ℕ} {β₁ β₂ : Sym2 V → Fin 4} (hb : b₁ ≤ b₂)
    (hβ : ∀ e ∈ G.edgeSet, (β₁ e : ℕ) ≤ (β₂ e : ℕ))
    (hG : HasBRACDrawing G b₁ β₁) : HasBRACDrawing G b₂ β₂ :=
  let ⟨D, hD⟩ := hG
  ⟨D, ⟨hD.rac, fun _ _ h => (hD.edge_le h).trans (hβ _ h), hD.total_le.trans hb⟩⟩

/-! ### 2. Straight-Line RAC Drawings & Bridge to Topological Planarity -/

/-- A straight-line drawing of `G` in `ℂ`, given solely by an injective vertex placement where no
vertex lies on any open edge segment. -/
structure StraightLineDrawing {V : Type*} (G : SimpleGraph V) where
  /-- Vertex placement in `ℂ`. -/
  vertex : V → ℂ
  /-- Distinct vertices map to distinct points. -/
  vertex_injective : Function.Injective vertex
  /-- No vertex lies on the open segment of any edge. -/
  vertex_notMem_openSeg :
    ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, ¬ OnOpenSeg (vertex u) (vertex v) (vertex w)

namespace StraightLineDrawing

variable {V W : Type*} {G : SimpleGraph V}

/-- Every pair of distinct edges whose open segments intersect must cross orthogonally. -/
def IsRAC (D : StraightLineDrawing G) : Prop :=
  ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v') →
    Orthogonal (D.vertex v - D.vertex u) (D.vertex v' - D.vertex u')

/-- Semantic characterization of `StraightLineDrawing.IsRAC`. -/
theorem isRAC_iff (D : StraightLineDrawing G) :
    D.IsRAC ↔
      ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
        SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v') →
        Orthogonal (D.vertex v - D.vertex u) (D.vertex v' - D.vertex u') := by rfl

/-- Two distinct edges of `G` cross in `D`. -/
def Crosses (D : StraightLineDrawing G) (u v u' v' : V) : Prop :=
  G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') ∧
    SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v')

/-- In a straight-line RAC drawing, adjacent edges cannot cross in their open interiors. -/
theorem IsRAC.not_cross_of_shared_vertex {D : StraightLineDrawing G} (hD : D.IsRAC)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ¬ SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u) (D.vertex w) := by
  intro hcross
  have hne : s(u, v) ≠ s(u, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvw rfl
    · exact huv.ne rfl
  have horth := (orthogonal_iff _ _).mp (hD huv huw hne hcross)
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
  rw [segPt_eq, segPt_eq] at heq
  have hvec : s • (D.vertex v - D.vertex u) = t • (D.vertex w - D.vertex u) :=
    add_left_cancel heq
  have h0 : dot2 (s • (D.vertex v - D.vertex u)) (D.vertex v - D.vertex u) = 0 := by
    rw [hvec, dot2_smul_left, dot2_comm, horth, mul_zero]
  rw [dot2_smul_left] at h0
  have hvne : D.vertex v - D.vertex u ≠ 0 :=
    sub_ne_zero.mpr (fun h => huv.ne (D.vertex_injective h).symm)
  exact (mul_pos hs.1 (dot2_self_pos hvne)).ne' h0

/-- A straight-line drawing induces a zero-bend `PolylineDrawing`. -/
def toPolyline (D : StraightLineDrawing G) : PolylineDrawing G where
  vertex := D.vertex
  route := fun u v _ => Route.line (D.vertex u) (D.vertex v)
  vertex_injective := D.vertex_injective
  route_start := fun _ _ _ => rfl
  route_finish := fun _ _ _ => rfl
  route_symm := fun u v _ => by
    dsimp only [Route.line, Route.reverse]
    congr 1
    funext i
    fin_cases i <;> rfl
  route_simple := fun u v h =>
    Route.isSimple_line (fun heq => h.ne (D.vertex_injective heq))
  route_noCollinear := fun _ _ _ => noCollinearBend_line _ _
  vertex_notMem_interior := fun _ _ h w hw =>
    D.vertex_notMem_openSeg h w (mem_routeInterior_line_iff.mp hw)

/-- `toPolyline` has zero total bends. -/
theorem totalBends_toPolyline [Finite V] (D : StraightLineDrawing G) :
    D.toPolyline.totalBends = 0 := by
  classical
  let _ := Fintype.ofFinite V
  unfold PolylineDrawing.totalBends
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have he' : G.Adj u v := he
    change D.toPolyline.edgeBends ⟨s(u, v), he'⟩ = 0
    rw [PolylineDrawing.edgeBends_mk]
    rfl

/-- `toPolyline` is a `0`-bend `β`-restricted RAC drawing iff `D.IsRAC`. -/
theorem isBRAC_toPolyline_zero_iff [Finite V] (D : StraightLineDrawing G) (β : Sym2 V → Fin 4) :
    D.toPolyline.IsBRAC 0 β ↔ D.IsRAC := by
  have hsegVec_line : ∀ a b : ℂ, segVec (Route.line a b) 0 = b - a := by
    intro a b
    rw [segVec_eq]
    change (if (0 : Fin 1).succ = 0 then a else b) -
        (if (0 : Fin 1).castSucc = 0 then a else b) = b - a
    simp
  constructor
  · intro hBRAC u v u' v' h h' hne hcross
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    have hi : (D.toPolyline.route h).eval 0 s ∈ routeInterior (D.toPolyline.route h) := by
      rw [toPolyline, mem_routeInterior_line_iff, onOpenSeg_iff]
      exact ⟨s, hs, (segPt_eq_lineMap _ _ s).trans (Route.eval_line _ _ 0 s).symm⟩
    have hj : (D.toPolyline.route h').eval 0 t ∈ routeInterior (D.toPolyline.route h') := by
      rw [toPolyline, mem_routeInterior_line_iff, onOpenSeg_iff]
      exact ⟨t, ht, (segPt_eq_lineMap _ _ t).trans (Route.eval_line _ _ 0 t).symm⟩
    have heq' : (D.toPolyline.route h).eval 0 s = (D.toPolyline.route h').eval 0 t := by
      rw [toPolyline, Route.eval_line, Route.eval_line, ← segPt_eq_lineMap, ← segPt_eq_lineMap]
      exact heq
    have hrac := hBRAC.rac h h' hne 0 0 s t ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ heq' hi hj
    have hv1 : segVec (D.toPolyline.route h) 0 = D.vertex v - D.vertex u := hsegVec_line _ _
    have hv2 : segVec (D.toPolyline.route h') 0 = D.vertex v' - D.vertex u' := hsegVec_line _ _
    rw [hv1, hv2] at hrac
    exact hrac.2.2
  · intro hRAC
    refine ⟨?_, fun _ _ _ => Nat.zero_le _, by rw [D.totalBends_toPolyline]⟩
    intro u v u' v' h h' hne i j s t hs ht heq hi hj
    have hi0 : i = (0 : Fin (D.toPolyline.route h).segments) := by
      have hlt : i.val < 1 := by simpa [Route.segments, toPolyline, Route.line] using i.isLt
      have h0v : (0 : Fin (D.toPolyline.route h).segments).val = 0 := rfl
      exact Fin.ext (by omega)
    have hj0 : j = (0 : Fin (D.toPolyline.route h').segments) := by
      have hlt : j.val < 1 := by simpa [Route.segments, toPolyline, Route.line] using j.isLt
      have h0v : (0 : Fin (D.toPolyline.route h').segments).val = 0 := rfl
      exact Fin.ext (by omega)
    subst hi0; subst hj0
    rw [toPolyline, mem_routeInterior_line_iff, onOpenSeg_iff] at hi hj
    have hne1 : D.vertex u ≠ D.vertex v := fun e => h.ne (D.vertex_injective e)
    have hne2 : D.vertex u' ≠ D.vertex v' := fun e => h'.ne (D.vertex_injective e)
    obtain ⟨s', hs', heqs⟩ := hi
    obtain ⟨t', ht', heqt⟩ := hj
    have hs_eq : s' = s := AffineMap.lineMap_injective ℝ hne1
      ((segPt_eq_lineMap _ _ s').symm.trans (heqs.trans (Route.eval_line _ _ 0 s)))
    have ht_eq : t' = t := AffineMap.lineMap_injective ℝ hne2
      ((segPt_eq_lineMap _ _ t').symm.trans (heqt.trans (Route.eval_line _ _ 0 t)))
    subst hs_eq; subst ht_eq
    have hcross : SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v') :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s', hs', t', ht', by
        rw [segPt_eq_lineMap, segPt_eq_lineMap, ← Route.eval_line _ _ 0 s',
          ← Route.eval_line _ _ 0 t']
        exact heq⟩
    have hv1 : segVec (D.toPolyline.route h) 0 = D.vertex v - D.vertex u := hsegVec_line _ _
    have hv2 : segVec (D.toPolyline.route h') 0 = D.vertex v' - D.vertex u' := hsegVec_line _ _
    refine ⟨hs', ht', ?_⟩
    rw [hv1, hv2]
    exact hRAC h h' hne hcross

/-- Transform a straight-line drawing by a planar similarity. -/
def mapSim (D : StraightLineDrawing G) (f : PlanarSim) : StraightLineDrawing G where
  vertex := f.apply ∘ D.vertex
  vertex_injective := f.injective.comp D.vertex_injective
  vertex_notMem_openSeg := fun _ _ h w hw =>
    D.vertex_notMem_openSeg h w (f.onOpenSeg_iff.mp hw)

/-- Vertex image under `mapSim`. -/
theorem mapSim_vertex (D : StraightLineDrawing G) (f : PlanarSim) (v : V) :
    (D.mapSim f).vertex v = f.apply (D.vertex v) := by rfl

/-- `mapSim` preserves `IsRAC`. -/
theorem IsRAC.mapSim {D : StraightLineDrawing G} (hD : D.IsRAC) (f : PlanarSim) :
    (D.mapSim f).IsRAC := fun _ _ _ _ h h' hne hc =>
  f.orthogonal_iff.mpr (hD h h' hne (f.segProperCrosses_iff.mp hc))

/-- Reflect a straight-line drawing across the real axis via complex conjugation. -/
def conj (D : StraightLineDrawing G) : StraightLineDrawing G where
  vertex := starRingEnd ℂ ∘ D.vertex
  vertex_injective := (starRingEnd ℂ).injective.comp D.vertex_injective
  vertex_notMem_openSeg := fun _ _ h w hw => by
    obtain ⟨t, ht, hseg⟩ := (onOpenSeg_iff _ _ _).mp hw
    apply D.vertex_notMem_openSeg h w
    exact (onOpenSeg_iff _ _ _).mpr
      ⟨t, ht, (starRingEnd ℂ).injective (by rw [conj_segPt]; exact hseg)⟩

/-- Vertex image under `conj`. -/
theorem conj_vertex (D : StraightLineDrawing G) (v : V) :
    D.conj.vertex v = starRingEnd ℂ (D.vertex v) := by rfl

/-- `conj` preserves `IsRAC`. -/
theorem IsRAC.conj {D : StraightLineDrawing G} (hD : D.IsRAC) : D.conj.IsRAC := by
  intro u v u' v' h h' hne hc
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
  apply orthogonal_conj_iff.mpr
  apply hD h h' hne
  exact (segProperCrosses_iff _ _ _ _).mpr
    ⟨s, hs, t, ht, (starRingEnd ℂ).injective (by rw [conj_segPt, conj_segPt]; exact heq)⟩

/-- Pull back a straight-line drawing along an injective graph homomorphism. -/
def comap {H : SimpleGraph W} (f : W → V) (hf : Function.Injective f)
    (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (D : StraightLineDrawing G) : StraightLineDrawing H where
  vertex := D.vertex ∘ f
  vertex_injective := D.vertex_injective.comp hf
  vertex_notMem_openSeg := fun _ _ h w => D.vertex_notMem_openSeg (hm h) (f w)

/-- Vertex image under `comap`. -/
theorem comap_vertex {H : SimpleGraph W} (f : W → V) (hf : Function.Injective f)
    (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) (D : StraightLineDrawing G) (w : W) :
    (D.comap f hf hm).vertex w = D.vertex (f w) := by rfl

/-- `comap` preserves `IsRAC`. -/
theorem IsRAC.comap {H : SimpleGraph W} {f : W → V} (hf : Function.Injective f)
    (hm : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    {D : StraightLineDrawing G} (hD : D.IsRAC) : (D.comap f hf hm).IsRAC := by
  intro u v u' v' h h' hne hc
  exact hD (hm h) (hm h') (fun heq => hne (Sym2.map.injective hf heq)) hc

/-- A crossing-free straight-line drawing yields a `PaperLib` topological planar drawing
(`SimpleGraph.IsPlanarDrawing`) and hence `G.IsTopologicallyPlanar`. -/
theorem isTopologicallyPlanar_of_noCrossings (D : StraightLineDrawing G)
    (hno : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      ¬ SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v')) :
    G.IsTopologicallyPlanar := by
  let segPath : ∀ a b : ℂ, _root_.Path a b := fun a b =>
    { toFun := fun t => AffineMap.lineMap a b t.1
      continuous_toFun := by
        simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
        exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
          continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
            continuous_const)
      source' := by simp
      target' := by simp }
  rw [SimpleGraph.isTopologicallyPlanar_iff]
  refine ⟨D.vertex, fun u v _ => segPath (D.vertex u) (D.vertex v), ?_⟩
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨D.vertex_injective, ?_, ?_, ?_, ?_⟩
  · intro u v h s t heq
    have hne : D.vertex u ≠ D.vertex v := fun e => h.ne (D.vertex_injective e)
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hne heq)
  · intro u v _
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩⟩, ?_⟩
      exact AffineMap.lineMap_apply_one_sub (D.vertex u) (D.vertex v) t.1
    · rintro ⟨t, rfl⟩
      refine ⟨⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩⟩, ?_⟩
      exact AffineMap.lineMap_apply_one_sub (D.vertex v) (D.vertex u) t.1
  · intro u v h w ⟨t, ht, heq⟩
    exact D.vertex_notMem_openSeg h w
      ((onOpenSeg_iff _ _ _).mpr ⟨t.1, ⟨ht.1, ht.2⟩, (segPt_eq_lineMap _ _ _).trans heq⟩)
  · intro u v u' v' h h' hne
    rw [Set.disjoint_iff]
    rintro z ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩
    exact hno h h' hne ((segProperCrosses_iff _ _ _ _).mpr
      ⟨s.1, ⟨hs.1, hs.2⟩, t.1, ⟨ht.1, ht.2⟩,
        (segPt_eq_lineMap _ _ _).trans (hsz.trans (htz.symm.trans (segPt_eq_lineMap _ _ _).symm))⟩)

end StraightLineDrawing

/-- `G` admits a straight-line RAC drawing (`main.tex:228`). -/
def HasStraightLineRACDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : StraightLineDrawing G, D.IsRAC

/-- Semantic characterization of `HasStraightLineRACDrawing`. -/
theorem hasStraightLineRACDrawing_iff {V : Type*} (G : SimpleGraph V) :
    HasStraightLineRACDrawing G ↔ ∃ D : StraightLineDrawing G, D.IsRAC := by rfl

/-- `HasStraightLineRACDrawing` is preserved by graph isomorphisms. -/
theorem Iso.hasStraightLineRACDrawing_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasStraightLineRACDrawing G ↔ HasStraightLineRACDrawing H := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.comap e.symm e.symm.injective (fun _ _ h => e.symm.map_rel_iff.mpr h),
      hD.comap e.symm.injective (fun _ _ h => e.symm.map_rel_iff.mpr h)⟩
  · rintro ⟨D, hD⟩
    exact ⟨D.comap e e.injective (fun _ _ h => e.map_rel_iff.mpr h),
      hD.comap e.injective (fun _ _ h => e.map_rel_iff.mpr h)⟩

/-- `HasStraightLineRACDrawing` coincides with `HasBRACDrawing G 0 β` for any `β`
(`main.tex:228`). -/
theorem hasStraightLineRACDrawing_iff_hasBRACDrawing_zero {V : Type*} [Finite V]
    (G : SimpleGraph V) (β : Sym2 V → Fin 4) :
    HasStraightLineRACDrawing G ↔ HasBRACDrawing G 0 β := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.toPolyline, (D.isBRAC_toPolyline_zero_iff β).mpr hD⟩
  · rintro ⟨D, hD⟩
    have hb0 : ∀ ⦃u v : V⦄ (h : G.Adj u v), (D.route h).bends = 0 := by
      classical
      let _ := Fintype.ofFinite V
      intro u v h
      have htot : ∑ e : G.edgeSet, D.edgeBends e = 0 := Nat.eq_zero_of_le_zero hD.total_le
      have := Finset.sum_eq_zero_iff.mp htot ⟨s(u, v), h⟩ (Finset.mem_univ _)
      simpa [PolylineDrawing.edgeBends_mk] using this
    let S : StraightLineDrawing G :=
      { vertex := D.vertex
        vertex_injective := D.vertex_injective
        vertex_notMem_openSeg := fun u v h w hw => by
          apply D.vertex_notMem_interior h w
          have h0 := hb0 h
          obtain ⟨t, ht, hseg⟩ := (onOpenSeg_iff _ _ _).mp hw
          let i0 : Fin (D.route h).segments := ⟨0, by simp [Route.segments]⟩
          refine ⟨i0, t, ⟨ht.1.le, ht.2.le⟩, ?_, ?_, ?_⟩
          · simp [Route.AtEnd, Route.position, i0]; linarith [ht.1]
          · simp [Route.AtEnd, Route.position, Route.segments, i0, h0]; linarith [ht.2]
          · have hst := D.route_start h
            have hfn := D.route_finish h
            have heval : (D.route h).eval i0 t = segPt (D.vertex u) (D.vertex v) t := by
              rw [Route.eval, segPt_eq_lineMap]
              have h0eq : i0.castSucc = (0 : Fin ((D.route h).bends + 2)) := rfl
              have h1eq : i0.succ = Fin.last (D.route h).segments := by
                ext; simp [i0, Route.segments, h0]
              rw [h0eq, h1eq]
              exact congrArg₂ (fun a b => AffineMap.lineMap a b t) hst hfn
            exact heval.trans hseg }
    refine ⟨S, ?_⟩
    intro u v u' v' h h' hne hcross
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    have h0 := hb0 h
    have h0' := hb0 h'
    let i0 : Fin (D.route h).segments := ⟨0, by simp [Route.segments]⟩
    let j0 : Fin (D.route h').segments := ⟨0, by simp [Route.segments]⟩
    have hev1 : (D.route h).eval i0 s = segPt (D.vertex u) (D.vertex v) s := by
      rw [Route.eval, segPt_eq_lineMap]
      have h0eq : i0.castSucc = (0 : Fin ((D.route h).bends + 2)) := rfl
      have h1eq : i0.succ = Fin.last (D.route h).segments := by
        ext; simp [i0, Route.segments, h0]
      rw [h0eq, h1eq]
      exact congrArg₂ (fun a b => AffineMap.lineMap a b s) (D.route_start h) (D.route_finish h)
    have hev2 : (D.route h').eval j0 t = segPt (D.vertex u') (D.vertex v') t := by
      rw [Route.eval, segPt_eq_lineMap]
      have h0eq : j0.castSucc = (0 : Fin ((D.route h').bends + 2)) := rfl
      have h1eq : j0.succ = Fin.last (D.route h').segments := by
        ext; simp [j0, Route.segments, h0']
      rw [h0eq, h1eq]
      exact congrArg₂ (fun a b => AffineMap.lineMap a b t) (D.route_start h') (D.route_finish h')
    have hi : (D.route h).eval i0 s ∈ routeInterior (D.route h) :=
      ⟨i0, s, ⟨hs.1.le, hs.2.le⟩,
        by simp [Route.AtEnd, Route.position, i0]; linarith [hs.1],
        by simp [Route.AtEnd, Route.position, Route.segments, i0, h0]; linarith [hs.2], rfl⟩
    have hj : (D.route h').eval j0 t ∈ routeInterior (D.route h') :=
      ⟨j0, t, ⟨ht.1.le, ht.2.le⟩,
        by simp [Route.AtEnd, Route.position, j0]; linarith [ht.1],
        by simp [Route.AtEnd, Route.position, Route.segments, j0, h0']; linarith [ht.2], rfl⟩
    have hrac := hD.rac h h' hne i0 j0 s t ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
      (hev1.trans (heq.trans hev2.symm)) hi hj
    have hv1 : segVec (D.route h) i0 = D.vertex v - D.vertex u := by
      unfold segVec
      have h0eq : i0.castSucc = (0 : Fin ((D.route h).bends + 2)) := rfl
      have h1eq : i0.succ = Fin.last (D.route h).segments := by
        ext; simp [i0, Route.segments, h0]
      rw [h0eq, h1eq]
      exact congrArg₂ (· - ·) (D.route_finish h) (D.route_start h)
    have hv2 : segVec (D.route h') j0 = D.vertex v' - D.vertex u' := by
      unfold segVec
      have h0eq : j0.castSucc = (0 : Fin ((D.route h').bends + 2)) := rfl
      have h1eq : j0.succ = Fin.last (D.route h').segments := by
        ext; simp [j0, Route.segments, h0']
      rw [h0eq, h1eq]
      exact congrArg₂ (· - ·) (D.route_finish h') (D.route_start h')
    rw [hv1, hv2] at hrac
    exact hrac.2.2

/-! ### 3. Structural Graph Parameters (`vcn`, `feedbackEdgeNum`) -/

/-- The finite vertex cover number `vcn(G)` of a finite simple graph, extracted from Mathlib's
`SimpleGraph.vertexCoverNum`. -/
noncomputable def vcn {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.vertexCoverNum.toNat

/-- Every finite graph admits a vertex cover finset of cardinality `vcn G`. -/
theorem exists_finset_isVertexCover_card_eq_vcn {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = vcn G := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hcard, hvc⟩ := G.vertexCoverNum_exists
  refine ⟨S.toFinset, by simpa using hvc, ?_⟩
  have h1 : (S.toFinset.card : ℕ∞) = G.vertexCoverNum := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hcard]
  unfold vcn
  rw [← h1, ENat.toNat_natCast]

/-- Any vertex cover finset has cardinality at least `vcn G`. -/
theorem vcn_le_card_of_isVertexCover {V : Type*} {G : SimpleGraph V}
    {C : Finset V} (hC : G.IsVertexCover (C : Set V)) : vcn G ≤ C.card := by
  have hle : G.vertexCoverNum ≤ (C.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hC.vertexCoverNum_le
  unfold vcn
  exact ENat.toNat_le_of_le_natCast hle

/-- Graph isomorphisms preserve `vcn`. -/
theorem Iso.vcn_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    vcn G = vcn H := by
  unfold vcn; rw [SimpleGraph.vertexCoverNum_congr e]

/-- A set of edges `F ⊆ G.edgeSet` is a feedback edge set of `G` when deleting `F` yields an
acyclic forest (`main.tex:251-253`). -/
def IsFeedbackEdgeSet {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic

/-- Semantic characterization of `IsFeedbackEdgeSet`. -/
theorem isFeedbackEdgeSet_iff {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsFeedbackEdgeSet G F ↔ F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic := by rfl

/-- The feedback edge number `fe(G)` of `G`: minimum size of a finite feedback edge set
(`main.tex:253`). -/
noncomputable def feedbackEdgeNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 V), IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧ F.card = k}

/-- Every finite graph admits a feedback edge finset of cardinality `feedbackEdgeNum G`. -/
theorem exists_finset_isFeedbackEdgeSet_card_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ F : Finset (Sym2 V), IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧ F.card = feedbackEdgeNum G := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ F : Finset (Sym2 V),
      IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧ F.card = k}.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, ⟨by simp, ?_⟩, rfl⟩
    have hbot : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ := by
      ext u v; simp
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot
  exact Nat.sInf_mem hne

/-- Any feedback edge finset has cardinality at least `feedbackEdgeNum G`. -/
theorem feedbackEdgeNum_le_card {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : IsFeedbackEdgeSet G (F : Set (Sym2 V))) : feedbackEdgeNum G ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- Graph isomorphisms preserve `IsFeedbackEdgeSet`. -/
theorem Iso.isFeedbackEdgeSet_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {F : Set (Sym2 V)} :
    IsFeedbackEdgeSet H (Sym2.map e '' F) ↔ IsFeedbackEdgeSet G F := by
  have hiso : G.deleteEdges F ≃g H.deleteEdges (Sym2.map e '' F) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} => by
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_image, RelIso.coe_fn_toEquiv]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨e.map_rel_iff.mp hadj, fun hm => hnot ⟨s(u, v), hm, rfl⟩⟩
        · rintro ⟨hadj, hnot⟩
          refine ⟨e.map_rel_iff.mpr hadj, ?_⟩
          rintro ⟨x, hx, heq⟩
          have : x = s(u, v) := Sym2.map.injective e.injective heq
          exact hnot (this ▸ hx) }
  constructor
  · rintro ⟨hsub, hacyc⟩
    refine ⟨fun x hx => ?_, fun u c hc => hacyc (c.map hiso.toHom) (hc.map hiso.injective)⟩
    have hmem : Sym2.map e x ∈ H.edgeSet := hsub ⟨x, hx, rfl⟩
    induction x using Sym2.ind with
    | _ u v => exact e.map_rel_iff.mp hmem
  · rintro ⟨hsub, hacyc⟩
    refine ⟨?_, fun u c hc => hacyc (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩
    rintro _ ⟨x, hx, rfl⟩
    have hmem : x ∈ G.edgeSet := hsub hx
    induction x using Sym2.ind with
    | _ u v => exact e.map_rel_iff.mpr hmem

/-- Graph isomorphisms preserve `feedbackEdgeNum`. -/
theorem Iso.feedbackEdgeNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : feedbackEdgeNum G = feedbackEdgeNum H := by
  classical
  unfold feedbackEdgeNum
  congr 1
  ext k
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F.image (Sym2.map e), ?_,
      Finset.card_image_of_injective F (Sym2.map.injective e.injective)⟩
    rw [Finset.coe_image]
    exact (Iso.isFeedbackEdgeSet_iff e).mpr hF
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F.image (Sym2.map e.symm), ?_,
      Finset.card_image_of_injective F (Sym2.map.injective e.symm.injective)⟩
    rw [Finset.coe_image]
    exact (Iso.isFeedbackEdgeSet_iff e.symm).mpr hF

end Papers.arxiv_2308_10600
