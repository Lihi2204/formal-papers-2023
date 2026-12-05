module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuma Tateiri, "Efficient Exact
   Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron", arXiv:2306.02559,
   https://arxiv.org/abs/2306.02559, DOI: https://doi.org/10.1142/S0218195923500048. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02559.Complexity
public import Papers.arxiv_2306_02559.GeodesicGraph
public import Papers.arxiv_2306_02559.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2306.02559`)

This module constructs concrete, geometrically non-degenerate intended-domain witnesses in `ℝ³`
exercising every core structure and headline theorem of the formalization:

* `saddleOctahedron : SimplicialPolyhedron`: a closed, triangulated, consistently oriented
  non-convex octahedron in `ℝ³` with integer vertex coordinates
  `v₀ = (0, 0, 0)`, `v₁ = (0, 0, -4)`, `a₀ = (1, 0, 1)`, `a₁ = (0, 1, -1)`,
  `a₂ = (-1, 0, 1)`, `a₃ = (0, -1, -1)`.
* `saddleOctahedron_totalAngle_north`: exact proof that `τ(v₀) = 8π/3 > 2π`, witnessing
  `saddleOctahedron.IsHyperbolic 0` (non-convex saddle vertex).
* `saddleOctahedron_isSpherical_south`: exact proof that `τ(v₁) < 2π`, witnessing
  `saddleOctahedron.IsSpherical 1` (convex pole vertex).
* `saddleOctahedron_geodesic_through_north`: a concrete non-degenerate 2-segment geodesic on
  `saddleOctahedron` passing through the hyperbolic vertex `v₀ = 0`, together with its Lemma 2.4
  witness (`¬ PassesThroughVertex 1`).
* `saddleOctahedron_interval_propagate_witness`: a concrete non-degenerate
  `Interval saddleOctahedron` exercising `Interval.propagateAcrossEdge` and
  `Interval.yieldsGeodesic`.
* `witnessPrimitiveNetwork`: a concrete `PrimitiveNetwork` with a hyperbolic vertex (`τ = 8π/3`),
  parallel multi-edges (Remark 6.4), and bounded length `R = 4`, witnessing exactness of
  Algorithm 9 (`reducedEnumQuery_exact`) and Algorithm 10
  (`runConstructGeodesicGraph_eq_geodesicGraphEdges`).
* `witnessReducedGITTrace`, `witnessGITFamily`: concrete non-degenerate executions of both
  `GITMode.reduced` (with nonempty per-vertex AVL angle BSTs) and `GITMode.complete`, plus an
  unbounded family instantiating Theorem 7.1's `Asymptotics.IsBigO` bounds
  (`git_family_time_isBigO`, `git_family_space_isBigO`).
-/

public section

namespace Papers.arxiv_2306_02559

open TauCeti EuclideanGeometry Cslib.DataStructure

/-! ### Non-Convex Saddle Octahedron in `ℝ³` -/

/-- Adjacency predicate of the 6-vertex octahedron: `0` (north) and `1` (south) are opposite,
`2` and `4` are opposite, and `3` and `5` are opposite. -/
@[expose] def octAdj (u v : Fin 6) : Bool :=
  u ≠ v &&
    !((u == 0 && v == 1) || (u == 1 && v == 0) ||
      (u == 2 && v == 4) || (u == 4 && v == 2) ||
      (u == 3 && v == 5) || (u == 5 && v == 3))

/-- Symmetry of the octahedron adjacency relation. -/
theorem octAdj_symm {u v : Fin 6} (h : octAdj u v = true) : octAdj v u = true := by
  fin_cases u <;> fin_cases v <;> simp_all [octAdj]

/-- Irreflexivity of the octahedron adjacency relation. -/
theorem octAdj_irrefl (u : Fin 6) : octAdj u u = false := by
  fin_cases u <;> decide

/-- Directed edges (24 half-edges) of the octahedron. -/
abbrev OctDart : Type := { p : Fin 6 × Fin 6 // octAdj p.1 p.2 = true }

/-- The 1-skeleton Serre graph of the octahedron. -/
abbrev octGraph : SerreGraph.{0, 0} where
  V := Fin 6
  E := OctDart
  src e := e.1.1
  rev e := ⟨(e.1.2, e.1.1), octAdj_symm e.2⟩
  rev_rev e := by cases e; rfl
  rev_ne e := by
    intro h
    have h1 : e.1.2 = e.1.1 := congrArg (fun x => x.1.1) h
    have h2 := e.2
    rw [← h1, octAdj_irrefl] at h2
    exact Bool.noConfusion h2

/-- Oriented cyclic vertex triples of the 8 triangular faces of the octahedron:
faces `0..3` surround the north vertex `0` and faces `4..7` surround the south vertex `1`. -/
@[expose] def octFaceVert : Fin 8 → Fin 3 → Fin 6
  | 0 => ![0, 2, 3]
  | 1 => ![0, 3, 4]
  | 2 => ![0, 4, 5]
  | 3 => ![0, 5, 2]
  | 4 => ![1, 3, 2]
  | 5 => ![1, 4, 3]
  | 6 => ![1, 5, 4]
  | 7 => ![1, 2, 5]

/-- Every consecutive vertex pair around an octahedron face is an octahedron edge. -/
theorem octFaceVert_adj (f : Fin 8) (i : Fin 3) :
    octAdj (octFaceVert f i) (octFaceVert f (finRotate 3 i)) = true := by
  fin_cases f <;> fin_cases i <;> decide

/-- The combinatorial polygonal complex of the octahedron. -/
abbrev octComplex : PolygonalComplex.{0, 0, 0} where
  graph := octGraph
  Face := Fin 8
  sides _ := 3
  sides_pos _ := by decide
  side f i := ⟨(octFaceVert f i, octFaceVert f (finRotate 3 i)), octFaceVert_adj f i⟩
  tgt_side f i := rfl

private def octCornerOfPair : Fin 6 → Fin 6 → octComplex.Corner
  | 0, 2 => ⟨0, 0⟩ | 2, 3 => ⟨0, 1⟩ | 3, 0 => ⟨0, 2⟩
  | 0, 3 => ⟨1, 0⟩ | 3, 4 => ⟨1, 1⟩ | 4, 0 => ⟨1, 2⟩
  | 0, 4 => ⟨2, 0⟩ | 4, 5 => ⟨2, 1⟩ | 5, 0 => ⟨2, 2⟩
  | 0, 5 => ⟨3, 0⟩ | 5, 2 => ⟨3, 1⟩ | 2, 0 => ⟨3, 2⟩
  | 1, 3 => ⟨4, 0⟩ | 3, 2 => ⟨4, 1⟩ | 2, 1 => ⟨4, 2⟩
  | 1, 4 => ⟨5, 0⟩ | 4, 3 => ⟨5, 1⟩ | 3, 1 => ⟨5, 2⟩
  | 1, 5 => ⟨6, 0⟩ | 5, 4 => ⟨6, 1⟩ | 4, 1 => ⟨6, 2⟩
  | 1, 2 => ⟨7, 0⟩ | 2, 5 => ⟨7, 1⟩ | 5, 1 => ⟨7, 2⟩
  | _, _ => ⟨0, 0⟩

private theorem octPair_eq_iff (f : Fin 8) (i : Fin 3) (u v : Fin 6) (h : octAdj u v = true) :
    (octFaceVert f i = u ∧ octFaceVert f (finRotate 3 i) = v) ↔
      (⟨f, i⟩ : octComplex.Corner) = octCornerOfPair u v := by
  revert f i u v h
  decide

private theorem octOutgoing_eq_iff (c : octComplex.Corner) (e : OctDart) :
    octComplex.outgoing c = e ↔ c = octCornerOfPair e.1.1 e.1.2 := by
  rw [PolygonalComplex.outgoing_def]
  rcases c with ⟨f, i⟩
  rcases e with ⟨⟨u, v⟩, huv⟩
  change (⟨(octFaceVert f i, octFaceVert f (finRotate 3 i)), octFaceVert_adj f i⟩ : OctDart) =
    ⟨(u, v), huv⟩ ↔ _
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  exact octPair_eq_iff f i u v huv

/-- Every directed octahedron dart appears on the left of exactly one triangular face. -/
theorem octOrientedLeft (e : octComplex.graph.E) : octComplex.sideCount e = 1 := by
  rw [PolygonalComplex.sideCount_def]
  have heq : {c : octComplex.Corner // octComplex.outgoing c = e} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨octCornerOfPair e.1.1 e.1.2, (octOutgoing_eq_iff _ e).mpr rfl⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext ((octOutgoing_eq_iff c e).mp hc).symm
      right_inv := fun () => rfl }
  rw [Nat.card_congr heq]
  simp

private theorem octFaceVert_eq_of_iff (f g : Fin 8)
    (hiff : ∀ x : Fin 6, (∃ i : Fin 3, octFaceVert f i = x) ↔
      (∃ i : Fin 3, octFaceVert g i = x)) : f = g := by
  fin_cases f <;> fin_cases g <;>
    first | rfl | (exfalso; revert hiff; decide)

/-- The octahedron complex is triangulated. -/
theorem oct_isTriangulated : octComplex.IsTriangulated where
  sides_eq_three _ := rfl
  eq_of_src_eq_of_tgt_eq e e' hsrc htgt := by
    rcases e with ⟨⟨u, v⟩, h⟩
    rcases e' with ⟨⟨u', v'⟩, h'⟩
    exact Subtype.ext (Prod.ext hsrc htgt)
  faceVertices_injective := by
    intro f g hfg
    apply octFaceVert_eq_of_iff f g
    intro x
    have hx := Set.ext_iff.mp hfg x
    rwa [PolygonalComplex.mem_faceVertices_iff, PolygonalComplex.mem_faceVertices_iff] at hx

private theorem oct_edge_path {u v : Fin 6} (h : octAdj u v = true) :
    Nonempty (octGraph.Path u v) :=
  ⟨@Quiver.Hom.toPath octGraph.V octGraph.toQuiver u v (octGraph.dart ⟨(u, v), h⟩)⟩

/-- The octahedron 1-skeleton is connected. -/
theorem oct_graph_connected : octGraph.Connected := by
  rw [SerreGraph.connected_iff]
  refine ⟨⟨0⟩, SerreGraph.preconnected_of_forall_nonempty_path octGraph 0 fun b => ?_⟩
  fin_cases b
  · exact ⟨@Quiver.Path.nil octGraph.V octGraph.toQuiver 0⟩
  · obtain ⟨p1⟩ := oct_edge_path (u := 0) (v := 2) (by decide)
    obtain ⟨p2⟩ := oct_edge_path (u := 2) (v := 1) (by decide)
    exact ⟨@Quiver.Path.comp octGraph.V octGraph.toQuiver _ _ _ p1 p2⟩
  · exact oct_edge_path (u := 0) (v := 2) (by decide)
  · exact oct_edge_path (u := 0) (v := 3) (by decide)
  · exact oct_edge_path (u := 0) (v := 4) (by decide)
  · exact oct_edge_path (u := 0) (v := 5) (by decide)

private theorem oct_link_step (v : Fin 6) (c : octComplex.Corner)
    {a b : (octComplex.vertexLink v).V}
    (ha : a.1 = octComplex.outgoing c)
    (hb : b.1 = octGraph.rev (octComplex.incoming c)) :
    Nonempty ((octComplex.vertexLink v).Path a b) :=
  octComplex.nonempty_vertexLink_path_of_corner c ha hb

private def octGerm (u v : Fin 6) (h : octAdj u v = true) : (octComplex.vertexLink u).V :=
  ⟨⟨(u, v), h⟩, rfl⟩

private theorem octGerm_mem_four (u v₀ v₁ v₂ v₃ : Fin 6)
    (h₀ : octAdj u v₀ = true) (h₁ : octAdj u v₁ = true)
    (h₂ : octAdj u v₂ = true) (h₃ : octAdj u v₃ = true)
    (hdec : ∀ w : Fin 6, octAdj u w = true → w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃)
    (g : (octComplex.vertexLink u).V) :
    g = octGerm u v₀ h₀ ∨ g = octGerm u v₁ h₁ ∨
      g = octGerm u v₂ h₂ ∨ g = octGerm u v₃ h₃ := by
  rcases g with ⟨⟨⟨u', w⟩, h⟩, hu⟩
  dsimp only [octGraph] at hu
  subst hu
  rcases hdec w h with rfl | rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem oct_link_connected_of_chain (v : Fin 6)
    (g₀ g₁ g₂ g₃ : (octComplex.vertexLink v).V)
    (hcov : ∀ g : (octComplex.vertexLink v).V, g = g₀ ∨ g = g₁ ∨ g = g₂ ∨ g = g₃)
    (p01 : Nonempty ((octComplex.vertexLink v).Path g₀ g₁))
    (p12 : Nonempty ((octComplex.vertexLink v).Path g₁ g₂))
    (p23 : Nonempty ((octComplex.vertexLink v).Path g₂ g₃)) :
    (octComplex.vertexLink v).Connected := by
  rw [SerreGraph.connected_iff]
  refine ⟨⟨g₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ g₀ fun g => ?_⟩
  rcases hcov g with rfl | rfl | rfl | rfl
  · exact ⟨.nil⟩
  · exact p01
  · exact ⟨p01.some.comp p12.some⟩
  · exact ⟨(p01.some.comp p12.some).comp p23.some⟩

/-- Every vertex of the octahedron has a circular surface link of degree 4. -/
theorem oct_hasSurfaceLink (v : octComplex.graph.V) : octComplex.HasSurfaceLink v := by
  rw [PolygonalComplex.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, Or.inl fun e _ => ?_⟩
  · fin_cases v
    · exact oct_link_connected_of_chain 0
        (octGerm 0 2 (by decide)) (octGerm 0 3 (by decide))
        (octGerm 0 4 (by decide)) (octGerm 0 5 (by decide))
        (octGerm_mem_four 0 2 3 4 5 _ _ _ _ (by decide))
        (oct_link_step 0 ⟨0, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 0 ⟨1, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 0 ⟨2, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
    · exact oct_link_connected_of_chain 1
        (octGerm 1 3 (by decide)) (octGerm 1 2 (by decide))
        (octGerm 1 5 (by decide)) (octGerm 1 4 (by decide))
        (octGerm_mem_four 1 3 2 5 4 _ _ _ _ (by decide))
        (oct_link_step 1 ⟨4, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 1 ⟨7, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 1 ⟨6, 0⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
    · exact oct_link_connected_of_chain 2
        (octGerm 2 3 (by decide)) (octGerm 2 0 (by decide))
        (octGerm 2 5 (by decide)) (octGerm 2 1 (by decide))
        (octGerm_mem_four 2 3 0 5 1 _ _ _ _ (by decide))
        (oct_link_step 2 ⟨0, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 2 ⟨3, 2⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 2 ⟨7, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
    · exact oct_link_connected_of_chain 3
        (octGerm 3 4 (by decide)) (octGerm 3 0 (by decide))
        (octGerm 3 2 (by decide)) (octGerm 3 1 (by decide))
        (octGerm_mem_four 3 4 0 2 1 _ _ _ _ (by decide))
        (oct_link_step 3 ⟨1, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 3 ⟨0, 2⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 3 ⟨4, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
    · exact oct_link_connected_of_chain 4
        (octGerm 4 5 (by decide)) (octGerm 4 0 (by decide))
        (octGerm 4 3 (by decide)) (octGerm 4 1 (by decide))
        (octGerm_mem_four 4 5 0 3 1 _ _ _ _ (by decide))
        (oct_link_step 4 ⟨2, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 4 ⟨1, 2⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 4 ⟨5, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
    · exact oct_link_connected_of_chain 5
        (octGerm 5 2 (by decide)) (octGerm 5 0 (by decide))
        (octGerm 5 4 (by decide)) (octGerm 5 1 (by decide))
        (octGerm_mem_four 5 2 0 4 1 _ _ _ _ (by decide))
        (oct_link_step 5 ⟨3, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 5 ⟨2, 2⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
        (oct_link_step 5 ⟨6, 1⟩ (by rw [PolygonalComplex.outgoing_def]; rfl)
          (by rw [PolygonalComplex.incoming_def]; rfl))
  · rw [PolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount,
      octOrientedLeft, octOrientedLeft]

/-- The combinatorial `SurfaceModel` of the octahedron. -/
abbrev octSurface : SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := octComplex
  finite_face := inferInstance
  connected := oct_graph_connected
  hasSurfaceLink := oct_hasSurfaceLink

/-- Helper constructing a 3D Euclidean point `(x, y, z) ∈ EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def mkPt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Non-convex saddle-octahedron coordinates in `ℝ³`:
* `0`: north saddle vertex `(0, 0, 0)` (exact total angle `8π/3 > 2π`, hyperbolic),
* `1`: south pole `(0, 0, -4)` (total angle `< 2π`, spherical),
* `2..5`: alternating saddle equator `(1,0,1), (0,1,-1), (-1,0,1), (0,-1,-1)`. -/
@[expose] def saddlePos : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkPt3 0 0 0
  | 1 => mkPt3 0 0 (-4)
  | 2 => mkPt3 1 0 1
  | 3 => mkPt3 0 1 (-1)
  | 4 => mkPt3 (-1) 0 1
  | 5 => mkPt3 0 (-1) (-1)

private theorem not_collinear_of_det2_ne_zero {p q r : EuclideanSpace ℝ (Fin 3)}
    (hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert p _)).mp hcol
  obtain ⟨tq, hq⟩ := hv q (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨tr, hr⟩ := hv r (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hq0 : q 0 - p 0 = tq * v 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hq
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
  have hq1 : q 1 - p 1 = tq * v 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hq
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
  have hr0 : r 0 - p 0 = tr * v 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hr
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
  have hr1 : r 1 - p 1 = tr * v 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hr
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
  apply hdet
  rw [hq0, hq1, hr0, hr1]
  ring

private theorem saddlePos_det2_ne_zero (f : Fin 8) (i : Fin 3) :
    (saddlePos (octFaceVert f i) 0 -
        saddlePos (octFaceVert f ((finRotate 3).symm i)) 0) *
      (saddlePos (octFaceVert f (finRotate 3 i)) 1 -
        saddlePos (octFaceVert f ((finRotate 3).symm i)) 1) -
      (saddlePos (octFaceVert f i) 1 -
        saddlePos (octFaceVert f ((finRotate 3).symm i)) 1) *
      (saddlePos (octFaceVert f (finRotate 3 i)) 0 -
        saddlePos (octFaceVert f ((finRotate 3).symm i)) 0) ≠ 0 := by
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have hs0 : (finRotate 3).symm 0 = 2 := by decide
  have hs1 : (finRotate 3).symm 1 = 0 := by decide
  have hs2 : (finRotate 3).symm 2 = 1 := by decide
  fin_cases f <;> fin_cases i <;>
    simp only [hr0, hr1, hr2, hs0, hs1, hs2, octFaceVert, saddlePos, mkPt3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    norm_num

/-- Every triangular face of the saddle octahedron is geometrically non-degenerate in `ℝ³`. -/
theorem saddleOctahedron_nondegenerate (c : octSurface.toPolygonalComplex.Corner) :
    ¬ Collinear ℝ
      ({saddlePos (octSurface.graph.src (octSurface.toPolygonalComplex.incoming c)),
        saddlePos (octSurface.toPolygonalComplex.cornerVertex c),
        saddlePos (octSurface.graph.tgt (octSurface.toPolygonalComplex.outgoing c))}
        : Set (EuclideanSpace ℝ (Fin 3))) := by
  rcases c with ⟨f, i⟩
  apply not_collinear_of_det2_ne_zero
  have h1 : octComplex.cornerVertex ⟨f, i⟩ = octFaceVert f i := by
    rw [← PolygonalComplex.src_outgoing, PolygonalComplex.outgoing_def]
  have h2 : octGraph.src (octComplex.incoming ⟨f, i⟩) =
      octFaceVert f ((finRotate 3).symm i) := by
    rw [PolygonalComplex.incoming_def]
  have h3 : octGraph.tgt (octComplex.outgoing ⟨f, i⟩) =
      octFaceVert f (finRotate 3 i) := by
    rw [PolygonalComplex.outgoing_def]; rfl
  rw [h1, h2, h3]
  exact saddlePos_det2_ne_zero f i

/-- **Concrete Non-Convex Polyhedron Witness (`SimplicialPolyhedron`)**:
A closed, triangulated, consistently oriented non-convex octahedron embedded in `ℝ³` with a
hyperbolic north vertex (`τ = 8π/3`) and a spherical south pole (`τ < 2π`). -/
abbrev saddleOctahedron : SimplicialPolyhedron where
  surface := octSurface
  isTriangulated := oct_isTriangulated
  orientedLeft := octOrientedLeft
  pos := saddlePos
  nondegenerate := saddleOctahedron_nondegenerate

/-! ### Exact Total Angles: Hyperbolic North Vertex (`τ = 8π/3`) and Spherical South Pole -/

private theorem inner_mkPt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (mkPt3 x₁ y₁ z₁) (mkPt3 x₂ y₂ z₂) =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [mkPt3, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private theorem norm_mkPt3 (x y z : ℝ) :
    ‖mkPt3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [mkPt3, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private theorem sub_mkPt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkPt3 x₁ y₁ z₁ - mkPt3 x₂ y₂ z₂ = mkPt3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [mkPt3]

private theorem angle_eq_two_pi_div_three_of_saddle (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ)
    (hinner : x₁ * x₂ + y₁ * y₂ + z₁ * z₂ = -1)
    (hn1 : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 2)
    (hn2 : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 2) :
    ∠ (mkPt3 x₁ y₁ z₁) (mkPt3 0 0 0) (mkPt3 x₂ y₂ z₂) = 2 * Real.pi / 3 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_mkPt3, sub_mkPt3]
  simp only [sub_zero, InnerProductGeometry.angle, inner_mkPt3, norm_mkPt3, hinner, hn1, hn2]
  rw [Real.mul_self_sqrt (by norm_num)]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have hpi : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hpi, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private theorem angle_lt_pi_div_two_of_inner_pos {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hpos : 0 < x₁ * x₂ + y₁ * y₂ + z₁ * z₂)
    (hn1 : 0 < x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2)
    (hn2 : 0 < x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) :
    InnerProductGeometry.angle (mkPt3 x₁ y₁ z₁) (mkPt3 x₂ y₂ z₂) < Real.pi / 2 := by
  rw [InnerProductGeometry.angle, inner_mkPt3, norm_mkPt3, norm_mkPt3]
  have hquot : 0 < (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) /
      (Real.sqrt (x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2)) :=
    div_pos hpos (mul_pos (Real.sqrt_pos.mpr hn1) (Real.sqrt_pos.mpr hn2))
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) hquot (by
    have hcs := real_inner_le_norm (mkPt3 x₁ y₁ z₁) (mkPt3 x₂ y₂ z₂)
    rw [inner_mkPt3, norm_mkPt3, norm_mkPt3] at hcs
    exact (div_le_one (mul_pos (Real.sqrt_pos.mpr hn1) (Real.sqrt_pos.mpr hn2))).mpr hcs)

private theorem saddleOctahedron_cornerVertex_eq (f : Fin 8) (i : Fin 3) :
    octComplex.cornerVertex ⟨f, i⟩ = octFaceVert f i := by
  rw [← PolygonalComplex.src_outgoing, PolygonalComplex.outgoing_def]

private theorem saddleOctahedron_cornerAngle_eq (f : Fin 8) (i : Fin 3) :
    saddleOctahedron.cornerAngle ⟨f, i⟩ =
      ∠ (saddlePos (octFaceVert f ((finRotate 3).symm i)))
        (saddlePos (octFaceVert f i))
        (saddlePos (octFaceVert f (finRotate 3 i))) := by
  rw [SimplicialPolyhedron.cornerAngle_eq]
  have h1 : octComplex.cornerVertex ⟨f, i⟩ = octFaceVert f i :=
    saddleOctahedron_cornerVertex_eq f i
  have h2 : octGraph.src (octComplex.incoming ⟨f, i⟩) =
      octFaceVert f ((finRotate 3).symm i) := by
    rw [PolygonalComplex.incoming_def]
  have h3 : octGraph.tgt (octComplex.outgoing ⟨f, i⟩) =
      octFaceVert f (finRotate 3 i) := by
    rw [PolygonalComplex.outgoing_def]; rfl
  rw [h1, h2, h3]

/-- Exact total angle around the north saddle vertex `0`: `τ(0) = 8π/3`. -/
theorem saddleOctahedron_totalAngle_north :
    saddleOctahedron.totalAngle (0 : Fin 6) = 8 * Real.pi / 3 := by
  classical
  rw [SimplicialPolyhedron.totalAngle_eq_finsum, finsum_eq_sum_of_fintype]
  let e : Fin 4 ≃ {c : saddleOctahedron.Corner // octComplex.cornerVertex c = (0 : Fin 6)} :=
    { toFun := fun k => match k with
        | 0 => ⟨⟨0, 0⟩, saddleOctahedron_cornerVertex_eq 0 0⟩
        | 1 => ⟨⟨1, 0⟩, saddleOctahedron_cornerVertex_eq 1 0⟩
        | 2 => ⟨⟨2, 0⟩, saddleOctahedron_cornerVertex_eq 2 0⟩
        | 3 => ⟨⟨3, 0⟩, saddleOctahedron_cornerVertex_eq 3 0⟩
      invFun := fun ⟨⟨f, _⟩, _⟩ => match f with
        | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := by
        rintro ⟨⟨f, i⟩, h⟩
        rw [saddleOctahedron_cornerVertex_eq] at h
        fin_cases f <;> fin_cases i <;> simp_all [octFaceVert] }
  rw [← Fintype.sum_equiv e (fun k => saddleOctahedron.cornerAngle (e k).1)
    (fun c => saddleOctahedron.cornerAngle c.1) (fun _ => rfl), Fin.sum_univ_four]
  have hr0 : finRotate 3 0 = 1 := by decide
  have hs0 : (finRotate 3).symm 0 = 2 := by decide
  have h0 : saddleOctahedron.cornerAngle ⟨0, 0⟩ = 2 * Real.pi / 3 := by
    rw [saddleOctahedron_cornerAngle_eq, hr0, hs0]
    exact angle_eq_two_pi_div_three_of_saddle _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h1 : saddleOctahedron.cornerAngle ⟨1, 0⟩ = 2 * Real.pi / 3 := by
    rw [saddleOctahedron_cornerAngle_eq, hr0, hs0]
    exact angle_eq_two_pi_div_three_of_saddle _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : saddleOctahedron.cornerAngle ⟨2, 0⟩ = 2 * Real.pi / 3 := by
    rw [saddleOctahedron_cornerAngle_eq, hr0, hs0]
    exact angle_eq_two_pi_div_three_of_saddle _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : saddleOctahedron.cornerAngle ⟨3, 0⟩ = 2 * Real.pi / 3 := by
    rw [saddleOctahedron_cornerAngle_eq, hr0, hs0]
    exact angle_eq_two_pi_div_three_of_saddle _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  change saddleOctahedron.cornerAngle ⟨0, 0⟩ + saddleOctahedron.cornerAngle ⟨1, 0⟩ +
    saddleOctahedron.cornerAngle ⟨2, 0⟩ + saddleOctahedron.cornerAngle ⟨3, 0⟩ = 8 * Real.pi / 3
  rw [h0, h1, h2, h3]
  ring

/-- The north saddle vertex `0` of `saddleOctahedron` is hyperbolic (`τ(0) = 8π/3 > 2π`). -/
theorem saddleOctahedron_isHyperbolic_north :
    saddleOctahedron.IsHyperbolic (0 : Fin 6) := by
  rw [SimplicialPolyhedron.isHyperbolic_iff, saddleOctahedron_totalAngle_north]
  linarith [Real.pi_pos]

/-- The south pole `1` of `saddleOctahedron` is strictly spherical (`τ(1) < 2π`). -/
theorem saddleOctahedron_isSpherical_south :
    saddleOctahedron.IsSpherical (1 : Fin 6) := by
  classical
  rw [SimplicialPolyhedron.isSpherical_iff, SimplicialPolyhedron.totalAngle_eq_finsum,
    finsum_eq_sum_of_fintype]
  let e : Fin 4 ≃ {c : saddleOctahedron.Corner // octComplex.cornerVertex c = (1 : Fin 6)} :=
    { toFun := fun k => match k with
        | 0 => ⟨⟨4, 0⟩, saddleOctahedron_cornerVertex_eq 4 0⟩
        | 1 => ⟨⟨5, 0⟩, saddleOctahedron_cornerVertex_eq 5 0⟩
        | 2 => ⟨⟨6, 0⟩, saddleOctahedron_cornerVertex_eq 6 0⟩
        | 3 => ⟨⟨7, 0⟩, saddleOctahedron_cornerVertex_eq 7 0⟩
      invFun := fun ⟨⟨f, _⟩, _⟩ => match f with
        | 4 => 0 | 5 => 1 | 6 => 2 | _ => 3
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := by
        rintro ⟨⟨f, i⟩, h⟩
        rw [saddleOctahedron_cornerVertex_eq] at h
        fin_cases f <;> fin_cases i <;> simp_all [octFaceVert] }
  rw [← Fintype.sum_equiv e (fun k => saddleOctahedron.cornerAngle (e k).1)
    (fun c => saddleOctahedron.cornerAngle c.1) (fun _ => rfl), Fin.sum_univ_four]
  have hr0 : finRotate 3 0 = 1 := by decide
  have hs0 : (finRotate 3).symm 0 = 2 := by decide
  have hlt : ∀ f : Fin 8, f ∈ ({4, 5, 6, 7} : Finset (Fin 8)) →
      saddleOctahedron.cornerAngle ⟨f, 0⟩ < Real.pi / 2 := by
    intro f hf
    rw [saddleOctahedron_cornerAngle_eq, hr0, hs0]
    fin_cases f <;> simp at hf
    all_goals
      simp only [octFaceVert, saddlePos, EuclideanGeometry.angle, vsub_eq_sub, sub_mkPt3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      exact angle_lt_pi_div_two_of_inner_pos (by norm_num) (by norm_num) (by norm_num)
  have h4 := hlt 4 (by decide)
  have h5 := hlt 5 (by decide)
  have h6 := hlt 6 (by decide)
  have h7 := hlt 7 (by decide)
  change saddleOctahedron.cornerAngle ⟨4, 0⟩ + saddleOctahedron.cornerAngle ⟨5, 0⟩ +
    saddleOctahedron.cornerAngle ⟨6, 0⟩ + saddleOctahedron.cornerAngle ⟨7, 0⟩ < 2 * Real.pi
  linarith

/-! ### Non-Degenerate Geodesic Through Hyperbolic Vertex and Interval Propagation Witnesses -/

/-- The directed edge from `a₀` (`2`) to north saddle vertex `v₀` (`0`). -/
abbrev octEdge20 : saddleOctahedron.Edge := ⟨(2, 0), by decide⟩

/-- The directed edge from north saddle vertex `v₀` (`0`) to `a₂` (`4`). -/
abbrev octEdge04 : saddleOctahedron.Edge := ⟨(0, 4), by decide⟩

/-- The directed edge from `a₀` (`2`) to `a₁` (`3`). -/
abbrev octEdge23 : saddleOctahedron.Edge := ⟨(2, 3), by decide⟩

private noncomputable abbrev seg20 : StraightUnfoldedSegment saddleOctahedron where
  startEdge := octEdge20
  startCoord := 0
  startCoord_mem := saddleOctahedron.zero_mem_inTriangle octEdge20
  startPoint := SurfacePoint.vertex (2 : Fin 6)
  startPoint_coord := SurfacePoint.hasLocalCoord_vertex_src octEdge20
  sides := []
  endCoord := (saddleOctahedron.edgeLength octEdge20 : ℂ)
  endCoord_mem := saddleOctahedron.edgeLength_mem_inTriangle octEdge20
  endPoint := SurfacePoint.vertex (0 : Fin 6)
  endPoint_coord := SurfacePoint.hasLocalCoord_vertex_tgt octEdge20
  crossingParams := []
  crossingParams_length := rfl
  crossingParams_ordered := ⟨by simp, List.Pairwise.nil⟩
  crosses_edges := fun k => Fin.elim0 k

private noncomputable abbrev seg04 : StraightUnfoldedSegment saddleOctahedron where
  startEdge := octEdge04
  startCoord := 0
  startCoord_mem := saddleOctahedron.zero_mem_inTriangle octEdge04
  startPoint := SurfacePoint.vertex (0 : Fin 6)
  startPoint_coord := SurfacePoint.hasLocalCoord_vertex_src octEdge04
  sides := []
  endCoord := (saddleOctahedron.edgeLength octEdge04 : ℂ)
  endCoord_mem := saddleOctahedron.edgeLength_mem_inTriangle octEdge04
  endPoint := SurfacePoint.vertex (4 : Fin 6)
  endPoint_coord := SurfacePoint.hasLocalCoord_vertex_tgt octEdge04
  crossingParams := []
  crossingParams_length := rfl
  crossingParams_ordered := ⟨by simp, List.Pairwise.nil⟩
  crosses_edges := fun k => Fin.elim0 k

/-- Concrete non-degenerate 2-segment geodesic on `saddleOctahedron` from `a₀` (`2`) through
the hyperbolic saddle vertex `v₀` (`0`, `τ = 8π/3`) to `a₂` (`4`), with side angles
`4π/3 ≥ π` on both sides. -/
noncomputable def saddleOctahedron_geodesic_through_north :
    Geodesic saddleOctahedron (SurfacePoint.vertex (2 : Fin 6))
      (SurfacePoint.vertex (4 : Fin 6)) :=
  Geodesic.cons seg20
    { vertex := (0 : Fin 6)
      incomingAngle := 0
      outgoingAngle := 4 * Real.pi / 3
      leftAngle := 4 * Real.pi / 3
      rightAngle := 4 * Real.pi / 3
      leftAngle_ge_pi := by linarith [Real.pi_pos]
      rightAngle_ge_pi := by linarith [Real.pi_pos]
      angle_sum_eq := by rw [saddleOctahedron_totalAngle_north]; ring
      angle_diff_mod := ⟨0, by ring⟩ }
    (Geodesic.single seg04) rfl

/-- Joint non-vacuity witness for `Geodesic`, Lemma 2.4 (`geodesic_not_pass_through_spherical`),
and positive geodesic length on `saddleOctahedron`. -/
theorem saddleOctahedron_geodesic_witness :
    saddleOctahedron_geodesic_through_north.PassesThroughVertex (0 : Fin 6) ∧
      ¬ saddleOctahedron_geodesic_through_north.PassesThroughVertex (1 : Fin 6) ∧
      0 < saddleOctahedron_geodesic_through_north.length := by
  refine ⟨Geodesic.passesThroughVertex_cons_head ..,
    fun h => geodesic_not_pass_through_spherical _ h saddleOctahedron_isSpherical_south, ?_⟩
  unfold saddleOctahedron_geodesic_through_north
  rw [Geodesic.length_cons, Geodesic.length_single]
  have hlen1 : seg20.length = saddleOctahedron.edgeLength octEdge20 := by
    have h : seg20 = StraightUnfoldedSegment.inSingleFace octEdge20
        (saddleOctahedron.zero_mem_inTriangle octEdge20)
        (SurfacePoint.hasLocalCoord_vertex_src octEdge20)
        (saddleOctahedron.edgeLength_mem_inTriangle octEdge20)
        (SurfacePoint.hasLocalCoord_vertex_tgt octEdge20) := rfl
    rw [h, StraightUnfoldedSegment.length_inSingleFace, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (saddleOctahedron.edgeLength_pos _).le]
  have hlen2 : seg04.length = saddleOctahedron.edgeLength octEdge04 := by
    have h : seg04 = StraightUnfoldedSegment.inSingleFace octEdge04
        (saddleOctahedron.zero_mem_inTriangle octEdge04)
        (SurfacePoint.hasLocalCoord_vertex_src octEdge04)
        (saddleOctahedron.edgeLength_mem_inTriangle octEdge04)
        (SurfacePoint.hasLocalCoord_vertex_tgt octEdge04) := rfl
    rw [h, StraightUnfoldedSegment.length_inSingleFace, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (saddleOctahedron.edgeLength_pos _).le]
  rw [hlen1, hlen2]
  linarith [saddleOctahedron.edgeLength_pos octEdge20, saddleOctahedron.edgeLength_pos octEdge04]

/-- Concrete non-degenerate `Interval` on `saddleOctahedron` along equatorial edge `(2, 3)`
facing north vertex `0`, witnessing `Interval.propagateAcrossEdge` and `Interval.yieldsGeodesic`. -/
@[expose] noncomputable def saddleOctahedron_interval : Interval saddleOctahedron where
  parent := none
  edge := octEdge23
  face := saddleOctahedron.leftFace octEdge23
  face_eq := rfl
  extentLeft := 0
  extentRight := saddleOctahedron.edgeLength octEdge23
  extentLeft_nonneg := le_rfl
  extentLeft_le_right := (saddleOctahedron.edgeLength_pos octEdge23).le
  extentRight_le_len := le_rfl
  center := saddleOctahedron.localApex octEdge23
  center_im_pos := saddleOctahedron.localApex_im_pos octEdge23
  depth := 0
  depth_nonneg := le_rfl
  isPseudoSource := false

theorem saddleOctahedron_interval_propagate_witness :
    let res := saddleOctahedron_interval.propagateAcrossEdge 0
      (saddleOctahedron.edgeLength_pos octEdge23)
    1 ≤ res.numChildren ∧ res.numChildren ≤ 2 ∧
      saddleOctahedron_interval.yieldsGeodesic (0 : ℂ) := by
  refine ⟨(saddleOctahedron_interval.propagateAcrossEdge_numChildren_bounds 0
      (saddleOctahedron.edgeLength_pos octEdge23)).1,
    (saddleOctahedron_interval.propagateAcrossEdge_numChildren_bounds 0
      (saddleOctahedron.edgeLength_pos octEdge23)).2, ?_⟩
  rw [Interval.yieldsGeodesic_iff, Interval.memExtent_iff, ← Complex.ofReal_zero,
    Interval.project_ofReal]
  exact ⟨saddleOctahedron.zero_mem_inTriangle octEdge23,
    saddleOctahedron.localApex_im_pos octEdge23,
    le_rfl, (saddleOctahedron.edgeLength_pos octEdge23).le⟩

/-! ### Non-Degenerate `PrimitiveNetwork` Witness with Multi-Edges (Algorithms 9 & 10) -/

/-- Concrete `PrimitiveNetwork` with 1 hyperbolic vertex (`τ = 8π/3`), two parallel source-to-`v`
multi-edges (Remark 6.4: lengths `1` and `2`, both incoming at angle `0`), one short outgoing arc
`v → sink` (length `1`, outgoing at `4π/3`), and one long outgoing arc `v → sink` (length `5`,
pruned at `R = 4`). -/
noncomputable abbrev witnessPrimitiveNetwork : PrimitiveNetwork where
  H := Unit
  totalAngle _ := 8 * Real.pi / 3
  hyperbolic _ := by linarith [Real.pi_pos]
  Arc := Fin 4
  arc
    | 0 => ⟨.source, .hyp (), by simp, by simp, 1, by norm_num, 0, 0⟩
    | 1 => ⟨.source, .hyp (), by simp, by simp, 2, by norm_num, 0, 0⟩
    | 2 => ⟨.hyp (), .sink, by simp, by simp, 1, by norm_num, 4 * Real.pi / 3, 0⟩
    | 3 => ⟨.hyp (), .sink, by simp, by simp, 5, by norm_num, 4 * Real.pi / 3, 0⟩

private theorem witness_canFollow_02 :
    witnessPrimitiveNetwork.CanFollow (0 : Fin 4) (2 : Fin 4) := by
  rw [PrimitiveNetwork.canFollow_iff]
  refine ⟨(), rfl, rfl, ?_⟩
  rw [connectable_iff_side_angles]
  refine ⟨4 * Real.pi / 3, 4 * Real.pi / 3, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by change 4 * Real.pi / 3 + 4 * Real.pi / 3 = 8 * Real.pi / 3; ring, ⟨0, by ring⟩⟩

private theorem witness_canFollow_12 :
    witnessPrimitiveNetwork.CanFollow (1 : Fin 4) (2 : Fin 4) := by
  rw [PrimitiveNetwork.canFollow_iff]
  refine ⟨(), rfl, rfl, ?_⟩
  rw [connectable_iff_side_angles]
  refine ⟨4 * Real.pi / 3, 4 * Real.pi / 3, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by change 4 * Real.pi / 3 + 4 * Real.pi / 3 = 8 * Real.pi / 3; ring, ⟨0, by ring⟩⟩

/-- Joint witness for `PrimitiveNetwork`, multi-edge coexistence (Remark 6.4), Algorithm 9
exactness (`reducedEnumQuery_exact`), and Algorithm 10 exactness
(`runConstructGeodesicGraph_eq_geodesicGraphEdges`) at length bound `R = 4`. -/
theorem witnessPrimitiveNetwork_algorithms_exact :
    ([0, 2] : List (Fin 4)) ∈ witnessPrimitiveNetwork.reducedEnumQuery 4
        witnessPrimitiveNetwork.minPrefixDepth 4 ∧
      ([1, 2] : List (Fin 4)) ∈ witnessPrimitiveNetwork.reducedEnumQuery 4
        witnessPrimitiveNetwork.minPrefixDepth 4 ∧
      (0 : Fin 4) ∈ witnessPrimitiveNetwork.runConstructGeodesicGraph 4 ∧
      (1 : Fin 4) ∈ witnessPrimitiveNetwork.runConstructGeodesicGraph 4 ∧
      (2 : Fin 4) ∈ witnessPrimitiveNetwork.runConstructGeodesicGraph 4 ∧
      (3 : Fin 4) ∉ witnessPrimitiveNetwork.runConstructGeodesicGraph 4 := by
  have hge : ∀ p : List (Fin 4), (p.length : ℝ) ≤ witnessPrimitiveNetwork.chainLength p := by
    intro p
    induction p with
    | nil =>
      rw [List.length_nil, Nat.cast_zero, PrimitiveNetwork.chainLength_nil]
    | cons a rest ih =>
      rw [PrimitiveNetwork.chainLength_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : (1 : ℝ) ≤ (witnessPrimitiveNetwork.arc a).length := by
        fin_cases a <;> norm_num [witnessPrimitiveNetwork]
      linarith
  have hfuel : ∀ p : List (Fin 4), witnessPrimitiveNetwork.chainLength p < 4 → p.length ≤ 4 := by
    intro p hlen
    have : (p.length : ℝ) < 4 := lt_of_le_of_lt (hge p) hlen
    exact_mod_cast this.le
  rw [witnessPrimitiveNetwork.reducedEnumQuery_exact 4 hfuel,
    witnessPrimitiveNetwork.reducedEnumQuery_exact 4 hfuel,
    witnessPrimitiveNetwork.runConstructGeodesicGraph_eq_geodesicGraphEdges 4]
  have hp02 : ([0, 2] : List (Fin 4)) ∈ witnessPrimitiveNetwork.boundedGeodesics 4 := by
    rw [PrimitiveNetwork.mem_boundedGeodesics_iff, PrimitiveNetwork.isSourceToSink_iff]
    refine ⟨⟨by simp, rfl, rfl, ?_⟩, ?_⟩
    · rw [PrimitiveNetwork.isValidChain_cons_cons]
      exact ⟨witness_canFollow_02, witnessPrimitiveNetwork.isValidChain_singleton 2⟩
    · rw [PrimitiveNetwork.chainLength_cons, PrimitiveNetwork.chainLength_singleton]
      norm_num [witnessPrimitiveNetwork]
  have hp12 : ([1, 2] : List (Fin 4)) ∈ witnessPrimitiveNetwork.boundedGeodesics 4 := by
    rw [PrimitiveNetwork.mem_boundedGeodesics_iff, PrimitiveNetwork.isSourceToSink_iff]
    refine ⟨⟨by simp, rfl, rfl, ?_⟩, ?_⟩
    · rw [PrimitiveNetwork.isValidChain_cons_cons]
      exact ⟨witness_canFollow_12, witnessPrimitiveNetwork.isValidChain_singleton 2⟩
    · rw [PrimitiveNetwork.chainLength_cons, PrimitiveNetwork.chainLength_singleton]
      norm_num [witnessPrimitiveNetwork]
  have h0 : (0 : Fin 4) ∈ witnessPrimitiveNetwork.geodesicGraphEdges 4 :=
    (witnessPrimitiveNetwork.mem_geodesicGraphEdges_iff_exists 4 0).mpr ⟨[0, 2], hp02, by simp⟩
  have h1 : (1 : Fin 4) ∈ witnessPrimitiveNetwork.geodesicGraphEdges 4 :=
    (witnessPrimitiveNetwork.mem_geodesicGraphEdges_iff_exists 4 1).mpr ⟨[1, 2], hp12, by simp⟩
  have h2 : (2 : Fin 4) ∈ witnessPrimitiveNetwork.geodesicGraphEdges 4 :=
    (witnessPrimitiveNetwork.mem_geodesicGraphEdges_iff_exists 4 2).mpr ⟨[0, 2], hp02, by simp⟩
  have h3 : (3 : Fin 4) ∉ witnessPrimitiveNetwork.geodesicGraphEdges 4 := by
    intro hmem
    obtain ⟨p, hp_mem, hp3⟩ :=
      (witnessPrimitiveNetwork.mem_geodesicGraphEdges_iff_exists 4 3).mp hmem
    have hlen := ((witnessPrimitiveNetwork.mem_boundedGeodesics_iff 4 p).mp hp_mem).2
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp3
    rw [PrimitiveNetwork.chainLength_append, PrimitiveNetwork.chainLength_cons] at hlen
    have hnn1 := witnessPrimitiveNetwork.chainLength_nonneg l₁
    have hnn2 := witnessPrimitiveNetwork.chainLength_nonneg l₂
    have ha3 : (witnessPrimitiveNetwork.arc (3 : Fin 4)).length = 5 := rfl
    linarith
  exact ⟨hp02, hp12, h0, h1, h2, h3⟩

/-! ### Non-Degenerate `GITTrace` Witnesses and Theorem 7.1 Family Witness -/

/-- Concrete 3-step reduced GIT execution on `saddleOctahedron`'s 6 vertices:
`init (k₀ = 2)` → `handleEdge (c = 2)` → `handleVertex` at hyperbolic north vertex `0`
inserting incoming angle `0` into `angleBST 0` and creating `m = 2` pseudo-source intervals. -/
theorem witnessReducedGITTrace :
    ∃ s : GITState (Fin 6), GITTrace .reduced s ∧
      s.intervalsGenerated = 6 ∧
      (s.angleBST 0).numNodes = 1 ∧
      s.timeCost ≤ gitTimeUpperBound 6 ∧
      s.peakSpace ≤ gitSpaceUpperBound 6 := by
  let e0 : EventKey := ⟨1, 0, .edge⟩
  let e1 : EventKey := ⟨3, 1, .edge⟩
  let v0 : EventKey := ⟨2, 0, .vertex⟩
  let v1 : EventKey := ⟨4, 1, .vertex⟩
  let s0 : GITState (Fin 6) := gitInitState 2 [e0, e1] [v0, v1]
  have htr0 : GITTrace .reduced s0 := GITTrace.init 2 [e0, e1] [v0, v1] rfl rfl
  have h0_inv := htr0.invariants
  have hs0_elems : s0.queue.elements = ({e0, e1, v0, v1} : Finset EventKey) := by
    dsimp only [s0]
    rw [gitInitState_queue, pqPushList_elements, AVLTree.elements_nil]
    ext x; simp
  have hleast0 : OrderedSet.LeastResult s0.queue.elements (some e0) := by
    rw [hs0_elems]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact EventKey.le_of_time_lt (by norm_num : e0.time < e1.time)
    · exact EventKey.le_of_time_lt (by norm_num : e0.time < v0.time)
    · exact EventKey.le_of_time_lt (by norm_num : e0.time < v1.time)
  obtain ⟨hq₁, hq1_elems⟩ := pqPop_of_leastResult h0_inv.1.ordered hleast0
  set q₁ := s0.queue.erase e0
  let e2 : EventKey := ⟨5, 2, .edge⟩
  let e3 : EventKey := ⟨6, 3, .edge⟩
  let v2 : EventKey := ⟨7, 3, .vertex⟩
  let s1 : GITState (Fin 6) := gitEdgeStepState s0 q₁ 2 [e2, e3] [v2]
  have htr1 : GITTrace .reduced s1 :=
    GITTrace.handleEdge htr0 e0 q₁ hq₁ rfl 2 (by decide) (by decide) [e2, e3] [v2] rfl rfl
  have h1_inv := htr1.invariants
  have hv0_ne : v0 ≠ e0 := fun h => by
    have : (2 : ℝ) = 1 := congrArg EventKey.time h; norm_num at this
  have hleast1 : OrderedSet.LeastResult s1.queue.elements (some v0) := by
    have hs1_elems : s1.queue.elements =
        ([e2, e3, v2] : List EventKey).toFinset ∪ s0.queue.elements.erase e0 := by
      dsimp only [s1]
      rw [gitEdgeStepState_queue, pqPushList_elements, hq1_elems]
      rfl
    rw [hs1_elems, hs0_elems]
    refine ⟨by simp [hv0_ne], ?_⟩
    intro b hb
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, Finset.notMem_empty, or_false] at hb
    rcases hb with (rfl | rfl | rfl) | ⟨hb_ne, rfl | rfl | rfl | rfl⟩
    · exact EventKey.le_of_time_lt (by norm_num : v0.time < e2.time)
    · exact EventKey.le_of_time_lt (by norm_num : v0.time < e3.time)
    · exact EventKey.le_of_time_lt (by norm_num : v0.time < v2.time)
    · exact absurd rfl hb_ne
    · exact EventKey.le_of_time_lt (by norm_num : v0.time < e1.time)
    · exact le_rfl
    · exact EventKey.le_of_time_lt (by norm_num : v0.time < v1.time)
  obtain ⟨hq₂, _⟩ := pqPop_of_leastResult h1_inv.1.ordered hleast1
  set q₂ := s1.queue.erase v0
  let e4 : EventKey := ⟨8, 4, .edge⟩
  let e5 : EventKey := ⟨9, 5, .edge⟩
  let v4 : EventKey := ⟨10, 5, .vertex⟩
  let s2 : GITState (Fin 6) :=
    gitVertexStepState .reduced s1 q₂ (0 : Fin 6) 0 true 2 [e4, e5] [v4]
  have htr2 : GITTrace .reduced s2 :=
    GITTrace.handleVertex htr1 v0 q₂ hq₂ rfl (0 : Fin 6) 0 true 2 [e4, e5] [v4] rfl (by decide)
  have hgen : s2.intervalsGenerated = 6 := by
    simp [s2, s1, s0]
  have htime : s2.timeCost ≤ gitTimeUpperBound 6 := by
    have ht := htr2.timeCost_le; rw [hgen] at ht; exact ht
  have hspace : s2.peakSpace ≤ gitSpaceUpperBound 6 := by
    have hs := htr2.peakSpace_le; rw [hgen] at hs; exact hs
  refine ⟨s2, htr2, hgen, ?_, htime, hspace⟩
  simp [s2, s1, s0, AVLTree.insert, AVLTree.mkNode, AVLTree.numNodes]

/-- Unbounded family of valid GIT executions (`N = n + 1 → ∞`) witnessing Theorem 7.1's
uniform `Asymptotics.IsBigO` bounds for both `GITMode.complete` and `GITMode.reduced`. -/
theorem witnessGITFamily (mode : GITMode) :
    ∃ s : ℕ → GITState (Fin 6),
      (∀ n, GITTrace mode (s n)) ∧
      (∀ n, (s n).intervalsGenerated = n + 1) ∧
      ((fun n => ((s n).timeCost : ℝ)) =O[Filter.atTop]
        (fun n => ((s n).intervalsGenerated : ℝ) * Real.log ((s n).intervalsGenerated : ℝ))) ∧
      ((fun n => ((s n).peakSpace : ℝ)) =O[Filter.atTop]
        (fun n => ((s n).intervalsGenerated : ℝ))) := by
  let s : ℕ → GITState (Fin 6) := fun n =>
    gitInitState (n + 1)
      (List.ofFn fun i : Fin (n + 1) => ⟨(i.val : ℝ), i.val, .edge⟩)
      (List.ofFn fun i : Fin (n + 1) => ⟨(i.val : ℝ), i.val, .vertex⟩)
  have htr : ∀ n, GITTrace mode (s n) := fun n =>
    GITTrace.init (n + 1) _ _ (List.length_ofFn ..) (List.length_ofFn ..)
  have hgen : ∀ n, (s n).intervalsGenerated = n + 1 := fun _ => gitInitState_intervalsGenerated ..
  have htend : Filter.Tendsto (fun n => (s n).intervalsGenerated) Filter.atTop Filter.atTop := by
    simp only [hgen]
    exact Filter.tendsto_add_atTop_nat 1
  exact ⟨s, htr, hgen, git_family_time_isBigO s htr htend, git_family_space_isBigO s htr⟩

end Papers.arxiv_2306_02559

end
