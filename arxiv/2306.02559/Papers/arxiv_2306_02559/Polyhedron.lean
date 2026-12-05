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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import TauCeti.Combinatorics.PolygonalComplex.SurfaceModel
public import TauCeti.Combinatorics.PolygonalComplex.Triangulate
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith

/-!
# Simplicial Orientable Polyhedra in `ℝ³` and Vertex Angle Classification

This module formalizes the geometric setting of Section 2 (Preliminaries) of Kazuma Tateiri,
*Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
(`arXiv:2306.02559`).

We model a simplicial orientable polyhedral surface `P` in `ℝ³` on top of
`TauCeti.SurfaceModel` with `TauCeti.PolygonalComplex.IsTriangulated`, consistent half-edge
face orientation (`sideCount e = 1` for every directed edge `e`), and a 3D Euclidean vertex
embedding `pos : V → EuclideanSpace ℝ (Fin 3)` whose faces are non-degenerate triangles.

## Main definitions

* `SimplicialPolyhedron`: a closed, triangulated, consistently oriented polyhedral surface in `ℝ³`.
* `SimplicialPolyhedron.leftCorner`, `leftFace`, `nextEdge`, `prevEdge`, `oppositeVertex`:
  half-edge navigation operations (Remark 4.4).
* `SimplicialPolyhedron.edgeLength`, `cornerAngle`, `totalAngle`, `angleDefect`:
  Euclidean edge lengths, face corner angles, total vertex angles `τ(v)`, and discrete
  Gaussian curvature `2π - τ(v)` (Definition 2.1, Remark 2.2).
* `SimplicialPolyhedron.IsSpherical`, `IsEuclidean`, `IsHyperbolic`:
  vertex classification into spherical (`τ < 2π`), Euclidean (`τ = 2π`), and hyperbolic
  (`τ > 2π`) vertices (Definition 2.1).

## Main results

* `SimplicialPolyhedron.boundaryDarts_eq_empty`: every `SimplicialPolyhedron` is closed.
* `SimplicialPolyhedron.isOrientable`: consistent left-face attachment implies orientability.
* `SimplicialPolyhedron.edgeLength_pos`: every edge has strictly positive Euclidean length.
* `SimplicialPolyhedron.cornerAngle_pos` and `cornerAngle_lt_pi`: every face corner angle
  lies strictly in `(0, π)`.
* `SimplicialPolyhedron.face_angle_sum_eq_pi`: the three corner angles of each triangular
  face sum to `π`.
* `SimplicialPolyhedron.vertex_classification_trichotomy`: every vertex is exclusively
  spherical, Euclidean, or hyperbolic.
-/

public section

namespace Papers.arxiv_2306_02559

open TauCeti EuclideanGeometry

/-- A closed simplicial (triangulated) orientable polyhedral surface embedded in `ℝ³`,
equipped with a half-edge orientation in which every directed edge (dart) has a unique
triangular face on its left. Matches Section 2 and Remark 4.4 of `arXiv:2306.02559`. -/
structure SimplicialPolyhedron where
  /-- The underlying combinatorial surface model (connected, finite surface vertex links). -/
  surface : SurfaceModel.{0, 0, 0}
  /-- The surface is triangulated (every face has 3 sides, no loops or parallel edges,
  and distinct faces have distinct vertex sets). -/
  isTriangulated : surface.toPolygonalComplex.IsTriangulated
  /-- Half-edge orientation: every directed edge `e` appears as the outgoing side of exactly
  one face corner (the unique triangular face lying to the left of `e`). -/
  orientedLeft : ∀ e : surface.graph.E, surface.toPolygonalComplex.sideCount e = 1
  /-- The 3D Euclidean coordinates of each vertex in `ℝ³`. -/
  pos : surface.graph.V → EuclideanSpace ℝ (Fin 3)
  /-- Every triangular face is geometrically non-degenerate in `ℝ³` (the three vertices at
  every corner are not collinear). -/
  nondegenerate : ∀ c : surface.toPolygonalComplex.Corner,
    ¬ Collinear ℝ
      ({pos (surface.graph.src (surface.toPolygonalComplex.incoming c)),
        pos (surface.toPolygonalComplex.cornerVertex c),
        pos (surface.graph.tgt (surface.toPolygonalComplex.outgoing c))}
        : Set (EuclideanSpace ℝ (Fin 3)))

namespace SimplicialPolyhedron

variable (P : SimplicialPolyhedron)

/-- The type of vertices of `P`. -/
abbrev Vertex : Type := P.surface.graph.V

/-- The type of directed edges (half-edges / darts) of `P`. -/
abbrev Edge : Type := P.surface.graph.E

/-- The type of triangular faces of `P`. -/
abbrev Face : Type := P.surface.Face

/-- The type of face corners of `P`. -/
abbrev Corner : Type := P.surface.toPolygonalComplex.Corner

/-- The source (starting) vertex of a directed edge `e`. -/
abbrev src (e : P.Edge) : P.Vertex := P.surface.graph.src e

/-- The target (ending) vertex of a directed edge `e`. -/
abbrev tgt (e : P.Edge) : P.Vertex := P.surface.graph.tgt e

/-- The opposite (twin) directed edge of `e`. -/
abbrev rev (e : P.Edge) : P.Edge := P.surface.graph.rev e

/-- The underlying polygonal complex has finitely many corners on each directed edge,
in fact exactly one. -/
theorem existsUnique_corner_outgoing (e : P.Edge) :
    ∃! c : P.Corner, P.surface.toPolygonalComplex.outgoing c = e := by
  have h1 : P.surface.toPolygonalComplex.sideCount e = 1 := P.orientedLeft e
  rw [PolygonalComplex.sideCount_def] at h1
  have hcard : Nat.card {c : P.Corner // P.surface.toPolygonalComplex.outgoing c = e} = 1 := h1
  have hne : Nonempty {c : P.Corner // P.surface.toPolygonalComplex.outgoing c = e} :=
    (Nat.card_pos_iff.mp (by omega)).1
  have hfin : Finite {c : P.Corner // P.surface.toPolygonalComplex.outgoing c = e} :=
    (Nat.card_pos_iff.mp (by omega)).2
  have hsub : Subsingleton {c : P.Corner // P.surface.toPolygonalComplex.outgoing c = e} :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  obtain ⟨⟨c, hc⟩⟩ := hne
  refine ⟨c, hc, fun c' hc' => ?_⟩
  exact congrArg Subtype.val (hsub.elim ⟨c', hc'⟩ ⟨c, hc⟩)

/-- The unique face corner whose outgoing side is the directed edge `e`. -/
noncomputable def leftCorner (e : P.Edge) : P.Corner :=
  (P.existsUnique_corner_outgoing e).choose

/-- The outgoing side of `leftCorner e` is `e`. -/
@[simp] theorem outgoing_leftCorner (e : P.Edge) :
    P.surface.toPolygonalComplex.outgoing (P.leftCorner e) = e :=
  (P.existsUnique_corner_outgoing e).choose_spec.1

/-- Any corner whose outgoing side is `e` equals `leftCorner e`. -/
theorem leftCorner_unique {c : P.Corner} {e : P.Edge}
    (h : P.surface.toPolygonalComplex.outgoing c = e) : c = P.leftCorner e :=
  (P.existsUnique_corner_outgoing e).choose_spec.2 c h

/-- `leftCorner` is a left inverse to `outgoing`. -/
@[simp] theorem leftCorner_outgoing (c : P.Corner) :
    P.leftCorner (P.surface.toPolygonalComplex.outgoing c) = c :=
  (P.leftCorner_unique rfl).symm

/-- The bijection between directed edges and face corners. -/
noncomputable def edgeCornerEquiv : P.Edge ≃ P.Corner where
  toFun := P.leftCorner
  invFun := P.surface.toPolygonalComplex.outgoing
  left_inv := P.outgoing_leftCorner
  right_inv := P.leftCorner_outgoing

instance instFiniteVertex : Finite P.Vertex := P.surface.instFiniteV

instance instFiniteEdge : Finite P.Edge := P.surface.instFiniteE

instance instFiniteCorner : Finite P.Corner :=
  Finite.of_equiv P.Edge P.edgeCornerEquiv

instance instFiniteFace : Finite P.Face := by
  have hinj : Function.Injective (fun f : P.Face =>
      (⟨f, ⟨0, P.surface.sides_pos f⟩⟩ : P.Corner)) := by
    intro f₁ f₂ h
    exact congrArg Sigma.fst h
  exact Finite.of_injective _ hinj

/-- Every `SimplicialPolyhedron` is closed (has no boundary darts). -/
theorem boundaryDarts_eq_empty : P.surface.boundaryDarts = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [SurfaceModel.mem_boundaryDarts_iff, P.orientedLeft (P.rev e), P.orientedLeft e]
  omega

/-- Every `SimplicialPolyhedron` is orientable as a `PolygonalComplex`. -/
theorem isOrientable : P.surface.toPolygonalComplex.IsOrientable := by
  rw [PolygonalComplex.isOrientable_iff_forall_outgoing]
  refine ⟨fun _ => true, fun c c' hne => ⟨fun hout => ?_, fun _ => rfl⟩⟩
  have heq : c' = c := by
    rw [← P.leftCorner_outgoing c', ← P.leftCorner_outgoing c, hout]
  exact absurd heq.symm hne

/-- The unique triangular face lying to the left of the directed edge `e`. -/
noncomputable def leftFace (e : P.Edge) : P.Face := (P.leftCorner e).1

/-- The next directed edge around `leftFace e` in cyclic (counterclockwise) order. -/
noncomputable def nextEdge (e : P.Edge) : P.Edge :=
  P.surface.toPolygonalComplex.outgoing (P.surface.toPolygonalComplex.nextCorner (P.leftCorner e))

/-- The previous directed edge around `leftFace e` in cyclic order. -/
noncomputable def prevEdge (e : P.Edge) : P.Edge :=
  P.surface.toPolygonalComplex.incoming (P.leftCorner e)

/-- The vertex of `leftFace e` opposite to the directed edge `e`. -/
noncomputable def oppositeVertex (e : P.Edge) : P.Vertex := P.tgt (P.nextEdge e)

/-- `nextEdge e` starts where `e` ends. -/
@[simp] theorem src_nextEdge (e : P.Edge) : P.src (P.nextEdge e) = P.tgt e := by
  dsimp only [src, tgt]
  unfold nextEdge
  rw [PolygonalComplex.src_outgoing, ← PolygonalComplex.tgt_outgoing, P.outgoing_leftCorner]

/-- `prevEdge e` ends where `e` starts. -/
@[simp] theorem tgt_prevEdge (e : P.Edge) : P.tgt (P.prevEdge e) = P.src e := by
  dsimp only [src, tgt]
  unfold prevEdge
  rw [PolygonalComplex.tgt_incoming, ← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]

/-- `leftCorner (nextEdge e)` is the next corner of `leftCorner e`. -/
@[simp] theorem leftCorner_nextEdge (e : P.Edge) :
    P.leftCorner (P.nextEdge e) = P.surface.toPolygonalComplex.nextCorner (P.leftCorner e) :=
  (P.leftCorner_unique rfl).symm

/-- `leftCorner (prevEdge e)` is the previous corner of `leftCorner e`. -/
@[simp] theorem leftCorner_prevEdge (e : P.Edge) :
    P.leftCorner (P.prevEdge e) = P.surface.toPolygonalComplex.prevCorner (P.leftCorner e) := by
  have h : P.surface.toPolygonalComplex.outgoing
      (P.surface.toPolygonalComplex.prevCorner (P.leftCorner e)) = P.prevEdge e :=
    (PolygonalComplex.incoming_eq_outgoing_prevCorner _ _).symm
  exact (P.leftCorner_unique h).symm

/-- `nextEdge` preserves `leftFace`. -/
@[simp] theorem leftFace_nextEdge (e : P.Edge) : P.leftFace (P.nextEdge e) = P.leftFace e := by
  unfold leftFace
  rw [P.leftCorner_nextEdge, PolygonalComplex.nextCorner_fst]

/-- `prevEdge` preserves `leftFace`. -/
@[simp] theorem leftFace_prevEdge (e : P.Edge) : P.leftFace (P.prevEdge e) = P.leftFace e := by
  unfold leftFace
  rw [P.leftCorner_prevEdge, PolygonalComplex.prevCorner_fst]

/-- Since every face is a triangle, applying `nextEdge` three times returns `e`. -/
@[simp] theorem nextEdge_nextEdge_nextEdge (e : P.Edge) :
    P.nextEdge (P.nextEdge (P.nextEdge e)) = e := by
  have hcorner :
      P.surface.toPolygonalComplex.nextCorner
        (P.surface.toPolygonalComplex.nextCorner
          (P.surface.toPolygonalComplex.nextCorner (P.leftCorner e))) = P.leftCorner e := by
    cases hc : P.leftCorner e with
    | mk f i =>
      have h3' : P.surface.sides f = 3 := P.isTriangulated.sides_eq_three f
      have hi : i.val < P.surface.sides f := i.isLt
      rw [PolygonalComplex.nextCorner_def, PolygonalComplex.nextCorner_def,
        PolygonalComplex.nextCorner_def]
      dsimp only
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only
      rw [Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite]
      split_ifs <;> omega
  have hstep : P.nextEdge (P.nextEdge (P.nextEdge e)) =
      P.surface.toPolygonalComplex.outgoing
        (P.surface.toPolygonalComplex.nextCorner
          (P.surface.toPolygonalComplex.nextCorner
            (P.surface.toPolygonalComplex.nextCorner (P.leftCorner e)))) := by
    rw [nextEdge, P.leftCorner_nextEdge, P.leftCorner_nextEdge]
  rw [hstep, hcorner, P.outgoing_leftCorner]

/-- Applying `nextEdge` twice equals `prevEdge` on a triangular face. -/
theorem nextEdge_nextEdge_eq_prevEdge (e : P.Edge) :
    P.nextEdge (P.nextEdge e) = P.prevEdge e := by
  have h := P.nextEdge_nextEdge_nextEdge e
  have hcorner : P.leftCorner (P.nextEdge (P.nextEdge e)) =
      P.surface.toPolygonalComplex.prevCorner (P.leftCorner e) := by
    have h1 := congrArg P.leftCorner h
    rw [P.leftCorner_nextEdge] at h1
    have h2 := congrArg P.surface.toPolygonalComplex.prevCorner h1
    simpa [PolygonalComplex.prevCorner_nextCorner] using h2
  rw [← P.leftCorner_prevEdge] at hcorner
  exact P.edgeCornerEquiv.injective hcorner

/-- The source of `prevEdge e` is `oppositeVertex e`. -/
@[simp] theorem src_prevEdge (e : P.Edge) : P.src (P.prevEdge e) = P.oppositeVertex e := by
  rw [← P.nextEdge_nextEdge_eq_prevEdge, P.src_nextEdge]
  rfl

/-- The Euclidean length of a directed edge `e` in `ℝ³`. -/
noncomputable def edgeLength (e : P.Edge) : ℝ :=
  dist (P.pos (P.src e)) (P.pos (P.tgt e))

/-- Edge length in terms of 3D vertex coordinates. -/
theorem edgeLength_eq_dist (e : P.Edge) :
    P.edgeLength e = dist (P.pos (P.src e)) (P.pos (P.tgt e)) := by rfl

/-- Length of `prevEdge e` equals the 3D distance from `oppositeVertex e` to `src e`. -/
theorem edgeLength_prevEdge_eq_dist (e : P.Edge) :
    P.edgeLength (P.prevEdge e) = dist (P.pos (P.oppositeVertex e)) (P.pos (P.src e)) := by
  rw [edgeLength_eq_dist, P.src_prevEdge, P.tgt_prevEdge]

/-- Length of `nextEdge e` equals the 3D distance from `tgt e` to `oppositeVertex e`. -/
theorem edgeLength_nextEdge_eq_dist (e : P.Edge) :
    P.edgeLength (P.nextEdge e) = dist (P.pos (P.tgt e)) (P.pos (P.oppositeVertex e)) := by
  rw [edgeLength_eq_dist, P.src_nextEdge]; rfl

/-- Reversing an edge preserves its Euclidean length. -/
@[simp] theorem edgeLength_rev (e : P.Edge) : P.edgeLength (P.rev e) = P.edgeLength e := by
  unfold edgeLength
  dsimp only [src, tgt, rev]
  rw [SerreGraph.src_rev, SerreGraph.tgt_rev, dist_comm]

/-- The two endpoints of any directed edge have distinct positions in `ℝ³`. -/
theorem pos_src_ne_pos_tgt (e : P.Edge) : P.pos (P.src e) ≠ P.pos (P.tgt e) := by
  intro heq
  have hnd := P.nondegenerate (P.leftCorner e)
  apply hnd
  rw [P.outgoing_leftCorner]
  have hcv : P.surface.toPolygonalComplex.cornerVertex (P.leftCorner e) = P.src e := by
    rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
  rw [hcv, heq]
  have hset :
      ({P.pos (P.surface.graph.src (P.surface.toPolygonalComplex.incoming (P.leftCorner e))),
        P.pos (P.tgt e), P.pos (P.tgt e)} : Set (EuclideanSpace ℝ (Fin 3))) =
      {P.pos (P.surface.graph.src (P.surface.toPolygonalComplex.incoming (P.leftCorner e))),
        P.pos (P.tgt e)} := by
    ext x; simp
  rw [hset]
  exact collinear_pair ℝ _ _

/-- Every directed edge has strictly positive Euclidean length. -/
theorem edgeLength_pos (e : P.Edge) : 0 < P.edgeLength e :=
  dist_pos.mpr (P.pos_src_ne_pos_tgt e)

/-- Every directed edge has nonnegative Euclidean length. -/
theorem edgeLength_nonneg (e : P.Edge) : 0 ≤ P.edgeLength e :=
  (P.edgeLength_pos e).le

/-- The interior Euclidean angle of the triangular face at corner `c` (measured along the face
in `ℝ³`). -/
noncomputable def cornerAngle (c : P.Corner) : ℝ :=
  ∠ (P.pos (P.surface.graph.src (P.surface.toPolygonalComplex.incoming c)))
    (P.pos (P.surface.toPolygonalComplex.cornerVertex c))
    (P.pos (P.surface.graph.tgt (P.surface.toPolygonalComplex.outgoing c)))

/-- Explicit formula for `cornerAngle c` as the 3D angle at `cornerVertex c`. -/
theorem cornerAngle_eq (c : P.Corner) :
    P.cornerAngle c =
      ∠ (P.pos (P.surface.graph.src (P.surface.toPolygonalComplex.incoming c)))
        (P.pos (P.surface.toPolygonalComplex.cornerVertex c))
        (P.pos (P.surface.graph.tgt (P.surface.toPolygonalComplex.outgoing c))) := by
  rfl

/-- Helper: in any real inner product space, three non-collinear points form a strictly positive
angle less than `π`. -/
private theorem angle_pos_and_lt_pi_of_not_collinear {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 3)))) :
    0 < ∠ a b c ∧ ∠ a b c < Real.pi := by
  have hab : a ≠ b := by
    intro heq; apply h; subst heq
    have : ({a, a, c} : Set _) = {a, c} := by ext x; simp
    rw [this]; exact collinear_pair ℝ a c
  have hcb : c ≠ b := by
    intro heq; apply h; subst heq
    have : ({a, c, c} : Set _) = {a, c} := by ext x; simp
    rw [this]; exact collinear_pair ℝ a c
  have h0 : ∠ a b c ≠ 0 := by
    intro h0
    apply h
    obtain ⟨r, _, hr⟩ := (InnerProductGeometry.angle_eq_zero_iff.mp h0).2
    have hcol : Collinear ℝ ({b, a, c} : Set _) :=
      (collinear_iff_of_mem (Set.mem_insert b _)).mpr ⟨a -ᵥ b, fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨r, by rw [← hr, vsub_vadd]⟩⟩
    convert hcol using 1; ext x; simp [or_left_comm]
  have hpi : ∠ a b c ≠ Real.pi := by
    intro hpi
    apply h
    obtain ⟨r, _, hr⟩ := (InnerProductGeometry.angle_eq_pi_iff.mp hpi).2
    have hcol : Collinear ℝ ({b, a, c} : Set _) :=
      (collinear_iff_of_mem (Set.mem_insert b _)).mpr ⟨a -ᵥ b, fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨r, by rw [← hr, vsub_vadd]⟩⟩
    convert hcol using 1; ext x; simp [or_left_comm]
  exact ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (Ne.symm h0),
    lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hpi⟩

/-- The corner angle at `leftCorner e` equals the 3D angle at `src e` between
`oppositeVertex e` and `tgt e`. -/
theorem cornerAngle_leftCorner_eq (e : P.Edge) :
    P.cornerAngle (P.leftCorner e) =
      ∠ (P.pos (P.oppositeVertex e)) (P.pos (P.src e)) (P.pos (P.tgt e)) := by
  unfold cornerAngle
  have hsrc : P.surface.graph.src (P.surface.toPolygonalComplex.incoming (P.leftCorner e)) =
      P.oppositeVertex e := P.src_prevEdge e
  have hcv : P.surface.toPolygonalComplex.cornerVertex (P.leftCorner e) = P.src e := by
    rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
  have htgt : P.surface.graph.tgt (P.surface.toPolygonalComplex.outgoing (P.leftCorner e)) =
      P.tgt e := by
    rw [P.outgoing_leftCorner]
  rw [hsrc, hcv, htgt]

/-- Every face corner angle is strictly positive. -/
theorem cornerAngle_pos (c : P.Corner) : 0 < P.cornerAngle c :=
  (angle_pos_and_lt_pi_of_not_collinear (P.nondegenerate c)).1

/-- Every face corner angle is strictly less than `π`. -/
theorem cornerAngle_lt_pi (c : P.Corner) : P.cornerAngle c < Real.pi :=
  (angle_pos_and_lt_pi_of_not_collinear (P.nondegenerate c)).2

/-- The three corner angles of the triangular face `leftFace e` sum to `π`. -/
theorem face_angle_sum_eq_pi (e : P.Edge) :
    P.cornerAngle (P.leftCorner e) +
      P.cornerAngle (P.leftCorner (P.nextEdge e)) +
      P.cornerAngle (P.leftCorner (P.prevEdge e)) = Real.pi := by
  let a := P.pos (P.src e)
  let b := P.pos (P.tgt e)
  let c := P.pos (P.oppositeVertex e)
  have h1 : P.cornerAngle (P.leftCorner e) = ∠ c a b := by
    unfold cornerAngle
    have hsrc : P.surface.graph.src (P.surface.toPolygonalComplex.incoming (P.leftCorner e)) =
        P.oppositeVertex e := P.src_prevEdge e
    have hcv : P.surface.toPolygonalComplex.cornerVertex (P.leftCorner e) = P.src e := by
      rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
    have htgt : P.surface.graph.tgt (P.surface.toPolygonalComplex.outgoing (P.leftCorner e)) =
        P.tgt e := by
      rw [P.outgoing_leftCorner]
    rw [hsrc, hcv, htgt]
  have h2 : P.cornerAngle (P.leftCorner (P.nextEdge e)) = ∠ a b c := by
    unfold cornerAngle
    have hinc : P.surface.toPolygonalComplex.incoming (P.leftCorner (P.nextEdge e)) = e := by
      rw [P.leftCorner_nextEdge, PolygonalComplex.incoming_nextCorner, P.outgoing_leftCorner]
    have hcv : P.surface.toPolygonalComplex.cornerVertex (P.leftCorner (P.nextEdge e)) =
        P.tgt e := by
      rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
      exact P.src_nextEdge e
    have htgt : P.surface.graph.tgt
        (P.surface.toPolygonalComplex.outgoing (P.leftCorner (P.nextEdge e))) =
        P.oppositeVertex e := by
      rw [P.outgoing_leftCorner]; rfl
    rw [hinc, hcv, htgt]
  have h3 : P.cornerAngle (P.leftCorner (P.prevEdge e)) = ∠ b c a := by
    unfold cornerAngle
    have hinc : P.surface.toPolygonalComplex.incoming (P.leftCorner (P.prevEdge e)) =
        P.nextEdge e := by
      rw [← P.nextEdge_nextEdge_eq_prevEdge, P.leftCorner_nextEdge,
        PolygonalComplex.incoming_nextCorner, P.outgoing_leftCorner]
    have hsrc : P.surface.graph.src (P.nextEdge e) = P.tgt e := P.src_nextEdge e
    have hcv : P.surface.toPolygonalComplex.cornerVertex (P.leftCorner (P.prevEdge e)) =
        P.oppositeVertex e := by
      rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
      exact P.src_prevEdge e
    have htgt : P.surface.graph.tgt
        (P.surface.toPolygonalComplex.outgoing (P.leftCorner (P.prevEdge e))) = P.src e := by
      rw [P.outgoing_leftCorner]
      exact P.tgt_prevEdge e
    rw [hinc, hsrc, hcv, htgt]
  rw [h1, h2, h3]
  have hne : b ≠ a := (P.pos_src_ne_pos_tgt e).symm
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hne
  linarith [EuclideanGeometry.angle_comm c a b, EuclideanGeometry.angle_comm a b c,
    EuclideanGeometry.angle_comm b c a]

/-- The total angle `τ(v)` around a vertex `v` of `P`, defined as the sum of face corner
angles incident to `v` (Definition 2.1 of `arXiv:2306.02559`). -/
noncomputable def totalAngle (v : P.Vertex) : ℝ :=
  ∑ᶠ c : {c : P.Corner // P.surface.toPolygonalComplex.cornerVertex c = v}, P.cornerAngle c.1

/-- Explicit `finsum` formula for `totalAngle v`. -/
theorem totalAngle_eq_finsum (v : P.Vertex) :
    P.totalAngle v =
      ∑ᶠ c : {c : P.Corner // P.surface.toPolygonalComplex.cornerVertex c = v},
        P.cornerAngle c.1 := by
  rfl

/-- Every vertex of a `SimplicialPolyhedron` has at least one incident corner. -/
theorem exists_corner_at_vertex (v : P.Vertex) :
    ∃ c : P.Corner, P.surface.toPolygonalComplex.cornerVertex c = v := by
  have hconn := (PolygonalComplex.hasSurfaceLink_iff _ v).mp (P.surface.hasSurfaceLink v)
  obtain ⟨⟨⟨e, he⟩⟩, _⟩ := (SerreGraph.connected_iff _).mp hconn.2.1
  refine ⟨P.leftCorner e, ?_⟩
  rw [← PolygonalComplex.src_outgoing, P.outgoing_leftCorner]
  exact he

/-- The total angle around every vertex is strictly positive. -/
theorem totalAngle_pos (v : P.Vertex) : 0 < P.totalAngle v := by
  classical
  have : Fintype {c : P.Corner // P.surface.toPolygonalComplex.cornerVertex c = v} :=
    Fintype.ofFinite _
  unfold totalAngle
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨c₀, hc₀⟩ := P.exists_corner_at_vertex v
  exact Finset.sum_pos (fun c _ => P.cornerAngle_pos c.1)
    ⟨⟨c₀, hc₀⟩, Finset.mem_univ _⟩

/-- The angle defect `2π - τ(v)` at vertex `v`, interpreted as the discrete Gaussian curvature
at `v` (Remark 2.2 of `arXiv:2306.02559`). -/
noncomputable def angleDefect (v : P.Vertex) : ℝ := 2 * Real.pi - P.totalAngle v

/-- A vertex `v` is *spherical* if its total angle satisfies `τ(v) < 2π` (Definition 2.1). -/
def IsSpherical (v : P.Vertex) : Prop := P.totalAngle v < 2 * Real.pi

/-- A vertex `v` is *Euclidean* if its total angle satisfies `τ(v) = 2π` (Definition 2.1). -/
def IsEuclidean (v : P.Vertex) : Prop := P.totalAngle v = 2 * Real.pi

/-- A vertex `v` is *hyperbolic* if its total angle satisfies `τ(v) > 2π` (Definition 2.1). -/
def IsHyperbolic (v : P.Vertex) : Prop := 2 * Real.pi < P.totalAngle v

/-- Spherical characterization in terms of total angle. -/
theorem isSpherical_iff (v : P.Vertex) : P.IsSpherical v ↔ P.totalAngle v < 2 * Real.pi := Iff.rfl

/-- Euclidean characterization in terms of total angle. -/
theorem isEuclidean_iff (v : P.Vertex) : P.IsEuclidean v ↔ P.totalAngle v = 2 * Real.pi := Iff.rfl

/-- Hyperbolic characterization in terms of total angle. -/
theorem isHyperbolic_iff (v : P.Vertex) : P.IsHyperbolic v ↔ 2 * Real.pi < P.totalAngle v := Iff.rfl

/-- A vertex is spherical iff its discrete Gaussian curvature (angle defect) is positive. -/
theorem isSpherical_iff_angleDefect_pos (v : P.Vertex) :
    P.IsSpherical v ↔ 0 < P.angleDefect v := by
  unfold IsSpherical angleDefect; constructor <;> intro h <;> linarith

/-- A vertex is Euclidean iff its angle defect is zero. -/
theorem isEuclidean_iff_angleDefect_eq_zero (v : P.Vertex) :
    P.IsEuclidean v ↔ P.angleDefect v = 0 := by
  unfold IsEuclidean angleDefect; constructor <;> intro h <;> linarith

/-- A vertex is hyperbolic iff its angle defect is strictly negative. -/
theorem isHyperbolic_iff_angleDefect_neg (v : P.Vertex) :
    P.IsHyperbolic v ↔ P.angleDefect v < 0 := by
  unfold IsHyperbolic angleDefect; constructor <;> intro h <;> linarith

/-- Every vertex of a simplicial polyhedron is spherical, Euclidean, or hyperbolic,
and these three cases are mutually exclusive (Definition 2.1). -/
theorem vertex_classification_trichotomy (v : P.Vertex) :
    (P.IsSpherical v ∧ ¬ P.IsEuclidean v ∧ ¬ P.IsHyperbolic v) ∨
    (¬ P.IsSpherical v ∧ P.IsEuclidean v ∧ ¬ P.IsHyperbolic v) ∨
    (¬ P.IsSpherical v ∧ ¬ P.IsEuclidean v ∧ P.IsHyperbolic v) := by
  unfold IsSpherical IsEuclidean IsHyperbolic
  rcases lt_trichotomy (P.totalAngle v) (2 * Real.pi) with h | h | h
  · left; exact ⟨h, ne_of_lt h, not_lt_of_gt h⟩
  · right; left; exact ⟨not_lt_of_ge h.ge, h, not_lt_of_ge h.le⟩
  · right; right; exact ⟨not_lt_of_gt h, ne_of_gt h, h⟩

end SimplicialPolyhedron

end Papers.arxiv_2306_02559
