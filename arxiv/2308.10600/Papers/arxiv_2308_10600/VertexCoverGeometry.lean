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

public import Papers.arxiv_2308_10600.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing
import Papers.arxiv_2308_10600.NeighborhoodDiversity

/-!
# Vertex-Cover Type Bounds for RAC Drawings (Lemmas 4 and 5, and Triangle Primitives)

Formalizes the vertex-cover type definitions, Lemma 4, Lemma 5, and the algebraic
triangle-nesting primitives used in Section 5 (`main.tex:583-695`) of arXiv:2308.10600:

* **Vertex-cover types** (`vcType`, `vcTypeClass`): equivalence classes of vertices in `V \ C`
  sharing the same neighborhood `S ⊆ C`.
* **Lemma 4 (`lemma:bigger_types`, `main.tex:606`, `card_vcTypeClass_le_of_three_le`)**: in any
  `b`-bend `β`-restricted RAC drawable graph, every type with `i ≥ 3` neighbors in `C` has size
  at most `max 2 (7 - i) + b`.
* **Lemma 5 (`lemma:crossing_edges`, `main.tex:626`, `card_type2_self_crossing_le_four`)**: among
  bend-free members of a degree-`2` type `T`, at most `4` participate in crossings with other
  bend-free members of `T`.
* **Algebraic triangle primitives** (`InUpperTri`, `triAlpha`, `triBeta`, `tri_exit_boundary`,
  `card_seg_crossed_type2_le_two`): foundation for the repaired Lemma 6 proved in
  `VertexCoverLayers`.

## Main definitions

* `vcType`, `vcTypeClass`: neighborhood type in `C` and vertex class of a type `S ⊆ C`.
* `MemberBendFree`, `MemberCrossesEdge`, `MemberCrossesMember`, `MemberInvolvedInCrossing`:
  crossing and bend predicates on members of a vertex-cover type.
* `InUpperTri`, `triAlpha`, `triBeta`: open triangle interior and cotangent nesting parameters.

## Main results

* `card_vcTypeClass_le_of_three_le`: Lemma 4 (`lemma:bigger_types`).
* `card_type2_self_crossing_le_four`: Lemma 5 (`lemma:crossing_edges`).
* `tri_exit_boundary`, `card_seg_crossed_type2_le_two`: algebraic exit and per-segment crossing
  bounds.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

/-! ### 1. Vertex-Cover Types and Lemma 4 (`lemma:bigger_types`) -/

/-- The neighborhood type `N_G(v) ∩ C` of a vertex `v` relative to a vertex cover `C`
(`main.tex:588-590`). -/
def vcType {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (v : V) :
    Finset V :=
  C.filter (G.Adj v)

/-- Membership characterization for `vcType`. -/
theorem mem_vcType_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V)
    (v c : V) : c ∈ vcType G C v ↔ c ∈ C ∧ G.Adj v c := by
  simp [vcType]

/-- `vcType G C v ⊆ C`. -/
theorem vcType_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (v : V) :
    vcType G C v ⊆ C :=
  Finset.filter_subset _ _

/-- The vertex-cover type class `T_S = {v ∈ V \ C | N_G(v) ∩ C = S}` (`main.tex:589`). -/
def vcTypeClass {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C S : Finset V) : Finset V :=
  (Finset.univ \ C).filter fun v => vcType G C v = S

/-- Membership characterization for `vcTypeClass`. -/
theorem mem_vcTypeClass_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C S : Finset V) (v : V) :
    v ∈ vcTypeClass G C S ↔ v ∉ C ∧ vcType G C v = S := by
  simp [vcTypeClass]

/-- Every vertex in `vcTypeClass G C S` is outside `C`, so `vcTypeClass G C S` is disjoint from
any `S' ⊆ C`. -/
theorem disjoint_vcTypeClass {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C S : Finset V} (hS : S ⊆ C) : Disjoint S (vcTypeClass G C S) := by
  rw [Finset.disjoint_left]
  intro v hvS hvT
  exact ((mem_vcTypeClass_iff G C S v).mp hvT).1 (hS hvS)

/-- For a vertex cover `C`, every neighbor of a vertex `w ∈ vcTypeClass G C S` belongs to `S`. -/
theorem adj_iff_mem_of_mem_vcTypeClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C S : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {w : V} (hw : w ∈ vcTypeClass G C S) (x : V) :
    G.Adj w x ↔ x ∈ S := by
  obtain ⟨hwC, htype⟩ := (mem_vcTypeClass_iff G C S w).mp hw
  constructor
  · intro hadj
    have hxC : x ∈ C := (hC hadj).resolve_left hwC
    rw [← htype, mem_vcType_iff]
    exact ⟨hxC, hadj⟩
  · intro hxS
    rw [← htype, mem_vcType_iff] at hxS
    exact hxS.2

/-- **Lemma 4 (`lemma:bigger_types`, `main.tex:606`)**: If `(G, b, β)` admits a `b`-bend
`β`-restricted RAC drawing and `C` is a vertex set, then every type `T = vcTypeClass G C S`
with `S ⊆ C` and `i = S.card ≥ 3` has at most `max 2 (7 - S.card) + b` members. -/
theorem card_vcTypeClass_le_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C S : Finset V} (hS : S ⊆ C) (h3 : 3 ≤ S.card)
    {b : ℕ} {β : Sym2 V → Fin 4} (hdraw : HasBRACDrawing G b β) :
    (vcTypeClass G C S).card ≤ max 2 (7 - S.card) + b := by
  obtain ⟨D, hD⟩ := (hasBRACDrawing_iff G b β).mp hdraw
  have hadj : ∀ a ∈ S, ∀ w ∈ vcTypeClass G C S, G.Adj a w := by
    intro a ha w hw
    have htype := ((mem_vcTypeClass_iff G C S w).mp hw).2
    rw [← htype, mem_vcType_iff] at ha
    exact ha.2.symm
  have hbip := card_bipartite_le_of_complete_bipartite hD.rac (disjoint_vcTypeClass G hS) hadj h3
  have hbent : (bentEdgesBetween D S (vcTypeClass G C S)).card ≤ b :=
    ((Finset.card_le_card fun e he => ((mem_bentEdgesBetween_iff D _ _ e).mp he).1).trans
      (card_bentEdgeFinset_le_totalBends D)).trans hD.total_le
  omega

/-! ### 2. Crossing and Bend Predicates for Type Members -/

/-- A member `w` of a type has no bends on any incident edge in `D` (`main.tex:628`). -/
def MemberBendFree {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w : V) : Prop :=
  ∀ ⦃x : V⦄ (h : G.Adj w x), (D.route h).bends = 0

/-- Semantic characterization of `MemberBendFree`. -/
theorem memberBendFree_iff {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w : V) :
    MemberBendFree D w ↔ ∀ ⦃x : V⦄ (h : G.Adj w x), (D.route h).bends = 0 := by rfl

/-- An incident edge of `w` crosses the edge `s(u', v')` in `D`. -/
def MemberCrossesEdge {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w : V)
    {u' v' : V} (h' : G.Adj u' v') : Prop :=
  ∃ (x : V) (h : G.Adj w x), s(w, x) ≠ s(u', v') ∧
    ∃ z, z ∈ routeInterior (D.route h) ∧ z ∈ routeInterior (D.route h')

/-- Semantic characterization of `MemberCrossesEdge`. -/
theorem memberCrossesEdge_iff {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w : V)
    {u' v' : V} (h' : G.Adj u' v') :
    MemberCrossesEdge D w h' ↔
      ∃ (x : V) (h : G.Adj w x), s(w, x) ≠ s(u', v') ∧
        ∃ z, z ∈ routeInterior (D.route h) ∧ z ∈ routeInterior (D.route h') := by rfl

/-- Member `w₁` crosses member `w₂` in `D` (`main.tex:629`). -/
def MemberCrossesMember {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w₁ w₂ : V) :
    Prop :=
  ∃ (x : V) (h' : G.Adj w₂ x), MemberCrossesEdge D w₁ h'

/-- Semantic characterization of `MemberCrossesMember`. -/
theorem memberCrossesMember_iff {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G)
    (w₁ w₂ : V) :
    MemberCrossesMember D w₁ w₂ ↔
      ∃ (x : V) (h' : G.Adj w₂ x), MemberCrossesEdge D w₁ h' := by rfl

/-- Member `w` is involved in at least one crossing in `D` (`main.tex:662`). -/
def MemberInvolvedInCrossing {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G) (w : V) :
    Prop :=
  ∃ (u' v' : V) (h' : G.Adj u' v'), MemberCrossesEdge D w h'

/-- Semantic characterization of `MemberInvolvedInCrossing`. -/
theorem memberInvolvedInCrossing_iff {V : Type*} {G : SimpleGraph V} (D : PolylineDrawing G)
    (w : V) :
    MemberInvolvedInCrossing D w ↔
      ∃ (u' v' : V) (h' : G.Adj u' v'), MemberCrossesEdge D w h' := by rfl

/-! ### 3. Zero-Bend Route Helpers and Polyline Thales Lemma -/

/-- A zero-bend route between `D.vertex u` and `D.vertex v` has interior equal to the open
straight-line segment `(D.vertex u, D.vertex v)`. -/
theorem mem_routeInterior_iff_onOpenSeg_of_bends_zero {V : Type*} {G : SimpleGraph V}
    (D : PolylineDrawing G) {u v : V} (h : G.Adj u v) (hb : (D.route h).bends = 0) (z : ℂ) :
    z ∈ routeInterior (D.route h) ↔ OnOpenSeg (D.vertex u) (D.vertex v) z := by
  have hpt0 : (D.route h).point (0 : Fin ((D.route h).bends + 2)) = D.vertex u :=
    D.route_start h
  have hpt1 : (D.route h).point (Fin.last ((D.route h).bends + 1)) = D.vertex v :=
    D.route_finish h
  have hseg1 : (D.route h).segments = 1 := by simp [Route.segments, hb]
  have hidx0 : ∀ i : Fin (D.route h).segments, i = ⟨0, by omega⟩ := fun i =>
    Fin.ext (by have := i.isLt; omega)
  have hev0 : ∀ t : ℝ, (D.route h).eval ⟨0, by omega⟩ t = segPt (D.vertex u) (D.vertex v) t := by
    intro t
    rw [Route.eval, segPt_eq_lineMap]
    have hc : (⟨0, by omega⟩ : Fin (D.route h).segments).castSucc =
        (0 : Fin ((D.route h).bends + 2)) := Fin.ext rfl
    have hs : (⟨0, by omega⟩ : Fin (D.route h).segments).succ =
        Fin.last ((D.route h).bends + 1) := Fin.ext (by simp [Fin.last, hb])
    rw [hc, hs, hpt0, hpt1]
  rw [mem_routeInterior_iff, onOpenSeg_iff]
  constructor
  · rintro ⟨i, t, ht, h0, h1, rfl⟩
    rw [hidx0 i] at h0 h1 ⊢
    have ht0 : t ≠ 0 := fun he => h0 (by simp [Route.AtEnd, Route.position, he])
    have ht1 : t ≠ 1 := fun he => h1 (by simp [Route.AtEnd, Route.position, hseg1, he])
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, (hev0 t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨0, by omega⟩, t, ⟨ht.1.le, ht.2.le⟩, ?_, ?_, hev0 t⟩
    · simp [Route.AtEnd, Route.position]; linarith [ht.1]
    · simp [Route.AtEnd, Route.position, hseg1]; linarith [ht.2]

/-- On a zero-bend edge `h`, `segVec (D.route h) i = D.vertex v - D.vertex u`. -/
theorem segVec_eq_sub_of_bends_zero {V : Type*} {G : SimpleGraph V}
    (D : PolylineDrawing G) {u v : V} (h : G.Adj u v) (hb : (D.route h).bends = 0)
    (i : Fin (D.route h).segments) :
    segVec (D.route h) i = D.vertex v - D.vertex u := by
  have hseg1 : (D.route h).segments = 1 := by simp [Route.segments, hb]
  have hi : i.val = 0 := by have := i.isLt; omega
  have hpt0 : (D.route h).point (0 : Fin ((D.route h).bends + 2)) = D.vertex u :=
    D.route_start h
  have hpt1 : (D.route h).point (Fin.last ((D.route h).bends + 1)) = D.vertex v :=
    D.route_finish h
  rw [segVec_eq]
  have hc : i.castSucc = (0 : Fin ((D.route h).bends + 2)) := Fin.ext (by simp [hi])
  have hs : i.succ = Fin.last ((D.route h).bends + 1) := Fin.ext (by simp [Fin.last, hi, hb])
  rw [hc, hs, hpt0, hpt1]

/-- If two distinct bend-free edges in a RAC polyline drawing share an interior point, their
segments cross properly at a right angle. -/
theorem segRightAngleCrosses_of_bends_zero {V : Type*} {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) (hb : (D.route h).bends = 0) (hb' : (D.route h').bends = 0)
    {z : ℂ} (hz : z ∈ routeInterior (D.route h)) (hz' : z ∈ routeInterior (D.route h')) :
    SegRightAngleCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v') := by
  obtain ⟨s, hs, hzs⟩ := (onOpenSeg_iff _ _ _).mp
    ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D h hb z).mp hz)
  obtain ⟨t, ht, hzt⟩ := (onOpenSeg_iff _ _ _).mp
    ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D h' hb' z).mp hz')
  have hcross : SegProperCrosses (D.vertex u) (D.vertex v) (D.vertex u') (D.vertex v') :=
    (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, hzs.trans hzt.symm⟩
  obtain ⟨i, s', hs', _, _, his⟩ := (mem_routeInterior_iff _ _).mp hz
  obtain ⟨j, t', ht', _, _, hjt⟩ := (mem_routeInterior_iff _ _).mp hz'
  have horth := ((D.isRAC_iff.mp hD) h h' hne i j s' t' hs' ht' (his.trans hjt.symm)
    (his.symm ▸ hz) (hjt.symm ▸ hz')).2.2
  rw [segVec_eq_sub_of_bends_zero D h hb i, segVec_eq_sub_of_bends_zero D h' hb' j] at horth
  exact (segRightAngleCrosses_iff _ _ _ _).mpr ⟨hcross, horth⟩

/-- Any two bend-free edges incident to the same vertex cannot share an interior point in a RAC
polyline drawing. -/
theorem not_cross_shared_of_bends_zero {V : Type*} {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) (hb1 : (D.route huv).bends = 0) (hb2 : (D.route huw).bends = 0)
    {z : ℂ} (h1 : z ∈ routeInterior (D.route huv)) (h2 : z ∈ routeInterior (D.route huw)) :
    False := by
  have hne : s(u, v) ≠ s(u, w) := by
    intro hm; rcases Sym2.eq_iff.mp hm with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvw rfl
    · exact huv.ne rfl
  obtain ⟨hcross, horth⟩ := (segRightAngleCrosses_iff _ _ _ _).mp
    (segRightAngleCrosses_of_bends_zero hD huv huw hne hb1 hb2 h1 h2)
  obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
  rw [segPt_eq, segPt_eq] at heq
  have hvec : s • (D.vertex v - D.vertex u) = t • (D.vertex w - D.vertex u) :=
    add_left_cancel heq
  have hd : dot2 (s • (D.vertex v - D.vertex u)) (D.vertex v - D.vertex u) = 0 := by
    rw [hvec, dot2_smul_left, dot2_comm, (orthogonal_iff _ _).mp horth, mul_zero]
  rw [dot2_smul_left] at hd
  have hvne : D.vertex v - D.vertex u ≠ 0 := sub_ne_zero.mpr (D.vertex_injective.ne huv.ne.symm)
  exact (mul_pos hs.1 (dot2_self_pos hvne)).ne' hd

/-- **Polyline Thales uniqueness**: in any RAC polyline drawing `D`, given two distinct vertices
`u ≠ v`, two bend-free crossings `(u, x₁) ⊥ (v, y₁)` at `p` and `(u, x₂) ⊥ (v, y₂)` at `q`
lying on the same strict side of line `u → v` must coincide (`x₁ = x₂ ∧ y₁ = y₂`). -/
theorem polyline_thales_no_two_same_side {V : Type*} {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) {u v x₁ y₁ x₂ y₂ : V} (huv : u ≠ v)
    (hux₁ : G.Adj u x₁) (hvy₁ : G.Adj v y₁) (hux₂ : G.Adj u x₂) (hvy₂ : G.Adj v y₂)
    (hb1 : (D.route hux₁).bends = 0) (hb2 : (D.route hvy₁).bends = 0)
    (hb3 : (D.route hux₂).bends = 0) (hb4 : (D.route hvy₂).bends = 0)
    (hne1 : s(u, x₁) ≠ s(v, y₁)) (hne2 : s(u, x₂) ≠ s(v, y₂))
    (hdiff : x₁ ≠ x₂ ∨ y₁ ≠ y₂)
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : segPt (D.vertex u) (D.vertex x₁) s₁ = segPt (D.vertex v) (D.vertex y₁) t₁)
    (hq : segPt (D.vertex u) (D.vertex x₂) s₂ = segPt (D.vertex v) (D.vertex y₂) t₂)
    (hsame : 0 < cross2 (D.vertex v - D.vertex u)
        (segPt (D.vertex u) (D.vertex x₁) s₁ - D.vertex u) *
      cross2 (D.vertex v - D.vertex u)
        (segPt (D.vertex u) (D.vertex x₂) s₂ - D.vertex u)) : False := by
  let E : Set (Sym2 V) := {s(u, x₁), s(v, y₁), s(u, x₂), s(v, y₂)}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet E
  have hH_le : ∀ ⦃a b : V⦄, H.Adj a b → G.Adj a b ∧
      ∀ (h : G.Adj a b), (D.route h).bends = 0 := by
    intro a b hab
    have hmem : s(a, b) ∈ E := hab.1
    have hcases : ∀ {p q : V} (hpq : G.Adj p q), (D.route hpq).bends = 0 → s(a, b) = s(p, q) →
        G.Adj a b ∧ ∀ (h : G.Adj a b), (D.route h).bends = 0 := by
      intro p q hpq hbpq heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hpq, fun _ => hbpq⟩
      · exact ⟨hpq.symm, fun _ => by rw [D.route_symm hpq]; simpa [Route.reverse] using hbpq⟩
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · exact hcases hux₁ hb1 h1
    · exact hcases hvy₁ hb2 h2
    · exact hcases hux₂ hb3 h3
    · exact hcases hvy₂ hb4 h4
  let DH : StraightLineDrawing H :=
    { vertex := D.vertex
      vertex_injective := D.vertex_injective
      vertex_notMem_openSeg := fun a b hab w hw => by
        obtain ⟨hadj, hb0⟩ := hH_le hab
        exact D.vertex_notMem_interior hadj w
          ((mem_routeInterior_iff_onOpenSeg_of_bends_zero D hadj (hb0 hadj) _).mpr hw) }
  have hDH_rac : DH.IsRAC := by
    rw [DH.isRAC_iff]
    intro a b a' b' hab hab' hne hcr
    obtain ⟨hadj1, hb01⟩ := hH_le hab
    obtain ⟨hadj2, hb02⟩ := hH_le hab'
    obtain ⟨s, hs, t, ht, hst⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hz1 : segPt (D.vertex a) (D.vertex b) s ∈ routeInterior (D.route hadj1) :=
      (mem_routeInterior_iff_onOpenSeg_of_bends_zero D hadj1 (hb01 hadj1) _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, rfl⟩)
    have hz2 : segPt (D.vertex a) (D.vertex b) s ∈ routeInterior (D.route hadj2) :=
      (mem_routeInterior_iff_onOpenSeg_of_bends_zero D hadj2 (hb02 hadj2) _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, hst.symm⟩)
    exact ((segRightAngleCrosses_iff _ _ _ _).mp
      (segRightAngleCrosses_of_bends_zero hD hadj1 hadj2 hne (hb01 hadj1) (hb02 hadj2) hz1 hz2)).2
  have hH_ux₁ : H.Adj u x₁ := ⟨Or.inl rfl, hux₁.ne⟩
  have hH_vy₁ : H.Adj v y₁ := ⟨Or.inr (Or.inl rfl), hvy₁.ne⟩
  have hH_ux₂ : H.Adj u x₂ := ⟨Or.inr (Or.inr (Or.inl rfl)), hux₂.ne⟩
  have hH_vy₂ : H.Adj v y₂ := ⟨Or.inr (Or.inr (Or.inr rfl)), hvy₂.ne⟩
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := hdiff.resolve_left (not_not.mpr rfl)
    exact hDH_rac.not_cross_two_incident hH_ux₁ hH_vy₁ hH_vy₂ hy hne1 hne2
      ((segProperCrosses_iff _ _ _ _).mpr ⟨s₁, hs₁, t₁, ht₁, hp⟩)
      ((segProperCrosses_iff _ _ _ _).mpr ⟨s₂, hs₂, t₂, ht₂, hq⟩)
  · by_cases hy : y₁ = y₂
    · subst hy
      exact hDH_rac.not_cross_two_incident hH_vy₁ hH_ux₁ hH_ux₂ hx hne1.symm hne2.symm
        ((segProperCrosses_iff _ _ _ _).mpr ⟨t₁, ht₁, s₁, hs₁, hp.symm⟩)
        ((segProperCrosses_iff _ _ _ _).mpr ⟨t₂, ht₂, s₂, hs₂, hq.symm⟩)
    · exact thales_semicircle_no_two_crossings hDH_rac huv hH_ux₁ hH_vy₁ hH_ux₂ hH_vy₂ hx hy
        hne1 hne2 hs₁ ht₁ hs₂ ht₂ hp hq hsame

/-- Every right-angle crossing `(u, x) ⊥ (v, y)` lies strictly off the line `u → v`. -/
private theorem cross2_ne_zero_of_orthogonal_crossing {a b c d : ℂ} {s t : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hac : a ≠ c) (hbd : b ≠ d)
    (heq : segPt a c s = segPt b d t) (horth : Orthogonal (c - a) (d - b)) :
    cross2 (b - a) (segPt a c s - a) ≠ 0 := by
  intro hcr
  set p := segPt a c s
  have hpa : p - a = s • (c - a) := by simp only [p, segPt_eq]; ring
  have hpb : p - b = t • (d - b) := by simp only [p, heq, segPt_eq]; ring
  have hp_ne_a : p - a ≠ 0 := by
    rw [hpa]; exact smul_ne_zero hs.1.ne' (sub_ne_zero.mpr hac.symm)
  have hp_ne_b : p - b ≠ 0 := by
    rw [hpb]; exact smul_ne_zero ht.1.ne' (sub_ne_zero.mpr hbd.symm)
  have hd : dot2 (p - a) (p - b) = 0 := by
    rw [hpa, hpb, dot2_smul_left, dot2_smul_right, (orthogonal_iff _ _).mp horth,
      mul_zero, mul_zero]
  have hcr_ab : cross2 (p - a) (p - b) = 0 := by
    rw [cross2_eq] at hcr ⊢
    simp only [Complex.sub_re, Complex.sub_im] at hcr ⊢
    linarith
  have hsq : dot2 (p - a) (p - b) ^ 2 + cross2 (p - a) (p - b) ^ 2 =
      dot2 (p - a) (p - a) * dot2 (p - b) (p - b) := by
    rw [dot2_eq, cross2_eq, dot2_eq, dot2_eq]; ring
  rw [hd, hcr_ab] at hsq
  have hpos : 0 < dot2 (p - a) (p - a) * dot2 (p - b) (p - b) :=
    mul_pos (dot2_self_pos hp_ne_a) (dot2_self_pos hp_ne_b)
  linarith

/-! ### 4. Lemma 5 (`lemma:crossing_edges`) -/

/-- **Lemma 5 (`lemma:crossing_edges`, `main.tex:626`)**: In any RAC polyline drawing `D` of `G`
with vertex cover `C`, if `T = vcTypeClass G C {u, v}` is a degree-`2` type (`u, v ∈ C`, `u ≠ v`)
and `T'` is the subset of bend-free members of `T`, then at most `4` members of `T'` are involved
in crossings with other members of `T'`. -/
theorem card_type2_self_crossing_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    {D : PolylineDrawing G} (hD : D.IsRAC) :
    let _ : DecidablePred (MemberBendFree D) := Classical.decPred _
    let T := vcTypeClass G C {u, v}
    let T' := T.filter (MemberBendFree D)
    let _ : DecidablePred (fun w => ∃ w' ∈ T', w' ≠ w ∧ MemberCrossesMember D w w') :=
      Classical.decPred _
    (T'.filter fun w => ∃ w' ∈ T', w' ≠ w ∧ MemberCrossesMember D w w').card ≤ 4 := by
  classical
  let T := vcTypeClass G C {u, v}
  let T' := T.filter (MemberBendFree D)
  let X := T'.filter fun w => ∃ w' ∈ T', w' ≠ w ∧ MemberCrossesMember D w w'
  suffices hX_le : X.card ≤ 4 by convert hX_le
  -- Every crossing between distinct `w, w' ∈ T'` is `(u, x) ⊥ (v, y)` for `{x, y} = {w, w'}`
  -- on either the positive or negative side of line `u → v`.
  let CrossSide : ℝ → V → V → Prop := fun σ x y =>
    x ∈ T' ∧ y ∈ T' ∧ x ≠ y ∧
    ∃ (hux : G.Adj u x) (hvy : G.Adj v y) (s t : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      segPt (D.vertex u) (D.vertex x) s = segPt (D.vertex v) (D.vertex y) t ∧
      0 < σ * cross2 (D.vertex v - D.vertex u) (segPt (D.vertex u) (D.vertex x) s - D.vertex u)
  have huniq : ∀ σ : ℝ, ∀ x₁ y₁ x₂ y₂, CrossSide σ x₁ y₁ → CrossSide σ x₂ y₂ →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro σ x₁ y₁ x₂ y₂
    rintro ⟨hx₁, hy₁, _, hux₁, hvy₁, s₁, t₁, hs₁, ht₁, hp, hσ1⟩
      ⟨hx₂, hy₂, _, hux₂, hvy₂, s₂, t₂, hs₂, ht₂, hq, hσ2⟩
    by_contra hnot
    have hdiff : x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by tauto
    have hbf : ∀ {w : V}, w ∈ T' → ∀ {c : V} (h : G.Adj c w), (D.route h).bends = 0 := by
      intro w hw c h
      have h0 := ((memberBendFree_iff D w).mp (Finset.mem_filter.mp hw).2) h.symm
      rw [D.route_symm h] at h0; simpa [Route.reverse] using h0
    have hne_uv : ∀ {x y : V}, x ∈ T' → y ∈ T' → s(u, x) ≠ s(v, y) := by
      intro x y hx hy hm
      have hxC : x ∉ C := ((mem_vcTypeClass_iff G C {u, v} x).mp (Finset.mem_filter.mp hx).1).1
      rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huv h1
      · exact hxC (h2 ▸ hv)
    have hprod_pos : 0 < cross2 (D.vertex v - D.vertex u)
        (segPt (D.vertex u) (D.vertex x₁) s₁ - D.vertex u) *
        cross2 (D.vertex v - D.vertex u)
          (segPt (D.vertex u) (D.vertex x₂) s₂ - D.vertex u) := by
      have hmul := mul_pos hσ1 hσ2
      have hσ_ne : σ ≠ 0 := fun h => by rw [h, zero_mul] at hσ1; linarith
      nlinarith [sq_pos_of_ne_zero hσ_ne]
    exact polyline_thales_no_two_same_side hD huv hux₁ hvy₁ hux₂ hvy₂
      (hbf hx₁ hux₁) (hbf hy₁ hvy₁) (hbf hx₂ hux₂) (hbf hy₂ hvy₂)
      (hne_uv hx₁ hy₁) (hne_uv hx₂ hy₂) hdiff hs₁ ht₁ hs₂ ht₂ hp hq hprod_pos
  have hmem_cross : ∀ w ∈ X,
      ∃ (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ ∃ x y, CrossSide σ x y ∧ (w = x ∨ w = y) := by
    intro w hw
    obtain ⟨hwT', w', hw'T', hww', c', hwc', c, hwc, hne, z, hz1, hz2⟩ :=
      Finset.mem_filter.mp hw
    have hwT := (Finset.mem_filter.mp hwT').1
    have hw'T := (Finset.mem_filter.mp hw'T').1
    have hc_mem : c = u ∨ c = v := by
      simpa using (adj_iff_mem_of_mem_vcTypeClass hC hwT c).mp hwc
    have hc'_mem : c' = u ∨ c' = v := by
      simpa using (adj_iff_mem_of_mem_vcTypeClass hC hw'T c').mp hwc'
    have hbf1 : (D.route hwc).bends = 0 :=
      ((memberBendFree_iff D w).mp (Finset.mem_filter.mp hwT').2) hwc
    have hbf2 : (D.route hwc').bends = 0 :=
      ((memberBendFree_iff D w').mp (Finset.mem_filter.mp hw'T').2) hwc'
    have hbf_symm : ∀ {a b : V} (h : G.Adj a b), (D.route h).bends = 0 →
        (D.route h.symm).bends = 0 := fun h hb => by
      rw [D.route_symm h]; simpa [Route.reverse] using hb
    have hcr_pair : ∀ {x y : V} (hx : x ∈ T') (hy : y ∈ T') (hxy : x ≠ y)
        (hux : G.Adj u x) (hvy : G.Adj v y)
        (hbx : (D.route hux).bends = 0) (hby : (D.route hvy).bends = 0)
        (hzx : z ∈ routeInterior (D.route hux)) (hzy : z ∈ routeInterior (D.route hvy)),
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ CrossSide σ x y := by
      intro x y hx hy hxy hux hvy hbx hby hzx hzy
      have hne' : s(u, x) ≠ s(v, y) := by
        intro hm
        have hxC := ((mem_vcTypeClass_iff G C {u, v} x).mp (Finset.mem_filter.mp hx).1).1
        rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huv h1
        · exact hxC (h2 ▸ hv)
      obtain ⟨hcr, horth⟩ := (segRightAngleCrosses_iff _ _ _ _).mp
        (segRightAngleCrosses_of_bends_zero hD hux hvy hne' hbx hby hzx hzy)
      obtain ⟨s, hs, t, ht, hst⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
      have hne0 := cross2_ne_zero_of_orthogonal_crossing hs ht
        (D.vertex_injective.ne hux.ne) (D.vertex_injective.ne hvy.ne) hst horth
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact ⟨-1, Or.inr rfl, hx, hy, hxy, hux, hvy, s, t, hs, ht, hst, by linarith⟩
      · exact ⟨1, Or.inl rfl, hx, hy, hxy, hux, hvy, s, t, hs, ht, hst, by linarith⟩
    have hrev_int : ∀ {a b : V} (h : G.Adj a b),
        z ∈ routeInterior (D.route h) → z ∈ routeInterior (D.route h.symm) := fun h hz => by
      rw [D.route_symm h, routeInterior_reverse]; exact hz
    rcases hc_mem with rfl | rfl <;> rcases hc'_mem with rfl | rfl
    · exfalso
      exact not_cross_shared_of_bends_zero hD hwc.symm hwc'.symm hww'.symm
        (hbf_symm hwc hbf1) (hbf_symm hwc' hbf2) (hrev_int hwc hz1) (hrev_int hwc' hz2)
    · obtain ⟨σ, hσ, hcs⟩ := hcr_pair hwT' hw'T' hww'.symm hwc.symm hwc'.symm
        (hbf_symm hwc hbf1) (hbf_symm hwc' hbf2) (hrev_int hwc hz1) (hrev_int hwc' hz2)
      exact ⟨σ, hσ, w, w', hcs, Or.inl rfl⟩
    · obtain ⟨σ, hσ, hcs⟩ := hcr_pair hw'T' hwT' hww' hwc'.symm hwc.symm
        (hbf_symm hwc' hbf2) (hbf_symm hwc hbf1) (hrev_int hwc' hz2) (hrev_int hwc hz1)
      exact ⟨σ, hσ, w', w, hcs, Or.inr rfl⟩
    · exfalso
      exact not_cross_shared_of_bends_zero hD hwc.symm hwc'.symm hww'.symm
        (hbf_symm hwc hbf1) (hbf_symm hwc' hbf2) (hrev_int hwc hz1) (hrev_int hwc' hz2)
  let sideSet : ℝ → Finset V := fun σ =>
    if h : ∃ x y, CrossSide σ x y then
      {Classical.choose h, Classical.choose (Classical.choose_spec h)}
    else ∅
  have hside_le : ∀ σ, (sideSet σ).card ≤ 2 := fun σ => by
    dsimp only [sideSet]; split_ifs
    · exact Finset.card_le_two
    · simp
  have hsub : X ⊆ sideSet 1 ∪ sideSet (-1) := by
    intro w hw
    obtain ⟨σ, hσ, x, y, hcs, hxy⟩ := hmem_cross w hw
    have hex : ∃ a b, CrossSide σ a b := ⟨x, y, hcs⟩
    have hmem : w ∈ sideSet σ := by
      simp only [sideSet, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      obtain ⟨hx, hy⟩ := huniq σ x y _ _ hcs hspec
      rcases hxy with rfl | rfl <;> simp [hx, hy]
    rcases hσ with rfl | rfl
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hmem
  calc X.card ≤ (sideSet 1 ∪ sideSet (-1)).card := Finset.card_le_card hsub
    _ ≤ (sideSet 1).card + (sideSet (-1)).card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add (hside_le 1) (hside_le (-1))
    _ = 4 := rfl

/-! ### 5. Algebraic Layer-Nesting Geometry Primitives -/

/-- Open triangle interior `Δ°(-1, 1, w)` in the upper half-plane (`w.im > 0`):
`z.im > 0`, strictly below ray `-1 → w` (`cross2 (w + 1) (z + 1) < 0`), and strictly below ray
`1 → w` (`cross2 (1 - w) (1 - z) > 0`). -/
def InUpperTri (w z : ℂ) : Prop :=
  0 < z.im ∧ cross2 (w + 1) (z + 1) < 0 ∧ 0 < cross2 (1 - w) (1 - z)

/-- Semantic characterization of `InUpperTri`. -/
theorem inUpperTri_iff (w z : ℂ) :
    InUpperTri w z ↔ 0 < z.im ∧ cross2 (w + 1) (z + 1) < 0 ∧ 0 < cross2 (1 - w) (1 - z) := by
  rfl

/-- Left cotangent parameter `α(w) = (w.re + 1) / w.im`. -/
noncomputable def triAlpha (w : ℂ) : ℝ := (w.re + 1) / w.im

/-- Formula for `triAlpha`. -/
theorem triAlpha_eq (w : ℂ) : triAlpha w = (w.re + 1) / w.im := by rfl

/-- Right cotangent parameter `β(w) = (1 - w.re) / w.im`. -/
noncomputable def triBeta (w : ℂ) : ℝ := (1 - w.re) / w.im

/-- Formula for `triBeta`. -/
theorem triBeta_eq (w : ℂ) : triBeta w = (1 - w.re) / w.im := by rfl

/-- Identity `triAlpha w + triBeta w = 2 / w.im`. -/
theorem triAlpha_add_triBeta {w : ℂ} (hw : w.im ≠ 0) :
    triAlpha w + triBeta w = 2 / w.im := by
  rw [triAlpha_eq, triBeta_eq]; field_simp; ring

/-- `InUpperTri w z` expressed in terms of `triAlpha` and `triBeta`. -/
theorem inUpperTri_iff_alpha_beta {w z : ℂ} (hw : 0 < w.im) :
    InUpperTri w z ↔ 0 < z.im ∧ triAlpha w < triAlpha z ∧ triBeta w < triBeta z := by
  rw [inUpperTri_iff, triAlpha_eq, triAlpha_eq, triBeta_eq, triBeta_eq]
  constructor
  · rintro ⟨hz, h1, h2⟩
    refine ⟨hz, ?_, ?_⟩
    · rw [div_lt_div_iff₀ hw hz]
      rw [cross2_eq] at h1; simp only [Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero] at h1; linarith
    · rw [div_lt_div_iff₀ hw hz]
      rw [cross2_eq] at h2; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, zero_sub] at h2; linarith
  · rintro ⟨hz, h1, h2⟩
    rw [div_lt_div_iff₀ hw hz] at h1 h2
    refine ⟨hz, ?_, ?_⟩
    · rw [cross2_eq]; simp only [Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero]; linarith
    · rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, zero_sub]; linarith

/-- If `triAlpha w₂ < triAlpha w₁` and `triBeta w₁ < triBeta w₂` with `0 < w₁.im, w₂.im`, then
`(-1, w₁)` and `(1, w₂)` properly cross. -/
theorem segProperCrosses_of_alpha_gt_beta_lt {w₁ w₂ : ℂ} (h1 : 0 < w₁.im) (h2 : 0 < w₂.im)
    (hα : triAlpha w₂ < triAlpha w₁) (hβ : triBeta w₁ < triBeta w₂) :
    SegProperCrosses (-1 : ℂ) w₁ (1 : ℂ) w₂ := by
  have hs1 : 0 < triAlpha w₁ + triBeta w₁ := by rw [triAlpha_add_triBeta h1.ne']; positivity
  have hs2 : 0 < triAlpha w₂ + triBeta w₂ := by rw [triAlpha_add_triBeta h2.ne']; positivity
  set D := triAlpha w₁ + triBeta w₂
  have hD : 0 < D := by linarith
  set s := (triAlpha w₁ + triBeta w₁) / D
  set t := (triAlpha w₂ + triBeta w₂) / D
  have hs_val : s = 2 / w₁.im / D := by simp only [s, triAlpha_add_triBeta h1.ne']
  have ht_val : t = 2 / w₂.im / D := by simp only [t, triAlpha_add_triBeta h2.ne']
  have hw1 : w₁.re + 1 = triAlpha w₁ * w₁.im := by
    rw [triAlpha_eq, div_mul_cancel₀ _ h1.ne']
  have hw2 : 1 - w₂.re = triBeta w₂ * w₂.im := by
    rw [triBeta_eq, div_mul_cancel₀ _ h2.ne']
  refine (segProperCrosses_iff _ _ _ _).mpr
    ⟨s, ⟨div_pos hs1 hD, (div_lt_one hD).mpr (by linarith)⟩,
     t, ⟨div_pos hs2 hD, (div_lt_one hD).mpr (by linarith)⟩, ?_⟩
  apply Complex.ext
  · rw [segPt_re, segPt_re, hs_val, ht_val]
    simp only [Complex.neg_re, Complex.one_re]
    have hre1 : w₁.re - -1 = triAlpha w₁ * w₁.im := by linarith
    have hre2 : w₂.re - 1 = -(triBeta w₂ * w₂.im) := by linarith
    rw [hre1, hre2]
    have hD_eq : D = triAlpha w₁ + triBeta w₂ := rfl
    field_simp [h1.ne', h2.ne', hD.ne']
    rw [hD_eq]; ring
  · rw [segPt_im, segPt_im, hs_val, ht_val]
    simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add, sub_zero]
    field_simp [h1.ne', h2.ne', hD.ne']

/-- **Convex-triangle exit lemma** (purely algebraic): if `a ∈ InUpperTri w` and `b ∉ InUpperTri w`
(with `0 < w.im`), then there is `t ∈ Set.Ioc (0 : ℝ) 1` such that `q = segPt a b t` lies on
one of the closed edges `[-1, 1]`, `(-1, w)`, `(1, w)`, or equals `w`. -/
theorem tri_exit_boundary {w a b : ℂ} (hw : 0 < w.im) (ha : InUpperTri w a)
    (hb : ¬ InUpperTri w b) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      let q := segPt a b t
      (q.im = 0 ∧ -1 ≤ q.re ∧ q.re ≤ 1) ∨ q = w ∨
      OnOpenSeg (-1 : ℂ) w q ∨ OnOpenSeg (1 : ℂ) w q := by
  let g0 : ℂ → ℝ := fun z => z.im
  let g1 : ℂ → ℝ := fun z => -cross2 (w + 1) (z + 1)
  let g2 : ℂ → ℝ := fun z => cross2 (1 - w) (1 - z)
  have hga : 0 < g0 a ∧ 0 < g1 a ∧ 0 < g2 a := ⟨ha.1, by simp [g1]; linarith [ha.2.1], ha.2.2⟩
  have hgb : g0 b ≤ 0 ∨ g1 b ≤ 0 ∨ g2 b ≤ 0 := by
    by_contra hnot; push Not at hnot
    exact hb ⟨hnot.1, by simp only [g1] at hnot; linarith [hnot.2.1], hnot.2.2⟩
  have haff0 : ∀ t : ℝ, g0 (segPt a b t) = g0 a + t * (g0 b - g0 a) := fun t => by
    simp [g0, segPt_im]
  have haff1 : ∀ t : ℝ, g1 (segPt a b t) = g1 a + t * (g1 b - g1 a) := fun t => by
    simp only [g1, cross2_eq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero, segPt_re, segPt_im]; ring
  have haff2 : ∀ t : ℝ, g2 (segPt a b t) = g2 a + t * (g2 b - g2 a) := fun t => by
    simp only [g2, cross2_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      zero_sub, segPt_re, segPt_im]; ring
  let root : ℝ → ℝ → ℝ := fun ga gb => if gb ≤ 0 then ga / (ga - gb) else 2
  have hroot_spec : ∀ {ga gb : ℝ}, 0 < ga →
      (gb ≤ 0 → root ga gb ∈ Set.Ioc (0 : ℝ) 1 ∧ ga + root ga gb * (gb - ga) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ root ga gb → t ≤ 1 → 0 ≤ ga + t * (gb - ga)) := by
    intro ga gb hga
    constructor
    · intro hgb'
      have hden : 0 < ga - gb := by linarith
      simp only [root, hgb', ↓reduceIte]
      refine ⟨⟨div_pos hga hden, (div_le_one hden).mpr (by linarith)⟩, ?_⟩
      field_simp [hden.ne']; ring
    · intro t ht0 htr ht1
      by_cases hgb' : gb ≤ 0
      · have hden : 0 < ga - gb := by linarith
        simp only [root, hgb', ↓reduceIte] at htr
        have hmul : t * (ga - gb) ≤ ga := (le_div_iff₀ hden).mp htr
        linarith
      · push Not at hgb'; nlinarith
  set t0 := root (g0 a) (g0 b)
  set t1 := root (g1 a) (g1 b)
  set t2 := root (g2 a) (g2 b)
  set tm := min t0 (min t1 t2)
  have htm_mem : tm ∈ Set.Ioc (0 : ℝ) 1 := by
    have hpos : ∀ {ga gb : ℝ}, 0 < ga → 0 < root ga gb := fun hga => by
      dsimp only [root]; split_ifs with h
      · exact div_pos hga (by linarith)
      · norm_num
    have hle1 : tm ≤ 1 := by
      rcases hgb with h0 | h1 | h2
      · exact (min_le_left _ _).trans ((hroot_spec hga.1).1 h0).1.2
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans ((hroot_spec hga.2.1).1 h1).1.2
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans ((hroot_spec hga.2.2).1 h2).1.2
    exact ⟨lt_min (hpos hga.1) (lt_min (hpos hga.2.1) (hpos hga.2.2)), hle1⟩
  have hnn0 : 0 ≤ g0 (segPt a b tm) := by
    rw [haff0]; exact (hroot_spec hga.1).2 tm htm_mem.1.le (min_le_left _ _) htm_mem.2
  have hnn1 : 0 ≤ g1 (segPt a b tm) := by
    rw [haff1]; exact (hroot_spec hga.2.1).2 tm htm_mem.1.le
      ((min_le_right _ _).trans (min_le_left _ _)) htm_mem.2
  have hnn2 : 0 ≤ g2 (segPt a b tm) := by
    rw [haff2]; exact (hroot_spec hga.2.2).2 tm htm_mem.1.le
      ((min_le_right _ _).trans (min_le_right _ _)) htm_mem.2
  have hzero : g0 (segPt a b tm) = 0 ∨ g1 (segPt a b tm) = 0 ∨ g2 (segPt a b tm) = 0 := by
    have heq_case : ∀ {ga gb : ℝ}, 0 < ga → root ga gb = tm → ga + tm * (gb - ga) = 0 := by
      intro ga gb hga hrt
      by_cases hgb' : gb ≤ 0
      · rw [← hrt]; exact ((hroot_spec hga).1 hgb').2
      · exfalso; simp only [root, hgb', ↓reduceIte] at hrt; linarith [htm_mem.2]
    rcases min_choice t0 (min t1 t2) with hm0 | hm12
    · left; rw [haff0]; exact heq_case hga.1 hm0.symm
    · rcases min_choice t1 t2 with hm1 | hm2
      · right; left; rw [haff1]; exact heq_case hga.2.1 (hm1.symm.trans hm12.symm)
      · right; right; rw [haff2]; exact heq_case hga.2.2 (hm2.symm.trans hm12.symm)
  refine ⟨tm, htm_mem, ?_⟩
  set q := segPt a b tm
  by_cases hq0 : q.im = 0
  · left
    have h1 : 0 ≤ w.im * (q.re + 1) := by
      simp only [g1, cross2_eq, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, add_zero, hq0] at hnn1; linarith
    have h2 : 0 ≤ w.im * (1 - q.re) := by
      simp only [g2, cross2_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, zero_sub, hq0] at hnn2; linarith
    exact ⟨hq0, by nlinarith, by nlinarith⟩
  · have hq_pos : 0 < q.im := lt_of_le_of_ne hnn0 (Ne.symm hq0)
    have h12 : g1 q = 0 ∨ g2 q = 0 := hzero.resolve_left hq0
    rcases h12 with hq1 | hq2
    · set r := q.im / w.im
      have hr_pos : 0 < r := div_pos hq_pos hw
      have hq_eq : q = segPt (-1 : ℂ) w r := by
        apply Complex.ext
        · conv_rhs => rw [segPt_re]
          simp only [Complex.neg_re, Complex.one_re, r]
          simp only [g1, cross2_eq, Complex.add_re, Complex.add_im, Complex.one_re,
            Complex.one_im, add_zero] at hq1
          apply mul_right_cancel₀ hw.ne'
          have hd : q.im / w.im * (w.re - -1) * w.im = q.im * (w.re + 1) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hw.ne']; ring
          rw [add_mul, hd]; linarith
        · conv_rhs => rw [segPt_im]
          simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_add, sub_zero, r,
            div_mul_cancel₀ _ hw.ne']
      have hr_le : r ≤ 1 := by
        rw [hq_eq] at hnn2
        simp only [g2, cross2_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, zero_sub, segPt_re, segPt_im, Complex.neg_re, Complex.neg_im,
          neg_zero, zero_add] at hnn2
        nlinarith
      rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
      · right; left; rw [hq_eq, hr1, segPt_one]
      · right; right; left; exact (onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hr_pos, hr_lt⟩, hq_eq.symm⟩
    · set r := q.im / w.im
      have hr_pos : 0 < r := div_pos hq_pos hw
      have hq_eq : q = segPt (1 : ℂ) w r := by
        apply Complex.ext
        · conv_rhs => rw [segPt_re]
          simp only [Complex.one_re, r]
          simp only [g2, cross2_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, zero_sub] at hq2
          apply mul_right_cancel₀ hw.ne'
          have hd : q.im / w.im * (w.re - 1) * w.im = q.im * (w.re - 1) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hw.ne']
          rw [add_mul, hd]; linarith
        · conv_rhs => rw [segPt_im]
          simp only [Complex.one_im, zero_add, sub_zero, r, div_mul_cancel₀ _ hw.ne']
      have hr_le : r ≤ 1 := by
        rw [hq_eq] at hnn1
        simp only [g1, cross2_eq, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, add_zero, segPt_re, segPt_im, zero_add, sub_zero] at hnn1
        nlinarith
      rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
      · right; left; rw [hq_eq, hr1, segPt_one]
      · right; right; right; exact (onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hr_pos, hr_lt⟩, hq_eq.symm⟩

/-- A straight-line segment `(a, b)` (`a ≠ b`) crosses at most two members of `T₀` at right angles
(at most one left leg `(D.vertex u, D.vertex w)` and at most one right leg
`(D.vertex v, D.vertex w)`). -/
theorem card_seg_crossed_type2_le_two {V : Type*} {G : SimpleGraph V}
    {D : PolylineDrawing G} (hD : D.IsRAC) {u v : V}
    (T₀ : Finset V) (hT₀ : ∀ w ∈ T₀, G.Adj u w ∧ G.Adj v w ∧ MemberBendFree D w)
    {a b : ℂ} (hab : a ≠ b) :
    let _ : DecidablePred (fun w =>
      SegRightAngleCrosses a b (D.vertex u) (D.vertex w) ∨
      SegRightAngleCrosses a b (D.vertex v) (D.vertex w)) := Classical.decPred _
    (T₀.filter fun w =>
      SegRightAngleCrosses a b (D.vertex u) (D.vertex w) ∨
      SegRightAngleCrosses a b (D.vertex v) (D.vertex w)).card ≤ 2 := by
  classical
  have huniq_leg : ∀ (c : V) (w₁ w₂ : V) (hc₁ : G.Adj c w₁) (hc₂ : G.Adj c w₂),
      (D.route hc₁).bends = 0 → (D.route hc₂).bends = 0 →
      SegRightAngleCrosses a b (D.vertex c) (D.vertex w₁) →
      SegRightAngleCrosses a b (D.vertex c) (D.vertex w₂) → w₁ = w₂ := by
    intro c w₁ w₂ hc₁ hc₂ hb₁ hb₂ hcr1 hcr2
    by_contra hne
    obtain ⟨hcr1', horth1⟩ := (segRightAngleCrosses_iff _ _ _ _).mp hcr1
    obtain ⟨s₁, hs₁, t₁, ht₁, hst1⟩ := (segProperCrosses_iff _ _ _ _).mp hcr1'
    obtain ⟨hcr2', horth2⟩ := (segRightAngleCrosses_iff _ _ _ _).mp hcr2
    obtain ⟨s₂, hs₂, t₂, ht₂, hst2⟩ := (segProperCrosses_iff _ _ _ _).mp hcr2'
    have hdot1 : dot2 (b - a) (D.vertex w₁ - D.vertex c) = 0 := (orthogonal_iff _ _).mp horth1
    have hdot2 : dot2 (b - a) (D.vertex w₂ - D.vertex c) = 0 := (orthogonal_iff _ _).mp horth2
    -- Both intersection points lie on `L_{a,b}` and on the line through `D.vertex c` orthogonal
    -- to `b - a`, so `s₁ = s₂`!
    have hs_eq : s₁ = s₂ := by
      have hdiff : (s₁ - s₂) • (b - a) =
          t₁ • (D.vertex w₁ - D.vertex c) - t₂ • (D.vertex w₂ - D.vertex c) := by
        have h1 : segPt a b s₁ - D.vertex c = t₁ • (D.vertex w₁ - D.vertex c) := by
          rw [hst1, segPt_eq]; ring
        have h2 : segPt a b s₂ - D.vertex c = t₂ • (D.vertex w₂ - D.vertex c) := by
          rw [hst2, segPt_eq]; ring
        have h3 : (segPt a b s₁ - D.vertex c) - (segPt a b s₂ - D.vertex c) =
            (s₁ - s₂) • (b - a) := by
          rw [segPt_eq, segPt_eq, sub_smul]; ring
        rw [← h3, h1, h2]
      have h0 : dot2 (b - a) ((s₁ - s₂) • (b - a)) = 0 := by
        rw [hdiff, dot2_eq]
        rw [dot2_eq] at hdot1 hdot2
        simp only [Complex.sub_re, Complex.sub_im] at hdot1 hdot2
        simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        linear_combination t₁ * hdot1 - t₂ * hdot2
      rw [dot2_smul_right] at h0
      have hpos : 0 < dot2 (b - a) (b - a) := dot2_self_pos (sub_ne_zero.mpr hab.symm)
      nlinarith
    subst hs_eq
    have heq_pt : segPt (D.vertex c) (D.vertex w₁) t₁ = segPt (D.vertex c) (D.vertex w₂) t₂ :=
      hst1.symm.trans hst2
    -- Two distinct bend-free edges incident to `c` share an interior point: contradicts `D.IsRAC`!
    have hz1 : segPt (D.vertex c) (D.vertex w₁) t₁ ∈ routeInterior (D.route hc₁) :=
      (mem_routeInterior_iff_onOpenSeg_of_bends_zero D hc₁ hb₁ _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨t₁, ht₁, rfl⟩)
    have hz2 : segPt (D.vertex c) (D.vertex w₁) t₁ ∈ routeInterior (D.route hc₂) :=
      (mem_routeInterior_iff_onOpenSeg_of_bends_zero D hc₂ hb₂ _).mpr
        ((onOpenSeg_iff _ _ _).mpr ⟨t₂, ht₂, heq_pt.symm⟩)
    exact not_cross_shared_of_bends_zero hD hc₁ hc₂ hne hb₁ hb₂ hz1 hz2
  have hbf_symm : ∀ {w : V}, w ∈ T₀ → ∀ {c : V} (h : G.Adj c w), (D.route h).bends = 0 := by
    intro w hw c h
    have h0 := (hT₀ w hw).2.2 h.symm
    rw [D.route_symm h] at h0; simpa [Route.reverse] using h0
  let Au := T₀.filter fun w => SegRightAngleCrosses a b (D.vertex u) (D.vertex w)
  let Av := T₀.filter fun w => SegRightAngleCrosses a b (D.vertex v) (D.vertex w)
  have hAu : Au.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hxT, hxcr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyT, hycr⟩ := Finset.mem_filter.mp hy
    exact huniq_leg u x y (hT₀ x hxT).1 (hT₀ y hyT).1 (hbf_symm hxT _) (hbf_symm hyT _) hxcr hycr
  have hAv : Av.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hxT, hxcr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyT, hycr⟩ := Finset.mem_filter.mp hy
    exact huniq_leg v x y (hT₀ x hxT).2.1 (hT₀ y hyT).2.1 (hbf_symm hxT _) (hbf_symm hyT _)
      hxcr hycr
  have hsub : (T₀.filter fun w =>
      SegRightAngleCrosses a b (D.vertex u) (D.vertex w) ∨
      SegRightAngleCrosses a b (D.vertex v) (D.vertex w)) ⊆ Au ∪ Av := by
    intro w hw
    obtain ⟨hwT, hcr | hcr⟩ := Finset.mem_filter.mp hw
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwT, hcr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwT, hcr⟩)
  suffices h : (T₀.filter fun w =>
      SegRightAngleCrosses a b (D.vertex u) (D.vertex w) ∨
      SegRightAngleCrosses a b (D.vertex v) (D.vertex w)).card ≤ 2 by
    convert h
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le Au Av)).trans (by omega)

end Papers.arxiv_2308_10600
