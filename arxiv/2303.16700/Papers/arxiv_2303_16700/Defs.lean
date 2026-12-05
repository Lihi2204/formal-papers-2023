module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Geometry.Euclidean.CrescentConfiguration
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Join

/-!
# Spanning Cycles, Planar Orientations, and General / Convex Position

Core graph-theoretic and planar-geometric definitions for the formalization of
J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of segments in
$\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v1`).

## Main declarations

- **Spanning cycles on simple graphs**:
  - `HasSpanningCycle`: existence of a spanning cycle (`Walk.IsHamiltonianCycle`), requiring at
    least `3` vertices and excluding singleton graphs.
  - `hasSpanningCycle_iff_isHamiltonian_and_card_ne_one`,
    `hasSpanningCycle_iff_isHamiltonian_of_two_le_card`, `HasSpanningCycle.isHamiltonian`,
    `HasSpanningCycle.connected`, `HasSpanningCycle.three_le_card`,
    `not_hasSpanningCycle_of_card_lt_three`, `HasSpanningCycle.mono`, `hasSpanningCycle_iff_of_iso`.
- **Planar points, orientation determinants, and general / convex position**:
  - `mkPlanePoint`, `orientMatrix`, `orientDet`, `orientDet_four_point`, `orientDet_plucker`,
    `tripleOrientation`, `collinear_triple_iff_orientDet_eq_zero`.
  - `IsInGeneralPosition` (defined via `EuclideanSpace.InAffineGeneralPosition`),
    `isInGeneralPosition_iff_inAffineGeneralPosition`, `isInGeneralPosition_iff_not_collinear`,
    `isInGeneralPosition_iff_orientDet_ne_zero`, `IsInGeneralPosition.subset`.
  - `convexHullBoundary`, `boundaryPoints`, `IsInConvexPosition`,
    `IsInConvexPosition.boundaryPoints_eq`.

## Source correspondence

- Section 1 (`Hamiltonicity.tex`, lines 199–272):
  - Cycles of length at least $3$ and Hamiltonian graphs via spanning cycles (lines 233–242):
    `HasSpanningCycle`.
  - Orientation determinant $O(abc)$, general position, convex hull boundary $CH(P)$, boundary
    points $\overline{P} = P \cap CH(P)$, and convex position: `orientDet`, `tripleOrientation`,
    `IsInGeneralPosition`, `convexHullBoundary`, `boundaryPoints`, `IsInConvexPosition`,
    `IsInConvexPosition.boundaryPoints_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Spanning Cycles on Simple Graphs -/

section SpanningCycle

variable {V W : Type*}

/-- A simple graph `G` has a spanning cycle if there exists a vertex `v` and a walk `p : G.Walk v v`
that forms a Hamiltonian cycle (`Walk.IsHamiltonianCycle`), requiring at least `3` vertices and
excluding singleton graphs. -/
def HasSpanningCycle (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  ∃ v : V, ∃ p : G.Walk v v, p.IsHamiltonianCycle

/-- Definitional characterization of `HasSpanningCycle` under `DecidableEq`. -/
theorem hasSpanningCycle_def [DecidableEq V] (G : SimpleGraph V) :
    HasSpanningCycle G = (∃ v : V, ∃ p : G.Walk v v, p.IsHamiltonianCycle) := by
  unfold HasSpanningCycle
  congr!

/-- A walk that is a Hamiltonian cycle witnesses `HasSpanningCycle`. -/
theorem hasSpanningCycle_of_isHamiltonianCycle [DecidableEq V] {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsHamiltonianCycle) : HasSpanningCycle G := by
  rw [hasSpanningCycle_def]
  exact ⟨v, p, hp⟩

@[simp, grind =]
theorem hasSpanningCycle_iff_isHamiltonian_and_card_ne_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    HasSpanningCycle G ↔ G.IsHamiltonian ∧ Fintype.card V ≠ 1 := by
  rw [hasSpanningCycle_def]
  refine ⟨fun ⟨_, p, hp⟩ ↦ ⟨hp.isHamiltonian, ?_⟩, fun ⟨hG, hne⟩ ↦ hG hne⟩
  have hlen := hp.length_eq
  have hge := hp.isCycle.three_le_length
  omega

/-- On graphs with at least `2` vertices, `HasSpanningCycle` coincides with `IsHamiltonian`. -/
theorem hasSpanningCycle_iff_isHamiltonian_of_two_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : 2 ≤ Fintype.card V) :
    HasSpanningCycle G ↔ G.IsHamiltonian := by
  simp [show Fintype.card V ≠ 1 by omega]

/-- Every finite graph with a spanning cycle is Hamiltonian in Mathlib's convention. -/
theorem HasSpanningCycle.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : HasSpanningCycle G) : G.IsHamiltonian :=
  (hasSpanningCycle_iff_isHamiltonian_and_card_ne_one.mp h).1

/-- Every graph admitting a spanning cycle is connected. -/
theorem HasSpanningCycle.connected {G : SimpleGraph V} (h : HasSpanningCycle G) : G.Connected := by
  classical
  rw [hasSpanningCycle_def] at h
  rcases h with ⟨_, _, hp⟩
  exact hp.connected

/-- Every finite graph admitting a spanning cycle has at least `3` vertices. -/
theorem HasSpanningCycle.three_le_card [Fintype V] {G : SimpleGraph V}
    (h : HasSpanningCycle G) : 3 ≤ Fintype.card V := by
  classical
  rw [hasSpanningCycle_def] at h
  rcases h with ⟨_, p, hp⟩
  have hlen := hp.length_eq
  have hge := hp.isCycle.three_le_length
  omega

/-- No finite graph on fewer than `3` vertices has a spanning cycle. -/
theorem not_hasSpanningCycle_of_card_lt_three [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V < 3) : ¬ HasSpanningCycle G :=
  fun hG ↦ (not_le_of_gt h) hG.three_le_card

/-- Adding edges to a simple graph preserves the existence of a spanning cycle. -/
theorem HasSpanningCycle.mono {G H : SimpleGraph V} (hle : G ≤ H) (hG : HasSpanningCycle G) :
    HasSpanningCycle H := by
  classical
  rw [hasSpanningCycle_def] at hG ⊢
  rcases hG with ⟨v, p, hp⟩
  exact ⟨v, p.map (.ofLE hle), hp.map Function.bijective_id⟩

/-- Graph isomorphisms preserve and reflect the existence of spanning cycles. -/
theorem hasSpanningCycle_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasSpanningCycle G ↔ HasSpanningCycle H := by
  classical
  rw [hasSpanningCycle_def, hasSpanningCycle_def]
  refine ⟨fun ⟨v, p, hp⟩ ↦ ⟨e v, p.map e.toHom, hp.map e.bijective⟩,
    fun ⟨w, q, hq⟩ ↦ ⟨e.symm w, q.map e.symm.toHom, hq.map e.symm.bijective⟩⟩

end SpanningCycle

/-! ### 2. Planar Points, Orientation Determinants, and General / Convex Position -/

section PlanarOrientation

/-- Constructs a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def mkPlanePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `mkPlanePoint`. -/
theorem mkPlanePoint_def (x y : ℝ) : mkPlanePoint x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =]
theorem mkPlanePoint_apply_zero (x y : ℝ) : mkPlanePoint x y 0 = x := rfl

@[simp, grind =]
theorem mkPlanePoint_apply_one (x y : ℝ) : mkPlanePoint x y 1 = y := rfl

/-- Coordinatewise extensionality for points in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planePoint_ext {p q : EuclideanSpace ℝ (Fin 2)} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Homogeneous `3 × 3` orientation matrix associated with three planar points `a`, `b`, `c`. -/
def orientMatrix (a b c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, a 0, a 1], ![1, b 0, b 1], ![1, c 0, c 1]]

/-- Definitional unfolding of `orientMatrix`. -/
theorem orientMatrix_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientMatrix a b c = Matrix.of ![![1, a 0, a 1], ![1, b 0, b 1], ![1, c 0, c 1]] := rfl

/-- Signed planar orientation determinant `O(abc)` of an ordered triple of points `a`, `b`, `c`. -/
def orientDet (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (orientMatrix a b c).det

/-- Definitional unfolding of `orientDet`. -/
theorem orientDet_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet a b c = (orientMatrix a b c).det := rfl

@[simp, grind =]
theorem orientDet_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  rw [orientDet_def, orientMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The orientation determinant vanishes when the first two points coincide. -/
theorem orientDet_self_left (a b : EuclideanSpace ℝ (Fin 2)) : orientDet a a b = 0 := by simp

/-- The orientation determinant vanishes when the last two points coincide. -/
theorem orientDet_self_right (a b : EuclideanSpace ℝ (Fin 2)) : orientDet a b b = 0 := by
  simp only [orientDet_eq]; ring

/-- The orientation determinant vanishes when the first and third points coincide. -/
theorem orientDet_self_mid (a b : EuclideanSpace ℝ (Fin 2)) : orientDet a b a = 0 := by simp

/-- Swapping the first two arguments negates `orientDet`. -/
theorem orientDet_swap_left (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet b a c = -orientDet a b c := by
  simp only [orientDet_eq]; ring

/-- Swapping the last two arguments negates `orientDet`. -/
theorem orientDet_swap_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet a c b = -orientDet a b c := by
  simp only [orientDet_eq]; ring

/-- Cyclic permutation of arguments leaves `orientDet` invariant. -/
theorem orientDet_cycle (a b c : EuclideanSpace ℝ (Fin 2)) :
    orientDet b c a = orientDet a b c := by
  simp only [orientDet_eq]; ring

/-- Affine-combination linearity of `orientDet` in its third argument. -/
theorem orientDet_affineComb_right (a b u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orientDet a b ((1 - t) • u + t • v) = (1 - t) * orientDet a b u + t * orientDet a b v := by
  simp only [orientDet_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Every point on the closed segment `segment ℝ a b` has zero orientation determinant with `a` and
`b`. -/
theorem orientDet_eq_zero_of_mem_segment {a b z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ a b) : orientDet a b z = 0 := by
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, _, rfl⟩
  rw [orientDet_affineComb_right, orientDet_self_mid, orientDet_self_right]; ring

/-- Four-point affine signed-area identity comparing the two triangulations of a planar
quadrilateral `(p, p', q, r)`. -/
theorem orientDet_four_point (p p' q r : EuclideanSpace ℝ (Fin 2)) :
    orientDet p p' r + orientDet p' q r = orientDet p q r + orientDet p p' q := by
  simp only [orientDet_eq]; ring

/-- Five-point two-dimensional Grassmann–Plücker determinant identity with common pivot `p`. -/
theorem orientDet_plucker (p a b c d : EuclideanSpace ℝ (Fin 2)) :
    orientDet p a b * orientDet p c d - orientDet p a c * orientDet p b d +
      orientDet p a d * orientDet p b c = 0 := by
  simp only [orientDet_eq]; ring

/-- Discrete orientation sign (`-1`, `0`, or `1` in `SignType`) of an ordered planar triple
`(a, b, c)`. -/
noncomputable def tripleOrientation (a b c : EuclideanSpace ℝ (Fin 2)) : SignType :=
  let _ := Classical.decRel (· < · : ℝ → ℝ → Prop)
  SignType.sign (orientDet a b c)

/-- Definitional unfolding of `tripleOrientation`. -/
theorem tripleOrientation_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    tripleOrientation a b c =
      (let _ := Classical.decRel (· < · : ℝ → ℝ → Prop); SignType.sign (orientDet a b c)) := rfl

/-- Swapping the first two arguments negates `tripleOrientation`. -/
theorem tripleOrientation_swap_left (a b c : EuclideanSpace ℝ (Fin 2)) :
    tripleOrientation b a c = -tripleOrientation a b c := by
  rw [tripleOrientation_def, tripleOrientation_def, orientDet_swap_left, Left.sign_neg]

/-- Swapping the last two arguments negates `tripleOrientation`. -/
theorem tripleOrientation_swap_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    tripleOrientation a c b = -tripleOrientation a b c := by
  rw [tripleOrientation_def, tripleOrientation_def, orientDet_swap_right, Left.sign_neg]

/-- Cyclic permutation of arguments preserves `tripleOrientation`. -/
theorem tripleOrientation_cycle (a b c : EuclideanSpace ℝ (Fin 2)) :
    tripleOrientation b c a = tripleOrientation a b c := by
  rw [tripleOrientation_def, tripleOrientation_def, orientDet_cycle]

@[simp, grind =]
theorem tripleOrientation_eq_zero_iff {a b c : EuclideanSpace ℝ (Fin 2)} :
    tripleOrientation a b c = 0 ↔ orientDet a b c = 0 := by
  rw [tripleOrientation_def]; exact sign_eq_zero_iff

theorem tripleOrientation_eq_one_iff {a b c : EuclideanSpace ℝ (Fin 2)} :
    tripleOrientation a b c = 1 ↔ 0 < orientDet a b c := by
  rw [tripleOrientation_def]; exact sign_eq_one_iff

theorem tripleOrientation_eq_neg_one_iff {a b c : EuclideanSpace ℝ (Fin 2)} :
    tripleOrientation a b c = -1 ↔ orientDet a b c < 0 := by
  rw [tripleOrientation_def]; exact sign_eq_neg_one_iff

/-- Three planar points are collinear if and only if their orientation determinant vanishes. -/
theorem collinear_triple_iff_orientDet_eq_zero {a b c : EuclideanSpace ℝ (Fin 2)} :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔ orientDet a b c = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert a {b, c})] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
    obtain ⟨rc, hrc⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
    rw [vadd_eq_add] at hrb hrc
    subst hrb hrc
    simp only [orientDet_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · intro hdet
    by_cases hab : a = b
    · subst hab
      simpa [Set.insert_eq_of_mem (Set.mem_insert a {c})] using collinear_pair ℝ a c
    · rw [collinear_iff_of_mem (Set.mem_insert a {b, c})]
      refine ⟨b - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact ⟨0, by simp⟩
      · rw [hpb]; exact ⟨1, by simp⟩
      · rw [hpc]
        rw [orientDet_eq] at hdet
        by_cases h0 : b 0 - a 0 ≠ 0
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), planePoint_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]; ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h0]; linarith
        · push Not at h0
          have h1 : b 1 - a 1 ≠ 0 := fun h1 ↦
            hab (planePoint_ext (by linarith) (by linarith))
          have hc0 : c 0 - a 0 = 0 := by
            have hmul : (b 1 - a 1) * (c 0 - a 0) = 0 := by
              rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
              exact hdet
            exact (mul_eq_zero.mp hmul).resolve_left h1
          refine ⟨(c 1 - a 1) / (b 1 - a 1), planePoint_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            rw [h0, mul_zero, zero_add]; linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [h1]; ring

/-- A finite planar point set `P` is in general position if its underlying set lies in
`EuclideanSpace.InAffineGeneralPosition` (no three points in a proper affine subspace). -/
def IsInGeneralPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsInGeneralPosition`. -/
theorem isInGeneralPosition_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsInGeneralPosition P =
      EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Equivalence between `IsInGeneralPosition P` and `EuclideanSpace.InAffineGeneralPosition` on
`P`. -/
@[simp, grind =]
theorem isInGeneralPosition_iff_inAffineGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsInGeneralPosition P ↔
      EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

private lemma affineIndependent_coe_iff_not_collinear
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.card = 3) :
    AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) ↔
      ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcard : Fintype.card T = 2 + 1 := by simpa [Fintype.card_coe] using hT
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) hcard,
    collinear_iff_finrank_le_one (k := ℝ)]
  have hfin :
      Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin 2)))) =
        Module.finrank ℝ ↥(vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :=
    congrArg (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦
      Module.finrank ℝ ↥(vectorSpan ℝ S)) Subtype.range_coe
  rw [hfin]
  have hle2 : Module.finrank ℝ ↥(vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 2 := by
    simpa only [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))))
  omega

/-- Collinearity characterization of planar general position: `P` is in general position if and
only if no three distinct points of `P` are collinear. -/
theorem isInGeneralPosition_iff_not_collinear {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsInGeneralPosition P ↔
      ∀ ⦃a b c : EuclideanSpace ℝ (Fin 2)⦄, a ∈ P → b ∈ P → c ∈ P →
        a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [isInGeneralPosition_def, EuclideanSpace.inAffineGeneralPosition_iff_affineIndependent]
  constructor
  · intro h a b c ha hb hc hab hbc hac
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
    have hT_sub : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT_card : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hT_coe : (T : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
      simp [T]
    simpa [hT_coe] using (affineIndependent_coe_iff_not_collinear hT_card).mp (h T hT_sub hT_card)
  · intro h T hTP hT_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT_card
    have hT_coe : (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by simp
    have hmem : ∀ x ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))), x ∈ P := fun x hx ↦
      Finset.mem_coe.mp (hTP (hT_coe ▸ hx))
    refine (affineIndependent_coe_iff_not_collinear hT_card).mpr ?_
    rw [hT_coe]
    exact h (hmem a (Set.mem_insert a _)) (hmem b (Set.mem_insert_of_mem _ (Set.mem_insert b _)))
      (hmem c (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) hab hbc hac

/-- Determinant characterization of planar general position: `P` is in general position if and only
if `orientDet a b c ≠ 0` for every triple of pairwise distinct points `a, b, c ∈ P`. -/
theorem isInGeneralPosition_iff_orientDet_ne_zero {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsInGeneralPosition P ↔
      ∀ ⦃a b c : EuclideanSpace ℝ (Fin 2)⦄, a ∈ P → b ∈ P → c ∈ P →
        a ≠ b → b ≠ c → a ≠ c → orientDet a b c ≠ 0 := by
  simp_rw [isInGeneralPosition_iff_not_collinear, collinear_triple_iff_orientDet_eq_zero]

/-- Any subset of a planar point set in general position is also in general position. -/
theorem IsInGeneralPosition.subset {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsInGeneralPosition Q) (hPQ : P ⊆ Q) : IsInGeneralPosition P :=
  EuclideanSpace.InAffineGeneralPosition.subset hQ (Finset.coe_subset.mpr hPQ)

/-- Topological boundary `CH(P)` of the convex hull of a finite planar point set `P`. -/
def convexHullBoundary (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))

/-- Definitional unfolding of `convexHullBoundary`. -/
theorem convexHullBoundary_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    convexHullBoundary P = frontier (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) := rfl

/-- Subset `P ∩ CH(P)` of points of `P` lying on the boundary of the convex hull of `P`. -/
def boundaryPoints (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (P : Set (EuclideanSpace ℝ (Fin 2))) ∩ convexHullBoundary P

/-- Definitional unfolding of `boundaryPoints`. -/
theorem boundaryPoints_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    boundaryPoints P = (P : Set (EuclideanSpace ℝ (Fin 2))) ∩ convexHullBoundary P := rfl

@[simp, grind =]
theorem mem_boundaryPoints_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boundaryPoints P ↔ x ∈ P ∧ x ∈ convexHullBoundary P := Iff.rfl

/-- A finite planar point set `P` is in convex position if its elements are convex independent over
`ℝ`. -/
def IsInConvexPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ConvexIndependent ℝ (fun p : ↥P ↦ (p : EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsInConvexPosition`. -/
theorem isInConvexPosition_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsInConvexPosition P = ConvexIndependent ℝ (fun p : ↥P ↦ (p : EuclideanSpace ℝ (Fin 2))) := rfl

/-- Any subset of a finite planar point set in convex position is also in convex position. -/
theorem IsInConvexPosition.subset {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : IsInConvexPosition Q) (hPQ : P ⊆ Q) : IsInConvexPosition P :=
  hQ.mono (Finset.coe_subset.mpr hPQ)

/-- If a finite planar point set `P` is in convex position, then every point of `P` lies on the
boundary of `convexHull ℝ P`, i.e., `boundaryPoints P = P`. -/
theorem IsInConvexPosition.boundaryPoints_eq {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInConvexPosition P) :
    boundaryPoints P = (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Set.inter_eq_self_of_subset_left fun x hx ↦ ?_
  rw [convexHullBoundary_def, frontier, (P.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).closure_eq]
  refine ⟨subset_convexHull ℝ _ hx, fun hxint ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxint
  rcases hxint with ⟨ε, hε, hball⟩
  let v : EuclideanSpace ℝ (Fin 2) := mkPlanePoint (ε / 2) 0
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 : v 0 = 0 := by rw [hv0]; simp
    simp only [v, mkPlanePoint_apply_zero] at h0; linarith
  have hv_norm : ‖v‖ < ε := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, v, mkPlanePoint_apply_zero, mkPlanePoint_apply_one,
      Real.norm_eq_abs, sq_abs]
    have hsq : √((ε / 2) ^ 2 + 0 ^ 2) = ε / 2 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
    linarith
  have hminus : x - v ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    hball (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm)
  have hplus : x + v ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm)
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (P : Set (EuclideanSpace ℝ (Fin 2))) \ {x}
  have hP' : ConvexIndependent ℝ
      ((↑) : ↥(P : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) := hP
  have hxS : x ∉ convexHull ℝ S :=
    convexIndependent_set_iff_notMem_convexHull_sdiff.mp hP' x hx
  have hins : insert x S = (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hx)
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · have hset : (insert x ∅ : Set (EuclideanSpace ℝ (Fin 2))) = {x} := by ext; simp
    rw [← hins, hSempty, hset, convexHull_singleton, Set.mem_singleton_iff] at hplus
    exact hv_ne (by simpa using hplus)
  · rw [← hins, convexHull_insert hSne, convexJoin_singleton_left] at hminus hplus
    simp only [Set.mem_iUnion] at hminus hplus
    rcases hminus with ⟨y₁, hy₁, hseg₁⟩
    rcases hplus with ⟨y₂, hy₂, hseg₂⟩
    rw [segment_eq_image] at hseg₁ hseg₂
    rcases hseg₁ with ⟨a, ⟨ha0, _⟩, ha_eq⟩
    rcases hseg₂ with ⟨b, ⟨hb0, _⟩, hb_eq⟩
    have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le ha0 with rfl | hlt
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at ha_eq
        exact False.elim (hv_ne (sub_eq_self.mp ha_eq.symm))
      · exact hlt
    have hab_pos : 0 < a + b := by linarith
    have hsum : (a + b) • x = a • y₁ + b • y₂ := by
      have h1 := congrArg₂ (· + ·) ha_eq hb_eq
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) h1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hxmem : x ∈ segment ℝ y₁ y₂ := by
      rw [mem_segment_iff_div]
      refine ⟨a, b, ha0, hb0, hab_pos, ?_⟩
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hsum
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hab_pos.ne']; linarith
    exact hxS ((convex_convexHull ℝ S).segment_subset hy₁ hy₂ hxmem)

end PlanarOrientation

end Papers.arxiv_2303_16700
