module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kira Adaricheva, Arav Agarwal, and Na'ama Nevo, "Representation of convex geometries of convex
dimension 3 by spheres", arXiv:2308.07384, https://arxiv.org/abs/2308.07384. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07384.LexGeometry

/-!
# Kincses's Ellipsoid Theorem and Universal Ellipsoid Orders (`arXiv:2308.07384`, Section 4)

This module formalizes Section 4 (*Ellipsoid Orders*) of Kira Adaricheva, Arav Agarwal, and Na'ama
Nevo, *Representation of convex geometries of convex dimension 3 by spheres*
(`arXiv:2308.07384`, `main.tex`), proving unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Kincses's Ellipsoid Representation Theorem** (`\label{Kinc}`, citing Kincses, 2017): every
   finite convex geometry of convex dimension `t` can be represented in `ℝ^t` by ellipsoids that
   contain the closed unit ball `Metric.closedBall 0 1` and are contained in
   `Metric.closedBall 0 s` for any prescribed `s > 1` (hence arbitrarily close to the unit sphere);
2. **Ellipsoid Join-Irreducible Bridge**: if a finite convex geometry `(X, φ)` is represented by
   ellipsoids in `ℝ^k`, then its poset of join-irreducible closed sets is an ellipsoid order in
   `ℝ^k`; and
3. **Universal Ellipsoid-Order Theorem** (`Section 4`, Theorem 4.2): every finite partially ordered
   set `P` is an ellipsoid order — contrasting with the non-sphere-order posets of Section 3.

## Main declarations

- `kincses_ellipsoid_representation_close_to_sphere`: Theorem 4.1 with explicit unit-ball /
  radius-`s` sandwiching (`1 < s`).
- `Papers.arxiv_2308_07384.kincses_ellipsoid_representation_convexDim`: specialization to
  `t = φ.convexDim`.
- `Papers.arxiv_2308_07384.supIrred_isEllipsoidOrderIn_of_representedByEllipsoidsIn`: ellipsoid
  analogue of Proposition 2.18.
- `Papers.arxiv_2308_07384.supIrred_isEllipsoidOrder_of_representedByEllipsoids`: existential
  dimension form of the ellipsoid bridge.
- `Papers.arxiv_2308_07384.finite_poset_isEllipsoidOrder`: Theorem 4.2 (every finite poset is an
  ellipsoid order).
- `Papers.arxiv_2308_07384.lexClosureOperator_representedByEllipsoidsIn_three`: concrete contrast
  witness showing that for every `n ≥ 2`, the cyclic lexicographic convex geometry
  `lexClosureOperator n` of Section 3 is represented by ellipsoids in `ℝ³` arbitrarily close to the
  unit sphere, and every finite cube `CubePoset n` is an ellipsoid order.

## Source correspondence

Source: `main.tex` (`arXiv:2308.07384`), Section 4:
- Theorem 4.1 `\label{Kinc}` (`lines 524–530`):
  `Papers.arxiv_2308_07384.kincses_ellipsoid_representation_close_to_sphere`,
  `Papers.arxiv_2308_07384.kincses_ellipsoid_representation_convexDim`.
- Ellipsoid analogue of Proposition 2.18 `\label{bridge}` (`lines 535–536`):
  `Papers.arxiv_2308_07384.supIrred_isEllipsoidOrderIn_of_representedByEllipsoidsIn`,
  `Papers.arxiv_2308_07384.supIrred_isEllipsoidOrder_of_representedByEllipsoids`.
- Theorem 4.2 (`lines 537–545`): `Papers.arxiv_2308_07384.finite_poset_isEllipsoidOrder`,
  `Papers.arxiv_2308_07384.lexClosureOperator_representedByEllipsoidsIn_three`.

## Formalization notes

None in Section 4.
-/

public section

open Function Metric Set PaperLib

namespace Papers.arxiv_2308_07384

section EllipsoidOrders

/-- **Kincses's Ellipsoid Representation Theorem** (Kincses, 2017): for every finite convex geometry
`(X, φ)` with `φ.HasConvexDimAtMost t` and every radius bound `1 < s`, there exists an injective
family `E : X → Set (EuclideanSpace ℝ (Fin t))` of ellipsoids such that every `E x` satisfies
`closedBall 0 1 ⊆ E x ⊆ closedBall 0 s` and `φ = Convex.shapeHull E`. -/
theorem kincses_ellipsoid_representation_close_to_sphere {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry) {t : ℕ}
    (ht : φ.HasConvexDimAtMost t) {s : ℝ} (hs : 1 < s) :
    ∃ E : X → Set (EuclideanSpace ℝ (Fin t)),
      Injective E ∧
      (∀ x, Convex.IsEllipsoid (E x)) ∧
      (∀ x, closedBall (0 : EuclideanSpace ℝ (Fin t)) 1 ⊆ E x ∧
            E x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin t)) s) ∧
      φ = Convex.shapeHull E :=
  hφ.exists_ellipsoids_close_to_unitBall ht hs

/-- Specialization of **Kincses's Ellipsoid Theorem** (Kincses, 2017) at `t = φ.convexDim`: every
finite convex geometry `(X, φ)` is represented in `ℝ^(φ.convexDim)` by ellipsoids sandwiched
between `closedBall 0 1` and `closedBall 0 s` for any `1 < s`. -/
theorem kincses_ellipsoid_representation_convexDim {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry) {s : ℝ} (hs : 1 < s) :
    ∃ E : X → Set (EuclideanSpace ℝ (Fin φ.convexDim)),
      Injective E ∧
      (∀ x, Convex.IsEllipsoid (E x)) ∧
      (∀ x, closedBall (0 : EuclideanSpace ℝ (Fin φ.convexDim)) 1 ⊆ E x ∧
            E x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin φ.convexDim)) s) ∧
      φ = Convex.shapeHull E :=
  hφ.exists_ellipsoids_close_to_unitBall hφ.hasConvexDimAtMost_convexDim hs

/-- **Ellipsoid-Representation Bridge in Fixed Dimension**: if a finite convex geometry `(X, φ)` is
represented by ellipsoids in `ℝ^k`, then its poset `{S : φ.Closeds // SupIrred S}` of
join-irreducible closed sets is an ellipsoid order in `ℝ^k`. -/
theorem supIrred_isEllipsoidOrderIn_of_representedByEllipsoidsIn {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry) {k : ℕ}
    (hrep : φ.IsRepresentedByEllipsoidsIn k) :
    Order.IsEllipsoidOrderIn k {S : φ.Closeds // SupIrred S} :=
  hφ.isEllipsoidOrderIn_supIrred_of_ellipsoids hrep

/-- **Ellipsoid-Representation Bridge**: if a finite convex geometry `(X, φ)` is represented by
ellipsoids in some `ℝ^k` (`k ≥ 1`), then its poset of join-irreducible closed sets is an ellipsoid
order. -/
theorem supIrred_isEllipsoidOrder_of_representedByEllipsoids {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry)
    (hrep : φ.IsRepresentedByEllipsoids) :
    Order.IsEllipsoidOrder {S : φ.Closeds // SupIrred S} :=
  hφ.isEllipsoidOrder_supIrred_of_ellipsoids hrep

/-- **Universal Ellipsoid-Order Theorem for Finite Posets** (Adaricheva, Agarwal, and Nevo, 2023):
every finite partially ordered set `P` is an ellipsoid order (proved unconditionally in Lean with
standard axioms). -/
theorem finite_poset_isEllipsoidOrder (P : Type*) [PartialOrder P] [Finite P] :
    Order.IsEllipsoidOrder P :=
  Order.isEllipsoidOrder_of_finite P

/-- Concrete intended-domain witness contrasting sphere and ellipsoid representations: for every
`n ≥ 2` and every `1 < s`, the cyclic lexicographic convex geometry
`(CubePoset n, lexClosureOperator n)` has exact convex dimension `3`, is represented in `ℝ³` by
ellipsoids sandwiched between the unit ball and the ball of radius `s`, and realizes `CubePoset n`
as an ellipsoid order in `ℝ³` — even when `n` exceeds the Felsner–Fishburn–Trotter threshold where
sphere representation fails in every dimension. -/
theorem lexClosureOperator_representedByEllipsoidsIn_three {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : 1 < s) :
    (lexClosureOperator n).convexDim = 3 ∧
      (∃ E : CubePoset n → Set (EuclideanSpace ℝ (Fin 3)),
        Injective E ∧
        (∀ x, Convex.IsEllipsoid (E x)) ∧
        (∀ x, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ E x ∧
              E x ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) s) ∧
        lexClosureOperator n = Convex.shapeHull E) ∧
      Order.IsEllipsoidOrderIn 3 (CubePoset n) := by
  have hCG := isConvexGeometry_lexClosureOperator n
  have hcdim := convexDim_lexClosureOperator hn
  obtain ⟨E, hinj, hell, hsand, hEq⟩ := kincses_ellipsoid_representation_close_to_sphere hCG
    (hasConvexDimAtMost_three_lexClosureOperator n) hs
  have hrep3 : (lexClosureOperator n).IsRepresentedByEllipsoidsIn 3 := ⟨E, hinj, hell, hEq⟩
  have hji : Order.IsEllipsoidOrderIn 3 {S : (lexClosureOperator n).Closeds // SupIrred S} :=
    supIrred_isEllipsoidOrderIn_of_representedByEllipsoidsIn hCG hrep3
  exact ⟨hcdim, ⟨E, hinj, hell, hsand, hEq⟩,
    (PaperLib.OrderIso.isEllipsoidOrderIn_iff (lexSupIrredOrderIso n)).mpr hji⟩

end EllipsoidOrders

end Papers.arxiv_2308_07384
