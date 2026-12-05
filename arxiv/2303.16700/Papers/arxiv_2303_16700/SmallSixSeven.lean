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

public import Papers.arxiv_2303_16700.ConvexOrderType
public import Papers.arxiv_2303_16700.SignTreeSoundness

/-!
# Hamiltonicity of Segment Disjointness Graphs for Six and Seven Points

This module proves that the edge disjointness graph $D(P)$ (`segmentDisjointnessGraph P`) of a
finite planar point set $P \subset \mathbb{R}^2$ in general position admits a spanning cycle (and
is Hamiltonian) whenever:

- $|P| = 6$ and $P \not\sim C_6$ (equivalently, $P$ is not in convex position), or
- $|P| = 7$ (across both convex and non-convex configurations).

Using counterclockwise radial sorting (`radialOrderEquiv`), radial reflection symmetry
(`radialReflect`), the consecutive-turn characterization of convex position
(`isInConvexPosition_iff_consecutive_orientDet_radial_pos`), and universal `PlanarSignTree`
soundness (`hasSpanningCycle_of_evalPlanarSignTree_radial` and
`hasSpanningCycle_of_evalPlanarSignTree_radialReflect`), the $|P| = 6$ non-convex regime splits into
two orientation-sign decision trees of $67$ and $37$ nodes, while $|P| = 7$ splits into a $1$-node
convex cycle certificate and two non-convex decision trees of $371$ and $157$ nodes.

## Main declarations

- **Hamiltonicity for non-convex $6$-point sets**:
  - `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_six_not_convex`.
  - `hasSpanningCycle_segmentDisjointnessGraph_of_not_sameOrientedOrderType`,
    `isHamiltonian_segmentDisjointnessGraph_of_not_sameOrientedOrderType`.
  - `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_six`.
- **Hamiltonicity for $7$-point sets**:
  - `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven_of_convex`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_seven`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450):
  - $|P| = 6$ with $P \not\sim C_6$:
    `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_six_not_convex`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_not_sameOrientedOrderType`,
    `isHamiltonian_segmentDisjointnessGraph_of_not_sameOrientedOrderType`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_six`.
  - $|P| = 7$:
    `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven_of_convex`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven`,
    `isHamiltonian_segmentDisjointnessGraph_of_card_eq_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Shared Radial Orientation and Reflected Context Helpers -/

section RadialSignContextHelpers

private lemma orientDet_radial_ne_zero {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hP : IsInGeneralPosition P) (hn : P.card = n) (hn3 : 3 ≤ n)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c < n) :
    orientDet (radialOrderEquiv hP hn hn3 ⟨a, Nat.lt_trans hab (Nat.lt_trans hbc hcn)⟩)
      (radialOrderEquiv hP hn hn3 ⟨b, Nat.lt_trans hbc hcn⟩)
      (radialOrderEquiv hP hn hn3 ⟨c, hcn⟩) ≠ 0 := by
  let p := radialOrderEquiv hP hn hn3
  have hne : ∀ {u v : Fin n}, u < v → (p u).1 ≠ (p v).1 :=
    fun huv h ↦ huv.ne (p.injective (Subtype.ext h))
  exact isInGeneralPosition_iff_orientDet_ne_zero.mp hP
    (p ⟨a, Nat.lt_trans hab (Nat.lt_trans hbc hcn)⟩).2
    (p ⟨b, Nat.lt_trans hbc hcn⟩).2 (p ⟨c, hcn⟩).2
    (hne (Fin.mk_lt_mk.mpr hab)) (hne (Fin.mk_lt_mk.mpr hbc))
    (hne (Fin.mk_lt_mk.mpr (Nat.lt_trans hab hbc)))

private lemma neg_one_mul_orientDet_radialReflect_eq
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} (p : Fin n ≃ ↥P)
    {a b c : ℕ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    (-1 : ℝ) *
        orientDet (radialReflect p ⟨a, Nat.lt_trans hab (Nat.lt_trans hbc hcn)⟩)
          (radialReflect p ⟨b, Nat.lt_trans hbc hcn⟩) (radialReflect p ⟨c, hcn⟩) =
      orientDet (p ⟨n - c, by omega⟩) (p ⟨n - b, by omega⟩) (p ⟨n - a, by omega⟩) := by
  have hperm : ∀ (x : ℕ) (hx0 : 0 < x) (hxn : x < n),
      radialReflectPerm n ⟨x, hxn⟩ = ⟨n - x, by omega⟩ := fun x hx0 hxn ↦
    Fin.ext (radialReflectPerm_val_of_pos (n := n) (i := ⟨x, hxn⟩) hx0)
  rw [radialReflect_apply, radialReflect_apply, radialReflect_apply,
    neg_mul_orientDet_radialReflect (fun i ↦ (p i).1),
    hperm c (by omega) hcn,
    hperm b (by omega) (Nat.lt_trans hbc hcn),
    hperm a ha0 (Nat.lt_trans hab (Nat.lt_trans hbc hcn))]

private lemma signCtxHolds_single_false_radial {n : ℕ} (hn4 : 4 ≤ n)
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h123 : orientDet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) < 0) :
    SignCtxHolds 1 p [(1, 2, 3, false)] := by
  rw [signCtxHolds_cons]
  exact ⟨fun _ _ _ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h123,
    signCtxHolds_nil 1 p⟩

private lemma signCtxHolds_single_false_radialReflect
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} (hn4 : 4 ≤ n) (p : Fin n ≃ ↥P)
    (hlast : orientDet (p ⟨n - 3, by omega⟩) (p ⟨n - 2, by omega⟩) (p ⟨n - 1, by omega⟩) < 0) :
    SignCtxHolds (-1) (fun i ↦ (radialReflect p i : EuclideanSpace ℝ (Fin 2)))
      [(1, 2, 3, false)] := by
  rw [signCtxHolds_cons]
  refine ⟨fun ha hb hc ↦ ?_, signCtxHolds_nil (-1) _⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [neg_one_mul_orientDet_radialReflect_eq p (by omega) ha hb hc]
  exact hlast

private lemma signCtxHolds_triple_caseB_radial {n : ℕ} (hn6 : 6 ≤ n)
    {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h123 : 0 < orientDet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩))
    (hlast : 0 < orientDet (p ⟨n - 3, by omega⟩) (p ⟨n - 2, by omega⟩) (p ⟨n - 1, by omega⟩))
    (h234 : orientDet (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) < 0) :
    SignCtxHolds 1 p [(1, 2, 3, true), (n - 3, n - 2, n - 1, true), (2, 3, 4, false)] := by
  rw [signCtxHolds_cons, signCtxHolds_cons, signCtxHolds_cons]
  refine ⟨fun _ _ _ ↦ by simpa only [↓reduceIte, one_mul] using h123,
    ⟨fun _ _ _ ↦ by simpa only [↓reduceIte, one_mul] using hlast,
      ⟨fun _ _ _ ↦ by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h234,
        signCtxHolds_nil 1 p⟩⟩⟩

private lemma signCtxHolds_triple_caseB_seven_radialReflect
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (p : Fin 7 ≃ ↥P)
    (h123 : 0 < orientDet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩))
    (h456 : 0 < orientDet (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) (p ⟨6, by omega⟩))
    (h345 : orientDet (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) < 0) :
    SignCtxHolds (-1) (fun i ↦ (radialReflect p i : EuclideanSpace ℝ (Fin 2)))
      [(1, 2, 3, true), (4, 5, 6, true), (2, 3, 4, false)] := by
  rw [signCtxHolds_cons, signCtxHolds_cons, signCtxHolds_cons]
  refine ⟨fun ha hb hc ↦ ?_, ⟨fun ha hb hc ↦ ?_, ⟨fun ha hb hc ↦ ?_, signCtxHolds_nil (-1) _⟩⟩⟩
  · simp only [↓reduceIte, neg_one_mul_orientDet_radialReflect_eq p (by omega) ha hb hc]
    exact h456
  · simp only [↓reduceIte, neg_one_mul_orientDet_radialReflect_eq p (by omega) ha hb hc]
    exact h123
  · simp only [Bool.false_eq_true, ↓reduceIte,
      neg_one_mul_orientDet_radialReflect_eq p (by omega) ha hb hc]
    exact h345

private def positiveTripleList (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a ↦
    (List.range n).flatMap fun b ↦
      (List.range n).filterMap fun c ↦
        if 0 < a && a < b && b < c then some (a, b, c) else none

private def convexSignCtx (n : ℕ) : List (ℕ × ℕ × ℕ × Bool) :=
  (positiveTripleList n).map fun (a, b, c) ↦ (a, b, c, true)

private lemma signCtxHolds_convexSignCtx {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hpos : ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < orientDet (p i) (p j) (p k)) :
    SignCtxHolds 1 p (convexSignCtx n) := by
  intro a b c val hmem ha hb hc
  rcases List.mem_map.mp hmem with ⟨⟨_, _, _⟩, _, heq⟩
  cases heq
  simpa only [↓reduceIte, one_mul] using hpos (Fin.lt_def.mpr ha) (Fin.lt_def.mpr hb)

end RadialSignContextHelpers

/-! ### 2. Hamiltonicity for Non-Convex Six-Point Sets -/

section CardSix

private def treeSixCaseA : PlanarSignTree :=
  (.branch 1 3 4 (.branch 2 3 4 (.branch 2 4 5 (.branch 2 3 5 (.branch 1 2 5 (.branch 1 3 5
  (.branch 1 4 5 (.branch 1 2 4 (.cycle [0, 11, 12, 8, 10, 4, 7, 9, 3, 6, 1, 13, 5, 2, 14])
  (.cycle [0, 13, 1, 7, 11, 12, 8, 10, 4, 6, 3, 5, 2, 14, 9])) (.plucker 5 0 1 2 4))
  (.plucker 1 0 2 3 5)) (.branch 1 2 4 (.plucker 2 0 1 4 5) (.branch 1 4 5 (.branch 1 3 5
  (.cycle [0, 10, 4, 7, 11, 6, 3, 9, 14, 2, 5, 13, 1, 8, 12]) (.plucker 1 0 3 4 5))
  (.cycle [0, 9, 3, 8, 10, 6, 11, 7, 4, 12, 1, 13, 5, 2, 14])))) (.plucker 2 0 3 4 5))
  (.branch 3 4 5 (.plucker 4 0 2 3 5) (.branch 1 3 5 (.branch 2 3 5 (.branch 1 2 5
  (.branch 1 2 4 (.branch 1 4 5 (.cycle [0, 11, 7, 9, 8, 10, 4, 12, 1, 6, 3, 13, 5, 2, 14])
  (.cycle [0, 10, 13, 1, 12, 4, 7, 11, 6, 14, 2, 5, 3, 8, 9])) (.plucker 2 0 1 4 5))
  (.branch 1 4 5 (.plucker 5 0 1 2 4)
  (.cycle [0, 11, 3, 8, 10, 6, 1, 12, 4, 7, 13, 5, 2, 14, 9]))) (.plucker 3 0 1 2 5))
  (.branch 1 2 5 (.plucker 1 0 2 3 5) (.branch 1 4 5 (.plucker 1 0 3 4 5)
  (.cycle [0, 11, 3, 9, 8, 2, 14, 1, 6, 10, 13, 7, 4, 5, 12])))))) (.plucker 3 0 1 2 4))
  (.branch 1 2 4 (.plucker 1 0 2 3 4) (.branch 1 4 5 (.branch 2 4 5 (.branch 3 4 5
  (.branch 1 3 5 (.branch 2 3 5 (.branch 1 2 5
  (.cycle [0, 10, 8, 9, 3, 6, 11, 12, 4, 5, 2, 14, 1, 7, 13])
  (.cycle [0, 10, 4, 9, 3, 6, 11, 7, 2, 14, 5, 13, 1, 8, 12])) (.plucker 3 0 1 2 5))
  (.branch 1 2 5 (.plucker 1 0 2 3 5)
  (.cycle [0, 10, 4, 12, 5, 3, 9, 8, 2, 14, 6, 1, 13, 7, 11]))) (.plucker 4 0 1 3 5))
  (.plucker 4 0 1 2 5)) (.branch 1 2 5 (.plucker 1 0 2 4 5) (.branch 1 3 5 (.plucker 1 0 3 4 5)
  (.branch 2 3 4 (.branch 2 4 5 (.cycle [0, 11, 7, 2, 14, 1, 13, 5, 12, 4, 6, 10, 8, 3, 9])
  (.cycle [0, 11, 3, 9, 7, 2, 8, 10, 13, 1, 6, 14, 5, 4, 12])) (.branch 2 4 5
  (.cycle [0, 11, 7, 9, 3, 6, 4, 10, 13, 1, 8, 12, 5, 2, 14])
  (.cycle [0, 11, 3, 6, 14, 1, 13, 5, 12, 4, 7, 9, 8, 2, 10]))))))))

private lemma eval_treeSixCaseA :
    evalPlanarSignTree 6 (allIndexPairs 6) [(1, 2, 3, false)] treeSixCaseA = true := rfl

private def treeSixCaseB : PlanarSignTree :=
  (.branch 1 3 5 (.branch 1 2 5 (.branch 1 4 5 (.branch 1 3 4 (.branch 1 2 4 (.branch 2 3 5
  (.branch 2 4 5 (.cycle [0, 11, 12, 1, 13, 5, 3, 6, 4, 7, 9, 8, 10, 2, 14])
  (.plucker 2 0 3 4 5)) (.cycle [0, 11, 2, 10, 8, 12, 1, 13, 5, 3, 6, 4, 7, 9, 14]))
  (.plucker 1 0 2 3 4)) (.branch 1 2 4 (.branch 2 3 5 (.branch 2 4 5
  (.cycle [0, 11, 12, 1, 13, 7, 2, 5, 3, 6, 4, 10, 8, 9, 14]) (.plucker 2 0 3 4 5))
  (.cycle [0, 11, 2, 7, 13, 1, 12, 8, 10, 4, 5, 3, 6, 14, 9]))
  (.cycle [0, 11, 7, 13, 1, 14, 2, 5, 3, 6, 10, 4, 9, 8, 12]))) (.plucker 5 0 1 3 4))
  (.plucker 1 0 2 3 5)) (.branch 2 3 5 (.plucker 3 0 1 2 5) (.branch 1 3 4 (.plucker 3 0 1 4 5)
  (.branch 1 2 4 (.branch 1 4 5 (.branch 1 2 5
  (.cycle [0, 11, 6, 3, 9, 14, 1, 12, 4, 5, 13, 7, 2, 8, 10]) (.plucker 1 0 2 4 5))
  (.cycle [0, 9, 3, 8, 12, 1, 14, 6, 11, 2, 5, 4, 7, 13, 10])) (.branch 1 4 5 (.branch 2 4 5
  (.branch 1 2 5 (.cycle [0, 11, 6, 3, 9, 14, 1, 12, 4, 5, 13, 7, 2, 8, 10])
  (.cycle [0, 11, 6, 3, 9, 8, 1, 12, 4, 7, 13, 10, 2, 5, 14])) (.plucker 4 0 1 2 5))
  (.cycle [0, 11, 6, 3, 8, 12, 1, 14, 9, 4, 5, 2, 7, 13, 10]))))))

private lemma eval_treeSixCaseB :
    evalPlanarSignTree 6 (allIndexPairs 6) [(1, 2, 3, true), (3, 4, 5, true), (2, 3, 4, false)]
      treeSixCaseB = true := rfl

/-- For every planar point set `P` in general position with `P.card = 6` that is not in convex
position, the edge disjointness graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotConv : ¬ IsInConvexPosition P) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  have hn3 : 3 ≤ 6 := by omega
  let p := radialOrderEquiv hP hcard hn3
  have h123_ne : orientDet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) ≠ 0 :=
    orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne h123_ne with h123_neg | h123_pos
  · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard hn3
      (signCtxHolds_single_false_radial (by omega) h123_neg) eval_treeSixCaseA
  · have h345_ne : orientDet (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) ≠ 0 :=
      orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne h345_ne with h345_neg | h345_pos
    · exact hasSpanningCycle_of_evalPlanarSignTree_radialReflect hP hcard hn3
        (signCtxHolds_single_false_radialReflect (by omega) p h345_neg) eval_treeSixCaseA
    · have h234_ne : orientDet (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) ≠ 0 :=
        orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
      rcases lt_or_gt_of_ne h234_ne with h234_neg | h234_pos
      · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard hn3
          (signCtxHolds_triple_caseB_radial (by omega) h123_pos h345_pos h234_neg) eval_treeSixCaseB
      · exfalso
        refine hnotConv
          ((isInConvexPosition_iff_consecutive_orientDet_radial_pos hP hcard hn3).mpr ?_)
        intro i hi hi1
        have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi_cases with rfl | rfl | rfl
        · exact h123_pos
        · exact h234_pos
        · exact h345_pos

/-- For every planar point set `P` in general position with `P.card = 6` that is not in convex
position, the edge disjointness graph `segmentDisjointnessGraph P` is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_card_eq_six_not_convex
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotConv : ¬ IsInConvexPosition P) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex
    hP hcard hnotConv).isHamiltonian

/-- For every planar point set `P` in general position with `P.card = 6` not having the same
oriented order type as `convexHexagon`, `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_not_sameOrientedOrderType
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotC6 : ¬ SameOrientedOrderType P convexHexagon) :
    HasSpanningCycle (segmentDisjointnessGraph P) :=
  hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex hP hcard
    (fun hconv ↦ hnotC6 ((sameOrientedOrderType_convexHexagon_iff hP).mpr ⟨hcard, hconv⟩))

/-- For every planar point set `P` in general position with `P.card = 6` not having the same
oriented order type as `convexHexagon`, `segmentDisjointnessGraph P` is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_not_sameOrientedOrderType
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotC6 : ¬ SameOrientedOrderType P convexHexagon) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_not_sameOrientedOrderType
    hP hcard hnotC6).isHamiltonian

/-- For every planar point set `P` in general position with `P.card = 6` and
`¬ SameOrderType P convexHexagon`, the edge disjointness graph `segmentDisjointnessGraph P`
contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotC6 : ¬ SameOrderType P convexHexagon) :
    HasSpanningCycle (segmentDisjointnessGraph P) :=
  hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_not_convex hP hcard
    (fun hconv ↦ hnotC6 ((sameOrderType_convexHexagon_iff hP).mpr ⟨hcard, hconv⟩))

/-- For every planar point set `P` in general position with `P.card = 6` and
`¬ SameOrderType P convexHexagon`, the edge disjointness graph `segmentDisjointnessGraph P`
is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_card_eq_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hnotC6 : ¬ SameOrderType P convexHexagon) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six hP hcard hnotC6).isHamiltonian

end CardSix

/-! ### 3. Hamiltonicity for Seven-Point Sets -/

section CardSeven

private def treeSevenConvex : PlanarSignTree :=
  (.cycle [0, 13, 10, 12, 9, 15, 14, 16, 1, 17, 18, 2, 19, 6, 3, 7, 4, 8, 5, 11, 20])

private lemma eval_treeSevenConvex :
    evalPlanarSignTree 7 (allIndexPairs 7) (convexSignCtx 7) treeSevenConvex = true := rfl

/-- For every planar point set `P` in general and convex position with `P.card = 7`, the edge
disjointness graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven_of_convex
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 7) (hconv : IsInConvexPosition P) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  have hn3 : 3 ≤ 7 := by omega
  have hpos := (isInConvexPosition_iff_forall_orientDet_radial_pos hP hcard hn3).mp hconv
  exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard hn3
    (signCtxHolds_convexSignCtx hpos) eval_treeSevenConvex

private def treeSevenCaseA : PlanarSignTree :=
  (.branch 1 3 5 (.branch 2 3 5 (.branch 2 5 6 (.branch 2 3 6 (.branch 1 2 6 (.branch 1 3 6
  (.branch 1 5 6 (.branch 3 4 6 (.branch 1 4 6 (.branch 2 4 6 (.branch 4 5 6 (.branch 3 5 6
  (.branch 1 2 5
  (.cycle [0, 13, 10, 12, 4, 8, 5, 9, 11, 3, 7, 14, 15, 20, 2, 18, 17, 1, 16, 6, 19])
  (.cycle [0, 13, 10, 12, 4, 8, 5, 9, 14, 15, 1, 16, 6, 17, 18, 2, 19, 7, 3, 11, 20]))
  (.plucker 6 0 3 4 5)) (.branch 1 4 5
  (.cycle [0, 17, 1, 18, 2, 20, 8, 4, 12, 10, 11, 3, 6, 16, 14, 15, 9, 5, 7, 13, 19])
  (.plucker 4 0 1 5 6))) (.plucker 6 0 2 3 4)) (.plucker 6 0 1 3 4)) (.branch 1 3 4
  (.branch 2 3 4 (.branch 1 4 5
  (.cycle [0, 14, 16, 10, 13, 5, 9, 15, 1, 18, 2, 19, 11, 20, 3, 6, 17, 8, 4, 7, 12])
  (.cycle [0, 14, 16, 10, 13, 5, 8, 17, 12, 4, 15, 6, 2, 18, 1, 7, 19, 9, 3, 11, 20]))
  (.plucker 3 0 1 2 4)) (.plucker 3 0 1 4 6))) (.plucker 6 0 1 2 5)) (.plucker 1 0 2 3 6))
  (.branch 1 2 5 (.plucker 2 0 1 5 6) (.branch 1 4 6 (.branch 1 2 4 (.plucker 1 0 2 4 6)
  (.branch 2 4 6 (.branch 3 5 6 (.branch 1 3 6 (.branch 1 5 6 (.branch 3 4 5 (.branch 3 4 6
  (.cycle [0, 12, 4, 8, 14, 9, 5, 13, 7, 3, 11, 19, 2, 20, 15, 6, 16, 10, 1, 17, 18])
  (.plucker 3 0 4 5 6))
  (.cycle [0, 13, 7, 3, 11, 20, 2, 19, 6, 17, 1, 9, 14, 18, 10, 15, 4, 8, 5, 12, 16]))
  (.plucker 5 0 1 3 6)) (.plucker 3 0 1 5 6)) (.branch 1 5 6 (.branch 1 3 6
  (.cycle [0, 12, 4, 8, 14, 9, 17, 13, 7, 3, 11, 20, 2, 19, 1, 10, 15, 5, 16, 6, 18])
  (.plucker 1 0 3 5 6)) (.branch 1 4 5
  (.cycle [0, 12, 4, 10, 13, 17, 9, 19, 2, 18, 14, 8, 1, 15, 5, 16, 6, 3, 7, 20, 11])
  (.plucker 1 0 4 5 6)))) (.plucker 4 0 1 2 6))) (.branch 2 4 5 (.branch 1 2 4
  (.plucker 2 0 1 4 5) (.branch 2 4 6
  (.cycle [0, 17, 1, 9, 14, 16, 5, 8, 13, 7, 3, 10, 12, 20, 11, 4, 15, 6, 18, 2, 19])
  (.plucker 2 0 4 5 6))) (.branch 2 3 4
  (.cycle [0, 17, 6, 2, 18, 11, 19, 13, 7, 3, 20, 1, 10, 12, 16, 14, 9, 5, 8, 4, 15])
  (.plucker 2 0 3 4 5)))))) (.plucker 2 0 3 5 6)) (.branch 3 5 6 (.plucker 5 0 2 3 6)
  (.branch 3 4 5 (.branch 1 4 5 (.branch 2 4 5 (.branch 4 5 6 (.plucker 5 0 2 4 6)
  (.branch 1 3 4 (.branch 2 3 4 (.branch 1 4 6 (.branch 1 3 6 (.branch 2 3 6 (.branch 1 2 4
  (.branch 1 2 5 (.branch 1 2 6
  (.cycle [0, 14, 9, 17, 13, 15, 10, 12, 4, 8, 5, 16, 1, 7, 3, 11, 18, 2, 19, 6, 20])
  (.plucker 1 0 2 4 6)) (.plucker 1 0 2 4 5)) (.branch 2 4 6 (.branch 1 2 6
  (.cycle [0, 16, 1, 17, 9, 14, 8, 13, 15, 10, 12, 4, 19, 2, 6, 3, 20, 7, 5, 11, 18])
  (.cycle [0, 12, 20, 2, 18, 11, 3, 6, 16, 5, 9, 17, 13, 8, 14, 4, 7, 19, 1, 10, 15]))
  (.plucker 4 0 1 2 6))) (.plucker 3 0 1 2 6)) (.plucker 1 0 3 4 6)) (.branch 1 5 6
  (.plucker 1 0 4 5 6)
  (.cycle [0, 14, 4, 10, 3, 11, 18, 2, 6, 16, 19, 9, 17, 8, 5, 12, 7, 13, 15, 1, 20])))
  (.plucker 3 0 1 2 4)) (.branch 1 2 4 (.plucker 1 0 2 3 4) (.branch 1 4 6 (.branch 2 4 6
  (.branch 3 4 6 (.branch 1 3 6 (.branch 2 3 6 (.branch 1 2 6
  (.cycle [0, 12, 10, 11, 3, 20, 2, 18, 1, 16, 6, 17, 8, 4, 14, 7, 19, 9, 5, 13, 15])
  (.cycle [0, 12, 20, 3, 11, 18, 2, 6, 16, 5, 9, 17, 8, 13, 19, 1, 10, 15, 4, 7, 14]))
  (.plucker 3 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 3 6)
  (.cycle [0, 14, 4, 12, 20, 3, 7, 13, 17, 8, 2, 10, 11, 18, 1, 15, 9, 5, 6, 16, 19])))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.cycle [0, 14, 4, 12, 10, 3, 7, 13, 17, 1, 19, 16, 8, 2, 20, 11, 18, 6, 5, 9, 15]))))))
  (.plucker 5 0 2 3 4)) (.plucker 5 0 1 3 4)) (.branch 1 3 4 (.branch 2 3 4 (.branch 3 4 6
  (.plucker 3 0 4 5 6) (.branch 1 4 5 (.branch 1 2 4 (.branch 1 2 5 (.branch 1 4 6
  (.branch 1 2 6 (.branch 1 3 6
  (.cycle [0, 13, 17, 3, 16, 8, 4, 14, 9, 12, 10, 11, 5, 15, 1, 7, 18, 2, 19, 6, 20])
  (.plucker 1 0 2 3 6)) (.plucker 1 0 2 4 6)) (.branch 1 5 6 (.plucker 1 0 4 5 6)
  (.cycle [0, 13, 17, 8, 14, 9, 19, 2, 18, 10, 3, 11, 4, 12, 7, 1, 16, 5, 6, 15, 20])))
  (.plucker 1 0 2 4 5)) (.branch 2 4 5 (.branch 4 5 6 (.plucker 5 0 2 4 6) (.branch 1 2 5
  (.branch 1 3 6 (.branch 2 3 6 (.branch 1 2 6 (.branch 1 4 6
  (.cycle [0, 14, 9, 19, 2, 18, 11, 10, 12, 4, 7, 3, 16, 1, 17, 6, 20, 8, 5, 13, 15])
  (.plucker 1 0 2 4 6)) (.branch 1 5 6 (.plucker 1 0 2 5 6)
  (.cycle [0, 14, 9, 11, 3, 16, 12, 5, 8, 13, 10, 4, 15, 20, 2, 6, 17, 18, 1, 7, 19])))
  (.plucker 3 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 3 6)
  (.cycle [0, 14, 4, 8, 13, 19, 2, 10, 11, 9, 12, 20, 15, 1, 7, 3, 16, 5, 6, 17, 18])))
  (.branch 1 2 6 (.plucker 2 0 1 5 6)
  (.cycle [0, 14, 4, 8, 16, 12, 7, 3, 11, 20, 2, 19, 6, 17, 18, 1, 10, 13, 5, 9, 15]))))
  (.plucker 4 0 1 2 5))) (.branch 1 3 6 (.branch 2 3 6 (.branch 1 2 5 (.branch 1 2 4
  (.branch 2 4 5 (.plucker 4 0 1 2 5) (.branch 2 4 6 (.plucker 2 0 4 5 6) (.branch 1 2 6
  (.branch 1 5 6
  (.cycle [0, 15, 1, 19, 2, 20, 12, 16, 10, 13, 7, 3, 6, 4, 14, 8, 17, 9, 5, 11, 18])
  (.cycle [0, 13, 8, 14, 9, 3, 16, 12, 17, 1, 15, 4, 10, 11, 5, 7, 18, 2, 19, 6, 20]))
  (.branch 1 4 6 (.plucker 1 0 2 4 6)
  (.cycle [0, 13, 8, 14, 4, 15, 20, 2, 19, 11, 9, 3, 10, 1, 7, 12, 16, 5, 6, 17, 18])))))
  (.plucker 1 0 2 4 5)) (.branch 1 2 6 (.plucker 2 0 1 5 6)
  (.cycle [0, 14, 4, 8, 16, 12, 9, 3, 11, 19, 2, 6, 15, 20, 1, 10, 13, 5, 7, 18, 17])))
  (.plucker 3 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 3 6)
  (.cycle [0, 14, 4, 8, 16, 12, 7, 13, 17, 3, 9, 5, 6, 15, 20, 11, 10, 1, 18, 2, 19])))))
  (.plucker 3 0 1 2 4)) (.plucker 3 0 1 4 5))))) (.plucker 3 0 1 2 5)) (.branch 1 2 5
  (.plucker 1 0 2 3 5) (.branch 2 4 5 (.branch 1 2 4 (.plucker 2 0 1 4 5) (.branch 2 3 4
  (.branch 2 3 5 (.branch 3 4 6 (.branch 2 3 6 (.branch 2 4 6 (.branch 1 4 5 (.branch 1 3 4
  (.plucker 1 0 3 4 5) (.branch 3 4 5 (.branch 1 5 6 (.branch 1 4 6 (.branch 2 5 6
  (.branch 3 5 6 (.branch 4 5 6 (.branch 1 2 6
  (.cycle [0, 17, 9, 14, 16, 1, 19, 2, 8, 13, 10, 12, 4, 15, 5, 6, 18, 7, 3, 11, 20])
  (.cycle [0, 12, 4, 15, 13, 5, 16, 14, 9, 17, 8, 2, 6, 3, 11, 19, 7, 20, 1, 10, 18]))
  (.branch 1 2 6
  (.cycle [0, 17, 9, 14, 16, 1, 15, 13, 10, 12, 4, 8, 2, 19, 6, 3, 20, 7, 5, 11, 18])
  (.cycle [0, 12, 4, 15, 13, 5, 16, 14, 7, 3, 6, 17, 8, 20, 2, 9, 11, 19, 1, 10, 18])))
  (.plucker 5 0 1 3 6)) (.plucker 5 0 1 2 6)) (.plucker 1 0 4 5 6)) (.branch 1 2 6
  (.plucker 1 0 2 5 6)
  (.cycle [0, 17, 1, 10, 13, 15, 14, 7, 3, 20, 12, 4, 8, 16, 5, 6, 18, 2, 9, 11, 19])))
  (.plucker 4 0 1 3 5))) (.branch 1 4 6 (.branch 1 5 6 (.branch 4 5 6 (.branch 2 5 6
  (.branch 3 5 6 (.branch 1 2 6
  (.cycle [0, 17, 18, 10, 13, 8, 14, 16, 1, 15, 4, 12, 5, 7, 3, 6, 20, 2, 9, 11, 19])
  (.cycle [0, 13, 8, 4, 12, 7, 3, 11, 19, 2, 20, 6, 16, 5, 15, 14, 9, 17, 1, 10, 18]))
  (.plucker 5 0 1 3 6)) (.plucker 5 0 1 2 6)) (.plucker 4 0 1 5 6)) (.plucker 1 0 4 5 6))
  (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.cycle [0, 17, 1, 10, 3, 7, 14, 8, 13, 15, 4, 12, 9, 2, 19, 11, 20, 6, 16, 5, 18]))))
  (.plucker 4 0 2 3 6)) (.plucker 3 0 2 4 6)) (.branch 2 5 6 (.branch 2 3 6 (.branch 2 4 6
  (.branch 1 3 4 (.branch 1 4 5 (.plucker 1 0 3 4 5) (.branch 3 4 5 (.plucker 3 0 1 4 5)
  (.branch 1 3 6 (.branch 1 5 6 (.branch 3 5 6 (.branch 4 5 6 (.branch 1 2 6
  (.cycle [0, 13, 10, 11, 4, 8, 17, 3, 6, 2, 18, 14, 15, 20, 1, 7, 19, 9, 5, 12, 16])
  (.cycle [0, 13, 8, 4, 11, 3, 17, 12, 20, 2, 6, 15, 5, 9, 14, 18, 7, 19, 1, 10, 16]))
  (.plucker 5 0 1 4 6)) (.plucker 3 0 1 5 6)) (.plucker 1 0 3 5 6)) (.branch 1 2 6
  (.plucker 1 0 2 3 6)
  (.cycle [0, 13, 8, 4, 12, 17, 3, 16, 14, 7, 5, 9, 15, 1, 10, 11, 18, 2, 19, 6, 20])))))
  (.branch 1 3 6 (.plucker 3 0 1 4 6)
  (.cycle [0, 14, 16, 6, 3, 17, 12, 4, 15, 10, 2, 9, 1, 19, 7, 20, 11, 18, 5, 8, 13])))
  (.plucker 2 0 4 5 6)) (.plucker 2 0 3 5 6)) (.branch 1 2 6 (.plucker 2 0 1 5 6)
  (.branch 1 5 6 (.plucker 5 0 1 2 6) (.branch 1 3 6 (.plucker 1 0 3 5 6) (.branch 3 5 6
  (.plucker 5 0 2 3 6) (.branch 4 5 6 (.plucker 5 0 2 4 6)
  (.cycle [0, 14, 4, 12, 7, 3, 17, 13, 8, 20, 15, 1, 19, 2, 9, 11, 10, 16, 5, 6, 18]))))))))
  (.plucker 2 0 3 4 5)) (.branch 1 3 4 (.plucker 3 0 1 2 4) (.branch 3 4 5 (.branch 1 4 6
  (.branch 2 4 6 (.branch 3 4 6 (.branch 4 5 6 (.branch 2 5 6 (.branch 3 5 6 (.branch 1 5 6
  (.branch 1 4 5 (.branch 1 3 6
  (.cycle [0, 13, 5, 9, 14, 7, 3, 11, 19, 2, 12, 4, 6, 15, 10, 16, 8, 20, 1, 17, 18])
  (.cycle [0, 13, 5, 15, 4, 12, 16, 6, 3, 7, 19, 11, 20, 1, 8, 14, 9, 2, 10, 18, 17]))
  (.branch 1 3 6
  (.cycle [0, 13, 5, 16, 10, 15, 4, 12, 17, 8, 14, 7, 1, 18, 2, 6, 19, 9, 3, 11, 20])
  (.cycle [0, 13, 5, 16, 12, 17, 8, 14, 9, 3, 11, 4, 15, 1, 7, 19, 6, 20, 2, 10, 18])))
  (.plucker 6 0 1 4 5)) (.plucker 5 0 3 4 6)) (.plucker 5 0 2 4 6)) (.branch 1 4 5
  (.branch 1 5 6 (.branch 2 5 6 (.branch 3 5 6 (.branch 1 3 6
  (.cycle [0, 13, 19, 2, 9, 14, 7, 3, 11, 4, 12, 17, 8, 20, 1, 15, 10, 16, 5, 6, 18])
  (.cycle [0, 13, 19, 16, 12, 17, 9, 14, 8, 1, 15, 4, 7, 3, 11, 5, 6, 20, 2, 10, 18]))
  (.plucker 5 0 1 3 6)) (.plucker 5 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 5 6)
  (.cycle [0, 14, 8, 13, 10, 4, 15, 20, 3, 7, 1, 17, 12, 16, 5, 6, 18, 2, 9, 11, 19])))
  (.plucker 4 0 1 5 6))) (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 2 6
  (.plucker 1 0 2 4 6) (.branch 1 3 6 (.plucker 1 0 3 4 6) (.branch 3 5 6 (.branch 3 4 6
  (.branch 2 3 6
  (.cycle [0, 14, 7, 19, 2, 9, 17, 18, 1, 20, 3, 10, 11, 4, 12, 16, 6, 15, 5, 8, 13])
  (.cycle [0, 14, 2, 9, 17, 13, 8, 16, 12, 4, 11, 10, 3, 20, 15, 1, 19, 6, 5, 7, 18]))
  (.plucker 3 0 4 5 6)) (.branch 1 5 6 (.plucker 5 0 1 3 6) (.branch 4 5 6 (.plucker 5 0 3 4 6)
  (.branch 1 4 5 (.branch 2 4 6
  (.cycle [0, 14, 8, 13, 19, 9, 2, 12, 17, 4, 11, 3, 7, 20, 1, 10, 15, 5, 16, 6, 18])
  (.cycle [0, 14, 3, 7, 20, 15, 1, 17, 4, 12, 10, 13, 8, 11, 9, 2, 18, 5, 6, 16, 19]))
  (.branch 2 4 6
  (.cycle [0, 14, 8, 13, 19, 16, 1, 17, 4, 7, 3, 11, 9, 5, 12, 10, 15, 20, 2, 6, 18])
  (.cycle [0, 14, 3, 7, 19, 16, 12, 9, 2, 20, 1, 17, 6, 15, 4, 8, 13, 5, 11, 10, 18])))))))))
  (.plucker 4 0 2 3 5))))) (.branch 1 4 5 (.plucker 5 0 1 2 4) (.branch 1 5 6 (.branch 2 5 6
  (.branch 3 5 6 (.branch 4 5 6 (.branch 1 3 4 (.branch 2 3 4 (.branch 3 4 5
  (.plucker 3 0 1 4 5) (.branch 1 4 6 (.branch 1 3 6
  (.cycle [0, 14, 7, 4, 8, 16, 10, 15, 1, 17, 9, 12, 5, 13, 19, 2, 18, 6, 3, 11, 20])
  (.plucker 1 0 3 4 6)) (.branch 3 4 6 (.plucker 4 0 1 3 6) (.branch 1 3 6
  (.cycle [0, 14, 7, 4, 8, 17, 1, 15, 20, 12, 9, 2, 19, 13, 3, 10, 16, 6, 5, 11, 18])
  (.cycle [0, 14, 9, 17, 8, 4, 11, 18, 2, 10, 15, 1, 19, 13, 3, 6, 16, 5, 7, 12, 20])))))
  (.plucker 3 0 1 2 4)) (.branch 1 2 4 (.plucker 1 0 2 3 4) (.branch 1 4 6 (.branch 2 4 6
  (.branch 3 4 6 (.branch 1 3 6
  (.cycle [0, 13, 3, 11, 4, 12, 20, 2, 8, 14, 7, 19, 6, 16, 10, 15, 5, 9, 1, 17, 18])
  (.cycle [0, 13, 3, 7, 4, 12, 20, 11, 19, 2, 10, 18, 14, 8, 17, 1, 9, 15, 5, 6, 16]))
  (.plucker 4 0 1 3 6)) (.plucker 4 0 1 2 6)) (.branch 1 2 6 (.plucker 1 0 2 4 6)
  (.cycle [0, 14, 9, 17, 1, 10, 12, 4, 15, 20, 7, 3, 11, 8, 2, 18, 5, 13, 19, 6, 16])))))
  (.plucker 5 0 1 4 6)) (.plucker 5 0 1 3 6)) (.plucker 5 0 1 2 6)) (.branch 1 2 6
  (.plucker 1 0 2 5 6) (.branch 1 3 6 (.plucker 1 0 3 5 6) (.branch 1 4 6 (.plucker 1 0 4 5 6)
  (.branch 2 5 6
  (.cycle [0, 14, 9, 12, 4, 8, 20, 7, 3, 11, 5, 13, 19, 2, 18, 6, 17, 1, 15, 10, 16])
  (.branch 2 4 6 (.plucker 2 0 4 5 6) (.branch 1 3 4
  (.cycle [0, 13, 3, 14, 18, 2, 19, 6, 17, 8, 16, 1, 20, 7, 4, 10, 11, 5, 12, 9, 15])
  (.cycle [0, 17, 1, 16, 6, 19, 2, 8, 20, 7, 18, 14, 3, 13, 5, 9, 11, 4, 12, 10, 15]))))))))))))

private lemma eval_treeSevenCaseA :
    evalPlanarSignTree 7 (allIndexPairs 7) [(1, 2, 3, false)] treeSevenCaseA = true := rfl

private def treeSevenCaseB : PlanarSignTree :=
  (.branch 1 3 6 (.branch 1 2 6 (.branch 1 3 4 (.branch 1 2 4 (.branch 3 4 6 (.branch 1 4 6
  (.branch 1 5 6 (.branch 3 5 6 (.branch 1 4 5 (.branch 1 2 5 (.branch 1 3 5 (.branch 2 3 6
  (.branch 2 4 6
  (.cycle [0, 14, 15, 9, 11, 3, 20, 8, 4, 7, 19, 1, 16, 10, 13, 5, 12, 2, 6, 17, 18])
  (.plucker 2 0 3 4 6))
  (.cycle [0, 14, 2, 19, 1, 16, 10, 13, 17, 18, 6, 3, 20, 7, 12, 4, 8, 11, 5, 9, 15]))
  (.plucker 1 0 3 4 5)) (.plucker 1 0 2 4 5)) (.branch 2 4 5 (.plucker 4 0 1 2 5)
  (.branch 2 3 5 (.plucker 2 0 3 4 5) (.branch 3 4 5 (.plucker 4 0 1 3 5) (.branch 2 4 6
  (.branch 2 5 6
  (.cycle [0, 14, 18, 17, 1, 16, 10, 12, 2, 13, 8, 4, 15, 5, 9, 19, 6, 3, 7, 20, 11])
  (.plucker 2 0 4 5 6))
  (.cycle [0, 14, 8, 4, 11, 10, 12, 2, 13, 15, 20, 1, 17, 18, 6, 3, 7, 5, 9, 19, 16]))))))
  (.plucker 6 0 3 4 5)) (.plucker 6 0 1 4 5)) (.plucker 4 0 1 3 6)) (.branch 2 3 6
  (.plucker 3 0 2 4 6) (.branch 2 4 6 (.plucker 4 0 2 3 6) (.branch 2 4 5 (.plucker 4 0 2 5 6)
  (.branch 2 3 5 (.plucker 2 0 3 4 5) (.branch 3 4 5 (.plucker 4 0 3 5 6) (.branch 1 4 6
  (.branch 1 5 6 (.branch 2 5 6 (.branch 3 5 6 (.branch 1 3 5 (.branch 1 2 5
  (.cycle [0, 14, 2, 12, 4, 7, 18, 10, 15, 1, 17, 13, 19, 6, 3, 16, 5, 9, 11, 8, 20])
  (.plucker 1 0 2 3 5))
  (.cycle [0, 14, 8, 4, 12, 7, 3, 17, 9, 2, 13, 10, 18, 11, 5, 15, 20, 1, 16, 6, 19]))
  (.plucker 5 0 2 3 6))
  (.cycle [0, 17, 1, 16, 10, 18, 2, 12, 20, 8, 11, 19, 13, 3, 6, 4, 7, 5, 9, 14, 15]))
  (.plucker 6 0 1 4 5))
  (.cycle [0, 16, 1, 17, 8, 14, 7, 4, 12, 20, 15, 6, 2, 18, 5, 9, 19, 13, 3, 10, 11]))))))))
  (.plucker 1 0 2 3 4)) (.branch 1 4 6 (.branch 3 4 6 (.branch 1 5 6 (.branch 3 5 6
  (.branch 1 4 5 (.branch 3 4 5 (.branch 1 3 5 (.branch 1 2 5 (.branch 2 3 6 (.branch 2 4 6
  (.cycle [0, 14, 15, 9, 11, 3, 20, 1, 19, 2, 6, 4, 7, 12, 17, 8, 16, 5, 13, 10, 18])
  (.plucker 2 0 3 4 6))
  (.cycle [0, 14, 2, 19, 1, 16, 8, 17, 13, 10, 18, 7, 3, 20, 6, 4, 11, 5, 12, 9, 15]))
  (.plucker 1 0 2 3 5)) (.branch 2 3 5 (.plucker 3 0 1 2 5) (.branch 1 2 4 (.branch 1 2 5
  (.branch 2 3 6 (.branch 2 4 6
  (.cycle [0, 14, 15, 1, 19, 11, 3, 20, 7, 4, 8, 16, 10, 13, 2, 6, 18, 5, 9, 12, 17])
  (.plucker 2 0 3 4 6))
  (.cycle [0, 14, 2, 9, 12, 4, 8, 16, 10, 13, 17, 1, 15, 5, 18, 6, 19, 7, 3, 11, 20]))
  (.plucker 1 0 2 4 5))
  (.cycle [0, 14, 8, 13, 10, 11, 3, 20, 15, 4, 6, 16, 1, 17, 9, 2, 19, 7, 12, 5, 18]))))
  (.plucker 4 0 1 3 5)) (.branch 1 3 5 (.plucker 1 0 3 4 5) (.branch 2 3 5 (.plucker 3 0 1 2 5)
  (.branch 3 4 5 (.branch 1 2 4 (.branch 2 4 5 (.plucker 4 0 1 2 5) (.branch 1 2 5
  (.branch 2 4 6 (.branch 2 5 6
  (.cycle [0, 14, 18, 1, 16, 10, 11, 3, 9, 17, 8, 4, 12, 2, 19, 6, 20, 7, 5, 13, 15])
  (.plucker 2 0 4 5 6))
  (.cycle [0, 14, 3, 11, 4, 7, 12, 10, 16, 1, 17, 18, 5, 8, 13, 15, 9, 19, 2, 6, 20]))
  (.cycle [0, 14, 9, 17, 1, 19, 2, 20, 3, 11, 18, 6, 4, 7, 12, 10, 15, 13, 5, 8, 16])))
  (.cycle [0, 14, 8, 17, 1, 19, 9, 3, 20, 2, 13, 7, 18, 11, 4, 6, 15, 5, 12, 10, 16]))
  (.branch 2 4 5 (.plucker 4 0 2 3 5) (.branch 1 2 5 (.branch 1 2 4 (.branch 2 4 6
  (.branch 2 5 6
  (.cycle [0, 14, 18, 1, 16, 10, 11, 3, 9, 17, 8, 4, 12, 2, 19, 6, 20, 7, 5, 13, 15])
  (.plucker 2 0 4 5 6))
  (.cycle [0, 14, 8, 17, 1, 16, 10, 11, 4, 12, 20, 3, 7, 18, 2, 6, 19, 9, 5, 13, 15]))
  (.plucker 1 0 2 4 5))
  (.cycle [0, 14, 9, 17, 8, 4, 11, 3, 20, 1, 19, 16, 6, 2, 12, 7, 18, 5, 13, 10, 15])))))))
  (.plucker 6 0 3 4 5)) (.plucker 6 0 1 4 5)) (.plucker 3 0 1 4 6)) (.plucker 1 0 3 4 6)))
  (.plucker 1 0 2 3 6)) (.branch 2 3 6 (.plucker 3 0 1 2 6) (.branch 1 2 6 (.branch 1 4 6
  (.branch 1 3 4 (.plucker 1 0 3 4 6) (.branch 3 4 6 (.branch 1 5 6 (.branch 1 3 5
  (.plucker 1 0 3 5 6)
  (.cycle [0, 14, 2, 9, 17, 8, 20, 3, 6, 15, 1, 16, 5, 13, 10, 18, 7, 12, 4, 11, 19]))
  (.plucker 6 0 1 4 5)) (.plucker 4 0 1 3 6))) (.branch 1 2 4 (.branch 2 4 6
  (.plucker 4 0 1 2 6) (.branch 1 4 5 (.plucker 4 0 1 5 6)
  (.cycle [0, 16, 1, 17, 6, 15, 10, 2, 18, 5, 9, 19, 13, 8, 20, 3, 11, 4, 12, 7, 14])))
  (.plucker 1 0 2 4 6))) (.branch 1 2 4 (.branch 1 4 6 (.plucker 1 0 2 4 6) (.branch 2 4 6
  (.plucker 2 0 1 4 6)
  (.cycle [0, 13, 19, 9, 5, 16, 1, 17, 6, 15, 4, 8, 14, 7, 12, 10, 11, 3, 20, 2, 18])))
  (.branch 1 3 4 (.plucker 1 0 2 3 4) (.branch 1 5 6 (.branch 1 2 5 (.plucker 1 0 2 5 6)
  (.branch 1 3 5 (.plucker 1 0 2 3 5) (.branch 2 3 5 (.plucker 2 0 1 3 5) (.branch 2 5 6
  (.cycle [0, 14, 9, 17, 13, 2, 10, 1, 16, 5, 15, 4, 8, 11, 18, 6, 19, 7, 3, 20, 12])
  (.plucker 5 0 1 2 6))))) (.branch 1 4 5 (.plucker 5 0 1 4 6) (.branch 1 2 5
  (.plucker 1 0 2 4 5)
  (.cycle [0, 13, 10, 16, 1, 17, 6, 15, 4, 8, 11, 19, 7, 14, 2, 18, 5, 12, 9, 3, 20])))))))))

private lemma eval_treeSevenCaseB :
    evalPlanarSignTree 7 (allIndexPairs 7) [(1, 2, 3, true), (4, 5, 6, true), (2, 3, 4, false)]
      treeSevenCaseB = true := rfl

/-- For every planar point set `P` in general position with `P.card = 7`, the edge disjointness
graph `segmentDisjointnessGraph P` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 7) : HasSpanningCycle (segmentDisjointnessGraph P) := by
  have hn3 : 3 ≤ 7 := by omega
  let p := radialOrderEquiv hP hcard hn3
  have h123_ne : orientDet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) ≠ 0 :=
    orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
  rcases lt_or_gt_of_ne h123_ne with h123_neg | h123_pos
  · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard hn3
      (signCtxHolds_single_false_radial (by omega) h123_neg) eval_treeSevenCaseA
  · have h456_ne : orientDet (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) (p ⟨6, by omega⟩) ≠ 0 :=
      orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
    rcases lt_or_gt_of_ne h456_ne with h456_neg | h456_pos
    · exact hasSpanningCycle_of_evalPlanarSignTree_radialReflect hP hcard hn3
        (signCtxHolds_single_false_radialReflect (by omega) p h456_neg) eval_treeSevenCaseA
    · have h234_ne : orientDet (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) ≠ 0 :=
        orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
      rcases lt_or_gt_of_ne h234_ne with h234_neg | h234_pos
      · exact hasSpanningCycle_of_evalPlanarSignTree_radial hP hcard hn3
          (signCtxHolds_triple_caseB_radial (by omega) h123_pos h456_pos h234_neg)
          eval_treeSevenCaseB
      · have h345_ne : orientDet (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) (p ⟨5, by omega⟩) ≠ 0 :=
          orientDet_radial_ne_zero hP hcard hn3 (by omega) (by omega) (by omega)
        rcases lt_or_gt_of_ne h345_ne with h345_neg | h345_pos
        · exact hasSpanningCycle_of_evalPlanarSignTree_radialReflect hP hcard hn3
            (signCtxHolds_triple_caseB_seven_radialReflect p h123_pos h456_pos h345_neg)
            eval_treeSevenCaseB
        · refine hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven_of_convex hP hcard
            ((isInConvexPosition_iff_consecutive_orientDet_radial_pos hP hcard hn3).mpr ?_)
          intro i hi hi1
          have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hi_cases with rfl | rfl | rfl | rfl
          · exact h123_pos
          · exact h234_pos
          · exact h345_pos
          · exact h456_pos

/-- For every planar point set `P` in general position with `P.card = 7`, the edge disjointness
graph `segmentDisjointnessGraph P` is Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_card_eq_seven
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 7) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven hP hcard).isHamiltonian

end CardSeven

end Papers.arxiv_2303_16700
