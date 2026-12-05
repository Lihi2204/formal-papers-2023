module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.IsoscelesFree

import Mathlib.Tactic.FinCases

/-!
# Finite Examples of Isosceles-Free Metric Spaces

This module formalizes the four-point and six-point finite isosceles-free examples from Section 3
of Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free
spaces* (`arXiv:2305.03163`, `main.tex`, lines 450–554) in Lean
under standard Lean axioms.

## Main declarations

- `FourPointTriangleSpace`, `fourPointTriangleMetricSpace`,
  `FourPointTriangleSpace.isIsoscelesFree`, `FourPointTriangleSpace.isHomogeneousOfDegree_one`,
  `FourPointTriangleSpace.isUltrahomogeneous`, `fourPointTriangleSpace_example`: the four-point
  homogeneous isosceles-free space built from the side lengths of a triangle.
- `HexagonSpace`, `HexagonSpace.distFun`, `hexagonMetricSpace`, `HexagonSpace.isIsoscelesFree`,
  `HexagonSpace.not_isHomogeneousOfDegree_one`,
  `HexagonSpace.not_exists_isometryEquiv_zero_one`,
  `HexagonSpace.not_isHomogeneousOfDegree_one_direct`, `hexagonSpace_example`: the six-point
  isosceles-free metric space that is not $1$-homogeneous.

## Source correspondence

- Four-point example and `\label{fig:tetraedr}` (`main.tex` lines 450–488):
  `FourPointTriangleSpace`, `fourPointTriangleMetricSpace`,
  `FourPointTriangleSpace.isIsoscelesFree`, `FourPointTriangleSpace.isUltrahomogeneous`,
  `fourPointTriangleSpace_example`.
- Six-point example and `\label{fig:hexagon}` (`main.tex` lines 491–554): `HexagonSpace`,
  `hexagonMetricSpace`, `HexagonSpace.isIsoscelesFree`,
  `HexagonSpace.not_isHomogeneousOfDegree_one`, `hexagonSpace_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Concrete four-point and six-point examples -/

section Examples

/-- The four-point metric space built from the three distances `a`, `b`, `c` of a triangle,
assigned to the three $1$-factors of $K_4$. -/
@[ext]
structure FourPointTriangleSpace (a b c : ℝ) where
  /-- Underlying point index in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical equivalence between `FourPointTriangleSpace a b c` and `Fin 4`. -/
def FourPointTriangleSpace.equivFin (a b c : ℝ) : FourPointTriangleSpace a b c ≃ Fin 4 :=
  ⟨FourPointTriangleSpace.val, FourPointTriangleSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `FourPointTriangleSpace a b c`. -/
instance (a b c : ℝ) : Fintype (FourPointTriangleSpace a b c) :=
  Fintype.ofEquiv (Fin 4) (FourPointTriangleSpace.equivFin a b c).symm

/-- Nonemptiness of `FourPointTriangleSpace a b c`. -/
instance (a b c : ℝ) : Nonempty (FourPointTriangleSpace a b c) := ⟨⟨0⟩⟩

@[simp, grind =]
theorem card_fourPointTriangleSpace (a b c : ℝ) :
    Fintype.card (FourPointTriangleSpace a b c) = 4 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

private lemma fin4_xor_lt (i j : Fin 4) : i.1 ^^^ j.1 < 4 :=
  (by decide : ∀ x y : Fin 4, x.1 ^^^ y.1 < 4) i j

private lemma fin4_xor_cancel (i j k : Fin 4) : (i.1 ^^^ k.1) ^^^ (j.1 ^^^ k.1) = i.1 ^^^ j.1 :=
  (by decide : ∀ x y z : Fin 4, (x.1 ^^^ z.1) ^^^ (y.1 ^^^ z.1) = x.1 ^^^ y.1) i j k

private lemma fin4_xor_self (i : Fin 4) : i.1 ^^^ i.1 = 0 :=
  (by decide : ∀ x : Fin 4, x.1 ^^^ x.1 = 0) i

private lemma fin4_xor_comm (i j : Fin 4) : i.1 ^^^ j.1 = j.1 ^^^ i.1 :=
  (by decide : ∀ x y : Fin 4, x.1 ^^^ y.1 = y.1 ^^^ x.1) i j

private def fourPointDist (a b c : ℝ) (i j : Fin 4) : ℝ :=
  match i.1 ^^^ j.1 with
  | 0 => 0
  | 1 => a
  | 2 => b
  | _ => c

private lemma fourPointDist_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i j : Fin 4) : 0 ≤ fourPointDist a b c i j := by
  dsimp only [fourPointDist]
  have hlt := fin4_xor_lt i j
  have hcases : i.1 ^^^ j.1 = 0 ∨ i.1 ^^^ j.1 = 1 ∨ i.1 ^^^ j.1 = 2 ∨ i.1 ^^^ j.1 = 3 := by
    omega
  rcases hcases with h | h | h | h <;> rw [h]
  · exact le_rfl
  · exact ha.le
  · exact hb.le
  · exact hc.le

private lemma fourPointDist_triangle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b) (i j k : Fin 4) :
    fourPointDist a b c i k ≤ fourPointDist a b c i j + fourPointDist a b c j k := by
  by_cases hik : i = k
  · subst hik; simp only [fourPointDist, fin4_xor_self]
    exact add_nonneg (fourPointDist_nonneg ha hb hc i j) (fourPointDist_nonneg ha hb hc j i)
  · by_cases hij : i = j
    · subst hij; simp only [fourPointDist, fin4_xor_self, zero_add, le_refl]
    · by_cases hjk : j = k
      · subst hjk; simp only [fourPointDist, fin4_xor_self, add_zero, le_refl]
      · have hcases :
            (i.1 ^^^ k.1 = 1 ∧ i.1 ^^^ j.1 = 2 ∧ j.1 ^^^ k.1 = 3) ∨
            (i.1 ^^^ k.1 = 1 ∧ i.1 ^^^ j.1 = 3 ∧ j.1 ^^^ k.1 = 2) ∨
            (i.1 ^^^ k.1 = 2 ∧ i.1 ^^^ j.1 = 1 ∧ j.1 ^^^ k.1 = 3) ∨
            (i.1 ^^^ k.1 = 2 ∧ i.1 ^^^ j.1 = 3 ∧ j.1 ^^^ k.1 = 1) ∨
            (i.1 ^^^ k.1 = 3 ∧ i.1 ^^^ j.1 = 1 ∧ j.1 ^^^ k.1 = 2) ∨
            (i.1 ^^^ k.1 = 3 ∧ i.1 ^^^ j.1 = 2 ∧ j.1 ^^^ k.1 = 1) :=
          (by decide : ∀ x y z : Fin 4, x ≠ z → x ≠ y → y ≠ z →
            (x.1 ^^^ z.1 = 1 ∧ x.1 ^^^ y.1 = 2 ∧ y.1 ^^^ z.1 = 3) ∨
            (x.1 ^^^ z.1 = 1 ∧ x.1 ^^^ y.1 = 3 ∧ y.1 ^^^ z.1 = 2) ∨
            (x.1 ^^^ z.1 = 2 ∧ x.1 ^^^ y.1 = 1 ∧ y.1 ^^^ z.1 = 3) ∨
            (x.1 ^^^ z.1 = 2 ∧ x.1 ^^^ y.1 = 3 ∧ y.1 ^^^ z.1 = 1) ∨
            (x.1 ^^^ z.1 = 3 ∧ x.1 ^^^ y.1 = 1 ∧ y.1 ^^^ z.1 = 2) ∨
            (x.1 ^^^ z.1 = 3 ∧ x.1 ^^^ y.1 = 2 ∧ y.1 ^^^ z.1 = 1)) i j k hik hij hjk
        rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          simp only [fourPointDist, h1, h2, h3] <;> linarith

private lemma fourPointDist_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q : FourPointTriangleSpace a b c} (h : fourPointDist a b c p.val q.val = 0) : p = q := by
  apply FourPointTriangleSpace.ext
  by_contra hpq
  have hcases : p.val.1 ^^^ q.val.1 = 1 ∨ p.val.1 ^^^ q.val.1 = 2 ∨
      p.val.1 ^^^ q.val.1 = 3 :=
    (by decide : ∀ x y : Fin 4, x ≠ y →
      x.1 ^^^ y.1 = 1 ∨ x.1 ^^^ y.1 = 2 ∨ x.1 ^^^ y.1 = 3) p.val q.val hpq
  dsimp only [fourPointDist] at h
  rcases hcases with h1 | h2 | h3
  · rw [h1] at h; exact ha.ne' h
  · rw [h2] at h; exact hb.ne' h
  · rw [h3] at h; exact hc.ne' h

/-- Metric space structure on `FourPointTriangleSpace a b c` induced by positive triangle
side lengths `a`, `b`, `c`. -/
@[instance_reducible]
noncomputable def fourPointTriangleMetricSpace {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b) :
    MetricSpace (FourPointTriangleSpace a b c) where
  dist p q := match p.val.1 ^^^ q.val.1 with | 0 => 0 | 1 => a | 2 => b | _ => c
  dist_self p := by change fourPointDist a b c p.val p.val = 0; simp [fourPointDist]
  dist_comm p q := by
    change fourPointDist a b c p.val q.val = fourPointDist a b c q.val p.val
    simp [fourPointDist, fin4_xor_comm]
  dist_triangle p q r := by exact fourPointDist_triangle ha hb hc habc hbca hcab p.val q.val r.val
  eq_of_dist_eq_zero h := by exact fourPointDist_eq_zero ha hb hc h

/-- Closed-form distance formula on `FourPointTriangleSpace a b c`: pairs in
`{{0, 1}, {2, 3}}` have distance `a`, pairs in `{{0, 2}, {1, 3}}` have distance `b`, and pairs in
`{{0, 3}, {1, 2}}` have distance `c`. -/
theorem FourPointTriangleSpace.dist_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b)
    (p q : FourPointTriangleSpace a b c) :
    let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
    dist p q = match p.val.1 ^^^ q.val.1 with | 0 => 0 | 1 => a | 2 => b | _ => c := rfl

private lemma fin4_xor_eq_of_fourPointDist_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {i j k : Fin 4}
    (h : fourPointDist a b c i j = fourPointDist a b c i k) : i.1 ^^^ j.1 = i.1 ^^^ k.1 := by
  dsimp only [fourPointDist] at h
  have h1 := fin4_xor_lt i j
  have h2 := fin4_xor_lt i k
  have hc1 : i.1 ^^^ j.1 = 0 ∨ i.1 ^^^ j.1 = 1 ∨ i.1 ^^^ j.1 = 2 ∨ i.1 ^^^ j.1 = 3 := by omega
  have hc2 : i.1 ^^^ k.1 = 0 ∨ i.1 ^^^ k.1 = 1 ∨ i.1 ^^^ k.1 = 2 ∨ i.1 ^^^ k.1 = 3 := by omega
  rcases hc1 with p1 | p1 | p1 | p1 <;> rcases hc2 with p2 | p2 | p2 | p2 <;>
    rw [p1, p2] at h <;> simp_all [ha.ne, hb.ne, hc.ne, ha.ne', hb.ne', hc.ne']

/-- When `a`, `b`, `c` are positive pairwise distinct triangle side lengths,
`FourPointTriangleSpace a b c` is isosceles-free. -/
theorem FourPointTriangleSpace.isIsoscelesFree {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
    IsIsoscelesFree (FourPointTriangleSpace a b c) := by
  let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
  refine ⟨fun {p q r} hd ↦ ?_⟩
  have hxor := fin4_xor_eq_of_fourPointDist_eq ha hb hc hab hbc hca hd
  have hqr : q.val = r.val :=
    (by decide : ∀ x y z : Fin 4, x.1 ^^^ y.1 = x.1 ^^^ z.1 → y = z) p.val q.val r.val hxor
  exact FourPointTriangleSpace.ext hqr

/-- For any valid triangle side lengths `a`, `b`, `c`, `FourPointTriangleSpace a b c` is
$1$-homogeneous. -/
theorem FourPointTriangleSpace.isHomogeneousOfDegree_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b) :
    let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
    IsHomogeneousOfDegree (FourPointTriangleSpace a b c) 1 := by
  let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
  rw [isHomogeneousOfDegree_one_iff]
  intro p q
  let k : Fin 4 := ⟨p.val.1 ^^^ q.val.1, fin4_xor_lt p.val q.val⟩
  have hk_inv : ∀ u : Fin 4, (⟨u.1 ^^^ k.1, fin4_xor_lt u k⟩ : Fin 4).1 ^^^ k.1 = u.1 :=
    fun u ↦ (by decide : ∀ x y : Fin 4, (x.1 ^^^ y.1) ^^^ y.1 = x.1) u k
  refine ⟨⟨⟨fun u ↦ ⟨⟨u.val.1 ^^^ k.1, fin4_xor_lt u.val k⟩⟩,
      fun u ↦ ⟨⟨u.val.1 ^^^ k.1, fin4_xor_lt u.val k⟩⟩,
      fun u ↦ FourPointTriangleSpace.ext (Fin.ext (hk_inv u.val)),
      fun u ↦ FourPointTriangleSpace.ext (Fin.ext (hk_inv u.val))⟩,
    Isometry.of_dist_eq fun u v ↦ ?_⟩, ?_⟩
  · simp only [FourPointTriangleSpace.dist_eq]
    change (match (u.val.1 ^^^ k.1) ^^^ (v.val.1 ^^^ k.1) with
      | 0 => 0 | 1 => a | 2 => b | _ => c) =
      (match u.val.1 ^^^ v.val.1 with | 0 => 0 | 1 => a | 2 => b | _ => c)
    rw [fin4_xor_cancel u.val v.val k]
  · refine FourPointTriangleSpace.ext (Fin.ext ?_)
    exact (by decide : ∀ x y : Fin 4, x.1 ^^^ (x.1 ^^^ y.1) = y.1) p.val q.val

/-- When `a`, `b`, `c` are positive pairwise distinct triangle side lengths,
`FourPointTriangleSpace a b c` is ultrahomogeneous. -/
theorem FourPointTriangleSpace.isUltrahomogeneous {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (habc : a ≤ b + c) (hbca : b ≤ c + a) (hcab : c ≤ a + b)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
    IsUltrahomogeneous (FourPointTriangleSpace a b c) := by
  let _ := fourPointTriangleMetricSpace ha hb hc habc hbca hcab
  have _ := FourPointTriangleSpace.isIsoscelesFree ha hb hc habc hbca hcab hab hbc hca
  exact IsIsoscelesFree.isUltrahomogeneous
    (FourPointTriangleSpace.isHomogeneousOfDegree_one ha hb hc habc hbca hcab)

/-- Concrete four-point homogeneous isosceles-free space with side lengths `2`, `3`, `4`. -/
theorem fourPointTriangleSpace_example :
    let _ := fourPointTriangleMetricSpace (a := 2) (b := 3) (c := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    IsIsoscelesFree (FourPointTriangleSpace 2 3 4) ∧
      IsHomogeneousOfDegree (FourPointTriangleSpace 2 3 4) 1 ∧
      IsUltrahomogeneous (FourPointTriangleSpace 2 3 4) := by
  let _ := fourPointTriangleMetricSpace (a := 2) (b := 3) (c := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨FourPointTriangleSpace.isIsoscelesFree (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    FourPointTriangleSpace.isHomogeneousOfDegree_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    FourPointTriangleSpace.isUltrahomogeneous (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Six-point metric space whose pairwise distances follow the $6 \times 6$ table of five
parameters `d : Fin 5 → ℝ` in `[1, 2]`. -/
@[ext]
structure HexagonSpace (d : Fin 5 → ℝ) where
  /-- Underlying point index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

/-- Canonical equivalence between `HexagonSpace d` and `Fin 6`. -/
def HexagonSpace.equivFin (d : Fin 5 → ℝ) : HexagonSpace d ≃ Fin 6 :=
  ⟨HexagonSpace.val, HexagonSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `HexagonSpace d`. -/
instance (d : Fin 5 → ℝ) : Fintype (HexagonSpace d) :=
  Fintype.ofEquiv (Fin 6) (HexagonSpace.equivFin d).symm

/-- Nonemptiness of `HexagonSpace d`. -/
instance (d : Fin 5 → ℝ) : Nonempty (HexagonSpace d) := ⟨⟨0⟩⟩

@[simp, grind =]
theorem card_hexagonSpace (d : Fin 5 → ℝ) : Fintype.card (HexagonSpace d) = 6 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

private def hexagonTag (i j : Fin 6) : Fin 6 :=
  match i, j with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 1
  | 0, 2 | 2, 0 | 1, 4 | 4, 1 | 3, 5 | 5, 3 => 2
  | 0, 3 | 3, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 => 3
  | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 2, 5 | 5, 2 => 4
  | 0, 5 | 5, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3 => 5
  | _, _ => 0

private def hexagonVal (d : Fin 5 → ℝ) (t : Fin 6) : ℝ :=
  match t with
  | 0 => 0
  | 1 => d 0
  | 2 => d 1
  | 3 => d 2
  | 4 => d 3
  | 5 => d 4

private lemma hexagonTag_self (i : Fin 6) : hexagonTag i i = 0 :=
  (by decide : ∀ x : Fin 6, hexagonTag x x = 0) i

private lemma hexagonTag_comm (i j : Fin 6) : hexagonTag i j = hexagonTag j i :=
  (by decide : ∀ x y : Fin 6, hexagonTag x y = hexagonTag y x) i j

private lemma hexagonTag_eq_zero (i j : Fin 6) : hexagonTag i j = 0 ↔ i = j :=
  (by decide : ∀ x y : Fin 6, hexagonTag x y = 0 ↔ x = y) i j

private lemma hexagonTag_left_cancel (i j k : Fin 6) :
    hexagonTag i j = hexagonTag i k → j = k :=
  (by decide : ∀ x y z : Fin 6, hexagonTag x y = hexagonTag x z → y = z) i j k

private lemma hexagonVal_nonneg {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    (t : Fin 6) : 0 ≤ hexagonVal d t := by
  fin_cases t <;> simp only [hexagonVal]
  · exact le_rfl
  · exact le_trans zero_le_one (hd 0).1
  · exact le_trans zero_le_one (hd 1).1
  · exact le_trans zero_le_one (hd 2).1
  · exact le_trans zero_le_one (hd 3).1
  · exact le_trans zero_le_one (hd 4).1

private lemma one_le_hexagonVal_of_ne_zero {d : Fin 5 → ℝ}
    (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2) {t : Fin 6} (ht : t ≠ 0) : 1 ≤ hexagonVal d t := by
  fin_cases t
  · exact absurd rfl ht
  · exact (hd 0).1
  · exact (hd 1).1
  · exact (hd 2).1
  · exact (hd 3).1
  · exact (hd 4).1

private lemma hexagonVal_le_two {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    (t : Fin 6) : hexagonVal d t ≤ 2 := by
  fin_cases t
  · norm_num [hexagonVal]
  · exact (hd 0).2
  · exact (hd 1).2
  · exact (hd 2).2
  · exact (hd 3).2
  · exact (hd 4).2

/-- Distance table function on `HexagonSpace d` matching the six-point distance matrix. -/
def HexagonSpace.distFun (d : Fin 5 → ℝ) (i j : Fin 6) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => d 0
  | 0, 2 | 2, 0 | 1, 4 | 4, 1 | 3, 5 | 5, 3 => d 1
  | 0, 3 | 3, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 => d 2
  | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 2, 5 | 5, 2 => d 3
  | 0, 5 | 5, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3 => d 4
  | _, _ => 0

/-- Definitional expansion of `HexagonSpace.distFun`. -/
theorem HexagonSpace.distFun_def (d : Fin 5 → ℝ) (i j : Fin 6) :
    HexagonSpace.distFun d i j = match i, j with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => d 0
      | 0, 2 | 2, 0 | 1, 4 | 4, 1 | 3, 5 | 5, 3 => d 1
      | 0, 3 | 3, 0 | 1, 5 | 5, 1 | 2, 4 | 4, 2 => d 2
      | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 2, 5 | 5, 2 => d 3
      | 0, 5 | 5, 0 | 1, 2 | 2, 1 | 3, 4 | 4, 3 => d 4
      | _, _ => 0 := rfl

private lemma hexagonDist_eq_val (d : Fin 5 → ℝ) (i j : Fin 6) :
    HexagonSpace.distFun d i j = hexagonVal d (hexagonTag i j) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma hexagonDist_triangle {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    (p q r : HexagonSpace d) :
    hexagonVal d (hexagonTag p.val r.val) ≤
      hexagonVal d (hexagonTag p.val q.val) + hexagonVal d (hexagonTag q.val r.val) := by
  by_cases hpr : p = r
  · subst hpr; simp only [hexagonTag_self, hexagonVal]
    exact add_nonneg (hexagonVal_nonneg hd _) (hexagonVal_nonneg hd _)
  · by_cases hpq : p = q
    · subst hpq; simp only [hexagonTag_self, hexagonVal, zero_add, le_refl]
    · by_cases hqr : q = r
      · subst hqr; simp only [hexagonTag_self, hexagonVal, add_zero, le_refl]
      · have hpq' : hexagonTag p.val q.val ≠ 0 :=
          mt (hexagonTag_eq_zero p.val q.val).mp (fun h ↦ hpq (HexagonSpace.ext h))
        have hqr' : hexagonTag q.val r.val ≠ 0 :=
          mt (hexagonTag_eq_zero q.val r.val).mp (fun h ↦ hqr (HexagonSpace.ext h))
        have h1 := one_le_hexagonVal_of_ne_zero hd hpq'
        have h2 := one_le_hexagonVal_of_ne_zero hd hqr'
        have h3 := hexagonVal_le_two hd (hexagonTag p.val r.val)
        linarith

private lemma hexagonDist_eq_zero {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    {p q : HexagonSpace d} (h : hexagonVal d (hexagonTag p.val q.val) = 0) : p = q := by
  apply HexagonSpace.ext
  by_contra hpq
  have hpq' : hexagonTag p.val q.val ≠ 0 := mt (hexagonTag_eq_zero p.val q.val).mp hpq
  have h1 := one_le_hexagonVal_of_ne_zero hd hpq'
  linarith

/-- Metric space structure on `HexagonSpace d` when `d i ∈ [1, 2]` for all `i : Fin 5`. -/
@[instance_reducible]
noncomputable def hexagonMetricSpace {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2) :
    MetricSpace (HexagonSpace d) where
  dist p q := HexagonSpace.distFun d p.val q.val
  dist_self p := by rw [hexagonDist_eq_val, hexagonTag_self]; rfl
  dist_comm p q := by rw [hexagonDist_eq_val, hexagonDist_eq_val, hexagonTag_comm]
  dist_triangle p q r := by
    rw [hexagonDist_eq_val, hexagonDist_eq_val, hexagonDist_eq_val]
    exact hexagonDist_triangle hd p q r
  eq_of_dist_eq_zero {p q} h := by
    rw [hexagonDist_eq_val] at h
    exact hexagonDist_eq_zero hd h

/-- Distance formula on `HexagonSpace d` matching the six-point distance table. -/
theorem HexagonSpace.dist_eq {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    (p q : HexagonSpace d) :
    let _ := hexagonMetricSpace hd
    dist p q = HexagonSpace.distFun d p.val q.val := rfl

/-- When `d : Fin 5 → ℝ` has pairwise distinct values in `[1, 2]`, `HexagonSpace d` is
isosceles-free. -/
theorem HexagonSpace.isIsoscelesFree {d : Fin 5 → ℝ} (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2)
    (hd_inj : Function.Injective d) :
    let _ := hexagonMetricSpace hd
    IsIsoscelesFree (HexagonSpace d) := by
  let _ := hexagonMetricSpace hd
  have hpos : ∀ i : Fin 5, 0 < d i := fun i ↦ lt_of_lt_of_le zero_lt_one (hd i).1
  have hval_inj : Function.Injective (hexagonVal d) := by
    intro t₁ t₂ h
    fin_cases t₁ <;> fin_cases t₂ <;> simp only [hexagonVal] at h
    any_goals rfl
    all_goals try exact absurd h (hpos _).ne
    all_goals try exact absurd h (hpos _).ne'
    all_goals exact absurd (hd_inj h) (by decide)
  refine ⟨fun {p q r} hdist ↦ ?_⟩
  change HexagonSpace.distFun d p.val q.val = HexagonSpace.distFun d p.val r.val at hdist
  rw [hexagonDist_eq_val, hexagonDist_eq_val] at hdist
  exact HexagonSpace.ext (hexagonTag_left_cancel p.val q.val r.val (hval_inj hdist))

/-- There is no isometric automorphism of `HexagonSpace d` sending `0` to `1` when `d` is
injective on `[1, 2]`. -/
theorem HexagonSpace.not_exists_isometryEquiv_zero_one {d : Fin 5 → ℝ}
    (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2) (hd_inj : Function.Injective d) :
    let _ := hexagonMetricSpace hd
    ¬ ∃ F : HexagonSpace d ≃ᵢ HexagonSpace d, F ⟨0⟩ = ⟨1⟩ := by
  dsimp only
  let _ := hexagonMetricSpace hd
  have _ := HexagonSpace.isIsoscelesFree hd hd_inj
  rintro ⟨F, hF0⟩
  have hF1 : F ⟨1⟩ = ⟨0⟩ := by
    apply IsIsoscelesFree.eq_of_dist_eq (x := (⟨1⟩ : HexagonSpace d))
    calc dist (⟨1⟩ : HexagonSpace d) (F ⟨1⟩)
        = dist (F ⟨0⟩) (F ⟨1⟩) := by rw [hF0]
      _ = dist (⟨0⟩ : HexagonSpace d) ⟨1⟩ := F.dist_eq ⟨0⟩ ⟨1⟩
      _ = dist (⟨1⟩ : HexagonSpace d) ⟨0⟩ := dist_comm _ _
  have hF2 : F ⟨2⟩ = ⟨4⟩ := by
    apply IsIsoscelesFree.eq_of_dist_eq (x := (⟨1⟩ : HexagonSpace d))
    calc dist (⟨1⟩ : HexagonSpace d) (F ⟨2⟩)
        = dist (F ⟨0⟩) (F ⟨2⟩) := by rw [hF0]
      _ = dist (⟨0⟩ : HexagonSpace d) ⟨2⟩ := F.dist_eq ⟨0⟩ ⟨2⟩
      _ = dist (⟨1⟩ : HexagonSpace d) ⟨4⟩ := rfl
  have hd12 : dist (⟨1⟩ : HexagonSpace d) ⟨2⟩ = dist (⟨0⟩ : HexagonSpace d) ⟨4⟩ := by
    calc dist (⟨1⟩ : HexagonSpace d) ⟨2⟩
        = dist (F ⟨1⟩) (F ⟨2⟩) := (F.dist_eq ⟨1⟩ ⟨2⟩).symm
      _ = dist (⟨0⟩ : HexagonSpace d) ⟨4⟩ := by rw [hF1, hF2]
  change d 4 = d 3 at hd12
  exact absurd (hd_inj hd12) (by decide)

/-- Direct proof (without cardinality counting) that `HexagonSpace d` is not
$1$-homogeneous for injective `d : Fin 5 → ℝ` on `[1, 2]`. -/
theorem HexagonSpace.not_isHomogeneousOfDegree_one_direct {d : Fin 5 → ℝ}
    (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2) (hd_inj : Function.Injective d) :
    let _ := hexagonMetricSpace hd
    ¬ IsHomogeneousOfDegree (HexagonSpace d) 1 := by
  dsimp only
  let _ := hexagonMetricSpace hd
  intro h1
  exact HexagonSpace.not_exists_isometryEquiv_zero_one hd hd_inj
    (isHomogeneousOfDegree_one_iff.mp h1 ⟨0⟩ ⟨1⟩)

/-- For pairwise distinct `d : Fin 5 → ℝ` in `[1, 2]`, `HexagonSpace d` is not
$1$-homogeneous (via `IsIsoscelesFree.exists_card_eq_two_pow`). -/
theorem HexagonSpace.not_isHomogeneousOfDegree_one {d : Fin 5 → ℝ}
    (hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2) (hd_inj : Function.Injective d) :
    let _ := hexagonMetricSpace hd
    ¬ IsHomogeneousOfDegree (HexagonSpace d) 1 := by
  dsimp only
  let _ := hexagonMetricSpace hd
  have _ := HexagonSpace.isIsoscelesFree hd hd_inj
  intro h1
  obtain ⟨m, hm⟩ := IsIsoscelesFree.exists_card_eq_two_pow h1
  have hcard : Nat.card (HexagonSpace d) = 6 := by simp
  rw [hcard] at hm
  rcases m with _ | _ | _ | k
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · have h8 : 2 ^ 3 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Concrete six-point isosceles-free space that is not $1$-homogeneous, witnessed by
$d_i = 1 + i / 5$. -/
theorem hexagonSpace_example :
    let d : Fin 5 → ℝ := fun i ↦ 1 + (i.1 : ℝ) / 5
    have hd : ∀ i : Fin 5, 1 ≤ d i ∧ d i ≤ 2 := fun i ↦ by
      dsimp only [d]
      have hi : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      constructor <;> linarith [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg i.1]
    let _ := hexagonMetricSpace hd
    IsIsoscelesFree (HexagonSpace d) ∧ ¬ IsHomogeneousOfDegree (HexagonSpace d) 1 := by
  intro d hd
  have hd_inj : Function.Injective d := fun i j h ↦ by
    apply Fin.ext
    have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by dsimp only [d] at h; linarith
    exact_mod_cast h1
  let _ := hexagonMetricSpace hd
  exact ⟨HexagonSpace.isIsoscelesFree hd hd_inj,
    HexagonSpace.not_isHomogeneousOfDegree_one hd hd_inj⟩

end Examples

end Papers.arxiv_2305_03163
