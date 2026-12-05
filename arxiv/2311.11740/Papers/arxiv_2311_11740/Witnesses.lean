module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.Algorithms2D
public import Papers.arxiv_2311_11740.Algorithms3D

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Concrete Non-Degenerate 2D and 3D Filtration Witnesses

This module provides explicit, non-degenerate, intended-domain witnesses exercising the full
2D and 3D cubical-complex, vertex-contribution, and incremental algorithm pipelines of Laky and
Zavala (`arXiv:2311.11740`):

- `witness_2D_ring_filtration`: a $3 \times 3$ 2D filtration undergoing single-pixel birth
  (`c = 0`), hollow-ring 1-cycle formation (`c = 1`, $\chi = 0$, perimeter `16`), and hole
  filling (`c = 2`, $\chi = 1$, perimeter `12`), verified directly through Algorithm 1
  (`descriptorCurve2D`).
- `witness_2D_diagonal_8C_vs_4C`: a $2 \times 2$ diagonal checkerboard separating 8-connected
  ($\chi = 1$) from 4-connected ($\chi = 2$) Euler characteristic (and matching the dual 4-C
  complex).
- `witness_3D_hollow_shell_filtration`: a $3 \times 3 \times 3$ 3D filtration transitioning from
  a hollow 26-voxel shell enclosing an interior cavity ($S^2$: $\chi = 2$, surface area `60`,
  volume `26`, perimeter `48`) to a solid 27-voxel cube ($B^3$: $\chi = 1$, surface area `54`,
  volume `27`, perimeter `36`), verified directly through Algorithm 3 (`descriptorCurve3D`).
- `witness_3D_claw_table2_row10_global`: a $2 \times 2 \times 2$ 4-voxel corner-star (`q4_1`)
  field whose true global surface area is `18`, showing repaired `table2Area` sums to `18`
  whereas literal `table2AreaLiteral` (`main.tex:361`) sums to `73 / 4 = 18.25 ≠ 18`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## 2D Concrete Filtration Witnesses -/

/-- A $3 \times 3$ 2D filtration exhibiting birth of a single pixel (`c = 0`), formation of a
hollow 8-pixel ring with a 1-cycle hole (`c = 1`, $\chi = 0$), and hole filling (`c = 2`,
$\chi = 1$). -/
def ringField2D : Fin 3 → Fin 3 → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | _, _ => 1

/-- Generic exact cell-count evaluator for any small 2D binary field `B` via the `CubicalComplex2D`
characterization theorems. -/
private theorem complexOfField2D_counts_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    (complexOfField2D B).vertices.card =
      (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) ↦
        sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = true ∨
        sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = true ∨
        sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = true ∨
        sampleField2D B v.1.val v.2.val = true).card ∧
    (complexOfField2D B).edges.card =
      (Finset.univ.filter fun p : Fin (h + 1) × Fin w ↦
        sampleField2D B ((p.1.val : ℤ) - 1) p.2.val = true ∨
        sampleField2D B p.1.val p.2.val = true).card +
      (Finset.univ.filter fun p : Fin h × Fin (w + 1) ↦
        sampleField2D B p.1.val ((p.2.val : ℤ) - 1) = true ∨
        sampleField2D B p.1.val p.2.val = true).card ∧
    area2D B =
      (Finset.univ.filter fun p : Fin h × Fin w ↦ B p.1 p.2 = true).card ∧
    perimeter2D B =
      (Finset.univ.filter fun p : Fin (h + 1) × Fin w ↦
        sampleField2D B ((p.1.val : ℤ) - 1) p.2.val ≠ sampleField2D B p.1.val p.2.val).card +
      (Finset.univ.filter fun p : Fin h × Fin (w + 1) ↦
        sampleField2D B p.1.val ((p.2.val : ℤ) - 1) ≠ sampleField2D B p.1.val p.2.val).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hV : (complexOfField2D B).vertices =
        (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) ↦
          sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = true ∨
          sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = true ∨
          sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = true ∨
          sampleField2D B v.1.val v.2.val = true).image (fun v ↦ ⟨v.1.val, v.2.val⟩) := by
      ext c
      rw [mem_complexOfField2D_vertices_iff, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hc
        have hb := mem_complexOfField2D_vertices_bounds B
          ((mem_complexOfField2D_vertices_iff B c).mpr hc)
        exact ⟨(⟨c.row, hb.1⟩, ⟨c.col, hb.2⟩), hc, rfl⟩
      · rintro ⟨⟨a, b⟩, h, rfl⟩; exact h
    rw [hV, Finset.card_image_of_injective]
    intro p₁ p₂ hp
    exact Prod.ext (Fin.ext (congrArg Coord2D.row hp)) (Fin.ext (congrArg Coord2D.col hp))
  · let SH := (Finset.univ.filter fun p : Fin (h + 1) × Fin w ↦
        sampleField2D B ((p.1.val : ℤ) - 1) p.2.val = true ∨
        sampleField2D B p.1.val p.2.val = true).image (fun p ↦ Edge2D.horiz p.1.val p.2.val)
    let SV := (Finset.univ.filter fun p : Fin h × Fin (w + 1) ↦
        sampleField2D B p.1.val ((p.2.val : ℤ) - 1) = true ∨
        sampleField2D B p.1.val p.2.val = true).image (fun p ↦ Edge2D.vert p.1.val p.2.val)
    have hE : (complexOfField2D B).edges = SH ∪ SV := by
      ext e
      rw [mem_complexOfField2D_edges_iff, Finset.mem_union]
      simp only [SH, SV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases e with
      | horiz i j =>
        simp only [reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · intro he
          have hb := mem_complexOfField2D_edges_bounds B
            ((mem_complexOfField2D_edges_iff B (.horiz i j)).mpr he)
          exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
        · rintro ⟨⟨a, b⟩, h, heq⟩; injection heq with h1 h2; subst h1 h2; exact h
      | vert i j =>
        simp only [reduceCtorEq, and_false, exists_false, false_or]
        constructor
        · intro he
          have hb := mem_complexOfField2D_edges_bounds B
            ((mem_complexOfField2D_edges_iff B (.vert i j)).mpr he)
          exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
        · rintro ⟨⟨a, b⟩, h, heq⟩; injection heq with h1 h2; subst h1 h2; exact h
    have hdisj : Disjoint SH SV := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    rw [hE, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p₁ p₂ hp ↦ by
        injection hp with h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)),
      Finset.card_image_of_injective _ (fun p₁ p₂ hp ↦ by
        injection hp with h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2))]
  · rw [area2D_eq_faces_card]
    have hF : (complexOfField2D B).faces =
        (Finset.univ.filter fun p : Fin h × Fin w ↦ B p.1 p.2 = true).image
          (fun p ↦ ⟨p.1.val, p.2.val⟩) := by
      ext c
      rw [mem_complexOfField2D_faces_iff, sampleField2D_eq_true_iff, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, b, ha, hb, hB⟩
        exact ⟨(a, b), hB, Coord2D.ext (by dsimp; omega) (by dsimp; omega)⟩
      · rintro ⟨⟨a, b⟩, hB, rfl⟩; exact ⟨a, b, rfl, rfl, hB⟩
    rw [hF, Finset.card_image_of_injective]
    intro p₁ p₂ hp
    exact Prod.ext (Fin.ext (congrArg Coord2D.row hp)) (Fin.ext (congrArg Coord2D.col hp))
  · rw [perimeter2D_eq_card]
    let BH := (Finset.univ.filter fun p : Fin (h + 1) × Fin w ↦
        sampleField2D B ((p.1.val : ℤ) - 1) p.2.val ≠ sampleField2D B p.1.val p.2.val).image
          (fun p ↦ Edge2D.horiz p.1.val p.2.val)
    let BV := (Finset.univ.filter fun p : Fin h × Fin (w + 1) ↦
        sampleField2D B p.1.val ((p.2.val : ℤ) - 1) ≠ sampleField2D B p.1.val p.2.val).image
          (fun p ↦ Edge2D.vert p.1.val p.2.val)
    have hB : boundaryEdges2D B = BH ∪ BV := by
      ext e
      rw [mem_boundaryEdges2D_iff, Finset.mem_union]
      simp only [BH, BV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases e with
      | horiz i j =>
        simp only [reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · intro he
          have he' : Edge2D.horiz i j ∈ (complexOfField2D B).edges := by
            rw [mem_complexOfField2D_edges_iff]
            cases h1 : sampleField2D B ((i : ℤ) - 1) j <;>
              cases h2 : sampleField2D B i j <;> simp_all
          have hb := mem_complexOfField2D_edges_bounds B he'
          exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
        · rintro ⟨⟨a, b⟩, h, heq⟩; injection heq with h1 h2; subst h1 h2; exact h
      | vert i j =>
        simp only [reduceCtorEq, and_false, exists_false, false_or]
        constructor
        · intro he
          have he' : Edge2D.vert i j ∈ (complexOfField2D B).edges := by
            rw [mem_complexOfField2D_edges_iff]
            cases h1 : sampleField2D B i ((j : ℤ) - 1) <;>
              cases h2 : sampleField2D B i j <;> simp_all
          have hb := mem_complexOfField2D_edges_bounds B he'
          exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2⟩), he, rfl⟩
        · rintro ⟨⟨a, b⟩, h, heq⟩; injection heq with h1 h2; subst h1 h2; exact h
    have hdisj : Disjoint BH BV := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    rw [hB, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p₁ p₂ hp ↦ by
        injection hp with h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)),
      Finset.card_image_of_injective _ (fun p₁ p₂ hp ↦ by
        injection hp with h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2))]

/-- Non-degenerate 2D witness verifying Algorithm 1's exact EC (8-C), area, and perimeter curves on
`ringField2D`: $\chi_{8\mathrm{C}} = (1, 0, 1)$, $\mathrm{Area} = (1, 8, 9)$,
$\mathrm{Perimeter} = (4, 16, 12)$ across filtration levels `c = 0, 1, 2`. -/
theorem witness_2D_ring_filtration :
    descriptorCurve2D ringField2D 2 table1EC8 0 = 1 ∧
    descriptorCurve2D ringField2D 2 table1EC8 1 = 0 ∧
    descriptorCurve2D ringField2D 2 table1EC8 2 = 1 ∧
    descriptorCurve2D ringField2D 2 table1Area 0 = 1 ∧
    descriptorCurve2D ringField2D 2 table1Area 1 = 8 ∧
    descriptorCurve2D ringField2D 2 table1Area 2 = 9 ∧
    descriptorCurve2D ringField2D 2 table1Perimeter 0 = 4 ∧
    descriptorCurve2D ringField2D 2 table1Perimeter 1 = 16 ∧
    descriptorCurve2D ringField2D 2 table1Perimeter 2 = 12 := by
  have hs0 : ∀ r c : ℤ, sampleField2D (sublevelBinary2D ringField2D 0) r c =
      decide (r = 0 ∧ c = 0) := by
    intro r c
    by_cases h : 0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3
    · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 3, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨ci, rfl⟩ : ∃ ci : Fin 3, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
      rw [sampleField2D_of_lt _ ri.isLt ci.isLt, sublevelBinary2D_apply]
      fin_cases ri <;> fin_cases ci <;> decide
    · by_cases hr1 : r < 0
      · rw [sampleField2D_of_neg_row _ hr1]; simp [show ¬(r = 0 ∧ c = 0) by omega]
      · by_cases hr2 : 3 ≤ r
        · rw [sampleField2D_of_ge_row _ hr2]; simp [show ¬(r = 0 ∧ c = 0) by omega]
        · by_cases hc1 : c < 0
          · rw [sampleField2D_of_neg_col _ hc1]; simp [show ¬(r = 0 ∧ c = 0) by omega]
          · rw [sampleField2D_of_ge_col _ (by omega)]; simp [show ¬(r = 0 ∧ c = 0) by omega]
  have hs1 : ∀ r c : ℤ, sampleField2D (sublevelBinary2D ringField2D 1) r c =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ ¬(r = 1 ∧ c = 1)) := by
    intro r c
    by_cases h : 0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3
    · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 3, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨ci, rfl⟩ : ∃ ci : Fin 3, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
      rw [sampleField2D_of_lt _ ri.isLt ci.isLt, sublevelBinary2D_apply]
      fin_cases ri <;> fin_cases ci <;> decide
    · have hnot : ¬(0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ ¬(r = 1 ∧ c = 1)) := by omega
      by_cases hr1 : r < 0
      · rw [sampleField2D_of_neg_row _ hr1, decide_eq_false hnot]
      · by_cases hr2 : 3 ≤ r
        · rw [sampleField2D_of_ge_row _ hr2, decide_eq_false hnot]
        · by_cases hc1 : c < 0
          · rw [sampleField2D_of_neg_col _ hc1, decide_eq_false hnot]
          · rw [sampleField2D_of_ge_col _ (by omega), decide_eq_false hnot]
  have hs2 : ∀ r c : ℤ, sampleField2D (sublevelBinary2D ringField2D 2) r c =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3) := by
    intro r c
    by_cases h : 0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3
    · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 3, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨ci, rfl⟩ : ∃ ci : Fin 3, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
      rw [sampleField2D_of_lt _ ri.isLt ci.isLt, sublevelBinary2D_apply]
      fin_cases ri <;> fin_cases ci <;> decide
    · by_cases hr1 : r < 0
      · rw [sampleField2D_of_neg_row _ hr1]; simp [h]
      · by_cases hr2 : 3 ≤ r
        · rw [sampleField2D_of_ge_row _ hr2]; simp [h]
        · by_cases hc1 : c < 0
          · rw [sampleField2D_of_neg_col _ hc1]; simp [h]
          · rw [sampleField2D_of_ge_col _ (by omega)]; simp [h]
  have hc0 := complexOfField2D_counts_eq (sublevelBinary2D ringField2D 0)
  have hc1 := complexOfField2D_counts_eq (sublevelBinary2D ringField2D 1)
  have hc2 := complexOfField2D_counts_eq (sublevelBinary2D ringField2D 2)
  have hV0 : (complexOfField2D (sublevelBinary2D ringField2D 0)).vertices.card = 4 := by
    rw [hc0.1]; simp only [hs0]; decide
  have hE0 : (complexOfField2D (sublevelBinary2D ringField2D 0)).edges.card = 4 := by
    rw [hc0.2.1]; simp only [hs0]; decide
  have hA0 : area2D (sublevelBinary2D ringField2D 0) = 1 := by
    rw [hc0.2.2.1]; simp only [sublevelBinary2D_apply]; decide
  have hP0 : perimeter2D (sublevelBinary2D ringField2D 0) = 4 := by
    rw [hc0.2.2.2]; simp only [hs0]; decide
  have hV1 : (complexOfField2D (sublevelBinary2D ringField2D 1)).vertices.card = 16 := by
    rw [hc1.1]; simp only [hs1]; decide
  have hE1 : (complexOfField2D (sublevelBinary2D ringField2D 1)).edges.card = 24 := by
    rw [hc1.2.1]; simp only [hs1]; decide
  have hA1 : area2D (sublevelBinary2D ringField2D 1) = 8 := by
    rw [hc1.2.2.1]; simp only [sublevelBinary2D_apply]; decide
  have hP1 : perimeter2D (sublevelBinary2D ringField2D 1) = 16 := by
    rw [hc1.2.2.2]; simp only [hs1]; decide
  have hV2 : (complexOfField2D (sublevelBinary2D ringField2D 2)).vertices.card = 16 := by
    rw [hc2.1]; simp only [hs2]; decide
  have hE2 : (complexOfField2D (sublevelBinary2D ringField2D 2)).edges.card = 24 := by
    rw [hc2.2.1]; simp only [hs2]; decide
  have hA2 : area2D (sublevelBinary2D ringField2D 2) = 9 := by
    rw [hc2.2.2.1]; simp only [sublevelBinary2D_apply]; decide
  have hP2 : perimeter2D (sublevelBinary2D ringField2D 2) = 12 := by
    rw [hc2.2.2.2]; simp only [hs2]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [serialEC8Curve_eq ringField2D 2 (by decide), sublevelComplex2D_eq,
      CubicalComplex2D.eulerChar_eq, hV0, hE0, ← area2D_eq_faces_card, hA0]; norm_num
  · rw [serialEC8Curve_eq ringField2D 2 (by decide), sublevelComplex2D_eq,
      CubicalComplex2D.eulerChar_eq, hV1, hE1, ← area2D_eq_faces_card, hA1]; norm_num
  · rw [serialEC8Curve_eq ringField2D 2 (by decide), sublevelComplex2D_eq,
      CubicalComplex2D.eulerChar_eq, hV2, hE2, ← area2D_eq_faces_card, hA2]; norm_num
  · rw [serialAreaCurve2D_eq ringField2D 2 (by decide), hA0]; norm_num
  · rw [serialAreaCurve2D_eq ringField2D 2 (by decide), hA1]; norm_num
  · rw [serialAreaCurve2D_eq ringField2D 2 (by decide), hA2]; norm_num
  · rw [serialPerimeterCurve2D_eq ringField2D 2 (by decide), hP0]; norm_num
  · rw [serialPerimeterCurve2D_eq ringField2D 2 (by decide), hP1]; norm_num
  · rw [serialPerimeterCurve2D_eq ringField2D 2 (by decide), hP2]; norm_num

/-- A $2 \times 2$ diagonal checkerboard separating 8-connected ($\chi = 1$) from 4-connected
($\chi = 2$) Euler characteristic via the diagonal pinch vertex `Qd`. -/
def checker2D : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | _, _ => false

/-- Non-degenerate 2D witness separating 8-C ($\chi = 1$) and 4-C ($\chi = 2$) connectivity. -/
theorem witness_2D_diagonal_8C_vs_4C :
    (complexOfField2D checker2D).eulerChar = 1 ∧
    eulerChar4C checker2D = 2 ∧
    dualEulerChar4C checker2D = 2 := by
  have hs : ∀ r c : ℤ, sampleField2D checker2D r c =
      decide ((r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1)) := by
    intro r c
    by_cases h : 0 ≤ r ∧ r < 2 ∧ 0 ≤ c ∧ c < 2
    · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 2, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨ci, rfl⟩ : ∃ ci : Fin 2, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
      rw [sampleField2D_of_lt _ ri.isLt ci.isLt]
      fin_cases ri <;> fin_cases ci <;> decide
    · have hnot : ¬((r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1)) := by omega
      by_cases hr1 : r < 0
      · rw [sampleField2D_of_neg_row _ hr1]; simp [hnot]
      · by_cases hr2 : 2 ≤ r
        · rw [sampleField2D_of_ge_row _ hr2]; simp [hnot]
        · by_cases hc1 : c < 0
          · rw [sampleField2D_of_neg_col _ hc1]; simp [hnot]
          · rw [sampleField2D_of_ge_col _ (by omega)]; simp [hnot]
  have hc := complexOfField2D_counts_eq checker2D
  have hV : (complexOfField2D checker2D).vertices.card = 7 := by
    rw [hc.1]; simp only [hs]; decide
  have hE : (complexOfField2D checker2D).edges.card = 8 := by
    rw [hc.2.1]; simp only [hs]; decide
  have hF : (complexOfField2D checker2D).faces.card = 2 := by
    rw [← area2D_eq_faces_card, hc.2.2.1]; decide
  have hpinch : (pinchVertices2D checker2D).card = 1 := by
    have hset : pinchVertices2D checker2D = {⟨1, 1⟩} := by
      ext v
      rw [mem_pinchVertices2D_iff, Finset.mem_singleton]
      simp only [hs, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · intro h; ext <;> dsimp <;> omega
      · rintro rfl; decide
    rw [hset, Finset.card_singleton]
  have h8 : (complexOfField2D checker2D).eulerChar = 1 := by
    rw [CubicalComplex2D.eulerChar_eq, hV, hE, hF]; norm_num
  have h4 : eulerChar4C checker2D = 2 := by
    rw [eulerChar4C_eq, hV, hpinch, hE, hF]; norm_num
  refine ⟨h8, h4, ?_⟩
  rw [← eulerChar4C_eq_dualEulerChar4C, h4]

/-! ## 3D Concrete Filtration Witnesses -/

/-- A $3 \times 3 \times 3$ 3D filtration whose `c = 0` sublevel set is a 26-voxel hollow shell
enclosing an interior cavity ($\chi(S^2) = 2$, surface area `60`, volume `26`, perimeter `48`)
and whose `c = 1` sublevel set is the full 27-voxel cube ($\chi(B^3) = 1$, surface area `54`,
volume `27`, perimeter `36`). -/
def shellField3D : Fin 3 → Fin 3 → Fin 3 → ℕ
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
  | _, _, _ => 0

private theorem shellField3D_sample_one (r c z : ℤ) :
    sampleField3D (sublevelBinary3D shellField3D 1) r c z =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3) := by
  have hB1 : ∀ i j k : Fin 3, sublevelBinary3D shellField3D 1 i j k = true := by
    intro i j k
    rw [sublevelBinary3D_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  by_cases h : 0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3
  · have hr : r = (r.toNat : ℕ) := by omega
    have hc' : c = (c.toNat : ℕ) := by omega
    have hz : z = (z.toNat : ℕ) := by omega
    rw [hr, hc', hz, sampleField3D_of_lt _ (by omega) (by omega) (by omega), hB1]
    simp [h]
  · rw [sampleField3D_of_out_of_bounds _ (by omega)]
    simp [h]

private theorem shellField3D_sample_zero (r c z : ℤ) :
    sampleField3D (sublevelBinary3D shellField3D 0) r c z =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3 ∧ ¬(r = 1 ∧ c = 1 ∧ z = 1)) := by
  have hB0 : ∀ i j k : Fin 3,
      sublevelBinary3D shellField3D 0 i j k = decide (¬(i = 1 ∧ j = 1 ∧ k = 1)) := by
    intro i j k
    rw [sublevelBinary3D_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  by_cases h : 0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3
  · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 3, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
    obtain ⟨ci, rfl⟩ : ∃ ci : Fin 3, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
    obtain ⟨zi, rfl⟩ : ∃ zi : Fin 3, z = zi.val := ⟨⟨z.toNat, by omega⟩, by dsimp; omega⟩
    rw [sampleField3D_of_lt _ ri.isLt ci.isLt zi.isLt, hB0]
    fin_cases ri <;> fin_cases ci <;> fin_cases zi <;> decide
  · rw [sampleField3D_of_out_of_bounds _ (by omega)]
    have hnot : ¬(0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3 ∧ ¬(r = 1 ∧ c = 1 ∧ z = 1)) := by
      tauto
    rw [decide_eq_false hnot]

private theorem shellField3D_edges_eq :
    (complexOfField3D (sublevelBinary3D shellField3D 0)).edges =
      (complexOfField3D (sublevelBinary3D shellField3D 1)).edges := by
  ext e
  rw [mem_complexOfField3D_edges_iff, mem_complexOfField3D_edges_iff]
  cases e with
  | rowEdge i j k | colEdge i j k | depthEdge i j k =>
    simp only [shellField3D_sample_zero, shellField3D_sample_one, decide_eq_true_eq]
    omega

private theorem shellField3D_perimeters :
    perimeter3D (sublevelBinary3D shellField3D 1) = 36 ∧
    perimeter3D (sublevelBinary3D shellField3D 0) = 48 := by
  let B0 := sublevelBinary3D shellField3D 0
  let B1 := sublevelBinary3D shellField3D 1
  let SR := (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4)).image
    (fun p ↦ Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val)
  let SC := (Finset.univ : Finset (Fin 4 × Fin 3 × Fin 4)).image
    (fun p ↦ Edge3D.colEdge p.1.val p.2.1.val p.2.2.val)
  let SD := (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 3)).image
    (fun p ↦ Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val)
  have hset : (complexOfField3D B1).edges = SR ∪ SC ∪ SD := by
    ext e
    rw [mem_complexOfField3D_edges_iff]
    simp only [SR, SC, SD, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases e with
    | rowEdge i j k =>
      simp only [B1, shellField3D_sample_one, decide_eq_true_eq, reduceCtorEq, exists_false,
        or_false]
      constructor
      · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
      · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
        have := a.isLt; have := b.isLt; have := z.isLt; omega
    | colEdge i j k =>
      simp only [B1, shellField3D_sample_one, decide_eq_true_eq, reduceCtorEq, exists_false,
        false_or, or_false]
      constructor
      · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
      · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
        have := a.isLt; have := b.isLt; have := z.isLt; omega
    | depthEdge i j k =>
      simp only [B1, shellField3D_sample_one, decide_eq_true_eq, reduceCtorEq, exists_false,
        false_or]
      constructor
      · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
      · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
        have := a.isLt; have := b.isLt; have := z.isLt; omega
  have hd1 : Disjoint SR SC := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
  have hd2 : Disjoint (SR ∪ SC) SD := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
  have hsum : ∀ (B : Fin 3 → Fin 3 → Fin 3 → Bool),
      (complexOfField3D B).edges = SR ∪ SC ∪ SD →
      perimeter3D B =
        (∑ p : Fin 3 × Fin 4 × Fin 4,
          edgeCreaseMultiplicity3D B (.rowEdge p.1.val p.2.1.val p.2.2.val)) +
        (∑ p : Fin 4 × Fin 3 × Fin 4,
          edgeCreaseMultiplicity3D B (.colEdge p.1.val p.2.1.val p.2.2.val)) +
        (∑ p : Fin 4 × Fin 4 × Fin 3,
          edgeCreaseMultiplicity3D B (.depthEdge p.1.val p.2.1.val p.2.2.val)) := by
    intro B hB
    rw [perimeter3D_eq_sum, hB, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (fun p₁ _ p₂ _ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.sum_image (fun p₁ _ p₂ _ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.sum_image (fun p₁ _ p₂ _ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
  constructor
  · rw [hsum B1 hset]
    simp only [edgeCreaseMultiplicity3D_rowEdge, edgeCreaseMultiplicity3D_colEdge,
      edgeCreaseMultiplicity3D_depthEdge, B1, shellField3D_sample_one,
      sliceCreaseMultiplicity_spec]
    decide
  · rw [hsum B0 (shellField3D_edges_eq.trans hset)]
    simp only [edgeCreaseMultiplicity3D_rowEdge, edgeCreaseMultiplicity3D_colEdge,
      edgeCreaseMultiplicity3D_depthEdge, B0, shellField3D_sample_zero,
      sliceCreaseMultiplicity_spec]
    decide

/-- Non-degenerate 3D witness verifying Algorithm 3's exact 26-C Euler characteristic, volume,
surface area, and perimeter curves across the hollow-shell ($S^2$) to solid-cube ($B^3$)
transition (`c = 0` to `c = 1`). -/
theorem witness_3D_hollow_shell_filtration :
    descriptorCurve3D shellField3D 1 table2EC 0 = 2 ∧
    descriptorCurve3D shellField3D 1 table2EC 1 = 1 ∧
    descriptorCurve3D shellField3D 1 table2Volume 0 = 26 ∧
    descriptorCurve3D shellField3D 1 table2Volume 1 = 27 ∧
    descriptorCurve3D shellField3D 1 table2Area 0 = 60 ∧
    descriptorCurve3D shellField3D 1 table2Area 1 = 54 ∧
    descriptorCurve3D shellField3D 1 table2Perimeter 0 = 48 ∧
    descriptorCurve3D shellField3D 1 table2Perimeter 1 = 36 := by
  let B0 := sublevelBinary3D shellField3D 0
  let B1 := sublevelBinary3D shellField3D 1
  have hs1 : ∀ r c z : ℤ, sampleField3D B1 r c z =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3) :=
    shellField3D_sample_one
  have hs0 : ∀ r c z : ℤ, sampleField3D B0 r c z =
      decide (0 ≤ r ∧ r < 3 ∧ 0 ≤ c ∧ c < 3 ∧ 0 ≤ z ∧ z < 3 ∧ ¬(r = 1 ∧ c = 1 ∧ z = 1)) :=
    shellField3D_sample_zero
  -- Exact vertex, edge, face, voxel sets of B1 and B0.
  have hV_eq : (complexOfField3D B0).vertices = (complexOfField3D B1).vertices := by
    ext v
    rw [mem_complexOfField3D_vertices_iff, mem_complexOfField3D_vertices_iff]
    simp only [hs0, hs1, decide_eq_true_eq]
    constructor
    · rintro ⟨di, dj, dk, h⟩; exact ⟨di, dj, dk, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1⟩
    · rintro ⟨di, dj, dk, h⟩
      by_cases hmid : (v.row : ℤ) - 1 + di.val = 1 ∧ (v.col : ℤ) - 1 + dj.val = 1 ∧
          (v.depth : ℤ) - 1 + dk.val = 1
      · refine ⟨1 - di, dj, dk, ?_⟩
        fin_cases di <;> dsimp at hmid ⊢ <;> omega
      · exact ⟨di, dj, dk, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hmid⟩
  have hE_eq : (complexOfField3D B0).edges = (complexOfField3D B1).edges := shellField3D_edges_eq
  have hF_eq : (complexOfField3D B0).faces = (complexOfField3D B1).faces := by
    ext f
    rw [mem_complexOfField3D_faces_iff, mem_complexOfField3D_faces_iff]
    cases f with
    | colDepth i j k | rowDepth i j k | rowCol i j k =>
      simp only [hs0, hs1, decide_eq_true_eq]
      omega
  -- Exact counts for B1 (solid 3×3×3 cube).
  have hV1_card : (complexOfField3D B1).vertices.card = 64 := by
    have hset : (complexOfField3D B1).vertices =
        (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).image
          (fun v ↦ ⟨v.1.val, v.2.1.val, v.2.2.val⟩) := by
      ext c
      rw [mem_complexOfField3D_vertices_iff, Finset.mem_image]
      simp only [hs1, decide_eq_true_eq, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨di, dj, dk, h⟩
        refine ⟨(⟨c.row, by omega⟩, ⟨c.col, by omega⟩, ⟨c.depth, by omega⟩), rfl⟩
      · rintro ⟨⟨a, b, z⟩, rfl⟩
        refine ⟨if a.val = 0 then 1 else 0, if b.val = 0 then 1 else 0,
          if z.val = 0 then 1 else 0, ?_⟩
        have ha := a.isLt; have hb := b.isLt; have hz := z.isLt
        split_ifs <;> dsimp <;> omega
    rw [hset, Finset.card_image_of_injective]
    · decide
    · intro p₁ p₂ hp
      exact Prod.ext (Fin.ext (congrArg Coord3D.row hp))
        (Prod.ext (Fin.ext (congrArg Coord3D.col hp)) (Fin.ext (congrArg Coord3D.depth hp)))
  have hC1_card : (complexOfField3D B1).voxels.card = 27 := by
    have hset : (complexOfField3D B1).voxels =
        (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image
          (fun v ↦ ⟨v.1.val, v.2.1.val, v.2.2.val⟩) := by
      ext c
      rw [mem_complexOfField3D_voxels_iff, hs1, decide_eq_true_eq, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨(⟨c.row, by omega⟩, ⟨c.col, by omega⟩, ⟨c.depth, by omega⟩), rfl⟩
      · rintro ⟨⟨a, b, z⟩, rfl⟩; have := a.isLt; have := b.isLt; have := z.isLt; dsimp; omega
    rw [hset, Finset.card_image_of_injective]
    · decide
    · intro p₁ p₂ hp
      exact Prod.ext (Fin.ext (congrArg Coord3D.row hp))
        (Prod.ext (Fin.ext (congrArg Coord3D.col hp)) (Fin.ext (congrArg Coord3D.depth hp)))
  have hC0_card : (complexOfField3D B0).voxels.card = 26 := by
    have hset : (complexOfField3D B0).voxels =
        (complexOfField3D B1).voxels.erase ⟨1, 1, 1⟩ := by
      ext c
      rw [Finset.mem_erase, mem_complexOfField3D_voxels_iff, mem_complexOfField3D_voxels_iff,
        hs0, hs1, decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨?_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
        intro hc; subst hc; exact h.2.2.2.2.2.2 ⟨rfl, rfl, rfl⟩
      · rintro ⟨hne, h⟩
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_⟩
        rintro ⟨e1, e2, e3⟩
        exact hne (Coord3D.ext (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    have hmem : (⟨1, 1, 1⟩ : Coord3D) ∈ (complexOfField3D B1).voxels := by
      rw [mem_complexOfField3D_voxels_iff, hs1]; decide
    rw [hset, Finset.card_erase_of_mem hmem, hC1_card]
  have hE1_card : (complexOfField3D B1).edges.card = 144 := by
    let SR := (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 4)).image
      (fun p ↦ Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val)
    let SC := (Finset.univ : Finset (Fin 4 × Fin 3 × Fin 4)).image
      (fun p ↦ Edge3D.colEdge p.1.val p.2.1.val p.2.2.val)
    let SD := (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 3)).image
      (fun p ↦ Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val)
    have hset : (complexOfField3D B1).edges = SR ∪ SC ∪ SD := by
      ext e
      rw [mem_complexOfField3D_edges_iff]
      simp only [SR, SC, SD, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      cases e with
      | rowEdge i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, or_false]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
      | colEdge i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, false_or, or_false]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
      | depthEdge i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, false_or]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
    have hd1 : Disjoint SR SC := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    have hd2 : Disjoint (SR ∪ SC) SD := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    decide
  have hF1_card : (complexOfField3D B1).faces.card = 108 := by
    let SCD := (Finset.univ : Finset (Fin 4 × Fin 3 × Fin 3)).image
      (fun p ↦ Face3D.colDepth p.1.val p.2.1.val p.2.2.val)
    let SRD := (Finset.univ : Finset (Fin 3 × Fin 4 × Fin 3)).image
      (fun p ↦ Face3D.rowDepth p.1.val p.2.1.val p.2.2.val)
    let SRC := (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 4)).image
      (fun p ↦ Face3D.rowCol p.1.val p.2.1.val p.2.2.val)
    have hset : (complexOfField3D B1).faces = SCD ∪ SRD ∪ SRC := by
      ext f
      rw [mem_complexOfField3D_faces_iff]
      simp only [SCD, SRD, SRC, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      cases f with
      | colDepth i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, or_false]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
      | rowDepth i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, false_or, or_false]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
      | rowCol i j k =>
        simp only [hs1, decide_eq_true_eq, reduceCtorEq, exists_false, false_or]
        constructor
        · intro h; refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩), rfl⟩
        · rintro ⟨⟨a, b, z⟩, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; have := z.isLt; omega
    have hd1 : Disjoint SCD SRD := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    have hd2 : Disjoint (SCD ∪ SRD) SRC := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    decide
  -- Exact boundary face counts for B1 (`54`) and B0 (`60`).
  have hA1 : surfaceArea3D B1 = 54 := by
    rw [surfaceArea3D_eq_card]
    let BCD := (Finset.univ.filter fun p : Fin 4 × Fin 3 × Fin 3 ↦
      p.1.val = 0 ∨ p.1.val = 3).image (fun p ↦ Face3D.colDepth p.1.val p.2.1.val p.2.2.val)
    let BRD := (Finset.univ.filter fun p : Fin 3 × Fin 4 × Fin 3 ↦
      p.2.1.val = 0 ∨ p.2.1.val = 3).image (fun p ↦ Face3D.rowDepth p.1.val p.2.1.val p.2.2.val)
    let BRC := (Finset.univ.filter fun p : Fin 3 × Fin 3 × Fin 4 ↦
      p.2.2.val = 0 ∨ p.2.2.val = 3).image (fun p ↦ Face3D.rowCol p.1.val p.2.1.val p.2.2.val)
    have hset : boundaryFaces3D B1 = BCD ∪ BRD ∪ BRC := by
      ext f
      rw [mem_boundaryFaces3D_iff]
      simp only [BCD, BRD, BRC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases f with
      | colDepth i j k =>
        simp only [hs1, ne_eq, decide_eq_decide, reduceCtorEq, and_false, exists_false, or_false]
        constructor
        · intro h
          have hb : (i = 0 ∨ i = 3) ∧ j < 3 ∧ k < 3 := by omega
          exact ⟨(⟨i, by omega⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), hb.1, rfl⟩
        · rintro ⟨⟨a, b, z⟩, h03, h⟩; injection h with h1 h2 h3
          have := b.isLt; have := z.isLt; omega
      | rowDepth i j k =>
        simp only [hs1, ne_eq, decide_eq_decide, reduceCtorEq, and_false, exists_false,
          false_or, or_false]
        constructor
        · intro h
          have hb : i < 3 ∧ (j = 0 ∨ j = 3) ∧ k < 3 := by omega
          exact ⟨(⟨i, hb.1⟩, ⟨j, by omega⟩, ⟨k, hb.2.2⟩), hb.2.1, rfl⟩
        · rintro ⟨⟨a, b, z⟩, h03, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := z.isLt; omega
      | rowCol i j k =>
        simp only [hs1, ne_eq, decide_eq_decide, reduceCtorEq, and_false, exists_false, false_or]
        constructor
        · intro h
          have hb : i < 3 ∧ j < 3 ∧ (k = 0 ∨ k = 3) := by omega
          exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, by omega⟩), hb.2.2, rfl⟩
        · rintro ⟨⟨a, b, z⟩, h03, h⟩; injection h with h1 h2 h3
          have := a.isLt; have := b.isLt; omega
    have hd1 : Disjoint BCD BRD := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
    have hd2 : Disjoint (BCD ∪ BRD) BRC := by
      rw [Finset.disjoint_left]; intro f h1 h2
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
      · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    rw [hset, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))),
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        injection h with h1 h2 h3
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    decide
  have hA0 : surfaceArea3D B0 = 60 := by
    rw [surfaceArea3D_eq_card]
    let innerF : Finset Face3D :=
      {.colDepth 1 1 1, .colDepth 2 1 1, .rowDepth 1 1 1, .rowDepth 1 2 1,
       .rowCol 1 1 1, .rowCol 1 1 2}
    have hset : boundaryFaces3D B0 = boundaryFaces3D B1 ∪ innerF := by
      ext f
      rw [Finset.mem_union, mem_boundaryFaces3D_iff, mem_boundaryFaces3D_iff]
      simp only [innerF, Finset.mem_insert, Finset.mem_singleton]
      cases f with
      | colDepth i j k =>
        simp only [hs0, hs1, ne_eq, decide_eq_decide, reduceCtorEq, or_false,
          Face3D.colDepth.injEq]
        omega
      | rowDepth i j k =>
        simp only [hs0, hs1, ne_eq, decide_eq_decide, reduceCtorEq, false_or, or_false,
          Face3D.rowDepth.injEq]
        omega
      | rowCol i j k =>
        simp only [hs0, hs1, ne_eq, decide_eq_decide, reduceCtorEq, false_or,
          Face3D.rowCol.injEq]
        omega
    have hdisj : Disjoint (boundaryFaces3D B1) innerF := by
      rw [Finset.disjoint_left]; intro f hf h2
      rw [mem_boundaryFaces3D_iff] at hf
      simp only [innerF, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hs1] at hf
    have hinner_card : innerF.card = 6 := by simp [innerF]
    rw [hset, Finset.card_union_of_disjoint hdisj, ← surfaceArea3D_eq_card, hA1, hinner_card]
  -- Exact 3D perimeter for B1 (`36`) and B0 (`48`).
  obtain ⟨hP1, hP0⟩ := shellField3D_perimeters
  -- Assemble all 8 Algorithm 3 curve identities.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [serialEC26Curve_eq shellField3D 1 (by decide), sublevelComplex3D_eq,
      CubicalComplex3D.eulerChar_eq, hV_eq, hE_eq, hF_eq, hV1_card, hE1_card, hF1_card, hC0_card]
    norm_num
  · rw [serialEC26Curve_eq shellField3D 1 (by decide), sublevelComplex3D_eq,
      CubicalComplex3D.eulerChar_eq, hV1_card, hE1_card, hF1_card, hC1_card]
    norm_num
  · rw [serialVolumeCurve3D_eq shellField3D 1 (by decide), volume3D_eq_voxels_card, hC0_card]
    norm_num
  · rw [serialVolumeCurve3D_eq shellField3D 1 (by decide), volume3D_eq_voxels_card, hC1_card]
    norm_num
  · rw [serialSurfaceAreaCurve3D_eq shellField3D 1 (by decide), hA0]; norm_num
  · rw [serialSurfaceAreaCurve3D_eq shellField3D 1 (by decide), hA1]; norm_num
  · rw [serialPerimeterCurve3D_eq shellField3D 1 (by decide), hP0]; norm_num
  · rw [serialPerimeterCurve3D_eq shellField3D 1 (by decide), hP1]; norm_num

/-- A $2 \times 2 \times 2$ 3D binary field containing the 4 corner-star (`q4_1`) voxels
`{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}`. -/
def clawField3D : Fin 2 → Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => true
  | _, _, _ => false

/-- Global counterexample to Table 2 Row 10's printed `Area = 1.75` (`main.tex:361`):
on the 4-voxel corner-star field `clawField3D`, the true global surface area is `18`
(`4 × 6 - 2 × 3`), repaired `table2Area` sums to `18`, and `patternCount3D clawField3D .q4_1 = 1`,
so literal `table2AreaLiteral` sums to `73 / 4 = 18.25 ≠ 18`. -/
theorem witness_3D_claw_table2_row10_global :
    surfaceArea3D clawField3D = 18 ∧
    (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2Area p) = 18 ∧
    (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2AreaLiteral p) = 73 / 4 ∧
    (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2AreaLiteral p) ≠
      (surfaceArea3D clawField3D : ℚ) := by
  have hs : ∀ r c z : ℤ, sampleField3D clawField3D r c z =
      decide ((r = 0 ∧ c = 0 ∧ z = 0) ∨ (r = 1 ∧ c = 0 ∧ z = 0) ∨
        (r = 0 ∧ c = 1 ∧ z = 0) ∨ (r = 0 ∧ c = 0 ∧ z = 1)) := by
    intro r c z
    by_cases h : 0 ≤ r ∧ r < 2 ∧ 0 ≤ c ∧ c < 2 ∧ 0 ≤ z ∧ z < 2
    · obtain ⟨ri, rfl⟩ : ∃ ri : Fin 2, r = ri.val := ⟨⟨r.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨ci, rfl⟩ : ∃ ci : Fin 2, c = ci.val := ⟨⟨c.toNat, by omega⟩, by dsimp; omega⟩
      obtain ⟨zi, rfl⟩ : ∃ zi : Fin 2, z = zi.val := ⟨⟨z.toNat, by omega⟩, by dsimp; omega⟩
      rw [sampleField3D_of_lt _ ri.isLt ci.isLt zi.isLt]
      fin_cases ri <;> fin_cases ci <;> fin_cases zi <;> decide
    · rw [sampleField3D_of_out_of_bounds _ (by omega)]
      have hnot : ¬((r = 0 ∧ c = 0 ∧ z = 0) ∨ (r = 1 ∧ c = 0 ∧ z = 0) ∨
          (r = 0 ∧ c = 1 ∧ z = 0) ∨ (r = 0 ∧ c = 0 ∧ z = 1)) := by omega
      simp [hnot]
  have hA : surfaceArea3D clawField3D = 18 := by
    have hAq : (surfaceArea3D clawField3D : ℚ) = 18 := by
      rw [← sum_localArea3D_eq]
      have hcell : ∀ (v : Fin 3 × Fin 3 × Fin 3) (x : Fin 3 → Fin 2),
          (vertexNeighborhood3D clawField3D v).cell x =
            decide (((v.1.val : ℤ) - 1 + (x 0).val = 0 ∧ (v.2.1.val : ℤ) - 1 + (x 1).val = 0 ∧
              (v.2.2.val : ℤ) - 1 + (x 2).val = 0) ∨
             ((v.1.val : ℤ) - 1 + (x 0).val = 1 ∧ (v.2.1.val : ℤ) - 1 + (x 1).val = 0 ∧
              (v.2.2.val : ℤ) - 1 + (x 2).val = 0) ∨
             ((v.1.val : ℤ) - 1 + (x 0).val = 0 ∧ (v.2.1.val : ℤ) - 1 + (x 1).val = 1 ∧
              (v.2.2.val : ℤ) - 1 + (x 2).val = 0) ∨
             ((v.1.val : ℤ) - 1 + (x 0).val = 0 ∧ (v.2.1.val : ℤ) - 1 + (x 1).val = 0 ∧
              (v.2.2.val : ℤ) - 1 + (x 2).val = 1)) := by
        intro v x
        rw [vertexNeighborhood3D_cell, hs]
      have hnat :
          (∑ v : Fin 3 × Fin 3 × Fin 3, ∑ a : Fin 3, ∑ u : Fin 2, ∑ z : Fin 2,
            if (vertexNeighborhood3D clawField3D v).cell (sliceCorner a 0 u z) ≠
                (vertexNeighborhood3D clawField3D v).cell (sliceCorner a 1 u z) then
              (1 : ℕ) else 0) = 72 := by
        simp only [hcell]
        decide
      have hcast :
          (∑ v : Fin 3 × Fin 3 × Fin 3, localArea3D (vertexNeighborhood3D clawField3D v)) =
            (72 : ℚ) / 4 := by
        have h4 :
            4 * (∑ v : Fin 3 × Fin 3 × Fin 3, localArea3D (vertexNeighborhood3D clawField3D v)) =
              72 := by
          rw [Finset.mul_sum]
          simp_rw [four_mul_localArea3D_eq_nat_sum]
          rw [← Nat.cast_sum, hnat]
          norm_num
        linarith
      rw [hcast]; norm_num
    exact_mod_cast hAq
  have hq41 : patternCount3D clawField3D .q4_1 = 1 := by
    rw [patternCount3D_eq_sum]
    have hcenter : vertexNeighborhood3D clawField3D (1, 1, 1) = Pattern3D.q4_1.rep := by
      ext x
      rw [vertexNeighborhood3D_cell, hs]
      have hx : x = cornerOfFin8 (fin8OfCorner x) := by
        rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply, fin8EquivCorner.apply_symm_apply]
      rw [hx]
      generalize fin8OfCorner x = k
      fin_cases k <;> decide
    have hother : ∀ v : Fin 3 × Fin 3 × Fin 3, v ≠ (1, 1, 1) →
        classify3D (vertexNeighborhood3D clawField3D v) ≠ .q4_1 := by
      intro v hne hcls
      have hcard4 : (activeSet3D (vertexNeighborhood3D clawField3D v)).card = 4 := by
        rw [activeSet3D_card_eq_voxelCount, hcls]; rfl
      have hlt4 : (activeSet3D (vertexNeighborhood3D clawField3D v)).card < 4 := by
        have hnat :
            (activeSet3D (vertexNeighborhood3D clawField3D v)).card =
              (Finset.univ.filter fun k : Fin 8 ↦
                (vertexNeighborhood3D clawField3D v).cell (cornerOfFin8 k) = true).card := by
          refine Finset.card_bij (fun x _ ↦ fin8OfCorner x) ?_ ?_ ?_
          · intro x hx
            simp only [mem_activeSet3D_iff] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hb : cornerOfFin8 (fin8OfCorner x) = x := by
              rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply,
                fin8EquivCorner.apply_symm_apply]
            rw [hb]; exact hx
          · intro x₁ _ x₂ _ h
            exact fin8EquivCorner.symm.injective (by simpa [fin8EquivCorner_symm_apply] using h)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨cornerOfFin8 k, (mem_activeSet3D_iff _ _).mpr hk, ?_⟩
            rw [← fin8EquivCorner_apply, ← fin8EquivCorner_symm_apply,
              fin8EquivCorner.symm_apply_apply]
        rw [hnat]
        simp only [vertexNeighborhood3D_cell, hs]
        rcases v with ⟨i, j, k⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hne | decide
      omega
    rw [Finset.sum_eq_single ((1, 1, 1) : Fin 3 × Fin 3 × Fin 3)]
    · rw [hcenter, classify3D_rep]; simp
    · intro v _ hne; simp [hother v hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hrep : (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2Area p) = 18 := by
    rw [← surfaceArea3D_eq_weighted_sum, hA]; norm_num
  have hlit : (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2AreaLiteral p) =
      73 / 4 := by
    have hdiff :
        (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2AreaLiteral p) -
        (∑ p : Pattern3D, (patternCount3D clawField3D p : ℚ) * table2Area p) = 1 / 4 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : Pattern3D,
          (patternCount3D clawField3D p : ℚ) * table2AreaLiteral p -
          (patternCount3D clawField3D p : ℚ) * table2Area p =
          if p = .q4_1 then (patternCount3D clawField3D .q4_1 : ℚ) * (1 / 4) else 0 := by
        intro p
        rw [← mul_sub, table2AreaLiteral_sub_table2Area]
        split_ifs with hp
        · rw [hp]
        · ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [hq41]
    linarith
  refine ⟨hA, hrep, hlit, ?_⟩
  rw [hlit, hA]
  norm_num

end Papers.arxiv_2311_11740
