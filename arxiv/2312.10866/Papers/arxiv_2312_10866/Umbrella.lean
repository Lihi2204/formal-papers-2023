module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Less than
   Equable Triangles on the Eisenstein lattice", arXiv:2312.10866,
   https://arxiv.org/abs/2312.10866. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10866.Defs
public import Papers.arxiv_2312_10866.EisensteinLattice
public import Papers.arxiv_2312_10866.MainTheorem

/-!
# Less than Equable Triangles on the Eisenstein Lattice

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Christian Aebi and Grant Cairns, *Less than Equable Triangles on the Eisenstein lattice*
(`arXiv:2312.10866`, `arXiv:2312.10866v1`).

## Mathematical Overview

A Euclidean triangle is *perimeter-dominant* (*less than equable*) if its perimeter exceeds its
area. On the Eisenstein lattice $\mathbb{Z}[1, \omega] \subset \mathbb{C}$ (where
$\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$), the natural analogue of Heronian triangles consists
of Euclidean triangles with side lengths in $\sqrt{3}\,\mathbb{N}_{>0}$ and area in
$\frac{\sqrt{3}}{4}\,\mathbb{N}_{>0}$ (`IsEisensteinHeronTriangle`). This formalization establishes:

1. **Euclidean triangle invariants and lattice foundations**
   (`Papers.arxiv_2312_10866.Defs`):
   metric perimeter and semiperimeter on `Affine.Triangle ℝ P`, dimension-free Heron area
   identities, relabelling-invariant side lengths (`HasSideLengths`), perimeter-dominance
   (`IsPerimeterDominant`), equability (`IsEquable`), Heron and Eisenstein--Heron predicates, and
   the complex integer and Eisenstein lattices (showing that no `IsEisensteinHeronTriangle` can
   have vertices on $\mathbb{Z}[i]$).
2. **Complete classification, geometric invariants, and Pell parametrizations**
   (`Papers.arxiv_2312_10866.MainTheorem`):
   the Diophantine excess reduction `diophantine_uvw_iff`, the bidirectional classification theorem
   `isPerimeterDominant_and_isEisensteinHeronTriangle_iff` characterizing all perimeter-dominant
   Eisenstein--Heron triangles in arbitrary Euclidean affine spaces as the equilateral triangle of
   side length $3\sqrt{3}$ together with three pairwise disjoint infinite families governed by
   $4x^2 - 3y^2 = 1$, $x^2 - 3y^2 = 1$, and $4x^2 - 15y^2 = 1$, exact perimeter and area formulas,
   the characterization `exists_volume_eq_nat_mul_sqrt_three_iff` of areas in
   $\sqrt{3}\,\mathbb{N}_{>0}$, and complete Chebyshev recurrences, initial terms, and infinitude
   proofs for OEIS sequences A094347, A001075, and A302329.
3. **Equilateral unit-triangle tiling, lattice realizability, and illustrated examples**
   (`Papers.arxiv_2312_10866.EisensteinLattice`):
   the covering of $\mathbb{C}$ by unit-side equilateral tiles with vertex set `eisensteinLattice`,
   automatic $\frac{\sqrt{3}}{4}\,\mathbb{N}_{>0}$ area integrality for all Eisenstein lattice
   triangles, Euclidean-domain norm factorization in $\mathbb{Z}[\tau]$ proving that every
   `IsEisensteinHeronTriangle` admits a congruent realization with vertices on `eisensteinLattice`,
   closed-form lattice realizations for all three infinite families, and exact coordinates and
   geometric properties of all five illustrated examples.

## Main declarations

* `Papers.arxiv_2312_10866.isPerimeterDominant_and_isEisensteinHeronTriangle_iff`
* `Papers.arxiv_2312_10866.exists_volume_eq_nat_mul_sqrt_three_iff`
* `Papers.arxiv_2312_10866.IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices`
* `Papers.arxiv_2312_10866.hasEisensteinVertices_isPerimeterDominant_and_sides_iff`
* `Papers.arxiv_2312_10866.exists_hasEisensteinVertices_of_all_branches`

## Source correspondence

* `main.tex` (`arXiv:2312.10866`, `arXiv:2312.10866v1`):
  - Section 1, *Introduction* (lines 50--57): `Papers.arxiv_2312_10866.Defs`.
  - Section 2, *The Main Theorem* (`\label{T:main}`, Remarks 1--2, lines 58--162):
    `Papers.arxiv_2312_10866.Defs` and `Papers.arxiv_2312_10866.MainTheorem`.
  - Figure 1 (`\label{F}`, lines 167--237) and Section 3, *The Eisenstein Lattice*
    (lines 241--246): `Papers.arxiv_2312_10866.Defs`,
    `Papers.arxiv_2312_10866.EisensteinLattice`, and the synthesis theorems below.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10866

/-- For a triangle `T : Affine.Triangle ℝ ℂ` with vertices on `eisensteinLattice`, `T` is
perimeter-dominant with all three side lengths in $\sqrt{3}\,\mathbb{N}_{>0}$ if and only if `T`
is the equilateral triangle of side length $3\sqrt{3}$ or belongs to one of the three Pell-type
infinite families. -/
theorem hasEisensteinVertices_isPerimeterDominant_and_sides_iff {T : Affine.Triangle ℝ ℂ}
    (hV : HasEisensteinVertices T) :
    (IsPerimeterDominant T ∧
      ∀ i j : Fin 3, i ≠ j →
        ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ) * Real.sqrt 3) ↔
      HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3)) ∨
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 ∧
        HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
          (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) := by
  rw [← hasEisensteinVertices_isEisensteinHeronTriangle_iff hV,
    isPerimeterDominant_and_isEisensteinHeronTriangle_iff]

/-- Every classification branch admits an explicit perimeter-dominant Eisenstein--Heron realization
with vertices directly on `eisensteinLattice`. -/
theorem exists_hasEisensteinVertices_of_all_branches :
    (∃ T : Affine.Triangle ℝ ℂ, HasEisensteinVertices T ∧ IsPerimeterDominant T ∧
      IsEisensteinHeronTriangle T ∧
      HasSideLengths T (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3)) ∧
    (∀ x y : ℕ, 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ ℂ, HasEisensteinVertices T ∧ IsPerimeterDominant T ∧
        IsEisensteinHeronTriangle T ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3)) ∧
    (∀ x y : ℕ, 0 < y → (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ ℂ, HasEisensteinVertices T ∧ IsPerimeterDominant T ∧
        IsEisensteinHeronTriangle T ∧
        HasSideLengths T ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3)) ∧
    (∀ x y : ℕ, 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1 →
      ∃ T : Affine.Triangle ℝ ℂ, HasEisensteinVertices T ∧ IsPerimeterDominant T ∧
        IsEisensteinHeronTriangle T ∧
        HasSideLengths T (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3)
          (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3) (3 * Real.sqrt 3)) := by
  refine ⟨?_, fun x y h ↦ ?_, fun x y hy h ↦ ?_, fun x y h ↦ ?_⟩
  · obtain ⟨hV, hS, -, -, hEH, hPD⟩ := fig1EquilateralThree_properties
    exact ⟨fig1EquilateralThree, hV, hPD, hEH, hS⟩
  · obtain ⟨hEH, hPD⟩ := isEisensteinHeron_and_perimeterDominant_caseAEisensteinTriangle h
    exact ⟨caseAEisensteinTriangle y, hasEisensteinVertices_caseAEisensteinTriangle y,
      hPD, hEH, hasSideLengths_caseAEisensteinTriangle h⟩
  · obtain ⟨hEH, hPD⟩ := isEisensteinHeron_and_perimeterDominant_caseBEisensteinTriangle hy h
    exact ⟨caseBEisensteinTriangle y hy, hasEisensteinVertices_caseBEisensteinTriangle hy,
      hPD, hEH, hasSideLengths_caseBEisensteinTriangle hy h⟩
  · obtain ⟨hEH, hPD⟩ := isEisensteinHeron_and_perimeterDominant_caseCEisensteinTriangle h
    exact ⟨caseCEisensteinTriangle x y, hasEisensteinVertices_caseCEisensteinTriangle x y,
      hPD, hEH, hasSideLengths_caseCEisensteinTriangle h⟩

end Papers.arxiv_2312_10866
