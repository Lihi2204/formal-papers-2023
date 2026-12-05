module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A fundamental
   property of the Fermat-Torricelli point for tetrahedra in the three dimensional Euclidean
   Space", arXiv:2307.00034 (arXiv:2307.00034v1), https://arxiv.org/abs/2307.00034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_00034.EuclideanConstruction

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Unsolvability of the Fermat--Torricelli Problem for Tetrahedra by Euclidean Constructions

This module proves under standard Lean axioms that the Fermat--Torricelli location problem for
non-degenerate tetrahedra in $\mathbb{R}^3$ is not in general solvable by three-dimensional
straightedge-and-compass (Euclidean) constructions.

Specifically, we construct an explicit integer-coordinate tetrahedron `unsolvableTetrahedron` in
$\mathbb{R}^3$ with vertices $(1, 0, 0)$, $(0, 0, 2)$, $(0, 1, 0)$, and $(0, -1, 0)$, establish
that it lies strictly in the interior Fermat--Torricelli regime (`IsFermatTorricelliCase`), prove by
reflection symmetry and positive barycentric weights that its Fermat--Torricelli point $A_0 = (x, 0,
z)$ satisfies $0 < x < 1$ and $0 < z < 2$, eliminate the radial distances and vertical coordinate
from the unit-vector balancing equations $\sum_{i=0}^{3} \vec{u}(A_0, A_i) = 0$ via an exact
polynomial Bézout identity to derive $16 x^3 - 48 x^2 + 37 x - 8 = 0$, prove irreducibility of the
monic cubic $X^3 - 12 X^2 + 37 X - 32 \in \mathbb{Q}[X]$ via Gauss's rational-root reduction and
reduction modulo $5$, deduce $[\mathbb{Q}(x) : \mathbb{Q}] = 3$, and apply the three-dimensional
Wantzel $2$-power degree obstruction (`exists_finrank_dvd_two_pow_of_isEuclideanConstructible`) to
conclude that `fermatPoint unsolvableTetrahedron` is not Euclidean constructible from its vertices
(nor from the set of all rational-coordinate points in $\mathbb{R}^3$).

## Main declarations

* `Papers.arxiv_2307_00034.unsolvableVertices`,
  `Papers.arxiv_2307_00034.affineIndependent_unsolvableVertices`,
  `Papers.arxiv_2307_00034.unsolvableTetrahedron`:
  explicit integer-coordinate tetrahedron with vertices $(1, 0, 0)$, $(0, 0, 2)$, $(0, 1, 0)$, and
  $(0, -1, 0)$ in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2307_00034.coordsInField_bot_unsolvableTetrahedron`,
  `Papers.arxiv_2307_00034.isFermatTorricelliCase_unsolvableTetrahedron`:
  rationality of all vertex coordinates and verification of Sturm--Lindelöf / Kupitz--Martini
  Case (I).
* `Papers.arxiv_2307_00034.fermatPoint_unsolvableTetrahedron_coord_one`,
  `Papers.arxiv_2307_00034.fermatPoint_unsolvableTetrahedron_coord_zero_pos`,
  `Papers.arxiv_2307_00034.fermatPoint_unsolvableTetrahedron_coord_zero_lt_one`,
  `Papers.arxiv_2307_00034.fermatPoint_unsolvableTetrahedron_coord_two_pos`,
  `Papers.arxiv_2307_00034.fermatPoint_unsolvableTetrahedron_coord_two_lt_two`:
  reflection symmetry $y = 0$ and strict interior bounds $0 < x < 1$, $0 < z < 2$ for the
  Fermat--Torricelli point.
* `Papers.arxiv_2307_00034.cubic_fermatPoint_unsolvableTetrahedron`:
  exact cubic relation $16 x^3 - 48 x^2 + 37 x - 8 = 0$ for the first coordinate $x$ of
  `fermatPoint unsolvableTetrahedron`.
* `Papers.arxiv_2307_00034.unsolvableCubic`,
  `Papers.arxiv_2307_00034.not_isRoot_unsolvableCubic`,
  `Papers.arxiv_2307_00034.irreducible_unsolvableCubic`,
  `Papers.arxiv_2307_00034.minpoly_four_mul_fermatPoint_unsolvableTetrahedron`,
  `Papers.arxiv_2307_00034.finrank_rat_adjoin_fermatPoint_unsolvableTetrahedron`:
  irreducibility of $X^3 - 12 X^2 + 37 X - 32$ over $\mathbb{Q}$ and exact extension degree
  $[\mathbb{Q}(x) : \mathbb{Q}] = 3$.
* `Papers.arxiv_2307_00034.not_isEuclideanConstructible_from_rational_unsolvableTetrahedron`,
  `Papers.arxiv_2307_00034.not_isEuclideanConstructible_unsolvableTetrahedron`,
  `Papers.arxiv_2307_00034.exists_tetrahedron_not_isEuclideanConstructible_fermatPoint`,
  `Papers.arxiv_2307_00034.unsolvability_fermatTorricelli_tetrahedron`,
  `Papers.arxiv_2307_00034.unsolvability_fermatTorricelli_tetrahedron_over_rationalPoints`:
  unsolvability of the tetrahedral Fermat--Torricelli problem by Euclidean constructions in
  $\mathbb{R}^3$.

## Source correspondence

* `main.tex` (`arXiv:2307.00034v1`), Section 3:
  - Main Result 2 and `\label{unsolvabilityFTtetrahedron}`:
    `not_isEuclideanConstructible_from_rational_unsolvableTetrahedron`,
    `not_isEuclideanConstructible_unsolvableTetrahedron`,
    `exists_tetrahedron_not_isEuclideanConstructible_fermatPoint`,
    `unsolvability_fermatTorricelli_tetrahedron`,
    `unsolvability_fermatTorricelli_tetrahedron_over_rationalPoints`.

## Formalization Notes

* In `arXiv:2307.00034v1`, Section 3 (`\label{unsolvabilityFTtetrahedron}`, lines 354--360), the
  theorem statement itself is true (and cited in Section 1 to Bajaj, Mehlhos, and Cockayne--Melzak),
  whereas the brief proof paragraph in lines 358--360 substitutes the equal-angle relations into the
  six-ray cosine relation and concludes unsolvability solely from the
  appearance of an implicit angle relation without establishing an algebraic degree obstruction
  over $\mathbb{Q}$. Here `\label{unsolvabilityFTtetrahedron}` is proved unconditionally under
  standard Lean axioms via Wantzel's quadratic-tower degree bound and an explicit integer-coordinate
  tetrahedron whose Fermat--Torricelli point generates a degree-$3$ field extension of $\mathbb{Q}$.
-/

@[expose] public section

open Metric Set
open scoped Affine IntermediateField Polynomial RealInnerProductSpace

namespace Papers.arxiv_2307_00034

/-! ### 1. Explicit Integer-Coordinate Tetrahedron `unsolvableTetrahedron` -/

/-- Explicit integer-coordinate vertices $(1, 0, 0)$, $(0, 0, 2)$, $(0, 1, 0)$, and $(0, -1, 0)$ in
$\mathbb{R}^3$ forming a non-degenerate Fermat--Torricelli tetrahedron whose Fermat point is not
Euclidean constructible. -/
noncomputable def unsolvableVertices : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![0, 0, 2]
  | 2 => WithLp.toLp 2 ![0, 1, 0]
  | 3 => WithLp.toLp 2 ![0, -1, 0]

/-- Definitional unfolding of `unsolvableVertices`. -/
theorem unsolvableVertices_def (i : Fin 4) :
    unsolvableVertices i =
      match i with
      | 0 => WithLp.toLp 2 ![1, 0, 0]
      | 1 => WithLp.toLp 2 ![0, 0, 2]
      | 2 => WithLp.toLp 2 ![0, 1, 0]
      | 3 => WithLp.toLp 2 ![0, -1, 0] := rfl

/-- Evaluation of `unsolvableVertices` at vertex `0`. -/
@[simp, grind =]
theorem unsolvableVertices_zero : unsolvableVertices 0 = WithLp.toLp 2 ![1, 0, 0] := rfl

/-- Evaluation of `unsolvableVertices` at vertex `1`. -/
@[simp, grind =]
theorem unsolvableVertices_one : unsolvableVertices 1 = WithLp.toLp 2 ![0, 0, 2] := rfl

/-- Evaluation of `unsolvableVertices` at vertex `2`. -/
@[simp, grind =]
theorem unsolvableVertices_two : unsolvableVertices 2 = WithLp.toLp 2 ![0, 1, 0] := rfl

/-- Evaluation of `unsolvableVertices` at vertex `3`. -/
@[simp, grind =]
theorem unsolvableVertices_three : unsolvableVertices 3 = WithLp.toLp 2 ![0, -1, 0] := rfl

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl

private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl

private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- The four points `unsolvableVertices` are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_unsolvableVertices :
    AffineIndependent ℝ unsolvableVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 0}),
    g x • (unsolvableVertices x -ᵥ unsolvableVertices 0) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : -g ⟨1, by decide⟩ - g ⟨2, by decide⟩ - g ⟨3, by decide⟩ = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_zero] at h0
    linarith
  have hc1 : g ⟨2, by decide⟩ - g ⟨3, by decide⟩ = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_one] at h1
    linarith
  have hc2 : 2 * g ⟨1, by decide⟩ = 0 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      smul_eq_mul, unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_two] at h2
    linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · change g ⟨1, _⟩ = 0; linarith
  · change g ⟨2, _⟩ = 0; linarith
  · change g ⟨3, _⟩ = 0; linarith

/-- Explicit integer-coordinate tetrahedron in $\mathbb{R}^3$ with vertices $(1, 0, 0)$,
$(0, 0, 2)$, $(0, 1, 0)$, and $(0, -1, 0)$. -/
noncomputable def unsolvableTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨unsolvableVertices, affineIndependent_unsolvableVertices⟩

/-- Definitional unfolding of `unsolvableTetrahedron`. -/
theorem unsolvableTetrahedron_def :
    unsolvableTetrahedron = ⟨unsolvableVertices, affineIndependent_unsolvableVertices⟩ := rfl

/-- The vertex family of `unsolvableTetrahedron` is `unsolvableVertices`. -/
@[simp, grind =]
theorem unsolvableTetrahedron_points :
    unsolvableTetrahedron.points = unsolvableVertices := rfl

/-- Every vertex of `unsolvableVertices` has rational coordinates (`⊥ : IntermediateField ℚ ℝ`). -/
theorem coordsInField_bot_unsolvableVertices (i : Fin 4) :
    CoordsInField (⊥ : IntermediateField ℚ ℝ) (unsolvableVertices i) := by
  intro c
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · exact (⊥ : IntermediateField ℚ ℝ).one_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · simp
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).one_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem
  · exact (⊥ : IntermediateField ℚ ℝ).neg_mem (⊥ : IntermediateField ℚ ℝ).one_mem
  · exact (⊥ : IntermediateField ℚ ℝ).zero_mem

/-- Every point in the vertex range of `unsolvableTetrahedron` has coordinates in
`⊥ : IntermediateField ℚ ℝ`. -/
theorem coordsInField_bot_unsolvableTetrahedron :
    ∀ p ∈ Set.range unsolvableTetrahedron.points, CoordsInField (⊥ : IntermediateField ℚ ℝ) p := by
  rintro _ ⟨i, rfl⟩
  exact coordsInField_bot_unsolvableVertices i

private lemma one_lt_norm_of_one_lt_abs_coord {w : EuclideanSpace ℝ (Fin 3)} {k : Fin 3}
    (hk : 1 < |w k|) : 1 < ‖w‖ := by
  have hsq : 1 < (w k) ^ 2 := by
    have habs : (1 : ℝ) ^ 2 < |w k| ^ 2 := sq_lt_sq.mpr (by simpa using hk)
    simpa [sq_abs] using habs
  have hnorm_sq : 1 < ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  nlinarith [norm_nonneg w]

private lemma norm_unsolvable_zero_sub_one :
    ‖unsolvableVertices 0 - unsolvableVertices 1‖ = Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

private lemma norm_unsolvable_zero_sub_two :
    ‖unsolvableVertices 0 - unsolvableVertices 2‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

private lemma norm_unsolvable_zero_sub_three :
    ‖unsolvableVertices 0 - unsolvableVertices 3‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

private lemma norm_unsolvable_one_sub_two :
    ‖unsolvableVertices 1 - unsolvableVertices 2‖ = Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

private lemma norm_unsolvable_one_sub_three :
    ‖unsolvableVertices 1 - unsolvableVertices 3‖ = Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

private lemma norm_unsolvable_two_sub_three :
    ‖unsolvableVertices 2 - unsolvableVertices 3‖ = 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp; norm_num

/-- `unsolvableTetrahedron` satisfies the Sturm--Lindelöf / Kupitz--Martini Case (I) condition
`IsFermatTorricelliCase`, so its Fermat point lies strictly inside the tetrahedron. -/
theorem isFermatTorricelliCase_unsolvableTetrahedron :
    IsFermatTorricelliCase unsolvableTetrahedron := by
  rw [isFermatTorricelliCase_iff]
  intro i
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hinv_sqrt2 : (2 : ℝ)⁻¹ < (Real.sqrt 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) hsqrt2_lt
  have hsqrt5_lt : Real.sqrt 5 < 6 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hinv_sqrt5 : (6 : ℝ)⁻¹ < (Real.sqrt 5)⁻¹ :=
    inv_strictAnti₀ (by positivity) hsqrt5_lt
  have hinv5_pos : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have hinv2_pos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [unsolvableTetrahedron_points, herase, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), unitDir_def, unitDir_def, unitDir_def,
      norm_unsolvable_zero_sub_one, norm_unsolvable_zero_sub_two, norm_unsolvable_zero_sub_three]
    refine one_lt_norm_of_one_lt_abs_coord (k := 0) ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  · have herase : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have hn10 : ‖unsolvableVertices 1 - unsolvableVertices 0‖ = Real.sqrt 5 := by
      rw [norm_sub_rev, norm_unsolvable_zero_sub_one]
    rw [unsolvableTetrahedron_points, herase, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), unitDir_def, unitDir_def, unitDir_def, hn10,
      norm_unsolvable_one_sub_two, norm_unsolvable_one_sub_three]
    refine one_lt_norm_of_one_lt_abs_coord (k := 2) ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_two]
    rw [abs_of_pos (by linarith)]
    linarith
  · have herase : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have hn20 : ‖unsolvableVertices 2 - unsolvableVertices 0‖ = Real.sqrt 2 := by
      rw [norm_sub_rev, norm_unsolvable_zero_sub_two]
    have hn21 : ‖unsolvableVertices 2 - unsolvableVertices 1‖ = Real.sqrt 5 := by
      rw [norm_sub_rev, norm_unsolvable_one_sub_two]
    rw [unsolvableTetrahedron_points, herase, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), unitDir_def, unitDir_def, unitDir_def, hn20, hn21,
      norm_unsolvable_two_sub_three]
    refine one_lt_norm_of_one_lt_abs_coord (k := 1) ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_one]
    rw [abs_of_pos (by linarith)]
    linarith
  · have herase : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    have hn30 : ‖unsolvableVertices 3 - unsolvableVertices 0‖ = Real.sqrt 2 := by
      rw [norm_sub_rev, norm_unsolvable_zero_sub_three]
    have hn31 : ‖unsolvableVertices 3 - unsolvableVertices 1‖ = Real.sqrt 5 := by
      rw [norm_sub_rev, norm_unsolvable_one_sub_three]
    have hn32 : ‖unsolvableVertices 3 - unsolvableVertices 2‖ = 2 := by
      rw [norm_sub_rev, norm_unsolvable_two_sub_three]
    rw [unsolvableTetrahedron_points, herase, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), unitDir_def, unitDir_def, unitDir_def, hn30, hn31, hn32]
    refine one_lt_norm_of_one_lt_abs_coord (k := 1) ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three, vec3_one]
    rw [abs_of_neg (by linarith)]
    linarith

/-! ### 2. Reflection Symmetry and Strict Interior Coordinate Bounds -/

/-- By reflection symmetry across the plane $y = 0$ swapping vertices `2` and `3`, the second
coordinate of `fermatPoint unsolvableTetrahedron` vanishes. -/
theorem fermatPoint_unsolvableTetrahedron_coord_one :
    fermatPoint unsolvableTetrahedron 1 = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) := fermatPoint unsolvableTetrahedron
  let p' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p 0, -p 1, p 2]
  have hd0 : dist (unsolvableVertices 0) p' = dist (unsolvableVertices 0) p := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp only [Real.dist_eq, sq_abs, unsolvableVertices_zero, p', WithLp.ofLp_toLp, vec3_zero,
      vec3_one, vec3_two]
    ring
  have hd1 : dist (unsolvableVertices 1) p' = dist (unsolvableVertices 1) p := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp only [Real.dist_eq, sq_abs, unsolvableVertices_one, p', WithLp.ofLp_toLp, vec3_zero,
      vec3_one, vec3_two]
    ring
  have hd2 : dist (unsolvableVertices 2) p' = dist (unsolvableVertices 3) p := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp only [Real.dist_eq, sq_abs, unsolvableVertices_two, unsolvableVertices_three, p',
      WithLp.ofLp_toLp, vec3_zero, vec3_one, vec3_two]
    ring
  have hd3 : dist (unsolvableVertices 3) p' = dist (unsolvableVertices 2) p := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp only [Real.dist_eq, sq_abs, unsolvableVertices_two, unsolvableVertices_three, p',
      WithLp.ofLp_toLp, vec3_zero, vec3_one, vec3_two]
    ring
  have hsum_eq : PaperLib.Metric.fermatSteinerSum unsolvableTetrahedron.points p' =
      PaperLib.Metric.fermatSteinerSum unsolvableTetrahedron.points p := by
    rw [PaperLib.Metric.fermatSteinerSum_def, PaperLib.Metric.fermatSteinerSum_def,
      unsolvableTetrahedron_points, Fin.sum_univ_four, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    ring
  have hp_eq : p = p' := eq_fermatPoint_of_forall_le fun x ↦ by
    rw [hsum_eq]
    exact fermatSteinerSum_fermatPoint_le unsolvableTetrahedron x
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hp_eq
  simp only [p', vec3_one] at h1
  linarith

private lemma fermatPoint_unsolvableTetrahedron_coord_zero_eq_weight :
    fermatPoint unsolvableTetrahedron 0 = fermatBarycentricWeights unsolvableTetrahedron 0 := by
  have hcomb :=
    sum_fermatBarycentricWeights_smul_eq_fermatPoint isFermatTorricelliCase_unsolvableTetrahedron
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hcomb
  rw [Fin.sum_univ_four] at h0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unsolvableTetrahedron_points,
    unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
    unsolvableVertices_three, vec3_zero] at h0
  linarith

private lemma fermatPoint_unsolvableTetrahedron_coord_two_eq_two_mul_weight :
    fermatPoint unsolvableTetrahedron 2 =
      2 * fermatBarycentricWeights unsolvableTetrahedron 1 := by
  have hcomb :=
    sum_fermatBarycentricWeights_smul_eq_fermatPoint isFermatTorricelliCase_unsolvableTetrahedron
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcomb
  rw [Fin.sum_univ_four] at h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unsolvableTetrahedron_points,
    unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
    unsolvableVertices_three, vec3_two] at h2
  linarith

/-- The first coordinate of `fermatPoint unsolvableTetrahedron` is strictly positive. -/
theorem fermatPoint_unsolvableTetrahedron_coord_zero_pos :
    0 < fermatPoint unsolvableTetrahedron 0 := by
  rw [fermatPoint_unsolvableTetrahedron_coord_zero_eq_weight]
  exact fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 0

/-- The first coordinate of `fermatPoint unsolvableTetrahedron` is strictly less than `1`. -/
theorem fermatPoint_unsolvableTetrahedron_coord_zero_lt_one :
    fermatPoint unsolvableTetrahedron 0 < 1 := by
  rw [fermatPoint_unsolvableTetrahedron_coord_zero_eq_weight]
  have hsum := sum_fermatBarycentricWeights isFermatTorricelliCase_unsolvableTetrahedron
  rw [Fin.sum_univ_four] at hsum
  have hw1 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 1
  have hw2 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 2
  have hw3 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 3
  linarith

/-- The third coordinate of `fermatPoint unsolvableTetrahedron` is strictly positive. -/
theorem fermatPoint_unsolvableTetrahedron_coord_two_pos :
    0 < fermatPoint unsolvableTetrahedron 2 := by
  rw [fermatPoint_unsolvableTetrahedron_coord_two_eq_two_mul_weight]
  have hw1 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 1
  linarith

/-- The third coordinate of `fermatPoint unsolvableTetrahedron` is strictly less than `2`. -/
theorem fermatPoint_unsolvableTetrahedron_coord_two_lt_two :
    fermatPoint unsolvableTetrahedron 2 < 2 := by
  rw [fermatPoint_unsolvableTetrahedron_coord_two_eq_two_mul_weight]
  have hsum := sum_fermatBarycentricWeights isFermatTorricelliCase_unsolvableTetrahedron
  rw [Fin.sum_univ_four] at hsum
  have hw0 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 0
  have hw2 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 2
  have hw3 := fermatBarycentricWeights_pos isFermatTorricelliCase_unsolvableTetrahedron 3
  linarith

/-! ### 3. Balancing Elimination and Cubic Equation for the First Coordinate -/

private lemma polynomial_elimination_unsolvableTetrahedron {x z : ℝ}
    (hP1 : z ^ 2 * (x ^ 2 + (2 - z) ^ 2) - 4 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2) = 0)
    (hP2 : (2 - 2 * x - z) ^ 2 * (x ^ 2 + z ^ 2 + 1) -
      16 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2) = 0) :
    320 * x ^ 5 * (x - 1) ^ 4 * (16 * x ^ 3 - 48 * x ^ 2 + 37 * x - 8) = 0 := by
  let A : ℝ :=
    (40 * x - 434 * x ^ 2 + 1964 * x ^ 3 - 4858 * x ^ 4 + 6760 * x ^ 5 - 5470 * x ^ 6 +
        3652 * x ^ 7 - 3190 * x ^ 8 + 2016 * x ^ 9 - 480 * x ^ 10) +
      (-20 * x + 157 * x ^ 2 - 505 * x ^ 3 + 1090 * x ^ 4 - 2046 * x ^ 5 + 2629 * x ^ 6 -
        1865 * x ^ 7 + 640 * x ^ 8 - 80 * x ^ 9) * z +
      (40 * x - 434 * x ^ 2 + 1924 * x ^ 3 - 4680 * x ^ 4 + 6692 * x ^ 5 - 5590 * x ^ 6 +
        2528 * x ^ 7 - 480 * x ^ 8) * z ^ 2 +
      (-20 * x + 157 * x ^ 2 - 485 * x ^ 3 + 805 * x ^ 4 - 761 * x ^ 5 + 384 * x ^ 6 -
        80 * x ^ 7) * z ^ 3
  let B : ℝ :=
    (40 * x ^ 3 - 434 * x ^ 4 + 1444 * x ^ 5 - 1920 * x ^ 6 + 692 * x ^ 7 + 690 * x ^ 8 -
        672 * x ^ 9 + 160 * x ^ 10) +
      (20 * x ^ 3 - 237 * x ^ 4 + 645 * x ^ 5 - 885 * x ^ 6 + 761 * x ^ 7 - 384 * x ^ 8 +
        80 * x ^ 9) * z +
      (-40 * x + 354 * x ^ 2 - 1296 * x ^ 3 + 2740 * x ^ 4 - 3472 * x ^ 5 + 2546 * x ^ 6 -
        992 * x ^ 7 + 160 * x ^ 8) * z ^ 2 +
      (20 * x - 157 * x ^ 2 + 485 * x ^ 3 - 805 * x ^ 4 + 761 * x ^ 5 - 384 * x ^ 6 +
        80 * x ^ 7) * z ^ 3
  linear_combination A * hP1 + B * hP2

/-- **Exact cubic relation**: the first coordinate $x$ of `fermatPoint unsolvableTetrahedron`
satisfies $16 x^3 - 48 x^2 + 37 x - 8 = 0$. -/
theorem cubic_fermatPoint_unsolvableTetrahedron :
    16 * (fermatPoint unsolvableTetrahedron 0) ^ 3 -
      48 * (fermatPoint unsolvableTetrahedron 0) ^ 2 +
      37 * (fermatPoint unsolvableTetrahedron 0) - 8 = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) := fermatPoint unsolvableTetrahedron
  let x : ℝ := p 0
  let z : ℝ := p 2
  have hp1 : p 1 = 0 := fermatPoint_unsolvableTetrahedron_coord_one
  let r₁ : ℝ := ‖unsolvableVertices 0 - p‖
  let r₂ : ℝ := ‖unsolvableVertices 1 - p‖
  let r₃ : ℝ := ‖unsolvableVertices 2 - p‖
  let r₄ : ℝ := ‖unsolvableVertices 3 - p‖
  have hne := fermatPoint_ne_vertex_of_isFermatTorricelliCase
    isFermatTorricelliCase_unsolvableTetrahedron
  have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne 0).symm)
  have hr₂_pos : 0 < r₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne 1).symm)
  have hr₃_pos : 0 < r₃ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne 2).symm)
  have hr₁_sq : r₁ ^ 2 = (1 - x) ^ 2 + z ^ 2 := by
    dsimp [r₁, x, z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, hp1]
    ring
  have hr₂_sq : r₂ ^ 2 = x ^ 2 + (2 - z) ^ 2 := by
    dsimp [r₂, x, z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, hp1]
    ring
  have hr₃_sq : r₃ ^ 2 = x ^ 2 + z ^ 2 + 1 := by
    dsimp [r₃, x, z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, hp1]
    ring
  have hr₄_sq : r₄ ^ 2 = x ^ 2 + z ^ 2 + 1 := by
    dsimp [r₄, x, z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, hp1]
    ring
  have hr₄_eq : r₄ = r₃ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hr₄_sq.trans hr₃_sq.symm)
  have hbal := sum_unitDir_fermatPoint_eq_zero isFermatTorricelliCase_unsolvableTetrahedron
  rw [unsolvableTetrahedron_points, Fin.sum_univ_four] at hbal
  have heq0 : r₁⁻¹ * (1 - x) - r₂⁻¹ * x - 2 * (r₃⁻¹ * x) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hbal
    simp only [unitDir_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three] at h0
    change r₁⁻¹ * (1 - x) + r₂⁻¹ * (0 - x) + r₃⁻¹ * (0 - x) + r₄⁻¹ * (0 - x) = 0 at h0
    rw [hr₄_eq] at h0
    linarith
  have heq2 : -r₁⁻¹ * z + r₂⁻¹ * (2 - z) - 2 * (r₃⁻¹ * z) = 0 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hbal
    simp only [unitDir_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, unsolvableVertices_zero, unsolvableVertices_one, unsolvableVertices_two,
      unsolvableVertices_three] at h2
    change r₁⁻¹ * (0 - z) + r₂⁻¹ * (2 - z) + r₃⁻¹ * (0 - z) + r₄⁻¹ * (0 - z) = 0 at h2
    rw [hr₄_eq] at h2
    linarith
  have hrel12_inv : r₁⁻¹ * z - 2 * (r₂⁻¹ * x) = 0 := by
    linear_combination z * heq0 - x * heq2
  have hrel12 : z * r₂ = 2 * x * r₁ := by
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    have hr₂_ne : r₂ ≠ 0 := hr₂_pos.ne'
    have hmul : r₁ * r₂ * (r₁⁻¹ * z - 2 * (r₂⁻¹ * x)) = 0 := by rw [hrel12_inv, mul_zero]
    field_simp [hr₁_ne, hr₂_ne] at hmul
    linarith
  have hP1 : z ^ 2 * (x ^ 2 + (2 - z) ^ 2) - 4 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2) = 0 := by
    have hsq : (z * r₂) ^ 2 = (2 * x * r₁) ^ 2 := by rw [hrel12]
    calc
      z ^ 2 * (x ^ 2 + (2 - z) ^ 2) - 4 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2)
        = z ^ 2 * r₂ ^ 2 - 4 * x ^ 2 * r₁ ^ 2 := by rw [← hr₁_sq, ← hr₂_sq]
      _ = (z * r₂) ^ 2 - (2 * x * r₁) ^ 2 := by ring
      _ = 0 := by rw [hsq, sub_self]
  have hrel13_inv : r₁⁻¹ * (2 - 2 * x - z) - 4 * (r₃⁻¹ * x) = 0 := by
    linear_combination 2 * heq0 - hrel12_inv
  have hrel13 : (2 - 2 * x - z) * r₃ = 4 * x * r₁ := by
    have hr₁_ne : r₁ ≠ 0 := hr₁_pos.ne'
    have hr₃_ne : r₃ ≠ 0 := hr₃_pos.ne'
    have hmul : r₁ * r₃ * (r₁⁻¹ * (2 - 2 * x - z) - 4 * (r₃⁻¹ * x)) = 0 := by
      rw [hrel13_inv, mul_zero]
    field_simp [hr₁_ne, hr₃_ne] at hmul
    linarith
  have hP2 : (2 - 2 * x - z) ^ 2 * (x ^ 2 + z ^ 2 + 1) -
      16 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2) = 0 := by
    have hsq : ((2 - 2 * x - z) * r₃) ^ 2 = (4 * x * r₁) ^ 2 := by rw [hrel13]
    calc
      (2 - 2 * x - z) ^ 2 * (x ^ 2 + z ^ 2 + 1) - 16 * x ^ 2 * ((1 - x) ^ 2 + z ^ 2)
        = (2 - 2 * x - z) ^ 2 * r₃ ^ 2 - 16 * x ^ 2 * r₁ ^ 2 := by rw [← hr₁_sq, ← hr₃_sq]
      _ = ((2 - 2 * x - z) * r₃) ^ 2 - (4 * x * r₁) ^ 2 := by ring
      _ = 0 := by rw [hsq, sub_self]
  have helim := polynomial_elimination_unsolvableTetrahedron hP1 hP2
  have hx_pos : 0 < x := fermatPoint_unsolvableTetrahedron_coord_zero_pos
  have hx_lt_one : x < 1 := fermatPoint_unsolvableTetrahedron_coord_zero_lt_one
  have hfac_ne : 320 * x ^ 5 * (x - 1) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hx_pos.ne'))
      (pow_ne_zero 4 (sub_ne_zero.mpr hx_lt_one.ne))
  exact (mul_eq_zero.mp helim).resolve_left hfac_ne

/-! ### 4. Irreducibility and Cubic Extension Degree over $\mathbb{Q}$ -/

/-- The monic cubic polynomial $X^3 - 12 X^2 + 37 X - 32 \in \mathbb{Q}[X]$ satisfied by
$4 x = 4 \cdot \mathrm{fermatPoint}(\mathrm{unsolvableTetrahedron})_0$. -/
noncomputable def unsolvableCubic : Polynomial ℚ :=
  Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 37 * Polynomial.X - 32

/-- Definitional unfolding of `unsolvableCubic`. -/
theorem unsolvableCubic_def :
    unsolvableCubic = Polynomial.X ^ 3 - 12 * Polynomial.X ^ 2 + 37 * Polynomial.X - 32 := rfl

private lemma natDegree_tail_unsolvableCubic_lt :
    (-12 * Polynomial.X ^ 2 + 37 * Polynomial.X - 32 : Polynomial ℚ).natDegree < 3 := by
  have h1 : (-12 * Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le (p := -12) (q := Polynomial.X ^ 2)).trans (by simp)
  have h2 : (37 * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le (p := 37) (q := Polynomial.X)).trans (by simp)
  have h12 : (-12 * Polynomial.X ^ 2 + 37 * Polynomial.X : Polynomial ℚ).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2.trans (by decide)))
  have h32 : (32 : Polynomial ℚ).natDegree = 0 := by simp
  exact ((Polynomial.natDegree_sub_le _ _).trans (max_le h12 (by omega))).trans_lt (by decide)

/-- `unsolvableCubic` is monic. -/
theorem monic_unsolvableCubic : unsolvableCubic.Monic := by
  have heq : unsolvableCubic =
      Polynomial.X ^ 3 + (-12 * Polynomial.X ^ 2 + 37 * Polynomial.X - 32) := by
    rw [unsolvableCubic_def]; ring
  rw [heq]
  exact Polynomial.monic_X_pow_add
    (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr natDegree_tail_unsolvableCubic_lt))

/-- `unsolvableCubic` has degree `3`. -/
@[simp]
theorem natDegree_unsolvableCubic : unsolvableCubic.natDegree = 3 := by
  have heq : unsolvableCubic =
      Polynomial.X ^ 3 + (-12 * Polynomial.X ^ 2 + 37 * Polynomial.X - 32) := by
    rw [unsolvableCubic_def]; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_X_pow]
    exact natDegree_tail_unsolvableCubic_lt

private lemma zmod5_cubic_ne_zero :
    ∀ m : ZMod 5, m ^ 3 - 12 * m ^ 2 + 37 * m - 32 ≠ 0 := by
  decide

/-- `unsolvableCubic` has no rational roots. -/
theorem not_isRoot_unsolvableCubic (q : ℚ) : ¬ unsolvableCubic.IsRoot q := by
  intro hr
  rw [Polynomial.IsRoot.def, unsolvableCubic_def] at hr
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hr
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_den_rat : (q.num : ℚ) ^ 3 - 12 * (q.num : ℚ) ^ 2 * (q.den : ℚ) +
      37 * (q.num : ℚ) * (q.den : ℚ) ^ 2 - 32 * (q.den : ℚ) ^ 3 = 0 := by
    have hq := hr
    rw [← Rat.num_div_den q] at hq
    field_simp [hd_ne] at hq
    linarith
  have hint : q.num ^ 3 - 12 * q.num ^ 2 * (q.den : ℤ) +
      37 * q.num * (q.den : ℤ) ^ 2 - 32 * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hnum_den_rat
  have hdvd_int : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨12 * q.num ^ 2 - 37 * q.num * (q.den : ℤ) + 32 * (q.den : ℤ) ^ 2, by linarith⟩
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp hdvd_int
  have hcop : q.den.Coprime (q.num.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hden_one : q.den = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd_nat)
  simp only [hden_one, Nat.cast_one, one_pow, mul_one] at hint
  have hm : (Int.castRingHom (ZMod 5) q.num) ^ 3 - 12 * (Int.castRingHom (ZMod 5) q.num) ^ 2 +
      37 * (Int.castRingHom (ZMod 5) q.num) - 32 = 0 := by
    simpa using congrArg (Int.castRingHom (ZMod 5)) hint
  exact zmod5_cubic_ne_zero (Int.castRingHom (ZMod 5) q.num) hm

private lemma exists_root_of_natDegree_eq_one {f : Polynomial ℚ} (hf : f.natDegree = 1) :
    ∃ q : ℚ, f.IsRoot q := by
  have hf_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hf.le
  have hc1 : f.coeff 1 ≠ 0 := by
    rw [← hf]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
  let q : ℚ := -f.coeff 0 / f.coeff 1
  refine ⟨q, ?_⟩
  change Polynomial.eval q f = 0
  rw [hf_eq]
  simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hc1]
  ring

/-- `unsolvableCubic` is irreducible over $\mathbb{Q}$. -/
theorem irreducible_unsolvableCubic : Irreducible unsolvableCubic := by
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos unsolvableCubic
    (by rw [natDegree_unsolvableCubic]; positivity), ?_⟩
  intro f g hfg
  by_contra hnu
  push Not at hnu
  rcases hnu with ⟨hfu, hgu⟩
  have hprod_ne : f * g ≠ 0 := hfg ▸ monic_unsolvableCubic.ne_zero
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun hd ↦ hfu
    (Polynomial.eq_C_of_natDegree_eq_zero hd ▸
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 ↦ hf0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc0, map_zero]))))
  have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun hd ↦ hgu
    (Polynomial.eq_C_of_natDegree_eq_zero hd ▸
      Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun hc0 ↦ hg0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc0, map_zero]))))
  have hdeg : f.natDegree + g.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, natDegree_unsolvableCubic]
  have hdeg1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
  rcases hdeg1 with hf1 | hg1
  · obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hf1
    apply not_isRoot_unsolvableCubic q
    rw [Polynomial.IsRoot.def, hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hq, zero_mul]
  · obtain ⟨q, hq⟩ := exists_root_of_natDegree_eq_one hg1
    apply not_isRoot_unsolvableCubic q
    rw [Polynomial.IsRoot.def, hfg, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hq, mul_zero]

/-- $4 x = 4 \cdot \mathrm{fermatPoint}(\mathrm{unsolvableTetrahedron})_0$ is a root of
`unsolvableCubic` in $\mathbb{R}$. -/
theorem aeval_four_mul_fermatPoint_unsolvableCubic :
    Polynomial.aeval (4 * fermatPoint unsolvableTetrahedron 0) unsolvableCubic = 0 := by
  rw [unsolvableCubic_def]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
  linear_combination 4 * cubic_fermatPoint_unsolvableTetrahedron

/-- The minimal polynomial of $4 \cdot \mathrm{fermatPoint}(\mathrm{unsolvableTetrahedron})_0$ over
$\mathbb{Q}$ is `unsolvableCubic`. -/
theorem minpoly_four_mul_fermatPoint_unsolvableTetrahedron :
    minpoly ℚ (4 * fermatPoint unsolvableTetrahedron 0) = unsolvableCubic :=
  (minpoly.eq_of_irreducible_of_monic irreducible_unsolvableCubic
    aeval_four_mul_fermatPoint_unsolvableCubic monic_unsolvableCubic).symm

private lemma adjoin_rat_four_mul (x : ℝ) : ℚ⟮4 * x⟯ = ℚ⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact ℚ⟮x⟯.mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hmem : (4 : ℝ)⁻¹ * (4 * x) ∈ ℚ⟮4 * x⟯ :=
      ℚ⟮4 * x⟯.mul_mem (ℚ⟮4 * x⟯.inv_mem (by simp))
        (IntermediateField.mem_adjoin_simple_self ℚ (4 * x))
    have hcancel : (4 : ℝ)⁻¹ * (4 * x) = x := by ring
    rwa [hcancel] at hmem

/-- Adjoining $4 \cdot \mathrm{fermatPoint}(\mathrm{unsolvableTetrahedron})_0$ over $\mathbb{Q}$
yields the same intermediate field of $\mathbb{R}$ as adjoining
`fermatPoint unsolvableTetrahedron 0`. -/
theorem adjoin_four_mul_fermatPoint_unsolvableTetrahedron :
    ℚ⟮4 * fermatPoint unsolvableTetrahedron 0⟯ = ℚ⟮fermatPoint unsolvableTetrahedron 0⟯ :=
  adjoin_rat_four_mul (fermatPoint unsolvableTetrahedron 0)

/-- **Exact cubic degree**: the first coordinate of `fermatPoint unsolvableTetrahedron` generates a
field extension of degree $3$ over $\mathbb{Q}$. -/
theorem finrank_rat_adjoin_fermatPoint_unsolvableTetrahedron :
    Module.finrank ℚ ℚ⟮fermatPoint unsolvableTetrahedron 0⟯ = 3 := by
  rw [← adjoin_four_mul_fermatPoint_unsolvableTetrahedron]
  have hint : IsIntegral ℚ (4 * fermatPoint unsolvableTetrahedron 0) :=
    ⟨unsolvableCubic, monic_unsolvableCubic, aeval_four_mul_fermatPoint_unsolvableCubic⟩
  rw [IntermediateField.adjoin.finrank hint, minpoly_four_mul_fermatPoint_unsolvableTetrahedron,
    natDegree_unsolvableCubic]

/-! ### 5. Unsolvability of the Tetrahedral Fermat--Torricelli Problem by Euclidean Constructions -/

private lemma not_exists_three_dvd_two_pow : ¬ ∃ m : ℕ, 3 ∣ 2 ^ m := by
  rintro ⟨m, hm⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hm
  omega

/-- `fermatPoint unsolvableTetrahedron` is not Euclidean constructible in $\mathbb{R}^3$ even from
the set of all points with rational coordinates. -/
theorem not_isEuclideanConstructible_from_rational_unsolvableTetrahedron :
    ¬ IsEuclideanConstructible
      {p : EuclideanSpace ℝ (Fin 3) | CoordsInField (⊥ : IntermediateField ℚ ℝ) p}
      (fermatPoint unsolvableTetrahedron) := by
  intro hc
  obtain ⟨m, hm⟩ :=
    exists_finrank_dvd_two_pow_of_isEuclideanConstructible (fun _ hp ↦ hp) hc 0
  rw [finrank_rat_adjoin_fermatPoint_unsolvableTetrahedron] at hm
  exact not_exists_three_dvd_two_pow ⟨m, hm⟩

/-- `fermatPoint unsolvableTetrahedron` is not Euclidean constructible in $\mathbb{R}^3$ from the
four vertices of `unsolvableTetrahedron`. -/
theorem not_isEuclideanConstructible_unsolvableTetrahedron :
    ¬ IsEuclideanConstructible (Set.range unsolvableTetrahedron.points)
      (fermatPoint unsolvableTetrahedron) := fun hc ↦
  not_isEuclideanConstructible_from_rational_unsolvableTetrahedron
    (hc.mono coordsInField_bot_unsolvableTetrahedron)

/-- **Existential unsolvability of the tetrahedral Fermat--Torricelli problem**: there exists a
non-degenerate tetrahedron `s` in $\mathbb{R}^3$ in the interior Fermat--Torricelli regime
(`IsFermatTorricelliCase s`) whose Fermat--Torricelli point `fermatPoint s` is not Euclidean
constructible from its vertices. -/
theorem exists_tetrahedron_not_isEuclideanConstructible_fermatPoint :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      IsFermatTorricelliCase s ∧
        ¬ IsEuclideanConstructible (Set.range s.points) (fermatPoint s) :=
  ⟨unsolvableTetrahedron, isFermatTorricelliCase_unsolvableTetrahedron,
    not_isEuclideanConstructible_unsolvableTetrahedron⟩

/-- **Unsolvability of the Fermat--Torricelli problem for tetrahedra in $\mathbb{R}^3$ by Euclidean
constructions**: not every non-degenerate tetrahedron in $\mathbb{R}^3$ has a Fermat--Torricelli
point constructible from its four vertices by straightedge and compass. -/
theorem unsolvability_fermatTorricelli_tetrahedron :
    ¬ ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      IsEuclideanConstructible (Set.range s.points) (fermatPoint s) :=
  fun h ↦ not_isEuclideanConstructible_unsolvableTetrahedron (h unsolvableTetrahedron)

/-- **Unsolvability over $\mathbb{Q}^3$**: not every rational-vertex tetrahedron in $\mathbb{R}^3$
has a Fermat--Torricelli point Euclidean constructible from the full rational-coordinate grid
$\mathbb{Q}^3 \subseteq \mathbb{R}^3$. -/
theorem unsolvability_fermatTorricelli_tetrahedron_over_rationalPoints :
    ¬ ∀ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ i : Fin 4, CoordsInField (⊥ : IntermediateField ℚ ℝ) (s.points i)) →
        IsEuclideanConstructible
          {p : EuclideanSpace ℝ (Fin 3) | CoordsInField (⊥ : IntermediateField ℚ ℝ) p}
          (fermatPoint s) :=
  fun h ↦ not_isEuclideanConstructible_from_rational_unsolvableTetrahedron
    (h unsolvableTetrahedron coordsInField_bot_unsolvableVertices)

end Papers.arxiv_2307_00034

end
