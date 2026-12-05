module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Unifying Linear Algebra",
   arXiv:2306.01490, https://arxiv.org/abs/2306.01490. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2306_01490.SquareMatrices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Matrix Factorizations and Transpose Invariance

This module formalizes elementary matrix factorizations, determinant formulas for elementary
products, sharp Section 4 counterexamples, and transpose invariance $\det(A^T) = \det(A)$ from
Section 4 of Jerzy Dydak, *"Unifying Linear Algebra"* (`arXiv:2306.01490v1`), proved under standard
Lean axioms.

Starting from `ElementaryMatrix` and `paperDet` in `Papers.«arxiv-2306.01490».SquareMatrices`, we
classify elementary matrices by `ElementaryMatrix.isSwap` and `ElementaryMatrix.scaleFactor`, prove
exact one-sided and two-sided determinant formulas for products of elementary matrices with diagonal
or upper-triangular matrices, establish two-sided diagonalization for every square matrix, row-only
diagonalization for nonsingular matrices, and row-only upper-triangularization for all square
matrices (including singular matrices), exhibit explicit rational counterexamples to the unguarded
statements of Observation 4.6 and Corollary 4.7, and deduce transpose invariance `paperDet Aᵀ =
paperDet A`.

## Main declarations

* `Papers.«arxiv-2306.01490».ElementaryMatrix.isSwap` and
  `Papers.«arxiv-2306.01490».ElementaryMatrix.scaleFactor`: row-interchange indicator and scalar
  multiplier carried by an elementary matrix.
* `Papers.«arxiv-2306.01490».paperDet_elementary_prod_mul_diagonal`,
  `paperDet_elementary_prod_mul_diagonal_of_scaleFactor_one`,
  `paperDet_elementary_prod_mul_diagonal_mul_elementary`,
  `paperDet_elementary_prod_mul_diagonal_mul_elementary_of_scaleFactor_one`,
  `paperDet_of_upperTriangular`, and `paperDet_elementary_prod_mul_upperTriangular`: exact one-sided
  and two-sided determinant formulas for elementary-matrix products with diagonal and
  upper-triangular factors.
* `Papers.«arxiv-2306.01490».exists_elementary_mul_diagonal_mul_elementary`,
  `exists_elementary_mul_diagonal_of_paperDet_ne_zero`, and
  `exists_elementary_mul_upperTriangular`: sharp two-sided diagonal, nonsingular row-only diagonal,
  and general row-only upper-triangular factorizations.
* `Papers.«arxiv-2306.01490».singularNonDiagWitness`,
  `not_exists_elementary_mul_isDiag_singularNonDiagWitness`,
  `not_exists_elementary_mul_diagonal_singularNonDiagWitness`, `scalingElemWitness`, and
  `paperDet_scalingElemWitness_ne_prod_diag_mul_sign`: rational counterexample witnesses for the
  singular and non-unit row-scaling boundary cases of Section 4.
* `Papers.«arxiv-2306.01490».paperDet_transpose`: transpose invariance of `paperDet`.

## Source correspondence

* Observation 4.6 (`\label{FactorizationOfMatrices}`, lines 377–380):
  `singularNonDiagWitness`, `not_exists_elementary_mul_isDiag_singularNonDiagWitness`,
  `not_exists_elementary_mul_diagonal_singularNonDiagWitness`,
  `exists_elementary_mul_diagonal_mul_elementary`,
  `exists_elementary_mul_diagonal_of_paperDet_ne_zero`, `exists_elementary_mul_upperTriangular`.
* Corollary 4.7 (unlabelled, lines 382–385): `ElementaryMatrix.isSwap`,
  `ElementaryMatrix.scaleFactor`, `paperDet_elementary_prod_mul_diagonal`,
  `paperDet_elementary_prod_mul_diagonal_of_scaleFactor_one`,
  `paperDet_elementary_prod_mul_diagonal_mul_elementary`,
  `paperDet_elementary_prod_mul_diagonal_mul_elementary_of_scaleFactor_one`,
  `paperDet_of_upperTriangular`, `paperDet_elementary_prod_mul_upperTriangular`,
  `scalingElemWitness`, `paperDet_scalingElemWitness_ne_prod_diag_mul_sign`.
* Corollary 4.8 (unlabelled, lines 388–394): `paperDet_transpose`.

## Formalization notes

1. **Row-only diagonal reduction for singular matrices in `arXiv:2306.01490v1`, Observation 4.6
   (`\label{FactorizationOfMatrices}`, lines 377–380)**: The statement asserts that every square
   matrix $A$ over $F$ can be reduced to a diagonal matrix solely by elementary row operations and
   hence written as $A = E_1 \cdots E_k \cdot C$ with $C$ diagonal. Because left multiplication by
   invertible matrices preserves linear relations among columns, a singular matrix with distinct
   dependent nonzero columns such as $A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ over
   $\mathbb{Q}$ (`singularNonDiagWitness`) cannot be written as $E_1 \cdots E_k \cdot C$ for any
   diagonal matrix $C$ (`not_exists_elementary_mul_isDiag_singularNonDiagWitness`,
   `not_exists_elementary_mul_diagonal_singularNonDiagWitness`). The representation holds in three
   sharp forms: (a) $A = E_1 \cdots E_k \cdot C \cdot F_1 \cdots F_r$ using row and column
   operations (`exists_elementary_mul_diagonal_mul_elementary`, which also suffices directly for the
   transpose proof in lines 391–394), (b) $A = E_1 \cdots E_k \cdot C$ whenever $\det(A) \ne 0$
   (`exists_elementary_mul_diagonal_of_paperDet_ne_zero`), and (c) $A = E_1 \cdots E_k \cdot U$ with
   $U$ upper triangular for all square matrices (`exists_elementary_mul_upperTriangular`).
2. **Row-scaling factors in `arXiv:2306.01490v1`, Corollary 4.7 (lines 382–385)**: For a product
   $A = E_1 \cdots E_k \cdot C$ with $C$ diagonal, lines 382–384 express $\det(A)$ as the product of
   the diagonal entries of $C$ times $(-1)^m$ where $m$ counts row-interchange factors, omitting the
   non-unit scalar multipliers of any row-scaling factors (`ElementaryMatrix.scale`). For a single
   scaling matrix $E_1 = \mathrm{diag}(2, 1)$ (`scalingElemWitness`) and $C = I_2$ over
   $\mathbb{Q}$, $\det(E_1 C) = 2 \ne 1 \cdot (-1)^0$
   (`paperDet_scalingElemWitness_ne_prod_diag_mul_sign`). Including the product of scaling factors
   gives the exact general one-sided and two-sided formulas
   (`paperDet_elementary_prod_mul_diagonal`,
   `paperDet_elementary_prod_mul_diagonal_mul_elementary`), while restricting to unscaled elementary
   matrices (`E.scaleFactor = 1`, which suffices in all three sharp factorizations above) recovers
   the stated sign-and-diagonal formula
   (`paperDet_elementary_prod_mul_diagonal_of_scaleFactor_one`,
   `paperDet_elementary_prod_mul_diagonal_mul_elementary_of_scaleFactor_one`,
   `paperDet_elementary_prod_mul_upperTriangular`).
-/

public section

namespace Papers.arxiv_2306_01490

open scoped Matrix

/-! ### Elementary factorizations, sharp determinant formulas, and counterexample witnesses -/

section ElementaryFactorizations

/-- Boolean indicator testing whether an `ElementaryMatrix` is a row interchange. -/
def ElementaryMatrix.isSwap {n : ℕ} {F : Type*} [Zero F] : ElementaryMatrix n F → Bool
  | .interchange _ _ _ => true
  | .scale _ _ _ => false
  | .replace _ _ _ _ => false

@[simp]
theorem ElementaryMatrix.isSwap_interchange {n : ℕ} {F : Type*} [Zero F]
    (i j : Fin n) (hij : i ≠ j) :
    (ElementaryMatrix.interchange i j hij (F := F)).isSwap = true := by
  rfl

@[simp]
theorem ElementaryMatrix.isSwap_scale {n : ℕ} {F : Type*} [Zero F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    (ElementaryMatrix.scale i c hc).isSwap = false := by
  rfl

@[simp]
theorem ElementaryMatrix.isSwap_replace {n : ℕ} {F : Type*} [Zero F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).isSwap = false := by
  rfl

/-- Scalar multiplier carried by an `ElementaryMatrix`: `c` for `scale i c hc` and `1` for
`interchange` and `replace`. -/
def ElementaryMatrix.scaleFactor {n : ℕ} {F : Type*} [Zero F] [One F] : ElementaryMatrix n F → F
  | .interchange _ _ _ => 1
  | .scale _ c _ => c
  | .replace _ _ _ _ => 1

@[simp]
theorem ElementaryMatrix.scaleFactor_interchange {n : ℕ} {F : Type*} [Zero F] [One F]
    (i j : Fin n) (hij : i ≠ j) :
    (ElementaryMatrix.interchange i j hij (F := F)).scaleFactor = 1 := by
  rfl

@[simp]
theorem ElementaryMatrix.scaleFactor_scale {n : ℕ} {F : Type*} [Zero F] [One F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    (ElementaryMatrix.scale i c hc).scaleFactor = c := by
  rfl

@[simp]
theorem ElementaryMatrix.scaleFactor_replace {n : ℕ} {F : Type*} [Zero F] [One F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).scaleFactor = 1 := by
  rfl

private lemma leftInv_elementary_list_prod {n : ℕ} {F : Type*} [Field F]
    (L : List (ElementaryMatrix n F)) :
    (L.reverse.map (fun E ↦ E.inv.toMatrix)).prod * (L.map ElementaryMatrix.toMatrix).prod = 1 := by
  induction L with
  | nil => simp
  | cons E L ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Matrix.mul_one, List.map_cons, List.prod_cons]
    calc
      ((L.reverse.map fun E ↦ E.inv.toMatrix).prod * E.inv.toMatrix) *
          (E.toMatrix * (L.map ElementaryMatrix.toMatrix).prod)
        = (L.reverse.map fun E ↦ E.inv.toMatrix).prod *
            ((E.inv.toMatrix * E.toMatrix) * (L.map ElementaryMatrix.toMatrix).prod) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_mul_toMatrix, Matrix.one_mul, ih]

/-- Singular `2 × 2` rational matrix `[[1, 1], [0, 0]]` with identical nonzero columns, witnessing
that singular matrices cannot in general be written as a product of elementary row matrices times a
diagonal matrix. -/
def singularNonDiagWitness : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 1], ![0, 0]]

theorem singularNonDiagWitness_def :
    singularNonDiagWitness = Matrix.of ![![1, 1], ![0, 0]] := by
  rfl

/-- The singular matrix `singularNonDiagWitness` cannot be factored as `(L.map toMatrix).prod * C`
for any list `L` of `2 × 2` rational elementary matrices and diagonal matrix `C` (`C.IsDiag`). -/
theorem not_exists_elementary_mul_isDiag_singularNonDiagWitness :
    ¬ ∃ (L : List (ElementaryMatrix 2 ℚ)) (C : Matrix (Fin 2) (Fin 2) ℚ),
      C.IsDiag ∧ singularNonDiagWitness = (L.map ElementaryMatrix.toMatrix).prod * C := by
  rintro ⟨L, C, hC, hfac⟩
  let Q := (L.reverse.map fun E ↦ E.inv.toMatrix).prod
  have hQP : Q * (L.map ElementaryMatrix.toMatrix).prod = 1 := leftInv_elementary_list_prod L
  have hCeq : C = Q * singularNonDiagWitness := by
    calc
      C = 1 * C := (Matrix.one_mul C).symm
      _ = (Q * (L.map ElementaryMatrix.toMatrix).prod) * C := by rw [hQP]
      _ = Q * ((L.map ElementaryMatrix.toMatrix).prod * C) := by rw [Matrix.mul_assoc]
      _ = Q * singularNonDiagWitness := by rw [← hfac]
  have hcol : ∀ r : Fin 2, singularNonDiagWitness r 0 = singularNonDiagWitness r 1 := by
    intro r
    fin_cases r <;> rfl
  have hCcol : ∀ i : Fin 2, C i 0 = C i 1 := fun i ↦ by
    rw [hCeq]
    simp [Matrix.mul_apply, hcol]
  have hC01 : C 0 1 = 0 := hC (by decide)
  have hC10 : C 1 0 = 0 := hC (by decide)
  have hC00 : C 0 0 = 0 := (hCcol 0).trans hC01
  have hC11 : C 1 1 = 0 := (hCcol 1).symm.trans hC10
  have hCzero : C = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hC00
    · exact hC01
    · exact hC10
    · exact hC11
  rw [hCzero, Matrix.mul_zero] at hfac
  have h00 : singularNonDiagWitness 0 0 = 0 := by rw [hfac]; rfl
  norm_num [singularNonDiagWitness] at h00

/-- The singular matrix `singularNonDiagWitness` cannot be factored as
`(L.map toMatrix).prod * Matrix.diagonal d` for any list `L` of elementary matrices and diagonal
vector `d : Fin 2 → ℚ`. -/
theorem not_exists_elementary_mul_diagonal_singularNonDiagWitness :
    ¬ ∃ (L : List (ElementaryMatrix 2 ℚ)) (d : Fin 2 → ℚ),
      singularNonDiagWitness = (L.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d := by
  rintro ⟨L, d, hd⟩
  exact not_exists_elementary_mul_isDiag_singularNonDiagWitness
    ⟨L, Matrix.diagonal d, Matrix.isDiag_diagonal d, hd⟩

private lemma paperDet_elementary_list_prod {F : Type*} [Field F] {n : ℕ}
    (L : List (ElementaryMatrix n F)) :
    paperDet (L.map ElementaryMatrix.toMatrix).prod =
      (L.map ElementaryMatrix.scaleFactor).prod *
        (-1 : F) ^ (L.countP ElementaryMatrix.isSwap) := by
  induction L with
  | nil => simp
  | cons E L ih =>
    have hE : paperDet E.toMatrix =
        E.scaleFactor * if E.isSwap then (-1 : F) else 1 := by
      cases E <;> simp
    rw [List.map_cons, List.prod_cons, paperDet_mul, ih, hE, List.map_cons, List.prod_cons,
      List.countP_cons]
    cases E.isSwap <;> simp [pow_succ] <;> ring

/-- Exact determinant formula for a product of arbitrary elementary matrices times a diagonal
matrix, accounting for both row-scaling factors and row-interchange signs. -/
theorem paperDet_elementary_prod_mul_diagonal {F : Type*} [Field F] {n : ℕ}
    (L : List (ElementaryMatrix n F)) (d : Fin n → F) :
    paperDet ((L.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d) =
      (∏ i : Fin n, d i) * (L.map ElementaryMatrix.scaleFactor).prod *
        (-1 : F) ^ (L.countP ElementaryMatrix.isSwap) := by
  rw [paperDet_mul, paperDet_elementary_list_prod, paperDet_diagonal]
  ring

/-- When every elementary matrix in `L` has unit scaling factor (`E.scaleFactor = 1`), the
determinant of `(L.map toMatrix).prod * Matrix.diagonal d` is `(∏ i, d i) * (-1)^m`, where `m` is
the number of row-interchange matrices in `L`. -/
theorem paperDet_elementary_prod_mul_diagonal_of_scaleFactor_one {F : Type*} [Field F] {n : ℕ}
    {L : List (ElementaryMatrix n F)} (hL : ∀ E ∈ L, E.scaleFactor = 1) (d : Fin n → F) :
    paperDet ((L.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d) =
      (∏ i : Fin n, d i) * (-1 : F) ^ (L.countP ElementaryMatrix.isSwap) := by
  have hprod : (L.map ElementaryMatrix.scaleFactor).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hx
      exact hL E hE
  rw [paperDet_elementary_prod_mul_diagonal, hprod, mul_one]

/-- Exact determinant formula for a two-sided product of elementary matrices and a diagonal matrix,
accounting for both left and right row-scaling factors and row-interchange signs. -/
theorem paperDet_elementary_prod_mul_diagonal_mul_elementary {F : Type*} [Field F] {n : ℕ}
    (L₁ : List (ElementaryMatrix n F)) (d : Fin n → F) (L₂ : List (ElementaryMatrix n F)) :
    paperDet ((L₁.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d *
        (L₂.map ElementaryMatrix.toMatrix).prod) =
      (∏ i : Fin n, d i) * (L₁.map ElementaryMatrix.scaleFactor).prod *
        (L₂.map ElementaryMatrix.scaleFactor).prod *
        (-1 : F) ^ (L₁.countP ElementaryMatrix.isSwap + L₂.countP ElementaryMatrix.isSwap) := by
  rw [paperDet_mul, paperDet_elementary_prod_mul_diagonal, paperDet_elementary_list_prod, pow_add]
  ring

/-- When every elementary matrix in `L₁` and `L₂` has unit scaling factor (`E.scaleFactor = 1`),
the determinant of `(L₁.map toMatrix).prod * Matrix.diagonal d * (L₂.map toMatrix).prod` is
`(∏ i, d i) * (-1) ^ (m₁ + m₂)`, where `m₁` and `m₂` count row-interchange matrices in `L₁` and
`L₂`. -/
theorem paperDet_elementary_prod_mul_diagonal_mul_elementary_of_scaleFactor_one
    {F : Type*} [Field F] {n : ℕ} {L₁ L₂ : List (ElementaryMatrix n F)}
    (hL₁ : ∀ E ∈ L₁, E.scaleFactor = 1) (hL₂ : ∀ E ∈ L₂, E.scaleFactor = 1)
    (d : Fin n → F) :
    paperDet ((L₁.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d *
        (L₂.map ElementaryMatrix.toMatrix).prod) =
      (∏ i : Fin n, d i) *
        (-1 : F) ^ (L₁.countP ElementaryMatrix.isSwap + L₂.countP ElementaryMatrix.isSwap) := by
  have hprod₁ : (L₁.map ElementaryMatrix.scaleFactor).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hx
      exact hL₁ E hE
  have hprod₂ : (L₂.map ElementaryMatrix.scaleFactor).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hx
      exact hL₂ E hE
  rw [paperDet_elementary_prod_mul_diagonal_mul_elementary, hprod₁, hprod₂, mul_one, mul_one]

/-- The determinant of an upper-triangular square matrix (`U.BlockTriangular id`) is the product of
its diagonal entries. -/
theorem paperDet_of_upperTriangular {F : Type*} [CommRing F] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) F} (hU : U.BlockTriangular id) :
    paperDet U = ∏ i : Fin n, U i i := by
  rw [paperDet_eq_det, Matrix.det_of_isUpperTriangular hU]

/-- When every elementary matrix in `L` has `E.scaleFactor = 1` and `U` is upper triangular,
`paperDet ((L.map toMatrix).prod * U) = (∏ i, U i i) * (-1)^m`, where `m` counts row interchanges
in `L`. -/
theorem paperDet_elementary_prod_mul_upperTriangular {F : Type*} [Field F] {n : ℕ}
    {L : List (ElementaryMatrix n F)} (hL : ∀ E ∈ L, E.scaleFactor = 1)
    {U : Matrix (Fin n) (Fin n) F} (hU : U.BlockTriangular id) :
    paperDet ((L.map ElementaryMatrix.toMatrix).prod * U) =
      (∏ i : Fin n, U i i) * (-1 : F) ^ (L.countP ElementaryMatrix.isSwap) := by
  have hprod : (L.map ElementaryMatrix.scaleFactor).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hx
      exact hL E hE
  rw [paperDet_mul, paperDet_elementary_list_prod, hprod, one_mul, paperDet_of_upperTriangular hU,
    mul_comm]

/-- Elementary `2 × 2` rational scaling matrix multiplying row `0` by `2`, witnessing that non-unit
scaling factors affect the determinant of `(L.map toMatrix).prod * Matrix.diagonal d`. -/
def scalingElemWitness : ElementaryMatrix 2 ℚ :=
  ElementaryMatrix.scale 0 2 (by norm_num)

theorem scalingElemWitness_def :
    scalingElemWitness = ElementaryMatrix.scale 0 2 (by norm_num) := by
  rfl

/-- Omitting `ElementaryMatrix.scaleFactor` fails when non-unit row scaling is present: for
`L = [scalingElemWitness]` and `d = ![1, 1]`, the determinant is `2`, whereas
`(∏ i, d i) * (-1)^(L.countP isSwap) = 1`. -/
theorem paperDet_scalingElemWitness_ne_prod_diag_mul_sign :
    paperDet (([scalingElemWitness].map ElementaryMatrix.toMatrix).prod *
        Matrix.diagonal (![1, 1] : Fin 2 → ℚ)) ≠
      (∏ i : Fin 2, (![1, 1] : Fin 2 → ℚ) i) *
        (-1 : ℚ) ^ ([scalingElemWitness].countP ElementaryMatrix.isSwap) := by
  rw [paperDet_elementary_prod_mul_diagonal, Fin.prod_univ_two]
  norm_num [scalingElemWitness]

private def elemOfTransvec {n : ℕ} {F : Type*} [Zero F]
    (t : Matrix.TransvectionStruct (Fin n) F) : ElementaryMatrix n F :=
  ElementaryMatrix.replace t.i t.j t.hij t.c

private lemma toMatrix_elemOfTransvec {n : ℕ} {F : Type*} [CommRing F]
    (t : Matrix.TransvectionStruct (Fin n) F) :
    (elemOfTransvec t).toMatrix = t.toMatrix :=
  toMatrix_replace_eq_transvection t.i t.j t.hij t.c

/-- Every `n × n` matrix `A` over a field `F` factors as a product of unscaled elementary matrices,
a diagonal matrix, and unscaled elementary matrices:
`A = (L₁.map toMatrix).prod * Matrix.diagonal d * (L₂.map toMatrix).prod`. -/
theorem exists_elementary_mul_diagonal_mul_elementary {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ (L₁ L₂ : List (ElementaryMatrix n F)) (d : Fin n → F),
      (∀ E ∈ L₁, E.scaleFactor = 1) ∧ (∀ E ∈ L₂, E.scaleFactor = 1) ∧
        A = (L₁.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d *
          (L₂.map ElementaryMatrix.toMatrix).prod := by
  obtain ⟨T₁, T₂, d, hA⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  refine ⟨T₁.map elemOfTransvec, T₂.map elemOfTransvec, d, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hE
    rfl
  · intro E hE
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hE
    rfl
  · have hmap : ∀ T : List (Matrix.TransvectionStruct (Fin n) F),
        (T.map elemOfTransvec).map ElementaryMatrix.toMatrix =
          T.map Matrix.TransvectionStruct.toMatrix := fun T ↦ by
      rw [List.map_map]
      exact List.map_congr_left fun t _ ↦ toMatrix_elemOfTransvec t
    rw [hmap, hmap, ← hA]

private def conjElemOfTransvec {n : ℕ} {F : Type*} [Field F] (d : Fin n → F)
    (t : Matrix.TransvectionStruct (Fin n) F) : ElementaryMatrix n F :=
  ElementaryMatrix.replace t.i t.j t.hij (d t.i * t.c * (d t.j)⁻¹)

private lemma diagonal_mul_transvection_list {F : Type*} [Field F] {n : ℕ}
    {d : Fin n → F} (hd : ∀ k : Fin n, d k ≠ 0)
    (T : List (Matrix.TransvectionStruct (Fin n) F)) :
    Matrix.diagonal d * (T.map Matrix.TransvectionStruct.toMatrix).prod =
      ((T.map (conjElemOfTransvec d)).map ElementaryMatrix.toMatrix).prod *
        Matrix.diagonal d := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have hstep : Matrix.diagonal d * t.toMatrix =
        (conjElemOfTransvec d t).toMatrix * Matrix.diagonal d := by
      change Matrix.diagonal d * (1 + Matrix.single t.i t.j t.c) = _
      rw [conjElemOfTransvec, toMatrix_replace_eq_transvection]
      change Matrix.diagonal d * (1 + Matrix.single t.i t.j t.c) =
        (1 + Matrix.single t.i t.j (d t.i * t.c * (d t.j)⁻¹)) * Matrix.diagonal d
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
      congr 1
      ext a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : t.i = a ∧ t.j = b
      · rcases h with ⟨rfl, rfl⟩
        simp only [Matrix.single_apply_same]
        rw [inv_mul_cancel_right₀ (hd t.j)]
      · simp [Matrix.single, h]
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mul_assoc, hstep, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

/-- Every nonsingular `n × n` matrix `A` over a field `F` (`paperDet A ≠ 0`) factors as a product of
unscaled elementary matrices times a diagonal matrix:
`A = (L.map toMatrix).prod * Matrix.diagonal d`. -/
theorem exists_elementary_mul_diagonal_of_paperDet_ne_zero {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : paperDet A ≠ 0) :
    ∃ (L : List (ElementaryMatrix n F)) (d : Fin n → F),
      (∀ E ∈ L, E.scaleFactor = 1) ∧
        A = (L.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d := by
  obtain ⟨T₁, T₂, d, hfac⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hd_prod : ∏ k : Fin n, d k ≠ 0 := by
    intro hzero
    apply hA
    rw [hfac, paperDet_mul, paperDet_mul, paperDet_diagonal, hzero, mul_zero, zero_mul]
  have hd : ∀ k : Fin n, d k ≠ 0 :=
    fun k ↦ (Finset.prod_ne_zero_iff.mp hd_prod) k (Finset.mem_univ k)
  refine ⟨T₁.map elemOfTransvec ++ T₂.map (conjElemOfTransvec d), d, ?_, ?_⟩
  · intro E hE
    rcases List.mem_append.mp hE with h1 | h2
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h1
      rfl
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2
      rfl
  · have hmap₁ : (T₁.map elemOfTransvec).map ElementaryMatrix.toMatrix =
        T₁.map Matrix.TransvectionStruct.toMatrix := by
      rw [List.map_map]
      exact List.map_congr_left fun t _ ↦ toMatrix_elemOfTransvec t
    rw [List.map_append, List.prod_append, hmap₁, Matrix.mul_assoc,
      ← diagonal_mul_transvection_list hd T₂, ← Matrix.mul_assoc, ← hfac]

private def embedUpperSucc {n : ℕ} {F : Type*} [Zero F] (b₀ : F) (r₀ : Fin n → F)
    (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons b₀ r₀) (fun i ↦ Fin.cons 0 (M i)))

private lemma blockTriangular_embedUpperSucc {n : ℕ} {F : Type*} [Zero F] (b₀ : F)
    (r₀ : Fin n → F) {M : Matrix (Fin n) (Fin n) F} (hM : M.BlockTriangular id) :
    (embedUpperSucc b₀ r₀ M).BlockTriangular id := by
  intro a b hba
  refine Fin.cases (fun hlt ↦ (Fin.not_lt_zero b hlt).elim) (fun i hlt ↦ ?_) a hba
  refine Fin.cases (fun _ ↦ rfl) (fun j hij ↦ hM (Fin.succ_lt_succ_iff.mp hij)) b hlt

private def liftElemSucc {n : ℕ} {F : Type*} [Zero F] :
    ElementaryMatrix n F → ElementaryMatrix (n + 1) F
  | .interchange i j hij => .interchange i.succ j.succ ((Fin.succ_injective n).ne hij)
  | .scale i c hc => .scale i.succ c hc
  | .replace i j hij c => .replace i.succ j.succ ((Fin.succ_injective n).ne hij) c

private lemma scaleFactor_liftElemSucc {n : ℕ} {F : Type*} [Zero F] [One F]
    (E : ElementaryMatrix n F) :
    (liftElemSucc E).scaleFactor = E.scaleFactor := by
  cases E <;> rfl

private lemma liftElemSucc_mul_embedUpperSucc {n : ℕ} {F : Type*} [Semiring F]
    (E : ElementaryMatrix n F) (b₀ : F) (r₀ : Fin n → F) (M : Matrix (Fin n) (Fin n) F) :
    (liftElemSucc E).toMatrix * embedUpperSucc b₀ r₀ M =
      embedUpperSucc b₀ r₀ (E.toMatrix * M) := by
  rw [← matrixTupleMul_eq_mul, ← matrixTupleMul_eq_mul]
  cases E with
  | interchange i j hij =>
    rw [liftElemSucc, matrixTupleMul_interchange, matrixTupleMul_interchange]
    ext a b
    refine Fin.cases ?_ (fun k ↦ ?_) a
    · have h0 : Equiv.swap i.succ j.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
      simp [tupleInterchange_apply, h0, embedUpperSucc]
    · have hsucc : Equiv.swap i.succ j.succ k.succ = (Equiv.swap i j k).succ := by
        rcases eq_or_ne k i with rfl | hki
        · simp
        · rcases eq_or_ne k j with rfl | hkj
          · simp
          · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective n).ne hki)
              ((Fin.succ_injective n).ne hkj), Equiv.swap_apply_of_ne_of_ne hki hkj]
      refine Fin.cases ?_ (fun l ↦ ?_) b <;>
        simp [tupleInterchange_apply, hsucc, embedUpperSucc]
  | scale i c hc =>
    rw [liftElemSucc, matrixTupleMul_scale, matrixTupleMul_scale]
    ext a b
    refine Fin.cases ?_ (fun k ↦ ?_) a
    · simp [tupleScale_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm, embedUpperSucc]
    · rcases eq_or_ne k i with rfl | hki
      · refine Fin.cases ?_ (fun l ↦ ?_) b <;> simp [tupleScale_apply, embedUpperSucc]
      · have hne : k.succ ≠ i.succ := (Fin.succ_injective n).ne hki
        refine Fin.cases ?_ (fun l ↦ ?_) b <;>
          simp [tupleScale_apply, hki, hne, embedUpperSucc]
  | replace i j hij c =>
    rw [liftElemSucc, matrixTupleMul_replace, matrixTupleMul_replace]
    ext a b
    refine Fin.cases ?_ (fun k ↦ ?_) a
    · simp [tupleReplace_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm, embedUpperSucc]
    · rcases eq_or_ne k i with rfl | hki
      · refine Fin.cases ?_ (fun l ↦ ?_) b <;> simp [tupleReplace_apply, embedUpperSucc]
      · have hne : k.succ ≠ i.succ := (Fin.succ_injective n).ne hki
        refine Fin.cases ?_ (fun l ↦ ?_) b <;>
          simp [tupleReplace_apply, hki, hne, embedUpperSucc]

private lemma liftElemSucc_list_mul_embedUpperSucc {n : ℕ} {F : Type*} [Semiring F]
    (L : List (ElementaryMatrix n F)) (b₀ : F) (r₀ : Fin n → F) (M : Matrix (Fin n) (Fin n) F) :
    ((L.map liftElemSucc).map ElementaryMatrix.toMatrix).prod * embedUpperSucc b₀ r₀ M =
      embedUpperSucc b₀ r₀ ((L.map ElementaryMatrix.toMatrix).prod * M) := by
  induction L with
  | nil => simp
  | cons E L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih, liftElemSucc_mul_embedUpperSucc, ← Matrix.mul_assoc]

private lemma clearFirstCol_from_pivot {F : Type*} [Field F] {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F), A 0 0 ≠ 0 →
      (∀ k : Fin n, (k : ℕ) < m → A k.succ 0 = 0) →
      ∃ (L : List (ElementaryMatrix (n + 1) F)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F),
        (∀ E ∈ L, E.scaleFactor = 1) ∧ (∀ k : Fin n, B k.succ 0 = 0) ∧
          A = (L.map ElementaryMatrix.toMatrix).prod * B := by
  intro m hm
  induction hdiff : n - m generalizing m with
  | zero =>
    intro A _ hcleared
    have hmn : m = n := by omega
    refine ⟨[], A, by simp, fun k ↦ hcleared k (hmn ▸ k.isLt), by simp⟩
  | succ d ih =>
    intro A hpiv hcleared
    have hlt : m < n := by omega
    let km : Fin n := ⟨m, hlt⟩
    let c : F := -(A km.succ 0) * (A 0 0)⁻¹
    let E : ElementaryMatrix (n + 1) F := ElementaryMatrix.replace km.succ 0 (Fin.succ_ne_zero km) c
    let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) F := E.toMatrix * A
    have hA'_row : A' = Matrix.of (tupleReplace km.succ 0 c (fun a b ↦ A a b)) := by
      dsimp [A']
      rw [← matrixTupleMul_eq_mul]
      exact congr_arg Matrix.of
        (matrixTupleMul_replace km.succ 0 (Fin.succ_ne_zero km) c (fun a b ↦ A a b))
    have hpiv' : A' 0 0 ≠ 0 := by
      rw [hA'_row, Matrix.of_apply, tupleReplace_apply,
        Function.update_of_ne (Fin.succ_ne_zero km).symm]
      exact hpiv
    have hcleared' : ∀ k : Fin n, (k : ℕ) < m + 1 → A' k.succ 0 = 0 := fun k hk ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | hk_eq
      · have hne : k.succ ≠ km.succ := fun h ↦ by
          have hv := congr_arg Fin.val (Fin.succ_injective n h)
          dsimp [km] at hv
          omega
        rw [hA'_row, Matrix.of_apply, tupleReplace_apply, Function.update_of_ne hne]
        exact hcleared k hk_lt
      · have hkeq : k = km := Fin.ext hk_eq
        rw [hkeq, hA'_row, Matrix.of_apply, tupleReplace_apply, Function.update_self,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [c]
        rw [inv_mul_cancel_right₀ hpiv, add_neg_cancel]
    obtain ⟨L', B, hL', hB, hA'fac⟩ := ih (m + 1) (by omega) (by omega) A' hpiv' hcleared'
    refine ⟨E.inv :: L', B, ?_, hB, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hmem
      · dsimp [E]
        rw [ElementaryMatrix.inv_replace]
        rfl
      · exact hL' X hmem
    · simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc, ← hA'fac]
      dsimp [A']
      rw [← Matrix.mul_assoc, inv_mul_toMatrix, Matrix.one_mul]

private lemma clearFirstCol {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    ∃ (L : List (ElementaryMatrix (n + 1) F)) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F),
      (∀ E ∈ L, E.scaleFactor = 1) ∧ (∀ k : Fin n, B k.succ 0 = 0) ∧
        A = (L.map ElementaryMatrix.toMatrix).prod * B := by
  by_cases hall : ∀ k : Fin n, A k.succ 0 = 0
  · exact ⟨[], A, by simp, hall, by simp⟩
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    by_cases h00 : A 0 0 ≠ 0
    · exact clearFirstCol_from_pivot 0 (Nat.zero_le n) A h00 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    · push Not at h00
      let E₀ : ElementaryMatrix (n + 1) F :=
        ElementaryMatrix.interchange 0 k₀.succ (Fin.succ_ne_zero k₀).symm
      let A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F := E₀.toMatrix * A
      have hA₁00 : A₁ 0 0 ≠ 0 := by
        have hswap : A₁ = Matrix.of (tupleInterchange 0 k₀.succ (fun a b ↦ A a b)) := by
          dsimp [A₁]
          rw [← matrixTupleMul_eq_mul]
          exact congr_arg Matrix.of
            (matrixTupleMul_interchange 0 k₀.succ (Fin.succ_ne_zero k₀).symm (fun a b ↦ A a b))
        rw [hswap, Matrix.of_apply, tupleInterchange_apply, Equiv.swap_apply_left]
        exact hk₀
      obtain ⟨L', B, hL', hB, hA₁fac⟩ :=
        clearFirstCol_from_pivot 0 (Nat.zero_le n) A₁ hA₁00 (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      refine ⟨E₀.inv :: L', B, ?_, hB, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hmem
        · dsimp [E₀]
          rw [ElementaryMatrix.inv_interchange]
          rfl
        · exact hL' X hmem
      · simp only [List.map_cons, List.prod_cons]
        rw [Matrix.mul_assoc, ← hA₁fac]
        dsimp [A₁]
        rw [← Matrix.mul_assoc, inv_mul_toMatrix, Matrix.one_mul]

/-- Every `n × n` matrix `A` over a field `F` (including singular matrices) factors as a product of
unscaled elementary matrices (`interchange` and `replace`, so `E.scaleFactor = 1`) times an
upper-triangular matrix `U` (`U.BlockTriangular id`). -/
theorem exists_elementary_mul_upperTriangular {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ (L : List (ElementaryMatrix n F)) (U : Matrix (Fin n) (Fin n) F),
      (∀ E ∈ L, E.scaleFactor = 1) ∧ U.BlockTriangular id ∧
        A = (L.map ElementaryMatrix.toMatrix).prod * U := by
  induction n with
  | zero =>
    refine ⟨[], A, by simp, fun i _ _ ↦ Fin.elim0 i, by simp⟩
  | succ n ih =>
    obtain ⟨L₀, B, hL₀, hB0, hAfac⟩ := clearFirstCol A
    let B' : Matrix (Fin n) (Fin n) F := B.submatrix Fin.succ Fin.succ
    obtain ⟨L', U', hL', hU', hB'fac⟩ := ih B'
    let U := embedUpperSucc (B 0 0) (fun j ↦ B 0 j.succ) U'
    have hBeq : B = embedUpperSucc (B 0 0) (fun j ↦ B 0 j.succ) B' := by
      ext i j
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · refine Fin.cases ?_ (fun l ↦ ?_) j <;> rfl
      · refine Fin.cases ?_ (fun l ↦ ?_) j
        · exact hB0 k
        · rfl
    refine ⟨L₀ ++ L'.map liftElemSucc, U, ?_, blockTriangular_embedUpperSucc _ _ hU', ?_⟩
    · intro E hE
      rcases List.mem_append.mp hE with h0 | h1
      · exact hL₀ E h0
      · obtain ⟨E', hE', rfl⟩ := List.mem_map.mp h1
        rw [scaleFactor_liftElemSucc]
        exact hL' E' hE'
    · rw [List.map_append, List.prod_append, Matrix.mul_assoc,
        liftElemSucc_list_mul_embedUpperSucc, ← hB'fac, ← hBeq, ← hAfac]

end ElementaryFactorizations

/-! ### Transpose invariance of the determinant -/

section TransposeDeterminant

private lemma paperDet_transpose_elementary_list_prod {F : Type*} [Field F] {n : ℕ}
    (L : List (ElementaryMatrix n F)) :
    paperDet (L.map ElementaryMatrix.toMatrix).prodᵀ =
      paperDet (L.map ElementaryMatrix.toMatrix).prod := by
  induction L with
  | nil => simp [Matrix.transpose_one]
  | cons E L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.transpose_mul, paperDet_mul, paperDet_mul, ih,
      paperDet_transpose_toMatrix, mul_comm]

/-- Transposing a square matrix over a field preserves its determinant:
`paperDet Aᵀ = paperDet A`. -/
theorem paperDet_transpose {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    paperDet Aᵀ = paperDet A := by
  obtain ⟨L₁, L₂, d, _, _, hA⟩ := exists_elementary_mul_diagonal_mul_elementary A
  calc
    paperDet Aᵀ
      = paperDet ((L₁.map ElementaryMatrix.toMatrix).prod * Matrix.diagonal d *
          (L₂.map ElementaryMatrix.toMatrix).prod)ᵀ := by rw [← hA]
    _ = paperDet ((L₂.map ElementaryMatrix.toMatrix).prodᵀ *
          ((Matrix.diagonal d)ᵀ * (L₁.map ElementaryMatrix.toMatrix).prodᵀ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = paperDet (L₂.map ElementaryMatrix.toMatrix).prodᵀ *
          (paperDet (Matrix.diagonal d)ᵀ *
            paperDet (L₁.map ElementaryMatrix.toMatrix).prodᵀ) := by
          rw [paperDet_mul, paperDet_mul]
    _ = paperDet (L₁.map ElementaryMatrix.toMatrix).prod *
          paperDet (Matrix.diagonal d) *
          paperDet (L₂.map ElementaryMatrix.toMatrix).prod := by
          rw [paperDet_transpose_elementary_list_prod, paperDet_transpose_elementary_list_prod,
            Matrix.diagonal_transpose]
          ring
    _ = paperDet A := by rw [← paperDet_mul, ← paperDet_mul, ← hA]

end TransposeDeterminant

end Papers.arxiv_2306_01490
