module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, Armend Salihu, "Laplace Method
   for calculate the Determinant of cubic-matrix of order 2 and order 3", arXiv:2307.00775 (v1),
   https://arxiv.org/abs/2307.00775, DOI: https://doi.org/10.55549/epstem.1566170. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Ring

/-!
# 3D Matrices, Cubic Matrices, Determinants, Minors, and Cofactors

Formalization of Sections 2 and 3 of Orgest Zaka and Armend Salihu, *Laplace Method for calculate
the Determinant of cubic-matrix of order 2 and order 3*, `arXiv:2307.00775v1` (`math.GM`).

## Main declarations

* `Papers.arxiv_2307_00775.Matrix3D`, `Papers.arxiv_2307_00775.CubicMatrix`:
  three-dimensional `m × n × p` matrices and order-`n` cubic matrices `Fin n → Fin n → Fin n → R`.
* `Papers.arxiv_2307_00775.horizontalLayer`, `Papers.arxiv_2307_00775.verticalPage`,
  `Papers.arxiv_2307_00775.verticalLayer`, `Papers.arxiv_2307_00775.orderOneEquiv`:
  two-dimensional slices along the three index axes and order-`1` scalar identification.
* `Papers.arxiv_2307_00775.transposePageLayer`, `Papers.arxiv_2307_00775.transposeLayerPage`,
  `Papers.arxiv_2307_00775.transposeLayerVertical`,
  `Papers.arxiv_2307_00775.cubicDet_transposePageLayer`: axis-swap involutions on cubic
  matrices and page-layer invariance of `cubicDet`.
* `Papers.arxiv_2307_00775.cubicDet`, `Papers.arxiv_2307_00775.cubicDet2`,
  `Papers.arxiv_2307_00775.cubicDet3`, `Papers.arxiv_2307_00775.cubicDet_two_eq`,
  `Papers.arxiv_2307_00775.cubicDet_three_eq`: general permutation-expansion cubic determinant and
  equivalence with the explicit order-`2` (`4`-term) and order-`3` (`36`-term) formulas.
* `Papers.arxiv_2307_00775.submatrix3D`, `Papers.arxiv_2307_00775.minor`,
  `Papers.arxiv_2307_00775.cofactor`, `Papers.arxiv_2307_00775.laplaceCofactor`,
  `Papers.arxiv_2307_00775.cofactor_eq_laplaceCofactor`: `(n + 1)`-to-`n` slice deletion,
  minors, the paper's `(-1)^(i + j + k)` cofactors, and the true `(-1)^(j + k)` Laplace
  cofactors.

## Source correspondence

* Section 2.1 (`M_{m \times n \times p}(F)`): `Matrix3D`, `horizontalLayer`, `verticalPage`,
  `verticalLayer`.
* Section 2.2 (`\mathcal{M}_n(F)`): `CubicMatrix`, `orderOneEquiv`.
* Section 2.3, Definition 2: `cubicDet2`, `cubicDet_two_eq`.
* Section 2.3, Definition 3: `cubicDet3`, `cubicDet_three_eq`.
* Section 3.1, Definition 4 (minors): `submatrix3D`, `minor`.
* Section 3.2, Definition 5: `cofactor`, `laplaceCofactor`, `cofactor_eq_laplaceCofactor`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00775

open Equiv Finset

/-! ### 1. 3D Matrices, Cubic Matrices, and Slice Accessors -/

section Carriers

variable {m n p : ℕ} {R : Type*}

/-- A three-dimensional `m × n × p` matrix over `R` with `m` horizontal layers (first index),
`n` vertical pages (second index), and `p` vertical layers (third index). -/
abbrev Matrix3D (m n p : ℕ) (R : Type*) := Fin m → Fin n → Fin p → R

/-- A cubic matrix of order `n` over `R`, i.e., an `n × n × n` three-dimensional array. -/
abbrev CubicMatrix (n : ℕ) (R : Type*) := Matrix3D n n n R

/-- The `i`-th horizontal layer `A_{i, -, -}` of an `m × n × p` matrix `A`. -/
def horizontalLayer (A : Matrix3D m n p R) (i : Fin m) : Matrix (Fin n) (Fin p) R :=
  fun j k ↦ A i j k

theorem horizontalLayer_def (A : Matrix3D m n p R) (i : Fin m) :
    horizontalLayer A i = fun j k ↦ A i j k := rfl

@[simp, grind =]
theorem horizontalLayer_apply (A : Matrix3D m n p R) (i : Fin m) (j : Fin n) (k : Fin p) :
    horizontalLayer A i j k = A i j k := rfl

/-- The `j`-th vertical page `A_{-, j, -}` of an `m × n × p` matrix `A`. -/
def verticalPage (A : Matrix3D m n p R) (j : Fin n) : Matrix (Fin m) (Fin p) R :=
  fun i k ↦ A i j k

theorem verticalPage_def (A : Matrix3D m n p R) (j : Fin n) :
    verticalPage A j = fun i k ↦ A i j k := rfl

@[simp, grind =]
theorem verticalPage_apply (A : Matrix3D m n p R) (j : Fin n) (i : Fin m) (k : Fin p) :
    verticalPage A j i k = A i j k := rfl

/-- The `k`-th vertical layer `A_{-, -, k}` of an `m × n × p` matrix `A`. -/
def verticalLayer (A : Matrix3D m n p R) (k : Fin p) : Matrix (Fin m) (Fin n) R :=
  fun i j ↦ A i j k

theorem verticalLayer_def (A : Matrix3D m n p R) (k : Fin p) :
    verticalLayer A k = fun i j ↦ A i j k := rfl

@[simp, grind =]
theorem verticalLayer_apply (A : Matrix3D m n p R) (k : Fin p) (i : Fin m) (j : Fin n) :
    verticalLayer A k i j = A i j k := rfl

/-- Identification of order-`1` cubic matrices with scalars in `R`. -/
def orderOneEquiv (R : Type*) : CubicMatrix 1 R ≃ R where
  toFun A := A 0 0 0
  invFun a _ _ _ := a
  left_inv A := by
    ext i j k
    fin_cases i; fin_cases j; fin_cases k
    rfl
  right_inv _ := rfl

@[simp, grind =]
theorem orderOneEquiv_apply (A : CubicMatrix 1 R) : orderOneEquiv R A = A 0 0 0 := rfl

@[simp, grind =]
theorem orderOneEquiv_symm_apply (a : R) (i j k : Fin 1) :
    (orderOneEquiv R).symm a i j k = a := rfl

end Carriers

/-! ### 2. Axis-Swap Involutions on Cubic Matrices -/

section Transpositions

variable {n : ℕ} {R : Type*}

/-- Swap the vertical page and vertical layer indices (`(i, j, k) ↦ (i, k, j)`). -/
def transposePageLayer (A : CubicMatrix n R) : CubicMatrix n R :=
  fun i j k ↦ A i k j

theorem transposePageLayer_def (A : CubicMatrix n R) :
    transposePageLayer A = fun i j k ↦ A i k j := rfl

@[simp, grind =]
theorem transposePageLayer_apply (A : CubicMatrix n R) (i j k : Fin n) :
    transposePageLayer A i j k = A i k j := rfl

@[simp]
theorem transposePageLayer_involutive (A : CubicMatrix n R) :
    transposePageLayer (transposePageLayer A) = A := rfl

/-- Swap the horizontal layer and vertical page indices (`(i, j, k) ↦ (j, i, k)`). -/
def transposeLayerPage (A : CubicMatrix n R) : CubicMatrix n R :=
  fun i j k ↦ A j i k

theorem transposeLayerPage_def (A : CubicMatrix n R) :
    transposeLayerPage A = fun i j k ↦ A j i k := rfl

@[simp, grind =]
theorem transposeLayerPage_apply (A : CubicMatrix n R) (i j k : Fin n) :
    transposeLayerPage A i j k = A j i k := rfl

@[simp]
theorem transposeLayerPage_involutive (A : CubicMatrix n R) :
    transposeLayerPage (transposeLayerPage A) = A := rfl

/-- Swap the horizontal layer and vertical layer indices (`(i, j, k) ↦ (k, j, i)`). -/
def transposeLayerVertical (A : CubicMatrix n R) : CubicMatrix n R :=
  fun i j k ↦ A k j i

theorem transposeLayerVertical_def (A : CubicMatrix n R) :
    transposeLayerVertical A = fun i j k ↦ A k j i := rfl

@[simp, grind =]
theorem transposeLayerVertical_apply (A : CubicMatrix n R) (i j k : Fin n) :
    transposeLayerVertical A i j k = A k j i := rfl

@[simp]
theorem transposeLayerVertical_involutive (A : CubicMatrix n R) :
    transposeLayerVertical (transposeLayerVertical A) = A := rfl

end Transpositions

/-! ### 3. Determinant of Cubic Matrices (General Order, Order 2, and Order 3) -/

section CubicDeterminant

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The determinant of an order-`n` cubic matrix `A` over a commutative ring `R`, defined by
double permutation expansion
`∑ σ ∈ S_n, ∑ τ ∈ S_n, sgn(σ) sgn(τ) ∏ i, A i (σ i) (τ i)`. -/
def cubicDet (A : CubicMatrix n R) : R :=
  ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
    (Perm.sign σ : R) * (Perm.sign τ : R) * ∏ i : Fin n, A i (σ i) (τ i)

theorem cubicDet_def (A : CubicMatrix n R) :
    cubicDet A = ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
      (Perm.sign σ : R) * (Perm.sign τ : R) * ∏ i : Fin n, A i (σ i) (τ i) := rfl

/-- The determinant of an order-`0` cubic matrix is `1`. -/
@[simp]
theorem cubicDet_zero (A : CubicMatrix 0 R) : cubicDet A = 1 := by
  simp [cubicDet]

/-- The determinant of an order-`1` cubic matrix equals its sole entry `A 0 0 0`. -/
@[simp]
theorem cubicDet_one (A : CubicMatrix 1 R) : cubicDet A = A 0 0 0 := by
  simp [cubicDet]

/-- Explicit 4-term determinant of an order-`2` cubic matrix (Definition 2):
`a_{111} a_{222} - a_{112} a_{221} - a_{121} a_{212} + a_{122} a_{211}` (in 0-based indices). -/
def cubicDet2 (A : CubicMatrix 2 R) : R :=
  A 0 0 0 * A 1 1 1 - A 0 0 1 * A 1 1 0 - A 0 1 0 * A 1 0 1 + A 0 1 1 * A 1 0 0

theorem cubicDet2_def (A : CubicMatrix 2 R) :
    cubicDet2 A =
      A 0 0 0 * A 1 1 1 - A 0 0 1 * A 1 1 0 - A 0 1 0 * A 1 0 1 + A 0 1 1 * A 1 0 0 := rfl

private lemma perm_fin_two_univ :
    (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at h01
  fin_cases a <;> fin_cases b <;> simp_all only [ne_eq, not_true_eq_false]
  · left; ext x; fin_cases x <;> simp [ha, hb]
  · right; ext x; fin_cases x <;> simp [ha, hb]

/-- Equivalence of the general permutation-expansion determinant and the explicit 4-term formula
(Definition 2) for order-`2` cubic matrices. -/
theorem cubicDet_two_eq (A : CubicMatrix 2 R) : cubicDet A = cubicDet2 A := by
  have hne : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have : (1 : Perm (Fin 2)) 0 = Equiv.swap 0 1 0 := by rw [h]
    simp at this
  have hswap_sign : Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Perm.sign_swap (by decide)
  simp only [cubicDet, perm_fin_two_univ, sum_pair hne, Perm.sign_one, Units.val_one,
    hswap_sign, Units.val_neg, Int.cast_one, Int.cast_neg, Fin.prod_univ_two,
    Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, cubicDet2]
  ring

/-- Explicit 36-term determinant of an order-`3` cubic matrix (Definition 3), written in
exact term-by-term correspondence with Equation (2) of Zaka–Salihu (`arXiv:2307.00775v1`). -/
def cubicDet3 (A : CubicMatrix 3 R) : R :=
  (A 0 0 0 * A 1 1 1 * A 2 2 2 - A 0 0 0 * A 1 2 1 * A 2 1 2
    - A 0 0 0 * A 1 1 2 * A 2 2 1 + A 0 0 0 * A 1 2 2 * A 2 1 1)
  + (-A 0 0 1 * A 1 1 0 * A 2 2 2 + A 0 0 1 * A 1 1 2 * A 2 2 0
    + A 0 0 1 * A 1 2 0 * A 2 1 2 - A 0 0 1 * A 1 2 2 * A 2 1 0)
  + (A 0 0 2 * A 1 1 0 * A 2 2 1 - A 0 0 2 * A 1 1 1 * A 2 2 0
    - A 0 0 2 * A 1 2 0 * A 2 1 1 + A 0 0 2 * A 1 2 1 * A 2 1 0)
  + (-A 0 1 0 * A 1 0 1 * A 2 2 2 + A 0 1 0 * A 1 0 2 * A 2 2 1
    + A 0 1 0 * A 1 2 1 * A 2 0 2 - A 0 1 0 * A 1 2 2 * A 2 0 1)
  + (A 0 1 1 * A 1 0 0 * A 2 2 2 - A 0 1 1 * A 1 0 2 * A 2 2 0
    - A 0 1 1 * A 1 2 0 * A 2 0 2 + A 0 1 1 * A 1 2 2 * A 2 0 0)
  + (-A 0 1 2 * A 1 0 0 * A 2 2 1 + A 0 1 2 * A 1 0 1 * A 2 2 0
    + A 0 1 2 * A 1 2 0 * A 2 0 1 - A 0 1 2 * A 1 2 1 * A 2 0 0)
  + (A 0 2 0 * A 1 0 1 * A 2 1 2 - A 0 2 0 * A 1 0 2 * A 2 1 1
    - A 0 2 0 * A 1 1 1 * A 2 0 2 + A 0 2 0 * A 1 1 2 * A 2 0 1)
  + (-A 0 2 1 * A 1 0 0 * A 2 1 2 + A 0 2 1 * A 1 0 2 * A 2 1 0
    + A 0 2 1 * A 1 1 0 * A 2 0 2 - A 0 2 1 * A 1 1 2 * A 2 0 0)
  + (A 0 2 2 * A 1 0 0 * A 2 1 1 - A 0 2 2 * A 1 0 1 * A 2 1 0
    - A 0 2 2 * A 1 1 0 * A 2 0 1 + A 0 2 2 * A 1 1 1 * A 2 0 0)

theorem cubicDet3_def (A : CubicMatrix 3 R) :
    cubicDet3 A =
      (A 0 0 0 * A 1 1 1 * A 2 2 2 - A 0 0 0 * A 1 2 1 * A 2 1 2
        - A 0 0 0 * A 1 1 2 * A 2 2 1 + A 0 0 0 * A 1 2 2 * A 2 1 1)
      + (-A 0 0 1 * A 1 1 0 * A 2 2 2 + A 0 0 1 * A 1 1 2 * A 2 2 0
        + A 0 0 1 * A 1 2 0 * A 2 1 2 - A 0 0 1 * A 1 2 2 * A 2 1 0)
      + (A 0 0 2 * A 1 1 0 * A 2 2 1 - A 0 0 2 * A 1 1 1 * A 2 2 0
        - A 0 0 2 * A 1 2 0 * A 2 1 1 + A 0 0 2 * A 1 2 1 * A 2 1 0)
      + (-A 0 1 0 * A 1 0 1 * A 2 2 2 + A 0 1 0 * A 1 0 2 * A 2 2 1
        + A 0 1 0 * A 1 2 1 * A 2 0 2 - A 0 1 0 * A 1 2 2 * A 2 0 1)
      + (A 0 1 1 * A 1 0 0 * A 2 2 2 - A 0 1 1 * A 1 0 2 * A 2 2 0
        - A 0 1 1 * A 1 2 0 * A 2 0 2 + A 0 1 1 * A 1 2 2 * A 2 0 0)
      + (-A 0 1 2 * A 1 0 0 * A 2 2 1 + A 0 1 2 * A 1 0 1 * A 2 2 0
        + A 0 1 2 * A 1 2 0 * A 2 0 1 - A 0 1 2 * A 1 2 1 * A 2 0 0)
      + (A 0 2 0 * A 1 0 1 * A 2 1 2 - A 0 2 0 * A 1 0 2 * A 2 1 1
        - A 0 2 0 * A 1 1 1 * A 2 0 2 + A 0 2 0 * A 1 1 2 * A 2 0 1)
      + (-A 0 2 1 * A 1 0 0 * A 2 1 2 + A 0 2 1 * A 1 0 2 * A 2 1 0
        + A 0 2 1 * A 1 1 0 * A 2 0 2 - A 0 2 1 * A 1 1 2 * A 2 0 0)
      + (A 0 2 2 * A 1 0 0 * A 2 1 1 - A 0 2 2 * A 1 0 1 * A 2 1 0
        - A 0 2 2 * A 1 1 0 * A 2 0 1 + A 0 2 2 * A 1 1 1 * A 2 0 0) := rfl

private def permFin3List : List (Perm (Fin 3)) :=
  [1,
   Equiv.swap 1 2,
   Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 1 2,
   Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 0 2]

private lemma permFin3_nodup : permFin3List.Nodup := by
  decide

private lemma permFin3_complete (σ : Perm (Fin 3)) : σ ∈ permFin3List := by
  have ident_eq : ∀ τ : Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ := by
    intro τ e0 e1 e2
    ext x; fin_cases x
    · exact congrArg Fin.val e0
    · exact congrArg Fin.val e1
    · exact congrArg Fin.val e2
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, σ 2 = c := ⟨_, rfl⟩
  rw [ha, hb] at h01; rw [ha, hc] at h02; rw [hb, hc] at h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [ne_eq, not_true_eq_false]
  · have : σ = 1 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide
  · have : σ = Equiv.swap 1 2 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide
  · have : σ = Equiv.swap 0 1 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide
  · have : σ = Equiv.swap 0 1 * Equiv.swap 1 2 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide
  · have : σ = Equiv.swap 1 2 * Equiv.swap 0 1 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide
  · have : σ = Equiv.swap 0 2 := ident_eq _ (by decide) (by decide) (by decide)
    subst this; decide

private lemma perm_fin_three_univ :
    (Finset.univ : Finset (Perm (Fin 3))) = permFin3List.toFinset := by
  ext σ
  simp [permFin3_complete]

private lemma sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Perm (Fin 3) → M) :
    ∑ σ : Perm (Fin 3), f σ =
      f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) +
      f (Equiv.swap 0 2) := by
  rw [perm_fin_three_univ, List.sum_toFinset _ permFin3_nodup]
  simp [permFin3List, add_assoc]

private lemma sign_permFin3_1 : Perm.sign (1 : Perm (Fin 3)) = 1 := Perm.sign_one
private lemma sign_permFin3_swap12 : Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 :=
  Perm.sign_swap (by decide)
private lemma sign_permFin3_swap01 : Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
  Perm.sign_swap (by decide)
private lemma sign_permFin3_swap02 : Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 :=
  Perm.sign_swap (by decide)
private lemma sign_permFin3_cycle1 :
    Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
  rw [map_mul, sign_permFin3_swap01, sign_permFin3_swap12]; decide
private lemma sign_permFin3_cycle2 :
    Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by
  rw [map_mul, sign_permFin3_swap12, sign_permFin3_swap01]; decide

/-- Equivalence of the general permutation-expansion determinant and the explicit 36-term formula
(Definition 3) for order-`3` cubic matrices. -/
theorem cubicDet_three_eq (A : CubicMatrix 3 R) : cubicDet A = cubicDet3 A := by
  simp only [cubicDet, sum_perm_fin_three, sign_permFin3_1, sign_permFin3_swap12,
    sign_permFin3_swap01, sign_permFin3_swap02, sign_permFin3_cycle1, sign_permFin3_cycle2,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, Fin.prod_univ_three,
    Perm.coe_one, Perm.coe_mul, Function.comp_apply, id_eq,
    Equiv.swap_apply_def, Fin.isValue, cubicDet3]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ↓reduceIte]
  ring

/-- Swapping vertical pages and vertical layers leaves `cubicDet` unchanged. -/
theorem cubicDet_transposePageLayer (A : CubicMatrix n R) :
    cubicDet (transposePageLayer A) = cubicDet A := by
  simp only [cubicDet, transposePageLayer]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- `cubicDet` of a cubic matrix with a zero horizontal layer is `0`. -/
theorem cubicDet_eq_zero_of_horizontalLayer_eq_zero (A : CubicMatrix n R) (i₀ : Fin n)
    (h : horizontalLayer A i₀ = 0) : cubicDet A = 0 := by
  simp only [cubicDet]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  have hi : A i₀ (σ i₀) (τ i₀) = 0 := congr_fun (congr_fun h (σ i₀)) (τ i₀)
  have hprod : ∏ i : Fin n, A i (σ i) (τ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) hi
  rw [hprod, mul_zero]

end CubicDeterminant

/-! ### 4. Sub-Cubic-Matrices, Minors, and Cofactors -/

section MinorsAndCofactors

variable {n : ℕ} {R : Type*}

/-- The `n × n × n` sub-cubic-matrix obtained from an `(n + 1) × (n + 1) × (n + 1)` cubic matrix
`A` by deleting its `i`-th horizontal layer, `j`-th vertical page, and `k`-th vertical layer. -/
def submatrix3D (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) : CubicMatrix n R :=
  fun a b c ↦ A (i.succAbove a) (j.succAbove b) (k.succAbove c)

theorem submatrix3D_def (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    submatrix3D A i j k = fun a b c ↦ A (i.succAbove a) (j.succAbove b) (k.succAbove c) := rfl

@[simp, grind =]
theorem submatrix3D_apply (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) (a b c : Fin n) :
    submatrix3D A i j k a b c = A (i.succAbove a) (j.succAbove b) (k.succAbove c) := rfl

@[simp]
theorem submatrix3D_transposePageLayer (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    submatrix3D (transposePageLayer A) i j k = transposePageLayer (submatrix3D A i k j) := rfl

@[simp]
theorem submatrix3D_transposeLayerPage (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    submatrix3D (transposeLayerPage A) i j k = transposeLayerPage (submatrix3D A j i k) := rfl

@[simp]
theorem submatrix3D_transposeLayerVertical (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    submatrix3D (transposeLayerVertical A) i j k =
      transposeLayerVertical (submatrix3D A k j i) := rfl

section RingOps

variable [CommRing R]

/-- The minor `M_{ijk}` of entry `A_{ijk}` (Definition 4), defined as the cubic determinant of
`submatrix3D A i j k`. -/
def minor (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) : R :=
  cubicDet (submatrix3D A i j k)

theorem minor_def (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    minor A i j k = cubicDet (submatrix3D A i j k) := rfl

@[simp]
theorem minor_transposePageLayer (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    minor (transposePageLayer A) i j k = minor A i k j := by
  simp [minor, cubicDet_transposePageLayer]

/-- The cofactor `C_{ijk}` of entry `A_{ijk}` as defined in Definition 5:
`(-1)^{i_1 + j_1 + k_1} * M_{ijk}` where `i_1 = i.val + 1`, `j_1 = j.val + 1`, `k_1 = k.val + 1`
are the 1-based indices. -/
def cofactor (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) : R :=
  (-1 : R) ^ ((i.val + 1) + (j.val + 1) + (k.val + 1)) * minor A i j k

theorem cofactor_def (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    cofactor A i j k =
      (-1 : R) ^ ((i.val + 1) + (j.val + 1) + (k.val + 1)) * minor A i j k := rfl

/-- The true Laplace cofactor `(-1)^{j_1 + k_1} M_{ijk} = (-1)^{j + k} M_{ijk}` of entry
`A_{ijk}`, valid simultaneously across horizontal layer (`L_1`), vertical page (`L_2`), and
vertical layer (`L_3`) expansions. -/
def laplaceCofactor (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) : R :=
  (-1 : R) ^ (j.val + k.val) * minor A i j k

theorem laplaceCofactor_def (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    laplaceCofactor A i j k = (-1 : R) ^ (j.val + k.val) * minor A i j k := rfl

/-- Exact relation between Definition 5's `cofactor` and `laplaceCofactor`:
`cofactor A i j k = (-1)^(i.val + 1) * laplaceCofactor A i j k`. -/
theorem cofactor_eq_laplaceCofactor (A : CubicMatrix (n + 1) R) (i j k : Fin (n + 1)) :
    cofactor A i j k = (-1 : R) ^ (i.val + 1) * laplaceCofactor A i j k := by
  simp only [cofactor, laplaceCofactor]
  have hexp : (i.val + 1) + (j.val + 1) + (k.val + 1) =
      (i.val + 1) + (j.val + k.val) + 2 := by omega
  rw [hexp, pow_add, pow_add]
  norm_num
  ring

end RingOps

end MinorsAndCofactors

end Papers.arxiv_2307_00775
