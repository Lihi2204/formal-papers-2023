module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Alternating

import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Exterior Square on `4 × 4` Matrices and the Klein Quadric `G`

Characteristic-free exterior-square and alternating-matrix infrastructure for models of
`2`-coverings of genus `2` Jacobians over arbitrary commutative rings `R` (with field
specializations for inverse transpose duality), from Tom Fisher and Mengzhen Liu,
*Minimisation of 2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 1 and 3).

## Main declarations

* **Six-variable colexicographic indexing**: `Papers.«arxiv-2309.06220».pairOfFin6`,
  `Papers.«arxiv-2309.06220».pairOfFin6_def`.
* **Alternating matrices and the Klein quadric**:
  `Papers.«arxiv-2309.06220».altMatrix`, `Papers.«arxiv-2309.06220».altMatrix_injective`,
  `Papers.«arxiv-2309.06220».existsUnique_altMatrix_eq`, `Papers.«arxiv-2309.06220».kleinG`,
  `Papers.«arxiv-2309.06220».kleinG_eq_pfaffian`,
  `Papers.«arxiv-2309.06220».kleinG_sq_eq_det_altMatrix`, `Papers.«arxiv-2309.06220».bG`,
  `Papers.«arxiv-2309.06220».toMatrix_polarBilin_kleinG`, `Papers.«arxiv-2309.06220».det_bG`.
* **Exterior square `wedge2` and duality identity**:
  `Papers.«arxiv-2309.06220».wedge2`, `Papers.«arxiv-2309.06220».wedge2MonoidHom`,
  `Papers.«arxiv-2309.06220».wedge2GLHom`, `Papers.«arxiv-2309.06220».altMatrix_wedge2_mulVec`,
  `Papers.«arxiv-2309.06220».det_wedge2`, `Papers.«arxiv-2309.06220».kleinG_comp_wedge2`,
  `Papers.«arxiv-2309.06220».wedge2_transpose_mul_bG_mul_wedge2`,
  `Papers.«arxiv-2309.06220».wedge2_adjugate_transpose`,
  `Papers.«arxiv-2309.06220».wedge2_inv_transpose`,
  `Papers.«arxiv-2309.06220».wedge2_inv_transpose_field`.

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 1.1 (`\label{sec:models}`, lines 91–133): `pairOfFin6`, `altMatrix`, `kleinG`,
  `kleinG_eq_pfaffian`, `kleinG_sq_eq_det_altMatrix`, `bG`, `toMatrix_polarBilin_kleinG`,
  `wedge2`, `altMatrix_wedge2_mulVec`, `det_wedge2`, `kleinG_comp_wedge2`.
- Section 3 (`\label{rem:dual}`, lines 466–474): `wedge2_adjugate_transpose`,
  `wedge2_inv_transpose`, `wedge2_inv_transpose_field`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Six-Variable Colexicographic Indexing -/

section ColexIndexing

/-- Colexicographic bijection between `Fin 6` and strictly increasing pairs in `Fin 4 × Fin 4`,
ordering `(0,1), (0,2), (1,2), (0,3), (1,3), (2,3)` to match `z_{12}, z_{13}, z_{23}, z_{14},
z_{24}, z_{34}`. -/
def pairOfFin6 : Fin 6 ≃ {p : Fin 4 × Fin 4 // p.1 < p.2} where
  toFun
    | 0 => ⟨(0, 1), by decide⟩
    | 1 => ⟨(0, 2), by decide⟩
    | 2 => ⟨(1, 2), by decide⟩
    | 3 => ⟨(0, 3), by decide⟩
    | 4 => ⟨(1, 3), by decide⟩
    | 5 => ⟨(2, 3), by decide⟩
  invFun p :=
    ⟨p.1.2.1 * (p.1.2.1 - 1) / 2 + p.1.1.1, by
      rcases p with ⟨⟨a, b⟩, hab⟩
      change a < b at hab
      fin_cases b <;> dsimp <;> omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Explicit case-split definition of `pairOfFin6`. -/
theorem pairOfFin6_def (i : Fin 6) :
    pairOfFin6 i = match i with
      | 0 => ⟨(0, 1), by decide⟩
      | 1 => ⟨(0, 2), by decide⟩
      | 2 => ⟨(1, 2), by decide⟩
      | 3 => ⟨(0, 3), by decide⟩
      | 4 => ⟨(1, 3), by decide⟩
      | 5 => ⟨(2, 3), by decide⟩ := by
  fin_cases i <;> rfl

/-- The first coordinate of `pairOfFin6 i` is strictly less than the second. -/
theorem pairOfFin6_lt (i : Fin 6) : (pairOfFin6 i).1.1 < (pairOfFin6 i).1.2 :=
  (pairOfFin6 i).2

@[simp] theorem pairOfFin6_zero : (pairOfFin6 0).1 = (0, 1) := rfl
@[simp] theorem pairOfFin6_one : (pairOfFin6 1).1 = (0, 2) := rfl
@[simp] theorem pairOfFin6_two : (pairOfFin6 2).1 = (1, 2) := rfl
@[simp] theorem pairOfFin6_three : (pairOfFin6 3).1 = (0, 3) := rfl
@[simp] theorem pairOfFin6_four : (pairOfFin6 4).1 = (1, 3) := rfl
@[simp] theorem pairOfFin6_five : (pairOfFin6 5).1 = (2, 3) := rfl

@[simp] theorem pairOfFin6_symm_zero_one (h : (0 : Fin 4) < 1) :
    pairOfFin6.symm ⟨(0, 1), h⟩ = 0 := by ext; dsimp [pairOfFin6]
@[simp] theorem pairOfFin6_symm_zero_two (h : (0 : Fin 4) < 2) :
    pairOfFin6.symm ⟨(0, 2), h⟩ = 1 := by ext; dsimp [pairOfFin6]
@[simp] theorem pairOfFin6_symm_one_two (h : (1 : Fin 4) < 2) :
    pairOfFin6.symm ⟨(1, 2), h⟩ = 2 := by ext; dsimp [pairOfFin6]
@[simp] theorem pairOfFin6_symm_zero_three (h : (0 : Fin 4) < 3) :
    pairOfFin6.symm ⟨(0, 3), h⟩ = 3 := by ext; dsimp [pairOfFin6]
@[simp] theorem pairOfFin6_symm_one_three (h : (1 : Fin 4) < 3) :
    pairOfFin6.symm ⟨(1, 3), h⟩ = 4 := by ext; dsimp [pairOfFin6]
@[simp] theorem pairOfFin6_symm_two_three (h : (2 : Fin 4) < 3) :
    pairOfFin6.symm ⟨(2, 3), h⟩ = 5 := by ext; dsimp [pairOfFin6]

end ColexIndexing

/-! ### 2. Alternating Matrix Map, Klein Form `G`, and Polar Matrix `bG` -/

section AltMatrixAndKleinG

/-- Linear isomorphism from `Fin 6 → R` to alternating `4 × 4` matrices over `R`, placing
`z 0, ..., z 5` into the strictly upper-triangular positions ordered by `pairOfFin6`. -/
def altMatrix {R : Type*} [CommRing R] : (Fin 6 → R) →ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun z := Matrix.ofStrictUpper fun p ↦ z (pairOfFin6.symm p)
  map_add' z₁ z₂ := by
    ext i j
    simp only [Matrix.ofStrictUpper_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext i j
    simp only [Matrix.ofStrictUpper_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Matrix.smul_apply]
    split_ifs <;> ring

/-- Definitional characterization of `altMatrix` via `Matrix.ofStrictUpper`. -/
theorem altMatrix_def {R : Type*} [CommRing R] (z : Fin 6 → R) :
    altMatrix z = Matrix.ofStrictUpper fun p ↦ z (pairOfFin6.symm p) :=
  rfl

/-- Entrywise formula for `altMatrix z`. -/
theorem altMatrix_apply {R : Type*} [CommRing R] (z : Fin 6 → R) (i j : Fin 4) :
    altMatrix z i j =
      if h : i < j then z (pairOfFin6.symm ⟨(i, j), h⟩)
      else if h : j < i then -z (pairOfFin6.symm ⟨(j, i), h⟩)
      else 0 := by
  rw [altMatrix_def, Matrix.ofStrictUpper_apply]

/-- Every `altMatrix z` is skew-symmetric: `(altMatrix z)ᵀ = -altMatrix z`. -/
@[simp, grind =]
theorem altMatrix_transpose {R : Type*} [CommRing R] (z : Fin 6 → R) :
    (altMatrix z)ᵀ = -altMatrix z :=
  Matrix.transpose_ofStrictUpper _

/-- Every `altMatrix z` has zero diagonal in every characteristic. -/
@[simp, grind =]
theorem altMatrix_diag {R : Type*} [CommRing R] (z : Fin 6 → R) (i : Fin 4) :
    altMatrix z i i = 0 :=
  Matrix.ofStrictUpper_apply_diag _ i

/-- Evaluating `altMatrix z` at the pair `pairOfFin6 i` recovers `z i`. -/
@[simp]
theorem altMatrix_pairOfFin6 {R : Type*} [CommRing R] (z : Fin 6 → R) (i : Fin 6) :
    altMatrix z (pairOfFin6 i).1.1 (pairOfFin6 i).1.2 = z i := by
  rw [altMatrix_def, Matrix.ofStrictUpper_apply_of_lt _ (pairOfFin6 i), Equiv.symm_apply_apply]

/-- Evaluating `altMatrix z` at the swapped pair `pairOfFin6 i` returns `-z i`. -/
@[simp]
theorem altMatrix_pairOfFin6_swap {R : Type*} [CommRing R] (z : Fin 6 → R) (i : Fin 6) :
    altMatrix z (pairOfFin6 i).1.2 (pairOfFin6 i).1.1 = -z i := by
  rw [altMatrix_def, Matrix.ofStrictUpper_apply_of_gt _ (pairOfFin6 i), Equiv.symm_apply_apply]

/-- `altMatrix` is injective over every commutative ring. -/
theorem altMatrix_injective {R : Type*} [CommRing R] :
    Function.Injective (altMatrix (R := R)) := by
  intro z₁ z₂ h
  ext i
  rw [← altMatrix_pairOfFin6 z₁ i, ← altMatrix_pairOfFin6 z₂ i, h]

/-- Characteristic-free characterization: every `4 × 4` alternating matrix (`Aᵀ = -A` and
`∀ i, A i i = 0`) is uniquely of the form `altMatrix z`. -/
theorem existsUnique_altMatrix_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    ∃! z : Fin 6 → R, altMatrix z = A := by
  refine ⟨fun i ↦ A (pairOfFin6 i).1.1 (pairOfFin6 i).1.2, ?_, fun z' hz' ↦ ?_⟩
  · refine Matrix.ext_of_lt_of_transpose_eq_neg (altMatrix_transpose _) hA (altMatrix_diag _) hd ?_
    intro i j hij
    simp [altMatrix_apply, hij]
  · exact altMatrix_injective (hz'.trans (Matrix.ext_of_lt_of_transpose_eq_neg
      (altMatrix_transpose _) hA (altMatrix_diag _) hd fun i j hij ↦ by
        simp [altMatrix_apply, hij]).symm)

/-- Ring homomorphisms commute entrywise with `altMatrix`. -/
@[simp]
theorem map_altMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : Fin 6 → R) :
    (altMatrix z).map φ = altMatrix (φ ∘ z) := by
  ext i j
  simp only [Matrix.map_apply, altMatrix_apply, Function.comp_apply]
  split_ifs <;> simp

/-- The Klein Pfaffian quadratic form `G(z) = z 0 * z 5 - z 1 * z 4 + z 2 * z 3` on
`Fin 6 → R` over any commutative ring `R`. -/
def kleinG (R : Type*) [CommRing R] : QuadraticForm R (Fin 6 → R) :=
  QuadraticMap.ofPolar
    (fun z ↦ z 0 * z 5 - z 1 * z 4 + z 2 * z 3)
    (fun a z ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y ↦ by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
    (fun a x y ↦ by simp only [QuadraticMap.polar, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)

/-- Definitional expansion of `kleinG R` in terms of coordinate products `QuadraticMap.proj`. -/
theorem kleinG_def (R : Type*) [CommRing R] :
    kleinG R =
      QuadraticMap.proj (R := R) (n := Fin 6) 0 5 -
        QuadraticMap.proj (R := R) (n := Fin 6) 1 4 +
        QuadraticMap.proj (R := R) (n := Fin 6) 2 3 := by
  ext z
  simp [kleinG]

/-- Pointwise evaluation of `kleinG R`. -/
@[simp, grind =]
theorem kleinG_apply {R : Type*} [CommRing R] (z : Fin 6 → R) :
    kleinG R z = z 0 * z 5 - z 1 * z 4 + z 2 * z 3 :=
  rfl

/-- Explicit formula for the polarization `QuadraticMap.polar (kleinG R)`. -/
theorem polar_kleinG {R : Type*} [CommRing R] (x y : Fin 6 → R) :
    QuadraticMap.polar (kleinG R) x y =
      x 0 * y 5 + x 5 * y 0 - x 1 * y 4 - x 4 * y 1 + x 2 * y 3 + x 3 * y 2 := by
  simp only [QuadraticMap.polar, kleinG_apply, Pi.add_apply]
  ring

/-- `kleinG R z` equals the Pfaffian of the alternating `4 × 4` matrix `altMatrix z`. -/
theorem kleinG_eq_pfaffian {R : Type*} [CommRing R] (z : Fin 6 → R) :
    kleinG R z = Matrix.pfaffian (m := 2) (altMatrix z) := by
  rw [Matrix.pfaffian_fin_four, kleinG_apply]
  have h01 : altMatrix z 0 1 = z 0 := altMatrix_pairOfFin6 z 0
  have h02 : altMatrix z 0 2 = z 1 := altMatrix_pairOfFin6 z 1
  have h12 : altMatrix z 1 2 = z 2 := altMatrix_pairOfFin6 z 2
  have h03 : altMatrix z 0 3 = z 3 := altMatrix_pairOfFin6 z 3
  have h13 : altMatrix z 1 3 = z 4 := altMatrix_pairOfFin6 z 4
  have h23 : altMatrix z 2 3 = z 5 := altMatrix_pairOfFin6 z 5
  rw [h01, h23, h02, h13, h03, h12]
  ring

/-- By Cayley's identity, `kleinG R z ^ 2 = (altMatrix z).det` over every commutative ring. -/
theorem kleinG_sq_eq_det_altMatrix {R : Type*} [CommRing R] (z : Fin 6 → R) :
    kleinG R z ^ 2 = (altMatrix z).det := by
  rw [kleinG_eq_pfaffian,
    Matrix.pfaffian_sq_eq_det (m := 2) (altMatrix_transpose z) (altMatrix_diag z)]

/-- The `6 × 6` Hessian polar matrix `bG R = antidiag(1, -1, 1, 1, -1, 1)` of `kleinG R`. -/
def bG (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun (i j : Fin 6) ↦
    if (i : ℕ) + (j : ℕ) = 5 then if i = 1 ∨ i = 4 then -1 else 1 else 0

/-- Definitional characterization of `bG R`. -/
theorem bG_def (R : Type*) [CommRing R] :
    bG R = Matrix.of fun (i j : Fin 6) ↦
      if (i : ℕ) + (j : ℕ) = 5 then if i = 1 ∨ i = 4 then -1 else 1 else 0 :=
  rfl

/-- Entrywise formula for `bG R`. -/
theorem bG_apply {R : Type*} [CommRing R] (i j : Fin 6) :
    bG R i j = if (i : ℕ) + (j : ℕ) = 5 then if i = 1 ∨ i = 4 then -1 else 1 else 0 :=
  rfl

/-- The matrix of `(kleinG R).polarBilin` in the standard basis `Pi.basisFun R (Fin 6)` is
`bG R`. -/
theorem toMatrix_polarBilin_kleinG (R : Type*) [CommRing R] :
    LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin 6)) (kleinG R).polarBilin = bG R := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    QuadraticMap.polarBilin_apply_apply, polar_kleinG, bG_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `bG R` is symmetric: `(bG R)ᵀ = bG R`. -/
@[simp, grind =]
theorem bG_transpose (R : Type*) [CommRing R] : (bG R)ᵀ = bG R := by
  ext i j
  simp only [Matrix.transpose_apply, bG_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `bG R` is involutive: `bG R * bG R = 1`. -/
@[simp, grind =]
theorem bG_mul_self (R : Type*) [CommRing R] : bG R * bG R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [bG_apply]

/-- The determinant of `bG R` is `-1` over every commutative ring `R`. -/
@[simp]
theorem det_bG (R : Type*) [CommRing R] : (bG R).det = -1 := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3
  have hσ : ∀ j : Fin 6, σ j = j.rev := by decide
  have hfac : bG R = Matrix.diagonal ![1, -1, 1, 1, -1, 1] *
      (1 : Matrix (Fin 6) (Fin 6) R).submatrix id σ := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        bG_apply, hσ]
      fin_cases i <;> fin_cases j <;> simp
    · intro k _ hki
      simp [Matrix.diagonal_apply_ne _ hki.symm]
    · simp
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_six, Matrix.det_permute',
    Matrix.det_one, mul_one]
  have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
    dsimp [σ]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3)]
    norm_num
  rw [hsign]
  norm_num

/-- Ring homomorphisms preserve `bG` entrywise. -/
@[simp]
theorem map_bG {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (bG R).map φ = bG S := by
  ext i j
  simp only [Matrix.map_apply, bG_apply]
  split_ifs <;> simp

/-- Action of `bG R` on a `6`-vector reverses coordinates and negates indices `1` and `4`. -/
theorem bG_mulVec {R : Type*} [CommRing R] (z : Fin 6 → R) :
    bG R *ᵥ z = ![z 5, -z 4, z 3, z 2, -z 1, z 0] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [bG_apply]

end AltMatrixAndKleinG

/-! ### 3. Exterior Square `wedge2` of `4 × 4` Matrices and Duality Identity -/

section Wedge2

/-- Computable exterior square `∧^2 P : Matrix (Fin 6) (Fin 6) R` of a `4 × 4` matrix `P`,
whose `(p, q)` entry is the `2 × 2` minor `P a c * P b d - P a d * P b c` at `pairOfFin6 p =
(a, b)` and `pairOfFin6 q = (c, d)`. -/
def wedge2 {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun p q ↦
    let a := (pairOfFin6 p).1.1
    let b := (pairOfFin6 p).1.2
    let c := (pairOfFin6 q).1.1
    let d := (pairOfFin6 q).1.2
    P a c * P b d - P a d * P b c

/-- Definitional unfolding of `wedge2`. -/
theorem wedge2_def {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2 P = Matrix.of fun p q ↦
      P (pairOfFin6 p).1.1 (pairOfFin6 q).1.1 * P (pairOfFin6 p).1.2 (pairOfFin6 q).1.2 -
        P (pairOfFin6 p).1.1 (pairOfFin6 q).1.2 * P (pairOfFin6 p).1.2 (pairOfFin6 q).1.1 :=
  rfl

/-- Entrywise `2 × 2` minor formula for `wedge2 P`. -/
@[simp, grind =]
theorem wedge2_apply {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) (p q : Fin 6) :
    wedge2 P p q =
      P (pairOfFin6 p).1.1 (pairOfFin6 q).1.1 * P (pairOfFin6 p).1.2 (pairOfFin6 q).1.2 -
        P (pairOfFin6 p).1.1 (pairOfFin6 q).1.2 * P (pairOfFin6 p).1.2 (pairOfFin6 q).1.1 :=
  rfl

private def pairEquivOrderEmb : {p : Fin 4 × Fin 4 // p.1 < p.2} ≃ (Fin 2 ↪o Fin 4) where
  toFun p :=
    OrderEmbedding.ofStrictMono ![p.1.1, p.1.2]
      (Fin.strictMono_iff_lt_succ.2 fun k ↦ by fin_cases k; exact p.2)
  invFun f := ⟨(f 0, f 1), f.strictMono (by decide)⟩
  left_inv p := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private noncomputable def fin6EquivChooseFourTwo : Fin 6 ≃ Fin (Nat.choose 4 2) :=
  pairOfFin6.trans (pairEquivOrderEmb.trans
    (Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv 4 2)))

private theorem wedge2_eq_submatrix_compound {R : Type*} [CommRing R]
    (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2 P = (Matrix.compound 2 P).submatrix fin6EquivChooseFourTwo fin6EquivChooseFourTwo := by
  ext p q
  rw [wedge2_apply, Matrix.submatrix_apply, Matrix.compound_apply, Matrix.det_fin_two]
  have hrow :
      Set.powersetCard.ofFinEmbEquiv.symm
        ((Set.powersetCard.finChooseEquiv 4 2).symm (fin6EquivChooseFourTwo p)) =
        pairEquivOrderEmb (pairOfFin6 p) := by
    dsimp [fin6EquivChooseFourTwo]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hcol :
      Set.powersetCard.ofFinEmbEquiv.symm
        ((Set.powersetCard.finChooseEquiv 4 2).symm (fin6EquivChooseFourTwo q)) =
        pairEquivOrderEmb (pairOfFin6 q) := by
    dsimp [fin6EquivChooseFourTwo]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hrow, hcol]
  rfl

/-- `wedge2 1 = 1`. -/
@[simp]
theorem wedge2_one (R : Type*) [CommRing R] :
    wedge2 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  rw [wedge2_eq_submatrix_compound, Matrix.compound_one]
  exact Matrix.submatrix_one_equiv fin6EquivChooseFourTwo

/-- Multiplicativity of `wedge2`: `wedge2 (P * Q) = wedge2 P * wedge2 Q`. -/
theorem wedge2_mul {R : Type*} [CommRing R] (P Q : Matrix (Fin 4) (Fin 4) R) :
    wedge2 (P * Q) = wedge2 P * wedge2 Q := by
  rw [wedge2_eq_submatrix_compound, wedge2_eq_submatrix_compound, wedge2_eq_submatrix_compound,
    Matrix.compound_mul, Matrix.submatrix_mul_equiv]

/-- Scalar homogeneity of `wedge2`: `wedge2 (c • P) = c ^ 2 • wedge2 P`. -/
@[simp]
theorem wedge2_smul {R : Type*} [CommRing R] (c : R) (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2 (c • P) = c ^ 2 • wedge2 P := by
  ext p q
  simp only [wedge2_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Transposition commutes with `wedge2`: `wedge2 Pᵀ = (wedge2 P)ᵀ`. -/
@[simp]
theorem wedge2_transpose {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2 Pᵀ = (wedge2 P)ᵀ := by
  ext p q
  simp only [wedge2_apply, Matrix.transpose_apply]
  ring

/-- Ring homomorphisms commute entrywise with `wedge2`. -/
@[simp]
theorem map_wedge2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Matrix (Fin 4) (Fin 4) R) :
    (wedge2 P).map φ = wedge2 (P.map φ) := by
  ext p q
  simp only [Matrix.map_apply, wedge2_apply, map_sub, map_mul]

/-- `wedge2` as a monoid homomorphism `Matrix (Fin 4) (Fin 4) R →* Matrix (Fin 6) (Fin 6) R`. -/
def wedge2MonoidHom (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) R →* Matrix (Fin 6) (Fin 6) R where
  toFun := wedge2
  map_one' := wedge2_one R
  map_mul' := wedge2_mul

/-- Underlying matrix action of `wedge2MonoidHom`. -/
@[simp]
theorem wedge2MonoidHom_apply {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2MonoidHom R P = wedge2 P :=
  rfl

/-- `wedge2` induced on general linear groups: `GL (Fin 4) R →* GL (Fin 6) R`. -/
def wedge2GLHom (R : Type*) [CommRing R] : GL (Fin 4) R →* GL (Fin 6) R :=
  Units.map (wedge2MonoidHom R)

/-- Matrix coercion of `wedge2GLHom`. -/
@[simp]
theorem coe_wedge2GLHom {R : Type*} [CommRing R] (P : GL (Fin 4) R) :
    (wedge2GLHom R P : Matrix (Fin 6) (Fin 6) R) = wedge2 (P : Matrix (Fin 4) (Fin 4) R) :=
  rfl

/-- Congruence by `P` on `altMatrix z` corresponds to multiplying `z` by `wedge2 P`:
`P * altMatrix z * Pᵀ = altMatrix (wedge2 P *ᵥ z)`. -/
theorem altMatrix_wedge2_mulVec {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R)
    (z : Fin 6 → R) :
    P * altMatrix z * Pᵀ = altMatrix (wedge2 P *ᵥ z) := by
  have htr : (P * altMatrix z * Pᵀ)ᵀ = -(P * altMatrix z * Pᵀ) := by
    have h := Matrix.transpose_transpose_mul_mul_of_isAlt (altMatrix_transpose z) Pᵀ
    simpa only [Matrix.transpose_transpose] using h
  have hd : ∀ i, (P * altMatrix z * Pᵀ) i i = 0 := by
    intro i
    have h := Matrix.diag_transpose_mul_mul_of_isAlt (altMatrix_transpose z) (altMatrix_diag z) Pᵀ i
    simpa only [Matrix.transpose_transpose] using h
  refine Matrix.ext_of_lt_of_transpose_eq_neg htr (altMatrix_transpose _) hd (altMatrix_diag _)
    fun a b hab ↦ ?_
  simp only [altMatrix_apply, hab, ↓reduceDIte]
  set p := pairOfFin6.symm ⟨(a, b), hab⟩
  have hpa : (pairOfFin6 p).1.1 = a := by simp [p]
  have hpb : (pairOfFin6 p).1.2 = b := by simp [p]
  let u (k l : Fin 4) : R := if hkl : k < l then z (pairOfFin6.symm ⟨(k, l), hkl⟩) else 0
  have halt (k l : Fin 4) : altMatrix z k l = u k l - u l k := by
    rw [altMatrix_apply]
    rcases lt_trichotomy k l with h | rfl | h
    · simp [u, h, h.not_gt]
    · simp [u]
    · simp [u, h, h.not_gt]
  have hlhs : (P * altMatrix z * Pᵀ) a b =
      ∑ k : Fin 4, ∑ l : Fin 4, (P a k * P b l - P a l * P b k) * u k l := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, halt]
    calc
      ∑ l : Fin 4, ∑ k : Fin 4, P a k * (u k l - u l k) * P b l
        = (∑ l : Fin 4, ∑ k : Fin 4, P a k * u k l * P b l) -
          (∑ l : Fin 4, ∑ k : Fin 4, P a k * u l k * P b l) := by
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
      _ = (∑ k : Fin 4, ∑ l : Fin 4, P a k * P b l * u k l) -
          (∑ k : Fin 4, ∑ l : Fin 4, P a l * P b k * u k l) := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ k : Fin 4, ∑ l : Fin 4, (P a k * P b l - P a l * P b k) * u k l := by
          simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  have hrhs : (wedge2 P *ᵥ z) p =
      ∑ k : Fin 4, ∑ l : Fin 4, (P a k * P b l - P a l * P b k) * u k l := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp pairOfFin6.symm]
    have hsub :
        ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
          wedge2 P p (pairOfFin6.symm q) * z (pairOfFin6.symm q) =
          ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q ↦ q.1 < q.2),
            (P a q.1 * P b q.2 - P a q.2 * P b q.1) * u q.1 q.2 := by
      refine Finset.sum_bij (fun q _ ↦ q.1)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        fun q _ ↦ ?_
      simp only [wedge2_apply, Equiv.apply_symm_apply, hpa, hpb, u, q.2, ↓reduceDIte]
    rw [hsub]
    symm
    have hprod :
        ∑ q : Fin 4 × Fin 4, (P a q.1 * P b q.2 - P a q.2 * P b q.1) * u q.1 q.2 =
          ∑ k : Fin 4, ∑ l : Fin 4, (P a k * P b l - P a l * P b k) * u k l :=
      Fintype.sum_prod_type _
    rw [← hprod, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 4 × Fin 4))
      (fun q ↦ q.1 < q.2)]
    have hzero :
        ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q ↦ ¬ q.1 < q.2),
          (P a q.1 * P b q.2 - P a q.2 * P b q.1) * u q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by simp [u, (Finset.mem_filter.mp hq).2]
    rw [hzero, add_zero]
  exact hlhs.trans hrhs.symm

/-- Uniqueness of `wedge2 P *ᵥ z` in `P * altMatrix z * Pᵀ = altMatrix (wedge2 P *ᵥ z)`. -/
theorem eq_wedge2_mulVec_of_altMatrix_eq {R : Type*} [CommRing R] {P : Matrix (Fin 4) (Fin 4) R}
    {z z' : Fin 6 → R} (h : altMatrix z' = P * altMatrix z * Pᵀ) :
    z' = wedge2 P *ᵥ z :=
  altMatrix_injective (h.trans (altMatrix_wedge2_mulVec P z))

/-- Determinant of the exterior square: `(wedge2 P).det = P.det ^ 3` over every commutative
ring `R`. -/
@[simp]
theorem det_wedge2 {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    (wedge2 P).det = P.det ^ 3 := by
  rw [wedge2_eq_submatrix_compound, Matrix.det_submatrix_equiv_self,
    Matrix.det_compound (by decide : 1 ≤ 2) P]
  rfl

/-- `kleinG` transforms under `wedge2 P` by scaling with `P.det`:
`(kleinG R).comp (wedge2 P).mulVecLin = P.det • kleinG R`. -/
theorem kleinG_comp_wedge2 {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    (kleinG R).comp (wedge2 P).mulVecLin = P.det • kleinG R := by
  ext z
  simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_apply, smul_eq_mul,
    kleinG_eq_pfaffian]
  rw [← altMatrix_wedge2_mulVec]
  have h := Matrix.pfaffian_transpose_mul_mul (m := 2) (altMatrix_transpose z) (altMatrix_diag z) Pᵀ
  simpa only [Matrix.transpose_transpose, Matrix.det_transpose] using h

/-- Matrix congruence form of `G`-equivariance: `(wedge2 P)ᵀ * bG R * wedge2 P = P.det • bG R`. -/
theorem wedge2_transpose_mul_bG_mul_wedge2 {R : Type*} [CommRing R]
    (P : Matrix (Fin 4) (Fin 4) R) :
    (wedge2 P)ᵀ * bG R * wedge2 P = P.det • bG R := by
  have hpol := congrArg QuadraticMap.polarBilin (kleinG_comp_wedge2 P)
  have hsmul : (P.det • kleinG R).polarBilin = P.det • (kleinG R).polarBilin := by
    ext x y
    simp [QuadraticMap.polar_smul]
  rw [QuadraticMap.polarBilin_comp, hsmul] at hpol
  have hmat := congrArg (LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin 6))) hpol
  rw [LinearMap.BilinForm.toMatrix_basisFun] at hmat
  change LinearMap.toMatrix₂' R _ = LinearMap.toMatrix₂' R _ at hmat
  rw [LinearMap.toMatrix₂'_compl₁₂, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
    map_smul] at hmat
  change (wedge2 P)ᵀ * LinearMap.BilinForm.toMatrix' (kleinG R).polarBilin * wedge2 P =
    P.det • LinearMap.BilinForm.toMatrix' (kleinG R).polarBilin at hmat
  rw [← LinearMap.BilinForm.toMatrix_basisFun, toMatrix_polarBilin_kleinG] at hmat
  exact hmat

/-- **Remark 3.2 duality identity.** Over every commutative ring `R` and for every `4 × 4` matrix
`P`, `wedge2 (P.adjugate)ᵀ = P.det • (bG R * wedge2 P * bG R)`. -/
theorem wedge2_adjugate_transpose {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) :
    wedge2 (P.adjugate)ᵀ = P.det • (bG R * wedge2 P * bG R) := by
  let S := MvPolynomial (Fin 4 × Fin 4) ℤ
  let U : Matrix (Fin 4) (Fin 4) S := Matrix.mvPolynomialX (Fin 4) (Fin 4) ℤ
  have hkey : ∀ (A : Matrix (Fin 4) (Fin 4) S),
      wedge2 Aᵀ * wedge2 (A.adjugate)ᵀ =
        wedge2 Aᵀ * (A.det • (bG S * wedge2 A * bG S)) := by
    intro A
    have hlhs : wedge2 Aᵀ * wedge2 (A.adjugate)ᵀ = A.det ^ 2 • (1 : Matrix (Fin 6) (Fin 6) S) := by
      rw [← wedge2_mul, ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
        Matrix.transpose_one, wedge2_smul, wedge2_one]
    have hrhs : wedge2 Aᵀ * (A.det • (bG S * wedge2 A * bG S)) =
        A.det ^ 2 • (1 : Matrix (Fin 6) (Fin 6) S) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wedge2_transpose,
        wedge2_transpose_mul_bG_mul_wedge2, Matrix.smul_mul, smul_smul,
        bG_mul_self, sq]
    exact hlhs.trans hrhs.symm
  have hdet_ne : (wedge2 Uᵀ).det ≠ 0 := by
    rw [det_wedge2, Matrix.det_transpose]
    exact pow_ne_zero 3 (Matrix.det_mvPolynomialX_ne_zero (Fin 4) ℤ)
  have hreg : IsRegular (wedge2 Uᵀ) :=
    Matrix.isRegular_of_isLeftRegular_det fun _ _ hxy ↦ mul_left_cancel₀ hdet_ne hxy
  have hU : wedge2 (U.adjugate)ᵀ = U.det • (bG S * wedge2 U * bG S) :=
    hreg.left (hkey U)
  let ε : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij ↦ P ij.1 ij.2)
  have hUP : U.map ε = P := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom R) P
  have hcongr := congrArg (fun M : Matrix (Fin 6) (Fin 6) S ↦ M.map ε) hU
  have h1 : (wedge2 (U.adjugate)ᵀ).map ε = wedge2 (P.adjugate)ᵀ := by
    rw [map_wedge2, Matrix.transpose_map, ← RingHom.mapMatrix_apply, ε.map_adjugate,
      RingHom.mapMatrix_apply, hUP]
  have h2 : (U.det • (bG S * wedge2 U * bG S)).map ε = P.det • (bG R * wedge2 P * bG R) := by
    have hdet : ε U.det = P.det := by
      rw [← hUP, RingHom.map_det, RingHom.mapMatrix_apply]
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hdet]
    congr 1
    change ((bG S * wedge2 U * bG S).map ε) p q = (bG R * wedge2 P * bG R) p q
    rw [Matrix.map_mul, Matrix.map_mul, map_bG, map_wedge2, hUP]
  exact h1.symm.trans (hcongr.trans h2)

/-- Invertible Remark 3.2 duality identity over an arbitrary commutative ring `R`:
`wedge2 (↑P⁻¹)ᵀ = (P.det⁻¹ : Rˣ) • (bG R * wedge2 P.1 * bG R)`. -/
theorem wedge2_inv_transpose {R : Type*} [CommRing R] (P : GL (Fin 4) R) :
    wedge2 (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R)ᵀ =
      ((P.det⁻¹ : Rˣ) : R) • (bG R * wedge2 P.1 * bG R) := by
  have hadj : P.1.adjugate = P.1.det • (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R) := by
    calc P.1.adjugate = (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R) * P.1 * P.1.adjugate := by
          rw [P.inv_mul, Matrix.one_mul]
      _ = (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R) * (P.1 * P.1.adjugate) := Matrix.mul_assoc _ _ _
      _ = P.1.det • (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R) := by
          rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hinv : (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R) = ((P.det⁻¹ : Rˣ) : R) • P.1.adjugate := by
    rw [hadj, smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  rw [hinv, Matrix.transpose_smul, wedge2_smul, wedge2_adjugate_transpose, smul_smul]
  congr 1
  rw [sq, mul_assoc, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]

/-- Field specialization of `wedge2_inv_transpose`. -/
theorem wedge2_inv_transpose_field {K : Type*} [Field K] (P : GL (Fin 4) K) :
    wedge2 (↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ =
      (P.det : K)⁻¹ • (bG K * wedge2 P.1 * bG K) := by
  simpa only [Units.val_inv_eq_inv_val] using wedge2_inv_transpose P

/-- Integral non-diagonal witness for `det_wedge2`, `wedge2_adjugate_transpose`, and
`kleinG_comp_wedge2` on a shear-scaled matrix `P` of determinant `6` over `ℤ`. -/
theorem witness_int_wedge2_non_diagonal :
    let P : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2
        else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then 3
        else if i = j then 1
        else 0
    P.det = 6 ∧ (wedge2 P).det = 216 ∧
      wedge2 (P.adjugate)ᵀ = (6 : ℤ) • (bG ℤ * wedge2 P * bG ℤ) := by
  intro P
  have hup : P.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  have hdet : P.det = 6 := by
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp [P]
  refine ⟨hdet, ?_, ?_⟩
  · rw [det_wedge2, hdet]
    norm_num
  · rw [wedge2_adjugate_transpose, hdet]

end Wedge2

end Papers.arxiv_2309_06220
