module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Skuratovskii, "Extended Special
   Linear group $ESL_2(\mathbb{F})$ and square roots in matrix groups $SL_2(\mathbb{F})$,
   $SL_2(\mathbb{Z})$, $ESL_2(\mathbb{F})$, $GL_2(\mathbb{F}_p)$", arXiv:2307.13873,
   https://arxiv.org/abs/2307.13873. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13873/README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Core Definitions for `ESL_2` and `2 × 2` Matrix Root Criteria

Defines the extended special linear group `ESL_n(R)` (`extendedSpecialLinearGroup`), its
index-2 normal subgroup `SL_n(R)` (`slSubgroup`), the reflection involution `reflectionMat`
generating the semidirect product decomposition `ESL_2(R) ≃* SL_2(R) ⋊ C_2`, and the
shared predicates `IsSimpleMatrix` and `IsScalarMatrix`, together with `2 × 2` specialization
lemmas for `Matrix.upperJordanBlock 2` and the eigenvalue-squaring lemma.

## Main declarations

- `Papers.arxiv_2307_13873.extendedSpecialLinearGroup`: the subgroup of `GL n R` of matrices
  with determinant `1` or `-1`.
- `Papers.arxiv_2307_13873.slSubgroup`: the normal subgroup `SL_n(R) ⊴ ESL_n(R)`.
- `Papers.arxiv_2307_13873.extendedSL2EquivSemidirectProduct`: the group isomorphism
  `ESL_2(R) ≃* SpecialLinearGroup (Fin 2) R ⋊ C_2` whenever `(2 : R) ≠ 0`.
- `Papers.arxiv_2307_13873.slSubgroup_index_eq_two`: `[ESL_2(R) : SL_2(R)] = 2` whenever
  `(2 : R) ≠ 0`.
- `Papers.arxiv_2307_13873.IsSimpleMatrix`, `IsScalarMatrix`: shared `2 × 2` matrix predicates.
- `Papers.arxiv_2307_13873.hasEigenvalue_sq_of_hasEigenvalue`: eigenvalue squaring for `B ^ 2`.

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Definition 1 (`\label{ESL}`, lines 256–293): `extendedSpecialLinearGroup`, `slSubgroup`,
    `reflectionMat`, `extendedSL2EquivSemidirectProduct`, `slSubgroup_index_eq_two`.
  - Preliminaries (lines 453–460): `IsSimpleMatrix`, `IsScalarMatrix`.
  - Lemma 1 (`\label{eigenval}`, lines 733–735): `hasEigenvalue_sq_of_hasEigenvalue`.

## Source notes

None in this module; note that the index-2 and semidirect-product claims require `(2 : R) ≠ 0`,
whereas in characteristic 2 `ESL_n(R) = SL_n(R)` (`slSubgroup_eq_top_of_char_two`).
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix Polynomial

/-! ### Extended Special Linear Group `ESL_n(R)` -/

section ExtendedSL

variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]

/-- The extended special linear group `ESL_n(R)`, defined as the subgroup of `GL n R`
consisting of all matrices with determinant `1` or `-1`. -/
def extendedSpecialLinearGroup : Subgroup (GL n R) where
  carrier := {g : GL n R | (g.det : R) = 1 ∨ (g.det : R) = -1}
  one_mem' := Or.inl (by change ((1 : GL n R).det : R) = 1; simp)
  mul_mem' := by
    intro a b ha hb
    change ((a * b).det : R) = 1 ∨ ((a * b).det : R) = -1
    rw [map_mul, Units.val_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  inv_mem' := by
    intro a ha
    change (a⁻¹.det : R) = 1 ∨ (a⁻¹.det : R) = -1
    have hmul : (a.det : R) * (a⁻¹.det : R) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rcases ha with ha | ha
    · left
      simpa [ha] using hmul
    · right
      have : -(a⁻¹.det : R) = 1 := by simpa [ha] using hmul
      have hneg := congrArg Neg.neg this
      simpa using hneg

theorem extendedSpecialLinearGroup_def :
    (extendedSpecialLinearGroup n R : Set (GL n R)) =
      {g : GL n R | (g.det : R) = 1 ∨ (g.det : R) = -1} := by
  rfl

/-- The determinant-1 subgroup `SL_n(R)` viewed as a subgroup of `ESL_n(R)`. -/
def slSubgroup : Subgroup (extendedSpecialLinearGroup n R) where
  carrier := {g : extendedSpecialLinearGroup n R | (g.1.det : R) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ((a.1 * b.1).det : R) = 1
    rw [map_mul, Units.val_mul, ha, hb, mul_one]
  inv_mem' := by
    intro a ha
    change (a.1⁻¹.det : R) = 1
    have hmul : (a.1.det : R) * (a.1⁻¹.det : R) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have ha' : (a.1.det : R) = 1 := ha
    rw [ha', one_mul] at hmul
    exact hmul

theorem slSubgroup_def :
    (slSubgroup n R : Set (extendedSpecialLinearGroup n R)) =
      {g : extendedSpecialLinearGroup n R | (g.1.det : R) = 1} := by
  rfl

/-- Canonical inclusion homomorphism `SL_n(R) →* ESL_n(R)`. -/
def slToExtendedSL :
    Matrix.SpecialLinearGroup n R →* extendedSpecialLinearGroup n R where
  toFun A :=
    ⟨Matrix.SpecialLinearGroup.toGL A, by
      left
      simp⟩
  map_one' := by
    ext i j
    simp
  map_mul' A B := by
    ext i j
    simp

/-- Canonical group isomorphism between `slSubgroup n R` and `Matrix.SpecialLinearGroup n R`. -/
def slSubgroupEquivSL :
    slSubgroup n R ≃* Matrix.SpecialLinearGroup n R where
  toFun g := ⟨((g.1 : GL n R) : Matrix n n R), by
    have hg : ((g.1 : GL n R).det : R) = 1 := g.2
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg⟩
  invFun A := ⟨slToExtendedSL n R A, by
    change ((Matrix.SpecialLinearGroup.toGL A).det : R) = 1
    simp⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    rfl
  right_inv A := by
    apply Subtype.ext
    rfl
  map_mul' a b := by
    apply Subtype.ext
    rfl

end ExtendedSL

section ExtendedSLAPI

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

@[simp]
theorem mem_extendedSpecialLinearGroup_iff (g : GL n R) :
    g ∈ extendedSpecialLinearGroup n R ↔ (g.det : R) = 1 ∨ (g.det : R) = -1 := by
  rfl

theorem det_coe_eq_one_or_neg_one (g : extendedSpecialLinearGroup n R) :
    ((g : GL n R) : Matrix n n R).det = 1 ∨ ((g : GL n R) : Matrix n n R).det = -1 := by
  have hg : ((g : GL n R).det : R) = 1 ∨ ((g : GL n R).det : R) = -1 := g.2
  simpa [Matrix.GeneralLinearGroup.val_det_apply] using hg

/-- Construct an element of `ESL_n(R)` from a matrix whose determinant is `1` or `-1`. -/
noncomputable def extendedSLOfMatrix (M : Matrix n n R) (hM : M.det = 1 ∨ M.det = -1) :
    extendedSpecialLinearGroup n R :=
  let g : GL n R := Matrix.nonsingInvUnit M (by
    rcases hM with h | h
    · rw [h]; exact isUnit_one
    · rw [h]; exact isUnit_one.neg)
  ⟨g, by
    change ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) = 1 ∨
      ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) = -1
    have hdet : ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) = M.det := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      rfl
    rwa [hdet]⟩

@[simp]
theorem coe_extendedSLOfMatrix (M : Matrix n n R) (hM : M.det = 1 ∨ M.det = -1) :
    ((extendedSLOfMatrix M hM : GL n R) : Matrix n n R) = M := by
  rfl

theorem det_extendedSLOfMatrix (M : Matrix n n R) (hM : M.det = 1 ∨ M.det = -1) :
    ((extendedSLOfMatrix M hM : GL n R).det : R) = M.det := by
  simp [Matrix.GeneralLinearGroup.val_det_apply]

@[simp]
theorem mem_slSubgroup_iff (g : extendedSpecialLinearGroup n R) :
    g ∈ slSubgroup n R ↔ (g.1.det : R) = 1 := by
  rfl

/-- `SL_n(R)` is a normal subgroup of `ESL_n(R)` (kernel of the determinant homomorphism). -/
instance slSubgroup_normal : (slSubgroup n R).Normal where
  conj_mem := by
    intro a ha g
    change ((g.1 * a.1 * g.1⁻¹).det : R) = 1
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    have hinv : (g.1.det : R) * ((g.1.det)⁻¹ : Rˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have ha' : (a.1.det : R) = 1 := ha
    rw [ha', mul_one, hinv]

@[simp]
theorem coe_slToExtendedSL (A : Matrix.SpecialLinearGroup n R) :
    ((slToExtendedSL n R A : GL n R) : Matrix n n R) = (A : Matrix n n R) := by
  rfl

theorem slToExtendedSL_injective :
    Function.Injective (slToExtendedSL n R) := by
  intro A B hAB
  ext i j
  have hmat : ((slToExtendedSL n R A : GL n R) : Matrix n n R) =
      ((slToExtendedSL n R B : GL n R) : Matrix n n R) :=
    congrArg (fun g : extendedSpecialLinearGroup n R ↦ ((g : GL n R) : Matrix n n R)) hAB
  simpa using congrFun (congrFun hmat i) j

@[simp]
theorem slSubgroupEquivSL_apply_coe (g : slSubgroup n R) :
    ((slSubgroupEquivSL n R g : Matrix.SpecialLinearGroup n R) : Matrix n n R) =
      ((g.1 : GL n R) : Matrix n n R) := by
  rfl

@[simp]
theorem slSubgroupEquivSL_symm_apply_coe (A : Matrix.SpecialLinearGroup n R) :
    ((((slSubgroupEquivSL n R).symm A).1 : GL n R) : Matrix n n R) =
      (A : Matrix n n R) := by
  rfl

/-- Over a commutative ring of characteristic `2`, `-1 = 1` so `SL_n(R) = ESL_n(R)`. -/
theorem slSubgroup_eq_top_of_char_two [CharP R 2] : slSubgroup n R = ⊤ := by
  ext g
  simp only [mem_slSubgroup_iff, Subgroup.mem_top, iff_true]
  rcases g.2 with h | h
  · exact h
  · rw [h, CharTwo.neg_eq]

/-- Over `ℤ`, every invertible matrix has determinant `±1`, so `ESL_n(ℤ) = GL_n(ℤ)`
(the unimodular matrix group, `main.tex:91, 93, 377-390`). -/
theorem extendedSpecialLinearGroup_int_eq_top :
    extendedSpecialLinearGroup n ℤ = ⊤ := by
  ext g
  simp only [mem_extendedSpecialLinearGroup_iff, Subgroup.mem_top, iff_true]
  exact Int.isUnit_eq_one_or g.det.isUnit

end ExtendedSLAPI

/-! ### Reflection Involution and Semidirect Product `ESL_2(R) ≃* SL_2(R) ⋊ C_2` -/

section ReflectionAndSemidirect

variable (R : Type*) [CommRing R]

/-- The reflection matrix `diag(-1, 1)` in `Matrix (Fin 2) (Fin 2) R`. -/
def reflectionMatrix : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 1, 1 => 1
    | _, _ => 0

theorem reflectionMatrix_def :
    reflectionMatrix R = Matrix.of (fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (-1 : R)
      | 1, 1 => 1
      | _, _ => 0) := by
  rfl

@[simp] theorem reflectionMatrix_00 : reflectionMatrix R 0 0 = -1 := by rfl
@[simp] theorem reflectionMatrix_01 : reflectionMatrix R 0 1 = 0 := by rfl
@[simp] theorem reflectionMatrix_10 : reflectionMatrix R 1 0 = 0 := by rfl
@[simp] theorem reflectionMatrix_11 : reflectionMatrix R 1 1 = 1 := by rfl

@[simp]
theorem det_reflectionMatrix : (reflectionMatrix R).det = -1 := by
  rw [Matrix.det_fin_two]
  simp

@[simp]
theorem reflectionMatrix_mul_self : reflectionMatrix R * reflectionMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The reflection involution `diag(-1, 1)` as an element of `ESL_2(R)`. -/
def reflectionMat : extendedSpecialLinearGroup (Fin 2) R :=
  ⟨⟨reflectionMatrix R, reflectionMatrix R, reflectionMatrix_mul_self R,
    reflectionMatrix_mul_self R⟩, by
    right
    change (reflectionMatrix R).det = -1
    exact det_reflectionMatrix R⟩

@[simp]
theorem coe_reflectionMat :
    ((reflectionMat R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = reflectionMatrix R := by
  rfl

theorem det_reflectionMat :
    ((reflectionMat R : GL (Fin 2) R).det : R) = -1 := by
  change (reflectionMatrix R).det = -1
  exact det_reflectionMatrix R

@[simp]
theorem reflectionMat_mul_self : reflectionMat R * reflectionMat R = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact reflectionMatrix_mul_self R

@[simp]
theorem reflectionMat_sq : reflectionMat R ^ 2 = 1 := by
  rw [sq, reflectionMat_mul_self]

@[simp]
theorem reflectionMat_inv : (reflectionMat R)⁻¹ = reflectionMat R := by
  exact inv_eq_of_mul_eq_one_right (reflectionMat_mul_self R)

/-- Conjugating a `2 × 2` matrix by `diag(-1, 1)` negates the off-diagonal entries. -/
theorem reflectionMatrix_conj (M : Matrix (Fin 2) (Fin 2) R) :
    reflectionMatrix R * M * reflectionMatrix R =
      Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => M 0 0
        | 0, 1 => -M 0 1
        | 1, 0 => -M 1 0
        | 1, 1 => M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The order-2 conjugation automorphism of `SL(2, R)` induced by `diag(-1, 1)`. -/
def reflectionConjAut : MulAut (SpecialLinearGroup (Fin 2) R) where
  toFun A :=
    ⟨reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix, A.prop]
      ring⟩
  invFun A :=
    ⟨reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
      rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix, A.prop]
      ring⟩
  left_inv A := by
    apply Subtype.ext
    change reflectionMatrix R * (reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) *
        reflectionMatrix R) * reflectionMatrix R = (A : Matrix (Fin 2) (Fin 2) R)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.one_mul]
  right_inv A := by
    apply Subtype.ext
    change reflectionMatrix R * (reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) *
        reflectionMatrix R) * reflectionMatrix R = (A : Matrix (Fin 2) (Fin 2) R)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.one_mul]
  map_mul' A B := by
    apply Subtype.ext
    change reflectionMatrix R * ((A : Matrix (Fin 2) (Fin 2) R) * B) * reflectionMatrix R =
      (reflectionMatrix R * A * reflectionMatrix R) *
        (reflectionMatrix R * B * reflectionMatrix R)
    calc
      reflectionMatrix R * ((A : Matrix (Fin 2) (Fin 2) R) * B) * reflectionMatrix R
          = reflectionMatrix R * A * (1 * B) * reflectionMatrix R := by
              rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = reflectionMatrix R * A * ((reflectionMatrix R * reflectionMatrix R) * B) *
            reflectionMatrix R := by rw [reflectionMatrix_mul_self]
      _ = (reflectionMatrix R * A * reflectionMatrix R) *
            (reflectionMatrix R * B * reflectionMatrix R) := by simp only [Matrix.mul_assoc]

@[simp]
theorem coe_reflectionConjAut (A : SpecialLinearGroup (Fin 2) R) :
    ((reflectionConjAut R A : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R := by
  rfl

private theorem eq_one_or_ofAdd_one (c : Multiplicative (ZMod 2)) :
    c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases c with c
  fin_cases c
  · left; rfl
  · right; rfl

/-- Action homomorphism `C_2 →* MulAut (SL(2, R))` sending the non-trivial element to
conjugation by `diag(-1, 1)`. -/
def reflectionConjHom :
    Multiplicative (ZMod 2) →* MulAut (SpecialLinearGroup (Fin 2) R) where
  toFun c := if c = 1 then 1 else reflectionConjAut R
  map_one' := by simp
  map_mul' a b := by
    have hsq : reflectionConjAut R * reflectionConjAut R = 1 := by
      ext A i j
      change (reflectionMatrix R * (reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) *
        reflectionMatrix R) * reflectionMatrix R) i j = (A : Matrix (Fin 2) (Fin 2) R) i j
      have hmat : reflectionMatrix R * (reflectionMatrix R * (A : Matrix (Fin 2) (Fin 2) R) *
          reflectionMatrix R) * reflectionMatrix R = A := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one,
          ← Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.one_mul]
      rw [hmat]
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
      intro h
      have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
      exact (by decide : (1 : ZMod 2) ≠ 0) this
    rcases eq_one_or_ofAdd_one a with rfl | rfl <;> rcases eq_one_or_ofAdd_one b with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · have hprod : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        rw [← ofAdd_add]
        have : (1 : ZMod 2) + 1 = 0 := by decide
        rw [this, ofAdd_zero]
      simp [hne, hprod, hsq]

private theorem neg_one_ne_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) :
    (-1 : R) ≠ 1 := by
  intro h
  apply h2
  have h0 : (1 : R) + 1 = 0 := by
    calc
      (1 : R) + 1 = -1 + 1 := congrArg (· + (1 : R)) h.symm
      _ = 0 := neg_add_cancel 1
  rwa [one_add_one_eq_two] at h0

/-- Group isomorphism `ESL_2(R) ≃* SL(2, R) ⋊ C_2` for any commutative ring `R` with `2 ≠ 0`
(Definition 1, `main.tex:264-281`). -/
noncomputable def extendedSL2EquivSemidirectProduct (h2 : (2 : R) ≠ 0) :
    extendedSpecialLinearGroup (Fin 2) R ≃*
      SpecialLinearGroup (Fin 2) R ⋊[reflectionConjHom R] Multiplicative (ZMod 2) := by
  classical
  have hneg1 : (-1 : R) ≠ 1 := neg_one_ne_one_of_two_ne_zero R h2
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) this
  refine
    { toFun := fun g ↦
        if h : (g.1.det : R) = 1 then
          ⟨⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R), by
            simpa [Matrix.GeneralLinearGroup.val_det_apply] using h⟩, 1⟩
        else
          ⟨⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
            have hneg : (g.1.det : R) = -1 := g.2.resolve_left h
            rw [Matrix.det_mul, det_reflectionMatrix]
            have hgdet : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det = -1 := by
              simpa [Matrix.GeneralLinearGroup.val_det_apply] using hneg
            rw [hgdet]; ring⟩, Multiplicative.ofAdd (1 : ZMod 2)⟩
      invFun := fun p ↦
        slToExtendedSL (Fin 2) R p.left * (if p.right = 1 then 1 else reflectionMat R)
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro g
    by_cases h : (g.1.det : R) = 1
    · simp only [h, ↓reduceDIte, ↓reduceIte, mul_one]
      apply Subtype.ext
      apply Units.ext
      rfl
    · simp only [h, ↓reduceDIte, hne, ↓reduceIte]
      apply Subtype.ext
      apply Units.ext
      change (((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
          reflectionMatrix R = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      rw [Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one]
  · intro p
    rcases p with ⟨A, c⟩
    rcases eq_one_or_ofAdd_one c with rfl | rfl
    · simp only [↓reduceIte, mul_one]
      have hdet : ((slToExtendedSL (Fin 2) R A).1.det : R) = 1 := by
        simp [Matrix.GeneralLinearGroup.val_det_apply]
      simp only [hdet, ↓reduceDIte]
      apply SemidirectProduct.ext
      · apply Subtype.ext; rfl
      · rfl
    · simp only [hne, ↓reduceIte]
      have hdet : (((slToExtendedSL (Fin 2) R A * reflectionMat R).1).det : R) = -1 := by
        change ((A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R).det = -1
        rw [Matrix.det_mul, A.prop, det_reflectionMatrix, one_mul]
      have hne1 : (((slToExtendedSL (Fin 2) R A * reflectionMat R).1).det : R) ≠ 1 := by
        rw [hdet]; exact hneg1
      simp only [hne1, ↓reduceDIte]
      apply SemidirectProduct.ext
      · apply Subtype.ext
        change ((A : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) * reflectionMatrix R =
          (A : Matrix (Fin 2) (Fin 2) R)
        rw [Matrix.mul_assoc, reflectionMatrix_mul_self, Matrix.mul_one]
      · rfl
  · intro a b
    have hmul_det : ∀ x y : extendedSpecialLinearGroup (Fin 2) R,
        ((x * y).1.det : R) = (x.1.det : R) * (y.1.det : R) := fun x y ↦ by
      change ((x.1 * y.1).det : R) = _
      rw [map_mul, Units.val_mul]
    by_cases ha : (a.1.det : R) = 1 <;> by_cases hb : (b.1.det : R) = 1
    · have hab : ((a * b).1.det : R) = 1 := by rw [hmul_det, ha, hb, mul_one]
      simp only [ha, hb, hab, ↓reduceDIte]
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, map_one]
        apply Subtype.ext
        rfl
      · simp only [SemidirectProduct.mul_right, mul_one]
    · have hb' : (b.1.det : R) = -1 := b.2.resolve_left hb
      have hab' : ((a * b).1.det : R) = -1 := by rw [hmul_det, ha, hb', one_mul]
      have hab : ((a * b).1.det : R) ≠ 1 := by rw [hab']; exact hneg1
      simp only [ha, hb, hab, ↓reduceDIte]
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, map_one]
        apply Subtype.ext
        change ((a.1 : Matrix (Fin 2) (Fin 2) R) * b.1) * reflectionMatrix R =
          (a.1 : Matrix (Fin 2) (Fin 2) R) * (b.1 * reflectionMatrix R)
        rw [Matrix.mul_assoc]
      · simp only [SemidirectProduct.mul_right, one_mul]
    · have ha' : (a.1.det : R) = -1 := a.2.resolve_left ha
      have hab' : ((a * b).1.det : R) = -1 := by rw [hmul_det, ha', hb, mul_one]
      have hab : ((a * b).1.det : R) ≠ 1 := by rw [hab']; exact hneg1
      simp only [ha, hb, hab, ↓reduceDIte]
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left]
        apply Subtype.ext
        change ((a.1 : Matrix (Fin 2) (Fin 2) R) * b.1) * reflectionMatrix R =
          ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
            ((reflectionConjHom R (Multiplicative.ofAdd (1 : ZMod 2))
              ⟨(b.1 : Matrix (Fin 2) (Fin 2) R), by
                simpa [Matrix.GeneralLinearGroup.val_det_apply] using hb⟩ :
              SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
        simp only [reflectionConjHom, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte]
        change ((a.1 : Matrix (Fin 2) (Fin 2) R) * b.1) * reflectionMatrix R =
          ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
            (reflectionMatrix R * (b.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R)
        calc
          ((a.1 : Matrix (Fin 2) (Fin 2) R) * b.1) * reflectionMatrix R
              = (a.1 : Matrix (Fin 2) (Fin 2) R) * (1 * b.1) * reflectionMatrix R := by
                  rw [Matrix.one_mul]
          _ = (a.1 : Matrix (Fin 2) (Fin 2) R) * ((reflectionMatrix R * reflectionMatrix R) * b.1) *
                reflectionMatrix R := by rw [reflectionMatrix_mul_self]
          _ = ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
                (reflectionMatrix R * b.1 * reflectionMatrix R) := by simp only [Matrix.mul_assoc]
      · simp only [SemidirectProduct.mul_right, mul_one]
    · have ha' : (a.1.det : R) = -1 := a.2.resolve_left ha
      have hb' : (b.1.det : R) = -1 := b.2.resolve_left hb
      have hab : ((a * b).1.det : R) = 1 := by rw [hmul_det, ha', hb']; ring
      simp only [ha, hb, hab, ↓reduceDIte]
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left]
        apply Subtype.ext
        change ((a.1 : Matrix (Fin 2) (Fin 2) R) * b.1) =
          ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
            ((reflectionConjHom R (Multiplicative.ofAdd (1 : ZMod 2))
              ⟨(b.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R, by
                rw [Matrix.det_mul, det_reflectionMatrix]
                have hbd : (b.1 : Matrix (Fin 2) (Fin 2) R).det = -1 := by
                  simpa [Matrix.GeneralLinearGroup.val_det_apply] using hb'
                rw [hbd]; ring⟩ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
        simp only [reflectionConjHom, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte]
        change (a.1 : Matrix (Fin 2) (Fin 2) R) * b.1 =
          ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
            (reflectionMatrix R * ((b.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
              reflectionMatrix R)
        calc
          (a.1 : Matrix (Fin 2) (Fin 2) R) * b.1
              = (a.1 : Matrix (Fin 2) (Fin 2) R) * ((1 * b.1) * 1) := by
                  rw [Matrix.one_mul, Matrix.mul_one]
          _ = (a.1 : Matrix (Fin 2) (Fin 2) R) *
                (((reflectionMatrix R * reflectionMatrix R) * b.1) *
                  (reflectionMatrix R * reflectionMatrix R)) := by rw [reflectionMatrix_mul_self]
          _ = ((a.1 : Matrix (Fin 2) (Fin 2) R) * reflectionMatrix R) *
                (reflectionMatrix R * (b.1 * reflectionMatrix R) * reflectionMatrix R) := by
                  simp only [Matrix.mul_assoc]
      · simp only [SemidirectProduct.mul_right]
        rw [← ofAdd_add]
        have : (1 : ZMod 2) + 1 = 0 := by decide
        rw [this, ofAdd_zero]

@[simp]
theorem extendedSL2EquivSemidirectProduct_right_eq_one_iff
    (h2 : (2 : R) ≠ 0) (g : extendedSpecialLinearGroup (Fin 2) R) :
    (extendedSL2EquivSemidirectProduct R h2 g).right = 1 ↔ (g.1.det : R) = 1 := by
  classical
  by_cases h : (g.1.det : R) = 1
  · simp only [h, extendedSL2EquivSemidirectProduct, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, ↓reduceDIte]
  · simp only [h, iff_false, extendedSL2EquivSemidirectProduct, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, ↓reduceDIte]
    intro heq
    have : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd heq
    exact (by decide : (1 : ZMod 2) ≠ 0) this

/-- `SL_2(R)` has index `2` in `ESL_2(R)` whenever `(2 : R) ≠ 0` (`main.tex:293`). -/
theorem slSubgroup_index_eq_two (h2 : (2 : R) ≠ 0) :
    (slSubgroup (Fin 2) R).index = 2 := by
  let φ : extendedSpecialLinearGroup (Fin 2) R →* Multiplicative (ZMod 2) :=
    (SemidirectProduct.rightHom (φ := reflectionConjHom R)).comp
      (extendedSL2EquivSemidirectProduct R h2).toMonoidHom
  have hker : φ.ker = slSubgroup (Fin 2) R := by
    ext g
    simp only [MonoidHom.mem_ker, mem_slSubgroup_iff, φ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    exact extendedSL2EquivSemidirectProduct_right_eq_one_iff R h2 g
  have hsurj : Function.Surjective φ := by
    intro c
    use (extendedSL2EquivSemidirectProduct R h2).symm (SemidirectProduct.inr c)
    simp [φ]
  rw [← hker, Subgroup.index_ker]
  have htop : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  rw [htop]
  have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) =
      Nat.card (Multiplicative (ZMod 2)) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [hcard, Nat.card_eq_fintype_card]
  decide

end ReflectionAndSemidirect

/-! ### Shared `2 × 2` Matrix Predicates, Jordan Blocks, and Eigenvalue Squaring -/

section MatrixPredicates

variable {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- A `2 × 2` matrix over a field `K` is *simple* if its characteristic polynomial is separable
(`main.tex:454`). -/
def IsSimpleMatrix (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  A.charpoly.Separable

theorem isSimpleMatrix_def (A : Matrix (Fin 2) (Fin 2) K) :
    IsSimpleMatrix A = A.charpoly.Separable := by
  rfl

@[simp]
theorem isSimpleMatrix_iff (A : Matrix (Fin 2) (Fin 2) K) :
    IsSimpleMatrix A ↔ A.charpoly.Separable := by
  rfl

/-- A `2 × 2` matrix is *scalar* if it is a scalar multiple of the identity matrix. -/
def IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  A ∈ Set.range (Matrix.scalar (Fin 2))

theorem isScalarMatrix_def (A : Matrix (Fin 2) (Fin 2) R) :
    IsScalarMatrix A = (A ∈ Set.range (Matrix.scalar (Fin 2))) := by
  rfl

@[simp]
theorem isScalarMatrix_iff (A : Matrix (Fin 2) (Fin 2) R) :
    IsScalarMatrix A ↔ ∃ c : R, A = c • (1 : Matrix (Fin 2) (Fin 2) R) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem isScalarMatrix_iff_entries (A : Matrix (Fin 2) (Fin 2) R) :
    IsScalarMatrix A ↔ A 0 0 = A 1 1 ∧ A 0 1 = 0 ∧ A 1 0 = 0 := by
  rw [isScalarMatrix_iff]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h00, h01, h10⟩
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10]

theorem upperJordanBlock_two_00 (lam : R) :
    Matrix.upperJordanBlock 2 lam 0 0 = lam := by simp
theorem upperJordanBlock_two_01 (lam : R) :
    Matrix.upperJordanBlock 2 lam 0 1 = 1 := by simp
theorem upperJordanBlock_two_10 (lam : R) :
    Matrix.upperJordanBlock 2 lam 1 0 = 0 := by simp
theorem upperJordanBlock_two_11 (lam : R) :
    Matrix.upperJordanBlock 2 lam 1 1 = lam := by simp

theorem trace_upperJordanBlock_two (lam : R) :
    (Matrix.upperJordanBlock 2 lam).trace = lam + lam := by
  rw [Matrix.trace_fin_two]
  simp

theorem det_upperJordanBlock_two (lam : R) :
    (Matrix.upperJordanBlock 2 lam).det = lam ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sq]

theorem charpoly_upperJordanBlock_two [Nontrivial R] (lam : R) :
    (Matrix.upperJordanBlock 2 lam).charpoly = (X - C lam) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_upperJordanBlock_two, det_upperJordanBlock_two]
  simp only [map_add, map_pow]
  ring

theorem not_isScalarMatrix_upperJordanBlock_two [Nontrivial R] (lam : R) :
    ¬ IsScalarMatrix (Matrix.upperJordanBlock 2 lam) := by
  rw [isScalarMatrix_iff_entries]
  simp

theorem not_isSimpleMatrix_upperJordanBlock_two (lam : K) :
    ¬ IsSimpleMatrix (Matrix.upperJordanBlock 2 lam) := by
  rw [isSimpleMatrix_iff, charpoly_upperJordanBlock_two]
  intro hsep
  have hunit : IsUnit (X - C lam : K[X]) := by
    rw [Polynomial.Separable, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at hsep
    have hdvd1 : (X - C lam : K[X]) ∣ (X - C lam) ^ 2 := dvd_pow_self _ (by decide)
    have hdvd2 : (X - C lam : K[X]) ∣ ((2 : ℕ) : K[X]) * (X - C lam) ^ (2 - 1) := by
      simp
    exact isUnit_of_dvd_one (by
      rcases hsep with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd1 u) (dvd_mul_of_dvd_right hdvd2 v))
  have hdeg : (X - C lam : K[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C lam
  have hdeg0 : (X - C lam : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

/-- If `d ^ 2 = A.det` and `A.trace + 2 * d = 0`, then `A.charpoly = (X + C d) ^ 2`,
so `A` is not a simple matrix. -/
theorem not_isSimpleMatrix_of_trace_add_two_mul_eq_zero
    {A : Matrix (Fin 2) (Fin 2) K} {d : K}
    (hd : d ^ 2 = A.det) (htr : A.trace + 2 * d = 0) :
    ¬ IsSimpleMatrix A := by
  have htr' : A.trace = -(2 * d) := eq_neg_of_add_eq_zero_left htr
  have hcp : A.charpoly = (X + C d) ^ 2 := by
    rw [Matrix.charpoly_fin_two, htr', ← hd]
    simp only [map_neg, map_mul, map_ofNat, map_pow]
    ring
  rw [isSimpleMatrix_iff, hcp]
  intro hsep
  have hunit : IsUnit (X + C d : K[X]) := by
    rw [Polynomial.Separable, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one] at hsep
    have hdvd1 : (X + C d : K[X]) ∣ (X + C d) ^ 2 := dvd_pow_self _ (by decide)
    have hdvd2 : (X + C d : K[X]) ∣ ((2 : ℕ) : K[X]) * (X + C d) ^ (2 - 1) := by
      simp
    exact isUnit_of_dvd_one (by
      rcases hsep with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hdvd1 u) (dvd_mul_of_dvd_right hdvd2 v))
  have hdeg : (X + C d : K[X]).natDegree = 1 := Polynomial.natDegree_X_add_C d
  have hdeg0 : (X + C d : K[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

/-- If `A` is scalar with `d ^ 2 = A.det` and `A.trace + 2 * d = 0`, then `A = (-d) • 1`
(uniform across all field characteristics, including characteristic 2). -/
theorem eq_neg_smul_one_of_isScalar_of_trace_add_two_mul_eq_zero
    {A : Matrix (Fin 2) (Fin 2) K} {d : K}
    (hscal : IsScalarMatrix A) (hd : d ^ 2 = A.det) (htr : A.trace + 2 * d = 0) :
    A = (-d) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [isScalarMatrix_iff] at hscal
  rcases hscal with ⟨c, rfl⟩
  have hdet : c ^ 2 = d ^ 2 := by
    rw [hd, Matrix.det_fin_two]
    simp [sq]
  have htr' : c + c + 2 * d = 0 := by
    simp only [Matrix.trace_fin_two, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at htr
    exact htr
  have hsq : (c + d) ^ 2 = 0 := by
    calc
      (c + d) ^ 2 = (c ^ 2 - d ^ 2) + d * (c + c + 2 * d) := by ring
      _ = 0 := by rw [hdet, sub_self, htr', mul_zero, add_zero]
  have hcd : c + d = 0 := eq_zero_of_pow_eq_zero hsq
  have hc : c = -d := eq_neg_of_add_eq_zero_left hcd
  rw [hc]

/-- Lemma 1 (`\label{eigenval}`, `main.tex:733-735`): if `β` is an eigenvalue of `B`, then `β ^ 2`
is an eigenvalue of `B ^ 2`. -/
theorem hasEigenvalue_sq_of_hasEigenvalue {n : Type*} [DecidableEq n] [Fintype n]
    {B : Matrix n n K} {β : K} (hβ : Module.End.HasEigenvalue B.toLin' β) :
    Module.End.HasEigenvalue (B ^ 2).toLin' (β ^ 2) := by
  rcases hβ.exists_hasEigenvector with ⟨v, hv⟩
  have hv_apply : B.toLin' v = β • v := hv.apply_eq_smul
  have hsq_apply : (B ^ 2).toLin' v = β ^ 2 • v := by
    rw [sq, Matrix.toLin'_mul, LinearMap.comp_apply, hv_apply, map_smul, hv_apply, smul_smul, sq]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hsq_apply, hv.2⟩

end MatrixPredicates

end Papers.arxiv_2307_13873
