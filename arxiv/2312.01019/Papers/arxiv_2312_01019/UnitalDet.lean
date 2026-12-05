module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam, Tung
   T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019,
   https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suk-Geun Hwang, Woo Jeon, Ki-Bong Nam,
and Tung T. Nguyen, "A Note on Finite Number Rings", arXiv:2312.01019 (v1),
https://arxiv.org/abs/2312.01019v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2312_01019/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2312_01019.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Unital Matrices, Unital Determinants, and Power-Map Criteria

Formalization of Subsections 2.1 and 2.2 of Hwang, Jeon, Nam, and Nguyen,
*A Note on Finite Number Rings* (`arXiv:2312.01019v1`), developing the matrix representation of
radical extensions, the unital determinant criterion for units and fields, quadratic and cubic
specializations, and the `m`-power map criteria for irreducibility of `X ^ m - C r` over `ZMod p`.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2312_01019`:

- **Unital matrix and unital determinant**:
  `RadicalExtension.unitalMatrix`, `RadicalExtension.unitalMatrix_def`,
  `RadicalExtension.unitalMatrix_apply`, `RadicalExtension.unitalMatrix_mulVec`,
  `RadicalExtension.unitalMatrixAlgHom`, `RadicalExtension.unitalMatrixAlgHom_apply`,
  `RadicalExtension.unitalMatrixAlgHom_injective`, `RadicalExtension.unitalDet`,
  `RadicalExtension.unitalDet_def`, `RadicalExtension.unitalDet_one`,
  `RadicalExtension.unitalDet_mul`, `RadicalExtension.unitalDet_zero`.
- **Unit and field criteria**:
  `RadicalExtension.isUnit_iff_isUnit_unitalMatrix`,
  `RadicalExtension.isUnit_iff_isUnit_unitalDet`,
  `FiniteNumberRing.isUnit_iff_isUnit_unitalMatrix`,
  `FiniteNumberRing.isUnit_iff_isUnit_unitalDet`,
  `RadicalExtension.unitalMatrix_one_eq_circulant`,
  `FiniteNumberRing.isField_of_forall_ne_zero_unitalDet_ne_zero`,
  `FiniteNumberRing.isField_iff_forall_ne_zero_unitalDet_ne_zero`.
- **Quadratic and cubic unital determinants**:
  `RadicalExtension.unitalDet_mk2`, `FiniteNumberRing.isUnit_mk2_iff`,
  `FiniteNumberRing.quadratic_isDomain_iff_not_exists_sq_sub_mul_sq_eq_zero`,
  `FiniteNumberRing.quadratic_isDomain_iff_not_isSquare`,
  `FiniteNumberRing.quadratic_not_isField_iff_not_irreducible_and_isSquare`,
  `RadicalExtension.unitalDet_mk3`, `FiniteNumberRing.isUnit_mk3_iff`.
- **The `m`-power map over `ZMod p`**:
  `mem_range_powMap_iff_exists_degree_one_dvd`,
  `mem_range_powMap_iff_exists_X_sub_C_dvd`,
  `not_irreducible_X_pow_sub_C_of_surjective_powMap`,
  `counterexample_surjective_powMap_m_eq_one`,
  `not_irreducible_X_pow_sub_C_iff_mem_range_powMap`,
  `counterexample_m_le_three_m_eq_one`,
  `mem_range_powMap_three_iff_exists_cubic_eq_zero`,
  `surjective_powMap_iff_gcd_eq_one`,
  `exists_irreducible_X_sq_sub_C`,
  `natCard_irreducible_X_sq_sub_C`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.01019v1`):

- Subsection 2.1 (`Units in \Z_n[\sqrt[m]{r}]`, lines 239–346):
  - Lemma 2 (`\label{lem:det}`, lines 244–295): `RadicalExtension.unitalMatrix`,
    `RadicalExtension.unitalMatrixAlgHom`, `RadicalExtension.isUnit_iff_isUnit_unitalMatrix`,
    `RadicalExtension.isUnit_iff_isUnit_unitalDet`,
    `FiniteNumberRing.isUnit_iff_isUnit_unitalMatrix`,
    `FiniteNumberRing.isUnit_iff_isUnit_unitalDet`.
  - Remark 2.1 (lines 300–302): `RadicalExtension.unitalMatrix_one_eq_circulant`.
  - Unital determinant definition (lines 304–306): `RadicalExtension.unitalDet`.
  - Proposition 3 (lines 311–313):
    `FiniteNumberRing.isField_of_forall_ne_zero_unitalDet_ne_zero`,
    `FiniteNumberRing.isField_iff_forall_ne_zero_unitalDet_ne_zero`.
  - Corollary 2 (lines 316–320):
    `RadicalExtension.unitalDet_mk2`, `FiniteNumberRing.isUnit_mk2_iff`.
  - Corollary 3 (`\label{cor:field_det}`, lines 321–325):
    `FiniteNumberRing.quadratic_isDomain_iff_not_exists_sq_sub_mul_sq_eq_zero`,
    `FiniteNumberRing.quadratic_isDomain_iff_not_isSquare`.
  - Remark 2.2 (lines 327–329):
    `FiniteNumberRing.quadratic_not_isField_iff_not_irreducible_and_isSquare`.
  - Equation `\eqref{eq:cubic_unital_det}` and Corollary 4 (`\label{cor:unit_cubic}`,
    lines 333–345): `RadicalExtension.unitalDet_mk3`, `FiniteNumberRing.isUnit_mk3_iff`.
- Subsection 2.2 (`m-power map`, lines 348–403):
  - Proposition 4 (`\label{quad55}`, lines 351–357):
    `mem_range_powMap_iff_exists_degree_one_dvd`,
    `mem_range_powMap_iff_exists_X_sub_C_dvd`.
  - Corollary 5 (lines 358–360):
    `not_irreducible_X_pow_sub_C_of_surjective_powMap`,
    `counterexample_surjective_powMap_m_eq_one`.
  - Corollary 6 (`\label{cor:m_less_than_3}`, lines 362–367):
    `not_irreducible_X_pow_sub_C_iff_mem_range_powMap`,
    `counterexample_m_le_three_m_eq_one`.
  - Proposition 5 (lines 371–381):
    `mem_range_powMap_three_iff_exists_cubic_eq_zero`.
  - Lemma 3 (`\label{lemma:m_power_map_onto}`, lines 383–388):
    `surjective_powMap_iff_gcd_eq_one`.
  - Proposition 6 (`\label{quad555}`, lines 395–400): `exists_irreducible_X_sq_sub_C`.
  - Remark 2.3 (lines 401–403): `natCard_irreducible_X_sq_sub_C`.

## Formalization Notes

In Subsection 2.2 of `main.tex` (`arXiv:2312.01019v1`), under the
paper's standing assumption that `m` is a positive integer, Corollary 5 (lines 358–360) and
Corollary 6 (`\label{cor:m_less_than_3}`, lines 362–367) omit the boundary hypothesis `2 ≤ m`:
when `m = 1`, the `1`-power map `f^{[1]}` is the identity on `ZMod p` (hence surjective with full
range), while `X ^ 1 - C r = X - C r` is a degree-`1` polynomial and therefore irreducible over
`ZMod p`. Both formalized statements include `2 ≤ m`, accompanied by explicit `m = 1` boundary
counterexamples (`p = 3`, `r = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2312_01019

open scoped Matrix

namespace RadicalExtension

section UnitalMatrix

variable {R : Type*} [CommRing R] {m : ℕ} {r : R}

/-- The `m × m` unital matrix representing left multiplication by `a : RadicalExtension R m r`
in the standard radical basis `(1, r^{1/m}, ..., (r^{1/m})^{m-1})`. -/
def unitalMatrix (a : RadicalExtension R m r) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    if h : j.1 ≤ i.1 then a.coeff ⟨i.1 - j.1, by omega⟩
    else a.coeff ⟨m + i.1 - j.1, by omega⟩ * r

/-- Definitional expansion of `RadicalExtension.unitalMatrix`. -/
theorem unitalMatrix_def (a : RadicalExtension R m r) :
    a.unitalMatrix = Matrix.of fun i j : Fin m ↦
      if h : j.1 ≤ i.1 then a.coeff ⟨i.1 - j.1, by omega⟩
      else a.coeff ⟨m + i.1 - j.1, by omega⟩ * r := rfl

@[simp]
theorem unitalMatrix_apply (a : RadicalExtension R m r) (i j : Fin m) :
    a.unitalMatrix i j =
      if h : j.1 ≤ i.1 then a.coeff ⟨i.1 - j.1, by omega⟩
      else a.coeff ⟨m + i.1 - j.1, by omega⟩ * r := rfl

@[simp]
theorem unitalMatrix_mulVec (a b : RadicalExtension R m r) :
    a.unitalMatrix *ᵥ b.coeff = (a * b).coeff := by
  ext k
  rw [Matrix.mulVec, dotProduct, coeff_mul_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [unitalMatrix_apply]
  split_ifs <;> ring

private theorem matrix_eq_of_unitalMatrix_mulVec {M N : Matrix (Fin m) (Fin m) R}
    (h : ∀ v : Fin m → R, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext_of_mulVec_single fun j ↦ h (Pi.single j 1)

/-- The `R`-algebra homomorphism from `RadicalExtension R m r` into `Matrix (Fin m) (Fin m) R`
given by `unitalMatrix`. -/
def unitalMatrixAlgHom : RadicalExtension R m r →ₐ[R] Matrix (Fin m) (Fin m) R where
  toFun := unitalMatrix
  map_one' := by
    refine matrix_eq_of_unitalMatrix_mulVec fun v ↦ ?_
    let c : RadicalExtension R m r := ⟨v⟩
    change (1 : RadicalExtension R m r).unitalMatrix *ᵥ c.coeff =
      (1 : Matrix (Fin m) (Fin m) R) *ᵥ c.coeff
    rw [unitalMatrix_mulVec, one_mul, Matrix.one_mulVec]
  map_mul' a b := by
    refine matrix_eq_of_unitalMatrix_mulVec fun v ↦ ?_
    let c : RadicalExtension R m r := ⟨v⟩
    change (a * b).unitalMatrix *ᵥ c.coeff = (a.unitalMatrix * b.unitalMatrix) *ᵥ c.coeff
    rw [unitalMatrix_mulVec, mul_assoc, ← unitalMatrix_mulVec, ← unitalMatrix_mulVec,
      Matrix.mulVec_mulVec]
  map_zero' := by
    ext i j
    simp only [unitalMatrix_apply, coeff_zero, zero_mul, dite_eq_ite, ite_self, Matrix.zero_apply]
  map_add' a b := by
    ext i j
    simp only [unitalMatrix_apply, coeff_add, Matrix.add_apply]
    split_ifs <;> ring
  commutes' s := by
    refine matrix_eq_of_unitalMatrix_mulVec fun v ↦ ?_
    let c : RadicalExtension R m r := ⟨v⟩
    change (algebraMap R (RadicalExtension R m r) s).unitalMatrix *ᵥ c.coeff =
      (algebraMap R (Matrix (Fin m) (Fin m) R) s) *ᵥ c.coeff
    rw [unitalMatrix_mulVec, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    ext k
    simp

@[simp]
theorem unitalMatrixAlgHom_apply (a : RadicalExtension R m r) :
    unitalMatrixAlgHom a = a.unitalMatrix := rfl

/-- The unital matrix representation `RadicalExtension.unitalMatrixAlgHom` is injective. -/
theorem unitalMatrixAlgHom_injective :
    Function.Injective (unitalMatrixAlgHom (R := R) (m := m) (r := r)) := by
  intro a b h
  ext i
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Fin.elim0 i
  have hcol := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M i ⟨0, hmpos⟩) h
  simpa only [unitalMatrixAlgHom_apply, unitalMatrix_apply, Fin.val_zero, Nat.zero_le,
    ↓reduceDIte, Nat.sub_zero] using hcol

/-- The unital determinant of `a : RadicalExtension R m r`, defined as `a.unitalMatrix.det`. -/
def unitalDet (a : RadicalExtension R m r) : R :=
  a.unitalMatrix.det

/-- Definitional expansion of `RadicalExtension.unitalDet`. -/
theorem unitalDet_def (a : RadicalExtension R m r) :
    a.unitalDet = a.unitalMatrix.det := rfl

@[simp]
theorem unitalDet_one : (1 : RadicalExtension R m r).unitalDet = 1 := by
  rw [unitalDet_def, ← unitalMatrixAlgHom_apply, map_one, Matrix.det_one]

@[simp]
theorem unitalDet_mul (a b : RadicalExtension R m r) :
    (a * b).unitalDet = a.unitalDet * b.unitalDet := by
  rw [unitalDet_def, unitalDet_def, unitalDet_def, ← unitalMatrixAlgHom_apply,
    ← unitalMatrixAlgHom_apply, ← unitalMatrixAlgHom_apply, map_mul, Matrix.det_mul]

@[simp]
theorem unitalDet_zero [NeZero m] : (0 : RadicalExtension R m r).unitalDet = 0 := by
  have hne : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  rw [unitalDet_def, ← unitalMatrixAlgHom_apply, map_zero, Matrix.det_zero]

/-- An element of `RadicalExtension R m r` is a unit if and only if its unital matrix is
invertible. -/
theorem isUnit_iff_isUnit_unitalMatrix {a : RadicalExtension R m r} :
    IsUnit a ↔ IsUnit a.unitalMatrix := by
  constructor
  · intro ha
    exact ha.map (unitalMatrixAlgHom (R := R) (m := m) (r := r)).toRingHom
  · intro hu
    obtain ⟨U, hU⟩ := hu
    let b : RadicalExtension R m r :=
      ⟨((U⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ) : Matrix (Fin m) (Fin m) R) *ᵥ
        (1 : RadicalExtension R m r).coeff⟩
    have hab : a * b = 1 := by
      rw [← coeffEquiv.injective.eq_iff]
      change (a * b).coeff = (1 : RadicalExtension R m r).coeff
      rw [← unitalMatrix_mulVec, ← hU]
      simp only [b, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    exact IsUnit.of_mul_eq_one b hab

/-- An element of `RadicalExtension R m r` is a unit if and only if its unital determinant is a
unit in `R`. -/
theorem isUnit_iff_isUnit_unitalDet {a : RadicalExtension R m r} :
    IsUnit a ↔ IsUnit a.unitalDet :=
  isUnit_iff_isUnit_unitalMatrix.trans (Matrix.isUnit_iff_isUnit_det a.unitalMatrix)

/-- When `r = 1`, the unital matrix of `a : RadicalExtension R m 1` is the circulant matrix of its
coefficient tuple. -/
theorem unitalMatrix_one_eq_circulant (a : RadicalExtension R m (1 : R)) :
    a.unitalMatrix = Matrix.circulant a.coeff := by
  ext i j
  simp only [unitalMatrix_apply, Matrix.circulant_apply, mul_one]
  split_ifs with hji
  · congr 1
    ext
    dsimp only
    have hlt : i.1 - j.1 < m := by omega
    have heq : m - j.1 + i.1 = m + (i.1 - j.1) := by omega
    rw [Fin.val_sub, heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · congr 1
    ext
    dsimp only
    have hlt : m + i.1 - j.1 < m := by omega
    have heq : m - j.1 + i.1 = m + i.1 - j.1 := by omega
    rw [Fin.val_sub, heq, Nat.mod_eq_of_lt hlt]

@[simp]
theorem unitalDet_mk2 (a b : R) :
    (mk2 (r := r) a b).unitalDet = a ^ 2 - r * b ^ 2 := by
  rw [unitalDet_def, Matrix.det_fin_two]
  have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
  simp only [unitalMatrix_apply, Fin.val_zero, Fin.val_one, Nat.zero_le, le_rfl, h10,
    ↓reduceDIte, coeff_mk2]
  change a * a - b * r * b = a ^ 2 - r * b ^ 2
  ring

@[simp]
theorem unitalDet_mk3 (a₀ a₁ a₂ : R) :
    (mk3 (r := r) a₀ a₁ a₂).unitalDet =
      a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂ := by
  rw [unitalDet_def, Matrix.det_fin_three]
  have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
  have h20 : ¬ (2 : ℕ) ≤ 0 := by omega
  have h21 : ¬ (2 : ℕ) ≤ 1 := by omega
  have h12 : (1 : ℕ) ≤ 2 := by omega
  simp only [unitalMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_le, le_rfl,
    h10, h20, h21, h12, ↓reduceDIte, coeff_mk3]
  change a₀ * a₀ * a₀ - a₀ * (a₂ * r) * a₁ - (a₂ * r) * a₁ * a₀ +
      (a₂ * r) * (a₂ * r) * a₂ + (a₁ * r) * a₁ * a₁ - (a₁ * r) * a₀ * a₂ =
    a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂
  ring

end UnitalMatrix

end RadicalExtension

namespace FiniteNumberRing

/-- An element of `FiniteNumberRing n m r` is a unit if and only if its unital matrix is
invertible. -/
theorem isUnit_iff_isUnit_unitalMatrix {n m : ℕ} {r : ZMod n}
    {a : FiniteNumberRing n m r} :
    IsUnit a ↔ IsUnit a.unitalMatrix :=
  RadicalExtension.isUnit_iff_isUnit_unitalMatrix

/-- An element of `FiniteNumberRing n m r` is a unit if and only if its unital determinant is a
unit in `ZMod n`. -/
theorem isUnit_iff_isUnit_unitalDet {n m : ℕ} {r : ZMod n}
    {a : FiniteNumberRing n m r} :
    IsUnit a ↔ IsUnit a.unitalDet :=
  RadicalExtension.isUnit_iff_isUnit_unitalDet

/-- For a prime `p`, if every nonzero element of `FiniteNumberRing p m r` has nonzero unital
determinant, then `FiniteNumberRing p m r` is a field. -/
theorem isField_of_forall_ne_zero_unitalDet_ne_zero {p m : ℕ} (hp : p.Prime) [NeZero m]
    {r : ZMod p} (h : ∀ a : FiniteNumberRing p m r, a ≠ 0 → a.unitalDet ≠ 0) :
    IsField (FiniteNumberRing p m r) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  refine
    { exists_pair_ne := Nontrivial.exists_pair_ne
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ ?_ }
  have hdet : IsUnit a.unitalDet := isUnit_iff_ne_zero.mpr (h a ha)
  exact (isUnit_iff_isUnit_unitalDet.mpr hdet).exists_right_inv

/-- For a prime `p`, `FiniteNumberRing p m r` is a field if and only if every nonzero element has
nonzero unital determinant. -/
theorem isField_iff_forall_ne_zero_unitalDet_ne_zero {p m : ℕ} (hp : p.Prime) [NeZero m]
    {r : ZMod p} :
    IsField (FiniteNumberRing p m r) ↔ ∀ a : FiniteNumberRing p m r, a ≠ 0 → a.unitalDet ≠ 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hf a ha ↦ ?_, isField_of_forall_ne_zero_unitalDet_ne_zero hp⟩
  obtain ⟨b, hab⟩ := hf.mul_inv_cancel ha
  have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
  exact (isUnit_iff_isUnit_unitalDet.mp hu).ne_zero

/-- An element `a + b * r^{1/2}` of `FiniteNumberRing n 2 r` is a unit if and only if
`a ^ 2 - r * b ^ 2` is a unit in `ZMod n`. -/
theorem isUnit_mk2_iff {n : ℕ} {r : ZMod n} (a b : ZMod n) :
    IsUnit (RadicalExtension.mk2 (r := r) a b) ↔ IsUnit (a ^ 2 - r * b ^ 2) := by
  rw [isUnit_iff_isUnit_unitalDet, RadicalExtension.unitalDet_mk2]

/-- For a prime `p`, `FiniteNumberRing p 2 r` is an integral domain if and only if there is no
nonzero pair `(a, b) : ZMod p × ZMod p` with `a ^ 2 - r * b ^ 2 = 0`. -/
theorem quadratic_isDomain_iff_not_exists_sq_sub_mul_sq_eq_zero {p : ℕ} (hp : p.Prime)
    {r : ZMod p} :
    IsDomain (FiniteNumberRing p 2 r) ↔
      ¬ ∃ a b : ZMod p, (a, b) ≠ (0, 0) ∧ a ^ 2 - r * b ^ 2 = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hdom : IsDomain (FiniteNumberRing p 2 r) ↔ IsField (FiniteNumberRing p 2 r) :=
    ⟨fun h ↦ @Finite.isField_of_domain (FiniteNumberRing p 2 r) _ h _, fun h ↦ h.isDomain⟩
  rw [hdom, isField_iff_forall_ne_zero_unitalDet_ne_zero hp]
  constructor
  · rintro h ⟨a, b, hab, hdet⟩
    have hne : RadicalExtension.mk2 (r := r) a b ≠ 0 := by
      intro hz
      apply hab
      have h0 := (RadicalExtension.mk2_eq_zero_iff (r := r) a b).mp hz
      exact Prod.ext h0.1 h0.2
    have hdet' : (RadicalExtension.mk2 (r := r) a b).unitalDet ≠ 0 := h _ hne
    rw [RadicalExtension.unitalDet_mk2] at hdet'
    exact hdet' hdet
  · intro h x hx
    obtain ⟨a, b, rfl⟩ := RadicalExtension.mk2_surjective x
    have hab : (a, b) ≠ (0, 0) := by
      intro hpair
      apply hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact RadicalExtension.mk2_zero_zero
    rw [RadicalExtension.unitalDet_mk2]
    intro hdet
    exact h ⟨a, b, hab, hdet⟩

/-- For a prime `p`, `FiniteNumberRing p 2 r` is an integral domain if and only if `r` is not a
square in `ZMod p`. -/
theorem quadratic_isDomain_iff_not_isSquare {p : ℕ} (hp : p.Prime) {r : ZMod p} :
    IsDomain (FiniteNumberRing p 2 r) ↔ ¬ IsSquare r := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [quadratic_isDomain_iff_not_exists_sq_sub_mul_sq_eq_zero hp]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, heq⟩
    by_cases hb : b = 0
    · have ha : a = 0 := by
        have ha2 : a ^ 2 = 0 := by simpa [hb] using heq
        exact sq_eq_zero_iff.mp ha2
      exact absurd (Prod.ext ha hb) hab
    · refine ⟨a * b⁻¹, ?_⟩
      have heq' : a ^ 2 = r * b ^ 2 := sub_eq_zero.mp heq
      calc r = r * (b * b⁻¹) ^ 2 := by simp [hb]
        _ = (r * b ^ 2) * (b⁻¹) ^ 2 := by ring
        _ = a ^ 2 * (b⁻¹) ^ 2 := by rw [heq']
        _ = (a * b⁻¹) * (a * b⁻¹) := by ring
  · rintro ⟨c, rfl⟩
    refine ⟨c, 1, ?_, by ring⟩
    intro h
    have h1 : (1 : ZMod p) = 0 := (Prod.mk.inj h).2
    exact one_ne_zero h1

/-- For a prime `p`, `FiniteNumberRing p 2 r` fails to be a field if and only if `X ^ 2 - C r` is
reducible in `(ZMod p)[X]`, which holds if and only if `r` is a square in `ZMod p`. -/
theorem quadratic_not_isField_iff_not_irreducible_and_isSquare {p : ℕ} (hp : p.Prime)
    {r : ZMod p} :
    (¬ IsField (FiniteNumberRing p 2 r) ↔
        ¬ Irreducible (Polynomial.X ^ 2 - Polynomial.C r)) ∧
      (¬ Irreducible (Polynomial.X ^ 2 - Polynomial.C r) ↔ IsSquare r) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hfield :
      IsField (FiniteNumberRing p 2 r) ↔ Irreducible (Polynomial.X ^ 2 - Polynomial.C r) := by
    let e := (RadicalExtension.algEquivAdjoinRoot (R := ZMod p) (m := 2) (r := r)).toMulEquiv
    exact e.isField_congr.trans AdjoinRoot.isField_iff_irreducible
  have hdom : IsDomain (FiniteNumberRing p 2 r) ↔ IsField (FiniteNumberRing p 2 r) :=
    ⟨fun h ↦ @Finite.isField_of_domain (FiniteNumberRing p 2 r) _ h _, fun h ↦ h.isDomain⟩
  refine ⟨not_congr hfield, ?_⟩
  have hsq : ¬ IsField (FiniteNumberRing p 2 r) ↔ IsSquare r := by
    rw [← hdom, quadratic_isDomain_iff_not_isSquare hp, not_not]
  exact (not_congr hfield).symm.trans hsq

/-- An element `a₀ + a₁ * r^{1/3} + a₂ * (r^{1/3})^2` of `FiniteNumberRing n 3 r` is a unit if
and only if `a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂` is a unit in
`ZMod n`. -/
theorem isUnit_mk3_iff {n : ℕ} {r : ZMod n} (a₀ a₁ a₂ : ZMod n) :
    IsUnit (RadicalExtension.mk3 (r := r) a₀ a₁ a₂) ↔
      IsUnit (a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂) := by
  rw [isUnit_iff_isUnit_unitalDet, RadicalExtension.unitalDet_mk3]

end FiniteNumberRing

section PowerMapZMod

open Polynomial

/-- Over `ZMod p` for prime `p`, `r` lies in the range of `powMap (ZMod p) m` if and only if
`X ^ m - C r` has a root in `ZMod p` (equivalently `X - C a ∣ X ^ m - C r`). -/
theorem mem_range_powMap_iff_exists_X_sub_C_dvd {p m : ℕ} (hp : p.Prime) [NeZero m]
    {r : ZMod p} :
    r ∈ Set.range (powMap (ZMod p) m) ↔
      ∃ a : ZMod p, Polynomial.X - Polynomial.C a ∣ Polynomial.X ^ m - Polynomial.C r := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hne : (Polynomial.X ^ m - Polynomial.C r : Polynomial (ZMod p)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (NeZero.pos m) r
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Polynomial.dvd_iff_isRoot.mpr ?_⟩
    rw [← Polynomial.mem_roots hne]
    simp only [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [← powMap_apply (ZMod p) m a, ha, sub_self]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hroot : a ∈ (Polynomial.X ^ m - Polynomial.C r).roots :=
      (Polynomial.mem_roots hne).mpr (Polynomial.dvd_iff_isRoot.mp ha)
    simp only [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
    simpa [powMap_apply] using hroot

/-- Over `ZMod p` for prime `p`, `r` lies in the range of `powMap (ZMod p) m` if and only if
`X ^ m - C r` has a degree-`1` divisor in `Polynomial (ZMod p)`. -/
theorem mem_range_powMap_iff_exists_degree_one_dvd {p m : ℕ} (hp : p.Prime) [NeZero m]
    {r : ZMod p} :
    r ∈ Set.range (powMap (ZMod p) m) ↔
      ∃ g : Polynomial (ZMod p), g.degree = 1 ∧ g ∣ Polynomial.X ^ m - Polynomial.C r := by
  have hfact : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hr
    obtain ⟨a, ha⟩ := (mem_range_powMap_iff_exists_X_sub_C_dvd hp).mp hr
    exact ⟨Polynomial.X - Polynomial.C a, Polynomial.degree_X_sub_C a, ha⟩
  · rintro ⟨g, hdeg, hdvd⟩
    have hg_eq : g = Polynomial.C g.leadingCoeff * Polynomial.X + Polynomial.C (g.coeff 0) :=
      Polynomial.eq_X_add_C_of_degree_eq_one hdeg
    have hg1 : g.leadingCoeff ≠ 0 := by
      intro h0
      rw [Polynomial.leadingCoeff_eq_zero] at h0
      rw [h0, Polynomial.degree_zero] at hdeg
      exact absurd hdeg (by decide)
    let a : ZMod p := -(g.coeff 0 / g.leadingCoeff)
    have hroot_g : g.IsRoot a := by
      rw [Polynomial.IsRoot.def, hg_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, a]
      rw [mul_neg, mul_div_cancel₀ _ hg1, neg_add_cancel]
    have hlin : Polynomial.X - Polynomial.C a ∣ g := Polynomial.dvd_iff_isRoot.mpr hroot_g
    exact (mem_range_powMap_iff_exists_X_sub_C_dvd hp).mpr ⟨a, hlin.trans hdvd⟩

private theorem not_irreducible_X_pow_sub_C_of_mem_range_powMap {p m : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) {r : ZMod p} (hr : r ∈ Set.range (powMap (ZMod p) m)) :
    ¬ Irreducible (Polynomial.X ^ m - Polynomial.C r) := by
  have hm_ne : NeZero m := ⟨by omega⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, hdvd⟩ := (mem_range_powMap_iff_exists_X_sub_C_dvd hp).mp hr
  intro hirr
  rcases hirr.dvd_iff.mp hdvd with hu | hassoc
  · exact Polynomial.not_isUnit_X_sub_C a hu
  · obtain ⟨u, hu⟩ := hassoc
    have hu_deg : (u : Polynomial (ZMod p)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu_ne : (u : Polynomial (ZMod p)) ≠ 0 := u.ne_zero
    have hdeg := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (Polynomial.X_pow_sub_C_ne_zero (by omega) r) hu_ne,
      Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_sub_C, hu_deg] at hdeg
    omega

/-- If `2 ≤ m` and `powMap (ZMod p) m` is surjective, then `X ^ m - C r` is reducible over
`ZMod p`. -/
theorem not_irreducible_X_pow_sub_C_of_surjective_powMap {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (r : ZMod p) (hsurj : Function.Surjective (powMap (ZMod p) m)) :
    ¬ Irreducible (Polynomial.X ^ m - Polynomial.C r) :=
  not_irreducible_X_pow_sub_C_of_mem_range_powMap hp hm (hsurj r)

/-- Boundary counterexample showing that surjectivity of `powMap (ZMod p) m` does not force
reducibility of `X ^ m - C r` when `m = 1`: for `p = 3`, `m = 1`, `r = 1`, `powMap (ZMod 3) 1` is
surjective yet `X ^ 1 - C 1` is irreducible over `ZMod 3`. -/
theorem counterexample_surjective_powMap_m_eq_one :
    Nat.Prime 3 ∧ 0 < (1 : ℕ) ∧ Function.Surjective (powMap (ZMod 3) 1) ∧
      Irreducible (Polynomial.X ^ (1 : ℕ) - Polynomial.C (1 : ZMod 3)) := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Nat.prime_three, Nat.one_pos, fun y ↦ ⟨y, by simp⟩, ?_⟩
  rw [pow_one]
  exact Polynomial.irreducible_X_sub_C (1 : ZMod 3)

/-- For `2 ≤ m ≤ 3` and prime `p`, `X ^ m - C r` is reducible over `ZMod p` if and only if
`r ∈ Set.range (powMap (ZMod p) m)`. -/
theorem not_irreducible_X_pow_sub_C_iff_mem_range_powMap {p m : ℕ} (hp : p.Prime)
    (hm2 : 2 ≤ m) (hm3 : m ≤ 3) {r : ZMod p} :
    ¬ Irreducible (Polynomial.X ^ m - Polynomial.C r) ↔
      r ∈ Set.range (powMap (ZMod p) m) := by
  have hm_ne : NeZero m := ⟨by omega⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hnot ↦ ?_, not_irreducible_X_pow_sub_C_of_mem_range_powMap hp hm2⟩
  have hdeg : (Polynomial.X ^ m - Polynomial.C r).natDegree ∈ Finset.Icc 1 3 := by
    rw [Polynomial.natDegree_X_pow_sub_C, Finset.mem_Icc]
    omega
  by_contra hmem
  apply hnot
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg fun a ha ↦ hmem ?_
  exact (mem_range_powMap_iff_exists_X_sub_C_dvd hp).mpr ⟨a, Polynomial.dvd_iff_isRoot.mpr ha⟩

/-- Boundary counterexample showing that the `2 ≤ m` hypothesis cannot be relaxed to `0 < m` in
the reducibility equivalence for `m ≤ 3`: for `p = 3`, `m = 1`, `r = 1`, `1` lies in the range
of `powMap (ZMod 3) 1`, yet `X ^ 1 - C 1` is irreducible over `ZMod 3`. -/
theorem counterexample_m_le_three_m_eq_one :
    Nat.Prime 3 ∧ 0 < (1 : ℕ) ∧ (1 : ℕ) ≤ 3 ∧
      (1 : ZMod 3) ∈ Set.range (powMap (ZMod 3) 1) ∧
      Irreducible (Polynomial.X ^ (1 : ℕ) - Polynomial.C (1 : ZMod 3)) := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Nat.prime_three, Nat.one_pos, by omega, ⟨1, by simp⟩, ?_⟩
  rw [pow_one]
  exact Polynomial.irreducible_X_sub_C (1 : ZMod 3)

/-- For prime `p` and `r : ZMod p`, `r` belongs to the range of the cubic power map
`powMap (ZMod p) 3` if and only if there exists a nonzero triple `(a₀, a₁, a₂)` over `ZMod p`
such that `a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂ = 0`. -/
theorem mem_range_powMap_three_iff_exists_cubic_eq_zero {p : ℕ} (hp : p.Prime) {r : ZMod p} :
    r ∈ Set.range (powMap (ZMod p) 3) ↔
      ∃ a₀ a₁ a₂ : ZMod p, (a₀, a₁, a₂) ≠ (0, 0, 0) ∧
        a₀ ^ 3 + r * a₁ ^ 3 + r ^ 2 * a₂ ^ 3 - 3 * r * a₀ * a₁ * a₂ = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨b, hb⟩
    have hb3 : b ^ 3 = r := by simpa [powMap_apply] using hb
    refine ⟨-b, 1, 0, ?_, ?_⟩
    · intro h
      have h1 : (1 : ZMod p) = 0 := (Prod.mk.inj (Prod.mk.inj h).2).1
      exact one_ne_zero h1
    · rw [← hb3]
      ring
  · rintro ⟨a₀, a₁, a₂, hne, heq⟩
    have hnot_unit : ¬ IsUnit (RadicalExtension.mk3 (r := r) a₀ a₁ a₂) := by
      rw [FiniteNumberRing.isUnit_mk3_iff, heq]
      exact not_isUnit_zero
    have hx_ne : RadicalExtension.mk3 (r := r) a₀ a₁ a₂ ≠ 0 := by
      intro hz
      apply hne
      obtain ⟨h0, h1, h2⟩ := (RadicalExtension.mk3_eq_zero_iff (r := r) a₀ a₁ a₂).mp hz
      simp [h0, h1, h2]
    have hnot_field : ¬ IsField (FiniteNumberRing p 3 r) := by
      intro hf
      obtain ⟨y, hy⟩ := hf.mul_inv_cancel hx_ne
      exact hnot_unit (IsUnit.of_mul_eq_one y hy)
    have hnot_adjoin : ¬ IsField (AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C r)) := by
      let e := (RadicalExtension.algEquivAdjoinRoot (R := ZMod p) (m := 3) (r := r)).toMulEquiv
      rwa [← e.isField_congr]
    rw [AdjoinRoot.isField_iff_irreducible] at hnot_adjoin
    exact (not_irreducible_X_pow_sub_C_iff_mem_range_powMap hp (by omega) (by omega)).mp
      hnot_adjoin

/-- For prime `p` and nonzero `m`, `powMap (ZMod p) m` is surjective on `ZMod p` if and only if
`Nat.gcd (p - 1) m = 1`. -/
theorem surjective_powMap_iff_gcd_eq_one {p m : ℕ} (hp : p.Prime) [NeZero m] :
    Function.Surjective (powMap (ZMod p) m) ↔ Nat.gcd (p - 1) m = 1 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hsurj_units :
      Function.Surjective (powMap (ZMod p) m) ↔
        Function.Surjective (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ) := by
    constructor
    · intro h y
      obtain ⟨a, ha⟩ := h (y : ZMod p)
      have ha0 : a ≠ 0 := by
        rintro rfl
        have hpow0 : powMap (ZMod p) m (0 : ZMod p) = 0 := by
          simp [powMap_apply, zero_pow (NeZero.ne m)]
        rw [hpow0] at ha
        exact Units.ne_zero y ha.symm
      refine ⟨Units.mk0 a ha0, ?_⟩
      ext
      simpa [powMap_apply] using ha
    · intro h y
      by_cases hy : y = 0
      · subst hy
        exact ⟨0, by simp [powMap_apply, zero_pow (NeZero.ne m)]⟩
      · obtain ⟨u, hu⟩ := h (Units.mk0 y hy)
        refine ⟨(u : ZMod p), ?_⟩
        have hval := congrArg Units.val hu
        simpa [powMap_apply] using hval
  rw [hsurj_units]
  constructor
  · intro h
    have hinj : Function.Injective (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ) :=
      Finite.injective_iff_surjective.mpr h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let d : ℕ := Nat.gcd (p - 1) m
    have hd_dvd_p : d ∣ p - 1 := Nat.gcd_dvd_left (p - 1) m
    have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right (p - 1) m
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_p hp1_pos
    have hpow_eq : (g ^ ((p - 1) / d)) ^ m = (1 : (ZMod p)ˣ) ^ m := by
      rw [one_pow, ← pow_mul]
      calc g ^ ((p - 1) / d * m)
          = g ^ ((p - 1) * (m / d)) := by
              rw [Nat.div_mul_right_comm hd_dvd_p, Nat.mul_div_assoc _ hd_dvd_m]
        _ = (g ^ (p - 1)) ^ (m / d) := pow_mul g (p - 1) (m / d)
        _ = 1 ^ (m / d) := by rw [ZMod.units_pow_card_sub_one_eq_one p g]
        _ = 1 := one_pow _
    have hg_pow_one : g ^ ((p - 1) / d) = 1 := hinj hpow_eq
    have hord_dvd : orderOf g ∣ (p - 1) / d := orderOf_dvd_of_pow_eq_one hg_pow_one
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard] at hord_dvd
    have hdiv_pos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd hp1_pos hd_dvd_p) hd_pos
    have hle : p - 1 ≤ (p - 1) / d := Nat.le_of_dvd hdiv_pos hord_dvd
    have hmul : (p - 1) * d ≤ p - 1 := by
      calc (p - 1) * d ≤ ((p - 1) / d) * d := Nat.mul_le_mul_right d hle
        _ = p - 1 := Nat.div_mul_cancel hd_dvd_p
    nlinarith
  · intro hgcd u
    have hcop : Nat.Coprime m (orderOf u) :=
      (Nat.Coprime.symm hgcd).coprime_dvd_right (ZMod.orderOf_units_dvd_card_sub_one u)
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
    refine ⟨u ^ k, ?_⟩
    simpa [← pow_mul, mul_comm] using hk

/-- For any odd prime `p` (`2 < p`), there exists `a : ZMod p` such that `X ^ 2 - C a` is
irreducible over `ZMod p`. -/
theorem exists_irreducible_X_sq_sub_C {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ a : ZMod p, Irreducible (Polynomial.X ^ 2 - Polynomial.C a) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
  have hdvd : 2 ∣ p - 1 := by omega
  have hgcd : Nat.gcd (p - 1) 2 ≠ 1 := by
    rw [Nat.gcd_eq_right hdvd]
    omega
  have hnot_surj : ¬ Function.Surjective (powMap (ZMod p) 2) :=
    mt (surjective_powMap_iff_gcd_eq_one hp (m := 2)).mp hgcd
  rw [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨a, ha⟩ := hnot_surj
  have ha' : a ∉ Set.range (powMap (ZMod p) 2) := by simpa [Set.mem_range] using ha
  exact ⟨a, by rwa [← not_not (a := Irreducible _),
    not_irreducible_X_pow_sub_C_iff_mem_range_powMap hp (by omega) (by omega)]⟩

/-- For any odd prime `p` (`2 < p`), the number of elements `a : ZMod p` for which `X ^ 2 - C a`
is irreducible equals `(p - 1) / 2` (and twice this count equals `p - 1`). -/
theorem natCard_irreducible_X_sq_sub_C {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Nat.card {a : ZMod p // Irreducible (Polynomial.X ^ 2 - Polynomial.C a)} = (p - 1) / 2 ∧
      2 * Nat.card {a : ZMod p // Irreducible (Polynomial.X ^ 2 - Polynomial.C a)} = p - 1 := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
  have hdvd : 2 ∣ p - 1 := by omega
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hcard_range : Nat.card sqHom.range = (p - 1) / 2 := by
    rw [IsCyclic.card_powMonoidHom_range (G := (ZMod p)ˣ) 2, hcard_units,
      Nat.gcd_eq_right hdvd]
  let e : {a : ZMod p // Irreducible (Polynomial.X ^ 2 - Polynomial.C a)} ≃
      {u : (ZMod p)ˣ // u ∉ sqHom.range} :=
    { toFun := fun ⟨a, ha⟩ ↦
        have ha_nmem : a ∉ Set.range (powMap (ZMod p) 2) :=
          mt (not_irreducible_X_pow_sub_C_iff_mem_range_powMap (m := 2) hp (by omega) (by omega)
            (r := a)).mpr (not_not.mpr ha)
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact ha_nmem ⟨0, by simp⟩
        ⟨Units.mk0 a ha0, by
          rintro ⟨u, hu⟩
          apply ha_nmem
          refine ⟨(u : ZMod p), ?_⟩
          have hval := congrArg Units.val hu
          simpa [sqHom, powMap_apply] using hval⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : ZMod p), by
          by_contra hnot
          have hmem := (not_irreducible_X_pow_sub_C_iff_mem_range_powMap hp (by omega)
            (by omega)).mp hnot
          obtain ⟨b, hb⟩ := hmem
          have hb0 : b ≠ 0 := by
            rintro rfl
            have h0 : (0 : ZMod p) = (u : ZMod p) := by simpa [powMap_apply] using hb
            exact Units.ne_zero u h0.symm
          apply hu
          refine ⟨Units.mk0 b hb0, ?_⟩
          ext
          simpa [sqHom, powMap_apply] using hb⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl }
  have hcard_irr :
      Nat.card {a : ZMod p // Irreducible (Polynomial.X ^ 2 - Polynomial.C a)} =
        Nat.card {u : (ZMod p)ˣ // u ∉ sqHom.range} :=
    Nat.card_congr e
  have hsum :
      (p - 1) / 2 + Nat.card {a : ZMod p // Irreducible (Polynomial.X ^ 2 - Polynomial.C a)} =
        p - 1 := by
    have hcard_sub : Nat.card {u : (ZMod p)ˣ // u ∈ sqHom.range} = (p - 1) / 2 := hcard_range
    rw [← hcard_sub, hcard_irr, ← hcard_units, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun u : (ZMod p)ˣ ↦ u ∈ sqHom.range)
  have h2 : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' hdvd
  omega

end PowerMapZMod

end Papers.arxiv_2312_01019
