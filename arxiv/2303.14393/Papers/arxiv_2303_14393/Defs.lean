module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.IrreducibleRing

/-!
# Core Definitions for Eigenvalue-Less Matrices in `SL(3, ZMod 7)`

This module sets up the canonical definitions and basic API for studying eigenvalue-less matrices
in `SL(3, ZMod 7)` and `PSL(3, ZMod 7)`, following arXiv:2303.14393v1.

## Main declarations

- `Papers.«arxiv-2303.14393».mat3`: explicit `3 × 3` matrix constructor over `ZMod 7`.
- `Papers.«arxiv-2303.14393».secondCharCoeff`: the linear-term coefficient of the characteristic
  polynomial of a `3 × 3` matrix over `ZMod 7`.
- `Papers.«arxiv-2303.14393».charPolyPair`: the monic cubic `X^3 - i X^2 + j X - 1` over `ZMod 7`.
- `Papers.«arxiv-2303.14393».HasNoEigenvalue`: predicate that a matrix in `SL(3, ZMod 7)` has no
  eigenvalues (equivalently, no eigenvectors) in `ZMod 7`.
- `Papers.«arxiv-2303.14393».classSet`: the set `[i, j]` of matrices in `SL(3, ZMod 7)` with
  characteristic polynomial `charPolyPair i j`.
- `Papers.«arxiv-2303.14393».traceNoEigenSet` and `Papers.«arxiv-2303.14393».noEigenSet`: the
  sets `[i, -]` and of all eigenvalue-less matrices in `SL(3, ZMod 7)`.
- `Papers.«arxiv-2303.14393».scalarTwo` and `Papers.«arxiv-2303.14393».scalarFour`: the nontrivial
  central elements `2I` and `4I` of `SL(3, ZMod 7)`.
- `Papers.«arxiv-2303.14393».validPairs`, `order19Pairs`, and `order57Pairs`: the 18 irreducible
  coefficient pairs `(i, j)` over `ZMod 7`, partitioned into the 6 order-19 and 12 order-57 pairs.
- `Papers.«arxiv-2303.14393».extMatrix`: embedding of `SL(3, ZMod 7)` into `3 × 3` matrices over
  `GaloisField 7 3`.
- `Papers.«arxiv-2303.14393».matM1`, `matM2`, `matM3`, `mat10`, `mat13`, `mat15`, `mat62`:
  explicit representative matrices from Sections 1 and 2.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1), Introduction (lines 131–150),
  Section 1 (lines 203–332), and Section 7.2 (lines 998–1026).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix Polynomial
open scoped MatrixGroups

/-- Primality of `7`, scoped to this paper's namespace. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Primality of `19`, scoped to this paper's namespace. -/
scoped instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-! ### Explicit `3 × 3` matrix constructor and characteristic polynomial -/

/-- Construct a `3 × 3` matrix over `ZMod 7` from its nine entries in row-major order. -/
def mat3 (a b c d e f g h i : ZMod 7) : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  Matrix.of fun r s ↦
    match r, s with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c
    | 1, 0 => d | 1, 1 => e | 1, 2 => f
    | 2, 0 => g | 2, 1 => h | 2, 2 => i

lemma mat3_def (a b c d e f g h i : ZMod 7) :
    mat3 a b c d e f g h i = Matrix.of fun r s ↦
      match r, s with
      | 0, 0 => a | 0, 1 => b | 0, 2 => c
      | 1, 0 => d | 1, 1 => e | 1, 2 => f
      | 2, 0 => g | 2, 1 => h | 2, 2 => i := by rfl

@[simp] lemma mat3_00 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 0 0 = a := by rfl
@[simp] lemma mat3_01 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 0 1 = b := by rfl
@[simp] lemma mat3_02 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 0 2 = c := by rfl
@[simp] lemma mat3_10 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 1 0 = d := by rfl
@[simp] lemma mat3_11 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 1 1 = e := by rfl
@[simp] lemma mat3_12 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 1 2 = f := by rfl
@[simp] lemma mat3_20 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 2 0 = g := by rfl
@[simp] lemma mat3_21 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 2 1 = h := by rfl
@[simp] lemma mat3_22 (a b c d e f g h i : ZMod 7) : mat3 a b c d e f g h i 2 2 = i := by rfl

/-- The determinant formula for `mat3`. -/
lemma det_mat3 (a b c d e f g h i : ZMod 7) :
    (mat3 a b c d e f g h i).det =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g := by
  rw [Matrix.det_fin_three]
  simp only [mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22]

/-- The trace formula for `mat3`. -/
@[simp]
lemma trace_mat3 (a b c d e f g h i : ZMod 7) :
    Matrix.trace (mat3 a b c d e f g h i) = a + e + i := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- The sum of the three `2 × 2` principal minors `ae + ei + ai - cg - bd - fh`, i.e., the
coefficient of `X` in the characteristic polynomial of a `3 × 3` matrix. -/
def secondCharCoeff (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) : ZMod 7 :=
  M 0 0 * M 1 1 + M 1 1 * M 2 2 + M 0 0 * M 2 2 -
    M 0 2 * M 2 0 - M 0 1 * M 1 0 - M 1 2 * M 2 1

lemma secondCharCoeff_def (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) :
    secondCharCoeff M =
      M 0 0 * M 1 1 + M 1 1 * M 2 2 + M 0 0 * M 2 2 -
        M 0 2 * M 2 0 - M 0 1 * M 1 0 - M 1 2 * M 2 1 := by rfl

@[simp]
lemma secondCharCoeff_mat3 (a b c d e f g h i : ZMod 7) :
    secondCharCoeff (mat3 a b c d e f g h i) =
      a * e + e * i + a * i - c * g - b * d - f * h := by rfl

@[simp]
lemma secondCharCoeff_one : secondCharCoeff (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = 3 := by
  rw [secondCharCoeff_def]
  decide

/-- Scaling a `3 × 3` matrix by `t` multiplies `secondCharCoeff` by `t^2`. -/
lemma secondCharCoeff_smul (t : ZMod 7) (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) :
    secondCharCoeff (t • M) = t ^ 2 * secondCharCoeff M := by
  simp only [secondCharCoeff_def, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The monic cubic characteristic polynomial `X^3 - i X^2 + j X - 1` associated to `(i, j)`. -/
noncomputable def charPolyPair (i j : ZMod 7) : Polynomial (ZMod 7) :=
  X ^ 3 - C i * X ^ 2 + C j * X - 1

lemma charPolyPair_def (i j : ZMod 7) :
    charPolyPair i j = X ^ 3 - C i * X ^ 2 + C j * X - 1 := by rfl

@[simp]
lemma eval_charPolyPair (i j x : ZMod 7) :
    (charPolyPair i j).eval x = x ^ 3 - i * x ^ 2 + j * x - 1 := by
  simp [charPolyPair_def]

@[simp]
lemma coeff_charPolyPair_zero (i j : ZMod 7) : (charPolyPair i j).coeff 0 = -1 := by
  simp [charPolyPair_def]

@[simp]
lemma coeff_charPolyPair_one (i j : ZMod 7) : (charPolyPair i j).coeff 1 = j := by
  simp [charPolyPair_def, coeff_X_pow, coeff_one]

@[simp]
lemma coeff_charPolyPair_two (i j : ZMod 7) : (charPolyPair i j).coeff 2 = -i := by
  simp [charPolyPair_def, coeff_X_pow, coeff_one]

@[simp]
lemma coeff_charPolyPair_three (i j : ZMod 7) : (charPolyPair i j).coeff 3 = 1 := by
  simp [charPolyPair_def, coeff_X_pow, coeff_one]

/-- Every `charPolyPair i j` has degree `3`. -/
@[simp]
lemma natDegree_charPolyPair (i j : ZMod 7) : (charPolyPair i j).natDegree = 3 := by
  rw [charPolyPair_def]
  have hx3 : (X ^ 3 : (ZMod 7)[X]).natDegree = 3 := natDegree_X_pow 3
  have h1 : (C j * X - 1 : (ZMod 7)[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by simp))
    exact le_trans natDegree_mul_le (by simp)
  have h2 : (C i * X ^ 2 : (ZMod 7)[X]).natDegree ≤ 2 :=
    le_trans natDegree_mul_le (by simp)
  have h3 : (X ^ 3 - C i * X ^ 2 : (ZMod 7)[X]).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hx3
    · omega
  rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact h3
  · omega

/-- Every `charPolyPair i j` is monic. -/
lemma monic_charPolyPair (i j : ZMod 7) : (charPolyPair i j).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_charPolyPair, coeff_charPolyPair_three]

/-- Every `charPolyPair i j` is nonzero. -/
lemma charPolyPair_ne_zero (i j : ZMod 7) : charPolyPair i j ≠ 0 :=
  (monic_charPolyPair i j).ne_zero

/-- The map `(i, j) ↦ charPolyPair i j` is injective. -/
lemma charPolyPair_inj {i₁ j₁ i₂ j₂ : ZMod 7} :
    charPolyPair i₁ j₁ = charPolyPair i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have h2 := congrArg (fun p ↦ p.coeff 2) h
    have h1 := congrArg (fun p ↦ p.coeff 1) h
    simp only [coeff_charPolyPair_two, coeff_charPolyPair_one, neg_inj] at h2 h1
    exact ⟨h2, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Explicit expansion of the characteristic polynomial of any matrix in `SL(3, ZMod 7)`:
`M.charpoly = X^3 - tr(M) X^2 + secondCharCoeff(M) X - 1`. -/
theorem charpoly_eq_charPolyPair (M : SL(3, ZMod 7)) :
    M.1.charpoly = charPolyPair (Matrix.trace M.1) (secondCharCoeff M.1) := by
  have hdet : M.1.det = 1 := M.2
  rw [Matrix.det_fin_three] at hdet
  rw [Matrix.charpoly, Matrix.det_fin_three]
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
  rw [Matrix.charmatrix_apply_ne M.1 0 1 (by decide),
    Matrix.charmatrix_apply_ne M.1 0 2 (by decide),
    Matrix.charmatrix_apply_ne M.1 1 0 (by decide),
    Matrix.charmatrix_apply_ne M.1 1 2 (by decide),
    Matrix.charmatrix_apply_ne M.1 2 0 (by decide),
    Matrix.charmatrix_apply_ne M.1 2 1 (by decide)]
  rw [charPolyPair_def, Matrix.trace, Fin.sum_univ_three, secondCharCoeff_def]
  have hC : C (M.1 0 0 * M.1 1 1 * M.1 2 2 - M.1 0 0 * M.1 1 2 * M.1 2 1 -
      M.1 0 1 * M.1 1 0 * M.1 2 2 + M.1 0 1 * M.1 1 2 * M.1 2 0 +
      M.1 0 2 * M.1 1 0 * M.1 2 1 - M.1 0 2 * M.1 1 1 * M.1 2 0) = (1 : (ZMod 7)[X]) := by
    rw [hdet, map_one]
  rw [← hC]
  simp only [Matrix.diag_apply, map_add, map_sub, map_mul]
  ring

/-! ### Eigenvalue-less matrices and the sets `[i, j]` -/

/-- A matrix `M ∈ SL(3, ZMod 7)` has no eigenvalues in `ZMod 7` if its induced linear
endomorphism of `Fin 3 → ZMod 7` has no eigenvalue in `ZMod 7`. -/
def HasNoEigenvalue (M : SL(3, ZMod 7)) : Prop :=
  ∀ μ : ZMod 7, ¬ Module.End.HasEigenvalue (Matrix.toLin' M.1) μ

lemma hasNoEigenvalue_def (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔ ∀ μ : ZMod 7, ¬ Module.End.HasEigenvalue (Matrix.toLin' M.1) μ := by
  rfl

/-- `M` has an eigenvalue `μ` in `ZMod 7` iff there is a nonzero eigenvector `v` with
`M *ᵥ v = μ • v`. -/
lemma hasEigenvalue_iff_exists_mulVec (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) (μ : ZMod 7) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔
      ∃ v : Fin 3 → ZMod 7, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  · rintro ⟨v, hv0, hveq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by simpa [Matrix.toLin'_apply] using hveq, hv0⟩

/-- `M` has an eigenvalue `μ` in `ZMod 7` iff `μ` is a root of `M.charpoly`. -/
lemma hasEigenvalue_iff_charpoly_eval_eq_zero (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) (μ : ZMod 7) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ M.charpoly.eval μ = 0 := by
  rw [hasEigenvalue_iff_exists_mulVec, Matrix.eval_charpoly]
  have hscal (v : Fin 3 → ZMod 7) : Matrix.scalar (Fin 3) μ *ᵥ v = μ • v := by
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have hker : (∃ v : Fin 3 → ZMod 7, v ≠ 0 ∧ M *ᵥ v = μ • v) ↔
      ∃ v : Fin 3 → ZMod 7, v ≠ 0 ∧ (Matrix.scalar (Fin 3) μ - M) *ᵥ v = 0 := by
    constructor <;> rintro ⟨v, hv0, hveq⟩ <;> refine ⟨v, hv0, ?_⟩
    · rw [Matrix.sub_mulVec, hscal, hveq, sub_self]
    · rw [Matrix.sub_mulVec, hscal, sub_eq_zero] at hveq
      exact hveq.symm
  rw [hker, Matrix.exists_mulVec_eq_zero_iff]

/-- Equivalence between `HasNoEigenvalue` and having no nonzero eigenvector over `ZMod 7`. -/
theorem hasNoEigenvalue_iff_no_eigenvector (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔ ∀ (μ : ZMod 7) (v : Fin 3 → ZMod 7), v ≠ 0 → M.1 *ᵥ v ≠ μ • v := by
  simp only [hasNoEigenvalue_def, hasEigenvalue_iff_exists_mulVec, not_exists, not_and]

/-- Equivalence between `HasNoEigenvalue` and having no roots of `M.charpoly` in `ZMod 7`. -/
theorem hasNoEigenvalue_iff_charpoly_eval_ne_zero (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔ ∀ μ : ZMod 7, M.1.charpoly.eval μ ≠ 0 := by
  simp only [hasNoEigenvalue_def, hasEigenvalue_iff_charpoly_eval_eq_zero]

/-- A cubic polynomial over a field is irreducible iff it has no roots in the field. -/
theorem irreducible_of_natDegree_three_iff {F : Type*} [Field F] {p : F[X]}
    (hdeg : p.natDegree = 3) : Irreducible p ↔ ∀ x : F, p.eval x ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h; simp [h] at hdeg
  constructor
  · intro hirr x hx
    have hdvd : (X - C x) ∣ p := Polynomial.dvd_iff_isRoot.mpr hx
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at h0
    · have hq0 : q ≠ 0 := hu.ne_zero
      have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hprod : p.natDegree = (X - C x).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0]
      simp [hdeg, hqdeg] at hprod
  · intro hno
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact hp0 hab
      have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact hp0 hab
      have hsum : a.natDegree + b.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
      have hnotone : ∀ q : F[X], q ∣ p → q.natDegree ≠ 1 := by
        intro q hq hq1
        have hr : ∃ x : F, q.IsRoot x := by
          have hq1ne : q.coeff 1 ≠ 0 := by
            rw [← hq1]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
              intro h0; simp [h0] at hq1)
          have hqeq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq1)
          set c0 := q.coeff 0
          set c1 := q.coeff 1
          refine ⟨-c0 / c1, ?_⟩
          rw [Polynomial.IsRoot, hqeq]
          simp only [eval_add, eval_mul, eval_C, eval_X]
          field_simp [hq1ne]
          ring
        rcases hr with ⟨x, hx⟩
        rcases hq with ⟨r, rfl⟩
        exact hno x (by simp [Polynomial.IsRoot.eq_zero hx])
      have ha1 : a.natDegree ≠ 1 := hnotone a ⟨b, hab⟩
      have hb1 : b.natDegree ≠ 1 := hnotone b ⟨a, mul_comm a b ▸ hab⟩
      have hcase : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
      rcases hcase with ha0deg | hb0deg
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree ha0, ha0deg]; rfl)
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb0deg]; rfl)

/-- A matrix `M ∈ SL(3, ZMod 7)` has no eigenvalues in `ZMod 7` iff its characteristic polynomial
is irreducible over `ZMod 7`. -/
theorem hasNoEigenvalue_iff_charpoly_irreducible (M : SL(3, ZMod 7)) :
    HasNoEigenvalue M ↔ Irreducible M.1.charpoly := by
  rw [hasNoEigenvalue_iff_charpoly_eval_ne_zero, charpoly_eq_charPolyPair]
  exact (irreducible_of_natDegree_three_iff (natDegree_charPolyPair _ _)).symm

/-- Decidability of `HasNoEigenvalue` on `SL(3, ZMod 7)`. -/
scoped instance instDecidablePredHasNoEigenvalue : DecidablePred HasNoEigenvalue :=
  fun M ↦ decidable_of_iff
    (∀ μ : ZMod 7, μ ^ 3 - Matrix.trace M.1 * μ ^ 2 + secondCharCoeff M.1 * μ - 1 ≠ 0) (by
      rw [hasNoEigenvalue_iff_charpoly_eval_ne_zero, charpoly_eq_charPolyPair]
      simp only [eval_charPolyPair])

/-- The set `[i, j]` of matrices in `SL(3, ZMod 7)` whose characteristic polynomial is
`X^3 - i X^2 + j X - 1`. -/
def classSet (i j : ZMod 7) : Set SL(3, ZMod 7) :=
  { M | M.1.charpoly = charPolyPair i j }

lemma classSet_def (i j : ZMod 7) :
    classSet i j = { M : SL(3, ZMod 7) | M.1.charpoly = charPolyPair i j } := by rfl

@[simp]
lemma mem_classSet_iff {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    M ∈ classSet i j ↔ M.1.charpoly = charPolyPair i j := by rfl

/-- Membership in `[i, j]` is equivalent to having trace `i` and `secondCharCoeff` equal to `j`. -/
theorem mem_classSet_iff_trace_secondCharCoeff {i j : ZMod 7} {M : SL(3, ZMod 7)} :
    M ∈ classSet i j ↔ Matrix.trace M.1 = i ∧ secondCharCoeff M.1 = j := by
  rw [mem_classSet_iff, charpoly_eq_charPolyPair, charPolyPair_inj]

/-- Distinct pairs `(i₁, j₁) ≠ (i₂, j₂)` yield disjoint sets `[i₁, j₁]` and `[i₂, j₂]`. -/
lemma classSet_disjoint {i₁ j₁ i₂ j₂ : ZMod 7} (h : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (classSet i₁ j₁) (classSet i₂ j₂) := by
  rw [Set.disjoint_left]
  intro M h1 h2
  rw [mem_classSet_iff] at h1 h2
  have eq := (charPolyPair_inj.mp (h1.symm.trans h2))
  exact h (Prod.ext eq.1 eq.2)

/-- The set `[i, -]` of trace-`i` matrices in `SL(3, ZMod 7)` without eigenvalues in `ZMod 7`. -/
def traceNoEigenSet (i : ZMod 7) : Set SL(3, ZMod 7) :=
  { M | Matrix.trace M.1 = i ∧ HasNoEigenvalue M }

lemma traceNoEigenSet_def (i : ZMod 7) :
    traceNoEigenSet i = { M : SL(3, ZMod 7) | Matrix.trace M.1 = i ∧ HasNoEigenvalue M } := by rfl

@[simp]
lemma mem_traceNoEigenSet_iff {i : ZMod 7} {M : SL(3, ZMod 7)} :
    M ∈ traceNoEigenSet i ↔ Matrix.trace M.1 = i ∧ HasNoEigenvalue M := by rfl

/-- The set of all matrices in `SL(3, ZMod 7)` without eigenvalues in `ZMod 7`. -/
def noEigenSet : Set SL(3, ZMod 7) :=
  { M | HasNoEigenvalue M }

lemma noEigenSet_def : noEigenSet = { M : SL(3, ZMod 7) | HasNoEigenvalue M } := by rfl

@[simp]
lemma mem_noEigenSet_iff {M : SL(3, ZMod 7)} : M ∈ noEigenSet ↔ HasNoEigenvalue M := by rfl

/-! ### Central scalar matrices `2I` and `4I` -/

/-- The central matrix `2I ∈ SL(3, ZMod 7)`. -/
def scalarTwo : SL(3, ZMod 7) :=
  ⟨Matrix.scalar (Fin 3) (2 : ZMod 7), by
    rw [Matrix.scalar_apply, Matrix.det_diagonal]; decide⟩

/-- The central matrix `4I ∈ SL(3, ZMod 7)`. -/
def scalarFour : SL(3, ZMod 7) :=
  ⟨Matrix.scalar (Fin 3) (4 : ZMod 7), by
    rw [Matrix.scalar_apply, Matrix.det_diagonal]; decide⟩

@[simp]
lemma coe_scalarTwo : (scalarTwo : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
    Matrix.scalar (Fin 3) (2 : ZMod 7) := by rfl

@[simp]
lemma coe_scalarFour : (scalarFour : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
    Matrix.scalar (Fin 3) (4 : ZMod 7) := by rfl

/-- Left multiplication by `scalarTwo` scales the underlying matrix by `2`. -/
lemma coe_scalarTwo_mul (M : SL(3, ZMod 7)) :
    ((scalarTwo * M : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) = (2 : ZMod 7) • M.1 := by
  ext i j
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Left multiplication by `scalarFour` scales the underlying matrix by `4`. -/
lemma coe_scalarFour_mul (M : SL(3, ZMod 7)) :
    ((scalarFour * M : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) = (4 : ZMod 7) • M.1 := by
  ext i j
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.scalar_apply, Matrix.diagonal_mul]

@[simp]
lemma scalarTwo_mul_scalarTwo : scalarTwo * scalarTwo = scalarFour := by
  ext i j
  simp only [coe_scalarTwo_mul, coe_scalarTwo, coe_scalarFour, Matrix.scalar_apply,
    Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> decide

@[simp]
lemma scalarTwo_mul_scalarFour : scalarTwo * scalarFour = 1 := by
  ext i j
  simp only [coe_scalarTwo_mul, coe_scalarFour, Matrix.SpecialLinearGroup.coe_one,
    Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> decide

@[simp]
lemma scalarFour_mul_scalarTwo : scalarFour * scalarTwo = 1 := by
  ext i j
  simp only [coe_scalarFour_mul, coe_scalarTwo, Matrix.SpecialLinearGroup.coe_one,
    Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> decide

@[simp]
lemma scalarFour_mul_scalarFour : scalarFour * scalarFour = scalarTwo := by
  ext i j
  simp only [coe_scalarFour_mul, coe_scalarFour, coe_scalarTwo, Matrix.scalar_apply,
    Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> decide

lemma scalarTwo_pow_three : scalarTwo ^ 3 = 1 := by
  rw [pow_succ, pow_two, scalarTwo_mul_scalarTwo, scalarFour_mul_scalarTwo]

lemma scalarFour_pow_three : scalarFour ^ 3 = 1 := by
  rw [pow_succ, pow_two, scalarFour_mul_scalarFour, scalarTwo_mul_scalarFour]

lemma scalarTwo_ne_one : scalarTwo ≠ 1 := by
  intro h
  have := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 0) h
  simp only [coe_scalarTwo, Matrix.SpecialLinearGroup.coe_one, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  exact absurd this (by decide)

lemma scalarFour_ne_one : scalarFour ≠ 1 := by
  intro h
  have := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 0) h
  simp only [coe_scalarFour, Matrix.SpecialLinearGroup.coe_one, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
  exact absurd this (by decide)

lemma scalarTwo_ne_scalarFour : scalarTwo ≠ scalarFour := by
  intro h
  have := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 0) h
  simp only [coe_scalarTwo, coe_scalarFour, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at this
  exact absurd this (by decide)

/-- `scalarTwo` lies in the center of `SL(3, ZMod 7)`. -/
lemma scalarTwo_mem_center : scalarTwo ∈ Subgroup.center SL(3, ZMod 7) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  exact ⟨2, by decide, by rfl⟩

/-- `scalarFour` lies in the center of `SL(3, ZMod 7)`. -/
lemma scalarFour_mem_center : scalarFour ∈ Subgroup.center SL(3, ZMod 7) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  exact ⟨4, by decide, by rfl⟩

lemma commute_scalarTwo (M : SL(3, ZMod 7)) : Commute scalarTwo M :=
  (Subgroup.mem_center_iff.mp scalarTwo_mem_center M).symm

lemma commute_scalarFour (M : SL(3, ZMod 7)) : Commute scalarFour M :=
  (Subgroup.mem_center_iff.mp scalarFour_mem_center M).symm

lemma orderOf_scalarTwo : orderOf scalarTwo = 3 :=
  orderOf_eq_prime scalarTwo_pow_three scalarTwo_ne_one

lemma orderOf_scalarFour : orderOf scalarFour = 3 :=
  orderOf_eq_prime scalarFour_pow_three scalarFour_ne_one

/-- The center of `SL(3, ZMod 7)` consists precisely of `1`, `scalarTwo`, and `scalarFour`. -/
theorem mem_center_SL3_iff {M : SL(3, ZMod 7)} :
    M ∈ Subgroup.center SL(3, ZMod 7) ↔ M = 1 ∨ M = scalarTwo ∨ M = scalarFour := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hM⟩
    rw [Fintype.card_fin] at hr
    have hcases : r = 1 ∨ r = 2 ∨ r = 4 :=
      (by decide : ∀ x : ZMod 7, x ^ 3 = 1 → x = 1 ∨ x = 2 ∨ x = 4) r hr
    rcases hcases with rfl | rfl | rfl
    · left; exact Subtype.ext (by simpa [map_one] using hM.symm)
    · right; left; exact Subtype.ext (by simpa [coe_scalarTwo] using hM.symm)
    · right; right; exact Subtype.ext (by simpa [coe_scalarFour] using hM.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, by simp [map_one]⟩
    · exact ⟨2, by decide, by rfl⟩
    · exact ⟨4, by decide, by rfl⟩

/-- The center of `SL(3, ZMod 7)` has cardinality `3`. -/
theorem natCard_center_SL3 : Nat.card (Subgroup.center SL(3, ZMod 7)) = 3 := by
  classical
  have hset : (Subgroup.center SL(3, ZMod 7) : Set SL(3, ZMod 7)) =
      ({1, scalarTwo, scalarFour} : Finset SL(3, ZMod 7)) := by
    ext M
    simp [SetLike.mem_coe, mem_center_SL3_iff]
  rw [show Nat.card (Subgroup.center SL(3, ZMod 7)) =
      (Subgroup.center SL(3, ZMod 7) : Set SL(3, ZMod 7)).ncard from (Nat.card_coe_set_eq _).symm,
    hset, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [scalarTwo_ne_scalarFour]
  · simp [scalarTwo_ne_one.symm, scalarFour_ne_one.symm]

/-! ### The 18 irreducible pairs `(i, j)` -/

/-- The 6 coefficient pairs `(i, j)` corresponding to order-19 eigenvalue-less matrices. -/
def order19Pairs : Finset (ZMod 7 × ZMod 7) :=
  {(0, 2), (1, 3), (2, 0), (3, 1), (3, 4), (4, 3)}

/-- The 12 coefficient pairs `(i, j)` corresponding to order-57 eigenvalue-less matrices. -/
def order57Pairs : Finset (ZMod 7 × ZMod 7) :=
  {(0, 1), (0, 4), (1, 0), (1, 5), (2, 5), (2, 6),
   (4, 0), (4, 6), (5, 1), (5, 2), (6, 2), (6, 4)}

/-- The 18 coefficient pairs `(i, j)` whose cubic `X^3 - i X^2 + j X - 1` has no roots in
`ZMod 7`. -/
def validPairs : Finset (ZMod 7 × ZMod 7) :=
  {(0, 1), (0, 2), (0, 4), (1, 0), (1, 3), (1, 5),
   (2, 0), (2, 5), (2, 6), (3, 1), (3, 4), (4, 0),
   (4, 3), (4, 6), (5, 1), (5, 2), (6, 2), (6, 4)}

lemma order19Pairs_def :
    order19Pairs = {(0, 2), (1, 3), (2, 0), (3, 1), (3, 4), (4, 3)} := by rfl

lemma order57Pairs_def :
    order57Pairs = {(0, 1), (0, 4), (1, 0), (1, 5), (2, 5), (2, 6),
      (4, 0), (4, 6), (5, 1), (5, 2), (6, 2), (6, 4)} := by rfl

lemma validPairs_def :
    validPairs = {(0, 1), (0, 2), (0, 4), (1, 0), (1, 3), (1, 5),
      (2, 0), (2, 5), (2, 6), (3, 1), (3, 4), (4, 0),
      (4, 3), (4, 6), (5, 1), (5, 2), (6, 2), (6, 4)} := by rfl

lemma card_order19Pairs : order19Pairs.card = 6 := by
  rw [order19Pairs_def]; decide

lemma card_order57Pairs : order57Pairs.card = 12 := by
  rw [order57Pairs_def]; decide

lemma card_validPairs : validPairs.card = 18 := by
  rw [validPairs_def]; decide

lemma disjoint_order19Pairs_order57Pairs : Disjoint order19Pairs order57Pairs := by
  rw [order19Pairs_def, order57Pairs_def]; decide

lemma order19Pairs_union_order57Pairs : order19Pairs ∪ order57Pairs = validPairs := by
  rw [order19Pairs_def, order57Pairs_def, validPairs_def]; decide

/-- A pair `(i, j)` lies in `validPairs` iff `charPolyPair i j` has no roots in `ZMod 7`. -/
theorem mem_validPairs_iff_no_root (p : ZMod 7 × ZMod 7) :
    p ∈ validPairs ↔ ∀ x : ZMod 7, (charPolyPair p.1 p.2).eval x ≠ 0 := by
  simp only [eval_charPolyPair, validPairs_def]
  revert p
  decide

/-- A pair `(i, j)` lies in `validPairs` iff `charPolyPair i j` is irreducible over `ZMod 7`. -/
theorem mem_validPairs_iff_irreducible (p : ZMod 7 × ZMod 7) :
    p ∈ validPairs ↔ Irreducible (charPolyPair p.1 p.2) := by
  rw [mem_validPairs_iff_no_root, irreducible_of_natDegree_three_iff (natDegree_charPolyPair _ _)]

/-! ### Extension of scalars to `GaloisField 7 3` -/

/-- View a matrix in `SL(3, ZMod 7)` as a `3 × 3` matrix over `GaloisField 7 3`. -/
noncomputable def extMatrix (M : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (GaloisField 7 3) :=
  M.1.map (algebraMap (ZMod 7) (GaloisField 7 3))

lemma extMatrix_def (M : SL(3, ZMod 7)) :
    extMatrix M = M.1.map (algebraMap (ZMod 7) (GaloisField 7 3)) := by rfl

@[simp]
lemma extMatrix_one : extMatrix 1 = 1 := by
  simp [extMatrix_def, Matrix.map_one]

@[simp]
lemma extMatrix_mul (A B : SL(3, ZMod 7)) : extMatrix (A * B) = extMatrix A * extMatrix B := by
  simp [extMatrix_def, Matrix.SpecialLinearGroup.coe_mul, ← RingHom.mapMatrix_apply, map_mul]

@[simp]
lemma extMatrix_pow (A : SL(3, ZMod 7)) (n : ℕ) : extMatrix (A ^ n) = (extMatrix A) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, extMatrix_mul, ih]

lemma extMatrix_det (M : SL(3, ZMod 7)) : (extMatrix M).det = 1 := by
  have h := RingHom.map_det (algebraMap (ZMod 7) (GaloisField 7 3)) M.1
  rw [M.2, map_one] at h
  rw [extMatrix_def, ← RingHom.mapMatrix_apply]
  exact h.symm

lemma extMatrix_charpoly (M : SL(3, ZMod 7)) :
    (extMatrix M).charpoly = M.1.charpoly.map (algebraMap (ZMod 7) (GaloisField 7 3)) := by
  rw [extMatrix_def, Matrix.charpoly_map]

lemma extMatrix_injective : Function.Injective extMatrix := by
  intro A B h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [extMatrix_def, Matrix.map_apply] at hij
  exact (algebraMap (ZMod 7) (GaloisField 7 3)).injective hij

/-! ### Explicit representative matrices from Sections 1 and 2 -/

/-- Representative matrix `M₁ ∈ [0, 4]` from Section 1.1 (`main.tex:247`). -/
def matM1 : SL(3, ZMod 7) :=
  ⟨mat3 0 1 3 0 0 1 1 0 0, by rw [det_mat3]; decide⟩

/-- Representative matrix `M₂ = 2 M₁ ∈ [0, 2]` from Sections 1.1 and 2 (`main.tex:393`). -/
def matM2 : SL(3, ZMod 7) :=
  scalarTwo * matM1

/-- Representative matrix `M₃ = 4 M₁ ∈ [0, 1]` from Section 1.1 (`main.tex:242`). -/
def matM3 : SL(3, ZMod 7) :=
  scalarFour * matM1

/-- Representative matrix in `[1, 0]` from Section 1.2 (`main.tex:272`). -/
def mat10 : SL(3, ZMod 7) :=
  ⟨mat3 0 1 0 0 1 (-1) (-1) 0 0, by rw [det_mat3]; decide⟩

/-- Representative matrix in `[1, 3]` from Section 1.2 (`main.tex:285`). -/
def mat13 : SL(3, ZMod 7) :=
  ⟨mat3 0 1 4 0 1 5 1 0 0, by rw [det_mat3]; decide⟩

/-- Representative matrix in `[1, 5]` from Section 1.2 (`main.tex:300`). -/
def mat15 : SL(3, ZMod 7) :=
  ⟨mat3 0 3 2 0 1 1 1 0 0, by rw [det_mat3]; decide⟩

/-- Representative matrix in `[6, 2] = [-1, 2]` from Section 1.3 (`main.tex:329`). -/
def mat62 : SL(3, ZMod 7) :=
  ⟨mat3 0 3 2 0 (-1) (-1) (-1) 0 0, by rw [det_mat3]; decide⟩

lemma coe_matM1 : (matM1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 3 0 0 1 1 0 0 := by rfl

lemma matM2_def : matM2 = scalarTwo * matM1 := by rfl

lemma matM3_def : matM3 = scalarFour * matM1 := by rfl

lemma coe_matM2 : (matM2 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 2 (-1) 0 0 2 2 0 0 := by
  ext i j
  rw [matM2_def, coe_scalarTwo_mul, coe_matM1]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul] <;> decide

lemma coe_matM3 : (matM3 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 4 5 0 0 4 4 0 0 := by
  ext i j
  rw [matM3_def, coe_scalarFour_mul, coe_matM1]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul] <;> decide

lemma coe_mat10 : (mat10 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 0 0 1 (-1) (-1) 0 0 := by
  rfl

lemma coe_mat13 : (mat13 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 4 0 1 5 1 0 0 := by rfl

lemma coe_mat15 : (mat15 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 3 2 0 1 1 1 0 0 := by rfl

lemma coe_mat62 : (mat62 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 3 2 0 (-1) (-1) (-1) 0 0 := by
  rfl

lemma matM1_mem_classSet : matM1 ∈ classSet 0 4 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_matM1, trace_mat3, secondCharCoeff_mat3]
  decide

lemma matM2_mem_classSet : matM2 ∈ classSet 0 2 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_matM2, trace_mat3, secondCharCoeff_mat3]
  decide

lemma matM3_mem_classSet : matM3 ∈ classSet 0 1 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_matM3, trace_mat3, secondCharCoeff_mat3]
  decide

lemma mat10_mem_classSet : mat10 ∈ classSet 1 0 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat10, trace_mat3, secondCharCoeff_mat3]
  decide

lemma mat13_mem_classSet : mat13 ∈ classSet 1 3 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat13, trace_mat3, secondCharCoeff_mat3]
  decide

lemma mat15_mem_classSet : mat15 ∈ classSet 1 5 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat15, trace_mat3, secondCharCoeff_mat3]
  decide

lemma mat62_mem_classSet : mat62 ∈ classSet 6 2 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat62, trace_mat3, secondCharCoeff_mat3]
  decide

lemma hasNoEigenvalue_of_mem_classSet {i j : ZMod 7} {M : SL(3, ZMod 7)}
    (hp : (i, j) ∈ validPairs) (hM : M ∈ classSet i j) : HasNoEigenvalue M := by
  rw [hasNoEigenvalue_iff_charpoly_eval_ne_zero, mem_classSet_iff.mp hM]
  exact (mem_validPairs_iff_no_root (i, j)).mp hp

lemma matM1_hasNoEigenvalue : HasNoEigenvalue matM1 :=
  hasNoEigenvalue_of_mem_classSet (by rw [validPairs_def]; decide) matM1_mem_classSet

lemma matM2_hasNoEigenvalue : HasNoEigenvalue matM2 :=
  hasNoEigenvalue_of_mem_classSet (by rw [validPairs_def]; decide) matM2_mem_classSet

lemma matM3_hasNoEigenvalue : HasNoEigenvalue matM3 :=
  hasNoEigenvalue_of_mem_classSet (by rw [validPairs_def]; decide) matM3_mem_classSet

end Papers.arxiv_2303_14393
