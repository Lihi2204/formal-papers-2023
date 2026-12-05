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

public import Mathlib.Algebra.Group.Conj
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2307_13873.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Jordan-Block and Semisimple Square-Root Criteria in `GL_2`, `SL_2`, and `ESL_2`

Formalizes the structural square-root criteria for `2 × 2` matrices according to their Jordan
and semisimple normal forms over arbitrary fields and prime finite fields `𝔽_p`, under standard
Lean axioms:

1. Repeated-eigenvalue rationality (`eigenvalue_mem_baseField_of_charpoly_eq_sq`,
   `eigenvalue_mem_zmod_of_charpoly_eq_sq`).
2. Non-trivial `2 × 2` Jordan block criteria in `GL_2(K)`, `GL_2(𝔽_p)`, `ESL_2(𝔽_p)`, and
   `SL_2(𝔽_p)` (`exists_sq_in_GL2_of_isConj_upperJordanBlock_two_iff`,
   `exists_sq_in_GL2_zmod_of_isConj_upperJordanBlock_two_iff`,
   `exists_sq_in_ESL2_zmod_of_isConj_upperJordanBlock_two_iff`,
   `exists_sq_in_SL2_zmod_of_isConj_upperJordanBlock_two_iff`).
3. Mixed quadratic-character obstruction for diagonalizable matrices
   (`not_exists_sq_in_GL2_of_legendreSym_neg_one_one`,
   `legendreSym_eq_of_isConj_diagonal_SL2`,
   `not_exists_sq_in_SL2_of_legendreSym_neg_one_one`).
4. Diagonalizable matrices with two non-square eigenvalues admit a square root if and only if
   they are scalar (`exists_sq_of_isConj_diagonal_not_isSquare_iff_isScalar`,
   `exists_sq_in_GL2_of_isConj_diagonal_not_isSquare_iff_isScalar`,
   `exists_sq_in_SL2_zmod_of_isConj_diagonal_legendreSym_neg_one_iff_isScalar`).
5. Algebra isomorphism `𝔽_p[A] ≃ₐ[𝔽_p] 𝔽_{p^2}` and span equality `𝔽_p[A] = ⟨1, A⟩`
   (`subalgebra_toSubmodule_adjoin_singleton_fin_two`, `adjoinMatrixAlgEquivAdjoinRoot`,
   `adjoinMatrixAlgEquivGaloisField`).
6. Irreducible-eigenvalue square-root criterion in `GL_2(𝔽_p)` via `𝔽_{p^2}`
   (`irreducible_charpoly_of_root_notMem_range`,
   `exists_sq_in_GL2_iff_isSquare_in_galoisField`).
7. Distinct-eigenvalue diagonalizable square-root criteria in `GL_2(𝔽_p)` and `SL_2(𝔽_p)`
   (`exists_sq_in_GL2_of_isConj_diagonal_ne_iff`,
   `exists_sq_in_SL2_of_isConj_diagonal_ne_iff`).

## Source correspondence

- `main.tex` (`arXiv:2307.13873v1`):
  - Lemma `\label{Trace}` (lines 1395–1408): `eigenvalue_mem_baseField_of_charpoly_eq_sq`,
    `eigenvalue_mem_zmod_of_charpoly_eq_sq`.
  - Theorem `\label{CriterionPSLJordan}` (lines 1415–1570):
    `exists_sq_in_GL2_of_isConj_upperJordanBlock_two_iff`,
    `exists_sq_in_GL2_zmod_of_isConj_upperJordanBlock_two_iff`,
    `exists_sq_in_ESL2_zmod_of_isConj_upperJordanBlock_two_iff`,
    `exists_sq_in_SL2_zmod_of_isConj_upperJordanBlock_two_iff`.
  - Remark `\label{diagonal form and 2 non quadratic residue}` (lines 1642–1647):
    `not_exists_sq_in_GL2_of_legendreSym_neg_one_one`,
    `legendreSym_eq_of_isConj_diagonal_SL2`,
    `not_exists_sq_in_SL2_of_legendreSym_neg_one_one`.
  - Unnumbered Theorem (lines 1650–1732):
    `exists_sq_of_isConj_diagonal_not_isSquare_iff_isScalar`,
    `exists_sq_in_GL2_of_isConj_diagonal_not_isSquare_iff_isScalar`,
    `exists_sq_in_SL2_zmod_of_isConj_diagonal_legendreSym_neg_one_iff_isScalar`.
  - Lemma `\label{IsomwithField}` (lines 1736–1768):
    `subalgebra_toSubmodule_adjoin_singleton_fin_two`, `adjoinMatrixAlgEquivAdjoinRoot`,
    `adjoinMatrixAlgEquivGaloisField`.
  - Theorem `\label{inFp^2}` (lines 1775–1790):
    `irreducible_charpoly_of_root_notMem_range`,
    `exists_sq_in_GL2_iff_isSquare_in_galoisField`.
  - Theorem `\label{diagonal form}` (lines 1897–1905):
    `exists_sq_in_GL2_of_isConj_diagonal_ne_iff`,
    `exists_sq_in_SL2_of_isConj_diagonal_ne_iff`.

## Source notes

- For Theorem `\label{CriterionPSLJordan}`, a matrix in `SL_2(𝔽_p)` similar to
  `Matrix.upperJordanBlock 2 (-1)` with `p ≡ 1 (mod 4)` satisfies `(-1 / p) = 1` yet admits
  square roots only in `ESL_2(𝔽_p)` (with determinant `-1`), not in `SL_2(𝔽_p)`. The sharp
  criteria for `GL_2`, `ESL_2`, and `SL_2` are all proved here.
- For Theorem `\label{diagonal form}`, the hypothesis `lam₁ ≠ lam₂` is necessary because a scalar
  matrix `-I` with `(-1 / p) = -1` is diagonalizable yet has a square root in `SL_2(𝔽_p)`.
-/

public section

namespace Papers.arxiv_2307_13873

open Matrix Polynomial

/-! ### Private Algebraic Helpers -/

section Helpers

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := fun h ↦
  hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))

private theorem intCast_zmod_val {p : ℕ} [NeZero p] (a : ZMod p) :
    ((a.val : ℤ) : ZMod p) = a := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem legendreSym_val_eq_one_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    legendreSym p (a.val : ℤ) = 1 ↔ a ≠ 0 ∧ IsSquare a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha' : ((a.val : ℤ) : ZMod p) ≠ 0 := by rwa [intCast_zmod_val]
    rw [legendreSym.eq_one_iff p ha', intCast_zmod_val]
    simp [ha]

private theorem legendreSym_val_eq_neg_one_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    legendreSym p (a.val : ℤ) = -1 ↔ ¬ IsSquare a := by
  rw [legendreSym.eq_neg_one_iff, intCast_zmod_val]

private theorem legendreSym_val_eq_one_or_neg_one {p : ℕ} [Fact p.Prime]
    {a : ZMod p} (ha : a ≠ 0) :
    legendreSym p (a.val : ℤ) = 1 ∨ legendreSym p (a.val : ℤ) = -1 := by
  by_cases h1 : legendreSym p (a.val : ℤ) = 1
  · exact Or.inl h1
  · right
    exact (legendreSym.eq_neg_one_iff_not_one p (by rwa [intCast_zmod_val])).mpr h1

private theorem gl_sq_eq_iff {R : Type*} [CommRing R] {A B : GL (Fin 2) R} :
    B ^ 2 = A ↔ (B : Matrix (Fin 2) (Fin 2) R) ^ 2 = (A : Matrix (Fin 2) (Fin 2) R) := by
  rw [Units.ext_iff, sq, sq, Units.val_mul]

private theorem sl_sq_eq_iff {R : Type*} [CommRing R]
    {A B : Matrix.SpecialLinearGroup (Fin 2) R} :
    B ^ 2 = A ↔ (B : Matrix (Fin 2) (Fin 2) R) ^ 2 = (A : Matrix (Fin 2) (Fin 2) R) :=
  ⟨fun h ↦ by rw [← h, sq, sq, Matrix.SpecialLinearGroup.coe_mul],
   fun h ↦ Subtype.ext (by rw [sq, Matrix.SpecialLinearGroup.coe_mul, ← sq]; exact h)⟩

private theorem isUnit_det_of_sq_eq_gl {K : Type*} [Field K]
    {A : GL (Fin 2) K} {B : Matrix (Fin 2) (Fin 2) K}
    (hB : B ^ 2 = (A : Matrix (Fin 2) (Fin 2) K)) : IsUnit B.det := by
  have hunitA : IsUnit (A : Matrix (Fin 2) (Fin 2) K).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.isUnit A.det
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hpow : IsUnit (B.det ^ 2) := by rwa [← Matrix.det_pow, hB]
  rw [h0, zero_pow (by decide)] at hpow
  exact not_isUnit_zero hpow

private theorem exists_gl_conj_eq {R : Type*} [CommRing R] {A J : Matrix (Fin 2) (Fin 2) R}
    (h : IsConj A J) :
    ∃ u : GL (Fin 2) R,
      (u : Matrix (Fin 2) (Fin 2) R) * A * ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
        J := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have hmul : (u : Matrix (Fin 2) (Fin 2) R) * A = J * (u : Matrix (Fin 2) (Fin 2) R) := hu
  rw [hmul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem conj_inv_eq {R : Type*} [CommRing R] {u : GL (Fin 2) R}
    {A J : Matrix (Fin 2) (Fin 2) R}
    (h : (u : Matrix (Fin 2) (Fin 2) R) * A *
      ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = J) :
    ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * J *
      (u : Matrix (Fin 2) (Fin 2) R) = A := by
  have h1 : ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (u : Matrix (Fin 2) (Fin 2) R) = 1 := Units.inv_mul u
  rw [← h]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

private theorem conj_sq {R : Type*} [CommRing R] (u : GL (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    ((u : Matrix (Fin 2) (Fin 2) R) * M *
      ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) ^ 2 =
      (u : Matrix (Fin 2) (Fin 2) R) * M ^ 2 *
        ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
  have h1 : ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (u : Matrix (Fin 2) (Fin 2) R) = 1 := Units.inv_mul u
  rw [sq, sq]
  calc
    ((u : Matrix (Fin 2) (Fin 2) R) * M *
        ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) *
      ((u : Matrix (Fin 2) (Fin 2) R) * M *
        ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))
        = (u : Matrix (Fin 2) (Fin 2) R) * M *
          (((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
            (u : Matrix (Fin 2) (Fin 2) R)) * M *
          ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
          simp only [Matrix.mul_assoc]
    _ = (u : Matrix (Fin 2) (Fin 2) R) * (M * M) *
          ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem det_conj_gl {R : Type*} [CommRing R] (u : GL (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    ((u : Matrix (Fin 2) (Fin 2) R) * M *
      ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)).det = M.det := by
  have h1 : (u : Matrix (Fin 2) (Fin 2) R).det *
      ((u⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, h1, one_mul]

private theorem det_eq_of_isConj {R : Type*} [CommRing R] {A J : Matrix (Fin 2) (Fin 2) R}
    (h : IsConj A J) : A.det = J.det := by
  rcases exists_gl_conj_eq h with ⟨u, rfl⟩
  exact (det_conj_gl u A).symm

private theorem isScalarMatrix_of_isConj {R : Type*} [CommRing R]
    {A J : Matrix (Fin 2) (Fin 2) R} (h : IsConj A J) (hA : IsScalarMatrix A) :
    IsScalarMatrix J := by
  rcases exists_gl_conj_eq h with ⟨u, rfl⟩
  rw [isScalarMatrix_iff] at hA ⊢
  rcases hA with ⟨c, rfl⟩
  exact ⟨c, by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]⟩

private theorem isConj_diagonal_swap {R : Type*} [CommRing R] (a b : R) :
    IsConj (Matrix.diagonal ![a, b]) (Matrix.diagonal ![b, a]) := by
  let S : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0
  have hS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨S, S, hS, hS⟩, ?_⟩
  change S * Matrix.diagonal ![a, b] = Matrix.diagonal ![b, a] * S
  ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]

private theorem X_sub_C_sq_eq {R : Type*} [CommRing R] (β : R) :
    (X - C β) ^ 2 = X ^ 2 - C (2 * β) * X + C (β ^ 2) := by
  simp only [map_mul, map_ofNat, map_pow]; ring

end Helpers

/-! ### 1. Repeated-Eigenvalue Rationality -/

section TraceLemma

/-- If a `2 × 2` matrix over a field `K` with `2 ≠ 0` has characteristic polynomial splitting as
`(X - C β) ^ 2` over a field extension `L`, then `β` lies in the image of `K` inside `L`
(specifically `β = algebraMap K L (A.trace / 2)`). -/
theorem eigenvalue_mem_baseField_of_charpoly_eq_sq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 2) (Fin 2) K} {β : L}
    (hcp : A.charpoly.map (algebraMap K L) = (X - C β) ^ 2) :
    β ∈ Set.range (algebraMap K L) := by
  have hc1 := congrArg (fun p : L[X] ↦ p.coeff 1) hcp
  have hlhs : (A.charpoly.map (algebraMap K L)).coeff 1 = -(algebraMap K L A.trace) := by
    rw [Polynomial.coeff_map, Matrix.charpoly_fin_two, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hrhs : ((X - C β) ^ 2).coeff 1 = -(2 * β) := by
    rw [X_sub_C_sq_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  rw [hlhs, hrhs] at hc1
  have htr : 2 * β = algebraMap K L A.trace := by
    simpa using (congrArg Neg.neg hc1).symm
  have h2L : (2 : L) ≠ 0 := fun h ↦
    h2 ((algebraMap K L).injective (by rw [map_ofNat, map_zero]; exact h))
  refine ⟨A.trace / 2, ?_⟩
  rw [map_div₀, map_ofNat, ← htr, mul_div_cancel_left₀ β h2L]

/-- Over any prime field `𝔽_p` (including `p = 2`), if the characteristic polynomial of a `2 × 2`
matrix splits as `(X - C β) ^ 2` over an extension `L`, then `β` lies in the image of `𝔽_p`. -/
theorem eigenvalue_mem_zmod_of_charpoly_eq_sq
    {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {β : L}
    (hcp : A.charpoly.map (algebraMap (ZMod p) L) = (X - C β) ^ 2) :
    β ∈ Set.range (algebraMap (ZMod p) L) := by
  by_cases hp : p = 2
  · subst hp
    have hc0 := congrArg (fun p : L[X] ↦ p.coeff 0) hcp
    have hlhs : (A.charpoly.map (algebraMap (ZMod 2) L)).coeff 0 =
        algebraMap (ZMod 2) L A.det := by
      rw [Polynomial.coeff_map, Matrix.charpoly_fin_two, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have hrhs : ((X - C β) ^ 2).coeff 0 = β ^ 2 := by
      rw [X_sub_C_sq_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    rw [hlhs, hrhs] at hc0
    have hdet : A.det = 0 ∨ A.det = 1 := by
      generalize A.det = d
      fin_cases d
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hdet with h0 | h1
    · rw [h0, map_zero] at hc0
      exact ⟨0, by rw [map_zero]; exact (sq_eq_zero_iff.mp hc0.symm).symm⟩
    · rw [h1, map_one] at hc0
      rcases sq_eq_one_iff.mp hc0.symm with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨-1, by rw [map_neg, map_one]⟩
  · exact eigenvalue_mem_baseField_of_charpoly_eq_sq (two_ne_zero_zmod hp) hcp

end TraceLemma

/-! ### 2. Non-Trivial `2 × 2` Jordan Block Square-Root Criteria -/

section JordanBlock

private theorem sq_eq_upperJordanBlock_two_entries {R : Type*} [CommRing R]
    {B : Matrix (Fin 2) (Fin 2) R} {lam : R} (hB : B ^ 2 = Matrix.upperJordanBlock 2 lam) :
    B 1 0 = 0 ∧ B 0 0 = B 1 1 ∧ B 0 0 ^ 2 = lam ∧ 2 * B 0 0 * B 0 1 = 1 ∧ B.det = lam := by
  have hcomm : B * Matrix.upperJordanBlock 2 lam = Matrix.upperJordanBlock 2 lam * B := by
    rw [← hB, sq, Matrix.mul_assoc]
  have hc00 := congrFun (congrFun hcomm 0) 0
  have hc01 := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, upperJordanBlock_two_00, upperJordanBlock_two_01,
    upperJordanBlock_two_10, upperJordanBlock_two_11, mul_zero, add_zero, one_mul, mul_one]
    at hc00 hc01
  have h10 : B 1 0 = 0 := (add_left_cancel (show B 0 0 * lam + 0 = B 0 0 * lam + B 1 0 by
    calc B 0 0 * lam + 0 = B 0 0 * lam := add_zero _
      _ = lam * B 0 0 + B 1 0 := hc00
      _ = B 0 0 * lam + B 1 0 := by ring)).symm
  have hdiag : B 0 0 = B 1 1 := add_right_cancel (show B 0 0 + B 0 1 * lam = B 1 1 + B 0 1 * lam by
    calc B 0 0 + B 0 1 * lam = lam * B 0 1 + B 1 1 := hc01
      _ = B 1 1 + B 0 1 * lam := by ring)
  have hsq00 := congrFun (congrFun hB 0) 0
  have hsq01 := congrFun (congrFun hB 0) 1
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, upperJordanBlock_two_00,
    upperJordanBlock_two_01, h10, ← hdiag, mul_zero, add_zero] at hsq00 hsq01
  have h00sq : B 0 0 ^ 2 = lam := by simpa [sq] using hsq00
  have h201 : 2 * B 0 0 * B 0 1 = 1 := by
    calc 2 * B 0 0 * B 0 1 = B 0 0 * B 0 1 + B 0 1 * B 0 0 := by ring
      _ = 1 := hsq01
  have hdet : B.det = lam := by
    rw [Matrix.det_fin_two, h10, ← hdiag, mul_zero, sub_zero, ← sq, h00sq]
  exact ⟨h10, hdiag, h00sq, h201, hdet⟩

private theorem exists_sq_upperJordanBlock_two_of_isSquare {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {lam : K} (hlam : lam ≠ 0) (hsq : IsSquare lam) :
    ∃ B : Matrix (Fin 2) (Fin 2) K, B ^ 2 = Matrix.upperJordanBlock 2 lam ∧ B.det = lam := by
  rcases hsq with ⟨β, hβ⟩
  have hβ0 : β ≠ 0 := fun h ↦ hlam (by rw [hβ, h, mul_zero])
  let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => β
    | 0, 1 => (2 * β)⁻¹
    | 1, 0 => 0
    | 1, 1 => β
  refine ⟨B, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two, hβ]
    · simp only [Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two,
        upperJordanBlock_two_01, B, Matrix.of_apply, mul_inv]
      calc
        β * (2⁻¹ * β⁻¹) + 2⁻¹ * β⁻¹ * β = (β * β⁻¹) * (2 * 2⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hβ0, mul_inv_cancel₀ h2, one_mul]
    · simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two, hβ]
  · rw [Matrix.det_fin_two]; simp [B, hβ]

/-- Over a field `K` with `2 ≠ 0`, a matrix similar to `Matrix.upperJordanBlock 2 lam` has a
square root in `GL_2(K)` if and only if `lam` is a nonzero square in `K`. -/
theorem exists_sq_in_GL2_of_isConj_upperJordanBlock_two_iff
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K} {lam : K}
    (hA : IsConj A (Matrix.upperJordanBlock 2 lam)) :
    (∃ B : GL (Fin 2) K, (B : Matrix (Fin 2) (Fin 2) K) ^ 2 = A) ↔
      lam ≠ 0 ∧ IsSquare lam := by
  rcases exists_gl_conj_eq hA with ⟨u, hu⟩
  constructor
  · rintro ⟨B, hB⟩
    let B' := (u : Matrix (Fin 2) (Fin 2) K) * (B : Matrix (Fin 2) (Fin 2) K) *
      ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
    have hB' : B' ^ 2 = Matrix.upperJordanBlock 2 lam := by
      simp only [B']; rw [conj_sq, hB, hu]
    rcases sq_eq_upperJordanBlock_two_entries hB' with ⟨_, _, h00sq, h201, _⟩
    have hβ0 : B' 0 0 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_mul] at h201; exact zero_ne_one h201
    exact ⟨h00sq ▸ pow_ne_zero 2 hβ0, ⟨B' 0 0, by rw [← sq, h00sq]⟩⟩
  · rintro ⟨hlam, hsq⟩
    rcases exists_sq_upperJordanBlock_two_of_isSquare h2 hlam hsq with ⟨B₀, hB₀, hdet₀⟩
    let Bmat := ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * B₀ *
      (u : Matrix (Fin 2) (Fin 2) K)
    have hdet : IsUnit Bmat.det := by
      have : Bmat.det = B₀.det := by simpa [Bmat] using det_conj_gl u⁻¹ B₀
      rw [this, hdet₀]; exact isUnit_iff_ne_zero.mpr hlam
    refine ⟨Matrix.nonsingInvUnit Bmat hdet, ?_⟩
    change Bmat ^ 2 = A
    have hsqmat : Bmat ^ 2 = ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * B₀ ^ 2 *
        (u : Matrix (Fin 2) (Fin 2) K) := by simpa [Bmat] using conj_sq u⁻¹ B₀
    rw [hsqmat, hB₀]
    exact conj_inv_eq hu

/-- Over an odd prime field `𝔽_p`, a matrix similar to `Matrix.upperJordanBlock 2 lam` has a
square root in `GL_2(𝔽_p)` if and only if the Legendre symbol `(lam / p) = 1`. -/
theorem exists_sq_in_GL2_zmod_of_isConj_upperJordanBlock_two_iff
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {lam : ZMod p}
    (hA : IsConj A (Matrix.upperJordanBlock 2 lam)) :
    (∃ B : GL (Fin 2) (ZMod p), (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 = A) ↔
      legendreSym p (lam.val : ℤ) = 1 := by
  rw [exists_sq_in_GL2_of_isConj_upperJordanBlock_two_iff (two_ne_zero_zmod hp) hA,
    legendreSym_val_eq_one_iff]

/-- Over an odd prime field `𝔽_p`, a matrix `A ∈ SL_2(𝔽_p)` similar to
`Matrix.upperJordanBlock 2 lam` has a square root in `ESL_2(𝔽_p)` if and only if
`(lam / p) = 1`. -/
theorem exists_sq_in_ESL2_zmod_of_isConj_upperJordanBlock_two_iff
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.upperJordanBlock 2 lam)) :
    (∃ B : extendedSpecialLinearGroup (Fin 2) (ZMod p),
        B ^ 2 = slToExtendedSL (Fin 2) (ZMod p) A) ↔
      legendreSym p (lam.val : ℤ) = 1 := by
  rw [← exists_sq_in_GL2_zmod_of_isConj_upperJordanBlock_two_iff hp hA]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨(B : GL (Fin 2) (ZMod p)), ?_⟩
    have hmat := congrArg
      (fun g : extendedSpecialLinearGroup (Fin 2) (ZMod p) ↦
        ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) hB
    simpa [coe_slToExtendedSL, sq] using hmat
  · rintro ⟨B, hB⟩
    have hdet_sq : ((B.det : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.det_pow, hB, A.prop]
    have hmem : B ∈ extendedSpecialLinearGroup (Fin 2) (ZMod p) := by
      rw [mem_extendedSpecialLinearGroup_iff]
      exact sq_eq_one_iff.mp hdet_sq
    refine ⟨⟨B, hmem⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    change (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 =
      ((slToExtendedSL (Fin 2) (ZMod p) A : GL (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p))
    rw [coe_slToExtendedSL, hB]

/-- Over an odd prime field `𝔽_p`, a matrix `A ∈ SL_2(𝔽_p)` similar to
`Matrix.upperJordanBlock 2 lam` has a square root in `SL_2(𝔽_p)` if and only if `lam = 1`. -/
theorem exists_sq_in_SL2_zmod_of_isConj_upperJordanBlock_two_iff
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.upperJordanBlock 2 lam)) :
    (∃ B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A) ↔ lam = 1 := by
  rcases exists_gl_conj_eq hA with ⟨u, hu⟩
  constructor
  · rintro ⟨B, hB⟩
    let B' := (u : Matrix (Fin 2) (Fin 2) (ZMod p)) * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hB' : B' ^ 2 = Matrix.upperJordanBlock 2 lam := by
      simp only [B']; rw [conj_sq, sl_sq_eq_iff.mp hB, hu]
    rcases sq_eq_upperJordanBlock_two_entries hB' with ⟨_, _, _, _, hdet⟩
    exact hdet.symm.trans (by simp only [B']; rw [det_conj_gl, B.prop])
  · rintro rfl
    rcases (exists_sq_in_GL2_of_isConj_upperJordanBlock_two_iff (two_ne_zero_zmod hp) hA).mpr
      ⟨one_ne_zero, IsSquare.one⟩ with ⟨B, hB⟩
    let B' := (u : Matrix (Fin 2) (Fin 2) (ZMod p)) * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) *
      ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hB' : B' ^ 2 = Matrix.upperJordanBlock 2 (1 : ZMod p) := by
      simp only [B']; rw [conj_sq, hB, hu]
    rcases sq_eq_upperJordanBlock_two_entries hB' with ⟨_, _, _, _, hdet⟩
    have hBdet : (B : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
      rw [← det_conj_gl u (B : Matrix (Fin 2) (Fin 2) (ZMod p))]; exact hdet
    exact ⟨⟨(B : Matrix (Fin 2) (Fin 2) (ZMod p)), hBdet⟩, sl_sq_eq_iff.mpr hB⟩

end JordanBlock

/-! ### 3. Mixed Quadratic-Character Obstruction for Diagonalizable Matrices -/

section MixedQuadraticCharacter

/-- A matrix `A ∈ GL_2(𝔽_p)` similar to `diag(lam₁, lam₂)` with `(lam₁ / p) = -1` and
`(lam₂ / p) = 1` admits no square root in `GL_2(𝔽_p)`. -/
theorem not_exists_sq_in_GL2_of_legendreSym_neg_one_one
    {p : ℕ} [Fact p.Prime]
    {A : GL (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : legendreSym p (lam₁.val : ℤ) = -1)
    (h₂ : legendreSym p (lam₂.val : ℤ) = 1) :
    ¬ ∃ B : GL (Fin 2) (ZMod p), B ^ 2 = A := by
  rintro ⟨B, hB⟩
  have hdetA : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det = lam₁ * lam₂ := by
    rw [det_eq_of_isConj hA, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  have hsqdet : IsSquare (lam₁ * lam₂) :=
    ⟨(B : Matrix (Fin 2) (Fin 2) (ZMod p)).det, by
      rw [← hdetA, ← gl_sq_eq_iff.mp hB, sq, Matrix.det_mul]⟩
  have hleg : legendreSym p ((lam₁.val : ℤ) * (lam₂.val : ℤ)) = -1 := by
    rw [legendreSym.mul, h₁, h₂]; ring
  exact (legendreSym.eq_neg_one_iff p).mp hleg
    (by simpa [Int.cast_mul, intCast_zmod_val] using hsqdet)

/-- For a diagonalizable matrix `A ∈ SL_2(𝔽_p)`, its two eigenvalues have equal Legendre symbols
because their product equals `det A = 1`. -/
theorem legendreSym_eq_of_isConj_diagonal_SL2
    {p : ℕ} [Fact p.Prime]
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂])) :
    legendreSym p (lam₁.val : ℤ) = legendreSym p (lam₂.val : ℤ) := by
  have hprod : lam₁ * lam₂ = 1 := by
    have hdet := det_eq_of_isConj hA
    rw [A.prop, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    exact hdet.symm
  have hmul : legendreSym p (lam₁.val : ℤ) * legendreSym p (lam₂.val : ℤ) = 1 := by
    rw [← legendreSym.mul]
    have hcast : (((lam₁.val : ℤ) * (lam₂.val : ℤ) : ℤ) : ZMod p) = 1 := by
      rw [Int.cast_mul, intCast_zmod_val, intCast_zmod_val, hprod]
    rw [legendreSym.eq_one_iff p (by rw [hcast]; exact one_ne_zero), hcast]
    exact IsSquare.one
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]

/-- Remark `\label{diagonal form and 2 non quadratic residue}` (`main.tex:1642-1647`): a matrix
`A ∈ SL_2(𝔽_p)` similar to `diag(lam₁, lam₂)` with `(lam₁ / p) = -1` and `(lam₂ / p) = 1` admits
no square root in `SL_2(𝔽_p)` (by `legendreSym_eq_of_isConj_diagonal_SL2`, this mixed-sign case
occurs only in `GL_2(𝔽_p)`, covered by `not_exists_sq_in_GL2_of_legendreSym_neg_one_one`). -/
theorem not_exists_sq_in_SL2_of_legendreSym_neg_one_one
    {p : ℕ} [Fact p.Prime]
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : legendreSym p (lam₁.val : ℤ) = -1)
    (h₂ : legendreSym p (lam₂.val : ℤ) = 1) :
    ¬ ∃ B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A := by
  rintro ⟨B, hB⟩
  exact not_exists_sq_in_GL2_of_legendreSym_neg_one_one (A := A.toGL) hA h₁ h₂
    ⟨B.toGL, by rw [← map_pow, hB]⟩

end MixedQuadraticCharacter

/-! ### 4. Diagonalizable Matrices with Two Non-Square Eigenvalues -/

section BothNonSquares

/-- Over any field `K`, a matrix similar to `diag(lam₁, lam₂)` whose eigenvalues are both
non-squares in `K` admits a square root in `M_2(K)` if and only if it is scalar. -/
theorem exists_sq_of_isConj_diagonal_not_isSquare_iff_isScalar
    {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K} {lam₁ lam₂ : K}
    (hA : IsConj A (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : ¬ IsSquare lam₁) (h₂ : ¬ IsSquare lam₂) :
    (∃ B : Matrix (Fin 2) (Fin 2) K, B ^ 2 = A) ↔ IsScalarMatrix A := by
  rcases exists_gl_conj_eq hA with ⟨u, hu⟩
  constructor
  · rintro ⟨B, hB⟩
    let M := (u : Matrix (Fin 2) (Fin 2) K) * B *
      ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
    have hM : M ^ 2 = Matrix.diagonal ![lam₁, lam₂] := by simp only [M]; rw [conj_sq, hB, hu]
    have h00 := congrFun (congrFun hM 0) 0
    have h01 := congrFun (congrFun hM 0) 1
    have h11 := congrFun (congrFun hM 1) 1
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, Fin.zero_ne_one, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h11
    have hm01 : M 0 1 ≠ 0 := fun h0 ↦ h₁ ⟨M 0 0, by simpa [h0] using h00.symm⟩
    have _hm10 : M 1 0 ≠ 0 := fun h0 ↦ h₂ ⟨M 1 1, by simpa [h0] using h11.symm⟩
    have htr0 : M 0 0 + M 1 1 = 0 :=
      (mul_eq_zero.mp (by calc M 0 1 * (M 0 0 + M 1 1) = M 0 0 * M 0 1 + M 0 1 * M 1 1 := by ring
        _ = 0 := h01)).resolve_left hm01
    have hlam : lam₁ = lam₂ := by rw [← h00, ← h11, eq_neg_of_add_eq_zero_right htr0]; ring
    exact isScalarMatrix_of_isConj hA.symm (by rw [isScalarMatrix_iff_entries]; simp [hlam])
  · intro hscal
    rw [isScalarMatrix_iff] at hscal
    rcases hscal with ⟨d, rfl⟩
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => d
      | 1, 0 => 1
      | _, _ => 0
    refine ⟨B, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any field `K`, a matrix `A ∈ GL_2(K)` similar to `diag(lam₁, lam₂)` whose eigenvalues
are both non-squares in `K` admits a square root in `GL_2(K)` if and only if `A` is scalar. -/
theorem exists_sq_in_GL2_of_isConj_diagonal_not_isSquare_iff_isScalar
    {K : Type*} [Field K] {A : GL (Fin 2) K} {lam₁ lam₂ : K}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) K) (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : ¬ IsSquare lam₁) (h₂ : ¬ IsSquare lam₂) :
    (∃ B : GL (Fin 2) K, B ^ 2 = A) ↔ IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) := by
  rw [← exists_sq_of_isConj_diagonal_not_isSquare_iff_isScalar hA h₁ h₂]
  constructor
  · rintro ⟨B, hB⟩; exact ⟨(B : Matrix (Fin 2) (Fin 2) K), gl_sq_eq_iff.mp hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨Matrix.nonsingInvUnit B (isUnit_det_of_sq_eq_gl hB), gl_sq_eq_iff.mpr hB⟩

/-- Over any field `K`, a matrix `A ∈ SL_2(K)` similar to `diag(lam₁, lam₂)` whose eigenvalues are
both non-squares in `K` admits a square root in `SL_2(K)` if and only if `A` is scalar
(`main.tex:1649-1653`). -/
theorem exists_sq_in_SL2_of_isConj_diagonal_not_isSquare_iff_isScalar
    {K : Type*} [Field K] {A : Matrix.SpecialLinearGroup (Fin 2) K} {lam₁ lam₂ : K}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) K) (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : ¬ IsSquare lam₁) (h₂ : ¬ IsSquare lam₂) :
    (∃ B : Matrix.SpecialLinearGroup (Fin 2) K, B ^ 2 = A) ↔
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) K) := by
  constructor
  · rintro ⟨B, hB⟩
    exact (exists_sq_of_isConj_diagonal_not_isSquare_iff_isScalar hA h₁ h₂).mp
      ⟨(B : Matrix (Fin 2) (Fin 2) K), sl_sq_eq_iff.mp hB⟩
  · intro hscal
    rw [isScalarMatrix_iff] at hscal
    rcases hscal with ⟨d, hd⟩
    have hd_sq : d ^ 2 = 1 := by
      have hdet := A.prop; rw [hd, Matrix.det_fin_two] at hdet; simpa [sq] using hdet
    have hd_neg : d = -1 := by
      rcases sq_eq_one_iff.mp hd_sq with rfl | rfl
      · exfalso
        rcases exists_gl_conj_eq hA with ⟨u, hu⟩
        rw [hd, one_smul, Matrix.mul_one, Units.mul_inv] at hu
        have hlam1 : lam₁ = 1 := by simpa using congrFun (congrFun hu.symm 0) 0
        exact h₁ (hlam1 ▸ IsSquare.one)
      · rfl
    let B₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -1
      | 1, 0 => 1
      | _, _ => 0
    have hB₀det : B₀.det = 1 := by rw [Matrix.det_fin_two]; simp [B₀]
    refine ⟨⟨B₀, hB₀det⟩, sl_sq_eq_iff.mpr ?_⟩
    rw [hd, hd_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₀, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over `𝔽_p`, a matrix `A ∈ SL_2(𝔽_p)` similar to `diag(lam₁, lam₂)` with
`(lam₁ / p) = (lam₂ / p) = -1` admits a square root in `SL_2(𝔽_p)` if and only if `A` is scalar.
-/
theorem exists_sq_in_SL2_zmod_of_isConj_diagonal_legendreSym_neg_one_iff_isScalar
    {p : ℕ} [Fact p.Prime] {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂]))
    (h₁ : legendreSym p (lam₁.val : ℤ) = -1)
    (h₂ : legendreSym p (lam₂.val : ℤ) = -1) :
    (∃ B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A) ↔
      IsScalarMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  exists_sq_in_SL2_of_isConj_diagonal_not_isSquare_iff_isScalar hA
    ((legendreSym_val_eq_neg_one_iff lam₁).mp h₁)
    ((legendreSym_val_eq_neg_one_iff lam₂).mp h₂)

end BothNonSquares

/-! ### 5. Matrix Algebra Isomorphism `𝔽_p[A] ≃ₐ[𝔽_p] 𝔽_{p^2}` -/

section AlgebraIsomorphism

/-- For any `2 × 2` matrix `A` over a commutative ring `R`, the subalgebra `R[A]` coincides as an
`R`-submodule with the span of `{1, A}`. -/
theorem subalgebra_toSubmodule_adjoin_singleton_fin_two
    {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Subalgebra.toSubmodule (Algebra.adjoin R ({A} : Set (Matrix (Fin 2) (Fin 2) R))) =
      Submodule.span R ({1, A} : Set (Matrix (Fin 2) (Fin 2) R)) := by
  apply le_antisymm
  · intro x hx
    change x ∈ Algebra.adjoin R ({A} : Set (Matrix (Fin 2) (Fin 2) R)) at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    rcases hx with ⟨f, rfl⟩
    change Polynomial.aeval A f ∈ Submodule.span R ({1, A} : Set (Matrix (Fin 2) (Fin 2) R))
    rw [Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases Matrix.exists_pow_eq_smul_sub_smul_one_fin_two A i with ⟨a, b, hab⟩
    rw [hab]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact (Algebra.adjoin R ({A} : Set (Matrix (Fin 2) (Fin 2) R))).one_mem
    · exact Algebra.subset_adjoin rfl

private theorem minpoly_eq_charpoly_of_irreducible_fin_two
    {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hirr : Irreducible A.charpoly) :
    minpoly K A = A.charpoly := by
  have hint : IsIntegral K A := IsIntegral.of_finite K A
  have hdvd : minpoly K A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  rcases hdvd with ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hpos : 0 < (minpoly K A).natDegree := minpoly.natDegree_pos hint
    have h0 : (minpoly K A).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hq0 : q ≠ 0 := hu.ne_zero
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hqmon : q.Monic := by
      have hlc : A.charpoly.leadingCoeff = (minpoly K A).leadingCoeff * q.leadingCoeff := by
        rw [hq, Polynomial.leadingCoeff_mul]
      rw [A.charpoly_monic.leadingCoeff, (minpoly.monic hint).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hqone : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmon hqdeg
    rw [hq, hqone, mul_one]

/-- If a `2 × 2` matrix `A` over a field `K` has irreducible characteristic polynomial, then the
subalgebra `K[A]` is `K`-algebra isomorphic to `AdjoinRoot A.charpoly`, mapping `A` to the
adjoined root (via `AdjoinRoot.liftAlgHom`). -/
noncomputable def adjoinMatrixAlgEquivAdjoinRoot
    {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hirr : Irreducible A.charpoly) :
    Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)) ≃ₐ[K] AdjoinRoot A.charpoly := by
  have : Fact (Irreducible A.charpoly) := ⟨hirr⟩
  let x : Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    ⟨A, Algebra.subset_adjoin rfl⟩
  have hroot : Polynomial.eval₂
      (Algebra.ofId K (Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))) :
        K →+* Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))) x A.charpoly = 0 := by
    change Polynomial.aeval x A.charpoly = 0
    apply Subtype.ext
    simpa [x] using Matrix.aeval_self_charpoly A
  let φ : AdjoinRoot A.charpoly →ₐ[K]
      Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)) :=
    AdjoinRoot.liftAlgHom A.charpoly
      (Algebra.ofId K (Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)))) x hroot
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : Function.Surjective φ := by
    rintro ⟨m, hm⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    rcases hm with ⟨p, rfl⟩
    refine ⟨AdjoinRoot.mk A.charpoly p, Subtype.ext ?_⟩
    have hmk : φ (AdjoinRoot.mk A.charpoly p) = Polynomial.aeval x p :=
      AdjoinRoot.liftAlgHom_mk A.charpoly
        (Algebra.ofId K (Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)))) x hroot p
    rw [hmk]
    change ((Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))).val (Polynomial.aeval x p)) =
      Polynomial.aeval A p
    rw [← AlgHom.comp_apply]
    congr 1
    ext1
    simp [x]
  exact (AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

@[simp]
theorem adjoinMatrixAlgEquivAdjoinRoot_apply_self
    {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hirr : Irreducible A.charpoly) :
    adjoinMatrixAlgEquivAdjoinRoot hirr ⟨A, Algebra.subset_adjoin rfl⟩ =
      AdjoinRoot.root A.charpoly := by
  have hroot : Polynomial.eval₂
      (Algebra.ofId K (Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))) :
        K →+* Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K)))
      ⟨A, Algebra.subset_adjoin rfl⟩ A.charpoly = 0 := by
    change Polynomial.aeval (⟨A, Algebra.subset_adjoin rfl⟩ :
      Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))) A.charpoly = 0
    apply Subtype.ext
    simpa using Matrix.aeval_self_charpoly A
  rw [adjoinMatrixAlgEquivAdjoinRoot, AlgEquiv.symm_apply_eq]
  exact (AdjoinRoot.liftAlgHom_root A.charpoly
    (Algebra.ofId K (Algebra.adjoin K ({A} : Set (Matrix (Fin 2) (Fin 2) K))))
    ⟨A, Algebra.subset_adjoin rfl⟩ hroot).symm

/-- If `A ∈ M_2(𝔽_p)` has irreducible characteristic polynomial with root `lam ∈ 𝔽_{p^2}`, then
`𝔽_p[A] ≃ₐ[𝔽_p] 𝔽_{p^2}` via a `𝔽_p`-algebra isomorphism sending `A` to `lam`. -/
noncomputable def adjoinMatrixAlgEquivGaloisField
    {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hirr : Irreducible A.charpoly) {lam : GaloisField p 2}
    (hroot : Polynomial.aeval lam A.charpoly = 0) :
    Algebra.adjoin (ZMod p) ({A} : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) ≃ₐ[ZMod p]
      GaloisField p 2 := by
  have : Fact (Irreducible A.charpoly) := ⟨hirr⟩
  let ψ : AdjoinRoot A.charpoly →ₐ[ZMod p] GaloisField p 2 :=
    AdjoinRoot.liftAlgHom A.charpoly (Algebra.ofId (ZMod p) (GaloisField p 2)) lam
      (by simpa [Polynomial.aeval_def] using hroot)
  have hinj : Function.Injective ψ := ψ.toRingHom.injective
  let hpb := AdjoinRoot.powerBasis hirr.ne_zero
  have : FiniteDimensional (ZMod p) (AdjoinRoot A.charpoly) := hpb.finite
  have hrank₁ : Module.finrank (ZMod p) (AdjoinRoot A.charpoly) = 2 := by
    rw [hpb.finrank, AdjoinRoot.powerBasis_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap)
      (hrank₁.trans (GaloisField.finrank p two_ne_zero).symm)).mp hinj
  exact (adjoinMatrixAlgEquivAdjoinRoot hirr).trans (AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩)

@[simp]
theorem adjoinMatrixAlgEquivGaloisField_apply_self
    {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hirr : Irreducible A.charpoly) {lam : GaloisField p 2}
    (hroot : Polynomial.aeval lam A.charpoly = 0) :
    adjoinMatrixAlgEquivGaloisField hirr hroot ⟨A, Algebra.subset_adjoin rfl⟩ = lam := by
  have hdef : adjoinMatrixAlgEquivGaloisField hirr hroot ⟨A, Algebra.subset_adjoin rfl⟩ =
      AdjoinRoot.liftAlgHom A.charpoly (Algebra.ofId (ZMod p) (GaloisField p 2)) lam
        (by simpa [Polynomial.aeval_def] using hroot)
        (adjoinMatrixAlgEquivAdjoinRoot hirr ⟨A, Algebra.subset_adjoin rfl⟩) := rfl
  rw [hdef, adjoinMatrixAlgEquivAdjoinRoot_apply_self, AdjoinRoot.liftAlgHom_root]

end AlgebraIsomorphism

/-! ### 6. Irreducible-Eigenvalue Square-Root Criterion via `𝔽_{p^2}` -/

section IrreducibleCriterion

private theorem mem_range_of_aeval_deg_one
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {q : K[X]} (hq : q.natDegree = 1) {lam : L} (hroot : Polynomial.aeval lam q = 0) :
    lam ∈ Set.range (algebraMap K L) := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hqeq : q = C (q.coeff 1) * X + C (q.coeff 0) := by
    have hle : q.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hq0, hq]; rfl
    simpa [add_comm] using Polynomial.eq_X_add_C_of_degree_le_one hle
  have hc1 : q.coeff 1 ≠ 0 := by rw [← hq]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  rw [hqeq] at hroot
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hroot
  have hc1L : algebraMap K L (q.coeff 1) ≠ 0 := fun h ↦
    hc1 ((algebraMap K L).injective (by rw [map_zero]; exact h))
  refine ⟨-(q.coeff 0) / q.coeff 1, ?_⟩
  rw [map_div₀, map_neg]
  exact (eq_div_of_mul_eq hc1L (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hroot)).symm

/-- If the characteristic polynomial of a `2 × 2` matrix `A` over `𝔽_p` has a root
`lam ∈ 𝔽_{p^2} \ 𝔽_p`, then `A.charpoly` is irreducible over `𝔽_p`. -/
theorem irreducible_charpoly_of_root_notMem_range
    {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {lam : GaloisField p 2}
    (hroot : Polynomial.aeval lam A.charpoly = 0)
    (hnot : lam ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2))) :
    Irreducible A.charpoly := by
  have hdeg : A.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  refine ⟨fun hunit ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega, ?_⟩
  intro g h hgh
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hg_nu, hh_nu⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hne0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hne0 (by rw [hgh, h0, mul_zero])
  have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
  have hhpos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hh_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
  have hsum : g.natDegree + h.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  rw [hgh, map_mul] at hroot
  rcases mul_eq_zero.mp hroot with hr | hr
  · exact hnot (mem_range_of_aeval_deg_one (by omega) hr)
  · exact hnot (mem_range_of_aeval_deg_one (by omega) hr)

/-- A matrix `A ∈ GL_2(𝔽_p)` whose characteristic polynomial has a root `lam ∈ 𝔽_{p^2} \ 𝔽_p`
admits a square root in `GL_2(𝔽_p)` if and only if `lam` is a square in `𝔽_{p^2}`. -/
theorem exists_sq_in_GL2_iff_isSquare_in_galoisField
    {p : ℕ} [Fact p.Prime] {A : GL (Fin 2) (ZMod p)} {lam : GaloisField p 2}
    (hroot : Polynomial.aeval lam (A : Matrix (Fin 2) (Fin 2) (ZMod p)).charpoly = 0)
    (hnot : lam ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2))) :
    (∃ B : GL (Fin 2) (ZMod p), B ^ 2 = A) ↔ IsSquare lam := by
  have hirr := irreducible_charpoly_of_root_notMem_range hroot hnot
  let e := adjoinMatrixAlgEquivGaloisField hirr hroot
  constructor
  · rintro ⟨B, hB⟩
    let M : Matrix (Fin 2) (Fin 2) (ZMod p) := (B : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hMsq : M ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) := gl_sq_eq_iff.mp hB
    have hCH : (A : Matrix (Fin 2) (Fin 2) (ZMod p)) = M.trace • M - M.det • 1 := by
      rw [← hMsq]; exact Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
    have htr : M.trace ≠ 0 := by
      intro htr0
      rw [htr0, zero_smul, zero_sub, ← neg_smul] at hCH
      have hcp : (A : Matrix (Fin 2) (Fin 2) (ZMod p)).charpoly = (X - C (-M.det)) ^ 2 := by
        rw [Matrix.charpoly_fin_two, hCH]
        have htrA : ((-M.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).trace =
            (-M.det) + (-M.det) := by rw [Matrix.trace_fin_two]; simp
        have hdetA : ((-M.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det = (-M.det) ^ 2 := by
          rw [Matrix.det_fin_two]; simp [sq]
        rw [htrA, hdetA]; simp only [map_add, map_pow]; ring
      rw [hcp, sq] at hirr
      rcases hirr.isUnit_or_isUnit rfl with hu | hu <;>
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 := Polynomial.natDegree_X_sub_C (-M.det)
        omega
    have hMexpr : M = M.trace⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (ZMod p)) + M.det • 1) := by
      rw [hCH, sub_add_cancel, inv_smul_smul₀ htr]
    have hMmem : M ∈ Algebra.adjoin (ZMod p) ({(A : Matrix (Fin 2) (Fin 2) (ZMod p))} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
      rw [hMexpr]
      exact Subalgebra.smul_mem _ (add_mem (Algebra.subset_adjoin rfl)
        (Subalgebra.smul_mem _ (one_mem _) _)) _
    let m : Algebra.adjoin (ZMod p) ({(A : Matrix (Fin 2) (Fin 2) (ZMod p))} :
        Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := ⟨M, hMmem⟩
    have hm_sq : m ^ 2 = ⟨(A : Matrix (Fin 2) (Fin 2) (ZMod p)), Algebra.subset_adjoin rfl⟩ :=
      Subtype.ext hMsq
    refine ⟨e m, ?_⟩
    rw [← sq, ← map_pow, hm_sq]
    exact (adjoinMatrixAlgEquivGaloisField_apply_self hirr hroot).symm
  · rintro ⟨μ, hμ⟩
    let b := e.symm μ
    have hb_sq : b ^ 2 = ⟨(A : Matrix (Fin 2) (Fin 2) (ZMod p)), Algebra.subset_adjoin rfl⟩ := by
      apply e.injective
      rw [map_pow, AlgEquiv.apply_symm_apply, sq, ← hμ]
      exact (adjoinMatrixAlgEquivGaloisField_apply_self hirr hroot).symm
    have hBmat : (b : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 =
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      simpa [sq] using congrArg Subtype.val hb_sq
    exact ⟨Matrix.nonsingInvUnit (b : Matrix (Fin 2) (Fin 2) (ZMod p))
      (isUnit_det_of_sq_eq_gl hBmat), gl_sq_eq_iff.mpr hBmat⟩

end IrreducibleCriterion

/-! ### 7. Distinct-Eigenvalue Diagonalizable Square-Root Criteria -/

section DistinctDiagonal

/-- A matrix `A ∈ GL_2(𝔽_p)` similar to `diag(lam₁, lam₂)` with `lam₁ ≠ lam₂` has a square root
in `GL_2(𝔽_p)` if and only if both eigenvalues satisfy `(lam₁ / p) = 1` and `(lam₂ / p) = 1`. -/
theorem exists_sq_in_GL2_of_isConj_diagonal_ne_iff
    {p : ℕ} [Fact p.Prime] {A : GL (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂]))
    (hne : lam₁ ≠ lam₂) :
    (∃ B : GL (Fin 2) (ZMod p), B ^ 2 = A) ↔
      legendreSym p (lam₁.val : ℤ) = 1 ∧ legendreSym p (lam₂.val : ℤ) = 1 := by
  have hprod_ne : lam₁ * lam₂ ≠ 0 := by
    have hunit : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit A.det
    rw [det_eq_of_isConj hA, Matrix.det_diagonal, Fin.prod_univ_two] at hunit
    exact hunit.ne_zero
  constructor
  · intro hex
    rcases legendreSym_val_eq_one_or_neg_one (left_ne_zero_of_mul hprod_ne) with h1 | h1 <;>
      rcases legendreSym_val_eq_one_or_neg_one (right_ne_zero_of_mul hprod_ne) with h2 | h2
    · exact ⟨h1, h2⟩
    · exact (not_exists_sq_in_GL2_of_legendreSym_neg_one_one
        (hA.trans (isConj_diagonal_swap lam₁ lam₂)) h2 h1 hex).elim
    · exact (not_exists_sq_in_GL2_of_legendreSym_neg_one_one hA h1 h2 hex).elim
    · exfalso
      have hscalA := (exists_sq_in_GL2_of_isConj_diagonal_not_isSquare_iff_isScalar hA
        ((legendreSym_val_eq_neg_one_iff lam₁).mp h1)
        ((legendreSym_val_eq_neg_one_iff lam₂).mp h2)).mp hex
      have hscalD := isScalarMatrix_of_isConj hA hscalA
      rw [isScalarMatrix_iff_entries] at hscalD
      exact hne (by simpa using hscalD.1)
  · rintro ⟨h1, h2⟩
    rcases ((legendreSym_val_eq_one_iff lam₁).mp h1).2 with ⟨μ₁, hμ₁⟩
    rcases ((legendreSym_val_eq_one_iff lam₂).mp h2).2 with ⟨μ₂, hμ₂⟩
    rcases exists_gl_conj_eq hA with ⟨u, hu⟩
    let D₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.diagonal ![μ₁, μ₂]
    have hD₀sq : D₀ ^ 2 = Matrix.diagonal ![lam₁, lam₂] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D₀, sq, Matrix.mul_apply, Fin.sum_univ_two, hμ₁, hμ₂]
    let Bmat := ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * D₀ *
      (u : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hBsq : Bmat ^ 2 = (A : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      have hc : Bmat ^ 2 = ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          D₀ ^ 2 * (u : Matrix (Fin 2) (Fin 2) (ZMod p)) := by simpa [Bmat] using conj_sq u⁻¹ D₀
      rw [hc, hD₀sq]; exact conj_inv_eq hu
    exact ⟨Matrix.nonsingInvUnit Bmat (isUnit_det_of_sq_eq_gl hBsq), gl_sq_eq_iff.mpr hBsq⟩

/-- A matrix `A ∈ SL_2(𝔽_p)` similar to `diag(lam₁, lam₂)` with `lam₁ ≠ lam₂` has a square root
in `SL_2(𝔽_p)` if and only if both eigenvalues satisfy `(lam₁ / p) = 1` and `(lam₂ / p) = 1`. -/
theorem exists_sq_in_SL2_of_isConj_diagonal_ne_iff
    {p : ℕ} [Fact p.Prime] {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} {lam₁ lam₂ : ZMod p}
    (hA : IsConj (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix.diagonal ![lam₁, lam₂]))
    (hne : lam₁ ≠ lam₂) :
    (∃ B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), B ^ 2 = A) ↔
      legendreSym p (lam₁.val : ℤ) = 1 ∧ legendreSym p (lam₂.val : ℤ) = 1 := by
  constructor
  · rintro ⟨B, hB⟩
    exact (exists_sq_in_GL2_of_isConj_diagonal_ne_iff (A := A.toGL) hA hne).mp
      ⟨B.toGL, by rw [← map_pow, hB]⟩
  · rintro ⟨h1, h2⟩
    rcases ((legendreSym_val_eq_one_iff lam₁).mp h1).2 with ⟨μ₁, hμ₁⟩
    rcases ((legendreSym_val_eq_one_iff lam₂).mp h2).2 with ⟨μ₂, hμ₂⟩
    have hprod : lam₁ * lam₂ = 1 := by
      have hdet := det_eq_of_isConj hA
      rw [A.prop, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
      exact hdet.symm
    have hμprod_sq : (μ₁ * μ₂) ^ 2 = 1 := by
      calc (μ₁ * μ₂) ^ 2 = (μ₁ * μ₁) * (μ₂ * μ₂) := by ring
        _ = lam₁ * lam₂ := by rw [← hμ₁, ← hμ₂]
        _ = 1 := hprod
    let μ₂' : ZMod p := if μ₁ * μ₂ = 1 then μ₂ else -μ₂
    have hμ₂'sq : μ₂' * μ₂' = lam₂ := by
      by_cases h : μ₁ * μ₂ = 1 <;> simp [μ₂', h, hμ₂]
    have hμprod : μ₁ * μ₂' = 1 := by
      by_cases h1eq : μ₁ * μ₂ = 1
      · simp [μ₂', h1eq]
      · have hneg : μ₁ * μ₂ = -1 := (sq_eq_one_iff.mp hμprod_sq).resolve_left h1eq
        have hμ₂' : μ₂' = -μ₂ := ite_eq_right_iff.mpr fun h ↦ (h1eq h).elim
        rw [hμ₂', mul_neg, hneg, neg_neg]
    rcases exists_gl_conj_eq hA with ⟨u, hu⟩
    let D₀ : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.diagonal ![μ₁, μ₂']
    have hD₀sq : D₀ ^ 2 = Matrix.diagonal ![lam₁, lam₂] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D₀, sq, Matrix.mul_apply, Fin.sum_univ_two, hμ₁, hμ₂'sq]
    let Bmat := ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * D₀ *
      (u : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hBdet : Bmat.det = 1 := by
      have hconj : Bmat.det = D₀.det := by simpa [Bmat] using det_conj_gl u⁻¹ D₀
      rw [hconj, Matrix.det_diagonal, Fin.prod_univ_two]
      exact hμprod
    refine ⟨⟨Bmat, hBdet⟩, sl_sq_eq_iff.mpr ?_⟩
    have hc : Bmat ^ 2 = ((u⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        D₀ ^ 2 * (u : Matrix (Fin 2) (Fin 2) (ZMod p)) := by simpa [Bmat] using conj_sq u⁻¹ D₀
    rw [hc, hD₀sq]
    exact conj_inv_eq hu

end DistinctDiagonal

end Papers.arxiv_2307_13873
