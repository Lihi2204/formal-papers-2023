module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasha Ephremidze, Ilya Spitkovsky, "Random
   Generator of Orthogonal Matrices in Finite Fields", arXiv:2305.08167 (v1),
   https://arxiv.org/abs/2305.08167. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2305_08167.LaurentPrelims
public import Papers.arxiv_2305_08167.ParaunitaryCirculant
public import Papers.arxiv_2305_08167.SystemReduction
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection

import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2305_08167.FilterBankReconstruction
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc

/-!
# Section 5 Computations, Symmetric `N = 1` Reflections, and `|O(4, 5)|`

This module formalizes Section 5 of `arXiv:2305.08167v1`: arbitrary-scalar evaluation of `U(t)`,
the general `N = 1` Householder characterization and symmetry proof, the three concrete `7 × 7`
matrices over `GF(97)`, the exact order `|O(4, 5)| = 28800` and `14400 / 14400` determinant split,
fixed-`N` determinant parity, and left/right alternating-group invariance.

## Main declarations

1. **Polynomial specialization at `t ∈ R`**: `evalMatrixPolyAt`,
   `det_evalMatrixPolyAt_eq_pow`, `det_evalMatrixPolyAt_sec3MatrixPoly`.
2. **Degree `N = 1` Householder characterization and symmetry**: `sec3DegOneVec`,
   `det_deltaSec3_degOne`, `householderLaurent`, `sec3MatrixPoly_degOne_eq`,
   `evalMatrixNegOne_sec3MatrixPoly_degOne`, `evalMatrixNegOne_sec3MatrixPoly_degOne_field`,
   `evalMatrixNegOne_sec3MatrixPoly_degOne_symm`.
3. **Concrete `7 × 7` matrices over `GF(97)`**: `z97Gamma1`, `z97Gamma2`, `z97Gamma3`,
   `z97Mat1`, `z97Mat2`, `z97Mat3`, `sec5_zmod97_examples`.
4. **Cardinality of `O(4, 5)`, determinant parity, and `A_n` invariance**:
   `nat_card_orthogonalGroup_succ`, `card_orthogonalGroup_fin_four_zmod5`,
   `card_orthogonalGroup_det_one_fin_four_zmod5`,
   `card_orthogonalGroup_det_neg_one_fin_four_zmod5`,
   `det_evalMatrixNegOne_sec3MatrixPoly_even`, `det_evalMatrixNegOne_sec3MatrixPoly_odd`,
   `permMatrix_mul_mem_orthogonalGroup_of_mem`, `det_permMatrix_mul_eq_of_mem_alternatingGroup`.

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 2 (`\label{pt}`): `evalMatrixPolyAt`.
  * Section 5 (`N = 1` symmetry observation): `sec3MatrixPoly_degOne_eq`,
    `evalMatrixNegOne_sec3MatrixPoly_degOne_field`,
    `evalMatrixNegOne_sec3MatrixPoly_degOne_symm`.
  * Section 5 (three `7 × 7` matrices over `ZMod 97`): `sec5_zmod97_examples`.
  * Section 5 (`|O(4, 5)| = 28800`, `14400/14400` determinant split, fixed-`N` parity, and
    left/right even permutations): `card_orthogonalGroup_fin_four_zmod5`,
    `card_orthogonalGroup_det_one_fin_four_zmod5`,
    `card_orthogonalGroup_det_neg_one_fin_four_zmod5`,
    `det_evalMatrixNegOne_sec3MatrixPoly_even`, `det_evalMatrixNegOne_sec3MatrixPoly_odd`,
    `permMatrix_mul_mem_orthogonalGroup_of_mem`, `det_permMatrix_mul_eq_of_mem_alternatingGroup`.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

/-! ### 1. Polynomial evaluation of `U(t)` at arbitrary `a ∈ R` and `det U(a) = a^N` -/

section PolyEval

/-- Evaluate a polynomial matrix `U(t)` (viewed via `trunc` when entries lie in `P⁺`) at an
arbitrary scalar `a : R`. -/
noncomputable def evalMatrixPolyAt {α β R : Type*} [CommRing R] (a : R)
    (U : Matrix α β (R[T;T⁻¹])) : Matrix α β R :=
  U.map fun p ↦ p.trunc.eval a

/-- Unfolding characterization of `evalMatrixPolyAt`. -/
theorem evalMatrixPolyAt_def {α β R : Type*} [CommRing R] (a : R)
    (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixPolyAt a U = U.map fun p ↦ p.trunc.eval a :=
  rfl

/-- Entrywise evaluation of `evalMatrixPolyAt`. -/
@[simp, grind =]
theorem evalMatrixPolyAt_apply {α β R : Type*} [CommRing R] (a : R)
    (U : Matrix α β (R[T;T⁻¹])) (i : α) (j : β) :
    evalMatrixPolyAt a U i j = (U i j).trunc.eval a :=
  rfl

/-- For `U` with entries in `P⁺`, evaluating at `a = 1` agrees with `evalMatrixOne U`. -/
theorem evalMatrixPolyAt_one {α β R : Type*} [CommRing R] {U : Matrix α β (R[T;T⁻¹])}
    (hU : ∀ i j, IsLaurentNonneg (U i j)) :
    evalMatrixPolyAt 1 U = evalMatrixOne U := by
  ext i j
  rw [evalMatrixPolyAt_apply, evalMatrixOne_apply, evalOne_trunc_eq (hU i j)]

/-- For `U` with entries in `P⁺`, evaluating at `a = -1` agrees with `evalMatrixNegOne U`. -/
theorem evalMatrixPolyAt_neg_one {α β R : Type*} [CommRing R] {U : Matrix α β (R[T;T⁻¹])}
    (hU : ∀ i j, IsLaurentNonneg (U i j)) :
    evalMatrixPolyAt (-1) U = evalMatrixNegOne U := by
  ext i j
  rw [evalMatrixPolyAt_apply, evalMatrixNegOne_apply, ← evalNegOne_toLaurent,
    toLaurent_trunc_eq_of_isLaurentNonneg (hU i j)]

/-- For any polynomial matrix `U` with entries in `P⁺` and `det U = T N`, the specialized matrix
`evalMatrixPolyAt a U` has determinant `a ^ N` for every `a : R`. -/
theorem det_evalMatrixPolyAt_eq_pow {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {N : ℕ} {U : Matrix α α (R[T;T⁻¹])} (hU : ∀ i j, IsLaurentNonneg (U i j))
    (hdet : U.det = LaurentPolynomial.T (N : ℤ)) (a : R) :
    (evalMatrixPolyAt a U).det = a ^ N := by
  let P : Matrix α α (Polynomial R) := U.map LaurentPolynomial.trunc
  have hPU : P.map Polynomial.toLaurent = U := by
    refine Matrix.ext fun i j ↦ ?_
    exact toLaurent_trunc_eq_of_isLaurentNonneg (hU i j)
  have hPdet : P.det = Polynomial.X ^ N := by
    apply Polynomial.toLaurent_injective
    have hmap := (RingHom.map_det (Polynomial.toLaurent : Polynomial R →+* R[T;T⁻¹]) P).symm
    change (P.map Polynomial.toLaurent).det = P.det.toLaurent at hmap
    rw [hPU, hdet] at hmap
    rw [← hmap, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
  have heval_eq : evalMatrixPolyAt a U = P.map (Polynomial.evalRingHom a) := by
    ext i j
    simp [P]
  have hmap := (RingHom.map_det (Polynomial.evalRingHom a) P).symm
  change (P.map (Polynomial.evalRingHom a)).det = (Polynomial.evalRingHom a) P.det at hmap
  rw [heval_eq, hmap, hPdet, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]

/-- For `U = sec3MatrixPoly γ`, evaluating at any scalar `a : R` yields determinant `a ^ N`. -/
theorem det_evalMatrixPolyAt_sec3MatrixPoly {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) (a : R) :
    (evalMatrixPolyAt a (sec3MatrixPoly γ)).det = a ^ N :=
  have hthm := sec3MatrixPoly_theorem hdet
  det_evalMatrixPolyAt_eq_pow (fun i j ↦ (hthm.1 i j).isLaurentNonneg) hthm.2.2.2.2.1 a

end PolyEval

/-! ### 2. Degree `N = 1` Householder characterization and symmetry -/

section DegreeOneHouseholder

/-- Coefficient vector `v = (γ₁₁, …, γ_{n-1,1}, 1)^T` associated to an `N = 1` generator
tuple `γ : Fin (n - 1) → Fin 1 → R`. -/
def sec3DegOneVec {n : ℕ} {R : Type*} [One R]
    (γ : Fin (n - 1) → Fin 1 → R) : Fin n → R :=
  fun a ↦ if h : a.1 < n - 1 then γ ⟨a.1, h⟩ 0 else 1

/-- Unfolding characterization of `sec3DegOneVec`. -/
theorem sec3DegOneVec_def {n : ℕ} {R : Type*} [One R]
    (γ : Fin (n - 1) → Fin 1 → R) :
    sec3DegOneVec γ = fun (a : Fin n) ↦ if h : a.1 < n - 1 then γ ⟨a.1, h⟩ 0 else 1 :=
  rfl

@[simp]
theorem sec3DegOneVec_castPred {n : ℕ} {R : Type*} [One R]
    (γ : Fin (n - 1) → Fin 1 → R) (i : Fin (n - 1)) :
    sec3DegOneVec γ (castPredFin i) = γ i 0 := by
  simp [sec3DegOneVec_def, i.isLt]

@[simp]
theorem sec3DegOneVec_lastIdx {n : ℕ} [NeZero n] {R : Type*} [One R]
    (γ : Fin (n - 1) → Fin 1 → R) :
    sec3DegOneVec γ (lastIdx n) = 1 := by
  simp [sec3DegOneVec_def]

/-- Self dot product of `sec3DegOneVec γ`: `v ⬝ᵥ v = 1 + ∑ i, γ_{i,0}^2`. -/
theorem dotProduct_sec3DegOneVec {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (γ : Fin (n - 1) → Fin 1 → R) :
    sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ = (∑ i : Fin (n - 1), γ i 0 ^ 2) + 1 := by
  rw [dotProduct, sum_fin_eq_sum_castPred_add_last]
  simp only [sec3DegOneVec_castPred, sec3DegOneVec_lastIdx, ← sq, one_pow]

private lemma diffDInv_mul_hankelSec3_degOne_sq {R : Type*} [CommRing R] (g : R) :
    (diffDInv 1 * hankelSec3 (fun _ : Fin 1 ↦ g)) ^ 2 =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 ∧ c = 0 then g ^ 2 else if r = 1 ∧ c = 0 then -(g ^ 2) else 0 := by
  have hM : diffDInv 1 * hankelSec3 (fun _ : Fin 1 ↦ g) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 ∧ c = 0 then -g else if r = 1 ∧ c = 0 then g else 0 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two, diffDInv_def, hankelSec3_def]
    fin_cases r <;> fin_cases c <;> simp
  rw [pow_two, hM]
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;> simp [sq]

/-- For `N = 1`, `det (deltaSec3 γ)` equals the Euclidean norm square `v ⬝ᵥ v` of
`v = sec3DegOneVec γ`. -/
theorem det_deltaSec3_degOne {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (γ : Fin (n - 1) → Fin 1 → R) :
    (deltaSec3 γ).det = sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ := by
  let s : R := ∑ i : Fin (n - 1), γ i 0 ^ 2
  have hmat : deltaSec3 γ = Matrix.of fun r c : Fin 2 ↦
      if r = 0 ∧ c = 0 then s + 1
      else if r = 1 ∧ c = 0 then -s
      else if r = 1 ∧ c = 1 then 1
      else 0 := by
    rw [deltaSec3_def]
    have hgam : ∀ i : Fin (n - 1), hankelSec3 (γ i) = hankelSec3 (fun _ : Fin 1 ↦ γ i 0) :=
      fun i ↦ congrArg hankelSec3 (funext fun k ↦ by rw [Fin.eq_zero k])
    have hsum_eq :
        ∑ i : Fin (n - 1), (diffDInv 1 * hankelSec3 (γ i)) ^ 2 =
          ∑ i : Fin (n - 1), Matrix.of fun r c : Fin 2 ↦
            if r = 0 ∧ c = 0 then γ i 0 ^ 2
            else if r = 1 ∧ c = 0 then -(γ i 0 ^ 2) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hgam i, diffDInv_mul_hankelSec3_degOne_sq]
    rw [hsum_eq]
    ext r c
    rw [Matrix.add_apply, Matrix.sum_apply]
    fin_cases r <;> fin_cases c <;> simp [s, Finset.sum_neg_distrib]
  rw [hmat, Matrix.det_fin_two, dotProduct_sec3DegOneVec]
  simp [s]

/-- Rank-one Householder polynomial matrix `I_n + (t - 1) c v vᵀ` over `R[T;T⁻¹]`. -/
noncomputable def householderLaurent {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) (c : R) :
    Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
  (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) +
    ((LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c) •
      (Matrix.vecMulVec v v).map LaurentPolynomial.C

/-- Unfolding characterization of `householderLaurent`. -/
theorem householderLaurent_def {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) (c : R) :
    householderLaurent v c =
      (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) +
        ((LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c) •
          (Matrix.vecMulVec v v).map LaurentPolynomial.C :=
  rfl

/-- Entrywise evaluation of `householderLaurent`. -/
@[simp, grind =]
theorem householderLaurent_apply {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) (c : R)
    (i j : Fin n) :
    householderLaurent v c i j =
      (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) i j +
        ((LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c) *
          LaurentPolynomial.C (v i * v j) := by
  simp [householderLaurent_def, Matrix.vecMulVec_apply]

private lemma vecMulVec_map_C_mul_self {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) :
    ((Matrix.vecMulVec v v).map LaurentPolynomial.C) *
        ((Matrix.vecMulVec v v).map LaurentPolynomial.C) =
      LaurentPolynomial.C (v ⬝ᵥ v) • ((Matrix.vecMulVec v v).map LaurentPolynomial.C) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  simp only [Matrix.map_apply, Matrix.vecMulVec_apply, dotProduct, map_sum, map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma isParaunitary_householderLaurent {n : ℕ} {R : Type*} [CommRing R]
    {v : Fin n → R} {c : R} (hc : c * (v ⬝ᵥ v) = 1) :
    IsParaunitary (householderLaurent v c) := by
  let Q : Matrix (Fin n) (Fin n) (R[T;T⁻¹]) := (Matrix.vecMulVec v v).map LaurentPolynomial.C
  let α : R[T;T⁻¹] := (LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c
  let β : R[T;T⁻¹] := (LaurentPolynomial.T (-1 : ℤ) - 1) * LaurentPolynomial.C c
  have hQ_pc : paraConj Q = Q := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Q, paraConj_apply, Matrix.vecMulVec_apply, mul_comm]
  have hUH : householderLaurent v c = 1 + α • Q := rfl
  have hUH_pc : paraConj (householderLaurent v c) = 1 + β • Q := by
    rw [hUH, paraConj_add, paraConj_one]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    simp only [paraConj_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub, map_one,
      LaurentPolynomial.invert_T, LaurentPolynomial.invert_C, β, α]
    have hQij : LaurentPolynomial.invert (Q j i) = Q i j := by
      rw [← paraConj_apply, hQ_pc]
    rw [hQij]
  have hQQ : Q * Q = LaurentPolynomial.C (v ⬝ᵥ v) • Q := vecMulVec_map_C_mul_self v
  have hcd : LaurentPolynomial.C c * LaurentPolynomial.C (v ⬝ᵥ v) = (1 : R[T;T⁻¹]) := by
    rw [← map_mul, hc, map_one]
  have hTmul : (LaurentPolynomial.T (1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (-1 : ℤ) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hcoeff : α + β + α * β * LaurentPolynomial.C (v ⬝ᵥ v) = 0 := by
    dsimp only [α, β]
    calc
      (LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c +
          (LaurentPolynomial.T (-1 : ℤ) - 1) * LaurentPolynomial.C c +
          (LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c *
            ((LaurentPolynomial.T (-1 : ℤ) - 1) * LaurentPolynomial.C c) *
            LaurentPolynomial.C (v ⬝ᵥ v)
          = LaurentPolynomial.C c *
              ((LaurentPolynomial.T (1 : ℤ) - 1) + (LaurentPolynomial.T (-1 : ℤ) - 1) +
                (LaurentPolynomial.T (1 : ℤ) - 1) * (LaurentPolynomial.T (-1 : ℤ) - 1) *
                  (LaurentPolynomial.C c * LaurentPolynomial.C (v ⬝ᵥ v))) := by ring
      _ = LaurentPolynomial.C c *
              ((LaurentPolynomial.T (1 : ℤ) - 1) + (LaurentPolynomial.T (-1 : ℤ) - 1) +
                (LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) -
                  LaurentPolynomial.T (1 : ℤ) - LaurentPolynomial.T (-1 : ℤ) + 1)) := by
            rw [hcd, mul_one]
            ring
      _ = 0 := by rw [hTmul]; ring
  rw [isParaunitary_iff, hUH_pc, hUH]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hQQ,
    smul_smul]
  have hring : α • Q + (β • Q + (β * (α * LaurentPolynomial.C (v ⬝ᵥ v))) • Q) = 0 := by
    rw [← add_smul, ← add_smul]
    have h0 : α + (β + β * (α * LaurentPolynomial.C (v ⬝ᵥ v))) = 0 := by
      simpa [add_assoc, mul_assoc, mul_left_comm] using hcoeff
    rw [h0, zero_smul]
  rw [add_assoc, hring, add_zero]

private lemma det_householderLaurent {n : ℕ} {R : Type*} [CommRing R]
    {v : Fin n → R} {c : R} (hc : c * (v ⬝ᵥ v) = 1) :
    (householderLaurent v c).det = LaurentPolynomial.T (1 : ℤ) := by
  let k : R[T;T⁻¹] := (1 - LaurentPolynomial.T (1 : ℤ)) * LaurentPolynomial.C c
  let cv : Fin n → R[T;T⁻¹] := LaurentPolynomial.C ∘ v
  have heq : householderLaurent v c = 1 - Matrix.vecMulVec (k • cv) cv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [householderLaurent_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [k, cv, Function.comp_apply, map_mul]
    ring
  rw [heq, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, smul_eq_mul]
  have hdot : cv ⬝ᵥ cv = LaurentPolynomial.C (v ⬝ᵥ v) := by
    simpa [cv] using (RingHom.map_dotProduct (LaurentPolynomial.C : R →+* R[T;T⁻¹]) v v).symm
  rw [hdot]
  dsimp only [k]
  rw [mul_assoc, ← map_mul, hc, map_one, mul_one]
  ring

private lemma isPolyDegLe_householderLaurent {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (c : R) (r col : Fin n) :
    IsPolyDegLe 1 (householderLaurent v c r col) := by
  rw [householderLaurent_apply]
  have h10 : IsPolyDegLe 1 ((1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) r col) := by
    by_cases h : r = col <;> simp [Matrix.one_apply, h]
  have hterm : ((LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c) *
      LaurentPolynomial.C (v r * v col) =
      LaurentPolynomial.C (c * (v r * v col)) * LaurentPolynomial.T (1 : ℤ) -
        LaurentPolynomial.C (c * (v r * v col)) := by
    simp only [map_mul]
    ring
  rw [hterm]
  exact h10.add ((isPolyDegLe_C_mul_T_natCast (le_refl 1) _).sub (isPolyDegLe_C 1 _))

private lemma isLaurentNonneg_householderLaurent_criterion {n : ℕ} [NeZero n] {R : Type*}
    [CommRing R] {γ : Fin (n - 1) → Fin 1 → R} {c : R}
    (hc : c * (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ) = 1) (i j : Fin n) :
    IsLaurentNonneg
      ((genMatrix (fun a ↦ genLaurent (γ a)) *
        (diagShiftMatrix n 1 (R := R) * householderLaurent (sec3DegOneVec γ) c)) i j) := by
  let v := sec3DegOneVec γ
  let ζ := fun a ↦ genLaurent (γ a)
  have hDcast : ∀ a : Fin (n - 1),
      (diagShiftMatrix n 1 (R := R) * householderLaurent v c) (castPredFin a) j =
        householderLaurent v c (castPredFin a) j := fun a ↦ by
    rw [diagShiftMatrix_def, Matrix.diagonal_mul, ite_eq_right (castPredFin_ne_lastIdx a), one_mul]
  have hDlast :
      (diagShiftMatrix n 1 (R := R) * householderLaurent v c) (lastIdx n) j =
        LaurentPolynomial.T (-1 : ℤ) * householderLaurent v c (lastIdx n) j := by
    rw [diagShiftMatrix_def, Matrix.diagonal_mul, ite_eq_left rfl]
    simp
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
    have hsum : ∑ a : Fin (n - 1),
        genMatrix ζ (castPredFin i₀) (castPredFin a) *
          (diagShiftMatrix n 1 (R := R) * householderLaurent v c) (castPredFin a) j =
          householderLaurent v c (castPredFin i₀) j := by
      rw [Finset.sum_eq_single i₀]
      · rw [genMatrix_apply_self, one_mul, hDcast i₀]
      · intro a _ hai
        rw [genMatrix_apply_of_ne_last_of_ne _ (castPredFin_ne_lastIdx i₀)
          (fun h ↦ hai (castPredFin_injective n h).symm), zero_mul]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    rw [hsum, genMatrix_apply_of_ne_last_of_ne _ (castPredFin_ne_lastIdx i₀)
      (castPredFin_ne_lastIdx i₀), zero_mul, add_zero]
    exact (isPolyDegLe_householderLaurent v c (castPredFin i₀) j).isLaurentNonneg
  · have hζ : ∀ a : Fin (n - 1),
        ζ a = LaurentPolynomial.C (v (castPredFin a)) * LaurentPolynomial.T (-1 : ℤ) := fun a ↦ by
      dsimp only [ζ]
      rw [genLaurent_def, Fin.sum_univ_one]
      simp [v]
    have hTmul : (LaurentPolynomial.T (-1 : ℤ) : R[T;T⁻¹]) * LaurentPolynomial.T (1 : ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have hcd : LaurentPolynomial.C c * LaurentPolynomial.C (v ⬝ᵥ v) = (1 : R[T;T⁻¹]) := by
      rw [← map_mul, hc, map_one]
    let α : R[T;T⁻¹] := (LaurentPolynomial.T (1 : ℤ) - 1) * LaurentPolynomial.C c
    have hid : (∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
          LaurentPolynomial.T (-1 : ℤ) * (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹]))
            (castPredFin a) j) +
          LaurentPolynomial.T (-1 : ℤ) *
            (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) (lastIdx n) j =
        LaurentPolynomial.C (v j) * LaurentPolynomial.T (-1 : ℤ) := by
      rcases eq_castPredFin_or_eq_lastIdx j with ⟨j₀, rfl⟩ | rfl
      · rw [Finset.sum_eq_single j₀]
        · simp only [Matrix.one_apply_eq, mul_one, Matrix.one_apply_ne (lastIdx_ne_castPredFin j₀),
            mul_zero, add_zero]
        · intro a _ haj
          rw [Matrix.one_apply_ne (fun h ↦ haj (castPredFin_injective n h)), mul_zero]
        · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
      · have h0 : ∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
            LaurentPolynomial.T (-1 : ℤ) * (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹]))
              (castPredFin a) (lastIdx n) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            rw [Matrix.one_apply_ne (castPredFin_ne_lastIdx a), mul_zero]
        rw [h0, zero_add, Matrix.one_apply_eq, mul_one]
        simp [v]
    have hrank :
        (∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
            LaurentPolynomial.T (-1 : ℤ) * (α * LaurentPolynomial.C (v (castPredFin a) * v j))) +
          LaurentPolynomial.T (-1 : ℤ) * (α * LaurentPolynomial.C (v (lastIdx n) * v j)) =
        LaurentPolynomial.C (v j) * (1 - LaurentPolynomial.T (-1 : ℤ)) := by
      have hterm : ∀ a : Fin (n - 1),
          LaurentPolynomial.C (v (castPredFin a)) * LaurentPolynomial.T (-1 : ℤ) *
              (α * LaurentPolynomial.C (v (castPredFin a) * v j)) =
            LaurentPolynomial.C (v j) * LaurentPolynomial.T (-1 : ℤ) * α *
              LaurentPolynomial.C (v (castPredFin a) * v (castPredFin a)) := fun a ↦ by
        rw [map_mul, map_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← map_sum]
      have hlast_term : LaurentPolynomial.T (-1 : ℤ) *
            (α * LaurentPolynomial.C (v (lastIdx n) * v j)) =
          LaurentPolynomial.C (v j) * LaurentPolynomial.T (-1 : ℤ) * α *
            LaurentPolynomial.C (v (lastIdx n) * v (lastIdx n)) := by
        have hvlast : v (lastIdx n) = 1 := sec3DegOneVec_lastIdx γ
        rw [hvlast, one_mul, mul_one, map_one, mul_one]
        ring
      rw [hlast_term, ← mul_add, ← map_add]
      have hdot : (∑ a : Fin (n - 1), v (castPredFin a) * v (castPredFin a)) +
          v (lastIdx n) * v (lastIdx n) = v ⬝ᵥ v := by
        rw [dotProduct, sum_fin_eq_sum_castPred_add_last n]
      rw [hdot]
      calc
        LaurentPolynomial.C (v j) * LaurentPolynomial.T (-1 : ℤ) * α * LaurentPolynomial.C (v ⬝ᵥ v)
            = LaurentPolynomial.C (v j) *
                (LaurentPolynomial.T (-1 : ℤ) * (LaurentPolynomial.T (1 : ℤ) - 1)) *
                (LaurentPolynomial.C c * LaurentPolynomial.C (v ⬝ᵥ v)) := by
              dsimp only [α]
              ring
        _ = LaurentPolynomial.C (v j) * (1 - LaurentPolynomial.T (-1 : ℤ)) := by
              rw [hcd, mul_one, mul_sub, hTmul, mul_one]
    have hfull : (genMatrix ζ * (diagShiftMatrix n 1 (R := R) * householderLaurent v c))
        (lastIdx n) j = LaurentPolynomial.C (v j) := by
      rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
      simp_rw [genMatrix_apply_last_castPred, genMatrix_apply_self, one_mul, hDcast, hDlast, hζ]
      have hU_eq : ∀ r, householderLaurent v c r j =
          (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) r j + α * LaurentPolynomial.C (v r * v j) :=
        fun r ↦ householderLaurent_apply v c r j
      simp_rw [hU_eq, mul_add, Finset.sum_add_distrib]
      calc
        (∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
              LaurentPolynomial.T (-1 : ℤ) * (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹]))
                (castPredFin a) j) +
            ∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
              LaurentPolynomial.T (-1 : ℤ) * (α * LaurentPolynomial.C (v (castPredFin a) * v j)) +
            (LaurentPolynomial.T (-1 : ℤ) * (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) (lastIdx n) j +
              LaurentPolynomial.T (-1 : ℤ) * (α * LaurentPolynomial.C (v (lastIdx n) * v j)))
            = ((∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
                  LaurentPolynomial.T (-1 : ℤ) * (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹]))
                    (castPredFin a) j) +
                LaurentPolynomial.T (-1 : ℤ) *
                  (1 : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) (lastIdx n) j) +
              ((∑ a : Fin (n - 1), LaurentPolynomial.C (v (castPredFin a)) *
                  LaurentPolynomial.T (-1 : ℤ) *
                    (α * LaurentPolynomial.C (v (castPredFin a) * v j))) +
                LaurentPolynomial.T (-1 : ℤ) * (α * LaurentPolynomial.C (v (lastIdx n) * v j))) :=
              by ring
        _ = LaurentPolynomial.C (v j) * LaurentPolynomial.T (-1 : ℤ) +
              LaurentPolynomial.C (v j) * (1 - LaurentPolynomial.T (-1 : ℤ)) := by
              rw [hid, hrank]
        _ = LaurentPolynomial.C (v j) := by ring
    rw [hfull]
    exact isLaurentNonneg_C (v j)

/-- **Section 5 `N = 1` Householder characterization**: over any commutative ring `R`, when
`c * (v ⬝ᵥ v) = 1` (equivalently `IsUnit (deltaSec3 γ).det`), `sec3MatrixPoly (N := 1) γ`
coincides with `householderLaurent v c = I_n + (t - 1) c v vᵀ`. -/
theorem sec3MatrixPoly_degOne_eq {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin 1 → R} {c : R}
    (hc : c * (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ) = 1) :
    sec3MatrixPoly γ = householderLaurent (sec3DegOneVec γ) c := by
  have hunit : IsUnit (deltaSec3 γ).det := by
    rw [det_deltaSec3_degOne]
    exact isUnit_iff_exists_inv'.mpr ⟨c, hc⟩
  have hthm := sec3MatrixPoly_theorem hunit
  have hUdeg : ∀ i j, IsPolyDegLe 1 (householderLaurent (sec3DegOneVec γ) c i j) :=
    isPolyDegLe_householderLaurent (sec3DegOneVec γ) c
  have hUev : evalMatrixOne (householderLaurent (sec3DegOneVec γ) c) = 1 := by
    ext i j
    simp [evalMatrixOne_apply, householderLaurent_apply, Matrix.one_apply]
  have hUpara : IsParaunitary (householderLaurent (sec3DegOneVec γ) c) :=
    isParaunitary_householderLaurent hc
  have hUdet : (householderLaurent (sec3DegOneVec γ) c).det = LaurentPolynomial.T (1 : ℤ) :=
    det_householderLaurent hc
  have hUpos : ∀ i j, IsLaurentNonneg
      ((genMatrix (fun a ↦ genLaurent (γ a)) *
        (diagShiftMatrix n 1 (R := R) * householderLaurent (sec3DegOneVec γ) c)) i j) :=
    isLaurentNonneg_householderLaurent_criterion hc
  exact (hthm.2.2.2.2.2.2.2 (householderLaurent (sec3DegOneVec γ) c)
    hUdeg hUpos hUev hUpara hUdet).symm

/-- For `N = 1`, `W₀ = U(-1)` equals the Householder reflection matrix
`TauCeti.reflectionMatrix (sec3DegOneVec γ) (2 * c)`. -/
theorem evalMatrixNegOne_sec3MatrixPoly_degOne {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin 1 → R} {c : R}
    (hc : c * (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ) = 1) :
    evalMatrixNegOne (sec3MatrixPoly γ) =
      TauCeti.reflectionMatrix (sec3DegOneVec γ) (2 * c) := by
  have hT1 : evalNegOne (LaurentPolynomial.T (1 : ℤ) : R[T;T⁻¹]) = -1 := by
    simpa using evalNegOne_T_natCast (R := R) 1
  rw [sec3MatrixPoly_degOne_eq hc]
  ext i j
  rw [evalMatrixNegOne_apply, householderLaurent_apply, TauCeti.reflectionMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, map_add, map_mul, map_sub, map_one, evalNegOne_C, hT1,
      ↓reduceIte]
    ring
  · simp only [Matrix.one_apply_ne hij, map_mul, map_sub, map_one, evalNegOne_C, hT1,
      zero_add, ite_eq_right hij]
    ring

/-- Field specialization of `evalMatrixNegOne_sec3MatrixPoly_degOne`:
`W₀ = TauCeti.reflectionMatrix v (2 / (v ⬝ᵥ v))`. -/
theorem evalMatrixNegOne_sec3MatrixPoly_degOne_field {n : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin 1 → F} (hdet : (deltaSec3 γ).det ≠ 0) :
    evalMatrixNegOne (sec3MatrixPoly γ) =
      TauCeti.reflectionMatrix (sec3DegOneVec γ)
        (2 / (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ)) := by
  have hdot : sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ ≠ 0 := by
    rwa [← det_deltaSec3_degOne]
  have hc : (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ)⁻¹ *
      (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ) = 1 :=
    inv_mul_cancel₀ hdot
  rw [evalMatrixNegOne_sec3MatrixPoly_degOne hc, mul_comm 2 _, div_eq_mul_inv, mul_comm]

/-- **Symmetry of all `N = 1` orthogonal matrices**: for every `n ≥ 1`, commutative ring `R`,
and `γ` with `IsUnit (deltaSec3 (N := 1) γ).det`, `W₀ = U(-1)` is symmetric. -/
theorem evalMatrixNegOne_sec3MatrixPoly_degOne_symm {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin 1 → R} (hdet : IsUnit (deltaSec3 γ).det) :
    (evalMatrixNegOne (sec3MatrixPoly γ))ᵀ = evalMatrixNegOne (sec3MatrixPoly γ) := by
  rw [det_deltaSec3_degOne] at hdet
  obtain ⟨u, hu⟩ := hdet
  have hc : (u⁻¹ : Rˣ).1 * (sec3DegOneVec γ ⬝ᵥ sec3DegOneVec γ) = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  rw [evalMatrixNegOne_sec3MatrixPoly_degOne hc, TauCeti.transpose_reflectionMatrix]

end DegreeOneHouseholder

/-! ### 3. Section 5 concrete `7 × 7` orthogonal matrices in `ZMod 97` -/

section ZMod97Examples

/-- First `N = 1` generator tuple in `ZMod 97` (`n = 7`). -/
def z97Gamma1 : Fin 6 → Fin 1 → ZMod 97 :=
  fun i _ ↦ ![87, 88, 9, 53, 93, 94] i

/-- Second `N = 1` generator tuple in `ZMod 97` (`n = 7`). -/
def z97Gamma2 : Fin 6 → Fin 1 → ZMod 97 :=
  fun i _ ↦ ![47, 13, 88, 93, 3, 90] i

/-- Third `N = 1` generator tuple in `ZMod 97` (`n = 7`). -/
def z97Gamma3 : Fin 6 → Fin 1 → ZMod 97 :=
  fun i _ ↦ ![73, 38, 16, 3, 4, 79] i

/-- First `7 × 7` orthogonal matrix over `ZMod 97` displayed in Section 5. -/
def z97Mat1 : Matrix (Fin 7) (Fin 7) (ZMod 97) :=
  Matrix.of fun i ↦ match i with
    | 0 => ![85, 95, 2, 1, 53, 64, 11]
    | 1 => ![95, 38, 60, 30, 38, 77, 39]
    | 2 => ![2, 60, 38, 67, 59, 20, 58]
    | 3 => ![1, 30, 67, 83, 78, 10, 29]
    | 4 => ![53, 38, 59, 78, 61, 45, 82]
    | 5 => ![64, 77, 20, 10, 45, 59, 13]
    | 6 => ![11, 39, 58, 29, 82, 13, 29]

/-- Second `7 × 7` orthogonal matrix over `ZMod 97` displayed in Section 5. -/
def z97Mat2 : Matrix (Fin 7) (Fin 7) (ZMod 97) :=
  Matrix.of fun i ↦ match i with
    | 0 => ![37, 76, 22, 96, 25, 71, 73]
    | 1 => ![76, 86, 68, 41, 42, 96, 14]
    | 2 => ![22, 68, 36, 91, 53, 38, 50]
    | 3 => ![96, 41, 91, 63, 2, 60, 33]
    | 4 => ![25, 42, 53, 2, 48, 52, 48]
    | 5 => ![71, 96, 38, 60, 52, 9, 82]
    | 6 => ![73, 14, 50, 33, 48, 82, 17]

/-- Third `7 × 7` orthogonal matrix over `ZMod 97` displayed in Section 5. -/
def z97Mat3 : Matrix (Fin 7) (Fin 7) (ZMod 97) :=
  Matrix.of fun i ↦ match i with
    | 0 => ![72, 25, 82, 76, 69, 29, 90]
    | 1 => ![25, 18, 48, 9, 12, 43, 3]
    | 2 => ![82, 48, 11, 14, 51, 13, 37]
    | 3 => ![76, 9, 14, 40, 52, 57, 13]
    | 4 => ![69, 12, 51, 52, 38, 76, 82]
    | 5 => ![29, 43, 13, 57, 76, 47, 19]
    | 6 => ![90, 3, 37, 13, 82, 19, 70]

private lemma sec5_zmod97_case (γ : Fin 6 → Fin 1 → ZMod 97)
    (M : Matrix (Fin 7) (Fin 7) (ZMod 97)) (c : ZMod 97)
    (hc : c * (sec3DegOneVec (n := 7) γ ⬝ᵥ sec3DegOneVec (n := 7) γ) = 1)
    (hM : TauCeti.reflectionMatrix (sec3DegOneVec (n := 7) γ) (2 * c) = M) :
    (deltaSec3 (n := 7) γ).det ≠ 0 ∧
      evalMatrixNegOne (sec3MatrixPoly (n := 7) γ) = M ∧
      IsOrthogonal M ∧ Mᵀ = M := by
  have hunit : IsUnit (deltaSec3 (n := 7) γ).det := by
    rw [det_deltaSec3_degOne]
    exact isUnit_iff_exists_inv'.mpr ⟨c, hc⟩
  have hdet0 : (deltaSec3 (n := 7) γ).det ≠ 0 := by
    intro h0
    rw [h0] at hunit
    exact (by decide : (0 : ZMod 97) ≠ 1) (isUnit_zero_iff.mp hunit)
  have hW : evalMatrixNegOne (sec3MatrixPoly (n := 7) γ) = M := by
    rw [evalMatrixNegOne_sec3MatrixPoly_degOne hc, hM]
  have horth : IsOrthogonal M := by
    rw [← hW]
    exact (sec3MatrixPoly_theorem hunit).2.2.2.2.2.1
  have hsymm : Mᵀ = M := by
    rw [← hW]
    exact evalMatrixNegOne_sec3MatrixPoly_degOne_symm hunit
  exact ⟨hdet0, hW, horth, hsymm⟩

/-- Verification of the three `7 × 7` orthogonal symmetric matrices in `ZMod 97` displayed in
Section 5 (`arXiv:2305.08167v1`, lines 441–469). -/
theorem sec5_zmod97_examples :
    ((deltaSec3 (n := 7) z97Gamma1).det ≠ 0 ∧
      evalMatrixNegOne (sec3MatrixPoly (n := 7) z97Gamma1) = z97Mat1 ∧
      IsOrthogonal z97Mat1 ∧ z97Mat1ᵀ = z97Mat1) ∧
    ((deltaSec3 (n := 7) z97Gamma2).det ≠ 0 ∧
      evalMatrixNegOne (sec3MatrixPoly (n := 7) z97Gamma2) = z97Mat2 ∧
      IsOrthogonal z97Mat2 ∧ z97Mat2ᵀ = z97Mat2) ∧
    ((deltaSec3 (n := 7) z97Gamma3).det ≠ 0 ∧
      evalMatrixNegOne (sec3MatrixPoly (n := 7) z97Gamma3) = z97Mat3 ∧
      IsOrthogonal z97Mat3 ∧ z97Mat3ᵀ = z97Mat3) := by
  refine ⟨sec5_zmod97_case z97Gamma1 z97Mat1 83 ?_ ?_,
    sec5_zmod97_case z97Gamma2 z97Mat2 89 ?_ ?_,
    sec5_zmod97_case z97Gamma3 z97Mat3 14 ?_ ?_⟩
  · rw [dotProduct_sec3DegOneVec, Fin.sum_univ_six]
    dsimp only [z97Gamma1]
    decide
  · ext i j
    rw [TauCeti.reflectionMatrix_apply, sec3DegOneVec_def]
    dsimp only [z97Gamma1, z97Mat1]
    fin_cases i <;> fin_cases j <;> decide
  · rw [dotProduct_sec3DegOneVec, Fin.sum_univ_six]
    dsimp only [z97Gamma2]
    decide
  · ext i j
    rw [TauCeti.reflectionMatrix_apply, sec3DegOneVec_def]
    dsimp only [z97Gamma2, z97Mat2]
    fin_cases i <;> fin_cases j <;> decide
  · rw [dotProduct_sec3DegOneVec, Fin.sum_univ_six]
    dsimp only [z97Gamma3]
    decide
  · ext i j
    rw [TauCeti.reflectionMatrix_apply, sec3DegOneVec_def]
    dsimp only [z97Gamma3, z97Mat3]
    fin_cases i <;> fin_cases j <;> decide

end ZMod97Examples

/-! ### 4. Cardinality `|O(4, 5)| = 28800`, determinant parity, and `A_n` invariance -/

section OrthogonalCardinalityAndSymmetry

private lemma unit_last_dotProduct {n : ℕ} {F : Type*} [CommRing F] :
    (Pi.single (Fin.last n) (1 : F) : Fin (n + 1) → F) ⬝ᵥ
      Pi.single (Fin.last n) (1 : F) = 1 := by
  simp

private lemma neg_mem_orthogonalGroup_iff {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] {M : Matrix n n R} :
    -M ∈ Matrix.orthogonalGroup n R ↔ M ∈ Matrix.orthogonalGroup n R := by
  simp [Matrix.mem_orthogonalGroup_iff]

private noncomputable def liftUnitVecToOrthogonal {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (w : {w : Fin (n + 1) → F // w ⬝ᵥ w = 1}) :
    Matrix.orthogonalGroup (Fin (n + 1)) F := by
  classical
  let u : Fin (n + 1) → F := Pi.single (Fin.last n) 1
  exact if hw : u ⬝ᵥ w.1 = 1 then
    ⟨-TauCeti.reflectionMatrix (u + w.1) (2 / ((u + w.1) ⬝ᵥ (u + w.1))), by
      have hnorm : (u + w.1) ⬝ᵥ (u + w.1) = 4 := by
        simp only [u, add_dotProduct, dotProduct_add, unit_last_dotProduct, w.2,
          dotProduct_comm w.1 (Pi.single (Fin.last n) 1)]
        have hw' : (Pi.single (Fin.last n) (1 : F) : Fin (n + 1) → F) ⬝ᵥ w.1 = 1 := hw
        rw [hw']
        ring
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by ring]
        exact mul_ne_zero h2 h2
      have hnorm0 : (u + w.1) ⬝ᵥ (u + w.1) ≠ 0 := by rwa [hnorm]
      have hc : (2 / ((u + w.1) ⬝ᵥ (u + w.1))) * ((u + w.1) ⬝ᵥ (u + w.1)) = 2 :=
        div_mul_cancel₀ 2 hnorm0
      exact neg_mem_orthogonalGroup_iff.mpr (TauCeti.reflectionMatrix_mem_orthogonalGroup hc)⟩
  else
    ⟨TauCeti.reflectionMatrix (u - w.1) (2 / ((u - w.1) ⬝ᵥ (u - w.1))), by
      have hnorm : (u - w.1) ⬝ᵥ (u - w.1) = 2 * (1 - u ⬝ᵥ w.1) := by
        simp only [u, sub_dotProduct, dotProduct_sub, unit_last_dotProduct, w.2,
          dotProduct_comm w.1 (Pi.single (Fin.last n) 1)]
        ring
      have hsub0 : 1 - u ⬝ᵥ w.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      have hnorm0 : (u - w.1) ⬝ᵥ (u - w.1) ≠ 0 := by
        rw [hnorm]
        exact mul_ne_zero h2 hsub0
      have hc : (2 / ((u - w.1) ⬝ᵥ (u - w.1))) * ((u - w.1) ⬝ᵥ (u - w.1)) = 2 :=
        div_mul_cancel₀ 2 hnorm0
      exact TauCeti.reflectionMatrix_mem_orthogonalGroup hc⟩

private lemma liftUnitVecToOrthogonal_mulVec {n : ℕ} {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (w : {w : Fin (n + 1) → F // w ⬝ᵥ w = 1}) :
    (liftUnitVecToOrthogonal h2 w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ
        Pi.single (Fin.last n) 1 = w.1 := by
  classical
  let u : Fin (n + 1) → F := Pi.single (Fin.last n) 1
  change (liftUnitVecToOrthogonal h2 w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u = w.1
  dsimp only [liftUnitVecToOrthogonal]
  split_ifs with hw
  · have hnorm : (u + w.1) ⬝ᵥ (u + w.1) = 4 := by
      simp only [u, add_dotProduct, dotProduct_add, unit_last_dotProduct, w.2,
        dotProduct_comm w.1 (Pi.single (Fin.last n) 1)]
      have hw' : (Pi.single (Fin.last n) (1 : F) : Fin (n + 1) → F) ⬝ᵥ w.1 = 1 := hw
      rw [hw']
      ring
    have hdot : (u + w.1) ⬝ᵥ u = 2 := by
      simp only [u, add_dotProduct, unit_last_dotProduct]
      have hw' : w.1 ⬝ᵥ Pi.single (Fin.last n) 1 = 1 := by
        rw [dotProduct_comm]
        exact hw
      rw [hw']
      ring
    have hscal : 2 / ((u + w.1) ⬝ᵥ (u + w.1)) * ((u + w.1) ⬝ᵥ u) = 1 := by
      rw [hnorm, hdot]
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
      field_simp
      ring
    rw [Matrix.neg_mulVec, TauCeti.reflectionMatrix_mulVec, hscal, one_smul]
    module
  · have hnorm : (u - w.1) ⬝ᵥ (u - w.1) = 2 * (1 - u ⬝ᵥ w.1) := by
      simp only [u, sub_dotProduct, dotProduct_sub, unit_last_dotProduct, w.2,
        dotProduct_comm w.1 (Pi.single (Fin.last n) 1)]
      ring
    have hdot : (u - w.1) ⬝ᵥ u = 1 - u ⬝ᵥ w.1 := by
      simp only [u, sub_dotProduct, unit_last_dotProduct,
        dotProduct_comm w.1 (Pi.single (Fin.last n) 1)]
    have hsub0 : 1 - u ⬝ᵥ w.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have hscal : 2 / ((u - w.1) ⬝ᵥ (u - w.1)) * ((u - w.1) ⬝ᵥ u) = 1 := by
      rw [hnorm, hdot]
      field_simp
    rw [TauCeti.reflectionMatrix_mulVec, hscal, one_smul]
    module

private noncomputable def orthogonalColLiftEquiv (n : ℕ) {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    {w : Fin (n + 1) → F // w ⬝ᵥ w = 1} × Matrix.orthogonalGroup (Fin n) F ≃
      Matrix.orthogonalGroup (Fin (n + 1)) F where
  toFun p := liftUnitVecToOrthogonal h2 p.1 * TauCeti.orthogonalBlockSucc F n p.2
  invFun A :=
    let u : Fin (n + 1) → F := Pi.single (Fin.last n) 1
    let w : {w : Fin (n + 1) → F // w ⬝ᵥ w = 1} :=
      ⟨(A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u, by
        rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp A.property, unit_last_dotProduct]⟩
    let B := (liftUnitVecToOrthogonal h2 w)⁻¹ * A
    have hfix : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u = u := by
      dsimp only [B]
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      change (((liftUnitVecToOrthogonal h2 w)⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ w.1 = u
      rw [← liftUnitVecToOrthogonal_mulVec h2 w, Matrix.mulVec_mulVec]
      have hmul : (((liftUnitVecToOrthogonal h2 w)⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
          (liftUnitVecToOrthogonal h2 w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      rw [hmul, Matrix.one_mulVec]
    ⟨w, Classical.choose ((TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single F n B).mpr hfix)⟩
  left_inv p := by
    rcases p with ⟨w, H⟩
    let u : Fin (n + 1) → F := Pi.single (Fin.last n) 1
    have hcol :
        ((liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H :
            Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u = w.1 := by
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single F n _).mp ⟨H, rfl⟩,
        liftUnitVecToOrthogonal_mulVec h2 w]
    have hw_eq :
        (⟨((liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H :
              Matrix.orthogonalGroup (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u, by
          rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp
            (liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H).property,
            unit_last_dotProduct]⟩ : {w : Fin (n + 1) → F // w ⬝ᵥ w = 1}) = w :=
      Subtype.ext hcol
    refine Prod.ext hw_eq ?_
    apply TauCeti.orthogonalBlockSucc_injective F n
    have hspec := Classical.choose_spec
      ((TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single F n
        ((liftUnitVecToOrthogonal h2 ⟨((liftUnitVecToOrthogonal h2 w *
            TauCeti.orthogonalBlockSucc F n H : Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u, _⟩)⁻¹ *
          (liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H))).mpr (by
        rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
        dsimp only [u]
        have hcol' :
            ((liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H :
                Matrix.orthogonalGroup (Fin (n + 1)) F) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ Pi.single (Fin.last n) 1 = w.1 := hcol
        change (((liftUnitVecToOrthogonal h2 ⟨_, _⟩)⁻¹ :
            Matrix.orthogonalGroup (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ
          (((liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H :
              Matrix.orthogonalGroup (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ Pi.single (Fin.last n) 1) = _
        have hw' :
            (⟨((liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H :
                  Matrix.orthogonalGroup (Fin (n + 1)) F) :
                Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ Pi.single (Fin.last n) 1,
              by
                rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp
                  (liftUnitVecToOrthogonal h2 w * TauCeti.orthogonalBlockSucc F n H).property,
                  unit_last_dotProduct]⟩ :
              {w : Fin (n + 1) → F // w ⬝ᵥ w = 1}) = w := Subtype.ext hcol'
        rw [hw', hcol', ← liftUnitVecToOrthogonal_mulVec h2 w, Matrix.mulVec_mulVec]
        have hmul : (((liftUnitVecToOrthogonal h2 w)⁻¹ :
            Matrix.orthogonalGroup (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
            (liftUnitVecToOrthogonal h2 w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = 1 := by
          rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
        rw [hmul, Matrix.one_mulVec]))
    rw [hspec, hw_eq, inv_mul_cancel_left]
  right_inv A := by
    dsimp only
    let u : Fin (n + 1) → F := Pi.single (Fin.last n) 1
    let w : {w : Fin (n + 1) → F // w ⬝ᵥ w = 1} :=
      ⟨(A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u, by
        rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp A.property, unit_last_dotProduct]⟩
    let B := (liftUnitVecToOrthogonal h2 w)⁻¹ * A
    have hfix : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ u = u := by
      dsimp only [B]
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      change (((liftUnitVecToOrthogonal h2 w)⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *ᵥ w.1 = u
      rw [← liftUnitVecToOrthogonal_mulVec h2 w, Matrix.mulVec_mulVec]
      have hmul : (((liftUnitVecToOrthogonal h2 w)⁻¹ : Matrix.orthogonalGroup (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
          (liftUnitVecToOrthogonal h2 w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      rw [hmul, Matrix.one_mulVec]
    have hspec := Classical.choose_spec
      ((TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single F n B).mpr hfix)
    rw [hspec]
    exact mul_inv_cancel_left (liftUnitVecToOrthogonal h2 w) A

/-- Over any field `F` with `2 ≠ 0`, `|O(n + 1, F)| = |S^n(F)| * |O(n, F)|`. -/
theorem nat_card_orthogonalGroup_succ (n : ℕ) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Nat.card (Matrix.orthogonalGroup (Fin (n + 1)) F) =
      Nat.card {w : Fin (n + 1) → F // w ⬝ᵥ w = 1} *
        Nat.card (Matrix.orthogonalGroup (Fin n) F) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (orthogonalColLiftEquiv n h2)).symm

private noncomputable def sphereNormCount (m : ℕ) {F : Type*} [CommRing F] (t : F) : ℕ :=
  Nat.card {v : Fin m → F // v ⬝ᵥ v = t}

private lemma sphereNormCount_add (a b : ℕ) {F : Type*} [CommRing F] [Fintype F] (t : F) :
    sphereNormCount (a + b) t =
      ∑ s : F, sphereNormCount a s * sphereNormCount b (t - s) := by
  classical
  let eFin : (Fin (a + b) → F) ≃ (Fin a → F) × (Fin b → F) :=
    { toFun := fun v ↦ (fun i ↦ v (Fin.castAdd b i), fun j ↦ v (Fin.natAdd a j))
      invFun := fun p k ↦ Fin.addCases p.1 p.2 k
      left_inv := fun v ↦ funext fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp) }
  have heDot (v : Fin (a + b) → F) :
      v ⬝ᵥ v = (eFin v).1 ⬝ᵥ (eFin v).1 + (eFin v).2 ⬝ᵥ (eFin v).2 := by
    rw [dotProduct, dotProduct, dotProduct, Fin.sum_univ_add]
    rfl
  let f : {v : Fin (a + b) → F // v ⬝ᵥ v = t} → F := fun v ↦ (eFin v.1).1 ⬝ᵥ (eFin v.1).1
  let eFiber (s : F) :
      {v : {v : Fin (a + b) → F // v ⬝ᵥ v = t} // f v = s} ≃
        {u : Fin a → F // u ⬝ᵥ u = s} × {w : Fin b → F // w ⬝ᵥ w = t - s} :=
    { toFun := fun v ↦
        (⟨(eFin v.1.1).1, v.2⟩,
          ⟨(eFin v.1.1).2, by
            have hv := heDot v.1.1
            rw [v.1.2, show (eFin v.1.1).1 ⬝ᵥ (eFin v.1.1).1 = s from v.2] at hv
            exact eq_sub_of_add_eq' hv.symm⟩)
      invFun := fun p ↦
        ⟨⟨eFin.symm (p.1.1, p.2.1), by
          rw [heDot, Equiv.apply_symm_apply, p.1.2, p.2.2, add_sub_cancel]⟩,
          by simp [f, Equiv.apply_symm_apply, p.1.2]⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext (eFin.symm_apply_apply v.1.1))
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (eFin.apply_symm_apply (p.1.1, p.2.1))))
        (Subtype.ext (congrArg Prod.snd (eFin.apply_symm_apply (p.1.1, p.2.1)))) }
  let e := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight eFiber)
  dsimp only [sphereNormCount]
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.card_prod]

private lemma sphereNormCount_one_zmod5 (t : ZMod 5) :
    sphereNormCount 1 t =
      (Finset.univ.filter fun x : ZMod 5 ↦ x * x = t).card := by
  let e : {v : Fin 1 → ZMod 5 // v ⬝ᵥ v = t} ≃ {x : ZMod 5 // x * x = t} :=
    { toFun := fun v ↦ ⟨v.1 0, by simpa [dotProduct] using v.2⟩
      invFun := fun x ↦ ⟨fun _ ↦ x.1, by simpa [dotProduct] using x.2⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun x ↦ Subtype.ext rfl }
  dsimp only [sphereNormCount]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sphereNormCount_one_vals :
    sphereNormCount 1 (0 : ZMod 5) = 1 ∧
    sphereNormCount 1 (1 : ZMod 5) = 2 ∧
    sphereNormCount 1 (2 : ZMod 5) = 0 ∧
    sphereNormCount 1 (3 : ZMod 5) = 0 ∧
    sphereNormCount 1 (4 : ZMod 5) = 2 := by
  simp_rw [sphereNormCount_one_zmod5]
  decide

private lemma sum_zmod5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    (∑ x : ZMod 5, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h0 : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) := by decide
  have h1 : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) := by decide
  have h2 : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) := by decide
  have h3 : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton, ← add_assoc, ← add_assoc, ← add_assoc]

private lemma sphereNormCount_two_vals :
    sphereNormCount 2 (0 : ZMod 5) = 9 ∧
    sphereNormCount 2 (1 : ZMod 5) = 4 ∧
    sphereNormCount 2 (2 : ZMod 5) = 4 ∧
    sphereNormCount 2 (3 : ZMod 5) = 4 ∧
    sphereNormCount 2 (4 : ZMod 5) = 4 := by
  have h1 := sphereNormCount_one_vals
  have hsum : ∀ t : ZMod 5,
      sphereNormCount 2 t =
        sphereNormCount 1 (0 : ZMod 5) * sphereNormCount 1 (t - 0) +
        sphereNormCount 1 (1 : ZMod 5) * sphereNormCount 1 (t - 1) +
        sphereNormCount 1 (2 : ZMod 5) * sphereNormCount 1 (t - 2) +
        sphereNormCount 1 (3 : ZMod 5) * sphereNormCount 1 (t - 3) +
        sphereNormCount 1 (4 : ZMod 5) * sphereNormCount 1 (t - 4) := fun t ↦ by
    rw [sphereNormCount_add 1 1 t, sum_zmod5]
  have hm1 : (-1 : ZMod 5) = 4 := by decide
  have hm2 : (-2 : ZMod 5) = 3 := by decide
  have hm3 : (-3 : ZMod 5) = 2 := by decide
  have hm4 : (-4 : ZMod 5) = 1 := by decide
  have h1m2 : (1 : ZMod 5) - 2 = 4 := by decide
  have h1m3 : (1 : ZMod 5) - 3 = 3 := by decide
  have h1m4 : (1 : ZMod 5) - 4 = 2 := by decide
  have h2m3 : (2 : ZMod 5) - 3 = 4 := by decide
  have h2m4 : (2 : ZMod 5) - 4 = 3 := by decide
  have h3m4 : (3 : ZMod 5) - 4 = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum 0, sub_zero, zero_sub, zero_sub, zero_sub, zero_sub, hm1, hm2, hm3, hm4,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
  · rw [hsum 1, sub_zero, sub_self, h1m2, h1m3, h1m4,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
  · rw [hsum 2, sub_zero, show (2 : ZMod 5) - 1 = 1 by decide, sub_self, h2m3, h2m4,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
  · rw [hsum 3, sub_zero, show (3 : ZMod 5) - 1 = 2 by decide,
      show (3 : ZMod 5) - 2 = 1 by decide, sub_self, h3m4,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
  · rw [hsum 4, sub_zero, show (4 : ZMod 5) - 1 = 3 by decide,
      show (4 : ZMod 5) - 2 = 2 by decide, show (4 : ZMod 5) - 3 = 1 by decide, sub_self,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]

private lemma sphereNormCount_three_one : sphereNormCount 3 (1 : ZMod 5) = 30 := by
  have h1 := sphereNormCount_one_vals
  have h2 := sphereNormCount_two_vals
  rw [sphereNormCount_add 2 1 (1 : ZMod 5), sum_zmod5]
  have hsub0 : (1 : ZMod 5) - 0 = 1 := by decide
  have hsub1 : (1 : ZMod 5) - 1 = 0 := by decide
  have hsub2 : (1 : ZMod 5) - 2 = 4 := by decide
  have hsub3 : (1 : ZMod 5) - 3 = 3 := by decide
  have hsub4 : (1 : ZMod 5) - 4 = 2 := by decide
  rw [hsub0, hsub1, hsub2, hsub3, hsub4, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]

private lemma sphereNormCount_four_one : sphereNormCount 4 (1 : ZMod 5) = 120 := by
  have h2 := sphereNormCount_two_vals
  rw [sphereNormCount_add 2 2 (1 : ZMod 5), sum_zmod5]
  have hsub0 : (1 : ZMod 5) - 0 = 1 := by decide
  have hsub1 : (1 : ZMod 5) - 1 = 0 := by decide
  have hsub2 : (1 : ZMod 5) - 2 = 4 := by decide
  have hsub3 : (1 : ZMod 5) - 3 = 3 := by decide
  have hsub4 : (1 : ZMod 5) - 4 = 2 := by decide
  rw [hsub0, hsub1, hsub2, hsub3, hsub4, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2]

/-- **Section 5 order formula**: `|O(4, 5)| = 28800`. -/
theorem card_orthogonalGroup_fin_four_zmod5 :
    Nat.card (Matrix.orthogonalGroup (Fin 4) (ZMod 5)) = 28800 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h0 : Nat.card (Matrix.orthogonalGroup (Fin 0) (ZMod 5)) = 1 :=
    Nat.card_unique
  have h1 : Nat.card (Matrix.orthogonalGroup (Fin 1) (ZMod 5)) = 2 := by
    rw [nat_card_orthogonalGroup_succ 0 h2, h0, mul_one]
    exact sphereNormCount_one_vals.2.1
  have h2c : Nat.card (Matrix.orthogonalGroup (Fin 2) (ZMod 5)) = 8 := by
    rw [nat_card_orthogonalGroup_succ 1 h2, h1]
    change sphereNormCount 2 (1 : ZMod 5) * 2 = 8
    rw [sphereNormCount_two_vals.2.1]
  have h3c : Nat.card (Matrix.orthogonalGroup (Fin 3) (ZMod 5)) = 240 := by
    rw [nat_card_orthogonalGroup_succ 2 h2, h2c]
    change sphereNormCount 3 (1 : ZMod 5) * 8 = 240
    rw [sphereNormCount_three_one]
  rw [nat_card_orthogonalGroup_succ 3 h2, h3c]
  change sphereNormCount 4 (1 : ZMod 5) * 240 = 28800
  rw [sphereNormCount_four_one]

private noncomputable def orthogonalDetFlipEquiv (n : ℕ) [NeZero n] {R : Type*} [CommRing R] :
    {M : Matrix.orthogonalGroup (Fin n) R //
        (M : Matrix (Fin n) (Fin n) R).det = 1} ≃
      {M : Matrix.orthogonalGroup (Fin n) R //
        (M : Matrix (Fin n) (Fin n) R).det = -1} :=
  let J := TauCeti.orthogonalDiagonalReflection R (0 : Fin n)
  have hJsq : J * J = 1 := Subtype.ext <| by
    rw [Submonoid.coe_mul, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul_diagonal,
      Submonoid.coe_one, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  { toFun := fun M ↦ ⟨M.1 * J, by
      rw [Submonoid.coe_mul, Matrix.det_mul, M.2, TauCeti.det_orthogonalDiagonalReflection,
        one_mul]⟩
    invFun := fun M ↦ ⟨M.1 * J, by
      rw [Submonoid.coe_mul, Matrix.det_mul, M.2, TauCeti.det_orthogonalDiagonalReflection]
      ring⟩
    left_inv := fun M ↦ Subtype.ext (by dsimp only; rw [mul_assoc, hJsq, mul_one])
    right_inv := fun M ↦ Subtype.ext (by dsimp only; rw [mul_assoc, hJsq, mul_one]) }

private lemma card_orthogonalGroup_det_split {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [IsDomain R] [Finite R] (h2 : (2 : R) ≠ 0) :
    Nat.card {M : Matrix.orthogonalGroup (Fin n) R //
        (M : Matrix (Fin n) (Fin n) R).det = 1} =
      Nat.card {M : Matrix.orthogonalGroup (Fin n) R //
        (M : Matrix (Fin n) (Fin n) R).det = -1} ∧
    2 * Nat.card {M : Matrix.orthogonalGroup (Fin n) R //
        (M : Matrix (Fin n) (Fin n) R).det = 1} =
      Nat.card (Matrix.orthogonalGroup (Fin n) R) := by
  classical
  have heq := Nat.card_congr (orthogonalDetFlipEquiv n (R := R))
  have hne : (1 : R) ≠ -1 := by
    intro h
    have h0 : (2 : R) = 0 := by
      calc
        (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + (-1) := by conv_lhs => rhs; rw [h]
        _ = 0 := add_neg_cancel 1
    exact h2 h0
  let eSum : Matrix.orthogonalGroup (Fin n) R ≃
      {M : Matrix.orthogonalGroup (Fin n) R //
          (M : Matrix (Fin n) (Fin n) R).det = 1} ⊕
        {M : Matrix.orthogonalGroup (Fin n) R //
          (M : Matrix (Fin n) (Fin n) R).det = -1} :=
    { toFun := fun M ↦
        if h : (M : Matrix (Fin n) (Fin n) R).det = 1 then Sum.inl ⟨M, h⟩
        else Sum.inr ⟨M, (TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup M.2).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun M ↦ by by_cases h : (M : Matrix (Fin n) (Fin n) R).det = 1 <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨M, hM⟩ | ⟨M, hM⟩
        · simp [hM]
        · have hM' : (M : Matrix (Fin n) (Fin n) R).det ≠ 1 := by
            rw [hM]
            exact hne.symm
          simp [hM'] }
  have hcard : Nat.card (Matrix.orthogonalGroup (Fin n) R) =
      Nat.card {M : Matrix.orthogonalGroup (Fin n) R //
          (M : Matrix (Fin n) (Fin n) R).det = 1} +
        Nat.card {M : Matrix.orthogonalGroup (Fin n) R //
          (M : Matrix (Fin n) (Fin n) R).det = -1} := by
    rw [Nat.card_congr eSum, Nat.card_sum]
  refine ⟨heq, ?_⟩
  omega

/-- Half of `O(4, 5)` (`14400` matrices) have determinant `1`. -/
theorem card_orthogonalGroup_det_one_fin_four_zmod5 :
    Nat.card {M : Matrix.orthogonalGroup (Fin 4) (ZMod 5) //
      (M : Matrix (Fin 4) (Fin 4) (ZMod 5)).det = 1} = 14400 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsplit := (card_orthogonalGroup_det_split (n := 4) (R := ZMod 5) h2).2
  rw [card_orthogonalGroup_fin_four_zmod5] at hsplit
  omega

/-- The other half of `O(4, 5)` (`14400` matrices) have determinant `-1`. -/
theorem card_orthogonalGroup_det_neg_one_fin_four_zmod5 :
    Nat.card {M : Matrix.orthogonalGroup (Fin 4) (ZMod 5) //
      (M : Matrix (Fin 4) (Fin 4) (ZMod 5)).det = -1} = 14400 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [← (card_orthogonalGroup_det_split (n := 4) (R := ZMod 5) h2).1]
  exact card_orthogonalGroup_det_one_fin_four_zmod5

/-- For even `N`, every orthogonal matrix `W₀ = U(-1)` constructed by Section 3 has determinant
`1` (and thus lies in the `14400`-element subgroup `SO(4, 5)` when `n = 4, F = GF(5)`). -/
theorem det_evalMatrixNegOne_sec3MatrixPoly_even {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (hN : Even N) {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    (evalMatrixNegOne (sec3MatrixPoly γ)).det = 1 := by
  rw [det_evalMatrixNegOne_sec3MatrixPoly hdet]
  exact hN.neg_one_pow

/-- For odd `N`, every orthogonal matrix `W₀ = U(-1)` constructed by Section 3 has determinant
`-1` (and thus lies in the `14400`-element coset `O⁻(4, 5)` when `n = 4, F = GF(5)`). -/
theorem det_evalMatrixNegOne_sec3MatrixPoly_odd {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (hN : Odd N) {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    (evalMatrixNegOne (sec3MatrixPoly γ)).det = -1 := by
  rw [det_evalMatrixNegOne_sec3MatrixPoly hdet]
  exact hN.neg_one_pow

/-- Left and right multiplication by permutation matrices preserves orthogonality over any
commutative ring. -/
theorem permMatrix_mul_mem_orthogonalGroup_of_mem {n : ℕ} {R : Type*} [CommRing R]
    (σ τ : Equiv.Perm (Fin n)) {M : Matrix (Fin n) (Fin n) R}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n) R) :
    σ.permMatrix R * M * τ.permMatrix R ∈ Matrix.orthogonalGroup (Fin n) R :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Matrix.permMatrix_mem_orthogonalGroup R σ) hM)
    (Matrix.permMatrix_mem_orthogonalGroup R τ)

/-- Left and right multiplication by **even** permutations (`σ, τ ∈ alternatingGroup (Fin n)`)
preserves the determinant of `M`. -/
theorem det_permMatrix_mul_eq_of_mem_alternatingGroup {n : ℕ} {R : Type*} [CommRing R]
    {σ τ : Equiv.Perm (Fin n)} (hσ : σ ∈ alternatingGroup (Fin n))
    (hτ : τ ∈ alternatingGroup (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    (σ.permMatrix R * M * τ.permMatrix R).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_permutation, Matrix.det_permutation,
    Equiv.Perm.mem_alternatingGroup.mp hσ, Equiv.Perm.mem_alternatingGroup.mp hτ]
  simp

end OrthogonalCardinalityAndSymmetry

end Papers.arxiv_2305_08167
