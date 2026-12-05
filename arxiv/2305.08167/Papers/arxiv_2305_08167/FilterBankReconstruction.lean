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

public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2305_08167.LaurentPrelims
public import Papers.arxiv_2305_08167.ParaunitaryCirculant
public import Papers.arxiv_2305_08167.SystemReduction

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Symmetric

/-!
# Paraunitary Filter Banks, Determinants, and Generator Reconstruction

This module formalizes Section 1/Remark 1 and Section 4 of `arXiv:2305.08167v1`: the determinant
identities `det W₀ = (-1)^N` and `det W = (-1)^N`, the characteristic-`2` degeneration `W₀ = I_n`
alongside a nontrivial `ZMod 2` circulant example `W ≠ I₆`, nonvanishing of the last row of `U_N`,
the formal power series reconstruction formula `\eqref{zeta}`, and its repaired converse.

## Main declarations

1. **Determinants of `W₀` and `W`**: `det_evalMatrixNegOne_eq_neg_one_pow`,
   `det_evalMatrixNegOne_sec3MatrixPoly`, `det_blockCirculantFirstRow_eq_neg_one_pow`,
   `det_blockCirculantMatrix_eq_neg_one_pow`, `det_blockCirculantMatrix_sec3MatrixPoly`.
2. **Remark 1 over `GF(2)`**: `evalMatrixNegOne_sec3MatrixPoly_of_char_two`,
   `remark1_zmod2_witness`.
3. **Last row of `U_N`**: `sum_coeffMatrix_mul_coeffMatrix_last_eq_one`,
   `exists_coeffMatrix_last_ne_zero`, `exists_coeffMatrix_sec3MatrixPoly_last_ne_zero`.
4. **Generator reconstruction (`\eqref{zeta}`) and repaired converse**: `revPoly`,
   `reconstructCoeff`, `reconstructGen`, `isLaurentNegDegLe_reconstructGen`,
   `isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructGen`, `reconstructCoeff_sec3MatrixPoly`,
   `reconstructGen_sec3MatrixPoly`, `isLaurentNonneg_genMatrix_reconstruct_mul`,
   `reconstructCoeff_eq_of_det_eq_T`, `section4_converse_reconstruct`.

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 1 (Remark 1): `evalMatrixNegOne_sec3MatrixPoly_of_char_two`, `remark1_zmod2_witness`.
  * Section 4 (`\label{det1N}`): `det_evalMatrixNegOne_sec3MatrixPoly`,
    `det_blockCirculantMatrix_sec3MatrixPoly`, `exists_coeffMatrix_sec3MatrixPoly_last_ne_zero`.
  * Section 4 (`\label{zeta}`): `reconstructCoeff`, `reconstructGen`,
    `reconstructCoeff_sec3MatrixPoly`, `reconstructGen_sec3MatrixPoly`,
    `section4_converse_reconstruct`.
  * Section 5 (`det W = det U(-1) = (-1)^N`): `det_evalMatrixNegOne_eq_neg_one_pow`,
    `det_blockCirculantMatrix_eq_neg_one_pow`.

## Formalization notes

* Section 4 (`arXiv:2305.08167v1`, Converse claim around `\label{zeta}`): the converse stated
  after `\label{zeta}` assumes only paraunitarity of `U ∈ (P⁺_N)^{n × n}` and `(U_N)_{n,j} ≠ 0`,
  omitting `det U = t^N` and `U(1) = I_n`. Under `IsParaunitary U` and `(U_N)_{n,j} ≠ 0` alone,
  `\eqref{zeta}` yields `G D_N U ∈ P⁺`, while `section4_converse_reconstruct` includes `det U = t^N`
  and `U(1) = I_n` to recover `det Δ^(3) ≠ 0`, `U = sec3MatrixPoly γ`, and column-independence of
  `\eqref{zeta}`; compiling counterexamples without those hypotheses live in
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

/-! ### 1. Determinants of `W₀` and block circulant `W` -/

section Determinants

/-- If `U.det = T (N : ℤ)`, then `det W₀ = det (U(-1)) = (-1)^N`. -/
theorem det_evalMatrixNegOne_eq_neg_one_pow {n N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])} (hdet : U.det = LaurentPolynomial.T (N : ℤ)) :
    (evalMatrixNegOne U).det = (-1 : R) ^ N := by
  rw [det_evalMatrixNegOne, hdet, evalNegOne_T_natCast]

/-- For the constructed polynomial matrix `U = sec3MatrixPoly γ`, `det (U(-1)) = (-1)^N`. -/
theorem det_evalMatrixNegOne_sec3MatrixPoly {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    (evalMatrixNegOne (sec3MatrixPoly γ)).det = (-1 : R) ^ N :=
  det_evalMatrixNegOne_eq_neg_one_pow (sec3MatrixPoly_theorem hdet).2.2.2.2.1

private lemma finRotate_pow_apply {N : ℕ} (k : ℕ) (r : Fin (N + 1)) :
    ((finRotate (N + 1) ^ k) r) = r + Fin.ofNat (N + 1) k := by
  induction k with
  | zero => simp [Fin.ofNat]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have hstep : ∀ x : Fin (N + 1), finRotate (N + 1) x = x + 1 := by
      intro x
      cases N with
      | zero =>
        have hx0 : x = 0 := Fin.eq_zero x
        subst hx0
        decide
      | succ m =>
        by_cases hx : x = Fin.last (m + 1)
        · subst hx
          rw [finRotate_last]
          ext
          simp
        · have hxlt : (x : ℕ) < m + 1 := lt_of_le_of_ne (Fin.is_le x) (fun h ↦ hx (Fin.ext h))
          ext
          rw [coe_finRotate_of_ne_last hx, Fin.val_add, Fin.val_one]
          exact (Nat.mod_eq_of_lt (by omega)).symm
    have hofNat : Fin.ofNat (N + 1) (k + 1) = Fin.ofNat (N + 1) k + 1 := by
      ext
      simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one']
      rw [Nat.add_mod]
    rw [hstep, hofNat, add_assoc]

private lemma neg_one_pow_mul_self (N : ℕ) {R : Type*} [Ring R] :
    ((-1 : R) ^ N) ^ N = (-1 : R) ^ N := by
  rw [← pow_mul]
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hmul : (m + m) * (m + m) = 2 * ((m + m) * m) := by ring
    have hev : m + m = 2 * m := by ring
    rw [hmul, hev, pow_mul, pow_mul]
    simp
  · subst hm
    have hmul : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
    rw [hmul, pow_add, pow_add, pow_mul, pow_mul]
    simp

/-- Determinant of the `(N + 1) × (N + 1)` cyclic shift permutation matrix is `(-1)^N`. -/
private lemma det_finRotate_permMatrix (N : ℕ) {R : Type*} [CommRing R] :
    ((finRotate (N + 1)).permMatrix R).det = (-1 : R) ^ N := by
  rw [Matrix.det_permutation, sign_finRotate, Nat.add_sub_cancel]
  simp

/-- For `U ∈ (P⁺_N)^{n × n}` with `det U = T N`, the block circulant matrix
`blockCirculantFirstRow (fun k ↦ coeffMatrix U k)` has determinant `(-1)^N`. -/
theorem det_blockCirculantFirstRow_eq_neg_one_pow {n N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])} (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hdet : U.det = LaurentPolynomial.T (N : ℤ)) :
    (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).det =
      (-1 : R) ^ N := by
  let P : Matrix (Fin n) (Fin n) (Polynomial R) := U.map LaurentPolynomial.trunc
  have hPU : P.map Polynomial.toLaurent = U := by
    refine Matrix.ext fun i j ↦ ?_
    exact toLaurent_trunc_eq_of_isLaurentNonneg (hdeg i j).isLaurentNonneg
  have hPdet : P.det = Polynomial.X ^ N := by
    apply Polynomial.toLaurent_injective
    have hmap := (RingHom.map_det (Polynomial.toLaurent : Polynomial R →+* R[T;T⁻¹]) P).symm
    change (P.map Polynomial.toLaurent).det = P.det.toLaurent at hmap
    rw [hPU, hdet] at hmap
    rw [← hmap, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
  let σ : Equiv.Perm (Fin (N + 1)) := finRotate (N + 1)
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) R := σ.permMatrix R
  have hBpow : ∀ (k : ℕ) (r c : Fin (N + 1)),
      (B ^ k) r c = if c - r = Fin.ofNat (N + 1) k then 1 else 0 := by
    intro k r c
    have hpow : B ^ k = (σ ^ k).permMatrix R := by
      have hhom : B = Matrix.permMatrixHom σ⁻¹ (R := R) := by
        simp [B]
      have hpow' := (map_pow (Matrix.permMatrixHom (n := Fin (N + 1)) (R := R)) σ⁻¹ k).symm
      rw [← hhom, inv_pow, Matrix.permMatrixHom_apply, inv_inv] at hpow'
      exact hpow'
    rw [hpow, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      finRotate_pow_apply]
    have hEq : c ∈ some (r + Fin.ofNat (N + 1) k) ↔ c - r = Fin.ofNat (N + 1) k := by
      rw [Option.mem_def, Option.some.injEq, sub_eq_iff_eq_add', eq_comm]
    simp only [hEq]
  let e : Fin (N + 1) × Fin n ≃ Fin n × Fin (N + 1) := Equiv.prodComm (Fin (N + 1)) (Fin n)
  have hreindex :
      (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).reindex e e =
        Matrix.comp (Fin n) (Fin n) (Fin (N + 1)) (Fin (N + 1)) R
          (P.map (Polynomial.aeval B)) := by
    refine Matrix.ext fun p q ↦ ?_
    rcases p with ⟨a, r⟩
    rcases q with ⟨b, c⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ)) (r, a) (c, b) = _
    rw [blockCirculantFirstRow_apply, Matrix.comp_apply]
    dsimp only
    rw [Matrix.map_apply]
    dsimp only [P]
    rw [Matrix.map_apply,
      Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt
        (natDegree_trunc_le_of_isPolyDegLe (hdeg a b)) (Nat.lt_succ_self N))]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hBpow]
    rw [← Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
      (LaurentPolynomial.trunc (U a b)).coeff k *
        if c - r = Fin.ofNat (N + 1) k then (1 : R) else 0),
      Finset.sum_eq_single (c - r)]
    · have hof : Fin.ofNat (N + 1) (c - r : Fin (N + 1)).1 = c - r := by
        ext
        simp
      rw [hof]
      simp only [↓reduceIte, mul_one, coeffMatrix_apply]
      rw [LaurentPolynomial.coeff_trunc]
    · intro k _ hk
      have hof : Fin.ofNat (N + 1) k.1 = k := by
        ext
        simp
      rw [hof]
      simp [hk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  calc
    (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).det
        = ((blockCirculantFirstRow
            (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).reindex e e).det :=
          (Matrix.det_reindex_self e _).symm
    _ = (Matrix.comp (Fin n) (Fin n) (Fin (N + 1)) (Fin (N + 1)) R
          (P.map (Polynomial.aeval B))).det := by rw [hreindex]
    _ = (Polynomial.aeval B P.det).det := Matrix.det_comp_map_aeval B P
    _ = (B ^ N).det := by rw [hPdet, map_pow, Polynomial.aeval_X]
    _ = (-1 : R) ^ N := by
          rw [Matrix.det_pow, det_finRotate_permMatrix, neg_one_pow_mul_self]

/-- For `U ∈ (P⁺_N)^{n × n}` with `det U = T N`, the `n(N + 1) × n(N + 1)` block circulant
matrix `W` has determinant `(-1)^N`. -/
theorem det_blockCirculantMatrix_eq_neg_one_pow {n N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])} (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hdet : U.det = LaurentPolynomial.T (N : ℤ)) :
    (blockCirculantMatrix (N := N) U).det = (-1 : R) ^ N := by
  rw [blockCirculantMatrix_def, Matrix.det_reindex_self]
  exact det_blockCirculantFirstRow_eq_neg_one_pow hdeg hdet

/-- For the constructed polynomial matrix `U = sec3MatrixPoly γ`, `det W = (-1)^N`. -/
theorem det_blockCirculantMatrix_sec3MatrixPoly {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    (blockCirculantMatrix (N := N) (sec3MatrixPoly γ)).det = (-1 : R) ^ N :=
  have hthm := sec3MatrixPoly_theorem hdet
  det_blockCirculantMatrix_eq_neg_one_pow hthm.1 hthm.2.2.2.2.1

end Determinants

/-! ### 2. Remark 1 over characteristic `2` -/

section RemarkOne

/-- Remark 1: over any commutative ring of characteristic `2`, `W₀ = U(-1)` collapses to `I_n`. -/
theorem evalMatrixNegOne_sec3MatrixPoly_of_char_two {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] [CharP R 2] {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    evalMatrixNegOne (sec3MatrixPoly γ) = 1 := by
  rw [evalMatrixNegOne_eq_evalMatrixOne_of_char_two, (sec3MatrixPoly_theorem hdet).2.2.1]

/-- Over `ZMod 2` with `n = 2`, `N = 2`, and `γ = (1, 1)`, `det Δ^(3) ≠ 0`, `W₀ = I₂`, and the
`6 × 6` block circulant orthogonal matrix `W` is nontrivial (`W ≠ I₆`). -/
theorem remark1_zmod2_witness :
    let γ : Fin 1 → Fin 2 → ZMod 2 := fun _ _ ↦ 1
    (deltaSec3 (n := 2) γ).det ≠ 0 ∧
    evalMatrixNegOne (sec3MatrixPoly (n := 2) γ) = 1 ∧
    IsOrthogonal (blockCirculantMatrix (N := 2) (sec3MatrixPoly (n := 2) γ)) ∧
    blockCirculantMatrix (N := 2) (sec3MatrixPoly (n := 2) γ) ≠ 1 := by
  let γ : Fin 1 → Fin 2 → ZMod 2 := fun _ _ ↦ 1
  let D3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2)
    then 1 else 0
  have hdelta_eq : deltaSec3 (n := 2) γ = D3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hdet_val : (deltaSec3 (n := 2) γ).det = (1 : ZMod 2) := by
    rw [hdelta_eq, Matrix.det_fin_three]
    decide
  have hdet0 : (deltaSec3 (n := 2) γ).det ≠ 0 := by rw [hdet_val]; decide
  have hunit : IsUnit (deltaSec3 (n := 2) γ).det := by
    rw [hdet_val]
    exact isUnit_one
  have hthm := sec3MatrixPoly_theorem hunit
  have hW0 : evalMatrixNegOne (sec3MatrixPoly (n := 2) γ) = 1 :=
    evalMatrixNegOne_sec3MatrixPoly_of_char_two hunit
  let t1 : (ZMod 2)[T;T⁻¹] := LaurentPolynomial.T 1
  let t2 : (ZMod 2)[T;T⁻¹] := LaurentPolynomial.T 2
  let U0 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[T;T⁻¹]) :=
    Matrix.of fun i j ↦ if i = j then 1 + t1 + t2 else 1 + t2
  have hU0_00 : U0 0 0 = 1 + t1 + t2 := rfl
  have hU0_01 : U0 0 1 = 1 + t2 := rfl
  have hU0_10 : U0 1 0 = 1 + t2 := rfl
  have hU0_11 : U0 1 1 = 1 + t1 + t2 := rfl
  have h1deg : IsPolyDegLe 2 (1 : (ZMod 2)[T;T⁻¹]) := isPolyDegLe_one 2
  have ht1deg : IsPolyDegLe 2 t1 := isPolyDegLe_T_natCast (by decide)
  have ht2deg : IsPolyDegLe 2 t2 := isPolyDegLe_T_natCast (by decide)
  have hU0deg : ∀ i j, IsPolyDegLe 2 (U0 i j) := by
    intro i j
    dsimp only [U0, Matrix.of_apply]
    split_ifs
    · exact (h1deg.add ht1deg).add ht2deg
    · exact h1deg.add ht2deg
  have h2eq0 : (2 : (ZMod 2)[T;T⁻¹]) = 0 := by
    rw [← map_ofNat (LaurentPolynomial.C : ZMod 2 →+* (ZMod 2)[T;T⁻¹]) 2,
      show (2 : ZMod 2) = 0 from rfl, map_zero]
  have ht1_inv : t1 * LaurentPolynomial.invert t1 = 1 := by
    dsimp only [t1]
    rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]
  have ht1_m2 : t1 * LaurentPolynomial.invert t2 = LaurentPolynomial.invert t1 := by
    dsimp only [t1, t2]
    rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, LaurentPolynomial.invert_T,
      show (1 : ℤ) + -2 = -1 by omega]
  have ht2_m1 : t2 * LaurentPolynomial.invert t1 = t1 := by
    dsimp only [t1, t2]
    rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, show (2 : ℤ) + -1 = 1 by omega]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hU0para : IsParaunitary U0 := by
    have hdiag : (1 + t1 + t2) * LaurentPolynomial.invert (1 + t1 + t2) +
        (1 + t2) * LaurentPolynomial.invert (1 + t2) = 1 := by
      simp only [map_add, map_one]
      have hring :
          (1 + t1 + t2) * (1 + LaurentPolynomial.invert t1 + LaurentPolynomial.invert t2) +
            (1 + t2) * (1 + LaurentPolynomial.invert t2) =
          t1 * LaurentPolynomial.invert t1 +
            (t1 * LaurentPolynomial.invert t2 + LaurentPolynomial.invert t1) +
            (t2 * LaurentPolynomial.invert t1 + t1) +
            2 * (1 + LaurentPolynomial.invert t2 + t2 + t2 * LaurentPolynomial.invert t2) := by
        ring
      rw [hring, ht1_inv, ht1_m2, ht2_m1, h2eq0, zero_mul, add_zero,
        ← two_mul (LaurentPolynomial.invert t1), h2eq0, zero_mul, add_zero,
        ← two_mul t1, h2eq0, zero_mul, add_zero]
    have hoff : (1 + t1 + t2) * LaurentPolynomial.invert (1 + t2) +
        (1 + t2) * LaurentPolynomial.invert (1 + t1 + t2) = 0 := by
      simp only [map_add, map_one]
      have hring :
          (1 + t1 + t2) * (1 + LaurentPolynomial.invert t2) +
            (1 + t2) * (1 + LaurentPolynomial.invert t1 + LaurentPolynomial.invert t2) =
          (t1 + t2 * LaurentPolynomial.invert t1) +
            (LaurentPolynomial.invert t1 + t1 * LaurentPolynomial.invert t2) +
            2 * (1 + t2 + LaurentPolynomial.invert t2 + t2 * LaurentPolynomial.invert t2) := by
        ring
      rw [hring, ht2_m1, ht1_m2, h2eq0, zero_mul, add_zero, ← two_mul t1, h2eq0, zero_mul,
        zero_add, ← two_mul (LaurentPolynomial.invert t1), h2eq0, zero_mul]
    rw [isParaunitary_iff]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, paraConj_apply, paraConj_apply]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [hU0_00, hU0_01, Matrix.one_apply_eq]
      exact hdiag
    · rw [hU0_00, hU0_01, hU0_10, hU0_11, Matrix.one_apply_ne (by decide)]
      exact hoff
    · rw [hU0_00, hU0_01, hU0_10, hU0_11, Matrix.one_apply_ne (by decide), add_comm]
      exact hoff
    · rw [hU0_10, hU0_11, Matrix.one_apply_eq, add_comm]
      exact hdiag
  have hU0ev : evalMatrixOne U0 = 1 := by
    have ht1_ev : t1.evalOne = 1 := LaurentPolynomial.evalOne_T 1
    have ht2_ev : t2.evalOne = 1 := LaurentPolynomial.evalOne_T 2
    refine Matrix.ext fun i j ↦ ?_
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rw [evalMatrixOne_apply, hU0_00, map_add, map_add, map_one, ht1_ev, ht2_ev,
        Matrix.one_apply_eq]
      decide
    · rw [evalMatrixOne_apply, hU0_01, map_add, map_one, ht2_ev, Matrix.one_apply_ne (by decide)]
      decide
    · rw [evalMatrixOne_apply, hU0_10, map_add, map_one, ht2_ev, Matrix.one_apply_ne (by decide)]
      decide
    · rw [evalMatrixOne_apply, hU0_11, map_add, map_add, map_one, ht1_ev, ht2_ev,
        Matrix.one_apply_eq]
      decide
  have hU0det : U0.det = LaurentPolynomial.T (2 : ℤ) := by
    rw [Matrix.det_fin_two, hU0_00, hU0_01, hU0_10, hU0_11]
    have ht1sq : t1 * t1 = t2 := by
      dsimp only [t1, t2]
      rw [← LaurentPolynomial.T_add]
      rfl
    have hring : (1 + t1 + t2) * (1 + t1 + t2) - (1 + t2) * (1 + t2) =
        t1 * t1 + 2 * (t1 * (1 + t2)) := by ring
    rw [hring, ht1sq, h2eq0, zero_mul, add_zero]
  have hU0pos : ∀ i j, IsLaurentNonneg
      ((genMatrix (n := 2) (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix 2 2 (R := ZMod 2) * U0)) i j) := by
    let G := genMatrix (n := 2) (fun i : Fin 1 ↦ genLaurent (γ i))
    let D := diagShiftMatrix 2 2 (R := ZMod 2)
    have hζ : genLaurent (γ 0) = LaurentPolynomial.invert t1 + LaurentPolynomial.invert t2 := by
      rw [genLaurent_def, Fin.sum_univ_two]
      simp [γ, t1, t2, LaurentPolynomial.invert_T]
    have hD0 : ∀ j, (D * U0) 0 j = U0 0 j := fun j ↦ by
      simp [D, diagShiftMatrix_def, Matrix.diagonal_mul, show (0 : Fin 2) ≠ lastIdx 2 by decide]
    have ht_m2 : (LaurentPolynomial.T (-(2 : ℕ) : ℤ) : (ZMod 2)[T;T⁻¹]) =
        LaurentPolynomial.invert t2 := by
      simp [t2, LaurentPolynomial.invert_T]
    have hD1 : ∀ j, (D * U0) 1 j = LaurentPolynomial.invert t2 * U0 1 j := fun j ↦ by
      dsimp only [D]
      rw [diagShiftMatrix_def, Matrix.diagonal_mul, ite_eq_left (by decide), ht_m2]
    have hrow0 : ∀ j, (G * (D * U0)) 0 j = U0 0 j := fun j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hG00 : G 0 0 = 1 := genMatrix_apply_self _ 0
      have hG01 : G 0 1 = 0 := genMatrix_apply_of_ne_last_of_ne _ (by decide) (by decide)
      rw [hG00, hG01, one_mul, zero_mul, add_zero, hD0]
    have hG10 : G 1 0 = genLaurent (γ 0) := by
      change G (lastIdx 2) (castPredFin 0) = _
      exact genMatrix_apply_last_castPred _ 0
    have hG11 : G 1 1 = 1 := genMatrix_apply_self _ 1
    have h10 : (G * (D * U0)) 1 0 = 1 + t1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hG10, hG11, one_mul, hζ, hD0, hD1, hU0_00, hU0_10]
      have hring :
          (LaurentPolynomial.invert t1 + LaurentPolynomial.invert t2) * (1 + t1 + t2) +
            LaurentPolynomial.invert t2 * (1 + t2) =
          t1 * LaurentPolynomial.invert t1 + t2 * LaurentPolynomial.invert t1 +
            (LaurentPolynomial.invert t1 + t1 * LaurentPolynomial.invert t2) +
            2 * (LaurentPolynomial.invert t2 + t2 * LaurentPolynomial.invert t2) := by ring
      rw [hring, ht1_inv, ht2_m1, ht1_m2, h2eq0, zero_mul, add_zero,
        ← two_mul (LaurentPolynomial.invert t1), h2eq0, zero_mul, add_zero]
    have h11 : (G * (D * U0)) 1 1 = t1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hG10, hG11, one_mul, hζ, hD0, hD1, hU0_01, hU0_11]
      have hring :
          (LaurentPolynomial.invert t1 + LaurentPolynomial.invert t2) * (1 + t2) +
            LaurentPolynomial.invert t2 * (1 + t1 + t2) =
          t2 * LaurentPolynomial.invert t1 +
            (LaurentPolynomial.invert t1 + t1 * LaurentPolynomial.invert t2) +
            2 * (LaurentPolynomial.invert t2 + t2 * LaurentPolynomial.invert t2) := by ring
      rw [hring, ht2_m1, ht1_m2, h2eq0, zero_mul, add_zero,
        ← two_mul (LaurentPolynomial.invert t1), h2eq0, zero_mul, add_zero]
    intro i j
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · change IsLaurentNonneg ((G * (D * U0)) 0 0)
      rw [hrow0 0]
      exact (hU0deg 0 0).isLaurentNonneg
    · change IsLaurentNonneg ((G * (D * U0)) 0 1)
      rw [hrow0 1]
      exact (hU0deg 0 1).isLaurentNonneg
    · change IsLaurentNonneg ((G * (D * U0)) 1 0)
      rw [h10]
      exact isLaurentNonneg_one.add (isLaurentNonneg_T_natCast 1)
    · change IsLaurentNonneg ((G * (D * U0)) 1 1)
      rw [h11]
      exact isLaurentNonneg_T_natCast 1
  have hUeq : sec3MatrixPoly (n := 2) γ = U0 :=
    (hthm.2.2.2.2.2.2.2 U0 hU0deg hU0pos hU0ev hU0para hU0det).symm
  have hu11 : sec3MatrixPoly (n := 2) γ 1 1 = 1 + t1 + t2 := by
    rw [hUeq, hU0_11]
  have hWentry : blockCirculantMatrix (N := 2) (sec3MatrixPoly (n := 2) γ) 1 3 = 1 := by
    have hidx0 : (blockCirculantIndexEquiv 2 2).symm 1 = (0, 1) := by decide
    have hidx1 : (blockCirculantIndexEquiv 2 2).symm 3 = (1, 1) := by decide
    rw [blockCirculantMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hidx0, hidx1,
      blockCirculantFirstRow_apply, show (1 : Fin 3) - 0 = 1 by decide, coeffMatrix_apply,
      hu11]
    simp only [t1, t2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.coeff_one, LaurentPolynomial.T_apply]
    decide
  have hWne : blockCirculantMatrix (N := 2) (sec3MatrixPoly (n := 2) γ) ≠ 1 := by
    intro hEq
    have h13 := congrFun (congrFun hEq 1) 3
    rw [hWentry, Matrix.one_apply_ne (by decide)] at h13
    exact one_ne_zero h13
  exact ⟨hdet0, hW0, hthm.2.2.2.2.2.2.1, hWne⟩

end RemarkOne

/-! ### 3. Nonvanishing of the last row of `U_N` -/

section LastRowNonzero

/-- For any polynomial matrix `U ∈ (P⁺_N)^{n × n}` satisfying `G D_N U ∈ P⁺` and `IsParaunitary U`,
the `(lastIdx n)`-th row of `coeffMatrix U N` pairs with the `(lastIdx n)`-th row of
`coeffMatrix (G D_N U) 0` to `1`. -/
theorem sum_coeffMatrix_mul_coeffMatrix_last_eq_one {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {ζ : Fin (n - 1) → R[T;T⁻¹]} {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])}
    (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hpos : ∀ i j, IsLaurentNonneg ((genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) i j))
    (hpara : IsParaunitary U) :
    ∑ j : Fin n,
      coeffMatrix (genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) 0 (lastIdx n) j *
        coeffMatrix U N (lastIdx n) j = 1 := by
  let A := genMatrix ζ * (diagShiftMatrix n N (R := R) * U)
  let V : Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
    (LaurentPolynomial.T (N : ℤ) : R[T;T⁻¹]) • paraConj U
  have hVdeg : ∀ i j, IsPolyDegLe N (V i j) := fun i j ↦ by
    simpa [V, Matrix.smul_apply, smul_eq_mul] using T_mul_invert_mem_isPolyDegLe (hdeg j i)
  have hAV : A * V =
      (LaurentPolynomial.T (N : ℤ) : R[T;T⁻¹]) • (genMatrix ζ * diagShiftMatrix n N) := by
    calc
      A * V = genMatrix ζ * (diagShiftMatrix n N (R := R) * (U * V)) := by
            simp only [A, Matrix.mul_assoc]
      _ = genMatrix ζ * (diagShiftMatrix n N (R := R) *
            ((LaurentPolynomial.T (N : ℤ) : R[T;T⁻¹]) • (U * paraConj U))) := by
            simp only [V, Matrix.mul_smul]
      _ = (LaurentPolynomial.T (N : ℤ) : R[T;T⁻¹]) • (genMatrix ζ * diagShiftMatrix n N) := by
            rw [isParaunitary_iff.mp hpara, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hAV_last : (A * V) (lastIdx n) (lastIdx n) = 1 := by
    rw [hAV, Matrix.smul_apply, Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
    have hsum : ∑ k : Fin (n - 1),
        genMatrix ζ (lastIdx n) (castPredFin k) *
          diagShiftMatrix n N (R := R) (castPredFin k) (lastIdx n) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [diagShiftMatrix_def, castPredFin_ne_lastIdx k]
    rw [hsum, zero_add, genMatrix_apply_self, one_mul, diagShiftMatrix_def,
      Matrix.diagonal_apply_eq, ite_eq_left rfl, smul_eq_mul,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hcoeff0 : coeffMatrix (A * V) 0 (lastIdx n) (lastIdx n) = 1 := by
    rw [coeffMatrix_apply, hAV_last, LaurentPolynomial.coeff_one, ite_eq_left rfl]
  have hmul0 : coeffMatrix (A * V) 0 (lastIdx n) (lastIdx n) =
      ∑ j : Fin n, coeffMatrix A 0 (lastIdx n) j * coeffMatrix V 0 j (lastIdx n) := by
    rw [coeffMatrix_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeffMatrix_apply, coeffMatrix_apply,
      coeff_mul_of_isPolyDegLe_right (A (lastIdx n) j) (hVdeg j (lastIdx n)) 0,
      Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have hkpos : (0 : ℤ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
      rw [(hpos (lastIdx n) j).coeff_eq_zero (by omega), zero_mul]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  have hV0 : ∀ j : Fin n,
      coeffMatrix V 0 j (lastIdx n) = coeffMatrix U N (lastIdx n) j := fun j ↦ by
    rw [coeffMatrix_apply]
    dsimp only [V]
    rw [Matrix.smul_apply, smul_eq_mul, paraConj_apply,
      coeff_T_mul_invert N _ 0, sub_zero, coeffMatrix_apply]
  rw [← hcoeff0, hmul0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hV0 j]

/-- Over any nontrivial commutative ring, the last row of `U_N` (`coeffMatrix U N`) cannot be all
zeros. -/
theorem exists_coeffMatrix_last_ne_zero {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    [Nontrivial R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])}
    (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hpos : ∀ i j, IsLaurentNonneg ((genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) i j))
    (hpara : IsParaunitary U) :
    ∃ j : Fin n, coeffMatrix U N (lastIdx n) j ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have h1 := sum_coeffMatrix_mul_coeffMatrix_last_eq_one hdeg hpos hpara
  have hsum0 : ∑ j : Fin n,
      coeffMatrix (genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) 0 (lastIdx n) j *
        coeffMatrix U N (lastIdx n) j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, mul_zero]
  rw [hsum0] at h1
  exact zero_ne_one h1

/-- For `U = sec3MatrixPoly γ` over any nontrivial commutative ring, the last row of `U_N` has a
nonzero entry. -/
theorem exists_coeffMatrix_sec3MatrixPoly_last_ne_zero {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] [Nontrivial R] {γ : Fin (n - 1) → Fin N → R}
    (hdet : IsUnit (deltaSec3 γ).det) :
    ∃ j : Fin n, coeffMatrix (sec3MatrixPoly γ) N (lastIdx n) j ≠ 0 :=
  have hthm := sec3MatrixPoly_theorem hdet
  exists_coeffMatrix_last_ne_zero hthm.1 hthm.2.1 hthm.2.2.2.1

end LastRowNonzero

/-! ### 4. Section 4 generator reconstruction `\eqref{zeta}` and repaired converse -/

section Reconstruction

/-- Reversed polynomial `(T N * invert p).trunc` in `R[X]`. For `p ∈ P⁺_N`, this represents the
polynomial `t^N \widetilde{p}(t)`. -/
noncomputable def revPoly (N : ℕ) {R : Type*} [CommRing R] (p : R[T;T⁻¹]) : Polynomial R :=
  (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p).trunc

/-- Unfolding characterization of `revPoly`. -/
theorem revPoly_def (N : ℕ) {R : Type*} [CommRing R] (p : R[T;T⁻¹]) :
    revPoly N p = (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p).trunc :=
  rfl

/-- Embedding `revPoly N p` back into `R[T;T⁻¹]` recovers `T N * invert p` when `p ∈ P⁺_N`. -/
theorem toLaurent_revPoly_of_isPolyDegLe {N : ℕ} {R : Type*} [CommRing R] {p : R[T;T⁻¹]}
    (hp : IsPolyDegLe N p) :
    (revPoly N p).toLaurent = LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p :=
  toLaurent_trunc_eq_of_isLaurentNonneg (T_mul_invert_mem_isPolyDegLe hp).isLaurentNonneg

/-- Constant coefficient of `revPoly N p` is `p.coeff N`. -/
theorem coeff_revPoly_zero (N : ℕ) {R : Type*} [CommRing R] (p : R[T;T⁻¹]) :
    (revPoly N p).coeff 0 = p.coeff (N : ℤ) := by
  rw [revPoly_def, LaurentPolynomial.coeff_trunc, coeff_T_mul_invert, Nat.cast_zero, sub_zero]

/-- Coefficients of `revPoly N p` at `m : ℕ` equal `p.coeff (N - m)`. -/
@[simp]
theorem coeff_revPoly (N : ℕ) {R : Type*} [CommRing R] (p : R[T;T⁻¹]) (m : ℕ) :
    (revPoly N p).coeff m = p.coeff ((N : ℤ) - m) := by
  rw [revPoly_def, LaurentPolynomial.coeff_trunc, coeff_T_mul_invert]

/-- Reconstructed generator coefficient `γ_{i, k+1}` extracted from column `j` of `U` via the
formal power series quotient `\eqref{zeta}`:
`[ \widetilde{u_{ij}}(t) (t^N \widetilde{u_{nj}}(t))⁻¹ ]⁻`. -/
noncomputable def reconstructCoeff {n : ℕ} [NeZero n] (N : ℕ) {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) (j : Fin n) (i : Fin (n - 1)) (k : Fin N) : F :=
  PowerSeries.coeff (N - 1 - k.1)
    (((revPoly N (U (castPredFin i) j) : Polynomial F) : PowerSeries F) *
      ((revPoly N (U (lastIdx n) j) : Polynomial F) : PowerSeries F)⁻¹)

/-- Unfolding characterization of `reconstructCoeff`. -/
theorem reconstructCoeff_def {n : ℕ} [NeZero n] (N : ℕ) {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) (j : Fin n) (i : Fin (n - 1)) (k : Fin N) :
    reconstructCoeff N U j i k = PowerSeries.coeff (N - 1 - k.1)
      (((revPoly N (U (castPredFin i) j) : Polynomial F) : PowerSeries F) *
        ((revPoly N (U (lastIdx n) j) : Polynomial F) : PowerSeries F)⁻¹) :=
  rfl

/-- Reconstructed generator Laurent polynomial `ζ_i(t) = ∑_{k=1}^N γ_{ik} t^{-k}` from column
`j` of `U` via `\eqref{zeta}`. -/
noncomputable def reconstructGen {n : ℕ} [NeZero n] (N : ℕ) {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) (j : Fin n) (i : Fin (n - 1)) : F[T;T⁻¹] :=
  genLaurent (reconstructCoeff N U j i)

/-- Unfolding characterization of `reconstructGen`. -/
theorem reconstructGen_def {n : ℕ} [NeZero n] (N : ℕ) {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) (j : Fin n) (i : Fin (n - 1)) :
    reconstructGen N U j i = genLaurent (reconstructCoeff N U j i) :=
  rfl

/-- Every reconstructed generator `reconstructGen N U j i` lies in `P⁻_N`. -/
theorem isLaurentNegDegLe_reconstructGen {n : ℕ} [NeZero n] (N : ℕ) {F : Type*} [Field F]
    (U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) (j : Fin n) (i : Fin (n - 1)) :
    IsLaurentNegDegLe N (reconstructGen N U j i) :=
  isLaurentNegDegLe_genLaurent _

private lemma powerSeries_coeff_lt_mul_cancel {N : ℕ} {F : Type*} [Field F]
    {a q r : PowerSeries F} (hq : PowerSeries.constantCoeff q ≠ 0) :
    (∀ m : ℕ, m < N → PowerSeries.coeff m (a * q) = PowerSeries.coeff m r) ↔
      (∀ m : ℕ, m < N → PowerSeries.coeff m a = PowerSeries.coeff m (r * q⁻¹)) := by
  constructor
  · intro h m hm
    have hmul : PowerSeries.coeff m (r * q⁻¹) = PowerSeries.coeff m ((a * q) * q⁻¹) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hxy1 : xy.1 ≤ m := by
        have hsum := Finset.mem_antidiagonal.mp hxy
        omega
      rw [h xy.1 (lt_of_le_of_lt hxy1 hm)]
    rw [hmul, mul_assoc, PowerSeries.mul_inv_cancel q hq, mul_one]
  · intro h m hm
    have hmul : PowerSeries.coeff m (a * q) = PowerSeries.coeff m ((r * q⁻¹) * q) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hxy1 : xy.1 ≤ m := by
        have hsum := Finset.mem_antidiagonal.mp hxy
        omega
      rw [h xy.1 (lt_of_le_of_lt hxy1 hm)]
    rw [hmul, mul_assoc, PowerSeries.inv_mul_cancel q hq, mul_one]

/-- Polynomial `∑_{k=0}^{N-1} δ_k X^{N-1-k}` representing `t^N * genLaurent δ`. -/
private noncomputable def shiftGenPoly {N : ℕ} {R : Type*} [Semiring R] (δ : Fin N → R) :
    Polynomial R :=
  ∑ k : Fin N, Polynomial.C (δ k) * Polynomial.X ^ (N - 1 - k.1)

private lemma toLaurent_shiftGenPoly {N : ℕ} {R : Type*} [CommSemiring R] (δ : Fin N → R) :
    (shiftGenPoly δ).toLaurent = LaurentPolynomial.T (N : ℤ) * genLaurent δ := by
  simp only [shiftGenPoly, genLaurent_def, map_sum, map_mul, map_pow, Polynomial.toLaurent_C,
    Polynomial.toLaurent_X, LaurentPolynomial.T_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_one, ← mul_assoc (LaurentPolynomial.T (N : ℤ)), LaurentPolynomial.T_mul, mul_assoc,
    ← LaurentPolynomial.T_add]
  have hk := k.isLt
  have hexp : ((N - 1 - k.1 : ℕ) : ℤ) = -((k : ℤ) + 1) + N := by omega
  rw [hexp, add_comm]

private lemma coeff_shiftGenPoly {N : ℕ} {R : Type*} [Semiring R] (δ : Fin N → R) (m : ℕ) :
    (shiftGenPoly δ).coeff m = if h : m < N then δ ⟨N - 1 - m, by omega⟩ else 0 := by
  rw [shiftGenPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m < N
  · have hsum : ∑ k : Fin N, δ k * (if m = N - 1 - k.1 then (1 : R) else 0) =
        δ ⟨N - 1 - m, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨N - 1 - m, by omega⟩]
      · dsimp only
        split_ifs with hcond
        · exact mul_one _
        · exfalso; exact hcond (by omega)
      · intro k _ hk
        have hne : m ≠ N - 1 - k.1 := by
          intro hEq
          apply hk
          exact Fin.ext (by dsimp only; have := k.isLt; omega)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp only [hm, ↓reduceDIte, hsum]
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : m ≠ N - 1 - k.1 := by omega
    simp [hne]

/-- **Characterization of `\eqref{zeta}`**: for any coefficient tuple `δ : Fin N → F`,
`genLaurent δ * (t^N \widetilde{u_{nj}}) - \widetilde{u_{ij}} ∈ P⁺` holds if and only if
`δ = reconstructCoeff N U j i`. -/
theorem isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructCoeff {n N : ℕ} [NeZero n]
    {F : Type*} [Field F] {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])}
    (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    {j : Fin n} (hj : coeffMatrix U N (lastIdx n) j ≠ 0) (i : Fin (n - 1)) (δ : Fin N → F) :
    IsLaurentNonneg
        (genLaurent δ * (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
          LaurentPolynomial.invert (U (castPredFin i) j)) ↔
      δ = reconstructCoeff N U j i := by
  let a : PowerSeries F := (shiftGenPoly δ : PowerSeries F)
  let q : PowerSeries F := (revPoly N (U (lastIdx n) j) : PowerSeries F)
  let r : PowerSeries F := (revPoly N (U (castPredFin i) j) : PowerSeries F)
  have hq0 : PowerSeries.constantCoeff q ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_revPoly_zero]
    simpa [coeffMatrix_apply] using hj
  have hshift_eq :
      (shiftGenPoly δ * revPoly N (U (lastIdx n) j) - revPoly N (U (castPredFin i) j)).toLaurent =
        LaurentPolynomial.T (N : ℤ) *
          (genLaurent δ *
              (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
            LaurentPolynomial.invert (U (castPredFin i) j)) := by
    rw [map_sub, map_mul, toLaurent_shiftGenPoly,
      toLaurent_revPoly_of_isPolyDegLe (hdeg (lastIdx n) j),
      toLaurent_revPoly_of_isPolyDegLe (hdeg (castPredFin i) j)]
    ring
  have hnonneg_iff :
      IsLaurentNonneg
          (genLaurent δ *
              (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
            LaurentPolynomial.invert (U (castPredFin i) j)) ↔
        ∀ m : ℕ, m < N → PowerSeries.coeff m (a * q) = PowerSeries.coeff m r := by
    constructor
    · intro hpos m hm
      have h0 : (LaurentPolynomial.T (N : ℤ) *
          (genLaurent δ *
              (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
            LaurentPolynomial.invert (U (castPredFin i) j))).coeff (m : ℤ) = 0 := by
        rw [LaurentPolynomial.coeff_T_mul]
        exact hpos ((m : ℤ) - N) (by omega)
      rw [← hshift_eq, coeff_toLaurent_natCast, Polynomial.coeff_sub, sub_eq_zero] at h0
      simpa [a, q, r, ← Polynomial.coe_mul, Polynomial.coeff_coe] using h0
    · intro hm k hk
      by_cases hkN : k < -(N : ℤ)
      · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        have h1 : (genLaurent δ *
            (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j))).coeff k =
            0 := by
          rw [mul_comm, coeff_mul_of_isPolyDegLe_left
            (T_mul_invert_mem_isPolyDegLe (hdeg (lastIdx n) j))]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [coeff_genLaurent_eq_zero_of_not_neg_mem δ (Or.inl (by omega)), mul_zero]
        have h2 : (LaurentPolynomial.invert (U (castPredFin i) j)).coeff k = 0 :=
          (isLaurentNegDegLe_invert_iff.mpr (hdeg (castPredFin i) j)).coeff_eq_zero (Or.inl hkN)
        rw [h1, h2, sub_zero]
      · have hm_lt : (k + (N : ℤ)).toNat < N := by omega
        have hk_eq : ((k + (N : ℤ)).toNat : ℤ) - N = k := by omega
        have heq := hm (k + (N : ℤ)).toNat hm_lt
        simp only [a, q, r, ← Polynomial.coe_mul, Polynomial.coeff_coe] at heq
        have hsub0 : (shiftGenPoly δ * revPoly N (U (lastIdx n) j) -
            revPoly N (U (castPredFin i) j)).coeff (k + (N : ℤ)).toNat = 0 := by
          rw [Polynomial.coeff_sub, heq, sub_self]
        rw [← coeff_toLaurent_natCast, hshift_eq, LaurentPolynomial.coeff_T_mul, hk_eq] at hsub0
        exact hsub0
  rw [hnonneg_iff, powerSeries_coeff_lt_mul_cancel hq0]
  constructor
  · intro h
    ext k
    have hk := h (N - 1 - k.1) (by have := k.isLt; omega)
    have hidx : N - 1 - (N - 1 - k.1) = k.1 := by have := k.isLt; omega
    simpa [a, q, r, Polynomial.coeff_coe, coeff_shiftGenPoly,
      show N - 1 - k.1 < N by have := k.isLt; omega, hidx, reconstructCoeff_def] using hk
  · intro h m hm
    subst h
    have hm' : N - 1 - (N - 1 - m) = m := by omega
    simp [a, q, r, Polynomial.coeff_coe, coeff_shiftGenPoly, hm, hm', reconstructCoeff_def]

/-- Equivalent form of `\eqref{zeta}` for any `p ∈ P⁻_N` with zero constant term. -/
theorem isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructGen {n N : ℕ} [NeZero n]
    {F : Type*} [Field F] {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])}
    (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    {j : Fin n} (hj : coeffMatrix U N (lastIdx n) j ≠ 0) (i : Fin (n - 1))
    {p : F[T;T⁻¹]} (hp : IsLaurentNegDegLe N p) (hp0 : p.coeff 0 = 0) :
    IsLaurentNonneg
        (p * (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
          LaurentPolynomial.invert (U (castPredFin i) j)) ↔
      p = reconstructGen N U j i := by
  let δ : Fin N → F := fun k ↦ p.coeff (-((k : ℤ) + 1))
  have hp_eq : p = genLaurent δ := by
    refine LaurentPolynomial.ext fun d ↦ ?_
    by_cases hd : -(N : ℤ) ≤ d ∧ d < 0
    · let k : Fin N := ⟨(-d - 1).toNat, by omega⟩
      have hk : -((k : ℤ) + 1) = d := by dsimp [k]; omega
      rw [← hk, coeff_genLaurent_neg_succ]
    · have h1 : p.coeff d = 0 := by
        rcases lt_or_ge d (-(N : ℤ)) with hlt | hge
        · exact hp.coeff_eq_zero (Or.inl hlt)
        · have hd0 : 0 ≤ d := by omega
          rcases eq_or_lt_of_le hd0 with rfl | hpos
          · exact hp0
          · exact hp.coeff_eq_zero (Or.inr hpos)
      have h2 : (genLaurent δ).coeff d = 0 :=
        coeff_genLaurent_eq_zero_of_not_neg_mem δ (by omega)
      rw [h1, h2]
  rw [hp_eq, reconstructGen_def, isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructCoeff hdeg hj]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    ext k
    have hcoeff := congrArg (fun f : F[T;T⁻¹] ↦ f.coeff (-((k : ℤ) + 1))) h
    simpa only [coeff_genLaurent_neg_succ] using hcoeff⟩

/-- Forward reconstruction: if `U ∈ (P⁺_N)^{n × n}` satisfies `G(ζ) D_N U ∈ P⁺`, `IsParaunitary U`,
`det U = t^N`, and `(U_N)_{n,j} ≠ 0`, then `\eqref{zeta}` recovers `γ` and `ζ`. -/
theorem reconstructCoeff_eq_of_poly_criterion {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin N → F} {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])}
    (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    (hpos : ∀ r c,
      IsLaurentNonneg ((genMatrix (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix n N (R := F) * U)) r c))
    (hpara : IsParaunitary U) (hdet : U.det = LaurentPolynomial.T (N : ℤ))
    {j : Fin n} (hj : coeffMatrix U N (lastIdx n) j ≠ 0) :
    reconstructCoeff N U j = γ := by
  let ζ := fun i ↦ genLaurent (γ i)
  let G := genMatrix ζ
  let GInv := genMatrix (-ζ)
  let D := diagShiftMatrix n N (R := F)
  let A := G * (D * U)
  have hAdet : A.det = 1 := by
    simp only [A, G, D, Matrix.det_mul, det_genMatrix, det_diagShiftMatrix, hdet, one_mul]
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hB_eq : paraConj GInv * (D * U) = paraConj A.adjugate := by
    have hmul : (paraConj GInv * (D * U)) * paraConj A = 1 := by
      calc
        (paraConj GInv * (D * U)) * paraConj A
            = paraConj GInv * ((D * (U * paraConj U)) * paraConj D * paraConj G) := by
              simp only [A, paraConj_mul, Matrix.mul_assoc]
        _ = paraConj GInv * ((D * paraConj D) * paraConj G) := by
              rw [isParaunitary_iff.mp hpara, Matrix.mul_one]
        _ = paraConj GInv * paraConj G := by
              rw [diagShiftMatrix_mul_paraConj_self, Matrix.one_mul]
        _ = 1 := by rw [← paraConj_mul, genMatrix_mul_neg, paraConj_one]
    calc
      paraConj GInv * (D * U)
          = (paraConj GInv * (D * U)) * 1 := (Matrix.mul_one _).symm
      _ = (paraConj GInv * (D * U)) * paraConj (A.adjugate * A) := by
            rw [Matrix.adjugate_mul, hAdet, one_smul, paraConj_one]
      _ = ((paraConj GInv * (D * U)) * paraConj A) * paraConj A.adjugate := by
            rw [paraConj_mul, ← Matrix.mul_assoc]
      _ = paraConj A.adjugate := by rw [hmul, Matrix.one_mul]
  funext i
  have hB_entry : IsLaurentNonpos ((paraConj GInv * (D * U)) (castPredFin i) j) := by
    rw [hB_eq, paraConj_apply, isLaurentNonpos_invert_iff]
    exact isLaurentNonneg_adjugate hpos j (castPredFin i)
  rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last] at hB_entry
  have hsum : ∑ k : Fin (n - 1),
      paraConj GInv (castPredFin i) (castPredFin k) * (D * U) (castPredFin k) j =
      U (castPredFin i) j := by
    rw [Finset.sum_eq_single i]
    · dsimp only [GInv, D]
      rw [paraConj_apply, genMatrix_apply_self, map_one, one_mul, diagShiftMatrix_def,
        Matrix.diagonal_mul]
      simp [castPredFin_ne_lastIdx i]
    · intro k _ hki
      dsimp only [GInv]
      rw [paraConj_apply, genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx k)
        (fun h ↦ hki (castPredFin_injective n h)), map_zero, zero_mul]
    · intro hi0; exact False.elim (hi0 (Finset.mem_univ i))
  have hlast_entry : (D * U) (lastIdx n) j =
      LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) j := by
    simp [D, diagShiftMatrix_def]
  rw [hsum] at hB_entry
  dsimp only [GInv] at hB_entry
  rw [paraConj_apply, genMatrix_apply_last_castPred, Pi.neg_apply, map_neg, hlast_entry]
    at hB_entry
  have hinv_pos := (isLaurentNonneg_invert_iff.mpr hB_entry).neg
  have heq :
      ζ i * (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j)) -
          LaurentPolynomial.invert (U (castPredFin i) j) =
        -LaurentPolynomial.invert
          (U (castPredFin i) j +
            -LaurentPolynomial.invert (ζ i) *
              (LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) j)) := by
    simp only [map_neg, map_add, map_mul, LaurentPolynomial.invert_T, neg_neg,
      LaurentPolynomial.involutive_invert (ζ i)]
    ring
  rw [← heq] at hinv_pos
  exact ((isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructCoeff hdeg hj i (γ i)).mp
    hinv_pos).symm

/-- Forward reconstruction of the Laurent generators `ζ_i` from column `j` via `\eqref{zeta}`. -/
theorem reconstructGen_eq_of_poly_criterion {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin N → F} {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])}
    (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    (hpos : ∀ r c,
      IsLaurentNonneg ((genMatrix (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix n N (R := F) * U)) r c))
    (hpara : IsParaunitary U) (hdet : U.det = LaurentPolynomial.T (N : ℤ))
    {j : Fin n} (hj : coeffMatrix U N (lastIdx n) j ≠ 0) (i : Fin (n - 1)) :
    reconstructGen N U j i = genLaurent (γ i) := by
  rw [reconstructGen_def, reconstructCoeff_eq_of_poly_criterion hdeg hpos hpara hdet hj]

/-- For `U = sec3MatrixPoly γ`, `\eqref{zeta}` applied to any column `j` with
`(U_N)_{n,j} ≠ 0` recovers `γ` identically. -/
theorem reconstructCoeff_sec3MatrixPoly {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin N → F} (hdet : (deltaSec3 γ).det ≠ 0)
    {j : Fin n} (hj : coeffMatrix (sec3MatrixPoly γ) N (lastIdx n) j ≠ 0) :
    reconstructCoeff N (sec3MatrixPoly γ) j = γ :=
  have hthm := sec3MatrixPoly_theorem_field hdet
  reconstructCoeff_eq_of_poly_criterion hthm.1 hthm.2.1 hthm.2.2.2.1 hthm.2.2.2.2.1 hj

/-- For `U = sec3MatrixPoly γ`, `\eqref{zeta}` applied to any column `j` with
`(U_N)_{n,j} ≠ 0` recovers `genLaurent (γ i)`. -/
theorem reconstructGen_sec3MatrixPoly {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin N → F} (hdet : (deltaSec3 γ).det ≠ 0)
    {j : Fin n} (hj : coeffMatrix (sec3MatrixPoly γ) N (lastIdx n) j ≠ 0) (i : Fin (n - 1)) :
    reconstructGen N (sec3MatrixPoly γ) j i = genLaurent (γ i) := by
  rw [reconstructGen_def, reconstructCoeff_sec3MatrixPoly hdet hj]

private lemma isLaurentNonneg_of_mul_of_coeff_zero_ne_zero {N : ℕ} {F : Type*} [Field F]
    {q x : F[T;T⁻¹]} (hx : IsPolyDegLe N x) (hx0 : x.coeff 0 ≠ 0)
    (hqx : IsLaurentNonneg (q * x)) : IsLaurentNonneg q := by
  by_contra hnot
  let S : Finset ℤ := q.coeff.support.filter (· < 0)
  have hS : S.Nonempty := by
    rw [isLaurentNonneg_def] at hnot
    push Not at hnot
    obtain ⟨k, hk, hqk⟩ := hnot
    exact ⟨k, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hqk, hk⟩⟩
  let k₀ : ℤ := S.min' hS
  have hk₀_mem : k₀ ∈ S := S.min'_mem hS
  have hk₀_lt : k₀ < 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hqk₀ : q.coeff k₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hk₀_mem).1
  have hmul : (q * x).coeff k₀ = q.coeff k₀ * x.coeff 0 := by
    rw [coeff_mul_of_isPolyDegLe_right q hx k₀, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      have hm_pos : 0 < (m : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h))
      have hqm : q.coeff (k₀ - (m : ℤ)) = 0 := by
        by_contra hne
        have hmem : k₀ - (m : ℤ) ∈ S :=
          Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, by omega⟩
        have hle := S.min'_le _ hmem
        omega
      rw [hqm, zero_mul]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  have h0 : (q * x).coeff k₀ = 0 := hqx k₀ hk₀_lt
  rw [hmul] at h0
  exact (mul_ne_zero hqk₀ hx0) h0

/-- For **any** paraunitary polynomial matrix `U ∈ (P⁺_N)^{n × n}` with `(U_N)_{n, j₀} ≠ 0`,
defining `ζ` from column `j₀` via `\eqref{zeta}` ensures `G(ζ) D_N U ∈ P⁺`. -/
theorem isLaurentNonneg_genMatrix_reconstruct_mul {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])} (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    (hpara : IsParaunitary U) {j₀ : Fin n} (hj₀ : coeffMatrix U N (lastIdx n) j₀ ≠ 0)
    (r c : Fin n) :
    IsLaurentNonneg ((genMatrix (reconstructGen N U j₀) *
      (diagShiftMatrix n N (R := F) * U)) r c) := by
  let ζ := reconstructGen N U j₀
  have hcol_first : ∀ i : Fin (n - 1),
      IsLaurentNonneg
        (ζ i * (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j₀)) -
          LaurentPolynomial.invert (U (castPredFin i) j₀)) := fun i ↦
    (isLaurentNonneg_mul_rev_sub_invert_iff_eq_reconstructCoeff hdeg hj₀ i
      (reconstructCoeff N U j₀ i)).mpr rfl
  rcases eq_castPredFin_or_eq_lastIdx r with ⟨r₀, rfl⟩ | rfl
  · rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
    have hsum : ∑ k : Fin (n - 1),
        genMatrix ζ (castPredFin r₀) (castPredFin k) *
          (diagShiftMatrix n N (R := F) * U) (castPredFin k) c = U (castPredFin r₀) c := by
      rw [Finset.sum_eq_single r₀]
      · rw [genMatrix_apply_self, one_mul, diagShiftMatrix_def, Matrix.diagonal_mul]
        simp [castPredFin_ne_lastIdx r₀]
      · intro k _ hkr
        rw [genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx r₀)
          (fun h ↦ hkr (castPredFin_injective n h).symm), zero_mul]
      · intro hr0; exact False.elim (hr0 (Finset.mem_univ r₀))
    rw [hsum, genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx r₀)
      (castPredFin_ne_lastIdx r₀), zero_mul, add_zero]
    exact (hdeg (castPredFin r₀) c).isLaurentNonneg
  · let xn := LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j₀)
    have hxn_deg : IsPolyDegLe N xn := T_mul_invert_mem_isPolyDegLe (hdeg (lastIdx n) j₀)
    have hxn0 : xn.coeff 0 ≠ 0 := by
      dsimp only [xn]
      rw [LaurentPolynomial.coeff_T_mul, zero_sub, LaurentPolynomial.invert_apply, neg_neg]
      exact hj₀
    have hentry :
        (genMatrix ζ * (diagShiftMatrix n N (R := F) * U)) (lastIdx n) c =
          (∑ i : Fin (n - 1), ζ i * U (castPredFin i) c) +
            LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) c := by
      rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
      simp only [genMatrix_apply_last_castPred, genMatrix_apply_self, one_mul, diagShiftMatrix_def,
        Matrix.diagonal_mul, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [castPredFin_ne_lastIdx i]
    rw [hentry]
    refine isLaurentNonneg_of_mul_of_coeff_zero_ne_zero hxn_deg hxn0 ?_
    have hpara_entry := congrFun (congrFun hpara.paraConj_mul_self j₀) c
    rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last] at hpara_entry
    simp only [paraConj_apply] at hpara_entry
    have htail : LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) c * xn =
        LaurentPolynomial.invert (U (lastIdx n) j₀) * U (lastIdx n) c := by
      dsimp only [xn]
      calc
        LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) c *
            (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U (lastIdx n) j₀))
            = (LaurentPolynomial.T (-(N : ℤ)) * LaurentPolynomial.T (N : ℤ)) *
                (LaurentPolynomial.invert (U (lastIdx n) j₀) * U (lastIdx n) c) := by ring
        _ = LaurentPolynomial.invert (U (lastIdx n) j₀) * U (lastIdx n) c := by
              rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    have hprod_eq :
        ((∑ i : Fin (n - 1), ζ i * U (castPredFin i) c) +
            LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) c) * xn =
          (1 : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) j₀ c +
            ∑ i : Fin (n - 1),
              (ζ i * xn - LaurentPolynomial.invert (U (castPredFin i) j₀)) *
                U (castPredFin i) c := by
      rw [add_mul, Finset.sum_mul, htail]
      have hlast_eq : LaurentPolynomial.invert (U (lastIdx n) j₀) * U (lastIdx n) c =
          (1 : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) j₀ c -
            ∑ i : Fin (n - 1),
              LaurentPolynomial.invert (U (castPredFin i) j₀) * U (castPredFin i) c :=
        eq_sub_of_add_eq' hpara_entry
      rw [hlast_eq, Finset.sum_congr rfl fun i _ ↦ show
          ζ i * U (castPredFin i) c * xn = ζ i * xn * U (castPredFin i) c by ring]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hprod_eq]
    have hdelta : IsLaurentNonneg ((1 : Matrix (Fin n) (Fin n) (F[T;T⁻¹])) j₀ c) := by
      by_cases hjc : j₀ = c
      · rw [hjc, Matrix.one_apply_eq]
        exact isLaurentNonneg_one
      · rw [Matrix.one_apply_ne hjc]
        exact isLaurentNonneg_zero
    exact hdelta.add (IsLaurentNonneg.sum fun i _ ↦
      (hcol_first i).mul (hdeg (castPredFin i) c).isLaurentNonneg)

/-- Column-independence of `\eqref{zeta}` whenever `U ∈ (P⁺_N)^{n × n}` is paraunitary with
`det U = t^N` (without assuming `U(1) = I_n`). -/
theorem reconstructCoeff_eq_of_det_eq_T {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])} (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    (hpara : IsParaunitary U) (hdet : U.det = LaurentPolynomial.T (N : ℤ))
    {j₀ j₁ : Fin n} (hj₀ : coeffMatrix U N (lastIdx n) j₀ ≠ 0)
    (hj₁ : coeffMatrix U N (lastIdx n) j₁ ≠ 0) :
    reconstructCoeff N U j₁ = reconstructCoeff N U j₀ :=
  reconstructCoeff_eq_of_poly_criterion hdeg
    (isLaurentNonneg_genMatrix_reconstruct_mul hdeg hpara hj₀) hpara hdet hj₁

/-- **Repaired Section 4 Converse**: if `U ∈ (P⁺_N)^{n × n}` satisfies `IsParaunitary U`,
`U(1) = I_n`, `det U = t^N`, and `(U_N)_{n, j₀} ≠ 0`, then setting `γ := reconstructCoeff N U j₀`
guarantees `(deltaSec3 γ).det ≠ 0`, `sec3MatrixPoly γ = U`, and column-independence of
`\eqref{zeta}` across every `j₁` with `(U_N)_{n, j₁} ≠ 0`. -/
theorem section4_converse_reconstruct {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {U : Matrix (Fin n) (Fin n) (F[T;T⁻¹])} (hdeg : ∀ r c, IsPolyDegLe N (U r c))
    (hpara : IsParaunitary U) (hev : evalMatrixOne U = 1)
    (hdet : U.det = LaurentPolynomial.T (N : ℤ))
    {j₀ : Fin n} (hj₀ : coeffMatrix U N (lastIdx n) j₀ ≠ 0) :
    let γ := reconstructCoeff N U j₀
    (deltaSec3 γ).det ≠ 0 ∧
    sec3MatrixPoly γ = U ∧
    (∀ j₁ : Fin n, coeffMatrix U N (lastIdx n) j₁ ≠ 0 → reconstructCoeff N U j₁ = γ) := by
  let γ := reconstructCoeff N U j₀
  have hpos : ∀ r c,
      IsLaurentNonneg ((genMatrix (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix n N (R := F) * U)) r c) :=
    isLaurentNonneg_genMatrix_reconstruct_mul hdeg hpara hj₀
  have hs1 : ∀ j, SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j (colsFromMat N U j) :=
    solvesS1WithEval_colsFromMat_of_poly_criterion hdeg hpos hev hpara hdet
  have hdet_ne : (deltaSec3 γ).det ≠ 0 :=
    (exists_solvesS1WithEval_iff_det_deltaSec3_ne_zero γ).mp fun j ↦ ⟨colsFromMat N U j, hs1 j⟩
  have hthm := sec3MatrixPoly_theorem_field hdet_ne
  have hUeq : sec3MatrixPoly γ = U :=
    (hthm.2.2.2.2.2.2.2 U hdeg hpos hev hpara hdet).symm
  exact ⟨hdet_ne, hUeq, fun j₁ hj₁ ↦ reconstructCoeff_eq_of_det_eq_T hdeg hpara hdet hj₀ hj₁⟩

end Reconstruction

end Papers.arxiv_2305_08167
