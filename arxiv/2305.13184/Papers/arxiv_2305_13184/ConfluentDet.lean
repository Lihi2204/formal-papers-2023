module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Confluent Vandermonde Determinant Identities

Algebraic confluent Vandermonde determinant identities over any commutative ring `R`, formalizing
the Forrester--Mezzadri--Taylor confluent determinant (`eq:crazy_det`) and the accompanying
interleaving permutation sign (Eq. (3.6)) from Mezzadri--Taylor (`arXiv:2305.13184v2`).

## Main declarations

* `Papers.«arxiv-2305.13184».pairedConfluentMat`,
  `Papers.«arxiv-2305.13184».pairedConfluentMat_apply`,
  `Papers.«arxiv-2305.13184».det_pairedConfluentMat`: the `(2 * n) × (2 * n)` paired confluent
  Vandermonde matrix and its determinant identity `det = (Matrix.vandermonde lam).det ^ 4`.
* `Papers.«arxiv-2305.13184».forresterConfluentMat`,
  `Papers.«arxiv-2305.13184».forresterConfluentMat_apply`,
  `Papers.«arxiv-2305.13184».det_forresterConfluentMat`,
  `Papers.«arxiv-2305.13184».det_forresterConfluentMat_eq`: the `(2 * m + 1) × (2 * m + 1)`
  Forrester--Mezzadri--Taylor confluent Jacobian matrix and its exact signed determinant
  `(-1) ^ (m * (m - 1) / 2) * det = (Matrix.vandermonde lam).det ^ 4`.
* `Papers.«arxiv-2305.13184».interleaveToBlockEquiv`,
  `Papers.«arxiv-2305.13184».interleaveToBlockEquiv_def`,
  `Papers.«arxiv-2305.13184».interleaveToBlockEquiv_even`,
  `Papers.«arxiv-2305.13184».interleaveToBlockEquiv_odd`,
  `Papers.«arxiv-2305.13184».sign_interleaveToBlockEquiv`: the permutation mapping interleaved
  tridiagonal variable order `[a_m, b_{m-1}, ..., b_0, a_0]` to block order
  `[a_0, ..., a_m, b_0, ..., b_{m-1}]`, with exact sign `(-1) ^ (m * (m - 1) / 2)`.

## Source correspondence

* `betaEnsembles_revised.tex`:
  - Eq. (3.6) — `interleaveToBlockEquiv`, `sign_interleaveToBlockEquiv`.
  - Eq. (3.9) (Forrester eq. (1.175)) — `forresterConfluentMat`,
    `det_forresterConfluentMat`, `det_forresterConfluentMat_eq`.
-/

@[expose] public section


namespace Papers.arxiv_2305_13184

open scoped Polynomial
open Finset

open Matrix

/-! ### Paired confluent Vandermonde determinant -/

section PairedConfluent

/-- The `(2 * n) × (2 * n)` paired confluent Vandermonde matrix over a commutative ring `R`,
with columns `(λ_j^r, r * λ_j^{r-1})` for `j = 0, ..., n - 1` and rows `r = 0, ..., 2n - 1`. -/
def pairedConfluentMat {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun r c ↦
    if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
    else if r.val = 0 then 0
    else (r.val : R) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1)

/-- Entrywise evaluation formula for `Papers.«arxiv-2305.13184».pairedConfluentMat`. -/
@[simp]
theorem pairedConfluentMat_apply {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R)
    (r c : Fin (2 * n)) :
    pairedConfluentMat lam r c =
      if c.val % 2 = 0 then (lam ⟨c.val / 2, by omega⟩) ^ r.val
      else if r.val = 0 then 0
      else (r.val : R) * (lam ⟨c.val / 2, by omega⟩) ^ (r.val - 1) :=
  rfl

private lemma poly_eval_eq_sum_paired_even {R : Type*} [CommRing R] {n : ℕ}
    (lam : Fin n → R) (P : R[X]) (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n), P.coeff r.val * pairedConfluentMat lam r ⟨2 * j.val, by omega⟩ =
      P.eval (lam j) := by
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmod : (2 * j.val) % 2 = 0 := by omega
  have hdiv : (2 * j.val) / 2 = j.val := by omega
  simp [hmod, hdiv]

private lemma poly_deriv_eval_eq_sum_paired_odd {R : Type*} [CommRing R] {n : ℕ}
    (lam : Fin n → R) (P : R[X]) (hdeg : P.natDegree < 2 * n) (j : Fin n) :
    ∑ r : Fin (2 * n), P.coeff r.val * pairedConfluentMat lam r ⟨2 * j.val + 1, by omega⟩ =
      (Polynomial.derivative P).eval (lam j) := by
  have hd : (Polynomial.derivative P).natDegree < 2 * n :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)) hdeg
  have hLHS : ∑ r : Fin (2 * n),
        P.coeff r.val * pairedConfluentMat lam r ⟨2 * j.val + 1, by omega⟩ =
      ∑ r ∈ Finset.range (2 * n),
        P.coeff r * (if r = 0 then 0 else (r : R) * lam j ^ (r - 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    simp [hdiv]
  rw [hLHS, Polynomial.eval_eq_sum_range' hd]
  cases hn : 2 * n with
  | zero => omega
  | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hgt : P.natDegree < m + 1 := hn ▸ hdeg
      have hlast : (Polynomial.derivative P).coeff m * lam j ^ m = 0 := by
        simp [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring

private lemma eval_prod_sq_zero {R : Type*} [CommRing R] {k : ℕ}
    (lam : Fin (k + 1) → R) (j : Fin k) :
    (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2).eval
        (lam j.castSucc) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma deriv_eval_prod_sq_zero {R : Type*} [CommRing R] {k : ℕ}
    (lam : Fin (k + 1) → R) (j : Fin k) :
    (Polynomial.derivative
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2)).eval
        (lam j.castSucc) = 0 := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (lam j.castSucc) = (Polynomial.evalRingHom (lam j.castSucc)) from rfl,
    map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change Polynomial.eval (lam j.castSucc) _ = 0
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.derivative_pow]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
      zero_mul]

private lemma det_vandermonde_succ {R : Type*} [CommRing R] {k : ℕ} (lam : Fin (k + 1) → R) :
    (Matrix.vandermonde lam).det =
      (Matrix.vandermonde (fun i : Fin k ↦ lam i.castSucc)).det *
        ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) := by
  simp only [Matrix.det_vandermonde]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j ∈ Finset.Ioi (Fin.last k), (lam j - lam (Fin.last k)) = 1 := by
    have hempty : Finset.Ioi (Fin.last k) = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    rw [hempty, Finset.prod_empty]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIoi : Finset.Ioi i.castSucc =
      insert (Fin.last k) ((Finset.Ioi i).image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff]
  rw [hIoi, Finset.prod_insert (by simp),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h), mul_comm]

/-- Determinant of the `(2 * n) × (2 * n)` paired confluent Vandermonde matrix over any
commutative ring `R`: `det (pairedConfluentMat lam) = (Matrix.vandermonde lam).det ^ 4`. -/
theorem det_pairedConfluentMat {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R) :
    (pairedConfluentMat lam).det = (Matrix.vandermonde lam).det ^ 4 := by
  nontriviality R
  induction n with
  | zero => simp
  | succ k ih =>
      let Q : R[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2
      let P : R[X] := (Polynomial.X - Polynomial.C (lam (Fin.last k))) * Q
      have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦
        (Polynomial.monic_X_sub_C _).pow 2
      have hPmonic : P.Monic := (Polynomial.monic_X_sub_C _).mul hQmonic
      have hQdeg : Q.natDegree = 2 * k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
        have hdeg_term : ∀ i : Fin k,
            ((Polynomial.X - Polynomial.C (lam i.castSucc)) ^ 2).natDegree = 2 := fun i ↦ by
          rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simp [hdeg_term, mul_comm]
      have hPdeg : P.natDegree = 2 * k + 1 := by
        rw [(Polynomial.monic_X_sub_C _).natDegree_mul hQmonic,
          Polynomial.natDegree_X_sub_C, hQdeg, add_comm]
      let L : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R := Matrix.of fun r s ↦
        if r.val < 2 * k then if r = s then 1 else 0
        else if r.val = 2 * k then Q.coeff s.val
        else P.coeff s.val
      have hLlow : L.IsLowerTriangular := by
        intro r s hlt
        have hlt' : r.val < s.val := hlt
        have hne : r ≠ s := fun h ↦ by subst h; omega
        simp only [L, Matrix.of_apply, hne, ↓reduceIte]
        split_ifs with h1 h2
        · rfl
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hLdet : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular _ hLlow]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        simp only [L, Matrix.of_apply]
        split_ifs with h1 h2
        · simp
        · rw [h2, ← hQdeg]; exact hQmonic.leadingCoeff
        · have hr : r.val = 2 * k + 1 := by omega
          rw [hr, ← hPdeg]; exact hPmonic.leadingCoeff
      set M := L * pairedConfluentMat lam
      have hMdet : (pairedConfluentMat lam).det = M.det := by
        rw [Matrix.det_mul, hLdet, one_mul]
      rw [hMdet]
      let e : Fin (2 * k) ⊕ Fin 2 ≃ Fin (2 * (k + 1)) :=
        (finSumFinEquiv (m := 2 * k) (n := 2)).trans (finCongr (by omega))
      have he_inl : ∀ r : Fin (2 * k), (e (Sum.inl r)).val = r.val := fun r ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
      have he_inr : ∀ r : Fin 2, (e (Sum.inr r)).val = 2 * k + r.val := fun r ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [← Matrix.det_submatrix_equiv_self e M]
      have hblock : M.submatrix e e =
          Matrix.fromBlocks
            (pairedConfluentMat (fun i : Fin k ↦ lam i.castSucc))
            (Matrix.of fun r c ↦ M (e (Sum.inl r)) (e (Sum.inr c)))
            0
            (Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))) := by
        ext a b
        cases a with
        | inl r =>
            cases b with
            | inl c =>
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M, Matrix.mul_apply]
                have hr := he_inl r
                have hc := he_inl c
                have hlt : (e (Sum.inl r)).val < 2 * k := by rw [hr]; exact r.isLt
                rw [Finset.sum_eq_single (e (Sum.inl r))]
                · simp only [L, Matrix.of_apply, hlt, ↓reduceIte, one_mul]
                  simp only [pairedConfluentMat_apply, hr, hc]
                  split_ifs <;> rfl
                · intro s _ hs
                  simp only [L, Matrix.of_apply, hlt, ↓reduceIte, hs.symm, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
            | inr c => simp
        | inr r =>
            cases b with
            | inl c =>
                simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
                  M, Matrix.mul_apply]
                have hc := he_inl c
                set j : Fin k := ⟨c.val / 2, by omega⟩
                fin_cases r
                · have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
                  have hrow : ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 0)) s = Q.coeff s.val :=
                    fun s ↦ by simp [L, hr]
                  change ∑ s, L (e (Sum.inr 0)) s * pairedConfluentMat lam s (e (Sum.inl c)) = 0
                  simp_rw [hrow]
                  by_cases hmod : c.val % 2 = 0
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_eval_eq_sum_paired_even lam Q (by omega) j.castSucc]
                    exact eval_prod_sq_zero lam j
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_deriv_eval_eq_sum_paired_odd lam Q (by omega) j.castSucc]
                    exact deriv_eval_prod_sq_zero lam j
                · have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
                  have hrow : ∀ s : Fin (2 * (k + 1)), L (e (Sum.inr 1)) s = P.coeff s.val :=
                    fun s ↦ by simp [L, hr]
                  change ∑ s, L (e (Sum.inr 1)) s * pairedConfluentMat lam s (e (Sum.inl c)) = 0
                  simp_rw [hrow]
                  by_cases hmod : c.val % 2 = 0
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_eval_eq_sum_paired_even lam P (by omega) j.castSucc]
                    simp [P, Q, eval_prod_sq_zero lam j]
                  · have hceq : e (Sum.inl c) = ⟨2 * j.castSucc.val + 1, by omega⟩ :=
                      Fin.ext (by simp [hc, j]; omega)
                    rw [hceq, poly_deriv_eval_eq_sum_paired_odd lam P (by omega) j.castSucc]
                    simp [P, Q, Polynomial.derivative_mul, eval_prod_sq_zero lam j,
                      deriv_eval_prod_sq_zero lam j]
            | inr c => simp
      rw [hblock, Matrix.det_fromBlocks_zero₂₁, ih (fun i : Fin k ↦ lam i.castSucc)]
      set B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))
      have hB00 : B 0 0 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 0)).val = 2 * k := by simpa using he_inr 0
        have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ := Fin.ext (by simp [hr])
        have hrow : ∀ s, L (e (Sum.inr 0)) s = Q.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_eval_eq_sum_paired_even lam Q (by omega) (Fin.last k)]
        simp [Q, Polynomial.eval_prod]
      have hB10 : B 1 0 = 0 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
        have hc : e (Sum.inr 0) = ⟨2 * (Fin.last k).val, by omega⟩ :=
          Fin.ext (by simpa using he_inr 0)
        have hrow : ∀ s, L (e (Sum.inr 1)) s = P.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_eval_eq_sum_paired_even lam P (by omega) (Fin.last k)]
        simp [P]
      have hB11 : B 1 1 = ∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc) ^ 2 := by
        simp only [B, Matrix.of_apply, M, Matrix.mul_apply]
        have hr : (e (Sum.inr 1)).val = 2 * k + 1 := by simpa using he_inr 1
        have hc : e (Sum.inr 1) = ⟨2 * (Fin.last k).val + 1, by omega⟩ := Fin.ext (by simp [hr])
        have hrow : ∀ s, L (e (Sum.inr 1)) s = P.coeff s.val := fun s ↦ by simp [L, hr]
        simp_rw [hrow]
        rw [hc, poly_deriv_eval_eq_sum_paired_odd lam P (by omega) (Fin.last k)]
        simp [P, Polynomial.derivative_mul, Q, Polynomial.eval_prod]
      have hBdet : B.det = (∏ i : Fin k, (lam (Fin.last k) - lam i.castSucc)) ^ 4 := by
        rw [Matrix.det_fin_two, hB00, hB10, hB11, mul_zero, sub_zero, ← Finset.prod_mul_distrib,
          ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hBdet, det_vandermonde_succ, mul_pow]

end PairedConfluent

/-! ### Forrester--Mezzadri--Taylor confluent determinant -/

section ForresterConfluent

/-- The `(2 * m + 1) × (2 * m + 1)` Forrester--Mezzadri--Taylor confluent Jacobian matrix
(with `n = m + 1`), whose rows correspond to `j = 1, ..., 2m + 1`, first `m` columns are
`λ_k^j - λ_m^j`, and last `m + 1` columns are `j * λ_k^{j-1}`. -/
def forresterConfluentMat {R : Type*} [CommRing R] {m : ℕ} (lam : Fin (m + 1) → R) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R :=
  Matrix.of fun r c ↦
    if h : c.val < m then (lam ⟨c.val, by omega⟩) ^ (r.val + 1) - (lam (Fin.last m)) ^ (r.val + 1)
    else ((r.val + 1 : ℕ) : R) * (lam ⟨c.val - m, by omega⟩) ^ r.val

/-- Entrywise evaluation formula for `Papers.«arxiv-2305.13184».forresterConfluentMat`. -/
@[simp]
theorem forresterConfluentMat_apply {R : Type*} [CommRing R] {m : ℕ} (lam : Fin (m + 1) → R)
    (r c : Fin (2 * m + 1)) :
    forresterConfluentMat lam r c =
      if h : c.val < m then
        (lam ⟨c.val, by omega⟩) ^ (r.val + 1) - (lam (Fin.last m)) ^ (r.val + 1)
      else ((r.val + 1 : ℕ) : R) * (lam ⟨c.val - m, by omega⟩) ^ r.val :=
  rfl

private def splitParityEquiv (m : ℕ) : Equiv.Perm (Fin (2 * (m + 1))) where
  toFun c :=
    if h : c.val < m + 1 then ⟨2 * c.val, by omega⟩
    else ⟨2 * (c.val - (m + 1)) + 1, by omega⟩
  invFun k :=
    if k.val % 2 = 0 then ⟨k.val / 2, by omega⟩
    else ⟨m + 1 + k.val / 2, by omega⟩
  left_inv c := by
    ext
    by_cases h : c.val < m + 1 <;> simp only [h, ↓reduceDIte] <;> split_ifs <;>
      dsimp only at * <;> omega
  right_inv k := by
    ext
    by_cases h : k.val % 2 = 0 <;> simp only [h, ↓reduceIte] <;> split_ifs <;>
      dsimp only at * <;> omega

private lemma sign_splitParityEquiv (m : ℕ) :
    Equiv.Perm.sign (splitParityEquiv m) = (-1 : ℤˣ) ^ (m * (m + 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner : ∀ j : Fin (2 * (m + 1)),
      (∏ i ∈ Finset.Iio j,
        if splitParityEquiv m i < splitParityEquiv m j then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ) ^ (if j.val < m + 1 then 0 else m - (j.val - (m + 1))) := by
    intro j
    by_cases hj : j.val < m + 1
    · simp only [hj, ↓reduceIte, pow_zero]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      have hi' : i.val < m + 1 := lt_trans hij hj
      have hlt : splitParityEquiv m i < splitParityEquiv m j := by
        simp only [splitParityEquiv, Equiv.coe_fn_mk, hi', hj, ↓reduceDIte, Fin.lt_def]
        omega
      simp [hlt]
    · simp only [hj, ↓reduceIte]
      have hite :
          (∏ i ∈ Finset.Iio j,
            if splitParityEquiv m i < splitParityEquiv m j then (1 : ℤˣ) else -1) =
            (-1 : ℤˣ) ^ ((Finset.Iio j).filter
              (fun i ↦ ¬ splitParityEquiv m i < splitParityEquiv m j)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [hite]
      congr 1
      have hcard :
          ((Finset.Iio j).filter (fun i ↦ ¬ splitParityEquiv m i < splitParityEquiv m j)).card =
            (Finset.Ico (j.val - (m + 1) + 1) (m + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_Iio] at hi
          simp only [Finset.mem_Ico]
          have hij : i.val < j.val := Fin.lt_def.mp hi.1
          by_cases hi' : i.val < m + 1
          · have hnot : ¬ 2 * i.val < 2 * (j.val - (m + 1)) + 1 := by
              have h2 := hi.2
              simp only [splitParityEquiv, Equiv.coe_fn_mk, hi', hj, ↓reduceDIte, Fin.lt_def] at h2
              exact h2
            omega
          · exfalso
            apply hi.2
            simp only [splitParityEquiv, Equiv.coe_fn_mk, hi', hj, ↓reduceDIte, Fin.lt_def]
            omega
        · intro a _ b _ h; exact Fin.ext h
        · intro a ha
          simp only [Finset.mem_Ico] at ha
          refine ⟨⟨a, by omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Iio]
          have ha' : a < m + 1 := ha.2
          refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
          simp only [splitParityEquiv, Equiv.coe_fn_mk, ha', hj, ↓reduceDIte, Fin.lt_def]
          omega
      rw [hcard, Nat.card_Ico]
      omega
  simp_rw [hinner, Finset.prod_pow_eq_pow_sum]
  congr 1
  let e : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin (2 * (m + 1)) :=
    (finSumFinEquiv (m := m + 1) (n := m + 1)).trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e
      (fun s ↦ if (e s).val < m + 1 then 0 else m - ((e s).val - (m + 1)))
      (fun j ↦ if j.val < m + 1 then 0 else m - (j.val - (m + 1))) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have h1 : ∑ s : Fin (m + 1),
      (if (e (Sum.inl s)).val < m + 1 then 0 else m - ((e (Sum.inl s)).val - (m + 1))) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      have hs : (e (Sum.inl s)).val < m + 1 := by
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
        exact s.isLt
      simp [hs]
  have h2 : ∑ s : Fin (m + 1),
      (if (e (Sum.inr s)).val < m + 1 then 0 else m - ((e (Sum.inr s)).val - (m + 1))) =
      ∑ k ∈ Finset.range (m + 1), (m - k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (e (Sum.inr s)).val = m + 1 + s.val := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_right, Fin.val_natAdd, add_comm]
    have hnot : ¬ (e (Sum.inr s)).val < m + 1 := by omega
    rw [ite_eq_right hnot, hs, Nat.add_sub_cancel_left]
  have hreflect : (∑ k ∈ Finset.range (m + 1), (m - k)) =
      ∑ k ∈ Finset.range (m + 1), (m + 1 - 1 - k) := rfl
  rw [h1, zero_add, h2, hreflect, Finset.sum_range_reflect (fun k ↦ k) (m + 1),
    Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

private lemma mul_add_one_div_two (m : ℕ) :
    m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => rfl
  | succ k =>
      have h : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by decide)]

private lemma neg_one_pow_mul_self (R : Type*) [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Exact signed determinant of the Forrester--Mezzadri--Taylor confluent Jacobian matrix over
any commutative ring `R` (`eq:crazy_det`):
`(-1) ^ (m * (m - 1) / 2) * (forresterConfluentMat lam).det = (Matrix.vandermonde lam).det ^ 4`. -/
theorem det_forresterConfluentMat_eq {R : Type*} [CommRing R] {m : ℕ} (lam : Fin (m + 1) → R) :
    (forresterConfluentMat lam).det =
      (-1 : R) ^ (m * (m - 1) / 2) * (Matrix.vandermonde lam).det ^ 4 := by
  let Q : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
    (pairedConfluentMat lam).submatrix id (splitParityEquiv m)
  have hQdet : Q.det = (-1 : R) ^ (m * (m + 1) / 2) * (pairedConfluentMat lam).det := by
    rw [Matrix.det_permute', sign_splitParityEquiv]
    simp
  let U : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := Matrix.of fun a c ↦
    if a = c then 1
    else if a.val = m ∧ c.val < m then -1
    else 0
  have hUlow : U.IsLowerTriangular := by
    intro a c hlt
    have hlt' : a.val < c.val := hlt
    have hne : a ≠ c := fun h ↦ by subst h; omega
    have hnot : ¬ (a.val = m ∧ c.val < m) := by omega
    simp [U, hne, hnot]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hUlow]
    exact Finset.prod_eq_one fun a _ ↦ by simp [U]
  let Q' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R := Q * U
  have hQ'det : Q'.det = (-1 : R) ^ (m * (m + 1) / 2) * (pairedConfluentMat lam).det := by
    rw [Matrix.det_mul, hUdet, mul_one, hQdet]
  let colM : Fin (2 * (m + 1)) := ⟨m, by omega⟩
  have hQ'_lt : ∀ (r : Fin (2 * (m + 1))) (c : Fin (2 * (m + 1))) (_ : c.val < m),
      Q' r c = (lam ⟨c.val, by omega⟩) ^ r.val - (lam (Fin.last m)) ^ r.val := by
    intro r c hc
    have hne : colM ≠ c := fun h ↦ by
      have := congr_arg Fin.val h
      simp [colM] at this
      omega
    have hsub : Q' r c = Q r c - Q r colM := by
      simp only [Q', Matrix.mul_apply]
      rw [← Finset.sum_subset (s₁ := {c, colM}) (Finset.subset_univ _), Finset.sum_pair hne.symm]
      · simp only [U, Matrix.of_apply, ↓reduceIte, hne, hc, colM, and_true, mul_one, mul_neg_one]
        ring
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have h1 : a ≠ c := ha.1
        have h2 : a.val ≠ m := fun hm ↦ ha.2 (Fin.ext hm)
        simp [U, h1, h2]
    have hc_lt : c.val < m + 1 := by omega
    have hm_lt : colM.val < m + 1 := by simp [colM]
    have hmodc : (2 * c.val) % 2 = 0 := by omega
    have hmodm : (2 * colM.val) % 2 = 0 := by omega
    have hc_idx : (⟨(2 * c.val) / 2, by omega⟩ : Fin (m + 1)) = ⟨c.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hm_idx : (⟨(2 * colM.val) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp [colM])
    rw [hsub]
    simp only [Q, Matrix.submatrix_apply, id_eq, splitParityEquiv, Equiv.coe_fn_mk, hc_lt, hm_lt,
      ↓reduceDIte, pairedConfluentMat_apply, hmodc, hmodm, ↓reduceIte, hc_idx, hm_idx]
  have hQ'_ge : ∀ (r : Fin (2 * (m + 1))) (c : Fin (2 * (m + 1))), m ≤ c.val →
      Q' r c = Q r c := by
    intro r c hc
    simp only [Q', Matrix.mul_apply]
    rw [Finset.sum_eq_single c]
    · simp [U]
    · intro a _ ha
      have hnot : ¬ c.val < m := by omega
      simp [U, ha, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  let eCongr : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
  let Q'' : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) R := Q'.submatrix eCongr eCongr
  let colM' : Fin (2 * m + 2) := ⟨m, by omega⟩
  have hcolM' : eCongr colM' = colM := Fin.ext (by simp [eCongr, colM', colM])
  have hrow0 : ∀ c : Fin (2 * m + 2), Q'' 0 c = if c = colM' then 1 else 0 := by
    intro c
    simp only [Q'', Matrix.submatrix_apply]
    have he0 : eCongr 0 = 0 := Fin.ext (by simp [eCongr])
    rw [he0]
    by_cases hc : c.val < m
    · have hne : c ≠ colM' := fun h ↦ by
        have := congr_arg Fin.val h
        simp [colM'] at this
        omega
      have hc' : (eCongr c).val < m := by simpa [eCongr] using hc
      rw [hQ'_lt 0 (eCongr c) hc', ite_eq_right hne]
      simp
    · have hc' : m ≤ (eCongr c).val := by simp [eCongr]; omega
      rw [hQ'_ge 0 (eCongr c) hc']
      by_cases hcm : c = colM'
      · subst hcm
        rw [ite_eq_left rfl, hcolM']
        have hm_lt : colM.val < m + 1 := by simp [colM]
        have hmodm : (2 * colM.val) % 2 = 0 := by omega
        simp only [Q, Matrix.submatrix_apply, id_eq, splitParityEquiv, Equiv.coe_fn_mk, hm_lt,
          ↓reduceDIte, pairedConfluentMat_apply, hmodm, ↓reduceIte, Fin.val_zero, pow_zero]
      · have hne' : eCongr c ≠ colM := fun h ↦ hcm (eCongr.injective (h.trans hcolM'.symm))
        have hgt : ¬ (eCongr c).val < m + 1 := by
          have : (eCongr c).val ≠ m := fun hm ↦ hne' (Fin.ext (by simpa [colM] using hm))
          omega
        have hmod : ¬ (2 * ((eCongr c).val - (m + 1)) + 1) % 2 = 0 := by omega
        simp only [Q, Matrix.submatrix_apply, id_eq, splitParityEquiv, Equiv.coe_fn_mk, hgt,
          ↓reduceDIte, pairedConfluentMat_apply, hmod, ↓reduceIte, Fin.val_zero, hcm]
  have hsubmat : Q''.submatrix Fin.succ colM'.succAbove = forresterConfluentMat lam := by
    ext r c
    simp only [Q'', Matrix.submatrix_apply, forresterConfluentMat_apply]
    have hr : (eCongr r.succ).val = r.val + 1 := by simp [eCongr]
    by_cases hc : c.val < m
    · have hlt : c.castSucc < colM' := by simp [Fin.lt_def, colM', hc]
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have hc' : (eCongr c.castSucc).val < m := by simpa [eCongr] using hc
      rw [hQ'_lt (eCongr r.succ) (eCongr c.castSucc) hc']
      simp only [hc, ↓reduceDIte]
      have hidx : (⟨(eCongr c.castSucc).val, by omega⟩ : Fin (m + 1)) = ⟨c.val, by omega⟩ :=
        Fin.ext (by simp [eCongr])
      rw [hr, hidx]
    · have hge : colM' ≤ c.castSucc := by simp [Fin.le_def, colM']; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hc' : m ≤ (eCongr c.succ).val := by simp [eCongr]; omega
      rw [hQ'_ge (eCongr r.succ) (eCongr c.succ) hc']
      simp only [hc, ↓reduceDIte]
      have hnot : ¬ (eCongr c.succ).val < m + 1 := by simp [eCongr]; omega
      have hmod : ¬ (2 * ((eCongr c.succ).val - (m + 1)) + 1) % 2 = 0 := by omega
      have hidx :
          (⟨(2 * ((eCongr c.succ).val - (m + 1)) + 1) / 2, by omega⟩ : Fin (m + 1)) =
            ⟨c.val - m, by omega⟩ := by
        refine Fin.ext ?_
        have hec : (eCongr c.succ).val = c.val + 1 := by simp [eCongr]
        dsimp only
        omega
      simp only [Q, Matrix.submatrix_apply, id_eq, splitParityEquiv, Equiv.coe_fn_mk, hnot,
        ↓reduceDIte, pairedConfluentMat_apply, hmod, ↓reduceIte, hr, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel, hidx]
  have hlaplace : Q'.det = (-1 : R) ^ m * (forresterConfluentMat lam).det := by
    rw [← Matrix.det_submatrix_equiv_self eCongr Q']
    change Q''.det = (-1 : R) ^ m * (forresterConfluentMat lam).det
    rw [Matrix.det_succ_row_zero Q'', Finset.sum_eq_single colM']
    · rw [hrow0 colM', ite_eq_left rfl, mul_one, hsubmat]
    · intro j _ hj
      rw [hrow0 j, ite_eq_right hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heq : (-1 : R) ^ m * (forresterConfluentMat lam).det =
      (-1 : R) ^ (m * (m + 1) / 2) * (Matrix.vandermonde lam).det ^ 4 := by
    rw [← hlaplace, hQ'det, det_pairedConfluentMat]
  calc
    (forresterConfluentMat lam).det
        = ((-1 : R) ^ m * (-1 : R) ^ m) * (forresterConfluentMat lam).det := by
          rw [neg_one_pow_mul_self, one_mul]
    _ = (-1 : R) ^ m * ((-1 : R) ^ m * (forresterConfluentMat lam).det) := by rw [mul_assoc]
    _ = (-1 : R) ^ m * ((-1 : R) ^ (m * (m + 1) / 2) * (Matrix.vandermonde lam).det ^ 4) := by
          rw [heq]
    _ = ((-1 : R) ^ m * (-1 : R) ^ m) * (-1 : R) ^ (m * (m - 1) / 2) *
          (Matrix.vandermonde lam).det ^ 4 := by
          rw [mul_add_one_div_two, pow_add]
          ring
    _ = (-1 : R) ^ (m * (m - 1) / 2) * (Matrix.vandermonde lam).det ^ 4 := by
          rw [neg_one_pow_mul_self, one_mul]

/-- Exact determinant formula for the Forrester--Mezzadri--Taylor confluent Jacobian matrix in
signed-LHS form (`eq:crazy_det`):
`(-1) ^ (m * (m - 1) / 2) * (forresterConfluentMat lam).det = (Matrix.vandermonde lam).det ^ 4`. -/
theorem det_forresterConfluentMat {R : Type*} [CommRing R] {m : ℕ} (lam : Fin (m + 1) → R) :
    (-1 : R) ^ (m * (m - 1) / 2) * (forresterConfluentMat lam).det =
      (Matrix.vandermonde lam).det ^ 4 := by
  rw [det_forresterConfluentMat_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul]

end ForresterConfluent

/-! ### Interleaving-to-block permutation and sign (`eq:wplhs`) -/

section InterleavePerm

/-- Permutation on `Fin (2 * m + 1)` mapping the interleaved tridiagonal variable order
`[a_m, b_{m-1}, a_{m-1}, b_{m-2}, ..., b_0, a_0]` (`2k ↦ a_{m-k}`, `2k+1 ↦ b_{m-1-k}`)
to the block order `[a_0, ..., a_m, b_0, ..., b_{m-1}]` (`0..m` for `a`, `m+1..2m` for `b`). -/
def interleaveToBlockEquiv (m : ℕ) : Fin (2 * m + 1) ≃ Fin (2 * m + 1) where
  toFun i :=
    if i.val % 2 = 0 then ⟨m - i.val / 2, by omega⟩
    else ⟨2 * m - i.val / 2, by omega⟩
  invFun j :=
    if h : j.val ≤ m then ⟨2 * (m - j.val), by omega⟩
    else ⟨2 * (2 * m - j.val) + 1, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val % 2 = 0 <;> simp only [h, ↓reduceIte] <;> split_ifs <;>
      dsimp only at * <;> omega
  right_inv j := by
    ext
    by_cases h : j.val ≤ m <;> simp only [h, ↓reduceDIte] <;> split_ifs <;>
      dsimp only at * <;> omega

/-- Definitional characterization of `Papers.«arxiv-2305.13184».interleaveToBlockEquiv`. -/
theorem interleaveToBlockEquiv_def (m : ℕ) (i : Fin (2 * m + 1)) :
    interleaveToBlockEquiv m i =
      if i.val % 2 = 0 then ⟨m - i.val / 2, by omega⟩
      else ⟨2 * m - i.val / 2, by omega⟩ :=
  rfl

/-- Evaluation of `Papers.«arxiv-2305.13184».interleaveToBlockEquiv` on even indices. -/
theorem interleaveToBlockEquiv_even (m : ℕ) (k : Fin (m + 1)) :
    interleaveToBlockEquiv m ⟨2 * k.val, by omega⟩ = ⟨m - k.val, by omega⟩ := by
  ext
  have hmod : (2 * k.val) % 2 = 0 := by omega
  have hdiv : (2 * k.val) / 2 = k.val := by omega
  simp [interleaveToBlockEquiv_def, hmod, hdiv]

/-- Evaluation of `Papers.«arxiv-2305.13184».interleaveToBlockEquiv` on odd indices. -/
theorem interleaveToBlockEquiv_odd (m : ℕ) (k : Fin m) :
    interleaveToBlockEquiv m ⟨2 * k.val + 1, by omega⟩ = ⟨2 * m - k.val, by omega⟩ := by
  ext
  have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simp [interleaveToBlockEquiv_def, hdiv]

/-- Exact permutation sign of `Papers.«arxiv-2305.13184».interleaveToBlockEquiv` (`eq:wplhs`):
`(Equiv.Perm.sign (interleaveToBlockEquiv m) : ℤ) = (-1 : ℤ) ^ (m * (m - 1) / 2)`. -/
theorem sign_interleaveToBlockEquiv (m : ℕ) :
    (Equiv.Perm.sign (interleaveToBlockEquiv m) : ℤ) = (-1 : ℤ) ^ (m * (m - 1) / 2) := by
  suffices h : Equiv.Perm.sign (interleaveToBlockEquiv m) = (-1 : ℤˣ) ^ (m * (m - 1) / 2) by
    simp [h]
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hinner : ∀ j : Fin (2 * m + 1),
      (∏ i ∈ Finset.Iio j,
        if interleaveToBlockEquiv m i < interleaveToBlockEquiv m j then (1 : ℤˣ) else -1) =
        if j.val % 2 = 0 then (1 : ℤˣ) else (-1 : ℤˣ) ^ (j.val / 2) := by
    intro j
    by_cases hj : j.val % 2 = 0
    · rw [ite_eq_left hj]
      have hprod :
          (∏ i ∈ Finset.Iio j,
            if interleaveToBlockEquiv m i < interleaveToBlockEquiv m j then (1 : ℤˣ) else -1) =
            (-1 : ℤˣ) ^ j.val := by
        calc
          (∏ i ∈ Finset.Iio j,
            if interleaveToBlockEquiv m i < interleaveToBlockEquiv m j then (1 : ℤˣ) else -1)
              = ∏ _i ∈ Finset.Iio j, (-1 : ℤˣ) := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
                have hnot : ¬ interleaveToBlockEquiv m i < interleaveToBlockEquiv m j := by
                  by_cases hi0 : i.val % 2 = 0
                  · simp only [interleaveToBlockEquiv_def, hi0, hj, ↓reduceIte, Fin.lt_def]
                    omega
                  · simp only [interleaveToBlockEquiv_def, hi0, hj, ↓reduceIte, Fin.lt_def]
                    omega
                simp [hnot]
          _ = (-1 : ℤˣ) ^ (Finset.Iio j).card := Finset.prod_const _
          _ = (-1 : ℤˣ) ^ j.val := by rw [Fin.card_Iio]
      rw [hprod, show j.val = 2 * (j.val / 2) by omega, pow_mul]
      simp
    · rw [ite_eq_right hj]
      have hite :
          (∏ i ∈ Finset.Iio j,
            if interleaveToBlockEquiv m i < interleaveToBlockEquiv m j then (1 : ℤˣ) else -1) =
            (-1 : ℤˣ) ^ ((Finset.Iio j).filter
              (fun i ↦ ¬ interleaveToBlockEquiv m i < interleaveToBlockEquiv m j)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [hite]
      congr 1
      have hcard :
          ((Finset.Iio j).filter
              (fun i ↦ ¬ interleaveToBlockEquiv m i < interleaveToBlockEquiv m j)).card =
            (Finset.range (j.val / 2)).card := by
        refine Finset.card_bij (fun i _ ↦ i.val / 2) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_Iio] at hi
          rw [Finset.mem_range]
          have hij : i.val < j.val := Fin.lt_def.mp hi.1
          by_cases hi0 : i.val % 2 = 0
          · exfalso
            apply hi.2
            simp only [interleaveToBlockEquiv_def, hi0, hj, ↓reduceIte, Fin.lt_def]
            omega
          · omega
        · intro a ha b hb hab
          rw [Finset.mem_filter] at ha hb
          have ha_odd : a.val % 2 ≠ 0 := by
            intro h0
            apply ha.2
            simp only [interleaveToBlockEquiv_def, h0, hj, ↓reduceIte, Fin.lt_def]
            omega
          have hb_odd : b.val % 2 ≠ 0 := by
            intro h0
            apply hb.2
            simp only [interleaveToBlockEquiv_def, h0, hj, ↓reduceIte, Fin.lt_def]
            omega
          exact Fin.ext (by omega)
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨⟨2 * a + 1, by omega⟩, ?_, by dsimp only; omega⟩
          rw [Finset.mem_filter, Finset.mem_Iio]
          have hmod : (2 * a + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * a + 1) / 2 = a := by omega
          refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
          simp only [interleaveToBlockEquiv_def, hmod, hj, ↓reduceIte, hdiv, Fin.lt_def]
          omega
      rw [hcard, Finset.card_range]
  simp_rw [hinner]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hbij :
      (∏ j ∈ (Finset.univ : Finset (Fin (2 * m + 1))).filter (fun j ↦ ¬ j.val % 2 = 0),
        (-1 : ℤˣ) ^ (j.val / 2)) =
        ∏ k ∈ Finset.range m, (-1 : ℤˣ) ^ k := by
    refine Finset.prod_bij (fun j _ ↦ j.val / 2) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨2 * k + 1, by omega⟩, ?_, by dsimp only; omega⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro j _; rfl
  rw [hbij, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]

end InterleavePerm

end Papers.arxiv_2305_13184

end
