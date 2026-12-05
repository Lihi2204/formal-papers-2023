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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2305_08167.LaurentPrelims
public import Papers.arxiv_2305_08167.ParaunitaryCirculant

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Linear System Reduction, Paraunitarity, and Repaired Theorem 1

This module formalizes the constructive Section 3 linear-system reduction, the direct algebraic
proof of paraunitarity `U(t) U~(t) = I` and uniqueness, and the repaired main theorem for
`arXiv:2305.08167v1`.

## Main declarations

1. **Generator and reduction matrices**: `lastIdx`, `castPredFin`, `genLaurent`, `genMatrix`,
   `det_genMatrix`, `diagShiftMatrix`, `hankelFull`, `deltaThm1`, `diffD`, `diffDInv`, `hankelSec3`,
   `deltaSec3`, `vecE0`, `sec3Rhs`, `laurentToCoeffVec`, `coeffVecToLaurent`.
2. **System equivalences**: `SolvesS1`, `SolvesS1WithEval`, `SolvesS2`, `SolvesEliminatedSec3`,
   `solvesS1WithEval_iff_solvesS2`, `solvesS2_iff_solvesEliminatedSec3`.
3. **Paraunitarity, uniqueness, and solvability**: `colBuild`, `matFromCols`,
   `paraConj_matFromCols_mul_eq_C_evalMatrixOne`, `isParaunitary_matFromCols`,
   `det_matFromCols`, `matFromCols_eq_of_solvesS1WithEval`, `unique_of_poly_criterion`,
   `sec3MatrixPoly`, `sec3MatrixPoly_theorem`, `exists_solvesS1WithEval_iff_det_deltaSec3_ne_zero`.

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 1 (`\label{Ft}`, `\label{Gm}`, `\label{Dt}`, Theorem 1, `\label{UUT1}`, `\label{W0W}`):
    `genMatrix`, `hankelFull`, `deltaThm1`, `sec3MatrixPoly`, `sec3MatrixPoly_theorem`.
  * Section 3 (`\label{S1}`, `\label{Xj}`, `\label{X1}`, `\label{U2}`, `\label{S2}`, `\label{Xi}`,
    `\label{DtX}`): `SolvesS1`, `SolvesS1WithEval`, `SolvesS2`, `SolvesEliminatedSec3`,
    `solvesS1WithEval_iff_solvesS2`, `solvesS2_iff_solvesEliminatedSec3`, `matFromCols`,
    `isParaunitary_matFromCols`, `matFromCols_eq_of_solvesS1WithEval`,
    `exists_solvesS1WithEval_iff_det_deltaSec3_ne_zero`.

## Formalization notes

* Section 1 (`arXiv:2305.08167v1`, Theorem 1): the paper states the invertibility hypothesis using
  `deltaThm1` (`det Δ^(1) ≠ 0`) rather than `deltaSec3` (`det Δ^(3) ≠ 0`), and omits the `P⁻` /
  paraunitarity requirement from the uniqueness specification of `U`. Both points are repaired in
  `sec3MatrixPoly_theorem` and `unique_of_poly_criterion`; compiling counterexamples live in
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

/-! ### 1. Index helpers, generator matrices, and reduction matrices -/

section IndicesAndMatrices

/-- The final index `n - 1` of `Fin n` when `[NeZero n]`. -/
def lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Embed `Fin (n - 1)` into the first `n - 1` indices of `Fin n`. -/
def castPredFin {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

@[simp]
theorem val_lastIdx (n : ℕ) [NeZero n] : ((lastIdx n : Fin n) : ℕ) = n - 1 :=
  rfl

@[simp]
theorem val_castPredFin {n : ℕ} (i : Fin (n - 1)) :
    ((castPredFin i : Fin n) : ℕ) = i.1 :=
  rfl

theorem castPredFin_injective (n : ℕ) :
    Function.Injective (castPredFin (n := n)) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ (x : ℕ)) h)

@[simp]
theorem castPredFin_inj {n : ℕ} {i j : Fin (n - 1)} :
    castPredFin i = castPredFin j ↔ i = j :=
  (castPredFin_injective n).eq_iff

@[simp]
theorem castPredFin_ne_lastIdx {n : ℕ} [NeZero n] (i : Fin (n - 1)) :
    castPredFin i ≠ lastIdx n := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_castPredFin, val_lastIdx] at hval
  omega

@[simp]
theorem lastIdx_ne_castPredFin {n : ℕ} [NeZero n] (i : Fin (n - 1)) :
    lastIdx n ≠ castPredFin i :=
  (castPredFin_ne_lastIdx i).symm

/-- Case split on `a : Fin n` as either `castPredFin i` or `lastIdx n`. -/
theorem eq_castPredFin_or_eq_lastIdx {n : ℕ} [NeZero n] (a : Fin n) :
    (∃ i : Fin (n - 1), a = castPredFin i) ∨ a = lastIdx n := by
  by_cases ha : (a : ℕ) < n - 1
  · exact Or.inl ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by have := a.isLt; rw [val_lastIdx]; omega))

/-- Sum over `Fin n` split into `Fin (n - 1)` and `lastIdx n`. -/
theorem sum_fin_eq_sum_castPred_add_last {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : Fin n → M) :
    ∑ a : Fin n, f a = (∑ i : Fin (n - 1), f (castPredFin i)) + f (lastIdx n) := by
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos n)).symm
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn.symm
  rw [← Fintype.sum_equiv e (fun k ↦ f (e k)) f (fun _ ↦ rfl), Fin.sum_univ_castSucc]
  rfl

/-- Generator Laurent polynomial `ζ(t) = ∑_{k=1}^N γ_k t^{-k}`. -/
noncomputable def genLaurent {N : ℕ} {R : Type*} [Semiring R] (γ : Fin N → R) : R[T;T⁻¹] :=
  ∑ k : Fin N, LaurentPolynomial.C (γ k) * LaurentPolynomial.T (-((k : ℤ) + 1))

/-- Unfolding characterization of `genLaurent`. -/
theorem genLaurent_def {N : ℕ} {R : Type*} [Semiring R] (γ : Fin N → R) :
    genLaurent γ = ∑ k : Fin N, LaurentPolynomial.C (γ k) * LaurentPolynomial.T (-((k : ℤ) + 1)) :=
  rfl

/-- Coefficient of `genLaurent γ` at `-(k + 1)`. -/
theorem coeff_genLaurent_neg_succ {N : ℕ} {R : Type*} [Semiring R] (γ : Fin N → R)
    (k : Fin N) : (genLaurent γ).coeff (-((k : ℤ) + 1)) = γ k := by
  rw [genLaurent_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single k]
  · rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_left rfl, mul_one]
  · intro j _ hjk
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right, mul_zero]
    intro hEq
    exact hjk (Fin.ext (by omega))
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Coefficients of `genLaurent γ` vanish outside `{-N, …, -1}`. -/
theorem coeff_genLaurent_eq_zero_of_not_neg_mem {N : ℕ} {R : Type*} [Semiring R]
    (γ : Fin N → R) {d : ℤ} (hd : d < -(N : ℤ) ∨ 0 ≤ d) : (genLaurent γ).coeff d = 0 := by
  rw [genLaurent_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right, mul_zero]
  intro hEq
  have hk := k.isLt
  omega

/-- Every `genLaurent γ` lies in `P⁻_N`. -/
theorem isLaurentNegDegLe_genLaurent {N : ℕ} {R : Type*} [Semiring R] (γ : Fin N → R) :
    IsLaurentNegDegLe N (genLaurent γ) := by
  intro d hd
  rcases hd with hd | hd
  · exact coeff_genLaurent_eq_zero_of_not_neg_mem γ (Or.inl hd)
  · exact coeff_genLaurent_eq_zero_of_not_neg_mem γ (Or.inr hd.le)

/-- Generator matrix `G(t)` with `1` on the diagonal and `(ζ₁(t), …, ζ_{n-1}(t), 1)` as its
last row. -/
noncomputable def genMatrix {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) : Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if h : i = lastIdx n ∧ (j : ℕ) < n - 1 then ζ ⟨j.1, h.2⟩
    else 0

/-- Unfolding characterization of `genMatrix`. -/
theorem genMatrix_def {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) :
    genMatrix ζ = Matrix.of fun i j ↦
      if i = j then 1
      else if h : i = lastIdx n ∧ (j : ℕ) < n - 1 then ζ ⟨j.1, h.2⟩
      else 0 :=
  rfl

@[simp]
theorem genMatrix_apply_self {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) (i : Fin n) : genMatrix ζ i i = 1 := by
  simp [genMatrix_def]

@[simp]
theorem genMatrix_apply_last_castPred {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) (j : Fin (n - 1)) :
    genMatrix ζ (lastIdx n) (castPredFin j) = ζ j := by
  simp [genMatrix_def, j.isLt]

theorem genMatrix_apply_of_ne_last_of_ne {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) {i j : Fin n} (hi : i ≠ lastIdx n) (hij : i ≠ j) :
    genMatrix ζ i j = 0 := by
  simp [genMatrix_def, hij, hi]

/-- `genMatrix ζ` is lower triangular. -/
theorem isLowerTriangular_genMatrix {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) : (genMatrix ζ).IsLowerTriangular := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  have hi : i ≠ lastIdx n := by
    intro h
    subst h
    have hj := j.isLt
    have hlt : n - 1 < (j : ℕ) := hij
    omega
  exact genMatrix_apply_of_ne_last_of_ne ζ hi hij.ne

/-- Determinant of `genMatrix ζ` is `1`. -/
@[simp]
theorem det_genMatrix {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) : (genMatrix ζ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (genMatrix ζ) (isLowerTriangular_genMatrix ζ)]
  exact Finset.prod_eq_one fun i _ ↦ genMatrix_apply_self ζ i

/-- Right inverse identity `genMatrix ζ * genMatrix (-ζ) = 1`. -/
theorem genMatrix_mul_neg {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) :
    genMatrix ζ * genMatrix (-ζ) = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · have hrow : ∀ k : Fin (n - 1),
        genMatrix ζ (castPredFin i₀) (castPredFin k) = if k = i₀ then 1 else 0 := by
      intro k
      by_cases hki : k = i₀
      · subst hki; simp
      · simp [genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx i₀)
          (fun h ↦ hki (castPredFin_injective n h).symm), hki]
    have hlast : genMatrix ζ (castPredFin i₀) (lastIdx n) = 0 :=
      genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx i₀) (castPredFin_ne_lastIdx i₀)
    simp only [hrow, hlast, zero_mul, add_zero, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rcases eq_castPredFin_or_eq_lastIdx j with ⟨j₀, rfl⟩ | rfl
    · by_cases hij : i₀ = j₀
      · subst hij; simp
      · simp [genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx i₀)
          (fun h ↦ hij (castPredFin_injective n h)), hij]
    · simp [genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx i₀)
        (castPredFin_ne_lastIdx i₀)]
  · simp only [genMatrix_apply_last_castPred, genMatrix_apply_self, one_mul]
    rcases eq_castPredFin_or_eq_lastIdx j with ⟨j₀, rfl⟩ | rfl
    · have hsum : ∑ a : Fin (n - 1),
          ζ a * genMatrix (-ζ) (castPredFin a) (castPredFin j₀) = ζ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro a _ haj
          rw [genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx a)
            (fun h ↦ haj (castPredFin_injective n h)), mul_zero]
        · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
      rw [hsum, genMatrix_apply_last_castPred, Pi.neg_apply, add_neg_cancel, Matrix.one_apply_ne
        (lastIdx_ne_castPredFin j₀)]
    · have hsum : ∑ a : Fin (n - 1),
          ζ a * genMatrix (-ζ) (castPredFin a) (lastIdx n) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx a)
            (castPredFin_ne_lastIdx a), mul_zero]
      rw [hsum, zero_add, genMatrix_apply_self, Matrix.one_apply_eq]

/-- Left inverse identity `genMatrix (-ζ) * genMatrix ζ = 1`. -/
theorem genMatrix_neg_mul {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) :
    genMatrix (-ζ) * genMatrix ζ = 1 := by
  simpa using genMatrix_mul_neg (-ζ)

/-- Diagonal shift matrix `D_N = diag(1, …, 1, t^{-N})`. -/
noncomputable def diagShiftMatrix (n N : ℕ) [NeZero n] {R : Type*} [Semiring R] :
    Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
  Matrix.diagonal fun i ↦ if i = lastIdx n then LaurentPolynomial.T (-(N : ℤ)) else 1

/-- Unfolding characterization of `diagShiftMatrix`. -/
theorem diagShiftMatrix_def (n N : ℕ) [NeZero n] {R : Type*} [Semiring R] :
    diagShiftMatrix n N (R := R) =
      Matrix.diagonal fun i ↦ if i = lastIdx n then LaurentPolynomial.T (-(N : ℤ)) else 1 :=
  rfl

@[simp]
theorem paraConj_diagShiftMatrix_mul_self (n N : ℕ) [NeZero n] {R : Type*} [CommRing R] :
    paraConj (diagShiftMatrix n N (R := R)) * diagShiftMatrix n N = 1 := by
  rw [diagShiftMatrix_def, paraConj_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  by_cases hi : i = lastIdx n
  · simp only [hi, ↓reduceIte, LaurentPolynomial.invert_T, neg_neg]
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  · simp [hi]

@[simp]
theorem diagShiftMatrix_mul_paraConj_self (n N : ℕ) [NeZero n] {R : Type*} [CommRing R] :
    diagShiftMatrix n N (R := R) * paraConj (diagShiftMatrix n N (R := R)) = 1 := by
  rw [diagShiftMatrix_def, paraConj_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  by_cases hi : i = lastIdx n
  · simp only [hi, ↓reduceIte, LaurentPolynomial.invert_T, neg_neg]
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  · simp [hi]

@[simp]
theorem det_diagShiftMatrix (n N : ℕ) [NeZero n] {R : Type*} [CommRing R] :
    (diagShiftMatrix n N (R := R)).det = LaurentPolynomial.T (-(N : ℤ)) := by
  rw [diagShiftMatrix_def, Matrix.det_diagonal, Finset.prod_eq_single (lastIdx n)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ (lastIdx n)))

/-- Section 1 Hankel matrix `Γ_i^{(1)}` from Eq. `(\label{Gm})`. -/
def hankelFull {N : ℕ} {R : Type*} [Zero R] (γ : Fin N → R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun r c ↦
    if h : 0 < (r : ℕ) + c ∧ (r : ℕ) + c ≤ N then γ ⟨(r : ℕ) + c - 1, by omega⟩ else 0

/-- Unfolding characterization of `hankelFull`. -/
theorem hankelFull_def {N : ℕ} {R : Type*} [Zero R] (γ : Fin N → R) :
    hankelFull γ = Matrix.of fun (r c : Fin (N + 1)) ↦
      if h : 0 < (r : ℕ) + c ∧ (r : ℕ) + c ≤ N then γ ⟨(r : ℕ) + c - 1, by omega⟩ else 0 :=
  rfl

/-- Section 1 matrix `Δ^{(1)} = ∑_{i=1}^{n-1} (Γ_i^{(1)})^2 + I_{N+1}`. -/
def deltaThm1 {n N : ℕ} {R : Type*} [Semiring R]
    (γ : Fin (n - 1) → Fin N → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  (∑ i : Fin (n - 1), hankelFull (γ i) ^ 2) + 1

/-- Unfolding characterization of `deltaThm1`. -/
theorem deltaThm1_def {n N : ℕ} {R : Type*} [Semiring R]
    (γ : Fin (n - 1) → Fin N → R) :
    deltaThm1 γ = (∑ i : Fin (n - 1), hankelFull (γ i) ^ 2) + 1 :=
  rfl

/-- Section 3 upper-row-ones matrix `D` of size `(N + 1) × (N + 1)`. -/
def diffD (N : ℕ) {R : Type*} [Zero R] [One R] : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun r c ↦ if r = 0 then 1 else if r = c then 1 else 0

/-- Unfolding characterization of `diffD`. -/
theorem diffD_def (N : ℕ) {R : Type*} [Zero R] [One R] :
    diffD N (R := R) = Matrix.of fun r c ↦ if r = 0 then 1 else if r = c then 1 else 0 :=
  rfl

/-- Explicit inverse `D⁻¹` of `diffD N`. -/
def diffDInv (N : ℕ) {R : Type*} [Ring R] : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else -1) else if r = c then 1 else 0

/-- Unfolding characterization of `diffDInv`. -/
theorem diffDInv_def (N : ℕ) {R : Type*} [Ring R] :
    diffDInv N (R := R) =
      Matrix.of fun r c ↦ if r = 0 then (if c = 0 then 1 else -1) else if r = c then 1 else 0 :=
  rfl

@[simp]
theorem diffD_mul_diffDInv (N : ℕ) {R : Type*} [Ring R] :
    diffD N (R := R) * diffDInv N = 1 := by
  ext r c
  rw [Matrix.mul_apply, diffD_def, diffDInv_def]
  simp only [Matrix.of_apply]
  by_cases hr : r = 0
  · subst hr
    rw [Fin.sum_univ_succ]
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c₀, rfl⟩
    · simp [Matrix.one_apply_eq]
    · have hsum : ∑ k : Fin N,
          (if (0 : Fin (N + 1)) = 0 then (1 : R) else if (0 : Fin (N + 1)) = k.succ then 1 else 0) *
            (if k.succ = 0 then (if c₀.succ = 0 then 1 else -1)
              else if k.succ = c₀.succ then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single c₀]
        · simp [Fin.succ_ne_zero c₀]
        · intro k _ hkc
          simp [Fin.succ_ne_zero k, Fin.succ_inj.ne.mpr hkc]
        · intro hc0; exact False.elim (hc0 (Finset.mem_univ c₀))
      rw [hsum]
      simp [Matrix.one_apply_ne (Fin.succ_ne_zero c₀).symm]
  · rw [Finset.sum_eq_single r]
    · simp [hr, Matrix.one_apply]
    · intro k _ hkr
      simp [hr, hkr.symm]
    · intro hr0; exact False.elim (hr0 (Finset.mem_univ r))

@[simp]
theorem diffDInv_mul_diffD (N : ℕ) {R : Type*} [Ring R] :
    diffDInv N (R := R) * diffD N = 1 := by
  ext r c
  rw [Matrix.mul_apply, diffDInv_def, diffD_def]
  simp only [Matrix.of_apply]
  by_cases hr : r = 0
  · subst hr
    rw [Fin.sum_univ_succ]
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c₀, rfl⟩
    · simp [Matrix.one_apply_eq]
    · have hsum : ∑ k : Fin N,
          (if (0 : Fin (N + 1)) = 0 then (if k.succ = 0 then (1 : R) else -1)
            else if (0 : Fin (N + 1)) = k.succ then 1 else 0) *
            (if k.succ = 0 then 1 else if k.succ = c₀.succ then 1 else 0) = -1 := by
        rw [Finset.sum_eq_single c₀]
        · simp [Fin.succ_ne_zero c₀]
        · intro k _ hkc
          simp [Fin.succ_ne_zero k, Fin.succ_inj.ne.mpr hkc]
        · intro hc0; exact False.elim (hc0 (Finset.mem_univ c₀))
      rw [hsum]
      simp [Matrix.one_apply_ne (Fin.succ_ne_zero c₀).symm]
  · rw [Finset.sum_eq_single r]
    · simp [hr, Matrix.one_apply]
    · intro k _ hkr
      simp [hr, hkr.symm]
    · intro hr0; exact False.elim (hr0 (Finset.mem_univ r))

/-- Determinant of `diffD N` is `1`. -/
@[simp]
theorem det_diffD (N : ℕ) {R : Type*} [CommRing R] : (diffD N (R := R)).det = 1 := by
  have hup : (diffD N (R := R)).IsUpperTriangular := by
    intro r c hcr
    change c < r at hcr
    have hr0 : r ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le c) hcr)
    simp [diffD_def, hr0, hcr.ne']
  rw [Matrix.det_of_isUpperTriangular hup]
  exact Finset.prod_eq_one fun r _ ↦ by by_cases hr : r = 0 <;> simp [diffD_def, hr]

/-- Section 3 zero-top-row Hankel matrix `Γ_i^{(3)}` from Eq. `(\label{S2})`. -/
def hankelSec3 {N : ℕ} {R : Type*} [Zero R] (γ : Fin N → R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun r c ↦
    if h : 0 < (r : ℕ) ∧ (r : ℕ) + c ≤ N then γ ⟨(r : ℕ) + c - 1, by omega⟩ else 0

/-- Unfolding characterization of `hankelSec3`. -/
theorem hankelSec3_def {N : ℕ} {R : Type*} [Zero R] (γ : Fin N → R) :
    hankelSec3 γ = Matrix.of fun (r c : Fin (N + 1)) ↦
      if h : 0 < (r : ℕ) ∧ (r : ℕ) + c ≤ N then γ ⟨(r : ℕ) + c - 1, by omega⟩ else 0 :=
  rfl

@[simp]
theorem hankelSec3_row_zero {N : ℕ} {R : Type*} [Zero R] (γ : Fin N → R) (c : Fin (N + 1)) :
    hankelSec3 γ 0 c = 0 := by
  simp [hankelSec3_def]

/-- Section 3 elimination matrix `Δ^{(3)} = ∑_{i=1}^{n-1} (D⁻¹ Γ_i^{(3)})^2 + I_{N+1}`
from Eq. `(\label{DtX})`. -/
def deltaSec3 {n N : ℕ} {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  (∑ i : Fin (n - 1), (diffDInv N * hankelSec3 (γ i)) ^ 2) + 1

/-- Unfolding characterization of `deltaSec3`. -/
theorem deltaSec3_def {n N : ℕ} {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) :
    deltaSec3 γ = (∑ i : Fin (n - 1), (diffDInv N * hankelSec3 (γ i)) ^ 2) + 1 :=
  rfl

/-- Column vector `1 = (1, 0, …, 0)^T` in `R^{N+1}`. -/
def vecE0 (N : ℕ) {R : Type*} [Zero R] [One R] : Fin (N + 1) → R :=
  Pi.single 0 1

/-- Unfolding characterization of `vecE0`. -/
theorem vecE0_def (N : ℕ) {R : Type*} [Zero R] [One R] :
    vecE0 N (R := R) = Pi.single 0 1 :=
  rfl

@[simp]
theorem vecE0_zero (N : ℕ) {R : Type*} [Zero R] [One R] : vecE0 N (R := R) 0 = 1 := by
  simp [vecE0_def]

@[simp]
theorem vecE0_of_ne_zero (N : ℕ) {R : Type*} [Zero R] [One R] {r : Fin (N + 1)} (hr : r ≠ 0) :
    vecE0 N (R := R) r = 0 := by
  simp [vecE0_def, hr]

@[simp]
theorem diffD_mulVec_vecE0 (N : ℕ) {R : Type*} [Ring R] :
    diffD N (R := R) *ᵥ vecE0 N = vecE0 N := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · by_cases hr : r = 0 <;> simp [diffD_def, hr]
  · intro c _ hc0; simp [hc0]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

@[simp]
theorem diffDInv_mulVec_vecE0 (N : ℕ) {R : Type*} [Ring R] :
    diffDInv N (R := R) *ᵥ vecE0 N = vecE0 N := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
  · by_cases hr : r = 0 <;> simp [diffDInv_def, hr]
  · intro c _ hc0; simp [hc0]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

/-- Right-hand side vector of the eliminated Section 3 system `\eqref{DtX}`:
`-D⁻¹ Γ_j^{(3)} D⁻¹ 1` for `j < n - 1` and `1` for `j = n - 1`. -/
def sec3Rhs {n N : ℕ} {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) : Fin (N + 1) → R :=
  if h : (j : ℕ) < n - 1 then
    -(diffDInv N *ᵥ (hankelSec3 (γ ⟨j.1, h⟩) *ᵥ vecE0 N))
  else
    vecE0 N

/-- Unfolding characterization of `sec3Rhs`. -/
theorem sec3Rhs_def {n N : ℕ} {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) :
    sec3Rhs γ j = if h : (j : ℕ) < n - 1 then
      -(diffDInv N *ᵥ (hankelSec3 (γ ⟨j.1, h⟩) *ᵥ vecE0 N)) else vecE0 N :=
  rfl

@[simp]
theorem sec3Rhs_castPred {n N : ℕ} {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin (n - 1)) :
    sec3Rhs γ (castPredFin j) = -(diffDInv N *ᵥ (hankelSec3 (γ j) *ᵥ vecE0 N)) := by
  simp [sec3Rhs_def, j.isLt]

@[simp]
theorem sec3Rhs_lastIdx {n N : ℕ} [NeZero n] {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) :
    sec3Rhs γ (lastIdx n) = vecE0 N := by
  simp [sec3Rhs_def]

end IndicesAndMatrices

/-! ### 2. Coefficient vectors and linear system equivalence -/

section SystemEquiv

/-- Extract the vector `(p.coeff 0, …, p.coeff N)` from a Laurent polynomial `p`. -/
noncomputable def laurentToCoeffVec {N : ℕ} {R : Type*} [Semiring R] (p : R[T;T⁻¹]) :
    Fin (N + 1) → R :=
  fun k ↦ p.coeff (k : ℤ)

/-- Reconstruct a polynomial in `P⁺_N` from its coefficient vector `(X 0, …, X N)`. -/
noncomputable def coeffVecToLaurent {N : ℕ} {R : Type*} [Semiring R] (X : Fin (N + 1) → R) :
    R[T;T⁻¹] :=
  ∑ k : Fin (N + 1), LaurentPolynomial.C (X k) * LaurentPolynomial.T (k : ℤ)

@[simp]
theorem laurentToCoeffVec_apply {N : ℕ} {R : Type*} [Semiring R] (p : R[T;T⁻¹])
    (k : Fin (N + 1)) : laurentToCoeffVec p k = p.coeff (k : ℤ) :=
  rfl

theorem isPolyDegLe_coeffVecToLaurent {N : ℕ} {R : Type*} [Semiring R] (X : Fin (N + 1) → R) :
    IsPolyDegLe N (coeffVecToLaurent X) := by
  refine IsPolyDegLe.sum fun k _ ↦ ?_
  exact isPolyDegLe_C_mul_T_natCast (Nat.lt_succ_iff.mp k.isLt) (X k)

@[simp]
theorem laurentToCoeffVec_coeffVecToLaurent {N : ℕ} {R : Type*} [Semiring R]
    (X : Fin (N + 1) → R) : laurentToCoeffVec (coeffVecToLaurent X) = X := by
  ext r
  rw [laurentToCoeffVec_apply, coeffVecToLaurent, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single r]
  · rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_left rfl, mul_one]
  · intro k _ hkr
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, ite_eq_right, mul_zero]
    intro hEq
    exact hkr (Fin.ext (by omega))
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

theorem coeffVecToLaurent_laurentToCoeffVec_of_isPolyDegLe {N : ℕ} {R : Type*} [Semiring R]
    {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    coeffVecToLaurent (N := N) (laurentToCoeffVec (N := N) p) = p :=
  (eq_sum_fin_of_isPolyDegLe hp).symm

theorem diffD_mulVec_zero_eq_evalOne {N : ℕ} {R : Type*} [CommSemiring R]
    {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    (diffD N *ᵥ laurentToCoeffVec p) 0 = p.evalOne := by
  rw [Matrix.mulVec, dotProduct, evalOne_eq_sum_fin_of_isPolyDegLe hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [diffD_def]

theorem diffD_mulVec_of_ne_zero {N : ℕ} {R : Type*} [Semiring R]
    (X : Fin (N + 1) → R) {r : Fin (N + 1)} (hr : r ≠ 0) :
    (diffD N *ᵥ X) r = X r := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
  · simp [diffD_def, hr]
  · intro k _ hkr
    simp [diffD_def, hr, hkr.symm]
  · intro hr0; exact False.elim (hr0 (Finset.mem_univ r))

theorem coeff_genLaurent_mul_of_lt_neg {N : ℕ} {R : Type*} [CommSemiring R]
    (γ : Fin N → R) {y : R[T;T⁻¹]} (hy : IsPolyDegLe N y) {d : ℤ} (hd : d < -(N : ℤ)) :
    (genLaurent γ * y).coeff d = 0 := by
  rw [genLaurent_def, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul]
  have hk := k.isLt
  rw [hy.coeff_eq_zero_of_neg (by omega), mul_zero]

theorem coeff_genLaurent_mul_of_isPolyDegLe_neg {N : ℕ} {R : Type*} [CommSemiring R]
    (γ : Fin N → R) {y : R[T;T⁻¹]} (hy : IsPolyDegLe N y) {r : Fin (N + 1)} (hr : r ≠ 0) :
    (genLaurent γ * y).coeff (-(r : ℤ)) = (hankelSec3 γ *ᵥ laurentToCoeffVec y) r := by
  rw [genLaurent_def, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [mul_assoc, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_T_mul,
    sub_neg_eq_add]
  have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
  let s : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (r : ℕ) ≤ k + 1
  let t : Finset (Fin (N + 1)) := Finset.univ.filter fun c : Fin (N + 1) ↦ (r : ℕ) + c ≤ N
  have hs : ∑ k : Fin N, γ k * y.coeff (-(r : ℤ) + ((k : ℤ) + 1)) =
      ∑ k ∈ s, γ k * y.coeff (-(r : ℤ) + ((k : ℤ) + 1)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    rw [Finset.mem_filter, not_and, not_le] at hk
    have hlt := hk (Finset.mem_univ k)
    rw [hy.coeff_eq_zero_of_neg (by omega), mul_zero]
  have ht : (hankelSec3 γ *ᵥ laurentToCoeffVec y) r =
      ∑ c ∈ t, hankelSec3 γ r c * laurentToCoeffVec y c := by
    rw [Matrix.mulVec, dotProduct]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
    rw [Finset.mem_filter, not_and, not_le] at hc
    have hgt := hc (Finset.mem_univ c)
    rw [hankelSec3_def, Matrix.of_apply]
    split_ifs with h
    · exact absurd h.2 (not_le.mpr hgt)
    · rw [zero_mul]
  rw [hs, ht]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1 + 1 - r.1, by have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by have := k.isLt; have := hk.2; dsimp; omega⟩
  · intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_filter] at hk₁ hk₂
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    exact Fin.ext (by have := hk₁.2; have := hk₂.2; omega)
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨⟨r.1 + c.1 - 1, by have := hc.2; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hcond : 0 < (r : ℕ) ∧ (r : ℕ) + (k.1 + 1 - r.1) ≤ N :=
      ⟨hr_pos, by have := k.isLt; have := hk.2; omega⟩
    have hidx : (⟨(r : ℕ) + (k.1 + 1 - r.1) - 1, by omega⟩ : Fin N) = k :=
      Fin.ext (by dsimp; have := hk.2; omega)
    have hcoeff : -(r : ℤ) + ((k : ℤ) + 1) = ((k.1 + 1 - r.1 : ℕ) : ℤ) := by
      have := hk.2
      omega
    rw [hankelSec3_def, Matrix.of_apply]
    split_ifs with h
    · rw [hidx, laurentToCoeffVec_apply, hcoeff]
    · exact absurd hcond h

/-- Section 3 homogeneous polynomial system `\eqref{S1}` for `x : Fin n → R[T;T⁻¹]` with respect
to generators `ζ : Fin (n - 1) → R[T;T⁻¹]`. -/
def SolvesS1 {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) (x : Fin n → R[T;T⁻¹]) : Prop :=
  (∀ a : Fin n, IsPolyDegLe N (x a)) ∧
  (∀ i : Fin (n - 1),
    IsLaurentNonneg (ζ i * x (lastIdx n) - LaurentPolynomial.invert (x (castPredFin i)))) ∧
  IsLaurentNonneg
    ((∑ i : Fin (n - 1), ζ i * x (castPredFin i)) + LaurentPolynomial.invert (x (lastIdx n)))

/-- System `\eqref{S1}` together with the normalization `x(1) = e_j` from `\eqref{X1}`. -/
def SolvesS1WithEval {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (ζ : Fin (n - 1) → R[T;T⁻¹]) (j : Fin n) (x : Fin n → R[T;T⁻¹]) : Prop :=
  SolvesS1 N ζ x ∧ ∀ a : Fin n, (x a).evalOne = if a = j then 1 else 0

/-- Coefficient linear system `\eqref{S2}` for coefficient vectors `X : Fin n → Fin (N + 1) → R`. -/
def SolvesS2 {n N : ℕ} [NeZero n] {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) (X : Fin n → Fin (N + 1) → R) : Prop :=
  (∀ i : Fin (n - 1),
    diffD N *ᵥ X (castPredFin i) - hankelSec3 (γ i) *ᵥ X (lastIdx n) =
      if castPredFin i = j then vecE0 N else 0) ∧
  (∑ i : Fin (n - 1), hankelSec3 (γ i) *ᵥ X (castPredFin i)) + diffD N *ᵥ X (lastIdx n) =
    if lastIdx n = j then vecE0 N else 0

/-- Eliminated Section 3 system `\eqref{Xi}` + `\eqref{DtX}`. -/
def SolvesEliminatedSec3 {n N : ℕ} [NeZero n] {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) (X : Fin n → Fin (N + 1) → R) : Prop :=
  (∀ i : Fin (n - 1),
    X (castPredFin i) =
      diffDInv N *ᵥ (hankelSec3 (γ i) *ᵥ X (lastIdx n)) +
        if castPredFin i = j then vecE0 N else 0) ∧
  deltaSec3 γ *ᵥ X (lastIdx n) = sec3Rhs γ j

/-- Equivalence between `\eqref{S1}` + `\eqref{X1}` and the coefficient system `\eqref{S2}`. -/
theorem solvesS1WithEval_iff_solvesS2 {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} {j : Fin n} {x : Fin n → R[T;T⁻¹]}
    (hdeg : ∀ a : Fin n, IsPolyDegLe N (x a)) :
    SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j x ↔
      SolvesS2 γ j (fun a ↦ laurentToCoeffVec (x a)) := by
  constructor
  · rintro ⟨⟨_, hs1, hlast⟩, hev⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · ext r
      by_cases hr : r = 0
      · subst hr
        have hhk : (hankelSec3 (γ i) *ᵥ laurentToCoeffVec (x (lastIdx n))) 0 = 0 := by
          simp [Matrix.mulVec, dotProduct]
        rw [Pi.sub_apply, hhk, sub_zero, diffD_mulVec_zero_eq_evalOne (hdeg (castPredFin i)),
          hev (castPredFin i)]
        split_ifs <;> simp
      · have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
        have hzero := (hs1 i).coeff_eq_zero (k := -(r : ℤ)) (by omega)
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          coeff_genLaurent_mul_of_isPolyDegLe_neg (γ i) (hdeg (lastIdx n)) hr,
          LaurentPolynomial.invert_apply, neg_neg, ← laurentToCoeffVec_apply,
          ← diffD_mulVec_of_ne_zero (laurentToCoeffVec (x (castPredFin i))) hr,
          sub_eq_zero] at hzero
        rw [Pi.sub_apply, ← hzero, sub_self]
        split_ifs <;> simp [hr]
    · ext r
      by_cases hr : r = 0
      · subst hr
        have hsum0 : (∑ i : Fin (n - 1),
            hankelSec3 (γ i) *ᵥ laurentToCoeffVec (x (castPredFin i))) 0 = 0 := by
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
        rw [Pi.add_apply, hsum0, zero_add, diffD_mulVec_zero_eq_evalOne (hdeg (lastIdx n)),
          hev (lastIdx n)]
        split_ifs <;> simp
      · have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
        have hzero := hlast.coeff_eq_zero (k := -(r : ℤ)) (by omega)
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
          Finset.sum_apply'] at hzero
        simp_rw [coeff_genLaurent_mul_of_isPolyDegLe_neg _ (hdeg _) hr] at hzero
        rw [LaurentPolynomial.invert_apply, neg_neg, ← laurentToCoeffVec_apply,
          ← diffD_mulVec_of_ne_zero (laurentToCoeffVec (x (lastIdx n))) hr] at hzero
        rw [Pi.add_apply, Finset.sum_apply, hzero]
        split_ifs <;> simp [hr]
  · rintro ⟨hs2, hlast2⟩
    refine ⟨⟨hdeg, fun i ↦ ?_, ?_⟩, fun a ↦ ?_⟩
    · intro d hd
      by_cases hdN : d < -(N : ℤ)
      · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          coeff_genLaurent_mul_of_lt_neg (γ i) (hdeg (lastIdx n)) hdN,
          LaurentPolynomial.invert_apply,
          (hdeg (castPredFin i)).coeff_eq_zero_of_gt (by omega), sub_zero]
      · have hd_range : 0 < (-d).toNat ∧ (-d).toNat < N + 1 := by omega
        let r : Fin (N + 1) := ⟨(-d).toNat, hd_range.2⟩
        have hr0 : r ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [r] at hv
          omega
        have hrd : -(r : ℤ) = d := by
          dsimp [r]
          omega
        have hrow := congrFun (hs2 i) r
        dsimp only at hrow
        rw [Pi.sub_apply, diffD_mulVec_of_ne_zero _ hr0] at hrow
        have hrhs : (if castPredFin i = j then vecE0 N (R := R) else 0) r = 0 := by
          split_ifs <;> simp [hr0]
        rw [hrhs, sub_eq_zero] at hrow
        rw [← hrd, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          coeff_genLaurent_mul_of_isPolyDegLe_neg (γ i) (hdeg (lastIdx n)) hr0,
          LaurentPolynomial.invert_apply, neg_neg, ← laurentToCoeffVec_apply, hrow, sub_self]
    · intro d hd
      by_cases hdN : d < -(N : ℤ)
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
          Finset.sum_apply']
        simp_rw [coeff_genLaurent_mul_of_lt_neg _ (hdeg _) hdN]
        rw [Finset.sum_const_zero, zero_add, LaurentPolynomial.invert_apply,
          (hdeg (lastIdx n)).coeff_eq_zero_of_gt (by omega)]
      · have hd_range : 0 < (-d).toNat ∧ (-d).toNat < N + 1 := by omega
        let r : Fin (N + 1) := ⟨(-d).toNat, hd_range.2⟩
        have hr0 : r ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [r] at hv
          omega
        have hrd : -(r : ℤ) = d := by
          dsimp [r]
          omega
        have hrow := congrFun hlast2 r
        dsimp only at hrow
        rw [Pi.add_apply, Finset.sum_apply, diffD_mulVec_of_ne_zero _ hr0] at hrow
        have hrhs : (if lastIdx n = j then vecE0 N (R := R) else 0) r = 0 := by
          split_ifs <;> simp [hr0]
        rw [hrhs] at hrow
        rw [← hrd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
          Finset.sum_apply']
        simp_rw [coeff_genLaurent_mul_of_isPolyDegLe_neg _ (hdeg _) hr0]
        rw [LaurentPolynomial.invert_apply, neg_neg, ← laurentToCoeffVec_apply, hrow]
    · rcases eq_castPredFin_or_eq_lastIdx a with ⟨i, rfl⟩ | rfl
      · have h0 := congrFun (hs2 i) 0
        rw [Pi.sub_apply, diffD_mulVec_zero_eq_evalOne (hdeg (castPredFin i)), Matrix.mulVec,
          dotProduct] at h0
        simp only [hankelSec3_row_zero, zero_mul, Finset.sum_const_zero, sub_zero] at h0
        rw [h0]
        split_ifs <;> simp
      · have h0 := congrFun hlast2 0
        have hsum0 : (∑ i : Fin (n - 1),
            hankelSec3 (γ i) *ᵥ laurentToCoeffVec (x (castPredFin i))) 0 = 0 := by
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
        rw [Pi.add_apply, hsum0, zero_add, diffD_mulVec_zero_eq_evalOne (hdeg (lastIdx n))] at h0
        rw [h0]
        split_ifs <;> simp

/-- Equivalence between `\eqref{S2}` and the eliminated system `\eqref{Xi}` + `\eqref{DtX}`. -/
theorem solvesS2_iff_solvesEliminatedSec3 {n N : ℕ} [NeZero n] {R : Type*} [Ring R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) (X : Fin n → Fin (N + 1) → R) :
    SolvesS2 γ j X ↔ SolvesEliminatedSec3 γ j X := by
  have hmulD (i : Fin (n - 1)) :
      diffD N *ᵥ X (castPredFin i) - hankelSec3 (γ i) *ᵥ X (lastIdx n) =
        (if castPredFin i = j then vecE0 N else 0) ↔
      X (castPredFin i) =
        diffDInv N *ᵥ (hankelSec3 (γ i) *ᵥ X (lastIdx n)) +
          if castPredFin i = j then vecE0 N else 0 := by
    constructor
    · intro h
      have h' := congrArg (diffDInv N *ᵥ ·) h
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, diffDInv_mul_diffD, Matrix.one_mulVec,
        sub_eq_iff_eq_add] at h'
      rw [h', add_comm (diffDInv N *ᵥ (if castPredFin i = j then vecE0 N else 0))]
      congr 1
      split_ifs <;> simp
    · intro h
      have h' := congrArg (diffD N *ᵥ ·) h
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, diffD_mul_diffDInv, Matrix.one_mulVec] at h'
      rw [sub_eq_iff_eq_add, h', add_comm (hankelSec3 (γ i) *ᵥ X (lastIdx n))]
      congr 1
      split_ifs <;> simp
  have hdelta :
      (∑ i : Fin (n - 1), (diffDInv N * hankelSec3 (γ i)) ^ 2 *ᵥ X (lastIdx n)) +
          X (lastIdx n) =
        deltaSec3 γ *ᵥ X (lastIdx n) := by
    rw [deltaSec3_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  have hsq : ∀ i : Fin (n - 1),
      diffDInv N *ᵥ (hankelSec3 (γ i) *ᵥ (diffDInv N *ᵥ (hankelSec3 (γ i) *ᵥ X (lastIdx n)))) =
        (diffDInv N * hankelSec3 (γ i)) ^ 2 *ᵥ X (lastIdx n) := by
    intro i
    rw [pow_two, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  constructor
  · rintro ⟨hs2, hlast⟩
    have hxi : ∀ i : Fin (n - 1),
        X (castPredFin i) =
          diffDInv N *ᵥ (hankelSec3 (γ i) *ᵥ X (lastIdx n)) +
            if castPredFin i = j then vecE0 N else 0 :=
      fun i ↦ (hmulD i).mp (hs2 i)
    refine ⟨hxi, ?_⟩
    have hlast' := congrArg (diffDInv N *ᵥ ·) hlast
    rw [Matrix.mulVec_add, Matrix.mulVec_sum] at hlast'
    simp_rw [hxi, Matrix.mulVec_add, hsq] at hlast'
    rw [Finset.sum_add_distrib, Matrix.mulVec_mulVec, diffDInv_mul_diffD, Matrix.one_mulVec]
      at hlast'
    have hshift :
        (∑ i : Fin (n - 1),
            diffDInv N *ᵥ
              (hankelSec3 (γ i) *ᵥ if castPredFin i = j then vecE0 N else 0)) +
          deltaSec3 γ *ᵥ X (lastIdx n) =
        diffDInv N *ᵥ if lastIdx n = j then vecE0 N else 0 := by
      rw [← hdelta]
      exact by simpa [add_comm, add_left_comm, add_assoc] using hlast'
    rcases eq_castPredFin_or_eq_lastIdx j with ⟨j₀, rfl⟩ | rfl
    · have hsum_rhs :
          ∑ i : Fin (n - 1),
            diffDInv N *ᵥ
              (hankelSec3 (γ i) *ᵥ if castPredFin i = castPredFin j₀ then vecE0 N else 0) =
            diffDInv N *ᵥ (hankelSec3 (γ j₀) *ᵥ vecE0 N) := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro i _ hij; simp [hij]
        · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
      have hlast_zero : (if lastIdx n = castPredFin j₀ then vecE0 N (R := R) else 0) = 0 := by
        simp
      rw [hsum_rhs, hlast_zero, Matrix.mulVec_zero] at hshift
      rw [eq_neg_of_add_eq_zero_right hshift, sec3Rhs_castPred]
    · have hsum_zero :
          ∑ i : Fin (n - 1),
            diffDInv N *ᵥ
              (hankelSec3 (γ i) *ᵥ if castPredFin i = lastIdx n then vecE0 N else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp
      rw [hsum_zero, zero_add] at hshift
      simpa [sec3Rhs_lastIdx] using hshift
  · rintro ⟨hxi, hdt⟩
    refine ⟨fun i ↦ (hmulD i).mpr (hxi i), ?_⟩
    have hmul_inv :
        diffDInv N *ᵥ
            ((∑ i : Fin (n - 1), hankelSec3 (γ i) *ᵥ X (castPredFin i)) +
              diffD N *ᵥ X (lastIdx n)) =
          diffDInv N *ᵥ (if lastIdx n = j then vecE0 N else 0) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sum]
      simp_rw [hxi, Matrix.mulVec_add, hsq]
      rw [Finset.sum_add_distrib, Matrix.mulVec_mulVec, diffDInv_mul_diffD, Matrix.one_mulVec]
      rcases eq_castPredFin_or_eq_lastIdx j with ⟨j₀, rfl⟩ | rfl
      · have hsum_rhs :
            ∑ i : Fin (n - 1),
              diffDInv N *ᵥ
                (hankelSec3 (γ i) *ᵥ if castPredFin i = castPredFin j₀ then vecE0 N else 0) =
              diffDInv N *ᵥ (hankelSec3 (γ j₀) *ᵥ vecE0 N) := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro i _ hij; simp [hij]
          · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
        rw [add_right_comm, hdelta, hdt, sec3Rhs_castPred, hsum_rhs, neg_add_cancel]
        simp
      · have hsum_zero :
            ∑ i : Fin (n - 1),
              diffDInv N *ᵥ
                (hankelSec3 (γ i) *ᵥ if castPredFin i = lastIdx n then vecE0 N else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp
        rw [hsum_zero, add_zero, hdelta, hdt, sec3Rhs_lastIdx]
        simp
    have hback := congrArg (diffD N *ᵥ ·) hmul_inv
    simpa only [Matrix.mulVec_mulVec, diffD_mul_diffDInv, Matrix.one_mulVec] using hback

end SystemEquiv

/-! ### 3. Matrix assembly, direct paraunitarity, uniqueness, and Theorem 1 -/

section ParaunitaryAndTheorem1

/-- Column transformation `\hat{U}_j` reversing the coefficients of `x_n`:
`(x_1, …, x_{n-1}, t^N x_n~)`. -/
noncomputable def colBuild {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (x : Fin n → R[T;T⁻¹]) : Fin n → R[T;T⁻¹] :=
  fun i ↦ if i = lastIdx n then LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (x i)
    else x i

/-- Matrix `U = (\hat{U}_1, …, \hat{U}_n)` assembled from `n` column solutions `xCols`. -/
noncomputable def matFromCols {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (xCols : Fin n → Fin n → R[T;T⁻¹]) : Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
  Matrix.of fun i j ↦ colBuild N (xCols j) i

@[simp]
theorem colBuild_apply_ne_last {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (x : Fin n → R[T;T⁻¹]) {i : Fin n} (hi : i ≠ lastIdx n) :
    colBuild N x i = x i := by
  simp [colBuild, hi]

theorem colBuild_apply_castPred {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (x : Fin n → R[T;T⁻¹]) (i : Fin (n - 1)) :
    colBuild N x (castPredFin i) = x (castPredFin i) :=
  colBuild_apply_ne_last N x (castPredFin_ne_lastIdx i)

@[simp]
theorem colBuild_apply_last {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (x : Fin n → R[T;T⁻¹]) :
    colBuild N x (lastIdx n) =
      LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (x (lastIdx n)) := by
  simp [colBuild]

@[simp]
theorem matFromCols_apply {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (xCols : Fin n → Fin n → R[T;T⁻¹]) (i j : Fin n) :
    matFromCols N xCols i j = colBuild N (xCols j) i :=
  rfl

theorem isPolyDegLe_matFromCols {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {xCols : Fin n → Fin n → R[T;T⁻¹]} (hdeg : ∀ j a, IsPolyDegLe N (xCols j a))
    (i j : Fin n) : IsPolyDegLe N (matFromCols N xCols i j) := by
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · simp [hdeg j (castPredFin i₀)]
  · rw [matFromCols_apply, colBuild_apply_last]
    exact T_mul_invert_mem_isPolyDegLe (hdeg j (lastIdx n))

theorem evalMatrixOne_matFromCols_eq_one {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {xCols : Fin n → Fin n → R[T;T⁻¹]}
    (hev : ∀ j a, (xCols j a).evalOne = if a = j then 1 else 0) :
    evalMatrixOne (matFromCols N xCols) = 1 := by
  ext i j
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · simp [hev j (castPredFin i₀), Matrix.one_apply]
  · rw [evalMatrixOne_apply, matFromCols_apply, colBuild_apply_last, evalOne_T_mul_invert,
      hev j (lastIdx n), Matrix.one_apply]

private lemma diagShift_mul_matFromCols_apply_castPred {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] (xCols : Fin n → Fin n → R[T;T⁻¹]) (i : Fin (n - 1)) (j : Fin n) :
    (diagShiftMatrix n N (R := R) * matFromCols N xCols) (castPredFin i) j =
      xCols j (castPredFin i) := by
  rw [diagShiftMatrix_def, Matrix.diagonal_mul]
  simp [castPredFin_ne_lastIdx i]

private lemma diagShift_mul_matFromCols_apply_last {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (xCols : Fin n → Fin n → R[T;T⁻¹]) (j : Fin n) :
    (diagShiftMatrix n N (R := R) * matFromCols N xCols) (lastIdx n) j =
      LaurentPolynomial.invert (xCols j (lastIdx n)) := by
  rw [diagShiftMatrix_def, Matrix.diagonal_mul]
  simp only [↓reduceIte, matFromCols_apply, colBuild_apply_last]
  rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

/-- Every entry of `G * D_N * matFromCols N xCols` lies in `P⁺` when each column solves
`\eqref{S1}`. -/
theorem isLaurentNonneg_genMatrix_mul_diagShift_matFromCols {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1 N ζ (xCols j)) (i j : Fin n) :
    IsLaurentNonneg
      ((genMatrix ζ * (diagShiftMatrix n N (R := R) * matFromCols N xCols)) i j) := by
  rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · have hsum : ∑ k : Fin (n - 1),
        genMatrix ζ (castPredFin i₀) (castPredFin k) *
          (diagShiftMatrix n N (R := R) * matFromCols N xCols) (castPredFin k) j =
        xCols j (castPredFin i₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [genMatrix_apply_self, one_mul, diagShift_mul_matFromCols_apply_castPred]
      · intro k _ hki
        rw [genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx i₀)
          (fun h ↦ hki (castPredFin_injective n h).symm), zero_mul]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    rw [hsum, genMatrix_apply_of_ne_last_of_ne ζ (castPredFin_ne_lastIdx i₀)
      (castPredFin_ne_lastIdx i₀), zero_mul, add_zero]
    exact ((hs1 j).1 (castPredFin i₀)).isLaurentNonneg
  · simp_rw [genMatrix_apply_last_castPred, diagShift_mul_matFromCols_apply_castPred,
      genMatrix_apply_self, one_mul, diagShift_mul_matFromCols_apply_last]
    exact (hs1 j).2.2

/-- Every entry of `paraConj (genMatrix (-ζ)) * D_N * matFromCols N xCols` lies in `P⁻` when each
column solves `\eqref{S1}`. -/
theorem isLaurentNonpos_paraConj_genMatrixNeg_mul_diagShift_matFromCols {n N : ℕ} [NeZero n]
    {R : Type*} [CommRing R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1 N ζ (xCols j)) (i j : Fin n) :
    IsLaurentNonpos
      ((paraConj (genMatrix (-ζ)) *
        (diagShiftMatrix n N (R := R) * matFromCols N xCols)) i j) := by
  rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last]
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · have hsum : ∑ k : Fin (n - 1),
        paraConj (genMatrix (-ζ)) (castPredFin i₀) (castPredFin k) *
          (diagShiftMatrix n N (R := R) * matFromCols N xCols) (castPredFin k) j =
        xCols j (castPredFin i₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [paraConj_apply, genMatrix_apply_self, map_one, one_mul,
          diagShift_mul_matFromCols_apply_castPred]
      · intro k _ hki
        rw [paraConj_apply, genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx k)
          (fun h ↦ hki (castPredFin_injective n h)), map_zero, zero_mul]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    rw [hsum, paraConj_apply, genMatrix_apply_last_castPred, Pi.neg_apply, map_neg,
      diagShift_mul_matFromCols_apply_last, neg_mul, ← sub_eq_add_neg]
    have heq :
        xCols j (castPredFin i₀) -
            LaurentPolynomial.invert (ζ i₀) * LaurentPolynomial.invert (xCols j (lastIdx n)) =
          -LaurentPolynomial.invert
            (ζ i₀ * xCols j (lastIdx n) - LaurentPolynomial.invert (xCols j (castPredFin i₀))) := by
      rw [map_sub, map_mul, LaurentPolynomial.involutive_invert, neg_sub]
    rw [heq]
    exact (isLaurentNonpos_invert_iff.mpr ((hs1 j).2.1 i₀)).neg
  · have hsum : ∑ k : Fin (n - 1),
        paraConj (genMatrix (-ζ)) (lastIdx n) (castPredFin k) *
          (diagShiftMatrix n N (R := R) * matFromCols N xCols) (castPredFin k) j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [paraConj_apply, genMatrix_apply_of_ne_last_of_ne (-ζ) (castPredFin_ne_lastIdx k)
          (castPredFin_ne_lastIdx k), map_zero, zero_mul]
    rw [hsum, zero_add, paraConj_apply, genMatrix_apply_self, map_one, one_mul,
      diagShift_mul_matFromCols_apply_last]
    exact isLaurentNonpos_invert_iff.mpr ((hs1 j).1 (lastIdx n)).isLaurentNonneg

private lemma paraConj_matFromCols_mul_isLaurentNonneg {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols xCols' : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1 N ζ (xCols j)) (hs1' : ∀ j, SolvesS1 N ζ (xCols' j)) (i j : Fin n) :
    IsLaurentNonneg ((paraConj (matFromCols N xCols') * matFromCols N xCols) i j) := by
  let G := genMatrix ζ
  let GInv := genMatrix (-ζ)
  let D := diagShiftMatrix n N (R := R)
  let U := matFromCols N xCols
  let U' := matFromCols N xCols'
  let A := G * (D * U)
  let B' := paraConj GInv * (D * U')
  have hDU : D * U = GInv * A := by
    change D * U = GInv * (G * (D * U))
    rw [← Matrix.mul_assoc, genMatrix_neg_mul, Matrix.one_mul]
  have hDU' : D * U' = paraConj G * B' := by
    change D * U' = paraConj G * (paraConj GInv * (D * U'))
    rw [← Matrix.mul_assoc, ← paraConj_mul, genMatrix_neg_mul, paraConj_one, Matrix.one_mul]
  have hprod : paraConj U' * U = paraConj B' * A := by
    calc
      paraConj U' * U = paraConj U' * ((paraConj D * D) * U) := by
            rw [paraConj_diagShiftMatrix_mul_self, Matrix.one_mul]
      _ = paraConj (D * U') * (D * U) := by
            rw [paraConj_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = paraConj (paraConj G * B') * (GInv * A) := by rw [hDU, hDU']
      _ = paraConj B' * ((G * GInv) * A) := by
            rw [paraConj_mul, paraConj_paraConj, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = paraConj B' * A := by rw [genMatrix_mul_neg, Matrix.one_mul]
  rw [hprod]
  refine isLaurentNonneg_mul (fun r c ↦ ?_) (fun r c ↦ ?_) i j
  · rw [paraConj_apply, isLaurentNonneg_invert_iff]
    exact isLaurentNonpos_paraConj_genMatrixNeg_mul_diagShift_matFromCols hs1' c r
  · exact isLaurentNonneg_genMatrix_mul_diagShift_matFromCols hs1 r c

/-- Master bilinear identity for two `\eqref{S1}` matrix solutions: `U'~ * U` is a constant matrix
equal to its evaluation at `t = 1`. -/
theorem paraConj_matFromCols_mul_eq_C_evalMatrixOne {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols xCols' : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1 N ζ (xCols j)) (hs1' : ∀ j, SolvesS1 N ζ (xCols' j)) :
    paraConj (matFromCols N xCols') * matFromCols N xCols =
      (evalMatrixOne (paraConj (matFromCols N xCols') * matFromCols N xCols)).map
        LaurentPolynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  have hp : IsLaurentNonneg ((paraConj (matFromCols N xCols') * matFromCols N xCols) i j) :=
    paraConj_matFromCols_mul_isLaurentNonneg hs1 hs1' i j
  have hp' : IsLaurentNonneg
      (LaurentPolynomial.invert ((paraConj (matFromCols N xCols') * matFromCols N xCols) i j)) := by
    have hsym :
        LaurentPolynomial.invert ((paraConj (matFromCols N xCols') * matFromCols N xCols) i j) =
          (paraConj (matFromCols N xCols) * matFromCols N xCols') j i := by
      have hpc := congrFun (congrFun
        (paraConj_mul (paraConj (matFromCols N xCols')) (matFromCols N xCols)) j) i
      rw [paraConj_paraConj] at hpc
      simpa [paraConj_apply] using hpc
    rw [hsym]
    exact paraConj_matFromCols_mul_isLaurentNonneg hs1' hs1 j i
  exact eq_C_of_isLaurentNonneg_of_evalOne hp hp'

/-- Direct proof of `\eqref{UUT1}`: `matFromCols N xCols` is paraunitary whenever `xCols` solves
`\eqref{S1}` + `\eqref{X1}`. -/
theorem isParaunitary_matFromCols {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1WithEval N ζ j (xCols j)) :
    IsParaunitary (matFromCols N xCols) := by
  rw [isParaunitary_iff_paraConj_mul]
  have hC := paraConj_matFromCols_mul_eq_C_evalMatrixOne (fun j ↦ (hs1 j).1) (fun j ↦ (hs1 j).1)
  have hev : evalMatrixOne (matFromCols N xCols) = 1 :=
    evalMatrixOne_matFromCols_eq_one fun j a ↦ (hs1 j).2 a
  rw [evalMatrixOne_mul, evalMatrixOne_paraConj, hev, Matrix.transpose_one, Matrix.mul_one] at hC
  simpa using hC

private lemma isLaurentNonneg_finset_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[T;T⁻¹]) (hf : ∀ k ∈ s, IsLaurentNonneg (f k)) :
    IsLaurentNonneg (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma isLaurentNonpos_finset_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[T;T⁻¹]) (hf : ∀ k ∈ s, IsLaurentNonpos (f k)) :
    IsLaurentNonpos (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Determinant identity `det U = t^N` for any `\eqref{S1}` + `\eqref{X1}` matrix solution. -/
theorem det_matFromCols {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1WithEval N ζ j (xCols j)) :
    (matFromCols N xCols).det = LaurentPolynomial.T (N : ℤ) := by
  let G := genMatrix ζ
  let GInv := genMatrix (-ζ)
  let D := diagShiftMatrix n N (R := R)
  let U := matFromCols N xCols
  let A := G * (D * U)
  let B := paraConj GInv * (D * U)
  have hA_det : A.det = LaurentPolynomial.T (-(N : ℤ)) * U.det := by
    simp [A, G, D, Matrix.det_mul]
  have hB_det : B.det = LaurentPolynomial.T (-(N : ℤ)) * U.det := by
    simp [B, GInv, D, Matrix.det_mul]
  have hpos : IsLaurentNonneg (LaurentPolynomial.T (-(N : ℤ)) * U.det) := by
    rw [← hA_det, Matrix.det_apply']
    refine IsLaurentNonneg.sum fun σ _ ↦ ?_
    rw [← zsmul_eq_mul]
    exact (isLaurentNonneg_finset_prod Finset.univ _ fun k _ ↦
      isLaurentNonneg_genMatrix_mul_diagShift_matFromCols
        (fun j ↦ (hs1 j).1) (σ k) k).smul (σ.sign : ℤ)
  have hneg : IsLaurentNonpos (LaurentPolynomial.T (-(N : ℤ)) * U.det) := by
    rw [← hB_det, Matrix.det_apply']
    refine IsLaurentNonpos.sum fun σ _ ↦ ?_
    rw [← zsmul_eq_mul]
    exact (isLaurentNonpos_finset_prod Finset.univ _ fun k _ ↦
      isLaurentNonpos_paraConj_genMatrixNeg_mul_diagShift_matFromCols
        (fun j ↦ (hs1 j).1) (σ k) k).smul (σ.sign : ℤ)
  have hC := eq_C_coeff_zero_of_isLaurentNonneg_of_isLaurentNonpos hpos hneg
  have hev : (LaurentPolynomial.T (-(N : ℤ)) * U.det).evalOne = 1 := by
    have hevU : evalMatrixOne U = 1 := evalMatrixOne_matFromCols_eq_one fun j a ↦ (hs1 j).2 a
    rw [map_mul, LaurentPolynomial.evalOne_T, one_mul, ← det_evalMatrixOne, hevU, Matrix.det_one]
  have hcoeff : (LaurentPolynomial.T (-(N : ℤ)) * U.det).coeff 0 = 1 := by
    have hev' := congrArg LaurentPolynomial.evalOne hC
    rw [LaurentPolynomial.evalOne_C, hev] at hev'
    exact hev'.symm
  have h1 : LaurentPolynomial.T (-(N : ℤ)) * U.det = 1 := by
    rw [hC, hcoeff, map_one]
  calc
    U.det = LaurentPolynomial.T (N : ℤ) * (LaurentPolynomial.T (-(N : ℤ)) * U.det) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
    _ = LaurentPolynomial.T (N : ℤ) := by rw [h1, mul_one]

/-- Uniqueness of the matrix assembled from any two solutions of `\eqref{S1}` + `\eqref{X1}`. -/
theorem matFromCols_eq_of_solvesS1WithEval {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {ζ : Fin (n - 1) → R[T;T⁻¹]} {xCols xCols' : Fin n → Fin n → R[T;T⁻¹]}
    (hs1 : ∀ j, SolvesS1WithEval N ζ j (xCols j))
    (hs1' : ∀ j, SolvesS1WithEval N ζ j (xCols' j)) :
    matFromCols N xCols' = matFromCols N xCols := by
  have hC := paraConj_matFromCols_mul_eq_C_evalMatrixOne (fun j ↦ (hs1 j).1) (fun j ↦ (hs1' j).1)
  have hev : evalMatrixOne (matFromCols N xCols) = 1 :=
    evalMatrixOne_matFromCols_eq_one fun j a ↦ (hs1 j).2 a
  have hev' : evalMatrixOne (matFromCols N xCols') = 1 :=
    evalMatrixOne_matFromCols_eq_one fun j a ↦ (hs1' j).2 a
  rw [evalMatrixOne_mul, evalMatrixOne_paraConj, hev, hev', Matrix.transpose_one,
    Matrix.mul_one] at hC
  have hpara : paraConj (matFromCols N xCols') * matFromCols N xCols = 1 := by simpa using hC
  have hU' := isParaunitary_matFromCols hs1'
  calc
    matFromCols N xCols' = matFromCols N xCols' * 1 := (Matrix.mul_one _).symm
    _ = matFromCols N xCols' * (paraConj (matFromCols N xCols') * matFromCols N xCols) := by
          rw [hpara]
    _ = (matFromCols N xCols' * paraConj (matFromCols N xCols')) * matFromCols N xCols :=
          (Matrix.mul_assoc _ _ _).symm
    _ = matFromCols N xCols := by rw [isParaunitary_iff.mp hU', Matrix.one_mul]

/-- Recover column vectors `(x_1, …, x_n)` from any `n × n` polynomial matrix `U ∈ P⁺_N` by
reversing its last row via `t^N \widetilde{u_{nj}}`. -/
noncomputable def colsFromMat {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) : Fin n → Fin n → R[T;T⁻¹] :=
  fun j i ↦ if i = lastIdx n then LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert (U i j)
    else U i j

@[simp]
theorem matFromCols_colsFromMat {n : ℕ} [NeZero n] (N : ℕ) {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) :
    matFromCols N (colsFromMat N U) = U := by
  refine Matrix.ext fun i j ↦ ?_
  rcases eq_castPredFin_or_eq_lastIdx i with ⟨i₀, rfl⟩ | rfl
  · simp [colsFromMat, castPredFin_ne_lastIdx i₀]
  · simp only [matFromCols_apply, colBuild_apply_last, colsFromMat, ↓reduceIte]
    exact T_mul_invert_T_mul_invert N (U (lastIdx n) j)

/-- Any polynomial matrix `U ∈ (P⁺_N)^{n × n}` satisfying `G D_N U ∈ P⁺`, `U(1) = I_n`,
paraunitarity `U U~ = I_n`, and `det U = t^N` has columns solving `\eqref{S1}` + `\eqref{X1}`,
and is therefore uniquely determined. -/
theorem solvesS1WithEval_colsFromMat_of_poly_criterion {n N : ℕ} [NeZero n] {R : Type*}
    [CommRing R] {ζ : Fin (n - 1) → R[T;T⁻¹]} {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])}
    (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hpos : ∀ i j, IsLaurentNonneg ((genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) i j))
    (hev : evalMatrixOne U = 1) (hpara : IsParaunitary U)
    (hdet : U.det = LaurentPolynomial.T (N : ℤ)) (j : Fin n) :
    SolvesS1WithEval N ζ j (colsFromMat N U j) := by
  let G := genMatrix ζ
  let GInv := genMatrix (-ζ)
  let D := diagShiftMatrix n N (R := R)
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
        _ = 1 := by
              rw [← paraConj_mul, genMatrix_mul_neg, paraConj_one]
    calc
      paraConj GInv * (D * U)
          = (paraConj GInv * (D * U)) * 1 := (Matrix.mul_one _).symm
      _ = (paraConj GInv * (D * U)) * paraConj (A.adjugate * A) := by
            rw [Matrix.adjugate_mul, hAdet, one_smul, paraConj_one]
      _ = ((paraConj GInv * (D * U)) * paraConj A) * paraConj A.adjugate := by
            rw [paraConj_mul, ← Matrix.mul_assoc]
      _ = paraConj A.adjugate := by rw [hmul, Matrix.one_mul]
  have hneg : ∀ i k, IsLaurentNonpos ((paraConj GInv * (D * U)) i k) := by
    intro i k
    rw [hB_eq, paraConj_apply, isLaurentNonpos_invert_iff]
    exact isLaurentNonneg_adjugate hpos k i
  refine ⟨⟨fun a ↦ ?_, fun i ↦ ?_, ?_⟩, fun a ↦ ?_⟩
  · by_cases ha : a = lastIdx n
    · subst ha
      simpa [colsFromMat] using T_mul_invert_mem_isPolyDegLe (hdeg (lastIdx n) j)
    · simpa [colsFromMat, ha] using hdeg a j
  · have hB_entry := hneg (castPredFin i) j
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
    have heq :
        ζ i * colsFromMat N U j (lastIdx n) -
            LaurentPolynomial.invert (colsFromMat N U j (castPredFin i)) =
          -LaurentPolynomial.invert
            (U (castPredFin i) j +
              -LaurentPolynomial.invert (ζ i) *
                (LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) j)) := by
      simp only [colsFromMat, ↓reduceIte, castPredFin_ne_lastIdx, map_neg, map_add, map_mul,
        LaurentPolynomial.invert_T, neg_neg]
      rw [LaurentPolynomial.involutive_invert (ζ i)]
      ring
    rw [heq]
    exact (isLaurentNonneg_invert_iff.mpr hB_entry).neg
  · have hA_entry : IsLaurentNonneg ((G * (D * U)) (lastIdx n) j) := hpos (lastIdx n) j
    rw [Matrix.mul_apply, sum_fin_eq_sum_castPred_add_last] at hA_entry
    have hDU_cast : ∀ i : Fin (n - 1), (D * U) (castPredFin i) j = U (castPredFin i) j := by
      intro i
      simp [D, diagShiftMatrix_def, castPredFin_ne_lastIdx i]
    have hDU_last : (D * U) (lastIdx n) j = LaurentPolynomial.T (-(N : ℤ)) * U (lastIdx n) j := by
      simp [D, diagShiftMatrix_def]
    dsimp only [G] at hA_entry
    simp_rw [genMatrix_apply_last_castPred, hDU_cast, genMatrix_apply_self, one_mul, hDU_last]
      at hA_entry
    simpa [colsFromMat, castPredFin_ne_lastIdx, map_mul, LaurentPolynomial.invert_T,
      LaurentPolynomial.involutive_invert (U (lastIdx n) j), ← mul_assoc,
      ← LaurentPolynomial.T_add] using hA_entry
  · by_cases ha : a = lastIdx n
    · subst ha
      have hevj := congrFun (congrFun hev (lastIdx n)) j
      simpa [colsFromMat, evalOne_T_mul_invert, Matrix.one_apply] using hevj
    · have hevj := congrFun (congrFun hev a) j
      simpa [colsFromMat, ha, Matrix.one_apply] using hevj

/-- Uniqueness for Theorem 1 under the faithful paraunitarity and determinant conditions:
any two matrices `U, U' ∈ (P⁺_N)^{n × n}` satisfying `G D_N U ∈ P⁺`, `U(1) = I_n`,
`IsParaunitary U`, and `det U = t^N` must coincide. -/
theorem unique_of_poly_criterion {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {ζ : Fin (n - 1) → R[T;T⁻¹]} {U U' : Matrix (Fin n) (Fin n) (R[T;T⁻¹])}
    (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hpos : ∀ i j, IsLaurentNonneg ((genMatrix ζ * (diagShiftMatrix n N (R := R) * U)) i j))
    (hev : evalMatrixOne U = 1) (hpara : IsParaunitary U)
    (hdet : U.det = LaurentPolynomial.T (N : ℤ))
    (hdeg' : ∀ i j, IsPolyDegLe N (U' i j))
    (hpos' : ∀ i j, IsLaurentNonneg ((genMatrix ζ * (diagShiftMatrix n N (R := R) * U')) i j))
    (hev' : evalMatrixOne U' = 1) (hpara' : IsParaunitary U')
    (hdet' : U'.det = LaurentPolynomial.T (N : ℤ)) :
    U' = U := by
  have hs := solvesS1WithEval_colsFromMat_of_poly_criterion hdeg hpos hev hpara hdet
  have hs' := solvesS1WithEval_colsFromMat_of_poly_criterion hdeg' hpos' hev' hpara' hdet'
  simpa [matFromCols_colsFromMat] using matFromCols_eq_of_solvesS1WithEval hs hs'

/-- Explicit Section 3 coefficient vector solution `(X_1, …, X_n)` for column `j`. -/
noncomputable def sec3SolVec {n N : ℕ} {R : Type*} [CommRing R]
    (γ : Fin (n - 1) → Fin N → R) (j : Fin n) (a : Fin n) : Fin (N + 1) → R :=
  let xn := (deltaSec3 γ)⁻¹ *ᵥ sec3Rhs γ j
  if h : (a : ℕ) < n - 1 then
    diffDInv N *ᵥ (hankelSec3 (γ ⟨a.1, h⟩) *ᵥ xn) + if a = j then vecE0 N else 0
  else
    xn

/-- Explicit Section 3 Laurent polynomial vector `U_j` for column `j`. -/
noncomputable def sec3SolLaurent {n N : ℕ} {R : Type*} [CommRing R]
    (γ : Fin (n - 1) → Fin N → R) (j a : Fin n) : R[T;T⁻¹] :=
  coeffVecToLaurent (sec3SolVec γ j a)

/-- Explicit paraunitary polynomial matrix `U(t)` constructed by Section 3 when `det Δ^(3)` is
a unit. -/
noncomputable def sec3MatrixPoly {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (γ : Fin (n - 1) → Fin N → R) : Matrix (Fin n) (Fin n) (R[T;T⁻¹]) :=
  matFromCols N (sec3SolLaurent γ)

theorem sec3SolVec_solvesEliminatedSec3 {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) (j : Fin n) :
    SolvesEliminatedSec3 γ j (sec3SolVec γ j) := by
  have hlast : sec3SolVec γ j (lastIdx n) = (deltaSec3 γ)⁻¹ *ᵥ sec3Rhs γ j := by
    simp [sec3SolVec]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp [sec3SolVec, i.isLt]
  · rw [hlast, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem sec3SolLaurent_solvesS1WithEval {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) (j : Fin n) :
    SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j (sec3SolLaurent γ j) := by
  have hdeg : ∀ a, IsPolyDegLe N (sec3SolLaurent γ j a) := fun a ↦
    isPolyDegLe_coeffVecToLaurent (sec3SolVec γ j a)
  rw [solvesS1WithEval_iff_solvesS2 hdeg]
  have hvec : (fun a ↦ laurentToCoeffVec (sec3SolLaurent γ j a)) = sec3SolVec γ j := by
    funext a
    exact laurentToCoeffVec_coeffVecToLaurent (sec3SolVec γ j a)
  rw [hvec, solvesS2_iff_solvesEliminatedSec3]
  exact sec3SolVec_solvesEliminatedSec3 hdet j

/-- **Repaired Theorem 1** (over any commutative ring `R` where `IsUnit (deltaSec3 γ).det`):
`U = sec3MatrixPoly γ` has entries in `P⁺_N`, satisfies `G * D_N * U ∈ P⁺`, `U(1) = I_n`,
paraunitarity `U * U~ = I_n`, `det U = t^N`, orthogonal matrices `W₀ = U(-1)` and block
circulant `W`, and uniqueness among matrices satisfying the faithful criteria. -/
theorem sec3MatrixPoly_theorem {n N : ℕ} [NeZero n] {R : Type*} [CommRing R]
    {γ : Fin (n - 1) → Fin N → R} (hdet : IsUnit (deltaSec3 γ).det) :
    let U := sec3MatrixPoly γ
    let G := genMatrix (fun i ↦ genLaurent (γ i))
    (∀ i j, IsPolyDegLe N (U i j)) ∧
    (∀ i j, IsLaurentNonneg ((G * (diagShiftMatrix n N (R := R) * U)) i j)) ∧
    evalMatrixOne U = 1 ∧
    IsParaunitary U ∧
    U.det = LaurentPolynomial.T (N : ℤ) ∧
    IsOrthogonal (evalMatrixNegOne U) ∧
    IsOrthogonal (blockCirculantMatrix (N := N) U) ∧
    (∀ U' : Matrix (Fin n) (Fin n) (R[T;T⁻¹]),
      (∀ i j, IsPolyDegLe N (U' i j)) →
      (∀ i j, IsLaurentNonneg ((G * (diagShiftMatrix n N (R := R) * U')) i j)) →
      evalMatrixOne U' = 1 → IsParaunitary U' → U'.det = LaurentPolynomial.T (N : ℤ) →
      U' = U) := by
  have hs := sec3SolLaurent_solvesS1WithEval hdet
  have hdeg : ∀ i j, IsPolyDegLe N (sec3MatrixPoly γ i j) :=
    isPolyDegLe_matFromCols fun j a ↦ (hs j).1.1 a
  have hpos : ∀ i j, IsLaurentNonneg
      ((genMatrix (fun i ↦ genLaurent (γ i)) *
        (diagShiftMatrix n N (R := R) * sec3MatrixPoly γ)) i j) :=
    isLaurentNonneg_genMatrix_mul_diagShift_matFromCols fun j ↦ (hs j).1
  have hev : evalMatrixOne (sec3MatrixPoly γ) = 1 :=
    evalMatrixOne_matFromCols_eq_one fun j a ↦ (hs j).2 a
  have hpara : IsParaunitary (sec3MatrixPoly γ) := isParaunitary_matFromCols hs
  have hdetU : (sec3MatrixPoly γ).det = LaurentPolynomial.T (N : ℤ) := det_matFromCols hs
  refine ⟨hdeg, hpos, hev, hpara, hdetU, evalMatrixNegOne_isOrthogonal hpara,
    blockCirculantMatrix_isOrthogonal hdeg hpara, fun U' hdeg' hpos' hev' hpara' hdet' ↦
      unique_of_poly_criterion hdeg hpos hev hpara hdetU hdeg' hpos' hev' hpara' hdet'⟩

/-- Field specialization of **Repaired Theorem 1**: `(deltaSec3 γ).det ≠ 0` suffices over any
field `F`. -/
theorem sec3MatrixPoly_theorem_field {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    {γ : Fin (n - 1) → Fin N → F} (hdet : (deltaSec3 γ).det ≠ 0) :
    let U := sec3MatrixPoly γ
    let G := genMatrix (fun i ↦ genLaurent (γ i))
    (∀ i j, IsPolyDegLe N (U i j)) ∧
    (∀ i j, IsLaurentNonneg ((G * (diagShiftMatrix n N (R := F) * U)) i j)) ∧
    evalMatrixOne U = 1 ∧
    IsParaunitary U ∧
    U.det = LaurentPolynomial.T (N : ℤ) ∧
    IsOrthogonal (evalMatrixNegOne U) ∧
    IsOrthogonal (blockCirculantMatrix (N := N) U) ∧
    (∀ U' : Matrix (Fin n) (Fin n) (F[T;T⁻¹]),
      (∀ i j, IsPolyDegLe N (U' i j)) →
      (∀ i j, IsLaurentNonneg ((G * (diagShiftMatrix n N (R := F) * U')) i j)) →
      evalMatrixOne U' = 1 → IsParaunitary U' → U'.det = LaurentPolynomial.T (N : ℤ) →
      U' = U) :=
  sec3MatrixPoly_theorem (IsUnit.mk0 _ hdet)

/-- **Exact solvability criterion** over any field `F`: `\eqref{S1}` + `\eqref{X1}` admits
solutions for all `j : Fin n` if and only if `(deltaSec3 γ).det ≠ 0`. -/
theorem exists_solvesS1WithEval_iff_det_deltaSec3_ne_zero {n N : ℕ} [NeZero n] {F : Type*} [Field F]
    (γ : Fin (n - 1) → Fin N → F) :
    (∀ j : Fin n, ∃ x : Fin n → F[T;T⁻¹], SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j x) ↔
      (deltaSec3 γ).det ≠ 0 := by
  constructor
  · intro hex hdet0
    choose xCols hxCols using hex
    obtain ⟨Y, hY0, hYmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let j₀ : Fin n := 0
    let X₀ : Fin n → Fin (N + 1) → F := fun a ↦ laurentToCoeffVec (xCols j₀ a)
    have hS2 : SolvesS2 γ j₀ X₀ :=
      (solvesS1WithEval_iff_solvesS2 (fun a ↦ (hxCols j₀).1.1 a)).mp (hxCols j₀)
    have hE3 : SolvesEliminatedSec3 γ j₀ X₀ := (solvesS2_iff_solvesEliminatedSec3 γ j₀ X₀).mp hS2
    let X' : Fin n → Fin (N + 1) → F := fun a ↦
      if h : (a : ℕ) < n - 1 then
        diffDInv N *ᵥ (hankelSec3 (γ ⟨a.1, h⟩) *ᵥ (X₀ (lastIdx n) + Y)) +
          if a = j₀ then vecE0 N else 0
      else
        X₀ (lastIdx n) + Y
    have hE3' : SolvesEliminatedSec3 γ j₀ X' := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp [X', i.isLt]
      · have hX'last : X' (lastIdx n) = X₀ (lastIdx n) + Y := by simp [X']
        rw [hX'last, Matrix.mulVec_add, hE3.2, hYmul, add_zero]
    let x' : Fin n → F[T;T⁻¹] := fun a ↦ coeffVecToLaurent (X' a)
    have hx' : SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j₀ x' := by
      rw [solvesS1WithEval_iff_solvesS2 (fun a ↦ isPolyDegLe_coeffVecToLaurent (X' a))]
      have hvec : (fun a ↦ laurentToCoeffVec (x' a)) = X' := by
        funext a; exact laurentToCoeffVec_coeffVecToLaurent (X' a)
      rw [hvec, solvesS2_iff_solvesEliminatedSec3]
      exact hE3'
    let xCols' : Fin n → Fin n → F[T;T⁻¹] := fun j ↦ if j = j₀ then x' else xCols j
    have hxCols' : ∀ j, SolvesS1WithEval N (fun i ↦ genLaurent (γ i)) j (xCols' j) := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simpa [xCols'] using hx'
      · simpa [xCols', hj] using hxCols j
    have hUeq := matFromCols_eq_of_solvesS1WithEval hxCols hxCols'
    have hlast := congrFun (congrFun hUeq (lastIdx n)) j₀
    simp only [matFromCols_apply, colBuild_apply_last, xCols', ↓reduceIte] at hlast
    have hrev := congrArg
      (fun p ↦ LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.invert p) hlast
    rw [T_mul_invert_T_mul_invert, T_mul_invert_T_mul_invert] at hrev
    have hcoeff := congrArg (laurentToCoeffVec (N := N) (R := F)) hrev
    rw [laurentToCoeffVec_coeffVecToLaurent, show X' (lastIdx n) = X₀ (lastIdx n) + Y by simp [X']]
      at hcoeff
    exact hY0 (by simpa [X₀] using congrArg (· - X₀ (lastIdx n)) hcoeff)
  · exact fun hdet j ↦
      ⟨sec3SolLaurent γ j, sec3SolLaurent_solvesS1WithEval (IsUnit.mk0 _ hdet) j⟩

end ParaunitaryAndTheorem1

end Papers.arxiv_2305_08167
