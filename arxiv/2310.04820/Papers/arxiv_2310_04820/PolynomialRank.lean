module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2310_04820.StorageCodes

import PaperLib.LinearAlgebra.Matrix.HadamardFactorization
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polynomial Rank, Hadamard Rank Bounds, and a Unit-Rate Criterion

This module formalizes the polynomial-rank theory from Section 5 of `arXiv:2310.04820v1`:
Hadamard product rank submultiplicativity (via Kronecker rank multiplicativity), Frobenius rank
invariance for polynomial evaluation matrices over $\mathbb{F}_{2^m}^2$, the submultiplicative
exponent inequality for $\mathrm{rank}((d^{2^m - 1}))$, the coefficient-matrix rank of a
four-variable polynomial and its stabilization for large fields, and the resulting sufficient
criterion for unit rate of the generalized BCH storage code family $F_n$.

## Main declarations

- `rank_hadamard_le`, `rank_hadamard_finset_prod_le`: Hadamard rank inequality
  `rank (A ⊙ B) ≤ rank A * rank B` and its finite-product extension.
- `polyEvalMatrix`, `rank_polyEvalMatrix_pow_two_pow`,
  `rank_polyEvalMatrix_pow_two_sub_one_le`: evaluation matrices $(h(x_1, x_2, y_1, y_2))$ over
  $\mathbb{F}_{2^m}^2$, Frobenius rank invariance, and the upper bound on
  $\mathrm{rank}((d^{2^m - 1}))$.
- `polyMaxDeg`, `polyExponentTuple`, `polyCoeffAt`, `polyCoeffMatrix`, `polyRank`,
  `rank_polyCoeffMatrix_eq_polyRank`, `rank_polyEvalMatrix_eq_polyRank`: coefficient matrix of
  a four-variable polynomial, polynomial rank, and equality with evaluation matrix rank for
  `polyMaxDeg h < 2 ^ m`.
- `bchDiffPoly`, `bchShiftedMatrix_eq_polyEvalMatrix`, `rank_bchShiftedMatrix_eq`,
  `isUnitRateFamily_of_polyRank_lt`: identification of $W_{n,m}$ with the evaluation matrix of
  $((x_1 + y_1)^n + x_2 + y_2)^{2^m - 1}$ and the unit-rate criterion
  $\mathrm{rank}(d^{2^t - 1}) < 4^t$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`), Section 5
(L772–894):
- Corollary `\label{Hadamard_product}` (L790–803): `rank_hadamard_le`,
  `rank_hadamard_finset_prod_le`.
- Lemma (L807–814): `polyEvalMatrix`, `rank_polyEvalMatrix_pow_two_pow`.
- Proposition `\label{inequality_rank_polynomial}` (L816–835):
  `rank_polyEvalMatrix_pow_two_sub_one_le`.
- Definition (L843–846): `polyMaxDeg`, `polyExponentTuple`, `polyCoeffAt`, `polyCoeffMatrix`,
  `polyRank`.
- Lemma `\label{equaility_rank_polynomial}` (L848–872): `rank_polyCoeffMatrix_eq_polyRank`,
  `rank_polyEvalMatrix_eq_polyRank`.
- Theorem (L876–894): `bchDiffPoly`, `bchShiftedMatrix_eq_polyEvalMatrix`,
  `rank_bchShiftedMatrix_eq`, `isUnitRateFamily_of_polyRank_lt`.
-/

public section

namespace Papers.arxiv_2310_04820

open Filter Matrix
open scoped Kronecker Matrix

/-! ### 1. Kronecker and Hadamard Rank Bounds -/

/-- Hadamard product rank submultiplicativity over any field: `(A ⊙ B).rank ≤ A.rank * B.rank`,
proved by realizing `A ⊙ B` as a principal-index submatrix of `A ⊗ₖ B`. -/
theorem rank_hadamard_le {F m n : Type*} [Field F] [Fintype n] (A B : Matrix m n F) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  rw [Matrix.hadamard_eq_submatrix_kronecker]
  exact (Matrix.rank_submatrix_le (A ⊗ₖ B) (fun i ↦ (i, i)) (fun j ↦ (j, j))).trans_eq
    (Matrix.rank_kronecker A B)

/-- Entrywise finite product rank bound: the rank of the Hadamard product of a finite family of
matrices over a field is at most the product of their ranks. -/
theorem rank_hadamard_finset_prod_le {ι m n F : Type*} [Field F] [Fintype n] (s : Finset ι)
    (A : ι → Matrix m n F) :
    (Matrix.of fun x y ↦ ∏ j ∈ s, A j x y).rank ≤ ∏ j ∈ s, (A j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (Matrix.of fun (_ : m) (_ : n) ↦ (1 : F)) =
        Matrix.vecMulVec (fun _ ↦ (1 : F)) (fun _ ↦ (1 : F)) := by
      ext _ _; simp [Matrix.vecMulVec_apply]
    rw [h1]
    exact Matrix.rank_vecMulVec_le _ _
  | @insert a s ha ih =>
    have hmat : (Matrix.of fun x y ↦ ∏ j ∈ insert a s, A j x y) =
        A a ⊙ (Matrix.of fun x y ↦ ∏ j ∈ s, A j x y) := by
      ext x y
      simp [Finset.prod_insert ha]
    rw [hmat, Finset.prod_insert ha]
    exact (rank_hadamard_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-! ### 2. Evaluation Matrices and Frobenius Rank Invariance -/

/-- Evaluation matrix `(h(x₁, x₂, y₁, y₂))` over `𝔽_{2^m}^2 × 𝔽_{2^m}^2`. -/
noncomputable def polyEvalMatrix (m : ℕ) (h : MvPolynomial (Fin 4) (GaloisField 2 m)) :
    Matrix (GaloisField 2 m × GaloisField 2 m) (GaloisField 2 m × GaloisField 2 m)
      (GaloisField 2 m) :=
  Matrix.of fun x y ↦ MvPolynomial.eval ![x.1, x.2, y.1, y.2] h

/-- Definitional expansion of `polyEvalMatrix`. -/
theorem polyEvalMatrix_def (m : ℕ) (h : MvPolynomial (Fin 4) (GaloisField 2 m)) :
    polyEvalMatrix m h = Matrix.of fun x y ↦ MvPolynomial.eval ![x.1, x.2, y.1, y.2] h := by
  rfl

/-- Entrywise evaluation of `polyEvalMatrix`. -/
@[simp]
theorem polyEvalMatrix_apply (m : ℕ) (h : MvPolynomial (Fin 4) (GaloisField 2 m))
    (x y : GaloisField 2 m × GaloisField 2 m) :
    polyEvalMatrix m h x y = MvPolynomial.eval ![x.1, x.2, y.1, y.2] h := by
  rfl

/-- Raising a four-variable polynomial over `𝔽_{2^m}` to the `2^i`-th power preserves the rank of
its evaluation matrix, via entrywise application of the `i`-th Frobenius automorphism. -/
theorem rank_polyEvalMatrix_pow_two_pow (m i : ℕ)
    (h : MvPolynomial (Fin 4) (GaloisField 2 m)) :
    (polyEvalMatrix m (h ^ (2 ^ i))).rank = (polyEvalMatrix m h).rank := by
  let φ : Gal(GaloisField 2 m / ZMod 2) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
  have hφ : ⇑φ = (· ^ 2) := by
    simpa [ZMod.card] using
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
  have hφ_pow : ∀ k : ℕ, ∀ z : GaloisField 2 m, (φ ^ k) z = z ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      have h2 := congrFun hφ (z ^ (2 ^ k))
      rw [h2, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']
  have hmap : polyEvalMatrix m (h ^ (2 ^ i)) =
      (polyEvalMatrix m h).map (φ ^ i).toRingHom := by
    ext x y
    simp only [polyEvalMatrix_apply, map_pow, Matrix.map_apply]
    exact (hφ_pow i _).symm
  rw [hmap]
  exact Matrix.rank_map (polyEvalMatrix m h) (φ ^ i).toRingHom

private lemma sum_two_pow_sub_one_mul (t k : ℕ) :
    ∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t) = 2 ^ (k * t) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * t) := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ ((k + 1) * t) := Nat.one_le_two_pow
    zify [h1, h2, h3]
    rw [Nat.succ_mul, pow_add]
    ring

private lemma two_pow_sub_one_decomp (t mExp : ℕ) :
    let k := mExp / t
    let r := mExp % t
    2 ^ mExp - 1 = (∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t + r)) + (2 ^ r - 1) := by
  intro k r
  have hdiv : k * t + r = mExp := by
    rw [mul_comm]
    exact Nat.div_add_mod mExp t
  have hsum : ∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t + r) =
      (2 ^ (k * t) - 1) * 2 ^ r := by
    calc
      ∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t + r)
        = ∑ j ∈ Finset.range k, ((2 ^ t - 1) * 2 ^ (j * t)) * 2 ^ r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add, mul_assoc]
      _ = (∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t)) * 2 ^ r := (Finset.sum_mul ..).symm
      _ = (2 ^ (k * t) - 1) * 2 ^ r := by rw [sum_two_pow_sub_one_mul]
  rw [hsum]
  have h1 : 1 ≤ 2 ^ mExp := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (k * t) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  zify [h1, h2, h3]
  rw [← hdiv, pow_add]
  ring

/-- Submultiplicative upper bound on the evaluation-matrix rank of `d ^ (2 ^ mExp - 1)` in terms
of the rank of `d ^ (2 ^ t - 1)` for `0 < t < mExp`. -/
theorem rank_polyEvalMatrix_pow_two_sub_one_le (m : ℕ)
    (d : MvPolynomial (Fin 4) (GaloisField 2 m)) {t mExp : ℕ} (ht : 0 < t) (hm : t < mExp) :
    ((polyEvalMatrix m (d ^ (2 ^ mExp - 1))).rank : ℝ) ≤
      (((Finset.range t).sup (fun i ↦ (polyEvalMatrix m (d ^ (2 ^ i - 1))).rank) : ℕ) : ℝ) *
        (((polyEvalMatrix m (d ^ (2 ^ t - 1))).rank : ℝ)) ^ ((mExp : ℝ) / (t : ℝ)) := by
  let k := mExp / t
  let r := mExp % t
  let c : ℕ := (Finset.range t).sup (fun i ↦ (polyEvalMatrix m (d ^ (2 ^ i - 1))).rank)
  have hr : r < t := Nat.mod_lt mExp ht
  have hk : 1 ≤ k := Nat.div_pos hm.le ht
  have hexp : 2 ^ mExp - 1 =
      (∑ j ∈ Finset.range k, (2 ^ t - 1) * 2 ^ (j * t + r)) + (2 ^ r - 1) :=
    two_pow_sub_one_decomp t mExp
  have hmat : polyEvalMatrix m (d ^ (2 ^ mExp - 1)) =
      polyEvalMatrix m (d ^ (2 ^ r - 1)) ⊙
        (Matrix.of fun x y ↦
          ∏ j ∈ Finset.range k, polyEvalMatrix m (d ^ ((2 ^ t - 1) * 2 ^ (j * t + r))) x y) := by
    ext x y
    simp only [polyEvalMatrix_apply, Matrix.hadamard_apply, Matrix.of_apply, map_pow]
    set z := MvPolynomial.eval ![x.1, x.2, y.1, y.2] d
    rw [hexp, add_comm, pow_add]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
  have hprod_rank :
      (Matrix.of fun x y ↦
        ∏ j ∈ Finset.range k, polyEvalMatrix m (d ^ ((2 ^ t - 1) * 2 ^ (j * t + r))) x y).rank ≤
        (polyEvalMatrix m (d ^ (2 ^ t - 1))).rank ^ k := by
    refine (rank_hadamard_finset_prod_le (Finset.range k) _).trans ?_
    have hconst : ∀ j ∈ Finset.range k,
        (polyEvalMatrix m (d ^ ((2 ^ t - 1) * 2 ^ (j * t + r)))).rank =
          (polyEvalMatrix m (d ^ (2 ^ t - 1))).rank := by
      intro j _
      rw [pow_mul]
      exact rank_polyEvalMatrix_pow_two_pow m (j * t + r) (d ^ (2 ^ t - 1))
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
  have hr_le : (polyEvalMatrix m (d ^ (2 ^ r - 1))).rank ≤ c :=
    Finset.le_sup (f := fun i ↦ (polyEvalMatrix m (d ^ (2 ^ i - 1))).rank)
      (Finset.mem_range.mpr hr)
  have hnat : (polyEvalMatrix m (d ^ (2 ^ mExp - 1))).rank ≤
      c * (polyEvalMatrix m (d ^ (2 ^ t - 1))).rank ^ k := by
    rw [hmat]
    exact (rank_hadamard_le _ _).trans (Nat.mul_le_mul hr_le hprod_rank)
  have hreal : ((polyEvalMatrix m (d ^ (2 ^ mExp - 1))).rank : ℝ) ≤
      (c : ℝ) * (((polyEvalMatrix m (d ^ (2 ^ t - 1))).rank : ℝ)) ^ k := by
    exact_mod_cast hnat
  set R := (polyEvalMatrix m (d ^ (2 ^ t - 1))).rank
  rcases Nat.eq_zero_or_pos R with hR0 | hRpos
  · have hpow0 : (R : ℝ) ^ k = 0 := by
      rw [hR0, Nat.cast_zero, zero_pow (by omega)]
    have hmExp_pos : 0 < mExp := ht.trans hm
    have hdiv_ne : (mExp : ℝ) / (t : ℝ) ≠ 0 := by positivity
    have hrpow0 : (R : ℝ) ^ ((mExp : ℝ) / (t : ℝ)) = 0 := by
      rw [hR0, Nat.cast_zero, Real.zero_rpow hdiv_ne]
    rw [hpow0, mul_zero] at hreal
    rw [hrpow0, mul_zero]
    exact hreal
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRpos
    have hkt_le : (k : ℝ) ≤ (mExp : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self mExp t
    have hrpow_le : ((R : ℝ) ^ k) ≤ (R : ℝ) ^ ((mExp : ℝ) / (t : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR1 hkt_le
    exact hreal.trans (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg c))

/-! ### 3. Coefficient Matrix, Polynomial Rank, and Stabilization -/

/-- Maximum individual variable degree `max {deg_{x₁} h, deg_{x₂} h, deg_{y₁} h, deg_{y₂} h}` of a
four-variable polynomial `h`. -/
noncomputable def polyMaxDeg {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R) : ℕ :=
  max (max (h.degreeOf 0) (h.degreeOf 1)) (max (h.degreeOf 2) (h.degreeOf 3))

/-- Definitional expansion of `polyMaxDeg`. -/
theorem polyMaxDeg_def {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R) :
    polyMaxDeg h =
      max (max (h.degreeOf 0) (h.degreeOf 1)) (max (h.degreeOf 2) (h.degreeOf 3)) := by
  rfl

private lemma degreeOf_le_polyMaxDeg {R : Type*} [CommSemiring R]
    (h : MvPolynomial (Fin 4) R) (v : Fin 4) : h.degreeOf v ≤ polyMaxDeg h := by
  rw [polyMaxDeg_def]
  fin_cases v <;> simp

/-- Exponent tuple `(i₁, i₂, j₁, j₂) : Fin 4 →₀ ℕ` representing
`x₁^{i₁} x₂^{i₂} y₁^{j₁} y₂^{j₂}`. -/
noncomputable def polyExponentTuple (i₁ i₂ j₁ j₂ : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i₁, i₂, j₁, j₂]

/-- Definitional expansion of `polyExponentTuple`. -/
theorem polyExponentTuple_def (i₁ i₂ j₁ j₂ : ℕ) :
    polyExponentTuple i₁ i₂ j₁ j₂ = Finsupp.equivFunOnFinite.symm ![i₁, i₂, j₁, j₂] := by
  rfl

/-- Coordinatewise evaluation of `polyExponentTuple`. -/
@[simp]
theorem polyExponentTuple_apply (i₁ i₂ j₁ j₂ : ℕ) (v : Fin 4) :
    polyExponentTuple i₁ i₂ j₁ j₂ v = ![i₁, i₂, j₁, j₂] v := by
  rfl

/-- Coefficient of `x₁^{i₁} x₂^{i₂} y₁^{j₁} y₂^{j₂}` in a four-variable polynomial `h`. -/
noncomputable def polyCoeffAt {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R)
    (i₁ i₂ j₁ j₂ : ℕ) : R :=
  h.coeff (polyExponentTuple i₁ i₂ j₁ j₂)

/-- Definitional expansion of `polyCoeffAt`. -/
theorem polyCoeffAt_def {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R)
    (i₁ i₂ j₁ j₂ : ℕ) :
    polyCoeffAt h i₁ i₂ j₁ j₂ = h.coeff (polyExponentTuple i₁ i₂ j₁ j₂) := by
  rfl

/-- Truncated `(Fin N × Fin N) × (Fin N × Fin N)` coefficient matrix `M_h` of a four-variable
polynomial `h`, indexed by row pairs `(i₁, i₂)` and column pairs `(j₁, j₂)`. -/
noncomputable def polyCoeffMatrix {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R)
    (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) R :=
  Matrix.of fun i j ↦ h.coeff (polyExponentTuple i.1.1 i.2.1 j.1.1 j.2.1)

/-- Definitional expansion of `polyCoeffMatrix`. -/
theorem polyCoeffMatrix_def {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R) (N : ℕ) :
    polyCoeffMatrix h N =
      Matrix.of fun i j ↦ h.coeff (polyExponentTuple i.1.1 i.2.1 j.1.1 j.2.1) := by
  rfl

/-- Entrywise evaluation of `polyCoeffMatrix`. -/
@[simp]
theorem polyCoeffMatrix_apply {R : Type*} [CommSemiring R] (h : MvPolynomial (Fin 4) R) (N : ℕ)
    (i j : Fin N × Fin N) :
    polyCoeffMatrix h N i j = h.coeff (polyExponentTuple i.1.1 i.2.1 j.1.1 j.2.1) := by
  rfl

/-- Polynomial rank `rank (h)` of a four-variable polynomial `h` over a field `R`, defined as the
rank of its coefficient matrix truncated at `polyMaxDeg h + 1`. -/
noncomputable def polyRank {R : Type*} [Field R] (h : MvPolynomial (Fin 4) R) : ℕ :=
  (polyCoeffMatrix h (polyMaxDeg h + 1)).rank

/-- Definitional expansion of `polyRank`. -/
theorem polyRank_def {R : Type*} [Field R] (h : MvPolynomial (Fin 4) R) :
    polyRank h = (polyCoeffMatrix h (polyMaxDeg h + 1)).rank := by
  rfl

private lemma coeff_eq_zero_of_gt_polyMaxDeg {R : Type*} [CommSemiring R]
    (h : MvPolynomial (Fin 4) R) (i₁ i₂ j₁ j₂ : ℕ)
    (hlt : polyMaxDeg h < i₁ ∨ polyMaxDeg h < i₂ ∨ polyMaxDeg h < j₁ ∨ polyMaxDeg h < j₂) :
    h.coeff (polyExponentTuple i₁ i₂ j₁ j₂) = 0 := by
  rw [← MvPolynomial.notMem_support_iff]
  rcases hlt with h0 | h1 | h2 | h3
  · exact MvPolynomial.notMem_support_of_degreeOf_lt 0
      ((degreeOf_le_polyMaxDeg h 0).trans_lt h0)
  · exact MvPolynomial.notMem_support_of_degreeOf_lt 1
      ((degreeOf_le_polyMaxDeg h 1).trans_lt h1)
  · exact MvPolynomial.notMem_support_of_degreeOf_lt 2
      ((degreeOf_le_polyMaxDeg h 2).trans_lt h2)
  · exact MvPolynomial.notMem_support_of_degreeOf_lt 3
      ((degreeOf_le_polyMaxDeg h 3).trans_lt h3)

/-- Any truncation size `N > polyMaxDeg h` gives a coefficient matrix whose rank equals
`polyRank h`. -/
theorem rank_polyCoeffMatrix_eq_polyRank {R : Type*} [Field R] (h : MvPolynomial (Fin 4) R)
    {N : ℕ} (hN : polyMaxDeg h < N) :
    (polyCoeffMatrix h N).rank = polyRank h := by
  let D := polyMaxDeg h + 1
  have hDN : D ≤ N := hN
  have hge : polyRank h ≤ (polyCoeffMatrix h N).rank := by
    let f : Fin D × Fin D → Fin N × Fin N := fun p ↦ (Fin.castLE hDN p.1, Fin.castLE hDN p.2)
    have hsub : (polyCoeffMatrix h N).submatrix f f = polyCoeffMatrix h D := by
      ext i j
      simp [f]
    rw [polyRank_def, ← hsub]
    exact Matrix.rank_submatrix_le _ f f
  let P : Matrix (Fin N × Fin N) (Fin D × Fin D) R :=
    Matrix.of fun i p ↦ if i.1.1 = p.1.1 ∧ i.2.1 = p.2.1 then 1 else 0
  let Q : Matrix (Fin D × Fin D) (Fin N × Fin N) R :=
    Matrix.of fun q j ↦ if q.1.1 = j.1.1 ∧ q.2.1 = j.2.1 then 1 else 0
  have hfac : polyCoeffMatrix h N = P * polyCoeffMatrix h D * Q := by
    ext i j
    simp only [polyCoeffMatrix_apply, Matrix.mul_apply, Matrix.of_apply, P, Q]
    by_cases hi : i.1.1 < D ∧ i.2.1 < D
    · let p₀ : Fin D × Fin D := (⟨i.1.1, hi.1⟩, ⟨i.2.1, hi.2⟩)
      have hP : ∀ p : Fin D × Fin D,
          (if i.1.1 = p.1.1 ∧ i.2.1 = p.2.1 then (1 : R) else 0) =
            if p = p₀ then 1 else 0 := by
        intro p
        by_cases hp : p = p₀
        · subst hp; simp [p₀]
        · have hne : ¬ (i.1.1 = p.1.1 ∧ i.2.1 = p.2.1) := by
            rintro ⟨h1, h2⟩
            apply hp
            ext <;> [exact h1.symm; exact h2.symm]
          simp [hp, hne]
      by_cases hj : j.1.1 < D ∧ j.2.1 < D
      · let q₀ : Fin D × Fin D := (⟨j.1.1, hj.1⟩, ⟨j.2.1, hj.2⟩)
        have hQ : ∀ q : Fin D × Fin D,
            (if q.1.1 = j.1.1 ∧ q.2.1 = j.2.1 then (1 : R) else 0) =
              if q = q₀ then 1 else 0 := by
          intro q
          by_cases hq : q = q₀
          · subst hq; simp [q₀]
          · have hne : ¬ (q.1.1 = j.1.1 ∧ q.2.1 = j.2.1) := by
              rintro ⟨h1, h2⟩
              apply hq
              ext <;> [exact h1; exact h2]
            simp [hq, hne]
        symm
        rw [Finset.sum_eq_single q₀]
        · simp only [hQ q₀, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single p₀]
          · simp [p₀, q₀]
          · intro p _ hp
            simp [hP p, hp]
          · simp
        · intro q _ hq
          simp [hQ q, hq]
        · simp
      · have hgt : polyMaxDeg h < j.1.1 ∨ polyMaxDeg h < j.2.1 := by
          simp only [D, not_and, not_lt] at hj
          by_cases h1 : polyMaxDeg h + 1 ≤ j.1.1
          · exact Or.inl (by omega)
          · exact Or.inr (by have := hj (by omega); omega)
        rw [coeff_eq_zero_of_gt_polyMaxDeg h i.1.1 i.2.1 j.1.1 j.2.1
          (Or.inr (Or.inr hgt))]
        symm
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hq0 : ¬ (q.1.1 = j.1.1 ∧ q.2.1 = j.2.1) := by
          rintro ⟨h1, h2⟩
          rcases hgt with hlt | hlt <;> [have := q.1.2; have := q.2.2] <;> omega
        simp [hq0]
    · have hgt : polyMaxDeg h < i.1.1 ∨ polyMaxDeg h < i.2.1 := by
        simp only [D, not_and, not_lt] at hi
        by_cases h1 : polyMaxDeg h + 1 ≤ i.1.1
        · exact Or.inl (by omega)
        · exact Or.inr (by have := hi (by omega); omega)
      rw [coeff_eq_zero_of_gt_polyMaxDeg h i.1.1 i.2.1 j.1.1 j.2.1 (by omega)]
      symm
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hsum0 : (∑ p : Fin D × Fin D,
          (if i.1.1 = p.1.1 ∧ i.2.1 = p.2.1 then (1 : R) else 0) *
            h.coeff (polyExponentTuple p.1.1 p.2.1 q.1.1 q.2.1)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hp0 : ¬ (i.1.1 = p.1.1 ∧ i.2.1 = p.2.1) := by
          rintro ⟨h1, h2⟩
          rcases hgt with hlt | hlt <;> [have := p.1.2; have := p.2.2] <;> omega
        simp [hp0]
      rw [hsum0, zero_mul]
  have hle : (polyCoeffMatrix h N).rank ≤ polyRank h := by
    rw [hfac, polyRank_def]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

private lemma eval_eq_sum_polyCoeffMatrix {R : Type*} [CommRing R]
    (p : MvPolynomial (Fin 4) R) {N : ℕ} (hN : polyMaxDeg p < N) (v : Fin 4 → R) :
    MvPolynomial.eval v p =
      ∑ i : Fin N × Fin N, ∑ j : Fin N × Fin N,
        p.coeff (polyExponentTuple i.1.1 i.2.1 j.1.1 j.2.1) *
          (v 0 ^ i.1.1 * v 1 ^ i.2.1 * v 2 ^ j.1.1 * v 3 ^ j.2.1) := by
  let φ : (Fin N × Fin N) × (Fin N × Fin N) → (Fin 4 →₀ ℕ) :=
    fun pq ↦ polyExponentTuple pq.1.1.1 pq.1.2.1 pq.2.1.1 pq.2.2.1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h0 : (φ a) 0 = (φ b) 0 := congrFun (congrArg DFunLike.coe hab) 0
    have h1 : (φ a) 1 = (φ b) 1 := congrFun (congrArg DFunLike.coe hab) 1
    have h2 : (φ a) 2 = (φ b) 2 := congrFun (congrArg DFunLike.coe hab) 2
    have h3 : (φ a) 3 = (φ b) 3 := congrFun (congrArg DFunLike.coe hab) 3
    simp only [φ, polyExponentTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
    ext <;> assumption
  have hsub : p.support ⊆ Finset.image φ Finset.univ := by
    intro d hd
    have hd0 : d 0 < N := (MvPolynomial.monomial_le_degreeOf 0 hd).trans_lt
      ((degreeOf_le_polyMaxDeg p 0).trans_lt hN)
    have hd1 : d 1 < N := (MvPolynomial.monomial_le_degreeOf 1 hd).trans_lt
      ((degreeOf_le_polyMaxDeg p 1).trans_lt hN)
    have hd2 : d 2 < N := (MvPolynomial.monomial_le_degreeOf 2 hd).trans_lt
      ((degreeOf_le_polyMaxDeg p 2).trans_lt hN)
    have hd3 : d 3 < N := (MvPolynomial.monomial_le_degreeOf 3 hd).trans_lt
      ((degreeOf_le_polyMaxDeg p 3).trans_lt hN)
    refine Finset.mem_image.mpr ⟨((⟨d 0, hd0⟩, ⟨d 1, hd1⟩), (⟨d 2, hd2⟩, ⟨d 3, hd3⟩)),
      Finset.mem_univ _, ?_⟩
    ext k
    fin_cases k <;> simp [φ]
  rw [MvPolynomial.eval_eq']
  have hsum_sub :
      ∑ d ∈ p.support, p.coeff d * ∏ k : Fin 4, v k ^ d k =
        ∑ d ∈ Finset.image φ Finset.univ, p.coeff d * ∏ k : Fin 4, v k ^ d k := by
    refine Finset.sum_subset hsub ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [hsum_sub, Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_four]
  simp [φ, mul_assoc]

private lemma polyMaxDeg_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (h : MvPolynomial (Fin 4) R) : polyMaxDeg (h.map φ) ≤ polyMaxDeg h := by
  have hdeg : ∀ v : Fin 4, (h.map φ).degreeOf v ≤ h.degreeOf v := by
    intro v
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
    have hm' : m ∈ h.support := MvPolynomial.mem_support_iff.mpr fun hc ↦ hm (by simp [hc])
    exact MvPolynomial.le_degreeOf_of_mem_support v hm'
  rw [polyMaxDeg_def, polyMaxDeg_def]
  exact max_le (max_le ((hdeg 0).trans (le_max_left _ _ |>.trans (le_max_left _ _)))
      ((hdeg 1).trans (le_max_right _ _ |>.trans (le_max_left _ _))))
    (max_le ((hdeg 2).trans (le_max_left _ _ |>.trans (le_max_right _ _)))
      ((hdeg 3).trans (le_max_right _ _ |>.trans (le_max_right _ _))))

/-- When `2 ^ m > polyMaxDeg h` (and `1 ≤ m`), the evaluation matrix of `h` over `𝔽_{2^m}^2` has
the same rank as the polynomial `h` (`polyRank h`). -/
theorem rank_polyEvalMatrix_eq_polyRank (m : ℕ) (hm : 1 ≤ m)
    (h : MvPolynomial (Fin 4) (ZMod 2)) (hdeg : polyMaxDeg h < 2 ^ m) :
    (polyEvalMatrix m (h.map (algebraMap (ZMod 2) (GaloisField 2 m)))).rank = polyRank h := by
  let K := GaloisField 2 m
  let φ : ZMod 2 →+* K := algebraMap (ZMod 2) K
  have hcard : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
  let e : Fin (2 ^ m) ≃ K := (Fintype.equivFinOfCardEq hcard).symm
  let V : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) K := Matrix.vandermonde (fun i ↦ e i)
  let L : Matrix (Fin (2 ^ m) × Fin (2 ^ m)) (Fin (2 ^ m) × Fin (2 ^ m)) K := V ⊗ₖ V
  let R : Matrix (Fin (2 ^ m) × Fin (2 ^ m)) (Fin (2 ^ m) × Fin (2 ^ m)) K := (V ⊗ₖ V)ᵀ
  let M : Matrix (Fin (2 ^ m) × Fin (2 ^ m)) (Fin (2 ^ m) × Fin (2 ^ m)) K :=
    (polyCoeffMatrix h (2 ^ m)).map φ
  have hV_det : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr e.injective
  have hL_unit : IsUnit L.det := by
    refine Ne.isUnit ?_
    rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hV_det) (pow_ne_zero _ hV_det)
  have hR_unit : IsUnit R.det := by
    rw [Matrix.det_transpose]
    exact hL_unit
  have hdeg_map : polyMaxDeg (h.map φ) < 2 ^ m := (polyMaxDeg_map_le φ h).trans_lt hdeg
  have hfac : L * M * R =
      (polyEvalMatrix m (h.map φ)).submatrix (Equiv.prodCongr e e) (Equiv.prodCongr e e) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
      polyEvalMatrix_apply]
    rw [eval_eq_sum_polyCoeffMatrix (h.map φ) hdeg_map ![e x₁, e x₂, e y₁, e y₂]]
    have hv0 : (![e x₁, e x₂, e y₁, e y₂] : Fin 4 → K) 0 = e x₁ := rfl
    have hv1 : (![e x₁, e x₂, e y₁, e y₂] : Fin 4 → K) 1 = e x₂ := rfl
    have hv2 : (![e x₁, e x₂, e y₁, e y₂] : Fin 4 → K) 2 = e y₁ := rfl
    have hv3 : (![e x₁, e x₂, e y₁, e y₂] : Fin 4 → K) 3 = e y₂ := rfl
    rw [hv0, hv1, hv2, hv3]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, polyCoeffMatrix_apply,
      L, M, R, MvPolynomial.coeff_map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.kroneckerMap_apply, V, Matrix.vandermonde_apply]
    ring
  have hrank :
      (polyEvalMatrix m (h.map φ)).rank = M.rank := by
    rw [← Matrix.rank_submatrix _ (Equiv.prodCongr e e) (Equiv.prodCongr e e), ← hfac,
      Matrix.rank_mul_eq_left_of_isUnit_det R (L * M) hR_unit,
      Matrix.rank_mul_eq_right_of_isUnit_det L M hL_unit]
  rw [hrank]
  change ((polyCoeffMatrix h (2 ^ m)).map φ).rank = polyRank h
  rw [Matrix.rank_map, rank_polyCoeffMatrix_eq_polyRank h hdeg]

/-! ### 4. Unit-Rate Criterion for the Generalized BCH Family -/

/-- The characteristic-2 difference polynomial `d = (x₁ + y₁)^n + x₂ + y₂` over `ZMod 2`. -/
noncomputable def bchDiffPoly (n : ℕ) : MvPolynomial (Fin 4) (ZMod 2) :=
  (MvPolynomial.X 0 + MvPolynomial.X 2) ^ n + MvPolynomial.X 1 + MvPolynomial.X 3

/-- Definitional expansion of `bchDiffPoly`. -/
theorem bchDiffPoly_def (n : ℕ) :
    bchDiffPoly n =
      (MvPolynomial.X 0 + MvPolynomial.X 2) ^ n + MvPolynomial.X 1 + MvPolynomial.X 3 := by
  rfl

/-- Over `𝔽_{2^m}`, the shifted parity-check matrix `W_{n,m}` equals the evaluation matrix of
`((x₁ + y₁)^n + x₂ + y₂)^{2^m - 1}` (for `n ≥ 1`, `m ≥ 1`). -/
theorem bchShiftedMatrix_eq_polyEvalMatrix {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (bchShiftedMatrix n m).map (algebraMap (ZMod 2) (GaloisField 2 m)) =
      polyEvalMatrix m
        ((bchDiffPoly n ^ (2 ^ m - 1)).map (algebraMap (ZMod 2) (GaloisField 2 m))) := by
  classical
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
  ext x y
  simp only [Matrix.map_apply, bchShiftedMatrix_apply hn, polyEvalMatrix_apply, map_pow]
  have heval : MvPolynomial.eval ![x.1, x.2, y.1, y.2]
      ((bchDiffPoly n).map (algebraMap (ZMod 2) (GaloisField 2 m))) =
      (x.1 + y.1) ^ n + x.2 + y.2 := by
    simp [bchDiffPoly_def]
  rw [heval]
  have hz_iff : x - y ∈ bchGenSet n m ↔ (x.1 + y.1) ^ n + x.2 + y.2 = 0 := by
    rw [mem_bchGenSet_iff, Prod.snd_sub, Prod.fst_sub, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
      add_assoc, CharTwo.add_eq_zero, eq_comm]
  set z := (x.1 + y.1) ^ n + x.2 + y.2
  by_cases hz : z = 0
  · have hmem : x - y ∈ bchGenSet n m := hz_iff.mpr hz
    have hpow_ne : 2 ^ m - 1 ≠ 0 := by
      have : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
      omega
    simp [hmem, hz, zero_pow hpow_ne]
  · have hnot : x - y ∉ bchGenSet n m := fun hmem ↦ hz (hz_iff.mp hmem)
    have hpow1 : z ^ (2 ^ m - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    simp [hnot, hpow1]

/-- For `n ≥ 1` and `m ≥ 1`, the `ZMod 2`-rank of `W_{n,m}` equals the `𝔽_{2^m}`-rank of the
evaluation matrix of `bchDiffPoly n ^ (2 ^ m - 1)`. -/
theorem rank_bchShiftedMatrix_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (bchShiftedMatrix n m).rank =
      (polyEvalMatrix m
        ((bchDiffPoly n ^ (2 ^ m - 1)).map (algebraMap (ZMod 2) (GaloisField 2 m)))).rank := by
  rw [← bchShiftedMatrix_eq_polyEvalMatrix hn hm, Matrix.rank_map]

/-- Unit-rate criterion: if there exists `t ≥ 1` such that `polyRank (bchDiffPoly n ^ (2 ^ t - 1))
< 4 ^ t` (with `n ≥ 1`), then the generalized BCH storage code family `F_n` is of unit rate. -/
theorem isUnitRateFamily_of_polyRank_lt {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hrank : polyRank (bchDiffPoly n ^ (2 ^ t - 1)) < 4 ^ t) :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode n m)) := by
  refine tendsto_codeRate_bchStorageCode_one_of_matrixRate ?_
  set d := bchDiffPoly n
  let C : ℕ := (Finset.range t).sup (fun i ↦ polyRank (d ^ (2 ^ i - 1)))
  let M : ℕ := max t ((Finset.range (t + 1)).sup (fun i ↦ polyMaxDeg (d ^ (2 ^ i - 1))))
  let q : ℝ := ((4 : ℝ) ^ t - 1) / (4 : ℝ) ^ t
  have h4t_gt1 : (1 : ℝ) < (4 : ℝ) ^ t := by
    have : 1 < 4 ^ t := Nat.one_lt_pow (by omega) (by decide)
    exact_mod_cast this
  have hq_pos : 0 < q := by
    dsimp [q]
    exact div_pos (sub_pos.mpr h4t_gt1) (by positivity)
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity)]
    linarith
  have hW_le : ∀ᶠ m in atTop, matrixRate (bchShiftedMatrix n m) ≤ (C : ℝ) * q ^ (m / t) := by
    filter_upwards [eventually_gt_atTop M] with m hm
    have hm_t : t < m := (le_max_left _ _).trans_lt hm
    have hm1 : 1 ≤ m := by omega
    have hm_pow : m < 2 ^ m := Nat.lt_two_pow_self
    have hdeg_all : ∀ i ≤ t, polyMaxDeg (d ^ (2 ^ i - 1)) < 2 ^ m := by
      intro i hi
      have hi_mem : i ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
      have hsup : polyMaxDeg (d ^ (2 ^ i - 1)) ≤ M :=
        (Finset.le_sup (f := fun i ↦ polyMaxDeg (d ^ (2 ^ i - 1))) hi_mem).trans
          (le_max_right t _)
      exact (hsup.trans_lt hm).trans hm_pow
    let φ : ZMod 2 →+* GaloisField 2 m := algebraMap (ZMod 2) (GaloisField 2 m)
    let dm : MvPolynomial (Fin 4) (GaloisField 2 m) := d.map φ
    have hrank_eq : ∀ i ≤ t,
        (polyEvalMatrix m (dm ^ (2 ^ i - 1))).rank = polyRank (d ^ (2 ^ i - 1)) := by
      intro i hi
      have hpow : dm ^ (2 ^ i - 1) = (d ^ (2 ^ i - 1)).map φ := by
        simp [dm, map_pow]
      rw [hpow]
      exact rank_polyEvalMatrix_eq_polyRank m hm1 (d ^ (2 ^ i - 1)) (hdeg_all i hi)
    have hcm : (Finset.range t).sup (fun i ↦ (polyEvalMatrix m (dm ^ (2 ^ i - 1))).rank) = C := by
      refine Finset.sup_congr rfl fun i hi ↦ ?_
      exact hrank_eq i (by have := Finset.mem_range.mp hi; omega)
    have htm : (polyEvalMatrix m (dm ^ (2 ^ t - 1))).rank = polyRank (d ^ (2 ^ t - 1)) :=
      hrank_eq t le_rfl
    have hbound := rank_polyEvalMatrix_pow_two_sub_one_le m dm ht hm_t
    rw [hcm, htm] at hbound
    have hr_shifted :
        (bchShiftedMatrix n m).rank = (polyEvalMatrix m (dm ^ (2 ^ m - 1))).rank := by
      rw [rank_bchShiftedMatrix_eq hn hm1]
      simp [dm, d, φ, map_pow]
    have hle_sub : (polyRank (d ^ (2 ^ t - 1)) : ℝ) ≤ (4 : ℝ) ^ t - 1 := by
      have h1_4t : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide)
      have hnat : (polyRank (d ^ (2 ^ t - 1)) : ℝ) ≤ ((4 ^ t - 1 : ℕ) : ℝ) := by
        exact_mod_cast show polyRank (d ^ (2 ^ t - 1)) ≤ 4 ^ t - 1 by omega
      rwa [Nat.cast_sub h1_4t, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hnat
    have hrpow_num : ((polyRank (d ^ (2 ^ t - 1)) : ℝ)) ^ ((m : ℝ) / (t : ℝ)) ≤
        ((4 : ℝ) ^ t - 1) ^ ((m : ℝ) / (t : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle_sub (by positivity)
    have hcard : (Fintype.card (GaloisField 2 m × GaloisField 2 m) : ℝ) = (4 : ℝ) ^ m := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
      push_cast
      rw [← mul_pow]
      norm_num
    have h4m_rpow : ((4 : ℝ) ^ t) ^ ((m : ℝ) / (t : ℝ)) = (4 : ℝ) ^ m := by
      calc
        ((4 : ℝ) ^ t) ^ ((m : ℝ) / (t : ℝ))
          = ((4 : ℝ) ^ (t : ℝ)) ^ ((m : ℝ) / (t : ℝ)) := by rw [Real.rpow_natCast]
        _ = (4 : ℝ) ^ ((t : ℝ) * ((m : ℝ) / (t : ℝ))) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (4 : ℝ) ^ (m : ℝ) := by
              congr 1
              exact mul_div_cancel₀ _ (by positivity)
        _ = (4 : ℝ) ^ m := Real.rpow_natCast 4 m
    have hdiv_rpow : q ^ ((m : ℝ) / (t : ℝ)) =
        ((4 : ℝ) ^ t - 1) ^ ((m : ℝ) / (t : ℝ)) / (4 : ℝ) ^ m := by
      dsimp [q]
      rw [Real.div_rpow (sub_nonneg.mpr h4t_gt1.le) (by positivity), h4m_rpow]
    have hqrpow_le : q ^ ((m : ℝ) / (t : ℝ)) ≤ q ^ (m / t) := by
      rw [← Real.rpow_natCast q (m / t)]
      refine Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le ?_
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m t
    rw [matrixRate_def, hcard, hr_shifted]
    calc
      ((polyEvalMatrix m (dm ^ (2 ^ m - 1))).rank : ℝ) / (4 : ℝ) ^ m
        ≤ ((C : ℝ) * ((polyRank (d ^ (2 ^ t - 1)) : ℝ)) ^ ((m : ℝ) / (t : ℝ))) /
            (4 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hbound (by positivity)
      _ ≤ ((C : ℝ) * ((4 : ℝ) ^ t - 1) ^ ((m : ℝ) / (t : ℝ))) / (4 : ℝ) ^ m :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_num (Nat.cast_nonneg C))
              (by positivity)
      _ = (C : ℝ) * q ^ ((m : ℝ) / (t : ℝ)) := by rw [mul_div_assoc, hdiv_rpow]
      _ ≤ (C : ℝ) * q ^ (m / t) := mul_le_mul_of_nonneg_left hqrpow_le (Nat.cast_nonneg C)
  have hdiv_tendsto : Tendsto (fun m : ℕ ↦ m / t) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * t, fun m hm ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le ht).mpr hm
  have hq_tendsto : Tendsto (fun m : ℕ ↦ (C : ℝ) * q ^ (m / t)) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).comp hdiv_tendsto
    simpa using tendsto_const_nhds.mul hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_tendsto
    (Eventually.of_forall fun m ↦ ?_) hW_le
  rw [matrixRate_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Papers.arxiv_2310_04820
