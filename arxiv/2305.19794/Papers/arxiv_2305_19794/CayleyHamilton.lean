module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_19794.AlgebraicLaws
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.Defs
public import Papers.arxiv_2305_19794.DkDynamics
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Generalized Cayley–Hamilton Theorem, Π-Determinant, Π-Inverse, and Π-Eigenvalues

Formalizes Section 5.3 of Daizhan Cheng, *From DK-STP to Non-square General Linear Algebras and
General Linear Groups*, `arXiv:2305.19794v1` (`DKSTP-2.tex`,
lines 1511–1867), under standard Lean axioms.

## Main declarations

* `dkPolyEval`, `rightDkPolyEval`, `weightedDkPolyEval`, `weightedRightDkPolyEval`, `piMinMat`,
  `piCharpoly`, `generalized_cayley_hamilton`: shifted-power DK-STP polynomial evaluation,
  annihilating-polynomial reductions, and the Generalized Cayley–Hamilton Theorem across all four
  DK-STP variants (`Theorem t7.3.1`, `Remarks r7.3.2`, `r7.3.201`).
* `piDet`, `IsPiInvertible`, `piDet_square`, `piDet_dkStp`, `rank_eq_min_of_piDet_ne_zero`,
  `exists_piDet_dkStp_ne_mul_cross_dim`, `exists_full_rank_piDet_eq_zero`: `\Pi`-determinant,
  multiplicativity for equal dimensions, cross-dimension counterexample, full-rank implication,
  and non-converse counterexample (`Def d7.3.3`, `Prop p7.3.301`).
* `piInvLeft`, `piInvRight`, `piInv`, `piInvLeft_dkStp_one`, `dkStp_piInvLeft_one`,
  `one_dkStp_piInvRight`, `one_dkStp_piInvRight_left`, `existsUnique_piInv_square`,
  `not_unique_piInvLeft_of_lt`, `not_unique_piInvRight_of_gt`: explicit `\Pi`-inverse formulas
  via characteristic polynomials and bridge Gram inverses, square-case uniqueness, and universal
  non-uniqueness erratum disproofs for `m ≠ n` (`Theorem t7.3.4`, `Remark r7.3.5`).
* `DimFreeVecC`, `IsPiEigenvalue`, `IsPiEigenvector`, `isPiEigenvalue_iff`,
  `isPiEigenvector_iff`: `\Pi`-eigenvalues and `\mathbb{C}^\infty` `\Pi`-eigenvectors for all
  four DK-STP variants (`Def d7.3.7`, `Prop p7.3.8`, `Remark r7.3.801`).

## Formalization Notes

* Eq. `(7.3.402)` (`Prop p7.3.301`(ii)): `\Det(A \ttimes B) = \Det(A)\Det(B)` holds when `A`
  and `B` share the same dimensions `(m, n)`, but fails across mismatched dimensions (e.g.
  `A = !![(1 : ℝ), 0]` and `B = !![(0 : ℝ); 1]`, where `\Det(A) = \Det(B) = 1` yet
  `\Det(A \ttimes B) = 0`, `exists_piDet_dkStp_ne_mul_cross_dim`).
* `Theorem t7.3.4`: uniqueness of `B` solving `(7.3.5)` holds when `m = n`, whereas for every
  `\Pi`-invertible `A` with `m ≠ n` there exist distinct solutions `B₁ ≠ B₂` to both `(7.3.5)`
  and `(7.3.10)` (`not_unique_piInvLeft_of_lt`, `not_unique_piInvRight_of_gt`).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix

/-! ### 0. Bridge, conditional, and reindexing helpers -/

private lemma ite_pos' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_neg' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma dite_pos' {α : Type*} {P : Prop} [Decidable P] {a : P → α} {b : ¬P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by split_ifs; rfl

private lemma dite_neg' {α : Type*} {P : Prop} [Decidable P] {a : P → α} {b : ¬P → α}
    (h : ¬P) : (if hp : P then a hp else b hp) = b h := by split_ifs; rfl

private lemma bridgeLeft_self_eq_one {R : Type*} [Semiring R] (n : ℕ) : bridgeLeft n n R = 1 := by
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩; exact bridgeLeft_self n R

private lemma sqRestrict_eq_weighted {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : sqRestrict A = weightedSqRestrict (onesWeightFamily R) A := by
  rw [sqRestrict_def, weightedSqRestrict_def, bridgeLeft_def]

private lemma rightSqRestrict_eq_weighted {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    rightSqRestrict A = weightedRightSqRestrict (onesWeightFamily R) A := by
  rw [rightSqRestrict_def, weightedRightSqRestrict_def, bridgeRight_def]

private lemma sqRestrict_square {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    sqRestrict A = A := by
  rw [sqRestrict_def, bridgeLeft_self_eq_one, Matrix.mul_one]

private lemma reindex_finCongr_one {R : Type*} [Semiring R] {a b : ℕ} (h : a = b) :
    reindex (finCongr h) (finCongr h) (1 : Matrix (Fin a) (Fin a) R) = 1 := by
  subst h; simp

private lemma reindex_finCongr_smul {R S : Type*} [SMul S R] {a b : ℕ} (h : a = b) (c : S)
    (M : Matrix (Fin a) (Fin a) R) :
    reindex (finCongr h) (finCongr h) (c • M) = c • reindex (finCongr h) (finCongr h) M := by
  subst h; rfl

private lemma reindex_finCongr_sub {R : Type*} [Sub R] {a b : ℕ} (h : a = b)
    (M N : Matrix (Fin a) (Fin a) R) :
    reindex (finCongr h) (finCongr h) (M - N) =
      reindex (finCongr h) (finCongr h) M - reindex (finCongr h) (finCongr h) N := by
  subst h; rfl

private lemma reindex_finCongr_mulVec {R : Type*} [Semiring R] {a b : ℕ} (h : a = b)
    (M : Matrix (Fin a) (Fin a) R) (v : Fin a → R) :
    reindex (finCongr h) (finCongr h) M *ᵥ (v ∘ Fin.cast h.symm) =
      (M *ᵥ v) ∘ Fin.cast h.symm := by
  subst h; rfl

private lemma transpose_weightedRightDkPow {R : Type*} [CommSemiring R] (w : WeightFamily R)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    (weightedRightDkPow w A k)ᵀ = weightedRightDkPow w Aᵀ k := by
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [weightedRightDkPow_succ_succ, transpose_weightedRightDkStp,
      transpose_weightedRightDkPow w A (k + 1), weightedRightDkPow_succ_eq_pow_mul,
      weightedRightDkPow_succ_eq_pow_mul, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
      pow_succ']
    simp only [Matrix.mul_assoc]

private lemma transpose_finset_sum {R : Type*} [AddCommMonoid R] {ι : Type*} {m n : ℕ}
    (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) R) :
    (∑ i ∈ s, f i)ᵀ = ∑ i ∈ s, (f i)ᵀ := by
  ext a b; simp [transpose_apply, Matrix.sum_apply]

/-! ### 1. Generalized Cayley–Hamilton Theorem (`Theorem t7.3.1`, `Remarks r7.3.2`, `r7.3.201`) -/

section GeneralizedCayleyHamilton

section PolyEvalDefs
variable {R : Type*} [Semiring R] {m n : ℕ} (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (p : Polynomial R)

/-- Shifted-power weighted left DK-STP polynomial evaluation
`p(A) = \sum_i p_i A^{<i+1>_w}`. -/
def weightedDkPolyEval : Matrix (Fin m) (Fin n) R :=
  p.sum fun i c ↦ c • weightedDkPow w A (i + 1)

/-- Definitional expansion of `weightedDkPolyEval`. -/
theorem weightedDkPolyEval_def :
    weightedDkPolyEval w A p = p.sum fun i c ↦ c • weightedDkPow w A (i + 1) := by rfl

/-- Shifted-power left DK-STP polynomial evaluation
`p(A) = \sum_i p_i A^{<i+1>}`. -/
def dkPolyEval : Matrix (Fin m) (Fin n) R := weightedDkPolyEval (onesWeightFamily R) A p

/-- Definitional expansion of `dkPolyEval`. -/
theorem dkPolyEval_def : dkPolyEval A p = p.sum fun i c ↦ c • dkPow A (i + 1) := by
  rw [dkPolyEval, weightedDkPolyEval_def]
  simp only [dkPow_def]

/-- Shifted-power weighted right DK-STP polynomial evaluation
`p(A) = \sum_i p_i A^{(i+1)_w}`. -/
def weightedRightDkPolyEval : Matrix (Fin m) (Fin n) R :=
  p.sum fun i c ↦ c • weightedRightDkPow w A (i + 1)

/-- Definitional expansion of `weightedRightDkPolyEval`. -/
theorem weightedRightDkPolyEval_def :
    weightedRightDkPolyEval w A p = p.sum fun i c ↦ c • weightedRightDkPow w A (i + 1) := by rfl

/-- Shifted-power right DK-STP polynomial evaluation
`p(A) = \sum_i p_i A^{(i+1)}`. -/
def rightDkPolyEval : Matrix (Fin m) (Fin n) R :=
  weightedRightDkPolyEval (onesWeightFamily R) A p

/-- Definitional expansion of `rightDkPolyEval`. -/
theorem rightDkPolyEval_def :
    rightDkPolyEval A p = p.sum fun i c ↦ c • rightDkPow A (i + 1) := by
  rw [rightDkPolyEval, weightedRightDkPolyEval_def]
  simp only [rightDkPow_def]

end PolyEvalDefs

section PolyEvalProps
variable {R : Type*} [CommSemiring R] {m n : ℕ} (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (p : Polynomial R)

/-- Bridge reduction
`weightedDkPolyEval w A p = Polynomial.aeval (weightedSqRestrict w A) p * A`. -/
theorem weightedDkPolyEval_eq_aeval_mul :
    weightedDkPolyEval w A p = Polynomial.aeval (weightedSqRestrict w A) p * A := by
  rw [weightedDkPolyEval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  rw [Polynomial.sum_def]
  rw [Polynomial.sum_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedDkPow_succ_eq_pow_mul, ← weightedSqRestrict_def, ← Matrix.smul_mul,
    Algebra.smul_def]

/-- Bridge reduction `dkPolyEval A p = Polynomial.aeval (sqRestrict A) p * A`. -/
theorem dkPolyEval_eq_aeval_mul :
    dkPolyEval A p = Polynomial.aeval (sqRestrict A) p * A := by
  rw [dkPolyEval, weightedDkPolyEval_eq_aeval_mul, ← sqRestrict_eq_weighted]

/-- Bridge reduction
`weightedRightDkPolyEval w A p = Polynomial.aeval (weightedRightSqRestrict w A) p * A`. -/
theorem weightedRightDkPolyEval_eq_aeval_mul :
    weightedRightDkPolyEval w A p = Polynomial.aeval (weightedRightSqRestrict w A) p * A := by
  rw [weightedRightDkPolyEval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  rw [Polynomial.sum_def]
  rw [Polynomial.sum_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedRightDkPow_succ_eq_pow_mul, ← weightedRightSqRestrict_def, ← Matrix.smul_mul,
    Algebra.smul_def]

/-- Bridge reduction `rightDkPolyEval A p = Polynomial.aeval (rightSqRestrict A) p * A`. -/
theorem rightDkPolyEval_eq_aeval_mul :
    rightDkPolyEval A p = Polynomial.aeval (rightSqRestrict A) p * A := by
  rw [rightDkPolyEval, weightedRightDkPolyEval_eq_aeval_mul, ← rightSqRestrict_eq_weighted]

/-- Explicit `Finset.range` sum formula for `dkPolyEval`. -/
theorem dkPolyEval_eq_sum_range :
    dkPolyEval A p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • dkPow A (i + 1) := by
  rw [dkPolyEval_def]
  refine Polynomial.sum_eq_of_subset (fun i c ↦ c • dkPow A (i + 1)) (fun _ ↦ zero_smul R _)
    fun i hi ↦ ?_
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))

@[simp, grind =] theorem transpose_weightedDkPolyEval :
    (weightedDkPolyEval w A p)ᵀ = weightedDkPolyEval w Aᵀ p := by
  rw [weightedDkPolyEval_def, weightedDkPolyEval_def, Polynomial.sum_def, Polynomial.sum_def,
    transpose_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, transpose_weightedDkPow]

@[simp, grind =] theorem transpose_dkPolyEval : (dkPolyEval A p)ᵀ = dkPolyEval Aᵀ p := by
  simp only [dkPolyEval]; exact transpose_weightedDkPolyEval (onesWeightFamily R) A p

@[simp, grind =] theorem transpose_weightedRightDkPolyEval :
    (weightedRightDkPolyEval w A p)ᵀ = weightedRightDkPolyEval w Aᵀ p := by
  rw [weightedRightDkPolyEval_def, weightedRightDkPolyEval_def, Polynomial.sum_def,
    Polynomial.sum_def, transpose_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, transpose_weightedRightDkPow]

@[simp, grind =] theorem transpose_rightDkPolyEval :
    (rightDkPolyEval A p)ᵀ = rightDkPolyEval Aᵀ p := by
  simp only [rightDkPolyEval]; exact transpose_weightedRightDkPolyEval (onesWeightFamily R) A p

/-- Arbitrary annihilating polynomial of `weightedSqRestrict w A` annihilates `A`. -/
theorem weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict
    (hp : Polynomial.aeval (weightedSqRestrict w A) p = 0) : weightedDkPolyEval w A p = 0 := by
  rw [weightedDkPolyEval_eq_aeval_mul, hp, Matrix.zero_mul]

/-- Arbitrary annihilating polynomial of `weightedSqRestrict w Aᵀ` annihilates `A`. -/
theorem weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict_transpose
    (hp : Polynomial.aeval (weightedSqRestrict w Aᵀ) p = 0) : weightedDkPolyEval w A p = 0 := by
  have h := weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict w Aᵀ p hp
  rw [← transpose_weightedDkPolyEval] at h
  simpa using congrArg Matrix.transpose h

/-- Arbitrary annihilating polynomial of `sqRestrict A` annihilates `A` (`Remark r7.3.2`(iv)). -/
theorem dkPolyEval_eq_zero_of_aeval_sqRestrict
    (hp : Polynomial.aeval (sqRestrict A) p = 0) : dkPolyEval A p = 0 := by
  rw [dkPolyEval_eq_aeval_mul, hp, Matrix.zero_mul]

/-- Arbitrary annihilating polynomial of `sqRestrict Aᵀ` annihilates `A` (`Remark r7.3.2`(iv)). -/
theorem dkPolyEval_eq_zero_of_aeval_sqRestrict_transpose
    (hp : Polynomial.aeval (sqRestrict Aᵀ) p = 0) : dkPolyEval A p = 0 := by
  rw [dkPolyEval]; apply weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict_transpose
  rwa [← sqRestrict_eq_weighted]

/-- Arbitrary annihilating polynomial of `weightedRightSqRestrict w A` annihilates `A`. -/
theorem weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict
    (hp : Polynomial.aeval (weightedRightSqRestrict w A) p = 0) :
    weightedRightDkPolyEval w A p = 0 := by
  rw [weightedRightDkPolyEval_eq_aeval_mul, hp, Matrix.zero_mul]

/-- Arbitrary annihilating polynomial of `weightedRightSqRestrict w Aᵀ` annihilates `A`. -/
theorem weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict_transpose
    (hp : Polynomial.aeval (weightedRightSqRestrict w Aᵀ) p = 0) :
    weightedRightDkPolyEval w A p = 0 := by
  have h := weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict w Aᵀ p hp
  rw [← transpose_weightedRightDkPolyEval] at h
  simpa using congrArg Matrix.transpose h

/-- Arbitrary annihilating polynomial of `rightSqRestrict A` annihilates `A`
(`Remark r7.3.201`). -/
theorem rightDkPolyEval_eq_zero_of_aeval_rightSqRestrict
    (hp : Polynomial.aeval (rightSqRestrict A) p = 0) : rightDkPolyEval A p = 0 := by
  rw [rightDkPolyEval_eq_aeval_mul, hp, Matrix.zero_mul]

/-- Arbitrary annihilating polynomial of `rightSqRestrict Aᵀ` annihilates `A`
(`Remark r7.3.201`). -/
theorem rightDkPolyEval_eq_zero_of_aeval_rightSqRestrict_transpose
    (hp : Polynomial.aeval (rightSqRestrict Aᵀ) p = 0) : rightDkPolyEval A p = 0 := by
  rw [rightDkPolyEval]
  apply weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict_transpose
  rwa [← rightSqRestrict_eq_weighted]

end PolyEvalProps

section PiCharpolyDefs
variable {R : Type*} [CommRing R] {m n : ℕ} (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)

/-- Lower-order weighted square restriction `\Pi^w(A)` of order `min m n × min m n`. -/
def weightedPiMinMat : Matrix (Fin (min m n)) (Fin (min m n)) R :=
  if h : m ≤ n then
    reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm)
      (weightedSqRestrict w A)
  else
    reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
      (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) (weightedSqRestrict w Aᵀ)

/-- Definitional expansion of `weightedPiMinMat`. -/
theorem weightedPiMinMat_def :
    weightedPiMinMat w A =
      if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm)
          (weightedSqRestrict w A)
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) (weightedSqRestrict w Aᵀ) := by
  rfl

/-- Lower-order square restriction `\Pi(A)` of order `min m n × min m n` (`Theorem t7.3.1`). -/
def piMinMat : Matrix (Fin (min m n)) (Fin (min m n)) R :=
  weightedPiMinMat (onesWeightFamily R) A

/-- Definitional expansion of `piMinMat`. -/
theorem piMinMat_def :
    piMinMat A =
      if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm) (sqRestrict A)
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) (sqRestrict Aᵀ) := by
  rw [piMinMat, weightedPiMinMat_def]
  simp only [sqRestrict_eq_weighted]

/-- Lower-order weighted right square restriction `\overline{\Pi}^w(A)` of order `min m n`. -/
def weightedRightPiMinMat : Matrix (Fin (min m n)) (Fin (min m n)) R :=
  if h : m ≤ n then
    reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm)
      (weightedRightSqRestrict w A)
  else
    reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
      (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) (weightedRightSqRestrict w Aᵀ)

/-- Definitional expansion of `weightedRightPiMinMat`. -/
theorem weightedRightPiMinMat_def :
    weightedRightPiMinMat w A =
      if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm)
          (weightedRightSqRestrict w A)
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (weightedRightSqRestrict w Aᵀ) := by
  rfl

/-- Lower-order right square restriction `\overline{\Pi}(A)` of order `min m n`
(`Remark r7.3.201`). -/
def rightPiMinMat : Matrix (Fin (min m n)) (Fin (min m n)) R :=
  weightedRightPiMinMat (onesWeightFamily R) A

/-- Definitional expansion of `rightPiMinMat`. -/
theorem rightPiMinMat_def :
    rightPiMinMat A =
      if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm)
          (rightSqRestrict A)
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) (rightSqRestrict Aᵀ) := by
  rw [rightPiMinMat, weightedRightPiMinMat_def]
  simp only [rightSqRestrict_eq_weighted]

/-- Characteristic polynomial of `\Pi^w(A)`. -/
noncomputable def weightedPiCharpoly : Polynomial R :=
  if m ≤ n then (weightedSqRestrict w A).charpoly else (weightedSqRestrict w Aᵀ).charpoly

/-- Definitional expansion of `weightedPiCharpoly`. -/
theorem weightedPiCharpoly_def :
    weightedPiCharpoly w A =
      if m ≤ n then (weightedSqRestrict w A).charpoly else (weightedSqRestrict w Aᵀ).charpoly := by
  rfl

/-- Characteristic polynomial of `\Pi(A)` (`Theorem t7.3.1`). -/
noncomputable def piCharpoly : Polynomial R :=
  if m ≤ n then (sqRestrict A).charpoly else (sqRestrict Aᵀ).charpoly

/-- Definitional expansion of `piCharpoly`. -/
theorem piCharpoly_def :
    piCharpoly A = if m ≤ n then (sqRestrict A).charpoly else (sqRestrict Aᵀ).charpoly := by
  rfl

/-- Characteristic polynomial of `\overline{\Pi}^w(A)`. -/
noncomputable def weightedRightPiCharpoly : Polynomial R :=
  if m ≤ n then (weightedRightSqRestrict w A).charpoly
  else (weightedRightSqRestrict w Aᵀ).charpoly

/-- Definitional expansion of `weightedRightPiCharpoly`. -/
theorem weightedRightPiCharpoly_def :
    weightedRightPiCharpoly w A =
      if m ≤ n then (weightedRightSqRestrict w A).charpoly
      else (weightedRightSqRestrict w Aᵀ).charpoly := by
  rfl

/-- Characteristic polynomial of `\overline{\Pi}(A)` (`Remark r7.3.201`). -/
noncomputable def rightPiCharpoly : Polynomial R :=
  if m ≤ n then (rightSqRestrict A).charpoly else (rightSqRestrict Aᵀ).charpoly

/-- Definitional expansion of `rightPiCharpoly`. -/
theorem rightPiCharpoly_def :
    rightPiCharpoly A =
      if m ≤ n then (rightSqRestrict A).charpoly else (rightSqRestrict Aᵀ).charpoly := by
  rfl

theorem weightedPiCharpoly_eq_charpoly_weightedPiMinMat :
    weightedPiCharpoly w A = (weightedPiMinMat w A).charpoly := by
  rw [weightedPiCharpoly_def, weightedPiMinMat_def]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, Matrix.charpoly_reindex]
  · rw [ite_neg' hmn, dite_neg' hmn, Matrix.charpoly_reindex]

theorem piCharpoly_eq_charpoly_piMinMat : piCharpoly A = (piMinMat A).charpoly := by
  rw [piCharpoly_def, piMinMat_def]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, Matrix.charpoly_reindex]
  · rw [ite_neg' hmn, dite_neg' hmn, Matrix.charpoly_reindex]

theorem weightedRightPiCharpoly_eq_charpoly_weightedRightPiMinMat :
    weightedRightPiCharpoly w A = (weightedRightPiMinMat w A).charpoly := by
  rw [weightedRightPiCharpoly_def, weightedRightPiMinMat_def]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, Matrix.charpoly_reindex]
  · rw [ite_neg' hmn, dite_neg' hmn, Matrix.charpoly_reindex]

theorem rightPiCharpoly_eq_charpoly_rightPiMinMat :
    rightPiCharpoly A = (rightPiMinMat A).charpoly := by
  rw [rightPiCharpoly_def, rightPiMinMat_def]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, Matrix.charpoly_reindex]
  · rw [ite_neg' hmn, dite_neg' hmn, Matrix.charpoly_reindex]

end PiCharpolyDefs

section CayleyHamiltonTheorems
variable {R : Type*} [CommRing R] {m n : ℕ} (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)

/-- Both characteristic polynomials annihilate `A`: `\Pi_A` case (`Remark r7.3.2`(i)). -/
theorem dkPolyEval_charpoly_sqRestrict : dkPolyEval A (sqRestrict A).charpoly = 0 :=
  dkPolyEval_eq_zero_of_aeval_sqRestrict A _ (Matrix.aeval_self_charpoly _)

/-- Both characteristic polynomials annihilate `A`: `\Pi_{A^T}` case (`Remark r7.3.2`(i)). -/
theorem dkPolyEval_charpoly_sqRestrict_transpose : dkPolyEval A (sqRestrict Aᵀ).charpoly = 0 :=
  dkPolyEval_eq_zero_of_aeval_sqRestrict_transpose A _ (Matrix.aeval_self_charpoly _)

/-- Generalized Cayley–Hamilton Theorem (`Theorem t7.3.1`, eq. `(7.3.1)`). -/
theorem generalized_cayley_hamilton : dkPolyEval A (piCharpoly A) = 0 := by
  rw [piCharpoly_def]
  split_ifs
  · exact dkPolyEval_charpoly_sqRestrict A
  · exact dkPolyEval_charpoly_sqRestrict_transpose A

/-- Explicit shifted-power sum `(7.3.1)`:
`A^{<r+1>} + \sum_{i < r} p_i A^{<i+1>} = 0` for `r = min m n`. -/
theorem generalized_cayley_hamilton_sum [Nontrivial R] :
    dkPow A (min m n + 1) +
      ∑ i ∈ Finset.range (min m n), (piCharpoly A).coeff i • dkPow A (i + 1) = 0 := by
  have hdeg : (piCharpoly A).natDegree = min m n := by
    rw [piCharpoly_eq_charpoly_piMinMat, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : (piCharpoly A).Monic := by
    rw [piCharpoly_eq_charpoly_piMinMat]; exact Matrix.charpoly_monic _
  have hcoeff : (piCharpoly A).coeff (min m n) = 1 := by
    rw [← hdeg]; exact hmon.leadingCoeff
  have hsum := generalized_cayley_hamilton A
  rw [dkPolyEval_eq_sum_range, hdeg, Finset.sum_range_succ, hcoeff, one_smul, add_comm] at hsum
  exact hsum

/-- Square specialization (`Remark r7.3.2`(ii)): when `m = n`, `piCharpoly A = A.charpoly` and
`dkPolyEval A A.charpoly = Polynomial.aeval A A.charpoly * A = 0`. -/
theorem generalized_cayley_hamilton_square (B : Matrix (Fin n) (Fin n) R) :
    piCharpoly B = B.charpoly ∧
      dkPolyEval B B.charpoly = Polynomial.aeval B B.charpoly * B ∧
      dkPolyEval B B.charpoly = 0 := by
  have hpi : piCharpoly B = B.charpoly := by
    rw [piCharpoly_def, ite_pos' le_rfl, sqRestrict_square]
  refine ⟨hpi, ?_, ?_⟩
  · rw [dkPolyEval_eq_aeval_mul, sqRestrict_square]
  · rw [← hpi]; exact generalized_cayley_hamilton B

/-- Weighted left Generalized Cayley–Hamilton Theorem (`Remark r7.3.201`). -/
theorem weighted_generalized_cayley_hamilton :
    weightedDkPolyEval w A (weightedPiCharpoly w A) = 0 := by
  rw [weightedPiCharpoly_def]
  split_ifs
  · exact weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict w A _
      (Matrix.aeval_self_charpoly _)
  · exact weightedDkPolyEval_eq_zero_of_aeval_weightedSqRestrict_transpose w A _
      (Matrix.aeval_self_charpoly _)

/-- Right Generalized Cayley–Hamilton Theorem (`Remark r7.3.201`, eq. `(7.3.101)`). -/
theorem right_generalized_cayley_hamilton :
    rightDkPolyEval A (rightPiCharpoly A) = 0 := by
  rw [rightPiCharpoly_def]
  split_ifs
  · exact rightDkPolyEval_eq_zero_of_aeval_rightSqRestrict A _ (Matrix.aeval_self_charpoly _)
  · exact rightDkPolyEval_eq_zero_of_aeval_rightSqRestrict_transpose A _
      (Matrix.aeval_self_charpoly _)

/-- Weighted right Generalized Cayley–Hamilton Theorem (`Remark r7.3.201`). -/
theorem weightedRight_generalized_cayley_hamilton :
    weightedRightDkPolyEval w A (weightedRightPiCharpoly w A) = 0 := by
  rw [weightedRightPiCharpoly_def]
  split_ifs
  · exact weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict w A _
      (Matrix.aeval_self_charpoly _)
  · exact weightedRightDkPolyEval_eq_zero_of_aeval_weightedRightSqRestrict_transpose w A _
      (Matrix.aeval_self_charpoly _)

end CayleyHamiltonTheorems

end GeneralizedCayleyHamilton

/-! ### 2. Π-determinant and Π-invertibility (`Def d7.3.3`, `Prop p7.3.301`, `(7.3.4)–(7.3.403)`) -/

section PiDeterminant

section PiDetDefs
variable {R : Type*} [CommRing R] {m n : ℕ} (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)

/-- The `\Pi`-determinant `\Det(A)` (`Def d7.3.3`, eq. `(7.3.4)`). -/
def piDet : R := if m ≤ n then (sqRestrict A).det else (sqRestrict Aᵀ).det

/-- Definitional expansion of `piDet`. -/
theorem piDet_def : piDet A = if m ≤ n then (sqRestrict A).det else (sqRestrict Aᵀ).det := by
  rfl

/-- Agreement `piDet A = (piMinMat A).det`. -/
theorem piDet_eq_det_piMinMat : piDet A = (piMinMat A).det := by
  rw [piDet_def, piMinMat_def]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, Matrix.det_reindex_self]
  · rw [ite_neg' hmn, dite_neg' hmn, Matrix.det_reindex_self]

/-- A matrix `A` is `\Pi`-invertible if `piDet A` is a unit (`Def d7.3.3`(ii)). -/
def IsPiInvertible : Prop := IsUnit (piDet A)

/-- Definitional expansion of `IsPiInvertible`. -/
theorem isPiInvertible_def : IsPiInvertible A ↔ IsUnit (piDet A) := Iff.rfl

/-- Over a field, `A` is `\Pi`-invertible iff `piDet A ≠ 0`. -/
@[simp] theorem isPiInvertible_iff_ne_zero {F : Type*} [Field F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : IsPiInvertible B ↔ piDet B ≠ 0 := isUnit_iff_ne_zero

/-- Weighted left `\Pi`-determinant `\Det^w(A)`. -/
def weightedPiDet : R :=
  if m ≤ n then (weightedSqRestrict w A).det else (weightedSqRestrict w Aᵀ).det

/-- Definitional expansion of `weightedPiDet`. -/
theorem weightedPiDet_def :
    weightedPiDet w A =
      if m ≤ n then (weightedSqRestrict w A).det else (weightedSqRestrict w Aᵀ).det := by
  rfl

/-- Right `\Pi`-determinant `\overline{\Det}(A)`. -/
def rightPiDet : R := if m ≤ n then (rightSqRestrict A).det else (rightSqRestrict Aᵀ).det

/-- Definitional expansion of `rightPiDet`. -/
theorem rightPiDet_def :
    rightPiDet A = if m ≤ n then (rightSqRestrict A).det else (rightSqRestrict Aᵀ).det := by
  rfl

/-- Weighted right `\Pi`-determinant `\overline{\Det}^w(A)`. -/
def weightedRightPiDet : R :=
  if m ≤ n then (weightedRightSqRestrict w A).det else (weightedRightSqRestrict w Aᵀ).det

/-- Definitional expansion of `weightedRightPiDet`. -/
theorem weightedRightPiDet_def :
    weightedRightPiDet w A =
      if m ≤ n then (weightedRightSqRestrict w A).det
      else (weightedRightSqRestrict w Aᵀ).det := by
  rfl

end PiDetDefs

section PiDetProps

/-- Square specialization `\Det(A) = \det(A)` (`Prop p7.3.301`(i), eq. `(7.3.401)`). -/
theorem piDet_square {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    piDet A = A.det := by
  rw [piDet_def, ite_pos' le_rfl, sqRestrict_square]

/-- Multiplicativity `\Det(A \ttimes B) = \Det(A)\Det(B)` for equal-size matrices
(`Prop p7.3.301`(ii), repaired equal-dimension statement of `(7.3.402)`). -/
theorem piDet_dkStp {R : Type*} [CommRing R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    piDet (dkStp A B) = piDet A * piDet B := by
  rw [piDet_def, piDet_def, piDet_def]
  split_ifs
  · rw [sqRestrict_dkStp, Matrix.det_mul]
  · rw [transpose_dkStp, sqRestrict_dkStp, Matrix.det_mul, mul_comm]

private lemma bridgeLeft_two_one_real : bridgeLeft 2 1 ℝ = !![1; 1] := by
  have hnat : bridgeLeft 2 1 ℕ = !![1; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> (rw [bridgeLeft_apply_eq_card]; decide)
  rw [← map_bridgeLeft (Nat.castRingHom ℝ) 2 1, hnat]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Erratum witness for eq. `(7.3.402)`: across arbitrary dimensions, `\Det(A \ttimes B)` need not
equal `\Det(A)\Det(B)` even when inner dimensions match (`1 × 2` and `2 × 1`). -/
theorem exists_piDet_dkStp_ne_mul_cross_dim :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    piDet A = 1 ∧ piDet B = 1 ∧ piDet (dkStp A B) = 0 ∧
      piDet (dkStp A B) ≠ piDet A * piDet B := by
  intro A B
  have hpiA : sqRestrict A = !![1] := by
    rw [sqRestrict_def, bridgeLeft_two_one_real]
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hpiB : sqRestrict Bᵀ = !![1] := by
    rw [sqRestrict_def, bridgeLeft_two_one_real]
    ext i j; fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hdA : piDet A = 1 := by
    rw [piDet_def, ite_pos' (by decide : 1 ≤ 2), hpiA, Matrix.det_fin_one]
    simp
  have hdB : piDet B = 1 := by
    rw [piDet_def, ite_neg' (by decide : ¬ (2 ≤ 1)), hpiB, Matrix.det_fin_one]
    simp
  have hAB : dkStp A B = 0 := by
    rw [dkStp_eq_mul]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hdAB : piDet (dkStp A B) = 0 := by
    rw [hAB, piDet_square, Matrix.det_zero]
  refine ⟨hdA, hdB, hdAB, ?_⟩
  rw [hdA, hdB, hdAB]
  norm_num

/-- Contrapositive form of `Prop p7.3.301`(iii): if `A.rank < min m n` then `piDet A = 0`. -/
theorem piDet_eq_zero_of_rank_lt_min {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hr : A.rank < min m n) : piDet A = 0 := by
  by_contra hne
  rw [piDet_def] at hne
  split_ifs at hne with hmn
  · have hunit : IsUnit (sqRestrict A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrk : (sqRestrict A).rank = m := by simpa using Matrix.rank_of_isUnit _ hunit
    rw [sqRestrict_def] at hrk
    have hle : m ≤ A.rank := hrk.symm.trans_le (Matrix.rank_mul_le_left _ _)
    rw [min_eq_left hmn] at hr
    exact not_lt_of_ge hle hr
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    have hunit : IsUnit (sqRestrict Aᵀ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrk : (sqRestrict Aᵀ).rank = n := by simpa using Matrix.rank_of_isUnit _ hunit
    rw [sqRestrict_def] at hrk
    have hle : n ≤ A.rank := by
      calc n = (Aᵀ * bridgeLeft m n F).rank := hrk.symm
        _ ≤ Aᵀ.rank := Matrix.rank_mul_le_left _ _
        _ = A.rank := Matrix.rank_transpose A
    rw [min_eq_right hnm] at hr
    exact not_lt_of_ge hle hr

/-- Full-rank consequence (`Prop p7.3.301`(iii), eq. `(7.3.403)`):
if `\Det(A) ≠ 0`, then `\rank(A) = \min(m, n)`. -/
theorem rank_eq_min_of_piDet_ne_zero {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (h : piDet A ≠ 0) : A.rank = min m n := by
  have hle : A.rank ≤ min m n := le_min (Matrix.rank_le_height A) (Matrix.rank_le_width A)
  have hge : min m n ≤ A.rank := by
    by_contra hlt
    exact h (piDet_eq_zero_of_rank_lt_min A (lt_of_not_ge hlt))
  exact le_antisymm hle hge

/-- Full-rank consequence from `IsPiInvertible A`. -/
theorem rank_eq_min_of_isPiInvertible {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (h : IsPiInvertible A) : A.rank = min m n :=
  rank_eq_min_of_piDet_ne_zero A ((isPiInvertible_iff_ne_zero A).mp h)

/-- Counterexample showing the converse of `(7.3.403)` fails (`Prop p7.3.301`(iii)):
`A = !![1, -2, 1; 1, 0, 0]` has full rank `2 = min 2 3`, yet `\Pi_A = !![0, 0; 2, 0]` and
`\Det(A) = 0`. -/
theorem exists_full_rank_piDet_eq_zero :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, -2, 1; 1, 0, 0]
    A.rank = min 2 3 ∧ sqRestrict A = !![0, 0; 2, 0] ∧ piDet A = 0 := by
  intro A
  have hbr : bridgeLeft 3 2 ℝ = !![2, 0; 1, 1; 0, 2] := by
    have hnat : bridgeLeft 3 2 ℕ = !![2, 0; 1, 1; 0, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> (rw [bridgeLeft_apply_eq_card]; decide)
    rw [← map_bridgeLeft (Nat.castRingHom ℝ) 3 2, hnat]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpi : sqRestrict A = !![0, 0; 2, 0] := by
    rw [sqRestrict_def, hbr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hd : piDet A = 0 := by
    rw [piDet_def, ite_pos' (by decide : 2 ≤ 3), hpi, Matrix.det_fin_two]
    norm_num
  have hrk : A.rank = min 2 3 := by
    let P : Matrix (Fin 3) (Fin 2) ℝ := !![0, 1; 0, 0; 1, 0]
    have hAP : A * P = !![1, 1; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_three]
    have hdet : (A * P).det = 1 := by rw [hAP, Matrix.det_fin_two]; norm_num
    have hunit : IsUnit (A * P) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
    have h2 : 2 ≤ A.rank := by
      have hr := Matrix.rank_of_isUnit _ hunit
      rw [Fintype.card_fin] at hr
      exact hr.symm.trans_le (Matrix.rank_mul_le_left A P)
    exact le_antisymm (le_min (Matrix.rank_le_height A) (Matrix.rank_le_width A)) h2
  exact ⟨hrk, hpi, hd⟩

end PiDetProps

end PiDeterminant

/-! ### 3. Π-inverse (`Theorem t7.3.4`, `(7.3.5)–(7.3.7)`, `Remark r7.3.5`) and erratum -/

section PiInverse

section PiInvDefs
variable {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)

/-- Explicit left `\Pi`-inverse `B₁ = A^{(-1)}` (`(7.3.6)`) for `m ≤ n`. -/
noncomputable def piInvLeft : Matrix (Fin m) (Fin n) F :=
  -((sqRestrict A).charpoly.coeff 0)⁻¹ •
    (∑ k ∈ Finset.range (m - 1), (sqRestrict A).charpoly.coeff (k + 2) • dkPow A (k + 1) +
      (sqRestrict A).charpoly.coeff 1 •
        ((bridgeLeft m n F * bridgeLeft n m F)⁻¹ * bridgeLeft m n F))

/-- Definitional expansion of `piInvLeft`. -/
theorem piInvLeft_def :
    piInvLeft A =
      -((sqRestrict A).charpoly.coeff 0)⁻¹ •
        (∑ k ∈ Finset.range (m - 1), (sqRestrict A).charpoly.coeff (k + 2) • dkPow A (k + 1) +
          (sqRestrict A).charpoly.coeff 1 •
            ((bridgeLeft m n F * bridgeLeft n m F)⁻¹ * bridgeLeft m n F)) := by
  rfl

/-- Explicit right `\Pi`-inverse `B₂ = A^{(-1)} := (piInvLeft Aᵀ)ᵀ` (`(7.3.7)`) for `n < m`. -/
noncomputable def piInvRight : Matrix (Fin m) (Fin n) F := (piInvLeft Aᵀ)ᵀ

/-- Definitional expansion of `piInvRight`. -/
theorem piInvRight_def : piInvRight A = (piInvLeft Aᵀ)ᵀ := by rfl

/-- Explicit `(7.3.7)` formula for `piInvRight`. -/
theorem piInvRight_eq_formula :
    let q := (sqRestrict Aᵀ).charpoly
    piInvRight A = -(q.coeff 0)⁻¹ •
      (∑ k ∈ Finset.range (n - 1), q.coeff (k + 2) • dkPow A (k + 1) +
        q.coeff 1 • (bridgeLeft m n F * (bridgeLeft n m F * bridgeLeft m n F)⁻¹)) := by
  intro q
  have hgram_sym :
      (bridgeLeft n m F * bridgeLeft m n F)ᵀ = bridgeLeft n m F * bridgeLeft m n F := by
    rw [transpose_mul, transpose_bridgeLeft, transpose_bridgeLeft]
  rw [piInvRight_def, piInvLeft_def, Matrix.transpose_smul, transpose_add, transpose_finset_sum]
  dsimp only [q]
  refine congrArg (-((sqRestrict Aᵀ).charpoly.coeff 0)⁻¹ • ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_smul, transpose_dkPow, transpose_transpose]
  · rw [Matrix.transpose_smul, transpose_mul, transpose_bridgeLeft, Matrix.transpose_nonsing_inv,
      hgram_sym]

/-- Combined piecewise `\Pi`-inverse `A^{(-1)}`: `piInvLeft A` if `m ≤ n`, `piInvRight A` if
`m > n`. -/
noncomputable def piInv : Matrix (Fin m) (Fin n) F :=
  if m ≤ n then piInvLeft A else piInvRight A

/-- Definitional expansion of `piInv`. -/
theorem piInv_def : piInv A = if m ≤ n then piInvLeft A else piInvRight A := by rfl

end PiInvDefs

private lemma charpoly_coeff_zero_ne_zero_of_det_ne_zero {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) (hdet : M.det ≠ 0) : M.charpoly.coeff 0 ≠ 0 := by
  have h := Matrix.det_eq_sign_charpoly_coeff M
  intro h0
  rw [h0, mul_zero] at h
  exact hdet h

private lemma exists_nonzero_mul_bridgeLeft_eq_zero {F : Type*} [Field F] {p q : ℕ} [NeZero p]
    (hpq : p < q) : ∃ N : Matrix (Fin p) (Fin q) F, N ≠ 0 ∧ N * bridgeLeft q p F = 0 := by
  have hlt : Module.finrank F (Fin p → F) < Module.finrank F (Fin q → F) := by simpa using hpq
  have hninj : ¬ Function.Injective (bridgeLeft p q F).mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  rcases hninj with ⟨v, hv_mul, hv_ne⟩
  rw [Matrix.mulVecLin_apply] at hv_mul
  let N : Matrix (Fin p) (Fin q) F := Matrix.of fun _ j ↦ v j
  have hN_ne : N ≠ 0 := fun h0 ↦ hv_ne (funext fun j ↦ by
    have h := congrFun (congrFun h0 0) j
    simpa [N] using h)
  have hN_mul : N * bridgeLeft q p F = 0 := by
    ext i k
    have hvk : (bridgeLeft p q F *ᵥ v) k = 0 := congrFun hv_mul k
    rw [mulVec, dotProduct] at hvk
    rw [Matrix.mul_apply, Matrix.zero_apply, ← hvk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htr : bridgeLeft q p F j k = bridgeLeft p q F k j := by
      rw [← transpose_bridgeLeft, transpose_apply]
    rw [htr, mul_comm]
    rfl
  exact ⟨N, hN_ne, hN_mul⟩

section PiInvProofs
variable {F : Type*} [Field F] [CharZero F] {m n : ℕ} [NeZero m] [NeZero n]
variable (A : Matrix (Fin m) (Fin n) F)

/-- Key square-restriction identity `sqRestrict (piInvLeft A) * sqRestrict A = 1` when `m ≤ n`
and `piDet A ≠ 0`. -/
theorem sqRestrict_piInvLeft_mul (hmn : m ≤ n) (hpi : piDet A ≠ 0) :
    sqRestrict (piInvLeft A) * sqRestrict A = 1 := by
  have hdet : (sqRestrict A).det ≠ 0 := by rwa [piDet_def, ite_pos' hmn] at hpi
  set p := (sqRestrict A).charpoly
  have hp0 : p.coeff 0 ≠ 0 := charpoly_coeff_zero_ne_zero_of_det_ne_zero (sqRestrict A) hdet
  have hG : IsUnit (bridgeLeft m n F * bridgeLeft n m F) := isUnit_bridgeLeft_mul_self_of_le hmn
  have hG_inv : (bridgeLeft m n F * bridgeLeft n m F)⁻¹ * (bridgeLeft m n F * bridgeLeft n m F) =
      1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  have hsq : sqRestrict (piInvLeft A) = -(p.coeff 0)⁻¹ •
      ∑ k ∈ Finset.range m, p.coeff (k + 1) • (sqRestrict A) ^ k := by
    rw [sqRestrict_def, piInvLeft_def, Matrix.smul_mul, Matrix.add_mul, Matrix.sum_mul,
      Matrix.smul_mul]
    refine congrArg (-(p.coeff 0)⁻¹ • ·) ?_
    have hsum1 : ∑ k ∈ Finset.range (m - 1),
        (p.coeff (k + 2) • dkPow A (k + 1)) * bridgeLeft n m F =
        ∑ k ∈ Finset.range (m - 1), p.coeff (k + 2) • (sqRestrict A) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, dkPow_succ_mul_bridge, ← sqRestrict_def]
    have hterm0 : (sqRestrict A).charpoly.coeff 1 •
        ((bridgeLeft m n F * bridgeLeft n m F)⁻¹ * bridgeLeft m n F * bridgeLeft n m F) =
        p.coeff 1 • (sqRestrict A) ^ 0 := by
      rw [Matrix.mul_assoc, hG_inv, pow_zero]
    rw [hsum1, hterm0, show Finset.range m = Finset.range (m - 1 + 1) from
      congrArg Finset.range hm_eq.symm, Finset.sum_range_succ']
  have hch : Polynomial.aeval (sqRestrict A) p = 0 := Matrix.aeval_self_charpoly (sqRestrict A)
  have hdeg : p.natDegree < m + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.lt_succ_self m
  rw [Polynomial.aeval_eq_sum_range' hdeg, Finset.sum_range_succ'] at hch
  have hsum_ch : ∑ k ∈ Finset.range m, p.coeff (k + 1) • (sqRestrict A) ^ (k + 1) =
      -(p.coeff 0 • (1 : Matrix (Fin m) (Fin m) F)) := by
    rw [pow_zero] at hch
    exact eq_neg_of_add_eq_zero_left hch
  rw [hsq, Matrix.smul_mul, Matrix.sum_mul]
  have hmul : ∑ k ∈ Finset.range m, (p.coeff (k + 1) • (sqRestrict A) ^ k) * sqRestrict A =
      ∑ k ∈ Finset.range m, p.coeff (k + 1) • (sqRestrict A) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, ← pow_succ]
  rw [hmul, hsum_ch, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ hp0,
    one_smul]

/-- Explicit characterization `sqRestrict (piInvLeft A) = (sqRestrict A)⁻¹` (`m ≤ n`). -/
theorem sqRestrict_piInvLeft_eq_inv (hmn : m ≤ n) (hpi : piDet A ≠ 0) :
    sqRestrict (piInvLeft A) = (sqRestrict A)⁻¹ := by
  have hdet : IsUnit (sqRestrict A).det := isUnit_iff_ne_zero.mpr (by
    rwa [piDet_def, ite_pos' hmn] at hpi)
  calc sqRestrict (piInvLeft A)
      = (sqRestrict (piInvLeft A) * sqRestrict A) * (sqRestrict A)⁻¹ := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
    _ = 1 * (sqRestrict A)⁻¹ := by rw [sqRestrict_piInvLeft_mul A hmn hpi]
    _ = (sqRestrict A)⁻¹ := Matrix.one_mul _

/-- Commuted square-restriction identity `sqRestrict A * sqRestrict (piInvLeft A) = 1`
(`m ≤ n`). -/
theorem mul_sqRestrict_piInvLeft (hmn : m ≤ n) (hpi : piDet A ≠ 0) :
    sqRestrict A * sqRestrict (piInvLeft A) = 1 := by
  have hdet : IsUnit (sqRestrict A).det := isUnit_iff_ne_zero.mpr (by
    rwa [piDet_def, ite_pos' hmn] at hpi)
  rw [sqRestrict_piInvLeft_eq_inv A hmn hpi, Matrix.mul_nonsing_inv _ hdet]

/-- Left `\Pi`-inverse property `(B₁ \ttimes A) \ttimes I_m = I_m` (`Theorem t7.3.4`, `(7.3.5)`). -/
theorem piInvLeft_dkStp_one (hmn : m ≤ n) (hpi : piDet A ≠ 0) :
    dkStp (dkStp (piInvLeft A) A) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp, sqRestrict_piInvLeft_mul A hmn hpi]

/-- Commuted left `\Pi`-inverse property `(A \ttimes B₁) \ttimes I_m = I_m` (`(7.3.10)`). -/
theorem dkStp_piInvLeft_one (hmn : m ≤ n) (hpi : piDet A ≠ 0) :
    dkStp (dkStp A (piInvLeft A)) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp, mul_sqRestrict_piInvLeft A hmn hpi]

omit [CharZero F] [NeZero m] [NeZero n] in
private lemma piDet_transpose_ne_zero_of_ge {A : Matrix (Fin m) (Fin n) F} (hnm : n ≤ m)
    (hpi : piDet A ≠ 0) : piDet Aᵀ ≠ 0 := by
  rw [piDet_def, ite_pos' hnm]
  by_cases hmn : m = n
  · subst hmn; rw [piDet_square] at hpi; simpa [sqRestrict_square, Matrix.det_transpose] using hpi
  · have hnot : ¬ (m ≤ n) := Nat.not_le.mpr (lt_of_le_of_ne hnm (Ne.symm hmn))
    rwa [piDet_def, ite_neg' hnot] at hpi

/-- Square-restriction inverse identity `sqRestrict (piInvRight A)ᵀ = (sqRestrict Aᵀ)⁻¹` for
`n ≤ m`. -/
theorem sqRestrict_transpose_piInvRight_eq_inv (hnm : n ≤ m) (hpi : piDet A ≠ 0) :
    sqRestrict (piInvRight A)ᵀ = (sqRestrict Aᵀ)⁻¹ := by
  rw [piInvRight_def, transpose_transpose]
  exact sqRestrict_piInvLeft_eq_inv Aᵀ hnm (piDet_transpose_ne_zero_of_ge hnm hpi)

/-- Right `\Pi`-inverse property `(I_n \ttimes A) \ttimes B₂ = I_n` (`Theorem t7.3.4`,
`(7.3.5)`). -/
theorem one_dkStp_piInvRight (hnm : n ≤ m) (hpi : piDet A ≠ 0) :
    dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) A) (piInvRight A) = 1 := by
  have hpiT := piDet_transpose_ne_zero_of_ge hnm hpi
  have hdet : IsUnit (sqRestrict Aᵀ).det :=
    isUnit_iff_ne_zero.mpr (by rwa [piDet_def, ite_pos' hnm] at hpiT)
  rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
    sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def,
    sqRestrict_transpose_piInvRight_eq_inv A hnm hpi, Matrix.nonsing_inv_mul _ hdet]

/-- Commuted right `\Pi`-inverse property `(I_n \ttimes B₂) \ttimes A = I_n` (`(7.3.10)`). -/
theorem one_dkStp_piInvRight_left (hnm : n ≤ m) (hpi : piDet A ≠ 0) :
    dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) (piInvRight A)) A = 1 := by
  have hpiT := piDet_transpose_ne_zero_of_ge hnm hpi
  have hdet : IsUnit (sqRestrict Aᵀ).det :=
    isUnit_iff_ne_zero.mpr (by rwa [piDet_def, ite_pos' hnm] at hpiT)
  rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
    sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def,
    sqRestrict_transpose_piInvRight_eq_inv A hnm hpi, Matrix.mul_nonsing_inv _ hdet]

omit [CharZero F] [NeZero m] [NeZero n] in
/-- Uniqueness of `sqRestrict B` for any solution `B` of `(7.3.5)` when `m ≤ n`. -/
theorem sqRestrict_eq_inv_of_dkStp_one (hmn : m ≤ n) (hpi : piDet A ≠ 0)
    {B : Matrix (Fin m) (Fin n) F}
    (hB : dkStp (dkStp B A) (1 : Matrix (Fin m) (Fin m) F) = 1) :
    sqRestrict B = (sqRestrict A)⁻¹ ∧
      dkStp (dkStp A B) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  have hdet : IsUnit (sqRestrict A).det :=
    isUnit_iff_ne_zero.mpr (by rwa [piDet_def, ite_pos' hmn] at hpi)
  rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp] at hB
  have hsq : sqRestrict B = (sqRestrict A)⁻¹ := by
    calc sqRestrict B = (sqRestrict B * sqRestrict A) * (sqRestrict A)⁻¹ := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = 1 * (sqRestrict A)⁻¹ := by rw [hB]
      _ = (sqRestrict A)⁻¹ := Matrix.one_mul _
  refine ⟨hsq, ?_⟩
  rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp, hsq, Matrix.mul_nonsing_inv _ hdet]

omit [CharZero F] [NeZero m] [NeZero n] in
/-- Uniqueness of `sqRestrict Bᵀ` for any solution `B` of `(7.3.5)` when `n ≤ m`. -/
theorem sqRestrict_transpose_eq_inv_of_one_dkStp (hnm : n ≤ m) (hpi : piDet A ≠ 0)
    {B : Matrix (Fin m) (Fin n) F}
    (hB : dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) A) B = 1) :
    sqRestrict Bᵀ = (sqRestrict Aᵀ)⁻¹ ∧
      dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) B) A = 1 := by
  have hpiT := piDet_transpose_ne_zero_of_ge hnm hpi
  have hdet : IsUnit (sqRestrict Aᵀ).det :=
    isUnit_iff_ne_zero.mpr (by rwa [piDet_def, ite_pos' hnm] at hpiT)
  rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
    sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def] at hB
  have hsq : sqRestrict Bᵀ = (sqRestrict Aᵀ)⁻¹ := by
    calc sqRestrict Bᵀ = (sqRestrict Bᵀ * sqRestrict Aᵀ) * (sqRestrict Aᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = 1 * (sqRestrict Aᵀ)⁻¹ := by rw [hB]
      _ = (sqRestrict Aᵀ)⁻¹ := Matrix.one_mul _
  refine ⟨hsq, ?_⟩
  rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
    sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def,
    hsq, Matrix.mul_nonsing_inv _ hdet]

/-- Square-case uniqueness (`m = n`): `A⁻¹` is the unique `\Pi`-inverse (`Theorem t7.3.4`). -/
theorem existsUnique_piInv_square (B : Matrix (Fin n) (Fin n) F) (hpi : piDet B ≠ 0) :
    ∃! C : Matrix (Fin n) (Fin n) F,
      dkStp (dkStp C B) (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  refine ⟨piInvLeft B, piInvLeft_dkStp_one B le_rfl hpi, fun C hC ↦ ?_⟩
  have hC_sq := (sqRestrict_eq_inv_of_dkStp_one B le_rfl hpi hC).1
  have hL_sq := sqRestrict_piInvLeft_eq_inv B le_rfl hpi
  rw [sqRestrict_square, sqRestrict_square] at hC_sq hL_sq
  exact hC_sq.trans hL_sq.symm

/-- Erratum disproof for uniqueness in `Theorem t7.3.4` (`m < n`): for every `\Pi`-invertible
`A ∈ \mathcal{M}_{m\times n}` with `m < n`, there exist two distinct solutions `B₁ ≠ B₂` to both
`(7.3.5)` and `(7.3.10)`. -/
theorem not_unique_piInvLeft_of_lt (hmn : m < n) (hpi : piDet A ≠ 0) :
    ∃ B₁ B₂ : Matrix (Fin m) (Fin n) F, B₁ ≠ B₂ ∧
      dkStp (dkStp B₁ A) (1 : Matrix (Fin m) (Fin m) F) = 1 ∧
      dkStp (dkStp A B₁) (1 : Matrix (Fin m) (Fin m) F) = 1 ∧
      dkStp (dkStp B₂ A) (1 : Matrix (Fin m) (Fin m) F) = 1 ∧
      dkStp (dkStp A B₂) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  obtain ⟨N, hN_ne, hN_mul⟩ := exists_nonzero_mul_bridgeLeft_eq_zero (F := F) hmn
  let B₁ := piInvLeft A
  let B₂ := piInvLeft A + N
  have hne : B₁ ≠ B₂ := fun heq ↦ hN_ne (by
    have := congrArg (fun M ↦ M - B₁) heq
    simpa [B₁, B₂] using this.symm)
  have hsq : sqRestrict B₂ = sqRestrict B₁ := by
    rw [sqRestrict_def, sqRestrict_def, Matrix.add_mul, hN_mul, add_zero]
  have h1L := piInvLeft_dkStp_one A hmn.le hpi
  have h1R := dkStp_piInvLeft_one A hmn.le hpi
  have h2L : dkStp (dkStp B₂ A) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
    rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp, hsq]
    simpa only [sqRestrict_eq_dkStp_one, sqRestrict_dkStp] using h1L
  have h2R : dkStp (dkStp A B₂) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
    rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp, hsq]
    simpa only [sqRestrict_eq_dkStp_one, sqRestrict_dkStp] using h1R
  exact ⟨B₁, B₂, hne, h1L, h1R, h2L, h2R⟩

/-- Erratum disproof for uniqueness in `Theorem t7.3.4` (`m > n`): for every `\Pi`-invertible
`A ∈ \mathcal{M}_{m\times n}` with `n < m`, there exist two distinct solutions `B₁ ≠ B₂` to both
`(7.3.5)` and `(7.3.10)`. -/
theorem not_unique_piInvRight_of_gt (hnm : n < m) (hpi : piDet A ≠ 0) :
    ∃ B₁ B₂ : Matrix (Fin m) (Fin n) F, B₁ ≠ B₂ ∧
      dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) A) B₁ = 1 ∧
      dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) B₁) A = 1 ∧
      dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) A) B₂ = 1 ∧
      dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) B₂) A = 1 := by
  obtain ⟨N, hN_ne, hN_mul⟩ := exists_nonzero_mul_bridgeLeft_eq_zero (F := F) hnm
  let B₁ := piInvRight A
  let B₂ := piInvRight A + Nᵀ
  have hne : B₁ ≠ B₂ := fun heq ↦ hN_ne (by
    have h0 := congrArg (fun M ↦ (M - B₁)ᵀ) heq
    simpa [B₁, B₂] using h0.symm)
  have hsq : sqRestrict B₂ᵀ = sqRestrict B₁ᵀ := by
    rw [transpose_add, transpose_transpose, sqRestrict_def, sqRestrict_def, Matrix.add_mul,
      hN_mul, add_zero]
  have h1L := one_dkStp_piInvRight A hnm.le hpi
  have h1R := one_dkStp_piInvRight_left A hnm.le hpi
  have h2L : dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) A) B₂ = 1 := by
    rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
      sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def, hsq]
    rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
      sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def] at h1L
    exact h1L
  have h2R : dkStp (dkStp (1 : Matrix (Fin n) (Fin n) F) B₂) A = 1 := by
    rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
      sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def, hsq]
    rw [← transpose_inj, transpose_dkStp, transpose_dkStp, transpose_one,
      sqRestrict_eq_dkStp_one, dkStp_eq_mul_bridgeLeft_mul, ← sqRestrict_def] at h1R
    exact h1R
  exact ⟨B₁, B₂, hne, h1L, h1R, h2L, h2R⟩

/-- Concrete non-uniqueness witness for `A = !![(1 : ℝ), 0]` (`Theorem t7.3.4`):
`B₁ = !![1, 0]` and `B₂ = !![0, 1]` both satisfy `(7.3.5)` and `(7.3.10)`. -/
theorem exists_two_piInv_one_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B₁ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    piDet A = 1 ∧ B₁ ≠ B₂ ∧
      dkStp (dkStp B₁ A) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      dkStp (dkStp A B₁) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      dkStp (dkStp B₂ A) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      dkStp (dkStp A B₂) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  intro A B₁ B₂
  have hpiA : sqRestrict A = 1 := by
    rw [sqRestrict_def, bridgeLeft_two_one_real]; ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hpiB1 : sqRestrict B₁ = 1 := hpiA
  have hpiB2 : sqRestrict B₂ = 1 := by
    rw [sqRestrict_def, bridgeLeft_two_one_real]; ext i j; fin_cases i; fin_cases j
    simp [B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : piDet A = 1 := by
    rw [piDet_def, ite_pos' (by decide : 1 ≤ 2), hpiA, Matrix.det_one]
  have hne : B₁ ≠ B₂ := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [B₁, B₂] at h0
  refine ⟨hd, hne, ?_, ?_, ?_, ?_⟩
  · rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp]; simp [hpiB1, hpiA]
  · rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp]; simp [hpiB1, hpiA]
  · rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp]; simp [hpiB2, hpiA]
  · rw [sqRestrict_eq_dkStp_one, sqRestrict_dkStp]; simp [hpiB2, hpiA]

end PiInvProofs

end PiInverse

/-! ### 4. Π-eigenvalues and `ℂ^∞` Π-eigenvectors (`Def d7.3.7`, `Prop p7.3.8`) -/

section PiEigen

/-- The complex dimension-free Euclidean space
`\mathbb{C}^\infty = \bigcup_{n=1}^\infty \mathbb{C}^n`. -/
abbrev DimFreeVecC : Type := Σ d : ℕ+, Fin d → ℂ

/-- Real-to-complex entrywise embedding `A ↦ A.map (↑)`. -/
def realToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofRealHom

/-- Definitional expansion of `realToComplex`. -/
theorem realToComplex_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    realToComplex A = A.map Complex.ofRealHom := by rfl

/-- Compatibility of `sqRestrict` with `realToComplex`. -/
theorem sqRestrict_realToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    sqRestrict (realToComplex A) = realToComplex (sqRestrict A) := by
  rw [sqRestrict_def, sqRestrict_def, realToComplex_def, realToComplex_def,
    ← map_bridgeLeft Complex.ofRealHom n m, ← Matrix.map_mul]

/-- Compatibility of `piMinMat` with `realToComplex`. -/
theorem piMinMat_realToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    piMinMat (realToComplex A) = realToComplex (piMinMat A) := by
  rw [piMinMat_def, piMinMat_def]
  by_cases hmn : m ≤ n
  · rw [dite_pos' hmn, dite_pos' hmn, sqRestrict_realToComplex]; rfl
  · rw [dite_neg' hmn, dite_neg' hmn, realToComplex_def, ← Matrix.transpose_map,
      ← realToComplex_def, sqRestrict_realToComplex]; rfl

/-- Compatibility of `piCharpoly` with `realToComplex`. -/
theorem piCharpoly_realToComplex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    piCharpoly (realToComplex A) = (piCharpoly A).map Complex.ofRealHom := by
  rw [piCharpoly_def, piCharpoly_def]
  split_ifs
  · rw [sqRestrict_realToComplex, realToComplex_def, Matrix.charpoly_map]
  · rw [realToComplex_def, ← Matrix.transpose_map, ← realToComplex_def, sqRestrict_realToComplex,
      realToComplex_def, Matrix.charpoly_map]

private lemma isEigenvalue_iff_det_of {m n : ℕ} (μ : ℂ) (S₁ : Matrix (Fin m) (Fin m) ℂ)
    (S₂ : Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin (min m n)) (Fin (min m n)) ℂ)
    (hP : P = if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm) S₁
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) S₂) :
    (if m ≤ n then (S₁ - μ • 1).det = 0 else (S₂ - μ • 1).det = 0) ↔ (P - μ • 1).det = 0 := by
  rw [hP]
  by_cases hmn : m ≤ n
  · rw [ite_pos' hmn, dite_pos' hmn, ← reindex_finCongr_one (min_eq_left hmn).symm,
      ← reindex_finCongr_smul (min_eq_left hmn).symm,
      ← reindex_finCongr_sub (min_eq_left hmn).symm, Matrix.det_reindex_self]
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    rw [ite_neg' hmn, dite_neg' hmn, ← reindex_finCongr_one (min_eq_right hnm).symm,
      ← reindex_finCongr_smul (min_eq_right hnm).symm,
      ← reindex_finCongr_sub (min_eq_right hnm).symm, Matrix.det_reindex_self]

private lemma isEigenvalue_iff_of {m n : ℕ} (μ : ℂ) (S₁ : Matrix (Fin m) (Fin m) ℂ)
    (S₂ : Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin (min m n)) (Fin (min m n)) ℂ)
    (hP : P = if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm) S₁
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) S₂) :
    (if m ≤ n then (S₁ - μ • 1).det = 0 else (S₂ - μ • 1).det = 0) ↔
      ∃ v : Fin (min m n) → ℂ, v ≠ 0 ∧ P *ᵥ v = μ • v := by
  rw [isEigenvalue_iff_det_of μ S₁ S₂ P hP, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

private lemma isEigenvector_iff_of {m n : ℕ} [NeZero m] [NeZero n] (μ : ℂ)
    (S₁ : Matrix (Fin m) (Fin m) ℂ) (S₂ : Matrix (Fin n) (Fin n) ℂ)
    (V₁ : ∀ {d : ℕ}, (Fin d → ℂ) → (Fin m → ℂ)) (V₂ : ∀ {d : ℕ}, (Fin d → ℂ) → (Fin n → ℂ))
    (hV₁ : ∀ v : Fin m → ℂ, V₁ v = S₁ *ᵥ v) (hV₂ : ∀ v : Fin n → ℂ, V₂ v = S₂ *ᵥ v)
    (P : Matrix (Fin (min m n)) (Fin (min m n)) ℂ)
    (hP : P = if h : m ≤ n then
        reindex (finCongr (min_eq_left h).symm) (finCongr (min_eq_left h).symm) S₁
      else
        reindex (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm)
          (finCongr (min_eq_right (Nat.le_of_not_ge h)).symm) S₂)
    (x : DimFreeVecC) :
    (x.2 ≠ 0 ∧
      (if m ≤ n then
        (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, V₁ x.2⟩ : DimFreeVecC)
      else
        ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, V₂ x.2⟩) = ⟨x.1, μ • x.2⟩) ↔
    ∃ (hdim : x.1.1 = min m n),
      (x.2 ∘ Fin.cast hdim.symm) ≠ 0 ∧
        P *ᵥ (x.2 ∘ Fin.cast hdim.symm) = μ • (x.2 ∘ Fin.cast hdim.symm) := by
  rcases x with ⟨⟨d, hd⟩, v⟩
  dsimp only at *
  let v0 : Fin d → ℂ := v
  constructor
  · rintro ⟨hv, hact⟩
    by_cases hmn : m ≤ n
    · rw [ite_pos' hmn] at hact
      have hm_eq : m = d := congrArg PNat.val (congrArg Sigma.fst hact)
      have hdim : (⟨d, hd⟩ : ℕ+).1 = min m n := hm_eq.symm ▸ (min_eq_left hmn).symm
      subst hm_eq
      have hvec : V₁ v0 = μ • v0 := eq_of_heq (Sigma.mk.inj hact).2
      rw [hV₁ v0] at hvec
      have hv' : (v ∘ Fin.cast hdim.symm) ≠ 0 := fun h0 ↦ hv (funext fun i ↦
        congrFun h0 ⟨i.1, hdim ▸ i.2⟩)
      have hPm : P = reindex (finCongr (min_eq_left hmn).symm) (finCongr (min_eq_left hmn).symm)
          S₁ := by rw [hP, dite_pos' hmn]
      refine ⟨hdim, hv', ?_⟩
      change P *ᵥ (v0 ∘ Fin.cast (min_eq_left hmn)) = μ • (v0 ∘ Fin.cast (min_eq_left hmn))
      rw [hPm, reindex_finCongr_mulVec, hvec]; rfl
    · rw [ite_neg' hmn] at hact
      have hnm : n ≤ m := Nat.le_of_not_ge hmn
      have hn_eq : n = d := congrArg PNat.val (congrArg Sigma.fst hact)
      have hdim : (⟨d, hd⟩ : ℕ+).1 = min m n := hn_eq.symm ▸ (min_eq_right hnm).symm
      subst hn_eq
      have hvec : V₂ v0 = μ • v0 := eq_of_heq (Sigma.mk.inj hact).2
      rw [hV₂ v0] at hvec
      have hv' : (v ∘ Fin.cast hdim.symm) ≠ 0 := fun h0 ↦ hv (funext fun i ↦
        congrFun h0 ⟨i.1, hdim ▸ i.2⟩)
      have hPn : P = reindex (finCongr (min_eq_right hnm).symm)
          (finCongr (min_eq_right hnm).symm) S₂ := by rw [hP, dite_neg' hmn]
      refine ⟨hdim, hv', ?_⟩
      change P *ᵥ (v0 ∘ Fin.cast (min_eq_right hnm)) = μ • (v0 ∘ Fin.cast (min_eq_right hnm))
      rw [hPn, reindex_finCongr_mulVec, hvec]; rfl
  · rintro ⟨hdim, hv', hmul⟩
    have hv : v ≠ 0 := fun h0 ↦ hv' (by subst h0; rfl)
    refine ⟨hv, ?_⟩
    by_cases hmn : m ≤ n
    · rw [ite_pos' hmn]
      have hm_eq : d = m := hdim.trans (min_eq_left hmn)
      subst hm_eq
      have hPm : P = reindex (finCongr (min_eq_left hmn).symm) (finCongr (min_eq_left hmn).symm)
          S₁ := by rw [hP, dite_pos' hmn]
      change P *ᵥ (v0 ∘ Fin.cast (min_eq_left hmn)) = μ • (v0 ∘ Fin.cast (min_eq_left hmn)) at hmul
      rw [hPm, reindex_finCongr_mulVec] at hmul
      have hvec : S₁ *ᵥ v0 = μ • v0 := funext fun i ↦ by
        simpa using congrFun hmul (Fin.cast (min_eq_left hmn).symm i)
      have hvec' : V₁ v0 = μ • v0 := by rw [hV₁ v0, hvec]
      change (⟨⟨d, _⟩, V₁ v0⟩ : DimFreeVecC) = ⟨⟨d, hd⟩, μ • v0⟩
      rw [hvec']
    · rw [ite_neg' hmn]
      have hnm : n ≤ m := Nat.le_of_not_ge hmn
      have hn_eq : d = n := hdim.trans (min_eq_right hnm)
      subst hn_eq
      have hPn : P = reindex (finCongr (min_eq_right hnm).symm)
          (finCongr (min_eq_right hnm).symm) S₂ := by rw [hP, dite_neg' hmn]
      change P *ᵥ (v0 ∘ Fin.cast (min_eq_right hnm)) = μ • (v0 ∘ Fin.cast (min_eq_right hnm))
        at hmul
      rw [hPn, reindex_finCongr_mulVec] at hmul
      have hvec : S₂ *ᵥ v0 = μ • v0 := funext fun i ↦ by
        simpa using congrFun hmul (Fin.cast (min_eq_right hnm).symm i)
      have hvec' : V₂ v0 = μ • v0 := by rw [hV₂ v0, hvec]
      change (⟨⟨d, _⟩, V₂ v0⟩ : DimFreeVecC) = ⟨⟨d, hd⟩, μ • v0⟩
      rw [hvec']

section LeftEigen
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (μ : ℂ)

/-- `\lambda ∈ \mathbb{C}` is a `\Pi`-eigenvalue of `A` (`Def d7.3.7`(i), eq. `(7.3.12)`). -/
def IsPiEigenvalue : Prop :=
  if m ≤ n then (sqRestrict A - μ • 1).det = 0 else (sqRestrict Aᵀ - μ • 1).det = 0

/-- Definitional expansion of `IsPiEigenvalue`. -/
theorem isPiEigenvalue_def :
    IsPiEigenvalue A μ ↔
      (if m ≤ n then (sqRestrict A - μ • 1).det = 0 else (sqRestrict Aᵀ - μ • 1).det = 0) :=
  Iff.rfl

/-- `x ∈ \mathbb{C}^\infty` is a `\Pi`-eigenvector of `A` w.r.t. `\lambda`
(`Def d7.3.7`(ii), eq. `(7.3.13)`). -/
def IsPiEigenvector [NeZero m] [NeZero n] (x : DimFreeVecC) : Prop :=
  x.2 ≠ 0 ∧
    (if m ≤ n then
      (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, dkStpVec A x.2⟩ : DimFreeVecC)
    else
      ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, dkStpVec Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩

/-- Definitional expansion of `IsPiEigenvector`. -/
theorem isPiEigenvector_def [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsPiEigenvector A μ x ↔
      x.2 ≠ 0 ∧
        (if m ≤ n then
          (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, dkStpVec A x.2⟩ : DimFreeVecC)
        else
          ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, dkStpVec Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩ :=
  Iff.rfl

/-- Determinant characterization `IsPiEigenvalue A μ ↔ (piMinMat A - μ • 1).det = 0`. -/
theorem isPiEigenvalue_iff_det : IsPiEigenvalue A μ ↔ (piMinMat A - μ • 1).det = 0 :=
  isEigenvalue_iff_det_of μ (sqRestrict A) (sqRestrict Aᵀ) (piMinMat A) (piMinMat_def A)

/-- Characteristic-root characterization `IsPiEigenvalue A μ ↔ (piCharpoly A).IsRoot μ`. -/
theorem isPiEigenvalue_iff_isRoot_piCharpoly :
    IsPiEigenvalue A μ ↔ (piCharpoly A).IsRoot μ := by
  rw [isPiEigenvalue_iff_det, Polynomial.IsRoot.def, piCharpoly_eq_charpoly_piMinMat,
    Matrix.eval_charpoly]
  have hsc : Matrix.scalar (Fin (min m n)) μ - piMinMat A = -(piMinMat A - μ • 1) := by
    ext i j; simp [Matrix.scalar, Matrix.diagonal, Matrix.one_apply]
  rw [hsc, Matrix.det_neg, mul_eq_zero]
  simp

/-- Eigenvalue equivalence `Prop p7.3.8`(i): `\lambda` is a `\Pi`-eigenvalue of `A` iff `\lambda`
is an eigenvalue of `\Pi(A)`. -/
theorem isPiEigenvalue_iff :
    IsPiEigenvalue A μ ↔ ∃ v : Fin (min m n) → ℂ, v ≠ 0 ∧ piMinMat A *ᵥ v = μ • v :=
  isEigenvalue_iff_of μ (sqRestrict A) (sqRestrict Aᵀ) (piMinMat A) (piMinMat_def A)

/-- Eigenvector equivalence `Prop p7.3.8`(ii): `x ∈ \mathbb{C}^\infty` is a `\Pi`-eigenvector of
`A` w.r.t. `\lambda` iff `x ∈ \mathbb{C}^{\min(m, n)}` and is an eigenvector of `\Pi(A)` w.r.t.
`\lambda`. -/
theorem isPiEigenvector_iff [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsPiEigenvector A μ x ↔
      ∃ (hdim : x.1.1 = min m n),
        (x.2 ∘ Fin.cast hdim.symm) ≠ 0 ∧
          piMinMat A *ᵥ (x.2 ∘ Fin.cast hdim.symm) = μ • (x.2 ∘ Fin.cast hdim.symm) :=
  isEigenvector_iff_of μ (sqRestrict A) (sqRestrict Aᵀ) (fun v ↦ dkStpVec A v)
    (fun v ↦ dkStpVec Aᵀ v) (fun v ↦ (sqRestrict_mulVec A v).symm)
    (fun v ↦ (sqRestrict_mulVec Aᵀ v).symm) (piMinMat A) (piMinMat_def A) x

/-- Automatic dimension forcing `x.1.1 = min m n` (`Prop p7.3.8`(ii)). -/
theorem isPiEigenvector_dim_eq [NeZero m] [NeZero n] {x : DimFreeVecC}
    (hx : IsPiEigenvector A μ x) : x.1.1 = min m n :=
  ((isPiEigenvector_iff A μ x).mp hx).1

/-- Existence of a `\Pi`-eigenvector iff `\lambda` is a `\Pi`-eigenvalue. -/
theorem isPiEigenvalue_iff_exists_isPiEigenvector [NeZero m] [NeZero n] :
    IsPiEigenvalue A μ ↔ ∃ x : DimFreeVecC, IsPiEigenvector A μ x := by
  rw [isPiEigenvalue_iff]
  constructor
  · rintro ⟨v, hv, hmul⟩
    have hr_pos : 0 < min m n :=
      lt_min (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.pos_of_ne_zero (NeZero.ne n))
    let x : DimFreeVecC := ⟨⟨min m n, hr_pos⟩, v⟩
    refine ⟨x, (isPiEigenvector_iff A μ x).mpr ⟨rfl, ?_, ?_⟩⟩
    · simpa [x] using hv
    · simpa [x] using hmul
  · rintro ⟨x, hx⟩
    obtain ⟨_, hv, hmul⟩ := (isPiEigenvector_iff A μ x).mp hx
    exact ⟨_, hv, hmul⟩

end LeftEigen

section RightAndWeightedEigen
variable {m n : ℕ} (w : WeightFamily ℂ) (A : Matrix (Fin m) (Fin n) ℂ) (μ : ℂ)

/-- `\lambda ∈ \mathbb{C}` is a `\overline{\Pi}`-eigenvalue of `A` (`Remark r7.3.801`). -/
def IsRightPiEigenvalue : Prop :=
  if m ≤ n then (rightSqRestrict A - μ • 1).det = 0 else (rightSqRestrict Aᵀ - μ • 1).det = 0

/-- Definitional expansion of `IsRightPiEigenvalue`. -/
theorem isRightPiEigenvalue_def :
    IsRightPiEigenvalue A μ ↔
      (if m ≤ n then (rightSqRestrict A - μ • 1).det = 0
      else (rightSqRestrict Aᵀ - μ • 1).det = 0) :=
  Iff.rfl

/-- `x ∈ \mathbb{C}^\infty` is a `\overline{\Pi}`-eigenvector of `A` w.r.t. `\lambda`
(`Remark r7.3.801`). -/
def IsRightPiEigenvector [NeZero m] [NeZero n] (x : DimFreeVecC) : Prop :=
  x.2 ≠ 0 ∧
    (if m ≤ n then
      (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, rightDkStpVec A x.2⟩ : DimFreeVecC)
    else
      ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, rightDkStpVec Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩

/-- Definitional expansion of `IsRightPiEigenvector`. -/
theorem isRightPiEigenvector_def [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsRightPiEigenvector A μ x ↔
      x.2 ≠ 0 ∧
        (if m ≤ n then
          (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, rightDkStpVec A x.2⟩ : DimFreeVecC)
        else
          ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, rightDkStpVec Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩ :=
  Iff.rfl

/-- `\lambda ∈ \mathbb{C}` is a `\Pi_w`-eigenvalue of `A` (`Remark r7.3.801`). -/
def IsWeightedPiEigenvalue : Prop :=
  if m ≤ n then (weightedSqRestrict w A - μ • 1).det = 0
  else (weightedSqRestrict w Aᵀ - μ • 1).det = 0

/-- Definitional expansion of `IsWeightedPiEigenvalue`. -/
theorem isWeightedPiEigenvalue_def :
    IsWeightedPiEigenvalue w A μ ↔
      (if m ≤ n then (weightedSqRestrict w A - μ • 1).det = 0
      else (weightedSqRestrict w Aᵀ - μ • 1).det = 0) :=
  Iff.rfl

/-- `x ∈ \mathbb{C}^\infty` is a `\Pi_w`-eigenvector of `A` w.r.t. `\lambda`
(`Remark r7.3.801`). -/
def IsWeightedPiEigenvector [NeZero m] [NeZero n] (x : DimFreeVecC) : Prop :=
  x.2 ≠ 0 ∧
    (if m ≤ n then
      (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, weightedDkStpVec w A x.2⟩ : DimFreeVecC)
    else
      ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, weightedDkStpVec w Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩

/-- Definitional expansion of `IsWeightedPiEigenvector`. -/
theorem isWeightedPiEigenvector_def [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsWeightedPiEigenvector w A μ x ↔
      x.2 ≠ 0 ∧
        (if m ≤ n then
          (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, weightedDkStpVec w A x.2⟩ : DimFreeVecC)
        else
          ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, weightedDkStpVec w Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩ :=
  Iff.rfl

/-- `\lambda ∈ \mathbb{C}` is a `\overline{\Pi}_w`-eigenvalue of `A` (`Remark r7.3.801`). -/
def IsWeightedRightPiEigenvalue : Prop :=
  if m ≤ n then (weightedRightSqRestrict w A - μ • 1).det = 0
  else (weightedRightSqRestrict w Aᵀ - μ • 1).det = 0

/-- Definitional expansion of `IsWeightedRightPiEigenvalue`. -/
theorem isWeightedRightPiEigenvalue_def :
    IsWeightedRightPiEigenvalue w A μ ↔
      (if m ≤ n then (weightedRightSqRestrict w A - μ • 1).det = 0
      else (weightedRightSqRestrict w Aᵀ - μ • 1).det = 0) :=
  Iff.rfl

/-- `x ∈ \mathbb{C}^\infty` is a `\overline{\Pi}_w`-eigenvector of `A` w.r.t. `\lambda`
(`Remark r7.3.801`). -/
def IsWeightedRightPiEigenvector [NeZero m] [NeZero n] (x : DimFreeVecC) : Prop :=
  x.2 ≠ 0 ∧
    (if m ≤ n then
      (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, weightedRightDkStpVec w A x.2⟩ : DimFreeVecC)
    else
      ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, weightedRightDkStpVec w Aᵀ x.2⟩) = ⟨x.1, μ • x.2⟩

/-- Definitional expansion of `IsWeightedRightPiEigenvector`. -/
theorem isWeightedRightPiEigenvector_def [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsWeightedRightPiEigenvector w A μ x ↔
      x.2 ≠ 0 ∧
        (if m ≤ n then
          (⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩, weightedRightDkStpVec w A x.2⟩ : DimFreeVecC)
        else
          ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩, weightedRightDkStpVec w Aᵀ x.2⟩) =
          ⟨x.1, μ • x.2⟩ :=
  Iff.rfl

/-- Right `\overline{\Pi}`-eigenvalue equivalence (`Remark r7.3.801`). -/
theorem isRightPiEigenvalue_iff :
    IsRightPiEigenvalue A μ ↔
      ∃ v : Fin (min m n) → ℂ, v ≠ 0 ∧ rightPiMinMat A *ᵥ v = μ • v :=
  isEigenvalue_iff_of μ (rightSqRestrict A) (rightSqRestrict Aᵀ) (rightPiMinMat A)
    (rightPiMinMat_def A)

/-- Weighted left `\Pi_w`-eigenvalue equivalence (`Remark r7.3.801`). -/
theorem isWeightedPiEigenvalue_iff :
    IsWeightedPiEigenvalue w A μ ↔
      ∃ v : Fin (min m n) → ℂ, v ≠ 0 ∧ weightedPiMinMat w A *ᵥ v = μ • v :=
  isEigenvalue_iff_of μ (weightedSqRestrict w A) (weightedSqRestrict w Aᵀ) (weightedPiMinMat w A)
    (weightedPiMinMat_def w A)

/-- Weighted right `\overline{\Pi}_w`-eigenvalue equivalence (`Remark r7.3.801`). -/
theorem isWeightedRightPiEigenvalue_iff :
    IsWeightedRightPiEigenvalue w A μ ↔
      ∃ v : Fin (min m n) → ℂ, v ≠ 0 ∧ weightedRightPiMinMat w A *ᵥ v = μ • v :=
  isEigenvalue_iff_of μ (weightedRightSqRestrict w A) (weightedRightSqRestrict w Aᵀ)
    (weightedRightPiMinMat w A) (weightedRightPiMinMat_def w A)

/-- Right `\overline{\Pi}`-eigenvector equivalence (`Remark r7.3.801`). -/
theorem isRightPiEigenvector_iff [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsRightPiEigenvector A μ x ↔
      ∃ (hdim : x.1.1 = min m n),
        (x.2 ∘ Fin.cast hdim.symm) ≠ 0 ∧
          rightPiMinMat A *ᵥ (x.2 ∘ Fin.cast hdim.symm) = μ • (x.2 ∘ Fin.cast hdim.symm) :=
  isEigenvector_iff_of μ (rightSqRestrict A) (rightSqRestrict Aᵀ) (fun v ↦ rightDkStpVec A v)
    (fun v ↦ rightDkStpVec Aᵀ v) (fun v ↦ (rightSqRestrict_mulVec A v).symm)
    (fun v ↦ (rightSqRestrict_mulVec Aᵀ v).symm) (rightPiMinMat A) (rightPiMinMat_def A) x

/-- Weighted left `\Pi_w`-eigenvector equivalence (`Remark r7.3.801`). -/
theorem isWeightedPiEigenvector_iff [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsWeightedPiEigenvector w A μ x ↔
      ∃ (hdim : x.1.1 = min m n),
        (x.2 ∘ Fin.cast hdim.symm) ≠ 0 ∧
          weightedPiMinMat w A *ᵥ (x.2 ∘ Fin.cast hdim.symm) =
            μ • (x.2 ∘ Fin.cast hdim.symm) :=
  isEigenvector_iff_of μ (weightedSqRestrict w A) (weightedSqRestrict w Aᵀ)
    (fun v ↦ weightedDkStpVec w A v) (fun v ↦ weightedDkStpVec w Aᵀ v)
    (fun v ↦ (weightedSqRestrict_mulVec w A v).symm)
    (fun v ↦ (weightedSqRestrict_mulVec w Aᵀ v).symm)
    (weightedPiMinMat w A) (weightedPiMinMat_def w A) x

/-- Weighted right `\overline{\Pi}_w`-eigenvector equivalence (`Remark r7.3.801`). -/
theorem isWeightedRightPiEigenvector_iff [NeZero m] [NeZero n] (x : DimFreeVecC) :
    IsWeightedRightPiEigenvector w A μ x ↔
      ∃ (hdim : x.1.1 = min m n),
        (x.2 ∘ Fin.cast hdim.symm) ≠ 0 ∧
          weightedRightPiMinMat w A *ᵥ (x.2 ∘ Fin.cast hdim.symm) =
            μ • (x.2 ∘ Fin.cast hdim.symm) :=
  isEigenvector_iff_of μ (weightedRightSqRestrict w A) (weightedRightSqRestrict w Aᵀ)
    (fun v ↦ weightedRightDkStpVec w A v) (fun v ↦ weightedRightDkStpVec w Aᵀ v)
    (fun v ↦ (weightedRightSqRestrict_mulVec w A v).symm)
    (fun v ↦ (weightedRightSqRestrict_mulVec w Aᵀ v).symm)
    (weightedRightPiMinMat w A) (weightedRightPiMinMat_def w A) x

end RightAndWeightedEigen

end PiEigen

end Papers.arxiv_2305_19794
