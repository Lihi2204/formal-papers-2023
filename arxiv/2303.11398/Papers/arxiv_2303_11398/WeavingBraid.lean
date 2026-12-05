module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LucasLattice
public import PaperLib.KnotTheory.Braid.ThreeStrandJones
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Weaving 3-Braid Links and Jones Polynomials (Sections 1–3)

This module formalizes Sections 1–3 of AlSukaiti–Chbili (`arXiv:2303.11398`):

- `quantumInt`, `weavingStep`, `generalizedWeavingBraid`, `weavingBraid`,
  `generalizedWeavingLink`, `weavingLink`: quantum integers $[m]_s = \sum_{j=0}^{m-1} s^j$,
  generalized weaving 3-braids $b_{n,m} = (\sigma_1^m \sigma_2^{-m})^n$, classical weaving 3-braids
  $b_n = (\sigma_1 \sigma_2^{-1})^n$, and their Markov closures $W(3,n,m)$ and $W(3,n)$.
- `lucasRankPoly_eq_two_mul_pow_mul_chebyshevT`: Chebyshev expression
  $C_n(q) = 2 q^n T_n\!\left(\frac{1 + q + q^2}{2q}\right)$ for the Lucas rank polynomial
  (Proposition 2.1).
- `reducedBurauCol_three_weavingStep`, `weavingBurauKernel`, `weavingBurauKernel_sq`,
  `trace_reducedBurauCol_generalizedWeavingBraid_eq_add_pow`,
  `trace_reducedBurauCol_generalizedWeavingBraid_complex`,
  `trace_reducedBurauCol_weavingBraid_complex`: explicit reduced Burau matrix powers and
  eigenvalue trace formulas (Proposition 3.1 and Corollary 3.2).
- `eval₂_halfExponentCompress_jonesPolynomial_generalizedWeavingLink`: Chebyshev representation of
  the Jones polynomial
  $V_{W(3,n,m)}(s) = -s - s^{-1} + 2 T_n\!\left(\frac{1 + [m]_s^2 s + s^{2m}}{2 s^m}\right)$
  with $s = -t$ (Theorem 3.3).
- `eval₂_halfExponentCompress_jonesPolynomial_weavingLink`, `weavingJonesCoeff`: expansion of
  $V_{W(3,n)}(s) = -s - s^{-1} + s^{-n} C_n(s) = \sum_{k=0}^{2n} a_{n,k} s^{k-n}$ via the Lucas
  rank polynomial $C_n(s)$ and Lucas Whitney numbers $c_{n,k}$ (Corollary 3.4).
- `jonesDeterminant_generalizedWeavingLink`, `abs_jonesDeterminant_generalizedWeavingLink`,
  `jonesDeterminant_weavingLink`, `abs_jonesDeterminant_weavingLink`: evaluations at $t = -1$
  ($s = 1$) and their absolute values yielding $\det(W(3,n,m)) = |V_{W(3,n,m)}(-1)| = L_{m,2n} - 2$
  and $\det(W(3,n)) = |V_{W(3,n)}(-1)| = L_{2n} - 2$ (Corollary 3.5).
- `weaving_lucasWhitneyNumber_zero_right`, `weaving_lucasWhitneyNumber_one_right`,
  `weaving_lucasWhitneyNumber_recurrence`: initial values and four-term recurrence for $c_{n,k}$
  (Proposition 3.6).

## Source correspondence

- Section 1 & Section 2: `quantumInt`, `weavingStep`, `generalizedWeavingBraid`, `weavingBraid`,
  `generalizedWeavingLink`, `weavingLink`.
- Proposition 2.1: `lucasRankPoly_eq_two_mul_pow_mul_chebyshevT`.
- Proposition 3.1:
  `trace_reducedBurauCol_generalizedWeavingBraid_eq_add_pow`,
  `trace_reducedBurauCol_generalizedWeavingBraid_complex`.
- Corollary 3.2: `trace_reducedBurauCol_weavingBraid_complex`.
- Theorem 3.3:
  `eval₂_halfExponentCompress_jonesPolynomial_generalizedWeavingLink`.
- Corollary 3.4:
  `eval₂_halfExponentCompress_jonesPolynomial_weavingLink`, `weavingJonesCoeff`,
  `eval₂_halfExponentCompress_jonesPolynomial_weavingLink_sum`.
- Corollary 3.5:
  `jonesDeterminant_generalizedWeavingLink`, `abs_jonesDeterminant_generalizedWeavingLink`,
  `jonesDeterminant_weavingLink`, `abs_jonesDeterminant_weavingLink`.
- Proposition 3.6:
  `weaving_lucasWhitneyNumber_zero_right`, `weaving_lucasWhitneyNumber_one_right`,
  `weaving_lucasWhitneyNumber_recurrence`.
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti _root_.TauCeti.BraidGroup _root_.TauCeti.KnotTheory _root_.LaurentPolynomial
open scoped Matrix Polynomial

/-! ### 1. Quantum Integers and Generalized Weaving 3-Braids -/

/-- The $s$-analogue quantum integer $[m]_s = \sum_{j=0}^{m-1} s^j$. When $s \ne 1$ in a field,
$[m]_s = \frac{1 - s^m}{1 - s}$. -/
def quantumInt {R : Type*} [CommRing R] (s : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range m, s ^ j

@[simp]
lemma quantumInt_zero {R : Type*} [CommRing R] (s : R) : quantumInt s 0 = 0 := by
  simp [quantumInt]

@[simp]
lemma quantumInt_one {R : Type*} [CommRing R] (s : R) : quantumInt s 1 = 1 := by
  simp [quantumInt]

lemma quantumInt_succ {R : Type*} [CommRing R] (s : R) (m : ℕ) :
    quantumInt s (m + 1) = 1 + s * quantumInt s m := by
  simp only [quantumInt, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
  ring

@[simp]
lemma quantumInt_one_left {R : Type*} [CommRing R] (m : ℕ) :
    quantumInt (1 : R) m = (m : R) := by
  simp [quantumInt]

lemma one_sub_mul_quantumInt {R : Type*} [CommRing R] (s : R) (m : ℕ) :
    (1 - s) * quantumInt s m = 1 - s ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [quantumInt_succ, mul_add, mul_one, ← mul_assoc, mul_comm (1 - s) s, mul_assoc, ih]
    ring

lemma quantumInt_eq_one_sub_div {F : Type*} [Field F] {s : F} (hs : s ≠ 1) (m : ℕ) :
    quantumInt s m = (1 - s ^ m) / (1 - s) := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  exact eq_div_of_mul_eq h1s (by rw [mul_comm, one_sub_mul_quantumInt])

/-- One block $\sigma_1^m \sigma_2^{-m} \in B_3$ of the generalized weaving 3-braid. -/
def weavingStep (m : ℕ) : BraidGroup 3 :=
  (sigma (n := 3) (0 : Fin 2)) ^ m * ((sigma (n := 3) (1 : Fin 2))⁻¹) ^ m

/-- The generalized weaving 3-braid $b_{n,m} = (\sigma_1^m \sigma_2^{-m})^n \in B_3$. -/
def generalizedWeavingBraid (n m : ℕ) : BraidGroup 3 :=
  (weavingStep m) ^ n

lemma generalizedWeavingBraid_def (n m : ℕ) :
    generalizedWeavingBraid n m = (weavingStep m) ^ n := rfl

/-- The classical weaving 3-braid $b_n = (\sigma_1 \sigma_2^{-1})^n \in B_3$. -/
def weavingBraid (n : ℕ) : BraidGroup 3 :=
  generalizedWeavingBraid n 1

lemma weavingBraid_def (n : ℕ) :
    weavingBraid n = generalizedWeavingBraid n 1 := rfl

/-- The generalized weaving 3-braid link $W(3,n,m) = \widehat{b_{n,m}}$. -/
def generalizedWeavingLink (n m : ℕ) : MarkovBraid :=
  ⟨2, generalizedWeavingBraid n m⟩

lemma generalizedWeavingLink_def (n m : ℕ) :
    generalizedWeavingLink n m = ⟨2, generalizedWeavingBraid n m⟩ := rfl

/-- The classical weaving 3-braid link $W(3,n) = \widehat{b_n}$. -/
def weavingLink (n : ℕ) : MarkovBraid :=
  ⟨2, weavingBraid n⟩

lemma weavingLink_def (n : ℕ) :
    weavingLink n = ⟨2, weavingBraid n⟩ := rfl

@[simp]
lemma exponentSum_weavingStep (m : ℕ) :
    Multiplicative.toAdd
      (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (weavingStep m)) = 0 := by
  rw [weavingStep, map_mul, map_pow, map_pow, map_inv,
    BraidGroup.exponentSum_sigma (n := 3) (0 : Fin 2),
    BraidGroup.exponentSum_sigma (n := 3) (1 : Fin 2)]
  simp

@[simp]
lemma exponentSum_generalizedWeavingBraid (n m : ℕ) :
    Multiplicative.toAdd
      (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (generalizedWeavingBraid n m)) = 0 := by
  rw [generalizedWeavingBraid, map_pow, toAdd_pow, exponentSum_weavingStep, nsmul_zero]

@[simp]
lemma exponentSum_weavingBraid (n : ℕ) :
    Multiplicative.toAdd
      (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (weavingBraid n)) = 0 :=
  exponentSum_generalizedWeavingBraid n 1

/-- **Proposition 2.1**: for any field $F$ with
$\mathrm{char}(F) \ne 2$, any $q \in F$ with $q \ne 0$, and any $n \ge 0$,
$$C_n(q) = 2 q^n T_n\!\left(\frac{1 + q + q^2}{2q}\right).$$ -/
theorem lucasRankPoly_eq_two_mul_pow_mul_chebyshevT
    {F : Type*} [Field F] [NeZero (2 : F)] {q : F} (hq : q ≠ 0) (n : ℕ) :
    (lucasRankPoly F n).eval q =
      2 * q ^ n * (Polynomial.Chebyshev.T F (n : ℤ)).eval ((1 + q + q ^ 2) / (2 * q)) :=
  eval_lucasRankPoly_eq_chebyshevT hq n

/-! ### 2. Reduced Burau Matrix Powers and Proposition 3.1 -/

/-- The polynomial $2 \times 2$ matrix kernel
$A_m(s) = \begin{bmatrix} s^{2m} + s[m]_s^2 & -s[m]_s \\ -[m]_s & 1 \end{bmatrix}$
governing the reduced Burau representation of $\sigma_1^m \sigma_2^{-m}$ at $s = -t$. -/
def weavingBurauKernel {R : Type*} [CommRing R] (s : R) (m : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![s ^ (2 * m) + s * quantumInt s m ^ 2, -s * quantumInt s m;
     -quantumInt s m, 1]

lemma trace_weavingBurauKernel {R : Type*} [CommRing R] (s : R) (m : ℕ) :
    Matrix.trace (weavingBurauKernel s m) = 1 + quantumInt s m ^ 2 * s + s ^ (2 * m) := by
  rw [weavingBurauKernel, Matrix.trace_fin_two]
  change (s ^ (2 * m) + s * quantumInt s m ^ 2) + 1 = 1 + quantumInt s m ^ 2 * s + s ^ (2 * m)
  ring

/-- Cayley–Hamilton identity for `weavingBurauKernel s m`:
$A_m(s)^2 = (1 + [m]_s^2 s + s^{2m}) A_m(s) - s^{2m} I_2$. -/
theorem weavingBurauKernel_sq {R : Type*} [CommRing R] (s : R) (m : ℕ) :
    weavingBurauKernel s m ^ 2 =
      (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) • weavingBurauKernel s m -
        (s ^ (2 * m)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq, weavingBurauKernel]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma reducedBurauCol_three_sigma_zero_pow {R : Type*} [CommRing R] (t : Rˣ) (m : ℕ) :
    (reducedBurauCol 3 t (sigma (n := 3) (0 : Fin 2) ^ m) : Matrix (Fin 2) (Fin 2) R) =
      !![(-(t : R)) ^ m, (t : R) * quantumInt (-(t : R)) m; 0, 1] := by
  induction m with
  | zero =>
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  | succ m ih =>
    rw [pow_succ', map_mul, Units.val_mul, ih, coe_reducedBurauCol_sigma,
      reducedBurauColMatrix_three_zero, quantumInt_succ]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']; ring

lemma reducedBurauCol_three_sigma_one_inv_pow {R : Type*} [CommRing R] (t : Rˣ) (m : ℕ) :
    (reducedBurauCol 3 t (((sigma (n := 3) (1 : Fin 2))⁻¹) ^ m) : Matrix (Fin 2) (Fin 2) R) =
      (((-t)⁻¹ ^ m : Rˣ) : R) •
        !![(-(t : R)) ^ m, 0; -quantumInt (-(t : R)) m, 1] := by
  have h1 :
      (reducedBurauCol 3 t ((sigma (n := 3) (1 : Fin 2))⁻¹) : Matrix (Fin 2) (Fin 2) R) =
        (((-t)⁻¹ : Rˣ) : R) • !![-(t : R), 0; -1, 1] := by
    have hmul :
        (reducedBurauCol 3 t ((sigma (n := 3) (1 : Fin 2))⁻¹) : Matrix (Fin 2) (Fin 2) R) *
          (reducedBurauCol 3 t (sigma (n := 3) (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      simp only [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have hunit :
        (reducedBurauCol 3 t (sigma (n := 3) (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) R) *
          ((((-t)⁻¹ : Rˣ) : R) • !![-(t : R), 0; -1, 1]) = 1 := by
      rw [coe_reducedBurauCol_sigma, reducedBurauColMatrix_three_one]
      have hneg_t : (-(t : R)) * (((-t)⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc (reducedBurauCol 3 t ((sigma (n := 3) (1 : Fin 2))⁻¹) : Matrix (Fin 2) (Fin 2) R)
        = _ * 1 := (Matrix.mul_one _).symm
      _ = _ * ((reducedBurauCol 3 t (sigma (n := 3) (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) R) *
            ((((-t)⁻¹ : Rˣ) : R) • !![-(t : R), 0; -1, 1])) := by
          rw [hunit]
      _ = _ := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  induction m with
  | zero =>
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  | succ m ih =>
    have hq_top : quantumInt (-(t : R)) (m + 1) = quantumInt (-(t : R)) m + (-(t : R)) ^ m := by
      simp [quantumInt, Finset.sum_range_succ]
    rw [pow_succ', map_mul, Units.val_mul, ih, h1, smul_mul_smul_comm, pow_succ', Units.val_mul,
      hq_top]
    congr 1
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ'] <;>
      ring

lemma reducedBurauCol_three_weavingStep {R : Type*} [CommRing R] (t : Rˣ) (m : ℕ) :
    (reducedBurauCol 3 t (weavingStep m) : Matrix (Fin 2) (Fin 2) R) =
      (((-t)⁻¹ ^ m : Rˣ) : R) • weavingBurauKernel (-(t : R)) m := by
  rw [weavingStep, map_mul, Units.val_mul, reducedBurauCol_three_sigma_zero_pow,
    reducedBurauCol_three_sigma_one_inv_pow, mul_smul_comm]
  congr 1
  rw [weavingBurauKernel]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, two_mul, pow_add]; ring

lemma reducedBurauCol_three_generalizedWeavingBraid {R : Type*} [CommRing R] (t : Rˣ)
    (n m : ℕ) :
    (reducedBurauCol 3 t (generalizedWeavingBraid n m) : Matrix (Fin 2) (Fin 2) R) =
      (((-t)⁻¹ ^ (n * m) : Rˣ) : R) • weavingBurauKernel (-(t : R)) m ^ n := by
  rw [generalizedWeavingBraid, map_pow, Units.val_pow_eq_pow_val,
    reducedBurauCol_three_weavingStep, smul_pow, Units.val_pow_eq_pow_val, ← pow_mul,
    mul_comm m n, Units.val_pow_eq_pow_val]

lemma trace_weavingBurauKernel_pow_recurrence {R : Type*} [CommRing R] (s : R) (m n : ℕ) :
    Matrix.trace (weavingBurauKernel s m ^ (n + 2)) =
      (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) *
          Matrix.trace (weavingBurauKernel s m ^ (n + 1)) -
        s ^ (2 * m) * Matrix.trace (weavingBurauKernel s m ^ n) := by
  have hpow :
      weavingBurauKernel s m ^ (n + 2) =
        (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) • weavingBurauKernel s m ^ (n + 1) -
          (s ^ (2 * m)) • weavingBurauKernel s m ^ n := by
    calc weavingBurauKernel s m ^ (n + 2)
        = weavingBurauKernel s m ^ n * weavingBurauKernel s m ^ 2 := by rw [← pow_add]
      _ = weavingBurauKernel s m ^ n *
            ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) • weavingBurauKernel s m -
              (s ^ (2 * m)) • (1 : Matrix (Fin 2) (Fin 2) R)) := by
          rw [weavingBurauKernel_sq]
      _ = (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) •
            (weavingBurauKernel s m ^ n * weavingBurauKernel s m) -
            (s ^ (2 * m)) • weavingBurauKernel s m ^ n := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      _ = (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) • weavingBurauKernel s m ^ (n + 1) -
            (s ^ (2 * m)) • weavingBurauKernel s m ^ n := by
          rw [← pow_succ]
  rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- **Proposition 3.1 (algebraic form)**: over any field $F$ with $\mathrm{char}(F) \ne 2$, if
$\lambda_{1,m}, \lambda_{2,m} \in F$ are the two roots of
$\lambda^2 - 2(1 + [m]_s^2 s + s^{2m})\lambda + 4 s^{2m} = 0$ at $s = -t$, then
$$\mathrm{tr}\bigl(\overline{\beta}_3(t)(b_{n,m})\bigr)
  = 2^{-n} s^{-nm} (\lambda_{1,m}^n + \lambda_{2,m}^n).$$ -/
theorem trace_reducedBurauCol_generalizedWeavingBraid_eq_add_pow
    {F : Type*} [Field F] [NeZero (2 : F)] (t : Fˣ) (n m : ℕ)
    {lam1 lam2 : F}
    (hsum : lam1 + lam2 =
      2 * (1 + quantumInt (-(t : F)) m ^ 2 * (-(t : F)) + (-(t : F)) ^ (2 * m)))
    (hprod : lam1 * lam2 = 4 * (-(t : F)) ^ (2 * m)) :
    Matrix.trace
        (reducedBurauCol 3 t (generalizedWeavingBraid n m) : Matrix (Fin 2) (Fin 2) F) =
      (2 : F)⁻¹ ^ n * ((((-t)⁻¹ ^ m : Fˣ) : F) ^ n) * (lam1 ^ n + lam2 ^ n) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  rw [reducedBurauCol_three_generalizedWeavingBraid, Matrix.trace_smul, smul_eq_mul,
    mul_comm n m, pow_mul, Units.val_pow_eq_pow_val]
  set s : F := -(t : F)
  have hkernel :
      Matrix.trace (weavingBurauKernel s m ^ n) = (2 : F)⁻¹ ^ n * (lam1 ^ n + lam2 ^ n) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, one_mul]
      ring
    | one =>
      simp only [pow_one, trace_weavingBurauKernel, hsum]
      field_simp [h2]
    | more k ih0 ih1 =>
      rw [trace_weavingBurauKernel_pow_recurrence, ih0, ih1]
      have htau :
          1 + quantumInt s m ^ 2 * s + s ^ (2 * m) = (lam1 + lam2) / 2 := by
        rw [hsum]
        field_simp [h2]
      have hdelta : s ^ (2 * m) = (lam1 * lam2) / 4 := by
        rw [hprod]
        field_simp [h4]
      rw [htau, hdelta]
      simp only [pow_succ']
      field_simp [h2, h4]
      ring
  rw [hkernel]
  ring

/-- First complex characteristic root $\lambda_{1,m}(s)$ in Proposition 3.1. -/
noncomputable def weavingEigenvalue₁ (s : ℂ) (m : ℕ) : ℂ :=
  (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) +
    Complex.sqrt ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) ^ 2 - 4 * s ^ (2 * m))

/-- Second complex characteristic root $\lambda_{2,m}(s)$ in Proposition 3.1. -/
noncomputable def weavingEigenvalue₂ (s : ℂ) (m : ℕ) : ℂ :=
  (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) -
    Complex.sqrt ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) ^ 2 - 4 * s ^ (2 * m))

/-- **Proposition 3.1**: for any $t \in \mathbb{C}^\times$ and $s = -t$,
$$\mathrm{tr}\bigl(\overline{\beta}_3(t)(b_{n,m})\bigr)
  = 2^{-n} s^{-nm} (\lambda_{1,m}(s)^n + \lambda_{2,m}(s)^n).$$ -/
theorem trace_reducedBurauCol_generalizedWeavingBraid_complex (t : ℂˣ) (n m : ℕ) :
    Matrix.trace
        (reducedBurauCol 3 t (generalizedWeavingBraid n m) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ)⁻¹ ^ n * ((((-t)⁻¹ ^ m : ℂˣ) : ℂ) ^ n) *
        (weavingEigenvalue₁ (-(t : ℂ)) m ^ n + weavingEigenvalue₂ (-(t : ℂ)) m ^ n) := by
  refine trace_reducedBurauCol_generalizedWeavingBraid_eq_add_pow t n m ?_ ?_
  · simp only [weavingEigenvalue₁, weavingEigenvalue₂]
    ring
  · set s : ℂ := -(t : ℂ)
    set b : ℂ := 1 + quantumInt s m ^ 2 * s + s ^ (2 * m)
    set d : ℂ := Complex.sqrt (b ^ 2 - 4 * s ^ (2 * m))
    have hd : d ^ 2 = b ^ 2 - 4 * s ^ (2 * m) := by
      dsimp only [d, Complex.sqrt]
      by_cases hz : b ^ 2 - 4 * s ^ (2 * m) = 0
      · simp [hz]
      · rw [sq, ← Complex.cpow_add _ _ hz]
        norm_num
    calc (b + d) * (b - d) = b ^ 2 - d ^ 2 := by ring
      _ = 4 * s ^ (2 * m) := by rw [hd]; ring

/-- **Corollary 3.2**: specializing $m = 1$ gives
$\mathrm{tr}(\overline{\beta}_3(t)(b_n)) = 2^{-n} s^{-n} (\lambda_{1,1}(s)^n + \lambda_{2,1}(s)^n)$
with $s = -t$. -/
theorem trace_reducedBurauCol_weavingBraid_complex (t : ℂˣ) (n : ℕ) :
    Matrix.trace (reducedBurauCol 3 t (weavingBraid n) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ)⁻¹ ^ n * ((((-t)⁻¹ : ℂˣ) : ℂ) ^ n) *
        (weavingEigenvalue₁ (-(t : ℂ)) 1 ^ n + weavingEigenvalue₂ (-(t : ℂ)) 1 ^ n) := by
  simpa [weavingBraid] using trace_reducedBurauCol_generalizedWeavingBraid_complex t n 1

/-! ### 3. Jones Polynomial of $W(3,n,m)$, Lucas Rank Polynomial, and Determinants -/

lemma trace_reducedBurauCol_generalizedWeavingBraid_eq_chebyshevT
    {F : Type*} [Field F] [NeZero (2 : F)] (t : Fˣ) (n m : ℕ) :
    Matrix.trace
        (reducedBurauCol 3 t (generalizedWeavingBraid n m) : Matrix (Fin 2) (Fin 2) F) =
      2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval
        ((1 + quantumInt (-(t : F)) m ^ 2 * (-(t : F)) + (-(t : F)) ^ (2 * m)) /
          (2 * (-(t : F)) ^ m)) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  set s : F := -(t : F)
  have hs : s ≠ 0 := neg_ne_zero.mpr t.ne_zero
  have hsm : s ^ m ≠ 0 := pow_ne_zero m hs
  have h2sm : 2 * s ^ m ≠ 0 := mul_ne_zero h2 hsm
  have hinv_sm : (((-t)⁻¹ ^ m : Fˣ) : F) * s ^ m = 1 := by
    calc (((-t)⁻¹ ^ m : Fˣ) : F) * s ^ m
        = ((((-t)⁻¹ : Fˣ) : F) * (-(t : F))) ^ m := by
          rw [Units.val_pow_eq_pow_val, ← mul_pow]
      _ = 1 := by
          have h := (-t).inv_mul
          simp only [Units.val_neg] at h
          rw [h, one_pow]
  rw [reducedBurauCol_three_generalizedWeavingBraid, Matrix.trace_smul, smul_eq_mul]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [pow_one, one_mul, trace_weavingBurauKernel]
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    calc (((-t)⁻¹ ^ m : Fˣ) : F) * (1 + quantumInt s m ^ 2 * s + s ^ (2 * m))
        = (((-t)⁻¹ ^ m : Fˣ) : F) * (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) *
            ((2 * s ^ m) / (2 * s ^ m)) := by rw [div_self h2sm, mul_one]
      _ = 2 * ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) / (2 * s ^ m)) *
            ((((-t)⁻¹ ^ m : Fˣ) : F) * s ^ m) := by ring
      _ = 2 * ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) / (2 * s ^ m)) := by
          rw [hinv_sm, mul_one]
  | more k ih0 ih1 =>
    rw [trace_weavingBurauKernel_pow_recurrence, mul_sub]
    have hstep1 :
        (((-t)⁻¹ ^ ((k + 2) * m) : Fˣ) : F) *
            ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) *
              Matrix.trace (weavingBurauKernel s m ^ (k + 1))) =
          ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) * (((-t)⁻¹ ^ m : Fˣ) : F)) *
            ((((-t)⁻¹ ^ ((k + 1) * m) : Fˣ) : F) *
              Matrix.trace (weavingBurauKernel s m ^ (k + 1))) := by
      rw [show (k + 2) * m = m + (k + 1) * m by ring, pow_add, Units.val_mul]
      ring
    have hstep0 :
        (((-t)⁻¹ ^ ((k + 2) * m) : Fˣ) : F) *
            (s ^ (2 * m) * Matrix.trace (weavingBurauKernel s m ^ k)) =
          ((((-t)⁻¹ ^ m : Fˣ) : F) * s ^ m) ^ 2 *
            ((((-t)⁻¹ ^ (k * m) : Fˣ) : F) * Matrix.trace (weavingBurauKernel s m ^ k)) := by
      rw [show (k + 2) * m = 2 * m + k * m by ring, pow_add, Units.val_mul, pow_mul',
        Units.val_pow_eq_pow_val, pow_mul']
      ring
    rw [hstep1, hstep0, ih1, ih0, hinv_sm, one_pow, one_mul]
    have hx :
        (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) * (((-t)⁻¹ ^ m : Fˣ) : F) =
          2 * ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) / (2 * s ^ m)) := by
      calc (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) * (((-t)⁻¹ ^ m : Fˣ) : F)
          = (1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) * (((-t)⁻¹ ^ m : Fˣ) : F) *
              ((2 * s ^ m) / (2 * s ^ m)) := by rw [div_self h2sm, mul_one]
        _ = 2 * ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) / (2 * s ^ m)) *
              ((((-t)⁻¹ ^ m : Fˣ) : F) * s ^ m) := by ring
        _ = 2 * ((1 + quantumInt s m ^ 2 * s + s ^ (2 * m)) / (2 * s ^ m)) := by
            rw [hinv_sm, mul_one]
    rw [hx]
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast, hcast1, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

/-- **Theorem 3.3**: over any field $F$ with $\mathrm{char}(F) \ne 2$,
for any $t \in F^\times$ with $s = -t$, the compressed Jones polynomial of the generalized weaving
link $W(3,n,m)$ satisfies
$$V_{W(3,n,m)}(s) = -s - s^{-1} + 2 T_n\!\left(\frac{1 + [m]_s^2 s + s^{2m}}{2 s^m}\right).$$ -/
theorem eval₂_halfExponentCompress_jonesPolynomial_generalizedWeavingLink
    {F : Type*} [Field F] [NeZero (2 : F)] (t : Fˣ) (n m : ℕ) :
    eval₂ (Int.castRingHom F) t
        (halfExponentCompress (generalizedWeavingLink n m).jonesPolynomial) =
      -(-(t : F)) - (-(t : F))⁻¹ +
        2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval
          ((1 + quantumInt (-(t : F)) m ^ 2 * (-(t : F)) + (-(t : F)) ^ (2 * m)) /
            (2 * (-(t : F)) ^ m)) := by
  rw [generalizedWeavingLink,
    PaperLib.MarkovBraid.eval₂_halfExponentCompress_jonesPolynomial_threeStrand_of_exponentSum_eq t
      (generalizedWeavingBraid n m) (k := 0) (exponentSum_generalizedWeavingBraid n m),
    zpow_zero, Units.val_one, one_mul,
    trace_reducedBurauCol_generalizedWeavingBraid_eq_chebyshevT]
  have hinv : ((t⁻¹ : Fˣ) : F) = -(-(t : F))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, neg_inv, neg_neg]
  rw [hinv]
  ring

/-- **Corollary 3.4 (rank-polynomial form)**: for the classical weaving link
$W(3,n)$, setting $s = -t$,
$$V_{W(3,n)}(s) = -s - s^{-1} + s^{-n} C_n(s).$$ -/
theorem eval₂_halfExponentCompress_jonesPolynomial_weavingLink
    {F : Type*} [Field F] [NeZero (2 : F)] (t : Fˣ) (n : ℕ) :
    eval₂ (Int.castRingHom F) t
        (halfExponentCompress (weavingLink n).jonesPolynomial) =
      -(-(t : F)) - (-(t : F))⁻¹ + (-(t : F))⁻¹ ^ n * (lucasRankPoly F n).eval (-(t : F)) := by
  have hw : weavingLink n = generalizedWeavingLink n 1 := rfl
  rw [hw, eval₂_halfExponentCompress_jonesPolynomial_generalizedWeavingLink]
  simp only [quantumInt_one, one_pow, one_mul, pow_one, mul_one]
  set s : F := -(t : F)
  have hs : s ≠ 0 := neg_ne_zero.mpr t.ne_zero
  rw [eval_lucasRankPoly_eq_chebyshevT hs n]
  have hsn : s⁻¹ ^ n * s ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
  calc -s - s⁻¹ + 2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))
      = -s - s⁻¹ + (s⁻¹ ^ n * s ^ n) *
          (2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
        rw [hsn, one_mul]
    _ = -s - s⁻¹ + s⁻¹ ^ n * (2 * s ^ n *
          (Polynomial.Chebyshev.T F (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by ring

/-- The Laurent-polynomial coefficients $a_{n,k}$ of
$V_{W(3,n)}(s) = \sum_{k=0}^{2n} a_{n,k} s^{k-n}$ in Corollary 3.4:
$a_{n,k} = c_{n,k}$ if $|k - n| \ne 1$ and $a_{n,k} = c_{n,k} - 1$ if $|k - n| = 1$. -/
noncomputable def weavingJonesCoeff (n k : ℕ) : ℤ :=
  if Int.natAbs ((k : ℤ) - (n : ℤ)) = 1 then
    (lucasWhitneyNumber n k : ℤ) - 1
  else
    (lucasWhitneyNumber n k : ℤ)

/-- **Corollary 3.4 (coefficient expansion)**: for every $n \ge 1$ and
$s = -t \in F^\times$,
$$V_{W(3,n)}(s) = \sum_{k=0}^{2n} a_{n,k} s^{k-n}.$$ -/
theorem eval₂_halfExponentCompress_jonesPolynomial_weavingLink_sum
    {F : Type*} [Field F] [NeZero (2 : F)] (t : Fˣ) {n : ℕ} (hn : 1 ≤ n) :
    eval₂ (Int.castRingHom F) t
        (halfExponentCompress (weavingLink n).jonesPolynomial) =
      ∑ k ∈ Finset.range (2 * n + 1),
        (weavingJonesCoeff n k : F) * (-(t : F)) ^ ((k : ℤ) - (n : ℤ)) := by
  have heval_sum (s : F) (S : Finset ℕ) (f : ℕ → F[X]) :
      (∑ k ∈ S, f k).eval s = ∑ k ∈ S, (f k).eval s := by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert a s' ha ih => simp [Finset.sum_insert ha, ih]
  rw [eval₂_halfExponentCompress_jonesPolynomial_weavingLink, lucasRankPoly_def,
    heval_sum, Finset.mul_sum]
  set s : F := -(t : F)
  have hs : s ≠ 0 := neg_ne_zero.mpr t.ne_zero
  have h1 : n - 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have h2 : n + 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hne : n - 1 ≠ n + 1 := by omega
  have hsplit :
      (∑ k ∈ Finset.range (2 * n + 1), (weavingJonesCoeff n k : F) * s ^ ((k : ℤ) - (n : ℤ))) =
        (∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : F) * s ^ ((k : ℤ) - (n : ℤ))) -
          s ^ (((n - 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (((n + 1 : ℕ) : ℤ) - (n : ℤ)) := by
    have hdiff :
        (∑ k ∈ Finset.range (2 * n + 1),
          ((weavingJonesCoeff n k : F) - (lucasWhitneyNumber n k : F)) *
            s ^ ((k : ℤ) - (n : ℤ))) =
          -s ^ (((n - 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (((n + 1 : ℕ) : ℤ) - (n : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ h1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)]
      have hzero :
          (∑ k ∈ (Finset.range (2 * n + 1) \ {n - 1}) \ {n + 1},
            ((weavingJonesCoeff n k : F) - (lucasWhitneyNumber n k : F)) *
              s ^ ((k : ℤ) - (n : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk
        have hnot1 : Int.natAbs ((k : ℤ) - (n : ℤ)) ≠ 1 := by omega
        simp [weavingJonesCoeff, hnot1]
      have ha1 : Int.natAbs (((n - 1 : ℕ) : ℤ) - (n : ℤ)) = 1 := by omega
      simp only [Finset.sdiff_singleton_eq_erase] at hzero
      rw [hzero, add_zero]
      simp [weavingJonesCoeff, ha1]
      ring
    simp only [sub_mul, Finset.sum_sub_distrib] at hdiff
    linear_combination hdiff
  rw [hsplit]
  have hsum_eq :
      (∑ k ∈ Finset.range (2 * n + 1),
        s⁻¹ ^ n * (((lucasWhitneyNumber n k : F[X]) * Polynomial.X ^ k).eval s)) =
      ∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : F) * s ^ ((k : ℤ) - (n : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X]
    rw [inv_pow, ← zpow_natCast s n, ← zpow_neg, ← zpow_natCast s k, sub_eq_add_neg, zpow_add₀ hs]
    ring
  rw [hsum_eq]
  have hp1 : s ^ (((n - 1 : ℕ) : ℤ) - (n : ℤ)) = s⁻¹ := by
    have he : (((n - 1 : ℕ) : ℤ) - (n : ℤ)) = -1 := by omega
    rw [he, zpow_neg_one]
  have hp2 : s ^ (((n + 1 : ℕ) : ℤ) - (n : ℤ)) = s := by
    have he : (((n + 1 : ℕ) : ℤ) - (n : ℤ)) = 1 := by omega
    rw [he, zpow_one]
  rw [hp1, hp2]
  ring

lemma two_mul_chebyshevT_two_add_sq_div_two {F : Type*} [Field F] [NeZero (2 : F)]
    (m : ℕ) (n : ℕ) :
    2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval ((2 + (m : F) ^ 2) / 2) =
      LinearRecurrence.lucasV (m : F) (-1) (2 * n) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [LinearRecurrence.lucasV_zero]
  | one =>
    rw [mul_one, LinearRecurrence.lucasV_add_two _ _ 0, LinearRecurrence.lucasV_one,
      LinearRecurrence.lucasV_zero]
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    field_simp [h2]
    ring
  | more k ih0 ih1 =>
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hmul :
        2 * (2 * ((2 + (m : F) ^ 2) / 2) *
          (Polynomial.Chebyshev.T F ((k : ℤ) + 1)).eval ((2 + (m : F) ^ 2) / 2) -
          (Polynomial.Chebyshev.T F (k : ℤ)).eval ((2 + (m : F) ^ 2) / 2)) =
        (2 + (m : F) ^ 2) *
          (2 * (Polynomial.Chebyshev.T F ((k : ℤ) + 1)).eval ((2 + (m : F) ^ 2) / 2)) -
        2 * (Polynomial.Chebyshev.T F (k : ℤ)).eval ((2 + (m : F) ^ 2) / 2) := by
      field_simp [h2]
    rw [hmul, ← hcast1, ih1, ih0]
    have h2k : 2 * (k + 2) = 2 * k + 4 := by ring
    have h2k1 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2k, h2k1,
      LinearRecurrence.lucasV_add_two (m : F) (-1) (2 * k + 2),
      LinearRecurrence.lucasV_add_two (m : F) (-1) (2 * k + 1),
      LinearRecurrence.lucasV_add_two (m : F) (-1) (2 * k)]
    ring

/-- **Corollary 3.5 (generalized weaving determinant)**: evaluating
$V_{W(3,n,m)}(t)$ at $t = -1$ ($s = 1$) gives
$$V_{W(3,n,m)}(-1) = L_{m,2n} - 2,$$
where $L_{m,k}$ is the $m$-Lucas sequence ($L_{m,0} = 2$, $L_{m,1} = m$,
$L_{m,k} = m L_{m,k-1} + L_{m,k-2}$). Here $L_{m,1} = m$ matches the Binet formula in the proof
of Corollary 3.5 (line 361 of `Weavingknotsarxiv.tex`; see `README.md` under
`## Formalization Notes` and `Errata.lean` for line 349's $L_1 = 1$ initial value). -/
theorem jonesDeterminant_generalizedWeavingLink (n m : ℕ) :
    eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (generalizedWeavingLink n m).jonesPolynomial) =
      (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) - 2 := by
  rw [eval₂_halfExponentCompress_jonesPolynomial_generalizedWeavingLink (-1 : ℚˣ) n m]
  simp only [Units.val_neg, Units.val_one, neg_neg, inv_one, one_pow, mul_one, quantumInt_one_left]
  have hnum : (1 + (m : ℚ) ^ 2 + 1) / 2 = (2 + (m : ℚ) ^ 2) / 2 := by ring
  rw [hnum, two_mul_chebyshevT_two_add_sq_div_two]
  have hcast :
      LinearRecurrence.lucasV (m : ℚ) (-1) (2 * n) =
        (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) := by
    induction 2 * n using Nat.twoStepInduction with
    | zero => simp [LinearRecurrence.lucasV_zero]
    | one => simp [LinearRecurrence.lucasV_one]
    | more k ih0 ih1 =>
      rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two]
      push_cast
      rw [ih0, ih1]
  rw [hcast]
  ring

private lemma two_le_lucasV_two_mul (m n : ℕ) :
    (2 : ℤ) ≤ LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) := by
  have hnonneg : ∀ k : ℕ, (0 : ℤ) ≤ LinearRecurrence.lucasV (m : ℤ) (-1) k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [LinearRecurrence.lucasV_zero]
    | one => simp [LinearRecurrence.lucasV_one]
    | more k ih0 ih1 =>
      rw [LinearRecurrence.lucasV_add_two, neg_one_mul, sub_neg_eq_add]
      have hm : (0 : ℤ) ≤ (m : ℤ) * LinearRecurrence.lucasV (m : ℤ) (-1) (k + 1) :=
        mul_nonneg (Int.natCast_nonneg m) ih1
      omega
  induction n with
  | zero => simp [LinearRecurrence.lucasV_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring,
      LinearRecurrence.lucasV_add_two, neg_one_mul, sub_neg_eq_add]
    have hm : (0 : ℤ) ≤ (m : ℤ) * LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n + 1) :=
      mul_nonneg (Int.natCast_nonneg m) (hnonneg (2 * n + 1))
    omega

/-- **Corollary 3.5 (generalized weaving determinant)**: taking absolute
values at $t = -1$ ($s = 1$) gives
$$\det(W(3,n,m)) = |V_{W(3,n,m)}(-1)| = L_{m,2n} - 2.$$ -/
theorem abs_jonesDeterminant_generalizedWeavingLink (n m : ℕ) :
    |eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (generalizedWeavingLink n m).jonesPolynomial)| =
      (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) - 2 := by
  rw [jonesDeterminant_generalizedWeavingLink]
  have hcast :
      ((LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℤ) : ℚ) =
        (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) := by
    induction 2 * n using Nat.twoStepInduction with
    | zero => simp [LinearRecurrence.lucasV_zero]
    | one => simp [LinearRecurrence.lucasV_one]
    | more k ih0 ih1 =>
      rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one, ih0, ih1]
  have hle : (2 : ℚ) ≤ (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) := by
    rw [← hcast]
    simpa only [Int.cast_ofNat] using (Int.cast_le (R := ℚ)).mpr (two_le_lucasV_two_mul m n)
  exact abs_of_nonneg (sub_nonneg.mpr hle)

/-- **Corollary 3.5 (classical weaving determinant)**: evaluating
$V_{W(3,n)}(t)$ at $t = -1$ gives
$$V_{W(3,n)}(-1) = L_{2n} - 2,$$
where $L_k = \mathrm{Nat.lucas}\,k$ is the classical Lucas sequence. -/
theorem jonesDeterminant_weavingLink (n : ℕ) :
    eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (weavingLink n).jonesPolynomial) =
      (Nat.lucas (2 * n) : ℚ) - 2 := by
  have hw : weavingLink n = generalizedWeavingLink n 1 := rfl
  rw [hw, jonesDeterminant_generalizedWeavingLink]
  have hlucas :
      (LinearRecurrence.lucasV ((1 : ℕ) : ℤ) (-1) (2 * n) : ℚ) = (Nat.lucas (2 * n) : ℚ) := by
    induction 2 * n using Nat.twoStepInduction with
    | zero => simp [LinearRecurrence.lucasV_zero, Nat.lucas_zero]
    | one => simp [LinearRecurrence.lucasV_one, Nat.lucas_one]
    | more k ih0 ih1 =>
      rw [LinearRecurrence.lucasV_add_two]
      push_cast at ih0 ih1 ⊢
      rw [ih0, ih1, Nat.lucas_add_two]
      push_cast
      ring
  rw [hlucas]

/-- **Corollary 3.5 (classical weaving determinant)**: taking absolute
values at $t = -1$ gives
$$\det(W(3,n)) = |V_{W(3,n)}(-1)| = L_{2n} - 2.$$ -/
theorem abs_jonesDeterminant_weavingLink (n : ℕ) :
    |eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (weavingLink n).jonesPolynomial)| =
      (Nat.lucas (2 * n) : ℚ) - 2 := by
  rw [jonesDeterminant_weavingLink]
  have hle : (2 : ℕ) ≤ Nat.lucas (2 * n) := by
    induction n with
    | zero => simp [Nat.lucas_zero]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.lucas_add_two]
      omega
  have hleQ : (2 : ℚ) ≤ (Nat.lucas (2 * n) : ℚ) := by exact_mod_cast hle
  exact abs_of_nonneg (sub_nonneg.mpr hleQ)

/-! ### 4. Proposition 3.6: Recurrence for Lucas Whitney Numbers -/

/-- **Proposition 3.6(1)**: $c_{n,0} = 1$ for all $n \ge 1$. -/
theorem weaving_lucasWhitneyNumber_zero_right {n : ℕ} (hn : 1 ≤ n) :
    lucasWhitneyNumber n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lucasWhitneyNumber_zero_right m

/-- **Proposition 3.6(2)**: $c_{n,1} = n = c_{n-1,1} + c_{n-1,0}$ for all
$n \ge 2$. -/
theorem weaving_lucasWhitneyNumber_one_right {n : ℕ} (hn : 2 ≤ n) :
    lucasWhitneyNumber n 1 = n ∧
      lucasWhitneyNumber n 1 = lucasWhitneyNumber (n - 1) 1 + lucasWhitneyNumber (n - 1) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega]
  exact ⟨lucasWhitneyNumber_one_right (m + 1), by simp⟩

/-- **Proposition 3.6(3)**: for all $n \ge 2$ and $k \ge 2$,
$$c_{n,k} = c_{n-1,k} + c_{n-1,k-1} + c_{n-1,k-2} - c_{n-2,k-2}.$$ -/
theorem weaving_lucasWhitneyNumber_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    lucasWhitneyNumber n k =
      lucasWhitneyNumber (n - 1) k + lucasWhitneyNumber (n - 1) (k - 1) +
        lucasWhitneyNumber (n - 1) (k - 2) - lucasWhitneyNumber (n - 2) (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := lucasWhitneyNumber_add_two_add_two m j
  rw [show m + 2 - 1 = m + 1 by omega, show j + 2 - 1 = j + 1 by omega,
    show j + 2 - 2 = j by omega, show m + 2 - 2 = m by omega]
  omega

end Papers.arxiv_2303_11398
