/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Prime-Power Sublattice Polynomials, Co-cyclic Arithmetic Functions, and Asymptotics

This module develops the arithmetic, polynomial, and analytic infrastructure underlying Shikui
Shang's treatment of sublattice counting and co-cyclic sublattices (`arXiv:2310.12519`):

1. **Prime-power sublattice counts and Gaussian $q$-binomial identities**: defines
   `ZLattice.primePowerSublatticeCount` via Baake's tuple-sum formula, establishes its boundary
   values and $q$-Pascal recurrence, identifies it with `QAnalogue.qBinom`, and deduces the two
   Zong–Gruber denominator-cleared and rational product formulas.
2. **Leading-term polynomial comparison and prime-power co-cyclic dominance**: computes the degree
   and two leading coefficients of `QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)` and of
   `ZLattice.cocyclicPrimePowPoly n r`, proving that the co-cyclic prime-power ratio tends to `1`
   as $p \to \infty$.
3. **Co-cyclic arithmetic functions and Nguyen–Shparlinski Euler product asymptotic**: defines
   `ArithmeticFunction.cocyclicCountArith` and `ArithmeticFunction.cocyclicDirichletCorrection`,
   proves the radical-and-divisor-sum formula and the Dirichlet convolution identity
   `pow (n - 1) * cocyclicDirichletCorrection n = cocyclicCountArith n`, establishes absolute
   convergence and the Euler product identity for `ZLattice.nguyenShparlinskiConst n`, and proves
   the Nguyen–Shparlinski asymptotic formula with $O(V^{n - 1 + \varepsilon})$ remainder.

## Main declarations

- `ZLattice.primePowerSublatticeCount`: Baake's prime-power sublattice counting function.
- `ZLattice.primePowerSublatticeCount_eq_qBinom`: identification with `QAnalogue.qBinom`.
- `ZLattice.primePowerSublatticeCount_cast_rat_eq_prod_Icc`,
  `ZLattice.primePowerSublatticeCount_cast_rat_eq_prod_Icc'`: rational Gaussian product formulas.
- `QAnalogue.natDegree_polyQBinom_add_sub_one`, `QAnalogue.coeff_polyQBinom_add_sub_one_top`,
  `QAnalogue.coeff_polyQBinom_sub_one`: degree and two leading coefficients of
  `QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)`.
- `ZLattice.cocyclicPrimePowPoly`,
  `ZLattice.tendsto_cocyclicPrimePow_div_primePowerSublatticeCount`: polynomial comparison and
  prime-power co-cyclic dominance limit.
- `ArithmeticFunction.cocyclicCountArith`, `ArithmeticFunction.cocyclicDirichletCorrection`,
  `ArithmeticFunction.pow_mul_cocyclicDirichletCorrection_eq`: co-cyclic sublattice counting
  function and its squarefree Dirichlet correction.
- `ZLattice.nguyenShparlinskiConst`, `ZLattice.hasProd_nguyenShparlinskiConst`,
  `ZLattice.nguyenShparlinskiConst_eq_tsum`,
  `ZLattice.isBigO_sum_cocyclicCountArith_sub`: convergence, Dirichlet series identity, and
  Nguyen–Shparlinski asymptotic formula for co-cyclic sublattices.

## Source correspondence

- `main.tex`:
  - Eq. `(1.1)`–`(1.2)` (lines 78–83): `ZLattice.primePowerSublatticeCount`,
    `ZLattice.primePowerSublatticeCount_eq_qBinom`,
    `ZLattice.primePowerSublatticeCount_mul_prod_Icc_sub_one`,
    `ZLattice.primePowerSublatticeCount_cast_rat_eq_prod_Icc`,
    `ZLattice.primePowerSublatticeCount_mul_prod_Icc_sub_one'`,
    `ZLattice.primePowerSublatticeCount_cast_rat_eq_prod_Icc'`.
  - Section 5 polynomial comparison (lines 509–518): `QAnalogue.natDegree_polyQBinom_add_sub_one`,
    `QAnalogue.coeff_polyQBinom_sub_one`, `ZLattice.cocyclicPrimePowPoly`,
    `ZLattice.tendsto_cocyclicPrimePow_div_primePowerSublatticeCount`,
    `ZLattice.tendsto_cocyclicPrimePow_div_primePowerSublatticeCount_primes`.
  - Corollary `\label{cor:5.1}` and Corollary `\label{cor:5.2}` (lines 482–503):
    `ArithmeticFunction.cocyclicCountArith`,
    `ArithmeticFunction.cocyclicCountArith_apply_of_squarefree`,
    `ArithmeticFunction.cocyclicCountArith_eq_div_radical_mul_sigma`.
  - Eq. `(1.4)` (lines 100–102): `ArithmeticFunction.cocyclicDirichletCorrection`,
    `ArithmeticFunction.pow_mul_cocyclicDirichletCorrection_eq`,
    `ZLattice.nguyenShparlinskiConst`, `ZLattice.hasProd_nguyenShparlinskiConst`,
    `ZLattice.multipliable_nguyenShparlinskiConst`, `ZLattice.nguyenShparlinskiConst_eq_tsum`,
    `ZLattice.isBigO_sum_cocyclicCountArith_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Filter Topology

private lemma natCast_qInt {A : Type*} [Semiring A] (p k : ℕ) :
    ((QAnalogue.qInt p k : ℕ) : A) = QAnalogue.qInt (p : A) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [QAnalogue.qInt_succ, ih]

private lemma natCast_qBinom {A : Type*} [Semiring A] (p n k : ℕ) :
    ((QAnalogue.qBinom p n k : ℕ) : A) = QAnalogue.qBinom (p : A) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [QAnalogue.qBinom_succ_succ, ih]

private lemma qInt_mul_sub_one_nat (p k : ℕ) (hk : 1 ≤ k) :
    QAnalogue.qInt p k * (p - 1) = p ^ k - 1 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp
  · have hp_pow : 1 ≤ p ^ k := Nat.one_le_pow k p (Nat.pos_of_ne_zero hp0)
    have hz := QAnalogue.qInt_mul_sub_one (p : ℤ) k
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have h2 : ((p ^ k - 1 : ℕ) : ℤ) = (p : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub hp_pow]
      push_cast
      rfl
    have hcast : ((QAnalogue.qInt p k * (p - 1) : ℕ) : ℤ) = ((p ^ k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, h1, h2, natCast_qInt]
      exact hz
    exact Int.ofNat.inj hcast

namespace ZLattice

section PrimePowerSublatticeCount

/-- Baake's prime-power sublattice counting function: for prime `p`, dimension `n`, and
exponent `r`, the sum of `∏ j : Fin n, p ^ (j * α j)` over all `α : Fin n →₀ ℕ` summing to
`r`. -/
def primePowerSublatticeCount (p n r : ℕ) : ℕ :=
  ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag r, ∏ j : Fin n, p ^ ((j : ℕ) * α j)

/-- Explicit unfolding of `ZLattice.primePowerSublatticeCount`. -/
lemma primePowerSublatticeCount_def (p n r : ℕ) :
    primePowerSublatticeCount p n r =
      ∑ α ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag r,
        ∏ j : Fin n, p ^ ((j : ℕ) * α j) := rfl

private lemma primePowerSublatticeCount_eq_sum_finAntidiagonal (p n r : ℕ) :
    primePowerSublatticeCount p n r =
      ∑ α ∈ Finset.finAntidiagonal n r, ∏ j : Fin n, p ^ ((j : ℕ) * α j) := by
  rw [primePowerSublatticeCount_def]
  refine Finset.sum_bij (fun α _ ↦ ⇑α) ?_ ?_ ?_ ?_
  · intro α hα
    simpa [Finset.mem_finAntidiagonal] using (Finset.mem_finsuppAntidiag.mp hα).1
  · intro α₁ _ α₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    refine ⟨Finsupp.equivFunOnFinite.symm f, ?_, rfl⟩
    simp [Finset.mem_finsuppAntidiag, Finset.mem_finAntidiagonal.mp hf]
  · intro _ _
    rfl

/-- At exponent `r = 0`, `primePowerSublatticeCount p n 0 = 1`. -/
@[simp, grind =]
theorem primePowerSublatticeCount_zero_right (p n : ℕ) :
    primePowerSublatticeCount p n 0 = 1 := by
  simp [primePowerSublatticeCount_def]

/-- In dimension `0`, `primePowerSublatticeCount p 0 (r + 1) = 0`. -/
@[simp, grind =]
theorem primePowerSublatticeCount_zero_left_succ (p r : ℕ) :
    primePowerSublatticeCount p 0 (r + 1) = 0 := by
  rw [primePowerSublatticeCount_def, Finset.univ_eq_empty,
    Finset.finsuppAntidiag_empty_of_ne_zero (Nat.succ_ne_zero r), Finset.sum_empty]

/-- In dimension `0`, `primePowerSublatticeCount p 0 r = 0` for every `1 ≤ r`. -/
theorem primePowerSublatticeCount_zero_left (p : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    primePowerSublatticeCount p 0 r = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact primePowerSublatticeCount_zero_left_succ p r'

/-- In dimension `1`, `primePowerSublatticeCount p 1 r = 1` for every `r`. -/
@[simp, grind =]
theorem primePowerSublatticeCount_one (p r : ℕ) :
    primePowerSublatticeCount p 1 r = 1 := by
  rw [primePowerSublatticeCount_def]
  have hsingle : (Finset.univ : Finset (Fin 1)).finsuppAntidiag r = {Finsupp.single 0 r} := by
    ext α
    simp only [Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true, Finset.mem_singleton]
    constructor
    · intro h
      refine Finsupp.ext fun j ↦ ?_
      rw [Fin.eq_zero j, Finsupp.single_eq_same]
      simpa using h
    · rintro rfl
      simp
  rw [hsingle, Finset.sum_singleton]
  simp

/-- The $q$-Pascal recurrence for `primePowerSublatticeCount` at positive dimension and exponent. -/
theorem primePowerSublatticeCount_succ_succ (p n r : ℕ) :
    primePowerSublatticeCount p (n + 1) (r + 1) =
      primePowerSublatticeCount p (n + 1) r +
        p ^ (r + 1) * primePowerSublatticeCount p n (r + 1) := by
  rw [primePowerSublatticeCount_eq_sum_finAntidiagonal,
    primePowerSublatticeCount_eq_sum_finAntidiagonal,
    primePowerSublatticeCount_eq_sum_finAntidiagonal]
  set S := Finset.finAntidiagonal (n + 1) (r + 1)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun α ↦ α 0 ≠ 0)]
  congr 1
  · refine Finset.sum_bij (fun α _ ↦ Function.update α 0 (α 0 - 1)) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [S, Finset.mem_filter, Finset.mem_finAntidiagonal, ne_eq] at hα ⊢
      rw [Fin.sum_univ_succ, Function.update_self]
      have htail : ∑ i : Fin n, Function.update α 0 (α 0 - 1) i.succ = ∑ i : Fin n, α i.succ :=
        Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [htail]
      have h0 : α 0 + ∑ i : Fin n, α i.succ = r + 1 := by simpa [Fin.sum_univ_succ] using hα.1
      omega
    · intro α₁ h₁ α₂ h₂ h_eq
      simp only [S, Finset.mem_filter, Finset.mem_finAntidiagonal, ne_eq] at h₁ h₂
      ext j
      have hj := congrFun h_eq j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp only [Function.update_self] at hj
        omega
      · simpa [Function.update_of_ne (Fin.succ_ne_zero i)] using hj
    · intro γ hγ
      simp only [Finset.mem_finAntidiagonal] at hγ
      refine ⟨Function.update γ 0 (γ 0 + 1), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_finAntidiagonal, ne_eq, Function.update_self]
        refine ⟨?_, by omega⟩
        rw [Fin.sum_univ_succ, Function.update_self]
        have htail : ∑ i : Fin n, Function.update γ 0 (γ 0 + 1) i.succ = ∑ i : Fin n, γ i.succ :=
          Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htail]
        have h0 : γ 0 + ∑ i : Fin n, γ i.succ = r := by simpa [Fin.sum_univ_succ] using hγ
        omega
      · ext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
    · intro α _
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun β _ ↦ Fin.cons 0 β) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [S, Finset.mem_filter, Finset.mem_finAntidiagonal, Fin.cons_zero, ne_eq,
        not_true_eq_false, not_false_eq_true, and_true]
      rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
      simpa [Fin.cons_succ] using Finset.mem_finAntidiagonal.mp hβ
    · intro β₁ _ β₂ _ h
      ext i
      simpa using congrFun h i.succ
    · intro α hα
      simp only [S, Finset.mem_filter, Finset.mem_finAntidiagonal, ne_eq, not_not] at hα
      refine ⟨Fin.tail α, Finset.mem_finAntidiagonal.mpr ?_, ?_⟩
      · have h0 := hα.1; rw [Fin.sum_univ_succ, hα.2, zero_add] at h0; exact h0
      · ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp [hα.2, Fin.tail]
    · intro β hβ
      have hsum : ∑ i : Fin n, β i = r + 1 := Finset.mem_finAntidiagonal.mp hβ
      rw [Fin.prod_univ_succ, Fin.val_zero, zero_mul, pow_zero, one_mul, ← hsum,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.cons_succ, Fin.val_succ, add_mul, one_mul, add_comm, pow_add]

/-- Recurrence for `primePowerSublatticeCount p n r` when `2 ≤ n` and `1 ≤ r`. -/
theorem primePowerSublatticeCount_rec {p n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    primePowerSublatticeCount p n r =
      primePowerSublatticeCount p n (r - 1) + p ^ r * primePowerSublatticeCount p (n - 1) r := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa using primePowerSublatticeCount_succ_succ p n' r'

/-- Identification of `ZLattice.primePowerSublatticeCount` with `QAnalogue.qBinom` for `n ≥ 1`. -/
theorem primePowerSublatticeCount_eq_qBinom (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    primePowerSublatticeCount p n r = QAnalogue.qBinom p (n + r - 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [primePowerSublatticeCount_succ_succ, ihr, ih (r + 1)]
      have h1 : (m + 1 + 1) + (r + 1) - 1 = (m + r + 1) + 1 := by omega
      have h2 : (m + 1 + 1) - 1 = m + 1 := by omega
      have h3 : (m + 1 + 1) + r - 1 = m + r + 1 := by omega
      have h4 : (m + 1) + (r + 1) - 1 = m + r + 1 := by omega
      have h5 : (m + 1) - 1 = m := by omega
      have h6 : (m + r + 1) - m = r + 1 := by omega
      rw [h1, h2, h3, h4, h5]
      symm
      rw [QAnalogue.qBinom_succ_succ', h6]

private lemma qBinom_mul_prod_Icc_sub_one (p k l : ℕ) :
    QAnalogue.qBinom p (k + l) k * ∏ j ∈ Finset.Icc 1 l, (p ^ j - 1) =
      ∏ j ∈ Finset.Icc 1 l, (p ^ (j + k) - 1) := by
  have hfac := QAnalogue.qBinom_mul_qFactorial (A := ℕ) p (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at hfac
  have hsplit : Finset.Icc 1 (k + l) =
      Finset.disjUnion (Finset.Icc 1 k) (Finset.Icc (k + 1) (k + l)) (by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_Icc] at hx₁ hx₂
        omega) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_disjUnion]
    omega
  have hfac_split : QAnalogue.qFactorial p (k + l) =
      QAnalogue.qFactorial p k * ∏ j ∈ Finset.Icc 1 l, QAnalogue.qInt p (j + k) := by
    rw [QAnalogue.qFactorial_eq_prod_Icc, QAnalogue.qFactorial_eq_prod_Icc, hsplit,
      Finset.prod_disjUnion]
    congr 1
    refine Finset.prod_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ h₁ j₂ h₂ h_eq; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  have hpos_fac : 0 < QAnalogue.qFactorial p k := by
    rw [QAnalogue.qFactorial_eq_prod_Icc]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : j ≠ 0 := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [QAnalogue.qInt_succ']
    omega
  have hq : QAnalogue.qBinom p (k + l) k * QAnalogue.qFactorial p l =
      ∏ j ∈ Finset.Icc 1 l, QAnalogue.qInt p (j + k) := by
    refine Nat.eq_of_mul_eq_mul_right hpos_fac ?_
    calc
      (QAnalogue.qBinom p (k + l) k * QAnalogue.qFactorial p l) * QAnalogue.qFactorial p k
        = QAnalogue.qBinom p (k + l) k * (QAnalogue.qFactorial p k * QAnalogue.qFactorial p l) := by
          ring
      _ = QAnalogue.qFactorial p (k + l) := hfac
      _ = (∏ j ∈ Finset.Icc 1 l, QAnalogue.qInt p (j + k)) * QAnalogue.qFactorial p k := by
          rw [hfac_split, mul_comm]
  have h1 : ∏ j ∈ Finset.Icc 1 l, (p ^ j - 1) = QAnalogue.qFactorial p l * (p - 1) ^ l := by
    rw [QAnalogue.qFactorial_eq_prod_Icc,
      show (p - 1) ^ l = ∏ _j ∈ Finset.Icc 1 l, (p - 1) by simp [Finset.prod_const],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj ↦ (qInt_mul_sub_one_nat p j (Finset.mem_Icc.mp hj).1).symm
  have h2 : ∏ j ∈ Finset.Icc 1 l, (p ^ (j + k) - 1) =
      (∏ j ∈ Finset.Icc 1 l, QAnalogue.qInt p (j + k)) * (p - 1) ^ l := by
    rw [show (p - 1) ^ l = ∏ _j ∈ Finset.Icc 1 l, (p - 1) by simp [Finset.prod_const],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact (qInt_mul_sub_one_nat p (j + k) (by omega)).symm
  rw [h1, h2, ← mul_assoc, hq]

private lemma qBinom_cast_rat_eq_prod_Icc (p : ℕ) (hp : 1 < p) (k l : ℕ) :
    ((QAnalogue.qBinom p (k + l) k : ℕ) : ℚ) =
      ∏ j ∈ Finset.Icc 1 l, (((p : ℚ) ^ (j + k) - 1) / ((p : ℚ) ^ j - 1)) := by
  have hden_ne : (∏ j ∈ Finset.Icc 1 l, ((p : ℚ) ^ j - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt : (1 : ℚ) < (p : ℚ) ^ j := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
    linarith
  rw [Finset.prod_div_distrib, eq_div_iff hden_ne]
  have hnat := congrArg (Nat.cast (R := ℚ)) (qBinom_mul_prod_Icc_sub_one p k l)
  push_cast at hnat
  have hcast : ∀ m : ℕ, 1 ≤ m → ((p ^ m - 1 : ℕ) : ℚ) = (p : ℚ) ^ m - 1 := by
    intro m _
    rw [Nat.cast_sub (Nat.one_le_pow m p (by omega))]
    push_cast
    rfl
  calc
    ((QAnalogue.qBinom p (k + l) k : ℕ) : ℚ) * ∏ j ∈ Finset.Icc 1 l, ((p : ℚ) ^ j - 1)
      = ((QAnalogue.qBinom p (k + l) k : ℕ) : ℚ) *
          ∏ j ∈ Finset.Icc 1 l, ((p ^ j - 1 : ℕ) : ℚ) := by
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ (hcast j (Finset.mem_Icc.mp hj).1).symm
    _ = ∏ j ∈ Finset.Icc 1 l, ((p ^ (j + k) - 1 : ℕ) : ℚ) := hnat
    _ = ∏ j ∈ Finset.Icc 1 l, ((p : ℚ) ^ (j + k) - 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact hcast (j + k) (by omega)

/-- First Zong–Gruber / Baake denominator-cleared product formula over `ℕ`:
`primePowerSublatticeCount p n r * ∏ j ∈ Icc 1 r, (p ^ j - 1) =
∏ j ∈ Icc 1 r, (p ^ (j + n - 1) - 1)`. -/
theorem primePowerSublatticeCount_mul_prod_Icc_sub_one (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    primePowerSublatticeCount p n r * ∏ j ∈ Finset.Icc 1 r, (p ^ j - 1) =
      ∏ j ∈ Finset.Icc 1 r, (p ^ (j + n - 1) - 1) := by
  rw [primePowerSublatticeCount_eq_qBinom p hn r, show n + r - 1 = (n - 1) + r by omega]
  simp_rw [Nat.add_sub_assoc hn]
  exact qBinom_mul_prod_Icc_sub_one p (n - 1) r

/-- Rational division form of the first Zong–Gruber product formula for `1 < p` and `1 ≤ n`. -/
theorem primePowerSublatticeCount_cast_rat_eq_prod_Icc (p : ℕ) (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    (primePowerSublatticeCount p n r : ℚ) =
      ∏ j ∈ Finset.Icc 1 r, (((p : ℚ) ^ (j + n - 1) - 1) / ((p : ℚ) ^ j - 1)) := by
  rw [primePowerSublatticeCount_eq_qBinom p hn r, show n + r - 1 = (n - 1) + r by omega]
  simp_rw [Nat.add_sub_assoc hn]
  exact qBinom_cast_rat_eq_prod_Icc p hp (n - 1) r

/-- Second Zong–Gruber / Baake denominator-cleared product formula over `ℕ`:
`primePowerSublatticeCount p n r * ∏ j ∈ Icc 1 (n - 1), (p ^ j - 1) =
∏ j ∈ Icc 1 (n - 1), (p ^ (j + r) - 1)`. -/
theorem primePowerSublatticeCount_mul_prod_Icc_sub_one' (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    primePowerSublatticeCount p n r * ∏ j ∈ Finset.Icc 1 (n - 1), (p ^ j - 1) =
      ∏ j ∈ Finset.Icc 1 (n - 1), (p ^ (j + r) - 1) := by
  rw [primePowerSublatticeCount_eq_qBinom p hn r,
    ← QAnalogue.qBinom_sub_self p (show n - 1 ≤ n + r - 1 by omega),
    show (n + r - 1) - (n - 1) = r by omega, show n + r - 1 = r + (n - 1) by omega]
  exact qBinom_mul_prod_Icc_sub_one p r (n - 1)

/-- Rational division form of the second Zong–Gruber product formula for `1 < p` and `1 ≤ n`. -/
theorem primePowerSublatticeCount_cast_rat_eq_prod_Icc' (p : ℕ) (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    (primePowerSublatticeCount p n r : ℚ) =
      ∏ j ∈ Finset.Icc 1 (n - 1), (((p : ℚ) ^ (j + r) - 1) / ((p : ℚ) ^ j - 1)) := by
  rw [primePowerSublatticeCount_eq_qBinom p hn r,
    ← QAnalogue.qBinom_sub_self p (show n - 1 ≤ n + r - 1 by omega),
    show (n + r - 1) - (n - 1) = r by omega, show n + r - 1 = r + (n - 1) by omega]
  exact qBinom_cast_rat_eq_prod_Icc p hp r (n - 1)
end PrimePowerSublatticeCount
end ZLattice

namespace QAnalogue
open _root_.QAnalogue

section PolyQBinomLeadingTerms

open scoped Polynomial

private lemma coeff_polyQInt_eq {m k : ℕ} :
    (polyQInt ℤ m).coeff k = if k < m then 1 else 0 := by
  rw [polyQInt_def, qInt_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma polyQBinom_two_eq (r : ℕ) : polyQBinom ℤ (r + 1) 1 = polyQInt ℤ (r + 1) := by
  rw [polyQBinom_def, polyQInt_def, qBinom_one_right]

private lemma polyQBinom_leading_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ r : ℕ, 1 ≤ r →
      (polyQBinom ℤ (n + r - 1) (n - 1)).natDegree = (n - 1) * r ∧
      (polyQBinom ℤ (n + r - 1) (n - 1)).coeff ((n - 1) * r) = 1 ∧
      (polyQBinom ℤ (n + r - 1) (n - 1)).coeff ((n - 1) * r - 1) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    intro r hr
    rw [show 2 + r - 1 = r + 1 by omega, show 2 - 1 = 1 by rfl, polyQBinom_two_eq,
      show 1 * r = r by omega]
    refine ⟨?_, ?_, ?_⟩
    · rw [natDegree_polyQInt ℤ (by omega), Nat.add_sub_cancel]
    · simp [coeff_polyQInt_eq]
    · simp [coeff_polyQInt_eq]
  | succ m ih =>
    intro r hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hr
    induction r' with
    | zero =>
      have hsub1 : m + 3 + 1 - 1 = m + 3 := by omega
      have hsub2 : m + 3 - 1 = m + 2 := by omega
      have hsymm : qBinom (Polynomial.X : ℤ[X]) (m + 3) (m + 2) =
          qBinom (Polynomial.X : ℤ[X]) (m + 3) 1 := by
        rw [← hsub2]
        exact qBinom_sub_self (Polynomial.X : ℤ[X]) (by omega)
      rw [hsub1, hsub2, show (m + 2) * 1 = m + 2 by ring, polyQBinom_def, hsymm, qBinom_one_right,
        ← polyQInt_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [natDegree_polyQInt ℤ (by omega)]
        omega
      · simp [coeff_polyQInt_eq]
      · simp [coeff_polyQInt_eq]
    | succ r' ihr =>
      have h_ih_sub := ih (r' + 2) (by omega)
      have h_ih_r := ihr
      have h1 : (m + 3) + (r' + 2) - 1 = (m + r' + 3) + 1 := by omega
      have h2 : m + 3 - 1 = m + 2 := by omega
      have h3 : (m + 3) + (r' + 1) - 1 = m + r' + 3 := by omega
      have h4 : (m + 2) + (r' + 2) - 1 = m + r' + 3 := by omega
      have h5 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]
      rw [h3, h2] at h_ih_r
      rw [h4, h5] at h_ih_sub
      have hrec : polyQBinom ℤ ((m + r' + 3) + 1) (m + 2) =
          polyQBinom ℤ (m + r' + 3) (m + 2) +
            Polynomial.X ^ (r' + 2) * polyQBinom ℤ (m + r' + 3) (m + 1) := by
        rw [polyQBinom_def, polyQBinom_def, polyQBinom_def, qBinom_succ_succ',
          show (m + r' + 3) - (m + 1) = r' + 2 by omega]
      set A : ℤ[X] := polyQBinom ℤ (m + r' + 3) (m + 2)
      set B : ℤ[X] := polyQBinom ℤ (m + r' + 3) (m + 1)
      have hdegA : A.natDegree = (m + 2) * (r' + 1) := h_ih_r.1
      have hdegB : B.natDegree = (m + 1) * (r' + 2) := h_ih_sub.1
      have hB_monic : B.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegB]
        exact h_ih_sub.2.1
      have hdegXB : (Polynomial.X ^ (r' + 2) * B).natDegree = (m + 2) * (r' + 2) := by
        rw [(Polynomial.monic_X_pow (r' + 2)).natDegree_mul hB_monic,
          Polynomial.natDegree_X_pow, hdegB]
        ring
      have hlt_deg : A.natDegree < (Polynomial.X ^ (r' + 2) * B).natDegree := by
        rw [hdegA, hdegXB]
        nlinarith
      have hlt_sub : A.natDegree < (m + 2) * (r' + 2) - 1 := by
        rw [hdegA]
        have hmul : (m + 2) * (r' + 2) = (m + 2) * (r' + 1) + (m + 2) := by ring
        omega
      have hlt_top : A.natDegree < (m + 2) * (r' + 2) := by omega
      rw [hrec]
      refine ⟨?_, ?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_deg, hdegXB]
      · have hsplit_top : (m + 2) * (r' + 2) = (m + 1) * (r' + 2) + (r' + 2) := by ring
        rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt_top, zero_add,
          hsplit_top, Polynomial.coeff_X_pow_mul]
        exact h_ih_sub.2.1
      · have hsplit_sub : (m + 2) * (r' + 2) - 1 = ((m + 1) * (r' + 2) - 1) + (r' + 2) := by
          have hmul : (m + 2) * (r' + 2) = (m + 1) * (r' + 2) + (r' + 2) := by ring
          have hpos : 1 ≤ (m + 1) * (r' + 2) := Nat.mul_pos (by omega) (by omega)
          omega
        rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlt_sub, zero_add,
          hsplit_sub, Polynomial.coeff_X_pow_mul]
        exact h_ih_sub.2.2

/-- For `2 ≤ n` and `1 ≤ r`, `QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)` has degree
`(n - 1) * r`. -/
theorem natDegree_polyQBinom_add_sub_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (polyQBinom ℤ (n + r - 1) (n - 1)).natDegree = (n - 1) * r :=
  (polyQBinom_leading_aux n hn r hr).1

/-- For `2 ≤ n` and `1 ≤ r`, the leading coefficient of
`QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)` at degree `(n - 1) * r` is `1`. -/
theorem coeff_polyQBinom_add_sub_one_top {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (polyQBinom ℤ (n + r - 1) (n - 1)).coeff ((n - 1) * r) = 1 :=
  (polyQBinom_leading_aux n hn r hr).2.1

/-- For `2 ≤ n` and `1 ≤ r`, the polynomial `QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)` is
monic. -/
theorem monic_polyQBinom_add_sub_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (polyQBinom ℤ (n + r - 1) (n - 1)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyQBinom_add_sub_one hn hr]
  exact coeff_polyQBinom_add_sub_one_top hn hr

/-- For `2 ≤ n` and `1 ≤ r`, the second leading coefficient (at degree `(n - 1) * r - 1`) of
`QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)` is `1`. -/
theorem coeff_polyQBinom_sub_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (polyQBinom ℤ (n + r - 1) (n - 1)).coeff ((n - 1) * r - 1) = 1 :=
  (polyQBinom_leading_aux n hn r hr).2.2
end PolyQBinomLeadingTerms
end QAnalogue

namespace ZLattice

section CocyclicPrimePowPoly

open scoped Polynomial

/-- The integral polynomial `X ^ ((n - 1) * (r - 1)) * [n]_X` giving the number of co-cyclic
sublattices of index `p ^ r` in an `n`-dimensional lattice for prime `p` and `r ≥ 1`. -/
noncomputable def cocyclicPrimePowPoly (n r : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ ((n - 1) * (r - 1)) * QAnalogue.polyQInt ℤ n

/-- Explicit unfolding of `ZLattice.cocyclicPrimePowPoly`. -/
lemma cocyclicPrimePowPoly_def (n r : ℕ) :
    cocyclicPrimePowPoly n r = Polynomial.X ^ ((n - 1) * (r - 1)) * QAnalogue.polyQInt ℤ n := rfl

/-- Evaluating `cocyclicPrimePowPoly n r` at `(p : ℤ)` recovers
`((p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n : ℕ) : ℤ)`. -/
@[simp, grind =]
theorem eval_natCast_cocyclicPrimePowPoly (n r p : ℕ) :
    (cocyclicPrimePowPoly n r).eval (p : ℤ) =
      ((p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n : ℕ) : ℤ) := by
  rw [cocyclicPrimePowPoly_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    QAnalogue.eval_polyQInt, ← natCast_qInt]
  push_cast
  rfl

/-- For `1 ≤ n`, `cocyclicPrimePowPoly n r` is monic. -/
theorem monic_cocyclicPrimePowPoly {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (cocyclicPrimePowPoly n r).Monic := by
  rw [cocyclicPrimePowPoly_def]
  exact (Polynomial.monic_X_pow _).mul (QAnalogue.monic_polyQInt ℤ hn)

/-- For `1 ≤ n` and `1 ≤ r`, `cocyclicPrimePowPoly n r` has degree `(n - 1) * r`. -/
theorem natDegree_cocyclicPrimePowPoly {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (cocyclicPrimePowPoly n r).natDegree = (n - 1) * r := by
  rw [cocyclicPrimePowPoly_def,
    (Polynomial.monic_X_pow _).natDegree_mul (QAnalogue.monic_polyQInt ℤ hn),
    Polynomial.natDegree_X_pow, QAnalogue.natDegree_polyQInt ℤ hn]
  have hr' : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_rhs => rw [hr', mul_add, mul_one]

/-- For `2 ≤ n` and `1 ≤ r`, the leading coefficient of `cocyclicPrimePowPoly n r` at degree
`(n - 1) * r` is `1`. -/
theorem coeff_cocyclicPrimePowPoly_top {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (cocyclicPrimePowPoly n r).coeff ((n - 1) * r) = 1 := by
  rw [← natDegree_cocyclicPrimePowPoly (by omega) hr, ← Polynomial.leadingCoeff]
  exact (monic_cocyclicPrimePowPoly (by omega) r).leadingCoeff

/-- For `2 ≤ n` and `1 ≤ r`, the second leading coefficient (at degree `(n - 1) * r - 1`) of
`cocyclicPrimePowPoly n r` is `1`. -/
theorem coeff_cocyclicPrimePowPoly_sub_one {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (cocyclicPrimePowPoly n r).coeff ((n - 1) * r - 1) = 1 := by
  rw [cocyclicPrimePowPoly_def]
  have hsplit : (n - 1) * r - 1 = (n - 2) + (n - 1) * (r - 1) := by
    have hmul : (n - 1) * r = (n - 1) * (r - 1) + (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, mul_add, mul_one]
    omega
  rw [hsplit, Polynomial.coeff_X_pow_mul, QAnalogue.polyQInt_def, QAnalogue.qInt_def,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, ite_eq_left_iff, not_lt]
  omega

/-- For `2 ≤ n` and `1 ≤ r`, the ratio of the co-cyclic prime-power count to the total
prime-power sublattice count tends to `1` as `p → ∞` in `ℕ`. -/
theorem tendsto_cocyclicPrimePow_div_primePowerSublatticeCount {n r : ℕ} (hn : 2 ≤ n)
    (hr : 1 ≤ r) :
    Tendsto
      (fun p : ℕ ↦
        ((p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n : ℕ) : ℝ) /
          (primePowerSublatticeCount p n r : ℝ))
      atTop (𝓝 1) := by
  let P : ℝ[X] := (cocyclicPrimePowPoly n r).map (Int.castRingHom ℝ)
  let Q : ℝ[X] := (QAnalogue.polyQBinom ℤ (n + r - 1) (n - 1)).map (Int.castRingHom ℝ)
  have hP_monic : P.Monic := (monic_cocyclicPrimePowPoly (by omega) r).map (Int.castRingHom ℝ)
  have hQ_monic : Q.Monic :=
    (QAnalogue.monic_polyQBinom_add_sub_one hn hr).map (Int.castRingHom ℝ)
  have hP_deg : P.natDegree = (n - 1) * r := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_cocyclicPrimePowPoly (by omega) hr]
  have hQ_deg : Q.natDegree = (n - 1) * r := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      QAnalogue.natDegree_polyQBinom_add_sub_one hn hr]
  have hdeg : P.degree = Q.degree := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero,
      Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hP_deg, hQ_deg]
  have hlim : Tendsto (fun x : ℝ ↦ P.eval x / Q.eval x) atTop (𝓝 1) := by
    simpa [hP_monic.leadingCoeff, hQ_monic.leadingCoeff] using
      P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg
  refine (hlim.comp tendsto_natCast_atTop_atTop).congr fun p ↦ ?_
  have hPeval : P.eval (p : ℝ) = ((p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n : ℕ) : ℝ) := by
    simp only [P, cocyclicPrimePowPoly_def, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, QAnalogue.map_polyQInt, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, QAnalogue.eval_polyQInt]
    rw [← natCast_qInt]
    push_cast
    rfl
  have hQeval : Q.eval (p : ℝ) = (primePowerSublatticeCount p n r : ℝ) := by
    rw [primePowerSublatticeCount_eq_qBinom p (by omega) r]
    simp only [Q, QAnalogue.map_polyQBinom, QAnalogue.eval_polyQBinom]
    exact (natCast_qBinom p (n + r - 1) (n - 1)).symm
  rw [Function.comp_apply, hPeval, hQeval]

/-- Prime-restricted version of `tendsto_cocyclicPrimePow_div_primePowerSublatticeCount`. -/
theorem tendsto_cocyclicPrimePow_div_primePowerSublatticeCount_primes {n r : ℕ} (hn : 2 ≤ n)
    (hr : 1 ≤ r) :
    Tendsto
      (fun p : ℕ ↦
        ((p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n : ℕ) : ℝ) /
          (primePowerSublatticeCount p n r : ℝ))
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) (𝓝 1) :=
  (tendsto_cocyclicPrimePow_div_primePowerSublatticeCount hn hr).mono_left inf_le_left
end CocyclicPrimePowPoly
end ZLattice

namespace ArithmeticFunction
open _root_.ArithmeticFunction

section CocyclicArith

/-- The arithmetic function counting co-cyclic sublattices of index `m` in an `n`-dimensional
lattice: `0` at `m = 0`, and `∏ p ∈ m.primeFactors, p ^ ((n - 1) * (m.factorization p - 1)) *
QAnalogue.qInt p n` for `m ≥ 1`. -/
def cocyclicCountArith (n : ℕ) : ArithmeticFunction ℕ where
  toFun m := if m = 0 then 0 else
    ∏ p ∈ m.primeFactors, p ^ ((n - 1) * (m.factorization p - 1)) * QAnalogue.qInt p n
  map_zero' := ite_eq_left rfl

/-- Explicit unfolding of `ArithmeticFunction.cocyclicCountArith`. -/
lemma cocyclicCountArith_def (n m : ℕ) :
    cocyclicCountArith n m = if m = 0 then 0 else
      ∏ p ∈ m.primeFactors, p ^ ((n - 1) * (m.factorization p - 1)) * QAnalogue.qInt p n := rfl

/-- Evaluation of `cocyclicCountArith n m` for nonzero `m`. -/
@[simp, grind =]
theorem cocyclicCountArith_apply {n m : ℕ} (hm : m ≠ 0) :
    cocyclicCountArith n m =
      ∏ p ∈ m.primeFactors, p ^ ((n - 1) * (m.factorization p - 1)) * QAnalogue.qInt p n :=
  ite_eq_right hm

/-- At `m = 1`, `cocyclicCountArith n 1 = 1`. -/
@[grind =]
theorem cocyclicCountArith_one (n : ℕ) : cocyclicCountArith n 1 = 1 := by simp

/-- At `n = 0`, `cocyclicCountArith 0` equals the Dirichlet identity `1`. -/
theorem cocyclicCountArith_zero_eq_one : cocyclicCountArith 0 = 1 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · rw [cocyclicCountArith_apply hm0, ArithmeticFunction.one_apply_ne hm1]
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < m)
      exact Finset.prod_eq_zero hp (by simp)

/-- At `n = 1`, `cocyclicCountArith 1 m = 1` for every nonzero `m`. -/
theorem cocyclicCountArith_one_left {m : ℕ} (hm : m ≠ 0) : cocyclicCountArith 1 m = 1 := by
  rw [cocyclicCountArith_apply hm]
  refine Finset.prod_eq_one fun p _ ↦ by simp

/-- Multiplicativity of `ArithmeticFunction.cocyclicCountArith n` for every `n`. -/
@[arith_mult]
theorem isMultiplicative_cocyclicCountArith (n : ℕ) :
    (cocyclicCountArith n).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨cocyclicCountArith_one n, fun {x y} hx hy hxy ↦ ?_⟩
  rw [cocyclicCountArith_apply (mul_ne_zero hx hy), cocyclicCountArith_apply hx,
    cocyclicCountArith_apply hy, Nat.primeFactors_mul hx hy,
    Finset.prod_union hxy.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpy : p ∉ y.primeFactors := Finset.disjoint_left.mp hxy.disjoint_primeFactors hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpy
    rw [Nat.factorization_mul hx hy, Finsupp.coe_add, Pi.add_apply, hpy, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpx : p ∉ x.primeFactors := Finset.disjoint_right.mp hxy.disjoint_primeFactors hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpx
    rw [Nat.factorization_mul hx hy, Finsupp.coe_add, Pi.add_apply, hpx, zero_add]

/-- Prime-power evaluation `cocyclicCountArith n (p ^ r) = p ^ ((n - 1) * (r - 1)) * [n]_p`
for prime `p` and `1 ≤ r`. -/
theorem cocyclicCountArith_apply_prime_pow (n : ℕ) {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    cocyclicCountArith n (p ^ r) = p ^ ((n - 1) * (r - 1)) * QAnalogue.qInt p n := by
  rw [cocyclicCountArith_apply (pow_ne_zero r hp.ne_zero),
    Nat.primeFactors_prime_pow (by omega : r ≠ 0) hp, Finset.prod_singleton,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one]

/-- Prime evaluation `cocyclicCountArith n p = [n]_p` for prime `p`. -/
@[simp, grind =]
theorem cocyclicCountArith_apply_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    cocyclicCountArith n p = QAnalogue.qInt p n := by
  simpa using cocyclicCountArith_apply_prime_pow n hp le_rfl

/-- Squarefree evaluation of `cocyclicCountArith n`: for squarefree `m`,
`cocyclicCountArith n m = ∏ p ∈ m.primeFactors, QAnalogue.qInt p n`. -/
theorem cocyclicCountArith_apply_of_squarefree (n : ℕ) {m : ℕ} (hm : Squarefree m) :
    cocyclicCountArith n m = ∏ p ∈ m.primeFactors, QAnalogue.qInt p n := by
  rw [cocyclicCountArith_apply hm.ne_zero]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp

/-- Shang's radical-and-divisor-sum formula: for `1 ≤ n` and `m ≠ 0`,
`cocyclicCountArith n m = (m / radical m) ^ (n - 1) * σ 1 (radical m ^ (n - 1))`. -/
theorem cocyclicCountArith_eq_div_radical_mul_sigma {n m : ℕ} (hn : 1 ≤ n) (hm : m ≠ 0) :
    cocyclicCountArith n m =
      (m / UniqueFactorizationMonoid.radical m) ^ (n - 1) *
        ArithmeticFunction.sigma 1 (UniqueFactorizationMonoid.radical m ^ (n - 1)) := by
  rw [cocyclicCountArith_apply hm]
  set rad := UniqueFactorizationMonoid.radical m
  have hrad_eq : rad = ∏ p ∈ m.primeFactors, p := Nat.radical_eq_prod_primeFactors
  have hm_fac : m = (∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1)) * rad := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
    rw [hrad_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpos : 1 ≤ m.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
        (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hdiv : m / rad = ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) := by
    conv_lhs => rw [hm_fac]
    rw [Nat.mul_div_cancel _ (Nat.radical_pos m)]
  have hpow_div : (m / rad) ^ (n - 1) =
      ∏ p ∈ m.primeFactors, p ^ ((n - 1) * (m.factorization p - 1)) := by
    rw [hdiv, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hrad_pow : rad ^ (n - 1) = ∏ p ∈ m.primeFactors, p ^ (n - 1) := by
    rw [hrad_eq, ← Finset.prod_pow]
  have hpair : (m.primeFactors : Set ℕ).Pairwise
      (fun p q ↦ Nat.Coprime (p ^ (n - 1)) (q ^ (n - 1))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow (n - 1) (n - 1)
  have hsigma : ArithmeticFunction.sigma 1 (rad ^ (n - 1)) =
      ∏ p ∈ m.primeFactors, QAnalogue.qInt p n := by
    rw [hrad_pow, ArithmeticFunction.isMultiplicative_sigma.map_prod _ _ hpair]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp),
      Nat.sub_add_cancel hn, QAnalogue.qInt_def]
  rw [hpow_div, hsigma, ← Finset.prod_mul_distrib]

/-- The squarefree multiplicative correction function `g_n` in the Dirichlet convolution
`pow (n - 1) * g_n = cocyclicCountArith n`, taking value `QAnalogue.qInt p (n - 1)` at each
prime `p` and vanishing off squarefree positive integers. -/
def cocyclicDirichletCorrection (n : ℕ) : ArithmeticFunction ℕ where
  toFun d := if d ≠ 0 ∧ Squarefree d then ∏ p ∈ d.primeFactors, QAnalogue.qInt p (n - 1) else 0
  map_zero' := by simp

/-- Explicit unfolding of `ArithmeticFunction.cocyclicDirichletCorrection`. -/
lemma cocyclicDirichletCorrection_def (n d : ℕ) :
    cocyclicDirichletCorrection n d =
      if d ≠ 0 ∧ Squarefree d then ∏ p ∈ d.primeFactors, QAnalogue.qInt p (n - 1) else 0 := rfl

/-- Evaluation of `cocyclicDirichletCorrection n` on a squarefree natural number `d`. -/
theorem cocyclicDirichletCorrection_apply_of_squarefree (n : ℕ) {d : ℕ} (hd : Squarefree d) :
    cocyclicDirichletCorrection n d = ∏ p ∈ d.primeFactors, QAnalogue.qInt p (n - 1) := by
  rw [cocyclicDirichletCorrection_def, ite_eq_left]
  exact ⟨hd.ne_zero, hd⟩

/-- Vanishing of `cocyclicDirichletCorrection n` off squarefree numbers. -/
@[simp, grind =]
theorem cocyclicDirichletCorrection_apply_of_not_squarefree (n : ℕ) {d : ℕ} (hd : ¬ Squarefree d) :
    cocyclicDirichletCorrection n d = 0 := by
  rw [cocyclicDirichletCorrection_def, ite_eq_right]
  intro h
  exact absurd h.2 hd

/-- At `d = 1`, `cocyclicDirichletCorrection n 1 = 1`. -/
@[simp, grind =]
theorem cocyclicDirichletCorrection_one (n : ℕ) : cocyclicDirichletCorrection n 1 = 1 := by
  simp [cocyclicDirichletCorrection_def]

/-- At a prime `p`, `cocyclicDirichletCorrection n p = QAnalogue.qInt p (n - 1)`. -/
@[simp, grind =]
theorem cocyclicDirichletCorrection_apply_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    cocyclicDirichletCorrection n p = QAnalogue.qInt p (n - 1) := by
  rw [cocyclicDirichletCorrection_apply_of_squarefree n hp.squarefree, hp.primeFactors,
    Finset.prod_singleton]

/-- At `n = 1`, `cocyclicDirichletCorrection 1` equals the Dirichlet identity `1`. -/
theorem cocyclicDirichletCorrection_one_left : cocyclicDirichletCorrection 1 = 1 := by
  ext d
  rcases eq_or_ne d 1 with rfl | hd1
  · simp
  · rw [ArithmeticFunction.one_apply_ne hd1]
    by_cases hsf : d ≠ 0 ∧ Squarefree d
    · rw [cocyclicDirichletCorrection_apply_of_squarefree 1 hsf.2]
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
      exact Finset.prod_eq_zero hp (by simp)
    · rw [cocyclicDirichletCorrection_def, ite_eq_right]
      exact hsf

/-- Multiplicativity of `ArithmeticFunction.cocyclicDirichletCorrection n` for every `n`. -/
@[arith_mult]
theorem isMultiplicative_cocyclicDirichletCorrection (n : ℕ) :
    (cocyclicDirichletCorrection n).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨cocyclicDirichletCorrection_one n, fun {x y} hx hy hxy ↦ ?_⟩
  by_cases hxsf : Squarefree x
  · by_cases hysf : Squarefree y
    · have hxysf : Squarefree (x * y) := (Nat.squarefree_mul hxy).mpr ⟨hxsf, hysf⟩
      rw [cocyclicDirichletCorrection_apply_of_squarefree n hxysf,
        cocyclicDirichletCorrection_apply_of_squarefree n hxsf,
        cocyclicDirichletCorrection_apply_of_squarefree n hysf,
        Nat.primeFactors_mul hx hy, Finset.prod_union hxy.disjoint_primeFactors]
    · have hnot : ¬ Squarefree (x * y) := fun h ↦ hysf ((Nat.squarefree_mul hxy).mp h).2
      simp [hnot, hysf]
  · have hnot : ¬ Squarefree (x * y) := fun h ↦ hxsf ((Nat.squarefree_mul hxy).mp h).1
    simp [hnot, hxsf]

/-- Exact Dirichlet convolution identity: for `1 ≤ n`,
`ArithmeticFunction.pow (n - 1) * cocyclicDirichletCorrection n = cocyclicCountArith n`. -/
theorem pow_mul_cocyclicDirichletCorrection_eq {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.pow (n - 1) * cocyclicDirichletCorrection n = cocyclicCountArith n := by
  have hmul : (ArithmeticFunction.pow (n - 1) * cocyclicDirichletCorrection n).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_pow.mul (isMultiplicative_cocyclicDirichletCorrection n)
  rw [hmul.eq_iff_eq_on_prime_powers _ (cocyclicCountArith n)
    (isMultiplicative_cocyclicCountArith n)]
  intro p r hp
  rcases r with _ | k
  · simp [hmul.map_one]
  · rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal'
        (fun a b ↦ ArithmeticFunction.pow (n - 1) a * cocyclicDirichletCorrection n b),
      Nat.sum_divisors_prime_pow hp,
      Finset.sum_range_succ', pow_zero, Nat.div_one, cocyclicDirichletCorrection_one, mul_one,
      Finset.sum_range_succ', pow_one,
      show p ^ (k + 1) / p = p ^ k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
      cocyclicDirichletCorrection_apply_prime n hp]
    have hrest : ∑ x ∈ Finset.range k,
        ArithmeticFunction.pow (n - 1) (p ^ (k + 1) / p ^ (x + 2)) *
          cocyclicDirichletCorrection n (p ^ (x + 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬ Squarefree (p ^ (x + 2)) := fun hsf ↦
        hp.not_isUnit (hsf p ⟨p ^ x, by ring⟩)
      rw [cocyclicDirichletCorrection_apply_of_not_squarefree n hnot, mul_zero]
    rw [hrest, zero_add, cocyclicCountArith_apply_prime_pow n hp (by omega)]
    have hpow_ne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpow_ne' : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [ArithmeticFunction.pow_apply, hpow_ne, hpow_ne', and_false, ↓reduceIte]
    have hsub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    calc
      (p ^ k) ^ (n - 1) * QAnalogue.qInt p (n - 1) + (p ^ (k + 1)) ^ (n - 1)
        = p ^ ((n - 1) * k) * QAnalogue.qInt p (n - 1) +
            p ^ ((n - 1) * k) * p ^ (n - 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm k (n - 1), mul_comm (k + 1) (n - 1), mul_add,
            mul_one, pow_add]
      _ = p ^ ((n - 1) * k) * (QAnalogue.qInt p (n - 1) + p ^ (n - 1)) := by ring
      _ = p ^ ((n - 1) * k) * QAnalogue.qInt p n := by
          conv_rhs => enter [2]; rw [hsub, QAnalogue.qInt_succ]

/-- Divisor-count upper bound on the Dirichlet correction: for `2 ≤ n` and all `d : ℕ`,
`cocyclicDirichletCorrection n d ≤ d.divisors.card * d ^ (n - 2)`. -/
theorem cocyclicDirichletCorrection_le_card_divisors_mul_pow {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    cocyclicDirichletCorrection n d ≤ d.divisors.card * d ^ (n - 2) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  by_cases hsf : Squarefree d
  · rw [cocyclicDirichletCorrection_apply_of_squarefree n hsf]
    have hprime : ∀ p ∈ d.primeFactors, QAnalogue.qInt p (n - 1) ≤ 2 * p ^ (n - 2) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hle_mul : QAnalogue.qInt p (n - 1) * (p - 1) ≤ (2 * p ^ (n - 2)) * (p - 1) := by
        rw [qInt_mul_sub_one_nat p (n - 1) (by omega)]
        have hpow_eq : p ^ (n - 1) = p * p ^ (n - 2) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        have hp_le : p ≤ 2 * (p - 1) := by omega
        calc
          p ^ (n - 1) - 1 ≤ p ^ (n - 1) := Nat.sub_le _ 1
          _ = p * p ^ (n - 2) := hpow_eq
          _ ≤ (2 * (p - 1)) * p ^ (n - 2) := Nat.mul_le_mul_right _ hp_le
          _ = (2 * p ^ (n - 2)) * (p - 1) := by ring
      exact Nat.le_of_mul_le_mul_right hle_mul (by omega)
    have hcard : d.divisors.card = 2 ^ d.primeFactors.card := by
      rw [Nat.card_divisors hd0]
      calc
        ∏ p ∈ d.primeFactors, (d.factorization p + 1)
          = ∏ _p ∈ d.primeFactors, 2 := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              rw [Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hp)
                (Nat.dvd_of_mem_primeFactors hp)]
        _ = 2 ^ d.primeFactors.card := by simp [Finset.prod_const]
    have hrad : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsf
    calc
      ∏ p ∈ d.primeFactors, QAnalogue.qInt p (n - 1)
        ≤ ∏ p ∈ d.primeFactors, (2 * p ^ (n - 2)) :=
            Finset.prod_le_prod fun p hp ↦ hprime p hp
      _ = (∏ _p ∈ d.primeFactors, 2) * ∏ p ∈ d.primeFactors, p ^ (n - 2) :=
            Finset.prod_mul_distrib
      _ = d.divisors.card * d ^ (n - 2) := by
            rw [Finset.prod_const, ← hcard, Finset.prod_pow, hrad]
  · rw [cocyclicDirichletCorrection_apply_of_not_squarefree n hsf]
    exact Nat.zero_le _
end CocyclicArith
end ArithmeticFunction

namespace ZLattice

section NguyenShparlinski

/-- The Nguyen–Shparlinski Euler product constant
`\vartheta_n = \prod_p (1 + (p^{n-1} - 1) / (p^{n+1} - p^n))`. -/
noncomputable def nguyenShparlinskiConst (n : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 + ((p : ℝ) ^ (n - 1) - 1) / ((p : ℝ) ^ (n + 1) - (p : ℝ) ^ n))

/-- Explicit unfolding of `ZLattice.nguyenShparlinskiConst`. -/
lemma nguyenShparlinskiConst_def (n : ℕ) :
    nguyenShparlinskiConst n =
      ∏' p : Nat.Primes, (1 + ((p : ℝ) ^ (n - 1) - 1) / ((p : ℝ) ^ (n + 1) - (p : ℝ) ^ n)) := rfl

/-- At `n = 1`, `nguyenShparlinskiConst 1 = 1`. -/
@[simp, grind =]
theorem nguyenShparlinskiConst_one : nguyenShparlinskiConst 1 = 1 := by
  simp [nguyenShparlinskiConst_def]

private lemma euler_factor_eq_div_pow (n : ℕ) (p : Nat.Primes) :
    ((ArithmeticFunction.cocyclicDirichletCorrection n (p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ n) =
      ((p : ℝ) ^ (n - 1) - 1) / ((p : ℝ) ^ (n + 1) - (p : ℝ) ^ n) := by
  rw [ArithmeticFunction.cocyclicDirichletCorrection_apply_prime n p.prop]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hq : ((QAnalogue.qInt (p : ℕ) (n - 1) : ℕ) : ℝ) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (n - 1) - 1 := by
    rw [natCast_qInt]
    exact QAnalogue.qInt_mul_sub_one (p : ℝ) (n - 1)
  have hden : (p : ℝ) ^ (n + 1) - (p : ℝ) ^ n = (p : ℝ) ^ n * ((p : ℝ) - 1) := by ring
  rw [hden, ← hq]
  field_simp [hp_ne, hsub_ne]

/-- Summability of the Dirichlet series `∑' d, g_n(d) / d ^ n` for all `1 ≤ n`. -/
theorem summable_cocyclicDirichletCorrection_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Summable
      (fun d : ℕ ↦ (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [ArithmeticFunction.cocyclicDirichletCorrection_one_left]
    refine summable_of_ne_finset_zero (s := {1}) fun d hd ↦ ?_
    simp only [Finset.mem_singleton] at hd
    simp [ArithmeticFunction.one_apply_ne hd]
  · obtain ⟨C, _, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 2) (by norm_num)
    have hbase : Summable (fun d : ℕ ↦ C * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
    refine Summable.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_) hbase
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hbound_nat : (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) ≤
        (d.divisors.card : ℝ) * (d : ℝ) ^ (n - 2) := by
      exact_mod_cast ArithmeticFunction.cocyclicDirichletCorrection_le_card_divisors_mul_pow hn2 d
    have hdiv_bound := hC d
    have hmul_pow : (d : ℝ) ^ (n - 2) / (d : ℝ) ^ n = ((d : ℝ) ^ 2)⁻¹ := by
      have hpow_split : (d : ℝ) ^ n = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 := by
        rw [← pow_add, show n - 2 + 2 = n by omega]
      rw [hpow_split]
      field_simp [hd_pos.ne']
    calc
      (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n
        ≤ ((d.divisors.card : ℝ) * (d : ℝ) ^ (n - 2)) / (d : ℝ) ^ n := by gcongr
      _ = (d.divisors.card : ℝ) * ((d : ℝ) ^ (n - 2) / (d : ℝ) ^ n) := by ring
      _ ≤ (C * (d : ℝ) ^ (1 / 2 : ℝ)) * ((d : ℝ) ^ 2)⁻¹ := by rw [hmul_pow]; gcongr
      _ = C * ((d : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) ^ (2 : ℝ))⁻¹) := by norm_cast; ring
      _ = C * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          congr 1
          rw [← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos]
          norm_num

private noncomputable def cocyclicCorrectionDirichlet (n : ℕ) : ArithmeticFunction ℝ where
  toFun d := (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n
  map_zero' := by simp

private lemma isMultiplicative_cocyclicCorrectionDirichlet (n : ℕ) :
    (cocyclicCorrectionDirichlet n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [cocyclicCorrectionDirichlet], fun {x y} _ _ hxy ↦ ?_⟩
  simp only [cocyclicCorrectionDirichlet, ArithmeticFunction.coe_mk]
  rw [(ArithmeticFunction.isMultiplicative_cocyclicDirichletCorrection n).map_mul_of_coprime hxy]
  push_cast
  rw [mul_pow]
  ring

/-- Convergence (`HasProd`) of the Nguyen–Shparlinski Euler product to the Dirichlet series
`∑' d, g_n(d) / d ^ n` for all `1 ≤ n`. -/
theorem hasProd_nguyenShparlinskiConst {n : ℕ} (hn : 1 ≤ n) :
    HasProd
      (fun p : Nat.Primes ↦ 1 + ((p : ℝ) ^ (n - 1) - 1) / ((p : ℝ) ^ (n + 1) - (p : ℝ) ^ n))
      (∑' d : ℕ, (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n) := by
  have hsum_norm : Summable (fun d : ℕ ↦ ‖cocyclicCorrectionDirichlet n d‖) := by
    refine (summable_cocyclicDirichletCorrection_div_pow hn).congr fun d ↦ ?_
    change (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n =
      ‖(ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n‖
    rw [Real.norm_of_nonneg (by positivity)]
  have hEP := (isMultiplicative_cocyclicCorrectionDirichlet n).eulerProduct_hasProd hsum_norm
  refine hEP.congr_fun fun p ↦ ?_
  have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) →
      cocyclicCorrectionDirichlet n ((p : ℕ) ^ e) = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hnot : ¬ Squarefree ((p : ℕ) ^ e) := fun hsf ↦
      p.prop.not_isUnit (hsf (p : ℕ) ⟨(p : ℕ) ^ (e - 2), by
        rw [← sq, ← pow_add, show 2 + (e - 2) = e by omega]⟩)
    simp [cocyclicCorrectionDirichlet,
      ArithmeticFunction.cocyclicDirichletCorrection_apply_of_not_squarefree n hnot]
  rw [tsum_eq_sum (s := {0, 1}) hzero, Finset.sum_pair zero_ne_one, pow_zero, pow_one,
    (isMultiplicative_cocyclicCorrectionDirichlet n).map_one]
  simp only [cocyclicCorrectionDirichlet, ArithmeticFunction.coe_mk]
  rw [euler_factor_eq_div_pow n p]

/-- Multipliability of the Nguyen–Shparlinski Euler product for all `1 ≤ n`. -/
theorem multipliable_nguyenShparlinskiConst {n : ℕ} (hn : 1 ≤ n) :
    Multipliable
      (fun p : Nat.Primes ↦ 1 + ((p : ℝ) ^ (n - 1) - 1) / ((p : ℝ) ^ (n + 1) - (p : ℝ) ^ n)) :=
  (hasProd_nguyenShparlinskiConst hn).multipliable

/-- Equality between the Euler product `nguyenShparlinskiConst n` and the Dirichlet series
`∑' d, g_n(d) / d ^ n` for all `1 ≤ n`. -/
theorem nguyenShparlinskiConst_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    nguyenShparlinskiConst n =
      ∑' d : ℕ, (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n :=
  (hasProd_nguyenShparlinskiConst hn).tprod_eq

/-- Lower bound `1 ≤ nguyenShparlinskiConst n` for all `1 ≤ n`. -/
theorem one_le_nguyenShparlinskiConst {n : ℕ} (hn : 1 ≤ n) : 1 ≤ nguyenShparlinskiConst n := by
  rw [nguyenShparlinskiConst_eq_tsum hn]
  have hsum := summable_cocyclicDirichletCorrection_div_pow hn
  simpa using hsum.le_tsum 1 fun _ _ ↦ by positivity

private lemma pow_succ_le_pow_succ_add_mul (K m : ℕ) :
    (K + 1) ^ (m + 1) ≤ K ^ (m + 1) + (m + 1) * (K + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (K + 1) ^ (m + 2) ≤ (K ^ (m + 1) + (m + 1) * (K + 1) ^ m) * (K + 1) := by
      rw [pow_succ (K + 1) (m + 1)]
      exact Nat.mul_le_mul_right (K + 1) ih
    have hpow_le : K ^ (m + 1) ≤ (K + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ K) _
    calc
      (K + 1) ^ (m + 2) ≤ (K ^ (m + 1) + (m + 1) * (K + 1) ^ m) * (K + 1) := hmul
      _ = K ^ (m + 2) + K ^ (m + 1) + (m + 1) * (K + 1) ^ (m + 1) := by
          rw [add_mul, pow_succ K (m + 1), mul_assoc, ← pow_succ (K + 1) m]
          ring
      _ ≤ K ^ (m + 2) + (K + 1) ^ (m + 1) + (m + 1) * (K + 1) ^ (m + 1) := by gcongr
      _ = K ^ (m + 2) + (m + 2) * (K + 1) ^ (m + 1) := by ring

private lemma pow_succ_add_mul_le_pow_succ (K m : ℕ) :
    (K + 1) ^ (m + 1) + (m + 1) * (K + 1) ^ m ≤ (K + 2) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : (K + 1) ^ (m + 1) * (K + 2) + (m + 1) * (K + 1) ^ m * (K + 2) ≤
        (K + 2) ^ (m + 2) := by
      rw [← add_mul, pow_succ (K + 2) (m + 1)]
      exact Nat.mul_le_mul_right (K + 2) ih
    calc
      (K + 1) ^ (m + 2) + (m + 2) * (K + 1) ^ (m + 1)
        = (K + 1) ^ (m + 1) * (K + 2) + (m + 1) * ((K + 1) ^ m * (K + 1)) := by
            rw [pow_succ (K + 1) (m + 1), pow_succ (K + 1) m]
            ring
      _ ≤ (K + 1) ^ (m + 1) * (K + 2) + (m + 1) * ((K + 1) ^ m * (K + 2)) := by
            gcongr
            omega
      _ = (K + 1) ^ (m + 1) * (K + 2) + (m + 1) * (K + 1) ^ m * (K + 2) := by ring
      _ ≤ (K + 2) ^ (m + 2) := h2

private lemma sum_Icc_pow_bounds {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    K ^ n ≤ n * ∑ k ∈ Finset.Icc 1 K, k ^ (n - 1) ∧
      n * ∑ k ∈ Finset.Icc 1 K, k ^ (n - 1) ≤ (K + 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), mul_add, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · calc
        (K + 1) ^ (m + 1) ≤ K ^ (m + 1) + (m + 1) * (K + 1) ^ m :=
          pow_succ_le_pow_succ_add_mul K m
        _ ≤ (m + 1) * ∑ k ∈ Finset.Icc 1 K, k ^ m + (m + 1) * (K + 1) ^ m := by gcongr; exact ih.1
    · calc
        (m + 1) * ∑ k ∈ Finset.Icc 1 K, k ^ m + (m + 1) * (K + 1) ^ m
          ≤ (K + 1) ^ (m + 1) + (m + 1) * (K + 1) ^ m := by gcongr; exact ih.2
        _ ≤ (K + 2) ^ (m + 1) := pow_succ_add_mul_le_pow_succ K m

private lemma abs_sum_Icc_pow_sub_div_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    |(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ) ^ (n - 1)) - x ^ n / (n : ℝ)| ≤
      (2 : ℝ) ^ (n - 1) * x ^ (n - 1) := by
  set K := ⌊x⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_le : (K : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbounds := sum_Icc_pow_bounds hn K
  have hlo_real : (K : ℝ) ^ n / (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (n - 1) := by
    rw [div_le_iff₀ hn_pos]
    have hc : ((K ^ n : ℕ) : ℝ) ≤ ((n * ∑ k ∈ Finset.Icc 1 K, k ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hbounds.1
    push_cast at hc
    linarith
  have hhi_real : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (n - 1) ≤ ((K : ℝ) + 1) ^ n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hc : ((n * ∑ k ∈ Finset.Icc 1 K, k ^ (n - 1) : ℕ) : ℝ) ≤ (((K + 1) ^ n : ℕ) : ℝ) := by
      exact_mod_cast hbounds.2
    push_cast at hc
    linarith
  have hx_lo : (K : ℝ) ^ n / (n : ℝ) ≤ x ^ n / (n : ℝ) := by gcongr
  have hx_hi : x ^ n / (n : ℝ) ≤ ((K : ℝ) + 1) ^ n / (n : ℝ) := by gcongr
  have habs_diff : |(∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (n - 1)) - x ^ n / (n : ℝ)| ≤
      (((K : ℝ) + 1) ^ n - (K : ℝ) ^ n) / (n : ℝ) := by
    rw [sub_div, abs_le]
    constructor <;> linarith
  have hstep_nat : (K + 1) ^ n ≤ K ^ n + n * (K + 1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using pow_succ_le_pow_succ_add_mul K m
  have hstep_real : ((K : ℝ) + 1) ^ n - (K : ℝ) ^ n ≤ (n : ℝ) * ((K : ℝ) + 1) ^ (n - 1) := by
    have hc : (((K + 1) ^ n : ℕ) : ℝ) ≤ ((K ^ n + n * (K + 1) ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hstep_nat
    push_cast at hc
    linarith
  have hK1_le : (K : ℝ) + 1 ≤ 2 * x := by linarith
  calc
    |(∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (n - 1)) - x ^ n / (n : ℝ)|
      ≤ (((K : ℝ) + 1) ^ n - (K : ℝ) ^ n) / (n : ℝ) := habs_diff
    _ ≤ ((n : ℝ) * ((K : ℝ) + 1) ^ (n - 1)) / (n : ℝ) := by gcongr
    _ = ((K : ℝ) + 1) ^ (n - 1) := by field_simp [hn_pos.ne']
    _ ≤ (2 * x) ^ (n - 1) := by gcongr
    _ = (2 : ℝ) ^ (n - 1) * x ^ (n - 1) := by rw [mul_pow]

private lemma sum_cocyclicCountArith_eq_conv_sub {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 1 ≤ V) :
    (∑ m ∈ Finset.Icc 1 ⌊V⌋₊, (ArithmeticFunction.cocyclicCountArith n m : ℝ)) -
        (nguyenShparlinskiConst n / (n : ℝ)) * V ^ n =
      (∑ d ∈ Finset.Icc 1 ⌊V⌋₊,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          ((∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) - (V / (d : ℝ)) ^ n / (n : ℝ))) -
        (V ^ n / (n : ℝ)) *
          ∑' i : ℕ,
            (ArithmeticFunction.cocyclicDirichletCorrection n (i + (⌊V⌋₊ + 1)) : ℝ) /
              ((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ n := by
  set M := ⌊V⌋₊
  have hIcc_eq_Ioc : Finset.Icc 1 M = Finset.Ioc 0 M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hconv : ∑ m ∈ Finset.Icc 1 M, (ArithmeticFunction.cocyclicCountArith n m : ℝ) =
      ∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ) ^ (n - 1) := by
    have hnat_eq : ∑ m ∈ Finset.Ioc 0 M, ArithmeticFunction.cocyclicCountArith n m =
        ∑ d ∈ Finset.Ioc 0 M,
          ArithmeticFunction.cocyclicDirichletCorrection n d *
            ∑ k ∈ Finset.Ioc 0 (M / d), (ArithmeticFunction.pow (n - 1) k) := by
      rw [← ArithmeticFunction.pow_mul_cocyclicDirichletCorrection_eq hn, mul_comm,
        ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    have hcast_eq := congrArg (Nat.cast (R := ℝ)) hnat_eq
    push_cast at hcast_eq
    rw [hIcc_eq_Ioc, hcast_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    have hIcc_d : Finset.Icc 1 (M / d) = Finset.Ioc 0 (M / d) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hIcc_d]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [ArithmeticFunction.pow_apply, hk0]
  have hsplit_tsum :
      nguyenShparlinskiConst n =
        (∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n) +
          ∑' i : ℕ,
            (ArithmeticFunction.cocyclicDirichletCorrection n (i + (M + 1)) : ℝ) /
              ((i + (M + 1) : ℕ) : ℝ) ^ n := by
    rw [nguyenShparlinskiConst_eq_tsum hn,
      ← (summable_cocyclicDirichletCorrection_div_pow hn).sum_add_tsum_nat_add (M + 1)]
    congr 1
    have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, Nat.cast_zero,
      zero_div, zero_add]
  have hprod_sum :
      (∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n) / (n : ℝ) *
          V ^ n =
      ∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          ((V / (d : ℝ)) ^ n / (n : ℝ)) := by
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_pow]
    ring
  rw [hconv, hsplit_tsum, add_div, add_mul, hprod_sum]
  have hsub_sum :
      ∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          ((∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ) ^ (n - 1)) - (V / (d : ℝ)) ^ n / (n : ℝ)) =
      (∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          ∑ k ∈ Finset.Icc 1 (M / d), (k : ℝ) ^ (n - 1)) -
        ∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
            ((V / (d : ℝ)) ^ n / (n : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsub_sum]
  have _ := hV
  ring

private lemma nonneg_of_card_divisors_le {δ C : ℝ}
    (hC : ∀ d : ℕ, (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ δ) : 0 ≤ C := by
  have h0 := hC 1
  simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h0
  linarith

private lemma cocyclicDirichletCorrection_rpow_le {n : ℕ} (hn2 : 2 ≤ n) {δ C : ℝ}
    (hC : ∀ d : ℕ, (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ δ) (d : ℕ) :
    (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) ≤
      C * (d : ℝ) ^ δ * (d : ℝ) ^ (n - 2) := by
  have hc : (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) ≤
      (d.divisors.card : ℝ) * (d : ℝ) ^ (n - 2) := by
    exact_mod_cast ArithmeticFunction.cocyclicDirichletCorrection_le_card_divisors_mul_pow hn2 d
  exact hc.trans (mul_le_mul_of_nonneg_right (hC d) (by positivity))

private lemma rpow_div_self_eq (x δ : ℝ) (hx : 0 < x) :
    x ^ δ / x = x ^ (2 * δ) * (x ^ (1 + δ))⁻¹ := by
  conv_lhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
  rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 1; ring

private lemma rpow_div_sq_eq (x δ : ℝ) (hx : 0 < x) :
    x ^ δ / x ^ 2 = x ^ (2 * δ - 1) * (x ^ (1 + δ))⁻¹ := by
  rw [div_eq_mul_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le,
    ← Real.rpow_neg hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
  congr 1; norm_num; ring

private lemma norm_conv_err_le {n : ℕ} (hn2 : 2 ≤ n) {δ C V : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ d : ℕ, (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ δ)
    (hK_sum : Summable (fun d : ℕ ↦ ((d : ℝ) ^ (1 + δ))⁻¹)) (hV : 1 ≤ V) :
    ‖∑ d ∈ Finset.Icc 1 ⌊V⌋₊,
      (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
        ((∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) - (V / (d : ℝ)) ^ n / (n : ℝ))‖ ≤
      C * (2 : ℝ) ^ (n - 1) * (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) * V ^ ((n : ℝ) - 1 + 2 * δ) := by
  have hV_pos : 0 < V := by linarith
  have hM_le_V : (⌊V⌋₊ : ℝ) ≤ V := Nat.floor_le hV_pos.le
  have hC0 : 0 ≤ C := nonneg_of_card_divisors_le hC
  have hterm_le : ∀ d ∈ Finset.Icc 1 ⌊V⌋₊,
      ‖(ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
        ((∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) - (V / (d : ℝ)) ^ n / (n : ℝ))‖ ≤
        (C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1 + 2 * δ)) * ((d : ℝ) ^ (1 + δ))⁻¹ := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdM : d ≤ ⌊V⌋₊ := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd_le_V : (d : ℝ) ≤ V := (by exact_mod_cast hdM : (d : ℝ) ≤ ⌊V⌋₊).trans hM_le_V
    have hinner := abs_sum_Icc_pow_sub_div_le (by omega : 1 ≤ n) ((one_le_div hd_pos).mpr hd_le_V)
    rw [Nat.floor_div_natCast V d] at hinner
    have hgn := cocyclicDirichletCorrection_rpow_le hn2 hC d
    have hd_rpow : (d : ℝ) ^ (2 * δ) ≤ V ^ (2 * δ) :=
      Real.rpow_le_rpow hd_pos.le hd_le_V (by positivity)
    have hpow_nat : (V / (d : ℝ)) ^ (n - 1) = V ^ ((n : ℝ) - 1) / (d : ℝ) ^ (n - 1) := by
      rw [div_pow, ← Real.rpow_natCast V (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hpow_d : (d : ℝ) ^ (n - 1) = (d : ℝ) ^ (n - 2) * (d : ℝ) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hrpow_V : V ^ ((n : ℝ) - 1) * V ^ (2 * δ) = V ^ ((n : ℝ) - 1 + 2 * δ) :=
      (Real.rpow_add hV_pos _ _).symm
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    calc
      (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
          |(∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) - (V / (d : ℝ)) ^ n / (n : ℝ)|
        ≤ (C * (d : ℝ) ^ δ * (d : ℝ) ^ (n - 2)) *
            ((2 : ℝ) ^ (n - 1) * (V / (d : ℝ)) ^ (n - 1)) :=
          mul_le_mul hgn hinner (abs_nonneg _) (by positivity)
      _ = C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1) * ((d : ℝ) ^ δ / (d : ℝ)) := by
          rw [hpow_nat, hpow_d]; field_simp [hd_pos.ne']
      _ = C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1) *
            ((d : ℝ) ^ (2 * δ) * ((d : ℝ) ^ (1 + δ))⁻¹) := by
          rw [rpow_div_self_eq (d : ℝ) δ hd_pos]
      _ ≤ C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1) *
            (V ^ (2 * δ) * ((d : ℝ) ^ (1 + δ))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_rpow (by positivity))
            (by positivity)
      _ = (C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1 + 2 * δ)) * ((d : ℝ) ^ (1 + δ))⁻¹ := by
          rw [← hrpow_V]; ring
  calc
    ‖∑ d ∈ Finset.Icc 1 ⌊V⌋₊, _‖
      ≤ ∑ d ∈ Finset.Icc 1 ⌊V⌋₊,
          ‖(ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
            ((∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) -
              (V / (d : ℝ)) ^ n / (n : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊V⌋₊,
          (C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1 + 2 * δ)) *
            ((d : ℝ) ^ (1 + δ))⁻¹ := Finset.sum_le_sum hterm_le
    _ = (C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1 + 2 * δ)) *
          ∑ d ∈ Finset.Icc 1 ⌊V⌋₊, ((d : ℝ) ^ (1 + δ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (C * (2 : ℝ) ^ (n - 1) * V ^ ((n : ℝ) - 1 + 2 * δ)) *
          (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) := by
        gcongr; exact hK_sum.sum_le_tsum (Finset.Icc 1 ⌊V⌋₊) fun _ _ ↦ by positivity
    _ = C * (2 : ℝ) ^ (n - 1) * (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) *
          V ^ ((n : ℝ) - 1 + 2 * δ) := by ring

private lemma norm_tail_err_le {n : ℕ} (hn2 : 2 ≤ n) {δ C V : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hC : ∀ d : ℕ, (d.divisors.card : ℝ) ≤ C * (d : ℝ) ^ δ)
    (hK_sum : Summable (fun d : ℕ ↦ ((d : ℝ) ^ (1 + δ))⁻¹)) (hV : 1 ≤ V) :
    ‖(V ^ n / (n : ℝ)) *
      ∑' i : ℕ,
        (ArithmeticFunction.cocyclicDirichletCorrection n (i + (⌊V⌋₊ + 1)) : ℝ) /
          ((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ n‖ ≤
      (C / (n : ℝ)) * (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) * V ^ ((n : ℝ) - 1 + 2 * δ) := by
  have hV_pos : 0 < V := by linarith
  have htail_sum := (summable_cocyclicDirichletCorrection_div_pow (by omega : 1 ≤ n)).comp_injective
    (add_left_injective (⌊V⌋₊ + 1))
  have htail_rhs_sum := (hK_sum.comp_injective (add_left_injective (⌊V⌋₊ + 1))).mul_left
    (C * V ^ (2 * δ - 1))
  have hC0 : 0 ≤ C := nonneg_of_card_divisors_le hC
  have htail_le :
      ∑' i : ℕ,
        (ArithmeticFunction.cocyclicDirichletCorrection n (i + (⌊V⌋₊ + 1)) : ℝ) /
          ((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ n ≤
        ∑' i : ℕ, (C * V ^ (2 * δ - 1)) * (((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ (1 + δ))⁻¹ := by
    refine htail_sum.tsum_le_tsum (fun i ↦ ?_) htail_rhs_sum
    set d := i + (⌊V⌋₊ + 1)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hV_lt : V < (⌊V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V
    have hV_le_d : V ≤ (d : ℝ) := by
      have hM1 : (⌊V⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : ⌊V⌋₊ + 1 ≤ d)
      linarith
    have hgn := cocyclicDirichletCorrection_rpow_le hn2 hC d
    have hpow_d : (d : ℝ) ^ n = (d : ℝ) ^ (n - 2) * (d : ℝ) ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    have hneg_exp : (d : ℝ) ^ (2 * δ - 1) ≤ V ^ (2 * δ - 1) :=
      Real.rpow_le_rpow_of_nonpos hV_pos hV_le_d (by linarith)
    calc
      (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) / (d : ℝ) ^ n
        ≤ (C * (d : ℝ) ^ δ * (d : ℝ) ^ (n - 2)) / (d : ℝ) ^ n := by gcongr
      _ = C * ((d : ℝ) ^ δ / (d : ℝ) ^ 2) := by rw [hpow_d]; field_simp [hd_pos.ne']
      _ = C * ((d : ℝ) ^ (2 * δ - 1) * ((d : ℝ) ^ (1 + δ))⁻¹) := by
          rw [rpow_div_sq_eq (d : ℝ) δ hd_pos]
      _ ≤ C * (V ^ (2 * δ - 1) * ((d : ℝ) ^ (1 + δ))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg_exp (by positivity)) hC0
      _ = (C * V ^ (2 * δ - 1)) * ((d : ℝ) ^ (1 + δ))⁻¹ := by ring
  have hK_shift : ∑' i : ℕ, (((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ (1 + δ))⁻¹ ≤
      ∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹ := by
    have hadd := hK_sum.sum_add_tsum_nat_add (⌊V⌋₊ + 1)
    have hs_nonneg : 0 ≤ ∑ d ∈ Finset.range (⌊V⌋₊ + 1), ((d : ℝ) ^ (1 + δ))⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have htail_nonneg : 0 ≤ ∑' i : ℕ,
      (ArithmeticFunction.cocyclicDirichletCorrection n (i + (⌊V⌋₊ + 1)) : ℝ) /
        ((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ n := tsum_nonneg fun _ ↦ by positivity
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg htail_nonneg]
  calc
    (V ^ n / (n : ℝ)) * _
      ≤ (V ^ n / (n : ℝ)) *
          ∑' i : ℕ, (C * V ^ (2 * δ - 1)) * (((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ (1 + δ))⁻¹ := by gcongr
    _ = (V ^ n / (n : ℝ)) *
          ((C * V ^ (2 * δ - 1)) * ∑' i : ℕ, (((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ (1 + δ))⁻¹) := by
        rw [tsum_mul_left]
    _ ≤ (V ^ n / (n : ℝ)) * ((C * V ^ (2 * δ - 1)) * ∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) := by
        gcongr
    _ = (C / (n : ℝ)) * (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) * (V ^ (n : ℝ) * V ^ (2 * δ - 1)) := by
        rw [Real.rpow_natCast]; ring
    _ = (C / (n : ℝ)) * (∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹) * V ^ ((n : ℝ) - 1 + 2 * δ) := by
        rw [← Real.rpow_add hV_pos, show (n : ℝ) + (2 * δ - 1) = (n : ℝ) - 1 + 2 * δ by ring]

/-- Nguyen–Shparlinski asymptotic formula for the summatory function of co-cyclic sublattices:
for every `n ≥ 1` and `ε > 0`,
`∑ m ∈ Icc 1 ⌊V⌋₊, cocyclicCountArith n m = (ϑ_n / n) * V ^ n + O(V ^ (n - 1 + ε))`
as `V → ∞`. -/
theorem isBigO_sum_cocyclicCountArith_sub {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop
      (fun V : ℝ ↦
        (∑ m ∈ Finset.Icc 1 ⌊V⌋₊, (ArithmeticFunction.cocyclicCountArith n m : ℝ)) -
          (nguyenShparlinskiConst n / (n : ℝ)) * V ^ n)
      (fun V : ℝ ↦ V ^ ((n : ℝ) - 1 + ε)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atTop.mpr ⟨1, fun V hV ↦ ?_⟩⟩
    have hV0 : 0 ≤ V := by linarith
    have hsum1 : ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        (ArithmeticFunction.cocyclicCountArith 1 m : ℝ) = (⌊V⌋₊ : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc 1 ⌊V⌋₊,
          (ArithmeticFunction.cocyclicCountArith 1 m : ℝ) = 1 := fun m hm ↦ by
        rw [ArithmeticFunction.cocyclicCountArith_one_left
          (by have := (Finset.mem_Icc.mp hm).1; omega)]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]; simp
    rw [hsum1, nguyenShparlinskiConst_one, Nat.cast_one, div_one, one_mul, pow_one]
    have hfloor_le : (⌊V⌋₊ : ℝ) ≤ V := Nat.floor_le hV0
    have hV_lt : V < (⌊V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V
    have hnorm1 : ‖(⌊V⌋₊ : ℝ) - V‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [show (1 : ℝ) - 1 + ε = ε by ring, Real.norm_of_nonneg (Real.rpow_nonneg hV0 ε), one_mul]
    exact hnorm1.trans (Real.one_le_rpow hV hε.le)
  · set δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_eps : 2 * δ ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
    obtain ⟨C, _, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ_pos
    have hK_sum : Summable (fun d : ℕ ↦ ((d : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    set K : ℝ := ∑' d : ℕ, ((d : ℝ) ^ (1 + δ))⁻¹
    have hK_nonneg : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
    rw [Asymptotics.isBigO_iff]
    refine ⟨(C * (2 : ℝ) ^ (n - 1) + C / (n : ℝ)) * K,
      eventually_atTop.mpr ⟨1, fun V hV ↦ ?_⟩⟩
    have hV_pos : 0 < V := by linarith
    have hrpow_mono : V ^ ((n : ℝ) - 1 + 2 * δ) ≤ V ^ ((n : ℝ) - 1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hV (by linarith)
    rw [sum_cocyclicCountArith_eq_conv_sub hn hV,
      Real.norm_of_nonneg (Real.rpow_nonneg hV_pos.le _)]
    calc
      ‖_ - _‖ ≤ ‖∑ d ∈ Finset.Icc 1 ⌊V⌋₊,
          (ArithmeticFunction.cocyclicDirichletCorrection n d : ℝ) *
            ((∑ k ∈ Finset.Icc 1 (⌊V⌋₊ / d), (k : ℝ) ^ (n - 1)) -
              (V / (d : ℝ)) ^ n / (n : ℝ))‖ +
          ‖(V ^ n / (n : ℝ)) *
            ∑' i : ℕ,
              (ArithmeticFunction.cocyclicDirichletCorrection n (i + (⌊V⌋₊ + 1)) : ℝ) /
                ((i + (⌊V⌋₊ + 1) : ℕ) : ℝ) ^ n‖ := norm_sub_le _ _
      _ ≤ C * (2 : ℝ) ^ (n - 1) * K * V ^ ((n : ℝ) - 1 + 2 * δ) +
            (C / (n : ℝ)) * K * V ^ ((n : ℝ) - 1 + 2 * δ) :=
          add_le_add (norm_conv_err_le hn2 hδ_pos.le hC hK_sum hV)
            (norm_tail_err_le hn2 hδ_le_quarter hC hK_sum hV)
      _ = (C * (2 : ℝ) ^ (n - 1) + C / (n : ℝ)) * K * V ^ ((n : ℝ) - 1 + 2 * δ) := by ring
      _ ≤ (C * (2 : ℝ) ^ (n - 1) + C / (n : ℝ)) * K * V ^ ((n : ℝ) - 1 + ε) := by gcongr
end NguyenShparlinski
end ZLattice
end Papers.arxiv_2310_12519
