module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Arseniev, Dmitry Guskov, Richik
   Sengupta, Jacob Biamonte, Igor Zacharov, "Tridiagonal matrix decomposition for Hamiltonian
   simulation on a quantum computer", arXiv:2310.00121, https://arxiv.org/abs/2310.00121, DOI:
   https://doi.org/10.1103/PhysRevA.109.052629. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00121.Commutation
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Matrix Pauli Decompositions and Weight Formulae

This module formalizes Section 3, Section 3.2, and Appendices A.1–A.3 of `arXiv:2310.00121`.

## Main definitions

- `IsUpperLDiagonal`: predicate for upper `l`-diagonal matrices.
- `IsTridiagonal`: predicate for tridiagonal matrices.
- `diagPart`, `superDiagPart`, `subDiagPart`, `offDiagPart`: decomposition of a tridiagonal
  matrix into diagonal, superdiagonal, and subdiagonal components.
- `pauliSupport`: the `Finset` of `2^n × 2^n` Pauli strings with nonzero decomposition
  coefficient in a matrix `B`.

## Main results

- `pauliCoeff_of_isUpperLDiagonal`, `exists_binEncode_add_eq_xor_of_pauliCoeff_ne_zero`:
  Appendix Lemma 1.
- `exists_selectorBits_of_binEncode_succ`: binary carry characterization of `BIN(p + 1) ⊕ BIN(p)`.
- `theorem_decomposition_arbitrary_tridiagonal`: Theorem 1.
- `theorem_real_tridiagonal_matrix`: Theorem 2.
- `corollary_real_symmetric_tridiagonal`: Corollary 2.
- `pauliCoeff_diag_eq`, `pauliCoeff_offDiag_eq`: decomposition weight formulae.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix

/-! ### Band matrices: upper `l`-diagonal and tridiagonal matrices -/

/-- A square `N × N` matrix is upper `l`-diagonal if every entry `(i, j)` with `j ≠ i + l`
vanishes (`\label{eq: l-diagonal}`, `main.tex:532-554`). -/
def IsUpperLDiagonal {N : ℕ} {R : Type*} [Zero R] (l : ℕ)
    (B : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, (j : ℕ) ≠ (i : ℕ) + l → B i j = 0

/-- A square `N × N` matrix is tridiagonal if every entry `(i, j)` with `|i - j| > 1`
vanishes (`\label{B_tridiag}`, `main.tex:162-175`). -/
def IsTridiagonal {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → B i j = 0

/-- Characterization of `IsTridiagonal` in terms of off-tridiagonal entries vanishing. -/
theorem isTridiagonal_iff {N : ℕ} {R : Type*} [Zero R]
    {B : Matrix (Fin N) (Fin N) R} :
    IsTridiagonal B ↔
      ∀ i j : Fin N, (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) → B i j = 0 := by
  rfl

/-- Diagonal part `D` of a matrix `B` (`main.tex:265`). -/
def diagPart {N : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if i = j then B i j else 0

/-- Upper `1`-diagonal (superdiagonal) part of `B`. -/
def superDiagPart {N : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then B i j else 0

/-- Lower `1`-diagonal (subdiagonal) part of `B`. -/
def subDiagPart {N : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then B i j else 0

/-- Off-diagonal tridiagonal part `F = B - D` (`main.tex:265`). -/
def offDiagPart {N : ℕ} {R : Type*} [AddZeroClass R] (B : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  superDiagPart B + subDiagPart B

/-- The `Finset` of `2^n × 2^n` Pauli strings entering the Pauli decomposition of `B` with
nonzero coefficient. -/
noncomputable def pauliSupport {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact ((Finset.univ : Finset (BitString n × BitString n)).filter
    fun p ↦ pauliCoeff B p.1 p.2 ≠ 0).image fun p ↦ walshMatrix p.1 p.2

theorem mem_pauliSupport_iff {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ pauliSupport B ↔
      ∃ x z : BitString n, pauliCoeff B x z ≠ 0 ∧ walshMatrix x z = P := by
  classical
  simp [pauliSupport]

theorem card_pauliSupport_eq_card_filter {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (pauliSupport B).card =
      ((Finset.univ : Finset (BitString n × BitString n)).filter
        fun p ↦ pauliCoeff B p.1 p.2 ≠ 0).card := by
  classical
  exact Finset.card_image_of_injective _ walshMatrix_injective

theorem isUpperLDiagonal_diagPart {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) : IsUpperLDiagonal 0 (diagPart B) := by
  intro i j hij
  simp only [diagPart, Matrix.of_apply]
  have hne : i ≠ j := by
    intro h
    apply hij
    simp [h]
  exact ite_eq_right hne

theorem isUpperLDiagonal_superDiagPart {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) : IsUpperLDiagonal 1 (superDiagPart B) := by
  intro i j hij
  simp only [superDiagPart, Matrix.of_apply]
  exact ite_eq_right hij

theorem isUpperLDiagonal_transpose_subDiagPart {N : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin N) (Fin N) R) : IsUpperLDiagonal 1 (subDiagPart B)ᵀ := by
  intro i j hij
  simp only [transpose_apply, subDiagPart, Matrix.of_apply]
  exact ite_eq_right hij

theorem IsTridiagonal.eq_diag_add_super_add_sub {N : ℕ} {R : Type*} [AddCommMonoid R]
    {B : Matrix (Fin N) (Fin N) R} (hB : IsTridiagonal B) :
    B = diagPart B + superDiagPart B + subDiagPart B := by
  ext i j
  simp only [Matrix.add_apply, diagPart, superDiagPart, subDiagPart, Matrix.of_apply]
  by_cases h0 : i = j
  · subst h0
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h0 (Fin.ext h)
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, zero_add, add_zero]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, zero_add, zero_add]
      · have hout : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero, hB i j hout]

theorem IsTridiagonal.map_ofReal {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : IsTridiagonal B) : IsTridiagonal (B.map Complex.ofReal) := by
  intro i j hij
  simp [hB i j hij]

/-! ### Appendix Lemma 1 -/

/-- Exact coefficient formula for an upper `l`-diagonal matrix (`main.tex:606`). -/
theorem pauliCoeff_of_isUpperLDiagonal {n l : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hB : IsUpperLDiagonal l B)
    (x z : BitString n) :
    pauliCoeff B x z =
      ∑ p : Fin (2 ^ n),
        if h : (p : ℕ) + l < 2 ^ n then
          if binEncode n ⟨(p : ℕ) + l, h⟩ =
              bitStringPow (fun i ↦ !(binEncode n p i)) x then
            Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z (binEncode n p) *
              B p ⟨(p : ℕ) + l, h⟩
          else 0
        else 0 := by
  rw [pauliCoeff_eq_sum, ← Equiv.sum_comp (binEncode n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [equivFin_binEncode, bitStringPow_not_eq_add]
  set q : Fin (2 ^ n) := BitString.equivFin n (binEncode n p + x)
  by_cases hq : (q : ℕ) = (p : ℕ) + l
  · have hlt : (p : ℕ) + l < 2 ^ n := hq ▸ q.2
    have hqeq : q = ⟨(p : ℕ) + l, hlt⟩ := Fin.ext hq
    have hbin : binEncode n ⟨(p : ℕ) + l, hlt⟩ = binEncode n p + x := by
      rw [← hqeq]
      exact binEncode_equivFin _
    rw [dite_eq_left hlt, ite_eq_left hbin, hqeq]
  · rw [hB p q hq, mul_zero]
    by_cases hlt : (p : ℕ) + l < 2 ^ n
    · rw [dite_eq_left hlt]
      have hne : binEncode n ⟨(p : ℕ) + l, hlt⟩ ≠ binEncode n p + x := by
        intro heq
        apply hq
        have hfin : (⟨(p : ℕ) + l, hlt⟩ : Fin (2 ^ n)) = q := by
          have := congr_arg (BitString.equivFin n) heq
          simpa [equivFin_binEncode, q] using this
        exact (congr_arg Fin.val hfin).symm
      rw [ite_eq_right hne]
    · rw [dite_eq_right hlt]

/-- **Appendix Lemma 1** (`\label{lem: lem 1}`, `main.tex:557-564`):
if `B` is an upper `l`-diagonal `2^n × 2^n` matrix and `P = Ŵ(x, z)` enters the Pauli
decomposition of `B` non-trivially (`β_{x, z}(B) ≠ 0`), then there exists
`p ∈ {0, …, 2^n - 1 - l}` such that `BIN(p + l) = BIN(p) ⊕ x`. -/
theorem exists_binEncode_add_eq_xor_of_pauliCoeff_ne_zero {n l : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hB : IsUpperLDiagonal l B)
    {x z : BitString n} (hne : pauliCoeff B x z ≠ 0) :
    ∃ (p : ℕ) (hp : p + l < 2 ^ n),
      binEncode n ⟨p + l, hp⟩ =
        binEncode n ⟨p, Nat.lt_of_le_of_lt (Nat.le_add_right p l) hp⟩ + x := by
  rw [pauliCoeff_of_isUpperLDiagonal hB] at hne
  obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hlt : (p : ℕ) + l < 2 ^ n
  · rw [dite_eq_left hlt] at hp_ne
    by_cases heq : binEncode n ⟨(p : ℕ) + l, hlt⟩ =
        bitStringPow (fun i ↦ !(binEncode n p i)) x
    · refine ⟨(p : ℕ), hlt, ?_⟩
      rw [bitStringPow_not_eq_add] at heq
      simpa using heq
    · rw [ite_eq_right heq] at hp_ne
      exact (hp_ne rfl).elim
  · rw [dite_eq_right hlt] at hp_ne
    exact (hp_ne rfl).elim

/-! ### Binary carry characterization -/

private theorem mod_two_pow_eq_sub_one_of_testBit {p k : ℕ}
    (hall : ∀ j < k, p.testBit j = true) :
    p % 2 ^ k = 2 ^ k - 1 := by
  have hlt : p % 2 ^ k < 2 ^ k := Nat.mod_lt p (Nat.two_pow_pos k)
  have hsub : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one
  have hbin : binEncode k ⟨p % 2 ^ k, hlt⟩ = binEncode k ⟨2 ^ k - 1, hsub⟩ := by
    ext j
    rw [binEncode_apply, binEncode_apply]
    have h1 : (p % 2 ^ k).testBit j.1 = p.testBit j.1 := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true j.2, Bool.true_and]
    have h2 : (2 ^ k - 1).testBit j.1 = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true j.2
    rw [h1, h2, hall j.1 j.2]
  have hfin := (binEncode k).injective hbin
  exact congr_arg Fin.val hfin

/-- Binary carry lemma (`\label{eq: 1-diagonal solution}`, `main.tex:673-699`):
for `p + 1 < 2^n`, the bitwise XOR `BIN(p + 1) ⊕ BIN(p)` equals a selector bit string
`V_m^n` for some `1 ≤ m ≤ n`. -/
theorem exists_selectorBits_of_binEncode_succ {n p : ℕ} (hp : p + 1 < 2 ^ n)
    {x : BitString n}
    (hx : binEncode n ⟨p + 1, hp⟩ = binEncode n ⟨p, by omega⟩ + x) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ x = selectorBits n m := by
  have hex : ∃ k : ℕ, k < n ∧ p.testBit k = false := by
    by_contra hno
    push Not at hno
    have hmod : p % 2 ^ n = 2 ^ n - 1 :=
      mod_two_pow_eq_sub_one_of_testBit fun j hj ↦ by
        cases hb : p.testBit j
        · exact (hno j hj hb).elim
        · rfl
    rw [Nat.mod_eq_of_lt (by omega : p < 2 ^ n)] at hmod
    omega
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : k₀ < n ∧ p.testBit k₀ = false := Nat.find_spec hex
  have hk₀_lt : k₀ < n := hk₀_spec.1
  have hk₀_false : p.testBit k₀ = false := hk₀_spec.2
  have hk₀_min : ∀ j < k₀, p.testBit j = true := by
    intro j hj
    have hnot := Nat.find_min hex hj
    cases hb : p.testBit j
    · exact (hnot ⟨by omega, hb⟩).elim
    · rfl
  have hmod : p % 2 ^ k₀ = 2 ^ k₀ - 1 := mod_two_pow_eq_sub_one_of_testBit hk₀_min
  have heven_div : (p / 2 ^ k₀) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hk₀_false
    have hne1 : (p / 2 ^ k₀) % 2 ≠ 1 := by
      intro h1
      simp [h1] at hk₀_false
    omega
  set q : ℕ := (p / 2 ^ k₀) / 2
  have hp_div : p / 2 ^ k₀ = 2 * q := by omega
  have hp_eq : p = 2 * q * 2 ^ k₀ + (2 ^ k₀ - 1) := by
    have hdm := (Nat.div_add_mod p (2 ^ k₀)).symm
    rw [hp_div, hmod, mul_comm (2 ^ k₀)] at hdm
    exact hdm
  have hp1_eq : p + 1 = (2 * q + 1) * 2 ^ k₀ := by
    have hpos : 1 ≤ 2 ^ k₀ := Nat.one_le_two_pow
    calc
      p + 1 = 2 * q * 2 ^ k₀ + (2 ^ k₀ - 1 + 1) := by omega
      _ = 2 * q * 2 ^ k₀ + 2 ^ k₀ := by rw [Nat.sub_add_cancel hpos]
      _ = (2 * q + 1) * 2 ^ k₀ := by ring
  refine ⟨k₀ + 1, by omega, by omega, ?_⟩
  ext j
  have hxj : x j = (binEncode n ⟨p + 1, hp⟩ j ^^ binEncode n ⟨p, by omega⟩ j) := by
    have hsum : binEncode n ⟨p, by omega⟩ + binEncode n ⟨p + 1, hp⟩ = x := by
      rw [hx, ← add_assoc, BitString.add_self, zero_add]
    rw [← hsum]
    change (binEncode n ⟨p, by omega⟩ j ^^ binEncode n ⟨p + 1, hp⟩ j) = _
    exact Bool.xor_comm _ _
  rw [hxj, binEncode_apply, binEncode_apply]
  change ((p + 1).testBit j.1 ^^ p.testBit j.1) = decide ((j : ℕ) < k₀ + 1)
  by_cases hlt : (j : ℕ) < k₀
  · have hp_t : p.testBit j.1 = true := hk₀_min j.1 hlt
    have hp1_f : (p + 1).testBit j.1 = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hp1_eq]
      have hkpow : 2 ^ k₀ = 2 ^ (j : ℕ) * 2 ^ (k₀ - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      rw [hkpow, ← mul_assoc, mul_comm (2 * q + 1), mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have h2 : 2 ∣ 2 ^ (k₀ - (j : ℕ)) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      rw [ht]
      have hmod0 : ((2 * q + 1) * (2 * t)) % 2 = 0 := by
        have : (2 * q + 1) * (2 * t) = 2 * ((2 * q + 1) * t) := by ring
        rw [this]
        omega
      simp [hmod0]
    rw [hp1_f, hp_t]
    have hlt' : (j : ℕ) < k₀ + 1 := by omega
    simp [hlt']
  · by_cases heq : (j : ℕ) = k₀
    · rw [heq, hk₀_false]
      have hp1_t : (p + 1).testBit k₀ = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hp1_eq,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have : (2 * q + 1) % 2 = 1 := by omega
        simp [this]
      rw [hp1_t]
      simp
    · have hgt : k₀ < (j : ℕ) := by omega
      set r : ℕ := (j : ℕ) - (k₀ + 1)
      have hj_eq : (j : ℕ) = k₀ + 1 + r := by omega
      have hdiv1 : (p + 1) / 2 ^ (j : ℕ) = q / 2 ^ r := by
        rw [hj_eq, pow_add, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, hp1_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have : (2 * q + 1) / 2 = q := by omega
        rw [this]
      have hdiv0 : p / 2 ^ (j : ℕ) = q / 2 ^ r := by
        rw [hj_eq, pow_add, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, hp_eq, mul_comm (2 * q) (2 ^ k₀),
          Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos k₀) Nat.zero_lt_one), add_zero]
        have : (2 * q) / 2 = q := by omega
        rw [this]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        hdiv1, hdiv0, Bool.xor_self]
      have hnot : ¬((j : ℕ) < k₀ + 1) := by omega
      simp [hnot]

/-! ### Support inclusion for arbitrary, real, and real-symmetric tridiagonal matrices -/

/-- For any complex tridiagonal `2^n × 2^n` matrix `B`, if `β_{x, z}(B) ≠ 0`, then
`x = V_m^n` for some `m ≤ n`. -/
theorem exists_selectorBits_of_tridiag_pauliCoeff_ne_zero {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hB : IsTridiagonal B)
    {x z : BitString n} (hne : pauliCoeff B x z ≠ 0) :
    ∃ m : ℕ, m ≤ n ∧ x = selectorBits n m := by
  rw [hB.eq_diag_add_super_add_sub, pauliCoeff_add, pauliCoeff_add] at hne
  by_cases hD : pauliCoeff (diagPart B) x z ≠ 0
  · obtain ⟨p, hp, hbin⟩ :=
      exists_binEncode_add_eq_xor_of_pauliCoeff_ne_zero (isUpperLDiagonal_diagPart B) hD
    have hbin' : binEncode n ⟨p, hp⟩ = binEncode n ⟨p, hp⟩ + x := by simpa using hbin
    have hx0 : x = 0 := by
      have h1 := congr_arg (fun w ↦ binEncode n ⟨p, hp⟩ + w) hbin'
      simpa [← add_assoc, BitString.add_self] using h1.symm
    exact ⟨0, Nat.zero_le n, hx0.trans (selectorBits_zero n).symm⟩
  · push Not at hD
    rw [hD, zero_add] at hne
    by_cases hU : pauliCoeff (superDiagPart B) x z ≠ 0
    · obtain ⟨p, hp, hbin⟩ :=
        exists_binEncode_add_eq_xor_of_pauliCoeff_ne_zero (isUpperLDiagonal_superDiagPart B) hU
      obtain ⟨m, _, hmn, hsel⟩ := exists_selectorBits_of_binEncode_succ hp hbin
      exact ⟨m, hmn, hsel⟩
    · push Not at hU
      rw [hU, zero_add] at hne
      have hL : pauliCoeff (subDiagPart B)ᵀ x z ≠ 0 := by
        rw [pauliCoeff_transpose]
        refine mul_ne_zero ?_ hne
        exact pow_ne_zero _ (by norm_num)
      obtain ⟨p, hp, hbin⟩ :=
        exists_binEncode_add_eq_xor_of_pauliCoeff_ne_zero
          (isUpperLDiagonal_transpose_subDiagPart B) hL
      obtain ⟨m, _, hmn, hsel⟩ := exists_selectorBits_of_binEncode_succ hp hbin
      exact ⟨m, hmn, hsel⟩

/-- **Theorem 1 (Decomposition of an arbitrary Tridiagonal matrix)**
(`\label{theor: sets}`, `main.tex:184-202`):
for an arbitrary complex tridiagonal matrix `B ∈ ℂ^(2^n × 2^n)`:
1. every Pauli string with nonzero coefficient lies in the union `⋃_{m=0}^n S_{m, ±}^n`
   (`tridiagPauliSet n`);
2. the `n + 1` sets `S_{0, ±}^n, …, S_{n, ±}^n` are pairwise disjoint;
3. the total cardinality of their union is `(n + 1) * 2^n`;
4. `B` decomposes strictly over these sets, with at most `(n + 1) * 2^n` nonzero terms. -/
theorem theorem_decomposition_arbitrary_tridiagonal {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hB : IsTridiagonal B) :
    pauliSupport B ⊆ tridiagPauliSet n ∧
      (∀ m₁ ≤ n, ∀ m₂ ≤ n, m₁ ≠ m₂ → Disjoint (pauliSetAll n m₁) (pauliSetAll n m₂)) ∧
      (tridiagPauliSet n).card = (n + 1) * 2 ^ n ∧
      (pauliSupport B).card ≤ (n + 1) * 2 ^ n ∧
      B = ((2 ^ n : ℂ)⁻¹) •
        ∑ m ∈ Finset.range (n + 1), ∑ z : BitString n,
          pauliCoeff B (selectorBits n m) z • walshMatrix (selectorBits n m) z := by
  have hsub : pauliSupport B ⊆ tridiagPauliSet n := by
    intro P hP
    rw [mem_pauliSupport_iff] at hP
    rcases hP with ⟨x, z, hne, rfl⟩
    obtain ⟨m, hmn, rfl⟩ := exists_selectorBits_of_tridiag_pauliCoeff_ne_zero hB hne
    rw [mem_tridiagPauliSet_iff]
    exact ⟨m, hmn, mem_pauliSetAll_iff.mpr ⟨z, rfl⟩⟩
  refine ⟨hsub, fun m₁ h₁ m₂ h₂ hne ↦ disjoint_pauliSetAll h₁ h₂ hne,
    card_tridiagPauliSet n, ?_, ?_⟩
  · calc
      (pauliSupport B).card ≤ (tridiagPauliSet n).card := Finset.card_le_card hsub
      _ = (n + 1) * 2 ^ n := card_tridiagPauliSet n
  · conv_lhs => rw [pauli_decomposition B]
    congr 1
    let selSet : Finset (BitString n) := (Finset.range (n + 1)).image (selectorBits n)
    have hsum_sel :
        ∑ x : BitString n, ∑ z : BitString n, pauliCoeff B x z • walshMatrix x z =
          ∑ x ∈ selSet, ∑ z : BitString n, pauliCoeff B x z • walshMatrix x z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hne : pauliCoeff B x z = 0
      · rw [hne, zero_smul]
      · exfalso
        obtain ⟨m, hmn, rfl⟩ := exists_selectorBits_of_tridiag_pauliCoeff_ne_zero hB hne
        exact hx (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), rfl⟩)
    rw [hsum_sel, Finset.sum_image]
    intro m₁ hm₁ m₂ hm₂ heq
    exact selectorBits_injective (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)) heq

/-- **Theorem 2 (Real tridiagonal matrix)** (`\label{theor: real_tridiag_mat}`,
`main.tex:250-253`):
for a real tridiagonal matrix `B ∈ ℝ^(2^n × 2^n)` (embedded in `ℂ`):
1. every Pauli string with nonzero coefficient lies in the union of the `2n + 1` pairwise
   disjoint internally commuting sets `S_0` (size `2^n`) and `S_{m, +}, S_{m, -}` for
   `1 ≤ m ≤ n` (each of size `2^(n - 1)`);
2. the union equals `tridiagPauliSet n` of cardinality `(n + 1) * 2^n`;
3. coefficients on `S_{m, +}` (and `S_0`) are purely real while coefficients on `S_{m, -}`
   are purely imaginary. -/
theorem theorem_real_tridiagonal_matrix {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (hB : IsTridiagonal B) :
    pauliSupport (B.map Complex.ofReal) ⊆ tridiagPauliSet n ∧
      (tridiagPauliSet n).card = (n + 1) * 2 ^ n ∧
      (pauliSetDiag n).card = 2 ^ n ∧
      (pauliSetDiag n : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        (pauliSetEven n m).card = 2 ^ (n - 1) ∧
        (pauliSetOdd n m).card = 2 ^ (n - 1) ∧
        Disjoint (pauliSetEven n m) (pauliSetOdd n m) ∧
        (pauliSetEven n m : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute ∧
        (pauliSetOdd n m : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute) ∧
      (∀ m₁ ≤ n, ∀ m₂ ≤ n, m₁ ≠ m₂ → Disjoint (pauliSetAll n m₁) (pauliSetAll n m₂)) ∧
      (∀ x z : BitString n, Even (natDot x z) →
        (pauliCoeff (B.map Complex.ofReal) x z).im = 0) ∧
      (∀ x z : BitString n, Odd (natDot x z) →
        (pauliCoeff (B.map Complex.ofReal) x z).re = 0) := by
  have hC := theorem_decomposition_arbitrary_tridiagonal hB.map_ofReal
  refine ⟨hC.1, hC.2.2.1, card_pauliSetDiag n, pairwise_commute_pauliSetDiag n,
    fun m hm hmn ↦ ⟨card_pauliSetEven hm hmn, card_pauliSetOdd hm hmn,
      disjoint_pauliSetEven_pauliSetOdd n m, pairwise_commute_pauliSetEven n m,
      pairwise_commute_pauliSetOdd n m⟩,
    hC.2.1,
    fun x z he ↦ pauliCoeff_real_im_eq_zero_of_even B he,
    fun x z ho ↦ pauliCoeff_real_re_eq_zero_of_odd B ho⟩

/-- **Corollary 2 (Real symmetric tridiagonal matrix)** (`\label{real_sym_decomposition}`,
`main.tex:257-259`):
for a real symmetric tridiagonal matrix `B ∈ ℝ^(2^n × 2^n)` (`1 ≤ n`):
1. every Pauli string with nonzero coefficient lies in `symTridiagPauliSet n`, the union of
   the `n + 1` pairwise disjoint internally commuting sets `S_0` (size `2^n`) and `S_{m, +}`
   for `1 ≤ m ≤ n` (each of size `2^(n - 1)`);
2. the cardinality of the union is `(n + 2) * 2^(n - 1)` (with `2 * card = (n + 2) * 2^n` for
   all `n : ℕ`);
3. the number of nonzero Pauli terms in `B` is at most `(n + 2) * 2^(n - 1)`. -/
theorem corollary_real_symmetric_tridiagonal {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (hB : IsTridiagonal B) (hsymm : B.IsSymm) :
    pauliSupport (B.map Complex.ofReal) ⊆ symTridiagPauliSet n ∧
      (∀ m₁ ≤ n, ∀ m₂ ≤ n, m₁ ≠ m₂ → Disjoint (pauliSetEven n m₁) (pauliSetEven n m₂)) ∧
      (pauliSetDiag n).card = 2 ^ n ∧
      (pauliSetDiag n : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        (pauliSetEven n m).card = 2 ^ (n - 1) ∧
        (pauliSetEven n m : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute) ∧
      (symTridiagPauliSet n).card = (n + 2) * 2 ^ (n - 1) ∧
      (pauliSupport (B.map Complex.ofReal)).card ≤ (n + 2) * 2 ^ (n - 1) := by
  have hsymmC : (B.map Complex.ofReal).IsSymm := by
    ext i j
    simp only [transpose_apply, Matrix.map_apply]
    have hij := congr_fun (congr_fun hsymm.eq i) j
    simpa [transpose_apply] using congr_arg Complex.ofReal hij
  have hsub : pauliSupport (B.map Complex.ofReal) ⊆ symTridiagPauliSet n := by
    intro P hP
    rw [mem_pauliSupport_iff] at hP
    rcases hP with ⟨x, z, hne, rfl⟩
    obtain ⟨m, hmn, rfl⟩ := exists_selectorBits_of_tridiag_pauliCoeff_ne_zero hB.map_ofReal hne
    have heven : Even (natDot (selectorBits n m) z) := by
      rcases Nat.even_or_odd (natDot (selectorBits n m) z) with he | ho
      · exact he
      · exact (hne (pauliCoeff_eq_zero_of_isSymm_of_odd hsymmC ho)).elim
    rw [mem_symTridiagPauliSet_iff]
    exact ⟨m, hmn, mem_pauliSetEven_iff.mpr ⟨z, heven, rfl⟩⟩
  refine ⟨hsub, fun m₁ h₁ m₂ h₂ hne ↦ disjoint_pauliSetEven h₁ h₂ hne,
    card_pauliSetDiag n, pairwise_commute_pauliSetDiag n,
    fun m hm hmn ↦ ⟨card_pauliSetEven hm hmn, pairwise_commute_pauliSetEven n m⟩,
    card_symTridiagPauliSet hn, ?_⟩
  calc
    (pauliSupport (B.map Complex.ofReal)).card ≤ (symTridiagPauliSet n).card :=
      Finset.card_le_card hsub
    _ = (n + 2) * 2 ^ (n - 1) := card_symTridiagPauliSet hn

/-! ### Section 3.2: Decomposition weight formulae -/

/-- Diagonal decomposition weight formula (`\label{eq:alpha_diag_B}`, `main.tex:267`):
`β_{0, z}(B) = ∑_{p=0}^{2^n - 1} (-1)^(z · BIN(p)) B_{p, p}`. -/
theorem pauliCoeff_diag_eq {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (z : BitString n) :
    pauliCoeff B 0 z =
      ∑ p : Fin (2 ^ n), (-1 : ℂ) ^ natDot z (binEncode n p) * B p p := by
  rw [pauliCoeff_eq_sum, ← Equiv.sum_comp (binEncode n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [natDot_zero_left, pow_zero, one_mul, add_zero, equivFin_binEncode]

/-- Off-diagonal decomposition weight formula (`\label{eq:alpha_off_B}`, `main.tex:274-279`):
for an off-diagonal tridiagonal matrix `F` (with zero diagonal),
`β_{x, z}(F)` equals the sum over superdiagonal indices `0 ≤ p ≤ 2^n - 2` and subdiagonal
indices `1 ≤ p ≤ 2^n - 1`. -/
theorem pauliCoeff_offDiag_eq {n : ℕ}
    {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hF : IsTridiagonal F) (hdiag : ∀ p : Fin (2 ^ n), F p p = 0)
    (x z : BitString n) :
    pauliCoeff F x z =
      (∑ p : Fin (2 ^ n),
        if h : (p : ℕ) + 1 < 2 ^ n then
          if binEncode n ⟨(p : ℕ) + 1, h⟩ =
              bitStringPow (fun i ↦ !(binEncode n p i)) x then
            Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z (binEncode n p) *
              F p ⟨(p : ℕ) + 1, h⟩
          else 0
        else 0) +
      (∑ p : Fin (2 ^ n),
        if h : 1 ≤ (p : ℕ) then
          if binEncode n ⟨(p : ℕ) - 1, by omega⟩ =
              bitStringPow (fun i ↦ !(binEncode n p i)) x then
            Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z (binEncode n p) *
              F p ⟨(p : ℕ) - 1, by omega⟩
          else 0
        else 0) := by
  have hD0 : diagPart F = 0 := by
    ext i j
    simp only [diagPart, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · subst h; exact hdiag i
    · rfl
  have hFdecomp : F = superDiagPart F + subDiagPart F := by
    have h := hF.eq_diag_add_super_add_sub
    rw [hD0, zero_add] at h
    exact h
  conv_lhs => rw [hFdecomp, pauliCoeff_add]
  congr 1
  · rw [pauliCoeff_of_isUpperLDiagonal (isUpperLDiagonal_superDiagPart F)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h1 h2
    · simp [superDiagPart]
    · rfl
    · rfl
  · rw [pauliCoeff_eq_sum, ← Equiv.sum_comp (binEncode n)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [equivFin_binEncode, bitStringPow_not_eq_add]
    set q : Fin (2 ^ n) := BitString.equivFin n (binEncode n p + x)
    simp only [subDiagPart, Matrix.of_apply]
    by_cases hp1 : 1 ≤ (p : ℕ)
    · rw [dite_eq_left hp1]
      by_cases hq : (p : ℕ) = (q : ℕ) + 1
      · have hqeq : q = ⟨(p : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hbin : binEncode n ⟨(p : ℕ) - 1, by omega⟩ = binEncode n p + x := by
          rw [← hqeq]
          exact binEncode_equivFin _
        rw [ite_eq_left hq, ite_eq_left hbin, hqeq]
      · rw [ite_eq_right hq, mul_zero]
        have hne : binEncode n ⟨(p : ℕ) - 1, by omega⟩ ≠ binEncode n p + x := by
          intro heq
          apply hq
          have hfin : (⟨(p : ℕ) - 1, by omega⟩ : Fin (2 ^ n)) = q := by
            have := congr_arg (BitString.equivFin n) heq
            simpa [equivFin_binEncode, q] using this
          have hval := congr_arg Fin.val hfin
          dsimp only at hval
          omega
        rw [ite_eq_right hne]
    · rw [dite_eq_right hp1]
      have hne : (p : ℕ) ≠ (q : ℕ) + 1 := by omega
      rw [ite_eq_right hne, mul_zero]

end Papers.arxiv_2310_00121
