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

public import Papers.arxiv_2310_00121.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Pauli String Commutation Criterion and Internally Commuting Subsets `S_{m, ±}^n`

This module formalizes the commutativity criterion,
its `Y`-parity corollary, the selector bit strings
`V_m^n`, the internally commuting subsets `S_{m, ±}^n`, `S_{m, +}^n`,
`S_{m, -}^n`, and `S_0^n`,
and the diagonal-times-anti-diagonal Kronecker structure `P = P_D ⊗ P_A` of `arXiv:2310.00121`
(Sections 3.1, 3.3, and Appendix A.2).

## Main definitions

- `numY`: the number `N_Y(Ŵ(x, z))` of single-qubit `Y` factors in a Pauli string.
- `selectorBits`: the selector bit string `V_m^n` with bits `0, …, m - 1` set to `true` and
  the remaining bits `false`.
- `pauliSetAll`, `pauliSetEven`, `pauliSetOdd`, `pauliSetDiag`: the Pauli-string subsets
  `S_{m, ±}^n`, `S_{m, +}^n`, `S_{m, -}^n`, and `S_0^n`.
- `tridiagPauliSet`, `symTridiagPauliSet`: the unions of the commuting subsets for arbitrary/real
  and real-symmetric tridiagonal matrices.
- `IsAntiDiag`: predicate for anti-diagonal `N × N` matrices.

## Main results

- `walshOp_mul_comm_phase`, `walshMatrix_commute_iff`: Commutativity criterion.
- `numY_eq_natDot`, `walshMatrix_commute_of_numY_parity`: `Y`-count identity and
  equal-`Y`-parity commutativity.
- `pairwise_commute_pauliSetEven`, `pairwise_commute_pauliSetOdd`,
  `pairwise_commute_pauliSetDiag`: internal commutativity of every subset `S_{m, ±}^n` and `S_0^n`.
- `card_pauliSetAll`, `card_pauliSetEven`, `card_pauliSetOdd`, `card_tridiagPauliSet`,
  `card_symTridiagPauliSet`: exact cardinalities and pairwise disjointness.
- `walshMatrix_selector_eq_kronecker_diag_antiDiag`: Kronecker factorization
  `P = P_D ⊗ P_A`.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix
open scoped Kronecker

/-! ### Commutativity criterion -/

/-- Exact commutation phase for two Walsh–Pauli operators (`main.tex:621-630`):
`Ŵ(x, z) Ŵ(a, b) = (-1)^(z · a + x · b) Ŵ(a, b) Ŵ(x, z)`. -/
theorem walshOp_mul_comm_phase {n : ℕ} (x z a b : BitString n) :
    walshOp x z * walshOp a b =
      (-1 : ℂ) ^ (natDot z a + natDot x b) • (walshOp a b * walshOp x z) := by
  have hXP : pauliXPow x * pauliXPow a = pauliXPow a * pauliXPow x := by
    rw [pauliXPow_mul, pauliXPow_mul, add_comm]
  have hZP : pauliZPow z * pauliZPow b = pauliZPow b * pauliZPow z := by
    rw [pauliZPow_mul, pauliZPow_mul, add_comm]
  have hXB : pauliXPow x * pauliZPow b =
      (signVal (x ⬝ᵥ b) : ℂ) • (pauliZPow b * pauliXPow x) := by
    rw [pauliZPow_mul_pauliXPow, smul_smul]
    have h1 : (signVal (x ⬝ᵥ b) : ℂ) * (signVal (x ⬝ᵥ b) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (x ⬝ᵥ b)
    rw [h1, one_smul]
  have hcore :
      pauliString x z * pauliString a b =
        ((signVal (a ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ b) : ℂ)) •
          (pauliString a b * pauliString x z) := by
    calc
      pauliString x z * pauliString a b
        = pauliXPow x * (pauliZPow z * pauliXPow a) * pauliZPow b := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow x * ((signVal (a ⬝ᵥ z) : ℂ) • (pauliXPow a * pauliZPow z)) *
            pauliZPow b := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (a ⬝ᵥ z) : ℂ) •
            ((pauliXPow x * pauliXPow a) * (pauliZPow z * pauliZPow b)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (a ⬝ᵥ z) : ℂ) •
            ((pauliXPow a * pauliXPow x) * (pauliZPow b * pauliZPow z)) := by
            rw [hXP, hZP]
      _ = (signVal (a ⬝ᵥ z) : ℂ) •
            (pauliXPow a * (pauliXPow x * pauliZPow b) * pauliZPow z) := by
            simp only [Matrix.mul_assoc]
      _ = (signVal (a ⬝ᵥ z) : ℂ) •
            (pauliXPow a * ((signVal (x ⬝ᵥ b) : ℂ) • (pauliZPow b * pauliXPow x)) *
              pauliZPow z) := by rw [hXB]
      _ = ((signVal (a ⬝ᵥ z) : ℂ) * (signVal (x ⬝ᵥ b) : ℂ)) •
            (pauliString a b * pauliString x z) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, pauliString,
              Matrix.mul_assoc]
  rw [walshOp_eq_smul_pauliString, walshOp_eq_smul_pauliString,
    smul_mul_smul_comm, smul_mul_smul_comm, hcore, smul_smul, smul_smul]
  congr 1
  rw [pow_add, neg_one_pow_natDot_eq_signVal, neg_one_pow_natDot_eq_signVal,
    dotProduct_comm z a]
  ring

/-- Exact commutation phase for `2^n × 2^n` Walsh matrices (`main.tex:630`). -/
theorem walshMatrix_mul_comm_phase {n : ℕ} (x z a b : BitString n) :
    walshMatrix x z * walshMatrix a b =
      (-1 : ℂ) ^ (natDot z a + natDot x b) • (walshMatrix a b * walshMatrix x z) := by
  rw [walshMatrix_eq_reindex, walshMatrix_eq_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, walshOp_mul_comm_phase]
  rfl

/-- **Lemma (Commutativity criterion)** (`\label{lem: lemma_commutation}`, `main.tex:234-240`):
two Walsh–Pauli operators `Ŵ(x, z)` and
`Ŵ(a, b)` commute if and only if `x · b ≡ a · z (mod 2)`. -/
theorem walshOp_commute_iff {n : ℕ} (x z a b : BitString n) :
    Commute (walshOp x z) (walshOp a b) ↔ natDot x b % 2 = natDot a z % 2 := by
  rw [Commute, SemiconjBy, walshOp_mul_comm_phase]
  have hne : walshOp a b * walshOp x z ≠ 0 := by
    intro h0
    have hmul : (walshOp a b * walshOp x z) * (walshOp x z * walshOp a b) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (walshOp x z), walshOp_mul_self,
        Matrix.one_mul, walshOp_mul_self]
    rw [h0, Matrix.zero_mul] at hmul
    have h00 := congr_fun (congr_fun hmul 0) 0
    simp at h00
  have hsmul :
      ((-1 : ℂ) ^ (natDot z a + natDot x b) • (walshOp a b * walshOp x z) =
        walshOp a b * walshOp x z) ↔
        (-1 : ℂ) ^ (natDot z a + natDot x b) = 1 := by
    constructor
    · intro h
      have hsub :
          ((-1 : ℂ) ^ (natDot z a + natDot x b) - 1) • (walshOp a b * walshOp x z) = 0 := by
        rw [sub_smul, one_smul, h, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hm
      · exact sub_eq_zero.mp hc
      · exact (hne hm).elim
    · intro h
      rw [h, one_smul]
  rw [hsmul]
  have hpow :
      ((-1 : ℂ) ^ (natDot z a + natDot x b) = 1) ↔
        (natDot z a + natDot x b) % 2 = 0 := by
    rcases Nat.even_or_odd' (natDot z a + natDot x b) with ⟨k, hk | hk⟩
    · rw [hk, pow_mul]
      norm_num
    · rw [hk, pow_add, pow_mul]
      norm_num
  rw [hpow, natDot_comm z a]
  omega

/-- **Lemma (Commutativity criterion)** (`\label{lem: lemma_commutation}`, `main.tex:234-240`)
for `2^n × 2^n` matrices `Ŵ(x, z)` and `Ŵ(a, b)`. -/
theorem walshMatrix_commute_iff {n : ℕ} (x z a b : BitString n) :
    Commute (walshMatrix x z) (walshMatrix a b) ↔ natDot x b % 2 = natDot a z % 2 := by
  rw [← walshOp_commute_iff, Commute, SemiconjBy, Commute, SemiconjBy,
    walshMatrix_eq_reindex x z, walshMatrix_eq_reindex a b, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  exact ⟨fun h ↦ (Matrix.reindex (BitString.equivFin n) (BitString.equivFin n)).injective h,
    fun h ↦ by rw [h]⟩

/-! ### Number of `Y` operators and Corollary 1 -/

private theorem singlePauli_eq_pauliY_iff (a b : Bool) :
    singlePauli a b = pauliY ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp only [singlePauli_false_false, singlePauli_true_false,
    singlePauli_false_true, singlePauli_true_true, Bool.false_eq_true, false_and, and_false,
    and_self, iff_false]
  · intro h
    have h00 := congr_fun (congr_fun h false) false
    simp [pauliY_apply] at h00
  · intro h
    have h00 := congr_fun (congr_fun h false) false
    simp [pauliZ_apply, pauliY_apply] at h00
  · intro h
    have h01 := congr_fun (congr_fun h false) true
    rw [pauliX_apply, pauliY_apply] at h01
    have hre := congr_arg Complex.re h01
    norm_num at hre

/-- Number `N_Y(Ŵ(x, z))` of single-qubit `Y` factors in the Pauli string `Ŵ(x, z)`
(`main.tex:641-652`). -/
noncomputable def numY {n : ℕ} (x z : BitString n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ singlePauli (x j) (z j) = pauliY).card

/-- `N_Y(Ŵ(x, z)) = x · z` (`\label{eq: Ny}`, `main.tex:651`). -/
theorem numY_eq_natDot {n : ℕ} (x z : BitString n) : numY x z = natDot x z := by
  classical
  rw [numY, natDot_eq_sum_mul, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [singlePauli_eq_pauliY_iff]
  cases x j <;> cases z j <;> simp

/-- **Corollary** (`\label{cor: pauli commutation}`, `main.tex:241-244`):
if `P = Ŵ(x, z)` and `Q = Ŵ(x, b)` share the same bit string `x` and have equal parity
of `Y` operators (`N_Y(P) ≡ N_Y(Q) (mod 2)`), then `P` and `Q` commute. -/
theorem walshMatrix_commute_of_numY_parity {n : ℕ} {x z b : BitString n}
    (hpar : numY x z % 2 = numY x b % 2) :
    Commute (walshMatrix x z) (walshMatrix x b) := by
  rw [walshMatrix_commute_iff, ← numY_eq_natDot x b, ← numY_eq_natDot x z]
  exact hpar.symm

/-! ### Selector bit strings `V_m^n` and Pauli subsets `S_{m, ±}^n`, `S_{m, +}^n`, `S_{m, -}^n` -/

/-- Selector bit string `V_m^n` (`\label{eq: V_m^n}`, `main.tex:223-229`) with the lowest `m`
bits (`j < m`) set to `true` and the remaining `n - m` bits set to `false`. -/
@[expose] def selectorBits (n m : ℕ) : BitString n :=
  fun j : Fin n ↦ decide ((j : ℕ) < m)

theorem selectorBits_apply (n m : ℕ) (j : Fin n) :
    selectorBits n m j = decide ((j : ℕ) < m) := by rfl

theorem selectorBits_zero (n : ℕ) : selectorBits n 0 = 0 := by
  ext j
  simp [selectorBits]
  rfl

theorem selectorBits_injective {n : ℕ} {m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n)
    (heq : selectorBits n m₁ = selectorBits n m₂) : m₁ = m₂ := by
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h₂ h₁ heq.symm (Ne.symm hne) (by omega)
  have hval := congr_fun heq ⟨m₁, by omega⟩
  simp [selectorBits, hlt] at hval

/-- Index-pair set for `S_{m, ±}^n`. -/
def pauliIndicesAll (n m : ℕ) : Finset (BitString n × BitString n) :=
  Finset.univ.image fun z : BitString n ↦ (selectorBits n m, z)

/-- Index-pair set for `S_{m, +}^n`: even number of `Y`s. -/
def pauliIndicesEven (n m : ℕ) : Finset (BitString n × BitString n) :=
  (Finset.univ.filter fun z : BitString n ↦ Even (natDot (selectorBits n m) z)).image
    fun z ↦ (selectorBits n m, z)

/-- Index-pair set for `S_{m, -}^n`: odd number of `Y`s. -/
def pauliIndicesOdd (n m : ℕ) : Finset (BitString n × BitString n) :=
  (Finset.univ.filter fun z : BitString n ↦ Odd (natDot (selectorBits n m) z)).image
    fun z ↦ (selectorBits n m, z)

/-- The set `S_{m, ±}^n = {I, Z}^{⊗(n-m)} ⊗ {X, Y}^{⊗m}` of `2^n × 2^n` Pauli strings
(`\label{eq:general_decomposition}`, `main.tex:208`). -/
noncomputable def pauliSetAll (n m : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact (pauliIndicesAll n m).image fun p ↦ walshMatrix p.1 p.2

/-- The commuting set `S_{m, +}^n` of Pauli strings in `S_{m, ±}^n` with an even number of `Y`
factors (`\label{eq: subsets_x_z}`, `main.tex:217`). -/
noncomputable def pauliSetEven (n m : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact (pauliIndicesEven n m).image fun p ↦ walshMatrix p.1 p.2

/-- The commuting set `S_{m, -}^n` of Pauli strings in `S_{m, ±}^n` with an odd number of `Y`
factors (`\label{eq: subsets_x_z}`, `main.tex:218`). -/
noncomputable def pauliSetOdd (n m : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact (pauliIndicesOdd n m).image fun p ↦ walshMatrix p.1 p.2

/-- The diagonal commuting set `S_0^n = {I, Z}^{⊗n}` (`main.tex:211`). -/
noncomputable def pauliSetDiag (n : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  pauliSetAll n 0

/-- The union `⋃_{m = 0}^n S_{m, ±}^n` of all Pauli strings that can appear in the
decomposition of an arbitrary (or real) `2^n × 2^n` tridiagonal matrix
(`\label{theor: sets}`, `main.tex:186`). -/
noncomputable def tridiagPauliSet (n : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact (Finset.range (n + 1)).biUnion fun m ↦ pauliSetAll n m

/-- The union `S_0^n ∪ ⋃_{m = 1}^n S_{m, +}^n` of all Pauli strings that can appear in the
decomposition of a real symmetric `2^n × 2^n` tridiagonal matrix
(`\label{real_sym_decomposition}`, `main.tex:258`). -/
noncomputable def symTridiagPauliSet (n : ℕ) :
    Finset (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  classical
  exact (Finset.range (n + 1)).biUnion fun m ↦ pauliSetEven n m

theorem mem_pauliSetAll_iff {n m : ℕ} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ pauliSetAll n m ↔ ∃ z : BitString n, walshMatrix (selectorBits n m) z = P := by
  classical
  simp [pauliSetAll, pauliIndicesAll]

theorem mem_pauliSetEven_iff {n m : ℕ} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ pauliSetEven n m ↔
      ∃ z : BitString n, Even (natDot (selectorBits n m) z) ∧
        walshMatrix (selectorBits n m) z = P := by
  classical
  simp [pauliSetEven, pauliIndicesEven]

theorem mem_pauliSetOdd_iff {n m : ℕ} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ pauliSetOdd n m ↔
      ∃ z : BitString n, Odd (natDot (selectorBits n m) z) ∧
        walshMatrix (selectorBits n m) z = P := by
  classical
  simp [pauliSetOdd, pauliIndicesOdd]

theorem mem_tridiagPauliSet_iff {n : ℕ} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ tridiagPauliSet n ↔ ∃ m ≤ n, P ∈ pauliSetAll n m := by
  classical
  simp [tridiagPauliSet]

theorem mem_symTridiagPauliSet_iff {n : ℕ} {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ symTridiagPauliSet n ↔ ∃ m ≤ n, P ∈ pauliSetEven n m := by
  classical
  simp [symTridiagPauliSet]

theorem pauliSetDiag_eq_pauliSetEven_zero (n : ℕ) :
    pauliSetDiag n = pauliSetEven n 0 := by
  ext P
  rw [pauliSetDiag, mem_pauliSetAll_iff, mem_pauliSetEven_iff]
  simp [selectorBits_zero]

theorem pauliSetOdd_zero (n : ℕ) : pauliSetOdd n 0 = ∅ := by
  ext P
  rw [mem_pauliSetOdd_iff]
  simp [selectorBits_zero]

theorem pauliSetAll_eq_union_even_odd (n m : ℕ) :
    pauliSetAll n m = pauliSetEven n m ∪ pauliSetOdd n m := by
  classical
  ext P
  rw [Finset.mem_union, mem_pauliSetAll_iff, mem_pauliSetEven_iff, mem_pauliSetOdd_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rcases Nat.even_or_odd (natDot (selectorBits n m) z) with he | ho
    · exact Or.inl ⟨z, he, rfl⟩
    · exact Or.inr ⟨z, ho, rfl⟩
  · rintro (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩) <;> exact ⟨z, rfl⟩

/-- Tensor-factor characterization of `S_{m, ±}^n = {I, Z}^{⊗(n-m)} ⊗ {X, Y}^{⊗m}`
(`\label{eq:general_decomposition}`, `main.tex:208`):
bits `j ≥ m` (the `n - m` high-order / left tensor factors) carry `I` or `Z`, while bits
`j < m` (the `m` low-order / right tensor factors) carry `X` or `Y`. -/
theorem mem_pauliSetAll_iff_singlePauli {n m : ℕ}
    {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    P ∈ pauliSetAll n m ↔
      ∃ x z : BitString n, walshMatrix x z = P ∧
        (∀ j : Fin n, m ≤ (j : ℕ) →
          singlePauli (x j) (z j) = 1 ∨ singlePauli (x j) (z j) = pauliZ) ∧
        (∀ j : Fin n, (j : ℕ) < m →
          singlePauli (x j) (z j) = pauliX ∨ singlePauli (x j) (z j) = pauliY) := by
  rw [mem_pauliSetAll_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨selectorBits n m, z, rfl, ?_, ?_⟩
    · intro j hj
      have hxf : selectorBits n m j = false := by
        simp [selectorBits, Nat.not_lt.mpr hj]
      rw [hxf]
      cases z j <;> simp
    · intro j hj
      have hxt : selectorBits n m j = true := by
        simp [selectorBits, hj]
      rw [hxt]
      cases z j <;> simp
  · rintro ⟨x, z, rfl, hhigh, hlow⟩
    have hx : x = selectorBits n m := by
      ext j
      by_cases hj : (j : ℕ) < m
      · have hxt : selectorBits n m j = true := by simp [selectorBits, hj]
        rw [hxt]
        rcases hlow j hj with hX | hY
        · cases hxj : x j
          · rw [hxj] at hX
            cases hzj : z j <;> rw [hzj] at hX
            · have h00 := congr_fun (congr_fun hX false) false
              simp [pauliX_apply] at h00
            · have h00 := congr_fun (congr_fun hX false) false
              simp [pauliZ_apply, pauliX_apply] at h00
          · rfl
        · exact ((singlePauli_eq_pauliY_iff (x j) (z j)).mp hY).1
      · have hxf : selectorBits n m j = false := by simp [selectorBits, hj]
        rw [hxf]
        rcases hhigh j (Nat.le_of_not_lt hj) with hI | hZ
        · cases hxj : x j
          · rfl
          · rw [hxj] at hI
            cases hzj : z j <;> rw [hzj] at hI
            · have h00 := congr_fun (congr_fun hI false) false
              simp [pauliX_apply] at h00
            · have h00 := congr_fun (congr_fun hI false) false
              simp [pauliY_apply] at h00
        · cases hxj : x j
          · rfl
          · rw [hxj] at hZ
            cases hzj : z j <;> rw [hzj] at hZ
            · have h00 := congr_fun (congr_fun hZ false) false
              simp [pauliX_apply, pauliZ_apply] at h00
            · have h00 := congr_fun (congr_fun hZ false) false
              simp [pauliY_apply, pauliZ_apply] at h00
    exact ⟨z, by rw [hx]⟩

/-! ### Internal commutativity, disjointness, and cardinalities -/

/-- Every pair of Pauli strings in `S_{m, +}^n` commutes (`main.tex:246`). -/
theorem pairwise_commute_pauliSetEven (n m : ℕ) :
    (pauliSetEven n m : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute := by
  intro P hP Q hQ _
  rw [Finset.mem_coe, mem_pauliSetEven_iff] at hP hQ
  rcases hP with ⟨z₁, hz₁, rfl⟩
  rcases hQ with ⟨z₂, hz₂, rfl⟩
  apply walshMatrix_commute_of_numY_parity
  rw [numY_eq_natDot, numY_eq_natDot]
  rw [Nat.even_iff.mp hz₁, Nat.even_iff.mp hz₂]

/-- Every pair of Pauli strings in `S_{m, -}^n` commutes (`main.tex:246`). -/
theorem pairwise_commute_pauliSetOdd (n m : ℕ) :
    (pauliSetOdd n m : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute := by
  intro P hP Q hQ _
  rw [Finset.mem_coe, mem_pauliSetOdd_iff] at hP hQ
  rcases hP with ⟨z₁, hz₁, rfl⟩
  rcases hQ with ⟨z₂, hz₂, rfl⟩
  apply walshMatrix_commute_of_numY_parity
  rw [numY_eq_natDot, numY_eq_natDot]
  rw [Nat.odd_iff.mp hz₁, Nat.odd_iff.mp hz₂]

/-- Every pair of Pauli strings in `S_0^n` commutes (`main.tex:246`). -/
theorem pairwise_commute_pauliSetDiag (n : ℕ) :
    (pauliSetDiag n : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).Pairwise Commute := by
  rw [pauliSetDiag_eq_pauliSetEven_zero]
  exact pairwise_commute_pauliSetEven n 0

theorem disjoint_pauliSetEven_pauliSetOdd (n m : ℕ) :
    Disjoint (pauliSetEven n m) (pauliSetOdd n m) := by
  rw [Finset.disjoint_left]
  intro P hE hO
  rw [mem_pauliSetEven_iff] at hE
  rw [mem_pauliSetOdd_iff] at hO
  rcases hE with ⟨z₁, hz₁, rfl⟩
  rcases hO with ⟨z₂, hz₂, heq⟩
  have hz : z₂ = z₁ := (walshMatrix_inj heq).2
  subst hz
  exact (Nat.not_even_iff_odd.mpr hz₂) hz₁

theorem disjoint_pauliSetAll {n m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    Disjoint (pauliSetAll n m₁) (pauliSetAll n m₂) := by
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  rw [mem_pauliSetAll_iff] at hP₁ hP₂
  rcases hP₁ with ⟨z₁, rfl⟩
  rcases hP₂ with ⟨z₂, heq⟩
  have hx : selectorBits n m₂ = selectorBits n m₁ := (walshMatrix_inj heq).1
  exact hne (selectorBits_injective h₁ h₂ hx.symm)

theorem disjoint_pauliSetEven {n m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    Disjoint (pauliSetEven n m₁) (pauliSetEven n m₂) := by
  refine (disjoint_pauliSetAll h₁ h₂ hne).mono ?_ ?_ <;>
    · rw [pauliSetAll_eq_union_even_odd]
      exact Finset.subset_union_left

theorem disjoint_pauliSetOdd {n m₁ m₂ : ℕ} (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hne : m₁ ≠ m₂) :
    Disjoint (pauliSetOdd n m₁) (pauliSetOdd n m₂) := by
  refine (disjoint_pauliSetAll h₁ h₂ hne).mono ?_ ?_ <;>
    · rw [pauliSetAll_eq_union_even_odd]
      exact Finset.subset_union_right

theorem card_pauliSetAll (n m : ℕ) : (pauliSetAll n m).card = 2 ^ n := by
  classical
  have hinj : Function.Injective (fun z : BitString n ↦ walshMatrix (selectorBits n m) z) := by
    intro z₁ z₂ heq
    exact (walshMatrix_inj heq).2
  have heq : pauliSetAll n m = Finset.univ.image (fun z : BitString n ↦
      walshMatrix (selectorBits n m) z) := by
    ext P
    simp [mem_pauliSetAll_iff]
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, BitString.card]

theorem card_pauliSetDiag (n : ℕ) : (pauliSetDiag n).card = 2 ^ n :=
  card_pauliSetAll n 0

theorem card_pauliSetEven_eq_card_pauliSetOdd {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (pauliSetEven n m).card = (pauliSetOdd n m).card := by
  classical
  let j0 : Fin n := ⟨0, by omega⟩
  let flip : BitString n → BitString n := fun z ↦ Function.update z j0 (!z j0)
  have hflip_dot : ∀ z : BitString n,
      natDot (selectorBits n m) (flip z) % 2 ≠ natDot (selectorBits n m) z % 2 := by
    intro z
    have hs0 : selectorBits n m j0 = true := by
      simp only [selectorBits, j0, decide_eq_true_eq]
      omega
    have hsplit : ∀ w : BitString n,
        natDot (selectorBits n m) w =
          (selectorBits n m j0).toNat * (w j0).toNat +
            ∑ j ∈ Finset.univ.erase j0, (selectorBits n m j).toNat * (w j).toNat := by
      intro w
      rw [natDot_eq_sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    rw [hsplit (flip z), hsplit z, hs0]
    have hrest :
        ∑ j ∈ Finset.univ.erase j0, (selectorBits n m j).toNat * (flip z j).toNat =
          ∑ j ∈ Finset.univ.erase j0, (selectorBits n m j).toNat * (z j).toNat := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      simp [flip, Function.update_of_ne hne]
    rw [hrest]
    have h0 : flip z j0 = !z j0 := by simp [flip]
    rw [h0]
    cases z j0 <;> simp <;> omega
  have hcard_eq : ∀ P_filt : BitString n → Prop, [DecidablePred P_filt] →
      ((Finset.univ.filter P_filt).image
        (fun z : BitString n ↦ walshMatrix (selectorBits n m) z)).card =
        (Finset.univ.filter P_filt).card := by
    intro P_filt _
    refine Finset.card_image_of_injective _ ?_
    intro z₁ z₂ heq
    exact (walshMatrix_inj heq).2
  have hE : (pauliSetEven n m).card =
      (Finset.univ.filter fun z : BitString n ↦ Even (natDot (selectorBits n m) z)).card := by
    have heq : pauliSetEven n m =
        (Finset.univ.filter fun z : BitString n ↦ Even (natDot (selectorBits n m) z)).image
          (fun z : BitString n ↦ walshMatrix (selectorBits n m) z) := by
      ext P
      simp [mem_pauliSetEven_iff]
    rw [heq, hcard_eq]
  have hO : (pauliSetOdd n m).card =
      (Finset.univ.filter fun z : BitString n ↦ Odd (natDot (selectorBits n m) z)).card := by
    have heq : pauliSetOdd n m =
        (Finset.univ.filter fun z : BitString n ↦ Odd (natDot (selectorBits n m) z)).image
          (fun z : BitString n ↦ walshMatrix (selectorBits n m) z) := by
      ext P
      simp [mem_pauliSetOdd_iff]
    rw [heq, hcard_eq]
  rw [hE, hO]
  refine Finset.card_bij (fun z _ ↦ flip z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hne := hflip_dot z
    rw [Nat.even_iff.mp hz] at hne
    rw [Nat.odd_iff]
    omega
  · intro z₁ _ z₂ _ heq
    ext j
    by_cases hj : j = j0
    · subst hj
      have h0 := congr_fun heq j0
      simp only [flip, Function.update_self] at h0
      cases h1 : z₁ j0 <;> cases h2 : z₂ j0 <;> simp_all
    · have hj' := congr_fun heq j
      simpa [flip, Function.update_of_ne hj] using hj'
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨flip z, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := hflip_dot z
      rw [Nat.odd_iff.mp hz] at hne
      rw [Nat.even_iff]
      omega
    · ext j
      by_cases hj : j = j0
      · subst hj
        simp [flip]
      · simp [flip, Function.update_of_ne hj]

theorem card_pauliSetEven {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (pauliSetEven n m).card = 2 ^ (n - 1) := by
  have hsum : (pauliSetEven n m).card + (pauliSetOdd n m).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint (disjoint_pauliSetEven_pauliSetOdd n m),
      ← pauliSetAll_eq_union_even_odd, card_pauliSetAll]
  rw [← card_pauliSetEven_eq_card_pauliSetOdd hm hmn] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn, pow_succ, mul_comm]
  omega

theorem card_pauliSetOdd {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (pauliSetOdd n m).card = 2 ^ (n - 1) := by
  rw [← card_pauliSetEven_eq_card_pauliSetOdd hm hmn, card_pauliSetEven hm hmn]

theorem card_tridiagPauliSet (n : ℕ) :
    (tridiagPauliSet n).card = (n + 1) * 2 ^ n := by
  classical
  rw [tridiagPauliSet, Finset.card_biUnion]
  · simp [card_pauliSetAll]
  · intro m₁ hm₁ m₂ hm₂ hne
    exact disjoint_pauliSetAll (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)) hne

theorem two_mul_card_symTridiagPauliSet (n : ℕ) :
    2 * (symTridiagPauliSet n).card = (n + 2) * 2 ^ n := by
  classical
  have hcard : (symTridiagPauliSet n).card =
      ∑ m ∈ Finset.range (n + 1), (pauliSetEven n m).card := by
    rw [symTridiagPauliSet, Finset.card_biUnion]
    intro m₁ hm₁ m₂ hm₂ hne
    exact disjoint_pauliSetEven (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)) hne
  rw [hcard, Finset.sum_range_succ', ← pauliSetDiag_eq_pauliSetEven_zero, card_pauliSetDiag]
  have hrest :
      ∑ k ∈ Finset.range n, 2 * (pauliSetEven n (k + 1)).card = n * 2 ^ n := by
    have hterm : ∀ k ∈ Finset.range n, 2 * (pauliSetEven n (k + 1)).card = 2 ^ n := by
      intro k hk
      have hklt : k < n := Finset.mem_range.mp hk
      rw [card_pauliSetEven (Nat.succ_pos k) (Nat.succ_le_of_lt hklt)]
      have hn : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, hrest]
  ring

theorem card_symTridiagPauliSet {n : ℕ} (hn : 1 ≤ n) :
    (symTridiagPauliSet n).card = (n + 2) * 2 ^ (n - 1) := by
  have h2 := two_mul_card_symTridiagPauliSet n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn' : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn', pow_succ, mul_comm]
  have hmul : 2 * (symTridiagPauliSet n).card = 2 * ((n + 2) * 2 ^ (n - 1)) := by
    calc
      2 * (symTridiagPauliSet n).card = (n + 2) * 2 ^ n := h2
      _ = (n + 2) * (2 * 2 ^ (n - 1)) := by rw [hpow]
      _ = 2 * ((n + 2) * 2 ^ (n - 1)) := by ring
  omega

/-! ### Diagonal × Anti-diagonal Kronecker factorization -/

/-- A square `N × N` matrix is anti-diagonal if all entries `(i, j)` with `i + j + 1 ≠ N`
vanish (`main.tex:309`). -/
def IsAntiDiag {N : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, (i : ℕ) + (j : ℕ) + 1 ≠ N → A i j = 0

/-- Canonical block equivalence `Fin (2 ^ (n - m)) × Fin (2 ^ m) ≃ Fin (2 ^ n)` pairing
high-order index `q` (bits `m, …, n - 1`) with low-order index `r` (bits `0, …, m - 1`)
via `(q, r) ↦ q * 2 ^ m + r`. -/
def blockSplitEquiv {n m : ℕ} (hmn : m ≤ n) :
    Fin (2 ^ (n - m)) × Fin (2 ^ m) ≃ Fin (2 ^ n) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel hmn]))

private theorem sum_range_two_pow (m : ℕ) : (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- **Diagonal × anti-diagonal factorization** (`\label{Pauli_as_DandA}`, `main.tex:305-309`):
every Pauli string `P ∈ S_{m, ±}^n` (`m ≤ n`) factors under the block split
`Fin (2 ^ (n - m)) × Fin (2 ^ m) ≃ Fin (2 ^ n)` as `P_D ⊗ₖ P_A`, where `P_D` is diagonal of
size `2^(n - m)` and `P_A` is anti-diagonal of size `2^m`. -/
theorem walshMatrix_selector_eq_kronecker_diag_antiDiag {n m : ℕ} (hmn : m ≤ n)
    (z : BitString n) :
    ∃ (P_D : Matrix (Fin (2 ^ (n - m))) (Fin (2 ^ (n - m))) ℂ)
      (P_A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      P_D.IsDiag ∧ IsAntiDiag P_A ∧
        Matrix.reindex (blockSplitEquiv hmn).symm (blockSplitEquiv hmn).symm
          (walshMatrix (selectorBits n m) z) = P_D ⊗ₖ P_A := by
  let zHigh : BitString (n - m) := fun j ↦ z ⟨m + j.1, by omega⟩
  let zLow : BitString m := fun j ↦ z ⟨j.1, by omega⟩
  let P_D : Matrix (Fin (2 ^ (n - m))) (Fin (2 ^ (n - m))) ℂ := walshMatrix 0 zHigh
  let P_A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := walshMatrix (selectorBits m m) zLow
  refine ⟨P_D, P_A, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [P_D, walshMatrix_apply, walshOp_apply, add_zero]
    have hne : binEncode (n - m) j ≠ binEncode (n - m) i :=
      fun h ↦ hij ((binEncode (n - m)).injective h).symm
    exact ite_eq_right hne
  · intro i j hij
    simp only [P_A, walshMatrix_apply, walshOp_apply]
    have hne : binEncode m j ≠ binEncode m i + selectorBits m m := by
      intro h
      apply hij
      have hbits : ∀ k : Fin m, (binEncode m j k).toNat + (binEncode m i k).toNat = 1 := by
        intro k
        have hk := congr_fun h k
        have hs : selectorBits m m k = true := by simp [selectorBits, k.2]
        have hadd : (binEncode m i + selectorBits m m) k = (binEncode m i k ^^ true) := by
          rw [← hs]; rfl
        rw [hadd] at hk
        rw [hk]
        cases binEncode m i k <;> rfl
      have hsum : (i : ℕ) + (j : ℕ) + 1 = 2 ^ m := by
        have hi : (i : ℕ) = ∑ k : Fin m, (binEncode m i k).toNat * 2 ^ (k : ℕ) := by
          simpa [equivFin_binEncode] using val_equivFin_eq_sum (binEncode m i)
        have hj : (j : ℕ) = ∑ k : Fin m, (binEncode m j k).toNat * 2 ^ (k : ℕ) := by
          simpa [equivFin_binEncode] using val_equivFin_eq_sum (binEncode m j)
        have hgeom : ∑ k : Fin m, 2 ^ (k : ℕ) + 1 = 2 ^ m := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
          exact sum_range_two_pow m
        calc
          (i : ℕ) + (j : ℕ) + 1
            = (∑ k : Fin m, ((binEncode m j k).toNat + (binEncode m i k).toNat) *
                2 ^ (k : ℕ)) + 1 := by
              rw [hi, hj, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
          _ = (∑ k : Fin m, 2 ^ (k : ℕ)) + 1 := by
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hbits k, one_mul]
          _ = 2 ^ m := hgeom
      exact hsum
    exact ite_eq_right hne
  · ext ⟨iH, iL⟩ ⟨jH, jL⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.kroneckerMap_apply, P_D, P_A, walshMatrix_apply, walshOp_apply_eq_prod]
    have hval : ∀ (a : Fin (2 ^ (n - m))) (b : Fin (2 ^ m)),
        ((blockSplitEquiv hmn (a, b) : Fin (2 ^ n)) : ℕ) =
          (b : ℕ) + 2 ^ m * (a : ℕ) := by
      intro a b
      simp [blockSplitEquiv, finProdFinEquiv, mul_comm]
    have hbit_low : ∀ (a : Fin (2 ^ (n - m))) (b : Fin (2 ^ m)) (k : Fin m),
        binEncode n (blockSplitEquiv hmn (a, b)) ⟨k.1, by omega⟩ = binEncode m b k := by
      intro a b k
      rw [binEncode_apply, binEncode_apply, hval]
      set aval : ℕ := a.1
      set bval : ℕ := b.1
      set kval : ℕ := k.1
      have hdiv : (bval + 2 ^ m * aval) / 2 ^ kval =
          bval / 2 ^ kval + 2 ^ (m - kval) * aval := by
        have hm' : 2 ^ m = 2 ^ kval * 2 ^ (m - kval) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt k.2)]
        rw [hm', mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have heven : 2 ∣ 2 ^ (m - kval) :=
        dvd_pow_self 2 (Nat.sub_ne_zero_of_lt k.2)
      rcases heven with ⟨t, ht⟩
      rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
    have hbit_high : ∀ (a : Fin (2 ^ (n - m))) (b : Fin (2 ^ m)) (k : Fin (n - m)),
        binEncode n (blockSplitEquiv hmn (a, b)) ⟨m + k.1, by omega⟩ =
          binEncode (n - m) a k := by
      intro a b k
      rw [binEncode_apply, binEncode_apply, hval]
      have hdiv : ((b : ℕ) + 2 ^ m * (a : ℕ)) / 2 ^ (m + (k : ℕ)) =
          (a : ℕ) / 2 ^ (k : ℕ) := by
        rw [pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
          Nat.div_eq_of_lt b.2, zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    let eFin : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have he : eFin (Sum.inr k) = ⟨m + k.1, by omega⟩ := by
        ext; simp [eFin]
      have hsel : selectorBits n m ⟨m + k.1, by omega⟩ = false := by
        simp [selectorBits]
      have h0 : (0 : BitString (n - m)) k = false := rfl
      rw [he, hsel, h0, hbit_high iH iL k, hbit_high jH jL k]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have he : eFin (Sum.inl k) = ⟨k.1, by omega⟩ := by
        ext; simp [eFin]
      have hsel : selectorBits n m ⟨k.1, by omega⟩ = true := by
        simp [selectorBits, k.2]
      have hselm : selectorBits m m k = true := by
        simp [selectorBits, k.2]
      rw [he, hsel, hselm, hbit_low iH iL k, hbit_low jH jL k]

end Papers.arxiv_2310_00121
