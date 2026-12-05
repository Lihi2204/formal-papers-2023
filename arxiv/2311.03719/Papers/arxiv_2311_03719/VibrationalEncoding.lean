module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitar Trenev, Pauline J Ollitrault,
   Stuart M. Harwood, Tanvi P. Gujarati, Sumathy Raman, Antonio Mezzacapo, Sarah Mostame,
   "Refining resource estimation for the quantum computation of vibrational molecular spectra
   through Trotter error analysis", arXiv:2311.03719, https://arxiv.org/abs/2311.03719, DOI:
   https://doi.org/10.22331/q-2025-02-11-1630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vibrational Hamiltonian Term Counts, Qubit Encodings, and Polyyne Resource Formulas

This module formalizes Sections 2.1, 2.2, 4.2, and 4.3 of Trenev et al., `arXiv:2311.03719`,
covering the second-quantized `L`-mode vibrational Hamiltonian term counts (`eq:num_terms_asymp`,
Table 2), unary and binary qubit encodings (`eq:SQBosonicDefinition`, `eq:BosonicCommutationRule`,
Eqs. (8) and (11)), and linear polyyne mode and qubit counts (`eq:num_modes`).

## Main definitions

* `Papers.arxiv_2311_03719.vibrationalTermCount`: exact number of summands
  `∑_{k=1}^D C(L, k) d^{2k}` in the `D`-truncated `L`-mode vibrational Hamiltonian.
* `Papers.arxiv_2311_03719.polyyneModes`: number of vibrational modes `3 N_atoms - 5 = 6 k + 1`
  of a linear polyyne with `k` triple bonds.
* `Papers.arxiv_2311_03719.ketBra`, `Papers.arxiv_2311_03719.liftSingleQubit`,
  `Papers.arxiv_2311_03719.unaryCreation`, `Papers.arxiv_2311_03719.unaryAnnihilation`:
  single-qubit and multi-qubit unary hard-core bosonic ladder operators.
* `Papers.arxiv_2311_03719.binaryKetBra`: tensor-product transition operator `|k⟩⟨h|` on `m`
  qubits for binary modal encoding.

## Main results

* `Papers.arxiv_2311_03719.vibrationalTermCount_le`: explicit `O((L d^2)^D)` upper bound
  (`eq:num_terms_asymp`, `main.tex:259`).
* `Papers.arxiv_2311_03719.table2_polyyne_term_counts`: exact verification of all seven `N_H`
  entries of Table 2 (`\label{tab:num_terms}`, `main.tex:1019-1025`).
* `Papers.arxiv_2311_03719.polyyneModes_eq_triple` and
  `Papers.arxiv_2311_03719.polyyne_qubit_counts`: Eq. (27) and the
  concrete unary/binary qubit counts (`main.tex:961-974`).
* `Papers.arxiv_2311_03719.ketBra_false_true_eq_pauli` through
  `Papers.arxiv_2311_03719.ketBra_true_true_eq_pauli`: exact Pauli decompositions in Eq. (11)
  (`main.tex:343-349`).
* `Papers.arxiv_2311_03719.unary_pauli_mapping_literal_false` and
  `Papers.arxiv_2311_03719.commutator_unaryAnnihilation_unaryCreation_same_ne_one`:
  counterexamples and exact repairs for the missing factor `1/2` in Eq. (8) (`main.tex:321-322`)
  and the same-modal hard-core boson commutator in Eq. (7) (`main.tex:313`).
-/

public section

namespace Papers.arxiv_2311_03719

open Matrix Finset

/-! ### Section 2.1 & 4.3: Vibrational Hamiltonian term count -/

/-- Exact number of summands `∑_{k=1}^D C(L, k) (d^2)^k` in the `D`-truncated `L`-mode
second-quantized vibrational Hamiltonian with `d` modals per mode (`main.tex:247-260`). -/
def vibrationalTermCount (L d D : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 D, Nat.choose L k * (d ^ 2) ^ k

private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => absurd hk (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    change 2 ^ k ≤ (k + 1).factorial at ih
    change 2 ^ (k + 1) ≤ (k + 2).factorial
    have hStep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hStep, Nat.factorial_succ]
    have h2 : 2 ≤ k + 2 := by omega
    exact Nat.mul_le_mul h2 ih

private lemma sum_inv_factorial_le_two (D : ℕ) :
    ∑ k ∈ Finset.Icc 1 D, ((k.factorial : ℝ)⁻¹) ≤ 2 := by
  have hEach : ∀ k ∈ Finset.Icc 1 D, ((k.factorial : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (k - 1))⁻¹ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hPos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hLe : (2 : ℝ) ^ (k - 1) ≤ (k.factorial : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial k hk1
    exact inv_anti₀ hPos hLe
  calc
    ∑ k ∈ Finset.Icc 1 D, ((k.factorial : ℝ)⁻¹)
        ≤ ∑ k ∈ Finset.Icc 1 D, ((2 : ℝ) ^ (k - 1))⁻¹ := Finset.sum_le_sum hEach
    _ ≤ 2 := by
      induction D with
      | zero =>
        norm_num
      | succ D ih =>
        have hGeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ (k - 1))⁻¹ =
            2 - 2 * ((2 : ℝ) ^ m)⁻¹ := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ihm =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            rw [hIcc, Finset.sum_insert (by simp), ihm]
            simp only [Nat.add_sub_cancel, pow_succ]
            ring
        rw [hGeom (D + 1)]
        have hNonneg : 0 ≤ 2 * ((2 : ℝ) ^ (D + 1))⁻¹ := by positivity
        linarith

/-- **Eq. (3) (`\label{eq:num_terms_asymp}`, `main.tex:259`)**: for `L ≥ 1`, `d ≥ 1`, and `D ≥ 1`,
the total number of terms `N_H` in the `D`-truncated `L`-mode vibrational Hamiltonian satisfies
`N_H ≤ 2 (L d^2)^D` (hence `N_H = O((L d^2)^D)`). -/
theorem vibrationalTermCount_le {L d D : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) :
    (vibrationalTermCount L d D : ℝ) ≤ 2 * ((L * d ^ 2 : ℝ) ^ D) := by
  have hBase : (1 : ℝ) ≤ (L * d ^ 2 : ℝ) := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hTerm : ∀ k ∈ Finset.Icc 1 D,
      ((Nat.choose L k * (d ^ 2) ^ k : ℕ) : ℝ) ≤
        ((k.factorial : ℝ)⁻¹) * ((L * d ^ 2 : ℝ) ^ D) := by
    intro k hk
    have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
    have hChoose : (Nat.choose L k : ℝ) * (k.factorial : ℝ) ≤ (L : ℝ) ^ k := by
      have hNat : Nat.choose L k * k.factorial ≤ L ^ k := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow L k
      exact_mod_cast hNat
    have hFactPos : (0 : ℝ) < (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hChooseDiv : (Nat.choose L k : ℝ) ≤ (L : ℝ) ^ k * ((k.factorial : ℝ)⁻¹) := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hFactPos).mpr hChoose
    have hPowLe : ((L * d ^ 2 : ℝ) ^ k) ≤ ((L * d ^ 2 : ℝ) ^ D) :=
      pow_le_pow_right₀ hBase hkD
    push_cast
    calc
      (Nat.choose L k : ℝ) * ((d : ℝ) ^ 2) ^ k
          ≤ ((L : ℝ) ^ k * ((k.factorial : ℝ)⁻¹)) * ((d : ℝ) ^ 2) ^ k := by
            gcongr
      _ = ((k.factorial : ℝ)⁻¹) * ((L * d ^ 2 : ℝ) ^ k) := by
            rw [mul_pow]
            ring
      _ ≤ ((k.factorial : ℝ)⁻¹) * ((L * d ^ 2 : ℝ) ^ D) := by
            gcongr
  rw [vibrationalTermCount]
  push_cast
  calc
    ∑ k ∈ Finset.Icc 1 D, (Nat.choose L k : ℝ) * ((d : ℝ) ^ 2) ^ k
        ≤ ∑ k ∈ Finset.Icc 1 D, ((k.factorial : ℝ)⁻¹) * ((L * d ^ 2 : ℝ) ^ D) := by
          exact Finset.sum_le_sum fun k hk ↦ by simpa using hTerm k hk
    _ = (∑ k ∈ Finset.Icc 1 D, ((k.factorial : ℝ)⁻¹)) * ((L * d ^ 2 : ℝ) ^ D) := by
          rw [← Finset.sum_mul]
    _ ≤ 2 * ((L * d ^ 2 : ℝ) ^ D) := by
          have hPowNonneg : 0 ≤ (L * d ^ 2 : ℝ) ^ D := by positivity
          exact mul_le_mul_of_nonneg_right (sum_inv_factorial_le_two D) hPowNonneg

/-! ### Section 4.2 & 4.3: Linear polyyne formulas and Table 2 exact counts -/

/-- Number of carbon atoms in a linear polyyne `H-(C≡C)_k-H` with `k` triple bonds. -/
def polyyneCarbonAtoms (nTriple : ℕ) : ℕ :=
  2 * nTriple

/-- Total number of atoms in a linear polyyne `H-(C≡C)_k-H` (`2k` carbons and `2` hydrogens). -/
def polyyneTotalAtoms (nTriple : ℕ) : ℕ :=
  polyyneCarbonAtoms nTriple + 2

/-- Number of vibrational modes `L = 3 N_atoms - 5` of a linear polyyne with `k` triple bonds
(`eq:num_modes`, `main.tex:964`). -/
def polyyneModes (nTriple : ℕ) : ℕ :=
  3 * polyyneTotalAtoms nTriple - 5

/-- **Eq. (27) (`\label{eq:num_modes}`, `main.tex:964-966`)**: for a linear polyyne with `k`
triple bonds, `L = 3 N_atoms - 5 = 3 N_carbon + 1 = 6 k + 1`. -/
theorem polyyneModes_eq_carbon (nTriple : ℕ) :
    polyyneModes nTriple = 3 * polyyneCarbonAtoms nTriple + 1 := by
  unfold polyyneModes polyyneTotalAtoms polyyneCarbonAtoms
  omega

/-- **Eq. (27) (`\label{eq:num_modes}`, `main.tex:966`)**: `L = 6 N_triple + 1`. -/
theorem polyyneModes_eq_triple (nTriple : ℕ) :
    polyyneModes nTriple = 6 * nTriple + 1 := by
  unfold polyyneModes polyyneTotalAtoms polyyneCarbonAtoms
  omega

/-- Acetylene, diacetylene, triacetylene, and tetraacetylene have `7`, `13`, `19`, and `25`
vibrational modes respectively (`main.tex:969, 1006`). -/
theorem polyyneModes_examples :
    polyyneModes 1 = 7 ∧ polyyneModes 2 = 13 ∧ polyyneModes 3 = 19 ∧ polyyneModes 4 = 25 := by
  simp [polyyneModes_eq_triple]

/-- **Table 2 (`\label{tab:num_terms}`, `main.tex:1019-1025`)**: exact verification of all seven
`N_H` term counts for acetylene, diacetylene, triacetylene, and tetraacetylene at truncation
order `D = 3`. -/
theorem table2_polyyne_term_counts :
    vibrationalTermCount (polyyneModes 1) 4 3 = 148848 ∧
    vibrationalTermCount (polyyneModes 1) 6 3 = 1660428 ∧
    vibrationalTermCount (polyyneModes 2) 4 3 = 1191632 ∧
    vibrationalTermCount (polyyneModes 2) 6 3 = 13445172 ∧
    vibrationalTermCount (polyyneModes 3) 4 3 = 4013104 ∧
    vibrationalTermCount (polyyneModes 3) 6 3 = 45431964 ∧
    vibrationalTermCount (polyyneModes 4) 4 3 = 9498000 := by
  simp only [polyyneModes_eq_triple, vibrationalTermCount]
  decide

/-- Number of qubits required for the unary encoding (`N_q = L * d`, `main.tex:352`). -/
def unaryQubitCount (L d : ℕ) : ℕ :=
  L * d

/-- Number of qubits for variable modals per mode (`∑_l d_l ≤ L * d`, `main.tex:239`). -/
theorem sum_modals_le_unaryQubitCount {L d : ℕ} (dl : Fin L → ℕ) (hLe : ∀ l, dl l ≤ d) :
    ∑ l : Fin L, dl l ≤ unaryQubitCount L d := by
  calc
    ∑ l : Fin L, dl l ≤ ∑ _l : Fin L, d := Finset.sum_le_sum fun l _ ↦ hLe l
    _ = L * d := by simp

/-- Real qubit count `L log_2(d)` for the binary encoding (`main.tex:352`). -/
noncomputable def binaryQubitCount (L d : ℕ) : ℝ :=
  (L : ℝ) * Real.logb 2 (d : ℝ)

/-- Concrete polyyne qubit counts from `main.tex:972-973`:
1 triple bond with `4` modals needs `28` unary and `14` binary qubits;
80 triple bonds with `10` modals needs `4810` unary qubits and `⌈481 log_2(10)⌉ = 1598` binary
qubits. -/
theorem polyyne_qubit_counts :
    unaryQubitCount (polyyneModes 1) 4 = 28 ∧
    binaryQubitCount (polyyneModes 1) 4 = 14 ∧
    unaryQubitCount (polyyneModes 80) 10 = 4810 ∧
    Nat.ceil (binaryQubitCount (polyyneModes 80) 10) = 1598 := by
  refine ⟨by simp [unaryQubitCount, polyyneModes_eq_triple], ?_,
    by simp [unaryQubitCount, polyyneModes_eq_triple], ?_⟩
  · unfold binaryQubitCount
    rw [polyyneModes_eq_triple]
    have hLog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    norm_num [hLog4]
  · unfold binaryQubitCount
    rw [polyyneModes_eq_triple]
    have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hLowPow : (2 : ℝ) ^ (93 : ℕ) < (10 : ℝ) ^ (28 : ℕ) := by norm_num
    have hHighPow : (10 : ℝ) ^ (59 : ℕ) < (2 : ℝ) ^ (196 : ℕ) := by norm_num
    have hLogLow : (93 : ℝ) / 28 < Real.logb 2 10 := by
      rw [Real.logb, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 28) hLog2Pos]
      have h := Real.log_lt_log (by positivity) hLowPow
      rw [Real.log_pow, Real.log_pow] at h
      norm_num at h
      linarith
    have hLogHigh : Real.logb 2 10 < (196 : ℝ) / 59 := by
      rw [Real.logb, div_lt_div_iff₀ hLog2Pos (by norm_num : (0 : ℝ) < 59)]
      have h := Real.log_lt_log (by positivity) hHighPow
      rw [Real.log_pow, Real.log_pow] at h
      norm_num at h
      linarith
    set x : ℝ := ((6 * 80 + 1 : ℕ) : ℝ) * Real.logb 2 ((10 : ℕ) : ℝ)
    have h481 : ((6 * 80 + 1 : ℕ) : ℝ) = 481 := by norm_num
    have h10 : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
    have hLo : ((1597 : ℕ) : ℝ) < x := by
      have h1597 : ((1597 : ℕ) : ℝ) = 1597 := by norm_num
      rw [h1597, show x = 481 * Real.logb 2 10 by rw [← h481, ← h10]]
      nlinarith
    have hHi : x ≤ ((1598 : ℕ) : ℝ) := by
      have h1598 : ((1598 : ℕ) : ℝ) = 1598 := by norm_num
      rw [h1598, show x = 481 * Real.logb 2 10 by rw [← h481, ← h10]]
      nlinarith
    have hGt : 1597 < Nat.ceil x := Nat.lt_ceil.mpr hLo
    have hLe : Nat.ceil x ≤ 1598 := Nat.ceil_le.mpr hHi
    omega

/-! ### Section 2.2: Single-qubit transition matrices and Pauli decompositions -/

/-- Single-qubit computational basis vector `|0⟩`. -/
def ketZero : Bool → ℂ :=
  fun b ↦ if b then 0 else 1

/-- Single-qubit computational basis vector `|1⟩`. -/
def ketOne : Bool → ℂ :=
  fun b ↦ if b then 1 else 0

/-- Single-qubit rank-one transition matrix `|a⟩⟨b|`. -/
def ketBra (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

@[simp]
theorem ketBra_apply (a b i j : Bool) :
    ketBra a b i j = if i = a ∧ j = b then 1 else 0 := by
  rfl

/-- **Eq. (11a) (`main.tex:344`)**: `|0⟩⟨1| = (1/2) (σ^x + i σ^y)`. -/
theorem ketBra_false_true_eq_pauli :
    ketBra false true =
      (1 / 2 : ℂ) • (Cslib.Quantum.pauliX + Complex.I • Cslib.Quantum.pauliY) := by
  ext i j
  cases i <;> cases j <;>
    simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply]
  norm_num

/-- **Eq. (11b) (`main.tex:345`)**: `|1⟩⟨0| = (1/2) (σ^x - i σ^y)`. -/
theorem ketBra_true_false_eq_pauli :
    ketBra true false =
      (1 / 2 : ℂ) • (Cslib.Quantum.pauliX - Complex.I • Cslib.Quantum.pauliY) := by
  ext i j
  cases i <;> cases j <;>
    simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply]
  norm_num

/-- **Eq. (11c) (`main.tex:346`)**: `|0⟩⟨0| = (1/2) (I + σ^z)`. -/
theorem ketBra_false_false_eq_pauli :
    ketBra false false =
      (1 / 2 : ℂ) • ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ) := by
  ext i j
  cases i <;> cases j <;> simp [Cslib.Quantum.pauliZ_apply]
  norm_num

/-- **Eq. (11d) (`main.tex:348`)**: `|1⟩⟨1| = (1/2) (I - σ^z)`. -/
theorem ketBra_true_true_eq_pauli :
    ketBra true true =
      (1 / 2 : ℂ) • ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ) := by
  ext i j
  cases i <;> cases j <;> simp [Cslib.Quantum.pauliZ_apply]
  norm_num

/-- **Formalization note counterexample for Eq. (8) (`main.tex:321-322`)**:
without the factor `1/2`, `σ^x - i σ^y` maps `|0⟩` to `2 |1⟩ ≠ |1⟩` and `σ^x + i σ^y` maps
`|1⟩` to `2 |0⟩ ≠ |0⟩`, contradicting Eq. (6). -/
theorem unary_pauli_mapping_literal_false :
    (Cslib.Quantum.pauliX - Complex.I • Cslib.Quantum.pauliY) *ᵥ ketZero = (2 : ℂ) • ketOne ∧
    (Cslib.Quantum.pauliX - Complex.I • Cslib.Quantum.pauliY) *ᵥ ketZero ≠ ketOne ∧
    (Cslib.Quantum.pauliX + Complex.I • Cslib.Quantum.pauliY) *ᵥ ketOne = (2 : ℂ) • ketZero ∧
    (Cslib.Quantum.pauliX + Complex.I • Cslib.Quantum.pauliY) *ᵥ ketOne ≠ ketZero := by
  have h1 : (Cslib.Quantum.pauliX - Complex.I • Cslib.Quantum.pauliY) *ᵥ ketZero =
      (2 : ℂ) • ketOne := by
    ext b
    cases b <;> simp [mulVec, dotProduct, ketZero, ketOne, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliY_apply]
    ring
  have h2 : (Cslib.Quantum.pauliX + Complex.I • Cslib.Quantum.pauliY) *ᵥ ketOne =
      (2 : ℂ) • ketZero := by
    ext b
    cases b <;> simp [mulVec, dotProduct, ketZero, ketOne, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliY_apply]
    ring
  refine ⟨h1, ?_, h2, ?_⟩
  · intro hEq
    have hEval := congrFun (h1.symm.trans hEq) true
    simp [ketOne] at hEval
  · intro hEq
    have hEval := congrFun (h2.symm.trans hEq) false
    simp [ketZero] at hEval

/-! ### Multi-qubit unary creation/annihilation operators (Eqs. (6)–(8)) -/

/-- Lift a single-qubit matrix `A` to qubit `q` of a register indexed by `ι`, acting as the
identity on all qubits `r ≠ q`. -/
noncomputable def liftSingleQubit {ι : Type*} (q : ι) (A : Matrix Bool Bool ℂ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  Matrix.of fun y z ↦ by
    classical
    exact if ∀ r, r ≠ q → y r = z r then A (y q) (z q) else 0

/-- Unary creation operator `a_q^\dagger = |1⟩⟨0|_q` acting on qubit `q`. -/
noncomputable def unaryCreation {ι : Type*} (q : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  liftSingleQubit q (ketBra true false)

/-- Unary annihilation operator `a_q = |0⟩⟨1|_q` acting on qubit `q`. -/
noncomputable def unaryAnnihilation {ι : Type*} (q : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  liftSingleQubit q (ketBra false true)

/-- Computational basis ket `|x⟩` on qubit register `ι → Bool`. -/
noncomputable def basisKet {ι : Type*} (x : ι → Bool) : (ι → Bool) → ℂ :=
  fun y ↦ by
    classical
    exact if y = x then 1 else 0

private lemma liftSingleQubit_mul_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (A B : Matrix Bool Bool ℂ) :
    liftSingleQubit q A * liftSingleQubit q B = liftSingleQubit q (A * B) := by
  classical
  ext y z
  simp only [Matrix.mul_apply, liftSingleQubit, Matrix.of_apply]
  by_cases hAgree : ∀ r, r ≠ q → y r = z r
  · simp only [eq_true hAgree, ↓reduceIte]
    let wFalse : ι → Bool := Function.update y q false
    let wTrue : ι → Bool := Function.update y q true
    have hSupp : ∀ w : ι → Bool, w ≠ wFalse → w ≠ wTrue →
        (if ∀ r, r ≠ q → y r = w r then A (y q) (w q) else 0) *
          (if ∀ r, r ≠ q → w r = z r then B (w q) (z q) else 0) = 0 := by
      intro w hwf hwt
      have hDiff : ∃ r, r ≠ q ∧ y r ≠ w r := by
        by_contra hAll
        push Not at hAll
        cases hq : w q
        · apply hwf
          ext r
          by_cases hr : r = q
          · subst hr; simp [wFalse, hq]
          · simp [wFalse, hr, (hAll r hr).symm]
        · apply hwt
          ext r
          by_cases hr : r = q
          · subst hr; simp [wTrue, hq]
          · simp [wTrue, hr, (hAll r hr).symm]
      rcases hDiff with ⟨r, hrq, hry⟩
      have hNot : ¬ ∀ s, s ≠ q → y s = w s := fun h ↦ hry (h r hrq)
      simp [hNot]
    have hNe : wFalse ≠ wTrue := by
      intro hEq
      have h := congrFun hEq q
      simp [wFalse, wTrue] at h
    have hwf1 : ∀ r, r ≠ q → y r = wFalse r := fun r hr ↦ by simp [wFalse, hr]
    have hwf2 : ∀ r, r ≠ q → wFalse r = z r := fun r hr ↦ by simp [wFalse, hr, hAgree r hr]
    have hwt1 : ∀ r, r ≠ q → y r = wTrue r := fun r hr ↦ by simp [wTrue, hr]
    have hwt2 : ∀ r, r ≠ q → wTrue r = z r := fun r hr ↦ by simp [wTrue, hr, hAgree r hr]
    have hSumEq :
        (∑ x : ι → Bool,
          (if ∀ r, r ≠ q → y r = x r then A (y q) (x q) else 0) *
            (if ∀ r, r ≠ q → x r = z r then B (x q) (z q) else 0)) =
        A (y q) false * B false (z q) + A (y q) true * B true (z q) := by
      rw [Finset.sum_eq_add wFalse wTrue hNe
        (fun w _ h ↦ hSupp w h.1 h.2) (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [eq_true hwf1, eq_true hwf2, eq_true hwt1, eq_true hwt2, ↓reduceIte, wFalse, wTrue,
        Function.update_self]
    rw [Fintype.sum_bool, add_comm]
    convert hSumEq using 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1 <;> congr 1
  · simp only [eq_false hAgree, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : ∀ r, r ≠ q → y r = w r
    · have h2 : ¬ ∀ r, r ≠ q → w r = z r := fun h2 ↦
        hAgree fun r hr ↦ (h1 r hr).trans (h2 r hr)
      simp [h2]
    · simp [h1]

private lemma liftSingleQubit_comm_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (A B : Matrix Bool Bool ℂ) :
    liftSingleQubit q₁ A * liftSingleQubit q₂ B =
      liftSingleQubit q₂ B * liftSingleQubit q₁ A := by
  classical
  ext y z
  have hApply : ∀ (a b : ι) (M N : Matrix Bool Bool ℂ), a ≠ b →
      (liftSingleQubit a M * liftSingleQubit b N) y z =
        if ∀ r, r ≠ a → r ≠ b → y r = z r then M (y a) (z a) * N (y b) (z b) else 0 := by
    intro a b M N hab
    simp only [Matrix.mul_apply, liftSingleQubit, Matrix.of_apply]
    by_cases hAgree : ∀ r, r ≠ a → r ≠ b → y r = z r
    · simp only [eq_true hAgree, ↓reduceIte]
      let w₀ : ι → Bool := Function.update y a (z a)
      rw [Finset.sum_eq_single w₀]
      · have h1 : ∀ r, r ≠ a → y r = w₀ r := fun r hr ↦ by simp [w₀, hr]
        have h2 : ∀ r, r ≠ b → w₀ r = z r := fun r hr ↦ by
          by_cases hra : r = a
          · subst hra; simp [w₀]
          · simp [w₀, hra, hAgree r hra hr]
        simp only [eq_true h1, eq_true h2, ↓reduceIte, w₀, Function.update_self,
          Function.update_of_ne hab.symm]
      · intro w _ hne
        by_cases h1 : ∀ r, r ≠ a → y r = w r
        · have h2 : ¬ ∀ r, r ≠ b → w r = z r := by
            intro h2
            apply hne
            ext r
            by_cases hra : r = a
            · subst hra
              simp [w₀, h2 r hab]
            · simp [w₀, hra, (h1 r hra).symm]
          simp [h2]
        · simp [h1]
      · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
    · simp only [eq_false hAgree, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h1 : ∀ r, r ≠ a → y r = w r
      · have h2 : ¬ ∀ r, r ≠ b → w r = z r := fun h2 ↦
          hAgree fun r hra hrb ↦ (h1 r hra).trans (h2 r hrb)
        simp [h2]
      · simp [h1]
  rw [hApply q₁ q₂ A B hq, hApply q₂ q₁ B A hq.symm]
  have hCond : (∀ r, r ≠ q₁ → r ≠ q₂ → y r = z r) ↔ (∀ r, r ≠ q₂ → r ≠ q₁ → y r = z r) :=
    ⟨fun h r h2 h1 ↦ h r h1 h2, fun h r h1 h2 ↦ h r h2 h1⟩
  by_cases h1 : ∀ r, r ≠ q₁ → r ≠ q₂ → y r = z r
  · have h2 : ∀ r, r ≠ q₂ → r ≠ q₁ → y r = z r := hCond.mp h1
    simp only [eq_true h1, eq_true h2, ↓reduceIte]
    ring
  · have h2 : ¬ ∀ r, r ≠ q₂ → r ≠ q₁ → y r = z r := fun h ↦ h1 (hCond.mpr h)
    simp only [eq_false h1, eq_false h2, ↓reduceIte]

private lemma liftSingleQubit_linear_add {ι : Type*} (q : ι) (A B : Matrix Bool Bool ℂ) :
    liftSingleQubit q (A + B) = liftSingleQubit q A + liftSingleQubit q B := by
  classical
  ext y z
  simp only [liftSingleQubit, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma liftSingleQubit_linear_sub {ι : Type*} (q : ι) (A B : Matrix Bool Bool ℂ) :
    liftSingleQubit q (A - B) = liftSingleQubit q A - liftSingleQubit q B := by
  classical
  ext y z
  simp only [liftSingleQubit, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma liftSingleQubit_linear_smul {ι : Type*} (q : ι) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    liftSingleQubit q (c • A) = c • liftSingleQubit q A := by
  classical
  ext y z
  simp only [liftSingleQubit, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma liftSingleQubit_one {ι : Type*} [Fintype ι] (q : ι) :
    liftSingleQubit q (1 : Matrix Bool Bool ℂ) = 1 := by
  classical
  ext y z
  simp only [liftSingleQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz
    simp
  · simp only [hyz, ↓reduceIte]
    split_ifs with hAgree hyq
    · exfalso
      apply hyz
      ext r
      by_cases hr : r = q
      · subst hr; exact hyq
      · exact hAgree r hr
    · rfl
    · rfl

/-- **Eq. (6) (`\label{eq:SQBosonicDefinition}`, `main.tex:293-304`)**:
exact action of the unary creation and annihilation operators on occupation number vectors. -/
theorem unaryCreation_mulVec_of_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (x : ι → Bool) (hx : x q = false) :
    unaryCreation q *ᵥ basisKet x = basisKet (Function.update x q true) := by
  classical
  ext y
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [unaryCreation, liftSingleQubit, Matrix.of_apply, basisKet, ↓reduceIte, mul_one]
    by_cases hy : y = Function.update x q true
    · subst hy
      have hAgree : ∀ r, r ≠ q → Function.update x q true r = x r :=
        fun r hr ↦ by simp [hr]
      simp only [eq_true hAgree, ↓reduceIte, Function.update_self, hx, ketBra_apply, and_self]
    · simp only [hy, ↓reduceIte]
      split_ifs with hAgree
      · by_cases hyq : y q = true
        · exfalso
          apply hy
          ext r
          by_cases hr : r = q
          · subst hr; simp [hyq]
          · simp [hr, hAgree r hr]
        · simp [ketBra_apply, hyq]
      · rfl
  · intro z _ hz
    simp [basisKet, hz]
  · intro hAbs
    exact absurd (Finset.mem_univ _) hAbs

/-- **Eq. (6)**, second line: `a_q^\dagger` annihilates states where modal `q` is already
occupied (`x q = true`). -/
theorem unaryCreation_mulVec_of_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (x : ι → Bool) (hx : x q = true) :
    unaryCreation q *ᵥ basisKet x = 0 := by
  classical
  ext y
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [unaryCreation, liftSingleQubit, hx]
  · intro z _ hz
    simp [basisKet, hz]
  · intro hAbs
    exact absurd (Finset.mem_univ _) hAbs

/-- **Eq. (6)**, third line: `a_q` maps an occupied modal `q` (`x q = true`) to unoccupied
(`x[q ↦ false]`). -/
theorem unaryAnnihilation_mulVec_of_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (x : ι → Bool) (hx : x q = true) :
    unaryAnnihilation q *ᵥ basisKet x = basisKet (Function.update x q false) := by
  classical
  ext y
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [unaryAnnihilation, liftSingleQubit, Matrix.of_apply, basisKet, ↓reduceIte, mul_one]
    by_cases hy : y = Function.update x q false
    · subst hy
      have hAgree : ∀ r, r ≠ q → Function.update x q false r = x r :=
        fun r hr ↦ by simp [hr]
      simp only [eq_true hAgree, ↓reduceIte, Function.update_self, hx, ketBra_apply, and_self]
    · simp only [hy, ↓reduceIte]
      split_ifs with hAgree
      · by_cases hyq : y q = false
        · exfalso
          apply hy
          ext r
          by_cases hr : r = q
          · subst hr; simp [hyq]
          · simp [hr, hAgree r hr]
        · simp [ketBra_apply, hyq]
      · rfl
  · intro z _ hz
    simp [basisKet, hz]
  · intro hAbs
    exact absurd (Finset.mem_univ _) hAbs

/-- **Eq. (6)**, fourth line: `a_q` annihilates states where modal `q` is unoccupied
(`x q = false`). -/
theorem unaryAnnihilation_mulVec_of_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (x : ι → Bool) (hx : x q = false) :
    unaryAnnihilation q *ᵥ basisKet x = 0 := by
  classical
  ext y
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [unaryAnnihilation, liftSingleQubit, hx]
  · intro z _ hz
    simp [basisKet, hz]
  · intro hAbs
    exact absurd (Finset.mem_univ _) hAbs

/-- **Repaired Eq. (8) (`main.tex:321-322`)**: the unary creation operator in terms of Pauli
matrices carries the factor `1/2`: `a_q^\dagger = (1/2) (σ^x_q - i σ^y_q)`. -/
theorem unaryCreation_eq_pauli {ι : Type*} (q : ι) :
    unaryCreation q =
      (1 / 2 : ℂ) •
        (liftSingleQubit q Cslib.Quantum.pauliX -
          Complex.I • liftSingleQubit q Cslib.Quantum.pauliY) := by
  rw [unaryCreation, ketBra_true_false_eq_pauli, liftSingleQubit_linear_smul,
    liftSingleQubit_linear_sub, liftSingleQubit_linear_smul]

/-- **Repaired Eq. (8) (`main.tex:321-322`)**: the unary annihilation operator in terms of Pauli
matrices carries the factor `1/2`: `a_q = (1/2) (σ^x_q + i σ^y_q)`. -/
theorem unaryAnnihilation_eq_pauli {ι : Type*} (q : ι) :
    unaryAnnihilation q =
      (1 / 2 : ℂ) •
        (liftSingleQubit q Cslib.Quantum.pauliX +
          Complex.I • liftSingleQubit q Cslib.Quantum.pauliY) := by
  rw [unaryAnnihilation, ketBra_false_true_eq_pauli, liftSingleQubit_linear_smul,
    liftSingleQubit_linear_add, liftSingleQubit_linear_smul]

/-- **Eq. (7) (`\label{eq:BosonicCommutationRule}`, first two relations, `main.tex:310-311`)**:
unary creation operators commute pairwise, and unary annihilation operators commute pairwise. -/
theorem commutator_unaryCreation_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (q₁ q₂ : ι) :
    ⁅unaryCreation q₁, unaryCreation q₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  by_cases hq : q₁ = q₂
  · subst hq; rfl
  · exact liftSingleQubit_comm_of_ne hq _ _

/-- Unary annihilation operators commute pairwise (`main.tex:311`). -/
theorem commutator_unaryAnnihilation_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₁ q₂ : ι) : ⁅unaryAnnihilation q₁, unaryAnnihilation q₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  by_cases hq : q₁ = q₂
  · subst hq; rfl
  · exact liftSingleQubit_comm_of_ne hq _ _

/-- **Eq. (7) off-diagonal case (`main.tex:313`)**: unary annihilation and creation operators on
distinct modals `q₁ ≠ q₂` commute. -/
theorem commutator_unaryAnnihilation_unaryCreation_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q₁ q₂ : ι} (hq : q₁ ≠ q₂) :
    ⁅unaryAnnihilation q₁, unaryCreation q₂⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  exact liftSingleQubit_comm_of_ne hq _ _

/-- **Formalization note counterexample and repair for Eq. (7) same-modal commutator
(`main.tex:313`)**: for the two-level (hard-core bosonic) unary operators defined in Eq. (6),
`[a_q, a_q^\dagger] = σ^z_q ≠ I`, while the same-modal anticommutator equals `I`. -/
theorem commutator_unaryAnnihilation_unaryCreation_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) :
    ⁅unaryAnnihilation q, unaryCreation q⁆ = liftSingleQubit q Cslib.Quantum.pauliZ ∧
    ⁅unaryAnnihilation q, unaryCreation q⁆ ≠ 1 ∧
    unaryAnnihilation q * unaryCreation q + unaryCreation q * unaryAnnihilation q = 1 := by
  have hDiff : ketBra false true * ketBra true false - ketBra true false * ketBra false true =
      Cslib.Quantum.pauliZ := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, Cslib.Quantum.pauliZ_apply]
  have hSum :
      ketBra false true * ketBra true false + ketBra true false * ketBra false true = 1 := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply]
  have hComm : ⁅unaryAnnihilation q, unaryCreation q⁆ =
      liftSingleQubit q Cslib.Quantum.pauliZ := by
    rw [Ring.lie_def, unaryAnnihilation, unaryCreation, liftSingleQubit_mul_same,
      liftSingleQubit_mul_same, ← liftSingleQubit_linear_sub, hDiff]
  have hAnti : unaryAnnihilation q * unaryCreation q + unaryCreation q * unaryAnnihilation q =
      1 := by
    rw [unaryAnnihilation, unaryCreation, liftSingleQubit_mul_same, liftSingleQubit_mul_same,
      ← liftSingleQubit_linear_add, hSum, liftSingleQubit_one]
  refine ⟨hComm, ?_, hAnti⟩
  intro hEq
  rw [hComm] at hEq
  let x : ι → Bool := fun _ ↦ true
  have hEntry := congrFun (congrFun hEq x) x
  simp [liftSingleQubit, x, Cslib.Quantum.pauliZ_apply] at hEntry
  norm_num at hEntry

/-! ### Binary encoding tensor factorization (`main.tex:331-350`) -/

/-- Binary-encoded modal transition operator `|k⟩⟨h| = ⨂_{j=1}^m |k_j⟩⟨h_j|` on `m` qubits
(`main.tex:335-340`). -/
def binaryKetBra {m : ℕ} (k h : Fin m → Bool) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun y z ↦ ∏ j : Fin m, ketBra (k j) (h j) (y j) (z j)

/-- Exact matrix entries of `binaryKetBra k h`: `1` at `(k, h)` and `0` elsewhere. -/
theorem binaryKetBra_apply {m : ℕ} (k h y z : Fin m → Bool) :
    binaryKetBra k h y z = if y = k ∧ z = h then 1 else 0 := by
  simp only [binaryKetBra, Matrix.of_apply, ketBra_apply]
  by_cases hyz : y = k ∧ z = h
  · rcases hyz with ⟨rfl, rfl⟩
    simp
  · simp only [hyz, ↓reduceIte]
    have hDiff : ∃ j : Fin m, ¬ (y j = k j ∧ z j = h j) := by
      by_contra hAll
      push Not at hAll
      exact hyz ⟨funext fun j ↦ (hAll j).1, funext fun j ↦ (hAll j).2⟩
    rcases hDiff with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end Papers.arxiv_2311_03719
