module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis D. Leonidas, Alexander Dukakis,
   Benjamin Tan, Dimitris G. Angelakis, "Qubit efficient quantum algorithms for the vehicle
   routing problem on NISQ processors", arXiv:2306.08507, https://arxiv.org/abs/2306.08507.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_08507.IsingAndAlgorithms
public import Papers.arxiv_2306_08507.VRPTW

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Systematic Qubit-Efficient Encoding, Minimal Encoding Cost Function, and Normalized Cost

Formalizes Section 5 (`sec:minimalencoding`, Eqs. (8)–(11), `Eq:MinEncoding`,
`Eq:MinEncodingProb`, `Eq:C1`), Section 6.2 (`Eq:normalizedcf`), and Section 8 (`main.tex:499-510`)
of Leonidas, Dukakis, Tan, and Angelakis, *"Qubit efficient quantum algorithms for the vehicle
routing problem on NISQ processors"* (`arXiv:2306.08507`).

## Main definitions

* `Papers.arxiv_2306_08507.systematicQubits`, `minimalEncodingQubits`, `fullEncodingQubits`:
  qubit counts `n_a + ⌈log₂ ⌈n_c / n_a⌉⌉`, `1 + ⌈log₂ n_c⌉`, and `n_c`.
* `Papers.arxiv_2306_08507.registerKet`, `minEncodingState`: minimal-encoding bipartite state
  `|ψ_me⟩ = ∑_k β_k (a_k |0⟩_a + b_k |1⟩_a) ⊗ |φ_k⟩_r` (Eq. `Eq:MinEncoding`).
* `Papers.arxiv_2306_08507.registerProjector`, `ancillaOneProjector`: register projector
  `P_k = I_a ⊗ |φ_k⟩⟨φ_k|_r` and ancilla-`|1⟩` projector `P_k^1 = |1⟩⟨1|_a ⊗ |φ_k⟩⟨φ_k|_r`.
* `Papers.arxiv_2306_08507.productBitProb`, `productBitPMF`: independent product distribution
  `P(x) = ∏_k P(x_k)` induced by marginal probabilities `p_k = |b_k|²` (Eq. `Eq:MinEncodingProb`).
* `Papers.arxiv_2306_08507.minEncodingCost`, `minEncodingProjectorCost`, `regularizedBitProb`:
  exact `O(n_c²)` minimal-encoding cost function and its `0.5`-fallback estimator for unmeasured
  register states (`main.tex:327-344`).
* `Papers.arxiv_2306_08507.normalizedCost`: normalized cost `(C - C_min) / (C_max - C_min)`
  (Eq. `Eq:normalizedcf`, `main.tex:428`).

## Main results

* `Papers.arxiv_2306_08507.minimalEncodingQubits_le_systematicQubits`: proves that minimal
  encoding (`n_a = 1`) achieves the smallest qubit count across all valid subgroup sizes `n_a ≥ 1`
  (`main.tex:320`).
* `Papers.arxiv_2306_08507.paper_instance_qubit_counts`: verifies exact qubit and Hilbert-space
  counts for `n_c ∈ {4, 11, 16, 128, 3964}` (`main.tex:135, 255, 360, 499-510`).
* `Papers.arxiv_2306_08507.norm_sq_minEncodingState`, `expect_registerProjector`,
  `expect_ancillaOneProjector`, `projectorRatio_eq_norm_sq_b`: exact normalization and projector
  expectation values `⟨P_k⟩ = |β_k|²`, `⟨P_k^1⟩ = |β_k|² |b_k|²`.
* `Papers.arxiv_2306_08507.sum_productBitProb_eq_one`, `sum_productBitProb_bit`,
  `sum_productBitProb_pair`, `productBitProb_covariance_zero`: normalization, exact marginals,
  and zero pairwise covariance of the minimal-encoding bitstring distribution.
* `Papers.arxiv_2306_08507.expected_quboCost_productBitProb_eq_minEncodingCost` and
  `minEncodingProjectorCost_eq_expected_quboCost`: exact collapse of the `2^{n_c}`-term QUBO
  expectation to the `n_c²`-term minimal-encoding projector cost (Eq. `Eq:C1`).
* `Papers.arxiv_2306_08507.minEncodingCost_eq_unique_min_iff`,
  `productBitProb_pos_all_of_interior`, `minEncoding_no_anticorrelated_support`: unique-minimum
  concentration and inability of minimal encoding to represent classical anti-correlations
  (`main.tex:346-347, 485-486`).
* `Papers.arxiv_2306_08507.minEncodingProb_literal_formula_fails`: witness refuting the literal
  first line `P(x) = ∏_k |b_k|²` in `main.tex:314`.
* `Papers.arxiv_2306_08507.normalizedCost_mem_Icc`, `normalizedCost_shift_invariant`: range and
  affine shift-invariance of `C_norm` (showing `vrptwPenalizedCost` and `quboCost` share identical
  normalized costs).
-/

public section

namespace Papers.arxiv_2306_08507

open Finset Matrix Cslib.BitString Cslib.Quantum
open scoped Kronecker

/-! ### Section 5 & Section 8: Systematic Qubit-Count Scaling -/

/-- Number of subgroups `⌈n_c / n_a⌉` when partitioning `n_c` classical variables into blocks of
size `n_a` (`main.tex:295-296`). -/
def subgroupCount (n_c n_a : ℕ) : ℕ :=
  (n_c + n_a - 1) / n_a

/-- Total qubits `n_a + ⌈log₂ ⌈n_c / n_a⌉⌉` used by the systematic encoding scheme with `n_a`
ancilla qubits (`main.tex:296`). -/
def systematicQubits (n_c n_a : ℕ) : ℕ :=
  n_a + Nat.clog 2 (subgroupCount n_c n_a)

/-- Minimal-encoding qubit count `n_q = 1 + ⌈log₂ n_c⌉` (`n_a = 1`; `main.tex:320, 499`). -/
def minimalEncodingQubits (n_c : ℕ) : ℕ :=
  1 + Nat.clog 2 n_c

/-- Full-encoding qubit count `n_q = n_c` (`n_a = n_c`; `main.tex:298`). -/
def fullEncodingQubits (n_c : ℕ) : ℕ :=
  n_c

theorem minimalEncodingQubits_eq_systematicQubits_one (n_c : ℕ) :
    systematicQubits n_c 1 = minimalEncodingQubits n_c := by
  simp [systematicQubits, subgroupCount, minimalEncodingQubits]

theorem fullEncodingQubits_eq_systematicQubits_self {n_c : ℕ} (hn : 1 ≤ n_c) :
    systematicQubits n_c n_c = fullEncodingQubits n_c := by
  have hsub : subgroupCount n_c n_c = 1 := by
    unfold subgroupCount
    have h1 : n_c + n_c - 1 = n_c + (n_c - 1) := by omega
    rw [h1, Nat.add_div_left _ (by omega)]
    have hlt : (n_c - 1) / n_c = 0 := Nat.div_eq_of_lt (by omega)
    omega
  simp [systematicQubits, fullEncodingQubits, hsub]

/-- The `minimalEncodingQubits n_c - 1` register qubits provide at least `n_c` orthogonal register
basis states (`2 ^ (minimalEncodingQubits n_c - 1) ≥ n_c`). -/
theorem minimalEncoding_register_capacity (n_c : ℕ) :
    n_c ≤ 2 ^ (minimalEncodingQubits n_c - 1) := by
  unfold minimalEncodingQubits
  simpa using Nat.le_pow_clog one_lt_two n_c

private theorem nat_le_two_pow_pred {a : ℕ} (ha : 1 ≤ a) : a ≤ 2 ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : m + 1 ≤ 2 ^ m := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      omega

/-- Optimality of minimal encoding (`main.tex:320`): for every `n_c ≥ 1` and every ancilla size
`n_a ≥ 1`, minimal encoding (`n_a = 1`) achieves the minimum possible total qubit count among all
systematic encodings: `1 + ⌈log₂ n_c⌉ ≤ n_a + ⌈log₂ ⌈n_c / n_a⌉⌉`. -/
theorem minimalEncodingQubits_le_systematicQubits {n_c n_a : ℕ}
    (hnc : 1 ≤ n_c) (hna : 1 ≤ n_a) :
    minimalEncodingQubits n_c ≤ systematicQubits n_c n_a := by
  unfold minimalEncodingQubits systematicQubits
  set q := subgroupCount n_c n_a
  set r := Nat.clog 2 q
  have hnc_le_mul : n_c ≤ n_a * q := by
    have hmod := Nat.div_add_mod (n_c + n_a - 1) n_a
    have hlt : (n_c + n_a - 1) % n_a < n_a := Nat.mod_lt _ (by omega)
    change n_a * q + (n_c + n_a - 1) % n_a = n_c + n_a - 1 at hmod
    omega
  have hq_le : q ≤ 2 ^ r := Nat.le_pow_clog one_lt_two q
  have hna_le : n_a ≤ 2 ^ (n_a - 1) := nat_le_two_pow_pred hna
  have hpow : n_c ≤ 2 ^ (n_a - 1 + r) := by
    calc
      n_c ≤ n_a * q := hnc_le_mul
      _ ≤ 2 ^ (n_a - 1) * 2 ^ r := Nat.mul_le_mul hna_le hq_le
      _ = 2 ^ (n_a - 1 + r) := (pow_add 2 (n_a - 1) r).symm
  have hclog : Nat.clog 2 n_c ≤ n_a - 1 + r :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hpow
  omega

/-- Minimal encoding never uses more qubits than full encoding for `n_c ≥ 1`. -/
theorem minimalEncodingQubits_le_fullEncodingQubits {n_c : ℕ} (hn : 1 ≤ n_c) :
    minimalEncodingQubits n_c ≤ fullEncodingQubits n_c := by
  rw [← fullEncodingQubits_eq_systematicQubits_self hn]
  exact minimalEncodingQubits_le_systematicQubits hn hn

/-- Minimal encoding uses strictly fewer qubits than full encoding for all `n_c ≥ 4`. -/
theorem minimalEncodingQubits_lt_fullEncodingQubits {n_c : ℕ} (hn : 4 ≤ n_c) :
    minimalEncodingQubits n_c < fullEncodingQubits n_c := by
  unfold minimalEncodingQubits fullEncodingQubits
  have hlt : n_c ≤ 2 ^ (n_c - 2) := by
    induction n_c with
    | zero => omega
    | succ k ih =>
      rcases k with _ | _ | _ | m
      · omega
      · omega
      · omega
      · rcases m with _ | m'
        · norm_num
        · have hm : m' + 4 ≤ 2 ^ (m' + 2) := ih (by omega)
          have hpow : 2 ^ (m' + 3) = 2 * 2 ^ (m' + 2) := by rw [pow_succ, mul_comm]
          change m' + 5 ≤ 2 ^ (m' + 3)
          omega
  have hclog : Nat.clog 2 n_c ≤ n_c - 2 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hlt
  omega

/-- Exact qubit and basis-state counts for all VRPTW benchmark instances in the paper:
`n_c ∈ {4, 11, 16, 128, 3964}` (`main.tex:135, 255, 360, 499-510`). -/
theorem paper_instance_qubit_counts :
    minimalEncodingQubits 4 = 3 ∧
      minimalEncodingQubits 11 = 5 ∧
      minimalEncodingQubits 16 = 5 ∧
      minimalEncodingQubits 128 = 8 ∧
      minimalEncodingQubits 3964 = 13 ∧
      2 ^ 12 = 4096 ∧
      3964 ≤ 2 ^ 12 ∧
      2 ^ 13 = 8192 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
    unfold minimalEncodingQubits
  · have h : Nat.clog 2 4 = 2 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)
    omega
  · have h : Nat.clog 2 11 = 4 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)
    omega
  · have h : Nat.clog 2 16 = 4 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)
    omega
  · have h : Nat.clog 2 128 = 7 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)
    omega
  · have h : Nat.clog 2 3964 = 12 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num)
    omega

/-! ### Section 5.1: Minimal Encoding State and Register/Ancilla Projectors -/

section MinEncodingQuantum

variable {n_c : ℕ} {Reg : Type*}

/-- Canonical computational-basis register state `|φ_k⟩_r` on `⌈log₂ n_c⌉` register qubits,
using `Cslib.BitString.indexBits` (`main.tex:309`). -/
noncomputable def registerKet (k : Fin n_c) : Qubits (Nat.clog 2 n_c) :=
  ket (indexBits k)

/-- The canonical register basis states `{|φ_k⟩_r}` form an orthonormal family in
`Qubits (⌈log₂ n_c⌉)`. -/
theorem orthonormal_registerKet : Orthonormal ℂ (registerKet (n_c := n_c)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [registerKet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    ket_apply]
  rw [Finset.sum_eq_single (indexBits j)]
  · by_cases h : i = j
    · subst h; simp
    · have hne : indexBits j ≠ indexBits i := fun heq => h (indexBits_injective heq).symm
      simp [h, hne]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Minimal-encoding parameterized quantum state
`|ψ_me⟩ = ∑_{k=1}^{n_c} β_k (a_k |0⟩_a + b_k |1⟩_a) ⊗ |φ_k⟩_r`
(Eq. `Eq:MinEncoding`, `main.tex:306`). -/
noncomputable def minEncodingState (β a b : Fin n_c → ℂ)
    (φ : Fin n_c → EuclideanSpace ℂ Reg) : EuclideanSpace ℂ (Bool × Reg) :=
  ∑ k : Fin n_c, β k • prodState (a k • ket false + b k • ket true) (φ k)

/-- Register projector `P_k = I_a ⊗ |φ_k⟩⟨φ_k|_r` acting on `Bool × Reg` (`main.tex:332`). -/
noncomputable def registerProjector (φk : EuclideanSpace ℂ Reg) :
    Matrix (Bool × Reg) (Bool × Reg) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ pureState φk

/-- Ancilla-`|1⟩` register projector `P_k^1 = |1⟩⟨1|_a ⊗ |φ_k⟩⟨φ_k|_r` (`main.tex:332`). -/
noncomputable def ancillaOneProjector (φk : EuclideanSpace ℂ Reg) :
    Matrix (Bool × Reg) (Bool × Reg) ℂ :=
  pureState (ket true) ⊗ₖ pureState φk

private theorem pureState_mul_self [Fintype Reg] {v : EuclideanSpace ℂ Reg} (hv : ‖v‖ = 1) :
    pureState v * pureState v = pureState v := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply]
  have hsum : ∑ k : Reg, star (v.ofLp k) * v.ofLp k = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hnorm
    have hc : ∑ k : Reg, star (v.ofLp k) * v.ofLp k =
        ((∑ k : Reg, ‖v.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hc, ← hnorm, Complex.ofReal_one]
  calc
    ∑ k : Reg, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j))
        = (v.ofLp i * star (v.ofLp j)) * ∑ k : Reg, star (v.ofLp k) * v.ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = v.ofLp i * star (v.ofLp j) := by rw [hsum, mul_one]

theorem registerProjector_isHermitian (φk : EuclideanSpace ℂ Reg) :
    (registerProjector φk).IsHermitian := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  simp only [Matrix.conjTranspose_apply, registerProjector, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pureState_apply, star_mul', star_star]
  by_cases h : b₁ = b₂
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

theorem registerProjector_mul_self [Fintype Reg] {φk : EuclideanSpace ℂ Reg} (hφ : ‖φk‖ = 1) :
    registerProjector φk * registerProjector φk = registerProjector φk := by
  unfold registerProjector
  rw [← Matrix.mul_kronecker_mul, mul_one, pureState_mul_self hφ]

theorem ancillaOneProjector_isHermitian (φk : EuclideanSpace ℂ Reg) :
    (ancillaOneProjector φk).IsHermitian := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  simp only [Matrix.conjTranspose_apply, ancillaOneProjector, Matrix.kroneckerMap_apply,
    pureState_apply, ket_apply, star_mul', star_star]
  cases b₁ <;> cases b₂ <;> simp [mul_comm]

theorem ancillaOneProjector_mul_self [Fintype Reg] {φk : EuclideanSpace ℂ Reg} (hφ : ‖φk‖ = 1) :
    ancillaOneProjector φk * ancillaOneProjector φk = ancillaOneProjector φk := by
  unfold ancillaOneProjector
  rw [← Matrix.mul_kronecker_mul, pureState_mul_self hφ]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, ket_apply]
  cases i <;> cases j <;> simp

private theorem ancilla_norm_sq (a b : ℂ) :
    ‖a • (ket false : EuclideanSpace ℂ Bool) + b • ket true‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ket_apply, add_comm]

/-- Squared norm of the minimal-encoding state (`main.tex:306`): when `{|φ_k⟩_r}` is orthonormal
and `|a_k|² + |b_k|² = 1` for every `k`, `‖|ψ_me⟩‖² = ∑_k |β_k|²`. -/
theorem norm_sq_minEncodingState [Fintype Reg] (β a b : Fin n_c → ℂ)
    (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) (hab : ∀ k : Fin n_c, ‖a k‖ ^ 2 + ‖b k‖ ^ 2 = 1) :
    ‖minEncodingState β a b φ‖ ^ 2 = ∑ k : Fin n_c, ‖β k‖ ^ 2 := by
  have hc : ((‖minEncodingState β a b φ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ k : Fin n_c, ‖β k‖ ^ 2 : ℝ) : ℂ) := by
    have hself : ((‖minEncodingState β a b φ‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (minEncodingState β a b φ) (minEncodingState β a b φ) := by
      rw [inner_self_eq_norm_sq_to_K]
      exact Complex.ofReal_pow ‖minEncodingState β a b φ‖ 2
    rw [hself, minEncodingState, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, inner_prodState]
      have horth : inner ℂ (φ k) (φ k) = 1 := (orthonormal_iff_ite.mp hφ k k).trans (by simp)
      have hanc : inner ℂ (a k • ket false + b k • ket true)
          (a k • ket false + b k • ket true) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖a k • (ket false : EuclideanSpace ℂ Bool) + b k • ket true‖ : ℝ) : ℂ) ^ 2 = 1
        rw [← Complex.ofReal_pow, ancilla_norm_sq, hab k, Complex.ofReal_one]
      rw [horth, hanc, mul_one, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    · intro l _ hlk
      rw [inner_smul_left, inner_smul_right, inner_prodState]
      have horth : inner ℂ (φ k) (φ l) = 0 :=
        (orthonormal_iff_ite.mp hφ k l).trans (by simp [Ne.symm hlk])
      rw [horth, mul_zero, mul_zero, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  exact Complex.ofReal_injective hc

private theorem pureState_mulVec [Fintype Reg] (v w : EuclideanSpace ℂ Reg) :
    pureState v *ᵥ w.ofLp = (inner ℂ v w) • v.ofLp := by
  funext i
  simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem toEuclideanCLM_registerProjector_apply [Fintype Reg] [DecidableEq Reg]
    (β a b : Fin n_c → ℂ) (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) (k : Fin n_c) :
    toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (registerProjector (φ k))
        (minEncodingState β a b φ) =
      β k • prodState (a k • ket false + b k • ket true) (φ k) := by
  ext p
  rw [Matrix.ofLp_toEuclideanCLM, minEncodingState]
  have hofLp :
      (∑ l : Fin n_c, β l • prodState (a l • ket false + b l • ket true) (φ l)).ofLp =
        ∑ l : Fin n_c, β l • (prodState (a l • ket false + b l • ket true) (φ l)).ofLp := by
    funext q; simp
  rw [hofLp, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    registerProjector, kronecker_mulVec_prodState, Matrix.one_mulVec, pureState_mulVec]
  rw [Finset.sum_eq_single k]
  · have hkk : inner ℂ (φ k) (φ k) = 1 := (orthonormal_iff_ite.mp hφ k k).trans (by simp)
    rw [hkk]
    simp [prodState_apply]
  · intro l _ hlk
    have hkl : inner ℂ (φ k) (φ l) = 0 :=
      (orthonormal_iff_ite.mp hφ k l).trans (by simp [Ne.symm hlk])
    simp [hkl]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem toEuclideanCLM_ancillaOneProjector_apply [Fintype Reg] [DecidableEq Reg]
    (β a b : Fin n_c → ℂ) (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) (k : Fin n_c) :
    toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (ancillaOneProjector (φ k))
        (minEncodingState β a b φ) =
      (β k * b k) • prodState (ket true) (φ k) := by
  ext p
  rw [Matrix.ofLp_toEuclideanCLM, minEncodingState]
  have hofLp :
      (∑ l : Fin n_c, β l • prodState (a l • ket false + b l • ket true) (φ l)).ofLp =
        ∑ l : Fin n_c, β l • (prodState (a l • ket false + b l • ket true) (φ l)).ofLp := by
    funext q; simp
  rw [hofLp, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ancillaOneProjector, kronecker_mulVec_prodState, pureState_mulVec]
  rw [Finset.sum_eq_single k]
  · have hkk : inner ℂ (φ k) (φ k) = 1 := (orthonormal_iff_ite.mp hφ k k).trans (by simp)
    have hanc : inner ℂ (ket true : EuclideanSpace ℂ Bool)
        (a k • ket false + b k • ket true) = b k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ket_apply]
    rw [hkk, hanc]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply]
    ring
  · intro l _ hlk
    have hkl : inner ℂ (φ k) (φ l) = 0 :=
      (orthonormal_iff_ite.mp hφ k l).trans (by simp [Ne.symm hlk])
    simp [hkl]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact register-projector expectation value `⟨ψ_me| P_k |ψ_me⟩ = |β_k|²` (`main.tex:328-332`). -/
theorem expect_registerProjector [Fintype Reg] [DecidableEq Reg] (β a b : Fin n_c → ℂ)
    (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) {k : Fin n_c} (hab : ‖a k‖ ^ 2 + ‖b k‖ ^ 2 = 1) :
    inner ℂ (minEncodingState β a b φ)
        (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (registerProjector (φ k))
          (minEncodingState β a b φ)) =
      ((‖β k‖ ^ 2 : ℝ) : ℂ) := by
  rw [toEuclideanCLM_registerProjector_apply β a b φ hφ k, minEncodingState, sum_inner]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, inner_prodState]
    have horth : inner ℂ (φ k) (φ k) = 1 := (orthonormal_iff_ite.mp hφ k k).trans (by simp)
    have hanc : inner ℂ (a k • ket false + b k • ket true)
        (a k • ket false + b k • ket true) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖a k • (ket false : EuclideanSpace ℂ Bool) + b k • ket true‖ : ℝ) : ℂ) ^ 2 = 1
      rw [← Complex.ofReal_pow, ancilla_norm_sq, hab, Complex.ofReal_one]
    rw [horth, hanc, mul_one, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro l _ hlk
    rw [inner_smul_left, inner_smul_right, inner_prodState]
    have horth : inner ℂ (φ l) (φ k) = 0 :=
      (orthonormal_iff_ite.mp hφ l k).trans (by simp [hlk])
    rw [horth, mul_zero, mul_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact ancilla-`|1⟩` projector expectation value `⟨ψ_me| P_k^1 |ψ_me⟩ = |β_k|² |b_k|²`
(`main.tex:328-332`). -/
theorem expect_ancillaOneProjector [Fintype Reg] [DecidableEq Reg] (β a b : Fin n_c → ℂ)
    (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) (k : Fin n_c) :
    inner ℂ (minEncodingState β a b φ)
        (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (ancillaOneProjector (φ k))
          (minEncodingState β a b φ)) =
      ((‖β k‖ ^ 2 * ‖b k‖ ^ 2 : ℝ) : ℂ) := by
  rw [toEuclideanCLM_ancillaOneProjector_apply β a b φ hφ k, minEncodingState, sum_inner]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, inner_prodState]
    have horth : inner ℂ (φ k) (φ k) = 1 := (orthonormal_iff_ite.mp hφ k k).trans (by simp)
    have hanc : inner ℂ (a k • ket false + b k • ket true) (ket true : EuclideanSpace ℂ Bool) =
        star (b k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, ket_apply]
    rw [horth, hanc, mul_one]
    have hβ : β k * (starRingEnd ℂ) (β k) = ((‖β k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : b k * star (b k) = ((‖b k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul]
    calc
      (starRingEnd ℂ) (β k) * (β k * b k * star (b k))
          = (β k * (starRingEnd ℂ) (β k)) * (b k * star (b k)) := by ring
      _ = ((‖β k‖ ^ 2 : ℝ) : ℂ) * ((‖b k‖ ^ 2 : ℝ) : ℂ) := by rw [hβ, hb]
  · intro l _ hlk
    rw [inner_smul_left, inner_smul_right, inner_prodState]
    have horth : inner ℂ (φ l) (φ k) = 0 :=
      (orthonormal_iff_ite.mp hφ l k).trans (by simp [hlk])
    rw [horth, mul_zero, mul_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Projector ratio identity (`main.tex:328-330`): whenever `β_k ≠ 0`,
`⟨P_k^1⟩ / ⟨P_k⟩ = |b_k|²`. -/
theorem projectorRatio_eq_norm_sq_b [Fintype Reg] [DecidableEq Reg] (β a b : Fin n_c → ℂ)
    (φ : Fin n_c → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) {k : Fin n_c} (hab : ‖a k‖ ^ 2 + ‖b k‖ ^ 2 = 1)
    (hβ : β k ≠ 0) :
    (inner ℂ (minEncodingState β a b φ)
        (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (ancillaOneProjector (φ k))
          (minEncodingState β a b φ))).re /
      (inner ℂ (minEncodingState β a b φ)
        (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (registerProjector (φ k))
          (minEncodingState β a b φ))).re =
      ‖b k‖ ^ 2 := by
  rw [expect_ancillaOneProjector β a b φ hφ k, expect_registerProjector β a b φ hφ hab]
  simp only [Complex.ofReal_re]
  have hpos : ‖β k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
  exact mul_div_cancel_left₀ (‖b k‖ ^ 2) hpos

/-- Computational-basis measurement bridge: when `φ k = |enc k⟩_r` for an injection
`enc : Fin n_c ↪ Reg`, `⟨P_k^1⟩` equals the Born probability `measureProb ψ {(true, enc k)}`. -/
theorem measureProb_minEncodingState_ancillaOne [DecidableEq Reg] (β a b : Fin n_c → ℂ)
    (enc : Fin n_c ↪ Reg) (k : Fin n_c) :
    measureProb (minEncodingState β a b (fun l => ket (enc l))) {(true, enc k)} =
      ‖β k‖ ^ 2 * ‖b k‖ ^ 2 := by
  simp only [measureProb, Finset.sum_singleton, minEncodingState]
  have hof : (∑ l : Fin n_c, β l • prodState (a l • ket false + b l • ket true)
      (ket (enc l))).ofLp (true, enc k) = β k * b k := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      prodState_apply, WithLp.ofLp_add, Pi.add_apply, ket_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      have hne : enc k ≠ enc l := fun h => hlk (enc.injective h).symm
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hof, norm_mul, mul_pow]

/-- Regularized bit-`1` probability estimator (`main.tex:344`): returns `⟨P_k^1⟩ / ⟨P_k⟩` when
`⟨P_k⟩ > 0`, and falls back to `1/2` (50% guessing) when register state `k` is unmeasured
(`⟨P_k⟩ = 0`). -/
noncomputable def regularizedBitProb (pReg pOne : ℝ) : ℝ :=
  if pReg = 0 then (1 / 2 : ℝ) else pOne / pReg

/-- Whenever `0 ≤ pOne ≤ pReg`, the regularized estimator always lies in `[0, 1]`
(`main.tex:344`). -/
theorem regularizedBitProb_mem_Icc {pReg pOne : ℝ}
    (h0 : 0 ≤ pOne) (hle : pOne ≤ pReg) :
    0 ≤ regularizedBitProb pReg pOne ∧ regularizedBitProb pReg pOne ≤ 1 := by
  unfold regularizedBitProb
  split_ifs with h
  · constructor <;> norm_num
  · have hpos : 0 < pReg := lt_of_le_of_ne (le_trans h0 hle) (Ne.symm h)
    exact ⟨div_nonneg h0 (le_of_lt hpos), (div_le_one hpos).mpr hle⟩

end MinEncodingQuantum

/-! ### Section 5.1: Product Distribution, Cost Collapse, Optimality & Limitations -/

section ProductAndCost

variable {n : ℕ}

/-- Independent product probability distribution `P(x) = ∏_{k=1}^n P(x_k)` over classical
bitstrings `x ∈ {0, 1}^n` induced by marginal bit-`1` probabilities `p_k`
(Eq. `Eq:MinEncodingProb`, `main.tex:312-318`). -/
def productBitProb (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ k : Fin n, if x k then p k else 1 - p k

theorem productBitProb_nonneg {p : Fin n → ℝ}
    (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1) (x : Fin n → Bool) :
    0 ≤ productBitProb p x := by
  unfold productBitProb
  refine Finset.prod_nonneg fun k _ => ?_
  cases x k
  · simp; linarith [(hp k).2]
  · simp [(hp k).1]

/-- The product distribution `productBitProb p` sums to `1` over all `2^n` bitstrings. -/
theorem sum_productBitProb_eq_one (p : Fin n → ℝ) :
    ∑ x : Fin n → Bool, productBitProb p x = 1 := by
  unfold productBitProb
  rw [← Fintype.prod_sum (fun (k : Fin n) (b : Bool) => if b then p k else 1 - p k)]
  refine Finset.prod_eq_one fun k _ => ?_
  simp

/-- The minimal-encoding bitstring sampler as a genuine Mathlib `PMF (Fin n → Bool)`. -/
noncomputable def productBitPMF (p : Fin n → ℝ)
    (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (productBitProb p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => productBitProb_nonneg hp x),
      sum_productBitProb_eq_one, ENNReal.ofReal_one])

theorem productBitPMF_apply_toReal (p : Fin n → ℝ)
    (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1) (x : Fin n → Bool) :
    (productBitPMF p hp x).toReal = productBitProb p x := by
  simp [productBitPMF, ENNReal.toReal_ofReal (productBitProb_nonneg hp x)]

/-- Single-bit marginal `P(x_k = 1) = E[x_k] = p_k` (`main.tex:312`). -/
theorem sum_productBitProb_bit (p : Fin n → ℝ) (k : Fin n) :
    ∑ x : Fin n → Bool, bitVal ℝ (x k) * productBitProb p x = p k := by
  have hfactor : ∀ x : Fin n → Bool,
      bitVal ℝ (x k) * productBitProb p x =
        ∏ j : Fin n,
          (if j = k then bitVal ℝ (x j) else 1) * (if x j then p j else 1 - p j) := fun x => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k (fun j => bitVal ℝ (x j))]
    simp [productBitProb]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum
    (fun (j : Fin n) (b : Bool) =>
      (if j = k then bitVal ℝ b else 1) * (if b then p j else 1 - p j))]
  rw [Finset.prod_eq_single k]
  · simp [bitVal_true, bitVal_false]
  · intro j _ hjk
    simp [hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Pairwise marginal for distinct bits `k ≠ l`: `E[x_k x_l] = p_k p_l` (`main.tex:324-331`). -/
theorem sum_productBitProb_pair (p : Fin n → ℝ) {k l : Fin n} (hkl : k ≠ l) :
    ∑ x : Fin n → Bool, bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x = p k * p l := by
  have hfactor : ∀ x : Fin n → Bool,
      bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x =
        ∏ j : Fin n,
          (if j = k ∨ j = l then bitVal ℝ (x j) else 1) *
            (if x j then p j else 1 - p j) := fun x => by
    rw [Finset.prod_mul_distrib]
    have hpair :
        ∏ j : Fin n, (if j = k ∨ j = l then bitVal ℝ (x j) else 1) =
          bitVal ℝ (x k) * bitVal ℝ (x l) := by
      have hset : (Finset.univ.filter fun j : Fin n => j = k ∨ j = l) = {k, l} := by
        ext j; simp
      rw [← Finset.prod_filter, hset, Finset.prod_pair hkl]
    rw [hpair, productBitProb]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum
    (fun (j : Fin n) (b : Bool) =>
      (if j = k ∨ j = l then bitVal ℝ b else 1) * (if b then p j else 1 - p j))]
  have hprod :
      ∏ j : Fin n, ∑ b : Bool,
          (if j = k ∨ j = l then bitVal ℝ b else 1) * (if b then p j else 1 - p j) =
        ∏ j ∈ ({k, l} : Finset (Fin n)),
          ∑ b : Bool,
            (if j = k ∨ j = l then bitVal ℝ b else 1) * (if b then p j else 1 - p j) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have hj' : ¬ (j = k ∨ j = l) := by simpa [Finset.mem_insert, Finset.mem_singleton] using hj
    simp [hj']
  rw [hprod, Finset.prod_pair hkl]
  simp [bitVal_true, bitVal_false]

/-- Zero classical correlation (`main.tex:346`): for distinct bits `k ≠ l`, the covariance
`E[x_k x_l] - E[x_k] E[x_l]` under the minimal-encoding product distribution is `0`. -/
theorem productBitProb_covariance_zero (p : Fin n → ℝ) {k l : Fin n} (hkl : k ≠ l) :
    (∑ x : Fin n → Bool, bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x) -
      (∑ x : Fin n → Bool, bitVal ℝ (x k) * productBitProb p x) *
        (∑ x : Fin n → Bool, bitVal ℝ (x l) * productBitProb p x) = 0 := by
  rw [sum_productBitProb_pair p hkl, sum_productBitProb_bit p k, sum_productBitProb_bit p l,
    sub_self]

/-- Minimal-encoding cost function `C_me(p) = ∑_{k≠l} A_{kl} p_k p_l + ∑_k A_{kk} p_k`
(Eq. (11), `main.tex:330`). -/
def minEncodingCost (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l : Fin n => k ≠ l), A k l * p k * p l) +
    ∑ k : Fin n, A k k * p k

/-- Minimal-encoding cost expressed directly via projector expectation ratios (Eq. `Eq:C1`,
`main.tex:328`). -/
noncomputable def minEncodingProjectorCost {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → EuclideanSpace ℂ Reg)
    (ψ : EuclideanSpace ℂ (Bool × Reg)) : ℝ :=
  minEncodingCost A fun k =>
    (inner ℂ ψ (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (ancillaOneProjector (φ k)) ψ)).re /
      (inner ℂ ψ (toEuclideanCLM (n := Bool × Reg) (𝕜 := ℂ) (registerProjector (φ k)) ψ)).re

/-- Central Cost-Collapse Theorem (`main.tex:324-331`): substituting the independent product
distribution `P(x) = ∏_k P(x_k)` into the `2^n`-term QUBO expectation `∑_x (xᵀ A x) P(x)`
collapses identically to the `n²`-term minimal-encoding cost function `minEncodingCost A p`. -/
theorem expected_quboCost_productBitProb_eq_minEncodingCost
    (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    ∑ x : Fin n → Bool, quboCost A x * productBitProb p x = minEncodingCost A p := by
  have hexpand :
      ∑ x : Fin n → Bool, quboCost A x * productBitProb p x =
        ∑ k : Fin n, ∑ l : Fin n,
          A k l * ∑ x : Fin n → Bool, bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x := by
    simp_rw [quboCost_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hexpand]
  have hinner : ∀ k : Fin n,
      ∑ l : Fin n,
          A k l * ∑ x : Fin n → Bool, bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x =
        (∑ l ∈ Finset.univ.filter (fun l : Fin n => k ≠ l), A k l * p k * p l) +
          A k k * p k := by
    intro k
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n => k ≠ l)
      (fun l => A k l * ∑ x : Fin n → Bool,
        bitVal ℝ (x k) * bitVal ℝ (x l) * productBitProb p x)).symm
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hkl : k ≠ l := (Finset.mem_filter.mp hl).2
      rw [sum_productBitProb_pair p hkl]
      ring
    · have hfilt : Finset.univ.filter (fun l : Fin n => ¬ k ≠ l) = {k} := by
        ext l; simp [eq_comm]
      rw [hfilt, Finset.sum_singleton]
      have hsq : ∀ x : Fin n → Bool,
          bitVal ℝ (x k) * bitVal ℝ (x k) = bitVal ℝ (x k) := fun x => by
        cases x k <;> simp [bitVal_true, bitVal_false]
      simp_rw [hsq]
      rw [sum_productBitProb_bit p k]
  simp_rw [hinner, Finset.sum_add_distrib]
  rfl

/-- End-to-end Minimal Encoding Cost Theorem (Eqs. `Eq:QUBOprob`, `Eq:MinEncoding`, `Eq:C1`,
`main.tex:306-332`): for any minimal-encoding state `|ψ_me⟩` with orthonormal register states
`{|φ_k⟩_r}`, `|a_k|² + |b_k|² = 1`, and nonzero register amplitudes `β_k ≠ 0`, the projector
cost `C_me(ψ_me)` equals both the `|b_k|²` formula and the classical QUBO expectation under
`productBitProb (fun k => |b_k|²)`. -/
theorem minEncodingProjectorCost_eq_expected_quboCost
    {Reg : Type*} [Fintype Reg] [DecidableEq Reg]
    (A : Matrix (Fin n) (Fin n) ℝ) (β a b : Fin n → ℂ)
    (φ : Fin n → EuclideanSpace ℂ Reg)
    (hφ : Orthonormal ℂ φ) (hab : ∀ k : Fin n, ‖a k‖ ^ 2 + ‖b k‖ ^ 2 = 1)
    (hβ : ∀ k : Fin n, β k ≠ 0) :
    minEncodingProjectorCost A φ (minEncodingState β a b φ) =
        minEncodingCost A (fun k => ‖b k‖ ^ 2) ∧
      minEncodingCost A (fun k => ‖b k‖ ^ 2) =
        ∑ x : Fin n → Bool, quboCost A x * productBitProb (fun k => ‖b k‖ ^ 2) x := by
  have hproj :
      minEncodingProjectorCost A φ (minEncodingState β a b φ) =
        minEncodingCost A (fun k => ‖b k‖ ^ 2) := by
    unfold minEncodingProjectorCost
    congr 1
    funext k
    exact projectorRatio_eq_norm_sq_b β a b φ hφ (hab k) (hβ k)
  exact ⟨hproj, (expected_quboCost_productBitProb_eq_minEncodingCost A (fun k => ‖b k‖ ^ 2)).symm⟩

/-- Term-count identity (`main.tex:342`): the off-diagonal plus diagonal terms in `C_me` number
exactly `n_c²` (compared with `2^{n_c}` computational basis terms in full encoding). -/
theorem minEncodingCost_term_count (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card + n = n ^ 2 := by
  have hcompl :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 ≠ p.2).card =
      (Finset.univ : Finset (Fin n × Fin n)).card :=
    Finset.card_filter_add_card_filter_not _
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 ≠ p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 ≠ p.2) =
        Finset.univ.image (fun k : Fin n => (k, k)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have htot : (Finset.univ : Finset (Fin n × Fin n)).card = n ^ 2 := by
    simp [sq]
  omega

/-- Lower bound: for all `p ∈ [0, 1]^n`, `minEncodingCost A p` is at least any lower bound `m`
on the classical QUBO cost. -/
theorem minEncodingCost_ge_of_forall_le (A : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1)
    (m : ℝ) (hm : ∀ x : Fin n → Bool, m ≤ quboCost A x) :
    m ≤ minEncodingCost A p := by
  rw [← expected_quboCost_productBitProb_eq_minEncodingCost]
  calc
    m = m * 1 := (mul_one m).symm
    _ = m * ∑ x : Fin n → Bool, productBitProb p x := by rw [sum_productBitProb_eq_one]
    _ = ∑ x : Fin n → Bool, m * productBitProb p x := Finset.mul_sum _ _ _
    _ ≤ ∑ x : Fin n → Bool, quboCost A x * productBitProb p x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x) (productBitProb_nonneg hp x)

/-- Upper bound: for all `p ∈ [0, 1]^n`, `minEncodingCost A p` is at most any upper bound `M`
on the classical QUBO cost. -/
theorem minEncodingCost_le_of_forall_ge (A : Matrix (Fin n) (Fin n) ℝ)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1)
    (M : ℝ) (hM : ∀ x : Fin n → Bool, quboCost A x ≤ M) :
    minEncodingCost A p ≤ M := by
  rw [← expected_quboCost_productBitProb_eq_minEncodingCost]
  calc
    ∑ x : Fin n → Bool, quboCost A x * productBitProb p x
        ≤ ∑ x : Fin n → Bool, M * productBitProb p x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hM x) (productBitProb_nonneg hp x)
    _ = M * ∑ x : Fin n → Bool, productBitProb p x := (Finset.mul_sum _ _ _).symm
    _ = M * 1 := by rw [sum_productBitProb_eq_one]
    _ = M := mul_one M

/-- Deterministic bit probabilities `p_k = bitVal ℝ (x k)` put probability `1` on `x` and `0`
on every other bitstring. -/
theorem productBitProb_bitVal (x y : Fin n → Bool) :
    productBitProb (fun k => bitVal ℝ (x k)) y = if y = x then 1 else 0 := by
  unfold productBitProb
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun k _ => ?_
    cases hy : y k
    · simp [hy, bitVal_false]
    · simp [hy, bitVal_true]
  · have hex : ∃ k : Fin n, y k ≠ x k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    cases hy : y k <;> cases hx : x k <;>
      simp [hy, hx, bitVal_true, bitVal_false] at hk ⊢

/-- Deterministic encoding of any classical bitstring `x` attains the exact QUBO cost `xᵀ A x`. -/
theorem minEncodingCost_bitVal (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    minEncodingCost A (fun k => bitVal ℝ (x k)) = quboCost A x := by
  rw [← expected_quboCost_productBitProb_eq_minEncodingCost]
  simp_rw [productBitProb_bitVal]
  simp

/-- Unique-minimizer characterization (`main.tex:485`): if `x*` is the unique global minimizer
of the QUBO `xᵀ A x`, then a product parameter vector `p ∈ [0, 1]^n` achieves minimum expected
cost `minEncodingCost A p = quboCost A x*` if and only if `p_k = bitVal ℝ (x*_k)` for every `k`
(producing the point mass on `x*`). -/
theorem minEncodingCost_eq_unique_min_iff (A : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → Bool} (hmin : IsQUBOMinimizer A xStar)
    (huniq : ∀ x : Fin n → Bool, IsQUBOMinimizer A x → x = xStar)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1) :
    minEncodingCost A p = quboCost A xStar ↔ ∀ k : Fin n, p k = bitVal ℝ (xStar k) := by
  constructor
  · intro heq
    have hdiff_zero :
        ∑ x : Fin n → Bool, (quboCost A x - quboCost A xStar) * productBitProb p x = 0 := by
      have hexpand :
          ∑ x : Fin n → Bool, (quboCost A x - quboCost A xStar) * productBitProb p x =
            minEncodingCost A p - quboCost A xStar * ∑ x : Fin n → Bool, productBitProb p x := by
        rw [← expected_quboCost_productBitProb_eq_minEncodingCost]
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexpand, sum_productBitProb_eq_one, mul_one, heq, sub_self]
    have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
        0 ≤ (quboCost A x - quboCost A xStar) * productBitProb p x := fun x _ =>
      mul_nonneg (sub_nonneg.mpr (hmin.le x)) (productBitProb_nonneg hp x)
    have hzero_off : ∀ x : Fin n → Bool, x ≠ xStar → productBitProb p x = 0 := by
      intro x hne
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero x (Finset.mem_univ x)
      have hgt : quboCost A xStar < quboCost A x := by
        apply lt_of_le_of_ne (hmin.le x)
        intro heq_cost
        apply hne
        exact huniq x ((isQUBOMinimizer_iff A x).mpr fun y => by rw [← heq_cost]; exact hmin.le y)
      rcases mul_eq_zero.mp hterm with h1 | h2
      · linarith
      · exact h2
    have hxStar_one : productBitProb p xStar = 1 := by
      have hsum := sum_productBitProb_eq_one p
      rw [Finset.sum_eq_single xStar (fun x _ hx => hzero_off x hx) (by simp)] at hsum
      exact hsum
    intro k
    have hmarg := sum_productBitProb_bit p k
    rw [Finset.sum_eq_single xStar (fun x _ hx => by rw [hzero_off x hx, mul_zero]) (by simp),
      hxStar_one, mul_one] at hmarg
    exact hmarg.symm
  · intro hp_eq
    have hfun : p = fun k => bitVal ℝ (xStar k) := funext hp_eq
    rw [hfun, minEncodingCost_bitVal]

/-- Positive support under interior marginals (`main.tex:347, 486`): whenever every bit has
strictly interior probability `0 < p_k < 1`, EVERY classical bitstring (including high-cost
infeasible assignments) has strictly positive sampling probability. -/
theorem productBitProb_pos_all_of_interior {p : Fin n → ℝ}
    (hp : ∀ k : Fin n, 0 < p k ∧ p k < 1) (x : Fin n → Bool) :
    0 < productBitProb p x := by
  unfold productBitProb
  refine Finset.prod_pos fun k _ => ?_
  cases x k
  · simp; linarith [(hp k).2]
  · simp [(hp k).1]

/-- Correlation obstruction (`main.tex:346, 486`): on two variables, no minimal-encoding product
distribution can place probability `1/2` on `(true, false)` and `(false, true)` while assigning
probability `0` to `(false, false)` and `(true, true)` (whereas the full-encoding Bell state
`(|10⟩ + |01⟩) / √2` does). -/
theorem minEncoding_no_anticorrelated_support :
    (¬ ∃ p : Fin 2 → ℝ,
      productBitProb p (fun i => decide (i = 0)) = 1 / 2 ∧
      productBitProb p (fun i => decide (i = 1)) = 1 / 2 ∧
      productBitProb p (fun _ => false) = 0 ∧
      productBitProb p (fun _ => true) = 0) ∧
    (∃ ψ : Qubits 2, ‖ψ‖ = 1 ∧
      ‖ψ.ofLp (fun i => decide (i = 0))‖ ^ 2 = 1 / 2 ∧
      ‖ψ.ofLp (fun i => decide (i = 1))‖ ^ 2 = 1 / 2 ∧
      ‖ψ.ofLp (fun _ => false)‖ ^ 2 = 0 ∧
      ‖ψ.ofLp (fun _ => true)‖ ^ 2 = 0) := by
  constructor
  · rintro ⟨p, h10, h01, h00, h11⟩
    simp only [productBitProb, Fin.prod_univ_two] at h10 h01 h00 h11
    have h10' : p 0 * (1 - p 1) = 1 / 2 := by simpa using h10
    have h01' : (1 - p 0) * p 1 = 1 / 2 := by simpa using h01
    have h00' : (1 - p 0) * (1 - p 1) = 0 := by simpa using h00
    have h11' : p 0 * p 1 = 0 := by simpa using h11
    have hmul : (p 0 * (1 - p 1)) * ((1 - p 0) * p 1) = (p 0 * p 1) * ((1 - p 0) * (1 - p 1)) := by
      ring
    rw [h10', h01', h11', h00'] at hmul
    norm_num at hmul
  · let x10 : Fin 2 → Bool := fun i => decide (i = 0)
    let x01 : Fin 2 → Bool := fun i => decide (i = 1)
    let ψ : Qubits 2 :=
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (ket x10 + ket x01)
    have hne : x10 ≠ x01 := fun h => by
      have := congrFun h 0
      simp [x10, x01] at this
    have h10_00 : x10 ≠ fun _ => false := fun h => by
      have := congrFun h 0; simp [x10] at this
    have h01_00 : x01 ≠ fun _ => false := fun h => by
      have := congrFun h 1; simp [x01] at this
    have h10_11 : x10 ≠ fun _ => true := fun h => by
      have := congrFun h 1; simp [x10] at this
    have h01_11 : x01 ≠ fun _ => true := fun h => by
      have := congrFun h 0; simp [x01] at this
    have hamp : ∀ y : Fin 2 → Bool,
        ‖ψ.ofLp y‖ ^ 2 = if y = x10 ∨ y = x01 then 1 / 2 else 0 := by
      intro y
      simp only [ψ, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        ket_apply]
      by_cases hy1 : y = x10
      · subst hy1
        simp [hne]
      · by_cases hy2 : y = x01
        · subst hy2
          simp [hy1]
        · simp [hy1, hy2]
    have hnorm : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hamp]
        have hfilt : (Finset.univ.filter fun y : Fin 2 → Bool => y = x10 ∨ y = x01) =
            {x10, x01} := by
          ext y; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
        norm_num
      nlinarith [norm_nonneg ψ]
    refine ⟨ψ, hnorm, ?_, ?_, ?_, ?_⟩
    · rw [hamp]; simp [x10]
    · rw [hamp]; simp [x01]
    · rw [hamp]; simp [Ne.symm h10_00, Ne.symm h01_00]
    · rw [hamp]; simp [Ne.symm h10_11, Ne.symm h01_11]

/-- Discrepancy witness for the literal first line of Eq. `Eq:MinEncodingProb` (`main.tex:314`):
for `n = 1` and `|b₀|² = 1`, the constant expression `∏_k |b_k|² = 1` disagrees with the true
product probability `productBitProb (fun _ => 1) (fun _ => false) = 0` and sums to `2 ≠ 1` over
`{0, 1}¹`. -/
theorem minEncodingProb_literal_formula_fails :
    let p : Fin 1 → ℝ := fun _ => 1
    let literalP : (Fin 1 → Bool) → ℝ := fun _ => ∏ k : Fin 1, p k
    literalP (fun _ => false) ≠ productBitProb p (fun _ => false) ∧
      (∑ x : Fin 1 → Bool, literalP x) ≠ 1 := by
  dsimp only
  constructor
  · simp [productBitProb]
  · simp

end ProductAndCost

/-! ### Section 6.2: Normalized Cost Function (`Eq:normalizedcf`, `main.tex:428`) -/

/-- Normalized cost function `C_norm = (C - C_min) / (C_max - C_min)`
(Eq. `Eq:normalizedcf`, `main.tex:428`). -/
noncomputable def normalizedCost (C Cmin Cmax : ℝ) : ℝ :=
  (C - Cmin) / (Cmax - Cmin)

theorem normalizedCost_mem_Icc {C Cmin Cmax : ℝ}
    (hlt : Cmin < Cmax) (hlo : Cmin ≤ C) (hhi : C ≤ Cmax) :
    0 ≤ normalizedCost C Cmin Cmax ∧ normalizedCost C Cmin Cmax ≤ 1 := by
  unfold normalizedCost
  have hpos : 0 < Cmax - Cmin := sub_pos.mpr hlt
  exact ⟨div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hpos),
    (div_le_one hpos).mpr (by linarith)⟩

theorem normalizedCost_eq_zero_iff {C Cmin Cmax : ℝ} (hlt : Cmin < Cmax) :
    normalizedCost C Cmin Cmax = 0 ↔ C = Cmin := by
  unfold normalizedCost
  have hne : Cmax - Cmin ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  rw [div_eq_zero_iff]
  simp [hne, sub_eq_zero]

theorem normalizedCost_eq_one_iff {C Cmin Cmax : ℝ} (hlt : Cmin < Cmax) :
    normalizedCost C Cmin Cmax = 1 ↔ C = Cmax := by
  unfold normalizedCost
  have hne : Cmax - Cmin ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  rw [div_eq_one_iff_eq hne]
  constructor <;> intro h <;> linarith

theorem normalizedCost_le_iff {C₁ C₂ Cmin Cmax : ℝ} (hlt : Cmin < Cmax) :
    normalizedCost C₁ Cmin Cmax ≤ normalizedCost C₂ Cmin Cmax ↔ C₁ ≤ C₂ := by
  unfold normalizedCost
  have hpos : 0 < Cmax - Cmin := sub_pos.mpr hlt
  rw [div_le_div_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

/-- Shift invariance of `C_norm`: adding a constant shift `s` (such as `+ ρ N` between
`vrptwPenalizedCost` and `quboCost`) leaves `normalizedCost` unchanged. -/
theorem normalizedCost_shift_invariant (C Cmin Cmax s : ℝ) :
    normalizedCost (C + s) (Cmin + s) (Cmax + s) = normalizedCost C Cmin Cmax := by
  unfold normalizedCost
  ring_nf

/-- Positive scale invariance of `C_norm`. -/
theorem normalizedCost_scale_invariant {C Cmin Cmax lam : ℝ} (hlam : lam ≠ 0) :
    normalizedCost (lam * C) (lam * Cmin) (lam * Cmax) = normalizedCost C Cmin Cmax := by
  unfold normalizedCost
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hlam]

/-- Both full-encoding and minimal-encoding expected costs map into `[0, 1]` under `C_norm`. -/
theorem normalizedCost_encodings_mem_Icc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Cmin Cmax : ℝ} (hlt : Cmin < Cmax)
    (hlo : ∀ x : Fin n → Bool, Cmin ≤ quboCost A x)
    (hhi : ∀ x : Fin n → Bool, quboCost A x ≤ Cmax)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {p : Fin n → ℝ} (hp : ∀ k : Fin n, 0 ≤ p k ∧ p k ≤ 1) :
    (0 ≤ normalizedCost (fullEncodingCost A ψ) Cmin Cmax ∧
      normalizedCost (fullEncodingCost A ψ) Cmin Cmax ≤ 1) ∧
    (0 ≤ normalizedCost (minEncodingCost A p) Cmin Cmax ∧
      normalizedCost (minEncodingCost A p) Cmin Cmax ≤ 1) :=
  ⟨normalizedCost_mem_Icc hlt
      (fullEncodingCost_ge_of_forall_le A ψ hψ Cmin hlo)
      (fullEncodingCost_le_of_forall_ge A ψ hψ Cmax hhi),
    normalizedCost_mem_Icc hlt
      (minEncodingCost_ge_of_forall_le A hp Cmin hlo)
      (minEncodingCost_le_of_forall_ge A hp Cmax hhi)⟩

end Papers.arxiv_2306_08507
