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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_08507.VRPTW

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ising Hamiltonian Mapping and Quantum Algorithms for QUBO

Formalizes Section 3 (Eqs. (3)–(6), `Eq:QUBO`, `Eq:HIsing`, `Eq:FullEncoding`, `Eq:QUBOprob`)
and Section 4 (Eqs. (7)–(9), `Eq:QAnnealing`, `Eq:QAOA`, `Eq:QAEAnsatz`, `Eq:QAEopt`, and
Fig. 2 `fig:circuitansatz`) of Leonidas, Dukakis, Tan, and Angelakis, *"Qubit efficient quantum
algorithms for the vehicle routing problem on NISQ processors"* (`arXiv:2306.08507`).

## Main definitions

* `Papers.arxiv_2306_08507.sigmaZ`, `sigmaX`: single-qubit Pauli `Z` and `X` operators acting
  on qubit `k` of an `n`-qubit register via `Cslib.Quantum.pauliZPow` / `pauliXPow`.
* `Papers.arxiv_2306_08507.isingHamiltonian`: Ising problem Hamiltonian
  `H_Ising = (1/4) ∑_{k,l} A_{kl} (I - σ_z^(k)) (I - σ_z^(l))` (Eq. (4)).
* `Papers.arxiv_2306_08507.fullEncodingCost`: classical expected QUBO cost
  `∑_x (xᵀ A x) |α_x|²` (Eq. (6)).
* `Papers.arxiv_2306_08507.mixingHamiltonian`, `annealingHamiltonian`: transverse-field mixer
  `H_0 = ∑_i σ_x^(i)` and quantum annealing schedule `H(t) = A(t) H_0 + B(t) H_Ising` (Eq. (7)).
* `Papers.arxiv_2306_08507.qaoaCostUnitary`, `qaoaMixerUnitary`, `qaoaState`: QAOA alternating
  unitary layers `U_H(γ) = exp(-i γ H_Ising)` and `U_X(β) = exp(-i β H_0)` acting on `|+⟩^⊗n`
  (Eq. (8)).
* `Papers.arxiv_2306_08507.ryGate`, `hardwareEfficientCircuit`: hardware-efficient variational
  ansatz consisting of an initial Hadamard layer followed by `L` repetitions of CNOT chains and
  single-qubit `R_y(θ)` rotations (Fig. 2).
* `Papers.arxiv_2306_08507.qaeAnsatz`, `qaeOverlapD`, `qaeOverlapE`: Quantum Assisted
  Eigensolver linear-combination ansatz and overlap matrices (Section 4.3).

## Main results

* `Papers.arxiv_2306_08507.isingHamiltonian_eq_diagonal` and `isingHamiltonian_mulVec_ket`:
  `H_Ising` is diagonal in the computational basis with eigenvalue `xᵀ A x` on `|x⟩`.
* `Papers.arxiv_2306_08507.expect_isingHamiltonian_eq_fullEncodingCost` and
  `expect_isingHamiltonian_eq_measure_sum`: exact equivalence between `⟨ψ| H_Ising |ψ⟩` and the
  expected classical QUBO cost under Born-rule sampling `P(x) = |α_x|²`.
* `Papers.arxiv_2306_08507.isingHamiltonian_ground_state_support` and
  `isingHamiltonian_unique_ground_state`: ground states of `H_Ising` correspond precisely to
  QUBO minimizers (`main.tex:162`).
* `Papers.arxiv_2306_08507.mixingHamiltonian_mulVec_minusState` and
  `expect_mixingHamiltonian_ge_neg`: `|-⟩^⊗n` is the exact ground state of `H_0 = ∑_i σ_x^(i)`
  with minimum energy `-n`.
* `Papers.arxiv_2306_08507.expNegIHermitian_mem_unitaryGroup`, `qaoaCostUnitary_eq_diagonal`,
  `norm_qaoaState`, `norm_hardwareEfficientCircuit_run`: unitarity and norm preservation for QAOA
  and the hardware-efficient variational ansatz.
* `Papers.arxiv_2306_08507.qae_expect_eq`, `qae_norm_sq_eq`, `qae_expect_eq_real_transpose`,
  `qae_transpose_complex_counterexample`: exact sesquilinear QAE energy/normalization identities,
  real-coefficient transpose specialization, and complex-coefficient counterexample to literal
  transpose in Eq. `Eq:QAEopt`.
-/

public section

namespace Papers.arxiv_2306_08507

open Finset Matrix Cslib.BitString Cslib.Quantum

/-! ### Single-Qubit Pauli Operators on `n` Qubits -/

section PauliOps

variable {n : ℕ}

/-- Single-qubit Pauli `Z` operator `σ_z^(k)` acting on qubit `k` of an `n`-qubit register
(`main.tex:158`), implemented via `Cslib.Quantum.pauliZPow`. -/
noncomputable def sigmaZ (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single k true)

/-- Single-qubit Pauli `X` operator `σ_x^(k)` acting on qubit `k` of an `n`-qubit register
(`main.tex:191`), implemented via `Cslib.Quantum.pauliXPow`. -/
def sigmaX (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single k true)

private theorem dotProduct_single_true (k : Fin n) (z : Fin n → Bool) :
    (Pi.single k true : Fin n → Bool) ⬝ᵥ z = z k := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
    cases z k <;> rfl
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem sigmaZ_apply (k : Fin n) (y z : Fin n → Bool) :
    sigmaZ k y z = if y = z then (signVal (z k) : ℂ) else 0 := by
  rw [sigmaZ, pauliZPow_apply, dotProduct_single_true]

theorem sigmaZ_isHermitian (k : Fin n) : (sigmaZ k).IsHermitian :=
  pauliZPow_isHermitian (Pi.single k true)

theorem sigmaZ_mul_self (k : Fin n) : sigmaZ k * sigmaZ k = 1 :=
  pauliZPow_mul_self (Pi.single k true)

theorem sigmaX_apply (k : Fin n) (y z : Fin n → Bool) :
    sigmaX k y z = if z = y + Pi.single k true then 1 else 0 :=
  pauliXPow_apply (Pi.single k true) y z

theorem sigmaX_isHermitian (k : Fin n) : (sigmaX k).IsHermitian :=
  pauliXPow_isHermitian (Pi.single k true)

theorem sigmaX_mul_self (k : Fin n) : sigmaX k * sigmaX k = 1 :=
  pauliXPow_mul_self (Pi.single k true)

theorem commute_sigmaX (k l : Fin n) : Commute (sigmaX k) (sigmaX l) := by
  unfold Commute SemiconjBy sigmaX
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

/-- Projector `(1 - σ_z^(k)) / 2` onto qubit `k` being in state `|1⟩`, which is diagonal with
eigenvalue `bitVal ℂ (x k)`. -/
theorem one_sub_sigmaZ_apply (k : Fin n) (y z : Fin n → Bool) :
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - sigmaZ k) y z =
      if y = z then (2 * bitVal ℝ (z k) : ℂ) else 0 := by
  simp only [Matrix.sub_apply, Matrix.one_apply, sigmaZ_apply]
  split_ifs with h
  · rw [signVal_eq_one_sub_two_mul_bitVal]
    push_cast
    ring
  · simp

end PauliOps

/-! ### Section 3: Ising Hamiltonian Mapping and Full-Encoding Expectation -/

section Ising

variable {n : ℕ}

/-- Ising problem Hamiltonian `H_Ising = (1/4) ∑_{k,l} A_{kl} (I - σ_z^(k)) (I - σ_z^(l))`
associated with a QUBO matrix `A` (Eq. (4), `main.tex:158`). -/
noncomputable def isingHamiltonian (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 4 : ℂ) • ∑ k : Fin n, ∑ l : Fin n,
    (A k l : ℂ) • ((1 - sigmaZ k) * (1 - sigmaZ l))

/-- Classical expected QUBO cost `∑_x (xᵀ A x) |ψ_x|²` under the computational-basis Born
probabilities of a full-encoding quantum state `ψ` (Eq. (6), `main.tex:176-179`). -/
noncomputable def fullEncodingCost (A : Matrix (Fin n) (Fin n) ℝ) (ψ : Qubits n) : ℝ :=
  ∑ x : Fin n → Bool, quboCost A x * ‖ψ.ofLp x‖ ^ 2

/-- `H_Ising` is diagonal in the computational basis with diagonal entries `xᵀ A x`
(`main.tex:158-162`). -/
theorem isingHamiltonian_eq_diagonal (A : Matrix (Fin n) (Fin n) ℝ) :
    isingHamiltonian A = Matrix.diagonal (fun x : Fin n → Bool => (quboCost A x : ℂ)) := by
  ext y z
  simp only [isingHamiltonian, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  have hprod : ∀ k l : Fin n,
      ((1 - sigmaZ k) * (1 - sigmaZ l)) y z =
        if y = z then (4 * (bitVal ℝ (z k) * bitVal ℝ (z l)) : ℂ) else 0 := by
    intro k l
    rw [Matrix.mul_apply,
      Finset.sum_eq_single y
        (fun w _ hw => by
          simp only [one_sub_sigmaZ_apply, hw.symm, ↓reduceIte, zero_mul])
        (by simp)]
    simp only [one_sub_sigmaZ_apply, ↓reduceIte]
    split_ifs with h
    · subst h
      ring
    · simp
  simp_rw [hprod]
  split_ifs with h
  · subst h
    rw [quboCost_eq_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp

/-- `H_Ising` is Hermitian for every real matrix `A`. -/
theorem isingHamiltonian_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) :
    (isingHamiltonian A).IsHermitian := by
  rw [isingHamiltonian_eq_diagonal]
  ext y z
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Every computational basis state `|x⟩` is an eigenstate of `H_Ising` with eigenvalue `xᵀ A x`
(`main.tex:162`). -/
theorem isingHamiltonian_mulVec_ket (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    isingHamiltonian A *ᵥ (ket x).ofLp = (quboCost A x : ℂ) • (ket x).ofLp := by
  rw [isingHamiltonian_eq_diagonal]
  funext y
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Exact expectation identity (Eqs. (5)–(6), `main.tex:169-179`): the quantum energy expectation
`⟨ψ| H_Ising |ψ⟩` equals the classical expected QUBO cost `∑_x (xᵀ A x) |ψ_x|²`. -/
theorem expect_isingHamiltonian_eq_fullEncodingCost (A : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Qubits n) :
    inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (isingHamiltonian A) ψ) =
      (fullEncodingCost A ψ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    isingHamiltonian_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, fullEncodingCost]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnorm : ψ.ofLp x * star (ψ.ofLp x) = ((‖ψ.ofLp x‖ : ℂ) ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc
    (quboCost A x : ℂ) * ψ.ofLp x * star (ψ.ofLp x)
        = (quboCost A x : ℂ) * (ψ.ofLp x * star (ψ.ofLp x)) := by ring
    _ = (quboCost A x : ℂ) * ((‖ψ.ofLp x‖ : ℂ) ^ 2) := by rw [hnorm]

/-- For a normalized full-encoding state `ψ`, the real energy expectation equals the expected QUBO
cost under the Born measurement PMF `Cslib.Quantum.measure ψ hψ` (Eq. (6), `main.tex:176-179`). -/
theorem expect_isingHamiltonian_eq_measure_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (isingHamiltonian A) ψ)).re =
      ∑ x : Fin n → Bool, quboCost A x * (Cslib.Quantum.measure ψ hψ x).toReal := by
  rw [expect_isingHamiltonian_eq_fullEncodingCost, Complex.ofReal_re, fullEncodingCost]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Variational lower bound: any normalized state `ψ` has Ising energy at least any lower bound
`m` on classical QUBO costs. -/
theorem fullEncodingCost_ge_of_forall_le (A : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (m : ℝ) (hm : ∀ x : Fin n → Bool, m ≤ quboCost A x) :
    m ≤ fullEncodingCost A ψ := by
  have hsum_prob : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    have := measureProb_univ ψ
    rw [hψ, one_pow] at this
    simpa [measureProb] using this
  calc
    m = m * 1 := (mul_one m).symm
    _ = m * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by rw [hsum_prob]
    _ = ∑ x : Fin n → Bool, m * ‖ψ.ofLp x‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ x : Fin n → Bool, quboCost A x * ‖ψ.ofLp x‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x) (sq_nonneg _)

/-- Variational upper bound: any normalized state `ψ` has Ising energy at most any upper bound
`M` on classical QUBO costs. -/
theorem fullEncodingCost_le_of_forall_ge (A : Matrix (Fin n) (Fin n) ℝ)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (M : ℝ) (hM : ∀ x : Fin n → Bool, quboCost A x ≤ M) :
    fullEncodingCost A ψ ≤ M := by
  have hsum_prob : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    have := measureProb_univ ψ
    rw [hψ, one_pow] at this
    simpa [measureProb] using this
  calc
    ∑ x : Fin n → Bool, quboCost A x * ‖ψ.ofLp x‖ ^ 2
        ≤ ∑ x : Fin n → Bool, M * ‖ψ.ofLp x‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)
    _ = M * ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M * 1 := by rw [hsum_prob]
    _ = M := mul_one M

/-- Measuring a computational basis state `|x⟩` gives exact energy `xᵀ A x`
(`main.tex:162, 355`). -/
theorem fullEncodingCost_ket (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    fullEncodingCost A (ket x) = quboCost A x := by
  unfold fullEncodingCost
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hy
    simp [ket_apply, hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Ground-state support theorem (`main.tex:162`): if a normalized state `ψ` achieves the minimum
QUBO energy `quboCost A x*`, then every basis state `x` in the support of `ψ` (`ψ_x ≠ 0`) is a
QUBO minimizer. -/
theorem isingHamiltonian_ground_state_support (A : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → Bool} (hmin : IsQUBOMinimizer A xStar)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (hground : fullEncodingCost A ψ = quboCost A xStar)
    {x : Fin n → Bool} (hx : ψ.ofLp x ≠ 0) :
    IsQUBOMinimizer A x := by
  have hsum_prob : ∑ y : Fin n → Bool, ‖ψ.ofLp y‖ ^ 2 = 1 := by
    have := measureProb_univ ψ
    rw [hψ, one_pow] at this
    simpa [measureProb] using this
  have hdiff_zero :
      ∑ y : Fin n → Bool, (quboCost A y - quboCost A xStar) * ‖ψ.ofLp y‖ ^ 2 = 0 := by
    have hexpand :
        ∑ y : Fin n → Bool, (quboCost A y - quboCost A xStar) * ‖ψ.ofLp y‖ ^ 2 =
          fullEncodingCost A ψ - quboCost A xStar * ∑ y : Fin n → Bool, ‖ψ.ofLp y‖ ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, fullEncodingCost]
    rw [hexpand, hsum_prob, mul_one, hground, sub_self]
  have hterm_nonneg : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
      0 ≤ (quboCost A y - quboCost A xStar) * ‖ψ.ofLp y‖ ^ 2 := fun y _ =>
    mul_nonneg (sub_nonneg.mpr (hmin.le y)) (sq_nonneg _)
  have hx_zero : (quboCost A x - quboCost A xStar) * ‖ψ.ofLp x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero x (Finset.mem_univ x)
  have hpos : 0 < ‖ψ.ofLp x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hcost_eq : quboCost A x = quboCost A xStar := by
    rcases mul_eq_zero.mp hx_zero with h1 | h2
    · linarith
    · linarith
  rw [isQUBOMinimizer_iff]
  intro y
  rw [hcost_eq]
  exact hmin.le y

/-- Unique-ground-state theorem (`main.tex:162`): if `x*` is the unique minimizer of the QUBO
`xᵀ A x`, then any normalized ground state `ψ` of `H_Ising` puts probability `1` on `|x*⟩` and
amplitude `0` on every `x ≠ x*`. -/
theorem isingHamiltonian_unique_ground_state (A : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → Bool} (hmin : IsQUBOMinimizer A xStar)
    (huniq : ∀ x : Fin n → Bool, IsQUBOMinimizer A x → x = xStar)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (hground : fullEncodingCost A ψ = quboCost A xStar) :
    ‖ψ.ofLp xStar‖ ^ 2 = 1 ∧ ∀ x : Fin n → Bool, x ≠ xStar → ψ.ofLp x = 0 := by
  have hzero : ∀ x : Fin n → Bool, x ≠ xStar → ψ.ofLp x = 0 := by
    intro x hne
    by_contra hx
    exact hne (huniq x (isingHamiltonian_ground_state_support A hmin hψ hground hx))
  refine ⟨?_, hzero⟩
  have hsum_prob : ∑ y : Fin n → Bool, ‖ψ.ofLp y‖ ^ 2 = 1 := by
    have := measureProb_univ ψ
    rw [hψ, one_pow] at this
    simpa [measureProb] using this
  rw [Finset.sum_eq_single xStar (fun y _ hy => by simp [hzero y hy]) (by simp)] at hsum_prob
  exact hsum_prob

/-- Unitary evolution `|ψ_c(θ)⟩ = U_c(θ) |ψ_0⟩` preserves unit normalization and has Ising energy
equal to its classical Born-rule expected QUBO cost (Eqs. (5)–(6), `main.tex:169-179`). -/
theorem fullEncoding_unitary_expect (A : Matrix (Fin n) (Fin n) ℝ)
    (U : unitaryGroup (Fin n → Bool) ℂ) {ψ₀ : Qubits n} (hψ₀ : ‖ψ₀‖ = 1) :
    ‖unitaryEquiv U ψ₀‖ = 1 ∧
      (inner ℂ (unitaryEquiv U ψ₀)
          (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (isingHamiltonian A)
            (unitaryEquiv U ψ₀))).re =
        fullEncodingCost A (unitaryEquiv U ψ₀) := by
  refine ⟨by rw [(unitaryEquiv U).norm_map, hψ₀], ?_⟩
  rw [expect_isingHamiltonian_eq_fullEncodingCost, Complex.ofReal_re]

end Ising

/-! ### Section 4.1 & 4.2: Quantum Annealing, QAOA, and Hardware-Efficient Ansatz -/

section AnnealingAndQAOA

variable {n : ℕ}

/-- Transverse-field initial Hamiltonian `H_0 = ∑_{i=1}^n σ_x^(i)` (`main.tex:191`). -/
def mixingHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ k : Fin n, sigmaX k

/-- Time-dependent quantum annealing Hamiltonian `H(t) = A(t) H_0 + B(t) H_Ising`
(Eq. (7), `main.tex:194`). -/
noncomputable def annealingHamiltonian (A : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (a : ℂ) • mixingHamiltonian n + (b : ℂ) • isingHamiltonian A

theorem mixingHamiltonian_isHermitian (n : ℕ) : (mixingHamiltonian n).IsHermitian := by
  unfold mixingHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => (sigmaX_isHermitian k).eq

theorem annealingHamiltonian_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    (annealingHamiltonian A a b).IsHermitian := by
  unfold annealingHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    (mixingHamiltonian_isHermitian n).eq, (isingHamiltonian_isHermitian A).eq]

/-- Annealing schedule start condition: `A(0) = 1, B(0) = 0` yields `H(0) = H_0`
(`main.tex:197`). -/
theorem annealingHamiltonian_start (A : Matrix (Fin n) (Fin n) ℝ) :
    annealingHamiltonian A 1 0 = mixingHamiltonian n := by
  simp [annealingHamiltonian]

/-- Annealing schedule end condition: `A(t_e) = 0, B(t_e) = 1` yields `H(t_e) = H_Ising`
(`main.tex:197`). -/
theorem annealingHamiltonian_end (A : Matrix (Fin n) (Fin n) ℝ) :
    annealingHamiltonian A 0 1 = isingHamiltonian A := by
  simp [annealingHamiltonian]

/-- Uniform superposition state `|+⟩^⊗n = 2^{-n/2} ∑_x |x⟩` (`main.tex:213-216`). -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool => (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))

/-- Alternating-sign state `|-⟩^⊗n = 2^{-n/2} ∑_x (-1)^{|x|} |x⟩`, the ground state of
`H_0 = ∑_i σ_x^(i)`. -/
noncomputable def minusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun x : Fin n → Bool =>
    ((signVal (∑ k : Fin n, x k) * (Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ))

theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hpos
  nlinarith [norm_nonneg (plusState n)]

theorem norm_minusState (n : ℕ) : ‖minusState n‖ = 1 := by
  have hsq : ‖minusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(minusState n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun x => by
      simp only [minusState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      have hs : signVal (∑ k : Fin n, x k) ^ 2 = 1 := by
        rw [sq, signVal_mul_self]
      rw [hs, one_mul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hpos
  nlinarith [norm_nonneg (minusState n)]

private theorem sum_add_single_true (x : Fin n → Bool) (k : Fin n) :
    (∑ j : Fin n, (x + (Pi.single k true : Fin n → Bool)) j) = !(∑ j : Fin n, x j) := by
  have hsplit : ∑ j : Fin n, (x + (Pi.single k true : Fin n → Bool)) j =
      (∑ j : Fin n, x j) + ∑ j : Fin n, (Pi.single k true : Fin n → Bool) j := by
    rw [← Finset.sum_add_distrib]
    rfl
  have hsingle : ∑ j : Fin n, (Pi.single k true : Fin n → Bool) j = true := by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same]
  rw [hsplit, hsingle]
  cases ∑ j : Fin n, x j <;> rfl

/-- `|+⟩^⊗n` is an eigenstate of `H_0 = ∑_i σ_x^(i)` with eigenvalue `+n`. -/
theorem mixingHamiltonian_mulVec_plusState (n : ℕ) :
    mixingHamiltonian n *ᵥ (plusState n).ofLp = (n : ℂ) • (plusState n).ofLp := by
  funext y
  rw [mixingHamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ k : Fin n,
      (sigmaX k *ᵥ (plusState n).ofLp) y = (plusState n).ofLp y := fun k => by
    simp only [Matrix.mulVec, dotProduct, sigmaX_apply]
    rw [Finset.sum_eq_single (y + Pi.single k true)]
    · simp [plusState]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- `|-⟩^⊗n` is an eigenstate of `H_0 = ∑_i σ_x^(i)` with eigenvalue `-n`. -/
theorem mixingHamiltonian_mulVec_minusState (n : ℕ) :
    mixingHamiltonian n *ᵥ (minusState n).ofLp = (-(n : ℂ)) • (minusState n).ofLp := by
  funext y
  rw [mixingHamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ k : Fin n,
      (sigmaX k *ᵥ (minusState n).ofLp) y = -(minusState n).ofLp y := fun k => by
    simp only [Matrix.mulVec, dotProduct, sigmaX_apply]
    rw [Finset.sum_eq_single (y + Pi.single k true)]
    · simp only [↓reduceIte, one_mul, minusState]
      rw [sum_add_single_true, signVal_not]
      push_cast
      ring
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Ground-energy bound for `H_0 = ∑_i σ_x^(i)`: every normalized state `ψ` has energy
`⟨ψ| H_0 |ψ⟩ ≥ -n`, attained by `|-⟩^⊗n`. -/
theorem expect_mixingHamiltonian_ge_neg (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    -(n : ℝ) ≤ (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
      (mixingHamiltonian n) ψ)).re := by
  have hsingle : ∀ k : Fin n,
      (-1 : ℝ) ≤ (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (sigmaX k) ψ)).re := by
    intro k
    have hnorm_sx : ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ‖ = 1 := by
      have hu : sigmaX k ∈ unitaryGroup (Fin n → Bool) ℂ := pauliXPow_mem_unitaryGroup _
      have hmap : ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ‖ = ‖ψ‖ :=
        (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (sigmaX k)).mp hu ψ
      rw [hmap, hψ]
    have hcs := @norm_inner_le_norm ℂ _ _ _ _ ψ
      (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ)
    rw [hψ, hnorm_sx, mul_one] at hcs
    have hre : -(‖inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ)‖) ≤
        (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ)).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
    linarith
  have hsum :
      inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixingHamiltonian n) ψ) =
        ∑ k : Fin n, inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ) := by
    unfold mixingHamiltonian
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
  rw [hsum, Complex.re_sum]
  calc
    -(n : ℝ) = ∑ _k : Fin n, (-1 : ℝ) := by simp
    _ ≤ ∑ k : Fin n, (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (sigmaX k) ψ)).re :=
      Finset.sum_le_sum fun k _ => hsingle k

/-- The matrix exponential `exp(-i t H)` of any real multiple of a Hermitian matrix `H` is
unitary (`main.tex:213`). -/
theorem expNegIHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  have hconj : ((-Complex.I * (t : ℂ)) • H)ᴴ = -((-Complex.I * (t : ℂ)) • H) := by
    rw [Matrix.conjTranspose_smul, hH.eq, star_mul, Complex.star_def, Complex.conj_ofReal,
      map_neg, Complex.conj_I, neg_neg, ← neg_smul]
    congr 1
    ring
  have hmul :
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • H)) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = 1 := by
    have hcomm : Commute (-((-Complex.I * (t : ℂ)) • H)) ((-Complex.I * (t : ℂ)) • H) :=
      (Commute.refl ((-Complex.I * (t : ℂ)) • H)).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hconj, hmul]

/-- QAOA problem-Hamiltonian unitary `U_H(γ) = exp(-i γ H_Ising)` (`main.tex:213`). -/
noncomputable def qaoaCostUnitary (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨NormedSpace.exp ((-Complex.I * (γ : ℂ)) • isingHamiltonian A),
    expNegIHermitian_mem_unitaryGroup (isingHamiltonian_isHermitian A) γ⟩

/-- Explicit diagonal form of `U_H(γ) = diag(exp(-i γ xᵀ A x))`. -/
theorem qaoaCostUnitary_eq_diagonal (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    (qaoaCostUnitary A γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Matrix.diagonal (fun x : Fin n → Bool => Complex.exp (-Complex.I * γ * quboCost A x)) := by
  change NormedSpace.exp ((-Complex.I * (γ : ℂ)) • isingHamiltonian A) = _
  rw [isingHamiltonian_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  rw [Pi.exp_def]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]

/-- QAOA mixer unitary `U_X(β) = exp(-i β ∑_j σ_x^(j))` (`main.tex:213`). -/
noncomputable def qaoaMixerUnitary (n : ℕ) (β : ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian n),
    expNegIHermitian_mem_unitaryGroup (mixingHamiltonian_isHermitian n) β⟩

/-- Depth-`P` QAOA variational state `|ψ(γ, β)⟩ = ∏_{p=1}^P U_X(β_p) U_H(γ_p) |+⟩^⊗n`
(Eq. (8), `main.tex:216`). -/
noncomputable def qaoaState (A : Matrix (Fin n) (Fin n) ℝ) {P : ℕ}
    (γ β : Fin P → ℝ) : Qubits n :=
  (List.finRange P).foldl
    (fun ψ p => unitaryEquiv (qaoaMixerUnitary n (β p)) (unitaryEquiv (qaoaCostUnitary A (γ p)) ψ))
    (plusState n)

/-- Every QAOA state `|ψ(γ, β)⟩` is normalized (`‖|ψ(γ, β)⟩‖ = 1`; Eq. (8), `main.tex:216`). -/
theorem norm_qaoaState (A : Matrix (Fin n) (Fin n) ℝ) {P : ℕ} (γ β : Fin P → ℝ) :
    ‖qaoaState A γ β‖ = 1 := by
  unfold qaoaState
  have hfold : ∀ (l : List (Fin P)) (ψ : Qubits n),
      ‖l.foldl (fun φ p => unitaryEquiv (qaoaMixerUnitary n (β p))
        (unitaryEquiv (qaoaCostUnitary A (γ p)) φ)) ψ‖ = ‖ψ‖ := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons p rest ih =>
      intro ψ
      simp only [List.foldl_cons]
      rw [ih, (unitaryEquiv _).norm_map, (unitaryEquiv _).norm_map]
  rw [hfold, norm_plusState]

/-! ### Fig. 2: Hardware-Efficient Variational Circuit Ansatz -/

/-- Single-qubit `Y`-rotation matrix `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(Fig. 2, `main.tex:205`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x =>
    match y 0, x 0 with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => (-Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

theorem ryMatrix_mem_unitaryGroup (θ : ℝ) :
    ryMatrix θ ∈ unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ => false, fun _ => true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; funext i; fin_cases i; exact hf
    · right; funext i; fin_cases i; exact hf
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0
    cases this
  rw [huniv, Finset.sum_pair hne]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hyx_iff : y = x ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  cases hy : y 0 <;> cases hx : x 0
  · have hEq : y = x := hyx_iff.mpr (by rw [hy, hx])
    simp only [hEq, ↓reduceIte, ryMatrix, hx, Complex.star_def, Complex.conj_ofReal]
    linear_combination hcs
  · have hNe : y ≠ x := fun h => by have := hyx_iff.mp h; rw [hy, hx] at this; cases this
    simp only [hNe, ↓reduceIte, ryMatrix, hy, hx, Complex.star_def, Complex.conj_ofReal]
    ring
  · have hNe : y ≠ x := fun h => by have := hyx_iff.mp h; rw [hy, hx] at this; cases this
    simp only [hNe, ↓reduceIte, ryMatrix, hy, hx, Complex.star_def, map_neg, Complex.conj_ofReal]
    ring
  · have hEq : y = x := hyx_iff.mpr (by rw [hy, hx])
    simp only [hEq, ↓reduceIte, ryMatrix, hx, Complex.star_def, map_neg, Complex.conj_ofReal]
    linear_combination hcs

/-- Single-qubit `Y`-rotation quantum gate `R_y(θ) : Cslib.Quantum.Gate 1` (Fig. 2). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, ryMatrix_mem_unitaryGroup θ⟩

/-- Initial Hadamard layer applying `H` to every qubit `i : Fin n` (Fig. 2, `main.tex:205`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map fun i =>
    PlacedGate.mk 1 Gate.hadamard ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Nearest-neighbor entangling CNOT chain `(i, i + 1)` across `n` qubits (Fig. 2). -/
noncomputable def cnotChainLayer (n : ℕ) : Circuit n :=
  (List.finRange (n - 1)).map fun i =>
    PlacedGate.mk 2 Gate.cnot
      ⟨fun j => if j.val = 0 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · have hv := congrArg Fin.val hab
          simp only [↓reduceIte, one_ne_zero] at hv
          omega
        · have hv := congrArg Fin.val hab
          simp only [↓reduceIte, one_ne_zero] at hv
          omega
        · rfl⟩

/-- Single-qubit `R_y(θ_i)` rotation layer across `n` qubits (Fig. 2, `main.tex:205`). -/
noncomputable def ryLayer (n : ℕ) (θ : Fin n → ℝ) : Circuit n :=
  (List.finRange n).map fun i =>
    PlacedGate.mk 1 (ryGate (θ i)) ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Full hardware-efficient variational ansatz circuit (Fig. 2, `main.tex:205`): an initial layer
of Hadamard gates followed by `L` repetitions of CNOT chains and `R_y(θ_{l,i})` rotations. -/
noncomputable def hardwareEfficientCircuit (n L : ℕ) (θ : Fin L → Fin n → ℝ) : Circuit n :=
  hadamardLayer n ++
    ((List.finRange L).flatMap fun l => cnotChainLayer n ++ ryLayer n (θ l))

/-- Running the hardware-efficient ansatz from `|0⟩^⊗n` produces a normalized quantum state
(Fig. 2, `main.tex:205`). -/
theorem norm_hardwareEfficientCircuit_run (n L : ℕ) (θ : Fin L → Fin n → ℝ) :
    ‖(hardwareEfficientCircuit n L θ).run (fun _ => false)‖ = 1 :=
  Circuit.norm_run (hardwareEfficientCircuit n L θ) (fun _ => false)

end AnnealingAndQAOA

/-! ### Section 4.3: Quantum Assisted Hybrid Algorithms (QAE) -/

section QAE

variable {ι : Type*} [Fintype ι] {m l : ℕ}

/-- Linear-combination ansatz `|ψ(α)⟩ = ∑_{j=1}^m α_j |φ_j⟩` (Eq. (9), `main.tex:269`). -/
def qaeAnsatz (φ : Fin m → EuclideanSpace ℂ ι) (α : Fin m → ℂ) : EuclideanSpace ℂ ι :=
  ∑ j : Fin m, α j • φ j

/-- State overlap (Gram) matrix `E_{jk} = ⟨φ_j | φ_k⟩` (`main.tex:274`). -/
noncomputable def qaeOverlapE (φ : Fin m → EuclideanSpace ℂ ι) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => inner ℂ (φ j) (φ k)

/-- Hamiltonian overlap matrix `D_{jk} = ∑_{i=1}^l β_i ⟨φ_j | U_i | φ_k⟩` for
`H = ∑_{i=1}^l β_i U_i` (`main.tex:274`). -/
noncomputable def qaeOverlapD [DecidableEq ι] (β : Fin l → ℂ) (U : Fin l → Matrix ι ι ℂ)
    (φ : Fin m → EuclideanSpace ℂ ι) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => ∑ i : Fin l, β i * inner ℂ (φ j) (toEuclideanCLM (n := ι) (𝕜 := ℂ) (U i) (φ k))

theorem qaeOverlapE_isHermitian (φ : Fin m → EuclideanSpace ℂ ι) :
    (qaeOverlapE φ).IsHermitian := by
  ext j k
  simp [qaeOverlapE, inner_conj_symm]

theorem qaeOverlapD_isHermitian [DecidableEq ι] (β : Fin l → ℂ) (U : Fin l → Matrix ι ι ℂ)
    (φ : Fin m → EuclideanSpace ℂ ι)
    (hH : (∑ i : Fin l, β i • U i).IsHermitian) :
    (qaeOverlapD β U φ).IsHermitian := by
  have hentry : ∀ j k : Fin m,
      qaeOverlapD β U φ j k =
        inner ℂ (φ j) (toEuclideanCLM (n := ι) (𝕜 := ℂ) (∑ i : Fin l, β i • U i) (φ k)) := by
    intro j k
    simp only [qaeOverlapD, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, inner_sum, inner_smul_right]
  ext j k
  rw [Matrix.conjTranspose_apply, hentry k j, hentry j k]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, star_sum, star_mul',
    star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hHerm : star ((∑ i : Fin l, β i • U i) b a) = (∑ i : Fin l, β i • U i) a b := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq a) b
  rw [hHerm]
  ring

/-- Exact squared-norm identity for the QAE ansatz: `‖|ψ(α)⟩‖² = α† E α` (`main.tex:274-282`). -/
theorem qae_norm_sq_eq (φ : Fin m → EuclideanSpace ℂ ι) (α : Fin m → ℂ) :
    ((‖qaeAnsatz φ α‖ ^ 2 : ℝ) : ℂ) = dotProduct (star α) (qaeOverlapE φ *ᵥ α) := by
  have hinner : ((‖qaeAnsatz φ α‖ ^ 2 : ℝ) : ℂ) = inner ℂ (qaeAnsatz φ α) (qaeAnsatz φ α) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow ‖qaeAnsatz φ α‖ 2
  rw [hinner, qaeAnsatz, sum_inner]
  simp only [dotProduct, Matrix.mulVec, qaeOverlapE, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.star_def]
  ring

/-- Exact energy expectation identity for the QAE ansatz:
`⟨ψ(α)| (∑_i β_i U_i) |ψ(α)⟩ = α† D α` (`main.tex:274-282`). -/
theorem qae_expect_eq [DecidableEq ι] (β : Fin l → ℂ) (U : Fin l → Matrix ι ι ℂ)
    (φ : Fin m → EuclideanSpace ℂ ι) (α : Fin m → ℂ) :
    inner ℂ (qaeAnsatz φ α)
        (toEuclideanCLM (n := ι) (𝕜 := ℂ) (∑ i : Fin l, β i • U i) (qaeAnsatz φ α)) =
      dotProduct (star α) (qaeOverlapD β U φ *ᵥ α) := by
  rw [qaeAnsatz, sum_inner]
  simp only [dotProduct, Matrix.mulVec, qaeOverlapD, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    inner_sum, inner_smul_right, Finset.mul_sum, Finset.sum_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Real-coefficient specialization matching the paper's literal transpose form `αᵀ E α` and
`αᵀ D α` (`main.tex:280-281`) when `α ∈ ℝ^m`. -/
theorem qae_real_transpose [DecidableEq ι] (β : Fin l → ℂ) (U : Fin l → Matrix ι ι ℂ)
    (φ : Fin m → EuclideanSpace ℂ ι) (α : Fin m → ℝ) :
    let αC : Fin m → ℂ := fun j => (α j : ℂ)
    ((‖qaeAnsatz φ αC‖ ^ 2 : ℝ) : ℂ) = dotProduct αC (qaeOverlapE φ *ᵥ αC) ∧
      inner ℂ (qaeAnsatz φ αC)
          (toEuclideanCLM (n := ι) (𝕜 := ℂ) (∑ i : Fin l, β i • U i) (qaeAnsatz φ αC)) =
        dotProduct αC (qaeOverlapD β U φ *ᵥ αC) := by
  intro αC
  have hstar : star αC = αC := funext fun j => Complex.conj_ofReal (α j)
  exact ⟨by rw [qae_norm_sq_eq, hstar], by rw [qae_expect_eq, hstar]⟩

/-- Counterexample showing that for complex coefficients `α ∈ ℂ^m` (`main.tex:273`), the literal
unconjugated transpose `αᵀ E α` in `main.tex:281` does not equal `‖|ψ(α)⟩‖²`: for `m = 1`,
`|φ₀⟩ = |0⟩`, and `α = (i)`, we have `‖|ψ(α)⟩‖² = α† E α = 1` whereas `αᵀ E α = -1 ≠ 1`. -/
theorem qae_transpose_complex_counterexample :
    let φ : Fin 1 → EuclideanSpace ℂ Bool := fun _ => ket false
    let α : Fin 1 → ℂ := fun _ => Complex.I
    ((‖qaeAnsatz φ α‖ ^ 2 : ℝ) : ℂ) = 1 ∧
      dotProduct (star α) (qaeOverlapE φ *ᵥ α) = 1 ∧
      dotProduct α (qaeOverlapE φ *ᵥ α) = -1 := by
  dsimp only
  have hE : qaeOverlapE (fun _ : Fin 1 => (ket false : EuclideanSpace ℂ Bool)) 0 0 = 1 := by
    simp [qaeOverlapE, inner_self_eq_norm_sq_to_K, norm_ket]
  have hnorm : ((‖qaeAnsatz (fun _ : Fin 1 => (ket false : EuclideanSpace ℂ Bool))
      (fun _ => Complex.I)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [qae_norm_sq_eq]
    simp [dotProduct, Matrix.mulVec, hE, Complex.I_mul_I]
  refine ⟨hnorm, ?_, ?_⟩
  · simp [dotProduct, Matrix.mulVec, hE, Complex.I_mul_I]
  · simp [dotProduct, Matrix.mulVec, hE, Complex.I_mul_I]

end QAE

end Papers.arxiv_2306_08507
