module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Physics Claire Kluber, "Trotterization in
   Quantum Theory", arXiv:2310.13296 (v1), https://arxiv.org/abs/2310.13296. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Introductory Quantum-Mechanical Examples and Commuting Exponentials

Formalizes the finite-dimensional diagonal Hamiltonian evolution and the commuting vs.
noncommuting operator exponential results of Section 1 (`main.tex:82-166`, Equations `(1)–(10)`).

## Main declarations

* `Papers.«arxiv-2310.13296».diagHamiltonian`: finite-dimensional diagonal Hamiltonian matrix
  $\hat{H} = \mathrm{diag}(E_1, \dots, E_n)$ (Eq. `(4)`).
* `Papers.«arxiv-2310.13296».diagHamiltonian_mulVec_single`: standard basis eigenstate equation
  $\hat{H}\lvert\psi_i\rangle = E_i\lvert\psi_i\rangle$ (Eqs. `(1)`, `(5)`).
* `Papers.«arxiv-2310.13296».exp_diagHamiltonian`: closed-form diagonal unitary propagator
  $U(t) = e^{-i\hat{H}t/\hbar} = \mathrm{diag}(e^{-iE_j t/\hbar})$ (Eq. `(7)`).
* `Papers.«arxiv-2310.13296».exp_diagHamiltonian_mem_unitaryGroup`: $U(t)$ is unitary.
* `Papers.«arxiv-2310.13296».diagHamiltonian_timeEvolution`: time-dependent state expansion
  $\lvert\Psi(t)\rangle = \sum_j c_j e^{-iE_j t/\hbar}\lvert\psi_j\rangle$ (Eq. `(8)`).
* `Papers.«arxiv-2310.13296».commute_add_pow_div_factorial`: binomial expansion step for
  commuting bounded operators (`main.tex:152-157`).
* `Papers.«arxiv-2310.13296».exp_add_of_commute_apply`: exponential splitting
  $e^{S+T}\xi = e^S e^T \xi$ for commuting bounded operators (Eq. `(10)`).
* `Papers.«arxiv-2310.13296».exists_noncommuting_hermitian_matrices`: explicit $2 \times 2$
  Hermitian counterexample illustrating $STS \neq S^2 T$ and $e^{S+T} \neq e^S e^T$
  (`main.tex:165`).
-/

public section

namespace Papers.arxiv_2310_13296

open Matrix
open scoped Matrix ComplexOrder

noncomputable section

section DiagonalHamiltonian

private theorem exp_pi_apply {n : Type*} (v : n → ℂ) (j : n) :
    NormedSpace.exp v j = Complex.exp (v j) := by
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun k : ℕ => (k.factorial : ℚ)⁻¹ • v ^ k) := by
    rw [Pi.summable]
    intro i
    have h := (NormedSpace.expSeries_div_hasSum_exp (v i)).summable
    refine h.congr fun k => ?_
    simp [Rat.smul_def, div_eq_inv_mul]
  exact (Pi.hasSum.mp hsum.hasSum j).tsum_eq.symm

/-- Finite-dimensional diagonal Hamiltonian $\hat{H} = \mathrm{diag}(E_1, \dots, E_n)$ with real
energy eigenvalues `E : n → ℝ` (Equation `(4)`, `main.tex:94-101`). -/
def diagHamiltonian {n : Type*} [DecidableEq n] (E : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (E i : ℂ))

/-- Equation `(4)` unfolding lemma for `diagHamiltonian`. -/
theorem diagHamiltonian_def {n : Type*} [DecidableEq n] (E : n → ℝ) :
    diagHamiltonian E = Matrix.diagonal (fun i => (E i : ℂ)) := by
  rw [diagHamiltonian]

/-- A real diagonal Hamiltonian is Hermitian. -/
theorem diagHamiltonian_isHermitian {n : Type*} [DecidableEq n] (E : n → ℝ) :
    (diagHamiltonian E).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [diagHamiltonian]
  · simp [diagHamiltonian, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- Equations `(1)` and `(5)` (`main.tex:83, 102-107`): the `i`-th standard basis vector
`Pi.single i 1` is an eigenvector of `diagHamiltonian E` with eigenvalue `E i`. -/
theorem diagHamiltonian_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (i : n) :
    diagHamiltonian E *ᵥ Pi.single i (1 : ℂ) = (E i : ℂ) • Pi.single i (1 : ℂ) := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp [diagHamiltonian, Matrix.mulVec_diagonal]
  · simp [diagHamiltonian, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hij]

/-- Equation `(7)` (`main.tex:113-126`): the time-evolution operator
$U(t) = \exp(-i \hat{H} t / \hbar)$ of a diagonal Hamiltonian is the diagonal matrix of phases
$\mathrm{diag}(e^{-i E_j t / \hbar})$. -/
theorem exp_diagHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (t ℏ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • diagHamiltonian E) =
      Matrix.diagonal (fun j => Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ))) := by
  have hsmul : (-Complex.I * ((t / ℏ : ℝ) : ℂ)) • diagHamiltonian E =
      Matrix.diagonal (fun j => -Complex.I * ((E j * t / ℏ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [diagHamiltonian]
      ring
    · simp [diagHamiltonian, Matrix.diagonal_apply_ne _ hij]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext j
  exact exp_pi_apply (fun k => -Complex.I * ((E k * t / ℏ : ℝ) : ℂ)) j

/-- The diagonal propagator $U(t) = \exp(-i\hat{H}t/\hbar)$ is unitary (`Matrix.unitaryGroup`). -/
theorem exp_diagHamiltonian_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (t ℏ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • diagHamiltonian E) ∈
      Matrix.unitaryGroup n ℂ := by
  rw [exp_diagHamiltonian, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hone : (fun i : n =>
      star (fun j => Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ))) i *
        Complex.exp (-Complex.I * ((E i * t / ℏ : ℝ) : ℂ))) = fun _ => (1 : ℂ) := by
    ext j
    rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : (starRingEnd ℂ) (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ)) +
        -Complex.I * ((E j * t / ℏ : ℝ) : ℂ) = 0 := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [harg, Complex.exp_zero]
  rw [hone, Matrix.diagonal_one]

/-- Equation `(8)` (`main.tex:128-137`): applying $U(t) = \exp(-i\hat{H}t/\hbar)$ to a stationary
state $\lvert\Psi\rangle = \sum_j c_j \lvert\psi_j\rangle$ yields
$\lvert\Psi(t)\rangle = \sum_j c_j e^{-i E_j t / \hbar} \lvert\psi_j\rangle$. -/
theorem diagHamiltonian_timeEvolution {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (c : n → ℂ) (t ℏ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • diagHamiltonian E) *ᵥ
        (∑ j : n, c j • Pi.single j (1 : ℂ)) =
      ∑ j : n, (c j * Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ))) •
        Pi.single j (1 : ℂ) := by
  rw [exp_diagHamiltonian]
  ext i
  have hsum : ∀ (f : n → ℂ), (∑ j : n, f j • Pi.single j (1 : ℂ)) i = f i := by
    intro f
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Matrix.mulVec_diagonal, hsum, hsum]
  ring

/-- Normalization preservation (Equation `(6)`, `main.tex:110`): unitary time evolution preserves
the squared modulus sum $\sum_j \lvert c_j \rvert^2$. -/
theorem diagHamiltonian_timeEvolution_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (E : n → ℝ) (c : n → ℂ) (t ℏ : ℝ) :
    ∑ j : n, ‖(NormedSpace.exp ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • diagHamiltonian E) *ᵥ
        (∑ k : n, c k • Pi.single k (1 : ℂ))) j‖ ^ 2 =
      ∑ j : n, ‖c j‖ ^ 2 := by
  rw [diagHamiltonian_timeEvolution]
  apply Finset.sum_congr rfl
  intro j _
  have hval : (∑ k : n, (c k * Complex.exp (-Complex.I * ((E k * t / ℏ : ℝ) : ℂ))) •
      Pi.single k (1 : ℂ)) j = c j * Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ)) := by
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hval, norm_mul]
  have hphase : ‖Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ))‖ ^ 2 = 1 := by
    have hconj : (starRingEnd ℂ) (Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have harg : (starRingEnd ℂ) (-Complex.I * ((E j * t / ℏ : ℝ) : ℂ)) +
          -Complex.I * ((E j * t / ℏ : ℝ) : ℂ) = 0 := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [harg, Complex.exp_zero]
    rw [← Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hconj
    rw [mul_comm, Complex.mul_conj] at hre
    simpa using hre
  rw [mul_pow, hphase, mul_one]

end DiagonalHamiltonian

section CommutingBoundedOperators

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Binomial-expansion step (`main.tex:152-157`): when bounded operators `S` and `T` commute,
`(n!)⁻¹ • (S + T)^n = ∑_{k=0}^n ((n-k)! k!)⁻¹ • (S^{n-k} T^k)`. -/
theorem commute_add_pow_div_factorial {S T : H →L[ℂ] H} (hST : Commute S T) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) • (S + T) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (((n - k).factorial : ℂ)⁻¹ * ((k.factorial : ℂ)⁻¹)) • (S ^ (n - k) * T ^ k) := by
  rw [add_comm S T, hST.symm.add_pow, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ((n.choose k : ℕ) : ℂ) * ((n - k).factorial : ℂ) * (k.factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial hkn
      linarith : n.choose k * (n - k).factorial * k.factorial = n.factorial)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hcoeff : ((n.factorial : ℂ)⁻¹) * (n.choose k : ℂ) =
      ((n - k).factorial : ℂ)⁻¹ * ((k.factorial : ℂ)⁻¹) := by
    field_simp [hnf, hkf, hnkf]
    exact hchoose
  have hmul : T ^ k * S ^ (n - k) * (n.choose k : H →L[ℂ] H) =
      (n.choose k : ℂ) • (S ^ (n - k) * T ^ k) := by
    rw [(hST.pow_pow (n - k) k).symm, (Nat.commute_cast (S ^ (n - k) * T ^ k) (n.choose k)).eq,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hmul, smul_smul, hcoeff]

/-- Equation `(10)` (`main.tex:149, 160-163`): if bounded operators `S, T : H →L[ℂ] H` commute
(`S * T = T * S`), then `e^{S + T} ξ = e^S (e^T ξ)` for every `ξ ∈ H`. -/
theorem exp_add_of_commute_apply {S T : H →L[ℂ] H} (hST : Commute S T) (ξ : H) :
    NormedSpace.exp (S + T) ξ = NormedSpace.exp S (NormedSpace.exp T ξ) := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_add_of_commute hST]
  rfl

end CommutingBoundedOperators

section NoncommutingCounterexample

/-- Pauli-$X$ matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli-$Z$ matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

private theorem exp_pauliZ :
    NormedSpace.exp pauliZ = Matrix.diagonal ![Complex.exp 1, Complex.exp (-1)] := by
  have hZ : pauliZ = Matrix.diagonal ![(1 : ℂ), -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [hZ, Matrix.exp_diagonal]
  congr 1
  ext k
  fin_cases k
  · exact exp_pi_apply ![(1 : ℂ), -1] 0
  · exact exp_pi_apply ![(1 : ℂ), -1] 1

private theorem exp_pauliX_entries :
    NormedSpace.exp pauliX =
      (2 : ℂ)⁻¹ • !![Complex.exp 1 + Complex.exp (-1), Complex.exp 1 - Complex.exp (-1);
                     Complex.exp 1 - Complex.exp (-1), Complex.exp 1 + Complex.exp (-1)] := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • P
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hPunit : IsUnit P := isUnit_iff_exists.mpr ⟨Q, hPQ, hQP⟩
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hconj : P * pauliZ * P⁻¹ = pauliX := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← hconj, Matrix.exp_conj P pauliZ hPunit, hPinv, exp_pauliZ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> ring

/-- Noncommutativity remark (`main.tex:165`): there exist finite-dimensional $2 \times 2$
Hermitian matrices $S, T$ such that $ST \neq TS$, $STS \neq S^2 T$, and
$e^{S + T} \neq e^S e^T$. -/
theorem exists_noncommuting_hermitian_matrices :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ,
      S.IsHermitian ∧ T.IsHermitian ∧
      S * T ≠ T * S ∧
      S * T * S ≠ S ^ 2 * T ∧
      NormedSpace.exp (S + T) ≠ NormedSpace.exp S * NormedSpace.exp T := by
  refine ⟨pauliX, pauliZ, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [pauliX, pauliZ, sq, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  · intro h
    have hH : (pauliX + pauliZ).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]
    have hexpH : (NormedSpace.exp (pauliX + pauliZ)).IsHermitian := hH.exp
    rw [h] at hexpH
    have h01 := congrFun (congrFun hexpH 0) 1
    rw [exp_pauliX_entries, exp_pauliZ] at h01
    have hstar_e1 : (starRingEnd ℂ) (Complex.exp (1 : ℂ)) = Complex.exp (1 : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.conj_ofReal]
    have hstar_em1 : (starRingEnd ℂ) (Complex.exp (-1 : ℂ)) = Complex.exp (-1 : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.conj_ofReal]
    have h01' : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) ∨
        Complex.exp (1 : ℂ) - Complex.exp (-1 : ℂ) = 0 := by
      simpa [Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.vecMul_diagonal,
        RCLike.star_def, hstar_e1, hstar_em1] using h01
    have hdiff_ne : Complex.exp (1 : ℂ) - Complex.exp (-1 : ℂ) ≠ 0 := by
      intro h0
      have heq : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) := sub_eq_zero.mp h0
      have hre := congrArg Complex.re heq
      simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.ofReal_re] at hre
      have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    rcases h01' with h1 | h1
    · exact hdiff_ne (sub_eq_zero.mpr h1)
    · exact hdiff_ne h1

end NoncommutingCounterexample

end

end Papers.arxiv_2310_13296
