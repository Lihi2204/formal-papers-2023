module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klug, "Quantum Optimization
   Algorithms in Operations Research: Methods, Applications, and Implications",
   arXiv:2312.13636, https://arxiv.org/abs/2312.13636. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gate-Based Optimization and the HHL Linear-Systems Formulation (§2.2)

Formalizes the mathematical formulations in Section 2.2 of Florian Klug,
*"Quantum Optimization Algorithms in Operations Research: Methods, Applications, and
Implications"* (`arXiv:2312.13636`, `paper.md:113-185`):

* **Unitary reversibility and normalization (`paper.md:120`)**: Every unitary quantum gate
  `U ∈ unitaryGroup ι ℂ` satisfies `Uᴴ = U⁻¹`, induces an isometric bijection on quantum states
  uniquely recovering input states from outputs (`unitary_reversible`, `unitaryEquiv_injective`),
  and preserves total measurement probability (`measureProb_unitaryEquiv_univ`,
  `measureProb_unitaryEquiv_univ_of_unit`).
* **Elementary gates & 1-qubit QFT Fourier basis (`paper.md:115, 118, 171`)**: Canonical
  references to the Pauli-X (`Gate.not`), Hadamard (`Gate.hadamard`), CNOT (`Gate.cnot`),
  and phase `R_{π/4}` (`Gate.phaseT`) gates from `CslibFrontier`, together with the explicit
  action of the 1-qubit quantum Fourier transform (`Cslib.Quantum.qft 2`) mapping `{|0⟩, |1⟩}`
  to the orthonormal Fourier basis `{(|0⟩ + |1⟩)/√2, (|0⟩ - |1⟩)/√2}`.
* **Eqs. (7)–(10) — Hermitian spectral decomposition and HHL inversion (`paper.md:126, 155-176`)**:
  Rank-1 outer-product spectral representations `A = ∑ⱼ λⱼ |uⱼ⟩⟨uⱼ|` and
  `A⁻¹ = ∑ⱼ λⱼ⁻¹ |uⱼ⟩⟨uⱼ|`, eigenbasis expansion `|b⟩ = ∑ⱼ βⱼ |uⱼ⟩`, exact HHL solution
  `|x⟩ = A⁻¹|b⟩ = ∑ⱼ (βⱼ/λⱼ) |uⱼ⟩` uniquely solving `A |x⟩ = |b⟩`, local Hamiltonian phase
  evolution `e^(-i A t) |b⟩ = ∑ⱼ βⱼ e^(-i λⱼ t) |uⱼ⟩`, and condition-number norm bounds via
  `κ(A) = |λ_max| / |λ_min| ≥ 1`.
* **Table 1 — Asymptotic runtime scaling comparisons (`paper.md:130-152`)**: Rigorous `=o[atTop]`
  dominance theorems comparing Gaussian elimination `O(N³)`, Conjugate Gradient
  `O(N κ log(1/ε))`, HHL `O(κ² log N / ε)`, Ambainis `O(κ log N / ε³)`, Subaşı–Somma–Orsucci
  `O(κ log N / ε)`, and Childs–Kothari–Somma `O(κ log N (log(1/ε))^c)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_13636

open scoped ComplexOrder ComplexConjugate Matrix InnerProductSpace
open Asymptotics Filter Finset Matrix Cslib.Quantum

section UnitaryAndGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unitary reversibility (`paper.md:120`)**: for any unitary gate `U`, `Uᴴ = U⁻¹` and
applying `Uᴴ` uniquely recovers the input quantum state from the output state. -/
theorem unitary_reversible (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (star U) (unitaryEquiv U ψ) = ψ := by
  rw [← unitaryEquiv_mul]
  have hstar : star U * U = 1 := Subtype.ext (Unitary.coe_star_mul_self U)
  rw [hstar, unitaryEquiv_one]

/-- Unitary operators act injectively on quantum states: outputs uniquely determine inputs
(`paper.md:120`). -/
theorem unitaryEquiv_injective (U : Matrix.unitaryGroup ι ℂ) :
    Function.Injective (unitaryEquiv U) :=
  (unitaryEquiv U).injective

/-- **Unitary normalization preservation (`paper.md:120`)**: unitary evolution preserves the
sum of measurement probabilities across all eigenstates. -/
theorem measureProb_unitaryEquiv_univ (U : Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    measureProb (unitaryEquiv U ψ) Finset.univ = ‖ψ‖ ^ 2 := by
  rw [measureProb_univ, LinearIsometryEquiv.norm_map]

/-- For a normalized state (`‖ψ‖ = 1`), unitary evolution yields a unit-sum probability
distribution (`paper.md:120`). -/
theorem measureProb_unitaryEquiv_univ_of_unit (U : Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    measureProb (unitaryEquiv U ψ) Finset.univ = 1 := by
  rw [measureProb_unitaryEquiv_univ, hψ, one_pow]

/-- Canonical 1-qubit Pauli-X (quantum NOT) gate from `CslibFrontier` (`paper.md:115`). -/
noncomputable abbrev pauliXGate : Gate 1 := Gate.not

/-- Canonical 1-qubit Hadamard gate from `CslibFrontier` (`paper.md:115, 118`). -/
noncomputable abbrev hadamardGate : Gate 1 := Gate.hadamard

/-- Canonical 2-qubit controlled-NOT gate from `CslibFrontier` (`paper.md:115, 118`). -/
noncomputable abbrev cnotGate : Gate 2 := Gate.cnot

/-- Canonical 1-qubit `R_{π/4}` phase (`T`) gate from `CslibFrontier` (`paper.md:118`). -/
noncomputable abbrev phasePiDiv4Gate : Gate 1 := Gate.phaseT

/-- **1-qubit QFT basis change on `|0⟩` (`paper.md:171`)**: the 2-dimensional quantum Fourier
transform `Cslib.Quantum.qft 2` maps `|0⟩` to `(|0⟩ + |1⟩) / √2`. -/
theorem qft_two_ket_zero :
    unitaryEquiv (qft 2) (ket (0 : ZMod 2)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) + ket (1 : ZMod 2)) := by
  ext j
  rw [unitaryEquiv_apply]
  have hmul : ((qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) *ᵥ (ket (0 : ZMod 2)).ofLp) j =
      (qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) j 0 := by
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul, qft_apply_eq_exp]
  fin_cases j
  · change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ZMod 2).val : ℂ) *
        ((0 : ZMod 2).val : ℂ) / (2 : ℕ)) / (Real.sqrt 2 : ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) + ket (1 : ZMod 2))).ofLp 0
    simp [div_eq_inv_mul]
  · change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ZMod 2).val : ℂ) *
        ((0 : ZMod 2).val : ℂ) / (2 : ℕ)) / (Real.sqrt 2 : ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) + ket (1 : ZMod 2))).ofLp 1
    simp [div_eq_inv_mul]

/-- **1-qubit QFT basis change on `|1⟩` (`paper.md:171`)**: the 2-dimensional quantum Fourier
transform `Cslib.Quantum.qft 2` maps `|1⟩` to `(|0⟩ - |1⟩) / √2`. -/
theorem qft_two_ket_one :
    unitaryEquiv (qft 2) (ket (1 : ZMod 2)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) - ket (1 : ZMod 2)) := by
  ext j
  rw [unitaryEquiv_apply]
  have hmul : ((qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) *ᵥ (ket (1 : ZMod 2)).ofLp) j =
      (qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) j 1 := by
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul, qft_apply_eq_exp]
  fin_cases j
  · have hval0 : ((0 : ZMod 2).val : ℂ) = 0 := by simp
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ZMod 2).val : ℂ) *
        ((1 : ZMod 2).val : ℂ) / (2 : ℕ)) / (Real.sqrt 2 : ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) - ket (1 : ZMod 2))).ofLp 0
    rw [hval0]
    simp [div_eq_inv_mul]
  · have hval1 : ((1 : ZMod 2).val : ℂ) = 1 := by
      have h : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      rw [h]
      simp
    have harg : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ZMod 2).val : ℂ) *
        ((1 : ZMod 2).val : ℂ) / (2 : ℕ)) = (Real.pi : ℂ) * Complex.I := by
      rw [hval1]
      push_cast
      ring
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ZMod 2).val : ℂ) *
        ((1 : ZMod 2).val : ℂ) / (2 : ℕ)) / (Real.sqrt 2 : ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : ZMod 2) - ket (1 : ZMod 2))).ofLp 1
    rw [harg, Complex.exp_pi_mul_I]
    simp [div_eq_inv_mul]

/-- The 1-qubit Fourier basis `{QFT₂|0⟩, QFT₂|1⟩}` is orthonormal (`paper.md:171`). -/
theorem orthonormal_qft_two_basis :
    Orthonormal ℂ (fun j : ZMod 2 ↦ unitaryEquiv (qft 2) (ket j)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [(unitaryEquiv (qft 2)).inner_map_map]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, Pi.star_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, eq_comm]

end UnitaryAndGates

section HermitianHHL

variable {n : Type*} [Fintype n]

/-- Rank-1 outer-product operator `|u⟩⟨u|` on `ℂⁿ` (`paper.md:158`). -/
def ketBra (u : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * star (u.ofLp j)

/-- Action of `|u⟩⟨u|` on a vector `v` equals `⟨u | v⟩ • u`. -/
theorem ketBra_mulVec (u v : EuclideanSpace ℂ n) :
    ketBra u *ᵥ v.ofLp = (⟪u, v⟫_ℂ • u).ofLp := by
  ext i
  simp only [ketBra, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable [DecidableEq n]

/-- A Hermitian matrix is invertible (`IsUnit A.det`) if and only if all of its real
eigenvalues are nonzero (`paper.md:129, 158`). -/
theorem isUnit_det_iff_eigenvalues_ne_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsUnit A.det ↔ ∀ j : n, hA.eigenvalues j ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ ↦ Complex.ofReal_ne_zero

/-- **Eq. (8a) (`paper.md:158`)**: spectral outer-product decomposition
`A = ∑ⱼ λⱼ |uⱼ⟩⟨uⱼ|` of any Hermitian matrix `A`. -/
theorem hermitian_spectral_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = ∑ j : n, (hA.eigenvalues j : ℂ) • ketBra (hA.eigenvectorBasis j) := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  ext i k
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Matrix.star_apply, Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Eq. (8b) (`paper.md:158`)**: spectral outer-product decomposition of the inverse
`A⁻¹ = ∑ⱼ λⱼ⁻¹ |uⱼ⟩⟨uⱼ|` for any invertible Hermitian matrix `A`. -/
theorem hermitian_inv_spectral_sum {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) :
    A⁻¹ = ∑ j : n, ((hA.eigenvalues j)⁻¹ : ℂ) • ketBra (hA.eigenvectorBasis j) := by
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have heig : ∀ j : n, hA.eigenvalues j ≠ 0 := (isUnit_det_iff_eigenvalues_ne_zero hA).mp hinv
  let B : Matrix n n ℂ :=
    ∑ j : n, ((hA.eigenvalues j)⁻¹ : ℂ) • ketBra (hA.eigenvectorBasis j)
  have hmul : B * A = 1 := by
    apply Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) |>.injective
    apply ContinuousLinearMap.coe_injective
    apply (hA.eigenvectorBasis).toBasis.ext
    intro j
    apply PiLp.ext
    intro i
    change ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (B * A)) (hA.eigenvectorBasis j)).ofLp i =
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) 1) (hA.eigenvectorBasis j)).ofLp i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec,
      Matrix.one_mulVec, hA.mulVec_eigenvectorBasis j, Matrix.mulVec_smul]
    have hBvec : B *ᵥ (hA.eigenvectorBasis j).ofLp =
        (((hA.eigenvalues j)⁻¹ : ℂ) • hA.eigenvectorBasis j).ofLp := by
      ext r
      simp only [B, Matrix.sum_mulVec, Matrix.smul_mulVec, ketBra_mulVec, horth,
        Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, ite_mul, one_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hBvec]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]
    have hinv_c : (hA.eigenvalues j : ℂ) * ((hA.eigenvalues j)⁻¹ : ℂ) = 1 := by
      norm_cast
      exact mul_inv_cancel₀ (heig j)
    rw [hinv_c, one_mul]
  exact Matrix.inv_eq_left_inv hmul

/-- **Eq. (9) (`paper.md:168`)**: eigenbasis expansion `|b⟩ = ∑ⱼ βⱼ |uⱼ⟩` with
`βⱼ = ⟨uⱼ | b⟩`. -/
theorem eigenbasis_expansion {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℂ n) :
    b = ∑ j : n, ⟪hA.eigenvectorBasis j, b⟫_ℂ • hA.eigenvectorBasis j :=
  (hA.eigenvectorBasis.sum_repr' b).symm

/-- HHL target solution state `|x⟩ = ∑ⱼ (βⱼ / λⱼ) |uⱼ⟩` (Eq. 10, `paper.md:174`). -/
noncomputable def hhlSolution {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  ∑ j : n, (⟪hA.eigenvectorBasis j, b⟫_ℂ / (hA.eigenvalues j : ℂ)) • hA.eigenvectorBasis j

/-- **Eq. (10) (`paper.md:174`)**: `hhlSolution hA b` equals `A⁻¹ |b⟩` for every invertible
Hermitian matrix `A`. -/
theorem hhlSolution_eq_inv_mulVec {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) (b : EuclideanSpace ℂ n) :
    hhlSolution hA b = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹ b := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, hermitian_inv_spectral_sum hA hinv]
  simp only [hhlSolution, Matrix.sum_mulVec, Matrix.smul_mulVec, ketBra_mulVec,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- **Eq. (7) solved by Eq. (10) (`paper.md:126, 174`)**: `|x⟩ = hhlSolution hA b` satisfies
`A |x⟩ = |b⟩`. -/
theorem mulVec_hhlSolution {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) (b : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (hhlSolution hA b) = b := by
  rw [hhlSolution_eq_inv_mulVec hA hinv]
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hinv, Matrix.one_mulVec]

/-- Uniqueness of the HHL linear-system solution: `A |x⟩ = |b⟩` if and only if
`|x⟩ = hhlSolution hA b`. -/
theorem linearSystem_eq_iff_eq_hhlSolution {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) (x b : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x = b ↔ x = hhlSolution hA b := by
  constructor
  · intro hx
    rw [hhlSolution_eq_inv_mulVec hA hinv, ← hx]
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hinv, Matrix.one_mulVec]
  · rintro rfl
    exact mulVec_hhlSolution hA hinv b

/-- **Local Hamiltonian simulation phase evolution in HHL (`paper.md:155`)**:
`exp(-i A t) |b⟩ = ∑ⱼ βⱼ exp(-i λⱼ t) |uⱼ⟩`. -/
theorem hhl_hamiltonian_simulation {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℂ n) (t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) b =
      ∑ j : n,
        (⟪hA.eigenvectorBasis j, b⟫_ℂ * Complex.exp (-Complex.I * (hA.eigenvalues j : ℂ) * t)) •
          hA.eigenvectorBasis j := by
  let c : ℂ := -Complex.I * (t : ℂ)
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse
      (Unitary.coe_star_mul_self hA.eigenvectorUnitary))
  have hU_inv : U⁻¹ = star U :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hspec : A = U * Matrix.diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hexp : NormedSpace.exp (c • A) =
      U * Matrix.diagonal (fun k ↦ Complex.exp (c * (hA.eigenvalues k : ℂ))) * star U := by
    have hcA : c • A = U * Matrix.diagonal (fun k ↦ c * (hA.eigenvalues k : ℂ)) * U⁻¹ := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext a d
      by_cases had : a = d <;> simp [Matrix.diagonal, had]
    rw [hcA, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 2
    ext a d
    by_cases had : a = d
    · subst had
      simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]
    · simp [Matrix.diagonal, had]
  conv_lhs => rw [eigenbasis_expansion hA b]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (c • A))
      (hA.eigenvectorBasis j) =
      Complex.exp (-Complex.I * (hA.eigenvalues j : ℂ) * t) • hA.eigenvectorBasis j := by
    ext i
    have hsingle : Pi.single j (Complex.exp (c * (hA.eigenvalues j : ℂ))) =
        Complex.exp (c * (hA.eigenvalues j : ℂ)) • Pi.single j (1 : ℂ) := by
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [Matrix.ofLp_toEuclideanCLM, hexp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hA.star_eigenvectorUnitary_mulVec j, Matrix.diagonal_mulVec_single, mul_one,
      hsingle, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec j]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    congr 2
    simp only [c]
    ring
  rw [heig, smul_smul]

/-- Largest eigenvalue magnitude `λ_max = maxⱼ |λⱼ|` of a Hermitian matrix (`paper.md:130`). -/
noncomputable def maxAbsEigenvalue [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |hA.eigenvalues j|)

/-- Smallest eigenvalue magnitude `λ_min = minⱼ |λⱼ|` of a Hermitian matrix (`paper.md:130`). -/
noncomputable def minAbsEigenvalue [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |hA.eigenvalues j|)

/-- Spectral condition number `κ(A) = |λ_max| / |λ_min|` of a Hermitian matrix
(`paper.md:130`). -/
noncomputable def conditionNumber [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  maxAbsEigenvalue hA / minAbsEigenvalue hA

/-- For an invertible Hermitian matrix, the smallest eigenvalue magnitude is strictly positive. -/
theorem minAbsEigenvalue_pos [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) : 0 < minAbsEigenvalue hA := by
  have heig := (isUnit_det_iff_eigenvalues_ne_zero hA).mp hinv
  unfold minAbsEigenvalue
  rw [Finset.lt_inf'_iff]
  intro j _
  exact abs_pos.mpr (heig j)

/-- Every invertible Hermitian matrix has condition number `κ(A) ≥ 1` (`paper.md:130`). -/
theorem one_le_conditionNumber [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hinv : IsUnit A.det) : 1 ≤ conditionNumber hA := by
  have hpos : 0 < minAbsEigenvalue hA := minAbsEigenvalue_pos hA hinv
  unfold conditionNumber
  rw [one_le_div hpos]
  obtain ⟨j₀⟩ := ‹Nonempty n›
  exact le_trans (Finset.inf'_le (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ j₀))
    (Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ j₀))

/-- Operator norm upper bound `‖A |x⟩‖ ≤ λ_max ‖|x⟩‖`. -/
theorem norm_mulVec_le_maxAbsEigenvalue [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ≤ maxAbsEigenvalue hA * ‖x‖ := by
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have hmax_nonneg : 0 ≤ maxAbsEigenvalue hA := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ j₀))
  have hsq : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ^ 2 ≤
      (maxAbsEigenvalue hA * ‖x‖) ^ 2 := by
    have hAx : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x =
        ∑ j : n, ((hA.eigenvalues j : ℂ) * ⟪hA.eigenvectorBasis j, x⟫_ℂ) •
          hA.eigenvectorBasis j := by
      conv_lhs => rw [eigenbasis_expansion hA x]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heig : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
          (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
        ext k
        rw [Matrix.ofLp_toEuclideanCLM, hA.mulVec_eigenvectorBasis j]
        simp [Complex.real_smul]
      rw [heig, smul_smul, mul_comm]
    have hparseval_Ax : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ ^ 2 =
        ∑ j : n, |hA.eigenvalues j| ^ 2 * ‖⟪hA.eigenvectorBasis j, x⟫_ℂ‖ ^ 2 := by
      rw [hAx, ← hA.eigenvectorBasis.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_sum, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
    have hparseval_x : ‖x‖ ^ 2 = ∑ j : n, ‖⟪hA.eigenvectorBasis j, x⟫_ℂ‖ ^ 2 :=
      (hA.eigenvectorBasis.sum_sq_norm_inner_right x).symm
    rw [hparseval_Ax, mul_pow, hparseval_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : |hA.eigenvalues j| ≤ maxAbsEigenvalue hA :=
      Finset.le_sup' (fun k ↦ |hA.eigenvalues k|) (Finset.mem_univ j)
    have hsq_le : |hA.eigenvalues j| ^ 2 ≤ maxAbsEigenvalue hA ^ 2 := by
      nlinarith [abs_nonneg (hA.eigenvalues j)]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x),
    mul_nonneg hmax_nonneg (norm_nonneg x)]

/-- Solution norm bound `‖A⁻¹ |b⟩‖ ≤ λ_min⁻¹ ‖|b⟩‖` for the HHL linear-system solution. -/
theorem norm_hhlSolution_le_inv_minAbsEigenvalue [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hinv : IsUnit A.det) (b : EuclideanSpace ℂ n) :
    ‖hhlSolution hA b‖ ≤ (minAbsEigenvalue hA)⁻¹ * ‖b‖ := by
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have hpos : 0 < minAbsEigenvalue hA := minAbsEigenvalue_pos hA hinv
  have hsq : ‖hhlSolution hA b‖ ^ 2 ≤ ((minAbsEigenvalue hA)⁻¹ * ‖b‖) ^ 2 := by
    have hparseval_sol : ‖hhlSolution hA b‖ ^ 2 =
        ∑ j : n, (|hA.eigenvalues j|⁻¹) ^ 2 * ‖⟪hA.eigenvectorBasis j, b⟫_ℂ‖ ^ 2 := by
      rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hhlSolution, inner_sum, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_eq_inv_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hparseval_b : ‖b‖ ^ 2 = ∑ j : n, ‖⟪hA.eigenvectorBasis j, b⟫_ℂ‖ ^ 2 :=
      (hA.eigenvectorBasis.sum_sq_norm_inner_right b).symm
    rw [hparseval_sol, mul_pow, hparseval_b, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : minAbsEigenvalue hA ≤ |hA.eigenvalues j| :=
      Finset.inf'_le (fun k ↦ |hA.eigenvalues k|) (Finset.mem_univ j)
    have hinv_le : |hA.eigenvalues j|⁻¹ ≤ (minAbsEigenvalue hA)⁻¹ :=
      inv_anti₀ hpos hle
    have hsq_le : (|hA.eigenvalues j|⁻¹) ^ 2 ≤ ((minAbsEigenvalue hA)⁻¹) ^ 2 := by
      nlinarith [inv_nonneg.mpr (abs_nonneg (hA.eigenvalues j))]
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  nlinarith [norm_nonneg (hhlSolution hA b), mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg b)]

/-- Relative condition-number sensitivity bound:
`‖A |x⟩‖ * ‖A⁻¹ |b⟩‖ ≤ κ(A) * ‖|x⟩‖ * ‖|b⟩‖` (`paper.md:130`). -/
theorem conditionNumber_mul_norm_bound [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hinv : IsUnit A.det) (x b : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ * ‖hhlSolution hA b‖ ≤
      conditionNumber hA * ‖x‖ * ‖b‖ := by
  have h1 := norm_mulVec_le_maxAbsEigenvalue hA x
  have h2 := norm_hhlSolution_le_inv_minAbsEigenvalue hA hinv b
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hprod := mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ j₀))) (norm_nonneg x))
  calc
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A x‖ * ‖hhlSolution hA b‖
      ≤ (maxAbsEigenvalue hA * ‖x‖) * ((minAbsEigenvalue hA)⁻¹ * ‖b‖) := hprod
    _ = conditionNumber hA * ‖x‖ * ‖b‖ := by
      unfold conditionNumber
      ring

/-- **Formalization Note witness for Eq. (8) index typo (`paper.md:158`)**: holding a fixed
eigenvalue `λᵢ` outside the summation index `j` yields `∑ⱼ λᵢ |uⱼ⟩⟨uⱼ| = λᵢ I`, which differs
from `A` whenever `A` has two distinct eigenvalues. -/
theorem eq8_fixed_eigenvalue_index_ne :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    have hA : A.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal]
    ∀ i : Fin 2, A ≠ ∑ j : Fin 2, (hA.eigenvalues i : ℂ) • ketBra (hA.eigenvectorBasis j) := by
  intro A hA i heq
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal
  have hsum_id : ∑ j : Fin 2, ketBra (hA.eigenvectorBasis j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) |>.injective
    apply ContinuousLinearMap.coe_injective
    apply (hA.eigenvectorBasis).toBasis.ext
    intro k
    apply PiLp.ext
    intro r
    change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (∑ j : Fin 2, ketBra (hA.eigenvectorBasis j))) (hA.eigenvectorBasis k)).ofLp r =
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1) (hA.eigenvectorBasis k)).ofLp r
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.one_mulVec]
    simp only [Matrix.sum_mulVec, ketBra_mulVec, horth, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [← Finset.smul_sum, hsum_id] at heq
  have h00 : A 0 0 = (hA.eigenvalues i : ℂ) := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using congr_fun (congr_fun heq 0) 0
  have h11 : A 1 1 = (hA.eigenvalues i : ℂ) := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using congr_fun (congr_fun heq 1) 1
  have h01 : A 0 0 = A 1 1 := h00.trans h11.symm
  norm_num [A, Matrix.diagonal] at h01

end HermitianHHL

section Table1Asymptotics

/-- Table 1 runtime expression for Gaussian elimination: `N³` (`paper.md:130, 143`). -/
def gaussianEliminationCost (N : ℝ) : ℝ := N ^ 3

/-- Table 1 runtime expression for Conjugate Gradient: `N κ log(1/ε)` (`paper.md:130, 144`). -/
noncomputable def conjugateGradientCost (N κ ε : ℝ) : ℝ := N * κ * Real.log (1 / ε)

/-- Table 1 runtime expression for HHL (2009): `κ² log(N) / ε` (`paper.md:130, 145`). -/
noncomputable def hhlCost (N κ ε : ℝ) : ℝ := κ ^ 2 * Real.log N / ε

/-- Table 1 runtime expression for Ambainis (2012): `κ log(N) / ε³` (`paper.md:136, 146`). -/
noncomputable def ambainisCost (N κ ε : ℝ) : ℝ := κ * Real.log N / ε ^ 3

/-- Table 1 runtime expression for Subaşı–Somma–Orsucci (2019): `κ log(N) / ε`
(`paper.md:148`). -/
noncomputable def ssoCost (N κ ε : ℝ) : ℝ := κ * Real.log N / ε

/-- Table 1 runtime expression for Childs–Kothari–Somma (2017): `κ log(N) (log(1/ε))^c`
(`paper.md:147`). -/
noncomputable def cksCost (N κ ε : ℝ) (c : ℕ) : ℝ :=
  κ * Real.log N * (Real.log (1 / ε)) ^ c

/-- **Table 1 (`paper.md:130, 143-144`)**: for fixed `κ > 0` and `0 < ε < 1`, Conjugate
Gradient `N κ log(1/ε)` is asymptotically strictly faster than Gaussian elimination `N³`
as `N → ∞`. -/
theorem conjugateGradientCost_isLittleO_gaussianElimination {κ ε : ℝ} :
    (fun N : ℝ ↦ conjugateGradientCost N κ ε) =o[atTop] gaussianEliminationCost := by
  have h1 : (fun N : ℝ ↦ N ^ 1) =o[atTop] (fun N : ℝ ↦ N ^ 3) :=
    isLittleO_pow_pow_atTop_of_lt (by norm_num)
  have h2 : (fun N : ℝ ↦ (κ * Real.log (1 / ε)) * N ^ 1) =o[atTop] (fun N : ℝ ↦ N ^ 3) :=
    h1.const_mul_left (κ * Real.log (1 / ε))
  refine h2.congr' (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  unfold conjugateGradientCost
  ring

/-- **Table 1 (`paper.md:130, 144-145`)**: for fixed `κ > 0` and `0 < ε < 1`, HHL
`κ² log(N) / ε` is asymptotically strictly faster than Conjugate Gradient `N κ log(1/ε)`
as `N → ∞` (exponential speedup in dimension `N`). -/
theorem hhlCost_isLittleO_conjugateGradient {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (fun N : ℝ ↦ hhlCost N κ ε) =o[atTop] (fun N : ℝ ↦ conjugateGradientCost N κ ε) := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rwa [one_lt_div hε0])
  have hc_ne : κ * Real.log (1 / ε) ≠ 0 := ne_of_gt (mul_pos hκ hlog_pos)
  have hlog : Real.log =o[atTop] (fun N : ℝ ↦ N ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have hlog' : Real.log =o[atTop] (fun N : ℝ ↦ N) := by
    refine hlog.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N _
    simp
  have hscaled := (hlog'.const_mul_left (κ ^ 2 / ε)).const_mul_right hc_ne
  refine hscaled.congr' (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
  · unfold hhlCost
    ring
  · unfold conjugateGradientCost
    ring

/-- **Table 1 (`paper.md:136, 145-146`)**: Ambainis's algorithm has strictly better scaling
in condition number `κ` than HHL as `κ → ∞` (linear vs. quadratic) for fixed `N > 1`, `ε > 0`. -/
theorem ambainisCost_isLittleO_hhl_in_kappa {N ε : ℝ} (hN : 1 < N) (hε : 0 < ε) :
    (fun κ : ℝ ↦ ambainisCost N κ ε) =o[atTop] (fun κ : ℝ ↦ hhlCost N κ ε) := by
  have hlog_ne : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  have hc_ne : Real.log N / ε ≠ 0 := div_ne_zero hlog_ne (ne_of_gt hε)
  have hpow : (fun κ : ℝ ↦ κ ^ 1) =o[atTop] (fun κ : ℝ ↦ κ ^ 2) :=
    isLittleO_pow_pow_atTop_of_lt (by norm_num)
  have hscaled := (hpow.const_mul_left (Real.log N / ε ^ 3)).const_mul_right hc_ne
  refine hscaled.congr' (Eventually.of_forall fun κ ↦ ?_) (Eventually.of_forall fun κ ↦ ?_)
  · unfold ambainisCost
    ring
  · unfold hhlCost
    ring

/-- **Table 1 (`paper.md:136, 145-146`)**: HHL has strictly better scaling in inverse precision
`M = 1/ε` than Ambainis's algorithm as `M → ∞` (linear vs. cubic) for fixed `N > 1`, `κ > 0`. -/
theorem hhlCost_isLittleO_ambainis_in_inv_eps {N κ : ℝ} (hN : 1 < N) (hκ : 0 < κ) :
    (fun M : ℝ ↦ hhlCost N κ M⁻¹) =o[atTop] (fun M : ℝ ↦ ambainisCost N κ M⁻¹) := by
  have hlog_ne : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  have hc_ne : κ * Real.log N ≠ 0 := mul_ne_zero (ne_of_gt hκ) hlog_ne
  have hpow : (fun M : ℝ ↦ M ^ 1) =o[atTop] (fun M : ℝ ↦ M ^ 3) :=
    isLittleO_pow_pow_atTop_of_lt (by norm_num)
  have hscaled := (hpow.const_mul_left (κ ^ 2 * Real.log N)).const_mul_right hc_ne
  refine hscaled.congr' (Eventually.of_forall fun M ↦ ?_) (Eventually.of_forall fun M ↦ ?_)
  · dsimp only [hhlCost]
    rw [div_inv_eq_mul]
    ring
  · dsimp only [ambainisCost]
    rw [inv_pow, div_inv_eq_mul]

/-- **Table 1 (`paper.md:145, 148`)**: Subaşı–Somma–Orsucci (`κ log(N) / ε`) dominates HHL
(`κ² log(N) / ε`) as `κ → ∞` for fixed `N > 1`, `ε > 0`. -/
theorem ssoCost_isLittleO_hhl_in_kappa {N ε : ℝ} (hN : 1 < N) (hε : 0 < ε) :
    (fun κ : ℝ ↦ ssoCost N κ ε) =o[atTop] (fun κ : ℝ ↦ hhlCost N κ ε) := by
  have hlog_ne : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  have hc_ne : Real.log N / ε ≠ 0 := div_ne_zero hlog_ne (ne_of_gt hε)
  have hpow : (fun κ : ℝ ↦ κ ^ 1) =o[atTop] (fun κ : ℝ ↦ κ ^ 2) :=
    isLittleO_pow_pow_atTop_of_lt (by norm_num)
  have hscaled := (hpow.const_mul_left (Real.log N / ε)).const_mul_right hc_ne
  refine hscaled.congr' (Eventually.of_forall fun κ ↦ ?_) (Eventually.of_forall fun κ ↦ ?_)
  · unfold ssoCost
    ring
  · unfold hhlCost
    ring

/-- **Table 1 (`paper.md:147-148`)**: Childs–Kothari–Somma (`κ log(N) (log(1/ε))^c`) achieves
exponentially better precision scaling than `κ log(N) / ε` as `M = 1/ε → ∞` for any fixed
exponent `c : ℕ`, `N > 1`, `κ > 0`. -/
theorem cksCost_isLittleO_sso_in_inv_eps {N κ : ℝ} (hN : 1 < N) (hκ : 0 < κ) (c : ℕ) :
    (fun M : ℝ ↦ cksCost N κ M⁻¹ c) =o[atTop] (fun M : ℝ ↦ ssoCost N κ M⁻¹) := by
  have hlog_ne : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  have hc_ne : κ * Real.log N ≠ 0 := mul_ne_zero (ne_of_gt hκ) hlog_ne
  have hlogpow : (fun M : ℝ ↦ Real.log M ^ c) =o[atTop] (fun M : ℝ ↦ M) := by
    have h1 : (fun M : ℝ ↦ Real.log M ^ c) =o[atTop] (fun M : ℝ ↦ M ^ (1 : ℝ)) := by
      by_cases hc0 : c = 0
      · subst hc0
        have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun M : ℝ ↦ M ^ (1 : ℝ)) := by
          have h := isLittleO_const_id_atTop (1 : ℝ)
          refine h.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with M _
          simp
        simpa using hconst
      · have hr : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0))
        have hbase : Real.log =o[atTop] (fun M : ℝ ↦ M ^ ((c : ℝ)⁻¹)) :=
          isLittleO_log_rpow_atTop hr
        have hpow := hbase.pow (Nat.pos_of_ne_zero hc0)
        refine hpow.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
        rw [← Real.rpow_natCast (M ^ ((c : ℝ)⁻¹)) c, ← Real.rpow_mul (by linarith),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc0)]
    refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M _
    simp
  have hscaled := (hlogpow.const_mul_left (κ * Real.log N)).const_mul_right hc_ne
  refine hscaled.congr' (Eventually.of_forall fun M ↦ ?_) (Eventually.of_forall fun M ↦ ?_)
  · dsimp only [cksCost]
    simp only [one_div, inv_inv]
  · dsimp only [ssoCost]
    rw [div_inv_eq_mul]

end Table1Asymptotics

end Papers.arxiv_2312_13636
