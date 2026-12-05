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
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Annealing Formulations from arXiv:2312.13636 (§2.1)

Formalizes the mathematical formulations in Section 2.1 of Florian Klug,
*"Quantum Optimization Algorithms in Operations Research: Methods, Applications, and
Implications"* (`arXiv:2312.13636`, `paper.md:46-112`):

* **Eqs. (1)–(3)**: Time-dependent Schrödinger evolution under a Hermitian Hamiltonian `H`,
  exact unitary propagation `U(t) = exp((-i t / ħ) H)`, energy-eigenbasis superposition
  expansion, norm and measurement-probability conservation, ground-state energy `E₀`,
  spectral gap `ΔE`, and the variational ground-state lower bound.
* **Eq. (4)**: Adiabatic linear interpolation `H(t) = (1 - t/T) H₀ + (t/T) H_T` with boundary
  identities, preservation of Hermiticity, operator derivative formula, and convex combination
  of energy expectations.
* **Eq. (5)**: Uniform `n`-qubit superposition `|e₀⟩ = 2^(-n/2) ∑_x |x⟩`, unit normalization,
  uniform computational-basis measurement probabilities `2^(-n)`, and exact ground-state
  property for both the rank-1 projector Hamiltonian `I - |e₀⟩⟨e₀|` and the transverse-field
  Hamiltonian `-∑_i X_i` (ground energy `-n`).
* **Eq. (6) and QUBO–Ising equivalence**: QUBO schedule objective `H(k)` and exact affine
  equivalence between the QUBO objective and the Ising spin Hamiltonian under `sᵢ = 2 qᵢ - 1`,
  preserving global minimizers bijectively.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_13636

open scoped ComplexOrder ComplexConjugate Matrix InnerProductSpace
open Finset Matrix Cslib.Quantum

section SchrodingerAndSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Time-evolution propagator `U(t) = exp((-i t / ħ) H)` for a time-independent Hamiltonian
`H` and reduced Planck constant `ħ` (Eq. 1, `paper.md:51`). -/
noncomputable def schrodingerPropagator (H : Matrix n n ℂ) (ħ t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (((-Complex.I * ((t / ħ : ℝ) : ℂ)) : ℂ) • H)

/-- Time-evolved quantum state `|Ψ(t)⟩ = U(t)|Ψ₀⟩` solving Eq. (1) (`paper.md:51`). -/
noncomputable def schrodingerState (H : Matrix n n ℂ) (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n)
    (t : ℝ) : EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (schrodingerPropagator H ħ t) ψ₀

/-- At `t = 0`, the Schrödinger propagator is the identity operator. -/
theorem schrodingerPropagator_zero (H : Matrix n n ℂ) (ħ : ℝ) :
    schrodingerPropagator H ħ 0 = 1 := by
  simp [schrodingerPropagator]

/-- At `t = 0`, the time-evolved state equals the initial state `ψ₀`. -/
theorem schrodingerState_zero (H : Matrix n n ℂ) (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) :
    schrodingerState H ħ ψ₀ 0 = ψ₀ := by
  simp [schrodingerState, schrodingerPropagator_zero]

/-- For a Hermitian Hamiltonian `H`, the Schrödinger propagator `U(t)` is unitary for every
real time `t` (`U(t)ᴴ * U(t) = 1`, `paper.md:120`). -/
theorem schrodingerPropagator_mem_unitaryGroup {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ħ t : ℝ) : schrodingerPropagator H ħ t ∈ Matrix.unitaryGroup n ℂ := by
  let A : Matrix n n ℂ := ((-Complex.I * ((t / ħ : ℝ) : ℂ)) : ℂ) • H
  have hA : Aᴴ = -A := by
    ext i j
    have hij : star (H j i) = H i j := congr_fun (congr_fun hH.eq i) j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, star_mul', star_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, hij]
    ring
  rw [Matrix.mem_unitaryGroup_iff']
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left (Commute.refl A)),
    neg_add_cancel, NormedSpace.exp_zero]

/-- Unitary Schrödinger evolution preserves state norms `‖Ψ(t)‖ = ‖Ψ₀‖`. -/
theorem norm_schrodingerState {H : Matrix n n ℂ} (hH : H.IsHermitian) (ħ : ℝ)
    (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    ‖schrodingerState H ħ ψ₀ t‖ = ‖ψ₀‖ := by
  have hU := schrodingerPropagator_mem_unitaryGroup hH ħ t
  exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU ψ₀

/-- Unitary Schrödinger evolution preserves the total measurement probability `∑_x |Ψ_x(t)|²`
(`paper.md:120`). -/
theorem measureProb_schrodingerState_univ {H : Matrix n n ℂ} (hH : H.IsHermitian) (ħ : ℝ)
    (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    measureProb (schrodingerState H ħ ψ₀ t) Finset.univ = ‖ψ₀‖ ^ 2 := by
  rw [measureProb_univ, norm_schrodingerState hH]

/-- Propagator group law `U(t₁ + t₂) = U(t₁) * U(t₂)`. -/
theorem schrodingerPropagator_add (H : Matrix n n ℂ) (ħ t₁ t₂ : ℝ) :
    schrodingerPropagator H ħ (t₁ + t₂) =
      schrodingerPropagator H ħ t₁ * schrodingerPropagator H ħ t₂ := by
  simp only [schrodingerPropagator]
  let A₁ : Matrix n n ℂ := ((-Complex.I * ((t₁ / ħ : ℝ) : ℂ)) : ℂ) • H
  let A₂ : Matrix n n ℂ := ((-Complex.I * ((t₂ / ħ : ℝ) : ℂ)) : ℂ) • H
  have hcomm : Commute A₁ A₂ := ((Commute.refl H).smul_left _).smul_right _
  change NormedSpace.exp (((-Complex.I * (((t₁ + t₂) / ħ : ℝ) : ℂ)) : ℂ) • H) =
    NormedSpace.exp A₁ * NormedSpace.exp A₂
  rw [← Matrix.exp_add_of_commute A₁ A₂ hcomm]
  simp only [A₁, A₂, ← add_smul]
  congr 2
  push_cast
  ring

/-- Action of `schrodingerPropagator H ħ t` on an energy eigenstate `|eⱼ⟩` of `H`
(connecting Eqs. 1 and 3, `paper.md:51,63`): `U(t) |eⱼ⟩ = exp(-i Eⱼ t / ħ) |eⱼ⟩`. -/
theorem schrodingerPropagator_eigenvector {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ħ t : ℝ) (j : n) :
    schrodingerState H ħ (hH.eigenvectorBasis j) t =
      Complex.exp (-Complex.I * (hH.eigenvalues j : ℂ) * ((t / ħ : ℝ) : ℂ)) •
        hH.eigenvectorBasis j := by
  let c : ℂ := -Complex.I * ((t / ħ : ℝ) : ℂ)
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary))
  have hU_inv : U⁻¹ = star U :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hspec : H = U * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  have hexp : schrodingerPropagator H ħ t =
      U * Matrix.diagonal (fun k ↦ Complex.exp (c * (hH.eigenvalues k : ℂ))) * U⁻¹ := by
    change NormedSpace.exp (c • H) = _
    have hcH : c • H = U * Matrix.diagonal (fun k ↦ c * (hH.eigenvalues k : ℂ)) * U⁻¹ := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext a b
      by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
    rw [hcH, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]
    · simp [Matrix.diagonal, hab]
  ext i
  rw [schrodingerState, Matrix.ofLp_toEuclideanCLM, hexp, hU_inv]
  have hmul : (U * Matrix.diagonal (fun k ↦ Complex.exp (c * (hH.eigenvalues k : ℂ))) * star U) *ᵥ
      (hH.eigenvectorBasis j).ofLp =
      Complex.exp (c * (hH.eigenvalues j : ℂ)) • (hH.eigenvectorBasis j).ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (star U) *ᵥ (hH.eigenvectorBasis j).ofLp = Pi.single j 1 :=
      hH.star_eigenvectorUnitary_mulVec j
    have hsingle : Pi.single j (Complex.exp (c * (hH.eigenvalues j : ℂ))) =
        Complex.exp (c * (hH.eigenvalues j : ℂ)) • Pi.single j (1 : ℂ) := by
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [h1, Matrix.diagonal_mulVec_single, mul_one, hsingle, Matrix.mulVec_smul,
      hH.eigenvectorUnitary_mulVec j]
  have hi := congr_fun hmul i
  simp only [Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul] at hi ⊢
  rw [hi]
  congr 2
  simp only [c]
  ring

/-- **Time-dependent Schrödinger equation (Eq. 1, `paper.md:51`)**: the time derivative of
`|Ψ(t)⟩ = U(t)|Ψ₀⟩` satisfies `HasDerivAt` with derivative `(-i / ħ) H |Ψ(t)⟩`. -/
theorem hasDerivAt_schrodingerState (H : Matrix n n ℂ) (ħ : ℝ)
    (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerState H ħ ψ₀ s)
      (((-Complex.I / (ħ : ℂ)) : ℂ) •
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (schrodingerState H ħ ψ₀ t)) t := by
  let A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    ((-Complex.I / (ħ : ℂ)) : ℂ) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
  have hfun : (fun s : ℝ ↦ schrodingerState H ħ ψ₀ s) =
      fun s : ℝ ↦ (NormedSpace.exp (s • A)) ψ₀ := by
    funext s
    simp only [schrodingerState, schrodingerPropagator, Matrix.toEuclideanCLM_exp]
    congr 2
    rw [map_smul]
    ext v i
    have hc : (-Complex.I * ((s / ħ : ℝ) : ℂ)) = (s : ℂ) * (-Complex.I / (ħ : ℂ)) := by
      push_cast
      ring
    simp only [A, smul_apply, Pi.smul_apply, WithLp.ofLp_smul, Complex.real_smul,
      smul_eq_mul, hc]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  let ev : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] EuclideanSpace ℂ n :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) ψ₀).restrictScalars ℝ
  have heval : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) ψ₀)
      ((A * NormedSpace.exp (t • A)) ψ₀) t :=
    ev.hasFDerivAt.comp_hasDerivAt t h1
  have htarget : (A * NormedSpace.exp (t • A)) ψ₀ =
      ((-Complex.I / (ħ : ℂ)) : ℂ) •
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (schrodingerState H ħ ψ₀ t) := by
    have hst : schrodingerState H ħ ψ₀ t = (NormedSpace.exp (t • A)) ψ₀ :=
      congr_fun hfun t
    rw [hst]
    simp [A]
  simpa [htarget] using heval

/-- **Eq. (1) in operator form (`paper.md:51`)**: `H |Ψ(t)⟩ = i ħ ∂ₜ |Ψ(t)⟩`. -/
theorem schrodinger_eq (H : Matrix n n ℂ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (schrodingerState H ħ ψ₀ t) =
      (Complex.I * (ħ : ℂ)) • deriv (fun s : ℝ ↦ schrodingerState H ħ ψ₀ s) t := by
  rw [(hasDerivAt_schrodingerState H ħ ψ₀ t).deriv, smul_smul]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hscalar : Complex.I * (ħ : ℂ) * (-Complex.I / (ħ : ℂ)) = 1 := by
    field_simp [hħc]
    simp
  rw [hscalar, one_smul]

/-- **Eigenstate superposition expansion (Eq. 2 corrected, `paper.md:57`)**: any time-evolved
state expands in the energy eigenbasis of `H` with phase-evolved amplitudes
`cⱼ(t) = ⟨eⱼ | Ψ₀⟩ exp(-i Eⱼ t / ħ)`. -/
theorem schrodingerState_eigenbasis_expansion {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ħ : ℝ) (ψ₀ : EuclideanSpace ℂ n) (t : ℝ) :
    schrodingerState H ħ ψ₀ t =
      ∑ j : n,
        (⟪hH.eigenvectorBasis j, ψ₀⟫_ℂ *
          Complex.exp (-Complex.I * (hH.eigenvalues j : ℂ) * ((t / ħ : ℝ) : ℂ))) •
          hH.eigenvectorBasis j := by
  have hdecomp : ψ₀ = ∑ j : n, ⟪hH.eigenvectorBasis j, ψ₀⟫_ℂ • hH.eigenvectorBasis j :=
    (hH.eigenvectorBasis.sum_repr' ψ₀).symm
  conv_lhs => rw [hdecomp]
  simp only [schrodingerState, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig := schrodingerPropagator_eigenvector hH ħ t j
  simp only [schrodingerState] at heig
  rw [heig, smul_smul]

/-- **Eq. (3) (`paper.md:63`)**: each basis state `|eᵢ⟩` satisfies `H |eᵢ⟩ = Eᵢ |eᵢ⟩`. -/
theorem hamiltonian_eigenvalue_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  ext k
  rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis i]
  simp [Complex.real_smul]

/-- Energy expectation value `Re ⟨ψ | H | ψ⟩` of a Hermitian Hamiltonian `H` in state `ψ`. -/
noncomputable def energyExpectation (H : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : ℝ :=
  RCLike.re ⟪ψ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H ψ⟫_ℂ

/-- Spectral formula for the energy expectation value:
`⟨ψ | H | ψ⟩ = ∑ⱼ Eⱼ |⟨eⱼ | ψ⟩|²`. -/
theorem energyExpectation_eq_sum {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ n) :
    energyExpectation H ψ =
      ∑ j : n, hH.eigenvalues j * ‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 := by
  have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
  have hdecomp : ψ = ∑ j : n, ⟪hH.eigenvectorBasis j, ψ⟫_ℂ • hH.eigenvectorBasis j :=
    (hH.eigenvectorBasis.sum_repr' ψ).symm
  have hHψ : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H ψ =
      ∑ j : n, ((hH.eigenvalues j : ℂ) * ⟪hH.eigenvectorBasis j, ψ⟫_ℂ) •
        hH.eigenvectorBasis j := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, hamiltonian_eigenvalue_eq hH, smul_smul, mul_comm]
  have hinner : ⟪ψ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H ψ⟫_ℂ =
      ∑ j : n, (hH.eigenvalues j : ℂ) * (‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 : ℝ) := by
    rw [hHψ]
    conv_lhs => rw [hdecomp]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, horth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : starRingEnd ℂ ⟪hH.eigenvectorBasis j, ψ⟫_ℂ * ⟪hH.eigenvectorBasis j, ψ⟫_ℂ =
        ((‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.conj_mul]
      norm_cast
    calc
      (hH.eigenvalues j : ℂ) * ⟪hH.eigenvectorBasis j, ψ⟫_ℂ *
          starRingEnd ℂ ⟪hH.eigenvectorBasis j, ψ⟫_ℂ
        = (hH.eigenvalues j : ℂ) *
            (starRingEnd ℂ ⟪hH.eigenvectorBasis j, ψ⟫_ℂ * ⟪hH.eigenvectorBasis j, ψ⟫_ℂ) := by
          ring
      _ = (hH.eigenvalues j : ℂ) * ((‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm]
  simp only [energyExpectation, hinner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((hH.eigenvalues j : ℂ) * ((‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re) = _
  norm_cast

/-- Ground-state energy `E₀ = minᵢ Eᵢ` of a Hermitian Hamiltonian on a nonempty state space
(`paper.md:66`). -/
noncomputable def groundEnergy [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- **Variational principle (ground-state lower bound, `paper.md:66`)**: for every quantum
state `ψ`, `E₀ ‖ψ‖² ≤ ⟨ψ | H | ψ⟩`. -/
theorem groundEnergy_mul_norm_sq_le_energyExpectation [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ n) :
    groundEnergy hH * ‖ψ‖ ^ 2 ≤ energyExpectation H ψ := by
  rw [energyExpectation_eq_sum hH]
  have hparseval : ∑ j : n, ‖⟪hH.eigenvectorBasis j, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 :=
    hH.eigenvectorBasis.sum_sq_norm_inner_right ψ
  rw [← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmin : groundEnergy hH ≤ hH.eigenvalues j :=
    Finset.inf'_le hH.eigenvalues (Finset.mem_univ j)
  exact mul_le_mul_of_nonneg_right hmin (sq_nonneg _)

/-- The ground-state energy is attained by some normalized eigenstate `|e₀⟩` of `H`. -/
theorem exists_groundState [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ j₀ : n,
      ‖hH.eigenvectorBasis j₀‖ = 1 ∧
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H (hH.eigenvectorBasis j₀) =
        (groundEnergy hH : ℂ) • hH.eigenvectorBasis j₀ ∧
      energyExpectation H (hH.eigenvectorBasis j₀) = groundEnergy hH := by
  have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  refine ⟨j₀, hH.eigenvectorBasis.orthonormal.1 j₀, ?_, ?_⟩
  · rw [hamiltonian_eigenvalue_eq hH j₀, hj₀.symm]
    rfl
  · rw [energyExpectation_eq_sum hH]
    have hsingle : ∀ j : n,
        hH.eigenvalues j * ‖⟪hH.eigenvectorBasis j, hH.eigenvectorBasis j₀⟫_ℂ‖ ^ 2 =
          if j = j₀ then hH.eigenvalues j₀ else 0 := fun j ↦ by
      rw [horth j j₀]
      split_ifs with h
      · subst h; simp
      · simp
    simp [hsingle, hj₀, groundEnergy]

/-- Spectral gap `E₁ - E₀` between the second-lowest and lowest eigenvalues of `H` when
`2 ≤ Fintype.card n` (`paper.md:85`). -/
noncomputable def spectralGap {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hn : 2 ≤ Fintype.card n) : ℝ :=
  hH.eigenvalues₀ ⟨Fintype.card n - 2, by omega⟩ -
    hH.eigenvalues₀ ⟨Fintype.card n - 1, by omega⟩

/-- The spectral gap `E₁ - E₀` is always nonnegative. -/
theorem spectralGap_nonneg {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hn : 2 ≤ Fintype.card n) : 0 ≤ spectralGap hH hn := by
  unfold spectralGap
  have hle : (⟨Fintype.card n - 2, by omega⟩ : Fin (Fintype.card n)) ≤
      ⟨Fintype.card n - 1, by omega⟩ := by
    simp only [Fin.mk_le_mk]
    omega
  linarith [hH.eigenvalues₀_antitone hle]

/-- **Formalization Note witness for Eq. (2) (`paper.md:57`)**: literally using the eigenvalues
`Eᵢ` themselves as expansion coefficients fails to represent arbitrary normalized eigenstates
(for `H = diag(0, 1)`, the zero-energy eigenstate `|e₀⟩` cannot equal `∑ᵢ Eᵢ |eᵢ⟩`). -/
theorem eq2_literal_eigenvalue_coeffs_ne :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    have hH : H.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.diagonal]
    ∃ j₀ : Fin 2, hH.eigenvectorBasis j₀ ≠
      ∑ i : Fin 2, (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  intro H hH
  have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
  have h0 : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
    rw [← hH.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff, map_zero, zero_sub,
      IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det]
    intro hu
    have hzero : H.det = 0 := by simp [H, Matrix.det_diagonal]
    exact hu.ne_zero hzero
  obtain ⟨j₀, hj₀⟩ := h0
  refine ⟨j₀, fun heq ↦ ?_⟩
  have hinner := congr_arg (fun v ↦ ⟪hH.eigenvectorBasis j₀, v⟫_ℂ) heq
  simp only [inner_sum, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hj₀, Complex.ofReal_zero] at hinner
  exact one_ne_zero hinner

end SchrodingerAndSpectrum

section AdiabaticInterpolation

/-- Linear adiabatic interpolation Hamiltonian `H(t) = (1 - t/T) H₀ + (t/T) H_T`
(Eq. 4, `paper.md:76`). -/
noncomputable def adiabaticHamiltonian {n : Type*} (H₀ H_T : Matrix n n ℂ) (T t : ℝ) :
    Matrix n n ℂ :=
  ((1 - t / T : ℝ) : ℂ) • H₀ + ((t / T : ℝ) : ℂ) • H_T

/-- At `t = 0`, the adiabatic Hamiltonian equals the initial Hamiltonian `H₀`. -/
theorem adiabaticHamiltonian_zero {n : Type*} (H₀ H_T : Matrix n n ℂ) (T : ℝ) :
    adiabaticHamiltonian H₀ H_T T 0 = H₀ := by
  simp [adiabaticHamiltonian]

/-- At `t = T` (with `T ≠ 0`), the adiabatic Hamiltonian equals the target Hamiltonian `H_T`. -/
theorem adiabaticHamiltonian_final {n : Type*} (H₀ H_T : Matrix n n ℂ) {T : ℝ} (hT : T ≠ 0) :
    adiabaticHamiltonian H₀ H_T T T = H_T := by
  simp [adiabaticHamiltonian, div_self hT]

/-- Linear adiabatic interpolation preserves Hermiticity for all real `t` and `T`. -/
theorem adiabaticHamiltonian_isHermitian {n : Type*} {H₀ H_T : Matrix n n ℂ}
    (h₀ : H₀.IsHermitian) (hT_herm : H_T.IsHermitian) (T t : ℝ) :
    (adiabaticHamiltonian H₀ H_T T t).IsHermitian := by
  simp only [adiabaticHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h₀.eq, hT_herm.eq]

/-- Operator time derivative of the adiabatic Hamiltonian:
`d/dt H(t) = (1/T) (H_T - H₀)` as bounded operators on `EuclideanSpace ℂ n`. -/
theorem hasDerivAt_adiabaticHamiltonian_clm {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ H_T : Matrix n n ℂ) (T t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (adiabaticHamiltonian H₀ H_T T s))
      ((T⁻¹ : ℝ) • (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T -
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-T⁻¹) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (0 - 1 / T) t :=
      HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) hs
    simpa [one_div] using hsub
  have h2 : HasDerivAt (fun s : ℝ ↦ s / T) T⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const T
  have hfun :
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (adiabaticHamiltonian H₀ H_T T s)) =
      fun s : ℝ ↦
        (1 - s / T) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀ +
        (s / T) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T := by
    funext s
    simp only [adiabaticHamiltonian, map_add, map_smul]
    ext v i
    simp [Complex.real_smul]
  rw [hfun]
  have hsum : HasDerivAt
      (fun s : ℝ ↦
        (1 - s / T) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀ +
        (s / T) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T)
      ((-T⁻¹) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀ +
        T⁻¹ • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T) t :=
    HasDerivAt.add (h1.smul_const (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀))
      (h2.smul_const (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T))
  convert hsum using 1
  rw [smul_sub, neg_smul, add_comm, sub_eq_add_neg]

/-- Energy expectation of the adiabatic Hamiltonian is the convex combination of the initial
and target energy expectations. -/
theorem energyExpectation_adiabaticHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ H_T : Matrix n n ℂ) (T t : ℝ) (ψ : EuclideanSpace ℂ n) :
    energyExpectation (adiabaticHamiltonian H₀ H_T T t) ψ =
      (1 - t / T) * energyExpectation H₀ ψ + (t / T) * energyExpectation H_T ψ := by
  simp only [energyExpectation, adiabaticHamiltonian, map_add, map_smul, add_apply, smul_apply,
    inner_add_right, inner_smul_right]
  change ((((1 - t / T : ℝ) : ℂ) * ⟪ψ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₀ ψ⟫_ℂ +
      ((t / T : ℝ) : ℂ) * ⟪ψ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H_T ψ⟫_ℂ).re) = _
  simp [Complex.add_re, Complex.mul_re]

end AdiabaticInterpolation

section UniformSuperposition

/-- Uniform `n`-qubit superposition `|e₀⟩ = 2^(-n/2) ∑_{x ∈ {0,1}ⁿ} |x⟩`
(Eq. 5, `paper.md:82`). -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x

/-- Every computational-basis amplitude of `|e₀⟩` equals `2^(-n/2)`. -/
theorem uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  simp only [uniformSuperposition, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, ket_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    smul_eq_mul, mul_one]

/-- The uniform superposition state `|e₀⟩` is normalized (`‖|e₀⟩‖ = 1`). -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hterm : ∀ x : Fin n → Bool,
        ‖(uniformSuperposition n).ofLp x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
      have hnonneg : (0 : ℝ) ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by positivity
      rw [uniformSuperposition_apply, Complex.norm_real, Real.norm_of_nonneg hnonneg,
        inv_pow, Real.sq_sqrt (by positivity)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (uniformSuperposition n)]

/-- Measuring `|e₀⟩` in the computational basis yields each bitstring `x ∈ {0,1}ⁿ` with
equal probability `2^(-n)` (`paper.md:79-82`). -/
theorem measureProb_uniformSuperposition_singleton (n : ℕ) (x : Fin n → Bool) :
    measureProb (uniformSuperposition n) {x} = ((2 : ℝ) ^ n)⁻¹ := by
  have hnonneg : (0 : ℝ) ≤ (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by positivity
  simp only [measureProb, Finset.sum_singleton, uniformSuperposition_apply, Complex.norm_real]
  rw [Real.norm_of_nonneg hnonneg, inv_pow, Real.sq_sqrt (by positivity)]

/-- Standard projector initial Hamiltonian `H₀ = I - |e₀⟩⟨e₀|` whose unique ground state is
the uniform superposition `|e₀⟩` with ground energy `0` and spectral gap `1`. -/
noncomputable def projectorInitialHamiltonian (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  1 - Matrix.of fun _ _ ↦ (((2 : ℝ) ^ n)⁻¹ : ℂ)

/-- The projector initial Hamiltonian `I - |e₀⟩⟨e₀|` is Hermitian. -/
theorem projectorInitialHamiltonian_isHermitian (n : ℕ) :
    (projectorInitialHamiltonian n).IsHermitian := by
  ext x y
  simp [projectorInitialHamiltonian, Matrix.one_apply, eq_comm]

/-- `|e₀⟩` is an exact zero-energy eigenstate of `projectorInitialHamiltonian n`. -/
theorem projectorInitialHamiltonian_uniformSuperposition (n : ℕ) :
    Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (projectorInitialHamiltonian n)
      (uniformSuperposition n) = 0 := by
  ext x
  rw [Matrix.ofLp_toEuclideanCLM, projectorInitialHamiltonian, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    uniformSuperposition_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply]
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := by positivity
  have hinv : (((2 : ℝ) ^ n)⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by push_cast; rfl
  rw [hinv]
  field_simp [h2]
  ring

/-- Every state orthogonal to `|e₀⟩` is an eigenstate of `projectorInitialHamiltonian n`
with eigenvalue `1`. -/
theorem projectorInitialHamiltonian_of_orthogonal (n : ℕ) {ψ : Qubits n}
    (hψ : ⟪uniformSuperposition n, ψ⟫_ℂ = 0) :
    Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (projectorInitialHamiltonian n) ψ = ψ := by
  have hsum : ∑ y : Fin n → Bool, ψ.ofLp y = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hψ
    have hcoeff : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hmul : (∑ y : Fin n → Bool, ψ.ofLp y) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) = 0 := by
      simpa [uniformSuperposition_apply, Finset.sum_mul] using hψ
    exact (mul_eq_zero.mp hmul).resolve_right hcoeff
  ext x
  rw [Matrix.ofLp_toEuclideanCLM, projectorInitialHamiltonian, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, hsum,
    mul_zero, sub_zero]

/-- Standard transverse-field initial Hamiltonian `H_TF = -∑_{i=1}^n Xᵢ` for quantum
annealing (`paper.md:104`). -/
noncomputable def transverseFieldHamiltonian (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ -(∑ i : Fin n, if x = Function.update y i (!y i) then (1 : ℂ) else 0)

private theorem flip_eq_iff {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    y = Function.update x i (!x i) ↔ x = Function.update y i (!y i) := by
  constructor <;> intro h <;> subst h <;> ext j <;> by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- The transverse-field Hamiltonian `H_TF = -∑ᵢ Xᵢ` is Hermitian. -/
theorem transverseFieldHamiltonian_isHermitian (n : ℕ) :
    (transverseFieldHamiltonian n).IsHermitian := by
  ext x y
  simp only [transverseFieldHamiltonian, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : y = Function.update x i (!x i)
  · have h' : x = Function.update y i (!y i) := (flip_eq_iff x y i).mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), map_one]
  · have h' : ¬ (x = Function.update y i (!y i)) := fun hx ↦ h ((flip_eq_iff x y i).mpr hx)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      map_zero]

/-- The uniform superposition `|e₀⟩` is an exact eigenstate of `transverseFieldHamiltonian n`
with eigenvalue `-n`. -/
theorem transverseFieldHamiltonian_uniformSuperposition (n : ℕ) :
    Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (transverseFieldHamiltonian n)
      (uniformSuperposition n) = (-(n : ℂ)) • uniformSuperposition n := by
  ext x
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [transverseFieldHamiltonian, Matrix.mulVec, dotProduct, Matrix.of_apply,
    uniformSuperposition_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ y : Fin n → Bool,
        (if x = Function.update y i (!y i) then (1 : ℂ) else 0) *
          (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := fun i ↦ by
    have hiff : ∀ y : Fin n → Bool,
        (x = Function.update y i (!y i)) ↔ y = Function.update x i (!x i) := fun y ↦
      (flip_eq_iff x y i).symm
    simp [hiff]
  have hsum :
      (∑ i : Fin n, ∑ y : Fin n → Bool,
        (if x = Function.update y i (!y i) then (1 : ℂ) else 0) *
          (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) =
      (n : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
    simp_rw [hinner]
    simp
  rw [hsum]

/-- **Ground-state optimality of `|e₀⟩` for `H_TF = -∑ᵢ Xᵢ`**: for every `n`-qubit state `ψ`,
`-n ‖ψ‖² ≤ ⟨ψ | H_TF | ψ⟩`, with equality at `|e₀⟩`. -/
theorem neg_card_mul_norm_sq_le_energyExpectation_transverseField (n : ℕ) (ψ : Qubits n) :
    -(n : ℝ) * ‖ψ‖ ^ 2 ≤ energyExpectation (transverseFieldHamiltonian n) ψ := by
  have hdiff : energyExpectation (transverseFieldHamiltonian n) ψ + (n : ℝ) * ‖ψ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ x : Fin n → Bool,
        ‖ψ.ofLp x - ψ.ofLp (Function.update x i (!x i))‖ ^ 2 := by
    have hinner : energyExpectation (transverseFieldHamiltonian n) ψ =
        -∑ i : Fin n, ∑ x : Fin n → Bool,
          (star (ψ.ofLp x) * ψ.ofLp (Function.update x i (!x i))).re := by
      have hterm : ∀ x : Fin n → Bool,
          (∑ y : Fin n → Bool,
            -(∑ i : Fin n, if x = Function.update y i (!y i) then (1 : ℂ) else 0) * ψ.ofLp y) *
            star (ψ.ofLp x) =
          -∑ i : Fin n, star (ψ.ofLp x) * ψ.ofLp (Function.update x i (!x i)) := fun x ↦ by
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff : ∀ y : Fin n → Bool,
            (x = Function.update y i (!y i)) ↔ y = Function.update x i (!x i) := fun y ↦
          (flip_eq_iff x y i).symm
        simp [hiff, mul_comm]
      have hraw : ⟪ψ, Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (transverseFieldHamiltonian n) ψ⟫_ℂ =
          -∑ i : Fin n, ∑ x : Fin n → Bool,
            star (ψ.ofLp x) * ψ.ofLp (Function.update x i (!x i)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
        simp only [dotProduct, Matrix.mulVec, transverseFieldHamiltonian, Matrix.of_apply,
          Pi.star_apply, hterm, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
      rw [energyExpectation, hraw]
      change (-∑ i : Fin n, ∑ x : Fin n → Bool,
          star (ψ.ofLp x) * ψ.ofLp (Function.update x i (!x i))).re = _
      simp [Complex.re_sum]
    have hnorm_sum : (n : ℝ) * ‖ψ‖ ^ 2 =
        ∑ _i : Fin n, ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [hinner, hnorm_sum]
    have hflip : ∀ i : Fin n,
        ∑ x : Fin n → Bool, ‖ψ.ofLp (Function.update x i (!x i))‖ ^ 2 =
          ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := fun i ↦ by
      refine Fintype.sum_equiv
        { toFun := fun x ↦ Function.update x i (!x i)
          invFun := fun x ↦ Function.update x i (!x i)
          left_inv := fun x ↦ by
            ext j; by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj]
          right_inv := fun x ↦ by
            ext j; by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj] } _ _ fun _ ↦ rfl
    have hsq_exp : ∀ a b : ℂ,
        ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := fun a b ↦ by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    have hrhs : ∀ i : Fin n,
        (1 / 2 : ℝ) * ∑ x : Fin n → Bool, ‖ψ.ofLp x - ψ.ofLp (Function.update x i (!x i))‖ ^ 2 =
          (∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2) -
            ∑ x : Fin n → Bool,
              (star (ψ.ofLp x) * ψ.ofLp (Function.update x i (!x i))).re := fun i ↦ by
      simp_rw [hsq_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hflip i, ← Finset.mul_sum]
      ring
    rw [Finset.mul_sum]
    simp_rw [hrhs, Finset.sum_sub_distrib]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ x : Fin n → Bool,
      ‖ψ.ofLp x - ψ.ofLp (Function.update x i (!x i))‖ ^ 2 := by
    positivity
  linarith

end UniformSuperposition

section QuboAndIsing

/-- Binary indicator `0`/`1` corresponding to `qᵢ ∈ {0, 1}` (`paper.md:92`). -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

/-- Evaluating `bitVal` at `true` yields `1`. -/
@[simp] theorem bitVal_true : bitVal true = 1 := by rfl

/-- Evaluating `bitVal` at `false` yields `0`. -/
@[simp] theorem bitVal_false : bitVal false = 0 := by rfl

/-- Spin value `-1`/`+1` corresponding to `sᵢ = 2 qᵢ - 1 ∈ {-1, +1}` (`paper.md:85`). -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Evaluating `spinVal` at `true` yields `1`. -/
@[simp] theorem spinVal_true : spinVal true = 1 := by rfl

/-- Evaluating `spinVal` at `false` yields `-1`. -/
@[simp] theorem spinVal_false : spinVal false = -1 := by rfl

/-- Affine relation `sᵢ = 2 qᵢ - 1` linking binary variables and Ising spins. -/
theorem spinVal_eq_two_mul_bitVal_sub_one (b : Bool) :
    spinVal b = 2 * bitVal b - 1 := by
  cases b <;> norm_num [spinVal, bitVal]

/-- Inverse affine relation `qᵢ = (sᵢ + 1) / 2`. -/
theorem bitVal_eq_spinVal_add_one_div_two (b : Bool) :
    bitVal b = (spinVal b + 1) / 2 := by
  cases b <;> norm_num [spinVal, bitVal]

/-- Classical QUBO energy `∑ᵢ aᵢ qᵢ + ∑_{i < j} bᵢⱼ qᵢ qⱼ` (`paper.md:85-92`). -/
def quboEnergy {N : ℕ} (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ) (q : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, a i * bitVal (q i)) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      b i j * bitVal (q i) * bitVal (q j)

/-- Schedule-weighted Hamiltonian `H(k) = A(k) ∑ᵢ aᵢ qᵢ + B(k) ∑_{i < j} bᵢⱼ qᵢ qⱼ`
written verbatim in Eq. (6) (`paper.md:89`). -/
def quboScheduleEnergy {N : ℕ} (A B : ℝ → ℝ) (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ)
    (k : ℝ) (q : Fin N → Bool) : ℝ :=
  A k * (∑ i : Fin N, a i * bitVal (q i)) +
    B k * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      b i j * bitVal (q i) * bitVal (q j))

/-- Classical Ising spin Hamiltonian `∑ᵢ hᵢ sᵢ + ∑_{i < j} Jᵢⱼ sᵢ sⱼ` (`paper.md:85`). -/
def isingEnergy {N : ℕ} (h : Fin N → ℝ) (J : Fin N → Fin N → ℝ) (s : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, h i * spinVal (s i)) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      J i j * spinVal (s i) * spinVal (s j)

/-- Constant offset in the QUBO-to-Ising affine conversion. -/
noncomputable def quboToIsingOffset {N : ℕ} (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, a i) +
    (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j)

/-- Local magnetic field `hᵢ` in the QUBO-to-Ising affine conversion. -/
noncomputable def quboToIsingField {N : ℕ} (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ)
    (i : Fin N) : ℝ :=
  a i / 2 +
    (1 / 4 : ℝ) * ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), b j i))

/-- Pairwise spin coupling `Jᵢⱼ = bᵢⱼ / 4` in the QUBO-to-Ising affine conversion. -/
noncomputable def quboToIsingCoupling {N : ℕ} (b : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  b i j / 4

/-- Explicit 3-variable expansion of `quboEnergy` over `Fin 3`. -/
theorem quboEnergy_fin3 (a : Fin 3 → ℝ) (b : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → Bool) :
    quboEnergy a b q =
      a 0 * bitVal (q 0) + a 1 * bitVal (q 1) + a 2 * bitVal (q 2) +
        b 0 1 * bitVal (q 0) * bitVal (q 1) + b 0 2 * bitVal (q 0) * bitVal (q 2) +
        b 1 2 * bitVal (q 1) * bitVal (q 2) := by
  simp only [quboEnergy, Fin.sum_univ_three, Finset.sum_filter]
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h00 : ¬ (0 : Fin 3) < 0 := by decide
  have h10 : ¬ (1 : Fin 3) < 0 := by decide
  have h11 : ¬ (1 : Fin 3) < 1 := by decide
  have h20 : ¬ (2 : Fin 3) < 0 := by decide
  have h21 : ¬ (2 : Fin 3) < 1 := by decide
  have h22 : ¬ (2 : Fin 3) < 2 := by decide
  simp only [h01, h02, h12, h00, h10, h11, h20, h21, h22, ↓reduceIte]
  ring

/-- **QUBO-to-Ising exact affine equivalence (`paper.md:85`)**: under `sᵢ = 2 qᵢ - 1`,
every QUBO objective equals an Ising spin Hamiltonian up to an explicit state-independent
constant offset. -/
theorem quboEnergy_eq_isingEnergy {N : ℕ} (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ)
    (q : Fin N → Bool) :
    quboEnergy a b q =
      isingEnergy (quboToIsingField a b) (quboToIsingCoupling b) q +
        quboToIsingOffset a b := by
  have hswap :
      (∑ i : Fin N, (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), b j i) * spinVal (q i)) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j * spinVal (q j) := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
  unfold quboEnergy isingEnergy quboToIsingField quboToIsingCoupling quboToIsingOffset
  simp_rw [bitVal_eq_spinVal_add_one_div_two]
  have hlin :
      (∑ i : Fin N, a i * ((spinVal (q i) + 1) / 2)) =
        (∑ i : Fin N, (a i / 2) * spinVal (q i)) + (1 / 2 : ℝ) * ∑ i : Fin N, a i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        b i j * ((spinVal (q i) + 1) / 2) * ((spinVal (q j) + 1) / 2)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        (b i j / 4) * spinVal (q i) * spinVal (q j)) +
      (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        b i j * spinVal (q i)) +
      (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        b i j * spinVal (q j)) +
      (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfield :
      (∑ i : Fin N,
        (a i / 2 +
          1 / 4 * ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), b j i)) * spinVal (q i)) =
      (∑ i : Fin N, (a i / 2) * spinVal (q i)) +
      (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        b i j * spinVal (q i)) +
      (1 / 4 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        b i j * spinVal (q j)) := by
    have h1 :
        (∑ i : Fin N,
          (a i / 2 +
            1 / 4 * ((∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), b j i)) * spinVal (q i)) =
        (∑ i : Fin N, (a i / 2) * spinVal (q i)) +
        (1 / 4 : ℝ) * (∑ i : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), b i j) * spinVal (q i)) +
        (1 / 4 : ℝ) * (∑ i : Fin N,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), b j i) * spinVal (q i)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, hswap]
    simp_rw [Finset.sum_mul]
  rw [hlin, hquad, hfield]
  ring

/-- Global minimizers of a QUBO objective coincide identically with global minimizers of its
converted Ising spin Hamiltonian (`paper.md:85`). -/
theorem isMin_quboEnergy_iff_isingEnergy {N : ℕ} (a : Fin N → ℝ) (b : Fin N → Fin N → ℝ)
    (qStar : Fin N → Bool) :
    (∀ q : Fin N → Bool, quboEnergy a b qStar ≤ quboEnergy a b q) ↔
      (∀ q : Fin N → Bool,
        isingEnergy (quboToIsingField a b) (quboToIsingCoupling b) qStar ≤
          isingEnergy (quboToIsingField a b) (quboToIsingCoupling b) q) := by
  constructor <;> intro h q <;> have hq := h q <;>
    rw [quboEnergy_eq_isingEnergy, quboEnergy_eq_isingEnergy] at * <;> linarith

/-- **Formalization Note witness for Eq. (6) schedule prose (`paper.md:89,97`)**: setting
`A(1) = 0, B(1) = 1` drops the linear bias term `∑ aᵢ qᵢ`, so `H(1)` does not recover
the full QUBO objective when `a ≠ 0`. -/
theorem eq6_schedule_final_drops_linear_bias :
    let A : ℝ → ℝ := fun k ↦ 1 - k
    let B : ℝ → ℝ := fun k ↦ k
    let a : Fin 2 → ℝ := ![3, 0]
    let b : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let q : Fin 2 → Bool := ![true, false]
    A 0 = 1 ∧ B 0 = 0 ∧ A 1 = 0 ∧ B 1 = 1 ∧
      quboScheduleEnergy A B a b 1 q ≠ quboEnergy a b q := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [quboScheduleEnergy, quboEnergy, bitVal, Fin.sum_univ_two, Finset.filter_eq',
    Finset.sum_filter]

end QuboAndIsing

end Papers.arxiv_2312_13636
