module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Gomez Llorente, I. Gomez-Ojeda, J.
   Plata, "Decoherence reduction via continuous dynamical decoupling: Analytical study of the
   role of the noise spectrum", arXiv:2311.08508, https://arxiv.org/abs/2311.08508, DOI:
   https://doi.org/10.1103/PhysRevA.108.052412. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_08508.CDDTransitions
public import Papers.arxiv_2311_08508.OrnsteinUhlenbeck
public import Papers.arxiv_2311_08508.SpectralDephasing
public import Papers.arxiv_2311_08508.Spin1Algebra

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Zeeman Effect and Clock States in Continuous Dynamical Decoupling

This module formalizes Section IV of Gomez Llorente, Gomez-Ojeda, and Plata,
*Decoherence reduction via continuous dynamical decoupling: Analytical study of the role of the
noise spectrum* (`arXiv:2311.08508`).

## Main definitions

* `Papers.arxiv_2311_08508.quadShiftZ`, `quadShiftX`: the quadratic Zeeman operators
  $\hbar \epsilon (F_z^2 / \hbar^2 - I)$ and $\hbar \epsilon (F_x^2 / \hbar^2 - I)$.
* `Papers.arxiv_2311_08508.quadZeemanHamiltonian`, `quadDephasingUnitary`, `quadDephasingState`,
  `quadReducedDensityMatrix`: undriven quadratic Zeeman Hamiltonian, exact trajectory evolution,
  and noise-averaged reduced density matrix.
* `Papers.arxiv_2311_08508.quadCddLabHamiltonian`, `quadCddRwaH0`, `quadCddRwaHamiltonian`,
  `quadCddDressedH0`, `quadCddDressedHamiltonian`: driven CDD Hamiltonians with quadratic Zeeman
  shift in the laboratory, rotating, and $U_2$-rotated frames.
* `Papers.arxiv_2311_08508.ClockState`, `clockFreq`, `clockCoeff`, `clockStateBare`,
  `clockStateRotated`: the three Cartesian clock states $|x\rangle, |y\rangle, |z\rangle$, their
  exact zero-order eigenfrequencies (Eq. `eq:eigenvalues clock states`), and their exact
  orthonormal eigenvector representations in both the rotating and $U_2$-rotated frames.

## Main results

* Undriven quadratic Zeeman Schrödinger evolution, exact repaired coherence phase
  $e^{-i(m_F^2 - m_F'^2)\epsilon t}$, coherence-modulus invariance under $\epsilon$, density-matrix
  preservation (`Cslib.Quantum.IsDensityMatrix`), and a counterexample
  (`quadZeeman_coherence_literal_counterexample`) documenting the spurious $-2$ in
  Eq. (`eq:expression of the coherencesQUADRATIC`, `main.tex:850`).
* Exact `rotFrameZ` and `frameRotY` / `frameSwapXZ` transformations of the driven quadratic Zeeman
  Hamiltonian.
* Exact orthonormality and eigenvector proofs for `clockStateBare` (w.r.t. `quadCddRwaH0`) and
  `clockStateRotated` (w.r.t. `quadCddDressedH0`), together with a counterexample
  (`clockStateBare_not_eigenvector_postRotY`) documenting the basis-frame convention of
  Eq. (`eq:clock eigenstates general expression`, `main.tex:897`).
* First-order noise immunity of all three clock states ($\langle \tilde\xi | F_x | \tilde\xi
  \rangle = 0$), the $|y\rangle \leftrightarrow |z\rangle$ selection rule, exact first-order
  transition probabilities (Eq. `eq:PopulationTransferNoisyQuadratic`, `main.tex:912`), and
  strict inequality of transition frequencies and Lorentzian spectral densities for
  $\epsilon \neq 0, \Omega_d \neq 0$ (`main.tex:924–928`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Real
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2311_08508

/-! ### Section IV (Part 1): Undriven quadratic Zeeman shift and dephasing -/

/-- Quadratic Zeeman shift operator $\hbar\epsilon (F_z^2 / \hbar^2 - I) =
\hbar\epsilon (J_z^2 - I)$ (`main.tex:820`). -/
def quadShiftZ (ℏ ε : ℝ) : Matrix Spin1State Spin1State ℂ :=
  ((ℏ * ε : ℝ) : ℂ) • (spinJz * spinJz - 1)

/-- Rotated quadratic Zeeman shift operator $\hbar\epsilon (F_x^2 / \hbar^2 - I) =
\hbar\epsilon (J_x^2 - I)$ (`main.tex:871, 877`). -/
def quadShiftX (ℏ ε : ℝ) : Matrix Spin1State Spin1State ℂ :=
  ((ℏ * ε : ℝ) : ℂ) • (spinJx * spinJx - 1)

/-- Explicit diagonal form of `quadShiftZ`: diagonal entries $\hbar\epsilon(m_F^2 - 1)$. -/
theorem quadShiftZ_eq_diagonal (ℏ ε : ℝ) :
    quadShiftZ ℏ ε = Matrix.diagonal fun s : Spin1State =>
      ((ℏ * ε * (s.mF ^ 2 - 1) : ℝ) : ℂ) := by
  ext i j
  unfold quadShiftZ
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, spinJz_apply, smul_eq_mul, Spin1State.sum_univ]
  cases i <;> cases j <;> simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus,
    reduceCtorEq, ↓reduceIte] <;> push_cast <;> ring

/-- For $\hbar \neq 0$, `quadShiftZ ℏ ε` agrees identically with
$\hbar\epsilon (F_z^2 / \hbar^2 - I)$. -/
theorem quadShiftZ_eq_spinFz_sq {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ε : ℝ) :
    quadShiftZ ℏ ε = ((ℏ * ε : ℝ) : ℂ) • ((((ℏ : ℂ) ^ 2)⁻¹) • (spinFz ℏ * spinFz ℏ) - 1) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  ext i j
  unfold quadShiftZ
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    spinFz_apply, smul_eq_mul, Spin1State.sum_univ]
  field_simp [hℏC]

/-- For $\hbar \neq 0$, `quadShiftX ℏ ε` agrees identically with
$\hbar\epsilon (F_x^2 / \hbar^2 - I)$. -/
theorem quadShiftX_eq_spinFx_sq {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ε : ℝ) :
    quadShiftX ℏ ε = ((ℏ * ε : ℝ) : ℂ) • ((((ℏ : ℂ) ^ 2)⁻¹) • (spinFx ℏ * spinFx ℏ) - 1) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  ext i j
  unfold quadShiftX
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    spinFx_apply, smul_eq_mul, Spin1State.sum_univ]
  field_simp [hℏC]

/-- `quadShiftZ` is Hermitian. -/
theorem quadShiftZ_isHermitian (ℏ ε : ℝ) : (quadShiftZ ℏ ε).IsHermitian := by
  rw [quadShiftZ_eq_diagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1; funext s; simp

/-- `quadShiftX` is Hermitian. -/
theorem quadShiftX_isHermitian (ℏ ε : ℝ) : (quadShiftX ℏ ε).IsHermitian := by
  ext i j
  unfold quadShiftX
  have hsq : (spinJx * spinJx)ᴴ = spinJx * spinJx := by
    rw [Matrix.conjTranspose_mul, isHermitian_spinJx.eq]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hsq, Matrix.conjTranspose_one]
  simp

/-- Undriven Zeeman Hamiltonian with quadratic shift (`main.tex:833`):
$H = [\omega_0 + \delta\omega_0(t)] F_z + \hbar\epsilon (F_z^2 / \hbar^2 - I)$. -/
def quadZeemanHamiltonian (ℏ ω₀ δω₀ ε : ℝ) : Matrix Spin1State Spin1State ℂ :=
  ((ω₀ + δω₀ : ℝ) : ℂ) • spinFz ℏ + quadShiftZ ℏ ε

/-- Single-trajectory rotating-frame unitary under linear noise and quadratic Zeeman shift
(`main.tex:844`): $U_{\mathrm{quad}}(\zeta, \epsilon, t) =
e^{-i[\zeta J_z + \epsilon t (J_z^2 - I)]}$. -/
def quadDephasingUnitary (ζ ε t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  NormedSpace.exp (-(Complex.I • ((ζ : ℂ) • spinJz + ((ε * t : ℝ) : ℂ) • (spinJz * spinJz - 1))))

/-- Explicit diagonal form of `quadDephasingUnitary`. -/
theorem quadDephasingUnitary_eq_diagonal (ζ ε t : ℝ) :
    quadDephasingUnitary ζ ε t =
      Matrix.diagonal fun s : Spin1State =>
        Complex.exp (-(Complex.I * ((ζ * s.mF + ε * t * (s.mF ^ 2 - 1) : ℝ) : ℂ))) := by
  unfold quadDephasingUnitary
  have hmat : -(Complex.I • ((ζ : ℂ) • spinJz + ((ε * t : ℝ) : ℂ) • (spinJz * spinJz - 1))) =
      Matrix.diagonal fun s : Spin1State =>
        -(Complex.I * ((ζ * s.mF + ε * t * (s.mF ^ 2 - 1) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, spinJz_apply, smul_eq_mul,
      Spin1State.sum_univ]
    cases i <;> cases j <;> simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus,
      reduceCtorEq, ↓reduceIte] <;> push_cast <;> ring
  rw [hmat, exp_diagonal_spin1]

/-- `quadDephasingUnitary` is unitary. -/
theorem quadDephasingUnitary_mem_unitaryGroup (ζ ε t : ℝ) :
    quadDephasingUnitary ζ ε t ∈ Matrix.unitaryGroup Spin1State ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    quadDephasingUnitary_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, Complex.star_def,
    ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  split_ifs with h
  · rw [← Complex.exp_add]
    have h0 : -(-Complex.I * ((ζ * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ)) +
        -(Complex.I * ((ζ * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  · rfl

/-- Single-trajectory state $|\psi(t)\rangle =
e^{-i[\zeta(t)F_z/\hbar + \epsilon t (F_z^2/\hbar^2 - I)]}|\psi(0)\rangle$ (`main.tex:844`). -/
def quadDephasingState (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) (ε t : ℝ) :
    EuclideanSpace ℂ Spin1State :=
  Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
    (quadDephasingUnitary (integratedPhase δω t) ε t) ψ₀

/-- At $t = 0$, `quadDephasingState` equals $|\psi(0)\rangle$. -/
theorem quadDephasingState_zero (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) (ε : ℝ) :
    quadDephasingState ψ₀ δω ε 0 = ψ₀ := by
  ext i
  simp only [quadDephasingState, integratedPhase_zero, Matrix.toEuclideanCLM_apply_apply,
    quadDephasingUnitary_eq_diagonal, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_zero, add_zero, Complex.ofReal_zero, neg_zero,
    Complex.exp_zero, one_mul]

/-- `quadDephasingState` solves the exact rotating-frame Schrödinger equation
$i\hbar \dot{\psi}(t) = [\delta\omega_0(t) F_z + \hbar\epsilon (F_z^2/\hbar^2 - I)] \psi(t)$. -/
theorem hasDerivAt_quadDephasingState {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ψ₀ : EuclideanSpace ℂ Spin1State)
    {δω : ℝ → ℝ} (hδω : Continuous δω) (ε t : ℝ) :
    HasDerivAt (quadDephasingState ψ₀ δω ε)
      ((-(Complex.I / (ℏ : ℂ))) •
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          (((δω t : ℝ) : ℂ) • spinFz ℏ + quadShiftZ ℏ ε)
          (quadDephasingState ψ₀ δω ε t)) t := by
  rw [hasDerivAt_euclideanSpace_iff]
  intro i
  have hcoord : ∀ s : ℝ, (quadDephasingState ψ₀ δω ε s).ofLp i =
      Complex.exp (-(Complex.I *
        ((integratedPhase δω s * i.mF + ε * s * (i.mF ^ 2 - 1) : ℝ) : ℂ))) * ψ₀.ofLp i := by
    intro s
    rw [quadDephasingState, Matrix.toEuclideanCLM_apply_apply, quadDephasingUnitary_eq_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hcoord]
  have hζ : HasDerivAt (integratedPhase δω) (δω t) t := hasDerivAt_integratedPhase hδω t
  have hφ : HasDerivAt (fun s : ℝ => integratedPhase δω s * i.mF + ε * s * (i.mF ^ 2 - 1))
      (δω t * i.mF + ε * (i.mF ^ 2 - 1)) t := by
    have h1 := hζ.mul_const i.mF
    have h2 : HasDerivAt (fun s : ℝ => ε * s * (i.mF ^ 2 - 1)) (ε * (i.mF ^ 2 - 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).mul_const (i.mF ^ 2 - 1)
    exact h1.add h2
  have hφC : HasDerivAt
      (fun s : ℝ => ((integratedPhase δω s * i.mF + ε * s * (i.mF ^ 2 - 1) : ℝ) : ℂ))
      ((δω t * i.mF + ε * (i.mF ^ 2 - 1) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ
  have hexp : HasDerivAt
      (fun s : ℝ => Complex.exp (-(Complex.I *
        ((integratedPhase δω s * i.mF + ε * s * (i.mF ^ 2 - 1) : ℝ) : ℂ))))
      (Complex.exp (-(Complex.I *
        ((integratedPhase δω t * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ))) *
        (-(Complex.I * ((δω t * i.mF + ε * (i.mF ^ 2 - 1) : ℝ) : ℂ)))) t := by
    have hneg : HasDerivAt
        (fun s : ℝ => -(Complex.I *
          ((integratedPhase δω s * i.mF + ε * s * (i.mF ^ 2 - 1) : ℝ) : ℂ)))
        (-(Complex.I * ((δω t * i.mF + ε * (i.mF ^ 2 - 1) : ℝ) : ℂ))) t :=
      (hφC.const_mul Complex.I).neg
    exact hneg.cexp
  convert hexp.mul_const (ψ₀.ofLp i) using 1
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply]
  have hrow :
      ∑ j : Spin1State,
          (((δω t : ℝ) : ℂ) • spinFz ℏ + quadShiftZ ℏ ε) i j *
            (quadDephasingState ψ₀ δω ε t).ofLp j =
        (ℏ : ℂ) * ((δω t * i.mF + ε * (i.mF ^ 2 - 1) : ℝ) : ℂ) *
          (quadDephasingState ψ₀ δω ε t).ofLp i := by
    simp only [Matrix.add_apply, Matrix.smul_apply, spinFz_apply, spinJz_apply,
      quadShiftZ_eq_diagonal, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, add_mul,
      ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  rw [hrow, hcoord t]
  field_simp [hℏC]

/-- Exact single-trajectory density-matrix entry under linear dephasing plus quadratic Zeeman shift
(repaired relative to Eq. `eq:expression of the coherencesQUADRATIC`, `main.tex:850`):
$(U_{\mathrm{quad}} \rho_0 U_{\mathrm{quad}}^\dagger)_{m_F, m_F'} =
(\rho_0)_{m_F, m_F'} e^{-i(m_F^2 - m_F'^2)\epsilon t} e^{-i(m_F - m_F')\zeta}$. -/
theorem quadDephasing_densityMatrix_apply (ρ₀ : Matrix Spin1State Spin1State ℂ) (ζ ε t : ℝ)
    (i j : Spin1State) :
    (quadDephasingUnitary ζ ε t * ρ₀ * (quadDephasingUnitary ζ ε t)ᴴ) i j =
      ρ₀ i j *
        Complex.exp (-(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (ζ : ℂ))) := by
  rw [quadDephasingUnitary_eq_diagonal, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply,
    Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_comm (Complex.exp _) (ρ₀ i j), mul_assoc, mul_assoc (ρ₀ i j), ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The pure state of `quadDephasingState` equals unitary conjugation of the initial pure state. -/
theorem pureState_quadDephasingState (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) (ε t : ℝ) :
    Cslib.Quantum.pureState (quadDephasingState ψ₀ δω ε t) =
      quadDephasingUnitary (integratedPhase δω t) ε t * Cslib.Quantum.pureState ψ₀ *
        (quadDephasingUnitary (integratedPhase δω t) ε t)ᴴ := by
  ext i j
  rw [Cslib.Quantum.pureState_apply, quadDephasing_densityMatrix_apply,
    Cslib.Quantum.pureState_apply]
  have hcoord : ∀ s : Spin1State, (quadDephasingState ψ₀ δω ε t).ofLp s =
      Complex.exp (-(Complex.I *
        ((integratedPhase δω t * s.mF + ε * t * (s.mF ^ 2 - 1) : ℝ) : ℂ))) * ψ₀.ofLp s := by
    intro s
    rw [quadDephasingState, Matrix.toEuclideanCLM_apply_apply, quadDephasingUnitary_eq_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hcoord i, hcoord j, star_mul, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  have hexp :
      Complex.exp (-(Complex.I *
          ((integratedPhase δω t * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ))) *
        Complex.exp (-(-Complex.I *
          ((integratedPhase δω t * j.mF + ε * t * (j.mF ^ 2 - 1) : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (integratedPhase δω t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc
    Complex.exp (-(Complex.I *
          ((integratedPhase δω t * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ))) * ψ₀.ofLp i *
        (star (ψ₀.ofLp j) * Complex.exp (-(-Complex.I *
          ((integratedPhase δω t * j.mF + ε * t * (j.mF ^ 2 - 1) : ℝ) : ℂ))))
        = ψ₀.ofLp i * star (ψ₀.ofLp j) *
            (Complex.exp (-(Complex.I *
                ((integratedPhase δω t * i.mF + ε * t * (i.mF ^ 2 - 1) : ℝ) : ℂ))) *
              Complex.exp (-(-Complex.I *
                ((integratedPhase δω t * j.mF + ε * t * (j.mF ^ 2 - 1) : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [hexp, Complex.star_def]; ring

/-- Counterexample documenting the spurious $-2$ in
Eq. (`eq:expression of the coherencesQUADRATIC`, `main.tex:850`) of `arXiv:2311.08508`:
for the pure eigenstate $|\psi(0)\rangle = |1, +1\rangle$ (unit norm), $\delta\omega_0 \equiv 0$,
$\epsilon = 1$, and $t = \pi/2$, the true diagonal population $\rho_{+1, +1}(\pi/2)$ equals $1$,
whereas $\rho_{+1, +1}(0) e^{i(m_F^2 - m_F'^2 - 2)\epsilon t} = e^{-i\pi} = -1 \neq 1$. -/
theorem quadZeeman_coherence_literal_counterexample :
    let ψ₀ : EuclideanSpace ℂ Spin1State := zeemanKet .plus
    ‖ψ₀‖ = 1 ∧
      Cslib.Quantum.pureState (quadDephasingState ψ₀ (fun _ => 0) 1 (Real.pi / 2)) .plus .plus = 1 ∧
      Cslib.Quantum.pureState ψ₀ .plus .plus *
          Complex.exp (Complex.I *
            (((Spin1State.plus.mF ^ 2 - Spin1State.plus.mF ^ 2 - 2 : ℝ) : ℂ)) *
            ((1 * (Real.pi / 2) : ℝ) : ℂ)) = -1 ∧
      Cslib.Quantum.pureState (quadDephasingState ψ₀ (fun _ => 0) 1 (Real.pi / 2)) .plus .plus ≠
        Cslib.Quantum.pureState ψ₀ .plus .plus *
          Complex.exp (Complex.I *
            (((Spin1State.plus.mF ^ 2 - Spin1State.plus.mF ^ 2 - 2 : ℝ) : ℂ)) *
            ((1 * (Real.pi / 2) : ℝ) : ℂ)) := by
  intro ψ₀
  have hnorm : ‖ψ₀‖ = 1 := norm_zeemanKet .plus
  have h0 : Cslib.Quantum.pureState ψ₀ .plus .plus = 1 := pureState_zeemanKet_self .plus
  have htrue :
      Cslib.Quantum.pureState (quadDephasingState ψ₀ (fun _ => 0) 1 (Real.pi / 2)) .plus .plus =
        1 := by
    rw [pureState_quadDephasingState, quadDephasing_densityMatrix_apply, h0]
    simp
  have hlit :
      Cslib.Quantum.pureState ψ₀ .plus .plus *
          Complex.exp (Complex.I *
            (((Spin1State.plus.mF ^ 2 - Spin1State.plus.mF ^ 2 - 2 : ℝ) : ℂ)) *
            ((1 * (Real.pi / 2) : ℝ) : ℂ)) = -1 := by
    rw [h0, one_mul]
    have harg : Complex.I *
        (((Spin1State.plus.mF ^ 2 - Spin1State.plus.mF ^ 2 - 2 : ℝ) : ℂ)) *
        ((1 * (Real.pi / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      simp only [Spin1State.mF_plus]
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨hnorm, htrue, hlit, ?_⟩
  rw [htrue, hlit]
  norm_num

/-- Noise-averaged reduced density matrix under linear dephasing plus quadratic Zeeman shift:
$\rho_{m_F, m_F'}(t) = \rho_{m_F, m_F'}(0) e^{-i(m_F^2 - m_F'^2)\epsilon t}
\langle e^{-i(m_F - m_F')\zeta(t)} \rangle$. -/
def quadReducedDensityMatrix (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ζ : Ω → ℝ) (ε t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    reducedDensityMatrix ρ₀ P ζ i j *
      Complex.exp (-(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ)))

/-- Entrywise relation between `quadReducedDensityMatrix` and `reducedDensityMatrix`. -/
theorem quadReducedDensityMatrix_apply (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (ε t : ℝ) (i j : Spin1State) :
    quadReducedDensityMatrix ρ₀ P ζ ε t i j =
      reducedDensityMatrix ρ₀ P ζ i j *
        Complex.exp (-(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ))) := by
  unfold quadReducedDensityMatrix; rfl

/-- **Coherence-modulus invariance under the quadratic Zeeman shift** (`main.tex:853–858`):
the quadratic Zeeman shift introduces only a deterministic phase oscillation
$e^{-i(m_F^2 - m_F'^2)\epsilon t}$ and leaves every coherence amplitude $\|\rho_{m_F, m_F'}(t)\|$
identical to the purely linear-Zeeman value. -/
theorem quadReducedDensityMatrix_norm_eq (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (ε t : ℝ) (i j : Spin1State) :
    ‖quadReducedDensityMatrix ρ₀ P ζ ε t i j‖ = ‖reducedDensityMatrix ρ₀ P ζ i j‖ := by
  rw [quadReducedDensityMatrix_apply, norm_mul]
  have hexp : ‖Complex.exp
      (-(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * ((i.mF ^ 2 - j.mF ^ 2 : ℝ) : ℂ) * ((ε * t : ℝ) : ℂ)) =
      ((-((i.mF ^ 2 - j.mF ^ 2) * (ε * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- `quadReducedDensityMatrix` equals unitary conjugation of `reducedDensityMatrix` by the
deterministic quadratic-Zeeman phase operator `quadDephasingUnitary 0 ε t`. -/
theorem quadReducedDensityMatrix_eq_conj (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (ε t : ℝ) :
    quadReducedDensityMatrix ρ₀ P ζ ε t =
      quadDephasingUnitary 0 ε t * reducedDensityMatrix ρ₀ P ζ *
        (quadDephasingUnitary 0 ε t)ᴴ := by
  ext i j
  rw [quadReducedDensityMatrix_apply, quadDephasing_densityMatrix_apply]
  simp

/-- `quadReducedDensityMatrix` preserves `Cslib.Quantum.IsDensityMatrix`. -/
theorem quadReducedDensityMatrix_isDensityMatrix {ρ₀ : Matrix Spin1State Spin1State ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) (ε t : ℝ) :
    Cslib.Quantum.IsDensityMatrix (quadReducedDensityMatrix ρ₀ P ζ ε t) := by
  rw [quadReducedDensityMatrix_eq_conj]
  exact (reducedDensityMatrix_isDensityMatrix hρ₀ P hζ).conj_unitary
    (quadDephasingUnitary_mem_unitaryGroup 0 ε t)

/-! ### Section IV (Part 2): Driven quadratic Zeeman CDD Hamiltonian and frame transformations -/

/-- Driven laboratory-frame Hamiltonian with quadratic Zeeman shift (`main.tex:864`):
$H = [\omega_0 + \delta\omega_0(t)] F_z + \hbar\epsilon (F_z^2 / \hbar^2 - I) +
2\Omega_d \cos(\omega_d t) F_x$. -/
def quadCddLabHamiltonian (ℏ ω₀ δω₀ ε Ωd ωd t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  quadZeemanHamiltonian ℏ ω₀ δω₀ ε + ((2 * Ωd * Real.cos (ωd * t) : ℝ) : ℂ) • spinFx ℏ

/-- Zero-order RWA Hamiltonian in the rotating frame (pre-$U_2$):
$H_0^{(1)} = \Omega_d F_x + \hbar\epsilon (F_z^2 / \hbar^2 - I)$. -/
def quadCddRwaH0 (ℏ ε Ωd : ℝ) : Matrix Spin1State Spin1State ℂ :=
  (Ωd : ℂ) • spinFx ℏ + quadShiftZ ℏ ε

/-- Full rotating-frame RWA Hamiltonian with quadratic Zeeman shift (pre-$U_2$):
$H^{(1)} = \Omega_d F_x + \hbar\epsilon (F_z^2 / \hbar^2 - I) + \delta\omega_0 F_z$. -/
def quadCddRwaHamiltonian (ℏ δω₀ ε Ωd : ℝ) : Matrix Spin1State Spin1State ℂ :=
  quadCddRwaH0 ℏ ε Ωd + (δω₀ : ℂ) • spinFz ℏ

/-- Zero-order CDD Hamiltonian in the $U_2$-rotated frame (`main.tex:877`):
$H_0^{(2)} = \Omega_d F_z + \hbar\epsilon (F_x^2 / \hbar^2 - I)$. -/
def quadCddDressedH0 (ℏ ε Ωd : ℝ) : Matrix Spin1State Spin1State ℂ :=
  (Ωd : ℂ) • spinFz ℏ + quadShiftX ℏ ε

/-- Full CDD Hamiltonian in the dressed frame with positive perturbation sign (`main.tex:871`):
$H^{(2)} = \Omega_d F_z + \hbar\epsilon (F_x^2 / \hbar^2 - I) + \delta\omega_0 F_x$. -/
def quadCddDressedHamiltonian (ℏ δω₀ ε Ωd : ℝ) : Matrix Spin1State Spin1State ℂ :=
  quadCddDressedH0 ℏ ε Ωd + (δω₀ : ℂ) • spinFx ℏ

/-- `quadCddRwaH0` is Hermitian. -/
theorem quadCddRwaH0_isHermitian (ℏ ε Ωd : ℝ) : (quadCddRwaH0 ℏ ε Ωd).IsHermitian := by
  unfold quadCddRwaH0
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (isHermitian_spinFx ℏ).eq, (quadShiftZ_isHermitian ℏ ε).eq]
  simp

/-- `quadCddDressedH0` is Hermitian. -/
theorem quadCddDressedH0_isHermitian (ℏ ε Ωd : ℝ) : (quadCddDressedH0 ℏ ε Ωd).IsHermitian := by
  unfold quadCddDressedH0
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (isHermitian_spinFz ℏ).eq, (quadShiftX_isHermitian ℏ ε).eq]
  simp

/-- Exact transformation of `quadShiftZ` under `rotFrameZ`: diagonal operators commute. -/
theorem rotFrameZ_conj_quadShiftZ (ωd t ℏ ε : ℝ) :
    (rotFrameZ ωd t)ᴴ * quadShiftZ ℏ ε * rotFrameZ ωd t = quadShiftZ ℏ ε := by
  rw [rotFrameZ_eq_diagonal, quadShiftZ_eq_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext s
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
  have h0 : -(-Complex.I * (ωd : ℂ) * (t : ℂ) * (s.mF : ℂ)) +
      -(Complex.I * (ωd : ℂ) * (t : ℂ) * (s.mF : ℂ)) = 0 := by ring
  rw [h0, Complex.exp_zero, mul_one]

/-- Exact rotating-frame Hamiltonian identity for the driven quadratic Zeeman system under
$U_1(t) = e^{-i\omega_d t F_z / \hbar}$ at resonance ($\omega_d = \omega_0$):
$U_1^\dagger H_{\mathrm{lab}}(t) U_1 - \omega_0 F_z =
H^{(1)}_{\mathrm{RWA}} + \Omega_d [\cos(2\omega_0 t) F_x - \sin(2\omega_0 t) F_y]$. -/
theorem quadCddLabHamiltonian_rotFrameZ_resonant (ℏ ω₀ δω₀ ε Ωd t : ℝ) :
    (rotFrameZ ω₀ t)ᴴ * quadCddLabHamiltonian ℏ ω₀ δω₀ ε Ωd ω₀ t * rotFrameZ ω₀ t -
        (ω₀ : ℂ) • spinFz ℏ =
      quadCddRwaHamiltonian ℏ δω₀ ε Ωd +
        ((Ωd * Real.cos (2 * ω₀ * t) : ℝ) : ℂ) • spinFx ℏ -
        ((Ωd * Real.sin (2 * ω₀ * t) : ℝ) : ℂ) • spinFy ℏ := by
  have hcos : 2 * Real.cos (ω₀ * t) * Real.cos (ω₀ * t) = 1 + Real.cos (2 * ω₀ * t) := by
    have h2 : Real.cos (2 * (ω₀ * t)) = 2 * Real.cos (ω₀ * t) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * ω₀ * t = 2 * (ω₀ * t) by ring, h2]; ring
  have hsin : 2 * Real.cos (ω₀ * t) * Real.sin (ω₀ * t) = Real.sin (2 * ω₀ * t) := by
    rw [show 2 * ω₀ * t = 2 * (ω₀ * t) by ring, Real.sin_two_mul]; ring
  unfold quadCddLabHamiltonian quadZeemanHamiltonian quadCddRwaHamiltonian quadCddRwaH0
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    rotFrameZ_conj_quadShiftZ, spinFz_eq_smul, spinFx_eq_smul, spinFy_eq_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    rotFrameZ_conj_spinJz, rotFrameZ_conj_spinJx]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcosC : (2 : ℂ) * (Real.cos (ω₀ * t) : ℂ) * (Real.cos (ω₀ * t) : ℂ) =
      1 + (Real.cos (2 * ω₀ * t) : ℂ) := by exact_mod_cast hcos
  have hsinC : (2 : ℂ) * (Real.cos (ω₀ * t) : ℂ) * (Real.sin (ω₀ * t) : ℂ) =
      (Real.sin (2 * ω₀ * t) : ℂ) := by exact_mod_cast hsin
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (Ωd : ℂ) * (ℏ : ℂ) * spinJx i j * hcosC -
    (Ωd : ℂ) * (ℏ : ℂ) * spinJy i j * hsinC

/-- Exact conjugation of `quadShiftZ` under $U_2 = e^{-i(\pi/2)F_y/\hbar}$:
$U_2^\dagger \hbar\epsilon (J_z^2 - I) U_2 = \hbar\epsilon (J_x^2 - I)$. -/
theorem frameRotY_conj_quadShiftZ (ℏ ε : ℝ) :
    frameRotYᴴ * quadShiftZ ℏ ε * frameRotY = quadShiftX ℏ ε := by
  unfold quadShiftZ quadShiftX
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hu : frameRotYᴴ * frameRotY = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp frameRotY_mem_unitaryGroup
  have hsq : frameRotYᴴ * (spinJz * spinJz) * frameRotY = spinJx * spinJx := by
    simpa only [sq] using frameRotY_conj_spinJz_sq
  rw [hsq, hu]

/-- Exact conjugation of the zero-order Hamiltonian `quadCddRwaH0` under $U_2$:
$U_2^\dagger (\Omega_d F_x + \hbar\epsilon(J_z^2 - I)) U_2 =
\Omega_d F_z + \hbar\epsilon(J_x^2 - I)$ (`main.tex:877`). -/
theorem frameRotY_conj_quadCddRwaH0 (ℏ ε Ωd : ℝ) :
    frameRotYᴴ * quadCddRwaH0 ℏ ε Ωd * frameRotY = quadCddDressedH0 ℏ ε Ωd := by
  unfold quadCddRwaH0 quadCddDressedH0
  rw [Matrix.mul_add, Matrix.add_mul, spinFx_eq_smul, spinFz_eq_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    frameRotY_conj_spinJx, frameRotY_conj_quadShiftZ]

/-- Exact conjugation of the full rotating-frame quadratic CDD Hamiltonian under $U_2$:
$U_2^\dagger H^{(1)} U_2 = H_0^{(2)} - \delta\omega_0 F_x$ (carrying the same perturbation sign
flip as Eq. (26)), whereas `frameSwapXZ` yields $+ \delta\omega_0 F_x$. -/
theorem frameRotY_conj_quadCddRwaHamiltonian (ℏ δω₀ ε Ωd : ℝ) :
    frameRotYᴴ * quadCddRwaHamiltonian ℏ δω₀ ε Ωd * frameRotY =
      quadCddDressedH0 ℏ ε Ωd - (δω₀ : ℂ) • spinFx ℏ := by
  unfold quadCddRwaHamiltonian
  rw [Matrix.mul_add, Matrix.add_mul, frameRotY_conj_quadCddRwaH0, spinFz_eq_smul, spinFx_eq_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    frameRotY_conj_spinJz, smul_neg, smul_neg, sub_eq_add_neg]

/-- Under `frameSwapXZ`, the rotating-frame quadratic CDD Hamiltonian transforms exactly to
`quadCddDressedHamiltonian` (`main.tex:871`) with positive perturbation sign. -/
theorem frameSwapXZ_conj_quadCddRwaHamiltonian (ℏ δω₀ ε Ωd : ℝ) :
    frameSwapXZᴴ * quadCddRwaHamiltonian ℏ δω₀ ε Ωd * frameSwapXZ =
      quadCddDressedHamiltonian ℏ δω₀ ε Ωd := by
  have hu : frameSwapXZᴴ * frameSwapXZ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp frameSwapXZ_mem_unitaryGroup
  have hu' : frameSwapXZ * frameSwapXZᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp frameSwapXZ_mem_unitaryGroup
  have hshift : frameSwapXZᴴ * quadShiftZ ℏ ε * frameSwapXZ = quadShiftX ℏ ε := by
    unfold quadShiftZ quadShiftX
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
    have hsq : frameSwapXZᴴ * (spinJz * spinJz) * frameSwapXZ = spinJx * spinJx := by
      calc
        frameSwapXZᴴ * (spinJz * spinJz) * frameSwapXZ
            = (frameSwapXZᴴ * spinJz * frameSwapXZ) * (frameSwapXZᴴ * spinJz * frameSwapXZ) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc frameSwapXZ frameSwapXZᴴ, hu',
                  Matrix.one_mul]
        _ = spinJx * spinJx := by rw [frameSwapXZ_conj_spinJz]
    rw [hsq]
  unfold quadCddRwaHamiltonian quadCddRwaH0 quadCddDressedHamiltonian quadCddDressedH0
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    spinFx_eq_smul, spinFz_eq_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    frameSwapXZ_conj_spinJx, frameSwapXZ_conj_spinJz, hshift]

/-! ### Section IV (Part 3): Clock states, exact diagonalization, and selection rules -/

/-- The three Cartesian clock eigenstates $|x\rangle, |y\rangle, |z\rangle$ of the quadratic
Zeeman CDD zero-order Hamiltonian (`main.tex:880–898`). -/
inductive ClockState : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

namespace ClockState

/-- Equivalence between `ClockState` and `Fin 3`. -/
def equivFin3 : ClockState ≃ Fin 3 where
  toFun
    | x => 0
    | y => 1
    | z => 2
  invFun
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype ClockState := Fintype.ofEquiv (Fin 3) equivFin3.symm

end ClockState

/-- Zero-order eigenfrequencies $\omega_\xi = E_\xi / \hbar$ of the clock states
(Eq. `eq:eigenvalues clock states`, `main.tex:884–886`):
$\omega_x = 0$, $\omega_y = \frac{-\epsilon + \sqrt{\epsilon^2 + 4\Omega_d^2}}{2}$,
$\omega_z = -\frac{\epsilon + \sqrt{\epsilon^2 + 4\Omega_d^2}}{2}$. -/
def clockFreq (ε Ωd : ℝ) : ClockState → ℝ
  | .x => 0
  | .y => (-ε + Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2)) / 2
  | .z => -(ε + Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2)) / 2

/-- Fundamental quadratic identity $\omega_\xi (\omega_\xi + \epsilon) = \Omega_d^2$ satisfied by
both $\omega_y$ and $\omega_z$. -/
theorem clockFreq_quadratic_y (ε Ωd : ℝ) :
    clockFreq ε Ωd .y * (clockFreq ε Ωd .y + ε) = Ωd ^ 2 := by
  unfold clockFreq
  have hsq : Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2) ^ 2 = ε ^ 2 + 4 * Ωd ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Fundamental quadratic identity $\omega_z (\omega_z + \epsilon) = \Omega_d^2$. -/
theorem clockFreq_quadratic_z (ε Ωd : ℝ) :
    clockFreq ε Ωd .z * (clockFreq ε Ωd .z + ε) = Ωd ^ 2 := by
  unfold clockFreq
  have hsq : Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2) ^ 2 = ε ^ 2 + 4 * Ωd ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Vieta product identity $\omega_y \omega_z = -\Omega_d^2$. -/
theorem clockFreq_y_mul_z (ε Ωd : ℝ) :
    clockFreq ε Ωd .y * clockFreq ε Ωd .z = -(Ωd ^ 2) := by
  unfold clockFreq
  have hsq : Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2) ^ 2 = ε ^ 2 + 4 * Ωd ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- Vieta sum identity $\omega_y + \omega_z = -\epsilon$. -/
theorem clockFreq_y_add_z (ε Ωd : ℝ) :
    clockFreq ε Ωd .y + clockFreq ε Ωd .z = -ε := by
  unfold clockFreq; ring

/-- Normalization coefficient $c_{\xi, 1}$ of Eq. (`main.tex:902`), using the exact formula
$\left[2 + \frac{4\omega_\xi^2}{\Omega_d^4}(\omega_\xi + \epsilon)^2 -
\frac{4\omega_\xi}{\Omega_d^2}(\omega_\xi/2 + \epsilon)\right]^{-1/2}$. -/
def clockCoeffPlus (ε Ωd : ℝ) (ξ : ClockState) : ℝ :=
  let ω := clockFreq ε Ωd ξ
  (Real.sqrt (2 + 4 * ω ^ 2 / Ωd ^ 4 * (ω + ε) ^ 2 - 4 * ω / Ωd ^ 2 * (ω / 2 + ε)))⁻¹

/-- Exact clock-state expansion coefficients $c_{\xi, m_F}$
(Eqs. `main.tex:902–905`). -/
def clockCoeff (ε Ωd : ℝ) (ξ : ClockState) : Spin1State → ℝ
  | .plus => clockCoeffPlus ε Ωd ξ
  | .zero => Real.sqrt 2 * clockFreq ε Ωd ξ / Ωd * clockCoeffPlus ε Ωd ξ
  | .minus => -(1 - 2 * clockFreq ε Ωd ξ / Ωd ^ 2 * (clockFreq ε Ωd ξ + ε)) * clockCoeffPlus ε Ωd ξ

/-- Simplification of the radicand in `clockCoeffPlus`: for $\xi = x$ it equals $2$, and for
$\xi \in \{y, z\}$ ($\Omega_d \neq 0$) it equals $2 + 2\omega_\xi^2 / \Omega_d^2$. -/
theorem clockCoeffPlus_radicand {ε Ωd : ℝ} (hΩ : Ωd ≠ 0) (ξ : ClockState) :
    let ω := clockFreq ε Ωd ξ
    2 + 4 * ω ^ 2 / Ωd ^ 4 * (ω + ε) ^ 2 - 4 * ω / Ωd ^ 2 * (ω / 2 + ε) =
      2 + 2 * ω ^ 2 / Ωd ^ 2 := by
  cases ξ with
  | x =>
    simp [clockFreq]
  | y =>
    have hq := clockFreq_quadratic_y ε Ωd
    field_simp [hΩ]
    linear_combination (8 * clockFreq ε Ωd .y * (clockFreq ε Ωd .y + ε)) * hq
  | z =>
    have hq := clockFreq_quadratic_z ε Ωd
    field_simp [hΩ]
    linear_combination (8 * clockFreq ε Ωd .z * (clockFreq ε Ωd .z + ε)) * hq

/-- Closed-form simplification of `clockCoeffPlus ε Ωd ξ` for $\Omega_d \neq 0$:
$c_{\xi, 1} = (2 + 2\omega_\xi^2 / \Omega_d^2)^{-1/2}$. -/
theorem clockCoeffPlus_eq {ε Ωd : ℝ} (hΩ : Ωd ≠ 0) (ξ : ClockState) :
    clockCoeffPlus ε Ωd ξ = (Real.sqrt (2 + 2 * clockFreq ε Ωd ξ ^ 2 / Ωd ^ 2))⁻¹ := by
  unfold clockCoeffPlus
  dsimp only
  rw [clockCoeffPlus_radicand hΩ ξ]

/-- Explicit coefficient values for $|x\rangle$: $c_{x, +1} = 1/\sqrt{2}$, $c_{x, 0} = 0$,
$c_{x, -1} = -1/\sqrt{2}$. -/
theorem clockCoeff_x (ε Ωd : ℝ) :
    clockCoeff ε Ωd .x .plus = (Real.sqrt 2)⁻¹ ∧
    clockCoeff ε Ωd .x .zero = 0 ∧
    clockCoeff ε Ωd .x .minus = -(Real.sqrt 2)⁻¹ := by
  simp [clockCoeff, clockCoeffPlus, clockFreq]

/-- Parity symmetry $c_{\xi, -1} = c_{\xi, +1}$ for $\xi \in \{y, z\}$
whenever $\Omega_d \neq 0$. -/
theorem clockCoeff_minus_eq_plus_of_ne_x {ε Ωd : ℝ} (hΩ : Ωd ≠ 0) {ξ : ClockState}
    (hξ : ξ ≠ .x) :
    clockCoeff ε Ωd ξ .minus = clockCoeff ε Ωd ξ .plus := by
  cases ξ with
  | x => exact (hξ rfl).elim
  | y =>
    unfold clockCoeff
    have hq := clockFreq_quadratic_y ε Ωd
    have hfac : -(1 - 2 * clockFreq ε Ωd .y / Ωd ^ 2 * (clockFreq ε Ωd .y + ε)) = 1 := by
      field_simp [hΩ]
      linarith
    rw [hfac, one_mul]
  | z =>
    unfold clockCoeff
    have hq := clockFreq_quadratic_z ε Ωd
    have hfac : -(1 - 2 * clockFreq ε Ωd .z / Ωd ^ 2 * (clockFreq ε Ωd .z + ε)) = 1 := by
      field_simp [hΩ]
      linarith
    rw [hfac, one_mul]

/-- Explicit bare-basis clock state vector
$|\xi\rangle = c_{\xi, 1} |1, 1\rangle + c_{\xi, 0} |1, 0\rangle + c_{\xi, -1} |1, -1\rangle$
(Eq. `eq:clock eigenstates general expression`, `main.tex:897`). This is the exact eigenbasis of
the pre-$U_2$ Hamiltonian $H_0^{(1)} = \Omega_d F_x + \hbar\epsilon (F_z^2/\hbar^2 - I)$. -/
def clockStateBare (ε Ωd : ℝ) (ξ : ClockState) : EuclideanSpace ℂ Spin1State :=
  WithLp.toLp 2 fun s : Spin1State => (clockCoeff ε Ωd ξ s : ℂ)

/-- Clock state vector in the $U_2$-rotated frame $|\tilde\xi\rangle = U_2^\dagger |\xi\rangle$,
which is the exact eigenbasis of the post-$U_2$ Hamiltonian
$H_0^{(2)} = \Omega_d F_z + \hbar\epsilon (F_x^2/\hbar^2 - I)$ (`main.tex:877`). -/
def clockStateRotated (ε Ωd : ℝ) (ξ : ClockState) : EuclideanSpace ℂ Spin1State :=
  Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotYᴴ (clockStateBare ε Ωd ξ)

/-- **Orthonormality of `clockStateBare`**: for every $\epsilon \in \mathbb{R}$ and
$\Omega_d \neq 0$, the three clock states $\{|x\rangle, |y\rangle, |z\rangle\}$ form an exact
orthonormal basis of `EuclideanSpace ℂ Spin1State`. -/
theorem orthonormal_clockStateBare {ε Ωd : ℝ} (hΩ : Ωd ≠ 0) :
    Orthonormal ℂ (clockStateBare ε Ωd) := by
  rw [orthonormal_iff_ite]
  intro ξ₁ ξ₂
  have hinner : ⟪clockStateBare ε Ωd ξ₁, clockStateBare ε Ωd ξ₂⟫_ℂ =
      ((clockCoeff ε Ωd ξ₁ .plus * clockCoeff ε Ωd ξ₂ .plus +
        clockCoeff ε Ωd ξ₁ .zero * clockCoeff ε Ωd ξ₂ .zero +
        clockCoeff ε Ωd ξ₁ .minus * clockCoeff ε Ωd ξ₂ .minus : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Spin1State.sum_univ]
    simp only [clockStateBare, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hinner]
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ∀ ξ : ClockState,
      clockCoeff ε Ωd ξ .plus ^ 2 + clockCoeff ε Ωd ξ .zero ^ 2 +
        clockCoeff ε Ωd ξ .minus ^ 2 = 1 := by
    intro ξ
    have hden_pos : 0 < 2 + 2 * clockFreq ε Ωd ξ ^ 2 / Ωd ^ 2 := by positivity
    have hcplus_sq : clockCoeffPlus ε Ωd ξ ^ 2 = (2 + 2 * clockFreq ε Ωd ξ ^ 2 / Ωd ^ 2)⁻¹ := by
      rw [clockCoeffPlus_eq hΩ ξ, inv_pow, Real.sq_sqrt hden_pos.le]
    cases ξ with
    | x =>
      rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
      rw [hp, hz, hm, zero_pow two_ne_zero, neg_sq, inv_pow, hsq2]
      norm_num
    | y =>
      rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
      have h0 : clockCoeff ε Ωd .y .zero ^ 2 =
          (2 * clockFreq ε Ωd .y ^ 2 / Ωd ^ 2) * clockCoeffPlus ε Ωd .y ^ 2 := by
        unfold clockCoeff
        rw [mul_pow, div_pow, mul_pow, hsq2]
      rw [h0]
      change clockCoeffPlus ε Ωd .y ^ 2 +
          2 * clockFreq ε Ωd .y ^ 2 / Ωd ^ 2 * clockCoeffPlus ε Ωd .y ^ 2 +
          clockCoeffPlus ε Ωd .y ^ 2 = 1
      have hcomb : clockCoeffPlus ε Ωd .y ^ 2 +
          2 * clockFreq ε Ωd .y ^ 2 / Ωd ^ 2 * clockCoeffPlus ε Ωd .y ^ 2 +
          clockCoeffPlus ε Ωd .y ^ 2 =
          (2 + 2 * clockFreq ε Ωd .y ^ 2 / Ωd ^ 2) * clockCoeffPlus ε Ωd .y ^ 2 := by ring
      rw [hcomb, hcplus_sq, mul_inv_cancel₀ hden_pos.ne']
    | z =>
      rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
      have h0 : clockCoeff ε Ωd .z .zero ^ 2 =
          (2 * clockFreq ε Ωd .z ^ 2 / Ωd ^ 2) * clockCoeffPlus ε Ωd .z ^ 2 := by
        unfold clockCoeff
        rw [mul_pow, div_pow, mul_pow, hsq2]
      rw [h0]
      change clockCoeffPlus ε Ωd .z ^ 2 +
          2 * clockFreq ε Ωd .z ^ 2 / Ωd ^ 2 * clockCoeffPlus ε Ωd .z ^ 2 +
          clockCoeffPlus ε Ωd .z ^ 2 = 1
      have hcomb : clockCoeffPlus ε Ωd .z ^ 2 +
          2 * clockFreq ε Ωd .z ^ 2 / Ωd ^ 2 * clockCoeffPlus ε Ωd .z ^ 2 +
          clockCoeffPlus ε Ωd .z ^ 2 =
          (2 + 2 * clockFreq ε Ωd .z ^ 2 / Ωd ^ 2) * clockCoeffPlus ε Ωd .z ^ 2 := by ring
      rw [hcomb, hcplus_sq, mul_inv_cancel₀ hden_pos.ne']
  cases ξ₁ <;> cases ξ₂
  · simp only [↓reduceIte, ← sq, hnorm_sq .x, Complex.ofReal_one]
  · simp only [reduceCtorEq, ↓reduceIte]
    rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
    rw [hp, hz, hm, clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    push_cast; ring
  · simp only [reduceCtorEq, ↓reduceIte]
    rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
    rw [hp, hz, hm, clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    push_cast; ring
  · simp only [reduceCtorEq, ↓reduceIte]
    rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
    rw [hp, hz, hm, clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    push_cast; ring
  · simp only [↓reduceIte, ← sq, hnorm_sq .y, Complex.ofReal_one]
  · simp only [reduceCtorEq, ↓reduceIte]
    rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide),
      clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    have hyz : clockCoeff ε Ωd .y .plus * clockCoeff ε Ωd .z .plus +
        clockCoeff ε Ωd .y .zero * clockCoeff ε Ωd .z .zero +
        clockCoeff ε Ωd .y .plus * clockCoeff ε Ωd .z .plus = 0 := by
      unfold clockCoeff
      have hprod := clockFreq_y_mul_z ε Ωd
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hmid : (Real.sqrt 2 * clockFreq ε Ωd .y / Ωd * clockCoeffPlus ε Ωd .y) *
          (Real.sqrt 2 * clockFreq ε Ωd .z / Ωd * clockCoeffPlus ε Ωd .z) =
          (2 * (clockFreq ε Ωd .y * clockFreq ε Ωd .z) / Ωd ^ 2) *
            (clockCoeffPlus ε Ωd .y * clockCoeffPlus ε Ωd .z) := by
        have hstep : Real.sqrt 2 * clockFreq ε Ωd .y / Ωd * clockCoeffPlus ε Ωd .y *
            (Real.sqrt 2 * clockFreq ε Ωd .z / Ωd * clockCoeffPlus ε Ωd .z) =
            (Real.sqrt 2 * Real.sqrt 2) * (clockFreq ε Ωd .y * clockFreq ε Ωd .z) / Ωd ^ 2 *
              (clockCoeffPlus ε Ωd .y * clockCoeffPlus ε Ωd .z) := by ring
        rw [hstep, h2]
      rw [hmid, hprod]
      field_simp [hΩ]
      ring
    rw [hyz, Complex.ofReal_zero]
  · simp only [reduceCtorEq, ↓reduceIte]
    rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
    rw [hp, hz, hm, clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    push_cast; ring
  · simp only [reduceCtorEq, ↓reduceIte]
    rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide),
      clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    have hzy : clockCoeff ε Ωd .z .plus * clockCoeff ε Ωd .y .plus +
        clockCoeff ε Ωd .z .zero * clockCoeff ε Ωd .y .zero +
        clockCoeff ε Ωd .z .plus * clockCoeff ε Ωd .y .plus = 0 := by
      unfold clockCoeff
      have hprod := clockFreq_y_mul_z ε Ωd
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hmid : (Real.sqrt 2 * clockFreq ε Ωd .z / Ωd * clockCoeffPlus ε Ωd .z) *
          (Real.sqrt 2 * clockFreq ε Ωd .y / Ωd * clockCoeffPlus ε Ωd .y) =
          (2 * (clockFreq ε Ωd .y * clockFreq ε Ωd .z) / Ωd ^ 2) *
            (clockCoeffPlus ε Ωd .z * clockCoeffPlus ε Ωd .y) := by
        have hstep : Real.sqrt 2 * clockFreq ε Ωd .z / Ωd * clockCoeffPlus ε Ωd .z *
            (Real.sqrt 2 * clockFreq ε Ωd .y / Ωd * clockCoeffPlus ε Ωd .y) =
            (Real.sqrt 2 * Real.sqrt 2) * (clockFreq ε Ωd .y * clockFreq ε Ωd .z) / Ωd ^ 2 *
              (clockCoeffPlus ε Ωd .z * clockCoeffPlus ε Ωd .y) := by ring
        rw [hstep, h2]
      rw [hmid, hprod]
      field_simp [hΩ]
      ring
    rw [hzy, Complex.ofReal_zero]
  · simp only [↓reduceIte, ← sq, hnorm_sq .z, Complex.ofReal_one]

/-- Unitary `frameRotYᴴ` preserves inner products in `EuclideanSpace ℂ Spin1State`. -/
theorem inner_clockStateRotated (ε Ωd : ℝ) (ξ₁ ξ₂ : ClockState) :
    ⟪clockStateRotated ε Ωd ξ₁, clockStateRotated ε Ωd ξ₂⟫_ℂ =
      ⟪clockStateBare ε Ωd ξ₁, clockStateBare ε Ωd ξ₂⟫_ℂ := by
  unfold clockStateRotated
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_conjTranspose]
  have hmul : Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotY
      (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotYᴴ (clockStateBare ε Ωd ξ₂)) =
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (frameRotY * frameRotYᴴ)
        (clockStateBare ε Ωd ξ₂) := by
    rw [map_mul]; rfl
  have hu : frameRotY * frameRotYᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp frameRotY_mem_unitaryGroup
  rw [hmul, hu, map_one, one_apply_eq_self]

/-- **Orthonormality of `clockStateRotated`**: for $\Omega_d \neq 0$, $\{|\tilde x\rangle,
|\tilde y\rangle, |\tilde z\rangle\}$ is an exact orthonormal basis of
`EuclideanSpace ℂ Spin1State`. -/
theorem orthonormal_clockStateRotated {ε Ωd : ℝ} (hΩ : Ωd ≠ 0) :
    Orthonormal ℂ (clockStateRotated ε Ωd) := by
  rw [orthonormal_iff_ite]
  intro ξ₁ ξ₂
  rw [inner_clockStateRotated]
  exact orthonormal_iff_ite.mp (orthonormal_clockStateBare hΩ) ξ₁ ξ₂

/-- **Exact eigenvector theorem for `clockStateBare`**: for all $\hbar, \epsilon \in \mathbb{R}$,
$\Omega_d \neq 0$, and $\xi \in \{x, y, z\}$,
$H_0^{(1)} |\xi\rangle = \hbar \omega_\xi |\xi\rangle$. -/
theorem clockStateBare_eigenvector (ℏ ε : ℝ) {Ωd : ℝ} (hΩ : Ωd ≠ 0) (ξ : ClockState) :
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (quadCddRwaH0 ℏ ε Ωd)
      (clockStateBare ε Ωd ξ) =
      ((ℏ * clockFreq ε Ωd ξ : ℝ) : ℂ) • clockStateBare ε Ωd ξ := by
  ext i
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul, Spin1State.sum_univ]
  simp only [quadCddRwaH0, Matrix.add_apply, Matrix.smul_apply, spinFx_apply, spinJx_apply,
    quadShiftZ_eq_diagonal, Matrix.diagonal_apply, clockStateBare, smul_eq_mul]
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hΩC : (Ωd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  cases ξ with
  | x =>
    rcases clockCoeff_x ε Ωd with ⟨hp, hz, hm⟩
    cases i <;> simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus,
      reduceCtorEq, ↓reduceIte, hp, hz, hm, clockFreq] <;> push_cast <;> ring
  | y =>
    have hm := clockCoeff_minus_eq_plus_of_ne_x (ε := ε) hΩ (by decide : ClockState.y ≠ .x)
    have hqC : (clockFreq ε Ωd .y : ℂ) * ((clockFreq ε Ωd .y : ℂ) + (ε : ℂ)) = (Ωd : ℂ) ^ 2 := by
      exact_mod_cast clockFreq_quadratic_y ε Ωd
    cases i with
    | plus =>
      simp only [Spin1State.mF_plus, ↓reduceIte, reduceCtorEq]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      ring
    | zero =>
      simp only [Spin1State.mF_zero, ↓reduceIte, reduceCtorEq, hm]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      linear_combination -(2 * (ℏ : ℂ) * (clockCoeffPlus ε Ωd .y : ℂ)) * hqC -
        ((ℏ : ℂ) * (clockCoeffPlus ε Ωd .y : ℂ) * (clockFreq ε Ωd .y : ℂ) *
          ((clockFreq ε Ωd .y : ℂ) + (ε : ℂ))) * hsq2
    | minus =>
      simp only [Spin1State.mF_minus, ↓reduceIte, reduceCtorEq, hm]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      ring
  | z =>
    have hm := clockCoeff_minus_eq_plus_of_ne_x (ε := ε) hΩ (by decide : ClockState.z ≠ .x)
    have hqC : (clockFreq ε Ωd .z : ℂ) * ((clockFreq ε Ωd .z : ℂ) + (ε : ℂ)) = (Ωd : ℂ) ^ 2 := by
      exact_mod_cast clockFreq_quadratic_z ε Ωd
    cases i with
    | plus =>
      simp only [Spin1State.mF_plus, ↓reduceIte, reduceCtorEq]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      ring
    | zero =>
      simp only [Spin1State.mF_zero, ↓reduceIte, reduceCtorEq, hm]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      linear_combination -(2 * (ℏ : ℂ) * (clockCoeffPlus ε Ωd .z : ℂ)) * hqC -
        ((ℏ : ℂ) * (clockCoeffPlus ε Ωd .z : ℂ) * (clockFreq ε Ωd .z : ℂ) *
          ((clockFreq ε Ωd .z : ℂ) + (ε : ℂ))) * hsq2
    | minus =>
      simp only [Spin1State.mF_minus, ↓reduceIte, reduceCtorEq, hm]
      unfold clockCoeff
      push_cast
      field_simp [hsq2_ne, hΩC]
      ring

/-- **Exact eigenvector theorem for `clockStateRotated`**: for all $\hbar, \epsilon \in \mathbb{R}$,
$\Omega_d \neq 0$, and $\xi \in \{x, y, z\}$,
$H_0^{(2)} |\tilde\xi\rangle = \hbar \omega_\xi |\tilde\xi\rangle$,
where $H_0^{(2)} = \Omega_d F_z + \hbar\epsilon (F_x^2 / \hbar^2 - I)$ (`main.tex:877`). -/
theorem clockStateRotated_eigenvector (ℏ ε : ℝ) {Ωd : ℝ} (hΩ : Ωd ≠ 0) (ξ : ClockState) :
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (quadCddDressedH0 ℏ ε Ωd)
      (clockStateRotated ε Ωd ξ) =
      ((ℏ * clockFreq ε Ωd ξ : ℝ) : ℂ) • clockStateRotated ε Ωd ξ := by
  rw [← frameRotY_conj_quadCddRwaH0 ℏ ε Ωd]
  unfold clockStateRotated
  have hmul :
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          (frameRotYᴴ * quadCddRwaH0 ℏ ε Ωd * frameRotY)
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotYᴴ (clockStateBare ε Ωd ξ)) =
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotYᴴ
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (quadCddRwaH0 ℏ ε Ωd)
            (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (frameRotY * frameRotYᴴ)
              (clockStateBare ε Ωd ξ))) := by
    simp only [map_mul]; rfl
  have hu : frameRotY * frameRotYᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp frameRotY_mem_unitaryGroup
  rw [hmul, hu, map_one, one_apply_eq_self, clockStateBare_eigenvector ℏ ε hΩ ξ, map_smul]

/-- Counterexample documenting the basis-frame convention of
Eq. (`eq:clock eigenstates general expression`, `main.tex:897`): at $\hbar = 1$, $\epsilon = 0$,
$\Omega_d = 1$, the bare-$F_z$-basis state `clockStateBare 0 1 .x` $= (|1, +1\rangle -
|1, -1\rangle)/\sqrt{2}$ is NOT an eigenvector of $H_0^{(2)} = \Omega_d F_z +
\hbar\epsilon (F_x^2/\hbar^2 - I)$ (`main.tex:877`) with eigenvalue $\omega_x = 0$; rather, it is
an eigenvector of the pre-$U_2$ Hamiltonian $H_0^{(1)}$, and its $U_2^\dagger$-image
`clockStateRotated 0 1 .x` is the exact eigenvector of $H_0^{(2)}$. -/
theorem clockStateBare_not_eigenvector_postRotY :
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (quadCddDressedH0 1 0 1)
      (clockStateBare 0 1 .x) ≠
      ((1 * clockFreq 0 1 .x : ℝ) : ℂ) • clockStateBare 0 1 .x := by
  intro h
  have hplus := congr_fun (congrArg WithLp.ofLp h) .plus
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul, Spin1State.sum_univ] at hplus
  rcases clockCoeff_x 0 1 with ⟨hp, hz, hm⟩
  simp only [quadCddDressedH0, quadShiftX, Matrix.add_apply, Matrix.smul_apply, spinFz_apply,
    spinJz_apply, clockStateBare, clockFreq, smul_eq_mul, hp, hz, hm, Spin1State.mF_plus,
    reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero, Complex.ofReal_zero,
    Complex.ofReal_one, one_mul] at hplus
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact hne hplus

/-- Unitary equivalence of perturbation matrix elements between the rotating and $U_2$-rotated
clock bases: $\langle \tilde\xi', (-F_x) \tilde\xi \rangle = \langle \xi', F_z \xi \rangle$, and
hence $|\langle \tilde\xi', F_x \tilde\xi \rangle| = |\langle \xi', F_z \xi \rangle|$. -/
theorem clock_matrixElement_rotated_eq_bare (ℏ ε Ωd : ℝ) (ξ' ξ : ClockState) :
    ⟪clockStateRotated ε Ωd ξ',
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
          (clockStateRotated ε Ωd ξ)⟫_ℂ =
      -⟪clockStateBare ε Ωd ξ',
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFz ℏ)
          (clockStateBare ε Ωd ξ)⟫_ℂ := by
  unfold clockStateRotated
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_conjTranspose]
  have hmul :
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotY
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
            (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) frameRotYᴴ
              (clockStateBare ε Ωd ξ))) =
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          (frameRotY * spinFx ℏ * frameRotYᴴ) (clockStateBare ε Ωd ξ) := by
    simp only [map_mul]; rfl
  have hconj : frameRotY * spinFx ℏ * frameRotYᴴ = -spinFz ℏ := by
    have h1 : frameRotYᴴ * spinFz ℏ * frameRotY = -spinFx ℏ := by
      rw [spinFz_eq_smul, spinFx_eq_smul, Matrix.mul_smul, Matrix.smul_mul,
        frameRotY_conj_spinJz, smul_neg]
    have hu : frameRotY * frameRotYᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp frameRotY_mem_unitaryGroup
    calc
      frameRotY * spinFx ℏ * frameRotYᴴ
          = -(frameRotY * (-spinFx ℏ) * frameRotYᴴ) := by simp
      _ = -(frameRotY * (frameRotYᴴ * spinFz ℏ * frameRotY) * frameRotYᴴ) := by rw [h1]
      _ = -((frameRotY * frameRotYᴴ) * spinFz ℏ * (frameRotY * frameRotYᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = -spinFz ℏ := by rw [hu, Matrix.one_mul, Matrix.mul_one]
  rw [hmul, hconj, map_neg, neg_apply, inner_neg_right]

/-- Exact formula for bare-basis $F_z$ matrix elements between clock states:
$\langle \xi', F_z \xi \rangle = \hbar (c_{\xi', +1} c_{\xi, +1} - c_{\xi', -1} c_{\xi, -1})$. -/
theorem clock_bare_spinFz_inner (ℏ ε Ωd : ℝ) (ξ' ξ : ClockState) :
    ⟪clockStateBare ε Ωd ξ',
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFz ℏ)
          (clockStateBare ε Ωd ξ)⟫_ℂ =
      ((ℏ * (clockCoeff ε Ωd ξ' .plus * clockCoeff ε Ωd ξ .plus -
        clockCoeff ε Ωd ξ' .minus * clockCoeff ε Ωd ξ .minus) : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Spin1State.sum_univ]
  simp only [Matrix.toEuclideanCLM_apply_apply, clockStateBare, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Spin1State.sum_univ, spinFz_apply, spinJz_apply,
    Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte]
  push_cast; ring

/-- **First-order noise immunity of clock states**: for every $\xi \in \{x, y, z\}$ and
$\Omega_d \neq 0$, the diagonal matrix element of the magnetic noise operator vanishes identically:
$\langle \tilde\xi | F_x | \tilde\xi \rangle = 0$. -/
theorem clockState_firstOrder_immune (ℏ ε : ℝ) {Ωd : ℝ} (hΩ : Ωd ≠ 0) (ξ : ClockState) :
    ⟪clockStateRotated ε Ωd ξ,
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
          (clockStateRotated ε Ωd ξ)⟫_ℂ = 0 := by
  rw [clock_matrixElement_rotated_eq_bare, clock_bare_spinFz_inner]
  cases ξ with
  | x =>
    rcases clockCoeff_x ε Ωd with ⟨hp, _, hm⟩
    rw [hp, hm]; push_cast; ring
  | y =>
    rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    simp
  | z =>
    rw [clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    simp

/-- **Selection rule between $|y\rangle$ and $|z\rangle$**: for $\Omega_d \neq 0$,
$\langle \tilde y | F_x | \tilde z \rangle = 0$ and
$\langle \tilde z | F_x | \tilde y \rangle = 0$, so first-order magnetic noise drives transitions
only between $|x\rangle$ and $\{|y\rangle, |z\rangle\}$. -/
theorem clockState_yz_selection_rule (ℏ ε : ℝ) {Ωd : ℝ} (hΩ : Ωd ≠ 0) :
    ⟪clockStateRotated ε Ωd .y,
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
          (clockStateRotated ε Ωd .z)⟫_ℂ = 0 ∧
    ⟪clockStateRotated ε Ωd .z,
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
          (clockStateRotated ε Ωd .y)⟫_ℂ = 0 := by
  constructor <;>
  · rw [clock_matrixElement_rotated_eq_bare, clock_bare_spinFz_inner,
      clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide),
      clockCoeff_minus_eq_plus_of_ne_x hΩ (by decide)]
    simp

/-- Exact coupling strength for the allowed transitions $|x\rangle \leftrightarrow |\xi\rangle$
($\xi \in \{y, z\}$): $\|\langle \tilde x | F_x | \tilde\xi \rangle\|^2 = 2\hbar^2 c_{\xi, 1}^2$. -/
theorem clockState_x_coupling_normSq (ℏ ε : ℝ) {Ωd : ℝ} (hΩ : Ωd ≠ 0) {ξ : ClockState}
    (hξ : ξ ≠ .x) :
    ‖⟪clockStateRotated ε Ωd .x,
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
          (clockStateRotated ε Ωd ξ)⟫_ℂ‖ ^ 2 =
      2 * ℏ ^ 2 * clockCoeffPlus ε Ωd ξ ^ 2 := by
  rw [clock_matrixElement_rotated_eq_bare, norm_neg, clock_bare_spinFz_inner,
    clockCoeff_minus_eq_plus_of_ne_x hΩ hξ]
  rcases clockCoeff_x ε Ωd with ⟨hp, _, hm⟩
  rw [hp, hm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac : (Real.sqrt 2)⁻¹ * clockCoeff ε Ωd ξ .plus -
      -(Real.sqrt 2)⁻¹ * clockCoeff ε Ωd ξ .plus =
      Real.sqrt 2 * clockCoeffPlus ε Ωd ξ := by
    have hinv : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hne]
      linarith [hsq2]
    change (Real.sqrt 2)⁻¹ * clockCoeffPlus ε Ωd ξ -
        -(Real.sqrt 2)⁻¹ * clockCoeffPlus ε Ωd ξ = _
    linarith [congrArg (fun a => a * clockCoeffPlus ε Ωd ξ) hinv]
  rw [hfac, mul_pow, mul_pow, hsq2]
  ring

/-! ### Section IV (Part 4): Quadratic-Zeeman transition probability and frequency asymmetry -/

/-- **Eq. (`eq:PopulationTransferNoisyQuadratic`, `main.tex:912`)**: exact first-order transition
probability between clock states $|\tilde\xi\rangle$ and $|\tilde\xi'\rangle$ under
$H_0^{(2)} = \Omega_d F_z + \hbar\epsilon (F_x^2 / \hbar^2 - I)$ and
$W(t) = \sigma \delta\omega_0(t) F_x$ ($\sigma \in \{+1, -1\}$):
$P^{(1)}_{\xi, \xi'}(t) = \frac{|\langle \tilde\xi' | F_x | \tilde\xi \rangle|^2}{\hbar^2}
\left|\int_0^t \delta\omega_0(s) e^{i(\omega_{\xi'} - \omega_\xi) s}\,ds\right|^2$. -/
theorem quadCdd_firstOrderTransitionProb {ℏ ε Ωd σ : ℝ} (hℏ : ℏ ≠ 0) (hσ : |σ| = 1)
    (δω : ℝ → ℝ) (ξ ξ' : ClockState) (t : ℝ) :
    firstOrderTransitionProb ℏ (ℏ * clockFreq ε Ωd ξ) (ℏ * clockFreq ε Ωd ξ')
      (clockStateRotated ε Ωd ξ) (clockStateRotated ε Ωd ξ')
      (fun s => ((σ * δω s : ℝ) : ℂ) • spinFx ℏ) t =
      (‖⟪clockStateRotated ε Ωd ξ',
          Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
            (clockStateRotated ε Ωd ξ)⟫_ℂ‖ ^ 2 / ℏ ^ 2) *
        ‖modulatedPhase δω (clockFreq ε Ωd ξ' - clockFreq ε Ωd ξ) t‖ ^ 2 := by
  rw [firstOrderTransitionProb_eq]
  have hinner : ∀ s : ℝ,
      ⟪clockStateRotated ε Ωd ξ',
          Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
            (((σ * δω s : ℝ) : ℂ) • spinFx ℏ) (clockStateRotated ε Ωd ξ)⟫_ℂ =
        (σ : ℂ) *
          ⟪clockStateRotated ε Ωd ξ',
            Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
              (clockStateRotated ε Ωd ξ)⟫_ℂ *
          (δω s : ℂ) := by
    intro s
    rw [map_smul, smul_apply, inner_smul_right]
    push_cast; ring
  have hexp : ∀ s : ℝ,
      Complex.I * (((ℏ * clockFreq ε Ωd ξ' - ℏ * clockFreq ε Ωd ξ : ℝ) : ℂ)) * (s : ℂ) / (ℏ : ℂ) =
        Complex.I * (((clockFreq ε Ωd ξ' - clockFreq ε Ωd ξ : ℝ) : ℂ)) * (s : ℂ) := by
    intro s
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    push_cast; field_simp [hℏC]
  simp_rw [hinner, hexp]
  have hpull :
      (∫ s in (0 : ℝ)..t,
          (σ : ℂ) *
            ⟪clockStateRotated ε Ωd ξ',
              Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
                (clockStateRotated ε Ωd ξ)⟫_ℂ *
            (δω s : ℂ) *
            Complex.exp (Complex.I * ((clockFreq ε Ωd ξ' - clockFreq ε Ωd ξ : ℝ) : ℂ) * (s : ℂ))) =
        ((σ : ℂ) *
            ⟪clockStateRotated ε Ωd ξ',
              Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (spinFx ℏ)
                (clockStateRotated ε Ωd ξ)⟫_ℂ) *
          modulatedPhase δω (clockFreq ε Ωd ξ' - clockFreq ε Ωd ξ) t := by
    rw [modulatedPhase_eq_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hpull, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul, mul_pow]
  ring

/-- **Asymmetry of clock-state transition frequencies and spectral rates** (`main.tex:924–928`):
whenever $\epsilon \neq 0$ and $\Omega_d \neq 0$, the transition frequencies $|\omega_y - \omega_x|$
and $|\omega_z - \omega_x|$ are strictly unequal; for $\epsilon > 0$,
$0 < \omega_y - \omega_x < \omega_x - \omega_z$ and consequently the Ornstein–Uhlenbeck noise
spectrum satisfies $S_{\mathrm{OU}}(\omega_y - \omega_x) > S_{\mathrm{OU}}(\omega_z - \omega_x)$.
-/
theorem quadCdd_unequal_transition_spectra {ε Ωd σSq α : ℝ} (hε : 0 < ε) (hΩ : Ωd ≠ 0)
    (hσ : 0 < σSq) (hα : 0 < α) :
    0 < clockFreq ε Ωd .y - clockFreq ε Ωd .x ∧
    clockFreq ε Ωd .y - clockFreq ε Ωd .x < clockFreq ε Ωd .x - clockFreq ε Ωd .z ∧
    ouSpectrum σSq α (clockFreq ε Ωd .z - clockFreq ε Ωd .x) <
      ouSpectrum σSq α (clockFreq ε Ωd .y - clockFreq ε Ωd .x) := by
  have hrad_gt : ε < Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2) := by
    have hΩ2 : 0 < Ωd ^ 2 := sq_pos_of_ne_zero hΩ
    have hlt : ε ^ 2 < ε ^ 2 + 4 * Ωd ^ 2 := by linarith
    calc
      ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ < Real.sqrt (ε ^ 2 + 4 * Ωd ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg ε) hlt
  have h1 : 0 < clockFreq ε Ωd .y - clockFreq ε Ωd .x := by
    unfold clockFreq; linarith
  have h2 : clockFreq ε Ωd .y - clockFreq ε Ωd .x < clockFreq ε Ωd .x - clockFreq ε Ωd .z := by
    unfold clockFreq; linarith
  refine ⟨h1, h2, ?_⟩
  simp only [ouSpectrum_eq_div]
  have hnum : 0 < α * σSq := mul_pos hα hσ
  have hden_y : 0 < Real.pi * (α ^ 2 + (clockFreq ε Ωd .y - clockFreq ε Ωd .x) ^ 2) := by
    positivity
  have hsq_lt : (clockFreq ε Ωd .y - clockFreq ε Ωd .x) ^ 2 <
      (clockFreq ε Ωd .z - clockFreq ε Ωd .x) ^ 2 := by
    have hneg :
        clockFreq ε Ωd .z - clockFreq ε Ωd .x = -(clockFreq ε Ωd .x - clockFreq ε Ωd .z) := by
      ring
    rw [hneg, neg_sq]
    nlinarith
  have hden_lt : Real.pi * (α ^ 2 + (clockFreq ε Ωd .y - clockFreq ε Ωd .x) ^ 2) <
      Real.pi * (α ^ 2 + (clockFreq ε Ωd .z - clockFreq ε Ωd .x) ^ 2) :=
    mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  exact div_lt_div_of_pos_left hnum hden_y hden_lt

end Papers.arxiv_2311_08508
