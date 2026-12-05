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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_08508.Spin1Algebra

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# Spectral Dephasing and Wiener–Khinchin Theory in a Zeeman Multiplet

This module formalizes Section II.A of Gomez Llorente, Gomez-Ojeda, and Plata,
*Decoherence reduction via continuous dynamical decoupling: Analytical study of the role of the
noise spectrum* (`arXiv:2311.08508`).

## Main definitions

* `Papers.arxiv_2311_08508.integratedPhase`: the non-stationary integrated phase
  $\zeta(t) = \int_0^t \delta\omega_0(t')\,dt'$ (Eq. (4)).
* `Papers.arxiv_2311_08508.dephasingUnitary`, `dephasingState`, `reducedDensityMatrix`:
  single-trajectory unitary evolution (Eq. (3)) and noise-averaged reduced density matrix
  (Eq. (6)), using `Cslib.Quantum.IsDensityMatrix` and `Cslib.Quantum.pureState`.
* `Papers.arxiv_2311_08508.staticGaussianDecayTime`, `longTimeDecayTime`: characteristic $1/e$
  dephasing times $\tau_d$ in the slow-noise and short-correlation-time limits.
* `Papers.arxiv_2311_08508.spectralDensityC`, `spectralDensity`, `autocorrFromSpectrum`:
  the Wiener–Khinchin Fourier transform pair relating autocorrelation $G(\tau)$ and spectrum
  $S(\omega)$ (Eqs. (10)–(11)).

## Main results

* Single-trajectory Schrödinger evolution, diagonal population invariance, density-matrix
  preservation (`Cslib.Quantum.IsDensityMatrix`), and a counterexample documenting the sign flip
  in Eq. (5) (`main.tex:274`).
* Static Gaussian decay (Eq. (8)) and $1/e$ scaling time $\tau_d$.
* Exact Wiener–Khinchin Fourier inversion, triangle-kernel and Fejér-kernel spectral variance
  formulas (Eq. (12)), and the rigorous long-time Fejér asymptotic theorem
  $\lim_{t\to\infty} \langle \zeta(t)^2 \rangle / t = 2\pi S(0)$ (Eq. (13)), including the
  frequency-shifted version used for Fermi's Golden Rule in Section III.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexOrder FourierTransform NNReal

namespace Papers.arxiv_2311_08508

/-! ### Section II.A: Unitary dephasing trajectories and noise-averaged reduced density matrix -/

/-- The non-stationary integrated phase $\zeta(t) = \int_0^t \delta\omega_0(t')\,dt'$
(Eq. (4) / `eq:FirstNonstatStochVariable` of `arXiv:2311.08508`). -/
def integratedPhase (δω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, δω s

/-- At $t = 0$, the integrated phase vanishes: $\zeta(0) = 0$. -/
@[simp] theorem integratedPhase_zero (δω : ℝ → ℝ) : integratedPhase δω 0 = 0 := by
  simp [integratedPhase]

/-- Fundamental Theorem of Calculus for `integratedPhase`: for continuous $\delta\omega_0$,
$\frac{d}{dt} \zeta(t) = \delta\omega_0(t)$. -/
theorem hasDerivAt_integratedPhase {δω : ℝ → ℝ} (hδω : Continuous δω) (t : ℝ) :
    HasDerivAt (integratedPhase δω) (δω t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hδω.intervalIntegrable 0 t) (hδω.stronglyMeasurableAtFilter _ _) hδω.continuousAt

/-- The rotating-frame dephasing unitary operator $e^{-i \zeta F_z / \hbar} = e^{-i \zeta J_z}$
(Eq. (3) of `arXiv:2311.08508`). -/
def dephasingUnitary (ζ : ℝ) : Matrix Spin1State Spin1State ℂ :=
  rotFrameZ 1 ζ

/-- Explicit diagonal entries of `dephasingUnitary`. -/
theorem dephasingUnitary_eq_diagonal (ζ : ℝ) :
    dephasingUnitary ζ =
      Matrix.diagonal fun s : Spin1State =>
        Complex.exp (-(Complex.I * (ζ : ℂ) * (s.mF : ℂ))) := by
  unfold dephasingUnitary
  rw [rotFrameZ_eq_diagonal]
  congr 1; funext s; congr 1
  rw [Complex.ofReal_one]
  ring

/-- `dephasingUnitary ζ` is unitary. -/
theorem dephasingUnitary_mem_unitaryGroup (ζ : ℝ) :
    dephasingUnitary ζ ∈ Matrix.unitaryGroup Spin1State ℂ :=
  rotFrameZ_mem_unitaryGroup 1 ζ

/-- Single-trajectory state vector $|\psi(t)\rangle = e^{-i \zeta(t) F_z / \hbar} |\psi(0)\rangle$
in the rotating frame (Eq. (3) of `arXiv:2311.08508`). -/
def dephasingState (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℂ Spin1State :=
  Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (dephasingUnitary (integratedPhase δω t)) ψ₀

/-- At $t = 0$, the evolved trajectory equals the initial state $|\psi(0)\rangle$. -/
theorem dephasingState_zero (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) :
    dephasingState ψ₀ δω 0 = ψ₀ := by
  ext i
  simp only [dephasingState, integratedPhase, intervalIntegral.integral_same,
    Matrix.toEuclideanCLM_apply_apply, dephasingUnitary_eq_diagonal, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_zero,
    mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]

/-- The trajectory $|\psi(t)\rangle = e^{-i\zeta(t) F_z/\hbar}|\psi(0)\rangle$ solves the exact
rotating-frame Schrödinger equation $i\hbar \dot{\psi}(t) = \delta\omega_0(t) F_z \psi(t)$ for any
continuous frequency fluctuation $\delta\omega_0$ and $\hbar \neq 0$. -/
theorem hasDerivAt_dephasingState (ℏ : ℝ) (hℏ : ℏ ≠ 0) (ψ₀ : EuclideanSpace ℂ Spin1State)
    {δω : ℝ → ℝ} (hδω : Continuous δω) (t : ℝ) :
    HasDerivAt (dephasingState ψ₀ δω)
      ((-(Complex.I / (ℏ : ℂ))) •
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          (((δω t : ℝ) : ℂ) • spinFz ℏ) (dephasingState ψ₀ δω t)) t := by
  rw [hasDerivAt_euclideanSpace_iff]
  intro i
  have hcoord : ∀ s, (dephasingState ψ₀ δω s).ofLp i =
      Complex.exp (-(Complex.I * (i.mF : ℂ)) * (integratedPhase δω s : ℂ)) * ψ₀.ofLp i := by
    intro s
    rw [dephasingState, Matrix.toEuclideanCLM_apply_apply, dephasingUnitary_eq_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    congr 2; ring
  simp_rw [hcoord]
  have hζ : HasDerivAt (integratedPhase δω) (δω t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hδω.intervalIntegrable 0 t) (hδω.stronglyMeasurableAtFilter _ _) hδω.continuousAt
  have hζC : HasDerivAt (fun s : ℝ => (integratedPhase δω s : ℂ)) (δω t : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hζ
  have hexp : HasDerivAt
      (fun s : ℝ => Complex.exp (-(Complex.I * (i.mF : ℂ)) * (integratedPhase δω s : ℂ)))
      (Complex.exp (-(Complex.I * (i.mF : ℂ)) * (integratedPhase δω t : ℂ)) *
        (-(Complex.I * (i.mF : ℂ)) * (δω t : ℂ))) t :=
    (hζC.const_mul _).cexp
  convert hexp.mul_const (ψ₀.ofLp i) using 1
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply]
  have hrow :
      ∑ j : Spin1State, (((δω t : ℝ) : ℂ) • spinFz ℏ) i j * (dephasingState ψ₀ δω t).ofLp j =
        (δω t : ℂ) * (ℏ : ℂ) * (i.mF : ℂ) * (dephasingState ψ₀ δω t).ofLp i := by
    simp only [Matrix.smul_apply, spinFz_apply, spinJz_apply, smul_eq_mul, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hrow, hcoord t]
  field_simp [hℏC]

/-- Exact single-trajectory density-matrix entry under $U(\zeta) = e^{-i\zeta F_z/\hbar}$:
$(U(\zeta) \rho_0 U(\zeta)^\dagger)_{m_F, m_F'} =
(\rho_0)_{m_F, m_F'} e^{-i(m_F - m_F')\zeta}$ (repaired sign relative to Eq. (5) of
`arXiv:2311.08508`). -/
theorem dephasing_densityMatrix_apply (ρ₀ : Matrix Spin1State Spin1State ℂ) (ζ : ℝ)
    (i j : Spin1State) :
    (dephasingUnitary ζ * ρ₀ * (dephasingUnitary ζ)ᴴ) i j =
      ρ₀ i j * Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (ζ : ℂ))) := by
  rw [dephasingUnitary_eq_diagonal, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply,
    Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_comm (Complex.exp _) (ρ₀ i j), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- The pure state of the evolved trajectory equals unitary conjugation of the initial pure state:
$|\psi(t)\rangle\langle\psi(t)| = U(\zeta(t)) |\psi(0)\rangle\langle\psi(0)| U(\zeta(t))^\dagger$.
-/
theorem pureState_dephasingState (ψ₀ : EuclideanSpace ℂ Spin1State) (δω : ℝ → ℝ) (t : ℝ) :
    Cslib.Quantum.pureState (dephasingState ψ₀ δω t) =
      dephasingUnitary (integratedPhase δω t) * Cslib.Quantum.pureState ψ₀ *
        (dephasingUnitary (integratedPhase δω t))ᴴ := by
  ext i j
  rw [Cslib.Quantum.pureState_apply, dephasing_densityMatrix_apply, Cslib.Quantum.pureState_apply]
  have hcoord : ∀ s : Spin1State, (dephasingState ψ₀ δω t).ofLp s =
      Complex.exp (-(Complex.I * (integratedPhase δω t : ℂ) * (s.mF : ℂ))) * ψ₀.ofLp s := by
    intro s
    rw [dephasingState, Matrix.toEuclideanCLM_apply_apply, dephasingUnitary_eq_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hcoord i, hcoord j, star_mul, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  have hexp :
      Complex.exp (-(Complex.I * (integratedPhase δω t : ℂ) * (i.mF : ℂ))) *
        Complex.exp (-(-Complex.I * (integratedPhase δω t : ℂ) * (j.mF : ℂ))) =
        Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (integratedPhase δω t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    Complex.exp (-(Complex.I * (integratedPhase δω t : ℂ) * (i.mF : ℂ))) * ψ₀.ofLp i *
        (star (ψ₀.ofLp j) *
          Complex.exp (-(-Complex.I * (integratedPhase δω t : ℂ) * (j.mF : ℂ))))
        = ψ₀.ofLp i * star (ψ₀.ofLp j) *
            (Complex.exp (-(Complex.I * (integratedPhase δω t : ℂ) * (i.mF : ℂ))) *
              Complex.exp (-(-Complex.I * (integratedPhase δω t : ℂ) * (j.mF : ℂ)))) := by ring
    _ = ψ₀.ofLp i * (starRingEnd ℂ) (ψ₀.ofLp j) *
          Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (integratedPhase δω t : ℂ))) := by
          rw [hexp, Complex.star_def]

/-- Pure dephasing leaves all diagonal populations invariant:
$(U(\zeta) \rho_0 U(\zeta)^\dagger)_{m_F, m_F} = (\rho_0)_{m_F, m_F}$ (Section II.A, line 287). -/
theorem dephasing_population_invariant (ρ₀ : Matrix Spin1State Spin1State ℂ) (ζ : ℝ)
    (i : Spin1State) :
    (dephasingUnitary ζ * ρ₀ * (dephasingUnitary ζ)ᴴ) i i = ρ₀ i i := by
  rw [dephasing_densityMatrix_apply]
  simp

/-- Counterexample documenting the phase-sign discrepancy in Eq. (5) (`main.tex:274`) of
`arXiv:2311.08508`: for the normalized superposition $|\psi(0)\rangle = (|1,+1\rangle +
|1,0\rangle)/\sqrt{2}$ and phase $\zeta(t) = \pi/2$, the true matrix element
$\langle 1, +1 | \psi(t) \rangle \langle \psi(t) | 1, 0 \rangle$ is $-i/2$, whereas the
positive-sign expression $\rho_{+1, 0}(0) e^{+i(1 - 0)\zeta(t)}$ evaluates to $+i/2$. -/
theorem dephasing_coherence_sign_counterexample :
    let ψ₀ : EuclideanSpace ℂ Spin1State :=
      WithLp.toLp 2 fun s =>
        match s with
        | .plus | .zero => (Real.sqrt 2 : ℂ)⁻¹
        | .minus => 0
    ‖ψ₀‖ = 1 ∧
      Cslib.Quantum.pureState (dephasingState ψ₀ (fun _ => 1) (Real.pi / 2)) .plus .zero ≠
        Cslib.Quantum.pureState ψ₀ .plus .zero *
          Complex.exp (Complex.I * (((Spin1State.plus.mF - Spin1State.zero.mF : ℝ) : ℂ)) *
            ((integratedPhase (fun _ => 1) (Real.pi / 2) : ℝ) : ℂ)) := by
  intro ψ₀
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnorm : ‖ψ₀‖ = 1 := by
    have hnsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Spin1State.sum_univ]
      simp only [ψ₀, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, hsq2, norm_zero, zero_pow two_ne_zero,
        add_zero]
      norm_num
    nlinarith [norm_nonneg ψ₀]
  refine ⟨hnorm, ?_⟩
  have hint : integratedPhase (fun _ => 1) (Real.pi / 2) = Real.pi / 2 := by
    simp [integratedPhase]
  rw [pureState_dephasingState, dephasing_densityMatrix_apply, hint]
  simp only [Cslib.Quantum.pureState_apply, ψ₀, Spin1State.mF_plus, Spin1State.mF_zero, sub_zero,
    Complex.ofReal_one, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  have h1 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 2)) = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  have h2 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [h1, h2]
  have hpos : (Real.sqrt 2 : ℂ)⁻¹ * (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, hsq2]
    norm_num
  rw [Complex.star_def, hpos]
  intro h
  have hI : Complex.I = 0 := by
    have h0 : Complex.I * (1 : ℂ) = 0 := by linear_combination -h
    simp at h0
  exact Complex.I_ne_zero hI

/-- The noise-averaged reduced density matrix
$\rho_{m_F, m_F'}(t) = \rho_{m_F, m_F'}(0) \langle e^{-i(m_F - m_F')\zeta(t)} \rangle$
(Eq. (6) / `eq:expression of the coherences` of `arXiv:2311.08508`, with exact trajectory phase
sign). -/
def reducedDensityMatrix (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ζ : Ω → ℝ) : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    ρ₀ i j * ∫ ω, Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (ζ ω : ℂ))) ∂P

/-- Entrywise formula for `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_apply (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (i j : Spin1State) :
    reducedDensityMatrix ρ₀ P ζ i j =
      ρ₀ i j * ∫ ω, Complex.exp (-(Complex.I * ((i.mF - j.mF : ℝ) : ℂ) * (ζ ω : ℂ))) ∂P := by
  unfold reducedDensityMatrix; rfl

/-- `reducedDensityMatrix` equals the entrywise expectation of the single-trajectory unitarily
evolved density matrix $U(\zeta(\omega)) \rho_0 U(\zeta(\omega))^\dagger$. -/
theorem reducedDensityMatrix_eq_integral_conj (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → ℝ) (i j : Spin1State) :
    reducedDensityMatrix ρ₀ P ζ i j =
      ∫ ω, (dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) i j ∂P := by
  simp_rw [dephasing_densityMatrix_apply, integral_const_mul, reducedDensityMatrix_apply]

/-- Diagonal populations are unchanged by stochastic pure dephasing. -/
theorem reducedDensityMatrix_diag (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ζ : Ω → ℝ) (i : Spin1State) :
    reducedDensityMatrix ρ₀ P ζ i i = ρ₀ i i := by
  simp [reducedDensityMatrix_apply]

private theorem integrable_cexp_dephasing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) (c : ℝ) :
    Integrable (fun ω => Complex.exp (-(Complex.I * (c : ℂ) * (ζ ω : ℂ)))) P := by
  refine Integrable.of_bound ?_ 1 (ae_of_all P fun ω => ?_)
  · have hcont : Continuous fun x : ℝ => Complex.exp (-(Complex.I * (c : ℂ) * (x : ℂ))) := by
      fun_prop
    exact (hcont.measurable.comp_aemeasurable hζ).aestronglyMeasurable
  · rw [show -(Complex.I * (c : ℂ) * (ζ ω : ℂ)) = ((-(c * ζ ω) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Noise averaging preserves `Cslib.Quantum.IsDensityMatrix`: if $\rho_0$ is a density matrix,
then the reduced density matrix $\langle U(\zeta)\rho_0 U(\zeta)^\dagger \rangle$ is positive
semidefinite with trace $1$. -/
theorem reducedDensityMatrix_isDensityMatrix {ρ₀ : Matrix Spin1State Spin1State ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) :
    Cslib.Quantum.IsDensityMatrix (reducedDensityMatrix ρ₀ P ζ) := by
  refine ⟨?_, ?_⟩
  · have hHerm : (reducedDensityMatrix ρ₀ P ζ).IsHermitian := by
      ext i j
      rw [Matrix.conjTranspose_apply, reducedDensityMatrix_apply, reducedDensityMatrix_apply,
        Complex.star_def, map_mul, ← Complex.star_def, ← Matrix.conjTranspose_apply,
        hρ₀.posSemidef.isHermitian.eq]
      congr 1
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all P fun ω => ?_)
      dsimp only
      rw [← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    have hint_ij : ∀ i j : Spin1State,
        Integrable (fun ω => star (x i) *
          ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) i j * x j)) P := by
      intro i j
      have h1 := (integrable_cexp_dephasing P hζ (i.mF - j.mF)).const_mul (ρ₀ i j)
      have h2 := h1.mul_const (x j)
      have h3 := h2.const_mul (star (x i))
      simpa only [dephasing_densityMatrix_apply] using h3
    have hint_i : ∀ i : Spin1State,
        Integrable (fun ω => ∑ j : Spin1State, star (x i) *
          ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) i j * x j)) P := by
      intro i
      simp_rw [Spin1State.sum_univ]
      exact ((hint_ij i .plus).add (hint_ij i .zero)).add (hint_ij i .minus)
    have hquad' : star x ⬝ᵥ (reducedDensityMatrix ρ₀ P ζ *ᵥ x) =
        ∫ ω, star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x) ∂P := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
        reducedDensityMatrix_eq_integral_conj]
      have hinner : ∀ i : Spin1State,
          ∑ j : Spin1State, star (x i) *
            ((∫ ω, (dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) i j ∂P) * x j) =
            ∫ ω, ∑ j : Spin1State, star (x i) *
              ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) i j * x j) ∂P := by
        intro i
        rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← integral_mul_const (x j), ← integral_const_mul (star (x i))]
      simp_rw [hinner]
      rw [← MeasureTheory.integral_finsetSum _ fun i _ => hint_i i]
    rw [hquad']
    have hnonneg : ∀ ω, 0 ≤ star x ⬝ᵥ
        ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x) := by
      intro ω
      have hpsd := (hρ₀.conj_unitary (dephasingUnitary_mem_unitaryGroup (ζ ω))).posSemidef
      exact hpsd.dotProduct_mulVec_nonneg x
    have hreal : ∀ ω,
        star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x) =
          (((star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x)).re :
            ℝ) : ℂ) := by
      intro ω
      have h0 : ((0 : ℝ) : ℂ) ≤
          star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x) := by
        simpa [Complex.ofReal_zero] using hnonneg ω
      exact Complex.eq_re_of_ofReal_le h0
    have hrew :
        (∫ ω, star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x) ∂P) =
          ((∫ ω, (star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x)).re
            ∂P : ℝ) : ℂ) := by
      have hof : (∫ ω, (((star x ⬝ᵥ
          ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x)).re : ℝ) : ℂ) ∂P) =
          ((∫ ω, (star x ⬝ᵥ ((dephasingUnitary (ζ ω) * ρ₀ * (dephasingUnitary (ζ ω))ᴴ) *ᵥ x)).re
            ∂P : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      exact integral_congr_ae (ae_of_all P hreal)
    rw [hrew, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    exact integral_nonneg fun ω => (Complex.le_def.mp (hnonneg ω)).1
  · rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, reducedDensityMatrix_diag ρ₀ P ζ]
    exact hρ₀.trace_eq_one

/-- Expressing the reduced density matrix in terms of the characteristic function of the law $\mu$
of $\zeta$:
$\rho_{m_F, m_F'} = \rho_{m_F, m_F'}(0) \cdot \mathrm{charFun}\,\mu\,(-(m_F - m_F'))$. -/
theorem reducedDensityMatrix_eq_charFun (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {ζ : Ω → ℝ} {μ : Measure ℝ} (hζ : HasLaw ζ μ P)
    (i j : Spin1State) :
    reducedDensityMatrix ρ₀ P ζ i j =
      ρ₀ i j * MeasureTheory.charFun μ (-(i.mF - j.mF)) := by
  rw [reducedDensityMatrix_apply, MeasureTheory.charFun_apply_real, ← hζ.map_eq]
  rw [integral_map hζ.aemeasurable]
  · congr 1
    refine integral_congr_ae (ae_of_all P fun ω => ?_)
    dsimp only
    congr 1; push_cast; ring
  · have hcont : Continuous fun x : ℝ =>
        Complex.exp (↑(-(i.mF - j.mF)) * (x : ℂ) * Complex.I) := by fun_prop
    exact hcont.aestronglyMeasurable

/-- Whenever the integrated phase $\zeta$ follows a centered Gaussian law $\mathcal{N}(0, v)$,
the reduced density matrix is real-damped independently of the $\pm i$ phase convention:
$\rho_{m_F, m_F'} = \rho_{m_F, m_F'}(0) e^{-\frac{1}{2}(m_F - m_F')^2 v}$
(Eqs. (8) and (21) of `arXiv:2311.08508`). -/
theorem reducedDensityMatrix_gaussian (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {ζ : Ω → ℝ} {v : ℝ≥0}
    (hζ : HasLaw ζ (ProbabilityTheory.gaussianReal 0 v) P) (i j : Spin1State) :
    reducedDensityMatrix ρ₀ P ζ i j =
      ρ₀ i j * (Real.exp (-((i.mF - j.mF) ^ 2 * (v : ℝ) / 2)) : ℂ) := by
  rw [reducedDensityMatrix_eq_charFun ρ₀ P hζ, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-! ### Section II.A (i): Slow-noise (static) Gaussian decay -/

/-- For static noise $\delta\omega_0(t) \equiv \delta\omega_0(0)$, the integrated phase is linear:
$\zeta(t) = \delta\omega_0(0) t$ (Section II.A (i), line 305). -/
theorem integratedPhase_const (δω₀ t : ℝ) :
    integratedPhase (fun _ => δω₀) t = δω₀ * t := by
  simp [integratedPhase, mul_comm]

/-- Static Gaussian coherence decay (Eq. (8), `main.tex:317`): for static zero-mean Gaussian noise
$\delta\omega_0(0) \sim \mathcal{N}(0, v)$,
$\rho_{m_F, m_F'}(t) = \rho_{m_F, m_F'}(0) e^{-\frac{1}{2}(m_F - m_F')^2 v t^2}$. -/
theorem static_gaussian_coherence (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {δω₀ : Ω → ℝ} {v : ℝ≥0}
    (hδω : HasLaw δω₀ (ProbabilityTheory.gaussianReal 0 v) P) (t : ℝ) (i j : Spin1State) :
    reducedDensityMatrix ρ₀ P (fun ω => integratedPhase (fun _ => δω₀ ω) t) i j =
      ρ₀ i j * (Real.exp (-((i.mF - j.mF) ^ 2 * (v : ℝ) * t ^ 2 / 2)) : ℂ) := by
  have hlaw : HasLaw (fun ω => integratedPhase (fun _ => δω₀ ω) t)
      (ProbabilityTheory.gaussianReal 0 (NNReal.mk (t ^ 2) (sq_nonneg t) * v)) P := by
    have heq : (fun ω => integratedPhase (fun _ => δω₀ ω) t) = fun ω => δω₀ ω * t := by
      funext ω; exact integratedPhase_const (δω₀ ω) t
    rw [heq]
    simpa [zero_mul] using ProbabilityTheory.gaussianReal_mul_const hδω t
  rw [reducedDensityMatrix_gaussian ρ₀ P hlaw]
  congr 3
  rw [NNReal.coe_mul, NNReal.coe_mk]
  ring

/-- Characteristic $1/e$ Gaussian decay time
$\tau_d = [(m_F - m_F')^2 \mathrm{var}[\delta\omega_0] / 2]^{-1/2}$
in the slow-noise regime (Section II.A (i), line 322). -/
def staticGaussianDecayTime (i j : Spin1State) (v : ℝ) : ℝ :=
  (Real.sqrt ((i.mF - j.mF) ^ 2 * v / 2))⁻¹

/-- At $t = \tau_d$, the static Gaussian coherence attenuation factor equals $e^{-1}$. -/
theorem static_gaussian_decay_at_tau (i j : Spin1State) (hij : i ≠ j) {v : ℝ} (hv : 0 < v) :
    Real.exp (-((i.mF - j.mF) ^ 2 * v * (staticGaussianDecayTime i j v) ^ 2 / 2)) =
      Real.exp (-1) := by
  have hdiff : i.mF - j.mF ≠ 0 := by
    cases i <;> cases j <;> simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus]
      <;> first | exact (hij rfl).elim | norm_num
  have hpos : 0 < (i.mF - j.mF) ^ 2 * v / 2 := by positivity
  congr 1
  rw [staticGaussianDecayTime, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']

/-! ### Section II.A (ii): Wiener–Khinchin spectrum, Fejér kernel, and long-time asymptotics -/

/-- Zero mean of the integrated phase $\langle \zeta(t) \rangle = \int_0^t \langle \delta\omega_0(s)
\rangle\,ds = 0$ (Eq. (9) / `eq:ShortMean`, `main.tex:345`). -/
theorem integral_integratedPhase_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {δω : Ω → ℝ → ℝ} (t : ℝ)
    (hint : Integrable (Function.uncurry fun s ω => δω ω s)
      ((volume.restrict (Set.uIoc 0 t)).prod P))
    (hmean : ∀ s, ∫ ω, δω ω s ∂P = 0) :
    ∫ ω, integratedPhase (δω ω) t ∂P = 0 := by
  unfold integratedPhase
  rw [← MeasureTheory.intervalIntegral_integral_swap hint]
  simp [hmean]

/-- Fundamental triangle-kernel identity for continuous complex functions on $\mathbb{R}$:
for $t \ge 0$,
$\int_0^t \int_0^t f(s - s')\,ds'\,ds = \int_{-t}^t (t - |\tau|) f(\tau)\,d\tau$. -/
theorem triangle_kernel_integral_complex {f : ℝ → ℂ} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, f (s - s')) =
      ∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * f τ := by
  let A : ℝ → ℂ := fun x => ∫ u in (0 : ℝ)..x, f u
  let B : ℝ → ℂ := fun x => ∫ u in (0 : ℝ)..x, A u
  have hA_deriv : ∀ x, HasDerivAt A (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA_deriv x).continuousAt
  have hB_deriv : ∀ x, HasDerivAt B (A x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hA_cont.intervalIntegrable 0 x)
      (hA_cont.stronglyMeasurableAtFilter _ _) hA_cont.continuousAt
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hB0 : B 0 = 0 := intervalIntegral.integral_same
  have hinner : ∀ s : ℝ, (∫ s' in (0 : ℝ)..t, f (s - s')) = A s - A (s - t) := by
    intro s
    rw [intervalIntegral.integral_comp_sub_left f s, sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hA_deriv x)
        (hf.intervalIntegrable _ _)]
  have hLHS : (∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, f (s - s')) = B t + B (-t) := by
    simp_rw [hinner]
    have hA_sub : IntervalIntegrable (fun s => A (s - t)) volume 0 t :=
      (hA_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_sub (hA_cont.intervalIntegrable 0 t) hA_sub]
    have h1 : (∫ s in (0 : ℝ)..t, A s) = B t := rfl
    have h2 : (∫ s in (0 : ℝ)..t, A (s - t)) = -B (-t) := by
      rw [intervalIntegral.integral_comp_sub_right A t, zero_sub, sub_self,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB_deriv x)
          (hA_cont.intervalIntegrable _ _), hB0, zero_sub]
    rw [h1, h2, sub_neg_eq_add]
  have hRHS_pos : (∫ τ in (0 : ℝ)..t, ((t - |τ| : ℝ) : ℂ) * f τ) = B t := by
    have hcongr : (∫ τ in (0 : ℝ)..t, ((t - |τ| : ℝ) : ℂ) * f τ) =
        ∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * f τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht] at hτ
      rw [abs_of_nonneg hτ.1]
    rw [hcongr]
    have hu : ∀ x ∈ Set.uIcc 0 t,
        HasDerivAt (fun τ : ℝ => ((t - τ : ℝ) : ℂ)) (-1 : ℂ) x := by
      intro x _
      have h1 : HasDerivAt (fun τ : ℝ => t - τ) (-1 : ℝ) x := (hasDerivAt_id x).const_sub t
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1 using 1
      · funext τ; simp
      · simp
    have hbp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hA_deriv x)
      (continuous_const.intervalIntegrable 0 t) (hf.intervalIntegrable 0 t)
    simpa [hA0, B] using hbp
  have hRHS_neg : (∫ τ in (-t)..(0 : ℝ), ((t - |τ| : ℝ) : ℂ) * f τ) = B (-t) := by
    have hcongr : (∫ τ in (-t)..(0 : ℝ), ((t - |τ| : ℝ) : ℂ) * f τ) =
        ∫ τ in (-t)..(0 : ℝ), ((t + τ : ℝ) : ℂ) * f τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le (neg_nonpos.mpr ht)] at hτ
      rw [abs_of_nonpos hτ.2, sub_neg_eq_add]
    rw [hcongr]
    have hu : ∀ x ∈ Set.uIcc (-t) 0,
        HasDerivAt (fun τ : ℝ => ((t + τ : ℝ) : ℂ)) (1 : ℂ) x := by
      intro x _
      have h1 : HasDerivAt (fun τ : ℝ => t + τ) (1 : ℝ) x := (hasDerivAt_id x).const_add t
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1 using 1
      · funext τ; simp
      · simp
    have hbp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hA_deriv x)
      (continuous_const.intervalIntegrable (-t) 0) (hf.intervalIntegrable (-t) 0)
    have hI : (∫ x in (-t)..(0 : ℝ), A x) = -B (-t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB_deriv x)
        (hA_cont.intervalIntegrable (-t) 0), hB0, zero_sub]
    simp only [add_zero, add_neg_cancel, Complex.ofReal_zero, zero_mul, hA0, mul_zero,
      sub_self, one_mul, zero_sub, hI, neg_neg] at hbp
    exact hbp
  have hcont_rhs : Continuous fun τ : ℝ => ((t - |τ| : ℝ) : ℂ) * f τ := by fun_prop
  rw [hLHS, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_rhs.intervalIntegrable (-t) 0) (hcont_rhs.intervalIntegrable 0 t),
    hRHS_neg, hRHS_pos, add_comm]

/-- Real-valued triangle-kernel identity: for continuous $G : \mathbb{R} \to \mathbb{R}$ and
$t \ge 0$,
$\int_0^t \int_0^t G(s - s')\,ds'\,ds = \int_{-t}^t (t - |\tau|) G(\tau)\,d\tau$. -/
theorem triangle_kernel_integral_real {G : ℝ → ℝ} (hG : Continuous G) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, G (s - s')) =
      ∫ τ in (-t)..t, (t - |τ|) * G τ := by
  have hC := triangle_kernel_integral_complex (f := fun x => (G x : ℂ)) (by fun_prop) ht
  have hL : (∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, (G (s - s') : ℂ)) =
      ((∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, G (s - s') : ℝ) : ℂ) := by
    simp_rw [intervalIntegral.integral_ofReal]
  have hR : (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ)) =
      ((∫ τ in (-t)..t, (t - |τ|) * G τ : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [hL, hR] at hC
  exact Complex.ofReal_injective hC

/-- Second moment of the integrated phase $\zeta(t) = \int_0^t \delta\omega_0(s)\,ds$ in terms of
the stationary autocorrelation function $G(s - s') = \langle \delta\omega_0(s)\delta\omega_0(s')
\rangle$ (Eq. (12) intermediate step, `main.tex:369–371`). -/
theorem integral_sq_integratedPhase_eq_triangle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {δω : Ω → ℝ → ℝ} {G : ℝ → ℝ} (hG : Continuous G) {t : ℝ} (ht : 0 ≤ t)
    (hint : Integrable (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) => δω ω p.1 * δω ω p.2)
      (((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))).prod P))
    (hcorr : ∀ s s', ∫ ω, δω ω s * δω ω s' ∂P = G (s - s')) :
    ∫ ω, (integratedPhase (δω ω) t) ^ 2 ∂P = ∫ τ in (-t)..t, (t - |τ|) * G τ := by
  have hsq : ∀ ω, (integratedPhase (δω ω) t) ^ 2 =
      ∫ p : ℝ × ℝ, δω ω p.1 * δω ω p.2 ∂((volume.restrict (Set.Ioc 0 t)).prod
        (volume.restrict (Set.Ioc 0 t))) := by
    intro ω
    rw [MeasureTheory.integral_prod_mul (f := fun s => δω ω s) (g := fun s' => δω ω s'), sq]
    simp only [integratedPhase, intervalIntegral.integral_of_le ht]
  simp_rw [hsq]
  rw [← MeasureTheory.integral_integral_swap hint]
  have hprod :
      (∫ p : ℝ × ℝ, (∫ ω, δω ω p.1 * δω ω p.2 ∂P) ∂((volume.restrict (Set.Ioc 0 t)).prod
        (volume.restrict (Set.Ioc 0 t)))) =
        ∫ s in (0 : ℝ)..t, ∫ s' in (0 : ℝ)..t, G (s - s') := by
    simp_rw [hcorr]
    rw [MeasureTheory.integral_prod]
    · simp only [intervalIntegral.integral_of_le ht]
    · have hcont : Continuous (fun p : ℝ × ℝ => G (p.1 - p.2)) := by fun_prop
      have hcompact : IsCompact ((Set.Icc 0 t) ×ˢ (Set.Icc 0 t)) :=
        isCompact_Icc.prod isCompact_Icc
      have hintIcc : IntegrableOn (fun p : ℝ × ℝ => G (p.1 - p.2))
          ((Set.Icc 0 t) ×ˢ (Set.Icc 0 t)) (volume.prod volume) :=
        hcont.continuousOn.integrableOn_compact hcompact
      rw [Measure.prod_restrict]
      exact hintIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [hprod, triangle_kernel_integral_real hG ht]

/-- Complex-valued Wiener–Khinchin spectral density
$S(\omega) = \frac{1}{2\pi} \int_{-\infty}^{\infty} e^{-i\omega\tau} G(\tau)\,d\tau$
(Eq. (10) / `eq:Spectrum` of `arXiv:2311.08508`). -/
def spectralDensityC (G : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) * (G τ : ℂ)

/-- Real-valued Wiener–Khinchin spectral density $\mathrm{Re}\,S(\omega)$. For an even real
autocorrelation $G$, `spectralDensityC G ω = (spectralDensity G ω : ℂ)`. -/
def spectralDensity (G : ℝ → ℝ) (ω : ℝ) : ℝ :=
  (spectralDensityC G ω).re

/-- Inverse Wiener–Khinchin transform
$G(\tau) = \int_{-\infty}^{\infty} e^{i\omega\tau} S(\omega)\,d\omega$
(Eq. (11) / `eq:AutoCorrelInverse Spectrum` of `arXiv:2311.08508`). -/
def autocorrFromSpectrum (S : ℝ → ℝ) (τ : ℝ) : ℂ :=
  ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (S ω : ℂ)

/-- Integral formula for `spectralDensityC`. -/
theorem spectralDensityC_eq_integral (G : ℝ → ℝ) (ω : ℝ) :
    spectralDensityC G ω =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) * (G τ : ℂ) := by
  unfold spectralDensityC; rfl

/-- Real-part characterization of `spectralDensity`. -/
theorem spectralDensity_eq_re (G : ℝ → ℝ) (ω : ℝ) :
    spectralDensity G ω = (spectralDensityC G ω).re := by
  unfold spectralDensity; rfl

/-- Integral formula for `autocorrFromSpectrum`. -/
theorem autocorrFromSpectrum_eq_integral (S : ℝ → ℝ) (τ : ℝ) :
    autocorrFromSpectrum S τ =
      ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (S ω : ℂ) := by
  unfold autocorrFromSpectrum; rfl

/-- For an even real autocorrelation $G$, the Wiener–Khinchin spectral density is real-valued. -/
theorem spectralDensityC_eq_ofReal_of_even {G : ℝ → ℝ} (hG_even : ∀ τ, G (-τ) = G τ) (ω : ℝ) :
    spectralDensityC G ω = (spectralDensity G ω : ℂ) := by
  have hconj : (starRingEnd ℂ) (spectralDensityC G ω) = spectralDensityC G ω := by
    unfold spectralDensityC
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    congr 1
    have hneg := Measure.integral_comp_mul_left
      (fun τ : ℝ => Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) * (G τ : ℂ)) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← hneg]
    refine integral_congr_ae (ae_of_all volume fun τ => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, hG_even]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2; push_cast; ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- **Wiener–Khinchin Fourier inversion** (Eqs. (10)–(11) of `arXiv:2311.08508`): for a continuous,
even, integrable autocorrelation $G$ whose spectral density $S = \mathrm{spectralDensity}\,G$ is
integrable, $G(\tau) = \int_{-\infty}^{\infty} e^{i\omega\tau} S(\omega)\,d\omega$. -/
theorem wienerKhinchin_inversion {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG_even : ∀ τ, G (-τ) = G τ) (hG_int : Integrable G)
    (hS_int : Integrable (spectralDensity G)) (τ : ℝ) :
    autocorrFromSpectrum (spectralDensity G) τ = (G τ : ℂ) := by
  have hF : ∀ ξ : ℝ, 𝓕 (fun x : ℝ => (G x : ℂ)) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * (spectralDensity G (2 * Real.pi * ξ) : ℂ) := by
    intro ξ
    rw [← spectralDensityC_eq_ofReal_of_even hG_even, spectralDensityC]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all volume fun x => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  have hF_int : Integrable (𝓕 (fun x : ℝ => (G x : ℂ))) := by
    have hcomp : Integrable (fun ξ : ℝ => spectralDensity G (2 * Real.pi * ξ)) :=
      hS_int.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have heq : 𝓕 (fun x : ℝ => (G x : ℂ)) =
        fun ξ => ((2 * Real.pi : ℝ) : ℂ) * (spectralDensity G (2 * Real.pi * ξ) : ℂ) :=
      funext hF
    rw [heq]
    exact hcomp.ofReal.const_mul _
  have hinv := congrFun
    ((Complex.continuous_ofReal.comp hG_cont).fourierInv_fourier_eq hG_int.ofReal hF_int) τ
  dsimp only [Function.comp_apply] at hinv
  rw [Real.fourierInv_eq'] at hinv
  have hsub :
      (∫ ξ : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (τ : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ) * (spectralDensity G (2 * Real.pi * ξ) : ℂ))) =
        (G τ : ℂ) := by
    rw [← hinv]
    refine integral_congr_ae (ae_of_all volume fun ξ => ?_)
    dsimp only
    have hcomp_eq : (Complex.ofReal ∘ G) = fun x => (G x : ℂ) := rfl
    rw [hcomp_eq, hF ξ, smul_eq_mul]
    congr 2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast; ring
  have hchange := Measure.integral_comp_mul_left
    (fun ω : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (spectralDensity G ω : ℂ))
    (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [autocorrFromSpectrum]
  calc
    (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (spectralDensity G ω : ℂ))
        = (2 * Real.pi : ℝ) •
            ((2 * Real.pi : ℝ)⁻¹ •
              ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) *
                (spectralDensity G ω : ℂ)) := by
            rw [smul_smul, mul_inv_cancel₀ h2pi_pos.ne', one_smul]
    _ = (2 * Real.pi : ℝ) •
          ∫ ξ : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (τ : ℂ)) *
            (spectralDensity G (2 * Real.pi * ξ) : ℂ) := by
          rw [← abs_of_pos (inv_pos.mpr h2pi_pos), ← hchange]
    _ = ∫ ξ : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (τ : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ) * (spectralDensity G (2 * Real.pi * ξ) : ℂ)) := by
          rw [← integral_smul]
          refine integral_congr_ae (ae_of_all volume fun ξ => ?_)
          dsimp only
          rw [Complex.real_smul]; ring
    _ = (G τ : ℂ) := hsub

/-- Exact evaluation of the triangle-kernel Fourier integral:
for $t \ge 0$ and $\omega \neq 0$,
$\int_{-t}^t (t - |\tau|) e^{i\omega\tau}\,d\tau =
\left[\frac{\sin(\omega t / 2)}{\omega / 2}\right]^2$. -/
theorem triangle_kernel_exp_integral {t ω : ℝ} (ht : 0 ≤ t) (hω : ω ≠ 0) :
    (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (((Real.sin (ω * t / 2) / (ω / 2)) ^ 2 : ℝ) : ℂ) := by
  have h1 := (triangle_kernel_integral_complex
    (f := fun τ : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) (by fun_prop) ht).symm
  rw [h1]
  have hsplit : ∀ s s' : ℝ,
      Complex.exp (Complex.I * (ω : ℂ) * ((s - s' : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) *
          Complex.exp (-(Complex.I * (ω : ℂ)) * (s' : ℂ)) := by
    intro s s'; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hnegIω : -(Complex.I * (ω : ℂ)) ≠ 0 := neg_ne_zero.mpr hIω
  rw [integral_exp_mul_complex hIω, integral_exp_mul_complex hnegIω]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  set z : ℂ := Complex.I * ((ω : ℂ) * (t : ℂ) / 2) with hz_def
  have hsin : (Real.sin (ω * t / 2) : ℂ) =
      (Complex.exp (-z) - Complex.exp z) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have ha : -((ω * t / 2 : ℝ) : ℂ) * Complex.I = -z := by rw [hz_def]; push_cast; ring
    have hb : ((ω * t / 2 : ℝ) : ℂ) * Complex.I = z := by rw [hz_def]; push_cast; ring
    rw [ha, hb]
  have hadd1 : Complex.exp z * Complex.exp z =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, hz_def]; congr 1; ring
  have hadd2 : Complex.exp (-z) * Complex.exp (-z) =
      Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_add, hz_def]; congr 1; ring
  have hcancel : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcancel2 : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hprod :
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) *
        (Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ)) - 1) =
        -(Complex.exp (-z) - Complex.exp z) ^ 2 := by
    linear_combination hcancel2 + hadd1 + hadd2 - 2 * hcancel
  rw [Complex.ofReal_pow, Complex.ofReal_div, hsin]
  push_cast
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [div_mul_div_comm, hprod]
  have hdenL : (Complex.I * (ω : ℂ)) * (-(Complex.I * (ω : ℂ))) = (ω : ℂ) ^ 2 := by
    linear_combination -((ω : ℂ) ^ 2) * Complex.I_sq
  have hnumR : ((Complex.exp (-z) - Complex.exp z) * Complex.I / 2) ^ 2 =
      -(Complex.exp (-z) - Complex.exp z) ^ 2 / 4 := by
    rw [div_pow, mul_pow, Complex.I_sq]
    ring
  rw [hdenL, div_pow, hnumR]
  field_simp [hωC]
  ring

/-- Frequency-shifted Fejér-kernel spectral variance identity (generalizing Eq. (12) of
`arXiv:2311.08508` to arbitrary modulation frequency $\Omega_e \in \mathbb{R}$):
for integrable $S : \mathbb{R} \to \mathbb{R}$ and $t \ge 0$,
$\int_{-t}^t (t - |\tau|) e^{i\Omega_e \tau} \left(\int_{-\infty}^{\infty} e^{i\omega\tau}
S(\omega)\,d\omega\right) d\tau =
\int_{-\infty}^{\infty} \left[\frac{\sin((\omega + \Omega_e)t/2)}{(\omega + \Omega_e)/2}\right]^2
S(\omega)\,d\omega$. -/
theorem modulated_triangle_eq_fejer_spectral_integral {S : ℝ → ℝ} (hS : Integrable S)
    (Ωe : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
      autocorrFromSpectrum S τ) =
      ((∫ ω : ℝ, (Real.sin ((ω + Ωe) * t / 2) / ((ω + Ωe) / 2)) ^ 2 * S ω : ℝ) : ℂ) := by
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (-t) t)) := ⟨by simp [Set.uIoc]⟩
  have hint_prod : Integrable
      (Function.uncurry fun τ ω : ℝ =>
        ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω + Ωe : ℝ) : ℂ) * (τ : ℂ)) *
          (S ω : ℂ))
      ((volume.restrict (Set.uIoc (-t) t)).prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun τ ω : ℝ =>
          ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω + Ωe : ℝ) : ℂ) * (τ : ℂ)) *
            (S ω : ℂ))
        ((volume.restrict (Set.uIoc (-t) t)).prod volume) := by
      have h1 : Continuous fun p : ℝ × ℝ =>
          ((t - |p.1| : ℝ) : ℂ) * Complex.exp (Complex.I * ((p.2 + Ωe : ℝ) : ℂ) * (p.1 : ℂ)) := by
        fun_prop
      exact h1.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hS.aestronglyMeasurable).comp_snd)
    have hdom : Integrable (fun p : ℝ × ℝ => (2 * t) * ‖S p.2‖)
        ((volume.restrict (Set.uIoc (-t) t)).prod volume) := by
      have hf : Integrable (fun _ : ℝ => (2 * t : ℝ)) (volume.restrict (Set.uIoc (-t) t)) :=
        integrable_const (2 * t)
      exact hf.mul_prod hS.norm
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc (-t) t)).prod volume),
        p.1 ∈ Set.uIoc (-t) t :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.uIoc (-t) t))
        (ν := volume)).ae (ae_restrict_mem measurableSet_uIoc)
    filter_upwards [hae] with p hp
    rw [Set.uIoc_of_le (by linarith : -t ≤ t)] at hp
    have habs : |p.1| ≤ t := abs_le.mpr ⟨hp.1.le, hp.2⟩
    have hnonneg : 0 ≤ t - |p.1| := sub_nonneg.mpr habs
    have hle : t - |p.1| ≤ 2 * t := by linarith [abs_nonneg p.1]
    dsimp only [Function.uncurry]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hexp : ‖Complex.exp (Complex.I * ((p.2 + Ωe : ℝ) : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show Complex.I * ((p.2 + Ωe : ℝ) : ℂ) * (p.1 : ℂ) =
        (((p.2 + Ωe) * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hLHS :
      (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
        autocorrFromSpectrum S τ) =
        ∫ τ in (-t)..t, ∫ ω : ℝ,
          ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω + Ωe : ℝ) : ℂ) * (τ : ℂ)) *
            (S ω : ℂ) := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [autocorrFromSpectrum, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun ω => ?_)
    have hexp : Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) =
        Complex.exp (Complex.I * ((ω + Ωe : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
          (Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (S ω : ℂ))
          = ((t - |τ| : ℝ) : ℂ) * (Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) * (S ω : ℂ) := by ring
      _ = _ := by rw [hexp]
  have hof :
      ((∫ ω : ℝ, (Real.sin ((ω + Ωe) * t / 2) / ((ω + Ωe) / 2)) ^ 2 * S ω : ℝ) : ℂ) =
        ∫ ω : ℝ, (((Real.sin ((ω + Ωe) * t / 2) / ((ω + Ωe) / 2)) ^ 2 * S ω : ℝ) : ℂ) :=
    (integral_ofReal).symm
  rw [hLHS, MeasureTheory.intervalIntegral_integral_swap hint_prod, hof]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ ω : ℝ ∂volume, ω ≠ -Ωe := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with ω hω
  have hsum_ne : ω + Ωe ≠ 0 := by intro h; exact hω (by linarith)
  rw [intervalIntegral.integral_mul_const, triangle_kernel_exp_integral ht hsum_ne,
    ← Complex.ofReal_mul]

/-- **Eq. (12) (`eq:VarianceSpectrum`, `main.tex:372`)**: for an integrable even spectral density
$S : \mathbb{R} \to \mathbb{R}$ whose inverse Fourier transform is $G(\tau) =
\int_{-\infty}^{\infty} e^{i\omega\tau} S(\omega)\,d\omega$,
$\int_{-t}^t (t - |\tau|) G(\tau)\,d\tau =
2 \int_0^\infty \left[\frac{\sin(\omega t/2)}{\omega/2}\right]^2 S(\omega)\,d\omega$. -/
theorem variance_eq_fejer_spectral_integral {S : ℝ → ℝ} (hS : Integrable S)
    (hS_even : ∀ ω, S (-ω) = S ω) {G : ℝ → ℝ}
    (hG : ∀ τ, autocorrFromSpectrum S τ = (G τ : ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (-t)..t, (t - |τ|) * G τ) =
      2 * ∫ ω in Set.Ioi (0 : ℝ), (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω := by
  have h0 := modulated_triangle_eq_fejer_spectral_integral hS 0 ht
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero, hG,
    ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at h0
  have hR := Complex.ofReal_injective h0
  rw [hR]
  have hint_full : Integrable (fun ω : ℝ => (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω) := by
    refine (hS.norm.const_mul (t ^ 2)).mono' ?_ (ae_of_all volume fun ω => ?_)
    · have hm : Measurable fun ω : ℝ => (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 := by fun_prop
      exact hm.aestronglyMeasurable.mul hS.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hω : ω = 0
      · subst hω; simp [sq_nonneg]
      · have habs : |Real.sin (ω * t / 2)| ≤ |ω * t / 2| := Real.abs_sin_le_abs
        have hdiv : |Real.sin (ω * t / 2) / (ω / 2)| ≤ t := by
          rw [abs_div, div_le_iff₀ (abs_pos.mpr (by positivity : ω / 2 ≠ 0))]
          calc
            |Real.sin (ω * t / 2)| ≤ |ω * t / 2| := habs
            _ = |ω / 2| * |t| := by rw [← abs_mul]; congr 1; ring
            _ = t * |ω / 2| := by rw [abs_of_nonneg ht, mul_comm]
        have hsq : (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
        exact hsq
  have heven : ∀ ω : ℝ, (Real.sin ((-ω) * t / 2) / ((-ω) / 2)) ^ 2 * S (-ω) =
      (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω := by
    intro ω
    rw [hS_even ω, show (-ω) * t / 2 = -(ω * t / 2) by ring, Real.sin_neg,
      show (-ω) / 2 = -(ω / 2) by ring, neg_div_neg_eq]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint_full.integrableOn hint_full.integrableOn]
  have hIic : (∫ ω in Set.Iic (0 : ℝ), (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω) =
      ∫ ω in Set.Ioi (0 : ℝ), (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ)
      (fun ω : ℝ => (Real.sin (ω * t / 2) / (ω / 2)) ^ 2 * S ω)
    rw [neg_zero] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => heven ω
  rw [hIic, two_mul]

/-- The Dirichlet–Fejér integral $\int_0^\infty (\sin u / u)^2\,du = \pi / 2$, derived directly
from `TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos` at $q = 1, t = 2$. -/
theorem integral_Ioi_sin_div_sq :
    (∫ u in Set.Ioi (0 : ℝ), (Real.sin u / u) ^ 2) = Real.pi / 2 := by
  have hTC := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := 1) (by norm_num) (by norm_num) 2
  have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
      u ^ (-((1 : ℝ) + 1)) * (1 - Real.cos (2 * u)) = 2 * (Real.sin u / u) ^ 2 := by
    intro u (hu : 0 < u)
    have hcos : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
      have h2 := Real.cos_two_mul u
      have hsq := Real.sin_sq_add_cos_sq u
      linarith
    have hpow : u ^ (-((1 : ℝ) + 1)) = (u ^ 2)⁻¹ := by
      rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
        Real.rpow_natCast]
    rw [hcos, hpow, div_pow]
    field_simp [hu.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul] at hTC
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_one, one_add_one_eq_two,
    Real.Gamma_two, mul_one, Real.sin_pi_div_two] at hTC
  linarith

/-- Integrability of $u \mapsto (\sin u / u)^2$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_sin_div_sq :
    IntegrableOn (fun u : ℝ => (Real.sin u / u) ^ 2) (Set.Ioi 0) := by
  have hTC : IntegrableOn
      (fun u : ℝ => (2 : ℝ)⁻¹ * (u ^ (-((1 : ℝ) + 1)) * (1 - Real.cos (2 * u)))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := 1) (t := 2)
      (by norm_num) (by norm_num)).const_mul (2 : ℝ)⁻¹
  have hrew : EqOn (fun u : ℝ => (2 : ℝ)⁻¹ * (u ^ (-((1 : ℝ) + 1)) * (1 - Real.cos (2 * u))))
      (fun u : ℝ => (Real.sin u / u) ^ 2) (Set.Ioi 0) := by
    intro u (hu : 0 < u)
    dsimp only
    have hcos : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
      linarith [Real.cos_two_mul u, Real.sin_sq_add_cos_sq u]
    have hpow : u ^ (-((1 : ℝ) + 1)) = (u ^ 2)⁻¹ := by
      rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
        Real.rpow_natCast]
    rw [hcos, hpow, div_pow]
    field_simp [hu.ne']
  exact hTC.congr_fun hrew measurableSet_Ioi

/-- **General Fejér–Dirichlet long-time asymptotic theorem** (Eq. (13) / `eq:VarianceZeroSpectrum`
at $\Omega_e = 0$, and Fermi's Golden Rule at general $\Omega_e$): for any bounded measurable
spectral density $S : \mathbb{R} \to \mathbb{R}$ continuous at $\Omega_e$,
$\lim_{t \to \infty} \frac{1}{t} \int_{-\infty}^{\infty}
\left[\frac{\sin((\omega - \Omega_e)t/2)}{(\omega - \Omega_e)/2}\right]^2 S(\omega)\,d\omega
= 2\pi S(\Omega_e)$. -/
theorem tendsto_fejer_spectral_div_atTop {S : ℝ → ℝ} {Ωe M : ℝ}
    (hS_meas : AEStronglyMeasurable S volume) (hS_bdd : ∀ ω, |S ω| ≤ M)
    (hS_cont : ContinuousAt S Ωe) :
    Tendsto
      (fun t : ℝ => t⁻¹ * ∫ ω : ℝ, (Real.sin ((ω - Ωe) * t / 2) / ((ω - Ωe) / 2)) ^ 2 * S ω)
      atTop (𝓝 (2 * Real.pi * S Ωe)) := by
  have hM : 0 ≤ M := (abs_nonneg (S 0)).trans (hS_bdd 0)
  have hrew : ∀ᶠ t : ℝ in atTop,
      t⁻¹ * (∫ ω : ℝ, (Real.sin ((ω - Ωe) * t / 2) / ((ω - Ωe) / 2)) ^ 2 * S ω) =
        2 * ∫ u in Set.Ioi (0 : ℝ),
          (Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hshift :
        (∫ ω : ℝ, (Real.sin ((ω - Ωe) * t / 2) / ((ω - Ωe) / 2)) ^ 2 * S ω) =
          ∫ x : ℝ, (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe) := by
      have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe)) (-Ωe)
      simpa [sub_eq_add_neg] using htr
    rw [hshift]
    have hint_x : Integrable (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe)) := by
      have hint_u : Integrable (fun u : ℝ => (Real.sin u / u) ^ 2) := by
        have hpos := integrableOn_Ioi_sin_div_sq
        have hneg : IntegrableOn (fun u : ℝ => (Real.sin u / u) ^ 2) (Set.Iic 0) := by
          rw [integrableOn_Iic_iff_integrableOn_Iio]
          have hcomp : IntegrableOn (fun u : ℝ => (Real.sin (-u) / (-u)) ^ 2) (Set.Iio 0) := by
            simpa only [Set.neg_Ioi, neg_zero] using hpos.comp_neg
          refine hcomp.congr_fun (fun u _ => ?_) measurableSet_Iio
          simp [Real.sin_neg, neg_div_neg_eq]
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hneg.union hpos
      have hscale := hint_u.comp_mul_right' (by positivity : (t / 2 : ℝ) ≠ 0)
      have hdom : Integrable
          (fun x : ℝ => (t ^ 2 * M) * (Real.sin (x * (t / 2)) / (x * (t / 2))) ^ 2) :=
        hscale.const_mul (t ^ 2 * M)
      refine hdom.mono' ?_ ?_
      · have hmeasS : AEStronglyMeasurable (fun x : ℝ => S (x + Ωe)) volume :=
          hS_meas.comp_quasiMeasurePreserving
            (MeasureTheory.measurePreserving_add_right volume Ωe).quasiMeasurePreserving
        have hm : Measurable fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 := by fun_prop
        exact hm.aestronglyMeasurable.mul hmeasS
      · filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬x ≠ 0} = 0 by simp)] with x (hx : x ≠ 0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hfac : (Real.sin (x * t / 2) / (x / 2)) ^ 2 =
            t ^ 2 * (Real.sin (x * (t / 2)) / (x * (t / 2))) ^ 2 := by
          rw [show x * (t / 2) = x * t / 2 by ring]
          field_simp [ht.ne', hx]
        rw [hfac]
        calc
          t ^ 2 * (Real.sin (x * (t / 2)) / (x * (t / 2))) ^ 2 * |S (x + Ωe)|
              ≤ t ^ 2 * (Real.sin (x * (t / 2)) / (x * (t / 2))) ^ 2 * M :=
                mul_le_mul_of_nonneg_left (hS_bdd _) (by positivity)
          _ = t ^ 2 * M * (Real.sin (x * (t / 2)) / (x * (t / 2))) ^ 2 := by ring
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint_x.integrableOn hint_x.integrableOn]
    have hIic_eq :
        (∫ x in Set.Iic (0 : ℝ), (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe)) =
          ∫ x in Set.Ioi (0 : ℝ), (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (Ωe - x) := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ)
        (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe))
      rw [neg_zero] at hneg
      rw [← hneg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [show (-x) * t / 2 = -(x * t / 2) by ring, Real.sin_neg,
        show (-x) / 2 = -(x / 2) by ring, neg_div_neg_eq, neg_add_eq_sub]
    rw [hIic_eq]
    have hadd_pos :
        (∫ x in Set.Ioi (0 : ℝ), (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (Ωe - x)) +
          (∫ x in Set.Ioi (0 : ℝ), (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe)) =
          ∫ x in Set.Ioi (0 : ℝ),
            (Real.sin (x * t / 2) / (x / 2)) ^ 2 * (S (Ωe + x) + S (Ωe - x)) := by
      have hint_sub : IntegrableOn
          (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (Ωe - x)) (Set.Ioi 0) := by
        have hIio : IntegrableOn
            (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * S (x + Ωe)) (Set.Iio 0) :=
          (integrableOn_Iic_iff_integrableOn_Iio).mp hint_x.integrableOn
        have hcomp : IntegrableOn
            (fun x : ℝ => (Real.sin ((-x) * t / 2) / ((-x) / 2)) ^ 2 * S (-x + Ωe))
            (Set.Ioi 0) := by
          simpa only [Set.neg_Iio, neg_zero] using hIio.comp_neg
        refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only
        rw [show (-x) * t / 2 = -(x * t / 2) by ring, Real.sin_neg,
          show (-x) / 2 = -(x / 2) by ring, neg_div_neg_eq, neg_add_eq_sub]
      rw [← integral_add hint_sub hint_x.integrableOn]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [add_comm x Ωe]; ring
    rw [hadd_pos]
    have hb : (0 : ℝ) < 2 / t := by positivity
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ => (Real.sin (x * t / 2) / (x / 2)) ^ 2 * (S (Ωe + x) + S (Ωe - x)))
      0 hb
    simp only [mul_zero] at hchg
    have hrew_u : EqOn
        (fun u : ℝ => (Real.sin ((2 / t * u) * t / 2) / ((2 / t * u) / 2)) ^ 2 *
          (S (Ωe + 2 / t * u) + S (Ωe - 2 / t * u)))
        (fun u : ℝ => t ^ 2 *
          ((Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t))))
        (Set.Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp only
      have harg : 2 / t * u * t / 2 = u := by field_simp [ht.ne']
      have hden : 2 / t * u / 2 = u / t := by field_simp [ht.ne']
      have hmul : 2 / t * u = 2 * u / t := by ring
      rw [harg, hden, hmul]
      field_simp [ht.ne', hu.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hrew_u, integral_const_mul] at hchg
    have hinv : (2 / t)⁻¹ = t / 2 := by field_simp [ht.ne']
    rw [hinv, smul_eq_mul] at hchg
    have hI :
        (∫ x in Set.Ioi (0 : ℝ),
          (Real.sin (x * t / 2) / (x / 2)) ^ 2 * (S (Ωe + x) + S (Ωe - x))) =
          2 * t * ∫ u in Set.Ioi (0 : ℝ),
            (Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t)) := by
      have hmul2 := congrArg (fun z => (2 / t) * z) hchg
      have hL : 2 / t * (t ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
          (Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t))) =
          2 * t * ∫ u in Set.Ioi (0 : ℝ),
            (Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t)) := by
        field_simp [ht.ne']
      have hR : 2 / t * (t / 2 * ∫ x in Set.Ioi (0 : ℝ),
          (Real.sin (x * t / 2) / (x / 2)) ^ 2 * (S (Ωe + x) + S (Ωe - x))) =
          ∫ x in Set.Ioi (0 : ℝ),
            (Real.sin (x * t / 2) / (x / 2)) ^ 2 * (S (Ωe + x) + S (Ωe - x)) := by
        field_simp [ht.ne']
      linarith
    rw [hI]
    field_simp [ht.ne']
  refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  have hlim :
      Tendsto
        (fun t : ℝ => ∫ u in Set.Ioi (0 : ℝ),
          (Real.sin u / u) ^ 2 * (S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t)))
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), (Real.sin u / u) ^ 2 * (S Ωe + S Ωe))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => (2 * M) * (Real.sin u / u) ^ 2) ?_ ?_
      (integrableOn_Ioi_sin_div_sq.const_mul (2 * M)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hq_id : MeasureTheory.QuasiMeasurePreserving (id : ℝ → ℝ)
          (volume.restrict (Set.Ioi 0)) volume :=
        ⟨measurable_id.aemeasurable,
          by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous⟩
      have hq1 : MeasureTheory.QuasiMeasurePreserving (fun u : ℝ => Ωe + 2 * u / t)
          (volume.restrict (Set.Ioi 0)) volume := by
        have hlin : (fun u : ℝ => Ωe + 2 * u / t) = (fun x => x + Ωe) ∘ ((2 / t : ℝ) • ·) ∘ id := by
          funext u; simp [smul_eq_mul]; ring
        rw [hlin]
        exact ((MeasureTheory.measurePreserving_add_right volume Ωe).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_smul volume (by positivity : (2 / t : ℝ) ≠ 0))).comp hq_id
      have hq2 : MeasureTheory.QuasiMeasurePreserving (fun u : ℝ => Ωe - 2 * u / t)
          (volume.restrict (Set.Ioi 0)) volume := by
        have hlin : (fun u : ℝ => Ωe - 2 * u / t) =
            (fun x => x + Ωe) ∘ ((-(2 / t) : ℝ) • ·) ∘ id := by
          funext u; simp [smul_eq_mul]; ring
        rw [hlin]
        have hneg_ne : -(2 / t : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
        exact ((MeasureTheory.measurePreserving_add_right volume Ωe).quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_smul volume hneg_ne)).comp hq_id
      have hm : Measurable fun u : ℝ => (Real.sin u / u) ^ 2 := by fun_prop
      exact hm.aestronglyMeasurable.mul
        ((hS_meas.comp_quasiMeasurePreserving hq1).add (hS_meas.comp_quasiMeasurePreserving hq2))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hle : |S (Ωe + 2 * u / t) + S (Ωe - 2 * u / t)| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hS_bdd (Ωe + 2 * u / t), hS_bdd (Ωe - 2 * u / t)])
      rw [mul_comm (2 * M)]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    · filter_upwards with u
      have hzero : Tendsto (fun t : ℝ => 2 * u / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun t : ℝ => S (Ωe + 2 * u / t)) atTop (𝓝 (S Ωe)) := by
        have hadd : Tendsto (fun t : ℝ => Ωe + 2 * u / t) atTop (𝓝 Ωe) := by
          simpa [add_zero] using (tendsto_const_nhds (x := Ωe)).add hzero
        exact hS_cont.tendsto.comp hadd
      have h2 : Tendsto (fun t : ℝ => S (Ωe - 2 * u / t)) atTop (𝓝 (S Ωe)) := by
        have hsub : Tendsto (fun t : ℝ => Ωe - 2 * u / t) atTop (𝓝 Ωe) := by
          simpa [sub_zero] using (tendsto_const_nhds (x := Ωe)).sub hzero
        exact hS_cont.tendsto.comp hsub
      exact tendsto_const_nhds.mul (h1.add h2)
  have hval : (∫ u in Set.Ioi (0 : ℝ), (Real.sin u / u) ^ 2 * (S Ωe + S Ωe)) =
      Real.pi * S Ωe := by
    rw [integral_mul_const, integral_Ioi_sin_div_sq]; ring
  rw [hval] at hlim
  simpa [mul_assoc] using hlim.const_mul 2

/-- **Zero-frequency dephasing asymptotic limit** (Eq. (13) / `eq:VarianceZeroSpectrum`,
`main.tex:381`): for a bounded integrable spectral density $S$ continuous at $0$ whose inverse
Fourier transform is $G$,
$\lim_{t\to\infty} \frac{1}{t} \int_{-t}^t (t - |\tau|) G(\tau)\,d\tau = 2\pi S(0)$. -/
theorem tendsto_dephasing_variance_div_atTop {S : ℝ → ℝ} {M : ℝ} (hS : Integrable S)
    (hS_bdd : ∀ ω, |S ω| ≤ M) (hS_cont : ContinuousAt S 0)
    {G : ℝ → ℝ} (hG : ∀ τ, autocorrFromSpectrum S τ = (G τ : ℂ)) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ τ in (-t)..t, (t - |τ|) * G τ) atTop (𝓝 (2 * Real.pi * S 0)) := by
  have h0 := tendsto_fejer_spectral_div_atTop hS.aestronglyMeasurable hS_bdd hS_cont
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hmod := modulated_triangle_eq_fejer_spectral_integral hS 0 ht
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero, hG,
    ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at hmod
  have hR := Complex.ofReal_injective hmod
  simp only [sub_zero]
  rw [hR]

/-- Asymptotic exponential $1/e$ dephasing time $\tau_d = [(m_F - m_F')^2 \pi S(0)]^{-1}$
in the short-correlation-time regime $t \gg \tau_c$ (Section II.A (ii), line 390). -/
def longTimeDecayTime (i j : Spin1State) (S0 : ℝ) : ℝ :=
  ((i.mF - j.mF) ^ 2 * Real.pi * S0)⁻¹

/-- At $t = \tau_d$, the asymptotic exponential coherence factor
$\exp(-(m_F - m_F')^2 \pi S(0) t)$ equals $e^{-1}$. -/
theorem longTime_decay_at_tau (i j : Spin1State) (hij : i ≠ j) {S0 : ℝ} (hS0 : 0 < S0) :
    Real.exp (-((i.mF - j.mF) ^ 2 * Real.pi * S0 * longTimeDecayTime i j S0)) =
      Real.exp (-1) := by
  have hdiff : i.mF - j.mF ≠ 0 := by
    cases i <;> cases j <;> simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus]
      <;> first | exact (hij rfl).elim | norm_num
  have hpos : 0 < (i.mF - j.mF) ^ 2 * Real.pi * S0 := by positivity
  congr 1
  rw [longTimeDecayTime]
  field_simp [hpos.ne']

end Papers.arxiv_2311_08508
