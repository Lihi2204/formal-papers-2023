/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang, "A
   Novel Stochastic Interacting Particle-Field Algorithm for 3D Parabolic-Parabolic Keller-Segel
   Chemotaxis System", arXiv:2309.13554, https://arxiv.org/abs/2309.13554, DOI:
   https://doi.org/10.1007/s10915-025-02816-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_13554.SIPFAlgorithm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Numerical Stability, Shifted Quadrature Drift Bounds, and Zero-Mode $O(\delta t)$ Convergence

Unconditional spectral stability of the SIPF concentration update
(lines 408-410, lines 413-415, and `\eqref{est:rhon}`), uniform boundedness of the shifted-grid
history-field quadrature drift (`\eqref{eqn:sp_shft}`), almost-sure pairwise non-collision of
active particles after independent Gaussian diffusion steps in `Alg. 2` (`\label{alg:SIPM-rho}`),
and first-order $O(\delta t)$ convergence of the SIPF zero-mode total chemical concentration
against the continuous ground truth (`\eqref{eq:cint}`–`\eqref{def:c0_err}` and Remark 3.2).

## Main declarations

* `Papers.«arxiv-2309.13554».sipfConcentrationStepSeq`,
  `Papers.«arxiv-2309.13554».sipfConcentrationEquilibrium`: multi-step spectral recursion
  $\hat{c}_n(\omega)$ and equilibrium ceiling $M_c(\omega) = M_\rho / (\|\omega\|^2 + k^2)$.
* `Papers.«arxiv-2309.13554».sipfHistoryMultiplier_pos`,
  `Papers.«arxiv-2309.13554».sipfHistoryMultiplier_lt_one`,
  `Papers.«arxiv-2309.13554».sipfHistoryMultiplier_add_mul_source`: positivity, strict contraction
  $0 < A_c(\omega) < 1$, and exact convex-weight partition $A_c + (\|\omega\|^2 + k^2) B_c = 1$.
* `Papers.«arxiv-2309.13554».norm_sipfEmpiricalFourier_le`: empirical Fourier mass bound
  $\|\hat{\rho}(\omega)\| \le |M|$ (`\eqref{est:rhon}`).
* `Papers.«arxiv-2309.13554».norm_sipfConcentrationStepFourier_le`,
  `Papers.«arxiv-2309.13554».norm_sipfConcentrationStepSeq_le`,
  `Papers.«arxiv-2309.13554».norm_sipfConcentrationStepSeq_empirical_le`,
  `Papers.«arxiv-2309.13554».eventually_norm_sipfConcentrationStepSeq_le`: geometric stability bound
  $\|\hat{c}_n(\omega)\| \le M_c + A_c^n (\|\hat{c}_0(\omega)\| - M_c)$ (lines 413-415), uniform
  time-step-independent particle stability for $k > 0$, and asymptotic contraction to $M_c$.
* `Papers.«arxiv-2309.13554».norm_gradient_sipfGreen3D_shifted_le`,
  `Papers.«arxiv-2309.13554».norm_sipfShiftedFieldDrift_le`: explicit uniform upper bounds on the
  shifted Green's kernel gradient and `sipfShiftedFieldDrift` across all particle positions.
* `Papers.«arxiv-2309.13554».ae_sipfAlg2ParticleStep_ne`,
  `Papers.«arxiv-2309.13554».ae_pairwise_ne_sipfAlg2ParticleStep`: zero-probability coincidence and
  almost-sure pairwise distinctness of updated SIPF particle positions under independent standard
  normal increments when $\mu > 0$ and $\delta t > 0$.
* `Papers.«arxiv-2309.13554».sipfDomainBox`, `Papers.«arxiv-2309.13554».zero_mem_sipfFreqSet`,
  `Papers.«arxiv-2309.13554».integral_sipfFourierSeries_box`: spatial box integral of
  `sipfFourierSeries` over $[-L/2, L/2]^3$ extracting $L^3 \alpha_0$ (`\eqref{eq:cint}`).
* `Papers.«arxiv-2309.13554».sipfEmpiricalFourier_zero`,
  `Papers.«arxiv-2309.13554».sipfConcentrationStepSeq_zero_empirical`: zero-mode empirical mass
  $\hat{\rho}_n(0) = M_0$ and closed-form trajectory-independent SIPF zero-mode recursion.
* `Papers.«arxiv-2309.13554».sipfTotalConcGroundTruth`,
  `Papers.«arxiv-2309.13554».sipfTotalConcApprox`,
  `Papers.«arxiv-2309.13554».sipfTotalConcApprox_eq_stepSeq_re`,
  `Papers.«arxiv-2309.13554».totalConcentrationRelL2Error`,
  `Papers.«arxiv-2309.13554».abs_sipfTotalConc_nodal_error_le`,
  `Papers.«arxiv-2309.13554».abs_sipfTotalConcApprox_sub_groundTruth_le`,
  `Papers.«arxiv-2309.13554».min_le_sipfTotalConcGroundTruth`,
  `Papers.«arxiv-2309.13554».totalConcentrationRelL2Error_sipfTotalConcApprox_le`: ground-truth and
  SIPF total concentration, relative $L^2$ error (`\eqref{def:c0_err}`), positive lower bound
  $\min(c_0, M_0 / k^2) > 0$, and explicit $O(\delta t)$ convergence bound on $[0, T]$.
* `Papers.«arxiv-2309.13554».integral_sipfReconstructField_box`,
  `Papers.«arxiv-2309.13554».sipfAlg3Trajectory`,
  `Papers.«arxiv-2309.13554».sipfAlg3Trajectory_spec_eq_stepSeq`,
  `Papers.«arxiv-2309.13554».integral_sipfReconstructField_alg3Trajectory_eq`,
  `Papers.«arxiv-2309.13554».totalConcentrationRelL2Error_alg3Trajectory_le_of_pos`,
  `Papers.«arxiv-2309.13554».integral_sipfReconstructField_alg3Step_box_eight`: periodic box
  normalization cancelling the $L^3$ volume factor and end-to-end $O(\delta t)$ convergence of
  the spatial box integral of the coupled Alg. 3 SIPF reconstruction.

## Source correspondence

* `arXiv:2309.13554` (`TDKS-JSC-Final.tex`): Section 3, paragraph *Numerical Stability*
  (lines 408-410, lines 413-415, and Eq. (32), lines 406-423), Remark 3.2 (lines
  425-427), and Section 4.2, *Numerical Convergence* (Eqs. (38)–(41),
  lines 518-537).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13554

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set TauCeti
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Spectral Multipliers, Equilibrium Ceiling, and Empirical Fourier Mass Bound -/

/-- Strictly positive spectral history multiplier $0 < A_c(\omega)$ for $\varepsilon, \delta t > 0$.
-/
theorem sipfHistoryMultiplier_pos {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (k : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    0 < sipfHistoryMultiplier ε dt k ω := by
  rw [sipfHistoryMultiplier_def]
  have hnn : 0 ≤ (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) :=
    mul_nonneg (add_nonneg (sq_nonneg ‖ω‖) (sq_nonneg k)) (div_pos hdt hε).le
  exact inv_pos.mpr (by linarith)

/-- Strict spectral contraction $A_c(\omega) < 1$ whenever $\varepsilon > 0$, $\delta t > 0$, and
$k > 0$. -/
theorem sipfHistoryMultiplier_lt_one {ε dt k : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfHistoryMultiplier ε dt k ω < 1 := by
  rw [sipfHistoryMultiplier_def]
  have hpos : 0 < (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) :=
    mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg ‖ω‖) (sq_pos_of_pos hk)) (div_pos hdt hε)
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Strictly positive spectral source multiplier $0 < B_c(\omega)$ when
$k^2 + \varepsilon / \delta t > 0$. -/
theorem sipfSourceMultiplier_pos {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    0 < sipfSourceMultiplier ε dt k ω := by
  rw [sipfSourceMultiplier_def]
  have hden : 0 < ‖ω‖ ^ 2 + k ^ 2 + ε / dt := by
    have hnn := sq_nonneg ‖ω‖
    linarith
  exact inv_pos.mpr hden

/-- Nonnegativity of `sipfSourceMultiplier` when $0 \le k^2 + \varepsilon / \delta t$. -/
theorem sipfSourceMultiplier_nonneg {ε dt k : ℝ} (hβ : 0 ≤ k ^ 2 + ε / dt)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ sipfSourceMultiplier ε dt k ω := by
  rw [sipfSourceMultiplier_def]
  have hden : 0 ≤ ‖ω‖ ^ 2 + k ^ 2 + ε / dt := by
    have hnn := sq_nonneg ‖ω‖
    linarith
  exact inv_nonneg.mpr hden

/-- Algebraic convex-combination identity
$A_c(\omega) + (\|\omega\|^2 + k^2) B_c(\omega) = 1$ for $\varepsilon > 0$ and $\delta t > 0$. -/
theorem sipfHistoryMultiplier_add_mul_source {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (k : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfHistoryMultiplier ε dt k ω + (‖ω‖ ^ 2 + k ^ 2) * sipfSourceMultiplier ε dt k ω = 1 := by
  rw [sipfHistoryMultiplier_def, sipfSourceMultiplier_def]
  have hden1 : 1 + (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) ≠ 0 := by
    have hnn : 0 ≤ (‖ω‖ ^ 2 + k ^ 2) * (dt / ε) :=
      mul_nonneg (add_nonneg (sq_nonneg ‖ω‖) (sq_nonneg k)) (div_pos hdt hε).le
    linarith
  have hden2 : ‖ω‖ ^ 2 + k ^ 2 + ε / dt ≠ 0 := by
    have hnn : 0 ≤ ‖ω‖ ^ 2 + k ^ 2 := add_nonneg (sq_nonneg ‖ω‖) (sq_nonneg k)
    have hdiv : 0 < ε / dt := div_pos hε hdt
    linarith
  field_simp [hε.ne', hdt.ne', hden1, hden2]
  ring

/-- Equilibrium concentration Fourier ceiling $M_c(\omega) = \frac{M_\rho}{\|\omega\|^2 + k^2}$. -/
def sipfConcentrationEquilibrium (k Mρ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Mρ / (‖ω‖ ^ 2 + k ^ 2)

/-- Defining formula for `sipfConcentrationEquilibrium`. -/
@[simp, grind =]
theorem sipfConcentrationEquilibrium_def (k Mρ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    sipfConcentrationEquilibrium k Mρ ω = Mρ / (‖ω‖ ^ 2 + k ^ 2) := by
  rw [sipfConcentrationEquilibrium]

/-- Multi-step spectral concentration sequence $\hat{c}_n(\omega)$ generated recursively from
initial Fourier coefficient `cHat0` and source sequence `ρHat : ℕ → ℂ` (`ρHat (n + 1)` at step
`n + 1`). -/
def sipfConcentrationStepSeq (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3))
    (cHat0 : ℂ) (ρHat : ℕ → ℂ) : ℕ → ℂ
  | 0 => cHat0
  | n + 1 =>
      sipfConcentrationStepFourier ε dt k ω
        (sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n) (ρHat (n + 1))

/-- Initial value `sipfConcentrationStepSeq ... 0 = cHat0`. -/
@[simp, grind =]
theorem sipfConcentrationStepSeq_zero (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3))
    (cHat0 : ℂ) (ρHat : ℕ → ℂ) :
    sipfConcentrationStepSeq ε dt k ω cHat0 ρHat 0 = cHat0 := by
  rw [sipfConcentrationStepSeq]

/-- Successor step of `sipfConcentrationStepSeq`. -/
@[simp, grind =]
theorem sipfConcentrationStepSeq_succ (ε dt k : ℝ) (ω : EuclideanSpace ℝ (Fin 3))
    (cHat0 : ℂ) (ρHat : ℕ → ℂ) (n : ℕ) :
    sipfConcentrationStepSeq ε dt k ω cHat0 ρHat (n + 1) =
      sipfConcentrationStepFourier ε dt k ω
        (sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n) (ρHat (n + 1)) := by
  rw [sipfConcentrationStepSeq]

/-- Empirical Fourier transform bound $\|\hat{\rho}_n(\omega)\| \le |M|$, independent of particle
count $P$, particle positions $X$, and wavevector $\omega$. -/
theorem norm_sipfEmpiricalFourier_le (M : ℝ) {P : ℕ} (X : Fin P → EuclideanSpace ℝ (Fin 3))
    (ω : EuclideanSpace ℝ (Fin 3)) :
    ‖sipfEmpiricalFourier M X ω‖ ≤ |M| := by
  rw [sipfEmpiricalFourier_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    Nat.abs_cast]
  by_cases hP : P = 0
  · subst hP
    simp
  · have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    have hsum : ‖∑ p : Fin P, Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I)‖ ≤ (P : ℝ) := by
      calc
        ‖∑ p : Fin P, Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I)‖
          ≤ ∑ p : Fin P, ‖Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ = ∑ _p : Fin P, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [show -(⟪X p, ω⟫_ℝ : ℂ) * Complex.I = ((-⟪X p, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        _ = (P : ℝ) := by simp
    calc
      |M| / (P : ℝ) * ‖∑ p : Fin P, Complex.exp (-(⟪X p, ω⟫_ℝ : ℂ) * Complex.I)‖
        ≤ |M| / (P : ℝ) * (P : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg M) hPpos.le)
      _ = |M| := div_mul_cancel₀ |M| hPpos.ne'

/-! ### Unconditional Spectral Stability (lines 408-410 and lines 413-415) -/

/-- Single-step contraction inequality: if $\|\hat{\rho}\| \le M_\rho$, then
$\|\hat{c}_n(\omega)\| \le M_c(\omega) + A_c(\omega)(\|\hat{c}_{n-1}(\omega)\| - M_c(\omega))$. -/
theorem norm_sipfConcentrationStepFourier_le {ε dt k Mρ : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (ω : EuclideanSpace ℝ (Fin 3)) {cHatPrev ρHat : ℂ} (hρ : ‖ρHat‖ ≤ Mρ) :
    ‖sipfConcentrationStepFourier ε dt k ω cHatPrev ρHat‖ ≤
      sipfConcentrationEquilibrium k Mρ ω +
        sipfHistoryMultiplier ε dt k ω *
          (‖cHatPrev‖ - sipfConcentrationEquilibrium k Mρ ω) := by
  set A := sipfHistoryMultiplier ε dt k ω
  set B := sipfSourceMultiplier ε dt k ω
  have hA_pos : 0 < A := sipfHistoryMultiplier_pos hε hdt k ω
  have hβ : 0 < k ^ 2 + ε / dt := add_pos (sq_pos_of_pos hk) (div_pos hε hdt)
  have hB_pos : 0 < B := sipfSourceMultiplier_pos hβ ω
  have hωk_pos : 0 < ‖ω‖ ^ 2 + k ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg ‖ω‖) (sq_pos_of_pos hk)
  have hpart : A + (‖ω‖ ^ 2 + k ^ 2) * B = 1 := sipfHistoryMultiplier_add_mul_source hε hdt k ω
  have hB_eq : B * Mρ = (1 - A) * sipfConcentrationEquilibrium k Mρ ω := by
    rw [sipfConcentrationEquilibrium_def]
    have h1 : (‖ω‖ ^ 2 + k ^ 2) * B = 1 - A := by linarith
    field_simp [hωk_pos.ne']
    linarith [congr_arg (· * Mρ) h1]
  have hnormA : ‖(A : ℂ) * cHatPrev‖ = A * ‖cHatPrev‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos]
  have hnormB : ‖(B : ℂ) * ρHat‖ = B * ‖ρHat‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos]
  calc
    ‖sipfConcentrationStepFourier ε dt k ω cHatPrev ρHat‖
      = ‖(A : ℂ) * cHatPrev + (B : ℂ) * ρHat‖ := by
        rw [sipfConcentrationStepFourier_def]
    _ ≤ ‖(A : ℂ) * cHatPrev‖ + ‖(B : ℂ) * ρHat‖ := norm_add_le _ _
    _ = A * ‖cHatPrev‖ + B * ‖ρHat‖ := by rw [hnormA, hnormB]
    _ ≤ A * ‖cHatPrev‖ + B * Mρ := by gcongr
    _ = sipfConcentrationEquilibrium k Mρ ω +
          A * (‖cHatPrev‖ - sipfConcentrationEquilibrium k Mρ ω) := by
        rw [hB_eq]; ring

/-- Multi-step geometric stability bound: if $\|\hat{\rho}_m(\omega)\| \le M_\rho$ for every step
$1 \le m \le n$, then
$\|\hat{c}_n(\omega)\| \le M_c(\omega) + A_c(\omega)^n (\|\hat{c}_0(\omega)\| - M_c(\omega))$ for
all $\varepsilon > 0, \delta t > 0, k > 0$. -/
theorem norm_sipfConcentrationStepSeq_le {ε dt k Mρ : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (ω : EuclideanSpace ℝ (Fin 3)) (cHat0 : ℂ) {ρHat : ℕ → ℂ} (n : ℕ)
    (hρ : ∀ m, 1 ≤ m → m ≤ n → ‖ρHat m‖ ≤ Mρ) :
    ‖sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n‖ ≤
      sipfConcentrationEquilibrium k Mρ ω +
        sipfHistoryMultiplier ε dt k ω ^ n *
          (‖cHat0‖ - sipfConcentrationEquilibrium k Mρ ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA_nn : 0 ≤ sipfHistoryMultiplier ε dt k ω :=
      (sipfHistoryMultiplier_pos hε hdt k ω).le
    have hstep := norm_sipfConcentrationStepFourier_le hε hdt hk ω
      (cHatPrev := sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n)
      (hρ (n + 1) (Nat.succ_pos n) le_rfl)
    have hprev := ih (fun m hm1 hmn ↦ hρ m hm1 (Nat.le_succ_of_le hmn))
    rw [sipfConcentrationStepSeq_succ]
    calc
      ‖sipfConcentrationStepFourier ε dt k ω
          (sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n) (ρHat (n + 1))‖
        ≤ sipfConcentrationEquilibrium k Mρ ω +
            sipfHistoryMultiplier ε dt k ω *
              (‖sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n‖ -
                sipfConcentrationEquilibrium k Mρ ω) := hstep
      _ ≤ sipfConcentrationEquilibrium k Mρ ω +
            sipfHistoryMultiplier ε dt k ω *
              (sipfHistoryMultiplier ε dt k ω ^ n *
                (‖cHat0‖ - sipfConcentrationEquilibrium k Mρ ω)) := by
          gcongr; linarith
      _ = sipfConcentrationEquilibrium k Mρ ω +
            sipfHistoryMultiplier ε dt k ω ^ (n + 1) *
              (‖cHat0‖ - sipfConcentrationEquilibrium k Mρ ω) := by
          rw [pow_succ']; ring

/-- Unconditional particle-empirical spectral stability: for any sequence of $P$-particle
configurations `XSeq : ℕ → Fin P → ℝ³` of total mass $M \ge 0$, every Fourier mode stays uniformly
bounded by $\max(\|\hat{c}_0(\omega)\|, M / (\|\omega\|^2 + k^2))$ for all $n \in \mathbb{N}$,
independently of $\delta t > 0$, $\varepsilon > 0$, $P$, and particle trajectories. -/
theorem norm_sipfConcentrationStepSeq_empirical_le {ε dt k M : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (hM : 0 ≤ M) {P : ℕ} (ω : EuclideanSpace ℝ (Fin 3)) (cHat0 : ℂ)
    (XSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ‖sipfConcentrationStepSeq ε dt k ω cHat0
        (fun m ↦ sipfEmpiricalFourier M (XSeq m) ω) n‖ ≤
      max ‖cHat0‖ (sipfConcentrationEquilibrium k M ω) := by
  have hgeom := norm_sipfConcentrationStepSeq_le (Mρ := M) hε hdt hk ω cHat0 n
    (fun m _ _ ↦ (norm_sipfEmpiricalFourier_le M (XSeq m) ω).trans_eq (abs_of_nonneg hM))
  have hpow_le : sipfHistoryMultiplier ε dt k ω ^ n ≤ 1 :=
    pow_le_one₀ (sipfHistoryMultiplier_pos hε hdt k ω).le
      (sipfHistoryMultiplier_lt_one hε hdt hk ω).le
  have hpow_nn : 0 ≤ sipfHistoryMultiplier ε dt k ω ^ n :=
    pow_nonneg (sipfHistoryMultiplier_pos hε hdt k ω).le n
  rcases le_or_gt ‖cHat0‖ (sipfConcentrationEquilibrium k M ω) with hcmp | hcmp
  · refine hgeom.trans ?_
    have hnonpos : sipfHistoryMultiplier ε dt k ω ^ n *
        (‖cHat0‖ - sipfConcentrationEquilibrium k M ω) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpow_nn (sub_nonpos.mpr hcmp)
    exact (add_le_of_nonpos_right hnonpos).trans (le_max_right _ _)
  · refine hgeom.trans ?_
    have hsub_nn : 0 ≤ ‖cHat0‖ - sipfConcentrationEquilibrium k M ω := sub_nonneg.mpr hcmp.le
    calc
      sipfConcentrationEquilibrium k M ω +
          sipfHistoryMultiplier ε dt k ω ^ n *
            (‖cHat0‖ - sipfConcentrationEquilibrium k M ω)
        ≤ sipfConcentrationEquilibrium k M ω +
            1 * (‖cHat0‖ - sipfConcentrationEquilibrium k M ω) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hpow_le hsub_nn) _
      _ = ‖cHat0‖ := by ring
      _ ≤ max ‖cHat0‖ (sipfConcentrationEquilibrium k M ω) := le_max_left _ _

/-- Asymptotic contraction bound: as $n \to \infty$, the transient initial-condition discrepancy
$A_c(\omega)^n (\|\hat{c}_0(\omega)\| - M_c(\omega))$ vanishes, so for every $\delta > 0$
eventually $\|\hat{c}_n(\omega)\| \le M_c(\omega) + \delta$. -/
theorem eventually_norm_sipfConcentrationStepSeq_le {ε dt k Mρ : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (ω : EuclideanSpace ℝ (Fin 3)) (cHat0 : ℂ) {ρHat : ℕ → ℂ}
    (hρ : ∀ m, 1 ≤ m → ‖ρHat m‖ ≤ Mρ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ‖sipfConcentrationStepSeq ε dt k ω cHat0 ρHat n‖ ≤
        sipfConcentrationEquilibrium k Mρ ω + δ := by
  have hA0 : 0 ≤ sipfHistoryMultiplier ε dt k ω := (sipfHistoryMultiplier_pos hε hdt k ω).le
  have hA1 : sipfHistoryMultiplier ε dt k ω < 1 := sipfHistoryMultiplier_lt_one hε hdt hk ω
  have hlim : Tendsto (fun n : ℕ ↦
      sipfConcentrationEquilibrium k Mρ ω +
        sipfHistoryMultiplier ε dt k ω ^ n *
          (‖cHat0‖ - sipfConcentrationEquilibrium k Mρ ω))
      atTop (𝓝 (sipfConcentrationEquilibrium k Mρ ω)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hA0 hA1).mul_const
        (‖cHat0‖ - sipfConcentrationEquilibrium k Mρ ω))
  have hnhds : Iic (sipfConcentrationEquilibrium k Mρ ω + δ) ∈
      𝓝 (sipfConcentrationEquilibrium k Mρ ω) :=
    Iic_mem_nhds (lt_add_of_pos_right _ hδ)
  filter_upwards [hlim.eventually hnhds] with n hn
  exact (norm_sipfConcentrationStepSeq_le hε hdt hk ω cHat0 n fun m hm _ ↦ hρ m hm).trans hn

/-! ### Uniform Shifted-Quadrature History-Field Drift Bounds -/

private lemma one_add_mul_exp_neg_le_one (x : ℝ) :
    (1 + x) * Real.exp (-x) ≤ 1 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- At every shifted collocation displacement $X + \bar{X} - x_r$, the gradient of `sipfGreen3D`
is uniformly bounded above by $\frac{H^2}{3 \pi L^2}$, removing the $O(\|x\|^{-2})$ pole. -/
theorem norm_gradient_sipfGreen3D_shifted_le {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) (X : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℤ) :
    ‖∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)‖ ≤
      (H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2) := by
  set u := X + sipfSpatialShift L H X - sipfGridPoint L H r
  have hu_ne : u ≠ 0 := shifted_sub_gridPoint_ne_zero hL hH X r
  have hnorm_ge : Real.sqrt 3 * L / (2 * (H : ℝ)) ≤ ‖u‖ :=
    norm_shifted_sub_gridPoint_ge hL hH X r
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hmin_pos : 0 < Real.sqrt 3 * L / (2 * (H : ℝ)) := by positivity
  have hexp_le : (1 + sipfBeta k ε dt * ‖u‖) * Real.exp (-sipfBeta k ε dt * ‖u‖) ≤ 1 := by
    simpa [neg_mul] using one_add_mul_exp_neg_le_one (sipfBeta k ε dt * ‖u‖)
  rw [norm_gradient_sipfGreen3D hβ hu_ne]
  calc
    (1 + sipfBeta k ε dt * ‖u‖) * Real.exp (-sipfBeta k ε dt * ‖u‖) / (4 * Real.pi * ‖u‖ ^ 2)
      ≤ 1 / (4 * Real.pi * ‖u‖ ^ 2) := by
        gcongr
    _ ≤ 1 / (4 * Real.pi * (Real.sqrt 3 * L / (2 * (H : ℝ))) ^ 2) := by
        gcongr
    _ = (H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [hL.ne', hHr.ne', Real.pi_ne_zero]
        ring

/-- Uniform upper bound on the shifted-grid history-field quadrature drift `sipfShiftedFieldDrift`
across all particle positions $X \in \mathbb{R}^3$: if $|c_{n-1}(y)| \le C$ everywhere, then
$\|\mathrm{sipfShiftedFieldDrift}(X)\| \le \frac{|\varepsilon \chi| C L H^2}{3 \pi}$, completely
free of any grid-particle singularity. -/
theorem norm_sipfShiftedFieldDrift_le {L : ℝ} {H : ℕ} (hL : 0 < L) (hH : 0 < H)
    {ε dt k : ℝ} (hβ : 0 < k ^ 2 + ε / dt) (χ : ℝ)
    {cPrev : EuclideanSpace ℝ (Fin 3) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ y, |cPrev y| ≤ C) (X : EuclideanSpace ℝ (Fin 3)) :
    ‖sipfShiftedFieldDrift L H ε dt k χ cPrev X‖ ≤
      |ε * χ| * C * L * (H : ℝ) ^ 2 / (3 * Real.pi) := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hcard : ((sipfGridIndices H).card : ℝ) ≤ (H : ℝ) ^ 3 := by
    rw [card_sipfGridIndices]
    have hle : 2 * (H / 2) ≤ H := Nat.mul_div_le H 2
    exact_mod_cast Nat.pow_le_pow_left hle 3
  rw [sipfShiftedFieldDrift_def, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos (div_pos hL hHr) 3)]
  have hsum : ‖∑ r ∈ sipfGridIndices H,
      cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
        ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)‖ ≤
      (H : ℝ) ^ 3 * (C * ((H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2))) := by
    calc
      ‖∑ r ∈ sipfGridIndices H,
          cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
            ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)‖
        ≤ ∑ r ∈ sipfGridIndices H,
            ‖cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
              ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ sipfGridIndices H, C * ((H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hc _) (norm_gradient_sipfGreen3D_shifted_le hL hH hβ X r)
            (norm_nonneg _) hC
      _ = ((sipfGridIndices H).card : ℝ) * (C * ((H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2))) := by
          simp
      _ ≤ (H : ℝ) ^ 3 * (C * ((H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    |ε * χ| * (L / (H : ℝ)) ^ 3 *
        ‖∑ r ∈ sipfGridIndices H,
          cPrev (sipfGridPoint L H r - sipfSpatialShift L H X) •
            ∇ (sipfGreen3D ε dt k) (X + sipfSpatialShift L H X - sipfGridPoint L H r)‖
      ≤ |ε * χ| * (L / (H : ℝ)) ^ 3 *
          ((H : ℝ) ^ 3 * (C * ((H : ℝ) ^ 2 / (3 * Real.pi * L ^ 2)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |ε * χ| * C * L * (H : ℝ) ^ 2 / (3 * Real.pi) := by
        field_simp [hL.ne', hHr.ne', Real.pi_ne_zero]

/-! ### Almost-Sure Pairwise Particle Non-Collision Under Gaussian Diffusion -/

private lemma stdGaussian_singleton_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    stdGaussian E ({v} : Set E) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton (μ := (volume : Measure E)) v)

private lemma measure_smul_stdGaussian_eq_zero {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {ξ : Ω → E} (hξ : HasLaw ξ (stdGaussian E) P)
    {σ : ℝ} (hσ : σ ≠ 0) (z : E) :
    P {ω | σ • ξ ω = z} = 0 := by
  have hset : {ω | σ • ξ ω = z} = ξ ⁻¹' {σ⁻¹ • z} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, inv_smul_smul₀ hσ], fun h ↦ by rw [h, smul_inv_smul₀ hσ]⟩
  rw [hset, ← Measure.map_apply_of_aemeasurable hξ.aemeasurable (measurableSet_singleton _),
    hξ.map_eq, stdGaussian_singleton_eq_zero]

private lemma ae_ne_of_indepFun_stdGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {ξ₁ ξ₂ : Ω → E} (h₁ : HasLaw ξ₁ (stdGaussian E) P) (h₂ : HasLaw ξ₂ (stdGaussian E) P)
    (hindep : ξ₁ ⟂ᵢ[P] ξ₂) {σ : ℝ} (hσ : σ ≠ 0) (a₁ a₂ : E) :
    ∀ᵐ ω ∂P, a₁ + σ • ξ₁ ω ≠ a₂ + σ • ξ₂ ω := by
  rw [ae_iff]
  have hjoint : P.map (fun ω ↦ (ξ₁ ω, ξ₂ ω)) = (stdGaussian E).prod (stdGaussian E) := by
    rw [hindep.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable, h₁.map_eq, h₂.map_eq]
  let S : Set (E × E) := {uv | a₁ + σ • uv.1 = a₂ + σ • uv.2}
  have hS_meas : MeasurableSet S :=
    isClosed_eq (continuous_const.add (continuous_const.smul continuous_fst))
      (continuous_const.add (continuous_const.smul continuous_snd)) |>.measurableSet
  have hpre : {ω | ¬a₁ + σ • ξ₁ ω ≠ a₂ + σ • ξ₂ ω} = (fun ω ↦ (ξ₁ ω, ξ₂ ω)) ⁻¹' S := by
    ext ω; simp [S]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (h₁.aemeasurable.prodMk h₂.aemeasurable) hS_meas,
    hjoint, Measure.prod_apply hS_meas]
  have hslice : ∀ u : E, stdGaussian E (Prod.mk u ⁻¹' S) = 0 := fun u ↦ by
    have hsub : Prod.mk u ⁻¹' S = {v : E | σ • v = a₁ + σ • u - a₂} := by
      ext v
      simp only [S, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h ↦ eq_sub_of_add_eq' h.symm, fun h ↦ by rw [h, add_sub_cancel]⟩
    rw [hsub]
    exact measure_smul_stdGaussian_eq_zero ⟨measurable_id.aemeasurable, Measure.map_id⟩ hσ
      (a₁ + σ • u - a₂)
  simp [hslice]

/-- Two distinct particles $p \neq q$ updated by `sipfAlg2ParticleStep` with independent 3D
standard Gaussian increments `ξ p, ξ q` and positive diffusivity $\mu > 0$, $\delta t > 0$ collide
with probability zero (`∀ᵐ ω ∂P, X_{n+1}^p(ω) ≠ X_{n+1}^q(ω)`), even if their prior positions or
deterministic drifts coincide. -/
theorem ae_sipfAlg2ParticleStep_ne {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (L : ℝ) (H : ℕ) {μ dt : ℝ} (hμ : 0 < μ) (hdt : 0 < dt)
    (χ ε k M : ℝ) {P : ℕ} (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin 3))
    {ξ : Fin P → Ω → EuclideanSpace ℝ (Fin 3)}
    {p q : Fin P} (hp : HasLaw (ξ p) (stdGaussian (EuclideanSpace ℝ (Fin 3))) ν)
    (hq : HasLaw (ξ q) (stdGaussian (EuclideanSpace ℝ (Fin 3))) ν)
    (hindep : ξ p ⟂ᵢ[ν] ξ q) :
    ∀ᵐ ω ∂ν,
      sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) p ≠
        sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) q := by
  have hσ : Real.sqrt (2 * μ * dt) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simpa only [sipfAlg2ParticleStep_def] using
    ae_ne_of_indepFun_stdGaussian hp hq hindep hσ
      (X p + sipfDirectParticleDrift ε dt k χ M X p +
        sipfShiftedFieldDrift L H ε dt k χ cPrev (X p))
      (X q + sipfDirectParticleDrift ε dt k χ M X q +
        sipfShiftedFieldDrift L H ε dt k χ cPrev (X q))

/-- Joint almost-sure pairwise non-collision across the entire $P$-particle ensemble after one
`sipfAlg2ParticleStep` update driven by mutually independent 3D standard normal increments
(`iIndepFun ξ ν`) when $\mu > 0$ and $\delta t > 0$. -/
theorem ae_pairwise_ne_sipfAlg2ParticleStep {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (L : ℝ) (H : ℕ) {μ dt : ℝ} (hμ : 0 < μ) (hdt : 0 < dt)
    (χ ε k M : ℝ) {P : ℕ} (cPrev : EuclideanSpace ℝ (Fin 3) → ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin 3))
    {ξ : Fin P → Ω → EuclideanSpace ℝ (Fin 3)}
    (hlaw : ∀ p, HasLaw (ξ p) (stdGaussian (EuclideanSpace ℝ (Fin 3))) ν)
    (hindep : iIndepFun ξ ν) :
    ∀ᵐ ω ∂ν, Pairwise fun p q ↦
      sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) p ≠
        sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) q := by
  have hall : ∀ p : Fin P, ∀ q : Fin P,
      ∀ᵐ ω ∂ν, p ≠ q →
        sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) p ≠
          sipfAlg2ParticleStep L H μ χ ε dt k M cPrev X (fun r ↦ ξ r ω) q := fun p q ↦ by
    by_cases hpq : p = q
    · subst hpq; exact ae_of_all _ fun _ h ↦ False.elim (h rfl)
    · filter_upwards [ae_sipfAlg2ParticleStep_ne L H hμ hdt χ ε k M cPrev X
        (hlaw p) (hlaw q) (hindep.indepFun hpq)] with ω hne _
      exact hne
  simpa only [Pairwise, ae_all_iff] using hall

/-! ### Spatial Box Integral of Truncated Fourier Series and Zero-Mode Extraction -/

/-- Three-dimensional computational cube $[-L/2, L/2]^3 \subseteq \mathbb{R}^3$. -/
def sipfDomainBox (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ a, x a ∈ Set.Icc (-L / 2) (L / 2)}

/-- Defining formula for `sipfDomainBox`. -/
theorem sipfDomainBox_def (L : ℝ) :
    sipfDomainBox L = {x | ∀ a, x a ∈ Set.Icc (-L / 2) (L / 2)} := by rw [sipfDomainBox]

/-- Coordinatewise membership characterization of `sipfDomainBox`. -/
@[simp, grind =]
theorem mem_sipfDomainBox_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ sipfDomainBox L ↔ ∀ a, x a ∈ Set.Icc (-L / 2) (L / 2) := by
  rw [sipfDomainBox, Set.mem_ofPred_eq]

/-- The zero multi-index belongs to `sipfFreqSet H` for every $H \in \mathbb{N}$. -/
theorem zero_mem_sipfFreqSet (H : ℕ) : (0 : Fin 3 → ℤ) ∈ sipfFreqSet H := by
  rw [mem_sipfFreqSet_iff]; exact fun _ ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

private lemma isCompact_sipfDomainBox (L : ℝ) : IsCompact (sipfDomainBox L) := by
  have heq : sipfDomainBox L = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ''
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-L / 2) (L / 2)) := by
    ext x; simp only [Set.mem_image, Set.mem_univ_pi, mem_sipfDomainBox_iff]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ a ↦ hxy ▸ hy a⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma integral_cexp_mode_Icc {L : ℝ} (hL : 0 < L) (m : ℤ) :
    ∫ u in Set.Icc (-L / 2) (L / 2),
        Complex.exp (((2 * Real.pi * (m : ℝ) * u / L : ℝ) : ℂ) * Complex.I) =
      if m = 0 then (L : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]; push_cast; ring
  · set c : ℂ := ((2 * Real.pi * (m : ℝ) / L : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm))
      hL.ne')) Complex.I_ne_zero
    have hEq : (fun u : ℝ ↦ Complex.exp (((2 * Real.pi * (m : ℝ) * u / L : ℝ) : ℂ) * Complex.I)) =
        fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) := by ext u; dsimp only [c]; push_cast; ring_nf
    let F : ℝ → ℂ := fun u ↦ c⁻¹ * Complex.exp (c * (u : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt F (Complex.exp (c * (u : ℂ))) u := fun u _ ↦
      ((Complex.hasDerivAt_exp (c * (u : ℂ))).comp u
        (Complex.ofRealCLM.hasDerivAt.const_mul c)).const_mul c⁻¹ |>.congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; field_simp [hc])
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
        volume (-L / 2) (L / 2) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        |>.intervalIntegrable _ _
    rw [hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpos : c * ((L / 2 : ℝ) : ℂ) = (m : ℂ) * Real.pi * Complex.I := by
      dsimp only [c]; push_cast; field_simp [hLc]
    have hneg : c * ((-L / 2 : ℝ) : ℂ) = -((m : ℂ) * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; field_simp [hLc]
    have hexp : Complex.exp ((m : ℂ) * Real.pi * Complex.I) =
        Complex.exp (-((m : ℂ) * Real.pi * Complex.I)) := by
      conv_lhs => rw [show (m : ℂ) * Real.pi * Complex.I =
        -((m : ℂ) * Real.pi * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp only [F]; rw [hpos, hneg, hexp, sub_self]

private lemma integral_cexp_freqVec_box {L : ℝ} (hL : 0 < L) (j : Fin 3 → ℤ) :
    ∫ x in sipfDomainBox L, Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I) =
      if j = 0 then ((L ^ 3 : ℝ) : ℂ) else 0 := by
  let e : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding]
  have hpre : e ⁻¹' sipfDomainBox L = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-L / 2) (L / 2) := by
    ext y; simp only [Set.mem_preimage, mem_sipfDomainBox_iff, Set.mem_univ_pi]; rfl
  have hvol : (volume : Measure (Fin 3 → ℝ)).restrict
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-L / 2) (L / 2)) =
      Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Icc (-L / 2) (L / 2)) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let g : Fin 3 → ℝ → ℂ := fun a u ↦
    Complex.exp (((2 * Real.pi * (j a : ℝ) * u / L : ℝ) : ℂ) * Complex.I)
  have hfun : (fun y : Fin 3 → ℝ ↦ Complex.exp ((⟪e y, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I)) =
      fun y : Fin 3 → ℝ ↦ ∏ a : Fin 3, g a (y a) := by
    ext y; simp only [inner_sipfFreqVec, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]; rfl
  rw [hpre, hvol, hfun, MeasureTheory.integral_fintype_prod_eq_prod g]
  simp_rw [g, integral_cexp_mode_Icc hL]
  split_ifs with hj
  · subst hj; simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; push_cast; rfl
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hj
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right_iff.mpr fun h ↦ absurd h ha)

/-- Integrating `sipfFourierSeries L H α` over $[-L/2, L/2]^3$ kills every nonzero Fourier mode
and extracts $L^3 \alpha_0$. -/
theorem integral_sipfFourierSeries_box {L : ℝ} (hL : 0 < L) (H : ℕ) (α : (Fin 3 → ℤ) → ℂ) :
    ∫ x in sipfDomainBox L, sipfFourierSeries L H α x = ((L ^ 3 : ℝ) : ℂ) * α 0 := by
  have hint : ∀ j ∈ sipfFreqSet H, IntegrableOn
      (fun x ↦ α j * Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I))
      (sipfDomainBox L) volume := fun j _ ↦
    (continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)))
      |>.continuousOn.integrableOn_compact (isCompact_sipfDomainBox L)
  simp_rw [sipfFourierSeries_apply]; rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ j ∈ sipfFreqSet H,
      ∫ x in sipfDomainBox L, α j * Complex.exp ((⟪x, sipfFreqVec L j⟫_ℝ : ℂ) * Complex.I) =
        if j = 0 then ((L ^ 3 : ℝ) : ℂ) * α 0 else 0 := fun j _ ↦ by
    rw [MeasureTheory.integral_const_mul, integral_cexp_freqVec_box hL j]
    split_ifs with hj <;> [subst hj; skip] <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (sipfFreqSet H) (0 : Fin 3 → ℤ)]
  simp [zero_mem_sipfFreqSet H]

/-! ### Closed-Form Zero-Mode SIPF Recursion and First-Order $O(\delta t)$ Error Bounds -/

/-- At zero wavevector $\omega = 0$, the empirical particle Fourier transform equals the exact
total mass $M_0$ for any $P > 0$ and any configuration `X : Fin P → ℝ³`. -/
theorem sipfEmpiricalFourier_zero {P : ℕ} (hP : 0 < P) (M₀ : ℝ)
    (X : Fin P → EuclideanSpace ℝ (Fin 3)) :
    sipfEmpiricalFourier M₀ X 0 = (M₀ : ℂ) := by
  have hPc : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [sipfEmpiricalFourier_def]
  simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; field_simp [hPc]

/-- Closed-form trajectory-independent zero-mode SIPF recursion: for $P > 0$, $\varepsilon > 0$,
$\delta t > 0$, $k > 0$, and any particle trajectory `XSeq`, the discrete zero-mode spectral state
at step $n$ equals $(c_0 - M_0 / k^2)(1 + k^2 \delta t / \varepsilon)^{-n} + M_0 / k^2$. -/
theorem sipfConcentrationStepSeq_zero_empirical {P : ℕ} {ε dt k : ℝ} (hP : 0 < P)
    (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (M₀ c₀ : ℝ)
    (XSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    sipfConcentrationStepSeq ε dt k 0 (c₀ : ℂ)
        (fun m ↦ sipfEmpiricalFourier M₀ (XSeq m) 0) n =
      (((c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ n + M₀ / k ^ 2 : ℝ) : ℂ) := by
  have hk2 : k ^ 2 ≠ 0 := (sq_pos_of_pos hk).ne'
  induction n with
  | zero => rw [sipfConcentrationStepSeq_zero]; push_cast; simp [sub_add_cancel]
  | succ n ih =>
    rw [sipfConcentrationStepSeq_succ, ih, sipfEmpiricalFourier_zero hP M₀ (XSeq (n + 1)),
      sipfConcentrationStepFourier_def]
    have hA0 : sipfHistoryMultiplier ε dt k 0 = (1 + k ^ 2 * (dt / ε))⁻¹ := by
      simp [sipfHistoryMultiplier_def]
    have hpart := sipfHistoryMultiplier_add_mul_source hε hdt k 0
    rw [norm_zero, sq, mul_zero, zero_add] at hpart
    have hB0 : sipfSourceMultiplier ε dt k 0 * M₀ =
        (1 - (1 + k ^ 2 * (dt / ε))⁻¹) * (M₀ / k ^ 2) := by
      rw [show sipfSourceMultiplier ε dt k 0 * M₀ =
          (k ^ 2 * sipfSourceMultiplier ε dt k 0) * (M₀ / k ^ 2) by field_simp [hk2],
        show k ^ 2 * sipfSourceMultiplier ε dt k 0 = 1 - (1 + k ^ 2 * (dt / ε))⁻¹ by
          linarith [hA0]]
    exact_mod_cast (show sipfHistoryMultiplier ε dt k 0 *
        ((c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ n + M₀ / k ^ 2) +
        sipfSourceMultiplier ε dt k 0 * M₀ =
      (c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ (n + 1) + M₀ / k ^ 2 by
      rw [hA0, hB0, pow_succ']; ring)

/-- Continuous ground-truth total chemical concentration
$c_{\mathbf{0}}(t) = (c_0 - M_0 / k^2) e^{-(k^2 / \varepsilon) t} + M_0 / k^2$. -/
def sipfTotalConcGroundTruth (ε k M₀ c₀ t : ℝ) : ℝ :=
  (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2

/-- Unapplied function-form definition of `sipfTotalConcGroundTruth`. -/
theorem sipfTotalConcGroundTruth_def (ε k M₀ c₀ : ℝ) :
    sipfTotalConcGroundTruth ε k M₀ c₀ =
      fun t ↦ (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2 := by
  funext t; rw [sipfTotalConcGroundTruth]

/-- Pointwise evaluation of `sipfTotalConcGroundTruth`. -/
@[simp, grind =]
theorem sipfTotalConcGroundTruth_apply (ε k M₀ c₀ t : ℝ) :
    sipfTotalConcGroundTruth ε k M₀ c₀ t =
      (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2 := by
  rw [sipfTotalConcGroundTruth]

/-- Step-interpolated SIPF zero-mode total concentration approximation $\tilde{c}_{\mathbf{0}}(t) =
(c_0 - M_0 / k^2)(1 + k^2 \delta t / \varepsilon)^{-\lfloor t / \delta t \rfloor_+} + M_0 / k^2$. -/
def sipfTotalConcApprox (ε dt k M₀ c₀ : ℝ) (t : ℝ) : ℝ :=
  (c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ ⌊t / dt⌋₊ + M₀ / k ^ 2

/-- Unapplied function-form definition of `sipfTotalConcApprox`. -/
theorem sipfTotalConcApprox_def (ε dt k M₀ c₀ : ℝ) :
    sipfTotalConcApprox ε dt k M₀ c₀ =
      fun t ↦ (c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ ⌊t / dt⌋₊ + M₀ / k ^ 2 := by
  funext t; rw [sipfTotalConcApprox]

/-- Pointwise evaluation of `sipfTotalConcApprox`. -/
@[simp, grind =]
theorem sipfTotalConcApprox_apply (ε dt k M₀ c₀ t : ℝ) :
    sipfTotalConcApprox ε dt k M₀ c₀ t =
      (c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ ⌊t / dt⌋₊ + M₀ / k ^ 2 := by
  rw [sipfTotalConcApprox]

/-- For every particle trajectory `XSeq` ($P > 0, \varepsilon > 0, \delta t > 0, k > 0$),
`sipfTotalConcApprox` equals the real part of the SIPF zero-mode recursion at step
$\lfloor t / \delta t \rfloor_+$. -/
theorem sipfTotalConcApprox_eq_stepSeq_re {P : ℕ} {ε dt k : ℝ} (hP : 0 < P)
    (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (M₀ c₀ : ℝ)
    (XSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sipfTotalConcApprox ε dt k M₀ c₀ t =
      (sipfConcentrationStepSeq ε dt k 0 (c₀ : ℂ)
        (fun m ↦ sipfEmpiricalFourier M₀ (XSeq m) 0) ⌊t / dt⌋₊).re := by
  rw [sipfConcentrationStepSeq_zero_empirical hP hε hdt hk M₀ c₀ XSeq ⌊t / dt⌋₊,
    Complex.ofReal_re, sipfTotalConcApprox_apply]

/-- Root-mean-square relative $L^2$ error of an approximated total concentration trajectory
`cApprox` against `cTrue` over $[0, T]$. -/
def totalConcentrationRelL2Error (T : ℝ) (cApprox cTrue : ℝ → ℝ) : ℝ :=
  Real.sqrt (T⁻¹ * ∫ t in (0 : ℝ)..T, (|cApprox t - cTrue t| / |cTrue t|) ^ 2)

/-- Defining formula for `totalConcentrationRelL2Error`. -/
@[simp, grind =]
theorem totalConcentrationRelL2Error_def (T : ℝ) (cApprox cTrue : ℝ → ℝ) :
    totalConcentrationRelL2Error T cApprox cTrue =
      Real.sqrt (T⁻¹ * ∫ t in (0 : ℝ)..T, (|cApprox t - cTrue t| / |cTrue t|) ^ 2) := by
  rw [totalConcentrationRelL2Error]

private lemma inv_one_add_sub_exp_neg_bounds {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (1 + u)⁻¹ ∧ (1 + u)⁻¹ - Real.exp (-u) ≤ u ^ 2 / 2 := by
  have h1u : 0 < 1 + u := by linarith
  refine ⟨Real.exp_neg u ▸ inv_anti₀ h1u (by linarith [Real.add_one_le_exp u]), ?_⟩
  have hdiv_le : (1 + u)⁻¹ - Real.exp (-u) ≤ 1 - (1 + u) * Real.exp (-u) := by
    rw [show (1 + u)⁻¹ - Real.exp (-u) = (1 - (1 + u) * Real.exp (-u)) / (1 + u) by
      field_simp [h1u.ne']]
    exact div_le_self (sub_nonneg.mpr (one_add_mul_exp_neg_le_one u)) (by linarith)
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (1 - (1 + s) * Real.exp (-s))
  have hg_deriv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt g (s * (1 - Real.exp (-s))) s := fun s _ ↦ by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
      simpa using ((hasDerivAt_id s).pow 2).div_const 2
    exact (hsq.sub ((((hasDerivAt_id s).const_add 1).mul (hasDerivAt_neg s).exp).const_sub 1))
      |>.congr_deriv (by simp only [id_eq]; ring)
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ s * (1 - Real.exp (-s))) volume 0 u :=
    (continuous_id.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))
      |>.intervalIntegrable 0 u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_int
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, s * (1 - Real.exp (-s)) :=
    intervalIntegral.integral_nonneg hu fun s hs ↦
      mul_nonneg hs.1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.1])))
  have hgu : 0 ≤ g u := by linarith [hftc, show g 0 = 0 by simp [g]]
  dsimp only [g] at hgu; linarith

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) : 0 ≤ a ^ n - b ^ n ∧ a ^ n - b ^ n ≤ (n : ℝ) * (a - b) := by
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba n), ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + b ^ n * (a - b) := by
          rw [pow_succ', pow_succ']; ring
      _ ≤ 1 * ((n : ℝ) * (a - b)) + 1 * (a - b) := add_le_add
          (mul_le_mul ha1 ih (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba n)) zero_le_one)
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 (hba.trans ha1)) (sub_nonneg.mpr hba))
      _ = ((n + 1 : ℕ) : ℝ) * (a - b) := by push_cast; ring

/-- Discrete-time nodal error bound between the closed-form SIPF zero-mode iterate at $t_n =
n \delta t$ and `sipfTotalConcGroundTruth`: the error at step $n$ is at most
$|c_0 - M_0 / k^2| \cdot \frac{n}{2} (k^2 \delta t / \varepsilon)^2$. -/
theorem abs_sipfTotalConc_nodal_error_le {ε dt k : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (M₀ c₀ : ℝ) (n : ℕ) :
    |(c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ n + M₀ / k ^ 2 -
        sipfTotalConcGroundTruth ε k M₀ c₀ ((n : ℝ) * dt)| ≤
      |c₀ - M₀ / k ^ 2| * ((n : ℝ) * (k ^ 2 * (dt / ε)) ^ 2 / 2) := by
  set u : ℝ := k ^ 2 * (dt / ε)
  have hu_pos : 0 < u := mul_pos (sq_pos_of_pos hk) (div_pos hdt hε)
  obtain ⟨hba, hdiff⟩ := inv_one_add_sub_exp_neg_bounds hu_pos.le
  obtain ⟨hpow_nn, hpow_le⟩ := pow_sub_pow_le_mul_sub (Real.exp_pos (-u)).le hba
    (inv_le_one_of_one_le₀ (by linarith)) n
  have hexp_pow : Real.exp (-(k ^ 2 / ε) * ((n : ℝ) * dt)) = Real.exp (-u) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [u]; field_simp [hε.ne']
  rw [sipfTotalConcGroundTruth_apply, hexp_pow,
    show (c₀ - M₀ / k ^ 2) * (1 + u)⁻¹ ^ n + M₀ / k ^ 2 -
        ((c₀ - M₀ / k ^ 2) * Real.exp (-u) ^ n + M₀ / k ^ 2) =
      (c₀ - M₀ / k ^ 2) * ((1 + u)⁻¹ ^ n - Real.exp (-u) ^ n) by ring,
    abs_mul, abs_of_nonneg hpow_nn]
  exact (mul_le_mul_of_nonneg_left (hpow_le.trans
    (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n))) (abs_nonneg _)).trans_eq (by ring)

/-- First-order $O(\delta t)$ nodal error bound on $[0, T]$ when $n \delta t \le T$. -/
theorem abs_sipfTotalConc_nodal_error_le_of_le {ε dt k T : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (M₀ c₀ : ℝ) {n : ℕ} (hnT : (n : ℝ) * dt ≤ T) :
    |(c₀ - M₀ / k ^ 2) * (1 + k ^ 2 * (dt / ε))⁻¹ ^ n + M₀ / k ^ 2 -
        sipfTotalConcGroundTruth ε k M₀ c₀ ((n : ℝ) * dt)| ≤
      (|c₀ - M₀ / k ^ 2| * T * k ^ 4 / (2 * ε ^ 2)) * dt := by
  refine (abs_sipfTotalConc_nodal_error_le hε hdt hk M₀ c₀ n).trans ?_
  rw [show |c₀ - M₀ / k ^ 2| * ((n : ℝ) * (k ^ 2 * (dt / ε)) ^ 2 / 2) =
      (|c₀ - M₀ / k ^ 2| * k ^ 4 / (2 * ε ^ 2) * dt) * ((n : ℝ) * dt) by field_simp [hε.ne'],
    show (|c₀ - M₀ / k ^ 2| * T * k ^ 4 / (2 * ε ^ 2)) * dt =
      (|c₀ - M₀ / k ^ 2| * k ^ 4 / (2 * ε ^ 2) * dt) * T by ring]
  exact mul_le_mul_of_nonneg_left hnT (by positivity)

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -a + -(b - a) = -b by ring]]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
    (by linarith [Real.add_one_le_exp (-(b - a))])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one).trans_eq (one_mul _)

/-- Uniform pointwise $O(\delta t)$ error bound for `sipfTotalConcApprox` across the entire
continuous interval $[0, T]$ without any grid-divisibility assumption on $T / \delta t$. -/
theorem abs_sipfTotalConcApprox_sub_groundTruth_le {ε dt k T : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (hk : 0 < k) (M₀ c₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |sipfTotalConcApprox ε dt k M₀ c₀ t - sipfTotalConcGroundTruth ε k M₀ c₀ t| ≤
      |c₀ - M₀ / k ^ 2| * (T * k ^ 4 / (2 * ε ^ 2) + k ^ 2 / ε) * dt := by
  set n : ℕ := ⌊t / dt⌋₊
  have hndt_le_t : (n : ℝ) * dt ≤ t := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht.1 hdt.le))
  have ht_lt : t < ((n : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))
  have hnodal := abs_sipfTotalConc_nodal_error_le_of_le hε hdt hk M₀ c₀ (hndt_le_t.trans ht.2)
  have hlam : 0 < k ^ 2 / ε := div_pos (sq_pos_of_pos hk) hε
  have hlip : |Real.exp (-(k ^ 2 / ε) * ((n : ℝ) * dt)) - Real.exp (-(k ^ 2 / ε) * t)| ≤
      (k ^ 2 / ε) * dt := by
    simpa only [neg_mul] using (abs_exp_neg_sub_le
      (mul_nonneg hlam.le (mul_nonneg (Nat.cast_nonneg n) hdt.le))
      (mul_le_mul_of_nonneg_left hndt_le_t hlam.le)).trans
      (by nlinarith : (k ^ 2 / ε) * t - (k ^ 2 / ε) * ((n : ℝ) * dt) ≤ (k ^ 2 / ε) * dt)
  have hcont : |sipfTotalConcGroundTruth ε k M₀ c₀ ((n : ℝ) * dt) -
        sipfTotalConcGroundTruth ε k M₀ c₀ t| ≤ |c₀ - M₀ / k ^ 2| * ((k ^ 2 / ε) * dt) := by
    rw [sipfTotalConcGroundTruth_apply, sipfTotalConcGroundTruth_apply,
      show (c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * ((n : ℝ) * dt)) + M₀ / k ^ 2 -
          ((c₀ - M₀ / k ^ 2) * Real.exp (-(k ^ 2 / ε) * t) + M₀ / k ^ 2) =
        (c₀ - M₀ / k ^ 2) * (Real.exp (-(k ^ 2 / ε) * ((n : ℝ) * dt)) -
          Real.exp (-(k ^ 2 / ε) * t)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  rw [sipfTotalConcApprox_apply]
  exact ((abs_sub_le _ _ _).trans (add_le_add hnodal hcont)).trans_eq (by ring)

/-- Strict positivity and uniform lower bound of `sipfTotalConcGroundTruth` on $[0, \infty)$:
whenever $\varepsilon > 0$, $k > 0$, $M_0 > 0$, and $c_0 > 0$, $\min(c_0, M_0 / k^2) > 0$
lower-bounds both $c_{\mathbf{0}}(t)$ and $|c_{\mathbf{0}}(t)|$ for all $t \ge 0$. -/
theorem min_le_sipfTotalConcGroundTruth {ε k M₀ c₀ : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (hM₀ : 0 < M₀) (hc₀ : 0 < c₀) :
    0 < min c₀ (M₀ / k ^ 2) ∧ ∀ t, 0 ≤ t →
      min c₀ (M₀ / k ^ 2) ≤ sipfTotalConcGroundTruth ε k M₀ c₀ t ∧
        min c₀ (M₀ / k ^ 2) ≤ |sipfTotalConcGroundTruth ε k M₀ c₀ t| := by
  refine ⟨lt_min hc₀ (div_pos hM₀ (sq_pos_of_pos hk)), fun t ht ↦ ?_⟩
  set θ : ℝ := Real.exp (-(k ^ 2 / ε) * t)
  have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (sq_pos_of_pos hk) hε).le) ht)
  have hle : min c₀ (M₀ / k ^ 2) ≤ sipfTotalConcGroundTruth ε k M₀ c₀ t := by
    rw [sipfTotalConcGroundTruth_apply]
    calc min c₀ (M₀ / k ^ 2) = θ * min c₀ (M₀ / k ^ 2) + (1 - θ) * min c₀ (M₀ / k ^ 2) := by ring
      _ ≤ θ * c₀ + (1 - θ) * (M₀ / k ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hθ1))
      _ = (c₀ - M₀ / k ^ 2) * θ + M₀ / k ^ 2 := by ring
  exact ⟨hle, hle.trans (le_abs_self _)⟩

/-- Explicit first-order $O(\delta t)$ bound on the root-mean-square relative total-concentration
error `totalConcentrationRelL2Error` over $[0, T]$ whenever $|c_{\mathbf{0}}(t)| \ge c_{\min} > 0$
on $[0, T]$. -/
theorem totalConcentrationRelL2Error_sipfTotalConcApprox_le {ε dt k T M₀ c₀ c_min : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (hT : 0 < T) (hc_min : 0 < c_min)
    (hlower : ∀ t ∈ Set.Icc 0 T, c_min ≤ |sipfTotalConcGroundTruth ε k M₀ c₀ t|) :
    totalConcentrationRelL2Error T (sipfTotalConcApprox ε dt k M₀ c₀)
        (sipfTotalConcGroundTruth ε k M₀ c₀) ≤
      (|c₀ - M₀ / k ^ 2| * (T * k ^ 4 / (2 * ε ^ 2) + k ^ 2 / ε) / c_min) * dt := by
  set E : ℝ := (|c₀ - M₀ / k ^ 2| * (T * k ^ 4 / (2 * ε ^ 2) + k ^ 2 / ε) / c_min) * dt
  let f : ℝ → ℝ := fun t ↦
    (|sipfTotalConcApprox ε dt k M₀ c₀ t - sipfTotalConcGroundTruth ε k M₀ c₀ t| /
      |sipfTotalConcGroundTruth ε k M₀ c₀ t|) ^ 2
  have hE_nn : 0 ≤ E := by positivity
  have hfle : ∀ t ∈ Set.Icc 0 T, f t ≤ E ^ 2 := fun t ht ↦ by
    have hnum := abs_sipfTotalConcApprox_sub_groundTruth_le hε hdt hk M₀ c₀ ht
    have hquot : |sipfTotalConcApprox ε dt k M₀ c₀ t - sipfTotalConcGroundTruth ε k M₀ c₀ t| /
        |sipfTotalConcGroundTruth ε k M₀ c₀ t| ≤ E :=
      ((div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hc_min (hlower t ht))).trans_eq (by ring)
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (abs_nonneg _)) hquot 2
  have hfloor_meas : Measurable (fun t : ℝ ↦ ⌊t / dt⌋₊) :=
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp (measurable_id.div_const dt)
  have hApprox_meas : Measurable (sipfTotalConcApprox ε dt k M₀ c₀) := by
    rw [sipfTotalConcApprox_def]
    exact (measurable_const.mul ((measurable_of_countable _).comp hfloor_meas)).add measurable_const
  have hTrue_meas : Measurable (sipfTotalConcGroundTruth ε k M₀ c₀) := by
    rw [sipfTotalConcGroundTruth_def]; exact Continuous.measurable (by fun_prop)
  have hf_meas : Measurable f :=
    ((continuous_abs.measurable.comp (hApprox_meas.sub hTrue_meas)).div
      (continuous_abs.measurable.comp hTrue_meas)).pow_const 2
  have hint : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := E ^ 2)).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hfle t ⟨ht.1.le, ht.2⟩
  have hint_le : ∫ t in (0 : ℝ)..T, f t ≤ T * E ^ 2 :=
    (intervalIntegral.integral_mono_on hT.le hint intervalIntegrable_const hfle).trans_eq
      (by simp [intervalIntegral.integral_const, smul_eq_mul])
  rw [totalConcentrationRelL2Error_def]
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, Real.sqrt_sq hE_nn])

/-- Self-contained positive-regime $O(\delta t)$ bound on `totalConcentrationRelL2Error`: for any
$\varepsilon > 0, \delta t > 0, k > 0, T > 0, M_0 > 0, c_0 > 0$, substituting
$c_{\min} = \min(c_0, M_0 / k^2) > 0$ yields an unconditional first-order error bound in
$\delta t$. -/
theorem totalConcentrationRelL2Error_sipfTotalConcApprox_le_of_pos {ε dt k T M₀ c₀ : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (hT : 0 < T) (hM₀ : 0 < M₀) (hc₀ : 0 < c₀) :
    totalConcentrationRelL2Error T (sipfTotalConcApprox ε dt k M₀ c₀)
        (sipfTotalConcGroundTruth ε k M₀ c₀) ≤
      (|c₀ - M₀ / k ^ 2| * (T * k ^ 4 / (2 * ε ^ 2) + k ^ 2 / ε) /
        min c₀ (M₀ / k ^ 2)) * dt := by
  obtain ⟨hmin_pos, hmin_le⟩ := min_le_sipfTotalConcGroundTruth hε hk hM₀ hc₀
  exact totalConcentrationRelL2Error_sipfTotalConcApprox_le hε hdt hk hT hmin_pos
    fun t ht ↦ (hmin_le t ht.1).2

/-! ### Coupled Algorithm 3 Trajectory and Box-Integral Convergence Bridge -/

/-- Integrating `sipfReconstructField L H cHat` over the periodic computational cube
`[-L/2, L/2]^3` for `L > 0` recovers `Re (cHat 0)` cleanly, cancelling the `L^3` volume factor
from `integral_sipfFourierSeries_box`. -/
theorem integral_sipfReconstructField_box {L : ℝ} (hL : 0 < L) (H : ℕ)
    (cHat : (Fin 3 → ℤ) → ℂ) :
    ∫ x in sipfDomainBox L, sipfReconstructField L H cHat x = (cHat 0).re := by
  have hcont : Continuous (fun x ↦ sipfFourierSeries L H cHat x) := by
    rw [sipfFourierSeries_def]
    fun_prop
  have hint : IntegrableOn (fun x ↦ sipfFourierSeries L H cHat x) (sipfDomainBox L) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_sipfDomainBox L)
  have hre : ∫ x in sipfDomainBox L, (sipfFourierSeries L H cHat x).re =
      (∫ x in sipfDomainBox L, sipfFourierSeries L H cHat x).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint
  simp_rw [sipfReconstructField_apply]
  rw [MeasureTheory.integral_const_mul, hre, integral_sipfFourierSeries_box hL H cHat]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
  field_simp [hL3]

/-- Coupled multi-step SIPF state sequence `(X_n, cHat_{n-1}, cHat_n)` generated from initial
particle configuration `X₀` and initial spectral concentration coefficients `cHat₀` under driving
noise sequence `ξSeq : ℕ → Fin P → ℝ³`: step `n = 1` evolves `X₁` by Euler-Maruyama on `c₀`
(`sipfAlg3Step` with `c_{n-2} = c₀` and `c_{n-1} = c₀`), and each step `n ≥ 1` advances from step
`n` to `n + 1` via `sipfAlg3Step`. -/
def sipfAlg3Trajectory (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) (cHat₀ : (Fin 3 → ℤ) → ℂ)
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) :
    ℕ → (Fin P → EuclideanSpace ℝ (Fin 3)) × ((Fin 3 → ℤ) → ℂ) × ((Fin 3 → ℤ) → ℂ)
  | 0 => (X₀, cHat₀, cHat₀)
  | n + 1 =>
      let st := sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq n
      let res := sipfAlg3Step L H μ χ ε dt k M st.1 st.2.1 st.2.2 (ξSeq n)
      (res.1, st.2.2, res.2)

/-- Initial state of `sipfAlg3Trajectory`. -/
@[simp, grind =]
theorem sipfAlg3Trajectory_zero (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) (cHat₀ : (Fin 3 → ℤ) → ℂ)
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) :
    sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq 0 = (X₀, cHat₀, cHat₀) := by
  rw [sipfAlg3Trajectory]

/-- Successor state of `sipfAlg3Trajectory`. -/
@[simp, grind =]
theorem sipfAlg3Trajectory_succ (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) (cHat₀ : (Fin 3 → ℤ) → ℂ)
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq (n + 1) =
      let st := sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq n
      let res := sipfAlg3Step L H μ χ ε dt k M st.1 st.2.1 st.2.2 (ξSeq n)
      (res.1, st.2.2, res.2) := by
  rw [sipfAlg3Trajectory]

/-- Exact spectral equivalence between the coupled trajectory `sipfAlg3Trajectory` and the
per-mode spectral recursion `sipfConcentrationStepSeq`: at every step `n` and wavevector index `j`,
the spectral coefficient `(sipfAlg3Trajectory ... n).2.2 j` equals
`sipfConcentrationStepSeq ε dt k (sipfFreqVec L j) (cHat₀ j) ... n`. -/
theorem sipfAlg3Trajectory_spec_eq_stepSeq (L : ℝ) (H : ℕ) (μ χ ε dt k M : ℝ) {P : ℕ}
    (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) (cHat₀ : (Fin 3 → ℤ) → ℂ)
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (n : ℕ) (j : Fin 3 → ℤ) :
    (sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq n).2.2 j =
      sipfConcentrationStepSeq ε dt k (sipfFreqVec L j) (cHat₀ j)
        (fun m ↦ sipfEmpiricalFourier M
          (sipfAlg3Trajectory L H μ χ ε dt k M X₀ cHat₀ ξSeq m).1 (sipfFreqVec L j))
        n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sipfAlg3Trajectory_succ, sipfConcentrationStepSeq_succ, sipfAlg3Trajectory_succ]
    dsimp only
    rw [sipfAlg3Step_def]
    dsimp only
    rw [ih]

/-- Bridge theorem connecting the coupled Algorithm 3 spatial field reconstruction directly to the
zero-mode total concentration `sipfTotalConcApprox`: for `L > 0`, `P > 0`, `ε > 0`, `dt > 0`,
`k > 0`, any resolution `H`, any initial particle ensemble `X₀`, any initial spectral state
`cHat₀` with `cHat₀ 0 = (c₀ : ℂ)`, and any noise sequence `ξSeq`, the box integral of
`sipfReconstructField` over `sipfDomainBox L` at step `⌊t / dt⌋₊` equals
`sipfTotalConcApprox ε dt k M₀ c₀ t`. -/
theorem integral_sipfReconstructField_alg3Trajectory_eq {L : ℝ} (hL : 0 < L) (H : ℕ)
    (μ χ : ℝ) {ε dt k : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (M₀ : ℝ) {P : ℕ}
    (hP : 0 < P) (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) (c₀ : ℝ)
    {cHat₀ : (Fin 3 → ℤ) → ℂ} (hcHat0 : cHat₀ 0 = (c₀ : ℂ))
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ∫ x in sipfDomainBox L,
        sipfReconstructField L H
          (sipfAlg3Trajectory L H μ χ ε dt k M₀ X₀ cHat₀ ξSeq ⌊t / dt⌋₊).2.2 x =
      sipfTotalConcApprox ε dt k M₀ c₀ t := by
  rw [integral_sipfReconstructField_box hL H _,
    sipfAlg3Trajectory_spec_eq_stepSeq L H μ χ ε dt k M₀ X₀ cHat₀ ξSeq ⌊t / dt⌋₊ 0]
  have hfreq0 : sipfFreqVec L (0 : Fin 3 → ℤ) = 0 := by
    ext a; simp [sipfFreqVec_apply]
  rw [hfreq0, hcHat0, sipfTotalConcApprox_eq_stepSeq_re hP hε hdt hk M₀ c₀ _ t]

/-- End-to-end $O(\delta t)$ total-concentration convergence of the coupled Algorithm 3 SIPF
trajectory over $[0, T]$: integrating the reconstructed field `sipfReconstructField` of
`sipfAlg3Trajectory` over `sipfDomainBox L` yields `totalConcentrationRelL2Error` at most
$O(\delta t)$ relative to `sipfTotalConcGroundTruth`, with exact box normalization at every box
size $L > 0$. -/
theorem totalConcentrationRelL2Error_alg3Trajectory_le_of_pos {L : ℝ} (hL : 0 < L) (H : ℕ)
    (μ χ : ℝ) {ε dt k T M₀ c₀ : ℝ} (hε : 0 < ε) (hdt : 0 < dt) (hk : 0 < k) (hT : 0 < T)
    (hM₀ : 0 < M₀) (hc₀ : 0 < c₀) {P : ℕ} (hP : 0 < P)
    (X₀ : Fin P → EuclideanSpace ℝ (Fin 3)) {cHat₀ : (Fin 3 → ℤ) → ℂ} (hcHat0 : cHat₀ 0 = (c₀ : ℂ))
    (ξSeq : ℕ → Fin P → EuclideanSpace ℝ (Fin 3)) :
    totalConcentrationRelL2Error T
        (fun t ↦ ∫ x in sipfDomainBox L,
          sipfReconstructField L H
            (sipfAlg3Trajectory L H μ χ ε dt k M₀ X₀ cHat₀ ξSeq ⌊t / dt⌋₊).2.2 x)
        (sipfTotalConcGroundTruth ε k M₀ c₀) ≤
      (|c₀ - M₀ / k ^ 2| * (T * k ^ 4 / (2 * ε ^ 2) + k ^ 2 / ε) /
        min c₀ (M₀ / k ^ 2)) * dt := by
  have hfn : (fun t ↦ ∫ x in sipfDomainBox L,
        sipfReconstructField L H
          (sipfAlg3Trajectory L H μ χ ε dt k M₀ X₀ cHat₀ ξSeq ⌊t / dt⌋₊).2.2 x) =
      sipfTotalConcApprox ε dt k M₀ c₀ :=
    funext fun t ↦ integral_sipfReconstructField_alg3Trajectory_eq hL H μ χ hε hdt hk M₀ hP
      X₀ c₀ hcHat0 ξSeq t
  rw [hfn]
  exact totalConcentrationRelL2Error_sipfTotalConcApprox_le_of_pos hε hdt hk hT hM₀ hc₀

/-- Concrete step-1 periodic box check on the benchmark cube `L = 8` (`L^3 = 512`): starting from
`c₀ = 0`, mass `M₀`, and `P > 0` particles, the `sipfDomainBox 8` integral of the reconstructed
step-1 concentration field equals `M₀ / (k ^ 2 + ε / dt)` (and not `512 * ...`). -/
theorem integral_sipfReconstructField_alg3Step_box_eight (H : ℕ) (μ χ ε dt k M₀ : ℝ)
    {P : ℕ} (hP : 0 < P) (XPrev ξ : Fin P → EuclideanSpace ℝ (Fin 3)) :
    ∫ x in sipfDomainBox 8,
        sipfReconstructField 8 H
          (sipfAlg3Step 8 H μ χ ε dt k M₀ XPrev 0 0 ξ).2 x =
      M₀ / (k ^ 2 + ε / dt) := by
  rw [integral_sipfReconstructField_box (by norm_num : (0 : ℝ) < 8) H _, sipfAlg3Step_def]
  have hfreq0 : sipfFreqVec 8 (0 : Fin 3 → ℤ) = 0 := by
    ext a; simp [sipfFreqVec_apply]
  dsimp only
  rw [hfreq0, Pi.zero_apply, sipfEmpiricalFourier_zero hP M₀, sipfConcentrationStepFourier_def,
    mul_zero, zero_add, sipfSourceMultiplier_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [inv_mul_eq_div, add_comm (k ^ 2) (ε / dt)]

end Papers.arxiv_2309_13554
