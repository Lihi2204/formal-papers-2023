module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase–Amplitude Oscillator Networks

Lean 4 formalization under standard Lean axioms of the second-order phase–amplitude network
reduction, averaged phase-difference and isostable dynamics, synchronous and antisynchronous
equilibria, synchronous Jacobian spectral decomposition, Hurwitz stability criteria, and
coupling-induced restabilization for pairs of identical planar oscillators with linear voltage
coupling from Stephen Coombes, Mustafa Şayli, Rüdiger Thul, Rachel Nicks, Mason A. Porter, and
Yi Ming Lai, *Oscillatory networks: Insights from piecewise-linear modeling*, `arXiv:2308.09655`
(Section 5 and Appendix E of `SIAMRevMaintex-arxiv.tex`).

## Main declarations

- **Bivariate and averaged phase–amplitude interaction functions**:
  - `Papers.«arxiv-2308.09655».phaseAmpBivH1` ..
    `Papers.«arxiv-2308.09655».phaseAmpBivH6`: the six bivariate phase–amplitude interaction
    functions $h_1, \ldots, h_6$ associated with limit-cycle voltage waveform $v^\gamma$, Floquet
    voltage component $p^v$, and first- and second-order phase/isostable response components
    $\mathcal{Z}^v, \mathcal{I}^v, \mathcal{B}^v, \mathcal{C}^v$.
  - `Papers.«arxiv-2308.09655».phaseAmp_linearCoupling_phase_expansion`,
    `Papers.«arxiv-2308.09655».phaseAmp_linearCoupling_amp_expansion`,
    `Papers.«arxiv-2308.09655».phaseAmp_planarLinearCoupling_dotProduct`: exact algebraic
    expansions decomposing linear $v$-component diffusive coupling $\sigma(v_2 - v_1)$ with
    $v_i = v^\gamma(\theta_i) + \psi_i p^v(\theta_i)$ into the second-order reduced interaction
    sum plus the exact cubic-order remainder.
  - `Papers.«arxiv-2308.09655».phaseAmpH1` ..
    `Papers.«arxiv-2308.09655».phaseAmpH6`: the six $2\pi$-averaged interaction functions
    $H_k(y) = (2\pi)^{-1} \int_0^{2\pi} h_k(s, y + s)\,ds$.
  - `Papers.«arxiv-2308.09655».periodic_phaseAmpH1` ..
    `Papers.«arxiv-2308.09655».periodic_phaseAmpH6`,
    `Papers.«arxiv-2308.09655».phaseAmpH1_zero`,
    `Papers.«arxiv-2308.09655».phaseAmpH4_zero`,
    `Papers.«arxiv-2308.09655».phaseAmpH2_zero_eq_neg_H3`,
    `Papers.«arxiv-2308.09655».phaseAmpH5_zero_eq_neg_H6`: $2\pi$-periodicity and exact
    zero-lag identities $H_1(0) = 0$, $H_4(0) = 0$, $H_2(0) = -H_3(0)$, and $H_5(0) = -H_6(0)$.
- **Averaged three-dimensional phase–amplitude system and equilibria**:
  - `Papers.«arxiv-2308.09655».phaseAmpDiffRHS`: right-hand side of the averaged
    $(\chi, \psi_1, \psi_2)$ phase–amplitude ODE on `Fin 3 → ℝ`.
  - `Papers.«arxiv-2308.09655».phaseAmpDiffRHS_zero_eq_zero`,
    `Papers.«arxiv-2308.09655».phaseAmpDiffRHS_phaseAmpH_zero`,
    `Papers.«arxiv-2308.09655».phaseAmpDiffRHS_antisync_eq_zero`: exact synchronous
    $[0, 0, 0]^\top$ and antisynchronous $[\pi, \psi^*, \psi^*]^\top$ equilibria.
- **Synchronous Jacobian, spectral factorization, Hurwitz stability, and restabilization**:
  - `Papers.«arxiv-2308.09655».phaseAmpSyncJacobian`,
    `Papers.«arxiv-2308.09655».hasFDerivAt_phaseAmpDiffRHS_zero`,
    `Papers.«arxiv-2308.09655».fderiv_phaseAmpDiffRHS_zero`,
    `Papers.«arxiv-2308.09655».hasFDerivAt_phaseAmpDiffRHS_phaseAmpH_zero`: synchronous
    Jacobian matrix $J$ and proof that $J$ is the exact Fréchet derivative of `phaseAmpDiffRHS` at
    the origin.
  - `Papers.«arxiv-2308.09655».phaseAmpSyncJacobian_mulVec_symm`,
    `Papers.«arxiv-2308.09655».charpoly_phaseAmpSyncJacobian`: symmetric amplitude mode
    $J [0, 1, 1]^\top = \kappa [0, 1, 1]^\top$ and exact factorization of the cubic characteristic
    polynomial into $(X - \kappa)$ times a quadratic factor.
  - `Papers.«arxiv-2308.09655».isHurwitzStable_phaseAmpSyncJacobian_iff`,
    `Papers.«arxiv-2308.09655».isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos`,
    `Papers.«arxiv-2308.09655».isHurwitzStable_phaseAmpSyncJacobian_phaseOnly`: exact Hurwitz
    stability criteria for arbitrary $\sigma \in \mathbb{R}$, for $\sigma > 0$, and in the
    phase-only limit $H_3(0) = H_4'(0) = H_6(0) = 0$.
  - `Papers.«arxiv-2308.09655».erratum_phaseAmp_stability_neg_sigma`: counterexample for
    $\sigma < 0$ when $\sigma$ is divided out of the third stability inequality without a sign
    guard.
  - `Papers.«arxiv-2308.09655».exists_phaseAmp_restabilization_of_phaseOnly_unstable`:
    concrete limit-cycle waveform realization where $\kappa < 0$ and $H_1'(0) < 0$ (so phase-only
    reduction predicts instability for all $\sigma > 0$), yet increasing $\sigma$ past a critical
    coupling $\sigma_c > 0$ restabilizes the synchronous state.

## Source correspondence

Corresponds to `SIAMRevMaintex-arxiv.tex`:
- Section 5 (`\label{PWLPhaseAmplitudenetworkfromalism}`, lines 1060–1167) and Appendix E
  (`\label{sec:PhasAmpInteraction}`, lines 2491–2507):
  - Linear $v$-component coupling (`\label{phaseisostablenetworkPWLcoupling1}`, lines 1076–1085)
    and second-order reduced network (`\label{phaseisostablenetworkPWLcoupling4}`, lines 1086–1092)
    with explicit bivariate interaction functions (Appendix E, lines 2495–2505):
    `phaseAmpBivH1` .. `phaseAmpBivH6`, `phaseAmp_linearCoupling_phase_expansion`,
    `phaseAmp_linearCoupling_amp_expansion`, `phaseAmp_planarLinearCoupling_dotProduct`.
  - Averaging over $[0, 2\pi]$ and averaged three-dimensional $(\chi, \psi_1, \psi_2)$ system
    (`\label{phaseisostablenetworkPWLcoupling7}`, lines 1095–1104):
    `phaseAmpH1` .. `phaseAmpH6`, `periodic_phaseAmpH1` .. `periodic_phaseAmpH6`,
    `phaseAmpDiffRHS`, `phaseAmpDiffRHS_zero_eq_zero`.
  - Zero-lag linear-coupling relations (line 1127) and synchronous Jacobian
    (`\label{Jacobsecondorder}`, lines 1121–1127):
    `phaseAmpH1_zero`, `phaseAmpH4_zero`, `phaseAmpH2_zero_eq_neg_H3`, `phaseAmpH5_zero_eq_neg_H6`,
    `phaseAmpSyncJacobian`, `hasFDerivAt_phaseAmpDiffRHS_zero`,
    `hasFDerivAt_phaseAmpDiffRHS_phaseAmpH_zero`.
  - Synchronous eigenvalue criteria and phase-only reduction (lines 1127–1132):
    `phaseAmpSyncJacobian_mulVec_symm`, `charpoly_phaseAmpSyncJacobian`,
    `isHurwitzStable_phaseAmpSyncJacobian_iff`, `isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos`,
    `isHurwitzStable_phaseAmpSyncJacobian_phaseOnly`, `erratum_phaseAmp_stability_neg_sigma`.
  - Antisynchronous shared-isostable equilibrium (lines 1133–1136):
    `phaseAmpDiffRHS_antisync_eq_zero`.
  - Coupling-strength restabilization of synchrony beyond phase-only theory (lines 1138–1147):
    `exists_phaseAmp_restabilization_of_phaseOnly_unstable`.

## Formalization notes

In Section 5 (lines 1075 and 1128–1129 of `SIAMRevMaintex-arxiv.tex`, `arXiv:2308.09655`), the
coupling strength satisfies $|\sigma| \ll 1$ (allowing either sign of $\sigma$), while the third
synchronous stability inequality is written $H_1'(0)(\kappa - 2\sigma H_6(0)) +
2\sigma H_3(0) H_4'(0) < 0$ by dividing a factor of $2\sigma$ out of the quadratic constant term
$-2\sigma\bigl(H_1'(0)(\kappa - 2\sigma H_6(0)) + 2\sigma H_3(0) H_4'(0)\bigr) > 0$. For
$\sigma > 0$ the stated condition is exact (`isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos`); for
arbitrary $\sigma \in \mathbb{R}$ the sharp condition retains the factor $\sigma$
(`isHurwitzStable_phaseAmpSyncJacobian_iff`), and `erratum_phaseAmp_stability_neg_sigma` exhibits a
smooth $2\pi$-periodic realization with $\sigma = -1/10$ where all three inequalities of lines
1128–1129 hold while $1/5 > 0$ is an eigenvalue of $J$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix MeasureTheory Polynomial

namespace Papers.arxiv_2308_09655

/-! ### 1. Six Bivariate and Averaged Phase–Amplitude Interaction Functions -/

section InteractionFunctions

/-- First bivariate phase–amplitude interaction function
$h_1(\theta_1, \theta_2) = \mathcal{Z}^v(\theta_1)(v^\gamma(\theta_2) - v^\gamma(\theta_1))$
for linear diffusive coupling through the voltage component. -/
def phaseAmpBivH1 (Zv vγ : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Zv θ₁ * (vγ θ₂ - vγ θ₁)

/-- Second bivariate phase–amplitude interaction function
$h_2(\theta_1, \theta_2) = \mathcal{B}^v(\theta_1)(v^\gamma(\theta_2) - v^\gamma(\theta_1))
- \mathcal{Z}^v(\theta_1) p^v(\theta_1)$. -/
def phaseAmpBivH2 (Zv Bv vγ pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Bv θ₁ * (vγ θ₂ - vγ θ₁) - Zv θ₁ * pv θ₁

/-- Third bivariate phase–amplitude interaction function
$h_3(\theta_1, \theta_2) = \mathcal{Z}^v(\theta_1) p^v(\theta_2)$. -/
def phaseAmpBivH3 (Zv pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Zv θ₁ * pv θ₂

/-- Fourth bivariate phase–amplitude interaction function
$h_4(\theta_1, \theta_2) = \mathcal{I}^v(\theta_1)(v^\gamma(\theta_2) - v^\gamma(\theta_1))$. -/
def phaseAmpBivH4 (Iv vγ : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Iv θ₁ * (vγ θ₂ - vγ θ₁)

/-- Fifth bivariate phase–amplitude interaction function
$h_5(\theta_1, \theta_2) = \mathcal{C}^v(\theta_1)(v^\gamma(\theta_2) - v^\gamma(\theta_1))
- \mathcal{I}^v(\theta_1) p^v(\theta_1)$. -/
def phaseAmpBivH5 (Iv Cv vγ pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Cv θ₁ * (vγ θ₂ - vγ θ₁) - Iv θ₁ * pv θ₁

/-- Sixth bivariate phase–amplitude interaction function
$h_6(\theta_1, \theta_2) = \mathcal{I}^v(\theta_1) p^v(\theta_2)$. -/
def phaseAmpBivH6 (Iv pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  Iv θ₁ * pv θ₂

theorem phaseAmpBivH1_def (Zv vγ : ℝ → ℝ) :
    phaseAmpBivH1 Zv vγ = fun θ₁ θ₂ ↦ Zv θ₁ * (vγ θ₂ - vγ θ₁) := rfl

theorem phaseAmpBivH2_def (Zv Bv vγ pv : ℝ → ℝ) :
    phaseAmpBivH2 Zv Bv vγ pv =
      fun θ₁ θ₂ ↦ Bv θ₁ * (vγ θ₂ - vγ θ₁) - Zv θ₁ * pv θ₁ := rfl

theorem phaseAmpBivH3_def (Zv pv : ℝ → ℝ) :
    phaseAmpBivH3 Zv pv = fun θ₁ θ₂ ↦ Zv θ₁ * pv θ₂ := rfl

theorem phaseAmpBivH4_def (Iv vγ : ℝ → ℝ) :
    phaseAmpBivH4 Iv vγ = fun θ₁ θ₂ ↦ Iv θ₁ * (vγ θ₂ - vγ θ₁) := rfl

theorem phaseAmpBivH5_def (Iv Cv vγ pv : ℝ → ℝ) :
    phaseAmpBivH5 Iv Cv vγ pv =
      fun θ₁ θ₂ ↦ Cv θ₁ * (vγ θ₂ - vγ θ₁) - Iv θ₁ * pv θ₁ := rfl

theorem phaseAmpBivH6_def (Iv pv : ℝ → ℝ) :
    phaseAmpBivH6 Iv pv = fun θ₁ θ₂ ↦ Iv θ₁ * pv θ₂ := rfl

@[simp, grind =]
theorem phaseAmpBivH1_apply (Zv vγ : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH1 Zv vγ θ₁ θ₂ = Zv θ₁ * (vγ θ₂ - vγ θ₁) := rfl

@[simp, grind =]
theorem phaseAmpBivH2_apply (Zv Bv vγ pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH2 Zv Bv vγ pv θ₁ θ₂ = Bv θ₁ * (vγ θ₂ - vγ θ₁) - Zv θ₁ * pv θ₁ := rfl

@[simp, grind =]
theorem phaseAmpBivH3_apply (Zv pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH3 Zv pv θ₁ θ₂ = Zv θ₁ * pv θ₂ := rfl

@[simp, grind =]
theorem phaseAmpBivH4_apply (Iv vγ : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH4 Iv vγ θ₁ θ₂ = Iv θ₁ * (vγ θ₂ - vγ θ₁) := rfl

@[simp, grind =]
theorem phaseAmpBivH5_apply (Iv Cv vγ pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH5 Iv Cv vγ pv θ₁ θ₂ = Cv θ₁ * (vγ θ₂ - vγ θ₁) - Iv θ₁ * pv θ₁ := rfl

@[simp, grind =]
theorem phaseAmpBivH6_apply (Iv pv : ℝ → ℝ) (θ₁ θ₂ : ℝ) :
    phaseAmpBivH6 Iv pv θ₁ θ₂ = Iv θ₁ * pv θ₂ := rfl

/-- Exact algebraic decomposition of the phase-response coupling product
$(\mathcal{Z}^v(\theta_1) + \mathcal{B}^v(\theta_1)\psi_1)\,\sigma(v_2 - v_1)$ with
$v_i = v^\gamma(\theta_i) + \psi_i p^v(\theta_i)$ into the second-order interaction sum
$\sigma(h_1 + \psi_1 h_2 + \psi_2 h_3)$ plus the exact cubic-order remainder
$\sigma \mathcal{B}^v(\theta_1)\psi_1\bigl(\psi_2 p^v(\theta_2) - \psi_1 p^v(\theta_1)\bigr)$. -/
theorem phaseAmp_linearCoupling_phase_expansion
    (Zv Bv vγ pv : ℝ → ℝ) (σ θ₁ θ₂ ψ₁ ψ₂ : ℝ) :
    (Zv θ₁ + Bv θ₁ * ψ₁) * (σ * ((vγ θ₂ + ψ₂ * pv θ₂) - (vγ θ₁ + ψ₁ * pv θ₁))) =
      σ * (phaseAmpBivH1 Zv vγ θ₁ θ₂ + ψ₁ * phaseAmpBivH2 Zv Bv vγ pv θ₁ θ₂ +
        ψ₂ * phaseAmpBivH3 Zv pv θ₁ θ₂) +
      σ * Bv θ₁ * ψ₁ * (ψ₂ * pv θ₂ - ψ₁ * pv θ₁) := by
  simp only [phaseAmpBivH1_apply, phaseAmpBivH2_apply, phaseAmpBivH3_apply]
  ring

/-- Exact algebraic decomposition of the isostable-response coupling product
$(\mathcal{I}^v(\theta_1) + \mathcal{C}^v(\theta_1)\psi_1)\,\sigma(v_2 - v_1)$ with
$v_i = v^\gamma(\theta_i) + \psi_i p^v(\theta_i)$ into the second-order interaction sum
$\sigma(h_4 + \psi_1 h_5 + \psi_2 h_6)$ plus the exact cubic-order remainder
$\sigma \mathcal{C}^v(\theta_1)\psi_1\bigl(\psi_2 p^v(\theta_2) - \psi_1 p^v(\theta_1)\bigr)$. -/
theorem phaseAmp_linearCoupling_amp_expansion
    (Iv Cv vγ pv : ℝ → ℝ) (σ θ₁ θ₂ ψ₁ ψ₂ : ℝ) :
    (Iv θ₁ + Cv θ₁ * ψ₁) * (σ * ((vγ θ₂ + ψ₂ * pv θ₂) - (vγ θ₁ + ψ₁ * pv θ₁))) =
      σ * (phaseAmpBivH4 Iv vγ θ₁ θ₂ + ψ₁ * phaseAmpBivH5 Iv Cv vγ pv θ₁ θ₂ +
        ψ₂ * phaseAmpBivH6 Iv pv θ₁ θ₂) +
      σ * Cv θ₁ * ψ₁ * (ψ₂ * pv θ₂ - ψ₁ * pv θ₁) := by
  simp only [phaseAmpBivH4_apply, phaseAmpBivH5_apply, phaseAmpBivH6_apply]
  ring

/-- For planar linear coupling through the first ($v$) coordinate $g = [\sigma(v_2 - v_1), 0]^\top$,
the Euclidean dot product with any planar response vector $[R^v, R^w]^\top$ projects onto the $v$
component $R^v \cdot \sigma(v_2 - v_1)$. -/
theorem phaseAmp_planarLinearCoupling_dotProduct (Rv Rw σ v₁ v₂ : ℝ) :
    ![Rv, Rw] ⬝ᵥ ![σ * (v₂ - v₁), 0] = Rv * (σ * (v₂ - v₁)) := by
  simp [dotProduct]

/-- First averaged phase–amplitude interaction function
$H_1(y) = (2\pi)^{-1} \int_0^{2\pi} h_1(s, y + s)\,ds$. -/
noncomputable def phaseAmpH1 (Zv vγ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH1 Zv vγ s (y + s)

/-- Second averaged phase–amplitude interaction function
$H_2(y) = (2\pi)^{-1} \int_0^{2\pi} h_2(s, y + s)\,ds$. -/
noncomputable def phaseAmpH2 (Zv Bv vγ pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH2 Zv Bv vγ pv s (y + s)

/-- Third averaged phase–amplitude interaction function
$H_3(y) = (2\pi)^{-1} \int_0^{2\pi} h_3(s, y + s)\,ds$. -/
noncomputable def phaseAmpH3 (Zv pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH3 Zv pv s (y + s)

/-- Fourth averaged phase–amplitude interaction function
$H_4(y) = (2\pi)^{-1} \int_0^{2\pi} h_4(s, y + s)\,ds$. -/
noncomputable def phaseAmpH4 (Iv vγ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH4 Iv vγ s (y + s)

/-- Fifth averaged phase–amplitude interaction function
$H_5(y) = (2\pi)^{-1} \int_0^{2\pi} h_5(s, y + s)\,ds$. -/
noncomputable def phaseAmpH5 (Iv Cv vγ pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH5 Iv Cv vγ pv s (y + s)

/-- Sixth averaged phase–amplitude interaction function
$H_6(y) = (2\pi)^{-1} \int_0^{2\pi} h_6(s, y + s)\,ds$. -/
noncomputable def phaseAmpH6 (Iv pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  Dynamics.phaseAverage fun s ↦ phaseAmpBivH6 Iv pv s (y + s)

theorem phaseAmpH1_def (Zv vγ : ℝ → ℝ) (y : ℝ) :
    phaseAmpH1 Zv vγ y = Dynamics.phaseAverage fun s ↦ phaseAmpBivH1 Zv vγ s (y + s) := rfl

theorem phaseAmpH2_def (Zv Bv vγ pv : ℝ → ℝ) (y : ℝ) :
    phaseAmpH2 Zv Bv vγ pv y =
      Dynamics.phaseAverage fun s ↦ phaseAmpBivH2 Zv Bv vγ pv s (y + s) := rfl

theorem phaseAmpH3_def (Zv pv : ℝ → ℝ) (y : ℝ) :
    phaseAmpH3 Zv pv y = Dynamics.phaseAverage fun s ↦ phaseAmpBivH3 Zv pv s (y + s) := rfl

theorem phaseAmpH4_def (Iv vγ : ℝ → ℝ) (y : ℝ) :
    phaseAmpH4 Iv vγ y = Dynamics.phaseAverage fun s ↦ phaseAmpBivH4 Iv vγ s (y + s) := rfl

theorem phaseAmpH5_def (Iv Cv vγ pv : ℝ → ℝ) (y : ℝ) :
    phaseAmpH5 Iv Cv vγ pv y =
      Dynamics.phaseAverage fun s ↦ phaseAmpBivH5 Iv Cv vγ pv s (y + s) := rfl

theorem phaseAmpH6_def (Iv pv : ℝ → ℝ) (y : ℝ) :
    phaseAmpH6 Iv pv y = Dynamics.phaseAverage fun s ↦ phaseAmpBivH6 Iv pv s (y + s) := rfl

/-- The averaged interaction function $H_1$ is $2\pi$-periodic whenever the limit-cycle voltage
waveform $v^\gamma$ is $2\pi$-periodic. -/
theorem periodic_phaseAmpH1 {Zv vγ : ℝ → ℝ} (hvγ : Function.Periodic vγ (2 * Real.pi)) :
    Function.Periodic (phaseAmpH1 Zv vγ) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH1, phaseAmpBivH1_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hvγ (y + s)]

/-- The averaged interaction function $H_2$ is $2\pi$-periodic whenever $v^\gamma$ is
$2\pi$-periodic. -/
theorem periodic_phaseAmpH2 {Zv Bv vγ pv : ℝ → ℝ} (hvγ : Function.Periodic vγ (2 * Real.pi)) :
    Function.Periodic (phaseAmpH2 Zv Bv vγ pv) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH2, phaseAmpBivH2_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hvγ (y + s)]

/-- The averaged interaction function $H_3$ is $2\pi$-periodic whenever the Floquet voltage mode
$p^v$ is $2\pi$-periodic. -/
theorem periodic_phaseAmpH3 {Zv pv : ℝ → ℝ} (hpv : Function.Periodic pv (2 * Real.pi)) :
    Function.Periodic (phaseAmpH3 Zv pv) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH3, phaseAmpBivH3_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hpv (y + s)]

/-- The averaged interaction function $H_4$ is $2\pi$-periodic whenever $v^\gamma$ is
$2\pi$-periodic. -/
theorem periodic_phaseAmpH4 {Iv vγ : ℝ → ℝ} (hvγ : Function.Periodic vγ (2 * Real.pi)) :
    Function.Periodic (phaseAmpH4 Iv vγ) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH4, phaseAmpBivH4_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hvγ (y + s)]

/-- The averaged interaction function $H_5$ is $2\pi$-periodic whenever $v^\gamma$ is
$2\pi$-periodic. -/
theorem periodic_phaseAmpH5 {Iv Cv vγ pv : ℝ → ℝ} (hvγ : Function.Periodic vγ (2 * Real.pi)) :
    Function.Periodic (phaseAmpH5 Iv Cv vγ pv) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH5, phaseAmpBivH5_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hvγ (y + s)]

/-- The averaged interaction function $H_6$ is $2\pi$-periodic whenever $p^v$ is
$2\pi$-periodic. -/
theorem periodic_phaseAmpH6 {Iv pv : ℝ → ℝ} (hpv : Function.Periodic pv (2 * Real.pi)) :
    Function.Periodic (phaseAmpH6 Iv pv) (2 * Real.pi) := by
  intro y
  simp only [phaseAmpH6, phaseAmpBivH6_apply]
  congr 1; funext s
  rw [show y + 2 * Real.pi + s = (y + s) + 2 * Real.pi by ring, hpv (y + s)]

/-- Linear diffusive voltage coupling vanishes at zero phase lag in $H_1$: $H_1(0) = 0$. -/
@[simp, grind =]
theorem phaseAmpH1_zero (Zv vγ : ℝ → ℝ) : phaseAmpH1 Zv vγ 0 = 0 := by
  simp [phaseAmpH1]

/-- Linear diffusive voltage coupling vanishes at zero phase lag in $H_4$: $H_4(0) = 0$. -/
@[simp, grind =]
theorem phaseAmpH4_zero (Iv vγ : ℝ → ℝ) : phaseAmpH4 Iv vγ 0 = 0 := by
  simp [phaseAmpH4]

/-- Linear diffusive voltage coupling forces $H_2(0) = -H_3(0)$ unconditionally. -/
theorem phaseAmpH2_zero_eq_neg_H3 (Zv Bv vγ pv : ℝ → ℝ) :
    phaseAmpH2 Zv Bv vγ pv 0 = -phaseAmpH3 Zv pv 0 := by
  have hfun :
      (fun s ↦ phaseAmpBivH2 Zv Bv vγ pv s (0 + s)) =
        fun s ↦ (-1 : ℝ) * phaseAmpBivH3 Zv pv s (0 + s) := by
    funext s
    simp only [phaseAmpBivH2_apply, phaseAmpBivH3_apply, zero_add, sub_self, mul_zero, zero_sub]
    ring
  rw [phaseAmpH2, hfun, Dynamics.phaseAverage_smul, ← phaseAmpH3]
  ring

/-- Linear diffusive voltage coupling forces $H_5(0) = -H_6(0)$ unconditionally. -/
theorem phaseAmpH5_zero_eq_neg_H6 (Iv Cv vγ pv : ℝ → ℝ) :
    phaseAmpH5 Iv Cv vγ pv 0 = -phaseAmpH6 Iv pv 0 := by
  have hfun :
      (fun s ↦ phaseAmpBivH5 Iv Cv vγ pv s (0 + s)) =
        fun s ↦ (-1 : ℝ) * phaseAmpBivH6 Iv pv s (0 + s) := by
    funext s
    simp only [phaseAmpBivH5_apply, phaseAmpBivH6_apply, zero_add, sub_self, mul_zero, zero_sub]
    ring
  rw [phaseAmpH5, hfun, Dynamics.phaseAverage_smul, ← phaseAmpH6]
  ring

end InteractionFunctions

/-! ### 2. Averaged Three-Dimensional Phase–Amplitude System and Equilibria -/

section AveragedSystem

/-- Right-hand side of the averaged three-dimensional phase–amplitude differential system in
coordinates $y = [\chi, \psi_1, \psi_2]^\top \in \mathbb{R}^3$, where $\chi = \theta_2 - \theta_1$
is the phase difference and $\psi_1, \psi_2$ are the isostable amplitudes:
- $\dot{\chi} = \sigma\bigl(H_1(-\chi) - H_1(\chi) + \psi_1(H_3(-\chi) - H_2(\chi)) +
  \psi_2(H_2(-\chi) - H_3(\chi))\bigr)$,
- $\dot{\psi}_1 = \kappa\psi_1 + \sigma\bigl(H_4(\chi) + \psi_1 H_5(\chi) + \psi_2 H_6(\chi)\bigr)$,
- $\dot{\psi}_2 = \kappa\psi_2 + \sigma\bigl(H_4(-\chi) + \psi_2 H_5(-\chi) +
  \psi_1 H_6(-\chi)\bigr)$. -/
def phaseAmpDiffRHS (κ σ : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (H₁ (-y 0) - H₁ (y 0) + y 1 * (H₃ (-y 0) - H₂ (y 0)) + y 2 * (H₂ (-y 0) - H₃ (y 0))),
    κ * y 1 + σ * (H₄ (y 0) + y 1 * H₅ (y 0) + y 2 * H₆ (y 0)),
    κ * y 2 + σ * (H₄ (-y 0) + y 2 * H₅ (-y 0) + y 1 * H₆ (-y 0))]

theorem phaseAmpDiffRHS_def (κ σ : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (y : Fin 3 → ℝ) :
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ y =
      ![σ * (H₁ (-y 0) - H₁ (y 0) + y 1 * (H₃ (-y 0) - H₂ (y 0)) + y 2 * (H₂ (-y 0) - H₃ (y 0))),
        κ * y 1 + σ * (H₄ (y 0) + y 1 * H₅ (y 0) + y 2 * H₆ (y 0)),
        κ * y 2 + σ * (H₄ (-y 0) + y 2 * H₅ (-y 0) + y 1 * H₆ (-y 0))] := rfl

@[simp, grind =]
theorem phaseAmpDiffRHS_apply_zero (κ σ : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (y : Fin 3 → ℝ) :
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ y 0 =
      σ * (H₁ (-y 0) - H₁ (y 0) + y 1 * (H₃ (-y 0) - H₂ (y 0)) +
        y 2 * (H₂ (-y 0) - H₃ (y 0))) := rfl

@[simp, grind =]
theorem phaseAmpDiffRHS_apply_one (κ σ : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (y : Fin 3 → ℝ) :
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ y 1 =
      κ * y 1 + σ * (H₄ (y 0) + y 1 * H₅ (y 0) + y 2 * H₆ (y 0)) := rfl

@[simp, grind =]
theorem phaseAmpDiffRHS_apply_two (κ σ : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (y : Fin 3 → ℝ) :
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ y 2 =
      κ * y 2 + σ * (H₄ (-y 0) + y 2 * H₅ (-y 0) + y 1 * H₆ (-y 0)) := rfl

/-- Exact algebraic derivation of the $\dot{\chi} = \dot{\theta}_2 - \dot{\theta}_1$ coordinate of
`phaseAmpDiffRHS` by subtracting the averaged phase drift of oscillator $1$ at phase difference
$\chi$ from that of oscillator $2$ at phase difference $-\chi$. -/
theorem phaseAmpDiffRHS_zero_eq_sub_averagedPhaseDrifts
    (κ σ ω : ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ) (χ ψ₁ ψ₂ : ℝ) :
    (ω + σ * (H₁ (-χ) + ψ₂ * H₂ (-χ) + ψ₁ * H₃ (-χ))) -
        (ω + σ * (H₁ χ + ψ₁ * H₂ χ + ψ₂ * H₃ χ)) =
      phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ ![χ, ψ₁, ψ₂] 0 := by
  simp only [phaseAmpDiffRHS_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Whenever $H_4(0) = 0$, the synchronous zero-amplitude state $[0, 0, 0]^\top$ is an exact
equilibrium of `phaseAmpDiffRHS`. -/
theorem phaseAmpDiffRHS_zero_eq_zero {κ σ : ℝ} {H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ}
    (hH₄ : H₄ 0 = 0) :
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ 0 = 0 := by
  ext i
  fin_cases i <;> simp [hH₄]

/-- For the six linear-coupling averaged interaction functions `phaseAmpH1 .. phaseAmpH6`, the
synchronous zero-amplitude state $[0, 0, 0]^\top$ is unconditionally an equilibrium of
`phaseAmpDiffRHS`. -/
@[simp]
theorem phaseAmpDiffRHS_phaseAmpH_zero (κ σ : ℝ) (Zv Iv Bv Cv vγ pv : ℝ → ℝ) :
    phaseAmpDiffRHS κ σ (phaseAmpH1 Zv vγ) (phaseAmpH2 Zv Bv vγ pv) (phaseAmpH3 Zv pv)
      (phaseAmpH4 Iv vγ) (phaseAmpH5 Iv Cv vγ pv) (phaseAmpH6 Iv pv) 0 = 0 :=
  phaseAmpDiffRHS_zero_eq_zero (phaseAmpH4_zero Iv vγ)

private lemma periodic_neg_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    f (-Real.pi) = f Real.pi := by
  have h := hf (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h.symm

/-- **Antisynchronous shared-isostable equilibrium**: if $H_1, \ldots, H_6$ are $2\pi$-periodic and
$\kappa + \sigma(H_5(\pi) + H_6(\pi)) \neq 0$, then the antisynchronous configuration
$[\pi, \psi^*, \psi^*]^\top$ with constant shared isostable amplitude
$\psi^* = -\sigma H_4(\pi) / \bigl(\kappa + \sigma(H_5(\pi) + H_6(\pi))\bigr)$ is an exact
equilibrium of `phaseAmpDiffRHS`. -/
theorem phaseAmpDiffRHS_antisync_eq_zero {κ σ : ℝ} {H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ}
    (hH₁ : Function.Periodic H₁ (2 * Real.pi))
    (hH₂ : Function.Periodic H₂ (2 * Real.pi))
    (hH₃ : Function.Periodic H₃ (2 * Real.pi))
    (hH₄ : Function.Periodic H₄ (2 * Real.pi))
    (hH₅ : Function.Periodic H₅ (2 * Real.pi))
    (hH₆ : Function.Periodic H₆ (2 * Real.pi))
    (hden : κ + σ * (H₅ Real.pi + H₆ Real.pi) ≠ 0) :
    let ψStar := -σ * H₄ Real.pi / (κ + σ * (H₅ Real.pi + H₆ Real.pi))
    phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆ ![Real.pi, ψStar, ψStar] = 0 := by
  intro ψStar
  have hamp :
      κ * ψStar + σ * (H₄ Real.pi + ψStar * H₅ Real.pi + ψStar * H₆ Real.pi) = 0 := by
    dsimp only [ψStar]
    field_simp [hden]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, phaseAmpDiffRHS_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply,
      periodic_neg_pi hH₁, periodic_neg_pi hH₂, periodic_neg_pi hH₃]
    ring
  · simpa only [Fin.mk_one, phaseAmpDiffRHS_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] using hamp
  · simpa only [Fin.reduceFinMk, phaseAmpDiffRHS_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply,
      periodic_neg_pi hH₄, periodic_neg_pi hH₅, periodic_neg_pi hH₆] using hamp

end AveragedSystem

/-! ### 3. Synchronous Jacobian, Spectral Factorization, Hurwitz Stability, and Erratum #3 -/

section SynchronousStability

/-- Jacobian matrix $J \in \mathbb{R}^{3 \times 3}$ of the averaged phase–amplitude system at the
synchronous zero-amplitude equilibrium $[0, 0, 0]^\top$ under linear coupling
($H_2(0) = -H_3(0)$ and $H_5(0) = -H_6(0)$):
$$J = \begin{bmatrix}
  -2\sigma H_1' & 2\sigma H_{30} & -2\sigma H_{30} \\
  \sigma H_4' & \kappa - \sigma H_{60} & \sigma H_{60} \\
  -\sigma H_4' & \sigma H_{60} & \kappa - \sigma H_{60}
\end{bmatrix}.$$ -/
def phaseAmpSyncJacobian (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 * σ * H₁'
    | 0, 1 => 2 * σ * H₃₀
    | 0, 2 => -2 * σ * H₃₀
    | 1, 0 => σ * H₄'
    | 1, 1 => κ - σ * H₆₀
    | 1, 2 => σ * H₆₀
    | 2, 0 => -σ * H₄'
    | 2, 1 => σ * H₆₀
    | _, _ => κ - σ * H₆₀

theorem phaseAmpSyncJacobian_def (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -2 * σ * H₁'
        | 0, 1 => 2 * σ * H₃₀
        | 0, 2 => -2 * σ * H₃₀
        | 1, 0 => σ * H₄'
        | 1, 1 => κ - σ * H₆₀
        | 1, 2 => σ * H₆₀
        | 2, 0 => -σ * H₄'
        | 2, 1 => σ * H₆₀
        | _, _ => κ - σ * H₆₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_zero_zero (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 0 0 = -2 * σ * H₁' := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_zero_one (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 0 1 = 2 * σ * H₃₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_zero_two (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 0 2 = -2 * σ * H₃₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_one_zero (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 1 0 = σ * H₄' := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_one_one (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 1 1 = κ - σ * H₆₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_one_two (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 1 2 = σ * H₆₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_two_zero (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 2 0 = -σ * H₄' := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_two_one (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 2 1 = σ * H₆₀ := rfl

@[simp, grind =]
theorem phaseAmpSyncJacobian_two_two (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ 2 2 = κ - σ * H₆₀ := rfl

/-- **Fréchet derivative at the synchronous equilibrium**: if $H_1, \ldots, H_6$ have derivatives
$d_1, \ldots, d_6$ at $0$ and satisfy the linear-coupling relations $H_2(0) = -H_3(0)$ and
$H_5(0) = -H_6(0)$, then the Fréchet derivative of `phaseAmpDiffRHS` at $0 \in \mathbb{R}^3$ is the
linear map induced by `phaseAmpSyncJacobian κ σ d₁ (H₃ 0) d₄ (H₆ 0)`. -/
theorem hasFDerivAt_phaseAmpDiffRHS_zero {κ σ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    {H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ}
    (hH₁ : HasDerivAt H₁ d₁ 0) (hH₂ : HasDerivAt H₂ d₂ 0) (hH₃ : HasDerivAt H₃ d₃ 0)
    (hH₄ : HasDerivAt H₄ d₄ 0) (hH₅ : HasDerivAt H₅ d₅ 0) (hH₆ : HasDerivAt H₆ d₆ 0)
    (hH₂₃ : H₂ 0 = -H₃ 0) (hH₅₆ : H₅ 0 = -H₆ 0) :
    HasFDerivAt (phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆)
      (LinearMap.toContinuousLinearMap
        (phaseAmpSyncJacobian κ σ d₁ (H₃ 0) d₄ (H₆ 0)).mulVecLin) 0 := by
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (phaseAmpSyncJacobian κ σ d₁ (H₃ 0) d₄ (H₆ 0)).mulVecLin
  let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hp : ∀ k : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ ↦ y k) (p k) 0 :=
    fun k ↦ (p k).hasFDerivAt
  have hp_neg0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ -y 0) (-p 0) 0 := (hp 0).neg
  have hcomp_pos : ∀ {H : ℝ → ℝ} {d : ℝ}, HasDerivAt H d 0 →
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ H (y 0)) (d • p 0) 0 :=
    fun hH ↦ hH.comp_hasFDerivAt 0 (hp 0)
  have hcomp_neg : ∀ {H : ℝ → ℝ} {d : ℝ}, HasDerivAt H d 0 →
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ H (-y 0)) (d • -p 0) 0 := by
    intro H d hH
    have hH' : HasDerivAt H d (-(0 : Fin 3 → ℝ) 0) := by simpa using hH
    exact hH'.comp_hasFDerivAt 0 hp_neg0
  have hL_pi : ContinuousLinearMap.pi (fun i ↦ (p i).comp L) = L := by
    ext v i; rfl
  rw [← hL_pi, hasFDerivAt_pi]
  intro i
  fin_cases i
  · refine (((((hcomp_neg hH₁).fun_sub (hcomp_pos hH₁)).fun_add
        ((hp 1).mul ((hcomp_neg hH₃).fun_sub (hcomp_pos hH₂)))).fun_add
        ((hp 2).mul ((hcomp_neg hH₂).fun_sub (hcomp_pos hH₃)))).const_mul σ).congr_fderiv ?_
    ext v
    simp only [Fin.zero_eta, p, L, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, smul_eq_mul, neg_zero, hH₂₃,
      phaseAmpSyncJacobian_zero_zero, phaseAmpSyncJacobian_zero_one, phaseAmpSyncJacobian_zero_two]
    ring
  · refine (((hp 1).const_mul κ).fun_add
        ((((hcomp_pos hH₄).fun_add ((hp 1).mul (hcomp_pos hH₅))).fun_add
          ((hp 2).mul (hcomp_pos hH₆))).const_mul σ)).congr_fderiv ?_
    ext v
    simp only [Fin.mk_one, p, L, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, smul_eq_mul, hH₅₆,
      phaseAmpSyncJacobian_one_zero, phaseAmpSyncJacobian_one_one, phaseAmpSyncJacobian_one_two]
    ring
  · refine (((hp 2).const_mul κ).fun_add
        ((((hcomp_neg hH₄).fun_add ((hp 2).mul (hcomp_neg hH₅))).fun_add
          ((hp 1).mul (hcomp_neg hH₆))).const_mul σ)).congr_fderiv ?_
    ext v
    simp only [Fin.reduceFinMk, p, L, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, smul_eq_mul, neg_zero, hH₅₆,
      phaseAmpSyncJacobian_two_zero, phaseAmpSyncJacobian_two_one, phaseAmpSyncJacobian_two_two]
    ring

/-- Guarded `fderiv` evaluation of `phaseAmpDiffRHS` at $0 \in \mathbb{R}^3$. -/
theorem fderiv_phaseAmpDiffRHS_zero {κ σ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    {H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ}
    (hH₁ : HasDerivAt H₁ d₁ 0) (hH₂ : HasDerivAt H₂ d₂ 0) (hH₃ : HasDerivAt H₃ d₃ 0)
    (hH₄ : HasDerivAt H₄ d₄ 0) (hH₅ : HasDerivAt H₅ d₅ 0) (hH₆ : HasDerivAt H₆ d₆ 0)
    (hH₂₃ : H₂ 0 = -H₃ 0) (hH₅₆ : H₅ 0 = -H₆ 0) :
    fderiv ℝ (phaseAmpDiffRHS κ σ H₁ H₂ H₃ H₄ H₅ H₆) 0 =
      LinearMap.toContinuousLinearMap
        (phaseAmpSyncJacobian κ σ d₁ (H₃ 0) d₄ (H₆ 0)).mulVecLin :=
  (hasFDerivAt_phaseAmpDiffRHS_zero hH₁ hH₂ hH₃ hH₄ hH₅ hH₆ hH₂₃ hH₅₆).fderiv

/-- Specialization of `hasFDerivAt_phaseAmpDiffRHS_zero` to the six linear-coupling averaged
interaction functions `phaseAmpH1 .. phaseAmpH6`, discharging $H_2(0) = -H_3(0)$ and
$H_5(0) = -H_6(0)$ automatically. -/
theorem hasFDerivAt_phaseAmpDiffRHS_phaseAmpH_zero {κ σ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    {Zv Iv Bv Cv vγ pv : ℝ → ℝ}
    (hH₁ : HasDerivAt (phaseAmpH1 Zv vγ) d₁ 0)
    (hH₂ : HasDerivAt (phaseAmpH2 Zv Bv vγ pv) d₂ 0)
    (hH₃ : HasDerivAt (phaseAmpH3 Zv pv) d₃ 0)
    (hH₄ : HasDerivAt (phaseAmpH4 Iv vγ) d₄ 0)
    (hH₅ : HasDerivAt (phaseAmpH5 Iv Cv vγ pv) d₅ 0)
    (hH₆ : HasDerivAt (phaseAmpH6 Iv pv) d₆ 0) :
    HasFDerivAt
      (phaseAmpDiffRHS κ σ (phaseAmpH1 Zv vγ) (phaseAmpH2 Zv Bv vγ pv) (phaseAmpH3 Zv pv)
        (phaseAmpH4 Iv vγ) (phaseAmpH5 Iv Cv vγ pv) (phaseAmpH6 Iv pv))
      (LinearMap.toContinuousLinearMap
        (phaseAmpSyncJacobian κ σ d₁ (phaseAmpH3 Zv pv 0) d₄ (phaseAmpH6 Iv pv 0)).mulVecLin) 0 :=
  hasFDerivAt_phaseAmpDiffRHS_zero hH₁ hH₂ hH₃ hH₄ hH₅ hH₆
    (phaseAmpH2_zero_eq_neg_H3 Zv Bv vγ pv) (phaseAmpH5_zero_eq_neg_H6 Iv Cv vγ pv)

/-- The symmetric isostable perturbation $[0, 1, 1]^\top$ ($\chi = 0$, $\psi_1 = \psi_2$) is an
exact eigenvector of `phaseAmpSyncJacobian` with eigenvalue $\kappa$. -/
theorem phaseAmpSyncJacobian_mulVec_symm (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀ *ᵥ ![0, 1, 1] = κ • ![0, 1, 1] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Exact spectral factorization of `phaseAmpSyncJacobian`**: the characteristic polynomial of
$J$ factors over $\mathbb{R}[X]$ into the symmetric Floquet mode $(X - \kappa)$ and the
transverse quadratic factor
$X^2 - \bigl(\kappa - 2\sigma(H_1' + H_{60})\bigr)X -
2\sigma\bigl(H_1'(\kappa - 2\sigma H_{60}) + 2\sigma H_{30} H_4'\bigr)$. -/
theorem charpoly_phaseAmpSyncJacobian (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀).charpoly =
      (Polynomial.X - Polynomial.C κ) *
        (Polynomial.X ^ 2 - Polynomial.C (κ - 2 * σ * (H₁' + H₆₀)) * Polynomial.X -
          Polynomial.C (2 * σ * (H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄'))) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, phaseAmpSyncJacobian_zero_zero, phaseAmpSyncJacobian_zero_one,
    phaseAmpSyncJacobian_zero_two, phaseAmpSyncJacobian_one_zero, phaseAmpSyncJacobian_one_one,
    phaseAmpSyncJacobian_one_two, phaseAmpSyncJacobian_two_zero, phaseAmpSyncJacobian_two_one,
    phaseAmpSyncJacobian_two_two, map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- **Exact Hurwitz stability criterion for `phaseAmpSyncJacobian` (all $\sigma \in \mathbb{R}$)**:
all eigenvalues of $J$ have strictly negative real part if and only if $\kappa < 0$,
$\kappa < 2\sigma(H_1' + H_{60})$, and
$\sigma\bigl(H_1'(\kappa - 2\sigma H_{60}) + 2\sigma H_{30} H_4'\bigr) < 0$. -/
theorem isHurwitzStable_phaseAmpSyncJacobian_iff (κ σ H₁' H₃₀ H₄' H₆₀ : ℝ) :
    Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀) ↔
      κ < 0 ∧ κ < 2 * σ * (H₁' + H₆₀) ∧
        σ * (H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄') < 0 := by
  set p : ℝ := 2 * σ * (H₁' + H₆₀) - κ
  set q : ℝ := -2 * (σ * (H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄'))
  rw [Matrix.isHurwitzStable_iff, charpoly_phaseAmpSyncJacobian]
  have haeval : ∀ z : ℂ,
      aeval z ((Polynomial.X - Polynomial.C κ) *
          (Polynomial.X ^ 2 - Polynomial.C (κ - 2 * σ * (H₁' + H₆₀)) * Polynomial.X -
            Polynomial.C (2 * σ * (H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄')))) =
        (z - (κ : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := by
    intro z
    simp only [p, q, map_mul, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  simp_rw [haeval, mul_eq_zero, sub_eq_zero]
  have hsplit :
      (∀ z : ℂ, z = (κ : ℂ) ∨ z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0) ↔
        κ < 0 ∧ ∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → z.re < 0 := by
    constructor
    · intro h
      exact ⟨by simpa only [Complex.ofReal_re] using h (κ : ℂ) (Or.inl rfl),
        fun z hz ↦ h z (Or.inr hz)⟩
    · rintro ⟨hκ, hq⟩ z (rfl | hz)
      · simpa only [Complex.ofReal_re] using hκ
      · exact hq z hz
  rw [hsplit, ODE.forall_re_neg_of_quadratic_iff]
  constructor
  · rintro ⟨hκ, hp_pos, hq_pos⟩
    exact ⟨hκ, by linarith [show p = 2 * σ * (H₁' + H₆₀) - κ from rfl],
      by linarith [show q = -2 * (σ * (H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄')) from rfl]⟩
  · rintro ⟨hκ, h₁, h₂⟩
    exact ⟨hκ, by dsimp [p]; linarith, by dsimp [q]; linarith⟩

/-- **Synchronous Hurwitz stability for positive coupling ($\sigma > 0$)**: when $\sigma > 0$,
`phaseAmpSyncJacobian` is Hurwitz stable if and only if $\kappa < 0$,
$\kappa < 2\sigma(H_1' + H_{60})$, and
$H_1'(\kappa - 2\sigma H_{60}) + 2\sigma H_{30} H_4' < 0$. -/
theorem isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos {κ σ H₁' H₃₀ H₄' H₆₀ : ℝ}
    (hσ : 0 < σ) :
    Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀) ↔
      κ < 0 ∧ κ < 2 * σ * (H₁' + H₆₀) ∧
        H₁' * (κ - 2 * σ * H₆₀) + 2 * σ * H₃₀ * H₄' < 0 := by
  rw [isHurwitzStable_phaseAmpSyncJacobian_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ neg_of_mul_neg_right h hσ.le, fun h ↦ mul_neg_of_pos_of_neg hσ h⟩

/-- **Phase-only synchronous stability reduction**: when $H_{30} = 0$, $H_4' = 0$, $H_{60} = 0$,
and $\kappa < 0$, `phaseAmpSyncJacobian κ σ H₁' 0 0 0` is Hurwitz stable if and only if
$0 < \sigma H_1'$ (valid for every $\sigma \in \mathbb{R}$). -/
theorem isHurwitzStable_phaseAmpSyncJacobian_phaseOnly {κ : ℝ} (σ H₁' : ℝ) (hκ : κ < 0) :
    Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' 0 0 0) ↔ 0 < σ * H₁' := by
  rw [isHurwitzStable_phaseAmpSyncJacobian_iff]
  constructor
  · rintro ⟨_, _, hprod⟩
    nlinarith
  · intro hpos
    exact ⟨hκ, by linarith, by nlinarith⟩

/-- Helper trigonometric phase average: $\frac{1}{2\pi}\int_0^{2\pi} \sin\theta \cos\theta\,d\theta
= 0$, proved via $\pi/2$ phase-shift antisymmetry on $[0, 2\pi]$. -/
private lemma phaseAverage_sin_mul_cos :
    Dynamics.phaseAverage (fun θ ↦ Real.sin θ * Real.cos θ) = 0 := by
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, Real.sin_periodic θ, Real.cos_periodic θ]
  have hshift := hg_per.phaseAverage_add_right (Real.pi / 2)
  have hfun : (fun θ ↦ g (θ + Real.pi / 2)) = fun θ ↦ (-1 : ℝ) * g θ := by
    funext θ
    simp only [g, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  rw [hfun, Dynamics.phaseAverage_smul] at hshift
  linarith

private lemma phaseAverage_trig_quad (c₁ c₂ c₃ : ℝ) :
    Dynamics.phaseAverage
        (fun s ↦ (c₁ * Real.cos s ^ 2 + c₂ * Real.sin s ^ 2) + c₃ * (Real.sin s * Real.cos s)) =
      c₁ / 2 + c₂ / 2 := by
  have hc : IntervalIntegrable (fun s ↦ Real.cos s ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hs : IntervalIntegrable (fun s ↦ Real.sin s ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hsc : IntervalIntegrable (fun s ↦ Real.sin s * Real.cos s) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  rw [Dynamics.phaseAverage_add ((hc.const_mul _).add (hs.const_mul _)) (hsc.const_mul _),
    Dynamics.phaseAverage_add (hc.const_mul _) (hs.const_mul _), Dynamics.phaseAverage_smul,
    Dynamics.phaseAverage_smul, Dynamics.phaseAverage_smul, Dynamics.phaseAverage_sq_cos,
    Dynamics.phaseAverage_sq_sin, phaseAverage_sin_mul_cos]
  ring

private lemma phaseAmpH1_trig_linearComb (a b χ : ℝ) :
    phaseAmpH1 (fun θ ↦ a * Real.cos θ + b * Real.sin θ) (fun θ ↦ 2 * Real.sin θ) χ =
      a * Real.sin χ + b * (Real.cos χ - 1) := by
  have hfun : (fun s ↦ phaseAmpBivH1 (fun θ ↦ a * Real.cos θ + b * Real.sin θ)
      (fun θ ↦ 2 * Real.sin θ) s (χ + s)) =
        fun s ↦ (2 * a * Real.sin χ * Real.cos s ^ 2 + 2 * b * (Real.cos χ - 1) * Real.sin s ^ 2) +
          2 * (b * Real.sin χ + a * (Real.cos χ - 1)) * (Real.sin s * Real.cos s) := by
    funext s; simp only [phaseAmpBivH1_apply, Real.sin_add]; ring
  rw [phaseAmpH1, hfun, phaseAverage_trig_quad]; ring

private lemma phaseAmpH3_trig_linearComb (a b χ : ℝ) :
    phaseAmpH3 (fun θ ↦ a * Real.cos θ + b * Real.sin θ) (fun θ ↦ 2 * Real.sin θ) χ =
      a * Real.sin χ + b * Real.cos χ := by
  have hfun : (fun s ↦ phaseAmpBivH3 (fun θ ↦ a * Real.cos θ + b * Real.sin θ)
      (fun θ ↦ 2 * Real.sin θ) s (χ + s)) =
        fun s ↦ (2 * a * Real.sin χ * Real.cos s ^ 2 + 2 * b * Real.cos χ * Real.sin s ^ 2) +
          2 * (a * Real.cos χ + b * Real.sin χ) * (Real.sin s * Real.cos s) := by
    funext s; simp only [phaseAmpBivH3_apply, Real.sin_add]; ring
  rw [phaseAmpH3, hfun, phaseAverage_trig_quad]; ring

/-- **Counterexample for negative coupling ($\sigma < 0$) when $\sigma$ is omitted from the third
synchronous stability inequality**: with $\kappa = -3 < 0$, $\sigma = -1/10$ ($|\sigma| = 1/10$),
and smooth $2\pi$-periodic waveforms $v^\gamma(\theta) = 2\sin\theta$,
$\mathcal{Z}^v(\theta) = \cos\theta$, and $p^v = \mathcal{I}^v = \mathcal{B}^v = \mathcal{C}^v = 0$
realizing $H_1(\chi) = \sin\chi$ and $H_2 = \cdots = H_6 = 0$ (so $H_1'(0) = 1$ and
$H_3(0) = H_4'(0) = H_6(0) = 0$), all three unguarded inequalities $\kappa < 0$,
$\kappa < 2\sigma(H_1'(0) + H_6(0))$, and
$H_1'(0)(\kappa - 2\sigma H_6(0)) + 2\sigma H_3(0) H_4'(0) < 0$ hold simultaneously, yet
`phaseAmpSyncJacobian (-3) (-1 / 10) 1 0 0 0` has positive real eigenvalue $1 / 5 > 0$ and is not
Hurwitz stable. -/
theorem erratum_phaseAmp_stability_neg_sigma :
    let κ : ℝ := -3
    let σ : ℝ := -1 / 10
    let vγ : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ
    let Zv : ℝ → ℝ := Real.cos
    let zeroFn : ℝ → ℝ := fun _ ↦ 0
    Function.Periodic vγ (2 * Real.pi) ∧
    Function.Periodic Zv (2 * Real.pi) ∧
    phaseAmpH1 Zv vγ = Real.sin ∧
    phaseAmpH2 Zv zeroFn vγ zeroFn = zeroFn ∧
    phaseAmpH3 Zv zeroFn = zeroFn ∧
    phaseAmpH4 zeroFn vγ = zeroFn ∧
    phaseAmpH5 zeroFn zeroFn vγ zeroFn = zeroFn ∧
    phaseAmpH6 zeroFn zeroFn = zeroFn ∧
    HasDerivAt Real.sin 1 0 ∧
    phaseAmpDiffRHS κ σ Real.sin zeroFn zeroFn zeroFn zeroFn zeroFn 0 = 0 ∧
    HasFDerivAt (phaseAmpDiffRHS κ σ Real.sin zeroFn zeroFn zeroFn zeroFn zeroFn)
      (LinearMap.toContinuousLinearMap (phaseAmpSyncJacobian κ σ 1 0 0 0).mulVecLin) 0 ∧
    κ < 0 ∧
    κ < 2 * σ * ((1 : ℝ) + 0) ∧
    (1 : ℝ) * (κ - 2 * σ * 0) + 2 * σ * 0 * 0 < 0 ∧
    phaseAmpSyncJacobian κ σ 1 0 0 0 *ᵥ ![1, 0, 0] = (1 / 5 : ℝ) • ![1, 0, 0] ∧
    (phaseAmpSyncJacobian κ σ 1 0 0 0).charpoly.eval (1 / 5 : ℝ) = 0 ∧
    ¬ Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ 1 0 0 0) := by
  intro κ σ vγ Zv zeroFn
  have hvγ_per : Function.Periodic vγ (2 * Real.pi) := fun θ ↦ by
    simp [vγ, Real.sin_periodic θ]
  have hH₁_eq : phaseAmpH1 Zv vγ = Real.sin := by
    funext χ
    have h := phaseAmpH1_trig_linearComb 1 0 χ
    simpa [Zv, vγ] using h
  have hH₂_eq : phaseAmpH2 Zv zeroFn vγ zeroFn = zeroFn := by
    funext χ; simp [phaseAmpH2, zeroFn]
  have hH₃_eq : phaseAmpH3 Zv zeroFn = zeroFn := by
    funext χ; simp [phaseAmpH3, zeroFn]
  have hH₄_eq : phaseAmpH4 zeroFn vγ = zeroFn := by
    funext χ; simp [phaseAmpH4, zeroFn]
  have hH₅_eq : phaseAmpH5 zeroFn zeroFn vγ zeroFn = zeroFn := by
    funext χ; simp [phaseAmpH5, zeroFn]
  have hH₆_eq : phaseAmpH6 zeroFn zeroFn = zeroFn := by
    funext χ; simp [phaseAmpH6, zeroFn]
  have hsin_deriv : HasDerivAt Real.sin 1 0 := by
    simpa only [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hzero_deriv : HasDerivAt zeroFn 0 0 := hasDerivAt_const 0 0
  have hfderiv :
      HasFDerivAt (phaseAmpDiffRHS κ σ Real.sin zeroFn zeroFn zeroFn zeroFn zeroFn)
        (LinearMap.toContinuousLinearMap (phaseAmpSyncJacobian κ σ 1 0 0 0).mulVecLin) 0 := by
    simpa [zeroFn] using
      hasFDerivAt_phaseAmpDiffRHS_zero (κ := κ) (σ := σ) hsin_deriv hzero_deriv hzero_deriv
        hzero_deriv hzero_deriv hzero_deriv (by simp [zeroFn]) (by simp [zeroFn])
  have heig : phaseAmpSyncJacobian κ σ 1 0 0 0 *ᵥ ![1, 0, 0] = (1 / 5 : ℝ) • ![1, 0, 0] := by
    ext i
    fin_cases i
    · simp [κ, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · simp [κ, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [κ, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hchar_eval : (phaseAmpSyncJacobian κ σ 1 0 0 0).charpoly.eval (1 / 5 : ℝ) = 0 := by
    rw [charpoly_phaseAmpSyncJacobian]
    simp only [κ, σ, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    norm_num
  have hnot_stab : ¬ Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ 1 0 0 0) := by
    rw [isHurwitzStable_phaseAmpSyncJacobian_phaseOnly σ 1 (by norm_num [κ])]
    norm_num [σ]
  exact ⟨hvγ_per, Real.cos_periodic, hH₁_eq, hH₂_eq, hH₃_eq, hH₄_eq, hH₅_eq, hH₆_eq,
    hsin_deriv, phaseAmpDiffRHS_zero_eq_zero rfl, hfderiv, by norm_num [κ], by norm_num [κ, σ],
    by norm_num [κ, σ], heig, hchar_eval, hnot_stab⟩

/-- **Coupling-strength restabilization of synchrony beyond phase-only reduction**: there exist
$\kappa < 0$, smooth $2\pi$-periodic waveforms $v^\gamma, p^v, \mathcal{Z}^v, \mathcal{I}^v,
\mathcal{B}^v, \mathcal{C}^v$, derivatives $H_1'(0) < 0$ and $H_4'(0)$ of `phaseAmpH1` and
`phaseAmpH4` at $0$, zero-lag values $H_{30} = H_3(0)$ and $H_{60} = H_6(0)$, and a critical
coupling threshold $\sigma_c > 0$ such that for every $\sigma \in \mathbb{R}$,
`phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀` is the exact Fréchet derivative of `phaseAmpDiffRHS` at
$0$, and:
1. The phase-only synchronous Jacobian (`H₃₀ = H₄' = H₆₀ = 0`) is unstable for **every**
   $\sigma > 0$;
2. For weak positive coupling $0 < \sigma \le \sigma_c$, the full phase–amplitude synchronous
   Jacobian is not Hurwitz stable;
3. For stronger coupling $\sigma > \sigma_c$, amplitude–phase interaction restabilizes the
   synchronous state (`IsHurwitzStable`). -/
theorem exists_phaseAmp_restabilization_of_phaseOnly_unstable :
    ∃ (κ H₁' H₃₀ H₄' H₆₀ σ_c : ℝ) (vγ pv Zv Iv Bv Cv : ℝ → ℝ),
      κ < 0 ∧ H₁' < 0 ∧ 0 < σ_c ∧
      Function.Periodic vγ (2 * Real.pi) ∧
      Function.Periodic pv (2 * Real.pi) ∧
      HasDerivAt (phaseAmpH1 Zv vγ) H₁' 0 ∧
      phaseAmpH3 Zv pv 0 = H₃₀ ∧
      HasDerivAt (phaseAmpH4 Iv vγ) H₄' 0 ∧
      phaseAmpH6 Iv pv 0 = H₆₀ ∧
      (∀ σ : ℝ,
        HasFDerivAt
          (phaseAmpDiffRHS κ σ (phaseAmpH1 Zv vγ) (phaseAmpH2 Zv Bv vγ pv) (phaseAmpH3 Zv pv)
            (phaseAmpH4 Iv vγ) (phaseAmpH5 Iv Cv vγ pv) (phaseAmpH6 Iv pv))
          (LinearMap.toContinuousLinearMap
            (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀).mulVecLin) 0) ∧
      (∀ σ : ℝ, 0 < σ → ¬ Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' 0 0 0)) ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ σ_c →
        ¬ Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀)) ∧
      (∀ σ : ℝ, σ_c < σ →
        Matrix.IsHurwitzStable (phaseAmpSyncJacobian κ σ H₁' H₃₀ H₄' H₆₀)) := by
  let vγ : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ
  let pv : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ
  let Zv : ℝ → ℝ := fun θ ↦ (-1 : ℝ) * Real.cos θ + 1 * Real.sin θ
  let Iv : ℝ → ℝ := fun θ ↦ (-3 : ℝ) * Real.cos θ + 1 * Real.sin θ
  let zeroFn : ℝ → ℝ := fun _ ↦ 0
  have hvγ_per : Function.Periodic vγ (2 * Real.pi) := fun θ ↦ by
    simp [vγ, Real.sin_periodic θ]
  have hH₁_eq : phaseAmpH1 Zv vγ = fun χ ↦ (-1 : ℝ) * Real.sin χ + 1 * (Real.cos χ - 1) := by
    funext χ; exact phaseAmpH1_trig_linearComb (-1) 1 χ
  have hH₂_eq : phaseAmpH2 Zv zeroFn vγ pv = fun _ ↦ -phaseAmpH3 Zv pv 0 := by
    funext χ
    have hfun : (fun s ↦ phaseAmpBivH2 Zv zeroFn vγ pv s (χ + s)) =
        fun s ↦ (-1 : ℝ) * phaseAmpBivH3 Zv pv s (0 + s) := by funext s; simp [zeroFn]
    rw [phaseAmpH2, hfun, Dynamics.phaseAverage_smul, ← phaseAmpH3]; ring
  have hH₃_eq : phaseAmpH3 Zv pv = fun χ ↦ (-1 : ℝ) * Real.sin χ + 1 * Real.cos χ := by
    funext χ; exact phaseAmpH3_trig_linearComb (-1) 1 χ
  have hH₄_eq : phaseAmpH4 Iv vγ = fun χ ↦ (-3 : ℝ) * Real.sin χ + 1 * (Real.cos χ - 1) := by
    funext χ; exact phaseAmpH1_trig_linearComb (-3) 1 χ
  have hH₅_eq : phaseAmpH5 Iv zeroFn vγ pv = fun _ ↦ -phaseAmpH6 Iv pv 0 := by
    funext χ
    have hfun : (fun s ↦ phaseAmpBivH5 Iv zeroFn vγ pv s (χ + s)) =
        fun s ↦ (-1 : ℝ) * phaseAmpBivH6 Iv pv s (0 + s) := by funext s; simp [zeroFn]
    rw [phaseAmpH5, hfun, Dynamics.phaseAverage_smul, ← phaseAmpH6]; ring
  have hH₆_eq : phaseAmpH6 Iv pv = fun χ ↦ (-3 : ℝ) * Real.sin χ + 1 * Real.cos χ := by
    funext χ; exact phaseAmpH3_trig_linearComb (-3) 1 χ
  have hH₁_deriv : HasDerivAt (phaseAmpH1 Zv vγ) (-1) 0 := by
    rw [hH₁_eq]
    exact ((((Real.hasDerivAt_sin 0).const_mul (-1 : ℝ)).add
      (((Real.hasDerivAt_cos 0).sub_const 1).const_mul (1 : ℝ)))).congr_deriv (by simp)
  have hH₂_deriv : HasDerivAt (phaseAmpH2 Zv zeroFn vγ pv) 0 0 := by
    rw [hH₂_eq]; exact hasDerivAt_const 0 _
  have hH₃_deriv : HasDerivAt (phaseAmpH3 Zv pv) (-1) 0 := by
    rw [hH₃_eq]
    exact ((((Real.hasDerivAt_sin 0).const_mul (-1 : ℝ)).add
      ((Real.hasDerivAt_cos 0).const_mul (1 : ℝ)))).congr_deriv (by simp)
  have hH₄_deriv : HasDerivAt (phaseAmpH4 Iv vγ) (-3) 0 := by
    rw [hH₄_eq]
    exact ((((Real.hasDerivAt_sin 0).const_mul (-3 : ℝ)).add
      (((Real.hasDerivAt_cos 0).sub_const 1).const_mul (1 : ℝ)))).congr_deriv (by simp)
  have hH₅_deriv : HasDerivAt (phaseAmpH5 Iv zeroFn vγ pv) 0 0 := by
    rw [hH₅_eq]; exact hasDerivAt_const 0 _
  have hH₆_deriv : HasDerivAt (phaseAmpH6 Iv pv) (-3) 0 := by
    rw [hH₆_eq]
    exact ((((Real.hasDerivAt_sin 0).const_mul (-3 : ℝ)).add
      ((Real.hasDerivAt_cos 0).const_mul (1 : ℝ)))).congr_deriv (by simp)
  have hH₃₀ : phaseAmpH3 Zv pv 0 = 1 := by simp [hH₃_eq]
  have hH₆₀ : phaseAmpH6 Iv pv 0 = 1 := by simp [hH₆_eq]
  refine ⟨-1, -1, 1, -3, 1, 1 / 4, vγ, pv, Zv, Iv, zeroFn, zeroFn,
    by norm_num, by norm_num, by norm_num, hvγ_per, hvγ_per, hH₁_deriv, hH₃₀, hH₄_deriv, hH₆₀,
    ?_, ?_, ?_, ?_⟩
  · intro σ
    simpa only [hH₃₀, hH₆₀] using hasFDerivAt_phaseAmpDiffRHS_phaseAmpH_zero (κ := -1) (σ := σ)
      hH₁_deriv hH₂_deriv hH₃_deriv hH₄_deriv hH₅_deriv hH₆_deriv
  · intro σ hσ
    rw [isHurwitzStable_phaseAmpSyncJacobian_phaseOnly σ (-1) (by norm_num)]
    linarith
  · intro σ hσ hσ_le
    rw [isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos hσ]
    rintro ⟨_, _, h3⟩
    linarith
  · intro σ hσ_gt
    have hσ_pos : 0 < σ := by linarith
    rw [isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos hσ_pos]
    exact ⟨by norm_num, by linarith, by linarith⟩

end SynchronousStability

end Papers.arxiv_2308_09655

end
