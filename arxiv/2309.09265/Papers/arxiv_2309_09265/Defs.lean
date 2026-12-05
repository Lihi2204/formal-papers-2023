module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Definitions for Higher-Order Phase Oscillator Synchronization Models

Core definitions, vector fields, phase-reduction parameter mappings, linear stability
eigenvalues, and dynamical-regime predicates for the globally coupled two- and three-body
phase oscillator model of León, Muolo, Hata, and Nakao (`arXiv:2309.09265v2`).

## Main declarations

- `twoThreeBodyRHS`, `rescaledTwoThreeBodyRHS`, `orderParamPhaseRHS`: unrescaled
  (Eq. (1)), rescaled (rotating-frame, $K_1 = 1$), and order-parameter (Eq. (2)) vector fields.
- `stuartLandauThreeBodyTerm`, `stuartLandauRHS`, `stuartLandauPhaseResponse`,
  `stuartLandauTwoBodyCoupling`, `stuartLandauThreeBodyCoupling`,
  `stuartLandauReducedAlpha`, `stuartLandauReducedBeta`,
  `stuartLandauReducedK1`, `stuartLandauReducedK2`, `stuartLandauReducedOmega`:
  globally coupled Stuart–Landau oscillators (Eq. (A1)) and their phase-reduction parameter
  formulas (Eqs. (A3)–(A8)).
- `fullSyncFrequency`, `fullSyncTransverseEigenvalue`, `IsLinearlyStableFullSync`:
  collective frequency and linear stability condition $\cos\alpha + 2K\cos\beta > 0$ (Eq. (3)).
- `incoherentGrowthRate`, `IsLinearlyStableIncoherent`, `IsLinearlyUnstableIncoherent`:
  linearized $m = 1$ growth rate $\frac{1}{2}\cos\alpha$ around $R = 0$ (correcting the sign typo
  $\cos\alpha < 0$ in Eq. (4) of `arXiv:2309.09265v2` to $\cos\alpha > 0$ for instability).
- `pairwiseKernel`, `tripletKernel`, `clusterPhaseARHS`, `clusterPhaseBRHS`, `clusterDiffRHS`,
  `IsTwoClusterEquilibrium`, `clusterLockingEigenvalue`,
  `clusterADisintegrationEigenvalue`, `clusterBDisintegrationEigenvalue`,
  `IsLinearlyStableTwoCluster`: two-cluster evolution and stability eigenvalues (Eqs. (B1)–(B6)).
- `IsStableSlowSwitching`: Kori–Kuramoto heteroclinic cycle stability conditions for slow
  switching (Appendix D).
- `heterogeneousTwoThreeBodyRHS`, `gaussianFreqLaw`: heterogeneous natural-frequency model and
  Gaussian frequency distribution $\mathcal{N}(0, \sigma^2)$ (Section V).
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2309_09265

/-! ### Two- and Three-Body Phase Models (Section II, Eqs. (1)–(2)) -/

/-- Right-hand side of the unrescaled globally coupled two- and three-body phase oscillator
model (Eq. (1)):
$$\dot{\theta}_j = \omega + \frac{K_1}{N}\sum_{k=1}^N \sin(\theta_k - \theta_j + \alpha)
  + \frac{K_2}{N^2}\sum_{k,l=1}^N \sin(\theta_k + \theta_l - 2\theta_j + \beta).$$ -/
noncomputable def twoThreeBodyRHS (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω + (K₁ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) +
    (K₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β)

@[simp]
theorem twoThreeBodyRHS_def (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    twoThreeBodyRHS ω K₁ K₂ α β θ j =
      ω + (K₁ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) +
        (K₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) :=
  rfl

/-- Rescaled two- and three-body phase vector field in the co-rotating frame ($\omega = 0$,
rescaled time $t \mapsto K_1 t$, $K = K_2 / K_1$). -/
noncomputable def rescaledTwoThreeBodyRHS (K α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  twoThreeBodyRHS 0 1 K α β θ j

@[simp]
theorem rescaledTwoThreeBodyRHS_def (K α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    rescaledTwoThreeBodyRHS K α β θ j = twoThreeBodyRHS 0 1 K α β θ j :=
  rfl

/-- Order-parameter form of the rescaled two- and three-body phase oscillator equation (Eq. (2)):
$$\dot{\theta}_j = R \sin(\psi - \theta_j + \alpha) + K R^2 \sin(2\psi - 2\theta_j + \beta).$$ -/
noncomputable def orderParamPhaseRHS (K α β R ψ θj : ℝ) : ℝ :=
  R * Real.sin (ψ - θj + α) + K * R ^ 2 * Real.sin (2 * ψ - 2 * θj + β)

@[simp]
theorem orderParamPhaseRHS_def (K α β R ψ θj : ℝ) :
    orderParamPhaseRHS K α β R ψ θj =
      R * Real.sin (ψ - θj + α) + K * R ^ 2 * Real.sin (2 * ψ - 2 * θj + β) :=
  rfl

/-! ### Stuart–Landau Ensemble and Phase Reduction (Appendix A, Eqs. (A1)–(A8)) -/

/-- Three-body complex interaction kernel $W_k W_\ell W_j^* - |W_j|^2 W_j$ in Eq. (A1). -/
noncomputable def stuartLandauThreeBodyTerm (Wk Wl Wj : ℂ) : ℂ :=
  Wk * Wl * star Wj - ((Complex.normSq Wj : ℝ) : ℂ) * Wj

@[simp]
theorem stuartLandauThreeBodyTerm_def (Wk Wl Wj : ℂ) :
    stuartLandauThreeBodyTerm Wk Wl Wj =
      Wk * Wl * star Wj - ((Complex.normSq Wj : ℝ) : ℂ) * Wj :=
  rfl

/-- Right-hand side of the globally coupled Stuart–Landau oscillator ensemble (Eq. (A1)). -/
noncomputable def stuartLandauRHS (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ}
    (W : Fin N → ℂ) (j : Fin N) : ℂ :=
  (1 + Complex.I * (ωTilde : ℂ)) * W j -
    (1 + Complex.I * (c₂ : ℂ)) * ((Complex.normSq (W j) : ℝ) : ℂ) * W j +
    ((κ₁ : ℂ) * (1 + Complex.I * (c₁ : ℂ)) / (N : ℂ)) * ∑ k : Fin N, (W k - W j) +
    ((κ₂ : ℂ) * (1 + Complex.I * (c₃ : ℂ)) / ((N : ℂ) ^ 2)) *
      ∑ k : Fin N, ∑ l : Fin N, stuartLandauThreeBodyTerm (W k) (W l) (W j)

@[simp]
theorem stuartLandauRHS_def (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) {N : ℕ} (W : Fin N → ℂ) (j : Fin N) :
    stuartLandauRHS ωTilde c₁ c₂ c₃ κ₁ κ₂ W j =
      (1 + Complex.I * (ωTilde : ℂ)) * W j -
        (1 + Complex.I * (c₂ : ℂ)) * ((Complex.normSq (W j) : ℝ) : ℂ) * W j +
        ((κ₁ : ℂ) * (1 + Complex.I * (c₁ : ℂ)) / (N : ℂ)) * ∑ k : Fin N, (W k - W j) +
        ((κ₂ : ℂ) * (1 + Complex.I * (c₃ : ℂ)) / ((N : ℂ) ^ 2)) *
          ∑ k : Fin N, ∑ l : Fin N, stuartLandauThreeBodyTerm (W k) (W l) (W j) :=
  rfl

/-- Phase response curve $\mathbf{Z}(\theta) = (-\sin\theta - c_2\cos\theta,
\cos\theta - c_2\sin\theta)$ of the Stuart–Landau oscillator along the unit limit cycle. -/
noncomputable def stuartLandauPhaseResponse (c₂ θ : ℝ) : ℝ × ℝ :=
  (-Real.sin θ - c₂ * Real.cos θ, Real.cos θ - c₂ * Real.sin θ)

@[simp]
theorem stuartLandauPhaseResponse_def (c₂ θ : ℝ) :
    stuartLandauPhaseResponse c₂ θ =
      (-Real.sin θ - c₂ * Real.cos θ, Real.cos θ - c₂ * Real.sin θ) :=
  rfl

/-- Cartesian two-body interaction vector $\mathbf{p}_1(\theta_k, \theta_j)$ evaluated on the
unit limit cycle $\mathbf{X}_i = (\cos\theta_i, \sin\theta_i)$ in Eq. (A3). -/
noncomputable def stuartLandauTwoBodyCoupling (c₁ θk θj : ℝ) : ℝ × ℝ :=
  let z := (1 + Complex.I * (c₁ : ℂ)) *
    (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ)))
  (z.re, z.im)

@[simp]
theorem stuartLandauTwoBodyCoupling_def (c₁ θk θj : ℝ) :
    stuartLandauTwoBodyCoupling c₁ θk θj =
      let z := (1 + Complex.I * (c₁ : ℂ)) *
        (Complex.exp (Complex.I * (θk : ℂ)) - Complex.exp (Complex.I * (θj : ℂ)))
      (z.re, z.im) :=
  rfl

/-- Cartesian three-body interaction vector $\mathbf{p}_2(\theta_k, \theta_\ell, \theta_j)$
evaluated on the unit limit cycle in Eq. (A3). -/
noncomputable def stuartLandauThreeBodyCoupling (c₃ θk θl θj : ℝ) : ℝ × ℝ :=
  let z := (1 + Complex.I * (c₃ : ℂ)) *
    stuartLandauThreeBodyTerm
      (Complex.exp (Complex.I * (θk : ℂ)))
      (Complex.exp (Complex.I * (θl : ℂ)))
      (Complex.exp (Complex.I * (θj : ℂ)))
  (z.re, z.im)

@[simp]
theorem stuartLandauThreeBodyCoupling_def (c₃ θk θl θj : ℝ) :
    stuartLandauThreeBodyCoupling c₃ θk θl θj =
      let z := (1 + Complex.I * (c₃ : ℂ)) *
        stuartLandauThreeBodyTerm
          (Complex.exp (Complex.I * (θk : ℂ)))
          (Complex.exp (Complex.I * (θl : ℂ)))
          (Complex.exp (Complex.I * (θj : ℂ)))
      (z.re, z.im) :=
  rfl

/-- Effective pairwise phase lag $\alpha = \arg(1 + c_1 c_2 + (c_1 - c_2)i)$ in Eq. (A4). -/
noncomputable def stuartLandauReducedAlpha (c₁ c₂ : ℝ) : ℝ :=
  Complex.arg ((1 + c₁ * c₂ : ℝ) + Complex.I * (c₁ - c₂ : ℝ))

@[simp]
theorem stuartLandauReducedAlpha_def (c₁ c₂ : ℝ) :
    stuartLandauReducedAlpha c₁ c₂ =
      Complex.arg ((1 + c₁ * c₂ : ℝ) + Complex.I * (c₁ - c₂ : ℝ)) :=
  rfl

/-- Effective three-body phase lag $\beta = \arg(1 + c_3 c_2 + (c_3 - c_2)i)$ in Eq. (A5). -/
noncomputable def stuartLandauReducedBeta (c₃ c₂ : ℝ) : ℝ :=
  Complex.arg ((1 + c₃ * c₂ : ℝ) + Complex.I * (c₃ - c₂ : ℝ))

@[simp]
theorem stuartLandauReducedBeta_def (c₃ c₂ : ℝ) :
    stuartLandauReducedBeta c₃ c₂ =
      Complex.arg ((1 + c₃ * c₂ : ℝ) + Complex.I * (c₃ - c₂ : ℝ)) :=
  rfl

/-- Effective pairwise coupling strength $K_1 = \kappa_1\sqrt{(1+c_1^2)(1+c_2^2)}$ in Eq. (A6). -/
noncomputable def stuartLandauReducedK1 (κ₁ c₁ c₂ : ℝ) : ℝ :=
  κ₁ * Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2))

@[simp]
theorem stuartLandauReducedK1_def (κ₁ c₁ c₂ : ℝ) :
    stuartLandauReducedK1 κ₁ c₁ c₂ = κ₁ * Real.sqrt ((1 + c₁ ^ 2) * (1 + c₂ ^ 2)) :=
  rfl

/-- Effective three-body coupling strength $K_2 = \kappa_2\sqrt{(1+c_3^2)(1+c_2^2)}$
in Eq. (A7). -/
noncomputable def stuartLandauReducedK2 (κ₂ c₃ c₂ : ℝ) : ℝ :=
  κ₂ * Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2))

@[simp]
theorem stuartLandauReducedK2_def (κ₂ c₃ c₂ : ℝ) :
    stuartLandauReducedK2 κ₂ c₃ c₂ = κ₂ * Real.sqrt ((1 + c₃ ^ 2) * (1 + c₂ ^ 2)) :=
  rfl

/-- Effective natural frequency $\omega = \tilde{\omega} - c_2 - \kappa_1(c_1 - c_2)
- \kappa_2(c_3 - c_2)$ in Eq. (A8). -/
noncomputable def stuartLandauReducedOmega (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) : ℝ :=
  ωTilde - c₂ - κ₁ * (c₁ - c₂) - κ₂ * (c₃ - c₂)

@[simp]
theorem stuartLandauReducedOmega_def (ωTilde c₁ c₂ c₃ κ₁ κ₂ : ℝ) :
    stuartLandauReducedOmega ωTilde c₁ c₂ c₃ κ₁ κ₂ =
      ωTilde - c₂ - κ₁ * (c₁ - c₂) - κ₂ * (c₃ - c₂) :=
  rfl

/-! ### Full Synchronization and Incoherent-State Stability (Section IV, Eqs. (3)–(4)) -/

/-- Collective rotation frequency $\Omega = \sin\alpha + K\sin\beta$ of the fully synchronized
point cluster ($R = 1$) in Section IV. -/
noncomputable def fullSyncFrequency (K α β : ℝ) : ℝ :=
  Real.sin α + K * Real.sin β

@[simp]
theorem fullSyncFrequency_def (K α β : ℝ) :
    fullSyncFrequency K α β = Real.sin α + K * Real.sin β :=
  rfl

/-- Transverse linear stability eigenvalue $\lambda_{\mathrm{sync}} = -(\cos\alpha + 2K\cos\beta)$
of the fully synchronized state (multiplicity $N - 1$). -/
noncomputable def fullSyncTransverseEigenvalue (K α β : ℝ) : ℝ :=
  -(Real.cos α + 2 * K * Real.cos β)

@[simp]
theorem fullSyncTransverseEigenvalue_def (K α β : ℝ) :
    fullSyncTransverseEigenvalue K α β = -(Real.cos α + 2 * K * Real.cos β) :=
  rfl

/-- Linear stability predicate $\cos\alpha + 2K\cos\beta > 0$ for full synchronization
(Eq. (3)). -/
def IsLinearlyStableFullSync (K α β : ℝ) : Prop :=
  0 < Real.cos α + 2 * K * Real.cos β

@[simp]
theorem isLinearlyStableFullSync_def (K α β : ℝ) :
    IsLinearlyStableFullSync K α β = (0 < Real.cos α + 2 * K * Real.cos β) :=
  rfl

/-- Real growth rate $\mathrm{Re}(\lambda_{\mathrm{incoh}}) = \frac{1}{2}\cos\alpha$ of the
first Fourier mode around the incoherent state $R = 0$ (independent of $K$ and $\beta$). -/
noncomputable def incoherentGrowthRate (α : ℝ) : ℝ :=
  Real.cos α / 2

@[simp]
theorem incoherentGrowthRate_def (α : ℝ) :
    incoherentGrowthRate α = Real.cos α / 2 :=
  rfl

/-- Linear stability predicate $\cos\alpha < 0$ for the incoherent state $R = 0$. -/
def IsLinearlyStableIncoherent (α : ℝ) : Prop :=
  Real.cos α < 0

@[simp]
theorem isLinearlyStableIncoherent_def (α : ℝ) :
    IsLinearlyStableIncoherent α = (Real.cos α < 0) :=
  rfl

/-- Linear instability predicate $\cos\alpha > 0$ for the incoherent state $R = 0$
(correcting the sign typo $\cos\alpha < 0$ in Eq. (4) of `arXiv:2309.09265v2`). -/
def IsLinearlyUnstableIncoherent (α : ℝ) : Prop :=
  0 < Real.cos α

@[simp]
theorem isLinearlyUnstableIncoherent_def (α : ℝ) :
    IsLinearlyUnstableIncoherent α = (0 < Real.cos α) :=
  rfl

/-! ### Two-Cluster States and Slow Switching (Appendices C and D, Eqs. (B1)–(B6)) -/

/-- Pairwise phase interaction kernel $\Gamma(x) = \sin(x + \alpha)$ in Eq. (B1). -/
noncomputable def pairwiseKernel (α x : ℝ) : ℝ :=
  Real.sin (x + α)

@[simp]
theorem pairwiseKernel_def (α x : ℝ) :
    pairwiseKernel α x = Real.sin (x + α) :=
  rfl

/-- Three-body phase interaction kernel $g_2(x) = K\sin(x + \beta)$ in Eq. (B1). -/
noncomputable def tripletKernel (K β x : ℝ) : ℝ :=
  K * Real.sin (x + β)

@[simp]
theorem tripletKernel_def (K β x : ℝ) :
    tripletKernel K β x = K * Real.sin (x + β) :=
  rfl

/-- Angular velocity $\dot{\theta}_A$ of cluster $A$ (fraction $p$) at phase separation
$\Delta = \theta_A - \theta_B$ in Eq. (B2). -/
noncomputable def clusterPhaseARHS (K α β p Δ : ℝ) : ℝ :=
  p * pairwiseKernel α 0 + (1 - p) * pairwiseKernel α (-Δ) +
    p ^ 2 * tripletKernel K β 0 + 2 * p * (1 - p) * tripletKernel K β (-Δ) +
    (1 - p) ^ 2 * tripletKernel K β (-2 * Δ)

@[simp]
theorem clusterPhaseARHS_def (K α β p Δ : ℝ) :
    clusterPhaseARHS K α β p Δ =
      p * pairwiseKernel α 0 + (1 - p) * pairwiseKernel α (-Δ) +
        p ^ 2 * tripletKernel K β 0 + 2 * p * (1 - p) * tripletKernel K β (-Δ) +
        (1 - p) ^ 2 * tripletKernel K β (-2 * Δ) :=
  rfl

/-- Angular velocity $\dot{\theta}_B$ of cluster $B$ (fraction $1 - p$) at phase separation
$\Delta = \theta_A - \theta_B$ in Eq. (B3). -/
noncomputable def clusterPhaseBRHS (K α β p Δ : ℝ) : ℝ :=
  (1 - p) * pairwiseKernel α 0 + p * pairwiseKernel α Δ +
    (1 - p) ^ 2 * tripletKernel K β 0 + 2 * p * (1 - p) * tripletKernel K β Δ +
    p ^ 2 * tripletKernel K β (2 * Δ)

@[simp]
theorem clusterPhaseBRHS_def (K α β p Δ : ℝ) :
    clusterPhaseBRHS K α β p Δ =
      (1 - p) * pairwiseKernel α 0 + p * pairwiseKernel α Δ +
        (1 - p) ^ 2 * tripletKernel K β 0 + 2 * p * (1 - p) * tripletKernel K β Δ +
        p ^ 2 * tripletKernel K β (2 * Δ) :=
  rfl

/-- Evolution equation $\dot{\Delta} = \dot{\theta}_A - \dot{\theta}_B$ for the inter-cluster
phase difference $\Delta = \theta_A - \theta_B$ in Eq. (B4). -/
noncomputable def clusterDiffRHS (K α β p Δ : ℝ) : ℝ :=
  (2 * p - 1) * pairwiseKernel α 0 + (1 - p) * pairwiseKernel α (-Δ) - p * pairwiseKernel α Δ +
    (2 * p - 1) * tripletKernel K β 0 +
    2 * p * (1 - p) * (tripletKernel K β (-Δ) - tripletKernel K β Δ) +
    (1 - p) ^ 2 * tripletKernel K β (-2 * Δ) - p ^ 2 * tripletKernel K β (2 * Δ)

@[simp]
theorem clusterDiffRHS_def (K α β p Δ : ℝ) :
    clusterDiffRHS K α β p Δ =
      (2 * p - 1) * pairwiseKernel α 0 + (1 - p) * pairwiseKernel α (-Δ) - p * pairwiseKernel α Δ +
        (2 * p - 1) * tripletKernel K β 0 +
        2 * p * (1 - p) * (tripletKernel K β (-Δ) - tripletKernel K β Δ) +
        (1 - p) ^ 2 * tripletKernel K β (-2 * Δ) - p ^ 2 * tripletKernel K β (2 * Δ) :=
  rfl

/-- Equilibrium condition for a nontrivial two-cluster state $(p, \Delta)$ with
$p \in (0, 1)$, $\Delta \in (0, 2\pi)$, and $\dot{\Delta} = 0$ (Eq. (B4)). -/
def IsTwoClusterEquilibrium (K α β p Δ : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < Δ ∧ Δ < 2 * Real.pi ∧ clusterDiffRHS K α β p Δ = 0

@[simp]
theorem isTwoClusterEquilibrium_def (K α β p Δ : ℝ) :
    IsTwoClusterEquilibrium K α β p Δ =
      (0 < p ∧ p < 1 ∧ 0 < Δ ∧ Δ < 2 * Real.pi ∧ clusterDiffRHS K α β p Δ = 0) :=
  rfl

/-- Phase-locking stability eigenvalue $\lambda_L = \partial \dot{\Delta} / \partial \Delta$
of a two-cluster state (Eq. (B5)). -/
noncomputable def clusterLockingEigenvalue (K α β p Δ : ℝ) : ℝ :=
  -(1 - p) * Real.cos (-Δ + α) - p * Real.cos (Δ + α) -
    2 * p * (1 - p) * (K * Real.cos (-Δ + β) + K * Real.cos (Δ + β)) -
    2 * (1 - p) ^ 2 * (K * Real.cos (-2 * Δ + β)) -
    2 * p ^ 2 * (K * Real.cos (2 * Δ + β))

@[simp]
theorem clusterLockingEigenvalue_def (K α β p Δ : ℝ) :
    clusterLockingEigenvalue K α β p Δ =
      -(1 - p) * Real.cos (-Δ + α) - p * Real.cos (Δ + α) -
        2 * p * (1 - p) * (K * Real.cos (-Δ + β) + K * Real.cos (Δ + β)) -
        2 * (1 - p) ^ 2 * (K * Real.cos (-2 * Δ + β)) -
        2 * p ^ 2 * (K * Real.cos (2 * Δ + β)) :=
  rfl

/-- Cluster-$A$ disintegration stability eigenvalue $\lambda_A$ (Eq. (B6)). -/
noncomputable def clusterADisintegrationEigenvalue (K α β p Δ : ℝ) : ℝ :=
  -p * Real.cos α - (1 - p) * Real.cos (-Δ + α) -
    2 * p ^ 2 * (K * Real.cos β) -
    4 * p * (1 - p) * (K * Real.cos (-Δ + β)) -
    2 * (1 - p) ^ 2 * (K * Real.cos (-2 * Δ + β))

@[simp]
theorem clusterADisintegrationEigenvalue_def (K α β p Δ : ℝ) :
    clusterADisintegrationEigenvalue K α β p Δ =
      -p * Real.cos α - (1 - p) * Real.cos (-Δ + α) -
        2 * p ^ 2 * (K * Real.cos β) -
        4 * p * (1 - p) * (K * Real.cos (-Δ + β)) -
        2 * (1 - p) ^ 2 * (K * Real.cos (-2 * Δ + β)) :=
  rfl

/-- Cluster-$B$ disintegration stability eigenvalue $\lambda_B$, obtained from $\lambda_A$ by
the cluster-exchange symmetry $p \mapsto 1 - p$ and $\Delta \mapsto -\Delta$. -/
noncomputable def clusterBDisintegrationEigenvalue (K α β p Δ : ℝ) : ℝ :=
  -(1 - p) * Real.cos α - p * Real.cos (Δ + α) -
    2 * (1 - p) ^ 2 * (K * Real.cos β) -
    4 * p * (1 - p) * (K * Real.cos (Δ + β)) -
    2 * p ^ 2 * (K * Real.cos (2 * Δ + β))

@[simp]
theorem clusterBDisintegrationEigenvalue_def (K α β p Δ : ℝ) :
    clusterBDisintegrationEigenvalue K α β p Δ =
      -(1 - p) * Real.cos α - p * Real.cos (Δ + α) -
        2 * (1 - p) ^ 2 * (K * Real.cos β) -
        4 * p * (1 - p) * (K * Real.cos (Δ + β)) -
        2 * p ^ 2 * (K * Real.cos (2 * Δ + β)) :=
  rfl

/-- Linear stability of a two-cluster equilibrium $(p, \Delta)$: all three transverse and
locking eigenvalues $\lambda_L, \lambda_A, \lambda_B$ are strictly negative (Appendix C). -/
def IsLinearlyStableTwoCluster (K α β p Δ : ℝ) : Prop :=
  IsTwoClusterEquilibrium K α β p Δ ∧
    clusterLockingEigenvalue K α β p Δ < 0 ∧
    clusterADisintegrationEigenvalue K α β p Δ < 0 ∧
    clusterBDisintegrationEigenvalue K α β p Δ < 0

@[simp]
theorem isLinearlyStableTwoCluster_def (K α β p Δ : ℝ) :
    IsLinearlyStableTwoCluster K α β p Δ =
      (IsTwoClusterEquilibrium K α β p Δ ∧
        clusterLockingEigenvalue K α β p Δ < 0 ∧
        clusterADisintegrationEigenvalue K α β p Δ < 0 ∧
        clusterBDisintegrationEigenvalue K α β p Δ < 0) :=
  rfl

/-- Kori–Kuramoto stability conditions for the slow-switching heteroclinic cycle between
two saddle two-cluster states $\Delta_1 < \Delta_2 < \Delta_3$ (Appendix D). -/
def IsStableSlowSwitching (K α β : ℝ) : Prop :=
  ∃ p Δ₁ Δ₂ Δ₃ : ℝ,
    IsTwoClusterEquilibrium K α β p Δ₁ ∧
    IsTwoClusterEquilibrium K α β p Δ₂ ∧
    IsTwoClusterEquilibrium K α β p Δ₃ ∧
    Δ₁ < Δ₂ ∧ Δ₂ < Δ₃ ∧
    ¬ IsLinearlyStableFullSync K α β ∧
    0 < clusterLockingEigenvalue K α β p Δ₂ ∧
    clusterLockingEigenvalue K α β p Δ₁ < 0 ∧
    clusterLockingEigenvalue K α β p Δ₃ < 0 ∧
    0 < clusterADisintegrationEigenvalue K α β p Δ₁ ∧
    clusterBDisintegrationEigenvalue K α β p Δ₁ < 0 ∧
    clusterADisintegrationEigenvalue K α β p Δ₃ < 0 ∧
    0 < clusterBDisintegrationEigenvalue K α β p Δ₃

@[simp]
theorem isStableSlowSwitching_def (K α β : ℝ) :
    IsStableSlowSwitching K α β =
      (∃ p Δ₁ Δ₂ Δ₃ : ℝ,
        IsTwoClusterEquilibrium K α β p Δ₁ ∧
        IsTwoClusterEquilibrium K α β p Δ₂ ∧
        IsTwoClusterEquilibrium K α β p Δ₃ ∧
        Δ₁ < Δ₂ ∧ Δ₂ < Δ₃ ∧
        ¬ IsLinearlyStableFullSync K α β ∧
        0 < clusterLockingEigenvalue K α β p Δ₂ ∧
        clusterLockingEigenvalue K α β p Δ₁ < 0 ∧
        clusterLockingEigenvalue K α β p Δ₃ < 0 ∧
        0 < clusterADisintegrationEigenvalue K α β p Δ₁ ∧
        clusterBDisintegrationEigenvalue K α β p Δ₁ < 0 ∧
        clusterADisintegrationEigenvalue K α β p Δ₃ < 0 ∧
        0 < clusterBDisintegrationEigenvalue K α β p Δ₃) :=
  rfl

/-! ### Heterogeneous Natural Frequencies (Section V) -/

/-- Heterogeneous two- and three-body phase oscillator vector field with individual natural
frequencies $\omega_j$ (Section V). -/
noncomputable def heterogeneousTwoThreeBodyRHS {N : ℕ} (ω : Fin N → ℝ)
    (K₁ K₂ α β : ℝ) (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω j + (K₁ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) +
    (K₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β)

@[simp]
theorem heterogeneousTwoThreeBodyRHS_def {N : ℕ} (ω : Fin N → ℝ)
    (K₁ K₂ α β : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    heterogeneousTwoThreeBodyRHS ω K₁ K₂ α β θ j =
      ω j + (K₁ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j + α) +
        (K₂ / ((N : ℝ) ^ 2)) * ∑ k : Fin N, ∑ l : Fin N, Real.sin (θ k + θ l - 2 * θ j + β) :=
  rfl

/-- Centered Gaussian frequency distribution $\mathcal{N}(0, \sigma^2)$ used in Section V to
test robustness against frequency heterogeneity. -/
noncomputable def gaussianFreqLaw (σ : ℝ≥0) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (σ ^ 2)

@[simp]
theorem gaussianFreqLaw_def (σ : ℝ≥0) :
    gaussianFreqLaw σ = ProbabilityTheory.gaussianReal 0 (σ ^ 2) :=
  rfl

end Papers.arxiv_2309_09265
