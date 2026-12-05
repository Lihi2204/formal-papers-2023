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

public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import PaperLib.Dynamics.PiecewiseLinear.MasterStability
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2308_09655.PwlModels

/-!
# Weakly Coupled Phase-Oscillator Networks, Structure–Function Coherence, and Dead Zones

This module formalizes Section 4 (with companion Fourier expansions and alpha-synapse filtering in
`Papers.«arxiv-2308.09655».PhaseFourierAndSynapses`) of Stephen Coombes, Mustafa Şayli,
Rüdiger Thul, Rachel Nicks, Mason A. Porter, and Yi Ming Lai, *"Oscillatory networks: Insights from
piecewise-linear modeling"* (`arXiv:2308.09655`):

1. **Averaged phase-oscillator networks and stability**: Kuramoto-like phase dynamics
   (`phaseNetworkRHS`), period-averaged interaction (`phaseInteractionFn`) and $2\pi$-periodicity,
   exact Fréchet derivative (`phaseLockJacobian`), global synchrony existence and linear stability
   via `Matrix.outLaplacian`, global coupling spectra, the Kuramoto order parameter at synchrony
   ($1$) and splay ($0$), splay relative-equilibrium invariance (`phaseNetworkRHS_splay_eq`,
   `hasDerivAt_splay_relativeEquilibrium`), splay Jacobian eigenvectors
   (`phaseLockJacobian_splay_eigvec`), and the $N \to \infty$ continuum eigenvalue limit
   (`splayContinuumEigval_integral_eq`, `tendsto_splay_jacobian_eigval_atTop`,
   `erratum_splay_continuum_eigval_two_pi`).
2. **Structure–function coherence and biharmonic model**: asymptotic pairwise phase coherence
   (`HasPairwisePhaseCoherence`), the biharmonic interaction (`biharmonicH`), its derivative at
   $0$, and stability boundary $r_c = \cos(2\pi a) / 2$.
3. **Dead zones, separable coupling, and continuous 3-piece McKean neurons**: exact and
   $\xi$-approximate dead zones (`IsDeadZone`, `IsDeadZoneOnCycle`, `deadZoneSet`,
   `IsApproxDeadZone`), dead-zone symmetry (`IsDeadZoneSymmetric`) and undirected effective
   interaction graphs (`effectiveInteractionEdge`), Hadamard separable coupling
   (`separableCoupling`), and the 3-piece continuous McKean vector field (`contMcKeanRHS` reusing
   `morrisLecarRho`).

## Main declarations

- `phaseNetworkRHS`, `phaseInteractionFn`, `periodic_phaseInteractionFn`, `phaseLockJacobian`,
  `hasFDerivAt_phaseNetworkRHS`, `phaseLockJacobian_mulVec_const`, `phaseNetworkRHS_const_eq`,
  `phaseLockJacobian_sync_eq_neg_smul_outLaplacian`, `phaseLockJacobian_sync_eigval_re_neg`,
  `global_laplacian_transverse_eigval_pos_one`, `global_laplacian_eigenvalue_iff`,
  `erratum_global_laplacian_not_neg_one`, `splayPhase`, `kuramotoOrderParam_sync`,
  `kuramotoOrderParam_splay`, `phaseNetworkRHS_splay_eq`, `hasDerivAt_splay_relativeEquilibrium`,
  `splayMode`, `phaseLockJacobian_splay_eigvec`, `splayContinuumEigval_integral_eq`,
  `tendsto_splay_jacobian_eigval_atTop`, `erratum_splay_continuum_eigval_two_pi`
- `HasPairwisePhaseCoherence`, `biharmonicH`, `hasDerivAt_biharmonicH`,
  `biharmonicH_deriv_zero_iff`, `erratum_biharmonic_critical_r_ne_zero`,
  `erratum_biharmonic_fig6_deriv_pos`
- `IsDeadZone`, `IsDeadZoneOnCycle`, `deadZoneSet`, `IsApproxDeadZone`, `IsDeadZoneSymmetric`,
  `effectiveInteractionEdge`, `effectiveInteractionEdge_symm_of_deadZoneSymmetric`,
  `separableCoupling`, `contMcKeanRHS`, `continuous_contMcKeanRHS`

## Source correspondence

- `\label{sec:phaseoscnetworks}` (`SIAMRevMaintex-arxiv.tex`, lines 770–850;
  `\label{eq:phasedynamics}`, `\label{eq:H_Jacobian}`, `\label{Laplacian}`): `phaseNetworkRHS`,
  `phaseNetworkRHS_eq_averagedNetworkPhaseRHS`, `phaseInteractionFn`,
  `phaseInteractionFn_eq_of_period`, `periodic_phaseInteractionFn`, `phaseLockJacobian`,
  `hasFDerivAt_phaseNetworkRHS`, `phaseLockJacobian_mulVec_const`, `phaseNetworkRHS_const_eq`,
  `phaseNetworkRHS_const_eq_omega_of_zero`, `phaseNetworkRHS_const_eq_of_const_rowSum`,
  `phaseLockJacobian_sync_eq_neg_smul_outLaplacian`,
  `phaseLockJacobian_sync_mulVec_of_outLaplacian_eigvec`, `phaseLockJacobian_sync_eigval_re_neg`,
  `global_laplacian_transverse_eigval_pos_one`, `global_laplacian_eigenvalue_iff`,
  `erratum_global_laplacian_not_neg_one`, `splayPhase`, `kuramotoOrderParam_sync`,
  `kuramotoOrderParam_splay`, `phaseNetworkRHS_splay_eq`, `hasDerivAt_splay_relativeEquilibrium`,
  `splayMode`, `phaseLockJacobian_splay_eigvec`, `splayContinuumEigval_integral_eq`,
  `tendsto_splay_jacobian_eigval_atTop`, `erratum_splay_continuum_eigval_two_pi`.
- `\label{FC}`, `\label{biharmonic}` (`SIAMRevMaintex-arxiv.tex`, Section 4.1, lines 857–918):
  `HasPairwisePhaseCoherence`, `hasPairwisePhaseCoherence_phaseLocked`,
  `hasPairwisePhaseCoherence_sync`, `biharmonicH`, `periodic_biharmonicH`,
  `hasDerivAt_biharmonicH`, `deriv_biharmonicH_zero`, `biharmonicH_deriv_zero_iff`,
  `biharmonicH_sync_stable_iff`, `erratum_biharmonic_critical_r_ne_zero`,
  `erratum_biharmonic_fig6_deriv_pos`.
- `\label{this}`, `\label{fMcKeannadMorrisLecar}` (`SIAMRevMaintex-arxiv.tex`, Section 4.2,
  lines 923–1005): `IsDeadZone`, `IsDeadZoneOnCycle`, `deadZoneSet`, `deadZoneSet_isOpen`,
  `eq_zero_of_mem_deadZoneSet`, `IsApproxDeadZone`, `isApproxDeadZone_sSup_le`,
  `IsDeadZoneSymmetric`, `effectiveInteractionEdge`,
  `coupling_term_eq_zero_of_not_effectiveInteractionEdge`,
  `effectiveInteractionEdge_symm_of_deadZoneSymmetric`, `exists_deadZoneSymmetric_witness`,
  `separableCoupling`, `contMcKeanRHS`, `continuous_contMcKeanRHS`.

## Formalization notes

Three minor sign/scaling discrepancies in `arXiv:2308.09655` Section 4 are documented with
counterexamples and repaired statements (see `README.md#formalization-notes`):
1. Line 821: for global coupling $w_{ij} = 1 / N$, the combinatorial graph Laplacian has
   $(N - 1)$-fold eigenvalue $+1$ rather than $-1$ (`global_laplacian_eigenvalue_iff`,
   `erratum_global_laplacian_not_neg_one`); since $\widehat{H}(\varphi_0) = -\sigma H'(0)
   \mathcal{L}$, $\sigma H'(0) > 0$ still holds.
2. Lines 884 and 915: for $H(\theta) = -\sin(\theta - 2\pi a) + r \sin(2\theta)$, $H'(0) = 0$
   gives $r_c = \cos(2\pi a) / 2$ rather than $\cos(a) / 2$ (`biharmonicH_deriv_zero_iff`,
   `erratum_biharmonic_critical_r_ne_zero`, `erratum_biharmonic_fig6_deriv_pos`).
3. Line 825: the continuum splay-state eigenvalue limit is written as $-2\pi \mathrm{i} n \sigma
   H_{-n}$ in unit-period $[0, 1)$ scaling alongside $2\pi$-periodic $H(\theta)$ on
   $\theta \in [0, 2\pi)$, whereas the exact $2\pi$-periodic limit is
   $-\mathrm{i} n \sigma H_{-n}$ (`splayContinuumEigval_integral_eq`,
   `tendsto_splay_jacobian_eigval_atTop`, `erratum_splay_continuum_eigval_two_pi`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_09655

/-! ### 1. Averaged Phase-Oscillator Network, Jacobian, and Global Coupling -/

section PhaseOscillatorNetwork

/-- Right-hand side $\omega + \sigma \sum_{j} W_{ij} H(\theta_j - \theta_i)$ of the weakly coupled
period-averaged phase-oscillator network. -/
def phaseNetworkRHS (ω σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ := ω + σ * ∑ j : Fin N, W i j * H (θ j - θ i)
theorem phaseNetworkRHS_def (ω σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H θ i = ω + σ * ∑ j : Fin N, W i j * H (θ j - θ i) := rfl

/-- `phaseNetworkRHS` agrees with `Dynamics.averagedNetworkPhaseRHS` for weights $\sigma W_{ij}$. -/
theorem phaseNetworkRHS_eq_averagedNetworkPhaseRHS (ω σ : ℝ) {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H θ i =
      Dynamics.averagedNetworkPhaseRHS ω (fun r s ↦ σ * W r s) H θ i := by
  rw [phaseNetworkRHS_def, Dynamics.averagedNetworkPhaseRHS_def, Finset.mul_sum]
  exact congrArg (ω + ·) (Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)

@[simp] theorem phaseNetworkRHS_add_const (ω σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (H : ℝ → ℝ) (θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H (fun j ↦ θ j + c) i = phaseNetworkRHS ω σ W H θ i := by
  simp only [phaseNetworkRHS_def, add_sub_add_right_eq_sub]

/-- Period-averaged phase-interaction function
$H(\theta) = T^{-1} \int_0^T \mathcal{Z}(t) \cdot
  G(x^\gamma(t), x^\gamma(t + \theta T / (2\pi)))\,dt$. -/
noncomputable def phaseInteractionFn {m : ℕ} (T : ℝ) (Z : ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (xγ : ℝ → Fin m → ℝ) (θ : ℝ) : ℝ :=
  Dynamics.periodAverage T (fun t ↦ Z t ⬝ᵥ G (xγ t) (xγ (t + θ * T / (2 * Real.pi))))
theorem phaseInteractionFn_def {m : ℕ} (T : ℝ) (Z : ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) (xγ : ℝ → Fin m → ℝ) (θ : ℝ) :
    phaseInteractionFn T Z G xγ θ =
      Dynamics.periodAverage T (fun t ↦ Z t ⬝ᵥ G (xγ t) (xγ (t + θ * T / (2 * Real.pi)))) := rfl

/-- When $T = 2\pi / \omega$ ($\omega \ne 0$), the shift $\theta T / (2\pi)$ equals
$\theta / \omega$. -/
theorem phaseInteractionFn_eq_of_period {m : ℕ} {T ω : ℝ} (hω : ω ≠ 0) (hT : T = 2 * Real.pi / ω)
    (Z : ℝ → Fin m → ℝ) (G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
    (xγ : ℝ → Fin m → ℝ) (θ : ℝ) :
    phaseInteractionFn T Z G xγ θ =
      Dynamics.periodAverage T (fun t ↦ Z t ⬝ᵥ G (xγ t) (xγ (t + θ / ω))) := by
  rw [phaseInteractionFn_def]; congr 1; funext t
  rw [show θ * T / (2 * Real.pi) = θ / ω by rw [hT]; field_simp [hω, Real.two_pi_pos.ne']]

/-- If the limit cycle $x^\gamma$ is $T$-periodic, `phaseInteractionFn T Z G xγ` is
$2\pi$-periodic. -/
theorem periodic_phaseInteractionFn {m : ℕ} {T : ℝ} (Z : ℝ → Fin m → ℝ)
    (G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ) {xγ : ℝ → Fin m → ℝ}
    (hxγ : Function.Periodic xγ T) :
    Function.Periodic (phaseInteractionFn T Z G xγ) (2 * Real.pi) := by
  intro θ; rw [phaseInteractionFn_def, phaseInteractionFn_def]; congr 1; funext t
  have hshift : t + (θ + 2 * Real.pi) * T / (2 * Real.pi) =
      (t + θ * T / (2 * Real.pi)) + T := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]; ring
  rw [hshift, hxγ (t + θ * T / (2 * Real.pi))]

/-- Jacobian matrix $\widehat{H}(\Phi)$ of the averaged phase-oscillator network at $\varphi$, with
$(i, j)$ entry $\sigma [H'(\varphi_j - \varphi_i) W_{ij} -
  \delta_{ij} \sum_k H'(\varphi_k - \varphi_i) W_{ik}]$. -/
def phaseLockJacobian (σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H' : ℝ → ℝ)
    (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    σ * (H' (φ j - φ i) * W i j - if i = j then ∑ k : Fin N, H' (φ k - φ i) * W i k else 0)

@[simp] theorem phaseLockJacobian_apply (σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (H' : ℝ → ℝ) (φ : Fin N → ℝ) (i j : Fin N) :
    phaseLockJacobian σ W H' φ i j = σ * (H' (φ j - φ i) * W i j -
      if i = j then ∑ k : Fin N, H' (φ k - φ i) * W i k else 0) := rfl

/-- Exact Fréchet derivative of `phaseNetworkRHS`: if $H$ has derivative $H'(\varphi_j - \varphi_i)$
at $\varphi_j - \varphi_i$ for all $i, j$, then `phaseNetworkRHS ω σ W H` has Fréchet derivative
`(phaseLockJacobian σ W H' φ).mulVecLin.toContinuousLinearMap` at $\varphi$. -/
theorem hasFDerivAt_phaseNetworkRHS (ω σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {H H' : ℝ → ℝ} {φ : Fin N → ℝ}
    (hH : ∀ i j : Fin N, HasDerivAt H (H' (φ j - φ i)) (φ j - φ i)) :
    HasFDerivAt (phaseNetworkRHS ω σ W H)
      (phaseLockJacobian σ W H' φ).mulVecLin.toContinuousLinearMap φ := by
  let pr : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
  let L : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i ↦
    σ • ∑ j : Fin N, (W i j * H' (φ j - φ i)) • (pr j - pr i)
  have hpi : HasFDerivAt (phaseNetworkRHS ω σ W H) (ContinuousLinearMap.pi L) φ := by
    rw [hasFDerivAt_pi]; intro i
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        HasFDerivAt (fun θ : Fin N → ℝ ↦ W i j * H (θ j - θ i))
          ((W i j * H' (φ j - φ i)) • (pr j - pr i)) φ := fun j _ ↦ by
      have hmul := ((hH i j).comp_hasFDerivAt φ
        ((pr j).hasFDerivAt.sub (pr i).hasFDerivAt)).const_mul (W i j)
      rwa [smul_smul] at hmul
    have hsum : HasFDerivAt (fun θ : Fin N → ℝ ↦ ∑ j : Fin N, W i j * H (θ j - θ i))
        (∑ j : Fin N, (W i j * H' (φ j - φ i)) • (pr j - pr i)) φ := by
      simpa only [Finset.sum_fn] using HasFDerivAt.sum hterm
    have hadd := (hasFDerivAt_const ω φ).add (hsum.const_mul σ)
    rwa [zero_add] at hadd
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply, L, pr, smul_apply, sum_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, phaseLockJacobian_apply]
  have h1 : ∑ j : Fin N, W i j * H' (φ j - φ i) * (v j - v i) =
      (∑ j : Fin N, H' (φ j - φ i) * W i j * v j) -
        (∑ k : Fin N, H' (φ k - φ i) * W i k) * v i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ j : Fin N,
      (H' (φ j - φ i) * W i j - if i = j then ∑ k : Fin N, H' (φ k - φ i) * W i k else 0) * v j =
      (∑ j : Fin N, H' (φ j - φ i) * W i j * v j) -
        (∑ k : Fin N, H' (φ k - φ i) * W i k) * v i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [h1, ← h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Every row of `phaseLockJacobian σ W H' φ` sums to zero. -/
theorem sum_phaseLockJacobian_row (σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H' : ℝ → ℝ)
    (φ : Fin N → ℝ) (i : Fin N) : ∑ j : Fin N, phaseLockJacobian σ W H' φ i j = 0 := by
  simp only [phaseLockJacobian_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]

/-- Uniform phase-shift zero mode: `phaseLockJacobian σ W H' φ` annihilates constant vectors. -/
@[simp] theorem phaseLockJacobian_mulVec_const (σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (H' : ℝ → ℝ) (φ : Fin N → ℝ) (c : ℝ) : phaseLockJacobian σ W H' φ *ᵥ (fun _ ↦ c) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul,
    sum_phaseLockJacobian_row, zero_mul]

/-- At synchrony $\varphi_j = \varphi_0$, node $i$'s velocity is
$\omega + \sigma (\sum_j W_{ij}) H(0)$. -/
theorem phaseNetworkRHS_const_eq (ω σ : ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (H : ℝ → ℝ) (φ₀ : ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H (fun _ ↦ φ₀) i = ω + σ * (∑ j : Fin N, W i j) * H 0 := by
  simp only [phaseNetworkRHS_def, sub_self, ← Finset.sum_mul, mul_assoc]

/-- Synchronous existence when $H(0) = 0$: every oscillator has velocity $\omega$ at synchrony. -/
theorem phaseNetworkRHS_const_eq_omega_of_zero (ω σ : ℝ) {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) {H : ℝ → ℝ} (hH0 : H 0 = 0) (φ₀ : ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H (fun _ ↦ φ₀) i = ω := by
  rw [phaseNetworkRHS_const_eq, hH0, mul_zero, add_zero]

/-- Synchronous existence for constant row-sum networks ($\sum_j W_{ij} = c$). -/
theorem phaseNetworkRHS_const_eq_of_const_rowSum (ω σ : ℝ) {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hrow : ∀ i : Fin N, ∑ j : Fin N, W i j = c)
    (H : ℝ → ℝ) (φ₀ : ℝ) (i : Fin N) :
    phaseNetworkRHS ω σ W H (fun _ ↦ φ₀) i = ω + σ * c * H 0 := by
  rw [phaseNetworkRHS_const_eq, hrow i]

/-- At synchrony $\varphi_j = \varphi_0$, `phaseLockJacobian` equals
$-(\sigma H'(0)) \cdot \mathcal{L}(W)$. -/
theorem phaseLockJacobian_sync_eq_neg_smul_outLaplacian (σ : ℝ) {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (H' : ℝ → ℝ) (φ₀ : ℝ) :
    phaseLockJacobian σ W H' (fun _ ↦ φ₀) = (-(σ * H' 0)) • W.outLaplacian := by
  ext i j; simp only [phaseLockJacobian_apply, sub_self, Matrix.outLaplacian_apply,
    Matrix.outWeight_def, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; split_ifs <;> ring

/-- Every complex eigenvector $u$ of `W.outLaplacian` with eigenvalue $\mu$ is an
eigenvector of the synchronous Jacobian with eigenvalue $-(\sigma H'(0)) \mu$. -/
theorem phaseLockJacobian_sync_mulVec_of_outLaplacian_eigvec (σ : ℝ) {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (H' : ℝ → ℝ) (φ₀ : ℝ) {u : Fin N → ℂ} {μ : ℂ}
    (hu : W.outLaplacian.map Complex.ofReal *ᵥ u = μ • u) :
    (phaseLockJacobian σ W H' (fun _ ↦ φ₀)).map Complex.ofReal *ᵥ u =
      ((-(σ * H' 0) : ℂ) * μ) • u := by
  have hmap : (phaseLockJacobian σ W H' (fun _ ↦ φ₀)).map Complex.ofReal =
      (-(σ * H' 0) : ℂ) • W.outLaplacian.map Complex.ofReal := by
    rw [phaseLockJacobian_sync_eq_neg_smul_outLaplacian]; ext i j; simp
  rw [hmap, Matrix.smul_mulVec, hu, smul_smul]

/-- **Linear stability criterion for global synchrony**: if $\sigma H'(0) > 0$ and every nonzero
complex eigenvalue $\mu$ of `W.outLaplacian.map Complex.ofReal` has
$\mathrm{Re}\,\mu > 0$, then every nonzero complex eigenvalue $\lambda$ of the synchronous Jacobian
has $\mathrm{Re}\,\lambda < 0$. -/
theorem phaseLockJacobian_sync_eigval_re_neg {σ : ℝ} {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {H' : ℝ → ℝ} (hσH : 0 < σ * H' 0)
    (hlap : ∀ (μ : ℂ) (v : Fin N → ℂ), v ≠ 0 →
      W.outLaplacian.map Complex.ofReal *ᵥ v = μ • v → μ ≠ 0 → 0 < μ.re)
    (φ₀ : ℝ) {lam : ℂ} {u : Fin N → ℂ} (hu : u ≠ 0)
    (heig : (phaseLockJacobian σ W H' (fun _ ↦ φ₀)).map Complex.ofReal *ᵥ u = lam • u)
    (hlam : lam ≠ 0) : lam.re < 0 := by
  have hc_ne : ((σ * H' 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσH.ne'
  have hmap : (phaseLockJacobian σ W H' (fun _ ↦ φ₀)).map Complex.ofReal =
      (-((σ * H' 0 : ℝ) : ℂ)) • W.outLaplacian.map Complex.ofReal := by
    rw [phaseLockJacobian_sync_eq_neg_smul_outLaplacian]; ext i j; simp
  rw [hmap, Matrix.smul_mulVec] at heig
  set μ : ℂ := -lam / ((σ * H' 0 : ℝ) : ℂ)
  have hμ_eig : W.outLaplacian.map Complex.ofReal *ᵥ u = μ • u := by
    have hsmul := congrArg (fun w : Fin N → ℂ ↦ (-((σ * H' 0 : ℝ) : ℂ))⁻¹ • w) heig
    simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc_ne), one_smul] at hsmul
    rwa [show (-((σ * H' 0 : ℝ) : ℂ))⁻¹ * lam = μ by simp only [μ]; field_simp [hc_ne]] at hsmul
  have hμ_pos : 0 < μ.re := hlap μ u hu hμ_eig (div_ne_zero (neg_ne_zero.mpr hlam) hc_ne)
  rw [show lam = -(((σ * H' 0 : ℝ) : ℂ) * μ) by simp only [μ]; field_simp [hc_ne],
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

/-- **Global coupling transversal eigenvalue $+1$**: for $W_{ij} = 1 / N$ ($N \ne 0$), every
zero-sum vector $u$ satisfies $\mathcal{L} u = 1 \cdot u$ and
$\widehat{H}(\varphi_0) u = -(\sigma H'(0)) u$. -/
theorem global_laplacian_transverse_eigval_pos_one {N : ℕ} (hN : N ≠ 0) (σ : ℝ) (H' : ℝ → ℝ)
    (φ₀ : ℝ) {u : Fin N → ℝ} (hu : ∑ j : Fin N, u j = 0) :
    (Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ u = (1 : ℝ) • u ∧
      phaseLockJacobian σ (Dynamics.globalCouplingMatrix N) H' (fun _ ↦ φ₀) *ᵥ u =
        (-(σ * H' 0)) • u := by
  have hlap := Dynamics.outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero hN hu
  refine ⟨by simpa only [one_smul] using hlap, ?_⟩
  rw [phaseLockJacobian_sync_eq_neg_smul_outLaplacian, Matrix.smul_mulVec, hlap]

/-- Complete real eigenvalue classification of the global coupling Laplacian for $N \ge 2$:
$\lambda$ is an eigenvalue if and only if $\lambda = 0$ or $\lambda = 1$. -/
theorem global_laplacian_eigenvalue_iff {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) :
    (∃ u : Fin N → ℝ, u ≠ 0 ∧
      (Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ u = lam • u) ↔
      lam = 0 ∨ lam = 1 := by
  have hN0 : N ≠ 0 := by omega
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  constructor
  · rintro ⟨u, hu_ne, heig⟩
    have hcomp : ∀ i : Fin N, u i - (N : ℝ)⁻¹ * ∑ j : Fin N, u j = lam * u i := fun i ↦ by
      have hlhs : ((Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ u) i =
          u i - (N : ℝ)⁻¹ * ∑ j : Fin N, u j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.outLaplacian_apply, Matrix.outWeight_def,
          Dynamics.globalCouplingMatrix_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show (∑ j : Fin N, (if i = j then ∑ _k : Fin N, (N : ℝ)⁻¹ else 0) * u j) = u i by
          simp [hN_real]]
      rw [← hlhs, heig, Pi.smul_apply, smul_eq_mul]
    have hsum_zero : lam * ∑ i : Fin N, u i = 0 := by
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hcomp i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_real, one_mul, sub_self,
        ← Finset.mul_sum] at hsum
      exact hsum.symm
    rcases mul_eq_zero.mp hsum_zero with hlam0 | hsum0
    · exact Or.inl hlam0
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, u i₀ ≠ 0 := Function.ne_iff.mp hu_ne
      have hi := hcomp i₀; rw [hsum0, mul_zero, sub_zero] at hi
      exact Or.inr (mul_right_cancel₀ hi₀ (by linarith))
  · rintro (rfl | rfl)
    · refine ⟨fun _ ↦ 1, fun h0 ↦ by have := congrFun h0 ⟨0, by omega⟩; norm_num at this, ?_⟩
      simpa only [zero_smul] using Dynamics.outLaplacian_globalCouplingMatrix_mulVec_one N
    · let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      let u : Fin N → ℝ := Pi.single i0 1 - Pi.single i1 1
      refine ⟨u, fun h0 ↦ by have hval := congrFun h0 i0; simp [u, hi01] at hval, ?_⟩
      simpa only [one_smul] using
        Dynamics.outLaplacian_globalCouplingMatrix_mulVec_of_sum_eq_zero hN0
          (by simp [u, Finset.sum_sub_distrib])

/-- **Discrepancy counterexample (Section 4, line 821)**: for any $N \ge 2$, $-1$ is not an
eigenvalue of `(Dynamics.globalCouplingMatrix N).outLaplacian`. -/
theorem erratum_global_laplacian_not_neg_one {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ u : Fin N → ℝ, u ≠ 0 ∧
      (Dynamics.globalCouplingMatrix N).outLaplacian *ᵥ u = (-1 : ℝ) • u := by
  rw [global_laplacian_eigenvalue_iff hN]; norm_num

/-- Concrete $N = 2$ instance of `erratum_global_laplacian_not_neg_one`. -/
theorem erratum_global_laplacian_two_not_neg_one :
    ¬ ∃ u : Fin 2 → ℝ, u ≠ 0 ∧
      (Dynamics.globalCouplingMatrix 2).outLaplacian *ᵥ u = (-1 : ℝ) • u :=
  erratum_global_laplacian_not_neg_one (by decide)

/-- The $N$-oscillator splay-state configuration $\theta_j = 2\pi j / N$. -/
noncomputable def splayPhase (N : ℕ) (j : Fin N) : ℝ := 2 * Real.pi * (j : ℝ) / N
theorem splayPhase_def (N : ℕ) (j : Fin N) : splayPhase N j = 2 * Real.pi * (j : ℝ) / N := rfl

/-- At global synchrony $\theta_j = \varphi_0$ ($N \ge 1$), the Kuramoto order parameter is $1$. -/
theorem kuramotoOrderParam_sync {N : ℕ} (hN : 0 < N) (φ₀ : ℝ) :
    Dynamics.kuramotoOrderParam N (fun _ ↦ φ₀) = 1 := Dynamics.kuramotoOrderParam_const hN φ₀

/-- At the splay state $\theta_j = 2\pi j / N$ ($N \ge 2$), the Kuramoto order parameter is $0$. -/
theorem kuramotoOrderParam_splay {N : ℕ} (hN : 2 ≤ N) :
    Dynamics.kuramotoOrderParam N (splayPhase N) = 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hterm : ∀ j : Fin N, Complex.exp (Complex.I * (splayPhase N j : ℂ)) = ζ ^ (j : ℕ) := by
    intro j; simp only [splayPhase_def, ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpow : ζ ^ N = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I by
      field_simp [hN_ne], Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ - 1 ≠ 0 := fun hsub ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hsub)
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hcast : ((m * (N : ℤ) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast; apply mul_left_cancel₀ h2piI
      calc 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (N : ℂ))
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by ring
        _ = (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) * (N : ℂ) := by rw [← hm]
        _ = 2 * (Real.pi : ℂ) * Complex.I * 1 := by field_simp [hN_ne]
    have hmN : m * (N : ℤ) = 1 := Int.cast_injective hcast
    have hN_int : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    rcases le_or_gt m 0 with hm0 | hm0 <;> [nlinarith; (have : 1 ≤ m := hm0; nlinarith)]
  have hsum_range : ∑ k ∈ Finset.range N, ζ ^ k = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hpow, sub_self])).resolve_right hζ_ne
  have hsum_fin : ∑ j : Fin N, Complex.exp (Complex.I * (splayPhase N j : ℂ)) = 0 := by
    simp_rw [hterm]; rwa [Fin.sum_univ_eq_sum_range]
  rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, hsum_fin, mul_zero,
    norm_zero]

private lemma splayPhase_sub {N : ℕ} (i j : Fin N) :
    ∃ m : ℤ, splayPhase N j - splayPhase N i = splayPhase N (j - i) + m * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · refine ⟨0, ?_⟩
    have hval : ((j - i : Fin N) : ℕ) = (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_le.mpr hij
    simp only [splayPhase_def, hval, Int.cast_zero, zero_mul, add_zero]
    rw [Nat.cast_sub hij]; ring
  · push Not at hij
    refine ⟨-1, ?_⟩
    have hval : ((j - i : Fin N) : ℕ) = N + (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_lt.mpr hij
    have hle : (i : ℕ) ≤ N + (j : ℕ) := by omega
    simp only [splayPhase_def, hval, Int.cast_neg, Int.cast_one]
    rw [Nat.cast_sub hle, Nat.cast_add]; field_simp [hN]; ring

/-- **Splay-state constant-velocity invariance** (Section 4, line 823): for global coupling
$W_{ij} = 1/N$ ($N \neq 0$) and $2\pi$-periodic $H$, every oscillator at `splayPhase N` has
identical velocity $\Omega = \omega + \sigma N^{-1} \sum_k H(2\pi k / N)$. -/
theorem phaseNetworkRHS_splay_eq (ω σ : ℝ) {N : ℕ} (hN : N ≠ 0) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (i : Fin N) :
    phaseNetworkRHS ω σ (Dynamics.globalCouplingMatrix N) H (splayPhase N) i =
      ω + σ * (N : ℝ)⁻¹ * ∑ k : Fin N, H (splayPhase N k) := by
  have : NeZero N := ⟨hN⟩
  rw [phaseNetworkRHS_def, Dynamics.globalCouplingMatrix_def]
  simp only [Matrix.of_apply, ← Finset.mul_sum, ← mul_assoc]
  congr 2
  have hterm : ∀ j : Fin N, H (splayPhase N j - splayPhase N i) = H (splayPhase N (j - i)) :=
    fun j ↦ by
      obtain ⟨m, hm⟩ := splayPhase_sub i j
      rw [hm, ← zsmul_eq_mul, (hH.zsmul m) (splayPhase N (j - i))]
  simp_rw [hterm]
  exact (Equiv.subRight i).sum_comp fun k ↦ H (splayPhase N k)

/-- **Splay-state relative equilibrium ODE** (Section 4, line 823): for $N \neq 0$ and
$2\pi$-periodic $H$, $\theta_i(t) = \Omega t + 2\pi i / N$ with $\Omega = \omega + \sigma N^{-1}
\sum_k H(2\pi k / N)$ solves the globally coupled phase-oscillator network ODE for every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_splay_relativeEquilibrium (ω σ : ℝ) {N : ℕ} (hN : N ≠ 0) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (t : ℝ) (i : Fin N) :
    let Ω := ω + σ * (N : ℝ)⁻¹ * ∑ k : Fin N, H (splayPhase N k)
    HasDerivAt (fun s ↦ Ω * s + splayPhase N i)
      (phaseNetworkRHS ω σ (Dynamics.globalCouplingMatrix N) H
        (fun j ↦ Ω * t + splayPhase N j) i) t := by
  intro Ω
  have hderiv : HasDerivAt (fun s ↦ Ω * s + splayPhase N i) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const (splayPhase N i)
  refine hderiv.congr_deriv ?_
  have hrhs : phaseNetworkRHS ω σ (Dynamics.globalCouplingMatrix N) H
      (fun j ↦ Ω * t + splayPhase N j) i =
      phaseNetworkRHS ω σ (Dynamics.globalCouplingMatrix N) H (splayPhase N) i := by
    simp only [phaseNetworkRHS_def, add_sub_add_left_eq_sub]
  rw [hrhs, phaseNetworkRHS_splay_eq ω σ hN hH i]

/-- Discrete $n$-th Fourier splay perturbation mode $u^{(n)}_j = e^{i n (2\pi j / N)}$. -/
noncomputable def splayMode (N : ℕ) (n : ℤ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (splayPhase N j : ℂ))

theorem splayMode_def (N : ℕ) (n : ℤ) (j : Fin N) :
    splayMode N n j = Complex.exp (Complex.I * (n : ℂ) * (splayPhase N j : ℂ)) := rfl

theorem splayMode_ne_zero {N : ℕ} (hN : N ≠ 0) (n : ℤ) : splayMode N n ≠ 0 := fun h0 ↦ by
  have := congrFun h0 ⟨0, Nat.pos_of_ne_zero hN⟩
  exact Complex.exp_ne_zero _ this

/-- **Splay-state Jacobian eigenvector identity** (Section 4, line 825): for globally coupled
oscillators with $2\pi$-periodic $H'$, `splayMode N n` is an exact eigenvector of
`phaseLockJacobian` at `splayPhase N` with discrete eigenvalue
$\sigma N^{-1} \sum_k H'(2\pi k / N) (e^{i n (2\pi k / N)} - 1)$. -/
theorem phaseLockJacobian_splay_eigvec (σ : ℝ) {N : ℕ} (hN : N ≠ 0) {H' : ℝ → ℝ}
    (hH' : Function.Periodic H' (2 * Real.pi)) (n : ℤ) :
    (phaseLockJacobian σ (Dynamics.globalCouplingMatrix N) H' (splayPhase N)).map
        Complex.ofReal *ᵥ splayMode N n =
      ((σ : ℂ) * (N : ℂ)⁻¹ * ∑ k : Fin N,
        (H' (splayPhase N k) : ℂ) * (splayMode N n k - 1)) • splayMode N n := by
  have : NeZero N := ⟨hN⟩
  ext i
  have hexp : ∀ j : Fin N, splayMode N n j = splayMode N n (j - i) * splayMode N n i := fun j ↦ by
    obtain ⟨m, hm⟩ := splayPhase_sub i j
    rw [splayMode_def, splayMode_def, splayMode_def, ← Complex.exp_add]
    have hsum : splayPhase N j = (splayPhase N (j - i) + splayPhase N i) + m * (2 * Real.pi) := by
      linarith
    rw [hsum]; push_cast
    rw [show Complex.I * (n : ℂ) * ((splayPhase N (j - i) : ℂ) + (splayPhase N i : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ))) =
      (Complex.I * (n : ℂ) * (splayPhase N (j - i) : ℂ) +
        Complex.I * (n : ℂ) * (splayPhase N i : ℂ)) +
      ((n * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper : ∀ j : Fin N, H' (splayPhase N j - splayPhase N i) = H' (splayPhase N (j - i)) :=
    fun j ↦ by
      obtain ⟨m, hm⟩ := splayPhase_sub i j
      rw [hm, ← zsmul_eq_mul, (hH'.zsmul m) (splayPhase N (j - i))]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, phaseLockJacobian_apply,
    Dynamics.globalCouplingMatrix_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast, apply_ite Complex.ofReal,
    Complex.ofReal_sum, Complex.ofReal_zero]
  have hdiag : ∑ j : Fin N, (σ : ℂ) * (if i = j then
      ∑ k : Fin N, (H' (splayPhase N k - splayPhase N i) : ℂ) * (N : ℂ)⁻¹ else 0) *
      splayMode N n j =
      (σ : ℂ) * (N : ℂ)⁻¹ * (∑ k : Fin N, (H' (splayPhase N (k - i)) : ℂ)) * splayMode N n i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ← Finset.sum_mul]
      simp_rw [hper]; ring
    · intro j _ hij; simp [hij.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hsplit : ∑ j : Fin N, (σ : ℂ) * ((H' (splayPhase N j - splayPhase N i) : ℂ) * (N : ℂ)⁻¹ -
      if i = j then ∑ k : Fin N, (H' (splayPhase N k - splayPhase N i) : ℂ) * (N : ℂ)⁻¹ else 0) *
      splayMode N n j =
      (∑ j : Fin N, (σ : ℂ) * (H' (splayPhase N (j - i)) : ℂ) * (N : ℂ)⁻¹ *
        (splayMode N n (j - i) * splayMode N n i)) -
      ∑ j : Fin N, (σ : ℂ) * (if i = j then
        ∑ k : Fin N, (H' (splayPhase N k - splayPhase N i) : ℂ) * (N : ℂ)⁻¹ else 0) *
        splayMode N n j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hper j, hexp j]; ring
  rw [hsplit, hdiag]
  have hr1 : ∑ j : Fin N, (σ : ℂ) * (H' (splayPhase N (j - i)) : ℂ) * (N : ℂ)⁻¹ *
      (splayMode N n (j - i) * splayMode N n i) =
      (σ : ℂ) * (N : ℂ)⁻¹ * (∑ k : Fin N, (H' (splayPhase N k) : ℂ) * splayMode N n k) *
        splayMode N n i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    have hreidx := (Equiv.subRight i).sum_comp fun k : Fin N ↦
      (σ : ℂ) * (N : ℂ)⁻¹ * ((H' (splayPhase N k) : ℂ) * splayMode N n k) * splayMode N n i
    rw [← hreidx]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Equiv.subRight_apply]; ring
  have hr2 : ∑ k : Fin N, (H' (splayPhase N (k - i)) : ℂ) =
      ∑ k : Fin N, (H' (splayPhase N k) : ℂ) :=
    (Equiv.subRight i).sum_comp fun k : Fin N ↦ (H' (splayPhase N k) : ℂ)
  rw [hr1, hr2, ← sub_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_sub, mul_one]

private lemma fourierCoeffOn_real_eq (g : ℝ → ℝ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g θ : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [fourierCoeffOn_eq_integral (fun θ ↦ (g θ : ℂ)) n Real.two_pi_pos, sub_zero,
    one_div, Complex.real_smul]
  rw [← Complex.ofReal_inv]
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [smul_eq_mul, fourier_coe_apply, mul_comm]
  congr 1
  push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [h2pi]

/-- **Continuum splay-state eigenvalue identity** (Section 4, line 825; exact $2\pi$-periodic
convention $-\mathrm{i} n \sigma H_{-n}$): for differentiable $2\pi$-periodic $H$ with continuous
derivative $H'$,
$\sigma (2\pi)^{-1} \int_0^{2\pi} H'(\theta)(e^{\mathrm{i} n \theta} - 1)\,d\theta =
-\mathrm{i} n \sigma H_{-n}$. -/
theorem splayContinuumEigval_integral_eq (σ : ℝ) {H H' : ℝ → ℝ}
    (hderiv : ∀ θ : ℝ, HasDerivAt H (H' θ) θ) (hcont' : Continuous H')
    (hper : Function.Periodic H (2 * Real.pi)) (n : ℤ) :
    (σ : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (H' θ : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) - 1) =
      -Complex.I * (n : ℂ) * (σ : ℂ) * fourierCoeffOn Real.two_pi_pos (fun θ ↦ (H θ : ℂ)) (-n) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hf_deriv : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ (H x : ℂ)) (H' θ : ℂ) θ := fun θ ↦
    (Complex.ofRealCLM.hasDerivAt.scomp θ (hderiv θ)).congr_deriv (by simp [Complex.real_smul])
  have hf'_cont : Continuous (fun θ : ℝ ↦ (H' θ : ℂ)) :=
    Complex.continuous_ofReal.comp hcont'
  have hint1 : IntervalIntegrable (fun θ ↦ (H' θ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) :=
    (hf'_cont.mul (by fun_prop)).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun θ ↦ (H' θ : ℂ)) volume 0 (2 * Real.pi) :=
    hf'_cont.intervalIntegrable 0 (2 * Real.pi)
  have hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), (H' θ : ℂ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hf_deriv θ) hint2,
      show H (2 * Real.pi) = H 0 by simpa using hper 0, sub_self]
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (H' θ : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) - 1) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (H' θ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    simp_rw [mul_sub, mul_one, intervalIntegral.integral_sub hint1 hint2, hmean, sub_zero]
  have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos (Int.neg_ne_zero.mpr hn)
    (fun θ _ ↦ hf_deriv θ) hint2
  have hbc : (H (2 * Real.pi) : ℂ) - (H 0 : ℂ) = 0 := by
    rw [show H (2 * Real.pi) = H 0 by simpa using hper 0, sub_self]
  rw [sub_zero, hbc, mul_zero, zero_sub] at hibp
  have hf'_eq : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (H' θ : ℂ)) (-n) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (H' θ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [fourierCoeffOn_real_eq]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Int.cast_neg]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hden : (-2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ)) ≠ 0 := by
    push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (neg_ne_zero.mpr hnC)
  rw [hsub, mul_assoc (σ : ℂ), ← hf'_eq, hibp]
  push_cast; field_simp [h2pi, hden]; ring

/-- **$N \to \infty$ continuum splay-state eigenvalue limit** (Section 4, line 825): as
$N \to \infty$, the discrete Jacobian eigenvalue at `splayMode N n` converges to
$-\mathrm{i} n \sigma H_{-n}$ (exact $2\pi$-periodic scaling). -/
theorem tendsto_splay_jacobian_eigval_atTop (σ : ℝ) {H H' : ℝ → ℝ}
    (hderiv : ∀ θ : ℝ, HasDerivAt H (H' θ) θ) (hcont' : Continuous H')
    (hper : Function.Periodic H (2 * Real.pi)) (n : ℤ) :
    Tendsto (fun N : ℕ ↦ (σ : ℂ) * (N : ℂ)⁻¹ * ∑ k : Fin N,
        (H' (splayPhase N k) : ℂ) * (splayMode N n k - 1))
      atTop (𝓝 (-Complex.I * (n : ℂ) * (σ : ℂ) *
        fourierCoeffOn Real.two_pi_pos (fun θ ↦ (H θ : ℂ)) (-n))) := by
  let g : ℝ → ℂ := fun θ ↦ (H' θ : ℂ) * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) - 1)
  have hg_cont : Continuous g := (Complex.continuous_ofReal.comp hcont').mul (by fun_prop)
  have huc : UniformContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [← splayContinuumEigval_integral_eq σ hderiv hcont' hper n, Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * (|σ| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hstep_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have hN0_lt : 2 * Real.pi / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ_pos).mp hN0_lt |>.trans_eq (mul_comm _ _))
  let t : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (N : ℝ)
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by positivity
  have ht_le : ∀ k : ℕ, k ≤ N → t k ≤ 2 * Real.pi := fun k hk ↦ by
    dsimp only [t]; rw [div_le_iff₀ hN_pos]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) Real.two_pi_pos.le
  have ht_step : ∀ k : ℕ, t (k + 1) - t k = 2 * Real.pi / (N : ℝ) := fun k ↦ by
    dsimp only [t]; push_cast; field_simp [hN_pos.ne']; ring
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ∑ k ∈ Finset.range N, ∫ θ in (t k)..(t (k + 1)), g θ := by
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t N = 2 * Real.pi := by dsimp only [t]; field_simp [hN_pos.ne']
    rw [← ht0, ← htN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hg_cont.intervalIntegrable _ _).symm
  have hriem : ((2 * Real.pi : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g (t k)) =
      ∑ k ∈ Finset.range N, ∫ θ in (t k)..(t (k + 1)), g (t k) := by
    simp only [intervalIntegral.integral_const, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ht_step k, Complex.real_smul]; push_cast; field_simp [hN_pos.ne']
  have hdiff_int : ‖((2 * Real.pi : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g (t k)) -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖ ≤ ε₁ * (2 * Real.pi) := by
    rw [hriem, hsplit, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range N,
        ‖(∫ θ in (t k)..(t (k + 1)), g (t k)) - ∫ θ in (t k)..(t (k + 1)), g θ‖ ≤
          ε₁ * (2 * Real.pi / (N : ℝ)) := fun k hk ↦ by
      have hk_lt : k < N := Finset.mem_range.mp hk
      rw [← intervalIntegral.integral_sub (intervalIntegrable_const)
        (hg_cont.intervalIntegrable _ _)]
      have hsub_le : ∀ x ∈ Set.uIoc (t k) (t (k + 1)), ‖g (t k) - g x‖ ≤ ε₁ := fun x hx ↦ by
        have htk_le : t k ≤ t (k + 1) := by linarith [ht_step k, div_pos Real.two_pi_pos hN_pos]
        rw [Set.uIoc_of_le htk_le] at hx
        have hmem1 : t k ∈ Set.Icc 0 (2 * Real.pi) := ⟨ht_nonneg k, ht_le k hk_lt.le⟩
        have hmem2 : x ∈ Set.Icc 0 (2 * Real.pi) :=
          ⟨(ht_nonneg k).trans hx.1.le, hx.2.trans (ht_le (k + 1) hk_lt)⟩
        have hdist : dist (t k) x < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1]), neg_sub]
          exact (show x - t k ≤ t (k + 1) - t k by linarith [hx.2]).trans_lt
            (by rw [ht_step k]; exact hstep_lt)
        have hlt : ‖g (t k) - g x‖ < ε₁ := by
          simpa [Complex.dist_eq] using hδ (t k) hmem1 x hmem2 hdist
        exact hlt.le
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hsub_le
      rw [ht_step k, abs_of_pos (div_pos Real.two_pi_pos hN_pos)] at hint
      exact hint
    calc ∑ k ∈ Finset.range N,
          ‖(∫ θ in (t k)..(t (k + 1)), g (t k)) - ∫ θ in (t k)..(t (k + 1)), g θ‖
        ≤ ∑ _k ∈ Finset.range N, ε₁ * (2 * Real.pi / (N : ℝ)) := Finset.sum_le_sum hterm
      _ = ε₁ * (2 * Real.pi) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hsum_eq : ∑ k : Fin N, (H' (splayPhase N k) : ℂ) * (splayMode N n k - 1) =
      ∑ k ∈ Finset.range N, g (t k) := by
    simp only [splayPhase_def, splayMode_def, t, g]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ (H' (2 * Real.pi * (j : ℝ) / (N : ℝ)) : ℂ) *
      (Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) - 1)) N
  rw [hsum_eq, Complex.dist_eq]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hnorm_fac : ((σ : ℂ) * (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g (t k)) -
      (σ : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
      ((σ : ℂ) * ((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ) * ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g (t k)) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
    push_cast; field_simp [h2pi_ne]
  rw [hnorm_fac, norm_mul, norm_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_inv,
    abs_of_pos Real.two_pi_pos]
  calc |σ| * (2 * Real.pi)⁻¹ * ‖((2 * Real.pi : ℝ) : ℂ) *
        ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g (t k)) - ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖
      ≤ |σ| * (2 * Real.pi)⁻¹ * (ε₁ * (2 * Real.pi)) := by
        gcongr
    _ = |σ| * ε₁ := by field_simp [Real.two_pi_pos.ne']
    _ < ε := by
        dsimp only [ε₁]
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg σ]

/-- For $H(\theta) = \sin\theta$, $\sigma = 1$, and mode $n = 1$, the $(-1)$-st Fourier
coefficient on $[0, 2\pi)$ is $\mathrm{i} / 2$, so the discrete splay Jacobian eigenvalue sequence
converges to $-\mathrm{i} n \sigma H_{-n} = 1 / 2$, whereas the unscaled
$-2\pi \mathrm{i} n \sigma H_{-n}$ expression evaluates to $\pi \neq 1 / 2$ and is not the
$N \to \infty$ limit. -/
theorem erratum_splay_continuum_eigval_two_pi :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) = Complex.I / 2 ∧
    -Complex.I * (1 : ℂ) * (1 : ℂ) *
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) = (1 / 2 : ℂ) ∧
    Tendsto (fun N : ℕ ↦ (1 : ℂ) * (N : ℂ)⁻¹ * ∑ k : Fin N,
        (Real.cos (splayPhase N k) : ℂ) * (splayMode N 1 k - 1))
      atTop (𝓝 (1 / 2 : ℂ)) ∧
    -2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) *
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) = (Real.pi : ℂ) ∧
    (Real.pi : ℂ) ≠ (1 / 2 : ℂ) ∧
    ¬ Tendsto (fun N : ℕ ↦ (1 : ℂ) * (N : ℂ)⁻¹ * ∑ k : Fin N,
        (Real.cos (splayPhase N k) : ℂ) * (splayMode N 1 k - 1))
      atTop (𝓝 (-2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) *
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1))) := by
  have hfc : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) =
      Complex.I / 2 := by
    rw [fourierCoeffOn_real_eq]
    let F₁ : ℝ → ℝ := fun θ ↦ -(Real.cos θ ^ 2 / 2)
    let F₂ : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * θ) / 4
    let F : ℝ → ℂ := fun θ ↦ (F₁ θ : ℂ) + (F₂ θ : ℂ) * Complex.I
    have hF₁ : ∀ θ : ℝ, HasDerivAt F₁ (Real.sin θ * Real.cos θ) θ := fun θ ↦
      ((((Real.hasDerivAt_cos θ).pow 2).div_const 2).neg).congr_deriv (by ring)
    have hF₂ : ∀ θ : ℝ, HasDerivAt F₂ (Real.sin θ ^ 2) θ := fun θ ↦
      (((hasDerivAt_id' θ).div_const 2).sub
        ((((hasDerivAt_id' θ).const_mul (2 : ℝ)).sin).div_const 4)).congr_deriv
        (by rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ])
    have hF : ∀ θ : ℝ, HasDerivAt F
        ((Real.sin θ : ℂ) * Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ))) θ := fun θ ↦ by
      refine ((Complex.ofRealCLM.hasDerivAt.scomp θ (hF₁ θ)).add
        ((Complex.ofRealCLM.hasDerivAt.scomp θ (hF₂ θ)).mul_const Complex.I)).congr_deriv ?_
      rw [show -Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.real_smul, Complex.ofRealCLM_apply]; push_cast; ring
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ (Real.sin θ : ℂ) * Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul (by fun_prop)).intervalIntegrable
        0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ) hint]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_periodic (2 * Real.pi), Real.sin_two_pi]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp only [F, F₁, F₂]
    rw [Real.cos_two_pi, Real.cos_zero, hsin4, mul_zero, Real.sin_zero]
    push_cast; field_simp [hpi]; ring
  have hexact : -Complex.I * (1 : ℂ) * (1 : ℂ) *
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) = (1 / 2 : ℂ) := by
    rw [hfc]; ring_nf; rw [Complex.I_sq]; ring
  have hlit : -2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) *
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (-1) = (Real.pi : ℂ) := by
    rw [hfc]; ring_nf; rw [Complex.I_sq]; ring
  have hpi_ne : (Real.pi : ℂ) ≠ (1 / 2 : ℂ) := by
    intro h
    have hr : Real.pi = 1 / 2 := Complex.ofReal_injective (by simpa using h)
    linarith [Real.two_le_pi]
  have htend : Tendsto (fun N : ℕ ↦ (1 : ℂ) * (N : ℂ)⁻¹ * ∑ k : Fin N,
        (Real.cos (splayPhase N k) : ℂ) * (splayMode N 1 k - 1))
      atTop (𝓝 (1 / 2 : ℂ)) := by
    have h0 := tendsto_splay_jacobian_eigval_atTop (1 : ℝ) (fun θ ↦ Real.hasDerivAt_sin θ)
      Real.continuous_cos Real.sin_periodic 1
    rw [Complex.ofReal_one, Int.cast_one, hexact] at h0
    exact h0
  refine ⟨hfc, hexact, htend, hlit, hpi_ne, fun hbad ↦ hpi_ne ?_⟩
  rw [hlit] at hbad
  exact tendsto_nhds_unique hbad htend

end PhaseOscillatorNetwork

/-! ### 2. Structure–Function Coherence and Biharmonic Phase Interaction (Section 4.1) -/

section BiharmonicStructureFunction

/-- Asymptotic pairwise phase-coherence functional connectivity
$R_{ij} = \left|\lim_{t \to \infty} t^{-1} \int_0^t \cos(\theta_i(s) - \theta_j(s))\,ds\right|$. -/
def HasPairwisePhaseCoherence {N : ℕ} (θ : ℝ → Fin N → ℝ) (i j : Fin N) (Rij : ℝ) : Prop :=
  ∃ L : ℝ,
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, Real.cos (θ s i - θ s j)) atTop (𝓝 L) ∧
      Rij = |L|

/-- On any phase-locked trajectory $\theta_k(s) = \Omega s + \varphi_k$, the pairwise phase
coherence exists and equals $|\cos(\varphi_i - \varphi_j)|$. -/
theorem hasPairwisePhaseCoherence_phaseLocked {N : ℕ} (Ω : ℝ) (φ : Fin N → ℝ) (i j : Fin N) :
    HasPairwisePhaseCoherence (fun s k ↦ Ω * s + φ k) i j |Real.cos (φ i - φ j)| := by
  refine ⟨Real.cos (φ i - φ j), tendsto_const_nhds.congr' ?_, rfl⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp_rw [show ∀ s : ℝ, (Ω * s + φ i) - (Ω * s + φ j) = φ i - φ j from fun _ ↦ by ring]
  simp [ht.ne']

/-- On any globally synchronous trajectory $\theta_k(s) = \theta_0(s)$, every pair has
$R_{ij} = 1$. -/
theorem hasPairwisePhaseCoherence_sync {N : ℕ} (θ₀ : ℝ → ℝ) (i j : Fin N) :
    HasPairwisePhaseCoherence (fun s _ ↦ θ₀ s) i j 1 := by
  refine ⟨1, tendsto_const_nhds.congr' ?_, by norm_num⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht.ne']

/-- Biharmonic phase-interaction function $H(\theta) = -\sin(\theta - 2\pi a) + r \sin(2\theta)$. -/
noncomputable def biharmonicH (a r θ : ℝ) : ℝ :=
  -Real.sin (θ - 2 * Real.pi * a) + r * Real.sin (2 * θ)
theorem biharmonicH_def (a r θ : ℝ) :
    biharmonicH a r θ = -Real.sin (θ - 2 * Real.pi * a) + r * Real.sin (2 * θ) := rfl

/-- `biharmonicH a r` is $2\pi$-periodic for all $a, r \in \mathbb{R}$. -/
theorem periodic_biharmonicH (a r : ℝ) : Function.Periodic (biharmonicH a r) (2 * Real.pi) := by
  intro θ; simp only [biharmonicH_def]
  rw [show θ + 2 * Real.pi - 2 * Real.pi * a = (θ - 2 * Real.pi * a) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, show 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- Exact derivative $H'(\theta) = -\cos(\theta - 2\pi a) + 2 r \cos(2\theta)$ of `biharmonicH`. -/
theorem hasDerivAt_biharmonicH (a r θ : ℝ) :
    HasDerivAt (biharmonicH a r) (-Real.cos (θ - 2 * Real.pi * a) + 2 * r * Real.cos (2 * θ)) θ :=
  ((((hasDerivAt_id' θ).sub_const (2 * Real.pi * a)).sin.neg).congr_deriv (by ring)).add
    (((((hasDerivAt_id' θ).const_mul (2 : ℝ)).sin).const_mul r).congr_deriv (by ring))

/-- Evaluation of $H'(0)$ for `biharmonicH`: $H'(0) = -\cos(2\pi a) + 2r$. -/
theorem deriv_biharmonicH_zero (a r : ℝ) :
    deriv (biharmonicH a r) 0 = -Real.cos (2 * Real.pi * a) + 2 * r := by
  rw [(hasDerivAt_biharmonicH a r 0).deriv]; simp [Real.cos_neg]

/-- **Repaired synchronous stability boundary (Section 4.1, line 884)**:
$H'(0) = 0 \leftrightarrow r = \cos(2\pi a) / 2$. -/
theorem biharmonicH_deriv_zero_iff (a r : ℝ) :
    deriv (biharmonicH a r) 0 = 0 ↔ r = Real.cos (2 * Real.pi * a) / 2 := by
  rw [deriv_biharmonicH_zero]; constructor <;> intro h <;> linarith

/-- For $\sigma > 0$, $\sigma H'(0) > 0$ holds if and only if $r > \cos(2\pi a) / 2$. -/
theorem biharmonicH_sync_stable_iff {σ : ℝ} (hσ : 0 < σ) (a r : ℝ) :
    0 < σ * deriv (biharmonicH a r) 0 ↔ Real.cos (2 * Real.pi * a) / 2 < r := by
  rw [mul_pos_iff_of_pos_left hσ, deriv_biharmonicH_zero]; constructor <;> intro h <;> linarith

/-- **Discrepancy counterexample (Section 4.1, line 884)**: at $a = 1 / 2$ with $r = \cos(a) / 2$,
$H'(0) = 1 + \cos(1/2) > 1$, so $H'(0) \ne 0$. -/
theorem erratum_biharmonic_critical_r_ne_zero :
    1 < deriv (biharmonicH (1 / 2) (Real.cos (1 / 2) / 2)) 0 ∧
      deriv (biharmonicH (1 / 2) (Real.cos (1 / 2) / 2)) 0 ≠ 0 := by
  have hval : deriv (biharmonicH (1 / 2) (Real.cos (1 / 2) / 2)) 0 = 1 + Real.cos (1 / 2) := by
    rw [deriv_biharmonicH_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
  have hcos_pos : 0 < Real.cos (1 / 2 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  rw [hval]; exact ⟨by linarith, by linarith⟩

/-- **Discrepancy counterexample at Figure 6 parameters (Section 4.1, line 915)**: at $a = 1 / 10$
with $r = \cos(a) / 2$, $H'(0) = \cos(1/10) - \cos(\pi/5) > 0$, so $H'(0) \ne 0$. -/
theorem erratum_biharmonic_fig6_deriv_pos :
    0 < deriv (biharmonicH (1 / 10) (Real.cos (1 / 10) / 2)) 0 ∧
      deriv (biharmonicH (1 / 10) (Real.cos (1 / 10) / 2)) 0 ≠ 0 := by
  have hval : deriv (biharmonicH (1 / 10) (Real.cos (1 / 10) / 2)) 0 =
      Real.cos (1 / 10) - Real.cos (Real.pi / 5) := by
    rw [deriv_biharmonicH_zero, show 2 * Real.pi * (1 / 10 : ℝ) = Real.pi / 5 by ring]; ring
  have hlt : Real.cos (Real.pi / 5) < Real.cos (1 / 10) :=
    Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.two_le_pi]⟩
      ⟨by positivity, by linarith [Real.two_le_pi]⟩ (by linarith [Real.two_le_pi])
  rw [hval]; exact ⟨by linarith, by linarith⟩

end BiharmonicStructureFunction

/-! ### 3. Dead Zones, Continuous 3-Piece McKean Model, and Synaptic Filtering (Section 4.2) -/

section DeadZones

/-- An open set $U \subseteq \mathbb{R}$ is a dead zone of $H$ if $H$ vanishes on $U$. -/
def IsDeadZone (H : ℝ → ℝ) (U : Set ℝ) : Prop := IsOpen U ∧ ∀ θ ∈ U, H θ = 0

@[simp] theorem isDeadZone_iff (H : ℝ → ℝ) (U : Set ℝ) :
    IsDeadZone H U ↔ IsOpen U ∧ ∀ θ ∈ U, H θ = 0 := Iff.rfl

/-- An open interval $(a, b) \subseteq [0, 2\pi)$ is a dead zone on $[0, 2\pi)$ if
$0 \le a < b \le 2\pi$ and $H(\theta) = 0$ on $(a, b)$. -/
def IsDeadZoneOnCycle (H : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ a < b ∧ b ≤ 2 * Real.pi ∧ ∀ θ ∈ Set.Ioo a b, H θ = 0

/-- Every cycle dead-zone interval satisfies $(a, b) \subseteq [0, 2\pi)$ and `IsDeadZone`. -/
theorem IsDeadZoneOnCycle.isDeadZone {H : ℝ → ℝ} {a b : ℝ} (h : IsDeadZoneOnCycle H a b) :
    Set.Ioo a b ⊆ Set.Ico 0 (2 * Real.pi) ∧ IsDeadZone H (Set.Ioo a b) := by
  obtain ⟨ha, _, hb, hzero⟩ := h
  exact ⟨fun _ hθ ↦ ⟨ha.trans hθ.1.le, hθ.2.trans_le hb⟩, isOpen_Ioo, hzero⟩

/-- The dead-zone union $\mathrm{DZ}(H)$ of all open subsets on which $H$ vanishes identically. -/
def deadZoneSet (H : ℝ → ℝ) : Set ℝ := ⋃ (U : Set ℝ) (_ : IsDeadZone H U), U
theorem deadZoneSet_def (H : ℝ → ℝ) : deadZoneSet H = ⋃ (U : Set ℝ) (_ : IsDeadZone H U), U := rfl

/-- `deadZoneSet H` is open. -/
theorem deadZoneSet_isOpen (H : ℝ → ℝ) : IsOpen (deadZoneSet H) := by
  rw [deadZoneSet_def]; exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun hU ↦ hU.1

/-- `H` vanishes at every phase difference belonging to `deadZoneSet H`. -/
theorem eq_zero_of_mem_deadZoneSet {H : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ deadZoneSet H) : H θ = 0 := by
  rw [deadZoneSet_def, Set.mem_iUnion₂] at hθ; obtain ⟨U, hU, hmem⟩ := hθ; exact hU.2 θ hmem

/-- `deadZoneSet H` equals the interior of $\{ \theta \mid H(\theta) = 0 \}$. -/
theorem deadZoneSet_eq_interior (H : ℝ → ℝ) : deadZoneSet H = interior {θ : ℝ | H θ = 0} := by
  refine Set.Subset.antisymm
    (interior_maximal (fun _ hθ ↦ eq_zero_of_mem_deadZoneSet hθ) (deadZoneSet_isOpen H))
    fun θ hθ ↦ Set.mem_iUnion₂.mpr
      ⟨interior {x : ℝ | H x = 0}, ⟨isOpen_interior, fun _ hx ↦ interior_subset hx⟩, hθ⟩

/-- Every cycle dead-zone interval $(a, b)$ is contained in `deadZoneSet H`. -/
theorem Ioo_subset_deadZoneSet_of_isDeadZoneOnCycle {H : ℝ → ℝ} {a b : ℝ}
    (h : IsDeadZoneOnCycle H a b) : Set.Ioo a b ⊆ deadZoneSet H := fun _ hθ ↦
  Set.mem_iUnion₂.mpr ⟨Set.Ioo a b, h.isDeadZone.2, hθ⟩

/-- If $H$ is $2\pi$-periodic, then membership in `deadZoneSet H` is $2\pi$-periodic. -/
theorem mem_deadZoneSet_add_two_pi_iff {H : ℝ → ℝ} (hH : Function.Periodic H (2 * Real.pi))
    (θ : ℝ) : θ + 2 * Real.pi ∈ deadZoneSet H ↔ θ ∈ deadZoneSet H := by
  rw [deadZoneSet_eq_interior]
  have hpre : ⇑(Homeomorph.addRight (2 * Real.pi)) ⁻¹' {x : ℝ | H x = 0} = {x : ℝ | H x = 0} := by
    ext x; simp [hH x]
  have hint := (Homeomorph.addRight (2 * Real.pi)).preimage_interior {x : ℝ | H x = 0}
  rw [hpre] at hint; simpa using Set.ext_iff.mp hint θ

/-- A nonempty open set $U_\xi$ is a $\xi$-approximate dead zone if $|H(\theta)| \le \xi$ on
$U_\xi$. -/
def IsApproxDeadZone (H : ℝ → ℝ) (ξ : ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, |H θ| ≤ ξ

/-- On any $\xi$-approximate dead zone $U_\xi$, $\sup_{\theta \in U_\xi} |H(\theta)| \le \xi$. -/
theorem isApproxDeadZone_sSup_le {H : ℝ → ℝ} {ξ : ℝ} {U : Set ℝ}
    (h : IsApproxDeadZone H ξ U) : sSup ((fun θ ↦ |H θ|) '' U) ≤ ξ := by
  obtain ⟨_, hne, hle⟩ := h
  exact csSup_le (hne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hle θ hθ)

/-- `H` is dead-zone symmetric if $\theta \in \mathrm{DZ}(H) \leftrightarrow -\theta \in
\mathrm{DZ}(H)$. -/
def IsDeadZoneSymmetric (H : ℝ → ℝ) : Prop := ∀ θ : ℝ, θ ∈ deadZoneSet H ↔ -θ ∈ deadZoneSet H

/-- Dead-zone symmetry is equivalent to closure of `deadZoneSet H` under negation. -/
theorem isDeadZoneSymmetric_iff_neg_mem (H : ℝ → ℝ) :
    IsDeadZoneSymmetric H ↔ ∀ θ : ℝ, θ ∈ deadZoneSet H → -θ ∈ deadZoneSet H :=
  ⟨fun h θ hθ ↦ (h θ).mp hθ,
    fun h θ ↦ ⟨h θ, fun hneg ↦ by simpa only [neg_neg] using h (-θ) hneg⟩⟩

/-- Any interaction function whose zero set is invariant under negation is dead-zone symmetric. -/
theorem isDeadZoneSymmetric_of_zero_symm {H : ℝ → ℝ} (hsym : ∀ θ : ℝ, H (-θ) = 0 ↔ H θ = 0) :
    IsDeadZoneSymmetric H := by
  rw [isDeadZoneSymmetric_iff_neg_mem]; intro θ hθ; rw [deadZoneSet_eq_interior] at hθ ⊢
  have hpre : ⇑(Homeomorph.neg ℝ) ⁻¹' {x : ℝ | H x = 0} = {x : ℝ | H x = 0} := by
    ext x; simp [hsym x]
  have hint := (Homeomorph.neg ℝ).preimage_interior {x : ℝ | H x = 0}
  rw [hpre] at hint; exact (Set.ext_iff.mp hint θ).mpr hθ

/-- Directed edge $j \to i$ of the effective interaction graph at $\theta$: $W_{ij} \ne 0$ and
$\theta_j - \theta_i \notin \mathrm{DZ}(H)$. -/
def effectiveInteractionEdge {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ)
    (θ : Fin N → ℝ) (j i : Fin N) : Prop := W i j ≠ 0 ∧ θ j - θ i ∉ deadZoneSet H

@[simp] theorem effectiveInteractionEdge_iff {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ)
    (θ : Fin N → ℝ) (j i : Fin N) :
    effectiveInteractionEdge W H θ j i ↔ W i j ≠ 0 ∧ θ j - θ i ∉ deadZoneSet H := Iff.rfl

/-- Missing edges in the effective interaction graph contribute $0$ to `phaseNetworkRHS`. -/
theorem coupling_term_eq_zero_of_not_effectiveInteractionEdge {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (H : ℝ → ℝ) (θ : Fin N → ℝ) (j i : Fin N)
    (hnot : ¬ effectiveInteractionEdge W H θ j i) : W i j * H (θ j - θ i) = 0 := by
  rw [effectiveInteractionEdge_iff, not_and_or, not_not, not_not] at hnot
  rcases hnot with hW | hdz <;> [rw [hW, zero_mul]; rw [eq_zero_of_mem_deadZoneSet hdz, mul_zero]]

/-- **Undirected effective interaction graphs under dead-zone symmetry** (Ashwin et al., Prop. 3.7;
Section 4.2, line 1033): if $W_{ij} \ne 0 \leftrightarrow W_{ji} \ne 0$ and `IsDeadZoneSymmetric H`,
then every effective interaction graph is undirected. -/
theorem effectiveInteractionEdge_symm_of_deadZoneSymmetric {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} {H : ℝ → ℝ}
    (hW : ∀ i j : Fin N, W i j ≠ 0 ↔ W j i ≠ 0) (hH : IsDeadZoneSymmetric H)
    (θ : Fin N → ℝ) (j i : Fin N) :
    effectiveInteractionEdge W H θ j i ↔ effectiveInteractionEdge W H θ i j := by
  simp only [effectiveInteractionEdge_iff, hW i j]
  rw [show θ i - θ j = -(θ j - θ i) by ring, ← hH (θ j - θ i)]

/-- Non-vacuity witness: $H(\theta) = \max(0, \cos\theta)$ is continuous, $2\pi$-periodic,
dead-zone symmetric, has cycle dead zone $(\pi/2, 3\pi/2)$, and has $0 \notin \mathrm{DZ}(H)$. -/
theorem exists_deadZoneSymmetric_witness :
    ∃ H : ℝ → ℝ, Continuous H ∧ Function.Periodic H (2 * Real.pi) ∧ IsDeadZoneSymmetric H ∧
      IsDeadZoneOnCycle H (Real.pi / 2) (3 * Real.pi / 2) ∧ 0 ∉ deadZoneSet H := by
  let H : ℝ → ℝ := fun θ ↦ max 0 (Real.cos θ)
  refine ⟨H, by fun_prop, fun θ ↦ by simp [H, Real.cos_add_two_pi],
    isDeadZoneSymmetric_of_zero_symm fun θ ↦ by simp [H, Real.cos_neg], ?_, ?_⟩
  · refine ⟨by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos], fun θ hθ ↦ ?_⟩
    have hcos_neg : Real.cos θ < 0 := by
      rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    exact max_eq_left hcos_neg.le
  · intro h0; have hzero := eq_zero_of_mem_deadZoneSet h0; simp [H] at hzero

end DeadZones

section SeparableAndMcKean

/-- Separable pairwise coupling $G(x_i, x_j) = G^{\mathrm{in}}(x_j) \odot G^{\mathrm{res}}(x_i)$. -/
def separableCoupling {m : ℕ} (Gin Gres : (Fin m → ℝ) → Fin m → ℝ) (xi xj : Fin m → ℝ)
    (k : Fin m) : ℝ := Gin xj k * Gres xi k

@[simp] theorem separableCoupling_apply {m : ℕ} (Gin Gres : (Fin m → ℝ) → Fin m → ℝ)
    (xi xj : Fin m → ℝ) (k : Fin m) :
    separableCoupling Gin Gres xi xj k = Gin xj k * Gres xi k := rfl

/-- Planar vector field $((\rho(v) - w + I)/C, v - \gamma w)$ of the continuous 3-piece McKean
neuron model $C \dot{v} = \rho(v) - w + I$, $\dot{w} = v - \gamma w$, using `morrisLecarRho`. -/
noncomputable def contMcKeanRHS (C γ I a : ℝ) (x : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  if k = 0 then (morrisLecarRho a (x 0) - x 1 + I) / C else x 0 - γ * x 1

/-- `contMcKeanRHS C γ I a` is continuous on $\mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem continuous_contMcKeanRHS (C γ I a : ℝ) : Continuous (contMcKeanRHS C γ I a) := by
  rw [continuous_pi_iff]; intro k; fin_cases k
  · change Continuous fun x : Fin 2 → ℝ ↦ (morrisLecarRho a (x 0) - x 1 + I) / C
    exact (((continuous_morrisLecarRho a).comp (continuous_apply 0)).sub (continuous_apply 1) |>.add
      continuous_const).div_const C
  · change Continuous fun x : Fin 2 → ℝ ↦ x 0 - γ * x 1
    exact (continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))

end SeparableAndMcKean

end Papers.arxiv_2308_09655
