module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v1),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Papers.arxiv_2305_05529.GibbsAndModes

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# BDEC Algorithm Components: KDE, ULA, Exploration Component, BDLS, and Ensemble MCMC

This module formalizes under standard Lean axioms the algorithmic components and discrete-time
updates of Langevin Sampling with Birth-Death Process and Exploration Component (BDEC) on
`EuclideanSpace ℝ (Fin d)`:

1. **Kernelized particle density, isotropic Gaussian kernel, and ULA step**: `kernelizedDensity`,
   `gaussianKernel`, exact equivalence `gaussianKernel_eq_multivariateGaussianPDFReal` to
   `TauCeti.Probability.multivariateGaussianPDFReal` with isotropic covariance $h^2 \mathbf{I}_d$,
   and the Unadjusted Langevin Algorithm update `ulaStep` (Algorithm 2).
2. **Exploration component (Algorithm 3)**: symmetrized Mahalanobis `modeDistance` (bridged to
   `ProbabilityTheory.mahalanobisSq`), empirical threshold `modeThreshold`, acceptance predicate
   `isNewMode`, and mode-table insertion `exploreAppendModes`, `exploreAppendCovs`,
   `exploreInsertMode`, and `exploreCandidateStep` preserving existing modes and Laplace weights.
3. **BDLS log-rates, kill/duplicate probabilities, and BDEC substeps (Algorithms 1 & 4)**:
   `bdlsParticleLogRate`, `bdlsMeanLogRate`, zero-sum centering, `bdlsKillProb` and
   `bdlsDuplicateProb` lying in $[0, 1)$, `ulaTrajectory`, and `bdecTargetSubstep`.
4. **Pure Birth–Death vs. Ensemble MCMC PDE comparison (Eqs. (4)–(5))**:
   `birthDeathNormalization`, `pureBirthDeathRHS`, `ensembleNormalization`, `ensembleMcmcRHS`,
   the $1 / z_\rho$ scaling identity in the $\mathcal{Q} \to \mathrm{Id}$ limit, and mass
   conservation.

## Source correspondence

Corresponds to Section 2: Eq. (3) (`\label{itemrho}`, lines 187–190),
Algorithm 1 (`\label{alg:BDEC}`, lines 204–242), Algorithm 2 (`\label{alg:ULA}`, lines 245–261),
Section 2.3 and Algorithm 3 (`\label{eq:distance}`, lines 267–312),
Algorithm 4 (`\label{alg:BDLS}`, lines 335–366), Eqs. (4)–(5) (`\label{eq:birthdeath}`,
lines 370–387), and Section 4 (line 717) of `BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

variable {d : ℕ}

/-! ### 1. Kernelized Density, Gaussian Kernel, and Unadjusted Langevin Step -/

section KernelAndULA

/-- Empirical kernelized particle density
$\rho_t(x) = \frac{1}{N} \sum_{i=1}^N K(x_i^t, x)$ for an $N$-particle ensemble
$X : \mathrm{Fin}\,N \to \mathbb{R}^d$. -/
def kernelizedDensity {N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, K (X i) x

/-- Definitional unfolding of `kernelizedDensity`. -/
theorem kernelizedDensity_def {N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    kernelizedDensity K X = fun x ↦ (1 / (N : ℝ)) * ∑ i : Fin N, K (X i) x := by rfl

/-- Pointwise evaluation of `kernelizedDensity`. -/
@[simp, grind =]
theorem kernelizedDensity_apply {N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    kernelizedDensity K X x = (1 / (N : ℝ)) * ∑ i : Fin N, K (X i) x := by rfl

/-- Nonnegativity of `kernelizedDensity` for any nonnegative kernel $K \ge 0$. -/
theorem kernelizedDensity_nonneg {N : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ kernelizedDensity K X x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hK (X i) x)

/-- Isotropic Gaussian smoothing kernel
$K(x, y) = (2\pi h^2)^{-d/2} \exp\left(-\frac{\|x - y\|^2}{2 h^2}\right)$ with bandwidth $h$. -/
def gaussianKernel (d : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * h ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (d : ℕ) (h : ℝ) :
    gaussianKernel d h =
      fun x y ↦ (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * h ^ 2)) := by rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply (d : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d h x y =
      (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * h ^ 2)) := by rfl

/-- Symmetry of the isotropic Gaussian kernel: $K(x, y) = K(y, x)$. -/
theorem gaussianKernel_symm (d : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d h x y = gaussianKernel d h y x := by
  simp only [gaussianKernel_apply, norm_sub_rev]

/-- Nonnegativity of the isotropic Gaussian kernel for every bandwidth $h \in \mathbb{R}$. -/
theorem gaussianKernel_nonneg (d : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianKernel d h x y := by
  rw [gaussianKernel_apply]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- Strict positivity of the isotropic Gaussian kernel for any nonzero bandwidth $h \ne 0$. -/
theorem gaussianKernel_pos (d : ℕ) {h : ℝ} (hh : h ≠ 0) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernel d h x y := by
  rw [gaussianKernel_apply]
  have hh2 : 0 < 2 * Real.pi * h ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hh)
  exact mul_pos (Real.rpow_pos_of_pos hh2 _) (Real.exp_pos _)

/-- Exact identification of the isotropic Gaussian kernel `gaussianKernel d h x y` (for $h \ne 0$)
with the canonical multivariate Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal x (diag(h^2)) y`. -/
theorem gaussianKernel_eq_multivariateGaussianPDFReal (d : ℕ) {h : ℝ} (hh : h ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d h x y =
      TauCeti.Probability.multivariateGaussianPDFReal x
        (Matrix.diagonal fun _ : Fin d ↦ h ^ 2) y := by
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun _ : Fin d ↦ h ^ 2
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hSinv : S⁻¹ = Matrix.diagonal fun _ : Fin d ↦ (h ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 1
    congr 1; ext i; exact mul_inv_cancel₀ hh2.ne'
  have hdet : S.det = (h ^ 2) ^ d := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hquad : ⟪y - x, S⁻¹.toEuclideanLin (y - x)⟫ = ‖x - y‖ ^ 2 / h ^ 2 := by
    rw [hSinv, PiLp.inner_apply]
    have hsum : ∑ i : Fin d, ⟪((y - x) i),
        ((Matrix.diagonal fun _ : Fin d ↦ (h ^ 2)⁻¹).toEuclideanLin (y - x)) i⟫ =
        ∑ i : Fin d, (h ^ 2)⁻¹ * ((y - x) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happly : ((Matrix.diagonal fun _ : Fin d ↦ (h ^ 2)⁻¹).toEuclideanLin (y - x)) i =
          (h ^ 2)⁻¹ * (y - x) i := by
        change ((Matrix.diagonal fun _ : Fin d ↦ (h ^ 2)⁻¹).mulVec (y - x).ofLp) i = _
        rw [Matrix.mulVec_diagonal]
      rw [happly, RCLike.inner_apply, conj_trivial]
      ring
    rw [hsum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, norm_sub_rev]
    ring
  have hpref : (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((h ^ 2) ^ d) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * h ^ 2) ^ (-(d : ℝ) / 2) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hrpow_h2 : ((h ^ 2) ^ d) ^ (-(1 : ℝ) / 2) = (h ^ 2) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (h ^ 2) d, ← Real.rpow_mul hh2.le]
      congr 1; ring
    rw [hrpow_h2, ← Real.mul_rpow h2pi_pos.le hh2.le]
  rw [gaussianKernel_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  rw [hdet, hquad, hpref]
  congr 2; ring

/-- Strict positivity of `kernelizedDensity` with `gaussianKernel` when $N > 0$ and $h \ne 0$. -/
theorem kernelizedDensity_gaussianKernel_pos {N : ℕ} [Nonempty (Fin N)]
    {h : ℝ} (hh : h ≠ 0) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < kernelizedDensity (gaussianKernel d h) X x := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  refine mul_pos (one_div_pos.mpr hN) ?_
  exact Finset.sum_pos' (fun i _ ↦ le_of_lt (gaussianKernel_pos d hh (X i) x))
    ⟨i₀, Finset.mem_univ i₀, gaussianKernel_pos d hh (X i₀) x⟩

/-- Single update step of the Unadjusted Langevin Algorithm (ULA) at inverse temperature $\beta$
with time step $\Delta t$ and noise realization $\epsilon$:
$y^{t} = y^{t-1} - (\Delta t \cdot \beta) \nabla V(y^{t-1}) + \sqrt{2 \Delta t}\,\epsilon$. -/
def ulaStep (Δt β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y - (Δt * β) • ProbabilityTheory.eucGrad V y + Real.sqrt (2 * Δt) • ε

/-- Definitional unfolding of `ulaStep`. -/
theorem ulaStep_def (Δt β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y ε : EuclideanSpace ℝ (Fin d)) :
    ulaStep Δt β V y ε =
      y - (Δt * β) • ProbabilityTheory.eucGrad V y + Real.sqrt (2 * Δt) • ε := by rfl

/-- Pointwise evaluation of `ulaStep`. -/
@[simp, grind =]
theorem ulaStep_apply (Δt β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y ε : EuclideanSpace ℝ (Fin d)) :
    ulaStep Δt β V y ε =
      y - (Δt * β) • ProbabilityTheory.eucGrad V y + Real.sqrt (2 * Δt) • ε := by rfl

/-- At zero time step $\Delta t = 0$, the ULA update leaves the particle position unchanged. -/
theorem ulaStep_zero_step (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y ε : EuclideanSpace ℝ (Fin d)) : ulaStep 0 β V y ε = y := by
  simp [ulaStep]

/-- At unit inverse temperature $\beta = 1$, the ULA update reduces to the target-level Langevin
step $y - \Delta t \nabla V(y) + \sqrt{2 \Delta t}\,\epsilon$. -/
theorem ulaStep_one_temp (Δt : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y ε : EuclideanSpace ℝ (Fin d)) :
    ulaStep Δt 1 V y ε =
      y - Δt • ProbabilityTheory.eucGrad V y + Real.sqrt (2 * Δt) • ε := by
  simp [ulaStep]

end KernelAndULA

/-! ### 2. Exploration Component: Mode Distance, Threshold, and Mode Insertion -/

section ExplorationComponent

/-- Symmetrized Mahalanobis mode distance
$D(\mu_k, \mu_l) = d^{-1} \max\left((\mu_k - \mu_l)^T \Sigma_k^{-1}(\mu_k - \mu_l),
(\mu_k - \mu_l)^T \Sigma_l^{-1}(\mu_k - \mu_l)\right)$ used by the exploration component to test
whether a local optimum is a newly discovered mode. -/
def modeDistance (d : ℕ) (μ_k μ_l : EuclideanSpace ℝ (Fin d))
    (S_k S_l : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * max ⟪μ_k - μ_l, S_k⁻¹.toEuclideanLin (μ_k - μ_l)⟫
    ⟪μ_k - μ_l, S_l⁻¹.toEuclideanLin (μ_k - μ_l)⟫

/-- Definitional unfolding of `modeDistance`. -/
theorem modeDistance_def (d : ℕ) (μ_k μ_l : EuclideanSpace ℝ (Fin d))
    (S_k S_l : Matrix (Fin d) (Fin d) ℝ) :
    modeDistance d μ_k μ_l S_k S_l =
      (d : ℝ)⁻¹ * max ⟪μ_k - μ_l, S_k⁻¹.toEuclideanLin (μ_k - μ_l)⟫
        ⟪μ_k - μ_l, S_l⁻¹.toEuclideanLin (μ_k - μ_l)⟫ := by rfl

/-- Pointwise evaluation of `modeDistance`. -/
@[simp, grind =]
theorem modeDistance_apply (d : ℕ) (μ_k μ_l : EuclideanSpace ℝ (Fin d))
    (S_k S_l : Matrix (Fin d) (Fin d) ℝ) :
    modeDistance d μ_k μ_l S_k S_l =
      (d : ℝ)⁻¹ * max ⟪μ_k - μ_l, S_k⁻¹.toEuclideanLin (μ_k - μ_l)⟫
        ⟪μ_k - μ_l, S_l⁻¹.toEuclideanLin (μ_k - μ_l)⟫ := by rfl

/-- Representation of `modeDistance` in terms of `ProbabilityTheory.mahalanobisSq`. -/
theorem modeDistance_eq_inv_mul_max_mahalanobisSq (d : ℕ)
    (μ_k μ_l : EuclideanSpace ℝ (Fin d)) (S_k S_l : Matrix (Fin d) (Fin d) ℝ) :
    modeDistance d μ_k μ_l S_k S_l =
      (d : ℝ)⁻¹ * max (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k)
        (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k) := by rfl

/-- The mode distance from any point $\mu$ to itself vanishes. -/
theorem modeDistance_self (d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (S_k S_l : Matrix (Fin d) (Fin d) ℝ) : modeDistance d μ μ S_k S_l = 0 := by
  simp [modeDistance]

/-- Symmetry of `modeDistance` under simultaneous exchange of $(\mu_k, \Sigma_k)$ and
$(\mu_l, \Sigma_l)$. -/
theorem modeDistance_symm (d : ℕ) (μ_k μ_l : EuclideanSpace ℝ (Fin d))
    (S_k S_l : Matrix (Fin d) (Fin d) ℝ) :
    modeDistance d μ_k μ_l S_k S_l = modeDistance d μ_l μ_k S_l S_k := by
  rw [modeDistance_eq_inv_mul_max_mahalanobisSq, modeDistance_eq_inv_mul_max_mahalanobisSq,
    ProbabilityTheory.mahalanobisSq_symm μ_l S_k μ_k,
    ProbabilityTheory.mahalanobisSq_symm μ_l S_l μ_k, max_comm]

/-- Nonnegativity of `modeDistance` for positive semidefinite covariance matrices $S_k$ and
$S_l$. -/
theorem modeDistance_nonneg_of_posSemidef {S_k S_l : Matrix (Fin d) (Fin d) ℝ}
    (hS_k : S_k.PosSemidef) (hS_l : S_l.PosSemidef)
    (μ_k μ_l : EuclideanSpace ℝ (Fin d)) : 0 ≤ modeDistance d μ_k μ_l S_k S_l := by
  rw [modeDistance_eq_inv_mul_max_mahalanobisSq]
  have hsum : 0 ≤ ProbabilityTheory.mahalanobisSq μ_l S_k μ_k +
      ProbabilityTheory.mahalanobisSq μ_l S_l μ_k :=
    add_nonneg (ProbabilityTheory.mahalanobisSq_nonneg hS_k μ_l μ_k)
      (ProbabilityTheory.mahalanobisSq_nonneg hS_l μ_l μ_k)
  have hle : ProbabilityTheory.mahalanobisSq μ_l S_k μ_k +
      ProbabilityTheory.mahalanobisSq μ_l S_l μ_k ≤
      max (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k)
        (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k) +
      max (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k)
        (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k) :=
    add_le_add (le_max_left _ _) (le_max_right _ _)
  have hmax : 0 ≤ max (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k)
      (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k) := by linarith
  exact mul_nonneg (by positivity) hmax

/-- Nonnegativity of `modeDistance` for positive definite covariance matrices $S_k$ and $S_l$. -/
theorem modeDistance_nonneg {S_k S_l : Matrix (Fin d) (Fin d) ℝ}
    (hS_k : S_k.PosDef) (hS_l : S_l.PosDef)
    (μ_k μ_l : EuclideanSpace ℝ (Fin d)) : 0 ≤ modeDistance d μ_k μ_l S_k S_l :=
  modeDistance_nonneg_of_posSemidef hS_k.posSemidef hS_l.posSemidef μ_k μ_l

/-- For $d > 0$ and positive definite covariances $S_k, S_l$, the mode distance
$D(\mu_k, \mu_l)$ vanishes if and only if $\mu_k = \mu_l$. -/
theorem modeDistance_eq_zero_iff (hd : 0 < d) {S_k S_l : Matrix (Fin d) (Fin d) ℝ}
    (hS_k : S_k.PosDef) (hS_l : S_l.PosDef)
    (μ_k μ_l : EuclideanSpace ℝ (Fin d)) :
    modeDistance d μ_k μ_l S_k S_l = 0 ↔ μ_k = μ_l := by
  have hd_ne : (d : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  rw [modeDistance_eq_inv_mul_max_mahalanobisSq, mul_eq_zero_iff_left hd_ne]
  constructor
  · intro hmax
    have hle : ProbabilityTheory.mahalanobisSq μ_l S_k μ_k +
        ProbabilityTheory.mahalanobisSq μ_l S_l μ_k ≤
        max (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k)
          (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k) +
        max (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k)
          (ProbabilityTheory.mahalanobisSq μ_l S_k μ_k) := by
      rw [max_comm (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k)]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    have hk0 : 0 ≤ ProbabilityTheory.mahalanobisSq μ_l S_k μ_k :=
      ProbabilityTheory.mahalanobisSq_nonneg hS_k.posSemidef μ_l μ_k
    have hl0 : 0 ≤ ProbabilityTheory.mahalanobisSq μ_l S_l μ_k :=
      ProbabilityTheory.mahalanobisSq_nonneg hS_l.posSemidef μ_l μ_k
    rw [max_comm (ProbabilityTheory.mahalanobisSq μ_l S_l μ_k), hmax, add_zero] at hle
    have hk_eq : ProbabilityTheory.mahalanobisSq μ_l S_k μ_k = 0 := by linarith
    exact (ProbabilityTheory.mahalanobisSq_eq_zero_iff hS_k μ_l μ_k).mp hk_eq
  · rintro rfl; simp

/-- For $d > 0$ and positive definite covariances $S_k, S_l$, the mode distance
$D(\mu_k, \mu_l)$ is strictly positive if and only if $\mu_k \ne \mu_l$. -/
theorem modeDistance_pos_iff_ne (hd : 0 < d) {S_k S_l : Matrix (Fin d) (Fin d) ℝ}
    (hS_k : S_k.PosDef) (hS_l : S_l.PosDef)
    (μ_k μ_l : EuclideanSpace ℝ (Fin d)) :
    0 < modeDistance d μ_k μ_l S_k S_l ↔ μ_k ≠ μ_l := by
  rw [lt_iff_le_and_ne, and_iff_right (modeDistance_nonneg hS_k hS_l μ_k μ_l),
    ne_comm, ne_eq, modeDistance_eq_zero_iff hd hS_k hS_l]

/-- Empirical mode separation threshold $\mathrm{thr}(d) = 1 + \sqrt{2 / d}$ used in the
exploration component. -/
def modeThreshold (d : ℕ) : ℝ := 1 + Real.sqrt (2 / (d : ℝ))

/-- Definitional unfolding of `modeThreshold`. -/
theorem modeThreshold_def (d : ℕ) : modeThreshold d = 1 + Real.sqrt (2 / (d : ℝ)) := by rfl

/-- The mode threshold $\mathrm{thr}(d)$ is always at least $1$. -/
theorem one_le_modeThreshold (d : ℕ) : 1 ≤ modeThreshold d := by
  rw [modeThreshold_def]; linarith [Real.sqrt_nonneg (2 / (d : ℝ))]

/-- The mode threshold $\mathrm{thr}(d)$ is strictly positive for every $d$. -/
theorem modeThreshold_pos (d : ℕ) : 0 < modeThreshold d :=
  lt_of_lt_of_le zero_lt_one (one_le_modeThreshold d)

/-- For positive dimension $d > 0$, the mode threshold satisfies $1 < \mathrm{thr}(d)$. -/
theorem one_lt_modeThreshold {d : ℕ} (hd : 0 < d) : 1 < modeThreshold d := by
  rw [modeThreshold_def, lt_add_iff_pos_right, Real.sqrt_pos]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  positivity

/-- Predicate certifying that a candidate local optimum
$(\mu_{\mathrm{new}}, \Sigma_{\mathrm{new}})$ is accepted as a newly discovered mode with respect
to existing mode information $I^t$ and threshold $\mathrm{thr}$:
$D(\mu_k, \mu_{\mathrm{new}}) > \mathrm{thr}$ for every discovered mode $k \in \{1, \dots, m\}$. -/
def isNewMode {m : ℕ} (d : ℕ) (I : ModeInfo d m) (thr : ℝ)
    (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ k : Fin m, thr < modeDistance d (I.modes k) μ_new (I.covs k) S_new

/-- Definitional unfolding of `isNewMode`. -/
theorem isNewMode_def {m : ℕ} (d : ℕ) (I : ModeInfo d m) (thr : ℝ)
    (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) :
    isNewMode d I thr μ_new S_new =
      (∀ k : Fin m, thr < modeDistance d (I.modes k) μ_new (I.covs k) S_new) := by rfl

/-- Characterization of `isNewMode`. -/
@[simp, grind =]
theorem isNewMode_iff {m : ℕ} (d : ℕ) (I : ModeInfo d m) (thr : ℝ)
    (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) :
    isNewMode d I thr μ_new S_new ↔
      ∀ k : Fin m, thr < modeDistance d (I.modes k) μ_new (I.covs k) S_new := by rfl

/-- Any candidate mode whose location already coincides with an existing discovered mode $\mu_k$
is rejected by `isNewMode` whenever $\mathrm{thr} \ge 0$. -/
theorem not_isNewMode_of_mem {m : ℕ} {I : ModeInfo d m} {thr : ℝ}
    {μ_new : EuclideanSpace ℝ (Fin d)} {S_new : Matrix (Fin d) (Fin d) ℝ}
    (k : Fin m) (hk : μ_new = I.modes k) (hthr : 0 ≤ thr) :
    ¬ isNewMode d I thr μ_new S_new := by
  intro hnew
  have hlt := hnew k
  rw [← hk, modeDistance_self] at hlt
  linarith

/-- Appended mode location list `Fin (m + 1) → ℝ^d` placing `μ_new` at the final slot. -/
def exploreAppendModes {m : ℕ} (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (μ_new : EuclideanSpace ℝ (Fin d)) : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.snoc μ μ_new

/-- Appended mode covariance list `Fin (m + 1) → ℝ^{d × d}` placing `S_new` at the final slot. -/
def exploreAppendCovs {m : ℕ} (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (S_new : Matrix (Fin d) (Fin d) ℝ) : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
  Fin.snoc S S_new

/-- Updated `ModeInfo d (m + 1)` obtained in Algorithm 3 when a new mode
$(\bar{\mu}_b, \bar{\Sigma}_b)$ is accepted, with canonical Laplace weights recomputed via
`modeWeight`. -/
def exploreInsertMode {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ) (I : ModeInfo d m)
    (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) :
    ModeInfo d (m + 1) :=
  canonicalModeInfo π (exploreAppendModes I.modes μ_new) (exploreAppendCovs I.covs S_new)

/-- Appending a new mode preserves all previously discovered mode locations and places
$\mu_{\mathrm{new}}$ in the $(m + 1)$-st position. -/
@[simp, grind =]
theorem exploreInsertMode_modes_castSucc {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ModeInfo d m) (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ)
    (k : Fin m) :
    (exploreInsertMode π I μ_new S_new).modes k.castSucc = I.modes k := by
  simp [exploreInsertMode, exploreAppendModes]

/-- Appending a new mode places $\mu_{\mathrm{new}}$ at `Fin.last m`. -/
@[simp, grind =]
theorem exploreInsertMode_modes_last {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ModeInfo d m) (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) :
    (exploreInsertMode π I μ_new S_new).modes (Fin.last m) = μ_new := by
  simp [exploreInsertMode, exploreAppendModes]

/-- Single candidate check of the Exploration Component (Algorithm 3): tests whether
`isNewMode d I thr μ_new S_new` holds and returns the updated mode table `(m', I')` together with
the Boolean flag `new`. -/
def exploreCandidateStep {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ) (I : ModeInfo d m)
    (thr : ℝ) (μ_new : EuclideanSpace ℝ (Fin d)) (S_new : Matrix (Fin d) (Fin d) ℝ) :
    Bool × Σ m' : ℕ, ModeInfo d m' :=
  have := Classical.propDecidable
  if isNewMode d I thr μ_new S_new then
    (true, ⟨m + 1, exploreInsertMode π I μ_new S_new⟩)
  else
    (false, ⟨m, I⟩)

/-- `exploreCandidateStep` sets `New = true` and increments the mode count if and only if
`isNewMode d I thr μ_new S_new` holds. -/
theorem exploreCandidateStep_fst_eq_true_iff {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : ModeInfo d m) (thr : ℝ) (μ_new : EuclideanSpace ℝ (Fin d))
    (S_new : Matrix (Fin d) (Fin d) ℝ) :
    (exploreCandidateStep π I thr μ_new S_new).1 = true ↔ isNewMode d I thr μ_new S_new := by
  classical
  dsimp only [exploreCandidateStep]
  by_cases h : isNewMode d I thr μ_new S_new
  · rw [ite_eq_left h]; exact iff_of_true rfl h
  · rw [ite_eq_right h]; exact iff_of_false Bool.false_ne_true h

end ExplorationComponent

/-! ### 3. BDLS Particle Log-Rates, Kill/Duplicate Probabilities, and BDEC Outer Step -/

section BDLSAndBDEC

/-- Discrete BDLS particle log-rate
$r_i = \log\left(\frac{1}{N} \sum_{l=1}^N K(x_i - x_l)\right) + V(x_i)$ for particle $i$. -/
def bdlsParticleLogRate {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  Real.log ((1 / (N : ℝ)) * ∑ l : Fin N, K (X i - X l)) + V (X i)

/-- Definitional unfolding of `bdlsParticleLogRate`. -/
theorem bdlsParticleLogRate_def {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    bdlsParticleLogRate V K X i =
      Real.log ((1 / (N : ℝ)) * ∑ l : Fin N, K (X i - X l)) + V (X i) := by rfl

/-- Pointwise evaluation of `bdlsParticleLogRate`. -/
@[simp, grind =]
theorem bdlsParticleLogRate_apply {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    bdlsParticleLogRate V K X i =
      Real.log ((1 / (N : ℝ)) * ∑ l : Fin N, K (X i - X l)) + V (X i) := by rfl

/-- Positivity of the empirical kernel density argument inside `bdlsParticleLogRate` whenever
$N > 0$ and the kernel $K$ is strictly positive everywhere. -/
theorem bdlsParticleDensity_pos {N : ℕ} (hN : 0 < N) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ v : EuclideanSpace ℝ (Fin d), 0 < K v)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < (1 / (N : ℝ)) * ∑ l : Fin N, K (X i - X l) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact mul_pos (by positivity) (Finset.sum_pos (fun l _ ↦ hK _) Finset.univ_nonempty)

/-- For the isotropic Gaussian kernel `gaussianKernel d h` with $h \ne 0$ and $N > 0$, the
empirical kernel density argument inside `bdlsParticleLogRate` is strictly positive everywhere. -/
theorem bdlsParticleDensity_gaussianKernel_pos {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : h ≠ 0)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < (1 / (N : ℝ)) * ∑ l : Fin N, gaussianKernel d h (X i - X l) 0 :=
  bdlsParticleDensity_pos hN (fun v ↦ gaussianKernel_pos d hh v 0) X i

/-- For a translation-invariant Gaussian kernel `gaussianKernel d h`, `bdlsParticleLogRate`
equals $\log \rho_t(x_i) + V(x_i)$ in terms of `kernelizedDensity`. -/
theorem bdlsParticleLogRate_gaussianKernel_eq {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    bdlsParticleLogRate V (fun v ↦ gaussianKernel d h v 0) X i =
      Real.log (kernelizedDensity (gaussianKernel d h) X (X i)) + V (X i) := by
  rw [bdlsParticleLogRate_apply, kernelizedDensity_apply]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gaussianKernel_apply, gaussianKernel_apply, sub_zero, norm_sub_rev]

/-- Ensemble-averaged BDLS particle log-rate
$\bar{r} = \frac{1}{N} \sum_{l=1}^N r_l$. -/
def bdlsMeanLogRate {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (N : ℝ)) * ∑ l : Fin N, bdlsParticleLogRate V K X l

/-- Definitional unfolding of `bdlsMeanLogRate`. -/
theorem bdlsMeanLogRate_def {N : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    bdlsMeanLogRate V K X = (1 / (N : ℝ)) * ∑ l : Fin N, bdlsParticleLogRate V K X l := by rfl

/-- The centered BDLS particle log-rate deviations $r_i - \bar{r}$ sum to zero across the
$N$-particle ensemble whenever $N > 0$. -/
theorem sum_bdlsParticleLogRate_sub_bdlsMeanLogRate_eq_zero {N : ℕ} (hN : 0 < N)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, (bdlsParticleLogRate V K X i - bdlsMeanLogRate V K X) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, bdlsMeanLogRate_def, ← mul_assoc, mul_one_div_cancel hN_ne, one_mul, sub_self]

/-- BDLS particle death probability $1 - \exp((\bar{r} - r_i)\Delta t)$ for $r_i > \bar{r}$
(Algorithm 4). -/
def bdlsKillProb (Δt r_i r_bar : ℝ) : ℝ := 1 - Real.exp ((r_bar - r_i) * Δt)

/-- Definitional unfolding of `bdlsKillProb`. -/
theorem bdlsKillProb_def (Δt r_i r_bar : ℝ) :
    bdlsKillProb Δt r_i r_bar = 1 - Real.exp ((r_bar - r_i) * Δt) := by rfl

/-- When $\Delta t \ge 0$ and $r_i \ge \bar{r}$, the BDLS kill probability lies in $[0, 1)$, and is
strictly positive when $\Delta t > 0$ and $r_i > \bar{r}$. -/
theorem bdlsKillProb_mem_Ico {Δt r_i r_bar : ℝ} (hΔt : 0 ≤ Δt) (hr : r_bar ≤ r_i) :
    0 ≤ bdlsKillProb Δt r_i r_bar ∧ bdlsKillProb Δt r_i r_bar < 1 := by
  rw [bdlsKillProb_def]
  have hle : Real.exp ((r_bar - r_i) * Δt) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hΔt)
  have hpos : 0 < Real.exp ((r_bar - r_i) * Δt) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- BDLS particle duplication probability $1 - \exp((r_i - \bar{r})\Delta t)$ for
$r_i \le \bar{r}$ (Algorithm 4). -/
def bdlsDuplicateProb (Δt r_i r_bar : ℝ) : ℝ := 1 - Real.exp ((r_i - r_bar) * Δt)

/-- Definitional unfolding of `bdlsDuplicateProb`. -/
theorem bdlsDuplicateProb_def (Δt r_i r_bar : ℝ) :
    bdlsDuplicateProb Δt r_i r_bar = 1 - Real.exp ((r_i - r_bar) * Δt) := by rfl

/-- When $\Delta t \ge 0$ and $r_i \le \bar{r}$, the BDLS duplication probability lies in
$[0, 1)$. -/
theorem bdlsDuplicateProb_mem_Ico {Δt r_i r_bar : ℝ} (hΔt : 0 ≤ Δt) (hr : r_i ≤ r_bar) :
    0 ≤ bdlsDuplicateProb Δt r_i r_bar ∧ bdlsDuplicateProb Δt r_i r_bar < 1 := by
  rw [bdlsDuplicateProb_def]
  have hle : Real.exp ((r_i - r_bar) * Δt) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hΔt)
  have hpos : 0 < Real.exp ((r_i - r_bar) * Δt) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- When $r_i > \bar{r}$ and $\Delta t > 0$, `bdlsKillProb` is strictly positive. -/
theorem bdlsKillProb_pos {Δt r_i r_bar : ℝ} (hΔt : 0 < Δt) (hr : r_bar < r_i) :
    0 < bdlsKillProb Δt r_i r_bar := by
  rw [bdlsKillProb_def, sub_pos, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hr) hΔt

/-- $T$-fold deterministic ULA trajectory starting at $y$ driven by inverse temperature $\beta$,
time step $\Delta t$, and noise sequence $(\epsilon_t)_{t < T}$ (Algorithm 2). -/
def ulaTrajectory {T : ℕ} (Δt β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) (ε : Fin T → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Fin.foldl T (fun y t ↦ ulaStep Δt β V y (ε t)) y₀

/-- In Algorithm 1, a single target-level sub-step advances particle $x$ using
either a Metropolis–Hastings proposal `z` when `newMode = true` or a target-temperature ULA step
($\beta = 1$) when `newMode = false`. -/
def bdecTargetSubstep (newMode acceptProposal : Bool) (Δt : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x z ε : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if newMode then (if acceptProposal then z else x) else ulaStep Δt 1 V x ε

/-- When no new mode is found (`newMode = false`), Algorithm 1 skips the Metropolis–Hastings
proposal and executes a $\beta = 1$ ULA update. -/
@[simp, grind =]
theorem bdecTargetSubstep_false (acceptProposal : Bool) (Δt : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x z ε : EuclideanSpace ℝ (Fin d)) :
    bdecTargetSubstep false acceptProposal Δt V x z ε = ulaStep Δt 1 V x ε := by
  rfl

/-- When a new mode is found (`newMode = true`), Algorithm 1 applies the Metropolis–Hastings
accept/reject transition to proposal `z`. -/
@[simp, grind =]
theorem bdecTargetSubstep_true (acceptProposal : Bool) (Δt : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x z ε : EuclideanSpace ℝ (Fin d)) :
    bdecTargetSubstep true acceptProposal Δt V x z ε = if acceptProposal then z else x := by
  rfl

end BDLSAndBDEC

/-! ### 4. Pure Birth–Death vs. Ensemble MCMC Continuous-Time PDEs -/

section BirthDeathAndEnsemble

/-- Normalization integral $z_\rho = \int_\Omega \frac{\rho(x)}{\pi(x)} \rho(x)\,dx$ of the pure
birth-death PDE. -/
def birthDeathNormalization (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x in Ω, (ρ x / π x) * ρ x ∂volume

/-- Definitional unfolding of `birthDeathNormalization`. -/
theorem birthDeathNormalization_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    birthDeathNormalization Ω π ρ = ∫ x in Ω, (ρ x / π x) * ρ x ∂volume := by rfl

/-- Right-hand side $-(\frac{\rho(x)}{\pi(x)} - z_\rho)\rho(x)$ of the pure birth-death
continuous-time PDE $\frac{d\rho}{dt} = -(\frac{\rho}{\pi} - z_\rho)\rho$. -/
def pureBirthDeathRHS (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ρ x / π x - birthDeathNormalization Ω π ρ) * ρ x

/-- Definitional unfolding of `pureBirthDeathRHS`. -/
theorem pureBirthDeathRHS_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    pureBirthDeathRHS Ω π ρ =
      fun x ↦ -(ρ x / π x - birthDeathNormalization Ω π ρ) * ρ x := by rfl

/-- Pointwise evaluation of `pureBirthDeathRHS`. -/
@[simp, grind =]
theorem pureBirthDeathRHS_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pureBirthDeathRHS Ω π ρ x = -(ρ x / π x - birthDeathNormalization Ω π ρ) * ρ x := by rfl

/-- Normalization integral $Z_\rho = \int_\Omega \frac{\rho(x)}{\pi(x)} \mathcal{Q}\rho(x)\,dx$
of the Ensemble MCMC PDE. -/
def ensembleNormalization (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ x in Ω, (ρ x / π x) * Qρ x ∂volume

/-- Definitional unfolding of `ensembleNormalization`. -/
theorem ensembleNormalization_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensembleNormalization Ω π ρ Qρ = ∫ x in Ω, (ρ x / π x) * Qρ x ∂volume := by rfl

/-- Right-hand side $-\frac{1}{Z_\rho}(\frac{\rho(x)}{\pi(x)} - Z_\rho)\mathcal{Q}\rho(x)$ of the
Ensemble MCMC continuous-time PDE. -/
def ensembleMcmcRHS (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / ensembleNormalization Ω π ρ Qρ) * (ρ x / π x - ensembleNormalization Ω π ρ Qρ) * Qρ x

/-- Definitional unfolding of `ensembleMcmcRHS`. -/
theorem ensembleMcmcRHS_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensembleMcmcRHS Ω π ρ Qρ =
      fun x ↦ -(1 / ensembleNormalization Ω π ρ Qρ) *
        (ρ x / π x - ensembleNormalization Ω π ρ Qρ) * Qρ x := by rfl

/-- Pointwise evaluation of `ensembleMcmcRHS`. -/
@[simp, grind =]
theorem ensembleMcmcRHS_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ensembleMcmcRHS Ω π ρ Qρ x =
      -(1 / ensembleNormalization Ω π ρ Qρ) *
        (ρ x / π x - ensembleNormalization Ω π ρ Qρ) * Qρ x := by rfl

/-- In the asymptotic limit $\mathcal{Q} = \mathrm{Id}$ ($\mathcal{Q}\rho = \rho$), the Ensemble
MCMC normalization constant $Z_\rho$ coincides with the pure birth-death normalization constant
$z_\rho$. -/
@[simp, grind =]
theorem ensembleNormalization_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ensembleNormalization Ω π ρ ρ = birthDeathNormalization Ω π ρ := by rfl

/-- In the asymptotic limit $\mathcal{Q} = \mathrm{Id}$ ($\mathcal{Q}\rho = \rho$), the Ensemble
MCMC PDE right-hand side differs from the pure birth-death PDE right-hand side by the exact global
scaling factor $1 / z_\rho$. -/
theorem ensembleMcmcRHS_self_eq_inv_mul_pureBirthDeathRHS
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ensembleMcmcRHS Ω π ρ ρ x =
      (1 / birthDeathNormalization Ω π ρ) * pureBirthDeathRHS Ω π ρ x := by
  simp only [ensembleMcmcRHS_apply, ensembleNormalization_self, pureBirthDeathRHS_apply]; ring

/-- Mass conservation of the pure birth-death dynamics: when $\int_\Omega \rho(x)\,dx = 1$,
the spatial integral of `pureBirthDeathRHS Ω π ρ` over $\Omega$ vanishes. -/
theorem setIntegral_pureBirthDeathRHS_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {π ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume)
    (hρ2_int : IntegrableOn (fun x ↦ (ρ x / π x) * ρ x) Ω volume)
    (hρ_mass : ∫ x in Ω, ρ x ∂volume = 1) :
    ∫ x in Ω, pureBirthDeathRHS Ω π ρ x ∂volume = 0 := by
  have heq : (fun x ↦ pureBirthDeathRHS Ω π ρ x) =
      fun x ↦ birthDeathNormalization Ω π ρ * ρ x - (ρ x / π x) * ρ x := by
    ext x; simp only [pureBirthDeathRHS_apply]; ring
  rw [heq, integral_sub (hρ_int.const_mul _) hρ2_int, integral_const_mul, hρ_mass, mul_one,
    birthDeathNormalization_def, sub_self]

/-- Mass conservation of the Ensemble MCMC dynamics: when
$\int_\Omega \mathcal{Q}\rho(x)\,dx = 1$, the spatial integral of `ensembleMcmcRHS Ω π ρ Qρ`
over $\Omega$ vanishes. -/
theorem setIntegral_ensembleMcmcRHS_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {π ρ Qρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQρ_int : IntegrableOn Qρ Ω volume)
    (hρQρ_int : IntegrableOn (fun x ↦ (ρ x / π x) * Qρ x) Ω volume)
    (hQρ_mass : ∫ x in Ω, Qρ x ∂volume = 1) :
    ∫ x in Ω, ensembleMcmcRHS Ω π ρ Qρ x ∂volume = 0 := by
  have heq : (fun x ↦ ensembleMcmcRHS Ω π ρ Qρ x) =
      fun x ↦ (1 / ensembleNormalization Ω π ρ Qρ) *
        (ensembleNormalization Ω π ρ Qρ * Qρ x - (ρ x / π x) * Qρ x) := by
    ext x; simp only [ensembleMcmcRHS_apply]; ring
  rw [heq, integral_const_mul, integral_sub (hQρ_int.const_mul _) hρQρ_int,
    integral_const_mul, hQρ_mass, mul_one, ensembleNormalization_def, sub_self, mul_zero]

/-- At the stationary target distribution $\rho = \pi$ with $\int_\Omega \pi(x)\,dx = 1$ and
$\pi(x) \ne 0$ on $\Omega$, the birth-death normalization constant equals $1$. -/
theorem birthDeathNormalization_self_eq_one
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hπ_ne : ∀ x ∈ Ω, π x ≠ 0)
    (hπ_mass : ∫ x in Ω, π x ∂volume = 1) :
    birthDeathNormalization Ω π π = 1 := by
  rw [birthDeathNormalization_def]
  have hcongr : ∫ x in Ω, (π x / π x) * π x ∂volume = ∫ x in Ω, π x ∂volume := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [div_self (hπ_ne x hx), one_mul]
  rw [hcongr, hπ_mass]

/-- At the stationary target distribution $\rho = \pi$ with $\int_\Omega \pi(x)\,dx = 1$ and
$\pi(x) \ne 0$ on $\Omega$, the pure birth-death PDE right-hand side vanishes on $\Omega$. -/
theorem pureBirthDeathRHS_self_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hΩ : MeasurableSet Ω) (hx : x ∈ Ω)
    (hπ_ne : ∀ y ∈ Ω, π y ≠ 0) (hπ_mass : ∫ y in Ω, π y ∂volume = 1) :
    pureBirthDeathRHS Ω π π x = 0 := by
  rw [pureBirthDeathRHS_apply, birthDeathNormalization_self_eq_one hΩ hπ_ne hπ_mass,
    div_self (hπ_ne x hx), sub_self, neg_zero, zero_mul]

end BirthDeathAndEnsemble

end Papers.arxiv_2305_05529
