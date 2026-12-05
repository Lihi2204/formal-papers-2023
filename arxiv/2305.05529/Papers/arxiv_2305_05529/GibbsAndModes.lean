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

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gibbs Densities, Mode Hessian Covariance, Gaussian Proposals, and Metropolis–Hastings Kernels

This module formalizes under standard Lean axioms the target and tempered Gibbs densities,
Hessian-based local covariance matrices, Laplace mode weights, Gaussian mixture proposals, and
Metropolis–Hastings transition kernels from Section 2 of
`BDEC.tex` (`arXiv:2305.05529v1`) on `EuclideanSpace ℝ (Fin d)`:

1. **Target and tempered Gibbs densities**: `unnormalizedGibbsDensity`, `temperedGibbsDensity`,
   `gibbsPartitionFunction`, and `gibbsDensity` built on canonical
   `ProbabilityTheory.gibbsPartition`, `ProbabilityTheory.gibbsDensity`, and
   `ProbabilityTheory.gibbsPosterior`, with potential shift invariance (`gibbsDensity_sub_const`),
   mode preservation under `β > 0`, normalization, and Euclidean Riesz gradient identities.
2. **Euclidean Hessian matrix and Laplace covariance**: `eucHessianMatrix` (bridged to canonical
   `TauCeti.PDE.hessianMatrix` for $C^2$ potentials) and `modeCovariance`, proving symmetry of
   `eucHessianMatrix` and $-[\nabla^2 \log \pi(\mu)] = \nabla^2 V(\mu)$ for Gibbs densities.
3. **Mode information, Laplace weights, and Gaussian mixture proposal**: `modeRawWeight`,
   `modeWeight`, `ModeInfo`, `canonicalModeInfo`, and `gaussianMixtureProposal` (built on the
   canonical `TauCeti.Probability.weightedGaussianMixtureReal`), together with simplex normalization
   and the exact determinant-cancellation identity `modeWeight_mul_multivariateGaussianPDFReal_eq`.
4. **Metropolis–Hastings transition operator and symmetric rate**: `mhAcceptanceRate`,
   `mhProposalKernel`, `mhTransitionKernel`, and `mhRejectionProb` built on canonical
   `ProbabilityTheory.mhAcceptProb`, `ProbabilityTheory.proposalDensityKernel`,
   `ProbabilityTheory.acceptRejectRejectionProb`, and `ProbabilityTheory.mhKernel`, alongside the
   pointwise transition expression `mhTransitionDensity`, symmetric exchange rate
   `mhSymmetricRate`, Markov conservation, reversibility, and detailed balance.

## Source correspondence

Corresponds to Section 2, Notations (lines 159–184), Section 2.3 (line 295), Section 2.4.1
(lines 320–325), Section 3.1 (lines 407–408), and Section 3.3 (lines 612, 620, 624, 677) of
`BDEC.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

variable {d : ℕ}

/-! ### 1. Target and Tempered Gibbs Densities -/

section GibbsDensities

/-- The unnormalized Gibbs density $\exp(-V(x))$ associated with a potential function
$V : \mathbb{R}^d \to \mathbb{R}$. -/
def unnormalizedGibbsDensity (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-V x)

/-- Definitional unfolding of `unnormalizedGibbsDensity`. -/
theorem unnormalizedGibbsDensity_def (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    unnormalizedGibbsDensity V = fun x ↦ Real.exp (-V x) := by rfl

/-- Pointwise evaluation of `unnormalizedGibbsDensity`. -/
@[simp, grind =]
theorem unnormalizedGibbsDensity_apply (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : unnormalizedGibbsDensity V x = Real.exp (-V x) := by rfl

/-- The tempered unnormalized Gibbs density $\exp(-\beta V(x))$ at inverse temperature
$\beta \in \mathbb{R}$. -/
def temperedGibbsDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-β * V x)

/-- Definitional unfolding of `temperedGibbsDensity`. -/
theorem temperedGibbsDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    temperedGibbsDensity β V = fun x ↦ Real.exp (-β * V x) := by rfl

/-- Pointwise evaluation of `temperedGibbsDensity`. -/
@[simp, grind =]
theorem temperedGibbsDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : temperedGibbsDensity β V x = Real.exp (-β * V x) := by rfl

/-- The Gibbs partition function $Z = \int_\Omega \exp(-V(x))\,dx$ on a domain
$\Omega \subseteq \mathbb{R}^d$, defined on canonical `ProbabilityTheory.gibbsPartition`. -/
def gibbsPartitionFunction (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ProbabilityTheory.gibbsPartition (volume.restrict Ω) V

/-- Definitional bridge from `gibbsPartitionFunction` to `ProbabilityTheory.gibbsPartition`. -/
theorem gibbsPartitionFunction_eq_gibbsPartition (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartitionFunction Ω V = ProbabilityTheory.gibbsPartition (volume.restrict Ω) V := by rfl

/-- Integral unfolding of `gibbsPartitionFunction`. -/
theorem gibbsPartitionFunction_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPartitionFunction Ω V = ∫ x in Ω, Real.exp (-V x) ∂volume := by
  rw [gibbsPartitionFunction_eq_gibbsPartition, ProbabilityTheory.gibbsPartition_eq_integral]

/-- The normalized Gibbs probability density $\mathbf{1}_\Omega(x) \exp(-V(x)) / Z$ supported on
$\Omega \subseteq \mathbb{R}^d$, defined as the $\Omega$-indicator of canonical
`ProbabilityTheory.gibbsDensity (volume.restrict Ω) V`. -/
def gibbsDensity (Ω : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Ω.indicator (ProbabilityTheory.gibbsDensity (volume.restrict Ω) V) x

/-- Definitional bridge from `gibbsDensity` to `ProbabilityTheory.gibbsDensity`. -/
theorem gibbsDensity_eq_indicator_gibbsDensity (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity Ω V x =
      Ω.indicator (ProbabilityTheory.gibbsDensity (volume.restrict Ω) V) x := by rfl

/-- On $\Omega$, `gibbsDensity Ω V` coincides directly with `ProbabilityTheory.gibbsDensity`. -/
theorem gibbsDensity_eq_gibbsDensity_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    gibbsDensity Ω V x = ProbabilityTheory.gibbsDensity (volume.restrict Ω) V x := by
  rw [gibbsDensity_eq_indicator_gibbsDensity, Set.indicator_of_mem hx]

/-- Definitional unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsDensity Ω V =
      fun x ↦ Ω.indicator (fun y ↦ Real.exp (-V y) / gibbsPartitionFunction Ω V) x := by
  ext x
  simp only [gibbsDensity_eq_indicator_gibbsDensity]
  congr 1; ext y
  rw [ProbabilityTheory.gibbsDensity_apply, ← gibbsPartitionFunction_eq_gibbsPartition,
    div_eq_inv_mul]

/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp, grind =]
theorem gibbsDensity_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity Ω V x =
      Ω.indicator (fun y ↦ Real.exp (-V y) / gibbsPartitionFunction Ω V) x := by
  rw [gibbsDensity_def]

/-- Inside the domain $\Omega$, `gibbsDensity` evaluates to $\exp(-V(x)) / Z$. -/
theorem gibbsDensity_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    gibbsDensity Ω V x = Real.exp (-V x) / gibbsPartitionFunction Ω V := by
  rw [gibbsDensity_apply, Set.indicator_of_mem hx]

/-- Outside the domain $\Omega$, `gibbsDensity` vanishes. -/
theorem gibbsDensity_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    gibbsDensity Ω V x = 0 := by
  rw [gibbsDensity_apply, Set.indicator_of_notMem hx]

/-- Bridge from `ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V` to the Lebesgue
density measure of `gibbsDensity Ω V`. -/
theorem gibbsPosterior_restrict_eq_withDensity_gibbsDensity
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity Ω V x)) := by
  ext s hs
  rw [ProbabilityTheory.gibbsPosterior_apply (volume.restrict Ω) V hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have hind : (fun x ↦ ENNReal.ofReal (gibbsDensity Ω V x)) =
      Ω.indicator (fun x ↦
        ENNReal.ofReal (ProbabilityTheory.gibbsDensity (volume.restrict Ω) V x)) := by
    ext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, gibbsDensity_eq_gibbsDensity_of_mem hx]
    · rw [Set.indicator_of_notMem hx, gibbsDensity_of_notMem hx, ENNReal.ofReal_zero]
  rw [hind, setLIntegral_indicator hΩ, Set.inter_comm s Ω]

/-- When $\Omega$ has positive Lebesgue measure and $\exp(-V)$ is integrable on $\Omega$, the
`gibbsDensity Ω V` density measure coincides with `ProbabilityTheory.gibbsPosterior` and is a
probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_restrict {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) [NeZero (volume.restrict Ω)] {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IntegrableOn (fun x ↦ Real.exp (-V x)) Ω volume) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity Ω V x))) := by
  rw [← gibbsPosterior_restrict_eq_withDensity_gibbsDensity hΩ V]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL

/-- Shifting a potential $V$ by a constant $c$ scales `gibbsPartitionFunction` by $\exp(c)$. -/
theorem gibbsPartitionFunction_sub_const (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    gibbsPartitionFunction Ω (fun y ↦ V y - c) = Real.exp c * gibbsPartitionFunction Ω V := by
  rw [gibbsPartitionFunction_eq_gibbsPartition, gibbsPartitionFunction_eq_gibbsPartition,
    ProbabilityTheory.gibbsPartition_def, ProbabilityTheory.gibbsPartition_def]
  simpa [sub_eq_add_neg, neg_neg] using
    ProbabilityTheory.weightedGibbsPartition_add_const (volume.restrict Ω) (fun _ ↦ 1) V (-c)

/-- The normalized Gibbs density $\pi \propto \exp(-V)$ is invariant under shifting the potential
$V$ by an arbitrary additive constant $c \in \mathbb{R}$. -/
@[simp]
theorem gibbsDensity_sub_const (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    gibbsDensity Ω (fun y ↦ V y - c) = gibbsDensity Ω V := by
  ext x
  simp only [gibbsDensity_eq_indicator_gibbsDensity, ProbabilityTheory.gibbsDensity_def]
  have h := ProbabilityTheory.weightedGibbsDensity_add_const (volume.restrict Ω)
    (fun _ ↦ 1) V (-c)
  simpa [sub_eq_add_neg] using congrArg (fun f ↦ Ω.indicator f x) h

/-- At unit inverse temperature $\beta = 1$, the tempered Gibbs density coincides with the target
unnormalized Gibbs density. -/
@[simp, grind =]
theorem temperedGibbsDensity_one (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    temperedGibbsDensity 1 V = unnormalizedGibbsDensity V := by
  ext x; simp [temperedGibbsDensity_apply, unnormalizedGibbsDensity_apply]

/-- At zero inverse temperature $\beta = 0$, the tempered Gibbs density is identically $1$. -/
@[simp, grind =]
theorem temperedGibbsDensity_zero (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    temperedGibbsDensity 0 V = fun _ ↦ 1 := by
  ext x; simp [temperedGibbsDensity_apply]

/-- The tempered Gibbs density is strictly positive everywhere. -/
theorem temperedGibbsDensity_pos (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < temperedGibbsDensity β V x := by
  rw [temperedGibbsDensity_apply]; exact Real.exp_pos _

/-- The unnormalized Gibbs density is strictly positive everywhere. -/
theorem unnormalizedGibbsDensity_pos (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < unnormalizedGibbsDensity V x := by
  rw [unnormalizedGibbsDensity_apply]; exact Real.exp_pos _

/-- The Gibbs partition function is always nonnegative. -/
theorem gibbsPartitionFunction_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ gibbsPartitionFunction Ω V := by
  rw [gibbsPartitionFunction_def]; exact integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- The normalized Gibbs density is nonnegative everywhere. -/
theorem gibbsDensity_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gibbsDensity Ω V x := by
  rw [gibbsDensity_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _)
    (gibbsPartitionFunction_nonneg Ω V)) x

/-- The normalized Gibbs density is strictly positive on $\Omega$ whenever the partition function
is strictly positive. -/
theorem gibbsDensity_pos_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (hZ : 0 < gibbsPartitionFunction Ω V) : 0 < gibbsDensity Ω V x := by
  rw [gibbsDensity_of_mem hx]; exact div_pos (Real.exp_pos _) hZ

/-- The tempered Gibbs density at inverse temperature $\beta$ is the $\beta$-th power of the
unnormalized Gibbs density: $\exp(-\beta V(x)) = (\exp(-V(x)))^\beta$. -/
theorem temperedGibbsDensity_eq_rpow (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    temperedGibbsDensity β V x = (unnormalizedGibbsDensity V x) ^ β := by
  rw [temperedGibbsDensity_apply, unnormalizedGibbsDensity_apply, ← Real.exp_mul]; congr 1; ring

/-- For positive inverse temperature $\beta > 0$, the tempered Gibbs density has a local maximum at
$\mu$ if and only if the potential $V$ has a local minimum at $\mu$. -/
theorem isLocalMax_temperedGibbsDensity_iff_isLocalMin {β : ℝ} (hβ : 0 < β)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    IsLocalMax (temperedGibbsDensity β V) μ ↔ IsLocalMin V μ := by
  refine Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp only [temperedGibbsDensity_apply, Real.exp_le_exp]
  rw [neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hβ]

/-- The unnormalized Gibbs density has a local maximum at $\mu$ if and only if the potential $V$
has a local minimum at $\mu$. -/
theorem isLocalMax_unnormalizedGibbsDensity_iff_isLocalMin
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    IsLocalMax (unnormalizedGibbsDensity V) μ ↔ IsLocalMin V μ := by
  rw [← temperedGibbsDensity_one V]
  exact isLocalMax_temperedGibbsDensity_iff_isLocalMin zero_lt_one V μ

/-- For positive inverse temperature $\beta > 0$, the tempered Gibbs density shares the exact same
local modes (local maxima) as the target unnormalized Gibbs density. -/
theorem isLocalMax_temperedGibbsDensity_iff_isLocalMax_unnormalizedGibbsDensity
    {β : ℝ} (hβ : 0 < β) (V : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    IsLocalMax (temperedGibbsDensity β V) μ ↔ IsLocalMax (unnormalizedGibbsDensity V) μ := by
  rw [isLocalMax_temperedGibbsDensity_iff_isLocalMin hβ,
    isLocalMax_unnormalizedGibbsDensity_iff_isLocalMin]

/-- For positive inverse temperature $\beta > 0$, the tempered Gibbs density attains a maximum on
$\Omega$ at $\mu$ if and only if the potential $V$ attains a minimum on $\Omega$ at $\mu$. -/
theorem isMaxOn_temperedGibbsDensity_iff_isMinOn {β : ℝ} (hβ : 0 < β)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) :
    IsMaxOn (temperedGibbsDensity β V) Ω μ ↔ IsMinOn V Ω μ := by
  simp only [isMaxOn_iff, isMinOn_iff, temperedGibbsDensity_apply, Real.exp_le_exp]
  refine forall₂_congr fun x _ ↦ ?_
  rw [neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ hβ]

/-- The unnormalized Gibbs density attains a maximum on $\Omega$ at $\mu$ if and only if the
potential $V$ attains a minimum on $\Omega$ at $\mu$. -/
theorem isMaxOn_unnormalizedGibbsDensity_iff_isMinOn
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d)) :
    IsMaxOn (unnormalizedGibbsDensity V) Ω μ ↔ IsMinOn V Ω μ := by
  rw [← temperedGibbsDensity_one V]
  exact isMaxOn_temperedGibbsDensity_iff_isMinOn zero_lt_one V Ω μ

/-- For positive inverse temperature $\beta > 0$, the tempered Gibbs density shares the exact same
global modes on $\Omega$ as the target unnormalized Gibbs density. -/
theorem isMaxOn_temperedGibbsDensity_iff_isMaxOn_unnormalizedGibbsDensity
    {β : ℝ} (hβ : 0 < β) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : EuclideanSpace ℝ (Fin d)) :
    IsMaxOn (temperedGibbsDensity β V) Ω μ ↔ IsMaxOn (unnormalizedGibbsDensity V) Ω μ := by
  rw [isMaxOn_temperedGibbsDensity_iff_isMinOn hβ, isMaxOn_unnormalizedGibbsDensity_iff_isMinOn]

/-- On a domain $\Omega$ with positive partition function, the normalized Gibbs density at inverse
temperature $\beta > 0$ attains a maximum on $\Omega$ at $\mu \in \Omega$ if and only if $V$
attains a minimum on $\Omega$ at $\mu$. -/
theorem isMaxOn_gibbsDensity_iff_isMinOn {β : ℝ} (hβ : 0 < β)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hμ : μ ∈ Ω)
    (hZ : 0 < gibbsPartitionFunction Ω (fun y ↦ β * V y)) :
    IsMaxOn (gibbsDensity Ω (fun y ↦ β * V y)) Ω μ ↔ IsMinOn V Ω μ := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [gibbsDensity_of_mem hx, gibbsDensity_of_mem hμ, div_le_div_iff_of_pos_right hZ,
    Real.exp_le_exp, neg_le_neg_iff, mul_le_mul_iff_right₀ hβ]

/-- The set integral of `gibbsDensity Ω V` over $\Omega$ equals $1$ whenever $\Omega$ is measurable
and the partition function is strictly positive. -/
theorem setIntegral_gibbsDensity_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hZ : 0 < gibbsPartitionFunction Ω V) :
    ∫ x in Ω, gibbsDensity Ω V x ∂volume = 1 := by
  rw [gibbsDensity_def, setIntegral_indicator hΩ, Set.inter_self, integral_div,
    ← gibbsPartitionFunction_def]
  exact div_self hZ.ne'

/-- The full-space integral of `gibbsDensity Ω V` equals $1$ whenever $\Omega$ is measurable and
the partition function is strictly positive. -/
theorem integral_gibbsDensity_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hZ : 0 < gibbsPartitionFunction Ω V) :
    ∫ x, gibbsDensity Ω V x ∂volume = 1 := by
  rw [gibbsDensity_def, integral_indicator hΩ, integral_div, ← gibbsPartitionFunction_def]
  exact div_self hZ.ne'

/-- Euclidean gradient of the tempered Gibbs density:
$\nabla \pi_\beta(x) = -\beta \pi_\beta(x) \nabla V(x)$. -/
theorem eucGrad_temperedGibbsDensity {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.eucGrad (temperedGibbsDensity β V) x =
      -(β * temperedGibbsDensity β V x) • ProbabilityTheory.eucGrad V x := by
  have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-β * t)) (V x) :=
    (differentiableAt_id.const_mul (-β)).exp
  have hderiv : deriv (fun t : ℝ ↦ Real.exp (-β * t)) (V x) =
      -(β * temperedGibbsDensity β V x) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t))
        (Real.exp (-β * V x) * (-β * 1)) (V x) := ((hasDerivAt_id (V x)).const_mul (-β)).exp
    rw [hd.deriv, temperedGibbsDensity_apply]; ring
  change ProbabilityTheory.eucGrad (fun y ↦ Real.exp (-β * V y)) x = _
  rw [ProbabilityTheory.eucGrad_comp_scalar hφ hV, hderiv]

/-- Euclidean gradient of the unnormalized Gibbs density:
$\nabla \exp(-V(x)) = -\exp(-V(x)) \nabla V(x)$. -/
theorem eucGrad_unnormalizedGibbsDensity {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.eucGrad (unnormalizedGibbsDensity V) x =
      -unnormalizedGibbsDensity V x • ProbabilityTheory.eucGrad V x := by
  rw [← temperedGibbsDensity_one V, eucGrad_temperedGibbsDensity hV, one_mul, neg_smul]

/-- Euclidean gradient of a constant-normalized Gibbs density $y \mapsto \exp(-V(y)) / Z$:
$\nabla (\exp(-V(x)) / Z) = -(\exp(-V(x)) / Z) \nabla V(x)$. -/
theorem eucGrad_exp_neg_div {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (Z : ℝ) (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.eucGrad (fun y ↦ Real.exp (-V y) / Z) x =
      -(Real.exp (-V x) / Z) • ProbabilityTheory.eucGrad V x := by
  have hφ : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-t) / Z) (V x) :=
    differentiableAt_id.neg.exp.div_const Z
  have hderiv : deriv (fun t : ℝ ↦ Real.exp (-t) / Z) (V x) = -(Real.exp (-V x) / Z) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) / Z)
        ((Real.exp (-V x) * -1) / Z) (V x) := ((hasDerivAt_id (V x)).neg.exp).div_const Z
    rw [hd.deriv]; ring
  rw [ProbabilityTheory.eucGrad_comp_scalar hφ hV, hderiv, neg_smul]

/-- On an open domain $\Omega$, the Euclidean gradient of `gibbsDensity Ω V` at $x \in \Omega$
satisfies $\nabla \pi(x) = -\pi(x) \nabla V(x)$. -/
theorem eucGrad_gibbsDensity_on_open {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hV : DifferentiableAt ℝ V x) :
    ProbabilityTheory.eucGrad (gibbsDensity Ω V) x =
      -gibbsDensity Ω V x • ProbabilityTheory.eucGrad V x := by
  have hloc : gibbsDensity Ω V =ᶠ[𝓝 x]
      fun y ↦ Real.exp (-V y) / gibbsPartitionFunction Ω V :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω, hΩ.mem_nhds hx, fun y hy ↦ gibbsDensity_of_mem hy⟩
  have hfderiv : fderiv ℝ (gibbsDensity Ω V) x =
      fderiv ℝ (fun y ↦ Real.exp (-V y) / gibbsPartitionFunction Ω V) x := hloc.fderiv_eq
  have heq : ProbabilityTheory.eucGrad (gibbsDensity Ω V) x =
      ProbabilityTheory.eucGrad (fun y ↦ Real.exp (-V y) / gibbsPartitionFunction Ω V) x := by
    apply ext_inner_right ℝ; intro v
    rw [ProbabilityTheory.inner_eucGrad, ProbabilityTheory.inner_eucGrad, hfderiv]
  rw [heq, eucGrad_exp_neg_div (gibbsPartitionFunction Ω V) hV, gibbsDensity_of_mem hx]

end GibbsDensities

/-! ### 2. Euclidean Hessian Matrix and Laplace Mode Covariance -/

section HessianCovariance

/-- The $d \times d$ Euclidean Hessian matrix $(\partial_i \partial_j f(x))_{i, j}$ of a scalar
function $f : \mathbb{R}^d \to \mathbb{R}$ at $x \in \mathbb{R}^d$. -/
def eucHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.eucHessian i j f x

/-- Definitional unfolding of `eucHessianMatrix`. -/
theorem eucHessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessianMatrix f x = Matrix.of fun i j ↦ ProbabilityTheory.eucHessian i j f x := by rfl

/-- Entrywise evaluation of `eucHessianMatrix`. -/
@[simp, grind =]
theorem eucHessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    eucHessianMatrix f x i j = ProbabilityTheory.eucHessian i j f x := by rfl

/-- When $f$ is $C^2$ at $x$, the entry $(i, j)$ of `eucHessianMatrix f x` equals the second
Fréchet derivative applied to standard basis vectors `fderiv ℝ (fderiv ℝ f) x e_j e_i`. -/
theorem eucHessian_eq_fderiv_fderiv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    ProbabilityTheory.eucHessian i j f x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
      ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
    have hev := hf1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
    simpa [ContinuousLinearMap.flip_apply] using hev
  rw [ProbabilityTheory.eucHessian_apply, ProbabilityTheory.eucPartial_apply]
  have heq : ProbabilityTheory.eucPartial j f =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := rfl
  rw [heq, hclm.fderiv, ContinuousLinearMap.flip_apply,
    (hf.isSymmSndFDerivAt (by simp)).eq]

/-- Bridge from `eucHessianMatrix` to canonical `TauCeti.PDE.hessianMatrix` for any $C^2$
function $f$ at $x$. -/
theorem eucHessianMatrix_eq_hessianMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    eucHessianMatrix f x = TauCeti.PDE.hessianMatrix f x := by
  ext i j
  rw [eucHessianMatrix_apply, eucHessian_eq_fderiv_fderiv hf i j,
    TauCeti.PDE.hessianMatrix_apply]

/-- Symmetry of `eucHessianMatrix f x` for any $C^2$ function $f$ at $x$. -/
theorem eucHessianMatrix_isHermitian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    (eucHessianMatrix f x).IsHermitian := by
  rw [eucHessianMatrix_eq_hessianMatrix hf]
  exact TauCeti.PDE.hessianMatrix_isSymm hf

/-- Local Laplace covariance matrix $\Sigma = -[\nabla^2 \log \pi(\mu)]^{-1}$ at a mode $\mu$ of
the target density $\pi$. -/
def modeCovariance (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (-(eucHessianMatrix (fun x ↦ Real.log (π x)) μ))⁻¹

/-- Definitional unfolding of `modeCovariance`. -/
theorem modeCovariance_def (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    modeCovariance π μ = (-(eucHessianMatrix (fun x ↦ Real.log (π x)) μ))⁻¹ := by rfl

/-- On an open domain $\Omega$ with $\mu \in \Omega$, $Z_\pi > 0$, and $C^2$ potential $V$ near
$\mu$, the negative Hessian of $\log \pi$ at $\mu$ equals the Hessian of $V$:
$-\nabla^2 \log \pi(\mu) = \nabla^2 V(\mu)$. -/
theorem neg_eucHessianMatrix_log_gibbsDensity {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω) (hZ : 0 < gibbsPartitionFunction Ω V) :
    -(eucHessianMatrix (fun x ↦ Real.log (gibbsDensity Ω V x)) μ) =
      eucHessianMatrix V μ := by
  have hlog : ∀ y ∈ Ω, (fun x ↦ Real.log (gibbsDensity Ω V x)) =ᶠ[𝓝 y]
      fun x ↦ -V x - Real.log (gibbsPartitionFunction Ω V) := fun y hy ↦ by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    rw [gibbsDensity_of_mem hz, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ext i j
  simp only [Matrix.neg_apply, eucHessianMatrix_apply, ProbabilityTheory.eucHessian_apply]
  have hj : ProbabilityTheory.eucPartial j (fun x ↦ Real.log (gibbsDensity Ω V x)) =ᶠ[𝓝 μ]
      -(ProbabilityTheory.eucPartial j V) := by
    filter_upwards [hΩ.mem_nhds hμ] with y hy
    rw [ProbabilityTheory.eucPartial_apply, (hlog y hy).fderiv_eq]
    have hfun : (fun x ↦ -V x - Real.log (gibbsPartitionFunction Ω V)) =
        fun x ↦ (-V) x - Real.log (gibbsPartitionFunction Ω V) := rfl
    rw [hfun, fderiv_sub_const, fderiv_neg]
    rfl
  rw [ProbabilityTheory.eucPartial_apply, hj.fderiv_eq, fderiv_neg,
    neg_apply, neg_neg, ProbabilityTheory.eucPartial_apply]

/-- For a normalized Gibbs density $\pi \propto \exp(-V)$ on an open domain $\Omega$ with
$Z_\pi > 0$, the Laplace covariance matrix equals the inverse potential Hessian:
$\Sigma = -[\nabla^2 \log \pi(\mu)]^{-1} = (\nabla^2 V(\mu))^{-1}$. -/
theorem modeCovariance_gibbsDensity_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {μ : EuclideanSpace ℝ (Fin d)}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω) (hZ : 0 < gibbsPartitionFunction Ω V) :
    modeCovariance (gibbsDensity Ω V) μ = (eucHessianMatrix V μ)⁻¹ := by
  rw [modeCovariance_def, neg_eucHessianMatrix_log_gibbsDensity hΩ hμ hZ]

end HessianCovariance

/-! ### 3. Mode Information, Mode Weights, and Gaussian Mixture Proposal -/

section ModeProposal

/-- Unnormalized Laplace mode weight $\pi(\mu) |\Sigma|^{1/2}$ at a mode location $\mu$ with local
covariance matrix $S$. -/
def modeRawWeight (π : EuclideanSpace ℝ (Fin d) → ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : ℝ := π μ * Real.sqrt S.det

/-- Definitional unfolding of `modeRawWeight`. -/
theorem modeRawWeight_def (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    modeRawWeight π μ S = π μ * Real.sqrt S.det := by rfl

/-- Pointwise evaluation of `modeRawWeight`. -/
@[simp, grind =]
theorem modeRawWeight_apply (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    modeRawWeight π μ S = π μ * Real.sqrt S.det := by rfl

/-- Nonnegativity of `modeRawWeight` when $\pi(\mu) \ge 0$. -/
theorem modeRawWeight_nonneg {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} (hπ : 0 ≤ π μ) (S : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ modeRawWeight π μ S := by
  rw [modeRawWeight_apply]; exact mul_nonneg hπ (Real.sqrt_nonneg _)

/-- Strict positivity of `modeRawWeight` when $\pi(\mu) > 0$ and $\det S > 0$. -/
theorem modeRawWeight_pos {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hπ : 0 < π μ) (hS : 0 < S.det) : 0 < modeRawWeight π μ S := by
  rw [modeRawWeight_apply]; exact mul_pos hπ (Real.sqrt_pos.mpr hS)

/-- Normalized mode weight
$\widehat{w}_j = \frac{\pi(\mu_j) |\Sigma_j|^{1/2}}{\sum_{k=1}^m \pi(\mu_k) |\Sigma_k|^{1/2}}$
for the $j$-th discovered mode. -/
def modeWeight {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (j : Fin m) : ℝ :=
  modeRawWeight π (μ j) (S j) / ∑ k : Fin m, modeRawWeight π (μ k) (S k)

/-- Definitional unfolding of `modeWeight`. -/
theorem modeWeight_def {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    modeWeight π μ S j =
      modeRawWeight π (μ j) (S j) / ∑ k : Fin m, modeRawWeight π (μ k) (S k) := by rfl

/-- Pointwise evaluation of `modeWeight`. -/
@[simp, grind =]
theorem modeWeight_apply {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) :
    modeWeight π μ S j =
      modeRawWeight π (μ j) (S j) / ∑ k : Fin m, modeRawWeight π (μ k) (S k) := by rfl

/-- Nonnegativity of `modeWeight` when $\pi(\mu_k) \ge 0$ for all $k$. -/
theorem modeWeight_nonneg {m : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} (hπ : ∀ k : Fin m, 0 ≤ π (μ k))
    (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) : 0 ≤ modeWeight π μ S j := by
  rw [modeWeight_apply]
  exact div_nonneg (modeRawWeight_nonneg (hπ j) (S j))
    (Finset.sum_nonneg fun k _ ↦ modeRawWeight_nonneg (hπ k) (S k))

/-- Strict positivity of `modeWeight` when $\pi(\mu_k) > 0$ and $\det \Sigma_k > 0$ for all $k$. -/
theorem modeWeight_pos {m : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hπ : ∀ k : Fin m, 0 < π (μ k)) (hS : ∀ k : Fin m, 0 < (S k).det) (j : Fin m) :
    0 < modeWeight π μ S j := by
  have hj : 0 < modeRawWeight π (μ j) (S j) := modeRawWeight_pos (hπ j) (hS j)
  have hsum : 0 < ∑ k : Fin m, modeRawWeight π (μ k) (S k) :=
    Finset.sum_pos' (fun k _ ↦ le_of_lt (modeRawWeight_pos (hπ k) (hS k)))
      ⟨j, Finset.mem_univ j, hj⟩
  rw [modeWeight_apply]; exact div_pos hj hsum

/-- The normalized mode weights sum to $1$ whenever the sum of raw weights is nonzero. -/
theorem sum_modeWeight_eq_one_of_sum_ne_zero {m : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hsum : ∑ k : Fin m, modeRawWeight π (μ k) (S k) ≠ 0) :
    ∑ j : Fin m, modeWeight π μ S j = 1 := by
  simp only [modeWeight_apply, ← Finset.sum_div]; exact div_self hsum

/-- The normalized mode weights sum to $1$ when $m > 0$ and every mode has positive target density
and positive covariance determinant. -/
theorem sum_modeWeight_eq_one {m : ℕ} [Nonempty (Fin m)] {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin m → EuclideanSpace ℝ (Fin d)} {S : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hπ : ∀ k : Fin m, 0 < π (μ k)) (hS : ∀ k : Fin m, 0 < (S k).det) :
    ∑ j : Fin m, modeWeight π μ S j = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty (Fin m)›
  have hpos : 0 < ∑ k : Fin m, modeRawWeight π (μ k) (S k) :=
    Finset.sum_pos' (fun k _ ↦ le_of_lt (modeRawWeight_pos (hπ k) (hS k)))
      ⟨j₀, Finset.mem_univ j₀, modeRawWeight_pos (hπ j₀) (hS j₀)⟩
  exact sum_modeWeight_eq_one_of_sum_ne_zero hpos.ne'

/-- Collected mode information $I^t = (M^t, S^t, W^t)$ consisting of $m$ mode locations
$\mu_i \in \mathbb{R}^d$, local covariance matrices $\Sigma_i \in \mathbb{R}^{d \times d}$, and
mixture weights $\widehat{w}_i \in \mathbb{R}$. -/
@[ext]
structure ModeInfo (d m : ℕ) where
  /-- Discovered mode locations $M^t = (\mu_1, \dots, \mu_m)$. -/
  modes : Fin m → EuclideanSpace ℝ (Fin d)
  /-- Mode covariance matrices $S^t = (\Sigma_1, \dots, \Sigma_m)$. -/
  covs : Fin m → Matrix (Fin d) (Fin d) ℝ
  /-- Mode mixture weights $W^t = (\widehat{w}_1, \dots, \widehat{w}_m)$. -/
  weights : Fin m → ℝ

/-- Canonical mode information package $I = (M, S, W)$ with weights computed via `modeWeight`. -/
def canonicalModeInfo {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    ModeInfo d m := ⟨μ, S, modeWeight π μ S⟩

/-- Definitional unfolding of `canonicalModeInfo`. -/
theorem canonicalModeInfo_def {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    canonicalModeInfo π μ S = ⟨μ, S, modeWeight π μ S⟩ := by rfl

/-- Modes field of `canonicalModeInfo`. -/
@[simp, grind =]
theorem canonicalModeInfo_modes {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (canonicalModeInfo π μ S).modes = μ := by rfl

/-- Covariance matrices field of `canonicalModeInfo`. -/
@[simp, grind =]
theorem canonicalModeInfo_covs {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (canonicalModeInfo π μ S).covs = S := by rfl

/-- Mixture weights field of `canonicalModeInfo`. -/
@[simp, grind =]
theorem canonicalModeInfo_weights {m : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (canonicalModeInfo π μ S).weights = modeWeight π μ S := by rfl

/-- Compatibility definition for a finite real-weighted sum of multivariate Gaussian densities
(formerly `TauCeti.Probability.weightedGaussianMixtureReal` in
`PaperLib.Statistics.GaussianMixtureMode.Defs`). -/
def TauCeti.Probability.weightedGaussianMixtureReal {m : ℕ} (w : Fin m → ℝ)
    (μ : Fin m → EuclideanSpace ℝ (Fin d)) (S : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, w i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x

private theorem contDiff_multivariateGaussianPDFReal_aux {n : WithTop ℕ∞}
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ n (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hsub : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ :=
    contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin d) ↦ S⁻¹.toEuclideanLin (x - μ) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff.comp hsub
  exact contDiff_const.mul ((hsub.inner ℝ hlin).neg.div_const 2).exp

/-- The Gaussian mixture proposal density
$\hat{\rho}(x; I) = \sum_{i=1}^m \widehat{w}_i \mathcal{N}(x; \mu_i, \Sigma_i)$ constructed from
mode information $I = (M, S, W)$, expressed on `TauCeti.Probability.weightedGaussianMixtureReal`. -/
def gaussianMixtureProposal {m : ℕ} (I : ModeInfo d m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.weightedGaussianMixtureReal I.weights I.modes I.covs x

/-- Definitional unfolding of `gaussianMixtureProposal`. -/
theorem gaussianMixtureProposal_def {m : ℕ} (I : ModeInfo d m) :
    gaussianMixtureProposal I =
      TauCeti.Probability.weightedGaussianMixtureReal I.weights I.modes I.covs := by rfl

/-- Pointwise evaluation of `gaussianMixtureProposal`. -/
@[simp, grind =]
theorem gaussianMixtureProposal_apply {m : ℕ} (I : ModeInfo d m) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMixtureProposal I x =
      ∑ i : Fin m, I.weights i *
        TauCeti.Probability.multivariateGaussianPDFReal (I.modes i) (I.covs i) x := by
  rw [gaussianMixtureProposal_def]; rfl

/-- Evaluation of `gaussianMixtureProposal` on `canonicalModeInfo`. -/
theorem gaussianMixtureProposal_canonicalModeInfo_apply {m : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMixtureProposal (canonicalModeInfo π μ S) x =
      ∑ i : Fin m, modeWeight π μ S i *
        TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x := by
  rw [gaussianMixtureProposal_apply, canonicalModeInfo_modes, canonicalModeInfo_covs,
    canonicalModeInfo_weights]

/-- Smoothness of `gaussianMixtureProposal`. -/
theorem contDiff_gaussianMixtureProposal {m : ℕ} (I : ModeInfo d m) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianMixtureProposal I) := by
  have heq : gaussianMixtureProposal I = fun x ↦
      ∑ i : Fin m, I.weights i *
        TauCeti.Probability.multivariateGaussianPDFReal (I.modes i) (I.covs i) x := by
    ext x; exact gaussianMixtureProposal_apply I x
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_multivariateGaussianPDFReal_aux (I.modes i) (I.covs i))

/-- Nonnegativity of `gaussianMixtureProposal` when all mode weights are nonnegative. -/
theorem gaussianMixtureProposal_nonneg {m : ℕ} {I : ModeInfo d m}
    (hw : ∀ i : Fin m, 0 ≤ I.weights i) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianMixtureProposal I x := by
  rw [gaussianMixtureProposal_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (I.modes i) (I.covs i) x)

/-- Strict positivity of `gaussianMixtureProposal` when $m > 0$, all weights are positive, and all
covariance determinants are positive. -/
theorem gaussianMixtureProposal_pos {m : ℕ} [Nonempty (Fin m)] {I : ModeInfo d m}
    (hw : ∀ i : Fin m, 0 < I.weights i) (hS : ∀ i : Fin m, 0 < (I.covs i).det)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gaussianMixtureProposal I x := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  rw [gaussianMixtureProposal_apply]
  refine Finset.sum_pos' (fun i _ ↦ le_of_lt (mul_pos (hw i)
    (TauCeti.Probability.multivariateGaussianPDFReal_pos (hS i) (I.modes i) x)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀)
      (TauCeti.Probability.multivariateGaussianPDFReal_pos (hS i₀) (I.modes i₀) x)⟩

/-- Exact determinant cancellation in the $i$-th Gaussian mixture component
$\widehat{w}_i \mathcal{N}(x; \mu_i, \Sigma_i)$: the factor $|\Sigma_i|^{1/2}$ in the Laplace
weight $\widehat{w}_i$ cancels $|\Sigma_i|^{-1/2}$ in the multivariate Gaussian density. -/
theorem modeWeight_mul_multivariateGaussianPDFReal_eq {m : ℕ}
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin m → Matrix (Fin d) (Fin d) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (hS : 0 < (S i).det) :
    modeWeight π μ S i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x =
      (π (μ i) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ∑ k : Fin m, modeRawWeight π (μ k) (S k))) *
        Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) := by
  rw [modeWeight_apply, modeRawWeight_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hdet_cancel : Real.sqrt (S i).det * (S i).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hS]; norm_num
  have h2pi : (2 * Real.pi) ^ (-(d : ℝ) / 2) = ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  rw [h2pi]
  calc
    (π (μ i) * Real.sqrt (S i).det / ∑ k : Fin m, modeRawWeight π (μ k) (S k)) *
        (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * (S i).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2))
      = (π (μ i) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ∑ k : Fin m, modeRawWeight π (μ k) (S k))) *
          (Real.sqrt (S i).det * (S i).det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) := by ring
    _ = (π (μ i) / ((2 * Real.pi) ^ ((d : ℝ) / 2) * ∑ k : Fin m, modeRawWeight π (μ k) (S k))) *
          Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) := by
      rw [hdet_cancel, mul_one]

end ModeProposal

/-! ### 4. Metropolis–Hastings Acceptance Rate, Transition Operator, and Symmetric Rate -/

section MetropolisHastings

/-- Metropolis–Hastings acceptance rate
$A(x, y) = \min\left(1, \frac{\hat{\rho}(y) \pi(x)}{\hat{\rho}(x) \pi(y)}\right)$ for proposing
state $x$ from current state $y$ under independent proposal density $\hat{\rho}$ and target
density $\pi$, defined directly on canonical `ProbabilityTheory.mhAcceptProb` (defaulting to $1$ on
zero forward flux $\hat{\rho}(x)\pi(y) = 0$). -/
def mhAcceptanceRate (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ProbabilityTheory.mhAcceptProb
    (fun z ↦ ENNReal.ofReal (π z))
    (fun _ z ↦ ENNReal.ofReal (ρHat z)) y x).toReal

/-- Definitional unfolding of `mhAcceptanceRate` onto `ProbabilityTheory.mhAcceptProb`. -/
theorem mhAcceptanceRate_def (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mhAcceptanceRate π ρHat x y =
      (ProbabilityTheory.mhAcceptProb
        (fun z ↦ ENNReal.ofReal (π z))
        (fun _ z ↦ ENNReal.ofReal (ρHat z)) y x).toReal := by rfl

/-- Pointwise evaluation of `mhAcceptanceRate` for nonnegative target and proposal densities via
`ProbabilityTheory.mhAcceptProb_ofReal_toReal`. -/
theorem mhAcceptanceRate_eq_ite {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hρx : 0 ≤ ρHat x) (hρy : 0 ≤ ρHat y) :
    mhAcceptanceRate π ρHat x y =
      if ρHat x * π y = 0 then 1 else min 1 ((ρHat y * π x) / (ρHat x * π y)) := by
  rw [mhAcceptanceRate_def, ProbabilityTheory.mhAcceptProb_ofReal_toReal hπy hπx hρx hρy,
    mul_comm (π y) (ρHat x), mul_comm (π x) (ρHat y)]

/-- When the forward flux $\hat{\rho}(x)\pi(y) = 0$ vanishes on nonnegative densities,
`mhAcceptanceRate` equals $1$. -/
theorem mhAcceptanceRate_of_mul_eq_zero {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hρx : 0 ≤ ρHat x) (hρy : 0 ≤ ρHat y) (h0 : ρHat x * π y = 0) :
    mhAcceptanceRate π ρHat x y = 1 := by
  rw [mhAcceptanceRate_eq_ite hπx hπy hρx hρy, ite_eq_left h0]

/-- When $\hat{\rho}(x)\pi(y) \ne 0$ on nonnegative densities, `mhAcceptanceRate` equals
$\min\left(1, \frac{\hat{\rho}(y)\pi(x)}{\hat{\rho}(x)\pi(y)}\right)$. -/
theorem mhAcceptanceRate_eq_min {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hρx : 0 ≤ ρHat x) (hρy : 0 ≤ ρHat y) (hne : ρHat x * π y ≠ 0) :
    mhAcceptanceRate π ρHat x y = min 1 ((ρHat y * π x) / (ρHat x * π y)) := by
  rw [mhAcceptanceRate_eq_ite hπx hπy hρx hρy, ite_eq_right hne]

/-- The Metropolis–Hastings acceptance rate is bounded above by $1$. -/
theorem mhAcceptanceRate_le_one (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : mhAcceptanceRate π ρHat x y ≤ 1 := by
  rw [mhAcceptanceRate_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((ProbabilityTheory.mhAcceptProb_le_one _ _ y x).trans_eq ENNReal.ofReal_one.symm)

/-- The Metropolis–Hastings acceptance rate is always nonnegative. -/
theorem mhAcceptanceRate_nonneg (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ mhAcceptanceRate π ρHat x y :=
  ENNReal.toReal_nonneg

/-- At $x = y$, the Metropolis–Hastings acceptance rate equals $1$. -/
theorem mhAcceptanceRate_self (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mhAcceptanceRate π ρHat x x = 1 := by
  have h1 := ProbabilityTheory.mhAcceptProb_self
    (π := fun z ↦ ENNReal.ofReal (π z)) (q := fun _ z ↦ ENNReal.ofReal (ρHat z)) (θ := x)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [mhAcceptanceRate_def, h1, ENNReal.toReal_one]

/-- Independent Gaussian-mixture proposal Markov kernel on $\Omega$ built on
`ProbabilityTheory.proposalDensityKernel`. -/
def mhProposalKernel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.proposalDensityKernel (volume.restrict Ω)
    (fun _ z ↦ ENNReal.ofReal (ρHat z))

/-- Definitional unfolding of `mhProposalKernel`. -/
theorem mhProposalKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    mhProposalKernel Ω ρHat =
      ProbabilityTheory.proposalDensityKernel (volume.restrict Ω)
        (fun _ z ↦ ENNReal.ofReal (ρHat z)) := by rfl

/-- When $\hat{\rho}$ is a measurable probability density on $\Omega$, `mhProposalKernel Ω ρHat`
is a Markov kernel. -/
theorem isMarkovKernel_mhProposalKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρHat : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hρ_meas : Measurable ρHat) (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s)
    (hρ_int : IntegrableOn ρHat Ω volume) (hρ_mass : ∫ s in Ω, ρHat s ∂volume = 1) :
    ProbabilityTheory.IsMarkovKernel (mhProposalKernel Ω ρHat) := by
  have hq_meas : Measurable (Function.uncurry fun (_ z : EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (ρHat z)) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd)
  have hprob : ∀ _ : EuclideanSpace ℝ (Fin d),
      ∫⁻ s, ENNReal.ofReal (ρHat s) ∂(volume.restrict Ω) = 1 := fun _ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_restrict_of_forall_mem hΩ hρ),
      hρ_mass, ENNReal.ofReal_one]
  exact ProbabilityTheory.isMarkovKernel_proposalDensityKernel (volume.restrict Ω) hq_meas hprob

/-- Canonical Metropolis–Hastings transition kernel on $\Omega$ with target density $\pi$ and
independent proposal density $\hat{\rho}$, built directly on `ProbabilityTheory.mhKernel`. -/
def mhTransitionKernel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.mhKernel (volume.restrict Ω)
    (fun z ↦ ENNReal.ofReal (π z))
    (fun _ z ↦ ENNReal.ofReal (ρHat z))

/-- Definitional unfolding of `mhTransitionKernel` onto `ProbabilityTheory.mhKernel`. -/
theorem mhTransitionKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    mhTransitionKernel Ω π ρHat =
      ProbabilityTheory.mhKernel (volume.restrict Ω)
        (fun z ↦ ENNReal.ofReal (π z))
        (fun _ z ↦ ENNReal.ofReal (ρHat z)) := by rfl

/-- When $\pi$ is measurable and $\hat{\rho}$ is a measurable probability density on $\Omega$,
`mhTransitionKernel Ω π ρHat` is a Markov kernel. -/
theorem isMarkovKernel_mhTransitionKernel {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat) (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s)
    (hρ_int : IntegrableOn ρHat Ω volume) (hρ_mass : ∫ s in Ω, ρHat s ∂volume = 1) :
    ProbabilityTheory.IsMarkovKernel (mhTransitionKernel Ω π ρHat) := by
  have hq_meas : Measurable (Function.uncurry fun (_ z : EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (ρHat z)) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd)
  have hprob : ∀ _ : EuclideanSpace ℝ (Fin d),
      ∫⁻ s, ENNReal.ofReal (ρHat s) ∂(volume.restrict Ω) = 1 := fun _ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_restrict_of_forall_mem hΩ hρ),
      hρ_mass, ENNReal.ofReal_one]
  exact ProbabilityTheory.isMarkovKernel_mhKernel (volume.restrict Ω)
    (ENNReal.measurable_ofReal.comp hπ_meas) hq_meas hprob

/-- Reversibility (measure-level detailed balance) of `mhTransitionKernel Ω π ρHat` with respect to
`(volume.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (π z))`. -/
theorem isReversible_mhTransitionKernel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat) :
    (mhTransitionKernel Ω π ρHat).IsReversible
      ((volume.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (π z))) := by
  have hq_meas : Measurable (Function.uncurry fun (_ z : EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (ρHat z)) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd)
  exact ProbabilityTheory.isReversible_mhKernel (volume.restrict Ω)
    (ENNReal.measurable_ofReal.comp hπ_meas) hq_meas
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Reversibility of `mhTransitionKernel Ω (gibbsDensity Ω V) ρHat` with respect to canonical
`ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V`. -/
theorem isReversible_mhTransitionKernel_gibbs {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {V ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_meas : Measurable V) (hρ_meas : Measurable ρHat) :
    (mhTransitionKernel Ω (gibbsDensity Ω V) ρHat).IsReversible
      (ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V) := by
  have hπ_meas : Measurable (gibbsDensity Ω V) := by
    rw [gibbsDensity_def]
    exact Measurable.indicator
      ((hV_meas.neg.exp).div_const (gibbsPartitionFunction Ω V)) hΩ
  have hwd : (volume.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (gibbsDensity Ω V z)) =
      ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    refine withDensity_congr_ae (ae_restrict_of_forall_mem hΩ fun z hz ↦ ?_)
    dsimp only
    rw [gibbsDensity_eq_gibbsDensity_of_mem hz, ProbabilityTheory.gibbsDensity_def]
  rw [← hwd]
  exact isReversible_mhTransitionKernel Ω hπ_meas hρ_meas

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of
`ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V` under
`mhTransitionKernel Ω (gibbsDensity Ω V) ρHat`. -/
theorem invariant_mhTransitionKernel_gibbs {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {V ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_meas : Measurable V) (hρ_meas : Measurable ρHat) (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s)
    (hρ_int : IntegrableOn ρHat Ω volume) (hρ_mass : ∫ s in Ω, ρHat s ∂volume = 1) :
    (mhTransitionKernel Ω (gibbsDensity Ω V) ρHat).Invariant
      (ProbabilityTheory.gibbsPosterior (volume.restrict Ω) V) := by
  have hπ_meas : Measurable (gibbsDensity Ω V) := by
    rw [gibbsDensity_def]
    exact Measurable.indicator
      ((hV_meas.neg.exp).div_const (gibbsPartitionFunction Ω V)) hΩ
  have : ProbabilityTheory.IsMarkovKernel (mhTransitionKernel Ω (gibbsDensity Ω V) ρHat) :=
    isMarkovKernel_mhTransitionKernel hΩ hπ_meas hρ_meas hρ hρ_int hρ_mass
  exact (isReversible_mhTransitionKernel_gibbs hΩ hV_meas hρ_meas).invariant

/-- Metropolis–Hastings rejection probability
$1 - \int_\Omega \hat{\rho}(s) A(s, y)\,ds$ at current state $y$, defined on canonical
`ProbabilityTheory.acceptRejectRejectionProb`. -/
def mhRejectionProb (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ProbabilityTheory.acceptRejectRejectionProb (mhProposalKernel Ω ρHat)
    (ProbabilityTheory.mhAcceptProb
      (fun z ↦ ENNReal.ofReal (π z))
      (fun _ z ↦ ENNReal.ofReal (ρHat z))) y).toReal

/-- Definitional unfolding of `mhRejectionProb` onto
`ProbabilityTheory.acceptRejectRejectionProb`. -/
theorem mhRejectionProb_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mhRejectionProb Ω π ρHat y =
      (ProbabilityTheory.acceptRejectRejectionProb (mhProposalKernel Ω ρHat)
        (ProbabilityTheory.mhAcceptProb
          (fun z ↦ ENNReal.ofReal (π z))
          (fun _ z ↦ ENNReal.ofReal (ρHat z))) y).toReal := by rfl

/-- The Metropolis–Hastings rejection probability is always nonnegative. -/
theorem mhRejectionProb_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mhRejectionProb Ω π ρHat y :=
  ENNReal.toReal_nonneg

private lemma integrableOn_proposal_mul_mhAcceptanceRate {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω)
    (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat)
    (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s) (hρ_int : IntegrableOn ρHat Ω volume)
    (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s ↦ ρHat s * mhAcceptanceRate π ρHat s y) Ω volume := by
  have hα_meas : Measurable (Function.uncurry
      (ProbabilityTheory.mhAcceptProb (fun z ↦ ENNReal.ofReal (π z))
        (fun _ z ↦ ENNReal.ofReal (ρHat z)))) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ_meas)
      (ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd))
  have hA_meas : Measurable (fun s ↦ mhAcceptanceRate π ρHat s y) :=
    (hα_meas.of_uncurry_left).ennreal_toReal
  refine hρ_int.norm.mono' (hρ_meas.mul hA_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_forall_mem hΩ hρ] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs,
    abs_of_nonneg (mhAcceptanceRate_nonneg π ρHat s y), Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs (mhAcceptanceRate_le_one π ρHat s y)

/-- Explicit integral formula
`mhRejectionProb Ω π ρHat y = 1 - ∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume`
when $\pi$ is measurable and $\hat{\rho}$ is a measurable probability density on $\Omega$. -/
theorem mhRejectionProb_eq_one_sub_integral {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hΩ : MeasurableSet Ω) (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat)
    (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s) (hρ_int : IntegrableOn ρHat Ω volume)
    (hρ_mass : ∫ s in Ω, ρHat s ∂volume = 1) :
    mhRejectionProb Ω π ρHat y =
      1 - ∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (π z)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun _ z ↦ ENNReal.ofReal (ρHat z)
  let α := ProbabilityTheory.mhAcceptProb p q
  have : ProbabilityTheory.IsMarkovKernel (mhProposalKernel Ω ρHat) :=
    isMarkovKernel_mhProposalKernel hΩ hρ_meas hρ hρ_int hρ_mass
  have hα_meas : Measurable (Function.uncurry α) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ_meas)
      (ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd))
  have hq_meas : Measurable (Function.uncurry q) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd)
  have hacc_int := integrableOn_proposal_mul_mhAcceptanceRate hΩ hπ_meas hρ_meas hρ hρ_int y
  have hacc_nn : 0 ≤ᵐ[volume.restrict Ω] fun s ↦ ρHat s * mhAcceptanceRate π ρHat s y :=
    ae_restrict_of_forall_mem hΩ fun s hs ↦
      mul_nonneg (hρ s hs) (mhAcceptanceRate_nonneg π ρHat s y)
  have hI_le : ∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume ≤ 1 := by
    rw [← hρ_mass]
    refine setIntegral_mono_on hacc_int hρ_int hΩ fun s hs ↦ ?_
    exact mul_le_of_le_one_right (hρ s hs) (mhAcceptanceRate_le_one π ρHat s y)
  have hlint : ∫⁻ s, α y s ∂(mhProposalKernel Ω ρHat y) =
      ENNReal.ofReal (∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume) := by
    rw [mhProposalKernel_def, ProbabilityTheory.proposalDensityKernel_apply _ hq_meas y]
    dsimp only [q]
    have hρ_ofReal : Measurable (fun z ↦ ENNReal.ofReal (ρHat z)) :=
      ENNReal.measurable_ofReal.comp hρ_meas
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ_ofReal hα_meas.of_uncurry_left]
    rw [ofReal_integral_eq_lintegral_ofReal hacc_int hacc_nn]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem hΩ fun s hs ↦ ?_)
    have hα_top : α y s ≠ ⊤ := ProbabilityTheory.mhAcceptProb_ne_top p q y s
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_toReal hα_top, ← ENNReal.ofReal_mul (hρ s hs)]; rfl
  have hle_one : ∫⁻ s, α y s ∂(mhProposalKernel Ω ρHat y) ≤ 1 := by
    rw [hlint, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hI_le
  rw [mhRejectionProb_def, ProbabilityTheory.acceptRejectRejectionProb_eq_one_sub
      (mhProposalKernel Ω ρHat) hα_meas y (ProbabilityTheory.mhAcceptProb_le_one p q y),
    ENNReal.toReal_sub_of_le hle_one ENNReal.one_ne_top, ENNReal.toReal_one, hlint,
    ENNReal.toReal_ofReal (setIntegral_nonneg hΩ fun s hs ↦
      mul_nonneg (hρ s hs) (mhAcceptanceRate_nonneg π ρHat s y))]

/-- When $\hat{\rho}$ is a measurable probability density on $\Omega$ and $\pi$ is measurable, the
Metropolis–Hastings rejection probability lies in $[0, 1]$ and complements the acceptance mass to
$1$. -/
theorem mhRejectionProb_mem_Icc_and_add_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hΩ : MeasurableSet Ω) (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat)
    (hρ : ∀ s ∈ Ω, 0 ≤ ρHat s) (hρ_int : IntegrableOn ρHat Ω volume)
    (hρ_mass : ∫ s in Ω, ρHat s ∂volume = 1) :
    0 ≤ mhRejectionProb Ω π ρHat y ∧ mhRejectionProb Ω π ρHat y ≤ 1 ∧
      (∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume) +
        mhRejectionProb Ω π ρHat y = 1 := by
  have hacc_int := integrableOn_proposal_mul_mhAcceptanceRate hΩ hπ_meas hρ_meas hρ hρ_int y
  have h0 : 0 ≤ ∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume :=
    setIntegral_nonneg hΩ fun s hs ↦
      mul_nonneg (hρ s hs) (mhAcceptanceRate_nonneg π ρHat s y)
  have hle : ∫ s in Ω, ρHat s * mhAcceptanceRate π ρHat s y ∂volume ≤ 1 := by
    rw [← hρ_mass]
    refine setIntegral_mono_on hacc_int hρ_int hΩ fun s hs ↦ ?_
    exact mul_le_of_le_one_right (hρ s hs) (mhAcceptanceRate_le_one π ρHat s y)
  have heq := mhRejectionProb_eq_one_sub_integral hΩ hπ_meas hρ_meas hρ hρ_int hρ_mass (y := y)
  exact ⟨mhRejectionProb_nonneg Ω π ρHat y, by linarith, by linarith⟩

/-- Pointwise evaluation of `mhTransitionKernel` on any measurable set $s \subseteq \mathbb{R}^d$,
identifying its measure with the Lebesgue integral of the off-diagonal acceptance density plus the
`Measure.dirac y` rejection mass. -/
theorem mhTransitionKernel_apply_set {Ω s : Set (EuclideanSpace ℝ (Fin d))}
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hΩ : MeasurableSet Ω) (hs : MeasurableSet s)
    (hπ_meas : Measurable π) (hρ_meas : Measurable ρHat)
    (hρ : ∀ z ∈ Ω, 0 ≤ ρHat z) (hρ_int : IntegrableOn ρHat Ω volume)
    (hρ_mass : ∫ z in Ω, ρHat z ∂volume = 1) :
    (mhTransitionKernel Ω π ρHat y s).toReal =
      (∫ x in Ω ∩ s, ρHat x * mhAcceptanceRate π ρHat x y ∂volume) +
        s.indicator (fun _ ↦ 1) y * mhRejectionProb Ω π ρHat y := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (π z)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun _ z ↦ ENNReal.ofReal (ρHat z)
  let α := ProbabilityTheory.mhAcceptProb p q
  have hq_meas : Measurable (Function.uncurry q) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp measurable_snd)
  have hα_meas : Measurable (Function.uncurry α) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ_meas)
      hq_meas
  have : ProbabilityTheory.IsSFiniteKernel (mhProposalKernel Ω ρHat) :=
    ProbabilityTheory.isSFiniteKernel_proposalDensityKernel (volume.restrict Ω)
      (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have : ProbabilityTheory.IsMarkovKernel (mhProposalKernel Ω ρHat) :=
    isMarkovKernel_mhProposalKernel hΩ hρ_meas hρ hρ_int hρ_mass
  have h1_lt : ∫⁻ x in s, α y x ∂(mhProposalKernel Ω ρHat y) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ x in s, α y x ∂(mhProposalKernel Ω ρHat y)
        ≤ ∫⁻ x, α y x ∂(mhProposalKernel Ω ρHat y) := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(mhProposalKernel Ω ρHat y) :=
          lintegral_mono (ProbabilityTheory.mhAcceptProb_le_one p q y)
      _ = 1 := by simp
  have h2_le : ProbabilityTheory.acceptRejectRejectionProb (mhProposalKernel Ω ρHat) α y ≤ 1 := by
    rw [ProbabilityTheory.acceptRejectRejectionProb_eq_one_sub (mhProposalKernel Ω ρHat)
      hα_meas y (ProbabilityTheory.mhAcceptProb_le_one p q y)]
    exact tsub_le_self
  have h2_lt : s.indicator 1 y *
      ProbabilityTheory.acceptRejectRejectionProb (mhProposalKernel Ω ρHat) α y ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    have hind_le : s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y ≤ 1 := by
      by_cases hy : y ∈ s <;> simp [hy]
    simpa using mul_le_mul' hind_le h2_le
  have hacc_int :
      IntegrableOn (fun x ↦ ρHat x * mhAcceptanceRate π ρHat x y) (Ω ∩ s) volume :=
    (integrableOn_proposal_mul_mhAcceptanceRate hΩ hπ_meas hρ_meas hρ hρ_int y).mono_set
      (Set.inter_subset_left : Ω ∩ s ⊆ Ω)
  have hacc_nn : 0 ≤ᵐ[volume.restrict (Ω ∩ s)] fun x ↦ ρHat x * mhAcceptanceRate π ρHat x y :=
    ae_restrict_of_forall_mem (hΩ.inter hs) fun x hx ↦
      mul_nonneg (hρ x hx.1) (mhAcceptanceRate_nonneg π ρHat x y)
  have hacc_term : (∫⁻ x in s, α y x ∂(mhProposalKernel Ω ρHat y)).toReal =
      ∫ x in Ω ∩ s, ρHat x * mhAcceptanceRate π ρHat x y ∂volume := by
    rw [mhProposalKernel_def, ProbabilityTheory.proposalDensityKernel_apply _ hq_meas y]
    dsimp only [q]
    have hρ_ofReal : Measurable (fun z ↦ ENNReal.ofReal (ρHat z)) :=
      ENNReal.measurable_ofReal.comp hρ_meas
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_ofReal hα_meas.of_uncurry_left hs,
      Measure.restrict_restrict hs, Set.inter_comm s Ω]
    have hcongr : ∫⁻ x in Ω ∩ s, ((fun z ↦ ENNReal.ofReal (ρHat z)) * α y) x ∂volume =
        ∫⁻ x in Ω ∩ s, ENNReal.ofReal (ρHat x * mhAcceptanceRate π ρHat x y) ∂volume := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem (hΩ.inter hs) fun x hx ↦ ?_)
      have hα_top : α y x ≠ ⊤ := ProbabilityTheory.mhAcceptProb_ne_top p q y x
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_toReal hα_top, ← ENNReal.ofReal_mul (hρ x hx.1)]; rfl
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hacc_int hacc_nn, ENNReal.toReal_ofReal
      (setIntegral_nonneg (hΩ.inter hs) fun x hx ↦
        mul_nonneg (hρ x hx.1) (mhAcceptanceRate_nonneg π ρHat x y))]
  have hind_toReal : (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y).toReal =
      s.indicator (fun _ ↦ (1 : ℝ)) y := by
    by_cases hy : y ∈ s <;> simp [hy]
  rw [mhTransitionKernel_def, ProbabilityTheory.mhKernel_def]
  change (ProbabilityTheory.acceptRejectKernel (mhProposalKernel Ω ρHat) α y s).toReal = _
  rw [ProbabilityTheory.acceptRejectKernel_apply' (mhProposalKernel Ω ρHat) hα_meas y hs,
    ← ProbabilityTheory.acceptRejectRejectionProb_apply (mhProposalKernel Ω ρHat) α y,
    ENNReal.toReal_add h1_lt h2_lt, hacc_term, ENNReal.toReal_mul, hind_toReal,
    mhRejectionProb_def]

/-- Pointwise Metropolis–Hastings transition expression
$P(x; y, I) = \hat{\rho}(x) A(x, y) +
\mathbf{1}_{\{x = y\}}(1 - \int_\Omega \hat{\rho}(s) A(s, y)\,ds)$ from Section 2 of
`BDEC.tex`, paired with its measure-theoretic kernel realization `mhTransitionKernel`. -/
def mhTransitionDensity (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρHat x * mhAcceptanceRate π ρHat x y +
    Set.indicator {y} (fun _ ↦ mhRejectionProb Ω π ρHat y) x

/-- Definitional unfolding of `mhTransitionDensity`. -/
theorem mhTransitionDensity_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mhTransitionDensity Ω π ρHat x y =
      ρHat x * mhAcceptanceRate π ρHat x y +
        Set.indicator {y} (fun _ ↦ mhRejectionProb Ω π ρHat y) x := by rfl

/-- Pointwise evaluation of `mhTransitionDensity`. -/
@[simp, grind =]
theorem mhTransitionDensity_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    mhTransitionDensity Ω π ρHat x y =
      ρHat x * mhAcceptanceRate π ρHat x y +
        Set.indicator {y} (fun _ ↦ mhRejectionProb Ω π ρHat y) x := by rfl

/-- Off the diagonal ($x \ne y$), `mhTransitionDensity` reduces to the off-diagonal jump rate
$\hat{\rho}(x) A(x, y)$. -/
theorem mhTransitionDensity_of_ne (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    mhTransitionDensity Ω π ρHat x y = ρHat x * mhAcceptanceRate π ρHat x y := by
  rw [mhTransitionDensity_apply, Set.indicator_of_notMem (by simpa using hxy), add_zero]

/-- On the diagonal ($x = y$), `mhTransitionDensity` includes the rejection term. -/
theorem mhTransitionDensity_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mhTransitionDensity Ω π ρHat y y =
      ρHat y * mhAcceptanceRate π ρHat y y + mhRejectionProb Ω π ρHat y := by
  rw [mhTransitionDensity_apply, Set.indicator_of_mem (Set.mem_singleton y)]

/-- Symmetric continuous-time Metropolis–Hastings exchange rate
$R(x, y) = \min\left(\frac{\hat{\rho}(x)}{\pi(x)}, \frac{\hat{\rho}(y)}{\pi(y)}\right)$. -/
def mhSymmetricRate (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := min (ρHat x / π x) (ρHat y / π y)

/-- Definitional unfolding of `mhSymmetricRate`. -/
theorem mhSymmetricRate_def (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    mhSymmetricRate π ρHat = fun x y ↦ min (ρHat x / π x) (ρHat y / π y) := by rfl

/-- Pointwise evaluation of `mhSymmetricRate`. -/
@[simp, grind =]
theorem mhSymmetricRate_apply (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mhSymmetricRate π ρHat x y = min (ρHat x / π x) (ρHat y / π y) := by rfl

/-- Symmetry of the continuous-time Metropolis–Hastings kernel: $R(x, y) = R(y, x)$. -/
theorem mhSymmetricRate_symm (π ρHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mhSymmetricRate π ρHat x y = mhSymmetricRate π ρHat y x := by
  rw [mhSymmetricRate_apply, mhSymmetricRate_apply, min_comm]

/-- Nonnegativity of `mhSymmetricRate` when $\pi$ and $\hat{\rho}$ are nonnegative at $x$ and
$y$. -/
theorem mhSymmetricRate_nonneg {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hρx : 0 ≤ ρHat x) (hρy : 0 ≤ ρHat y) : 0 ≤ mhSymmetricRate π ρHat x y := by
  rw [mhSymmetricRate_apply]; exact le_min (div_nonneg hρx hπx) (div_nonneg hρy hπy)

/-- Lower bound characterization of `mhSymmetricRate`: if $c \le \hat{\rho}(x)/\pi(x)$ and
$c \le \hat{\rho}(y)/\pi(y)$, then $c \le R(x, y)$. -/
theorem le_mhSymmetricRate {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (c : ℝ)
    (hx : c ≤ ρHat x / π x) (hy : c ≤ ρHat y / π y) : c ≤ mhSymmetricRate π ρHat x y := by
  rw [mhSymmetricRate_apply]; exact le_min hx hy

/-- Exact bridge between the Metropolis–Hastings acceptance rate $A(x, y)$ and the symmetric
continuous-time rate $R(x, y)$:
$\frac{\hat{\rho}(x)}{\pi(x)} A(x, y) = R(x, y)$ whenever $\pi(x), \pi(y), \hat{\rho}(x) > 0$
and $\hat{\rho}(y) \ge 0$. -/
theorem div_mul_mhAcceptanceRate_eq_mhSymmetricRate
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hπx : 0 < π x) (hπy : 0 < π y) (hρx : 0 < ρHat x) (hρy : 0 ≤ ρHat y) :
    (ρHat x / π x) * mhAcceptanceRate π ρHat x y = mhSymmetricRate π ρHat x y := by
  rw [mhAcceptanceRate_eq_min hπx.le hπy.le hρx.le hρy (mul_ne_zero hρx.ne' hπy.ne'),
    mhSymmetricRate_apply, mul_min_of_nonneg _ _ (div_nonneg hρx.le hπx.le), mul_one]
  congr 1
  have hπx_ne : π x ≠ 0 := hπx.ne'
  have hπy_ne : π y ≠ 0 := hπy.ne'
  have hρx_ne : ρHat x ≠ 0 := hρx.ne'
  field_simp

/-- Symmetrized flux representation of the Metropolis–Hastings transition rate:
$\pi(y) \hat{\rho}(x) A(x, y) = \pi(x) \pi(y) R(x, y)$. -/
theorem mul_mhAcceptanceRate_eq_mul_mhSymmetricRate
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hπx : 0 < π x) (hπy : 0 < π y) (hρx : 0 < ρHat x) (hρy : 0 ≤ ρHat y) :
    π y * (ρHat x * mhAcceptanceRate π ρHat x y) = π x * π y * mhSymmetricRate π ρHat x y := by
  rw [← div_mul_mhAcceptanceRate_eq_mhSymmetricRate hπx hπy hρx hρy]
  have hπx_ne : π x ≠ 0 := hπx.ne'
  field_simp

/-- General pointwise flux detailed balance for nonnegative target and proposal densities
(including zero-flux points), derived from `ProbabilityTheory.flux_balance_mhAcceptProb`. -/
theorem flux_balance_mhAcceptanceRate_of_nonneg
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hπx : 0 ≤ π x) (hπy : 0 ≤ π y) (hρx : 0 ≤ ρHat x) (hρy : 0 ≤ ρHat y) :
    π y * (ρHat x * mhAcceptanceRate π ρHat x y) =
      π x * (ρHat y * mhAcceptanceRate π ρHat y x) := by
  have hfb := congrArg ENNReal.toReal <|
    ProbabilityTheory.flux_balance_mhAcceptProb
      (π := fun z ↦ ENNReal.ofReal (π z)) (q := fun _ z ↦ ENNReal.ofReal (ρHat z))
      (θ := y) (θ' := x)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπy, ENNReal.toReal_ofReal hρx,
    ENNReal.toReal_ofReal hπx, ENNReal.toReal_ofReal hρy] at hfb
  rw [mhAcceptanceRate_def, mhAcceptanceRate_def]
  linarith

/-- Pointwise detailed balance for the Metropolis–Hastings acceptance kernel:
$\pi(y) \hat{\rho}(x) A(x, y) = \pi(x) \hat{\rho}(y) A(y, x)$. -/
theorem mhAcceptanceRate_detailed_balance
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hπx : 0 < π x) (hπy : 0 < π y) (hρx : 0 < ρHat x) (hρy : 0 < ρHat y) :
    π y * (ρHat x * mhAcceptanceRate π ρHat x y) =
      π x * (ρHat y * mhAcceptanceRate π ρHat y x) := by
  rw [mul_mhAcceptanceRate_eq_mul_mhSymmetricRate hπx hπy hρx hρy.le,
    mul_mhAcceptanceRate_eq_mul_mhSymmetricRate hπy hπx hρy hρx.le,
    mhSymmetricRate_symm, mul_comm (π x) (π y)]

/-- Pointwise detailed balance for the full Metropolis–Hastings transition expression
$P(x; y, I)$ including the diagonal rejection term:
$\pi(y) P(x; y, I) = \pi(x) P(y; x, I)$. -/
theorem mhTransitionDensity_detailed_balance (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {π ρHat : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hπx : 0 < π x) (hπy : 0 < π y) (hρx : 0 < ρHat x) (hρy : 0 < ρHat y) :
    π y * mhTransitionDensity Ω π ρHat x y = π x * mhTransitionDensity Ω π ρHat y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [mhTransitionDensity_of_ne Ω π ρHat hxy, mhTransitionDensity_of_ne Ω π ρHat (Ne.symm hxy)]
    exact mhAcceptanceRate_detailed_balance hπx hπy hρx hρy

end MetropolisHastings

end Papers.arxiv_2305_05529
