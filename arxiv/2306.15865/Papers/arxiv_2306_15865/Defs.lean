module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v5),
   https://arxiv.org/abs/2306.15865v5, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Problem Setup, Mixing Matrices, Privacy Mechanisms, and Distributed Estimation Algorithms

This module formalizes the foundational definitions, matrix and graph operators, differential
privacy mechanisms, sensitivity notions, and distributed estimation and online learning algorithms
from Marios Papachristou and M. Amin Rahimian, *Differentially Private Distributed Estimation and
Learning* (`arXiv:2306.15865v5`).

## Main declarations

- `Papers.arxiv_2306_15865.toEuclid`, `Papers.arxiv_2306_15865.consensusVec`: canonical bridges
  between `Fin n → ℝ` belief vectors and `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2306_15865.logPartition`, `Papers.arxiv_2306_15865.expFamilyDensity`,
  `Papers.arxiv_2306_15865.statVec`, `Papers.arxiv_2306_15865.centralizedMVUE`,
  `Papers.arxiv_2306_15865.maxAbsStat`: one-parameter exponential family densities, sufficient
  statistic vectors, and the centralized minimum variance unbiased estimator with mean and variance
  identities.
- `Papers.arxiv_2306_15865.IsGraphCompatible`, `Papers.arxiv_2306_15865.spectralBeta`,
  `Papers.arxiv_2306_15865.maxOffDiag`, `Papers.arxiv_2306_15865.maxNeighborWeight`,
  `Papers.arxiv_2306_15865.metropolisHastingsMatrix`,
  `Papers.arxiv_2306_15865.modifiedMHMatrix`: graph-compatible mixing matrices, the second
  largest eigenvalue magnitude $\beta^\star$, and standard and lazy Metropolis--Hastings weights.
- `Papers.arxiv_2306_15865.nonPrivateMVUE`, `Papers.arxiv_2306_15865.nonPrivateOnline`,
  `Papers.arxiv_2306_15865.privateMVUE`, `Papers.arxiv_2306_15865.onlineSignalDP`,
  `Papers.arxiv_2306_15865.onlineNetworkMatrix`,
  `Papers.arxiv_2306_15865.onlineNetworkStepMatrix`,
  `Papers.arxiv_2306_15865.onlineNetworkDP`,
  `Papers.arxiv_2306_15865.nonPrivateOnlineNetwork`: distributed MVUE and online learning update
  rules together with local neighborhood recurrences and closed-form unrollings.
- `Papers.arxiv_2306_15865.signalDPQuery`, `Papers.arxiv_2306_15865.networkDPQuery`,
  `Papers.arxiv_2306_15865.IsUnitSignalDP`, `Papers.arxiv_2306_15865.IsMetricSignalDP`,
  `Papers.arxiv_2306_15865.IsUnitNetworkDP`, `Papers.arxiv_2306_15865.IsMetricNetworkDP`,
  `Papers.arxiv_2306_15865.HasGlobalSensitivity`,
  `Papers.arxiv_2306_15865.smoothSensitivity`,
  `Papers.arxiv_2306_15865.linearizedLogNormalSmoothSensitivity`: Signal DP and Network DP
  mechanisms, Lipschitz global sensitivity, and $\gamma$-smooth sensitivity (including the closed
  form for log-normal sufficient statistics).
- `Papers.arxiv_2306_15865.expectedL2Error`,
  `Papers.arxiv_2306_15865.expectedL2Error_triangle`: expected Euclidean error functional and the
  Total Error / Cost of Privacy / Cost of Decentralization triangle decomposition.
- `Papers.arxiv_2306_15865.rizkUpdate`, `Papers.arxiv_2306_15865.rizkHomomorphicUpdate`,
  `Papers.arxiv_2306_15865.graphHomomorphicNoise`: first-order private consensus updates and
  exact cancellation of graph-homomorphic noise on doubly stochastic matrices.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v5`):

- Section `\label{sec:contribution}` (lines 204--213): `expectedL2Error`,
  `expectedL2Error_triangle`.
- Section `\label{sec:preliminaries}` (`\label{expfam}`, lines 291--303): `logPartition`,
  `expFamilyDensity`, `integral_expFamilyDensity_eq_one`, `statVec`, `centralizedMVUE`,
  `consensusVec`, `maxAbsStat`, `integral_centralizedMVUE`, `variance_centralizedMVUE`.
- Section `\label{sec:model_dynamics}`
  (`\label{alg:non_private_min_var_unbiased_estimation_signal}`, lines 304--350):
  `IsGraphCompatible`,
  `spectralBeta`, `metropolisHastingsMatrix`, `nonPrivateMVUE`, `nonPrivateOnline`.
- Subsection `Definitions and Mechanisms` (`\label{eq:dynamics}`,
  lines 356--379): `generalNonPrivateStep`, `generalNoisyStep`, `signalDPQuery`, `networkDPQuery`,
  `IsUnitSignalDP`, `IsMetricSignalDP`, `IsUnitNetworkDP`, `IsMetricNetworkDP`.
- Section `\label{sec:MVUE}` (`\label{alg:min_var_unbiased_estimation_signal}`,
  lines 385--452): `privateMVUE`, `HasGlobalSensitivity`, `smoothSensitivity`,
  `linearizedLogNormalSmoothSensitivity`, `linearizedLogNormalSmoothSensitivity_eq`.
- Section `\label{sec:online_learning_dp}` (`\label{alg:online_learning_dp_signal}`, lines
  457--548): `onlineSignalDP`,
  `onlineNetworkMatrix`, `onlineNetworkStepMatrix`, `onlineNetworkDP`, `nonPrivateOnlineNetwork`.
- Appendix `\label{app:rizk}` (lines 857--885): `rizkUpdate`, `rizkHomomorphicUpdate`,
  `graphHomomorphicNoise`, `rizkUpdate_graphHomomorphicNoise`.
- Appendix `\label{app:extensions-dynamic}` (`\label{supp:eq:mh_weights}`, lines 890--900):
  `modifiedMHMatrix`, `half_le_modifiedMHMatrix_diag`, `modifiedMHMatrix_offDiag_le_half`,
  `one_div_two_mul_le_modifiedMHMatrix_of_adj`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_15865

open MeasureTheory ProbabilityTheory Matrix SimpleGraph

/-! ### Euclidean Vector Bridges and Consensus Vectors -/

/-- Embeds a coordinate vector `v : Fin n → ℝ` into `EuclideanSpace ℝ (Fin n)`. -/
def toEuclid {n : ℕ} (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v

lemma toEuclid_def {n : ℕ} (v : Fin n → ℝ) : toEuclid v = WithLp.toLp 2 v := by rfl
@[simp] lemma toEuclid_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : toEuclid v i = v i := by rfl
lemma ofLp_toEuclid {n : ℕ} (v : Fin n → ℝ) : (toEuclid v).ofLp = v := by rfl
@[simp] lemma toEuclid_zero {n : ℕ} : toEuclid (0 : Fin n → ℝ) = 0 := by rfl
@[simp] lemma toEuclid_add {n : ℕ} (u v : Fin n → ℝ) :
    toEuclid (u + v) = toEuclid u + toEuclid v := by rfl
@[simp] lemma toEuclid_sub {n : ℕ} (u v : Fin n → ℝ) :
    toEuclid (u - v) = toEuclid u - toEuclid v := by rfl
@[simp] lemma toEuclid_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    toEuclid (c • v) = c • toEuclid v := by rfl

/-- Squared Euclidean norm of `toEuclid v` as the sum of squared coordinates. -/
theorem norm_toEuclid_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖toEuclid v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Euclidean norm of `toEuclid v` as the square root of the sum of squared coordinates. -/
theorem norm_toEuclid {n : ℕ} (v : Fin n → ℝ) :
    ‖toEuclid v‖ = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- The constant consensus vector $c \mathbf{1} \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def consensusVec (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ c)

lemma consensusVec_def (n : ℕ) (c : ℝ) :
    consensusVec n c = WithLp.toLp 2 (fun _ : Fin n ↦ c) := by rfl
lemma consensusVec_eq_toEuclid (n : ℕ) (c : ℝ) :
    consensusVec n c = toEuclid (fun _ : Fin n ↦ c) := by rfl
@[simp] lemma consensusVec_apply (n : ℕ) (c : ℝ) (i : Fin n) : consensusVec n c i = c := by rfl
lemma ofLp_consensusVec (n : ℕ) (c : ℝ) : (consensusVec n c).ofLp = fun _ : Fin n ↦ c := by rfl

/-- Euclidean norm of the constant consensus vector $c \mathbf{1} \in \mathbb{R}^n$. -/
theorem norm_consensusVec (n : ℕ) (c : ℝ) :
    ‖consensusVec n c‖ = Real.sqrt (n : ℝ) * |c| := by
  rw [consensusVec_eq_toEuclid, norm_toEuclid]
  simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

/-! ### One-Parameter Exponential Family and Centralized MVUE -/

/-- Log-partition function $\varkappa(a) = \ln \int_S \tau(s) \exp(a \xi(s))\, d\mu_0(s)$ of a
one-parameter exponential family relative to base measure $\mu_0$. -/
noncomputable def logPartition {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (τ ξ : S → ℝ) (a : ℝ) : ℝ :=
  Real.log (∫ s, τ s * Real.exp (a * ξ s) ∂μ₀)

lemma logPartition_def {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) (τ ξ : S → ℝ) (a : ℝ) :
    logPartition μ₀ τ ξ a = Real.log (∫ s, τ s * Real.exp (a * ξ s) ∂μ₀) := by rfl

/-- Density $\ell(s \mid \theta) = \tau(s) \exp(\alpha(\theta) \xi(s) - \varkappa(\alpha(\theta)))$
of a one-parameter exponential family with natural parameter map $\alpha$ and sufficient statistic
$\xi$. -/
noncomputable def expFamilyDensity {Θ S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (τ ξ : S → ℝ) (α : Θ → ℝ) (θ : Θ) (s : S) : ℝ :=
  τ s * Real.exp (α θ * ξ s - logPartition μ₀ τ ξ (α θ))

lemma expFamilyDensity_def {Θ S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (τ ξ : S → ℝ) (α : Θ → ℝ) (θ : Θ) :
    expFamilyDensity μ₀ τ ξ α θ =
      fun s ↦ τ s * Real.exp (α θ * ξ s - logPartition μ₀ τ ξ (α θ)) := by rfl

@[simp] lemma expFamilyDensity_apply {Θ S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (τ ξ : S → ℝ) (α : Θ → ℝ) (θ : Θ) (s : S) :
    expFamilyDensity μ₀ τ ξ α θ s =
      τ s * Real.exp (α θ * ξ s - logPartition μ₀ τ ξ (α θ)) := by rfl

/-- Nonnegativity of `expFamilyDensity` whenever the base weight $\tau$ is nonnegative. -/
theorem expFamilyDensity_nonneg {Θ S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    {τ : S → ℝ} (hτ : ∀ s, 0 ≤ τ s) (ξ : S → ℝ) (α : Θ → ℝ) (θ : Θ) (s : S) :
    0 ≤ expFamilyDensity μ₀ τ ξ α θ s :=
  mul_nonneg (hτ s) (Real.exp_nonneg _)

/-- Integrability of `expFamilyDensity` from integrability of the unnormalized exponential tilt. -/
theorem integrable_expFamilyDensity {Θ S : Type*} [MeasurableSpace S] {μ₀ : Measure S}
    {τ ξ : S → ℝ} {α : Θ → ℝ} {θ : Θ}
    (hint : Integrable (fun s ↦ τ s * Real.exp (α θ * ξ s)) μ₀) :
    Integrable (expFamilyDensity μ₀ τ ξ α θ) μ₀ := by
  have hrew : expFamilyDensity μ₀ τ ξ α θ =
      fun s ↦ (τ s * Real.exp (α θ * ξ s)) * Real.exp (-logPartition μ₀ τ ξ (α θ)) := by
    ext s; rw [expFamilyDensity_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
  exact hrew ▸ hint.mul_const _

/-- Normalization of `expFamilyDensity` to unit total integral when the partition integral is
strictly positive. -/
theorem integral_expFamilyDensity_eq_one {Θ S : Type*} [MeasurableSpace S] {μ₀ : Measure S}
    {τ ξ : S → ℝ} {α : Θ → ℝ} {θ : Θ}
    (hpos : 0 < ∫ s, τ s * Real.exp (α θ * ξ s) ∂μ₀) :
    ∫ s, expFamilyDensity μ₀ τ ξ α θ s ∂μ₀ = 1 := by
  have hrew : (fun s ↦ expFamilyDensity μ₀ τ ξ α θ s) =
      fun s ↦ (τ s * Real.exp (α θ * ξ s)) * Real.exp (-logPartition μ₀ τ ξ (α θ)) := by
    ext s; rw [expFamilyDensity_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hrew, integral_mul_const, logPartition_def, Real.exp_neg, Real.exp_log hpos,
    mul_inv_cancel₀ hpos.ne']

/-- Vector of sufficient statistics $(\xi(s_1), \dots, \xi(s_n)) \in \mathbb{R}^n$ across $n$
agents. -/
def statVec {S : Type*} {n : ℕ} (ξ : S → ℝ) (s : Fin n → S) : Fin n → ℝ := fun i ↦ ξ (s i)

lemma statVec_def {S : Type*} {n : ℕ} (ξ : S → ℝ) (s : Fin n → S) :
    statVec ξ s = fun i ↦ ξ (s i) := by rfl
@[simp] lemma statVec_apply {S : Type*} {n : ℕ} (ξ : S → ℝ) (s : Fin n → S) (i : Fin n) :
    statVec ξ s i = ξ (s i) := by rfl

/-- Centralized minimum variance unbiased estimator $\hat{m}_\theta = \frac{1}{n} \sum_{i=1}^n
\xi(s_i)$ of the sufficient statistic mean. -/
noncomputable def centralizedMVUE {S : Type*} {n : ℕ} (ξ : S → ℝ) (s : Fin n → S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (s i)

lemma centralizedMVUE_def {S : Type*} {n : ℕ} (ξ : S → ℝ) (s : Fin n → S) :
    centralizedMVUE ξ s = (n : ℝ)⁻¹ * ∑ i : Fin n, ξ (s i) := by rfl

/-- Sum of `statVec` entries in terms of `centralizedMVUE` for $n \ge 1$. -/
theorem sum_statVec_eq_mul_centralizedMVUE {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ)
    (s : Fin n → S) :
    ∑ i : Fin n, statVec ξ s i = (n : ℝ) * centralizedMVUE ξ s := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [centralizedMVUE_def, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]; rfl

/-- Maximum absolute sufficient statistic $M_n = \max_{i \in [n]} |\xi(s_i)|$ across a nonempty
agent set. -/
noncomputable def maxAbsStat {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ) (s : Fin n → S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |ξ (s i)|)

lemma maxAbsStat_def {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ) (s : Fin n → S) :
    maxAbsStat ξ s = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |ξ (s i)|) := by rfl

/-- Every agent's absolute sufficient statistic $|\xi(s_i)|$ is bounded by `maxAbsStat ξ s`. -/
theorem abs_stat_le_maxAbsStat {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ) (s : Fin n → S)
    (i : Fin n) : |ξ (s i)| ≤ maxAbsStat ξ s :=
  Finset.le_sup' (fun j : Fin n ↦ |ξ (s j)|) (Finset.mem_univ i)

/-- `maxAbsStat` is always nonnegative. -/
theorem maxAbsStat_nonneg {S : Type*} {n : ℕ} [NeZero n] (ξ : S → ℝ) (s : Fin n → S) :
    0 ≤ maxAbsStat ξ s :=
  (abs_nonneg _).trans (abs_stat_le_maxAbsStat ξ s ⟨0, NeZero.pos n⟩)

/-- Unbiasedness of `centralizedMVUE` when each agent's sufficient statistic has expectation $m$. -/
theorem integral_centralizedMVUE {Ω S : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (P : Measure Ω) (ξ : S → ℝ) (s : Fin n → Ω → S) {m : ℝ}
    (hint : ∀ i : Fin n, Integrable (fun ω ↦ ξ (s i ω)) P)
    (hmean : ∀ i : Fin n, ∫ ω, ξ (s i ω) ∂P = m) :
    ∫ ω, centralizedMVUE ξ (fun i ↦ s i ω) ∂P = m := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [centralizedMVUE_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp [hmean, hn]

/-- Exact variance $v / n$ of `centralizedMVUE` for pairwise independent sufficient statistics with
common finite variance $v$. -/
theorem variance_centralizedMVUE {Ω S : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : S → ℝ) (s : Fin n → Ω → S) {v : ℝ}
    (hL2 : ∀ i : Fin n, MemLp (fun ω ↦ ξ (s i ω)) 2 P)
    (hindep : Pairwise fun i j : Fin n ↦ (fun ω ↦ ξ (s i ω)) ⟂ᵢ[P] (fun ω ↦ ξ (s j ω)))
    (hvar : ∀ i : Fin n, variance (fun ω ↦ ξ (s i ω)) P = v) :
    variance (fun ω ↦ centralizedMVUE ξ (fun i ↦ s i ω)) P = v / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [centralizedMVUE_def]
  rw [variance_const_mul, variance_fun_sum hL2]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, cov[fun ω ↦ ξ (s i ω), fun ω ↦ ξ (s j ω); P] = v := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hL2 i).aemeasurable, hvar i]
    · exact fun j _ hji ↦ (hindep hji.symm).covariance_eq_zero (hL2 i) (hL2 j)
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

/-! ### Graph Compatibility, Spectral Gap, and Metropolis--Hastings Mixing Matrices -/

/-- A matrix $A \in \mathbb{R}^{n \times n}$ is compatible with a simple graph $G$ if off-diagonal
entries vanish whenever two distinct vertices are not adjacent in $G$. -/
def IsGraphCompatible {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → A i j = 0

lemma isGraphCompatible_def {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGraphCompatible G A = ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → A i j = 0 := by rfl
@[simp] lemma isGraphCompatible_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsGraphCompatible G A ↔ ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → A i j = 0 := by rfl

private lemma mulVec_eq_diag_add_sum_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- Coordinate decomposition of `A *ᵥ x` into self-weight and graph-neighborhood sum when $A$ is
compatible with $G$. -/
theorem mulVec_eq_diag_add_sum_neighborFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (x : Fin n → ℝ) (i : Fin n) :
    (A *ᵥ x) i = A i i * x i + ∑ j ∈ G.neighborFinset i, A i j * x j := by
  rw [mulVec_eq_diag_add_sum_ne]; congr 1; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · exact Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm, Finset.mem_univ j⟩
  · have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hnadj : ¬ G.Adj i j := fun hadj ↦ hnot ((G.mem_neighborFinset i j).mpr hadj)
    rw [hcompat i j hne hnadj, zero_mul]

/-- Spectral parameter $\beta^\star(A) = \max\{\lambda_2(A), |\lambda_n(A)|\}$ for a symmetric
matrix $A \in \mathbb{R}^{n \times n}$ ($n \ge 2$), and $0$ for $n < 2$. -/
noncomputable def spectralBeta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : ℝ :=
  if h : 2 ≤ n then
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    max (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨1, by omega⟩))
      |hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩)|
  else 0

lemma spectralBeta_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    spectralBeta A hA =
      if h : 2 ≤ n then
        let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
        max (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨1, by omega⟩))
          |hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩)|
      else 0 := by rfl

/-- `spectralBeta` is always nonnegative. -/
theorem spectralBeta_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    0 ≤ spectralBeta A hA := by
  rw [spectralBeta_def]; split_ifs
  · exact (abs_nonneg _).trans (le_max_right _ _)
  · exact le_rfl

/-- Every non-principal sorted eigenvalue $\lambda_k(A)$ ($k \ge 1$) of a symmetric matrix has
absolute value bounded by `spectralBeta A hA`. -/
theorem abs_eigenvalues₀_le_spectralBeta {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (k : Fin (Fintype.card (Fin n))) (hk : 1 ≤ k.val) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k| ≤ spectralBeta A hA := by
  have hk_lt : k.val < n := k.isLt.trans_eq (Fintype.card_fin n)
  have hn : 2 ≤ n := by omega
  rw [spectralBeta_def]; simp only [hn, ↓reduceDIte]
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set i₁ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨1, by omega⟩
  set iₙ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩
  have hle_top : hH.eigenvalues₀ k ≤ hH.eigenvalues₀ i₁ :=
    hH.eigenvalues₀_antitone (by simp [i₁, Fin.le_iff_val_le_val, hk])
  have hge_bot : hH.eigenvalues₀ iₙ ≤ hH.eigenvalues₀ k :=
    hH.eigenvalues₀_antitone (by simp [iₙ, Fin.le_iff_val_le_val]; omega)
  rw [abs_le]
  refine ⟨?_, hle_top.trans (le_max_left _ _)⟩
  linarith [neg_abs_le (hH.eigenvalues₀ iₙ),
    le_max_right (hH.eigenvalues₀ i₁) |hH.eigenvalues₀ iₙ|]

/-- For $n \ge 2$, `spectralBeta A hA` equals the maximum of $|\lambda_k(A)|$ over all tail indices
$1 \le k < n$. -/
theorem spectralBeta_eq_sup_tail {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hn : 2 ≤ n) :
    spectralBeta A hA =
      Finset.sup'
        (Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 1 ≤ k.val))
        ⟨Fin.cast (Fintype.card_fin n).symm ⟨1, by omega⟩, by simp⟩
        (fun k ↦ |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k|) := by
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  apply le_antisymm
  · rw [spectralBeta_def]; simp only [hn, ↓reduceDIte]
    refine max_le ?_ ?_
    · exact (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |hH.eigenvalues₀ k|) (by simp))
    · exact Finset.le_sup' (fun k ↦ |hH.eigenvalues₀ k|) (by simp; omega)
  · exact Finset.sup'_le _ _ fun k hk ↦
      abs_eigenvalues₀_le_spectralBeta hA k (Finset.mem_filter.mp hk).2

/-- Every eigenvalue of a symmetric doubly stochastic matrix lies in $[-1, 1]$. -/
theorem abs_eigenvalues_le_one_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (j : Fin n) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j| ≤ 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set v : Fin n → ℝ := (hH.eigenvectorBasis j).ofLp
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n ↦ |v k|)
    Finset.univ_nonempty
  have hv_norm : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hv_pos : 0 < |v i| := by
    by_contra hle; push Not at hle
    have hzero : hH.eigenvectorBasis j = 0 := by
      ext k
      exact abs_eq_zero.mp (le_antisymm ((hi k (Finset.mem_univ k)).trans hle) (abs_nonneg _))
    rw [hzero, norm_zero] at hv_norm; norm_num at hv_norm
  have heig : A *ᵥ v = hH.eigenvalues j • v := hH.mulVec_eigenvectorBasis j
  have hmul : |hH.eigenvalues j| * |v i| ≤ |v i| := by
    calc
      |hH.eigenvalues j| * |v i|
          = |(hH.eigenvalues j • v) i| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(A *ᵥ v) i| := by rw [heig]
      _ = |∑ k : Fin n, A i k * v k| := rfl
      _ ≤ ∑ k : Fin n, |A i k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, A i k * |v k| :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hDS)]
      _ ≤ ∑ k : Fin n, A i k * |v i| :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hi k (Finset.mem_univ k))
              (nonneg_of_mem_doublyStochastic hDS)
      _ = (∑ k : Fin n, A i k) * |v i| := (Finset.sum_mul _ _ _).symm
      _ = |v i| := by rw [sum_row_of_mem_doublyStochastic hDS i, one_mul]
  exact le_of_mul_le_mul_right (hmul.trans_eq (one_mul _).symm) hv_pos

/-- Every sorted eigenvalue `eigenvalues₀ k` of a symmetric doubly stochastic matrix lies in
$[-1, 1]$. -/
theorem abs_eigenvalues₀_le_one_of_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (k : Fin (Fintype.card (Fin n))) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k| ≤ 1 := by
  set hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have heq : hH.eigenvalues₀ k = hH.eigenvalues (e k) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact abs_eigenvalues_le_one_of_mem_doublyStochastic hA hDS (e k)

/-- For any symmetric doubly stochastic matrix $A$, its spectral parameter satisfies
$\beta^\star(A) \le 1$. -/
theorem spectralBeta_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) : spectralBeta A hA ≤ 1 := by
  rw [spectralBeta_def]; split_ifs
  · exact max_le
      ((le_abs_self _).trans (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS _))
      (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS _)
  · norm_num

/-- Maximum off-diagonal entry $a = \max_{i \neq j} a_{ij}$ of $A \in \mathbb{R}^{n \times n}$ for
$n \ge 2$, and $0$ for $n < 2$. -/
noncomputable def maxOffDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 2 ≤ n then
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ A p.1 p.2)
  else 0

lemma maxOffDiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxOffDiag A =
      if h : 2 ≤ n then
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).sup'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ A p.1 p.2)
      else 0 := by rfl

/-- Every off-diagonal entry $A_{ij}$ ($i \neq j$) is bounded above by `maxOffDiag A`. -/
theorem entry_le_maxOffDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    A i j ≤ maxOffDiag A := by
  have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  rw [maxOffDiag_def]; simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin n × Fin n ↦ A p.1 p.2) (b := (i, j)) (by simp [hij])

/-- `maxOffDiag A` is nonnegative whenever $A$ has nonnegative off-diagonal entries. -/
theorem maxOffDiag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, i ≠ j → 0 ≤ A i j) : 0 ≤ maxOffDiag A := by
  by_cases hn : 2 ≤ n
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
    exact (hA i₀ i₁ hne).trans (entry_le_maxOffDiag A hne)
  · rw [maxOffDiag_def]; simp [hn]

/-- Upper bound criterion for `maxOffDiag A`. -/
theorem maxOffDiag_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j : Fin n, i ≠ j → A i j ≤ c) : maxOffDiag A ≤ c := by
  rw [maxOffDiag_def]; split_ifs
  · exact Finset.sup'_le _ _ fun p hp ↦ h p.1 p.2 (Finset.mem_filter.mp hp).2
  · exact hc

/-- Maximum incoming weight $\max_{j \in \mathcal{N}_i} a_{ij}$ from neighbors of node $i$ in $G$,
and $0$ when $i$ is isolated. -/
noncomputable def maxNeighborWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  if h : (G.neighborFinset i).Nonempty then (G.neighborFinset i).sup' h (fun j ↦ A i j) else 0

lemma maxNeighborWeight_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    maxNeighborWeight G A i =
      if h : (G.neighborFinset i).Nonempty then
        (G.neighborFinset i).sup' h (fun j ↦ A i j)
      else 0 := by rfl

/-- Every adjacent weight $A_{ij}$ with $G.\mathrm{Adj}\, i\, j$ is bounded by
`maxNeighborWeight G A i`. -/
theorem neighbor_le_maxNeighborWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    A i j ≤ maxNeighborWeight G A i := by
  have hmem : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
  have hne : (G.neighborFinset i).Nonempty := ⟨j, hmem⟩
  rw [maxNeighborWeight_def]; simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ A i k) hmem

/-- `maxNeighborWeight G A i` is nonnegative when $A$ is nonnegative on neighbors of $i$. -/
theorem maxNeighborWeight_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) (hA : ∀ j ∈ G.neighborFinset i, 0 ≤ A i j) :
    0 ≤ maxNeighborWeight G A i := by
  rw [maxNeighborWeight_def]; split_ifs with h
  · obtain ⟨j, hj⟩ := h; exact (hA j hj).trans (Finset.le_sup' (fun k ↦ A i k) hj)
  · exact le_rfl

/-- `maxNeighborWeight G A i` is bounded above by `maxOffDiag A` when off-diagonal entries of $A$
are nonnegative. -/
theorem maxNeighborWeight_le_maxOffDiag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) (hA : ∀ u v : Fin n, u ≠ v → 0 ≤ A u v) :
    maxNeighborWeight G A i ≤ maxOffDiag A := by
  rw [maxNeighborWeight_def]; split_ifs
  · exact Finset.sup'_le _ _ fun j hj ↦
      entry_le_maxOffDiag A (G.ne_of_adj ((G.mem_neighborFinset i j).mp hj))
  · exact maxOffDiag_nonneg hA

/-- Standard Metropolis--Hastings mixing matrix on an undirected simple graph $G$, with
$a_{ij} = 1 / \max\{\deg(i), \deg(j)\}$ for $\{i, j\} \in E(G)$, $0$ for non-adjacent $i \neq j$,
and $a_{ii} = 1 - \sum_{j \in \mathcal{N}_i} a_{ij}$. -/
noncomputable def metropolisHastingsMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ)
    else if G.Adj i j then 1 / (max (G.degree i) (G.degree j) : ℝ) else 0

lemma metropolisHastingsMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    metropolisHastingsMatrix G =
      Matrix.of fun i j ↦
        if i = j then 1 - ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ)
        else if G.Adj i j then 1 / (max (G.degree i) (G.degree j) : ℝ) else 0 := by rfl

@[simp] lemma metropolisHastingsMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) :
    metropolisHastingsMatrix G i i =
      1 - ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ) := by
  simp [metropolisHastingsMatrix]

lemma metropolisHastingsMatrix_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) :
    metropolisHastingsMatrix G i j = 1 / (max (G.degree i) (G.degree j) : ℝ) := by
  simp [metropolisHastingsMatrix, G.ne_of_adj hadj, hadj]

lemma metropolisHastingsMatrix_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {i j : Fin n} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    metropolisHastingsMatrix G i j = 0 := by
  simp [metropolisHastingsMatrix, hij, hnadj]

/-- Symmetry of `metropolisHastingsMatrix`. -/
theorem isSymm_metropolisHastingsMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (metropolisHastingsMatrix G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, metropolisHastingsMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · have hji : i ≠ j := Ne.symm hij
    by_cases hadj : G.Adj j i
    · have hij_adj : G.Adj i j := hadj.symm
      simp only [hij, hji, hadj, hij_adj, ↓reduceIte]
      rw [max_comm]
    · have hnadj : ¬ G.Adj i j := fun h ↦ hadj h.symm
      simp [hij, hji, hadj, hnadj]

/-- Graph compatibility of `metropolisHastingsMatrix`. -/
theorem isGraphCompatible_metropolisHastingsMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsGraphCompatible G (metropolisHastingsMatrix G) :=
  fun _ _ hij hnadj ↦ metropolisHastingsMatrix_of_not_adj hij hnadj

private lemma sum_inv_max_degree_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ) ≤ 1 := by
  by_cases hne : (G.neighborFinset i).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hdeg_pos : 0 < G.degree i := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨j₀, hj₀⟩
    have hdeg_real : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr hdeg_pos
    calc
      ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ)
          ≤ ∑ _k ∈ G.neighborFinset i, 1 / (G.degree i : ℝ) :=
            Finset.sum_le_sum fun k _ ↦
              one_div_le_one_div_of_le hdeg_real (by exact_mod_cast le_max_left _ _)
      _ = ((G.neighborFinset i).card : ℝ) * (1 / (G.degree i : ℝ)) := by simp
      _ = 1 := by rw [G.card_neighborFinset_eq_degree, mul_one_div, div_self hdeg_real.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact zero_le_one

/-- `metropolisHastingsMatrix G` is doubly stochastic for every simple graph $G$. -/
theorem metropolisHastingsMatrix_mem_doublyStochastic {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : metropolisHastingsMatrix G ∈ doublyStochastic ℝ (Fin n) := by
  have hrow : ∀ i : Fin n, ∑ j : Fin n, metropolisHastingsMatrix G i j = 1 := by
    intro i
    have h1 := mulVec_eq_diag_add_sum_neighborFinset
      (isGraphCompatible_metropolisHastingsMatrix G) 1 i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
    rw [h1, metropolisHastingsMatrix_diag]
    have hsum : ∑ j ∈ G.neighborFinset i, metropolisHastingsMatrix G i j =
        ∑ j ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree j) : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦
        metropolisHastingsMatrix_of_adj ((G.mem_neighborFinset i j).mp hj)
    linarith
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, hrow, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [metropolisHastingsMatrix_diag]; linarith [sum_inv_max_degree_le_one G i]
    · by_cases hadj : G.Adj i j
      · rw [metropolisHastingsMatrix_of_adj hadj]; positivity
      · rw [metropolisHastingsMatrix_of_not_adj hij hadj]
  · simpa [(isSymm_metropolisHastingsMatrix G).apply] using hrow j

/-- Modified (lazy) Metropolis--Hastings matrix on $G$, with
$a_{ij} = \frac{1}{2 \max\{\deg(i), \deg(j)\}}$ for $\{i, j\} \in E(G)$, $0$ for non-adjacent
$i \neq j$, and $a_{ii} = 1 - \sum_{j \in \mathcal{N}_i} a_{ij}$. -/
noncomputable def modifiedMHMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - ∑ k ∈ G.neighborFinset i, 1 / (2 * (max (G.degree i) (G.degree k) : ℝ))
    else if G.Adj i j then 1 / (2 * (max (G.degree i) (G.degree j) : ℝ)) else 0

lemma modifiedMHMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    modifiedMHMatrix G =
      Matrix.of fun i j ↦
        if i = j then 1 - ∑ k ∈ G.neighborFinset i, 1 / (2 * (max (G.degree i) (G.degree k) : ℝ))
        else if G.Adj i j then 1 / (2 * (max (G.degree i) (G.degree j) : ℝ)) else 0 := by rfl

@[simp] lemma modifiedMHMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) :
    modifiedMHMatrix G i i =
      1 - ∑ k ∈ G.neighborFinset i, 1 / (2 * (max (G.degree i) (G.degree k) : ℝ)) := by
  simp [modifiedMHMatrix]

lemma modifiedMHMatrix_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) :
    modifiedMHMatrix G i j = 1 / (2 * (max (G.degree i) (G.degree j) : ℝ)) := by
  simp [modifiedMHMatrix, G.ne_of_adj hadj, hadj]

lemma modifiedMHMatrix_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {i j : Fin n} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    modifiedMHMatrix G i j = 0 := by
  simp [modifiedMHMatrix, hij, hnadj]

/-- `modifiedMHMatrix G` is the lazy average $\frac{1}{2} I + \frac{1}{2} M$ of the identity and
`metropolisHastingsMatrix G`. -/
theorem modifiedMHMatrix_eq_lazy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    modifiedMHMatrix G =
      (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • metropolisHastingsMatrix G := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [modifiedMHMatrix_diag, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      metropolisHastingsMatrix_diag, smul_eq_mul]
    have hsum : ∑ k ∈ G.neighborFinset i, 1 / (2 * (max (G.degree i) (G.degree k) : ℝ)) =
        (1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset i, 1 / (max (G.degree i) (G.degree k) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  · by_cases hadj : G.Adj i j
    · simp [modifiedMHMatrix_of_adj hadj, metropolisHastingsMatrix_of_adj hadj,
        Matrix.one_apply_ne hij]; ring
    · simp [modifiedMHMatrix_of_not_adj hij hadj, metropolisHastingsMatrix_of_not_adj hij hadj,
        Matrix.one_apply_ne hij]

/-- Symmetry of `modifiedMHMatrix`. -/
theorem isSymm_modifiedMHMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (modifiedMHMatrix G).IsSymm := by
  rw [modifiedMHMatrix_eq_lazy]
  exact (Matrix.isSymm_one.smul _).add ((isSymm_metropolisHastingsMatrix G).smul _)

/-- Graph compatibility of `modifiedMHMatrix`. -/
theorem isGraphCompatible_modifiedMHMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : IsGraphCompatible G (modifiedMHMatrix G) :=
  fun _ _ hij hnadj ↦ modifiedMHMatrix_of_not_adj hij hnadj

/-- Every diagonal entry of `modifiedMHMatrix G` is at least $1 / 2$. -/
theorem half_le_modifiedMHMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : (1 / 2 : ℝ) ≤ modifiedMHMatrix G i i := by
  have hnn : 0 ≤ metropolisHastingsMatrix G i i :=
    nonneg_of_mem_doublyStochastic (metropolisHastingsMatrix_mem_doublyStochastic G)
  rw [modifiedMHMatrix_eq_lazy]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  linarith

/-- `modifiedMHMatrix G` is doubly stochastic for every simple graph $G$. -/
theorem modifiedMHMatrix_mem_doublyStochastic {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : modifiedMHMatrix G ∈ doublyStochastic ℝ (Fin n) := by
  rw [modifiedMHMatrix_eq_lazy]
  exact convex_doublyStochastic (one_mem (doublyStochastic ℝ (Fin n)))
    (metropolisHastingsMatrix_mem_doublyStochastic G) (by norm_num) (by norm_num) (by norm_num)

/-- Every off-diagonal entry of `modifiedMHMatrix G` is bounded above by $1 / 2$. -/
theorem modifiedMHMatrix_offDiag_le_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hij : i ≠ j) : modifiedMHMatrix G i j ≤ 1 / 2 := by
  by_cases hadj : G.Adj i j
  · rw [modifiedMHMatrix_of_adj hadj]
    have hdeg : 1 ≤ G.degree i := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hadj⟩
    have hmax : (1 : ℝ) ≤ (max (G.degree i) (G.degree j) : ℝ) := by
      exact_mod_cast hdeg.trans (le_max_left _ _)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [modifiedMHMatrix_of_not_adj hij hadj]; norm_num

/-- Every edge weight of `modifiedMHMatrix G` is bounded below by $1 / (2n)$. -/
theorem one_div_two_mul_le_modifiedMHMatrix_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {i j : Fin n} (hadj : G.Adj i j) :
    1 / (2 * (n : ℝ)) ≤ modifiedMHMatrix G i j := by
  rw [modifiedMHMatrix_of_adj hadj]
  have hdeg_pos : 1 ≤ G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hadj⟩
  have hi_lt : G.degree i < n := by simpa using G.degree_lt_card_verts i
  have hj_lt : G.degree j < n := by simpa using G.degree_lt_card_verts j
  have hmax_pos : (0 : ℝ) < 2 * (max (G.degree i) (G.degree j) : ℝ) := by
    have : 1 ≤ max (G.degree i) (G.degree j) := hdeg_pos.trans (le_max_left _ _)
    positivity
  have hmax_le : 2 * (max (G.degree i) (G.degree j) : ℝ) ≤ 2 * (n : ℝ) := by
    have : max (G.degree i) (G.degree j) ≤ n := max_le hi_lt.le hj_lt.le
    exact_mod_cast Nat.mul_le_mul_left 2 this
  exact one_div_le_one_div_of_le hmax_pos hmax_le

/-! ### Non-Private Distributed Estimation and Online Learning Dynamics -/

/-- Non-private distributed MVUE consensus dynamics: $\mu_0 = \xi(s)$ and $\mu_{t+1} = A \mu_t$. -/
def nonPrivateMVUE {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) : ℕ → Fin n → ℝ
  | 0 => statVec ξ s
  | t + 1 => A *ᵥ nonPrivateMVUE A ξ s t

@[simp] lemma nonPrivateMVUE_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) : nonPrivateMVUE A ξ s 0 = statVec ξ s := by rfl
@[simp] lemma nonPrivateMVUE_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) :
    nonPrivateMVUE A ξ s (t + 1) = A *ᵥ nonPrivateMVUE A ξ s t := by rfl

/-- Coordinate recurrence of `nonPrivateMVUE` split into self-weight and off-diagonal terms. -/
theorem nonPrivateMVUE_succ_apply_ne {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) (i : Fin n) :
    nonPrivateMVUE A ξ s (t + 1) i =
      A i i * nonPrivateMVUE A ξ s t i +
        ∑ j ∈ Finset.univ.erase i, A i j * nonPrivateMVUE A ξ s t j :=
  mulVec_eq_diag_add_sum_ne A _ i

/-- Local neighborhood update rule of `nonPrivateMVUE` on a graph-compatible mixing matrix. -/
theorem nonPrivateMVUE_succ_apply_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) (i : Fin n) :
    nonPrivateMVUE A ξ s (t + 1) i =
      A i i * nonPrivateMVUE A ξ s t i +
        ∑ j ∈ G.neighborFinset i, A i j * nonPrivateMVUE A ξ s t j :=
  mulVec_eq_diag_add_sum_neighborFinset hcompat _ i

/-- Closed-form matrix power representation $\mu_t = A^t \xi(s)$ of `nonPrivateMVUE`. -/
theorem nonPrivateMVUE_eq_pow_mulVec {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (t : ℕ) :
    nonPrivateMVUE A ξ s t = (A ^ t) *ᵥ statVec ξ s := by
  induction t with
  | zero => simp
  | succ t ih => rw [nonPrivateMVUE_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Non-private online learning dynamics: initialized at $\mu_0$, and for round $t + 1 \ge 1$
updated via $\mu_{t+1} = \frac{t}{t+1} A \mu_t + \frac{1}{t+1} \xi(s_{t+1})$. -/
noncomputable def nonPrivateOnline {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => μ₀
  | t + 1 =>
      ((t : ℝ) / ((t : ℝ) + 1)) • (A *ᵥ nonPrivateOnline A ξ s μ₀ t) +
        (1 / ((t : ℝ) + 1)) • statVec ξ (s (t + 1))

@[simp] lemma nonPrivateOnline_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) :
    nonPrivateOnline A ξ s μ₀ 0 = μ₀ := by rfl
@[simp] lemma nonPrivateOnline_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) (t : ℕ) :
    nonPrivateOnline A ξ s μ₀ (t + 1) =
      ((t : ℝ) / ((t : ℝ) + 1)) • (A *ᵥ nonPrivateOnline A ξ s μ₀ t) +
        (1 / ((t : ℝ) + 1)) • statVec ξ (s (t + 1)) := by rfl

/-- Local neighborhood update rule of `nonPrivateOnline` on a graph-compatible mixing matrix. -/
theorem nonPrivateOnline_succ_apply_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    nonPrivateOnline A ξ s μ₀ (t + 1) i =
      ((t : ℝ) / ((t : ℝ) + 1)) *
          (A i i * nonPrivateOnline A ξ s μ₀ t i +
            ∑ j ∈ G.neighborFinset i, A i j * nonPrivateOnline A ξ s μ₀ t j) +
        (1 / ((t : ℝ) + 1)) * ξ (s (t + 1) i) := by
  simp [mulVec_eq_diag_add_sum_neighborFinset hcompat]

private lemma smul_online_recurrence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : ℕ → Fin n → ℝ)
    (hstep : ∀ t : ℕ, v (t + 1) =
      ((t : ℝ) / ((t : ℝ) + 1)) • (A *ᵥ v t) + (1 / ((t : ℝ) + 1)) • u (t + 1))
    (t : ℕ) :
    (t : ℝ) • v t = ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ u (t - τ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_succ, hstep t, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht1,
      mul_one_div_cancel ht1, one_smul, ← Matrix.mulVec_smul, ih, Matrix.mulVec_sum]
    have hshift : (∑ x ∈ Finset.range t, A *ᵥ ((A ^ x) *ᵥ u (t - x))) =
        ∑ x ∈ Finset.range t, (A ^ (x + 1)) *ᵥ u (t + 1 - (x + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.succ_sub_succ_eq_sub]
    rw [hshift, Finset.sum_range_succ']; simp

/-- Closed-form unrolling $\mu_t = \frac{1}{t} \sum_{\tau=0}^{t-1} A^\tau \xi(s_{t-\tau})$ of
`nonPrivateOnline` for $t \ge 1$ (independent of the arbitrary initial belief $\mu_0$). -/
theorem nonPrivateOnline_eq_sum {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    nonPrivateOnline A ξ s μ₀ t =
      (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ statVec ξ (s (t - τ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← smul_online_recurrence A (fun k ↦ statVec ξ (s k)) (nonPrivateOnline A ξ s μ₀)
      (nonPrivateOnline_succ A ξ s μ₀) t, smul_smul, one_div_mul_cancel ht0, one_smul]

/-! ### Signal DP and Network DP Mechanisms and Sensitivities -/

/-- General non-private one-step local update $F(\mu_i) + G(\{\mu_j\}_{j \in \mathcal{N}_i}) +
H(s_i)$. -/
def generalNonPrivateStep {S k : Type*} (F : ℝ → ℝ) (G_map : (k → ℝ) → ℝ) (H : S → ℝ)
    (μ_self : ℝ) (μ_nbr : k → ℝ) (s : S) : ℝ :=
  F μ_self + G_map μ_nbr + H s

lemma generalNonPrivateStep_def {S k : Type*} (F : ℝ → ℝ) (G_map : (k → ℝ) → ℝ) (H : S → ℝ)
    (μ_self : ℝ) (μ_nbr : k → ℝ) (s : S) :
    generalNonPrivateStep F G_map H μ_self μ_nbr s = F μ_self + G_map μ_nbr + H s := by rfl

/-- General noisy one-step local update $F(\nu_i) + (G(\{\nu_j\}_{j \in \mathcal{N}_i}) + H(s_i))
+ d_i$. -/
def generalNoisyStep {S k : Type*} (F : ℝ → ℝ) (G_map : (k → ℝ) → ℝ) (H : S → ℝ)
    (ν_self : ℝ) (ν_nbr : k → ℝ) (s : S) (d : ℝ) : ℝ :=
  F ν_self + (G_map ν_nbr + H s) + d

lemma generalNoisyStep_def {S k : Type*} (F : ℝ → ℝ) (G_map : (k → ℝ) → ℝ) (H : S → ℝ)
    (ν_self : ℝ) (ν_nbr : k → ℝ) (s : S) (d : ℝ) :
    generalNoisyStep F G_map H ν_self ν_nbr s d = F ν_self + (G_map ν_nbr + H s) + d := by rfl

/-- Law of the Signal DP release $\psi_{\mathcal{M}^S}(s) = H(s) + d$ for noise law $\mu_d$. -/
noncomputable def signalDPQuery {S : Type*} (H : S → ℝ) (μ_d : Measure ℝ) (s : S) : Measure ℝ :=
  μ_d.map (H s + ·)

lemma signalDPQuery_def {S : Type*} (H : S → ℝ) (μ_d : Measure ℝ) (s : S) :
    signalDPQuery H μ_d s = μ_d.map (H s + ·) := by rfl

/-- Law of the Network DP release $\psi_{\mathcal{M}^N}(s, \nu_{\mathcal{N}}) = H(s) +
G(\nu_{\mathcal{N}}) + d$ for noise law $\mu_d$. -/
noncomputable def networkDPQuery {S k : Type*} (H : S → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (x : S × (k → ℝ)) : Measure ℝ :=
  μ_d.map (H x.1 + G_map x.2 + ·)

lemma networkDPQuery_def {S k : Type*} (H : S → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (x : S × (k → ℝ)) :
    networkDPQuery H G_map μ_d x = μ_d.map (H x.1 + G_map x.2 + ·) := by rfl

/-- Unit-step $\varepsilon$-Signal DP: for all $s, s' \in \mathbb{R}$ with $|s - s'| \le 1$, the
output laws `signalDPQuery H μ_d s` and `signalDPQuery H μ_d s'` are $(\varepsilon, 0)$-approx
indistinguishable. -/
def IsUnitSignalDP (H : ℝ → ℝ) (μ_d : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ s s' : ℝ, |s - s'| ≤ 1 →
    InformationTheory.IsApproxIndistinguishable ε 0
      (signalDPQuery H μ_d s) (signalDPQuery H μ_d s')

lemma isUnitSignalDP_def (H : ℝ → ℝ) (μ_d : Measure ℝ) (ε : ℝ) :
    IsUnitSignalDP H μ_d ε =
      ∀ s s' : ℝ, |s - s'| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (signalDPQuery H μ_d s) (signalDPQuery H μ_d s') := by rfl
@[simp] lemma isUnitSignalDP_iff {H : ℝ → ℝ} {μ_d : Measure ℝ} {ε : ℝ} :
    IsUnitSignalDP H μ_d ε ↔
      ∀ s s' : ℝ, |s - s'| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (signalDPQuery H μ_d s) (signalDPQuery H μ_d s') := by rfl

/-- Metric $\varepsilon$-Signal DP: for all $s, s' \in \mathbb{R}$, the output laws
`signalDPQuery H μ_d s` and `signalDPQuery H μ_d s'` are $(\varepsilon |s - s'|, 0)$-approx
indistinguishable. -/
def IsMetricSignalDP (H : ℝ → ℝ) (μ_d : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ s s' : ℝ,
    InformationTheory.IsApproxIndistinguishable (ε * |s - s'|) 0
      (signalDPQuery H μ_d s) (signalDPQuery H μ_d s')

lemma isMetricSignalDP_def (H : ℝ → ℝ) (μ_d : Measure ℝ) (ε : ℝ) :
    IsMetricSignalDP H μ_d ε =
      ∀ s s' : ℝ,
        InformationTheory.IsApproxIndistinguishable (ε * |s - s'|) 0
          (signalDPQuery H μ_d s) (signalDPQuery H μ_d s') := by rfl
@[simp] lemma isMetricSignalDP_iff {H : ℝ → ℝ} {μ_d : Measure ℝ} {ε : ℝ} :
    IsMetricSignalDP H μ_d ε ↔
      ∀ s s' : ℝ,
        InformationTheory.IsApproxIndistinguishable (ε * |s - s'|) 0
          (signalDPQuery H μ_d s) (signalDPQuery H μ_d s') := by rfl

/-- Unit-step $\varepsilon$-Network DP with respect to the $\ell_1$ distance on signal and
neighbor-estimate pairs $(s, \nu_{\mathcal{N}})$. -/
def IsUnitNetworkDP {k : Type*} [Fintype k] (H : ℝ → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ x x' : ℝ × (k → ℝ), |x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j| ≤ 1 →
    InformationTheory.IsApproxIndistinguishable ε 0
      (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x')

lemma isUnitNetworkDP_def {k : Type*} [Fintype k] (H : ℝ → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (ε : ℝ) :
    IsUnitNetworkDP H G_map μ_d ε =
      ∀ x x' : ℝ × (k → ℝ), |x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x') := by rfl
@[simp] lemma isUnitNetworkDP_iff {k : Type*} [Fintype k] {H : ℝ → ℝ} {G_map : (k → ℝ) → ℝ}
    {μ_d : Measure ℝ} {ε : ℝ} :
    IsUnitNetworkDP H G_map μ_d ε ↔
      ∀ x x' : ℝ × (k → ℝ), |x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε 0
          (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x') := by rfl

/-- Metric $\varepsilon$-Network DP with respect to the $\ell_1$ distance on signal and
neighbor-estimate pairs $(s, \nu_{\mathcal{N}})$. -/
def IsMetricNetworkDP {k : Type*} [Fintype k] (H : ℝ → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ x x' : ℝ × (k → ℝ),
    InformationTheory.IsApproxIndistinguishable
      (ε * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|)) 0
      (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x')

lemma isMetricNetworkDP_def {k : Type*} [Fintype k] (H : ℝ → ℝ) (G_map : (k → ℝ) → ℝ)
    (μ_d : Measure ℝ) (ε : ℝ) :
    IsMetricNetworkDP H G_map μ_d ε =
      ∀ x x' : ℝ × (k → ℝ),
        InformationTheory.IsApproxIndistinguishable
          (ε * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|)) 0
          (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x') := by rfl
@[simp] lemma isMetricNetworkDP_iff {k : Type*} [Fintype k] {H : ℝ → ℝ} {G_map : (k → ℝ) → ℝ}
    {μ_d : Measure ℝ} {ε : ℝ} :
    IsMetricNetworkDP H G_map μ_d ε ↔
      ∀ x x' : ℝ × (k → ℝ),
        InformationTheory.IsApproxIndistinguishable
          (ε * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|)) 0
          (networkDPQuery H G_map μ_d x) (networkDPQuery H G_map μ_d x') := by rfl

private lemma isApproxIndistinguishable_zero_measure {Y : Type*} [MeasurableSpace Y] (α : ℝ) :
    InformationTheory.IsApproxIndistinguishable α 0 (0 : Measure Y) (0 : Measure Y) := by
  rw [InformationTheory.isApproxIndistinguishable_iff]
  exact ⟨by simp, by simp, fun _ _ ↦ by
    rw [InformationTheory.approxIndistinguishableReal_iff]; simp⟩

private lemma nonneg_of_isApproxIndistinguishable_map_add {α a b : ℝ} {μ : Measure ℝ}
    (hμ : μ ≠ 0)
    (h : InformationTheory.IsApproxIndistinguishable α 0 (μ.map (a + ·)) (μ.map (b + ·))) :
    0 ≤ α := by
  have hm_a : Measurable (a + · : ℝ → ℝ) := measurable_const_add a
  have hm_b : Measurable (b + · : ℝ → ℝ) := measurable_const_add b
  have hfin : μ Set.univ ≠ ⊤ := by
    simpa [Measure.map_apply hm_a MeasurableSet.univ] using h.measure_univ_ne_top_left
  have huniv_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (fun h0 ↦ hμ (Measure.measure_univ_eq_zero.mp h0)) hfin
  have hreal := (h.approxIndistinguishableReal MeasurableSet.univ).le_exp_mul_add_left
  simp only [map_measureReal_apply hm_a MeasurableSet.univ,
    map_measureReal_apply hm_b MeasurableSet.univ, Set.preimage_univ, add_zero] at hreal
  exact Real.exp_le_exp.mp (by simpa using (show 1 ≤ Real.exp α by nlinarith))

/-- Metric $\varepsilon$-Signal DP implies unit-step $\varepsilon$-Signal DP. -/
theorem IsMetricSignalDP.isUnitSignalDP {H : ℝ → ℝ} {μ_d : Measure ℝ} {ε : ℝ}
    (h : IsMetricSignalDP H μ_d ε) : IsUnitSignalDP H μ_d ε := by
  intro s s' hss'
  by_cases h0 : μ_d = 0
  · simp [signalDPQuery_def, h0, isApproxIndistinguishable_zero_measure]
  · have hε : 0 ≤ ε := by
      have h01 := h 0 1
      simp only [zero_sub, abs_neg, abs_one, mul_one, signalDPQuery_def] at h01
      exact nonneg_of_isApproxIndistinguishable_map_add h0 h01
    exact (h s s').mono (by nlinarith [abs_nonneg (s - s')]) le_rfl

/-- Metric $\varepsilon$-Network DP implies unit-step $\varepsilon$-Network DP. -/
theorem IsMetricNetworkDP.isUnitNetworkDP {k : Type*} [Fintype k] {H : ℝ → ℝ}
    {G_map : (k → ℝ) → ℝ} {μ_d : Measure ℝ} {ε : ℝ}
    (h : IsMetricNetworkDP H G_map μ_d ε) : IsUnitNetworkDP H G_map μ_d ε := by
  intro x x' hxx'
  by_cases h0 : μ_d = 0
  · simp [networkDPQuery_def, h0, isApproxIndistinguishable_zero_measure]
  · have hε : 0 ≤ ε := by
      have h01 := h (0, 0) (1, 0)
      simp only [zero_sub, abs_neg, abs_one, Pi.zero_apply, sub_self, abs_zero,
        Finset.sum_const_zero, add_zero, mul_one, networkDPQuery_def] at h01
      exact nonneg_of_isApproxIndistinguishable_map_add h0 h01
    have hnn : 0 ≤ |x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j| :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (h x x').mono (by nlinarith) le_rfl

/-- Global Lipschitz sensitivity $\Delta \ge 0$ of a sufficient statistic $\xi : \mathbb{R} \to
\mathbb{R}$, satisfying $|\xi(s) - \xi(s')| \le \Delta |s - s'|$ for all $s, s' \in \mathbb{R}$. -/
def HasGlobalSensitivity (ξ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ s s' : ℝ, |ξ s - ξ s'| ≤ Δ * |s - s'|

lemma hasGlobalSensitivity_def (ξ : ℝ → ℝ) (Δ : ℝ) :
    HasGlobalSensitivity ξ Δ = (0 ≤ Δ ∧ ∀ s s' : ℝ, |ξ s - ξ s'| ≤ Δ * |s - s'|) := by rfl
@[simp] lemma hasGlobalSensitivity_iff {ξ : ℝ → ℝ} {Δ : ℝ} :
    HasGlobalSensitivity ξ Δ ↔ 0 ≤ Δ ∧ ∀ s s' : ℝ, |ξ s - ξ s'| ≤ Δ * |s - s'| := by rfl

/-- Mean value theorem criterion: if $\xi : \mathbb{R} \to \mathbb{R}$ is differentiable with
$|\xi'(s)| \le \Delta$ everywhere and $\Delta \ge 0$, then `HasGlobalSensitivity ξ Δ` holds. -/
theorem hasGlobalSensitivity_of_abs_deriv_le {ξ : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiff : Differentiable ℝ ξ) (hderiv : ∀ s : ℝ, |deriv ξ s| ≤ Δ) :
    HasGlobalSensitivity ξ Δ :=
  ⟨hΔ, fun s s' ↦ by
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
        (fun x _ ↦ hdiff x) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hderiv x)
        convex_univ (Set.mem_univ s') (Set.mem_univ s)⟩

/-- Centered Laplace noise of scale $\Delta / \varepsilon$ satisfies metric $\varepsilon$-Signal DP
for any query $\xi$ with global sensitivity $\Delta > 0$. -/
theorem isMetricSignalDP_laplaceMeasure {ξ : ℝ → ℝ} {Δ ε : ℝ}
    (hξ : HasGlobalSensitivity ξ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) :
    IsMetricSignalDP ξ (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) ε := by
  intro s s'
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hmap : ∀ u : ℝ,
      (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)).map (u + ·) =
        TauCeti.Probability.laplaceMeasure u (Δ / ε) := fun u ↦ by
    have hfun : (u + · : ℝ → ℝ) = (· + u) := funext fun x ↦ add_comm u x
    rw [hfun, TauCeti.Probability.laplaceMeasure_map_add_const, zero_add]
  rw [signalDPQuery_def, signalDPQuery_def, hmap, hmap]
  refine (InformationTheory.isApproxIndistinguishable_laplaceMeasure hb (ξ s) (ξ s')).mono ?_ le_rfl
  calc
    |ξ s - ξ s'| / (Δ / ε) = (ε / Δ) * |ξ s - ξ s'| := by field_simp [hΔ.ne', hε.ne']
    _ ≤ (ε / Δ) * (Δ * |s - s'|) := mul_le_mul_of_nonneg_left (hξ.2 s s') (div_pos hε hΔ).le
    _ = ε * |s - s'| := by field_simp [hΔ.ne']

/-- Centered Laplace noise of scale $\max\{a, \Delta\} / \varepsilon$ satisfies metric
$\varepsilon$-Network DP whenever $\xi$ has global sensitivity $\Delta$ and $G_{\mathrm{map}}$ is
$a$-Lipschitz in $\ell_1$. -/
theorem isMetricNetworkDP_laplaceMeasure {k : Type*} [Fintype k] {ξ : ℝ → ℝ}
    {G_map : (k → ℝ) → ℝ} {a Δ ε : ℝ} (hξ : HasGlobalSensitivity ξ Δ)
    (hG : ∀ u v : k → ℝ, |G_map u - G_map v| ≤ a * ∑ j : k, |u j - v j|)
    (haΔ : 0 < max a Δ) (hε : 0 < ε) :
    IsMetricNetworkDP ξ G_map (TauCeti.Probability.laplaceMeasure 0 (max a Δ / ε)) ε := by
  intro x x'
  set M := max a Δ
  have hb : 0 < M / ε := div_pos haΔ hε
  have hmap : ∀ u : ℝ,
      (TauCeti.Probability.laplaceMeasure 0 (M / ε)).map (u + ·) =
        TauCeti.Probability.laplaceMeasure u (M / ε) := fun u ↦ by
    have hfun : (u + · : ℝ → ℝ) = (· + u) := funext fun y ↦ add_comm u y
    rw [hfun, TauCeti.Probability.laplaceMeasure_map_add_const, zero_add]
  rw [networkDPQuery_def, networkDPQuery_def, hmap, hmap]
  have hind := InformationTheory.isApproxIndistinguishable_laplaceMeasure hb
    (ξ x.1 + G_map x.2) (ξ x'.1 + G_map x'.2)
  refine hind.mono ?_ le_rfl
  have hdiff : |(ξ x.1 + G_map x.2) - (ξ x'.1 + G_map x'.2)| ≤
      M * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|) := by
    have h1 : |ξ x.1 - ξ x'.1| ≤ M * |x.1 - x'.1| :=
      (hξ.2 x.1 x'.1).trans (mul_le_mul_of_nonneg_right (le_max_right a Δ) (abs_nonneg _))
    have h2 : |G_map x.2 - G_map x'.2| ≤ M * ∑ j : k, |x.2 j - x'.2 j| :=
      (hG x.2 x'.2).trans (mul_le_mul_of_nonneg_right (le_max_left a Δ)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have htri : |(ξ x.1 + G_map x.2) - (ξ x'.1 + G_map x'.2)| ≤
        |ξ x.1 - ξ x'.1| + |G_map x.2 - G_map x'.2| := by
      have : (ξ x.1 + G_map x.2) - (ξ x'.1 + G_map x'.2) =
          (ξ x.1 - ξ x'.1) + (G_map x.2 - G_map x'.2) := by ring
      exact this ▸ abs_add_le _ _
    linarith
  calc
    |(ξ x.1 + G_map x.2) - (ξ x'.1 + G_map x'.2)| / (M / ε)
        = (ε / M) * |(ξ x.1 + G_map x.2) - (ξ x'.1 + G_map x'.2)| := by
          field_simp [haΔ.ne', hε.ne']
    _ ≤ (ε / M) * (M * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|)) :=
        mul_le_mul_of_nonneg_left hdiff (div_pos hε haΔ).le
    _ = ε * (|x.1 - x'.1| + ∑ j : k, |x.2 j - x'.2 j|) := by field_simp [haΔ.ne']

/-- Nissim--Raskhodnikova--Smith $\gamma$-smooth sensitivity
$S^*_{\xi, \gamma}(s) = \sup_{k > 0,\, |s' - s| = k} e^{-\gamma k} |\xi(s') - \xi(s)|$. -/
noncomputable def smoothSensitivity (ξ : ℝ → ℝ) (γ s : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ k > 0, ∃ s' : ℝ, |s' - s| = k ∧ v = Real.exp (-γ * k) * |ξ s' - ξ s|}

lemma smoothSensitivity_def (ξ : ℝ → ℝ) (γ s : ℝ) :
    smoothSensitivity ξ γ s =
      sSup {v : ℝ | ∃ k > 0, ∃ s' : ℝ, |s' - s| = k ∧
        v = Real.exp (-γ * k) * |ξ s' - ξ s|} := by rfl

/-- Linearized log-normal $\gamma$-smooth sensitivity $\sup_{k > 0} e^{-\gamma k} (k / s)$. -/
noncomputable def linearizedLogNormalSmoothSensitivity (γ s : ℝ) : ℝ :=
  sSup ((fun k : ℝ ↦ Real.exp (-γ * k) * (k / s)) '' Set.Ioi 0)

lemma linearizedLogNormalSmoothSensitivity_def (γ s : ℝ) :
    linearizedLogNormalSmoothSensitivity γ s =
      sSup ((fun k : ℝ ↦ Real.exp (-γ * k) * (k / s)) '' Set.Ioi 0) := by rfl

/-- Exact closed form $\sup_{k > 0} e^{-\gamma k} (k / s) = \frac{1}{e \gamma s}$ for $\gamma > 0$
and $s > 0$. -/
theorem linearizedLogNormalSmoothSensitivity_eq {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    linearizedLogNormalSmoothSensitivity γ s = 1 / (Real.exp 1 * γ * s) := by
  rw [linearizedLogNormalSmoothSensitivity_def]
  apply IsGreatest.csSup_eq
  refine ⟨⟨1 / γ, div_pos one_pos hγ, ?_⟩, ?_⟩
  · dsimp only
    have hprod : -γ * (1 / γ) = -1 := by field_simp [hγ.ne']
    rw [hprod, Real.exp_neg]
    field_simp [hγ.ne', hs.ne', (Real.exp_pos 1).ne']
  · rintro _ ⟨k, hk : 0 < k, rfl⟩
    have hbound : Real.exp (-γ * k) * (γ * k) ≤ Real.exp (-1) := by
      have h1 : γ * k ≤ Real.exp (γ * k - 1) := by linarith [Real.add_one_le_exp (γ * k - 1)]
      calc
        Real.exp (-γ * k) * (γ * k)
            ≤ Real.exp (-γ * k) * Real.exp (γ * k - 1) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    calc
      Real.exp (-γ * k) * (k / s)
          = (Real.exp (-γ * k) * (γ * k)) / (γ * s) := by field_simp [hγ.ne']
      _ ≤ Real.exp (-1) / (γ * s) := div_le_div_of_nonneg_right hbound (mul_pos hγ hs).le
      _ = 1 / (Real.exp 1 * γ * s) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', hγ.ne', hs.ne']

/-- Evaluation of `linearizedLogNormalSmoothSensitivity` at
$\gamma = \varepsilon / (2 \ln(2/\delta))$ for $\varepsilon > 0$, $0 < \delta < 2$, and $s > 0$. -/
theorem linearizedLogNormalSmoothSensitivity_eps_delta {ε δ s : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₂ : δ < 2) (hs : 0 < s) :
    linearizedLogNormalSmoothSensitivity (ε / (2 * Real.log (2 / δ))) s =
      2 * Real.log (2 / δ) / (Real.exp 1 * ε * s) := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ₀).mpr hδ₂)
  have hγ : 0 < ε / (2 * Real.log (2 / δ)) := div_pos hε (mul_pos two_pos hlog)
  rw [linearizedLogNormalSmoothSensitivity_eq hγ hs]
  field_simp [hε.ne', hlog.ne', hs.ne', (Real.exp_pos 1).ne']

/-! ### Private Distributed Estimation and Online Learning Algorithms -/

/-- Differentially private distributed MVUE dynamics: $\nu_0 = \xi(s) + d$ and
$\nu_{t+1} = A \nu_t$. -/
def privateMVUE {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => statVec ξ s + d
  | t + 1 => A *ᵥ privateMVUE A ξ s d t

@[simp] lemma privateMVUE_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) :
    privateMVUE A ξ s d 0 = statVec ξ s + d := by rfl
@[simp] lemma privateMVUE_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) (t : ℕ) :
    privateMVUE A ξ s d (t + 1) = A *ᵥ privateMVUE A ξ s d t := by rfl

/-- Local neighborhood update rule of `privateMVUE` on a graph-compatible mixing matrix. -/
theorem privateMVUE_succ_apply_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    privateMVUE A ξ s d (t + 1) i =
      A i i * privateMVUE A ξ s d t i +
        ∑ j ∈ G.neighborFinset i, A i j * privateMVUE A ξ s d t j :=
  mulVec_eq_diag_add_sum_neighborFinset hcompat _ i

/-- Closed-form matrix power representation $\nu_t = A^t (\xi(s) + d)$ of `privateMVUE`. -/
theorem privateMVUE_eq_pow_mulVec {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) (t : ℕ) :
    privateMVUE A ξ s d t = (A ^ t) *ᵥ (statVec ξ s + d) := by
  induction t with
  | zero => simp
  | succ t ih => rw [privateMVUE_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Exact privacy perturbation identity $\nu_t - \mu_t = A^t d$ for distributed MVUE. -/
theorem privateMVUE_sub_nonPrivateMVUE {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (d : Fin n → ℝ) (t : ℕ) :
    privateMVUE A ξ s d t - nonPrivateMVUE A ξ s t = (A ^ t) *ᵥ d := by
  rw [privateMVUE_eq_pow_mulVec, nonPrivateMVUE_eq_pow_mulVec,
    Matrix.mulVec_add, add_sub_cancel_left]

/-- Online learning dynamics with Signal DP: initialized at $\nu_0$, and for round $t + 1 \ge 1$
updated via $\nu_{t+1} = \frac{t}{t+1} A \nu_t + \frac{1}{t+1} (\xi(s_{t+1}) + d_{t+1})$. -/
noncomputable def onlineSignalDP {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => ν₀
  | t + 1 =>
      ((t : ℝ) / ((t : ℝ) + 1)) • (A *ᵥ onlineSignalDP A ξ s d ν₀ t) +
        (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1))

@[simp] lemma onlineSignalDP_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    onlineSignalDP A ξ s d ν₀ 0 = ν₀ := by rfl
@[simp] lemma onlineSignalDP_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    onlineSignalDP A ξ s d ν₀ (t + 1) =
      ((t : ℝ) / ((t : ℝ) + 1)) • (A *ᵥ onlineSignalDP A ξ s d ν₀ t) +
        (1 / ((t : ℝ) + 1)) • (statVec ξ (s (t + 1)) + d (t + 1)) := by rfl

/-- Local neighborhood update rule of `onlineSignalDP` on a graph-compatible mixing matrix. -/
theorem onlineSignalDP_succ_apply_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    onlineSignalDP A ξ s d ν₀ (t + 1) i =
      ((t : ℝ) / ((t : ℝ) + 1)) *
          (A i i * onlineSignalDP A ξ s d ν₀ t i +
            ∑ j ∈ G.neighborFinset i, A i j * onlineSignalDP A ξ s d ν₀ t j) +
        (1 / ((t : ℝ) + 1)) * (ξ (s (t + 1) i) + d (t + 1) i) := by
  simp only [onlineSignalDP_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, statVec_apply,
    mulVec_eq_diag_add_sum_neighborFinset hcompat]

/-- Closed-form unrolling $\nu_t = \frac{1}{t} \sum_{\tau=0}^{t-1} A^\tau (\xi(s_{t-\tau}) +
d_{t-\tau})$ of `onlineSignalDP` for $t \ge 1$. -/
theorem onlineSignalDP_eq_sum {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    onlineSignalDP A ξ s d ν₀ t =
      (1 / (t : ℝ)) •
        ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (statVec ξ (s (t - τ)) + d (t - τ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← smul_online_recurrence A (fun k ↦ statVec ξ (s k) + d k) (onlineSignalDP A ξ s d ν₀)
      (onlineSignalDP_succ A ξ s d ν₀) t, smul_smul, one_div_mul_cancel ht0, one_smul]

/-- Exact privacy perturbation identity $\nu_t - \mu_t = \frac{1}{t} \sum_{\tau=0}^{t-1} A^\tau
d_{t-\tau}$ for online Signal DP ($t \ge 1$). -/
theorem onlineSignalDP_sub_nonPrivateOnline {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ μ₀ : Fin n → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    onlineSignalDP A ξ s d ν₀ t - nonPrivateOnline A ξ s μ₀ t =
      (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ d (t - τ) := by
  rw [onlineSignalDP_eq_sum A ξ s d ν₀ ht, nonPrivateOnline_eq_sum A ξ s μ₀ ht, ← smul_sub,
    ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_add, add_sub_cancel_left])

/-- Auxiliary time-varying matrix $B(t) = (1 - \frac{1}{t}) I + \frac{1}{t} A$ for online Network
DP. -/
noncomputable def onlineNetworkMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - 1 / (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / (t : ℝ)) • A

lemma onlineNetworkMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    onlineNetworkMatrix A t =
      (1 - 1 / (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / (t : ℝ)) • A := by rfl

lemma onlineNetworkMatrix_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i : Fin n) :
    onlineNetworkMatrix A t i i = 1 - (1 / (t : ℝ)) * (1 - A i i) := by
  simp [onlineNetworkMatrix]; ring

lemma onlineNetworkMatrix_offDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    {i j : Fin n} (hij : i ≠ j) :
    onlineNetworkMatrix A t i j = (1 / (t : ℝ)) * A i j := by
  simp [onlineNetworkMatrix, Matrix.one_apply_ne hij]

/-- For $t \ge 1$ and $A$ doubly stochastic, $B(t)$ is doubly stochastic. -/
theorem onlineNetworkMatrix_mem_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    onlineNetworkMatrix A t ∈ doublyStochastic ℝ (Fin n) := by
  have hc1 : 0 ≤ 1 / (t : ℝ) := by positivity
  have hc2 : 1 / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)
  exact convex_doublyStochastic (one_mem (doublyStochastic ℝ (Fin n))) hDS
    (sub_nonneg.mpr hc2) hc1 (sub_add_cancel _ _)

/-- Step matrix $C(t) = B(t) - \frac{1}{t} I$ governing one-step belief contraction in online
Network DP. -/
noncomputable def onlineNetworkStepMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  onlineNetworkMatrix A t - (1 / (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma onlineNetworkStepMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    onlineNetworkStepMatrix A t =
      onlineNetworkMatrix A t - (1 / (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- For $t \ge 1$, $C(t) = \frac{t - 2}{t} I + \frac{1}{t} A$. -/
theorem onlineNetworkStepMatrix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (ht : 1 ≤ t) :
    onlineNetworkStepMatrix A t =
      (((t : ℝ) - 2) / (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / (t : ℝ)) • A := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [onlineNetworkStepMatrix, onlineNetworkMatrix, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  field_simp [ht0]; ring

/-- Online learning dynamics with Network DP: initialized at $\nu_0$, and for round $t + 1 \ge 1$
updated via $\nu_{t+1} = C(t+1) \nu_t + \frac{1}{t+1} \xi(s_{t+1}) + \frac{1}{t+1} d_{t+1}$. -/
noncomputable def onlineNetworkDP {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => ν₀
  | t + 1 =>
      onlineNetworkStepMatrix A (t + 1) *ᵥ onlineNetworkDP A ξ s d ν₀ t +
        (1 / ((t : ℝ) + 1)) • statVec ξ (s (t + 1)) +
        (1 / ((t : ℝ) + 1)) • d (t + 1)

@[simp] lemma onlineNetworkDP_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) :
    onlineNetworkDP A ξ s d ν₀ 0 = ν₀ := by rfl
@[simp] lemma onlineNetworkDP_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) :
    onlineNetworkDP A ξ s d ν₀ (t + 1) =
      onlineNetworkStepMatrix A (t + 1) *ᵥ onlineNetworkDP A ξ s d ν₀ t +
        (1 / ((t : ℝ) + 1)) • statVec ξ (s (t + 1)) +
        (1 / ((t : ℝ) + 1)) • d (t + 1) := by rfl

/-- Coordinate update rule of `onlineNetworkDP` split into self-weight and off-diagonal terms. -/
theorem onlineNetworkDP_succ_apply_ne {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    onlineNetworkDP A ξ s d ν₀ (t + 1) i =
      (1 - (1 / ((t : ℝ) + 1)) * (2 - A i i)) * onlineNetworkDP A ξ s d ν₀ t i +
        (1 / ((t : ℝ) + 1)) *
          (∑ j ∈ Finset.univ.erase i, A i j * onlineNetworkDP A ξ s d ν₀ t j +
            ξ (s (t + 1) i)) +
        (1 / ((t : ℝ) + 1)) * d (t + 1) i := by
  simp only [onlineNetworkDP_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, statVec_apply]
  rw [mulVec_eq_diag_add_sum_ne]
  have hdiag : onlineNetworkStepMatrix A (t + 1) i i =
      1 - (1 / ((t : ℝ) + 1)) * (2 - A i i) := by
    simp [onlineNetworkStepMatrix, onlineNetworkMatrix]; ring
  have hoff : ∑ j ∈ Finset.univ.erase i,
        onlineNetworkStepMatrix A (t + 1) i j * onlineNetworkDP A ξ s d ν₀ t j =
      (1 / ((t : ℝ) + 1)) *
        ∑ j ∈ Finset.univ.erase i, A i j * onlineNetworkDP A ξ s d ν₀ t j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [onlineNetworkStepMatrix, onlineNetworkMatrix, Matrix.one_apply_ne hij]; ring
  rw [hdiag, hoff]; ring

/-- Local neighborhood update rule of `onlineNetworkDP` on a graph-compatible mixing matrix. -/
theorem onlineNetworkDP_succ_apply_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (d : ℕ → Fin n → ℝ) (ν₀ : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    onlineNetworkDP A ξ s d ν₀ (t + 1) i =
      (1 - (1 / ((t : ℝ) + 1)) * (2 - A i i)) * onlineNetworkDP A ξ s d ν₀ t i +
        (1 / ((t : ℝ) + 1)) *
          (∑ j ∈ G.neighborFinset i, A i j * onlineNetworkDP A ξ s d ν₀ t j +
            ξ (s (t + 1) i)) +
        (1 / ((t : ℝ) + 1)) * d (t + 1) i := by
  rw [onlineNetworkDP_succ_apply_ne]
  have h1 := mulVec_eq_diag_add_sum_ne A (onlineNetworkDP A ξ s d ν₀ t) i
  have h2 := mulVec_eq_diag_add_sum_neighborFinset hcompat (onlineNetworkDP A ξ s d ν₀ t) i
  have hsum : ∑ j ∈ Finset.univ.erase i, A i j * onlineNetworkDP A ξ s d ν₀ t j =
      ∑ j ∈ G.neighborFinset i, A i j * onlineNetworkDP A ξ s d ν₀ t j := by linarith
  rw [hsum]

/-- Non-private counterpart of `onlineNetworkDP` obtained by setting the injected noise sequence to
zero. -/
noncomputable def nonPrivateOnlineNetwork {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  onlineNetworkDP A ξ s 0 μ₀ t

lemma nonPrivateOnlineNetwork_def {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) (t : ℕ) :
    nonPrivateOnlineNetwork A ξ s μ₀ t = onlineNetworkDP A ξ s 0 μ₀ t := by rfl
@[simp] lemma nonPrivateOnlineNetwork_zero {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) :
    nonPrivateOnlineNetwork A ξ s μ₀ 0 = μ₀ := by rfl
@[simp] lemma nonPrivateOnlineNetwork_succ {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : S → ℝ) (s : ℕ → Fin n → S) (μ₀ : Fin n → ℝ) (t : ℕ) :
    nonPrivateOnlineNetwork A ξ s μ₀ (t + 1) =
      onlineNetworkStepMatrix A (t + 1) *ᵥ nonPrivateOnlineNetwork A ξ s μ₀ t +
        (1 / ((t : ℝ) + 1)) • statVec ξ (s (t + 1)) := by
  simp [nonPrivateOnlineNetwork_def]

/-! ### Expected Euclidean Error and Total Error / CoP / CoD Decomposition -/

/-- Expected Euclidean ($\ell_2$) error $\mathbb{E}[\|X - Y\|_2]$ between two random vectors in
$\mathbb{R}^n$. -/
noncomputable def expectedL2Error {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : Ω → Fin n → ℝ) : ℝ :=
  ∫ ω, ‖toEuclid (X ω) - toEuclid (Y ω)‖ ∂P

lemma expectedL2Error_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : Ω → Fin n → ℝ) :
    expectedL2Error P X Y = ∫ ω, ‖toEuclid (X ω) - toEuclid (Y ω)‖ ∂P := by rfl

/-- `expectedL2Error` is always nonnegative. -/
theorem expectedL2Error_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : Ω → Fin n → ℝ) : 0 ≤ expectedL2Error P X Y :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Symmetry of `expectedL2Error`. -/
theorem expectedL2Error_symm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X Y : Ω → Fin n → ℝ) : expectedL2Error P X Y = expectedL2Error P Y X := by
  simp only [expectedL2Error_def, norm_sub_rev]

@[simp] lemma expectedL2Error_self {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (X : Ω → Fin n → ℝ) : expectedL2Error P X X = 0 := by
  simp [expectedL2Error_def]

/-- Triangle inequality for `expectedL2Error`, decomposing Total Error into Cost of Privacy plus
Cost of Decentralization: $\mathbb{E}[\|X - Z\|_2] \le \mathbb{E}[\|X - Y\|_2] +
\mathbb{E}[\|Y - Z\|_2]$. -/
theorem expectedL2Error_triangle {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    {X Y Z : Ω → Fin n → ℝ}
    (hXY : Integrable (fun ω ↦ ‖toEuclid (X ω) - toEuclid (Y ω)‖) P)
    (hYZ : Integrable (fun ω ↦ ‖toEuclid (Y ω) - toEuclid (Z ω)‖) P) :
    expectedL2Error P X Z ≤ expectedL2Error P X Y + expectedL2Error P Y Z := by
  by_cases hXZ : Integrable (fun ω ↦ ‖toEuclid (X ω) - toEuclid (Z ω)‖) P
  · rw [expectedL2Error_def, expectedL2Error_def, expectedL2Error_def, ← integral_add hXY hYZ]
    exact integral_mono hXZ (hXY.add hYZ) fun ω ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  · rw [expectedL2Error_def, integral_undef hXZ]
    exact add_nonneg (expectedL2Error_nonneg P X Y) (expectedL2Error_nonneg P Y Z)

/-! ### First-Order Private Consensus Dynamics and Graph-Homomorphic Noise -/

/-- First-order differentially private consensus update of Rizk et al. adapted to distributed MVUE,
with pairwise belief-perturbation terms $g_{ij}$, signal noise $d_i$, and step size $\eta$. -/
def rizkUpdate {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ)
    (g : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  A i i * (ν i + g i i) +
    ∑ j ∈ Finset.univ.erase i, A i j * (ν j + g i j) +
    d i - η * (ν i - ξ (s i))

lemma rizkUpdate_def {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ)
    (g : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) :
    rizkUpdate A η ξ s ν g d i =
      A i i * (ν i + g i i) +
        ∑ j ∈ Finset.univ.erase i, A i j * (ν j + g i j) +
        d i - η * (ν i - ξ (s i)) := by rfl

/-- Neighborhood-sum form of `rizkUpdate` on a graph-compatible matrix $A$. -/
theorem rizkUpdate_eq_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (η : ℝ) (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ)
    (g : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) :
    rizkUpdate A η ξ s ν g d i =
      A i i * (ν i + g i i) +
        ∑ j ∈ G.neighborFinset i, A i j * (ν j + g i j) +
        d i - η * (ν i - ξ (s i)) := by
  rw [rizkUpdate_def]
  have h1 := mulVec_eq_diag_add_sum_ne A (fun j ↦ ν j + g i j) i
  have h2 := mulVec_eq_diag_add_sum_neighborFinset hcompat (fun j ↦ ν j + g i j) i
  linarith

/-- Reduced first-order private consensus update $(a_{ii} - \eta) \nu_i + \sum_{j \neq i} a_{ij}
\nu_j + \eta \xi(s_i) + d_i$ under graph-homomorphic noise. -/
def rizkHomomorphicUpdate {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  (A i i - η) * ν i + ∑ j ∈ Finset.univ.erase i, A i j * ν j + η * ξ (s i) + d i

lemma rizkHomomorphicUpdate_def {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) :
    rizkHomomorphicUpdate A η ξ s ν d i =
      (A i i - η) * ν i + ∑ j ∈ Finset.univ.erase i, A i j * ν j + η * ξ (s i) + d i := by rfl

/-- Neighborhood-sum form of `rizkHomomorphicUpdate` on a graph-compatible matrix $A$. -/
theorem rizkHomomorphicUpdate_eq_neighbor {S : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    (η : ℝ) (ξ : S → ℝ) (s : Fin n → S) (ν : Fin n → ℝ) (d : Fin n → ℝ) (i : Fin n) :
    rizkHomomorphicUpdate A η ξ s ν d i =
      (A i i - η) * ν i + ∑ j ∈ G.neighborFinset i, A i j * ν j + η * ξ (s i) + d i := by
  rw [rizkHomomorphicUpdate_def]
  have h1 := mulVec_eq_diag_add_sum_ne A ν i
  have h2 := mulVec_eq_diag_add_sum_neighborFinset hcompat ν i
  linarith

/-- Graph-homomorphic belief-noise assignment $g_{ij} = q_i$ for $j \neq i$ and
$g_{ii} = -\frac{1 - a_{ii}}{a_{ii}} q_i$. -/
noncomputable def graphHomomorphicNoise {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if j = i then -((1 - A i i) / A i i) * q i else q i

lemma graphHomomorphicNoise_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (i j : Fin n) :
    graphHomomorphicNoise A q i j =
      if j = i then -((1 - A i i) / A i i) * q i else q i := by rfl

/-- Under `graphHomomorphicNoise`, `rizkUpdate` reduces identically to `rizkHomomorphicUpdate` at
every node $i$ with $a_{ii} \neq 0$ whenever $A$ is doubly stochastic. -/
theorem rizkUpdate_graphHomomorphicNoise {S : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (η : ℝ) (ξ : S → ℝ) (s : Fin n → S) (ν q d : Fin n → ℝ) {i : Fin n} (hii : A i i ≠ 0) :
    rizkUpdate A η ξ s ν (graphHomomorphicNoise A q) d i =
      rizkHomomorphicUpdate A η ξ s ν d i := by
  rw [rizkUpdate_def, rizkHomomorphicUpdate_def]
  have hdiag : A i i * (ν i + graphHomomorphicNoise A q i i) =
      A i i * ν i - (1 - A i i) * q i := by
    simp only [graphHomomorphicNoise_def, ↓reduceIte]; field_simp [hii]; ring
  have hoff : ∑ j ∈ Finset.univ.erase i, A i j * (ν j + graphHomomorphicNoise A q i j) =
      (∑ j ∈ Finset.univ.erase i, A i j * ν j) + (1 - A i i) * q i := by
    have hsplit : ∑ j ∈ Finset.univ.erase i, A i j * (ν j + graphHomomorphicNoise A q i j) =
        (∑ j ∈ Finset.univ.erase i, A i j * ν j) +
          (∑ j ∈ Finset.univ.erase i, A i j) * q i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [graphHomomorphicNoise_def, hji, ↓reduceIte]; ring
    have hsum_row : ∑ j ∈ Finset.univ.erase i, A i j = 1 - A i i := by
      have hrow := sum_row_of_mem_doublyStochastic hDS i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      linarith
    rw [hsplit, hsum_row]
  rw [hdiag, hoff]; ring

end Papers.arxiv_2306_15865
