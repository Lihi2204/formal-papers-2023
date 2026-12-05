/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07225.AuxLimits
public import Papers.arxiv_2304_07225.GaussianWhitening

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Asymptotic Performance of Local Running Consensus Detectors (Section 6.1)

This module formalizes Section 6.1 of João Domingos and João Xavier, *"Distributed detection of
ARMA signals"* (`arXiv:2304.07225v1`): finite-horizon Gaussian laws and mean/covariance recursions
of the running consensus detector (RCD) under $H_0$ and $H_1$, **Theorem 3** on asymptotic error
rates $\beta_F, \beta_M$ in regimes (a) and (b), the regime-(b) threshold $\gamma \to \pm\infty$
trade-off, and the $N = 1$ constant-signal white Gaussian noise specialization with common exponent
$A^2 / (8 \sigma^2)$.

## Formalization Notes

Equations (803)–(805) write $\widehat{\Theta}(k)^2$ at step $k + 1$, whereas `rcdUpdate` (eq. (567))
starts at $l(-1) = 0$ so step $k + 1$ adds $\widehat{\Theta}(k + 1)^2$ (matching the Appendix
indexing of Lemma 1). `rcdMean` and `rcdCov` follow the exact $l(-1) = 0$ indexing of `rcdUpdate`.
-/

public section

noncomputable section

open MeasureTheory Filter Asymptotics Matrix ProbabilityTheory
open scoped Topology NNReal Kronecker

namespace Papers.arxiv_2304_07225

/-! ### 1. Whitened Trajectories and Running Consensus State Processes -/

section WhitenedProcesses
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cholesky-whitened deterministic signal sequence $\widehat{\theta}_i(k)$ of eq. (552). -/
def whitenedSignal (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (i : Fin N) : ℝ :=
  whitenStep (choleskyFactor P n i k (hn.posDef i k)) (θ i)

theorem whitenedSignal_def (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) :
    whitenedSignal P n hn θ =
      fun k i ↦ whitenStep (choleskyFactor P n i k (hn.posDef i k)) (θ i) := by rfl

@[simp] theorem whitenedSignal_apply (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (i : Fin N) :
    whitenedSignal P n hn θ k i =
      whitenStep (choleskyFactor P n i k (hn.posDef i k)) (θ i) := by rfl

/-- Whitened observation sequence $\widehat{y}_i(k)$ under null hypothesis $H_0$ ($y = n$). -/
def whitenedObsH0 (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (k : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  whitenStep (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ n i t ω)

@[simp] theorem whitenedObsH0_apply (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (k : ℕ) (ω : Ω) (i : Fin N) :
    whitenedObsH0 P n hn k ω i =
      whitenStep (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ n i t ω) := by rfl

/-- `whitenedObsH0` reindexed as `Fin N → ℕ → Ω → ℝ` satisfies `IsStandardGaussianWGN`. -/
theorem whitenedObsH0_isStandardGaussianWGN {P : Measure Ω} {N : ℕ} {n : Fin N → ℕ → Ω → ℝ}
    (hn : HasSpatiallyIndepGaussianNoise P n) :
    IsStandardGaussianWGN P (fun i k ω ↦ whitenedObsH0 P n hn k ω i) :=
  whitenStep_isStandardGaussianWGN hn

/-- Whitened observation sequence $\widehat{y}_i(k)$ under $H_1$ ($y = \theta + n$). -/
def whitenedObsH1 (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  whitenStep (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ θ i t + n i t ω)

@[simp] theorem whitenedObsH1_apply (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) (i : Fin N) :
    whitenedObsH1 P n hn θ k ω i =
      whitenStep (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ θ i t + n i t ω) := by rfl

/-- Under $H_1$, the whitened observation decomposes into whitened signal plus whitened noise. -/
theorem whitenedObsH1_eq_add (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) (i : Fin N) :
    whitenedObsH1 P n hn θ k ω i = whitenedSignal P n hn θ k i + whitenedObsH0 P n hn k ω i :=
  whitenStep_add (choleskyFactor P n i k (hn.posDef i k)) (θ i) (fun t ↦ n i t ω)

end WhitenedProcesses

/-- WGN-driven RCD state trajectory under $H_0$ ($\widehat{y}_i(m) = \epsilon_i(m)$). -/
def rcdWGN_H0 {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W θHat (fun m i ↦ eps i m ω) k

theorem rcdWGN_H0_def {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    rcdWGN_H0 W θHat eps k ω = rcdUpdate W θHat (fun m i ↦ eps i m ω) k := by rfl

/-- WGN-driven RCD state trajectory under $H_1$
($\widehat{y}_i(m) = \widehat{\theta}_i(m) + \epsilon_i(m)$). -/
def rcdWGN_H1 {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W θHat (fun m i ↦ θHat m i + eps i m ω) k

theorem rcdWGN_H1_def {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    rcdWGN_H1 W θHat eps k ω = rcdUpdate W θHat (fun m i ↦ θHat m i + eps i m ω) k := by rfl

section CholeskyState
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Cholesky-whitened RCD state process $l(k)$ under null hypothesis $H_0$ (eq. (567)). -/
def rcdStateH0 (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W (whitenedSignal P n hn θ) (fun m i ↦ whitenedObsH0 P n hn m ω i) k

theorem rcdStateH0_def (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) :
    rcdStateH0 W P n hn θ k ω =
      rcdUpdate W (whitenedSignal P n hn θ) (fun m i ↦ whitenedObsH0 P n hn m ω i) k := by rfl

/-- Cholesky-whitened RCD state process $l(k)$ under alternative hypothesis $H_1$ (eq. (567)). -/
def rcdStateH1 (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W (whitenedSignal P n hn θ) (fun m i ↦ whitenedObsH1 P n hn θ m ω i) k

theorem rcdStateH1_def (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω) (n : Fin N → ℕ → Ω → ℝ)
    (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) (k : ℕ) (ω : Ω) :
    rcdStateH1 W P n hn θ k ω =
      rcdUpdate W (whitenedSignal P n hn θ) (fun m i ↦ whitenedObsH1 P n hn θ m ω i) k := by rfl

/-- `rcdStateH0` agrees identically with `rcdWGN_H0` applied to the whitened innovation. -/
theorem rcdStateH0_eq_rcdWGN_H0 (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω)
    (n : Fin N → ℕ → Ω → ℝ) (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) :
    rcdStateH0 W P n hn θ =
      rcdWGN_H0 W (whitenedSignal P n hn θ) (fun i m ω ↦ whitenedObsH0 P n hn m ω i) := by rfl

/-- `rcdStateH1` agrees pointwise with `rcdWGN_H1` applied to the whitened innovation. -/
theorem rcdStateH1_eq_rcdWGN_H1 (W : Matrix (Fin N) (Fin N) ℝ) (P : Measure Ω)
    (n : Fin N → ℕ → Ω → ℝ) (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ) :
    rcdStateH1 W P n hn θ =
      rcdWGN_H1 W (whitenedSignal P n hn θ) (fun i m ω ↦ whitenedObsH0 P n hn m ω i) := by
  ext k ω i
  have hy : (fun m j ↦ whitenedObsH1 P n hn θ m ω j) =
      fun m j ↦ whitenedSignal P n hn θ m j + whitenedObsH0 P n hn m ω j :=
    funext fun m ↦ funext fun j ↦ whitenedObsH1_eq_add P n hn θ m ω j
  rw [rcdStateH1_def, rcdWGN_H1_def, hy]

end CholeskyState

/-! ### 2. Mean Recursion, Covariance Recursion, and Exact Gaussian Law -/

/-- Deterministic RCD mean recursion $\mu(k)$ under $H_1$ (eq. (803) with $l(-1) = 0$). -/
def rcdMean {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ :=
  consensusRec W (fun m i ↦ (θHat m i) ^ 2 / 2)

theorem rcdMean_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ) :
    rcdMean W θHat = consensusRec W (fun m i ↦ (θHat m i) ^ 2 / 2) := by rfl

@[simp] theorem rcdMean_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    (i : Fin N) : rcdMean W θHat 0 i = (θHat 0 i) ^ 2 / 2 := by simp [rcdMean]

@[simp] theorem rcdMean_succ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    (k : ℕ) :
    rcdMean W θHat (k + 1) = W *ᵥ rcdMean W θHat k + fun i ↦ (θHat (k + 1) i) ^ 2 / 2 := by
  simp [rcdMean]

/-- Deterministic RCD covariance matrix recursion $\Omega(k)$ (eq. (804) with $l(-1) = 0$). -/
def rcdCov {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => Matrix.diagonal fun i ↦ (θHat 0 i) ^ 2
  | k + 1 => W * rcdCov W θHat k * Wᵀ + Matrix.diagonal fun i ↦ (θHat (k + 1) i) ^ 2

@[simp] theorem rcdCov_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ) :
    rcdCov W θHat 0 = Matrix.diagonal fun i ↦ (θHat 0 i) ^ 2 := by rfl

@[simp] theorem rcdCov_succ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    (k : ℕ) : rcdCov W θHat (k + 1) =
      W * rcdCov W θHat k * Wᵀ + Matrix.diagonal fun i ↦ (θHat (k + 1) i) ^ 2 := by rfl

/-- Vectorized Kronecker recursion for `rcdCov` (Section 6.1, eq. (847)). -/
theorem vec_rcdCov_eq_consensusRec {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (k : ℕ) :
    (rcdCov W θHat k).vec =
      consensusRec (W ⊗ₖ W) (fun m ↦ (Matrix.diagonal fun i ↦ (θHat m i) ^ 2).vec) k := by
  induction k with
  | zero => rw [rcdCov_zero, consensusRec_zero]
  | succ k ih =>
    rw [rcdCov_succ, Matrix.vec_add, ← Matrix.kronecker_mulVec_vec, ih, consensusRec_succ]

/-- Zero-mean linear noise component of the RCD state recursion shared by $H_0$ and $H_1$. -/
def rcdNoiseLinear {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  consensusRec W (fun m i ↦ θHat m i * eps i m ω) k

/-- Decomposition $l_{H_1}(k) = \mu(k) + \text{noise}(k)$ under $H_1$. -/
theorem rcdWGN_H1_eq_mean_add_noise {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    rcdWGN_H1 W θHat eps k ω = rcdMean W θHat k + rcdNoiseLinear W θHat eps k ω := by
  induction k with
  | zero =>
    ext i; rw [rcdWGN_H1_def, rcdUpdate_zero, Pi.add_apply, rcdMean_zero, rcdNoiseLinear,
      consensusRec_zero]; ring
  | succ k ih =>
    ext i; rw [rcdWGN_H1_def, rcdUpdate_succ, ← rcdWGN_H1_def, ih, Matrix.mulVec_add,
      rcdMean_succ]
    dsimp only [rcdNoiseLinear]
    rw [consensusRec_succ]
    simp only [Pi.add_apply]; ring

/-- Decomposition $l_{H_0}(k) = -\mu(k) + \text{noise}(k)$ under $H_0$. -/
theorem rcdWGN_H0_eq_neg_mean_add_noise {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    rcdWGN_H0 W θHat eps k ω = -rcdMean W θHat k + rcdNoiseLinear W θHat eps k ω := by
  induction k with
  | zero =>
    ext i; rw [rcdWGN_H0_def, rcdUpdate_zero, Pi.add_apply, Pi.neg_apply, rcdMean_zero,
      rcdNoiseLinear, consensusRec_zero]; ring
  | succ k ih =>
    ext i; rw [rcdWGN_H0_def, rcdUpdate_succ, ← rcdWGN_H0_def, ih, Matrix.mulVec_add,
      Matrix.mulVec_neg, rcdMean_succ]
    dsimp only [rcdNoiseLinear]
    rw [consensusRec_succ]
    simp only [Pi.add_apply, Pi.neg_apply]; ring

private lemma IsStandardGaussianWGN.indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) :
    iIndepFun (fun (ik : Fin N × ℕ) ω ↦ eps ik.1 ik.2 ω) P :=
  (isStandardGaussianWGN_def P eps ▸ heps).1

private lemma IsStandardGaussianWGN.law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    HasLaw (fun ω ↦ eps i k ω) (gaussianReal 0 1) P :=
  (isStandardGaussianWGN_def P eps ▸ heps).2 i k

private lemma IsStandardGaussianWGN.prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) : IsProbabilityMeasure P :=
  heps.indep.isProbabilityMeasure

private lemma HasEnergyGrowth.littleO {N : ℕ} {θHat : ℕ → Fin N → ℝ} {α : ℝ} {reg : TimeScaling}
    (hE : HasEnergyGrowth θHat α reg) :
    (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin N, (θHat m i) ^ 2) - α * reg.eval k)
      =o[atTop] reg.eval := (hasEnergyGrowth_def θHat α reg ▸ hE).2

private lemma Assumption2.eigenDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : Matrix V V ℝ} (hGW : Assumption2 G W) : HasConsensusEigenDecomp W :=
  (assumption2_def G W ▸ hGW).2.2.2

private lemma wgn_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (i : Fin N) (m : ℕ) :
    ∫ ω, eps i m ω ∂P = 0 := by simpa [integral_id_gaussianReal] using (heps.law i m).integral_eq

private lemma wgn_variance_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (i : Fin N) (m : ℕ) :
    Var[fun ω ↦ eps i m ω; P] = 1 := by
  have hv := variance_map aemeasurable_id (heps.law i m).aemeasurable
  rw [(heps.law i m).map_eq, variance_id_gaussianReal, NNReal.coe_one] at hv; exact hv.symm

private def rcdNoiseMap {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ) :
    (k : ℕ) → ((Fin N × Fin (k + 1)) → ℝ) →ₗ[ℝ] (Fin N → ℝ)
  | 0 => LinearMap.pi fun i ↦ θHat 0 i • LinearMap.proj (R := ℝ) (i, (0 : Fin 1))
  | k + 1 =>
      (Matrix.mulVecLin W).comp ((rcdNoiseMap W θHat k).comp
        (LinearMap.pi fun p : Fin N × Fin (k + 1) ↦ LinearMap.proj (R := ℝ) (p.1, p.2.castSucc))) +
        LinearMap.pi fun i ↦ θHat (k + 1) i • LinearMap.proj (R := ℝ) (i, Fin.last (k + 1))

private lemma scaledIndep_vecCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    [DecidableEq ι] {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (idx : ι → Fin N × ℕ) (hinj : Function.Injective idx) (c : ι → ℝ) :
    vecCov P (fun ω a ↦ c a * eps (idx a).1 (idx a).2 ω) = Matrix.diagonal fun a ↦ (c a) ^ 2 := by
  have : IsProbabilityMeasure P := heps.prob
  ext a b; rw [vecCov_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, covariance_self
      (((heps.law (idx a).1 (idx a).2).aemeasurable).const_mul (c a)), variance_const_mul,
      wgn_variance_eq_one heps (idx a).1 (idx a).2, mul_one]
  · rw [Matrix.diagonal_apply_ne _ hab]
    exact ((heps.indep.indepFun fun h ↦ hab (hinj h)).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)).covariance_eq_zero
      (((heps.law (idx a).1 (idx a).2).hasGaussianLaw.memLp_two).const_mul _)
      (((heps.law (idx b).1 (idx b).2).hasGaussianLaw.memLp_two).const_mul _)

section GaussianRCD
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

private lemma rcdNoiseLinear_hasGaussianLaw (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    HasGaussianLaw (rcdNoiseLinear W θHat eps k) P := by
  have hind : iIndepFun (fun (p : Fin N × Fin (k + 1)) ω ↦ eps p.1 p.2.1 ω) P :=
    heps.indep.precomp (g := fun p : Fin N × Fin (k + 1) ↦ (p.1, p.2.1))
      fun _ _ hpq ↦ Prod.ext (Prod.mk.inj hpq).1 (Fin.ext (Prod.mk.inj hpq).2)
  have hZ : HasGaussianLaw (fun ω (p : Fin N × Fin (k + 1)) ↦ eps p.1 p.2.1 ω) P :=
    iIndepFun.hasGaussianLaw (fun p ↦ (heps.law p.1 p.2.1).hasGaussianLaw) hind
  have heq : ∀ r ω,
      rcdNoiseMap W θHat r (fun p ↦ eps p.1 p.2.1 ω) = rcdNoiseLinear W θHat eps r ω := by
    intro r ω; induction r with
    | zero => ext i; simp [rcdNoiseMap, rcdNoiseLinear]
    | succ r ih =>
      have hres : ((LinearMap.pi fun p : Fin N × Fin (r + 1) ↦
          LinearMap.proj (R := ℝ) (p.1, p.2.castSucc)) fun p ↦ eps p.1 p.2.1 ω) =
          fun p ↦ eps p.1 p.2.1 ω := by ext p; simp
      ext i; simp [rcdNoiseMap, hres, ih, rcdNoiseLinear]
  have hcomp : ((rcdNoiseMap W θHat k).toContinuousLinearMap ∘
      fun ω (p : Fin N × Fin (k + 1)) ↦ eps p.1 p.2.1 ω) =
      rcdNoiseLinear W θHat eps k := funext (heq k)
  rw [← hcomp]; exact hZ.map (rcdNoiseMap W θHat k).toContinuousLinearMap

private lemma rcdNoiseLinear_moments (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    vecMean P (rcdNoiseLinear W θHat eps k) = 0 ∧
      vecCov P (rcdNoiseLinear W θHat eps k) = rcdCov W θHat k ∧
      ∀ m > k, IsVecUncorrelated P (rcdNoiseLinear W θHat eps k)
        (fun ω i ↦ θHat m i * eps i m ω) := by
  have : IsProbabilityMeasure P := heps.prob
  have hstep_cov : ∀ m, vecCov P (fun ω i ↦ θHat m i * eps i m ω) =
      Matrix.diagonal fun i ↦ (θHat m i) ^ 2 :=
    fun m ↦ scaledIndep_vecCov heps (fun i ↦ (i, m)) (fun _ _ h ↦ (Prod.mk.inj h).1) (θHat m)
  have hstep_uncorr : ∀ r m, r < m →
      IsVecUncorrelated P (fun ω i ↦ θHat r i * eps i r ω) (fun ω j ↦ θHat m j * eps j m ω) :=
    fun r m hrm i j ↦ ((heps.indep.indepFun fun h ↦ hrm.ne (Prod.mk.inj h).2).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)).covariance_eq_zero
      (((heps.law i r).hasGaussianLaw.memLp_two).const_mul _)
      (((heps.law j m).hasGaussianLaw.memLp_two).const_mul _)
  induction k with
  | zero =>
    have h0 : rcdNoiseLinear W θHat eps 0 = fun ω i ↦ θHat 0 i * eps i 0 ω := by
      ext ω i; simp [rcdNoiseLinear]
    rw [h0, rcdCov_zero]
    refine ⟨by ext i; simp [vecMean_apply, integral_const_mul, wgn_integral_eq_zero heps i 0],
      hstep_cov 0, fun m hm ↦ hstep_uncorr 0 m hm⟩
  | succ k ih =>
    obtain ⟨hmean, hcov, huncorr⟩ := ih
    have hGk := rcdNoiseLinear_hasGaussianLaw W θHat heps k
    have hk_lp : ∀ i, MemLp (fun ω ↦ rcdNoiseLinear W θHat eps k ω i) 2 P :=
      fun i ↦ (hGk.eval i).memLp_two
    have hstep_lp : ∀ m i, MemLp (fun ω ↦ θHat m i * eps i m ω) 2 P :=
      fun m i ↦ ((heps.law i m).hasGaussianLaw.memLp_two).const_mul _
    have hexp : rcdNoiseLinear W θHat eps (k + 1) = fun ω ↦ W *ᵥ rcdNoiseLinear W θHat eps k ω +
        fun i ↦ θHat (k + 1) i * eps i (k + 1) ω := by ext ω i; simp [rcdNoiseLinear]
    rw [hexp]
    refine ⟨?_, ?_, fun m hm ↦ isVecUncorrelated_add_left (memLp_mulVec W hk_lp)
      (hstep_lp (k + 1)) (hstep_lp m)
      (isVecUncorrelated_mulVec_left hk_lp (hstep_lp m) (huncorr m (Nat.lt_of_succ_lt hm)) W)
      (hstep_uncorr (k + 1) m hm)⟩
    · have hW_int : ∀ i, Integrable (fun ω ↦ (W *ᵥ rcdNoiseLinear W θHat eps k ω) i) P :=
        fun i ↦ (memLp_mulVec W hk_lp i).integrable one_le_two
      have hs_int : ∀ i, Integrable (fun ω ↦ θHat (k + 1) i * eps i (k + 1) ω) P :=
        fun i ↦ (hstep_lp (k + 1) i).integrable one_le_two
      have hs_mean : vecMean P (fun ω i ↦ θHat (k + 1) i * eps i (k + 1) ω) = 0 := by
        ext i; simp [vecMean_apply, integral_const_mul, wgn_integral_eq_zero heps i (k + 1)]
      rw [vecMean_add hW_int hs_int, vecMean_mulVec W (fun i ↦ (hGk.eval i).integrable), hmean,
        Matrix.mulVec_zero, hs_mean, add_zero]
    · rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec W hk_lp) (hstep_lp (k + 1))
        (isVecUncorrelated_mulVec_left hk_lp (hstep_lp (k + 1))
          (huncorr (k + 1) (Nat.lt_succ_self k)) W),
        vecCov_mulVec W hk_lp, hcov, hstep_cov (k + 1), rcdCov_succ]

private lemma rcdShifted_gaussian (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) (c : Fin N → ℝ) :
    HasGaussianLaw (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) P ∧
      vecMean P (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) = c ∧
      vecCov P (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) = rcdCov W θHat k ∧
      ∀ i, HasLaw (fun ω ↦ (c + rcdNoiseLinear W θHat eps k ω) i)
        (gaussianReal (c i) (rcdCov W θHat k i i).toNNReal) P := by
  have : IsProbabilityMeasure P := heps.prob
  have hN := rcdNoiseLinear_hasGaussianLaw W θHat heps k
  obtain ⟨hm0, hcov0, _⟩ := rcdNoiseLinear_moments W θHat heps k
  have h1 : HasGaussianLaw (fun _ : Ω ↦ (1 : ℝ)) P :=
    (⟨aemeasurable_const, by simp [Measure.map_const, gaussianReal_zero_var]⟩ :
      HasLaw (fun _ : Ω ↦ (1 : ℝ)) (gaussianReal 1 0) P).hasGaussianLaw
  have hc : HasGaussianLaw (fun _ : Ω ↦ c) P := by
    simpa using h1.map_fun (ContinuousLinearMap.pi fun i : Fin N ↦ c i • ContinuousLinearMap.id ℝ ℝ)
  have hG : HasGaussianLaw (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) P :=
    (IndepFun.hasGaussianLaw hc hN (indepFun_const_left c _)).fun_add
  have hmean : vecMean P (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) = c := by
    rw [vecMean_add (X := fun _ ↦ c) (fun _ ↦ integrable_const _) (fun i ↦ (hN.eval i).integrable),
      vecMean_const, hm0, add_zero]
  have hcov : vecCov P (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) = rcdCov W θHat k := by
    have hcomm : (fun ω ↦ c + rcdNoiseLinear W θHat eps k ω) =
        fun ω ↦ rcdNoiseLinear W θHat eps k ω + c := by ext ω i; exact add_comm _ _
    rw [hcomm, vecCov_add_const (fun i ↦ (hN.eval i).integrable), hcov0]
  refine ⟨hG, hmean, hcov, fun i ↦ ?_⟩
  have hGi := hG.eval i
  have hmi : ∫ ω, (c + rcdNoiseLinear W θHat eps k ω) i ∂P = c i := by
    simpa [vecMean_apply] using congrFun hmean i
  have hvi : Var[fun ω ↦ (c + rcdNoiseLinear W θHat eps k ω) i; P] = rcdCov W θHat k i i := by
    have hc := congrFun (congrFun hcov i) i
    rwa [vecCov_apply, covariance_self hGi.aemeasurable] at hc
  exact ⟨hGi.aemeasurable, by rw [hGi.map_eq_gaussianReal, hmi, hvi]⟩

/-- Joint Gaussian law of `rcdWGN_H1` at time $k$ (Section 6.1, eq. (799)). -/
theorem rcdWGN_H1_hasGaussianLaw (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    HasGaussianLaw (rcdWGN_H1 W θHat eps k) P :=
  funext (rcdWGN_H1_eq_mean_add_noise W θHat eps k) ▸ (rcdShifted_gaussian W θHat heps k _).1

/-- Joint Gaussian law of `rcdWGN_H0` at time $k$ (Section 6.1, eq. (799)). -/
theorem rcdWGN_H0_hasGaussianLaw (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    HasGaussianLaw (rcdWGN_H0 W θHat eps k) P :=
  funext (rcdWGN_H0_eq_neg_mean_add_noise W θHat eps k) ▸ (rcdShifted_gaussian W θHat heps k _).1

/-- Mean vector $\mathbb{E}_{H_1}[l(k)] = \mu(k)$ of `rcdWGN_H1` (eq. (803)). -/
theorem rcdWGN_H1_vecMean (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    vecMean P (rcdWGN_H1 W θHat eps k) = rcdMean W θHat k :=
  funext (rcdWGN_H1_eq_mean_add_noise W θHat eps k) ▸ (rcdShifted_gaussian W θHat heps k _).2.1

/-- Mean vector $\mathbb{E}_{H_0}[l(k)] = -\mu(k)$ of `rcdWGN_H0`. -/
theorem rcdWGN_H0_vecMean (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    vecMean P (rcdWGN_H0 W θHat eps k) = -rcdMean W θHat k :=
  funext (rcdWGN_H0_eq_neg_mean_add_noise W θHat eps k) ▸ (rcdShifted_gaussian W θHat heps k _).2.1

/-- Covariance matrix $\mathrm{Cov}_{H_1}[l(k)] = \Omega(k)$ of `rcdWGN_H1` (eq. (804)). -/
theorem rcdWGN_H1_vecCov (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    vecCov P (rcdWGN_H1 W θHat eps k) = rcdCov W θHat k :=
  funext (rcdWGN_H1_eq_mean_add_noise W θHat eps k) ▸ (rcdShifted_gaussian W θHat heps k _).2.2.1

/-- Covariance matrix $\mathrm{Cov}_{H_0}[l(k)] = \Omega(k)$ of `rcdWGN_H0` (eq. (804)). -/
theorem rcdWGN_H0_vecCov (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) :
    vecCov P (rcdWGN_H0 W θHat eps k) = rcdCov W θHat k :=
  funext (rcdWGN_H0_eq_neg_mean_add_noise W θHat eps k) ▸
    (rcdShifted_gaussian W θHat heps k _).2.2.1

/-- Scalar marginal law $l_i(k) \sim \mathcal{N}(\mu_i(k), \Omega_{ii}(k))$ under $H_1$ (L858). -/
theorem rcdWGN_H1_coord_hasLaw (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) (i : Fin N) :
    HasLaw (fun ω ↦ rcdWGN_H1 W θHat eps k ω i)
      (gaussianReal (rcdMean W θHat k i) (rcdCov W θHat k i i).toNNReal) P := by
  simp_rw [rcdWGN_H1_eq_mean_add_noise W θHat eps k]
  exact (rcdShifted_gaussian W θHat heps k _).2.2.2 i

/-- Scalar marginal law $l_i(k) \sim \mathcal{N}(-\mu_i(k), \Omega_{ii}(k))$ under $H_0$. -/
theorem rcdWGN_H0_coord_hasLaw (W : Matrix (Fin N) (Fin N) ℝ) (θHat : ℕ → Fin N → ℝ)
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps) (k : ℕ) (i : Fin N) :
    HasLaw (fun ω ↦ rcdWGN_H0 W θHat eps k ω i)
      (gaussianReal (-rcdMean W θHat k i) (rcdCov W θHat k i i).toNNReal) P := by
  simp_rw [rcdWGN_H0_eq_neg_mean_add_noise W θHat eps k]
  exact (rcdShifted_gaussian W θHat heps k _).2.2.2 i

private lemma hasLaw_standardize_gaussianReal {X : Ω → ℝ} {μ v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal μ v.toNNReal) P) :
    HasLaw (fun ω ↦ (X ω - μ) / Real.sqrt v) (gaussianReal 0 1) P := by
  have hd := gaussianReal_div_const (gaussianReal_sub_const hX μ) (Real.sqrt v)
  have hv_nn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hsq : (.mk (Real.sqrt v ^ 2) (sq_nonneg _) : ℝ≥0) = v.toNNReal := by
    ext; simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  simpa [sub_self, zero_div, hsq, div_self hv_nn] using hd

private lemma measureReal_ge_eq_gaussianQ {X : Ω → ℝ} {μ v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal μ v.toNNReal) P) (γ : ℝ) :
    P.real {ω | γ ≤ X ω} = gaussianQ ((γ - μ) / Real.sqrt v) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hZ := hasLaw_standardize_gaussianReal hv hX
  have hset : {ω | γ ≤ X ω} =
      (fun ω ↦ (X ω - μ) / Real.sqrt v) ⁻¹' Set.Ici ((γ - μ) / Real.sqrt v) := by
    ext ω; change γ ≤ X ω ↔ (γ - μ) / Real.sqrt v ≤ (X ω - μ) / Real.sqrt v
    rw [div_le_div_iff_of_pos_right hs, sub_le_sub_iff_right]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [hset, Measure.real, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici,
    hZ.map_eq, ← measure_congr Ioi_ae_eq_Ici, ← Measure.real, ← gaussianQ_eq_measureReal_Ioi]

private lemma measureReal_lt_eq_gaussianQ {X : Ω → ℝ} {μ v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (gaussianReal μ v.toNNReal) P) (γ : ℝ) :
    P.real {ω | X ω < γ} = gaussianQ ((-γ + μ) / Real.sqrt v) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hZ : HasLaw (-fun ω ↦ (X ω - μ) / Real.sqrt v) (gaussianReal 0 1) P := by
    simpa using gaussianReal_neg (hasLaw_standardize_gaussianReal hv hX)
  have hset : {ω | X ω < γ} =
      (-fun ω ↦ (X ω - μ) / Real.sqrt v) ⁻¹' Set.Ioi ((-γ + μ) / Real.sqrt v) := by
    ext ω; change X ω < γ ↔ (-γ + μ) / Real.sqrt v < -((X ω - μ) / Real.sqrt v)
    rw [show (-γ + μ) / Real.sqrt v = -((γ - μ) / Real.sqrt v) by ring, neg_lt_neg_iff,
      div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right]
  rw [hset, Measure.real, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
    hZ.map_eq, ← Measure.real, ← gaussianQ_eq_measureReal_Ioi]

/-- Exact `gaussianQ` expression for `probFalseAlarm` of `rcdWGN_H0` whenever $\Omega_{ii}(k) > 0$.
-/
theorem probFalseAlarm_rcdWGN_H0_eq_gaussianQ (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (γ : ℝ) (i : Fin N) (k : ℕ) (hpos : 0 < rcdCov W θHat k i i) :
    probFalseAlarm P γ (rcdWGN_H0 W θHat eps) i k =
      gaussianQ ((γ + rcdMean W θHat k i) / Real.sqrt (rcdCov W θHat k i i)) := by
  rw [probFalseAlarm_def, measureReal_ge_eq_gaussianQ hpos
    (rcdWGN_H0_coord_hasLaw W θHat heps k i) γ, sub_neg_eq_add]

/-- Exact `gaussianQ` expression for `probMiss` of `rcdWGN_H1` whenever $\Omega_{ii}(k) > 0$
(eq. (860)). -/
theorem probMiss_rcdWGN_H1_eq_gaussianQ (W : Matrix (Fin N) (Fin N) ℝ)
    (θHat : ℕ → Fin N → ℝ) {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (γ : ℝ) (i : Fin N) (k : ℕ) (hpos : 0 < rcdCov W θHat k i i) :
    probMiss P γ (rcdWGN_H1 W θHat eps) i k =
      gaussianQ ((-γ + rcdMean W θHat k i) / Real.sqrt (rcdCov W θHat k i i)) := by
  rw [probMiss_def, measureReal_lt_eq_gaussianQ hpos (rcdWGN_H1_coord_hasLaw W θHat heps k i) γ]

/-- Exact `gaussianQ` expression for `probFalseAlarm` of Cholesky-whitened `rcdStateH0`. -/
theorem probFalseAlarm_rcdStateH0_eq_gaussianQ (W : Matrix (Fin N) (Fin N) ℝ)
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ)
    (γ : ℝ) (i : Fin N) (k : ℕ) (hpos : 0 < rcdCov W (whitenedSignal P n hn θ) k i i) :
    probFalseAlarm P γ (rcdStateH0 W P n hn θ) i k =
      gaussianQ ((γ + rcdMean W (whitenedSignal P n hn θ) k i) /
        Real.sqrt (rcdCov W (whitenedSignal P n hn θ) k i i)) :=
  probFalseAlarm_rcdWGN_H0_eq_gaussianQ W _ (whitenedObsH0_isStandardGaussianWGN hn) γ i k hpos

/-- Exact `gaussianQ` expression for `probMiss` of Cholesky-whitened `rcdStateH1` (eq. (860)). -/
theorem probMiss_rcdStateH1_eq_gaussianQ (W : Matrix (Fin N) (Fin N) ℝ)
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (θ : Fin N → ℕ → ℝ)
    (γ : ℝ) (i : Fin N) (k : ℕ) (hpos : 0 < rcdCov W (whitenedSignal P n hn θ) k i i) :
    probMiss P γ (rcdStateH1 W P n hn θ) i k =
      gaussianQ ((-γ + rcdMean W (whitenedSignal P n hn θ) k i) /
        Real.sqrt (rcdCov W (whitenedSignal P n hn θ) k i i)) := by
  rw [rcdStateH1_eq_rcdWGN_H1]
  exact probMiss_rcdWGN_H1_eq_gaussianQ W _ (whitenedObsH0_isStandardGaussianWGN hn) γ i k hpos

end GaussianRCD

/-! ### 3. Theorem 3: Asymptotic Performance of Local RCD Detectors -/

/-- Asymptotic false-alarm rate $\beta_F$ of Theorem 3 (Section 6.1, eq. (753)). -/
def betaFalseAlarm (α γ : ℝ) (N : ℕ) : TimeScaling → ℝ
  | .regimeA => α / 8
  | .regimeB => -Real.log (gaussianQ (Real.sqrt α / 2 + γ * (N : ℝ) / Real.sqrt α))

@[simp] theorem betaFalseAlarm_regimeA (α γ : ℝ) (N : ℕ) : betaFalseAlarm α γ N .regimeA = α / 8 :=
  by rfl

@[simp] theorem betaFalseAlarm_regimeB (α γ : ℝ) (N : ℕ) :
    betaFalseAlarm α γ N .regimeB =
      -Real.log (gaussianQ (Real.sqrt α / 2 + γ * (N : ℝ) / Real.sqrt α)) := by rfl

/-- Asymptotic miss rate $\beta_M$ of Theorem 3 (Section 6.1, eq. (756)). -/
def betaMiss (α γ : ℝ) (N : ℕ) : TimeScaling → ℝ
  | .regimeA => α / 8
  | .regimeB => -Real.log (gaussianQ (Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α))

@[simp] theorem betaMiss_regimeA (α γ : ℝ) (N : ℕ) : betaMiss α γ N .regimeA = α / 8 := by rfl

@[simp] theorem betaMiss_regimeB (α γ : ℝ) (N : ℕ) :
    betaMiss α γ N .regimeB =
      -Real.log (gaussianQ (Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α)) := by rfl

/-- Strict positivity $\beta_F > 0$ for $\alpha > 0$ (Section 6.1, L734). -/
theorem betaFalseAlarm_pos {α : ℝ} (hα : 0 < α) (γ : ℝ) (N : ℕ) (reg : TimeScaling) :
    0 < betaFalseAlarm α γ N reg := by
  cases reg with
  | regimeA => simp only [betaFalseAlarm_regimeA]; linarith
  | regimeB => exact neg_pos.mpr (Real.log_neg (gaussianQ_pos _) (gaussianQ_lt_one _))

/-- Strict positivity $\beta_M > 0$ for $\alpha > 0$ (Section 6.1, L734). -/
theorem betaMiss_pos {α : ℝ} (hα : 0 < α) (γ : ℝ) (N : ℕ) (reg : TimeScaling) :
    0 < betaMiss α γ N reg := by
  cases reg with
  | regimeA => simp only [betaMiss_regimeA]; linarith
  | regimeB => exact neg_pos.mpr (Real.log_neg (gaussianQ_pos _) (gaussianQ_lt_one _))

/-- Asymptotic error floor $\mathbb{P}_F(\gamma)$ in regime (b) (Section 6.1, L882). -/
def asymptoticProbFalseAlarm (α : ℝ) (N : ℕ) (γ : ℝ) : ℝ :=
  gaussianQ (Real.sqrt α / 2 + γ * (N : ℝ) / Real.sqrt α)

theorem asymptoticProbFalseAlarm_def (α : ℝ) (N : ℕ) (γ : ℝ) :
    asymptoticProbFalseAlarm α N γ =
      gaussianQ (Real.sqrt α / 2 + γ * (N : ℝ) / Real.sqrt α) := by rfl

/-- Asymptotic error floor $\mathbb{P}_M(\gamma)$ in regime (b) (Section 6.1, L882). -/
def asymptoticProbMiss (α : ℝ) (N : ℕ) (γ : ℝ) : ℝ :=
  gaussianQ (Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α)

theorem asymptoticProbMiss_def (α : ℝ) (N : ℕ) (γ : ℝ) :
    asymptoticProbMiss α N γ =
      gaussianQ (Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α) := by rfl

/-- Scaled consensus limit for the RCD mean $\mu_i(k) / f(k) \to \alpha / (2 N)$ (eq. (842)). -/
theorem rcdMean_tendsto_div {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {θHat : ℕ → Fin N → ℝ}
    {α : ℝ} {reg : TimeScaling} (hW : HasConsensusEigenDecomp W)
    (hE : HasEnergyGrowth θHat α reg) (i : Fin N) :
    Tendsto (fun k ↦ rcdMean W θHat k i / reg.eval k) atTop (𝓝 (α / (2 * (N : ℝ)))) := by
  have : Nonempty (Fin N) := ⟨i⟩
  have hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ j : Fin N, (θHat m j) ^ 2 / 2) -
      (α / 2) * reg.eval k) =o[atTop] reg.eval := by
    refine (hE.littleO.const_mul_left (1 / 2 : ℝ)).congr' (Eventually.of_forall fun k ↦ ?_)
      EventuallyEq.rfl
    simp only [← Finset.sum_div]; ring
  simpa [rcdMean_def, div_div] using
    lemma1_consensus_recursion_entry hW (fun _ _ ↦ by positivity) hsum i

/-- Scaled consensus limit for the diagonal RCD variance $\Omega_{ii}(k) / f(k) \to \alpha / N^2$
(eq. (852)). -/
theorem rcdCov_diag_tendsto_div {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {θHat : ℕ → Fin N → ℝ}
    {α : ℝ} {reg : TimeScaling} (hW : HasConsensusEigenDecomp W)
    (hE : HasEnergyGrowth θHat α reg) (i : Fin N) :
    Tendsto (fun k ↦ rcdCov W θHat k i i / reg.eval k) atTop (𝓝 (α / (N : ℝ) ^ 2)) := by
  have : Nonempty (Fin N × Fin N) := ⟨(i, i)⟩
  let u : ℕ → Fin N × Fin N → ℝ := fun m ↦ (Matrix.diagonal fun j ↦ (θHat m j) ^ 2).vec
  have hu_nonneg : ∀ k p, 0 ≤ u k p := fun k ⟨a, b⟩ ↦ by
    simp only [u, Matrix.vec, Matrix.diagonal_apply]; split_ifs <;> positivity
  have hu_sum : ∀ m, ∑ p : Fin N × Fin N, u m p = ∑ j : Fin N, (θHat m j) ^ 2 := fun m ↦ by
    simp [u, Fintype.sum_prod_type, Matrix.diagonal_apply]
  have hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ p, u m p) - α * reg.eval k)
      =o[atTop] reg.eval := by simpa only [hu_sum] using hE.littleO
  have hlim := lemma1_consensus_recursion_entry hW.kronecker hu_nonneg hsum (i, i)
  have hcard : (Fintype.card (Fin N × Fin N) : ℝ) = (N : ℝ) ^ 2 := by simp [Fintype.card_prod, sq]
  refine (hcard ▸ hlim).congr fun k ↦ ?_
  have hv := congrFun (vec_rcdCov_eq_consensusRec W θHat k) (i, i)
  simpa [u, Matrix.vec] using congrArg (· / reg.eval k) hv.symm

/-- Eventual strict positivity $\Omega_{ii}(k) > 0$ under `HasConsensusEigenDecomp` and
`HasEnergyGrowth`. -/
theorem eventually_rcdCov_diag_pos {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {α : ℝ} {reg : TimeScaling}
    (hW : HasConsensusEigenDecomp W) (hE : HasEnergyGrowth θHat α reg) (i : Fin N) :
    ∀ᶠ k in atTop, 0 < rcdCov W θHat k i i := by
  have hpos : 0 < α / (N : ℝ) ^ 2 := div_pos hE.alpha_pos (sq_pos_of_pos (Nat.cast_pos.mpr i.pos))
  filter_upwards [(rcdCov_diag_tendsto_div hW hE i).eventually (eventually_gt_nhds hpos)] with k hk
  exact (div_pos_iff_of_pos_right (reg.eval_pos k)).mp hk

private lemma tendsto_gaussianQ_regimeB_aux {μ Ωii : ℕ → ℝ} {α : ℝ} (c : ℝ) {N : ℕ}
    (hα : 0 < α) (hN : 0 < N) (hμ : Tendsto μ atTop (𝓝 (α / (2 * (N : ℝ)))))
    (hΩ : Tendsto Ωii atTop (𝓝 (α / (N : ℝ) ^ 2))) :
    Tendsto (fun k ↦ gaussianQ ((c + μ k) / Real.sqrt (Ωii k))) atTop
      (𝓝 (gaussianQ (Real.sqrt α / 2 + c * (N : ℝ) / Real.sqrt α))) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt : Real.sqrt (α / (N : ℝ) ^ 2) = Real.sqrt α / (N : ℝ) := by
    rw [Real.sqrt_div hα.le, Real.sqrt_sq hNr.le]
  have harg := ((tendsto_const_nhds (x := c)).add hμ).div
    (hsqrt ▸ (Real.continuous_sqrt.tendsto _).comp hΩ) (div_pos hsa hNr).ne'
  have halg : (c + α / (2 * (N : ℝ))) / (Real.sqrt α / (N : ℝ)) =
      Real.sqrt α / 2 + c * (N : ℝ) / Real.sqrt α := by
    have := Real.mul_self_sqrt hα.le; field_simp [hNr.ne', hsa.ne']; nlinarith
  exact (continuous_gaussianQ.tendsto _).comp (halg ▸ harg)

private lemma tendsto_neg_log_gaussianQ_shifted {μ Ωii : ℕ → ℝ} {α : ℝ} (c : ℝ) {N : ℕ}
    {reg : TimeScaling} (hα : 0 < α) (hN : 0 < N)
    (hμ : Tendsto (fun k ↦ μ k / reg.eval k) atTop (𝓝 (α / (2 * (N : ℝ)))))
    (hΩ : Tendsto (fun k ↦ Ωii k / reg.eval k) atTop (𝓝 (α / (N : ℝ) ^ 2))) :
    Tendsto (fun k ↦ -Real.log (gaussianQ ((c + μ k) / Real.sqrt (Ωii k))) / reg.eval k) atTop
      (𝓝 (betaFalseAlarm α c N reg)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  cases reg with
  | regimeB =>
    simp only [TimeScaling.eval_regimeB, div_one, betaFalseAlarm_regimeB] at hμ hΩ ⊢
    exact ((Real.continuousAt_log (gaussianQ_pos _).ne').tendsto.comp
      (tendsto_gaussianQ_regimeB_aux c hα hN hμ hΩ)).neg
  | regimeA =>
    simp only [TimeScaling.eval_regimeA, betaFalseAlarm_regimeA] at hμ hΩ ⊢
    let v : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let u : ℕ → ℝ := fun k ↦ (c / v k + μ k / v k) / Real.sqrt (Ωii k / v k)
    have hv_atTop : Tendsto v atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsqrt : Real.sqrt (α / (N : ℝ) ^ 2) = Real.sqrt α / (N : ℝ) := by
      rw [Real.sqrt_div hα.le, Real.sqrt_sq hNr.le]
    have hu_raw : Tendsto u atTop (𝓝 ((0 + α / (2 * (N : ℝ))) / (Real.sqrt α / (N : ℝ)))) :=
      (((tendsto_const_nhds (x := c)).div_atTop hv_atTop).add hμ).div
        (hsqrt ▸ (Real.continuous_sqrt.tendsto _).comp hΩ) (div_pos hsa hNr).ne'
    have hu_lim : (0 + α / (2 * (N : ℝ))) / (Real.sqrt α / (N : ℝ)) = Real.sqrt α / 2 := by
      have := Real.mul_self_sqrt hα.le; field_simp [hNr.ne', hsa.ne']; nlinarith
    have hl2 := lemma2_gaussianQ_asymptotic_eventually (div_pos hsa zero_lt_two)
      (hu_lim ▸ hu_raw) hv_atTop
    rw [show (Real.sqrt α / 2) ^ 2 / 2 = α / 8 by rw [div_pow, Real.sq_sqrt hα.le]; ring] at hl2
    refine hl2.congr' ?_
    filter_upwards [hΩ.eventually (eventually_gt_nhds (div_pos hα (sq_pos_of_pos hNr)))] with k hk
    have hvk : 0 < v k := by positivity
    have hΩk : 0 < Ωii k := (div_pos_iff_of_pos_right hvk).mp hk
    have harg : u k * Real.sqrt (v k) = (c + μ k) / Real.sqrt (Ωii k) := by
      dsimp only [u]; rw [Real.sqrt_div hΩk.le]
      have hsvk : Real.sqrt (v k) ≠ 0 := (Real.sqrt_pos.mpr hvk).ne'
      have hsΩk : Real.sqrt (Ωii k) ≠ 0 := (Real.sqrt_pos.mpr hΩk).ne'
      field_simp [hvk.ne', hsvk, hsΩk]; rw [Real.sq_sqrt hvk.le]; ring
    rw [harg]

section Theorem3
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}

/-- Regime-(b) false-alarm probability floor limit for `rcdWGN_H0`. -/
theorem rcdWGN_probFalseAlarm_tendsto_regimeB {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {eps : Fin N → ℕ → Ω → ℝ} {α : ℝ} (heps : IsStandardGaussianWGN P eps)
    (hW : HasConsensusEigenDecomp W) (hE : HasEnergyGrowth θHat α .regimeB) (γ : ℝ) (i : Fin N) :
    Tendsto (probFalseAlarm P γ (rcdWGN_H0 W θHat eps) i) atTop
      (𝓝 (asymptoticProbFalseAlarm α N γ)) := by
  refine (tendsto_gaussianQ_regimeB_aux γ hE.alpha_pos i.pos
    (by simpa using rcdMean_tendsto_div hW hE i)
    (by simpa using rcdCov_diag_tendsto_div hW hE i)).congr' ?_
  filter_upwards [eventually_rcdCov_diag_pos hW hE i] with k hk
  exact (probFalseAlarm_rcdWGN_H0_eq_gaussianQ W θHat heps γ i k hk).symm

/-- Regime-(b) miss probability floor limit for `rcdWGN_H1`. -/
theorem rcdWGN_probMiss_tendsto_regimeB {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {eps : Fin N → ℕ → Ω → ℝ} {α : ℝ} (heps : IsStandardGaussianWGN P eps)
    (hW : HasConsensusEigenDecomp W) (hE : HasEnergyGrowth θHat α .regimeB) (γ : ℝ) (i : Fin N) :
    Tendsto (probMiss P γ (rcdWGN_H1 W θHat eps) i) atTop (𝓝 (asymptoticProbMiss α N γ)) := by
  have hQ := tendsto_gaussianQ_regimeB_aux (-γ) hE.alpha_pos i.pos
    (by simpa using rcdMean_tendsto_div hW hE i) (by simpa using rcdCov_diag_tendsto_div hW hE i)
  rw [asymptoticProbMiss_def, show Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α =
      Real.sqrt α / 2 + -γ * (N : ℝ) / Real.sqrt α by ring]
  refine hQ.congr' ?_
  filter_upwards [eventually_rcdCov_diag_pos hW hE i] with k hk
  exact (probMiss_rcdWGN_H1_eq_gaussianQ W θHat heps γ i k hk).symm

/-- WGN-level **Theorem 3** false-alarm rate: $-\log \mathbb{P}_{F,i}(k) / f(k) \to \beta_F$. -/
theorem theorem3_wgn_falseAlarm_asymptotic {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {eps : Fin N → ℕ → Ω → ℝ} {α : ℝ} {reg : TimeScaling}
    (heps : IsStandardGaussianWGN P eps) (hW : HasConsensusEigenDecomp W)
    (hE : HasEnergyGrowth θHat α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probFalseAlarm P γ (rcdWGN_H0 W θHat eps) i k) / reg.eval k)
      atTop (𝓝 (betaFalseAlarm α γ N reg)) := by
  refine (tendsto_neg_log_gaussianQ_shifted γ hE.alpha_pos i.pos
    (rcdMean_tendsto_div hW hE i) (rcdCov_diag_tendsto_div hW hE i)).congr' ?_
  filter_upwards [eventually_rcdCov_diag_pos hW hE i] with k hk
  rw [probFalseAlarm_rcdWGN_H0_eq_gaussianQ W θHat heps γ i k hk]

/-- WGN-level **Theorem 3** miss rate: $-\log \mathbb{P}_{M,i}(k) / f(k) \to \beta_M$. -/
theorem theorem3_wgn_miss_asymptotic {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {eps : Fin N → ℕ → Ω → ℝ} {α : ℝ} {reg : TimeScaling}
    (heps : IsStandardGaussianWGN P eps) (hW : HasConsensusEigenDecomp W)
    (hE : HasEnergyGrowth θHat α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probMiss P γ (rcdWGN_H1 W θHat eps) i k) / reg.eval k)
      atTop (𝓝 (betaMiss α γ N reg)) := by
  have hbeta : betaFalseAlarm α (-γ) N reg = betaMiss α γ N reg := by
    cases reg <;> simp [sub_eq_add_neg, neg_mul, neg_div]
  rw [← hbeta]
  refine (tendsto_neg_log_gaussianQ_shifted (-γ) hE.alpha_pos i.pos
    (rcdMean_tendsto_div hW hE i) (rcdCov_diag_tendsto_div hW hE i)).congr' ?_
  filter_upwards [eventually_rcdCov_diag_pos hW hE i] with k hk
  rw [probMiss_rcdWGN_H1_eq_gaussianQ W θHat heps γ i k hk]

/-- Combined WGN-level **Theorem 3** asymptotic performance of local RCD detectors. -/
theorem theorem3_wgn_rcd_asymptotic_performance {W : Matrix (Fin N) (Fin N) ℝ}
    {θHat : ℕ → Fin N → ℝ} {eps : Fin N → ℕ → Ω → ℝ} {α : ℝ} {reg : TimeScaling}
    (heps : IsStandardGaussianWGN P eps) (hW : HasConsensusEigenDecomp W)
    (hE : HasEnergyGrowth θHat α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probFalseAlarm P γ (rcdWGN_H0 W θHat eps) i k) / reg.eval k)
        atTop (𝓝 (betaFalseAlarm α γ N reg)) ∧
      Tendsto (fun k ↦ -Real.log (probMiss P γ (rcdWGN_H1 W θHat eps) i k) / reg.eval k)
        atTop (𝓝 (betaMiss α γ N reg)) :=
  ⟨theorem3_wgn_falseAlarm_asymptotic heps hW hE γ i,
    theorem3_wgn_miss_asymptotic heps hW hE γ i⟩

/-- Regime-(b) false-alarm probability floor limit $\mathbb{P}_{F,i}(k) \to \mathbb{P}_F(\gamma)$
for Cholesky-whitened RCD (Section 6.1, L735 & L882). -/
theorem probFalseAlarm_tendsto_regimeB {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin N → ℕ → Ω → ℝ} {θ : Fin N → ℕ → ℝ} {α : ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (hGW : Assumption2 G W) (hE : HasEnergyGrowth (whitenedSignal P n hn θ) α .regimeB)
    (γ : ℝ) (i : Fin N) :
    Tendsto (probFalseAlarm P γ (rcdStateH0 W P n hn θ) i) atTop
      (𝓝 (asymptoticProbFalseAlarm α N γ)) :=
  rcdWGN_probFalseAlarm_tendsto_regimeB (whitenedObsH0_isStandardGaussianWGN hn) hGW.eigenDecomp
    hE γ i

/-- Regime-(b) miss probability floor limit $\mathbb{P}_{M,i}(k) \to \mathbb{P}_M(\gamma)$
for Cholesky-whitened RCD (Section 6.1, L735 & L882). -/
theorem probMiss_tendsto_regimeB {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin N → ℕ → Ω → ℝ} {θ : Fin N → ℕ → ℝ} {α : ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (hGW : Assumption2 G W) (hE : HasEnergyGrowth (whitenedSignal P n hn θ) α .regimeB)
    (γ : ℝ) (i : Fin N) :
    Tendsto (probMiss P γ (rcdStateH1 W P n hn θ) i) atTop (𝓝 (asymptoticProbMiss α N γ)) :=
  rcdStateH1_eq_rcdWGN_H1 W P n hn θ ▸
    rcdWGN_probMiss_tendsto_regimeB (whitenedObsH0_isStandardGaussianWGN hn) hGW.eigenDecomp hE γ i

/-- **Theorem 3 (False-alarm rate)** (`\label{theorem:energy_theorem}`, eqs. (731) & (753)). -/
theorem theorem3_falseAlarm_asymptotic {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin N → ℕ → Ω → ℝ} {θ : Fin N → ℕ → ℝ} {α : ℝ} {reg : TimeScaling}
    (hn : HasSpatiallyIndepGaussianNoise P n) (hGW : Assumption2 G W)
    (hE : HasEnergyGrowth (whitenedSignal P n hn θ) α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probFalseAlarm P γ (rcdStateH0 W P n hn θ) i k) / reg.eval k)
      atTop (𝓝 (betaFalseAlarm α γ N reg)) :=
  theorem3_wgn_falseAlarm_asymptotic (whitenedObsH0_isStandardGaussianWGN hn) hGW.eigenDecomp
    hE γ i

/-- **Theorem 3 (Miss rate)** (`\label{theorem:energy_theorem}`, eqs. (732) & (756)). -/
theorem theorem3_miss_asymptotic {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin N → ℕ → Ω → ℝ} {θ : Fin N → ℕ → ℝ} {α : ℝ} {reg : TimeScaling}
    (hn : HasSpatiallyIndepGaussianNoise P n) (hGW : Assumption2 G W)
    (hE : HasEnergyGrowth (whitenedSignal P n hn θ) α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probMiss P γ (rcdStateH1 W P n hn θ) i k) / reg.eval k)
      atTop (𝓝 (betaMiss α γ N reg)) :=
  rcdStateH1_eq_rcdWGN_H1 W P n hn θ ▸
    theorem3_wgn_miss_asymptotic (whitenedObsH0_isStandardGaussianWGN hn) hGW.eigenDecomp hE γ i

/-- **Theorem 3: Asymptotic performance of local RCD detectors**
(Section 6.1, eqs. (731)–(761)). -/
theorem theorem3_rcd_asymptotic_performance {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} {n : Fin N → ℕ → Ω → ℝ} {θ : Fin N → ℕ → ℝ} {α : ℝ}
    {reg : TimeScaling} (hn : HasSpatiallyIndepGaussianNoise P n) (hGW : Assumption2 G W)
    (hE : HasEnergyGrowth (whitenedSignal P n hn θ) α reg) (γ : ℝ) (i : Fin N) :
    Tendsto (fun k ↦ -Real.log (probFalseAlarm P γ (rcdStateH0 W P n hn θ) i k) / reg.eval k)
        atTop (𝓝 (betaFalseAlarm α γ N reg)) ∧
      Tendsto (fun k ↦ -Real.log (probMiss P γ (rcdStateH1 W P n hn θ) i k) / reg.eval k)
        atTop (𝓝 (betaMiss α γ N reg)) :=
  ⟨theorem3_falseAlarm_asymptotic hn hGW hE γ i, theorem3_miss_asymptotic hn hGW hE γ i⟩

end Theorem3

/-! ### 4. Threshold $\gamma$ Trade-Off and $N = 1$ Constant-Signal Specialization -/

/-- Increasing $\gamma$ strictly decreases the regime-(b) asymptotic false-alarm floor (L883). -/
theorem strictAnti_asymptoticProbFalseAlarm {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    StrictAnti (asymptoticProbFalseAlarm α N) := fun _ _ hlt ↦ by
  apply strictAnti_gaussianQ; rw [mul_div_assoc, mul_div_assoc]
  linarith [mul_lt_mul_of_pos_right hlt (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα))]

/-- Increasing $\gamma$ strictly increases the regime-(b) asymptotic miss floor (L883). -/
theorem strictMono_asymptoticProbMiss {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    StrictMono (asymptoticProbMiss α N) := fun _ _ hlt ↦ by
  apply strictAnti_gaussianQ; rw [mul_div_assoc, mul_div_assoc]
  linarith [mul_lt_mul_of_pos_right hlt (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα))]

/-- High-threshold false-alarm limit $\lim_{\gamma \to +\infty} \mathbb{P}_F(\gamma) = 0$
(eq. (885)). -/
theorem tendsto_asymptoticProbFalseAlarm_atTop {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    Tendsto (asymptoticProbFalseAlarm α N) atTop (𝓝 0) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) atTop atTop := tendsto_id
  refine tendsto_gaussianQ_atTop.comp ?_
  simpa only [mul_div_assoc] using tendsto_const_nhds.add_atTop
    (hid.atTop_mul_const (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα)))

/-- High-threshold miss limit $\lim_{\gamma \to +\infty} \mathbb{P}_M(\gamma) = 1$ (eq. (885)). -/
theorem tendsto_asymptoticProbMiss_atTop {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    Tendsto (asymptoticProbMiss α N) atTop (𝓝 1) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) atTop atTop := tendsto_id
  have hneg := tendsto_neg_atTop_atBot.comp
    (hid.atTop_mul_const (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα)))
  refine tendsto_gaussianQ_atBot.comp ?_
  simpa only [Function.comp_def, sub_eq_add_neg, mul_div_assoc] using
    tendsto_const_nhds.add_atBot hneg

/-- Low-threshold false-alarm limit $\lim_{\gamma \to -\infty} \mathbb{P}_F(\gamma) = 1$ (L887). -/
theorem tendsto_asymptoticProbFalseAlarm_atBot {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    Tendsto (asymptoticProbFalseAlarm α N) atBot (𝓝 1) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) atBot atBot := tendsto_id
  refine tendsto_gaussianQ_atBot.comp ?_
  simpa only [mul_div_assoc] using tendsto_const_nhds.add_atBot
    (hid.atBot_mul_const (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα)))

/-- Low-threshold miss limit $\lim_{\gamma \to -\infty} \mathbb{P}_M(\gamma) = 0$ (L887). -/
theorem tendsto_asymptoticProbMiss_atBot {α : ℝ} {N : ℕ} (hα : 0 < α) (hN : 0 < N) :
    Tendsto (asymptoticProbMiss α N) atBot (𝓝 0) := by
  have hid : Tendsto (fun γ : ℝ ↦ γ) atBot atBot := tendsto_id
  have hpos := tendsto_neg_atBot_atTop.comp
    (hid.atBot_mul_const (div_pos (Nat.cast_pos.mpr hN) (Real.sqrt_pos.mpr hα)))
  refine tendsto_gaussianQ_atTop.comp ?_
  simpa only [Function.comp_def, sub_eq_add_neg, mul_div_assoc] using
    tendsto_const_nhds.add_atTop hpos

/-- For $N = 1$, the empty simple graph $\bot$ and identity weight matrix $I_1$ satisfy
`Assumption2`. -/
theorem fin_one_assumption2 :
    Assumption2 (⊥ : SimpleGraph (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [assumption2_def, isNetworkSparse_def, hasConsensusEigenDecomp_def]
  refine ⟨inferInstance, ⟨fun i j ↦ Subsingleton.elim i j ▸ SimpleGraph.Reachable.refl i⟩,
    fun i j hij _ ↦ False.elim (hij (Subsingleton.elim i j)), 0, 0, ?_, fun j ↦ Fin.elim0 j, ?_⟩
  · rw [Matrix.isDisagreementBasis_def]
    refine ⟨fun j ↦ Fin.elim0 j, by ext j; exact Fin.elim0 j, ?_⟩
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
      Matrix.consensusProjMatrix_eq_one_sub_vecMulVec]
    simp [Matrix.vecMulVec_apply, Matrix.consensusUnitVec_apply]
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.vecMulVec_apply, Matrix.consensusUnitVec_apply]

section SingleAgentConstSignal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma scaledWGN_noiseCov_eq_diagonal {N : ℕ} {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (σ : ℝ) (i : Fin N) (k : ℕ) :
    noiseCov P (fun a t ω ↦ σ * eps a t ω) i k = Matrix.diagonal fun _ ↦ σ ^ 2 := by
  rw [noiseCov_def]
  exact scaledIndep_vecCov heps (fun r : Fin (k + 1) ↦ (i, r.1))
    (fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2) (fun _ ↦ σ)

/-- Scaled standard Gaussian white noise $n_i(k) = \sigma\,\epsilon_i(k)$ ($\sigma > 0$) on a
single agent ($N = 1$) satisfies `HasSpatiallyIndepGaussianNoise`. -/
theorem scaledWGN_hasSpatiallyIndepGaussianNoise {eps : Fin 1 → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) {σ : ℝ} (hσ : 0 < σ) :
    HasSpatiallyIndepGaussianNoise P (fun i k ω ↦ σ * eps i k ω) := by
  have : IsProbabilityMeasure P := heps.prob
  rw [hasSpatiallyIndepGaussianNoise_def]
  refine ⟨?_, ?_, fun i k ↦ by simp [integral_const_mul, wgn_integral_eq_zero heps i k],
    fun i k ↦ ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hS : S = {i₀} := Finset.ext fun j ↦
        ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim j i₀),
          fun hj ↦ Finset.mem_singleton.mp hj ▸ hi₀⟩
      subst hS; simp
  · intro i k
    let g : Fin (k + 1) → Fin 1 × ℕ := fun r ↦ (i, r.1)
    have hind : iIndepFun (fun (r : Fin (k + 1)) ω ↦ eps i r.1 ω) P :=
      heps.indep.precomp (g := g) fun _ _ hrs ↦ Fin.ext (Prod.mk.inj hrs).2
    simpa [Pi.smul_def, smul_eq_mul] using
      (iIndepFun.hasGaussianLaw (fun r : Fin (k + 1) ↦ (heps.law i r.1).hasGaussianLaw)
        hind).fun_smul σ
  · rw [scaledWGN_noiseCov_eq_diagonal heps σ i k]
    exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hσ

/-- Under $n_0(k) = \sigma\,\epsilon_0(k)$ ($\sigma > 0$), whitening $\theta_0(k) = A$ yields
$\widehat{\theta}_0(k) = A / \sigma$ at every step $k$. -/
theorem fin_one_constSignal_whitenedSignal_eq {eps : Fin 1 → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) (k : ℕ) (i : Fin 1) :
    whitenedSignal P (fun a t ω ↦ σ * eps a t ω)
        (scaledWGN_hasSpatiallyIndepGaussianNoise heps hσ) (fun _ _ ↦ A) k i = A / σ := by
  let hn := scaledWGN_hasSpatiallyIndepGaussianNoise heps hσ
  have hdiag : Matrix.diagonal (fun _ : Fin (k + 1) ↦ σ) =
      choleskyFactor P (fun a t ω ↦ σ * eps a t ω) i k (hn.posDef i k) := by
    refine eq_choleskyFactor_of_isPosDiagLowerTriangular _ _ i k (hn.posDef i k)
      (Matrix.isPosDiagLowerTriangular_diagonal_iff.mpr fun _ ↦ hσ) ?_
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      scaledWGN_noiseCov_eq_diagonal heps σ i k]
    ext r s; simp [Matrix.diagonal_apply, sq]
  have hinv : (Matrix.diagonal fun _ : Fin (k + 1) ↦ σ)⁻¹ =
      Matrix.diagonal fun _ : Fin (k + 1) ↦ σ⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs, hσ.ne']
  rw [whitenedSignal_apply, ← hdiag, whitenStep_def, hinv, Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- Cumulative energy growth in `regimeA` with $\alpha = A^2 / \sigma^2$ for the $N = 1$
constant-signal white-noise model (Section 6.1, L967). -/
theorem fin_one_constSignal_hasEnergyGrowth {eps : Fin 1 → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) {σ : ℝ} (hσ : 0 < σ) {A : ℝ} (hA : A ≠ 0) :
    HasEnergyGrowth
      (whitenedSignal P (fun i k ω ↦ σ * eps i k ω)
        (scaledWGN_hasSpatiallyIndepGaussianNoise heps hσ) (fun _ _ ↦ A))
      (A ^ 2 / σ ^ 2) .regimeA := by
  rw [hasEnergyGrowth_def]
  refine ⟨div_pos (sq_pos_of_ne_zero hA) (sq_pos_of_pos hσ), ?_⟩
  refine (Asymptotics.isLittleO_zero _ _).congr'
    (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  simp only [fin_one_constSignal_whitenedSignal_eq heps hσ A, div_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.card_range, one_smul, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, TimeScaling.eval_regimeA]
  ring

/-- **$N = 1$ constant-signal white Gaussian noise specialization of Theorem 3**
(Section 6.1, L967–969): detecting $\theta(k) = A \ne 0$ in white Gaussian noise
$n(k) = \sigma\,\epsilon(k) \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$) activates `regimeA` with
$\alpha = A^2 / \sigma^2$ and common error exponent $\beta_F = \beta_M = A^2 / (8 \sigma^2)$. -/
theorem fin_one_constSignal_asymptotic_performance {eps : Fin 1 → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) {σ : ℝ} (hσ : 0 < σ) {A : ℝ} (hA : A ≠ 0) (γ : ℝ) :
    let hn := scaledWGN_hasSpatiallyIndepGaussianNoise heps hσ
    let n : Fin 1 → ℕ → Ω → ℝ := fun i k ω ↦ σ * eps i k ω
    let θ : Fin 1 → ℕ → ℝ := fun _ _ ↦ A
    Tendsto
        (fun k ↦ -Real.log (probFalseAlarm P γ (rcdStateH0 1 P n hn θ) 0 k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) ∧
      Tendsto
        (fun k ↦ -Real.log (probMiss P γ (rcdStateH1 1 P n hn θ) 0 k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) := by
  dsimp only
  have hthm := theorem3_rcd_asymptotic_performance
    (scaledWGN_hasSpatiallyIndepGaussianNoise heps hσ) fin_one_assumption2
    (fin_one_constSignal_hasEnergyGrowth heps hσ hA) γ 0
  have hexp : A ^ 2 / σ ^ 2 / 8 = A ^ 2 / (8 * σ ^ 2) := by ring
  simpa only [TimeScaling.eval_regimeA, betaFalseAlarm_regimeA, betaMiss_regimeA, hexp] using hthm

end SingleAgentConstSignal

end Papers.arxiv_2304_07225
