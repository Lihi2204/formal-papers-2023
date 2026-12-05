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

public import Papers.arxiv_2304_07225.ARMAPolesEnergy
public import Papers.arxiv_2304_07225.LaplacianConsensus
public import Papers.arxiv_2304_07225.RCDAsymptotics

/-!
# End-to-End ARMA RCD Synthesis and Section 7 DC-Level Regimes

This module combines the recursive Cholesky factorization (Theorem 1), constant-memory ARMA
whitening filter (Theorem 2), asymptotic local RCD performance (Theorem 3), ARMA pole-residue
asymptotic energy (Theorem 4), weakly vs. strongly informative agent behavior (Section 6.3), and
Xiao–Boyd Laplacian consensus (`LaplacianConsensus.lean`) to formalize:

1. End-to-end asymptotic performance of the constant-memory ARMA RCD detector (`armaRCDH0`,
   `armaRCDH1`, `theorem_arma_rcd_asymptotic_performance`, `theorem_arma_rcd_muted_regimeA`).
2. Section 7 DC-level detection in ARMA(1, 1) noise (`dcLevelARMA`, `dcTransferDenom`,
   `dcTransferNum`): regime (a) exponential decay at rate $A^2 / (8 \sigma^2)$ (Section 7.1,
   eq. (1159)) and regime (b) positive error floors at $\alpha = \sum_{i=1}^N \frac{A^2}{\sigma^2
   (1 - b_i^2)}$ (Section 7.2, eqs. (1172) & (1175)).
3. Unconditional intended-domain witnesses on the non-complete 3-node path graph
   `SimpleGraph.pathGraph 3` with `laplacianConsensusMatrix` and `canonicalWGNMeasure 3` for both
   regimes (a) and (b).

## Source correspondence

* Sections 5.2–5.3 & 6.1–6.3 synthesis: `armaWhitenedSignal`, `armaRCDH0`, `armaRCDH1`,
  `theorem_arma_rcd_asymptotic_performance`, `theorem_arma_rcd_muted_regimeA`.
* Section 7, eqs. (1093)–(1108): `dcLevelARMA`, `dcTransferDenom`, `dcTransferNum`,
  `armaSignalSeq_dcLevelARMA`, `dcLevelARMA_assumption3`.
* Section 7.1, eqs. (1125)–(1159): `dcLevelARMA_regimeA_energyRate`,
  `dcLevelARMA_regimeA_asymptotic_performance`, `dcLevelARMA_regimeA_muted_asymptotic_performance`.
* Section 7.2, eqs. (1170)–(1176): `dcLevelARMA_regimeB_energyRate`,
  `dcLevelARMA_regimeB_asymptotic_floors`, `dcLevelARMA_regimeB_asymptotic_floors_zero_gamma`.

## Formalization Notes

None in Section 7; Monte Carlo sample trajectories in Figures 1–3 are empirical illustrations while
every analytical formula is proved formally.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07225

open MeasureTheory Filter Asymptotics Matrix ProbabilityTheory
open scoped Topology

/-! ### 1. End-to-End ARMA RCD Synthesis (Theorems 1–4 and Section 6.3) -/

/-- Constant-memory ARMA-filtered deterministic signal sequence $\widehat{\theta}_i(k)$ of
Theorem 2 (eq. (659)). -/
def armaWhitenedSignal {N : ℕ} (M : DistributedARMA N) (k : ℕ) (i : Fin N) : ℝ :=
  armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k

theorem armaWhitenedSignal_def {N : ℕ} (M : DistributedARMA N) (k : ℕ) (i : Fin N) :
    armaWhitenedSignal M k i =
      armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k := by
  rfl

/-- Constant-memory ARMA-filtered RCD state process under $H_0$ ($y = n$, eqs. (567) & (659)). -/
def armaRCDH0 {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W (armaWhitenedSignal M)
    (fun m i ↦ armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
      (fun t ↦ armaNoiseSeq M eps i t ω) m) k

theorem armaRCDH0_def {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    armaRCDH0 W M eps k ω = rcdUpdate W (armaWhitenedSignal M)
      (fun m i ↦ armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
        (fun t ↦ armaNoiseSeq M eps i t ω) m) k := by
  rfl

/-- Constant-memory ARMA-filtered RCD state process under $H_1$ ($y = \theta + n$,
eqs. (567) & (659)). -/
def armaRCDH1 {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  rcdUpdate W (armaWhitenedSignal M)
    (fun m i ↦ armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
      (fun t ↦ armaSignalSeq M i t + armaNoiseSeq M eps i t ω) m) k

theorem armaRCDH1_def {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    armaRCDH1 W M eps k ω = rcdUpdate W (armaWhitenedSignal M)
      (fun m i ↦ armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i)
        (fun t ↦ armaSignalSeq M i t + armaNoiseSeq M eps i t ω) m) k := by
  rfl

/-- Linearity of `armaWhiteningFilter` in the input sequence ($y = \theta + n$ under $H_1$). -/
theorem armaWhiteningFilter_add (σ : ℝ) (p q : ℕ) (ar ma x y : ℕ → ℝ) (k : ℕ) :
    armaWhiteningFilter σ p q ar ma (fun t ↦ x t + y t) k =
      armaWhiteningFilter σ p q ar ma x k + armaWhiteningFilter σ p q ar ma y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [armaWhiteningFilter_apply, armaWhiteningFilter_apply, armaWhiteningFilter_apply]
    have hs1 : (∑ j ∈ Finset.Icc 1 q,
        if j ≤ k then ma j * armaWhiteningFilter σ p q ar ma (fun t ↦ x t + y t) (k - j) else 0) =
        (∑ j ∈ Finset.Icc 1 q,
          if j ≤ k then ma j * armaWhiteningFilter σ p q ar ma x (k - j) else 0) +
        (∑ j ∈ Finset.Icc 1 q,
          if j ≤ k then ma j * armaWhiteningFilter σ p q ar ma y (k - j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        rw [ih (k - j) (Nat.sub_lt (lt_of_lt_of_le (by omega) hjk) hj1)]
        ring
      · simp [hjk]
    have hs2 : (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * (x (k - j) + y (k - j)) else 0) =
        (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * x (k - j) else 0) +
        (∑ j ∈ Finset.Icc 1 p, if j ≤ k then (ar j / σ) * y (k - j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j ≤ k <;> simp [hjk]; ring
    rw [hs1, hs2]
    ring

private lemma choleskyFactor_armaNoiseSeq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) (i : Fin N) (k : ℕ) :
    choleskyFactor P (armaNoiseSeq M eps) i k
        ((armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps).posDef i k) =
      armaCholeskyMat M.sigma (M.p i) (M.a i) (M.q i) (M.b i) k := by
  symm
  simpa only [theorem1_armaCholesky_factor] using theorem1_armaCholesky_factor M heps i k

/-- Under `IsStandardGaussianWGN`, `armaWhitenedSignal` equals the Cholesky-whitened signal
`whitenedSignal` (Theorems 1 & 2). -/
theorem armaWhitenedSignal_eq_whitenedSignal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) :
    armaWhitenedSignal M =
      whitenedSignal P (armaNoiseSeq M eps)
        (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) (armaSignalSeq M) := by
  ext k i
  rw [armaWhitenedSignal_def, whitenedSignal_apply, choleskyFactor_armaNoiseSeq_eq M heps i k,
    theorem2_armaWhiteningFilter_step M.sigma_pos]

/-- Under `IsStandardGaussianWGN`, `armaRCDH0` equals `rcdWGN_H0` and Cholesky-whitened
`rcdStateH0`. -/
theorem armaRCDH0_eq_rcdStateH0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) :
    armaRCDH0 W M eps =
      rcdStateH0 W P (armaNoiseSeq M eps)
        (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) (armaSignalSeq M) := by
  ext k ω i
  rw [armaRCDH0_def, rcdStateH0_def, armaWhitenedSignal_eq_whitenedSignal M heps]
  congr 1
  ext m j
  simp only [whitenedObsH0_apply, choleskyFactor_armaNoiseSeq_eq M heps j m,
    theorem2_armaWhiteningFilter_step M.sigma_pos]

theorem armaRCDH0_eq_rcdWGN_H0 {Ω : Type*} {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ} :
    armaRCDH0 W M eps = rcdWGN_H0 W (armaWhitenedSignal M) eps := by
  ext k ω i
  rw [armaRCDH0_def, rcdWGN_H0_def]
  congr 1
  ext m j
  exact armaWhiteningFilter_armaNoiseSeq M eps j m ω

/-- Under `IsStandardGaussianWGN`, `armaRCDH1` equals `rcdWGN_H1` and Cholesky-whitened
`rcdStateH1`. -/
theorem armaRCDH1_eq_rcdStateH1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (M : DistributedARMA N) {eps : Fin N → ℕ → Ω → ℝ}
    (heps : IsStandardGaussianWGN P eps) :
    armaRCDH1 W M eps =
      rcdStateH1 W P (armaNoiseSeq M eps)
        (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) (armaSignalSeq M) := by
  ext k ω i
  rw [armaRCDH1_def, rcdStateH1_def, armaWhitenedSignal_eq_whitenedSignal M heps]
  congr 1
  ext m j
  simp only [whitenedObsH1_apply, choleskyFactor_armaNoiseSeq_eq M heps j m,
    theorem2_armaWhiteningFilter_step M.sigma_pos]

theorem armaRCDH1_eq_rcdWGN_H1 {N : ℕ} {Ω : Type*} (W : Matrix (Fin N) (Fin N) ℝ)
    (M : DistributedARMA N) (eps : Fin N → ℕ → Ω → ℝ) :
    armaRCDH1 W M eps = rcdWGN_H1 W (armaWhitenedSignal M) eps := by
  ext k ω i
  rw [armaRCDH1_def, rcdWGN_H1_def]
  congr 1
  ext m j
  rw [armaWhiteningFilter_add, armaWhiteningFilter_armaNoiseSeq, armaWhitenedSignal_def]

/-- **End-to-end ARMA RCD asymptotic performance theorem** combining Theorems 1–4:
under Assumptions 2–3 and standard Gaussian white-noise drivers, the constant-memory
ARMA-whitened RCD detectors (`armaRCDH0`/`armaRCDH1`) achieve `betaFalseAlarm` and `betaMiss` at
`α = networkEnergyRate hA3` and `reg = networkTimeScaling hA3` (with exact probability floor limits
when $\rho < 1$). -/
theorem theorem_arma_rcd_asymptotic_performance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {M : DistributedARMA N} {C D : Fin N → Polynomial ℝ} {eps : Fin N → ℕ → Ω → ℝ}
    (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps) (hA3 : Assumption3 M C D)
    (γ : ℝ) (i : Fin N) :
    Tendsto
        (fun k ↦ -Real.log (probFalseAlarm P γ (armaRCDH0 W M eps) i k) /
          (networkTimeScaling hA3).eval k)
        atTop (𝓝 (betaFalseAlarm (networkEnergyRate hA3) γ N (networkTimeScaling hA3))) ∧
      Tendsto
        (fun k ↦ -Real.log (probMiss P γ (armaRCDH1 W M eps) i k) /
          (networkTimeScaling hA3).eval k)
        atTop (𝓝 (betaMiss (networkEnergyRate hA3) γ N (networkTimeScaling hA3))) ∧
      (networkMaxRadius hA3 < 1 →
        Tendsto (probFalseAlarm P γ (armaRCDH0 W M eps) i) atTop
          (𝓝 (asymptoticProbFalseAlarm (networkEnergyRate hA3) N γ)) ∧
        Tendsto (probMiss P γ (armaRCDH1 W M eps) i) atTop
          (𝓝 (asymptoticProbMiss (networkEnergyRate hA3) N γ))) := by
  have hE := network_arma_hasEnergyGrowth hA3
  have hEw : HasEnergyGrowth
      (whitenedSignal P (armaNoiseSeq M eps)
        (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) (armaSignalSeq M))
      (networkEnergyRate hA3) (networkTimeScaling hA3) := by
    rwa [← armaWhitenedSignal_eq_whitenedSignal M heps]
  have hT3 := theorem3_rcd_asymptotic_performance
    (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) hGW hEw γ i
  rw [← armaRCDH0_eq_rcdStateH0 W M heps, ← armaRCDH1_eq_rcdStateH1 W M heps] at hT3
  refine ⟨hT3.1, hT3.2, fun hρ ↦ ?_⟩
  have hreg : networkTimeScaling hA3 = .regimeB := networkTimeScaling_of_lt_one hA3 hρ
  have hEwB : HasEnergyGrowth
      (whitenedSignal P (armaNoiseSeq M eps)
        (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps) (armaSignalSeq M))
      (networkEnergyRate hA3) .regimeB := hreg ▸ hEw
  refine ⟨?_, ?_⟩
  · simpa only [← armaRCDH0_eq_rcdStateH0 W M heps] using
      probFalseAlarm_tendsto_regimeB (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps)
        hGW hEwB γ i
  · simpa only [← armaRCDH1_eq_rcdStateH1 W M heps] using
      probMiss_tendsto_regimeB (armaNoiseSeq_hasSpatiallyIndepGaussianNoise M heps)
        hGW hEwB γ i

/-- **Section 6.3 Muting Invariance in Regime (a)**: when `networkMaxRadius hA3 = 1` and
$S \supseteq \mathcal{I}$ contains all strongly informative agents, muting every agent $j \notin S$
preserves the exact exponential decay rates $\beta_F = \beta_M = \alpha / 8$ at every agent $i$
(including muted agents). -/
theorem theorem_arma_rcd_muted_regimeA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {M : DistributedARMA N} {C D : Fin N → Polynomial ℝ} {eps : Fin N → ℕ → Ω → ℝ}
    (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps) (hA3 : Assumption3 M C D)
    (hρ : networkMaxRadius hA3 = 1) {S : Finset (Fin N)}
    (hS : stronglyInformativeSet hA3 ⊆ S) (γ : ℝ) (i : Fin N) :
    let thetaMuted : ℕ → Fin N → ℝ :=
      fun k j ↦ if j ∈ S then armaWhitenedSignal M k j else 0
    let yHatH0Muted : ℕ → Ω → Fin N → ℝ := fun m ω j ↦
      if j ∈ S then armaWhiteningFilter M.sigma (M.p j) (M.q j) (M.a j) (M.b j)
        (fun t ↦ armaNoiseSeq M eps j t ω) m
      else 0
    let yHatH1Muted : ℕ → Ω → Fin N → ℝ := fun m ω j ↦
      if j ∈ S then armaWhiteningFilter M.sigma (M.p j) (M.q j) (M.a j) (M.b j)
        (fun t ↦ armaSignalSeq M j t + armaNoiseSeq M eps j t ω) m
      else 0
    let lH0Muted : ℕ → Ω → Fin N → ℝ := fun k ω ↦ rcdUpdate W thetaMuted (yHatH0Muted · ω) k
    let lH1Muted : ℕ → Ω → Fin N → ℝ := fun k ω ↦ rcdUpdate W thetaMuted (yHatH1Muted · ω) k
    Tendsto
        (fun k ↦ -Real.log (probFalseAlarm P γ lH0Muted i k) / ((k : ℝ) + 1))
        atTop (𝓝 (networkEnergyRate hA3 / 8)) ∧
      Tendsto
        (fun k ↦ -Real.log (probMiss P γ lH1Muted i k) / ((k : ℝ) + 1))
        atTop (𝓝 (networkEnergyRate hA3 / 8)) := by
  intro thetaMuted yHatH0Muted yHatH1Muted lH0Muted lH1Muted
  have hS' : (Finset.univ.filter fun j ↦ poleSpectralRadius (hA3 j).2 = 1) ⊆ S := by
    rwa [← stronglyInformativeSet_of_eq_one hA3 hρ]
  have hE := muted_network_arma_hasEnergyGrowth_regimeA hA3 hρ hS'
  have hT3 := theorem3_wgn_rcd_asymptotic_performance heps
    ((assumption2_def G W ▸ hGW).2.2.2) hE γ i
  have hl0 : lH0Muted = rcdWGN_H0 W thetaMuted eps := by
    ext k ω r
    dsimp only [lH0Muted]
    rw [rcdWGN_H0_def]
    induction k generalizing r with
    | zero =>
      simp only [rcdUpdate_zero]
      by_cases hr : r ∈ S
      · simp [thetaMuted, yHatH0Muted, hr, armaWhiteningFilter_armaNoiseSeq]
      · simp [thetaMuted, hr]
    | succ k ih =>
      simp only [rcdUpdate_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [ih j]) ?_
      by_cases hr : r ∈ S
      · simp [thetaMuted, yHatH0Muted, hr, armaWhiteningFilter_armaNoiseSeq]
      · simp [thetaMuted, hr]
  have hl1 : lH1Muted = rcdWGN_H1 W thetaMuted eps := by
    ext k ω r
    dsimp only [lH1Muted]
    rw [rcdWGN_H1_def]
    induction k generalizing r with
    | zero =>
      simp only [rcdUpdate_zero]
      by_cases hr : r ∈ S
      · simp [thetaMuted, yHatH1Muted, hr, armaWhiteningFilter_add,
          armaWhiteningFilter_armaNoiseSeq, armaWhitenedSignal_def]
      · simp [thetaMuted, hr]
    | succ k ih =>
      simp only [rcdUpdate_succ, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [ih j]) ?_
      by_cases hr : r ∈ S
      · simp [thetaMuted, yHatH1Muted, hr, armaWhiteningFilter_add,
          armaWhiteningFilter_armaNoiseSeq, armaWhitenedSignal_def]
      · simp [thetaMuted, hr]
  have hT3' :
      Tendsto
          (fun k ↦ -Real.log (probFalseAlarm P γ (rcdWGN_H0 W thetaMuted eps) i k) /
            TimeScaling.regimeA.eval k)
          atTop (𝓝 (betaFalseAlarm (networkEnergyRate hA3) γ N TimeScaling.regimeA)) ∧
        Tendsto
          (fun k ↦ -Real.log (probMiss P γ (rcdWGN_H1 W thetaMuted eps) i k) /
            TimeScaling.regimeA.eval k)
          atTop (𝓝 (betaMiss (networkEnergyRate hA3) γ N TimeScaling.regimeA)) := hT3
  rw [← hl0, ← hl1] at hT3'
  simpa only [TimeScaling.eval_regimeA, betaFalseAlarm_regimeA, betaMiss_regimeA] using hT3'

/-! ### 2. Section 7 DC-Level ARMA(1, 1) Model (Eqs. (1093)–(1108)) -/

/-- Section 7 DC-level signal with ARMA(1, 1) noise (eqs. (1093)–(1101)):
$\theta_i(k) = A$ ($\bar p_i = 1, \bar a_i(1) = 1, \bar q_i = 0$) and
$n_i(k) = n_i(k - 1) + \sigma\,\epsilon_i(k) + \sigma\,b_i\,\epsilon_i(k - 1)$. -/
def dcLevelARMA {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) : DistributedARMA N where
  p := fun _ ↦ 1
  q := fun _ ↦ 1
  a := fun _ j ↦ if j = 1 then 1 else 0
  b := fun i j ↦ if j = 1 then b i else 0
  pBar := fun _ ↦ 1
  qBar := fun _ ↦ 0
  aBar := fun _ j ↦ if j = 1 then 1 else 0
  bBar := fun _ _ ↦ 0
  sigma := σ
  sigma_pos := hσ
  amp := A
  amp_ne_zero := hA

/-- Reduced transfer denominator $C_i(w) = 1 + b_i w$ of Section 7, eq. (1106). -/
def dcTransferDenom {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : Polynomial ℝ :=
  1 + Polynomial.C (b i) * Polynomial.X

theorem dcTransferDenom_def {N : ℕ} (b : Fin N → ℝ) (i : Fin N) :
    dcTransferDenom b i = 1 + Polynomial.C (b i) * Polynomial.X := by rfl

/-- Reduced transfer numerator $D_i(w) = A / \sigma$ of Section 7, eq. (1106). -/
def dcTransferNum (A σ : ℝ) : Polynomial ℝ :=
  Polynomial.C (A / σ)

theorem dcTransferNum_def (A σ : ℝ) : dcTransferNum A σ = Polynomial.C (A / σ) := by rfl

/-- The ARMA(1, 0) signal of `dcLevelARMA` equals the constant DC level $\theta_i(k) = A$. -/
theorem armaSignalSeq_dcLevelARMA {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (k : ℕ) :
    armaSignalSeq (dcLevelARMA A hA σ hσ b) i k = A := by
  rw [armaSignalSeq_def]
  change armaRec 1 0 (fun j ↦ if j = 1 then 1 else 0) (fun _ ↦ 0)
    (fun t ↦ A * unitImpulseReal t) k = A
  induction k with
  | zero =>
    rw [armaRec_apply]
    simp
  | succ k ih =>
    rw [armaRec_apply]
    simp [ih]

/-- Closed-form whitened DC signal $\widehat{\theta}_i(k) = (A / \sigma)(-b_i)^k$. -/
theorem armaWhitenedSignal_dcLevelARMA {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    armaWhitenedSignal (dcLevelARMA A hA σ hσ b) k i = (A / σ) * (-b i) ^ k := by
  rw [armaWhitenedSignal_def]
  have hsig : armaSignalSeq (dcLevelARMA A hA σ hσ b) i = fun _ ↦ A :=
    funext (armaSignalSeq_dcLevelARMA A hA σ hσ b i)
  rw [hsig]
  change armaWhiteningFilter σ 1 1 (fun j ↦ if j = 1 then 1 else 0)
    (fun j ↦ if j = 1 then b i else 0) (fun _ ↦ A) k = (A / σ) * (-b i) ^ k
  induction k with
  | zero =>
    rw [armaWhiteningFilter_apply]
    simp
  | succ k ih =>
    rw [armaWhiteningFilter_apply]
    simp only [Finset.Icc_self, ite_mul, zero_mul, Finset.sum_singleton, le_add_iff_nonneg_left,
      zero_le, ↓reduceIte, add_tsub_cancel_right, one_div]
    rw [ih, pow_succ]
    ring

/-- Common-factor cancellation $(1 - w)$ for `rawWhitenedDenom (dcLevelARMA ...)`. -/
theorem rawWhitenedDenom_dcLevelARMA {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) :
    rawWhitenedDenom (dcLevelARMA A hA σ hσ b) i =
      (1 - Polynomial.X) * dcTransferDenom b i := by
  rw [rawWhitenedDenom_def, maLagPoly_def, arLagPoly_def, dcTransferDenom_def]
  simp [dcLevelARMA]
  ring

/-- Common-factor cancellation $(1 - w)$ for `rawWhitenedNum (dcLevelARMA ...)`. -/
theorem rawWhitenedNum_dcLevelARMA {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) :
    rawWhitenedNum (dcLevelARMA A hA σ hσ b) i =
      (1 - Polynomial.X) * dcTransferNum A σ := by
  rw [rawWhitenedNum_def, arLagPoly_def, maLagPoly_def, dcTransferNum_def]
  simp [dcLevelARMA]
  ring

private lemma aeval_dcTransferDenom_eq_zero_iff {N : ℕ} (b : Fin N → ℝ) (i : Fin N)
    (hb : b i ≠ 0) (w : ℂ) :
    Polynomial.aeval w (dcTransferDenom b i) = 0 ↔ w = -(b i : ℂ)⁻¹ := by
  have hbc : (b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [dcTransferDenom_def]
  simp only [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  constructor
  · intro hw
    have hw' : (b i : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right hw
    calc
      w = (b i : ℂ)⁻¹ * ((b i : ℂ) * w) := by rw [← mul_assoc, inv_mul_cancel₀ hbc, one_mul]
      _ = (b i : ℂ)⁻¹ * (-1) := by rw [hw']
      _ = -(b i : ℂ)⁻¹ := by ring
  · rintro rfl
    rw [mul_neg, mul_inv_cancel₀ hbc, add_neg_cancel]

/-- Verification of `IsReducedARMATransfer` for the DC-level ARMA(1, 1) agent transfer when
$b_i \ne 0$ and $|b_i| \le 1$. -/
theorem isReducedARMATransfer_dcLevel {N : ℕ} {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (hb0 : b i ≠ 0) (hb1 : |b i| ≤ 1) :
    IsReducedARMATransfer (dcTransferDenom b i) (dcTransferNum A σ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dcTransferDenom_def]
  · rw [dcTransferNum_def, dcTransferDenom_def]
    have hD : (Polynomial.C (A / σ)).degree = 0 := Polynomial.degree_C (div_ne_zero hA hσ.ne')
    have hC : (1 + Polynomial.C (b i) * Polynomial.X).degree = 1 := by
      rw [add_comm]; compute_degree!
    rw [hD, hC]; exact Nat.cast_lt.mpr zero_lt_one
  · intro z _
    rw [dcTransferNum_def]
    simp [hA, hσ.ne']
  · rw [dcTransferDenom_def]
    refine ⟨0, Polynomial.C (b i)⁻¹, ?_⟩
    rw [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X]
    simp only [zero_mul, zero_add, mul_one]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hb0, map_one]
  · intro w hw
    rw [(aeval_dcTransferDenom_eq_zero_iff b i hb0 w).mp hw, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_eq_abs]
    exact one_le_inv₀ (abs_pos.mpr hb0) |>.mpr hb1
  · refine ⟨-(b i : ℂ)⁻¹, (aeval_dcTransferDenom_eq_zero_iff b i hb0 _).mpr rfl,
      fun w hw hne ↦ absurd ((aeval_dcTransferDenom_eq_zero_iff b i hb0 w).mp hw) hne⟩

/-- Network `Assumption3` holds for `dcLevelARMA` whenever $b_i \ne 0$ and $|b_i| \le 1$ for every
agent $i$. -/
theorem dcLevelARMA_assumption3 {N : ℕ} (A : ℝ) (hA : A ≠ 0) (σ : ℝ) (hσ : 0 < σ)
    (b : Fin N → ℝ) (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| ≤ 1) :
    Assumption3 (dcLevelARMA A hA σ hσ b) (dcTransferDenom b) (fun _ ↦ dcTransferNum A σ) :=
  fun i ↦ ⟨⟨1 - Polynomial.X, by simp, rawWhitenedDenom_dcLevelARMA A hA σ hσ b i,
      rawWhitenedNum_dcLevelARMA A hA σ hσ b i⟩,
    isReducedARMATransfer_dcLevel hA hσ b i (hb0 i) (hb1 i)⟩

private lemma dominantRoot_dcLevel {N : ℕ} {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (hb0 : b i ≠ 0) (hb1 : |b i| ≤ 1) :
    dominantRoot (isReducedARMATransfer_dcLevel hA hσ b i hb0 hb1) = -(b i : ℂ)⁻¹ := by
  have hmem := dominantRoot_mem_rootSet (isReducedARMATransfer_dcLevel hA hσ b i hb0 hb1)
  exact (aeval_dcTransferDenom_eq_zero_iff b i hb0 _).mp (Polynomial.mem_rootSet.mp hmem).2

private lemma poleSpectralRadius_dcLevel {N : ℕ} {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (hb0 : b i ≠ 0) (hb1 : |b i| ≤ 1) :
    poleSpectralRadius (isReducedARMATransfer_dcLevel hA hσ b i hb0 hb1) = |b i| := by
  rw [poleSpectralRadius_def, dominantPole_def, armaPole_def,
    dominantRoot_dcLevel hA hσ b i hb0 hb1, neg_inv, inv_inv, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]

private lemma dominantResidue_dcLevel {N : ℕ} {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (hb0 : b i ≠ 0) (hb1 : |b i| ≤ 1) :
    dominantResidue (isReducedARMATransfer_dcLevel hA hσ b i hb0 hb1) = ((A / σ : ℝ) : ℂ) := by
  have hbc : (b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
  rw [dominantResidue_def, armaResidue_def, dominantRoot_dcLevel hA hσ b i hb0 hb1,
    dcTransferNum_def, dcTransferDenom_def, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
  simp only [zero_mul, zero_add, mul_one, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul]
  rw [inv_neg, inv_inv, neg_neg, mul_div_cancel₀ _ hbc]

private lemma gramSum_dcLevel {N : ℕ} {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    (b : Fin N → ℝ) (i : Fin N) (hb0 : b i ≠ 0) (hb1 : |b i| ≤ 1) :
    (∑ w₁ : (dcTransferDenom b i).rootSet ℂ, ∑ w₂ : (dcTransferDenom b i).rootSet ℂ,
      (armaResidue (dcTransferDenom b i) (dcTransferNum A σ) (w₁ : ℂ) *
          star (armaResidue (dcTransferDenom b i) (dcTransferNum A σ) (w₂ : ℂ))) /
        (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re =
      A ^ 2 / (σ ^ 2 * (1 - b i ^ 2)) := by
  have hCD := isReducedARMATransfer_dcLevel hA hσ b i hb0 hb1
  let w0 : (dcTransferDenom b i).rootSet ℂ := ⟨-(b i : ℂ)⁻¹, by
    rw [← dominantRoot_dcLevel hA hσ b i hb0 hb1]
    exact dominantRoot_mem_rootSet hCD⟩
  have huniq : ∀ w : (dcTransferDenom b i).rootSet ℂ, w = w0 := fun w ↦ Subtype.ext
    ((aeval_dcTransferDenom_eq_zero_iff b i hb0 (w : ℂ)).mp (Polynomial.mem_rootSet.mp w.2).2)
  rw [Fintype.sum_eq_single w0 fun w hw ↦ absurd (huniq w) hw,
    Fintype.sum_eq_single w0 fun w hw ↦ absurd (huniq w) hw]
  have hr : armaResidue (dcTransferDenom b i) (dcTransferNum A σ) (w0 : ℂ) = ((A / σ : ℝ) : ℂ) := by
    have hr' := dominantResidue_dcLevel hA hσ b i hb0 hb1
    rwa [dominantResidue_def, dominantRoot_dcLevel hA hσ b i hb0 hb1] at hr'
  have hp : armaPole (w0 : ℂ) = -(b i : ℂ) := by
    rw [armaPole_def]
    dsimp only [w0]
    rw [neg_inv, inv_inv]
  rw [hr, hp]
  have hstar_r : star ((A / σ : ℝ) : ℂ) = ((A / σ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_b : star (-(b i : ℂ)) = -(b i : ℂ) := by
    rw [Complex.star_def, map_neg, Complex.conj_ofReal]
  rw [hstar_r, hstar_b]
  have hre : (A / σ * (A / σ)) / (1 - (-b i) * (-b i)) = A ^ 2 / (σ ^ 2 * (1 - b i ^ 2)) := by
    rw [div_mul_div_comm, div_div, neg_mul_neg, ← sq, ← sq, ← sq]
  have hcast : (((A / σ : ℝ) : ℂ) * ((A / σ : ℝ) : ℂ)) /
      (1 - -(b i : ℂ) * -(b i : ℂ)) =
      ((A ^ 2 / (σ ^ 2 * (1 - b i ^ 2)) : ℝ) : ℂ) := by
    rw [← hre]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_neg]
  rw [hcast, Complex.ofReal_re]

/-! ### 3. Section 7.1 (Regime (a)) and Section 7.2 (Regime (b)) Analytical Theorems -/

/-- **Section 7.1 Regime (a) energy rate** (eq. (1131)): when a unique agent $i_0$ has
$|b_{i_0}| = 1$ and all other agents satisfy $0 < |b_i| < 1$, we have $\rho = 1$,
$\mathcal{I} = \{i_0\}$, and $\alpha = A^2 / \sigma^2$. -/
theorem dcLevelARMA_regimeA_energyRate {N : ℕ} [NeZero N] {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    {b : Fin N → ℝ} (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| ≤ 1)
    {i₀ : Fin N} (hi₀ : |b i₀| = 1) (hsub : ∀ i, i ≠ i₀ → |b i| < 1) :
    let hA3 := dcLevelARMA_assumption3 A hA σ hσ b hb0 hb1
    networkMaxRadius hA3 = 1 ∧
      networkTimeScaling hA3 = .regimeA ∧
      stronglyInformativeSet hA3 = {i₀} ∧
      networkEnergyRate hA3 = A ^ 2 / σ ^ 2 := by
  intro hA3
  have hρ : networkMaxRadius hA3 = 1 := by
    refine le_antisymm (networkMaxRadius_le_one hA3) ?_
    have hle := Finset.le_sup' (f := fun i : Fin N ↦ poleSpectralRadius (hA3 i).2)
      (Finset.mem_univ i₀)
    have hr : poleSpectralRadius (hA3 i₀).2 = 1 := by
      simpa only [poleSpectralRadius_dcLevel hA hσ b i₀ (hb0 i₀) (hb1 i₀)] using hi₀
    rwa [← networkMaxRadius_def, hr] at hle
  have hI : stronglyInformativeSet hA3 = {i₀} := by
    rw [stronglyInformativeSet_of_eq_one hA3 hρ]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [show poleSpectralRadius (hA3 i).2 = |b i| from
      poleSpectralRadius_dcLevel hA hσ b i (hb0 i) (hb1 i)]
    constructor
    · intro hbi
      by_contra hne
      exact (hsub i hne).ne hbi
    · rintro rfl; exact hi₀
  have hα : networkEnergyRate hA3 = A ^ 2 / σ ^ 2 := by
    rw [networkEnergyRate_of_eq_one hA3 hρ, hI, Finset.sum_singleton]
    have hr := dominantResidue_dcLevel hA hσ b i₀ (hb0 i₀) (hb1 i₀)
    change ‖dominantResidue (hA3 i₀).2‖ ^ 2 = A ^ 2 / σ ^ 2
    rw [show dominantResidue (hA3 i₀).2 = ((A / σ : ℝ) : ℂ) from hr,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  exact ⟨hρ, networkTimeScaling_of_eq_one hA3 hρ, hI, hα⟩

/-- **Section 7.1 Regime (a) asymptotic detection exponent** (eq. (1159)): under `Assumption2`
and standard Gaussian WGN, every agent achieves common exponential error exponent
$\beta_F = \beta_M = A^2 / (8 \sigma^2)$. -/
theorem dcLevelARMA_regimeA_asymptotic_performance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {eps : Fin N → ℕ → Ω → ℝ} (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps)
    {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ) {b : Fin N → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| ≤ 1)
    {i₀ : Fin N} (hi₀ : |b i₀| = 1) (hsub : ∀ i, i ≠ i₀ → |b i| < 1)
    (γ : ℝ) (i : Fin N) :
    let M := dcLevelARMA A hA σ hσ b
    Tendsto
        (fun k ↦ -Real.log (probFalseAlarm P γ (armaRCDH0 W M eps) i k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) ∧
      Tendsto
        (fun k ↦ -Real.log (probMiss P γ (armaRCDH1 W M eps) i k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) := by
  intro M
  let hA3 := dcLevelARMA_assumption3 A hA σ hσ b hb0 hb1
  obtain ⟨_, hreg, _, hα⟩ := dcLevelARMA_regimeA_energyRate hA hσ hb0 hb1 hi₀ hsub
  have hperf := theorem_arma_rcd_asymptotic_performance hGW heps hA3 γ i
  have hdiv : A ^ 2 / σ ^ 2 / 8 = A ^ 2 / (8 * σ ^ 2) := by ring
  refine ⟨?_, ?_⟩
  · simpa only [hreg, TimeScaling.eval_regimeA, betaFalseAlarm_regimeA, hα, hdiv] using hperf.1
  · simpa only [hreg, TimeScaling.eval_regimeA, betaMiss_regimeA, hα, hdiv] using hperf.2.1

/-- **Section 7.1 Regime (a) muting invariance**: muting all weakly informative agents $j \ne i_0$
preserves the exact exponential error exponent $A^2 / (8 \sigma^2)$ at every agent $i$. -/
theorem dcLevelARMA_regimeA_muted_asymptotic_performance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {eps : Fin N → ℕ → Ω → ℝ} (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps)
    {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ) {b : Fin N → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| ≤ 1)
    {i₀ : Fin N} (hi₀ : |b i₀| = 1) (hsub : ∀ i, i ≠ i₀ → |b i| < 1)
    (γ : ℝ) (i : Fin N) :
    let M := dcLevelARMA A hA σ hσ b
    let thetaMuted : ℕ → Fin N → ℝ :=
      fun k j ↦ if j = i₀ then armaWhitenedSignal M k j else 0
    let yHatH0Muted : ℕ → Ω → Fin N → ℝ := fun m ω j ↦
      if j = i₀ then armaWhiteningFilter M.sigma (M.p j) (M.q j) (M.a j) (M.b j)
        (fun t ↦ armaNoiseSeq M eps j t ω) m
      else 0
    let yHatH1Muted : ℕ → Ω → Fin N → ℝ := fun m ω j ↦
      if j = i₀ then armaWhiteningFilter M.sigma (M.p j) (M.q j) (M.a j) (M.b j)
        (fun t ↦ armaSignalSeq M j t + armaNoiseSeq M eps j t ω) m
      else 0
    let lH0Muted : ℕ → Ω → Fin N → ℝ := fun k ω ↦ rcdUpdate W thetaMuted (yHatH0Muted · ω) k
    let lH1Muted : ℕ → Ω → Fin N → ℝ := fun k ω ↦ rcdUpdate W thetaMuted (yHatH1Muted · ω) k
    Tendsto
        (fun k ↦ -Real.log (probFalseAlarm P γ lH0Muted i k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) ∧
      Tendsto
        (fun k ↦ -Real.log (probMiss P γ lH1Muted i k) / ((k : ℝ) + 1))
        atTop (𝓝 (A ^ 2 / (8 * σ ^ 2))) := by
  let hA3 := dcLevelARMA_assumption3 A hA σ hσ b hb0 hb1
  obtain ⟨hρ, _, hI, hα⟩ := dcLevelARMA_regimeA_energyRate hA hσ hb0 hb1 hi₀ hsub
  have hm := theorem_arma_rcd_muted_regimeA hGW heps hA3 hρ (S := {i₀}) (hI ▸ Finset.Subset.rfl)
    γ i
  have hdiv : A ^ 2 / σ ^ 2 / 8 = A ^ 2 / (8 * σ ^ 2) := by ring
  simpa only [Finset.mem_singleton, hα, hdiv] using hm

/-- **Section 7.2 Regime (b) energy rate** (eq. (1175)): when $0 < |b_i| < 1$ for all agents $i$,
$\rho < 1$, $\mathcal{I} = \mathrm{univ}$, regime (b) is activated, and
$\alpha = \sum_{i=1}^N \frac{A^2}{\sigma^2 (1 - b_i^2)}$. -/
theorem dcLevelARMA_regimeB_energyRate {N : ℕ} [NeZero N] {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ)
    {b : Fin N → ℝ} (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| < 1) :
    let hA3 := dcLevelARMA_assumption3 A hA σ hσ b hb0 (fun i ↦ (hb1 i).le)
    networkMaxRadius hA3 < 1 ∧
      networkTimeScaling hA3 = .regimeB ∧
      stronglyInformativeSet hA3 = Finset.univ ∧
      networkEnergyRate hA3 = ∑ i : Fin N, A ^ 2 / (σ ^ 2 * (1 - b i ^ 2)) := by
  intro hA3
  have hρ : networkMaxRadius hA3 < 1 := by
    rw [networkMaxRadius_def, Finset.sup'_lt_iff Finset.univ_nonempty]
    intro i _
    simpa only [poleSpectralRadius_dcLevel hA hσ b i (hb0 i) (hb1 i).le] using hb1 i
  have hα : networkEnergyRate hA3 = ∑ i : Fin N, A ^ 2 / (σ ^ 2 * (1 - b i ^ 2)) := by
    rw [networkEnergyRate_of_lt_one hA3 hρ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact gramSum_dcLevel hA hσ b i (hb0 i) (hb1 i).le
  exact ⟨hρ, networkTimeScaling_of_lt_one hA3 hρ, stronglyInformativeSet_of_lt_one hA3 hρ, hα⟩

/-- **Section 7.2 Regime (b) positive error floors** (eq. (1172)): for any threshold $\gamma$,
every agent's false-alarm and miss probabilities converge to
$\mathcal{Q}\!\left(\frac{\sqrt{\alpha}}{2} \pm \frac{\gamma N}{\sqrt{\alpha}}\right)$ with
$\alpha = \sum_{i=1}^N \frac{A^2}{\sigma^2 (1 - b_i^2)}$. -/
theorem dcLevelARMA_regimeB_asymptotic_floors {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {eps : Fin N → ℕ → Ω → ℝ} (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps)
    {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ) {b : Fin N → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| < 1) (γ : ℝ) (i : Fin N) :
    let M := dcLevelARMA A hA σ hσ b
    let α : ℝ := ∑ j : Fin N, A ^ 2 / (σ ^ 2 * (1 - b j ^ 2))
    Tendsto (probFalseAlarm P γ (armaRCDH0 W M eps) i) atTop
        (𝓝 (gaussianQ (Real.sqrt α / 2 + γ * (N : ℝ) / Real.sqrt α))) ∧
      Tendsto (probMiss P γ (armaRCDH1 W M eps) i) atTop
        (𝓝 (gaussianQ (Real.sqrt α / 2 - γ * (N : ℝ) / Real.sqrt α))) := by
  let hA3 := dcLevelARMA_assumption3 A hA σ hσ b hb0 (fun i ↦ (hb1 i).le)
  obtain ⟨hρ, _, _, hα⟩ := dcLevelARMA_regimeB_energyRate hA hσ hb0 hb1
  have hperf := (theorem_arma_rcd_asymptotic_performance hGW heps hA3 γ i).2.2 hρ
  simpa only [asymptoticProbFalseAlarm_def, asymptoticProbMiss_def, hα] using hperf

/-- **Section 7.2 zero-threshold specialization ($\gamma = 0$)**:
$\mathbb{P}_{F,i}(k) \to \mathcal{Q}(\sqrt{\alpha} / 2)$ and
$\mathbb{P}_{M,i}(k) \to \mathcal{Q}(\sqrt{\alpha} / 2)$. -/
theorem dcLevelARMA_regimeB_asymptotic_floors_zero_gamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ}
    {eps : Fin N → ℕ → Ω → ℝ} (hGW : Assumption2 G W) (heps : IsStandardGaussianWGN P eps)
    {A σ : ℝ} (hA : A ≠ 0) (hσ : 0 < σ) {b : Fin N → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hb1 : ∀ i, |b i| < 1) (i : Fin N) :
    let M := dcLevelARMA A hA σ hσ b
    let α : ℝ := ∑ j : Fin N, A ^ 2 / (σ ^ 2 * (1 - b j ^ 2))
    Tendsto (probFalseAlarm P 0 (armaRCDH0 W M eps) i) atTop (𝓝 (gaussianQ (Real.sqrt α / 2))) ∧
      Tendsto (probMiss P 0 (armaRCDH1 W M eps) i) atTop (𝓝 (gaussianQ (Real.sqrt α / 2))) := by
  simpa using dcLevelARMA_regimeB_asymptotic_floors hGW heps hA hσ hb0 hb1 0 i

/-! ### 4. Unconditional Non-Complete `N = 3` Path-Graph Witnesses -/

/-- Unconditional intended-domain witness for **Regime (a)** on the non-complete 3-node path graph
`SimpleGraph.pathGraph 3` with Xiao–Boyd Laplacian weights, `canonicalWGNMeasure 3`, $A = 1$,
$\sigma = 10$, $b = ![1/2, -1/3, 1]$, and $\gamma = 0$: all agents achieve exponent $1 / 800$. -/
theorem pathGraph_three_dcLevel_regimeA_witness (i : Fin 3) :
    let W := laplacianConsensusMatrix (SimpleGraph.pathGraph 3) (by decide)
    let b : Fin 3 → ℝ := ![1 / 2, -1 / 3, 1]
    let M := dcLevelARMA 1 one_ne_zero 10 (by norm_num) b
    Assumption2 (SimpleGraph.pathGraph 3) W ∧
      W 0 2 = 0 ∧
      Tendsto
        (fun k ↦ -Real.log
          (probFalseAlarm (canonicalWGNMeasure 3) 0 (armaRCDH0 W M (canonicalWGNEps 3)) i k) /
          ((k : ℝ) + 1))
        atTop (𝓝 (1 / 800 : ℝ)) ∧
      Tendsto
        (fun k ↦ -Real.log
          (probMiss (canonicalWGNMeasure 3) 0 (armaRCDH1 W M (canonicalWGNEps 3)) i k) /
          ((k : ℝ) + 1))
        atTop (𝓝 (1 / 800 : ℝ)) := by
  intro W b M
  have hb0 : ∀ j : Fin 3, b j ≠ 0 := fun j ↦ by fin_cases j <;> simp [b]
  have hb1 : ∀ j : Fin 3, |b j| ≤ 1 := fun j ↦ by fin_cases j <;> simp [b] <;> norm_num
  have hsub : ∀ j : Fin 3, j ≠ 2 → |b j| < 1 := fun j hj ↦ by
    fin_cases j
    · simp [b]; norm_num
    · simp [b]; norm_num
    · exact absurd rfl hj
  have hperf := dcLevelARMA_regimeA_asymptotic_performance pathGraph_three_assumption2
    (isStandardGaussianWGN_canonical 3) one_ne_zero (by norm_num : (0 : ℝ) < 10) hb0 hb1
    (i₀ := 2) (by simp [b]) hsub 0 i
  have hval : (1 : ℝ) ^ 2 / (8 * (10 : ℝ) ^ 2) = 1 / 800 := by norm_num
  rw [hval] at hperf
  exact ⟨pathGraph_three_assumption2, laplacianConsensusMatrix_pathGraph_three_zero_two,
    hperf.1, hperf.2⟩

/-- Unconditional intended-domain witness for **Regime (b)** on `SimpleGraph.pathGraph 3` with
Xiao–Boyd Laplacian weights, `canonicalWGNMeasure 3`, $A = 1$, $\sigma = 5$,
$b = ![1/2, -1/3, 1/4]$, and $\gamma = 0$: all agents settle at positive error floor
$\mathcal{Q}(\sqrt{\alpha}/2)$ with
$\alpha = \frac{1}{25}\left(\frac{4}{3} + \frac{9}{8} + \frac{16}{15}\right) = \frac{141}{1000} >
0$. -/
theorem pathGraph_three_dcLevel_regimeB_witness (i : Fin 3) :
    let W := laplacianConsensusMatrix (SimpleGraph.pathGraph 3) (by decide)
    let b : Fin 3 → ℝ := ![1 / 2, -1 / 3, 1 / 4]
    let M := dcLevelARMA 1 one_ne_zero 5 (by norm_num) b
    let α : ℝ := 141 / 1000
    Assumption2 (SimpleGraph.pathGraph 3) W ∧
      W 0 2 = 0 ∧
      Tendsto (probFalseAlarm (canonicalWGNMeasure 3) 0 (armaRCDH0 W M (canonicalWGNEps 3)) i)
        atTop (𝓝 (gaussianQ (Real.sqrt α / 2))) ∧
      Tendsto (probMiss (canonicalWGNMeasure 3) 0 (armaRCDH1 W M (canonicalWGNEps 3)) i)
        atTop (𝓝 (gaussianQ (Real.sqrt α / 2))) := by
  intro W b M α
  have hb0 : ∀ j : Fin 3, b j ≠ 0 := fun j ↦ by fin_cases j <;> simp [b]
  have hb1 : ∀ j : Fin 3, |b j| < 1 := fun j ↦ by fin_cases j <;> simp [b] <;> norm_num
  have hperf := dcLevelARMA_regimeB_asymptotic_floors_zero_gamma pathGraph_three_assumption2
    (isStandardGaussianWGN_canonical 3) one_ne_zero (by norm_num : (0 : ℝ) < 5) hb0 hb1 i
  dsimp only at hperf
  have hα : (∑ j : Fin 3, (1 : ℝ) ^ 2 / (5 ^ 2 * (1 - b j ^ 2))) = α := by
    simp [Fin.sum_univ_three, b, α]
    norm_num
  rw [hα] at hperf
  exact ⟨pathGraph_three_assumption2, laplacianConsensusMatrix_pathGraph_three_zero_two,
    hperf.1, hperf.2⟩

end Papers.arxiv_2304_07225
