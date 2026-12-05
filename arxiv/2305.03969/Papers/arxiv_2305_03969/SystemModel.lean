module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StochasticSparsification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Wireless Federated Edge Learning System and Outage Probability Models

Formalization of the distributed empirical risk model, OFDMA Rayleigh fading wireless channel,
exact upload success probability, Law of Large Numbers asymptotic outage analysis, and Remark 1
comparative statics from Zhang, Li, Liu, Jin, Zhu, Zhong, and Quek, *Joint Compression and
Deadline Optimization for Wireless Federated Learning* (`arXiv:2305.03969v2`, Sections 2.1, 2.2,
and 3.1.2). Variance-optimal stochastic sparsification and unbiased aggregation live in
`CompressionAggregation.lean`.

## Main declarations

- `FeelSystem`, `FeelSystem.withDim`: wireless federated edge learning system parameters and
  sample loss functions over `EuclideanSpace ℝ (Fin S)`.
- `totalSamples`, `deviceWeight`, `localLoss`, `globalLoss`, `globalLoss_eq_weighted_sum`,
  `sum_deviceWeight_eq_one`, `FeelSystem.deviceWeight_eq`, `FeelSystem.sum_deviceWeight_eq_one`:
  normalized device sample weights and empirical local/global objective functions.
- `compTime`, `channelRate`, `uploadTime`, `uploadTime_le_iff_channelGain_ge`,
  `rayleigh_channelGain_tail`, `llnSuccessProb`, `exactSuccessProb_eq_llnSuccessProb`: local
  computation latency, Shannon capacity, upload latency, Rayleigh squared-modulus tail, and exact
  outage complement under deterministic upload counts.
- `stochasticUploadSuccessProb_eq_integral`, `tendsto_stochasticSuccessProb_lln`,
  `tendsto_feelSystem_stochasticSuccessProb_lln`, `lemma2_poisson_scaling_counterexample`: exact
  joint Bernoulli-mask and Rayleigh-channel upload success probability, Law of Large Numbers
  convergence as $S \to \infty$ under normalized full-model upload scaling, and the Poisson-limit
  counterexample in the unscaled sparse regime $r = 1/S$.
- `llnSuccessProb_mono_deadline`, `llnSuccessProb_strictMono_deadline`,
  `llnSuccessProb_anti_sparse`, `llnSuccessProb_strictAnti_sparse`,
  `llnSuccessProb_mono_compFreq`, `llnSuccessProb_strictMono_compFreq`,
  `llnSuccessProb_mono_snr`, `llnSuccessProb_strictMono_snr`, `remark1_llnSuccessProb_mono`:
  Remark 1 comparative statics of `llnSuccessProb` in transmission deadline $T_D$, sparsity ratio
  $r$, computation frequency $f_m$, channel SNR $P_m \sigma_m^2 / (B N_0)$, and joint parameter
  changes across `FeelSystem`s.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Sections 2 & 2.1 (`\label{eq: the global loss function definition}`, lines 392--421):
    `FeelSystem`, `totalSamples`, `deviceWeight`, `localLoss`, `globalLoss`,
    `globalLoss_eq_weighted_sum`, `FeelSystem.sum_deviceWeight_eq_one`.
  - Section 2.2 (`\label{eq: data rate definition}`, lines 444--454): `channelRate`,
    `channelRate_pos`.
  - Section 3.1.2 (`\label{eq: definition of q}` line 588, Lemma 2
    `\label{lemma: transmission outage probability}` lines 594--616,
    `\label{eq: the computation of q}` line 600, Remark 1 lines 617--619): `compTime`,
    `uploadTime`, `uploadTime_le_iff_channelGain_ge`, `rayleigh_channelGain_tail`,
    `llnSuccessProb`, `exactSuccessProb_eq_llnSuccessProb`,
    `stochasticUploadSuccessProb_eq_integral`, `tendsto_stochasticSuccessProb_lln`,
    `tendsto_feelSystem_stochasticSuccessProb_lln`, `llnSuccessProb_mono_deadline`,
    `llnSuccessProb_strictMono_deadline`, `llnSuccessProb_anti_sparse`,
    `llnSuccessProb_strictAnti_sparse`, `llnSuccessProb_mono_compFreq`,
    `llnSuccessProb_strictMono_compFreq`, `llnSuccessProb_mono_snr`,
    `llnSuccessProb_strictMono_snr`, `remark1_llnSuccessProb_mono`.

## Formalization notes

- In Lemma 2, under normalized full-model upload
  scaling $(b S) / (B (T_D - \kappa / f_m)) = c$ as $S \to \infty$ at fixed sparsity $r \in [0, 1]$,
  $(\sum_{i=1}^S Z_i)/S$ concentrates at $r$ and the joint upload success probability converges to
  $\exp(-\gamma^{-1}(2^{c r} - 1))$ (`tendsto_stochasticSuccessProb_lln`,
  `tendsto_feelSystem_stochasticSuccessProb_lln`). In the unscaled sparse regime $r = 1/S$
  ($b = B = 1$, $S r = 1$), $\sum_{i=1}^S Z_i$ converges in law to $\mathrm{Poisson}(1)$ and the
  true asymptotic success probability exceeds $\exp(-1)$ by at least $\exp(-2)$
  (`lemma2_poisson_scaling_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2305_03969

/-! ### 1. FEEL System & Learning Model -/

/-- Wireless federated edge learning (FEEL) system with `M` heterogeneous edge devices training an
`S`-dimensional parameter vector over dedicated OFDMA sub-channels of bandwidth `B`. -/
structure FeelSystem where
  /-- Model dimension `S`. -/ S : ℕ
  /-- Positivity of model dimension `S`. -/ hS : 0 < S
  /-- Number of participating edge devices `M`. -/ M : ℕ
  /-- Positivity of device count `M`. -/ hM : 0 < M
  /-- Sub-channel bandwidth `B` (Hz). -/ B : ℝ
  /-- Positivity of sub-channel bandwidth `B`. -/ hB : 0 < B
  /-- Noise power spectral density `N₀` (W/Hz). -/ N₀ : ℝ
  /-- Positivity of noise power spectral density `N₀`. -/ hN₀ : 0 < N₀
  /-- CPU cycles `κ` required for one local update batch. -/ κ : ℝ
  /-- Nonnegativity of CPU cycle count `κ`. -/ hκ : 0 ≤ κ
  /-- Number of bits `b` used to encode each nonzero gradient entry and its index. -/ b : ℝ
  /-- Positivity of encoding bit count `b`. -/ hb : 0 < b
  /-- Local dataset size `d m` for each device `m`. -/ d : Fin M → ℕ
  /-- Positivity of each device's local dataset size. -/ hd_pos : ∀ m, 0 < d m
  /-- Uplink transmit power `P m` of device `m`. -/ P : Fin M → ℝ
  /-- Positivity of each device's transmit power. -/ hP : ∀ m, 0 < P m
  /-- Rayleigh fading channel variance `σ_m^2` of device `m`. -/ σSq : Fin M → ℝ
  /-- Positivity of each device's channel variance. -/ hσSq : ∀ m, 0 < σSq m
  /-- CPU clock frequency `f m` of device `m`. -/ f : Fin M → ℝ
  /-- Positivity of each device's CPU frequency. -/ hf : ∀ m, 0 < f m
  /-- Sample loss `sampleLoss m j w` for device `m`, sample `j`, and model `w`. -/
  sampleLoss : Fin M → ℕ → EuclideanSpace ℝ (Fin S) → ℝ

/-- Replace the model dimension `S` of a `FeelSystem` while preserving all device and channel
parameters. -/
@[expose]
def FeelSystem.withDim (sys : FeelSystem) (S' : ℕ) (hS' : 0 < S') : FeelSystem where
  S := S'; hS := hS'; M := sys.M; hM := sys.hM; B := sys.B; hB := sys.hB
  N₀ := sys.N₀; hN₀ := sys.hN₀; κ := sys.κ; hκ := sys.hκ; b := sys.b; hb := sys.hb
  d := sys.d; hd_pos := sys.hd_pos; P := sys.P; hP := sys.hP; σSq := sys.σSq; hσSq := sys.hσSq
  f := sys.f; hf := sys.hf; sampleLoss := fun m j _ ↦ sys.sampleLoss m j 0

/-- Total number of training samples `d = ∑ m, d m` across all edge devices. -/
def totalSamples (sys : FeelSystem) : ℕ := ∑ m : Fin sys.M, sys.d m

/-- Definitional equality for `totalSamples`. -/
theorem totalSamples_def (sys : FeelSystem) : totalSamples sys = ∑ m : Fin sys.M, sys.d m := by rfl

/-- Total sample count `totalSamples sys` is strictly positive. -/
theorem totalSamples_pos (sys : FeelSystem) : 0 < totalSamples sys := by
  rw [totalSamples_def]
  let m₀ : Fin sys.M := ⟨0, sys.hM⟩
  exact lt_of_lt_of_le (sys.hd_pos m₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m₀))

/-- Real-cast total sample count `(totalSamples sys : ℝ)` is nonzero. -/
theorem totalSamples_ne_zero (sys : FeelSystem) : (totalSamples sys : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (totalSamples_pos sys).ne'

/-- Normalized sample-count aggregation weight `d m / ∑ k, d k` for device `m`. -/
def deviceWeight {M : ℕ} (d : Fin M → ℕ) (m : Fin M) : ℝ := (d m : ℝ) / ∑ k : Fin M, (d k : ℝ)

/-- Definitional equality for `deviceWeight`. -/
theorem deviceWeight_def {M : ℕ} (d : Fin M → ℕ) (m : Fin M) :
    deviceWeight d m = (d m : ℝ) / ∑ k : Fin M, (d k : ℝ) := by rfl

/-- Nonnegativity of `deviceWeight`. -/
theorem deviceWeight_nonneg {M : ℕ} (d : Fin M → ℕ) (m : Fin M) : 0 ≤ deviceWeight d m := by
  rw [deviceWeight_def]; positivity

/-- Strict positivity of `deviceWeight d m` whenever `0 < d m`. -/
theorem deviceWeight_pos {M : ℕ} {d : Fin M → ℕ} {m : Fin M} (hdm : 0 < d m) :
    0 < deviceWeight d m := by
  rw [deviceWeight_def]
  have hsum : 0 < ∑ k : Fin M, d k :=
    lt_of_lt_of_le hdm (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m))
  exact div_pos (Nat.cast_pos.mpr hdm) (by exact_mod_cast hsum)

/-- Normalization `∑ m, deviceWeight d m = 1` when the total sample count is positive. -/
theorem sum_deviceWeight_eq_one {M : ℕ} {d : Fin M → ℕ} (hd : 0 < ∑ k : Fin M, d k) :
    ∑ m : Fin M, deviceWeight d m = 1 := by
  have hsum_pos : (0 : ℝ) < ∑ k : Fin M, (d k : ℝ) := by exact_mod_cast hd
  simp only [deviceWeight_def, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Expressing `deviceWeight sys.d m` via `totalSamples sys`. -/
theorem FeelSystem.deviceWeight_eq (sys : FeelSystem) (m : Fin sys.M) :
    deviceWeight sys.d m = (sys.d m : ℝ) / (totalSamples sys : ℝ) := by
  rw [deviceWeight_def, totalSamples_def, Nat.cast_sum]

/-- The device sample-fraction weights `deviceWeight sys.d m` sum to `1`. -/
theorem FeelSystem.sum_deviceWeight_eq_one (sys : FeelSystem) :
    ∑ m : Fin sys.M, deviceWeight sys.d m = 1 := by
  have hpos : 0 < ∑ k : Fin sys.M, sys.d k := by rw [← totalSamples_def]; exact totalSamples_pos sys
  exact Papers.arxiv_2305_03969.sum_deviceWeight_eq_one hpos

/-- Local empirical loss `L_m(w) = (1 / d_m) ∑_{j=0}^{d_m - 1} f(w; x_j, y_j)` on device `m`. -/
def localLoss (sys : FeelSystem) (m : Fin sys.M) (w : EuclideanSpace ℝ (Fin sys.S)) : ℝ :=
  (∑ j ∈ Finset.range (sys.d m), sys.sampleLoss m j w) / (sys.d m : ℝ)

/-- Definitional equality for `localLoss`. -/
theorem localLoss_def (sys : FeelSystem) (m : Fin sys.M) (w : EuclideanSpace ℝ (Fin sys.S)) :
    localLoss sys m w =
      (∑ j ∈ Finset.range (sys.d m), sys.sampleLoss m j w) / (sys.d m : ℝ) := by rfl

/-- Global empirical loss `L(w) = (1 / d) ∑_{m=1}^M ∑_{j=0}^{d_m - 1} f(w; x_j, y_j)`. -/
def globalLoss (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) : ℝ :=
  (∑ m : Fin sys.M, ∑ j ∈ Finset.range (sys.d m), sys.sampleLoss m j w) / (totalSamples sys : ℝ)

/-- Definitional equality for `globalLoss`. -/
theorem globalLoss_def (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) :
    globalLoss sys w =
      (∑ m : Fin sys.M, ∑ j ∈ Finset.range (sys.d m), sys.sampleLoss m j w) /
        (totalSamples sys : ℝ) := by rfl

/-- Decomposition of the global empirical loss as the sample-weighted convex combination of device
local losses. -/
theorem globalLoss_eq_weighted_sum (sys : FeelSystem) (w : EuclideanSpace ℝ (Fin sys.S)) :
    globalLoss sys w = ∑ m : Fin sys.M, deviceWeight sys.d m * localLoss sys m w := by
  rw [globalLoss_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hdm : (sys.d m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sys.hd_pos m).ne'
  rw [sys.deviceWeight_eq m, localLoss_def]
  field_simp [hdm]

/-! ### 2. OFDMA Rayleigh Channel & Exact Outage Complement -/

/-- Local computation time `T_{C,m} = κ / f_m` for device `m`. -/
def compTime (sys : FeelSystem) (m : Fin sys.M) : ℝ := sys.κ / sys.f m

/-- Definitional equality for `compTime`. -/
theorem compTime_def (sys : FeelSystem) (m : Fin sys.M) : compTime sys m = sys.κ / sys.f m := by rfl

/-- Local computation time `compTime sys m` is nonnegative. -/
theorem compTime_nonneg (sys : FeelSystem) (m : Fin sys.M) : 0 ≤ compTime sys m := by
  rw [compTime_def]; exact div_nonneg sys.hκ (sys.hf m).le

/-- Achievable Shannon uplink rate `C_m = B log₂(1 + P_m |h_m|^2 / (B N₀))` for squared channel
gain `hSq = |h_m|^2`. -/
def channelRate (sys : FeelSystem) (m : Fin sys.M) (hSq : ℝ) : ℝ :=
  sys.B * Real.logb 2 (1 + sys.P m * hSq / (sys.B * sys.N₀))

/-- Definitional equality for `channelRate`. -/
theorem channelRate_def (sys : FeelSystem) (m : Fin sys.M) (hSq : ℝ) :
    channelRate sys m hSq = sys.B * Real.logb 2 (1 + sys.P m * hSq / (sys.B * sys.N₀)) := by rfl

/-- Uplink transmission rate `channelRate sys m hSq` is strictly positive whenever `0 < hSq`. -/
theorem channelRate_pos (sys : FeelSystem) (m : Fin sys.M) {hSq : ℝ} (hhSq : 0 < hSq) :
    0 < channelRate sys m hSq := by
  rw [channelRate_def, Real.logb]
  have hsnr : 0 < sys.P m * hSq / (sys.B * sys.N₀) :=
    div_pos (mul_pos (sys.hP m) hhSq) (mul_pos sys.hB sys.hN₀)
  exact mul_pos sys.hB (div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two))

/-- Gradient uploading time `T_{U,m} = (b * s) / channelRate sys m hSq` when uploading `s` nonzero
coordinates over squared channel gain `hSq`. -/
def uploadTime (sys : FeelSystem) (m : Fin sys.M) (s hSq : ℝ) : ℝ :=
  (sys.b * s) / channelRate sys m hSq

/-- Definitional equality for `uploadTime`. -/
theorem uploadTime_def (sys : FeelSystem) (m : Fin sys.M) (s hSq : ℝ) :
    uploadTime sys m s hSq = (sys.b * s) / channelRate sys m hSq := by rfl

/-- Gradient uploading time `uploadTime sys m s hSq` is nonnegative for `0 ≤ s` and `0 < hSq`. -/
theorem uploadTime_nonneg (sys : FeelSystem) (m : Fin sys.M) {s hSq : ℝ}
    (hs : 0 ≤ s) (hhSq : 0 < hSq) : 0 ≤ uploadTime sys m s hSq := by
  rw [uploadTime_def]; exact div_nonneg (mul_nonneg sys.hb.le hs) (channelRate_pos sys m hhSq).le

/-- Deadline feasibility equivalence: for positive squared channel gain `hSq` and deadline
`T_D > compTime sys m`, completing the upload within `T_D - compTime sys m` is equivalent to `hSq`
meeting the exponential SNR threshold. -/
theorem uploadTime_le_iff_channelGain_ge (sys : FeelSystem) (m : Fin sys.M)
    {hSq s T_D : ℝ} (hhSq : 0 < hSq) (hTD : compTime sys m < T_D) :
    uploadTime sys m s hSq ≤ T_D - compTime sys m ↔
      (sys.B * sys.N₀ / sys.P m) *
        ((2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) - 1) ≤ hSq := by
  have hBrem_pos : 0 < sys.B * (T_D - compTime sys m) := mul_pos sys.hB (sub_pos.mpr hTD)
  have hBN_pos : 0 < sys.B * sys.N₀ := mul_pos sys.hB sys.hN₀
  have harg_pos : 0 < 1 + sys.P m * hSq / (sys.B * sys.N₀) := by
    linarith [div_pos (mul_pos (sys.hP m) hhSq) hBN_pos]
  rw [uploadTime_def, div_le_iff₀ (channelRate_pos sys m hhSq), channelRate_def, ← mul_assoc,
    mul_comm (T_D - compTime sys m) sys.B, ← div_le_iff₀' hBrem_pos, Real.logb,
    le_div_iff₀ (Real.log_pos one_lt_two), mul_comm _ (Real.log 2), ← Real.exp_le_exp,
    Real.exp_log harg_pos, ← Real.rpow_def_of_pos zero_lt_two, ← sub_le_iff_le_add',
    le_div_iff₀ hBN_pos, ← div_le_iff₀' (sys.hP m)]
  have hmul_eq : ((2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) - 1) *
      (sys.B * sys.N₀) / sys.P m =
      (sys.B * sys.N₀ / sys.P m) *
        ((2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) - 1) := by ring
  rw [hmul_eq]

private lemma hasLaw_norm_sq_channel (sys : FeelSystem) {Ω : Type*} [MeasureSpace Ω]
    {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) :
    HasLaw (fun ω ↦ ‖h ω m‖ ^ 2) (expMeasure (1 / sys.σSq m)) (ℙ : Measure Ω) := by
  have hnsq : HasLaw (fun ω ↦ ‖h ω m‖ ^ 2)
      ((expMeasure 1).map (fun x ↦ sys.σSq m * x)) (ℙ : Measure Ω) := by
    simpa only [Pi.zero_apply, sub_zero, hdiag m] using
      hh.norm_sq_sub_eval_properComplexGaussianMeasure hC m
  rwa [TauCeti.Probability.expMeasure_map_const_mul (sys.hσSq m)] at hnsq

/-- Rayleigh fading channel gain tail distribution: for a centered proper complex Gaussian channel
vector `h` with covariance diagonal `(C m m).re = sys.σSq m`, the squared channel gain `‖h ω m‖ ^ 2`
satisfies `ℙ.real {ω | u ≤ ‖h ω m‖ ^ 2} = Real.exp (-u / sys.σSq m)` for all `u ≥ 0`. -/
theorem rayleigh_channelGain_tail (sys : FeelSystem) {Ω : Type*} [MeasureSpace Ω]
    {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) {u : ℝ} (hu : 0 ≤ u) :
    (ℙ : Measure Ω).real {ω | u ≤ ‖h ω m‖ ^ 2} = Real.exp (-u / sys.σSq m) := by
  have hnsq := hasLaw_norm_sq_channel sys hC hdiag hh m
  rw [hnsq.measureReal_eq (measurableSet_Ici : MeasurableSet {x : ℝ | u ≤ x})]
  change (expMeasure (1 / sys.σSq m)).real (Set.Ici u) = Real.exp (-u / sys.σSq m)
  have hset_eq : (Set.Ioi u ∪ {u} : Set ℝ) = Set.Ici u := by
    ext x; simp [le_iff_lt_or_eq, or_comm]
  have h_ici_eq : (expMeasure (1 / sys.σSq m)).real (Set.Ici u) =
      (expMeasure (1 / sys.σSq m)).real (Set.Ioi u) := by
    rw [measureReal_def, ← hset_eq,
      measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton u),
      measure_singleton, add_zero, ← measureReal_def]
  rw [h_ici_eq, TauCeti.Probability.measureReal_Ioi_expMeasure (one_div_pos.mpr (sys.hσSq m)) u,
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  ring_nf

private lemma exactSuccessProb_of_nonneg (sys : FeelSystem) {Ω : Type*} [MeasureSpace Ω]
    {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) {s T_D : ℝ} (hs : 0 ≤ s) (hTD : compTime sys m < T_D) :
    (ℙ : Measure Ω).real {ω | uploadTime sys m s (‖h ω m‖ ^ 2) ≤ T_D - compTime sys m} =
      Real.exp (-(sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
        ((2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) - 1)) := by
  let u : ℝ := (sys.B * sys.N₀ / sys.P m) *
    ((2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) - 1)
  have hu : 0 ≤ u := by
    have hpow_ge : 1 ≤ (2 : ℝ) ^ ((sys.b * s) / (sys.B * (T_D - compTime sys m))) :=
      Real.one_le_rpow one_le_two
        (div_nonneg (mul_nonneg sys.hb.le hs) (mul_pos sys.hB (sub_pos.mpr hTD)).le)
    exact mul_nonneg (div_nonneg (mul_pos sys.hB sys.hN₀).le (sys.hP m).le) (sub_nonneg.mpr hpow_ge)
  have hae_set : ({ω | uploadTime sys m s (‖h ω m‖ ^ 2) ≤ T_D - compTime sys m} : Set Ω) =ᵐ[ℙ]
      {ω | u ≤ ‖h ω m‖ ^ 2} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (hasLaw_norm_sq_channel sys hC hdiag hh m)] with ω hω
    exact uploadTime_le_iff_channelGain_ge sys m hω hTD
  rw [measureReal_congr hae_set, rayleigh_channelGain_tail sys hC hdiag hh m hu]
  congr 1; dsimp [u]; ring_nf

/-- Large-dimension deterministic-sparsity successful transmission probability `q_m` under
sparsity ratio `r` and deadline `T_D`. -/
def llnSuccessProb (sys : FeelSystem) (m : Fin sys.M) (r T_D : ℝ) : ℝ :=
  Real.exp (-(sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
    ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) - 1))

/-- Definitional equality for `llnSuccessProb`. -/
theorem llnSuccessProb_def (sys : FeelSystem) (m : Fin sys.M) (r T_D : ℝ) :
    llnSuccessProb sys m r T_D =
      Real.exp (-(sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
        ((2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) - 1)) := by rfl

/-- Strict positivity `0 < llnSuccessProb sys m r T_D`. -/
theorem llnSuccessProb_pos (sys : FeelSystem) (m : Fin sys.M) (r T_D : ℝ) :
    0 < llnSuccessProb sys m r T_D := by rw [llnSuccessProb_def]; exact Real.exp_pos _

/-- Unit upper bound `llnSuccessProb sys m r T_D ≤ 1` for `0 ≤ r` and `compTime sys m < T_D`. -/
theorem llnSuccessProb_le_one (sys : FeelSystem) (m : Fin sys.M) {r T_D : ℝ}
    (hr : 0 ≤ r) (hTD : compTime sys m < T_D) : llnSuccessProb sys m r T_D ≤ 1 := by
  rw [llnSuccessProb_def, Real.exp_le_one_iff]
  have hpow_ge : 1 ≤ (2 : ℝ) ^ ((sys.b * (sys.S : ℝ) * r) / (sys.B * (T_D - compTime sys m))) :=
    Real.one_le_rpow one_le_two (div_nonneg (mul_nonneg (mul_nonneg sys.hb.le (Nat.cast_nonneg _))
      hr) (mul_pos sys.hB (sub_pos.mpr hTD)).le)
  have hcoeff : 0 ≤ sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_nonneg (mul_pos sys.hB sys.hN₀).le (mul_pos (sys.hP m) (sys.hσSq m)).le
  nlinarith

/-- Exact Rayleigh outage-complement probability under deterministic upload size `s = S * r`:
for `0 ≤ r` and `compTime sys m < T_D`, the probability of uploading within the remaining deadline
equals `llnSuccessProb sys m r T_D`. -/
theorem exactSuccessProb_eq_llnSuccessProb (sys : FeelSystem) {Ω : Type*} [MeasureSpace Ω]
    {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) {r T_D : ℝ} (hr : 0 ≤ r) (hTD : compTime sys m < T_D) :
    (ℙ : Measure Ω).real
        {ω | uploadTime sys m ((sys.S : ℝ) * r) (‖h ω m‖ ^ 2) ≤ T_D - compTime sys m} =
      llnSuccessProb sys m r T_D := by
  rw [exactSuccessProb_of_nonneg sys hC hdiag hh m (mul_nonneg (Nat.cast_nonneg _) hr) hTD,
    llnSuccessProb_def, ← mul_assoc]

/-! ### 3. Lemma 2: Stochastic Law of Large Numbers & Sparse 1/S-Scaling Counterexample -/

private lemma ae_mem_Icc_bernoulliMaskLaw {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∀ᵐ ω ∂(Optimization.bernoulliMaskLaw p), ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1 := by
  have hlaw : Optimization.bernoulliMaskLaw p = Measure.pi fun j ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p j, hp0 j, hp1 j⟩ := by
    rw [Optimization.bernoulliMaskLaw_def]
    congr with j; congr 1; ext; simp [max_eq_left (hp0 j), min_eq_left (hp1 j)]
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (Optimization.bernoulliMaskLaw p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp0 i, hp1 i⟩) := by
    rw [hlaw]; exact measurePreserving_eval _ i
  rw [ae_iff]
  have hpre : {ω : ι → ℝ | ω i ∉ Set.Icc (0 : ℝ) 1} =
      Function.eval i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, hmp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem ⟨p i, hp0 i, hp1 i⟩
    measurableSet_Icc.compl (by simp) (by simp)

private lemma measurable_uploadTime (sys : FeelSystem) (m : Fin sys.M) :
    Measurable (fun z : ℝ × ℝ ↦ uploadTime sys m z.1 z.2) := by
  have heq : (fun z : ℝ × ℝ ↦ uploadTime sys m z.1 z.2) = fun z ↦ (sys.b * z.1) /
      (sys.B * (Real.log (1 + sys.P m * z.2 / (sys.B * sys.N₀)) / Real.log 2)) := by
    ext z; rw [uploadTime_def, channelRate_def, Real.logb]
  rw [heq]; fun_prop

/-- Exact joint mask-channel successful transmission probability: under the product law of an
independent Bernoulli sparsification mask `Optimization.bernoulliMaskLaw p` (`p i ∈ [0, 1]`) and a
proper complex Gaussian channel `h` (`(C m m).re = sys.σSq m`), the probability of completing
gradient upload within `T_D - compTime sys m` equals the expectation over the random mask count
`∑ i, ω_mask i` of the Rayleigh exponential tail. -/
theorem stochasticUploadSuccessProb_eq_integral (sys : FeelSystem)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {C : Matrix (Fin sys.M) (Fin sys.M) ℂ} (hC : C.PosSemidef)
    (hdiag : ∀ m, (C m m).re = sys.σSq m) {h : Ω → Fin sys.M → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 C) (ℙ : Measure Ω))
    (m : Fin sys.M) {p : Fin sys.S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {T_D : ℝ} (hTD : compTime sys m < T_D) :
    ((Optimization.bernoulliMaskLaw p).prod (ℙ : Measure Ω)).real
        {z : (Fin sys.S → ℝ) × Ω |
          uploadTime sys m (∑ i : Fin sys.S, z.1 i) (‖h z.2 m‖ ^ 2) ≤ T_D - compTime sys m} =
      ∫ ω_mask : Fin sys.S → ℝ,
        Real.exp (-(sys.B * sys.N₀ / (sys.P m * sys.σSq m)) *
          ((2 : ℝ) ^ ((sys.b * ∑ i : Fin sys.S, ω_mask i) /
            (sys.B * (T_D - compTime sys m))) - 1))
        ∂(Optimization.bernoulliMaskLaw p) := by
  let μ := Optimization.bernoulliMaskLaw p
  let g : Ω → ℝ := fun ω ↦ ‖h ω m‖ ^ 2
  have hg : AEMeasurable g (ℙ : Measure Ω) :=
    (hasLaw_norm_sq_channel sys hC hdiag hh m).aemeasurable
  let g₀ : Ω → ℝ := hg.mk g
  let E : Set ((Fin sys.S → ℝ) × Ω) :=
    {z | uploadTime sys m (∑ i : Fin sys.S, z.1 i) (g z.2) ≤ T_D - compTime sys m}
  let E₀ : Set ((Fin sys.S → ℝ) × Ω) :=
    {z | uploadTime sys m (∑ i : Fin sys.S, z.1 i) (g₀ z.2) ≤ T_D - compTime sys m}
  have hE_ae : E =ᵐ[μ.prod (ℙ : Measure Ω)] E₀ := by
    filter_upwards [(measurePreserving_snd (μ := μ)
      (ν := (ℙ : Measure Ω))).quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk] with z hz
    change g z.2 = g₀ z.2 at hz
    change uploadTime sys m (∑ i, z.1 i) (g z.2) ≤ T_D - compTime sys m ↔
      uploadTime sys m (∑ i, z.1 i) (g₀ z.2) ≤ T_D - compTime sys m
    rw [hz]
  have hE₀_meas : MeasurableSet E₀ := by
    have hsum_meas : Measurable (fun z : (Fin sys.S → ℝ) × Ω ↦ ∑ i : Fin sys.S, z.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst
    exact measurableSet_le
      ((measurable_uploadTime sys m).comp (hsum_meas.prodMk (hg.measurable_mk.comp measurable_snd)))
      measurable_const
  change (μ.prod (ℙ : Measure Ω)).real E = _
  rw [measureReal_congr hE_ae]
  have hind_eq : (μ.prod (ℙ : Measure Ω)).real E₀ =
      ∫ z, E₀.indicator (fun _ ↦ (1 : ℝ)) z ∂(μ.prod (ℙ : Measure Ω)) := by
    simpa using (integral_indicator_const (1 : ℝ) hE₀_meas).symm
  rw [hind_eq, MeasureTheory.integral_prod _
    ((integrable_indicator_iff hE₀_meas).mpr integrableOn_const)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Icc_bernoulliMaskLaw hp0 hp1] with ω_mask hω_mask
  have hslice_int : ∫ ω, E₀.indicator (fun _ ↦ (1 : ℝ)) (ω_mask, ω) ∂(ℙ : Measure Ω) =
      (ℙ : Measure Ω).real (Prod.mk ω_mask ⁻¹' E₀) := by
    change ∫ ω, (Prod.mk ω_mask ⁻¹' E₀).indicator (fun _ ↦ (1 : ℝ)) ω ∂(ℙ : Measure Ω) = _
    simpa using integral_indicator_const (1 : ℝ) (measurable_prodMk_left hE₀_meas)
  have hslice_ae : (Prod.mk ω_mask ⁻¹' E₀ : Set Ω) =ᵐ[ℙ]
      {ω | uploadTime sys m (∑ i : Fin sys.S, ω_mask i) (g ω) ≤ T_D - compTime sys m} := by
    filter_upwards [hg.ae_eq_mk] with ω hω
    change uploadTime sys m (∑ i, ω_mask i) (g₀ ω) ≤ T_D - compTime sys m ↔
      uploadTime sys m (∑ i, ω_mask i) (g ω) ≤ T_D - compTime sys m
    rw [hω]
  rw [hslice_int, measureReal_congr hslice_ae]
  exact exactSuccessProb_of_nonneg sys hC hdiag hh m
    (Finset.sum_nonneg fun i _ ↦ (hω_mask i).1) hTD

private lemma lipschitz_exp_rpow_on_Icc {γ_inv c : ℝ} (hγ : 0 ≤ γ_inv) (hc : 0 ≤ c)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖Real.exp (-γ_inv * ((2 : ℝ) ^ (c * y) - 1)) -
        Real.exp (-γ_inv * ((2 : ℝ) ^ (c * x) - 1))‖ ≤
      (γ_inv * (Real.log 2 * c) * Real.exp (Real.log 2 * c)) * ‖y - x‖ := by
  let k : ℝ := Real.log 2 * c
  have hk : 0 ≤ k := mul_nonneg (Real.log_pos one_lt_two).le hc
  let φ : ℝ → ℝ := fun u ↦ -γ_inv * (Real.exp (k * u) - 1)
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-γ_inv * ((2 : ℝ) ^ (c * u) - 1))
  have hψ_eq : ψ = fun u ↦ Real.exp (φ u) := by
    ext u; dsimp [ψ, φ, k]; rw [Real.rpow_def_of_pos zero_lt_two, mul_assoc]
  let ψ' : ℝ → ℝ := fun u ↦ Real.exp (φ u) * (-γ_inv * (Real.exp (k * u) * k))
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' u) (Set.Icc 0 1) u := by
    intro u _; rw [hψ_eq]
    have hd1 : HasDerivAt (fun v : ℝ ↦ k * v) k u := by simpa using (hasDerivAt_id u).const_mul k
    exact ((Real.hasDerivAt_exp _).comp u
      ((((Real.hasDerivAt_exp _).comp u hd1).sub_const 1).const_mul (-γ_inv))).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖ψ' u‖ ≤ γ_inv * k * Real.exp k := by
    intro u hu
    have hexp_ge1 : 1 ≤ Real.exp (k * u) := Real.one_le_exp (mul_nonneg hk hu.1)
    have hexp_le : Real.exp (k * u) ≤ Real.exp k :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hk hu.2)
    have hexpφ_le1 : Real.exp (φ u) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sub_nonneg.mpr hexp_ge1))
    rw [Real.norm_eq_abs]; dsimp [ψ']
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg hγ,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hk]
    linarith [mul_le_mul hexpφ_le1
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le hk) hγ)
      (by positivity) zero_le_one]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) hx hy

private lemma tendsto_stochasticSuccessProb_lln_card {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (hcard : Filter.Tendsto (fun n ↦ Fintype.card (ι n)) Filter.atTop Filter.atTop)
    {γ_inv c r : ℝ} (hγ : 0 ≤ γ_inv) (hc : 0 ≤ c) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {p : (n : ℕ) → ι n → ℝ} (hp0 : ∀ n i, 0 ≤ p n i) (hp1 : ∀ n i, p n i ≤ 1)
    (hmean : ∀ᶠ n in Filter.atTop, (∑ i : ι n, p n i) / (Fintype.card (ι n) : ℝ) = r) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω : ι n → ℝ,
        Real.exp (-γ_inv * ((2 : ℝ) ^ (c * ((∑ i : ι n, ω i) / (Fintype.card (ι n) : ℝ))) - 1))
        ∂(Optimization.bernoulliMaskLaw (p n)))
      Filter.atTop
      (nhds (Real.exp (-γ_inv * ((2 : ℝ) ^ (c * r) - 1)))) := by
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-γ_inv * ((2 : ℝ) ^ (c * u) - 1))
  let L : ℝ := γ_inv * (Real.log 2 * c) * Real.exp (Real.log 2 * c)
  have hL : 0 ≤ L := mul_nonneg
    (mul_nonneg hγ (mul_nonneg (Real.log_pos one_lt_two).le hc)) (Real.exp_pos _).le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(∫ ω : ι n → ℝ, ψ ((∑ i : ι n, ω i) / (Fintype.card (ι n) : ℝ))
          ∂(Optimization.bernoulliMaskLaw (p n))) - ψ r‖ ≤
        L * ((5 / 8 : ℝ) / Real.sqrt (Fintype.card (ι n) : ℝ)) := by
    filter_upwards [hcard.eventually (Filter.eventually_ge_atTop 1), hmean] with n hn hmean_n
    let K : ℝ := (Fintype.card (ι n) : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    let μ := Optimization.bernoulliMaskLaw (p n)
    let u : (ι n → ℝ) → ℝ := fun ω ↦ (∑ i : ι n, ω i) / K
    have hu_meas : Measurable u :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const K
    have hu_Icc : ∀ᵐ ω ∂μ, u ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [ae_mem_Icc_bernoulliMaskLaw (hp0 n) (hp1 n)] with ω hω
      exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hω i).1) hK_pos.le,
        (div_le_one hK_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (hω i).2).trans_eq (by simp [K]))⟩
    have hψ_cont : Continuous ψ := by
      have heq : ψ = fun v ↦ Real.exp (-γ_inv * (Real.exp (Real.log 2 * (c * v)) - 1)) := by
        ext v; dsimp [ψ]; rw [Real.rpow_def_of_pos zero_lt_two]
      rw [heq]; fun_prop
    have hψu_int : Integrable (fun ω ↦ ψ (u ω)) μ := by
      refine Integrable.of_bound (hψ_cont.measurable.comp hu_meas).aestronglyMeasurable 1 ?_
      filter_upwards [hu_Icc] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [Real.one_le_rpow one_le_two (mul_nonneg hc hω.1)]
    have hsub_eq : (∫ ω, ψ (u ω) ∂μ) - ψ r = ∫ ω, (ψ (u ω) - ψ r) ∂μ := by
      rw [integral_sub hψu_int (integrable_const (ψ r)), integral_const, probReal_univ, one_smul]
    let δ : ℝ := 1 / Real.sqrt K
    have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
    have hδ_pos : 0 < δ := one_div_pos.mpr hsqrt_pos
    have hsq_int : Integrable (fun ω ↦ (u ω - r) ^ 2) μ := by
      refine Integrable.of_bound
        (((hu_meas.sub measurable_const).pow_const 2).aestronglyMeasurable) 1 ?_
      filter_upwards [hu_Icc] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
      exact abs_sub_le_iff.mpr ⟨by linarith [hω.2, hr.1], by linarith [hω.1, hr.2]⟩
    have hpointwise : ∀ᵐ ω ∂μ, ‖ψ (u ω) - ψ r‖ ≤ L * (δ / 2 + (u ω - r) ^ 2 / (2 * δ)) := by
      filter_upwards [hu_Icc] with ω hω
      have hamgm : ‖u ω - r‖ ≤ δ / 2 + (u ω - r) ^ 2 / (2 * δ) := by
        rw [Real.norm_eq_abs, ← sub_nonneg]
        have hring : δ / 2 + (u ω - r) ^ 2 / (2 * δ) - |u ω - r| =
            (|u ω - r| - δ) ^ 2 / (2 * δ) := by
          field_simp [hδ_pos.ne']; nlinarith [sq_abs (u ω - r)]
        exact hring ▸ div_nonneg (sq_nonneg _) (by positivity)
      exact (lipschitz_exp_rpow_on_Icc hγ hc hr hω).trans (mul_le_mul_of_nonneg_left hamgm hL)
    have hint_le : ‖(∫ ω, ψ (u ω) ∂μ) - ψ r‖ ≤
        L * (δ / 2 + (∫ ω, (u ω - r) ^ 2 ∂μ) / (2 * δ)) := by
      rw [hsub_eq]
      calc ‖∫ ω, (ψ (u ω) - ψ r) ∂μ‖
          ≤ ∫ ω, ‖ψ (u ω) - ψ r‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, L * (δ / 2 + (u ω - r) ^ 2 / (2 * δ)) ∂μ :=
            integral_mono_ae (hψu_int.sub (integrable_const (ψ r))).norm
              (((integrable_const (δ / 2)).add (hsq_int.div_const (2 * δ))).const_mul L) hpointwise
        _ = L * (δ / 2 + (∫ ω, (u ω - r) ^ 2 ∂μ) / (2 * δ)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hsq_int.div_const _),
              integral_const, probReal_univ, one_smul, integral_div]
    have hcoord_memLp : ∀ i : ι n, MemLp (fun ω : ι n → ℝ ↦ ω i) 2 μ := fun i ↦ by
      refine memLp_of_bounded (a := 0) (b := 1) ?_ (measurable_pi_apply i).aestronglyMeasurable 2
      filter_upwards [ae_mem_Icc_bernoulliMaskLaw (hp0 n) (hp1 n)] with ω hω
      exact hω i
    have hu_mean : ∫ ω, u ω ∂μ = r := by
      dsimp [u]
      rw [integral_div,
        integral_finsetSum Finset.univ fun i _ ↦ (hcoord_memLp i).integrable one_le_two]
      have hsum_eq : ∑ i : ι n, (∫ ω, ω i ∂μ) = ∑ i : ι n, p n i :=
        Finset.sum_congr rfl fun i _ ↦ Optimization.integral_eval_bernoulliMaskLaw (hp0 n) (hp1 n) i
      exact hsum_eq ▸ hmean_n
    have hvar_u : ∫ ω, (u ω - r) ^ 2 ∂μ ≤ 1 / (4 * K) := by
      have hvar_eq : ∫ ω, (u ω - r) ^ 2 ∂μ = Var[u; μ] := by
        rw [ProbabilityTheory.variance_eq_integral hu_meas.aemeasurable, hu_mean]
      have hu_smul : u = (1 / K) • ∑ i ∈ Finset.univ, fun ω : ι n → ℝ ↦ ω i := by
        ext ω; simp [u, div_eq_inv_mul]
      have hvar_sum : Var[∑ i ∈ Finset.univ, fun ω : ι n → ℝ ↦ ω i; μ] =
          ∑ i : ι n, p n i * (1 - p n i) := by
        rw [IndepFun.variance_sum (fun i _ ↦ hcoord_memLp i)
          (fun i _ j _ hij ↦ Optimization.indepFun_eval_bernoulliMaskLaw (p n) hij)]
        exact Finset.sum_congr rfl fun i _ ↦
          Optimization.variance_eval_bernoulliMaskLaw (hp0 n) (hp1 n) i
      have hsum_le : ∑ i : ι n, p n i * (1 - p n i) ≤ K / 4 :=
        (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦ by
          nlinarith [sq_nonneg (p n i - 1 / 2)]).trans_eq (by simp [K]; ring)
      rw [hvar_eq, hu_smul, variance_smul, hvar_sum]
      exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hK_pos.ne'])
    have hcomb : δ / 2 + (∫ ω, (u ω - r) ^ 2 ∂μ) / (2 * δ) ≤ (5 / 8 : ℝ) / Real.sqrt K := by
      have hstep : δ / 2 + (∫ ω, (u ω - r) ^ 2 ∂μ) / (2 * δ) ≤
          δ / 2 + (1 / (4 * K)) / (2 * δ) := by gcongr
      have halg : δ / 2 + (1 / (4 * K)) / (2 * δ) = (5 / 8 : ℝ) / Real.sqrt K := by
        dsimp [δ]; field_simp [hsqrt_pos.ne', hK_pos.ne']
        nlinarith [Real.mul_self_sqrt hK_pos.le]
      exact hstep.trans_eq halg
    exact hint_le.trans (mul_le_mul_of_nonneg_left hcomb hL)
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ L * ((5 / 8 : ℝ) / Real.sqrt (Fintype.card (ι n) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsqrt_top := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (5 / 8 : ℝ)).div_atTop hsqrt_top).const_mul L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev

/-- Stochastic Law of Large Numbers for independent Bernoulli sparsification masks: for any
`γ_inv ≥ 0`, `c ≥ 0`, `r ∈ [0, 1]`, and coordinate probability family `p : (S : ℕ) → Fin S → [0, 1]`
with mean sparsity `(∑ i, p S i) / S = r` for `S > 0`, the expected exponential outage-complement
converges to `Real.exp (-γ_inv * (2 ^ (c * r) - 1))` as `S → ∞`. -/
theorem tendsto_stochasticSuccessProb_lln {γ_inv c r : ℝ} (hγ : 0 ≤ γ_inv) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {p : (S : ℕ) → Fin S → ℝ}
    (hp0 : ∀ S i, 0 ≤ p S i) (hp1 : ∀ S i, p S i ≤ 1)
    (hmean : ∀ S, 0 < S → (∑ i : Fin S, p S i) / (S : ℝ) = r) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∫ ω : Fin S → ℝ,
        Real.exp (-γ_inv * ((2 : ℝ) ^ (c * ((∑ i : Fin S, ω i) / (S : ℝ))) - 1))
        ∂(Optimization.bernoulliMaskLaw (p S)))
      Filter.atTop (nhds (Real.exp (-γ_inv * ((2 : ℝ) ^ (c * r) - 1)))) := by
  have hcard : Filter.Tendsto (fun S : ℕ ↦ Fintype.card (Fin S)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.congr fun S ↦ (Fintype.card_fin S).symm
  have hmean_ev : ∀ᶠ S : ℕ in Filter.atTop,
      (∑ i : Fin S, p S i) / (Fintype.card (Fin S) : ℝ) = r := by
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    simpa only [Fintype.card_fin] using hmean S (Nat.succ_le_iff.mp hS)
  simpa only [Fintype.card_fin] using
    tendsto_stochasticSuccessProb_lln_card hcard hγ hc hr hp0 hp1 hmean_ev

/-- Specialization of the stochastic Law of Large Numbers to a sequence of `FeelSystem`s where
`sys_seq S` has dimension `S`, inverse-SNR parameter `B * N₀ / (P m * σSq m) = γ_inv`, and
normalized full-model upload factor `(b * S) / (B * (T_D - compTime)) = c`: the joint
Bernoulli-mask and Rayleigh-channel upload success probability converges to
`Real.exp (-γ_inv * (2 ^ (c * r) - 1))` as `S → ∞`. -/
theorem tendsto_feelSystem_stochasticSuccessProb_lln (sys_seq : ℕ → FeelSystem)
    {Ω : ℕ → Type*} [∀ S, MeasureSpace (Ω S)] [∀ S, IsProbabilityMeasure (ℙ : Measure (Ω S))]
    {C : (S : ℕ) → Matrix (Fin (sys_seq S).M) (Fin (sys_seq S).M) ℂ}
    (hC : ∀ S, (C S).PosSemidef) (hdiag : ∀ S k, (C S k k).re = (sys_seq S).σSq k)
    {h : (S : ℕ) → Ω S → Fin (sys_seq S).M → ℂ}
    (hh : ∀ S, HasLaw (h S)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (C S)) (ℙ : Measure (Ω S)))
    (m : (S : ℕ) → Fin (sys_seq S).M) (T_D : ℕ → ℝ) {γ_inv c r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hdim : ∀ S, 0 < S → (sys_seq S).S = S)
    (hTD : ∀ S, 0 < S → compTime (sys_seq S) (m S) < T_D S)
    (hsnr : ∀ S, 0 < S →
      (sys_seq S).B * (sys_seq S).N₀ / ((sys_seq S).P (m S) * (sys_seq S).σSq (m S)) = γ_inv)
    (hupload : ∀ S, 0 < S →
      ((sys_seq S).b * ((sys_seq S).S : ℝ)) /
        ((sys_seq S).B * (T_D S - compTime (sys_seq S) (m S))) = c)
    {p : (S : ℕ) → Fin (sys_seq S).S → ℝ} (hp0 : ∀ S i, 0 ≤ p S i) (hp1 : ∀ S i, p S i ≤ 1)
    (hmean : ∀ S, 0 < S → (∑ i : Fin (sys_seq S).S, p S i) / ((sys_seq S).S : ℝ) = r) :
    Filter.Tendsto
      (fun S : ℕ ↦ ((Optimization.bernoulliMaskLaw (p S)).prod (ℙ : Measure (Ω S))).real
        {z : (Fin (sys_seq S).S → ℝ) × Ω S |
          uploadTime (sys_seq S) (m S) (∑ i : Fin (sys_seq S).S, z.1 i)
            (‖h S z.2 (m S)‖ ^ 2) ≤ T_D S - compTime (sys_seq S) (m S)})
      Filter.atTop (nhds (Real.exp (-γ_inv * ((2 : ℝ) ^ (c * r) - 1)))) := by
  have hγ : 0 ≤ γ_inv := by
    rw [← hsnr 1 Nat.one_pos]
    exact div_nonneg (mul_pos (sys_seq 1).hB (sys_seq 1).hN₀).le
      (mul_pos ((sys_seq 1).hP (m 1)) ((sys_seq 1).hσSq (m 1))).le
  have hc : 0 ≤ c := by
    rw [← hupload 1 Nat.one_pos]
    exact div_nonneg (mul_nonneg (sys_seq 1).hb.le (Nat.cast_nonneg _))
      (mul_pos (sys_seq 1).hB (sub_pos.mpr (hTD 1 Nat.one_pos))).le
  have hcard : Filter.Tendsto (fun S : ℕ ↦ Fintype.card (Fin (sys_seq S).S))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_id.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    simp [hdim S (Nat.succ_le_iff.mp hS)]
  have hmean_ev : ∀ᶠ S : ℕ in Filter.atTop,
      (∑ i : Fin (sys_seq S).S, p S i) / (Fintype.card (Fin (sys_seq S).S) : ℝ) = r := by
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    simpa only [Fintype.card_fin] using hmean S (Nat.succ_le_iff.mp hS)
  refine (tendsto_stochasticSuccessProb_lln_card hcard hγ hc hr hp0 hp1 hmean_ev).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  have hS_pos : 0 < S := Nat.succ_le_iff.mp hS
  rw [stochasticUploadSuccessProb_eq_integral (sys_seq S) (hC S) (hdiag S) (hh S) (m S)
    (hp0 S) (hp1 S) (hTD S hS_pos)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_mask ↦ ?_)
  dsimp only
  have hdim_ne : ((sys_seq S).S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sys_seq S).hS.ne'
  have hexp_eq : ((sys_seq S).b * ∑ i : Fin (sys_seq S).S, ω_mask i) /
      ((sys_seq S).B * (T_D S - compTime (sys_seq S) (m S))) =
      c * ((∑ i : Fin (sys_seq S).S, ω_mask i) / (Fintype.card (Fin (sys_seq S).S) : ℝ)) := by
    rw [Fintype.card_fin, ← hupload S hS_pos]; field_simp [hdim_ne]
  rw [hsnr S hS_pos, hexp_eq]

/-- Counterexample to the $1/S$-scaling interpretation of the asymptotic outage formula: when
`S * r = 1` with independent coordinate masks `Z_i ~ Ber(1 / S)`, the total nonzero count
converges in law to `K ~ Poisson(1)` (`ProbabilityTheory.poissonMeasure 1`), and the true
asymptotic success probability `∑' k, (poissonMeasure 1).real {k} * exp(-(2^k - 1))` (also equal
to `∫ k, exp(-(2^k - 1)) ∂(poissonMeasure 1)`) strictly exceeds the deterministic substitution
`exp(-(2^1 - 1)) = exp(-1)` by at least `exp(-2)`. -/
theorem lemma2_poisson_scaling_counterexample :
    ∃ sys : FeelSystem,
      (∀ (S' : ℕ) (hS' : 0 < S'),
        llnSuccessProb (sys.withDim S' hS') ⟨0, sys.hM⟩ (1 / (S' : ℝ)) 1 =
          Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1))) ∧
      (∀ k : ℕ, Filter.Tendsto
        (fun n : ℕ ↦ (n.choose k : ℝ) * (1 / (n : ℝ)) ^ k * (1 - 1 / (n : ℝ)) ^ (n - k))
        Filter.atTop (nhds ((ProbabilityTheory.poissonMeasure 1).real {k}))) ∧
      Summable (fun k : ℕ ↦
        (ProbabilityTheory.poissonMeasure 1).real {k} * Real.exp (-((2 : ℝ) ^ k - 1))) ∧
      (∑' k : ℕ, (ProbabilityTheory.poissonMeasure 1).real {k} *
          Real.exp (-((2 : ℝ) ^ k - 1)) =
        ∫ k : ℕ, Real.exp (-((2 : ℝ) ^ k - 1)) ∂(ProbabilityTheory.poissonMeasure 1)) ∧
      Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1)) + Real.exp (-2) ≤
        ∑' k : ℕ, (ProbabilityTheory.poissonMeasure 1).real {k} *
          Real.exp (-((2 : ℝ) ^ k - 1)) ∧
      Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1)) <
        ∑' k : ℕ, (ProbabilityTheory.poissonMeasure 1).real {k} *
          Real.exp (-((2 : ℝ) ^ k - 1)) := by
  let sys : FeelSystem :=
    { S := 1, hS := Nat.one_pos, M := 1, hM := Nat.one_pos, B := 1, hB := zero_lt_one
      N₀ := 1, hN₀ := zero_lt_one, κ := 0, hκ := le_rfl, b := 1, hb := zero_lt_one
      d := fun _ ↦ 1, hd_pos := fun _ ↦ Nat.one_pos, P := fun _ ↦ 1, hP := fun _ ↦ zero_lt_one
      σSq := fun _ ↦ 1, hσSq := fun _ ↦ zero_lt_one, f := fun _ ↦ 1, hf := fun _ ↦ zero_lt_one
      sampleLoss := fun _ _ _ ↦ 0 }
  have hsumm : Summable (fun k : ℕ ↦
      (ProbabilityTheory.poissonMeasure 1).real {k} * Real.exp (-((2 : ℝ) ^ k - 1))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      (fun k ↦ mul_le_of_le_one_right measureReal_nonneg
        (Real.exp_le_one_iff.mpr (by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)])))
      ?_
    have hsing : (fun k : ℕ ↦ (ProbabilityTheory.poissonMeasure 1).real {k}) =
        fun k : ℕ ↦ Real.exp (-(1 : ℝ≥0)) * ((1 : ℝ≥0) : ℝ) ^ k / (k.factorial : ℝ) := by
      ext k; exact ProbabilityTheory.poissonMeasure_real_singleton 1 k
    rw [hsing]; exact (ProbabilityTheory.hasSum_one_poissonMeasure 1).summable
  have hlower : Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1)) + Real.exp (-2) ≤
      ∑' k : ℕ, (ProbabilityTheory.poissonMeasure 1).real {k} *
        Real.exp (-((2 : ℝ) ^ k - 1)) := by
    have hpart := hsumm.sum_le_tsum (Finset.range 2)
      (fun k _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hpart
    have ht0 : (ProbabilityTheory.poissonMeasure 1).real {0} *
        Real.exp (-((2 : ℝ) ^ (0 : ℕ) - 1)) = Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1)) := by
      rw [ProbabilityTheory.poissonMeasure_real_singleton]; norm_num
    have ht1 : (ProbabilityTheory.poissonMeasure 1).real {1} *
        Real.exp (-((2 : ℝ) ^ (1 : ℕ) - 1)) = Real.exp (-2) := by
      rw [ProbabilityTheory.poissonMeasure_real_singleton]
      simp only [NNReal.coe_one, pow_one, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [← Real.exp_add]; ring_nf
    linarith
  refine ⟨sys, ?_, ?_, hsumm, ?_, hlower, ?_⟩
  · intro S' hS'
    have hS'_ne : (S' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS'.ne'
    rw [llnSuccessProb_def, compTime_def]
    dsimp [FeelSystem.withDim, sys]
    rw [mul_assoc (1 : ℝ) (S' : ℝ) (1 / (S' : ℝ)), mul_one_div_cancel hS'_ne]; norm_num
  · intro k
    have hr : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hn).ne'
      field_simp [hn_ne]
    have hlim := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr
    have hsing : (ProbabilityTheory.poissonMeasure 1).real {k} =
        Real.exp (-1) * (1 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [ProbabilityTheory.poissonMeasure_real_singleton]; simp
    rwa [hsing]
  · rw [ProbabilityTheory.integral_poissonMeasure 1 (fun k : ℕ ↦ Real.exp (-((2 : ℝ) ^ k - 1)))]
    refine tsum_congr fun k ↦ ?_
    rw [ProbabilityTheory.poissonMeasure_real_singleton, smul_eq_mul]
  · linarith [Real.exp_pos (-2)]

/-! ### 4. Remark 1: Comparative Statics of Asymptotic Transmission Success Probability -/

private lemma exp_neg_mul_two_pow_le {γ₁ γ₂ e₁ e₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hγ : γ₂ ≤ γ₁)
    (he₂ : 0 ≤ e₂) (he : e₂ ≤ e₁) :
    Real.exp (-γ₁ * ((2 : ℝ) ^ e₁ - 1)) ≤ Real.exp (-γ₂ * ((2 : ℝ) ^ e₂ - 1)) := by
  have hp₂ : 0 ≤ (2 : ℝ) ^ e₂ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two he₂)
  have hp_le : (2 : ℝ) ^ e₂ - 1 ≤ (2 : ℝ) ^ e₁ - 1 :=
    sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two he) 1
  have hmul : γ₂ * ((2 : ℝ) ^ e₂ - 1) ≤ γ₁ * ((2 : ℝ) ^ e₁ - 1) :=
    mul_le_mul hγ hp_le hp₂ (hγ₂.trans hγ)
  exact Real.exp_le_exp.mpr (by linarith)

private lemma exp_neg_mul_two_pow_lt_of_lt_exp {γ₁ γ₂ e₁ e₂ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ ≤ γ₁)
    (he₂ : 0 ≤ e₂) (he : e₂ < e₁) :
    Real.exp (-γ₁ * ((2 : ℝ) ^ e₁ - 1)) < Real.exp (-γ₂ * ((2 : ℝ) ^ e₂ - 1)) := by
  have hp₂ : 0 ≤ (2 : ℝ) ^ e₂ - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two he₂)
  have hp_lt : (2 : ℝ) ^ e₂ - 1 < (2 : ℝ) ^ e₁ - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two he) 1
  have h1 : γ₂ * ((2 : ℝ) ^ e₂ - 1) ≤ γ₁ * ((2 : ℝ) ^ e₂ - 1) :=
    mul_le_mul_of_nonneg_right hγ hp₂
  have h2 : γ₁ * ((2 : ℝ) ^ e₂ - 1) < γ₁ * ((2 : ℝ) ^ e₁ - 1) :=
    mul_lt_mul_of_pos_left hp_lt (hγ₂.trans_le hγ)
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma exp_neg_mul_two_pow_lt_of_lt_coeff {γ₁ γ₂ e₁ e₂ : ℝ} (hγ₂ : 0 < γ₂) (hγ : γ₂ < γ₁)
    (he₂ : 0 < e₂) (he : e₂ ≤ e₁) :
    Real.exp (-γ₁ * ((2 : ℝ) ^ e₁ - 1)) < Real.exp (-γ₂ * ((2 : ℝ) ^ e₂ - 1)) := by
  have hp₂ : 0 < (2 : ℝ) ^ e₂ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two he₂)
  have hp_le : (2 : ℝ) ^ e₂ - 1 ≤ (2 : ℝ) ^ e₁ - 1 :=
    sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two he) 1
  have h1 : γ₂ * ((2 : ℝ) ^ e₂ - 1) < γ₁ * ((2 : ℝ) ^ e₂ - 1) :=
    mul_lt_mul_of_pos_right hγ hp₂
  have h2 : γ₁ * ((2 : ℝ) ^ e₂ - 1) ≤ γ₁ * ((2 : ℝ) ^ e₁ - 1) :=
    mul_le_mul_of_nonneg_left hp_le (hγ₂.trans hγ).le
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Monotonicity of `llnSuccessProb sys m r` with respect to the transmission deadline `T_D` on
`Set.Ioi (compTime sys m)` for `0 ≤ r`. -/
theorem llnSuccessProb_mono_deadline (sys : FeelSystem) (m : Fin sys.M)
    {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun T_D ↦ llnSuccessProb sys m r T_D) (Set.Ioi (compTime sys m)) := by
  intro T₁ hT₁ T₂ hT₂ hle
  dsimp only
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ : 0 ≤ sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_nonneg (mul_pos sys.hB sys.hN₀).le (mul_pos (sys.hP m) (sys.hσSq m)).le
  have hnum : 0 ≤ sys.b * (sys.S : ℝ) * r :=
    mul_nonneg (mul_nonneg sys.hb.le (Nat.cast_nonneg _)) hr
  have hden₁ : 0 < sys.B * (T₁ - compTime sys m) := mul_pos sys.hB (sub_pos.mpr hT₁)
  have hden_le : sys.B * (T₁ - compTime sys m) ≤ sys.B * (T₂ - compTime sys m) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) sys.hB.le
  have he₂ : 0 ≤ (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₂ - compTime sys m)) :=
    div_nonneg hnum (mul_pos sys.hB (sub_pos.mpr hT₂)).le
  have he : (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₂ - compTime sys m)) ≤
      (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₁ - compTime sys m)) :=
    div_le_div_of_nonneg_left hnum hden₁ hden_le
  exact exp_neg_mul_two_pow_le hγ le_rfl he₂ he

/-- Strict monotonicity of `llnSuccessProb sys m r` with respect to the transmission deadline `T_D`
on `Set.Ioi (compTime sys m)` when `0 < r`. -/
theorem llnSuccessProb_strictMono_deadline (sys : FeelSystem) (m : Fin sys.M)
    {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun T_D ↦ llnSuccessProb sys m r T_D) (Set.Ioi (compTime sys m)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  dsimp only
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ : 0 < sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m))
  have hnum : 0 < sys.b * (sys.S : ℝ) * r :=
    mul_pos (mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)) hr
  have hden₁ : 0 < sys.B * (T₁ - compTime sys m) := mul_pos sys.hB (sub_pos.mpr hT₁)
  have hden_lt : sys.B * (T₁ - compTime sys m) < sys.B * (T₂ - compTime sys m) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) sys.hB
  have he₂ : 0 ≤ (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₂ - compTime sys m)) :=
    div_nonneg hnum.le (mul_pos sys.hB (sub_pos.mpr hT₂)).le
  have he : (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₂ - compTime sys m)) <
      (sys.b * (sys.S : ℝ) * r) / (sys.B * (T₁ - compTime sys m)) :=
    div_lt_div_of_pos_left hnum hden₁ hden_lt
  exact exp_neg_mul_two_pow_lt_of_lt_exp hγ le_rfl he₂ he

/-- Antitonicity of `fun r ↦ llnSuccessProb sys m r T_D` with respect to the sparsity ratio `r` on
`Set.Ici 0` when `compTime sys m < T_D`. -/
theorem llnSuccessProb_anti_sparse (sys : FeelSystem) (m : Fin sys.M)
    {T_D : ℝ} (hTD : compTime sys m < T_D) :
    AntitoneOn (fun r ↦ llnSuccessProb sys m r T_D) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hle
  dsimp only
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ : 0 ≤ sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_nonneg (mul_pos sys.hB sys.hN₀).le (mul_pos (sys.hP m) (sys.hσSq m)).le
  have hden : 0 < sys.B * (T_D - compTime sys m) := mul_pos sys.hB (sub_pos.mpr hTD)
  have hnum_nn : 0 ≤ sys.b * (sys.S : ℝ) := mul_nonneg sys.hb.le (Nat.cast_nonneg _)
  have he₁ : 0 ≤ (sys.b * (sys.S : ℝ) * r₁) / (sys.B * (T_D - compTime sys m)) :=
    div_nonneg (mul_nonneg hnum_nn hr₁) hden.le
  have he : (sys.b * (sys.S : ℝ) * r₁) / (sys.B * (T_D - compTime sys m)) ≤
      (sys.b * (sys.S : ℝ) * r₂) / (sys.B * (T_D - compTime sys m)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hnum_nn) hden.le
  exact exp_neg_mul_two_pow_le hγ le_rfl he₁ he

/-- Strict antitonicity of `fun r ↦ llnSuccessProb sys m r T_D` with respect to the sparsity ratio
`r` on `Set.Ici 0` when `compTime sys m < T_D`. -/
theorem llnSuccessProb_strictAnti_sparse (sys : FeelSystem) (m : Fin sys.M)
    {T_D : ℝ} (hTD : compTime sys m < T_D) :
    StrictAntiOn (fun r ↦ llnSuccessProb sys m r T_D) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt
  dsimp only
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ : 0 < sys.B * sys.N₀ / (sys.P m * sys.σSq m) :=
    div_pos (mul_pos sys.hB sys.hN₀) (mul_pos (sys.hP m) (sys.hσSq m))
  have hden : 0 < sys.B * (T_D - compTime sys m) := mul_pos sys.hB (sub_pos.mpr hTD)
  have hnum_pos : 0 < sys.b * (sys.S : ℝ) := mul_pos sys.hb (Nat.cast_pos.mpr sys.hS)
  have he₁ : 0 ≤ (sys.b * (sys.S : ℝ) * r₁) / (sys.B * (T_D - compTime sys m)) :=
    div_nonneg (mul_nonneg hnum_pos.le hr₁) hden.le
  have he : (sys.b * (sys.S : ℝ) * r₁) / (sys.B * (T_D - compTime sys m)) <
      (sys.b * (sys.S : ℝ) * r₂) / (sys.B * (T_D - compTime sys m)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hnum_pos) hden
  exact exp_neg_mul_two_pow_lt_of_lt_exp hγ le_rfl he₁ he

/-- Monotonicity of `llnSuccessProb` in the device computation frequency `f_m` when `B`, `N₀`, `κ`,
`b`, `S`, `P m`, and `σSq m` are matched, `0 ≤ r`, and `compTime sys₁ m₁ < T_D`. -/
theorem llnSuccessProb_mono_compFreq {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} (hB : sys₁.B = sys₂.B) (hN₀ : sys₁.N₀ = sys₂.N₀)
    (hκ : sys₁.κ = sys₂.κ) (hb : sys₁.b = sys₂.b) (hS : sys₁.S = sys₂.S)
    (hP : sys₁.P m₁ = sys₂.P m₂) (hσ : sys₁.σSq m₁ = sys₂.σSq m₂)
    {r T_D : ℝ} (hr : 0 ≤ r) (hTD : compTime sys₁ m₁ < T_D)
    (hf : sys₁.f m₁ ≤ sys₂.f m₂) :
    llnSuccessProb sys₁ m₁ r T_D ≤ llnSuccessProb sys₂ m₂ r T_D := by
  have hcomp : compTime sys₂ m₂ ≤ compTime sys₁ m₁ := by
    rw [compTime_def, compTime_def, ← hκ]
    exact div_le_div_of_nonneg_left sys₁.hκ (sys₁.hf m₁) hf
  have hTD₂ : compTime sys₂ m₂ < T_D := hcomp.trans_lt hTD
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ_eq : sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) =
      sys₁.B * sys₁.N₀ / (sys₁.P m₁ * sys₁.σSq m₁) := by
    rw [hB, hN₀, hP, hσ]
  have hγ₂ : 0 ≤ sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) :=
    div_nonneg (mul_pos sys₂.hB sys₂.hN₀).le (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂)).le
  have hnum_eq : sys₂.b * (sys₂.S : ℝ) * r = sys₁.b * (sys₁.S : ℝ) * r := by rw [hb, hS]
  have hnum : 0 ≤ sys₁.b * (sys₁.S : ℝ) * r :=
    mul_nonneg (mul_nonneg sys₁.hb.le (Nat.cast_nonneg _)) hr
  have hden₁ : 0 < sys₁.B * (T_D - compTime sys₁ m₁) := mul_pos sys₁.hB (sub_pos.mpr hTD)
  have hden_le : sys₁.B * (T_D - compTime sys₁ m₁) ≤ sys₂.B * (T_D - compTime sys₂ m₂) := by
    rw [← hB]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hcomp T_D) sys₁.hB.le
  have he₂ : 0 ≤ (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) := by
    rw [hnum_eq]
    exact div_nonneg hnum (mul_pos sys₂.hB (sub_pos.mpr hTD₂)).le
  have he : (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) ≤
      (sys₁.b * (sys₁.S : ℝ) * r) / (sys₁.B * (T_D - compTime sys₁ m₁)) := by
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left hnum hden₁ hden_le
  exact exp_neg_mul_two_pow_le hγ₂ hγ_eq.le he₂ he

/-- Strict monotonicity of `llnSuccessProb` in the device computation frequency `f_m` when `B`,
`N₀`, `κ`, `b`, `S`, `P m`, and `σSq m` are matched, `0 < sys₁.κ`, `0 < r`, and
`compTime sys₁ m₁ < T_D`. -/
theorem llnSuccessProb_strictMono_compFreq {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} (hB : sys₁.B = sys₂.B) (hN₀ : sys₁.N₀ = sys₂.N₀)
    (hκ : sys₁.κ = sys₂.κ) (hb : sys₁.b = sys₂.b) (hS : sys₁.S = sys₂.S)
    (hP : sys₁.P m₁ = sys₂.P m₂) (hσ : sys₁.σSq m₁ = sys₂.σSq m₂)
    (hκ_pos : 0 < sys₁.κ) {r T_D : ℝ} (hr : 0 < r) (hTD : compTime sys₁ m₁ < T_D)
    (hf : sys₁.f m₁ < sys₂.f m₂) :
    llnSuccessProb sys₁ m₁ r T_D < llnSuccessProb sys₂ m₂ r T_D := by
  have hcomp : compTime sys₂ m₂ < compTime sys₁ m₁ := by
    rw [compTime_def, compTime_def, ← hκ]
    exact div_lt_div_of_pos_left hκ_pos (sys₁.hf m₁) hf
  have hTD₂ : compTime sys₂ m₂ < T_D := hcomp.trans hTD
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ_eq : sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) =
      sys₁.B * sys₁.N₀ / (sys₁.P m₁ * sys₁.σSq m₁) := by
    rw [hB, hN₀, hP, hσ]
  have hγ₂ : 0 < sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) :=
    div_pos (mul_pos sys₂.hB sys₂.hN₀) (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂))
  have hnum_eq : sys₂.b * (sys₂.S : ℝ) * r = sys₁.b * (sys₁.S : ℝ) * r := by rw [hb, hS]
  have hnum : 0 < sys₁.b * (sys₁.S : ℝ) * r :=
    mul_pos (mul_pos sys₁.hb (Nat.cast_pos.mpr sys₁.hS)) hr
  have hden₁ : 0 < sys₁.B * (T_D - compTime sys₁ m₁) := mul_pos sys₁.hB (sub_pos.mpr hTD)
  have hden_lt : sys₁.B * (T_D - compTime sys₁ m₁) < sys₂.B * (T_D - compTime sys₂ m₂) := by
    rw [← hB]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hcomp T_D) sys₁.hB
  have he₂ : 0 ≤ (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) := by
    rw [hnum_eq]
    exact div_nonneg hnum.le (mul_pos sys₂.hB (sub_pos.mpr hTD₂)).le
  have he : (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) <
      (sys₁.b * (sys₁.S : ℝ) * r) / (sys₁.B * (T_D - compTime sys₁ m₁)) := by
    rw [hnum_eq]
    exact div_lt_div_of_pos_left hnum hden₁ hden_lt
  exact exp_neg_mul_two_pow_lt_of_lt_exp hγ₂ hγ_eq.le he₂ he

/-- Monotonicity of `llnSuccessProb` in the channel SNR `P_m * σ_m^2 / (B * N₀)` (equivalently
antitonicity in `B * N₀ / (P_m * σ_m^2)`) when the upload exponent `(b * S * r) / (B * (T_D -
compTime))` is non-increasing, `0 ≤ r`, and `compTime sys₂ m₂ < T_D`. -/
theorem llnSuccessProb_mono_snr {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {r T_D : ℝ} (hr : 0 ≤ r)
    (hTD₂ : compTime sys₂ m₂ < T_D)
    (hsnr : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) ≤
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀))
    (hexp : (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) ≤
      (sys₁.b * (sys₁.S : ℝ) * r) / (sys₁.B * (T_D - compTime sys₁ m₁))) :
    llnSuccessProb sys₁ m₁ r T_D ≤ llnSuccessProb sys₂ m₂ r T_D := by
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hsnr₁ : 0 < sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) :=
    div_pos (mul_pos (sys₁.hP m₁) (sys₁.hσSq m₁)) (mul_pos sys₁.hB sys₁.hN₀)
  have hγ : sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) ≤
      sys₁.B * sys₁.N₀ / (sys₁.P m₁ * sys₁.σSq m₁) := by
    have hinv := inv_anti₀ hsnr₁ hsnr
    simpa only [inv_div] using hinv
  have hγ₂ : 0 ≤ sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) :=
    div_nonneg (mul_pos sys₂.hB sys₂.hN₀).le (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂)).le
  have he₂ : 0 ≤ (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) :=
    div_nonneg (mul_nonneg (mul_nonneg sys₂.hb.le (Nat.cast_nonneg _)) hr)
      (mul_pos sys₂.hB (sub_pos.mpr hTD₂)).le
  exact exp_neg_mul_two_pow_le hγ₂ hγ he₂ hexp

/-- Strict monotonicity of `llnSuccessProb` in the channel SNR `P_m * σ_m^2 / (B * N₀)` when
`0 < r`, `compTime sys₂ m₂ < T_D`, and the upload exponent is non-increasing. -/
theorem llnSuccessProb_strictMono_snr {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {r T_D : ℝ} (hr : 0 < r)
    (hTD₂ : compTime sys₂ m₂ < T_D)
    (hsnr : sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) <
      sys₂.P m₂ * sys₂.σSq m₂ / (sys₂.B * sys₂.N₀))
    (hexp : (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) ≤
      (sys₁.b * (sys₁.S : ℝ) * r) / (sys₁.B * (T_D - compTime sys₁ m₁))) :
    llnSuccessProb sys₁ m₁ r T_D < llnSuccessProb sys₂ m₂ r T_D := by
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hsnr₁ : 0 < sys₁.P m₁ * sys₁.σSq m₁ / (sys₁.B * sys₁.N₀) :=
    div_pos (mul_pos (sys₁.hP m₁) (sys₁.hσSq m₁)) (mul_pos sys₁.hB sys₁.hN₀)
  have hγ : sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) <
      sys₁.B * sys₁.N₀ / (sys₁.P m₁ * sys₁.σSq m₁) := by
    have hinv := inv_strictAnti₀ hsnr₁ hsnr
    simpa only [inv_div] using hinv
  have hγ₂ : 0 < sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) :=
    div_pos (mul_pos sys₂.hB sys₂.hN₀) (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂))
  have he₂ : 0 < (sys₂.b * (sys₂.S : ℝ) * r) / (sys₂.B * (T_D - compTime sys₂ m₂)) :=
    div_pos (mul_pos (mul_pos sys₂.hb (Nat.cast_pos.mpr sys₂.hS)) hr)
      (mul_pos sys₂.hB (sub_pos.mpr hTD₂))
  exact exp_neg_mul_two_pow_lt_of_lt_coeff hγ₂ hγ he₂ hexp

/-- Unified comparative statics for `llnSuccessProb`: across two systems `sys₁`, `sys₂` and
devices `m₁`, `m₂`, decreasing `B * N₀ / (P_m * σ_m^2)`, decreasing the upload payload
`b * S * r`, and increasing the available bandwidth-time budget `B * (T_D - compTime)` jointly
increase `llnSuccessProb`. -/
theorem remark1_llnSuccessProb_mono {sys₁ sys₂ : FeelSystem}
    {m₁ : Fin sys₁.M} {m₂ : Fin sys₂.M} {r₁ r₂ T₁ T₂ : ℝ}
    (hTD₁ : compTime sys₁ m₁ < T₁) (hr₂ : 0 ≤ r₂)
    (hγ : sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) ≤
      sys₁.B * sys₁.N₀ / (sys₁.P m₁ * sys₁.σSq m₁))
    (hdata : sys₂.b * (sys₂.S : ℝ) * r₂ ≤ sys₁.b * (sys₁.S : ℝ) * r₁)
    (htime : sys₁.B * (T₁ - compTime sys₁ m₁) ≤ sys₂.B * (T₂ - compTime sys₂ m₂)) :
    llnSuccessProb sys₁ m₁ r₁ T₁ ≤ llnSuccessProb sys₂ m₂ r₂ T₂ := by
  rw [llnSuccessProb_def, llnSuccessProb_def]
  have hγ₂ : 0 ≤ sys₂.B * sys₂.N₀ / (sys₂.P m₂ * sys₂.σSq m₂) :=
    div_nonneg (mul_pos sys₂.hB sys₂.hN₀).le (mul_pos (sys₂.hP m₂) (sys₂.hσSq m₂)).le
  have hdata₂ : 0 ≤ sys₂.b * (sys₂.S : ℝ) * r₂ :=
    mul_nonneg (mul_nonneg sys₂.hb.le (Nat.cast_nonneg _)) hr₂
  have htime₁ : 0 < sys₁.B * (T₁ - compTime sys₁ m₁) := mul_pos sys₁.hB (sub_pos.mpr hTD₁)
  have htime₂ : 0 < sys₂.B * (T₂ - compTime sys₂ m₂) := htime₁.trans_le htime
  have he₂ : 0 ≤ (sys₂.b * (sys₂.S : ℝ) * r₂) / (sys₂.B * (T₂ - compTime sys₂ m₂)) :=
    div_nonneg hdata₂ htime₂.le
  have he : (sys₂.b * (sys₂.S : ℝ) * r₂) / (sys₂.B * (T₂ - compTime sys₂ m₂)) ≤
      (sys₁.b * (sys₁.S : ℝ) * r₁) / (sys₁.B * (T₁ - compTime sys₁ m₁)) :=
    div_le_div₀ (hdata₂.trans hdata) hdata htime₁ htime
  exact exp_neg_mul_two_pow_le hγ₂ hγ he₂ he

end Papers.arxiv_2305_03969

end
