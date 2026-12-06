module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Cluster Expansion Proof
   That The Stochastic Exponential Of A Brownian Motion Is A Martingale", arXiv:2302.01087 (v1),
   https://arxiv.org/abs/2302.01087v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.BoundedFormula
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import PaperLib.Probability.StochasticCalculus.ItoFormula.PartitionSums
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import Papers.arxiv_2302_01087.MartingaleTheorem
public import Papers.arxiv_2302_01087.WhiteNoise

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometric Brownian Motion with Drift, Itô's Formula, and Strong-Solution Uniqueness

This module formalizes under standard Lean axioms the deterministic linear growth baseline,
geometric Brownian motion with deterministic time-varying volatility, its `C²` and logarithmic
Itô expansions, strong-solution uniqueness, unconditional expectation formulas via the cluster
expansion, Wiener-space errata counterexamples, and the end-to-end Wiener-space joint benchmark
for `arXiv:2302.01087v1`:

1. **Deterministic linear growth ODE baseline**: defines `detExpGrowth`, establishes its ODE
   derivative, unique initial-value characterization, integral equation on `(0, t]`, and the
   asymptotic growth, decay, and static trichotomy according to the sign of the drift `α`.
2. **Geometric Brownian motion with drift and linear SDE**: defines `geomBrownianDrift` from
   `IsFilteredPreBrownianReal.stochasticExp` and `detProcess`, proves strict positivity, initial
   normalization, white-noise exponential representation, and the linear Itô SDE via `IsItoProcess`.
3. **General `C²` Itô formula and quadratic-variation state-factor counterexample**: specializes
   `IsItoProcess.comp_contDiffOn` and `IsItoProcess.comp_contDiff` to `geomBrownianDrift`, and
   proves on `stdWienerInfinitePi` that omitting the state factor `(X_s)^2` from `d[X, X]_s` fails
   for `f(x) = x^2`.
4. **Logarithmic Itô expansion, strong-solution uniqueness, and unconditional expectation**:
   applies Itô's formula to `Real.log` on `Ioi 0` to cancel `(X_s)^2`, proves that every almost
   surely strictly positive strong solution of `dY_t = α Y_t dt + ψ(t) Y_t dW_t` is
   `P`-indistinguishable from `geomBrownianDrift`, derives finite-horizon integrability, the
   unconditional expectation formula `∫ X_t dP = x₀ * exp (α * t)`, and the mean-trajectory
   asymptotic trichotomy directly from `integral_detStochasticExp_eq_one_via_cluster`, and
   witnesses initial-value scaling on `stdWienerInfinitePi` when `X(0) ≠ 1`.
5. **End-to-end Wiener-space joint benchmark**: proves `wiener_cluster_expansion_joint_benchmark`
   on `Ω = ℕ → C(unitInterval, ℝ)` equipped with `stdWienerInfinitePi`, `gluedWienerProcess`, its
   natural filtration, and `ψ(u) = exp(-u)`, jointly establishing white-noise cumulant truncation
   for `m ≥ 3`, the cluster-expansion martingale property and unit expectation of `Z_t`, exact
   real-power moments `stochasticExpMoment` and strict `p > 1` submartingale growth, and the
   geometric Brownian motion linear SDE and expectation formula.

## Main declarations

* `Papers.arxiv_2302_01087.detExpGrowth`,
  `Papers.arxiv_2302_01087.hasDerivAt_detExpGrowth`,
  `Papers.arxiv_2302_01087.eq_detExpGrowth_of_hasDerivAt`,
  `Papers.arxiv_2302_01087.detExpGrowth_eq_add_integral`,
  `Papers.arxiv_2302_01087.tendsto_detExpGrowth_atTop_of_pos`,
  `Papers.arxiv_2302_01087.tendsto_detExpGrowth_zero_of_neg`,
  `Papers.arxiv_2302_01087.detExpGrowth_of_zero_drift`.
* `Papers.arxiv_2302_01087.geomBrownianDrift`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_one_initial`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_zero_drift_one_initial`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_pos`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_zero_time_ae_eq`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_ae_eq_exp_horizonWhiteNoiseL2`,
  `Papers.arxiv_2302_01087.isItoProcess_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.geomBrownianDrift_sde_indist`.
* `Papers.arxiv_2302_01087.isItoProcess_comp_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.comp_geomBrownianDrift_indist`,
  `Papers.arxiv_2302_01087.isItoProcess_comp_contDiff_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.comp_contDiff_geomBrownianDrift_indist`,
  `Papers.arxiv_2302_01087.errata_eq_1_10_missing_sq_state_counterexample`.
* `Papers.arxiv_2302_01087.isItoProcess_log_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.log_geomBrownianDrift_indist`,
  `Papers.arxiv_2302_01087.eq_geomBrownianDrift_indist_of_positive_sde`,
  `Papers.arxiv_2302_01087.eq_geomBrownianDrift_indist_of_initial`,
  `Papers.arxiv_2302_01087.integrable_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.integral_geomBrownianDrift_eq_mul_integral_stochasticExp`,
  `Papers.arxiv_2302_01087.integral_geomBrownianDrift`,
  `Papers.arxiv_2302_01087.integral_geomBrownianDrift_eq_detExpGrowth`,
  `Papers.arxiv_2302_01087.integral_geomBrownianDrift_one_initial`,
  `Papers.arxiv_2302_01087.tendsto_integral_geomBrownianDrift_atTop_of_pos`,
  `Papers.arxiv_2302_01087.tendsto_integral_geomBrownianDrift_zero_of_neg`,
  `Papers.arxiv_2302_01087.integral_geomBrownianDrift_of_zero_drift`,
  `Papers.arxiv_2302_01087.errata_eq_1_12_initial_value_scaling`.
* `Papers.arxiv_2302_01087.wiener_cluster_expansion_joint_benchmark`.

## Source correspondence

* `arXiv:2302.01087v1`, Section 1, lines 99–100 (deterministic growth ODE `dX(t) = α X(t) dt` and
  large-time trichotomy): `detExpGrowth`, `hasDerivAt_detExpGrowth`,
  `eq_detExpGrowth_of_hasDerivAt`, `detExpGrowth_eq_add_integral`,
  `tendsto_detExpGrowth_atTop_of_pos`, `tendsto_detExpGrowth_zero_of_neg`,
  `detExpGrowth_of_zero_drift`.
* `arXiv:2302.01087v1`, Section 1, Eqs. (1.9) & (1.12), lines 100–103 & 115–118:
  `geomBrownianDrift`, `geomBrownianDrift_one_initial`, `geomBrownianDrift_zero_drift_one_initial`,
  `geomBrownianDrift_pos`, `geomBrownianDrift_zero_time_ae_eq`,
  `geomBrownianDrift_ae_eq_exp_horizonWhiteNoiseL2`, `isItoProcess_geomBrownianDrift`,
  `geomBrownianDrift_sde_indist`.
* `arXiv:2302.01087v1`, Section 1, Eq. (1.10), lines 103–109:
  `isItoProcess_comp_geomBrownianDrift`, `comp_geomBrownianDrift_indist`,
  `isItoProcess_comp_contDiff_geomBrownianDrift`, `comp_contDiff_geomBrownianDrift_indist`,
  `errata_eq_1_10_missing_sq_state_counterexample`.
* `arXiv:2302.01087v1`, Section 1, Eqs. (1.11)–(1.13), lines 110–124:
  `isItoProcess_log_geomBrownianDrift`, `log_geomBrownianDrift_indist`,
  `eq_geomBrownianDrift_indist_of_positive_sde`, `eq_geomBrownianDrift_indist_of_initial`,
  `integrable_geomBrownianDrift`,
  `integral_geomBrownianDrift_eq_mul_integral_stochasticExp`,
  `integral_geomBrownianDrift`, `integral_geomBrownianDrift_eq_detExpGrowth`,
  `integral_geomBrownianDrift_one_initial`,
  `tendsto_integral_geomBrownianDrift_atTop_of_pos`,
  `tendsto_integral_geomBrownianDrift_zero_of_neg`,
  `integral_geomBrownianDrift_of_zero_drift`,
  `errata_eq_1_12_initial_value_scaling`.
* `arXiv:2302.01087v1`, Section 1, Eqs. (1.5)–(1.13) & Section 2, Theorem 2.8 & Corollary 2.9:
  `wiener_cluster_expansion_joint_benchmark`.

## Formalization Notes

* `arXiv:2302.01087v1`, Section 1, Eq. (1.10), lines 106–107: in the `C²` Itô expansion of
  `f(X(t))` for `dX(t) = α X(t) dt + ψ(t) X(t) dB(t)`, the quadratic variation differential
  `d[X, X](t)` is written as `|ψ(t)|^2 dt` rather than `|ψ(t)|^2 |X(t)|^2 dt` (whereas Eq. (1.11)
  subsequently restores `|ψ(t)|^2 |X(t)|^2 dt`); witnessed on `stdWienerInfinitePi` by
  `errata_eq_1_10_missing_sq_state_counterexample` and repaired in
  `isItoProcess_comp_geomBrownianDrift` and `comp_geomBrownianDrift_indist`.
* `arXiv:2302.01087v1`, Section 1, Eqs. (1.12)–(1.13), lines 117–124: the final equalities
  `= exp(α t) Z(t)` and `= exp(α t) E Z(t)` omit the initial factor `X(0)` when `X(0) ≠ 1`;
  witnessed on `stdWienerInfinitePi` for `X(0) = 2` by `errata_eq_1_12_initial_value_scaling` and
  stated with general `x₀` in `geomBrownianDrift`, `eq_geomBrownianDrift_indist_of_positive_sde`,
  `integral_geomBrownianDrift_eq_mul_integral_stochasticExp`, and `integral_geomBrownianDrift`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2302_01087

/-! ### 1. Deterministic linear growth ODE baseline -/

section DeterministicLinearGrowth

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s in Ioc 0 T, f (s : ℝ) ∂nnvolume = ∫ u in (0 : ℝ)..T, f u := by
  have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) T) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ Set.mem_Ici.mpr hu.1.le]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [← hmap, integral_map NNReal.continuous_coe.measurable.aemeasurable
      (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 T) nnvolume := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [integral_undef hnot_dom, integral_undef hint]

/-- Deterministic exponential trajectory `x₀ * exp (α * t)` on `ℝ≥0` solving the linear ordinary
differential equation `X'(t) = α * X(t)` with initial value `X(0) = x₀`. -/
def detExpGrowth (x₀ α : ℝ) (t : ℝ≥0) : ℝ :=
  x₀ * Real.exp (α * (t : ℝ))

/-- Definitional unfolding lemma for `detExpGrowth`. -/
theorem detExpGrowth_def (x₀ α : ℝ) (t : ℝ≥0) :
    detExpGrowth x₀ α t = x₀ * Real.exp (α * (t : ℝ)) := by rfl

/-- At `t = 0`, `detExpGrowth x₀ α 0` evaluates to the initial state `x₀`. -/
@[simp, grind =]
theorem detExpGrowth_zero (x₀ α : ℝ) : detExpGrowth x₀ α 0 = x₀ := by
  simp [detExpGrowth]

/-- For zero drift `α = 0`, `detExpGrowth x₀ 0` is constant and equal to `x₀`. -/
@[simp, grind =]
theorem detExpGrowth_of_zero_drift (x₀ : ℝ) (t : ℝ≥0) : detExpGrowth x₀ 0 t = x₀ := by
  simp [detExpGrowth]

/-- For strictly positive initial state `0 < x₀`, `detExpGrowth x₀ α t` remains strictly positive
for all `t : ℝ≥0`. -/
theorem detExpGrowth_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (α : ℝ) (t : ℝ≥0) :
    0 < detExpGrowth x₀ α t :=
  mul_pos hx₀ (Real.exp_pos _)

/-- Semigroup flow property of `detExpGrowth` under time addition on `ℝ≥0`. -/
theorem detExpGrowth_add_time (x₀ α : ℝ) (s t : ℝ≥0) :
    detExpGrowth x₀ α (s + t) = detExpGrowth (detExpGrowth x₀ α s) α t := by
  simp only [detExpGrowth_def, NNReal.coe_add, mul_add, Real.exp_add, mul_assoc]

/-- Continuity of the deterministic exponential trajectory `t ↦ detExpGrowth x₀ α t` on `ℝ≥0`. -/
theorem continuous_detExpGrowth (x₀ α : ℝ) : Continuous (detExpGrowth x₀ α) := by
  unfold detExpGrowth; fun_prop

/-- Real-line derivative formula for the linear exponential growth trajectory:
`s ↦ x₀ * exp (α * s)` has derivative `α * (x₀ * exp (α * t))` at every `t : ℝ`. -/
theorem hasDerivAt_detExpGrowth (x₀ α t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (α * s)) (α * (x₀ * Real.exp (α * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  exact (hlin.exp.const_mul x₀).congr_deriv (by ring)

/-- Unique initial-value characterization of the linear growth ODE on `ℝ`: any function
`u : ℝ → ℝ` satisfying `HasDerivAt u (α * u s) s` for all `s : ℝ` equals `detExpGrowth (u 0) α t`
at every `t : ℝ≥0`. -/
theorem eq_detExpGrowth_of_hasDerivAt {u : ℝ → ℝ} {α : ℝ}
    (hu : ∀ s : ℝ, HasDerivAt u (α * u s) s) (t : ℝ≥0) :
    u t = detExpGrowth (u 0) α t := by
  let g : ℝ → ℝ := fun r ↦ u r * Real.exp ((-α) * r)
  have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g 0 s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (-α) * r) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    exact ((hu s).mul hlin.exp).congr_deriv (by ring)
  have hconst := (intervalIntegral.integral_eq_sub_of_hasDerivAt hzero
    intervalIntegrable_const).symm
  rw [intervalIntegral.integral_zero, sub_eq_zero] at hconst
  dsimp only [g] at hconst
  rw [mul_zero, Real.exp_zero, mul_one] at hconst
  calc u t = (u t * Real.exp ((-α) * (t : ℝ))) * Real.exp (α * (t : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, show (-α) * (t : ℝ) + α * (t : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
    _ = detExpGrowth (u 0) α t := by rw [hconst, detExpGrowth_def]

/-- Integral equation on `(0, t]` for `detExpGrowth`:
`detExpGrowth x₀ α t = x₀ + ∫ s in Ioc 0 t, α * detExpGrowth x₀ α s ∂nnvolume`. -/
theorem detExpGrowth_eq_add_integral (x₀ α : ℝ) (t : ℝ≥0) :
    detExpGrowth x₀ α t = x₀ + ∫ s in Ioc 0 t, α * detExpGrowth x₀ α s ∂nnvolume := by
  let g : ℝ → ℝ := fun r ↦ α * (x₀ * Real.exp (α * r))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ ↦ x₀ * Real.exp (α * y)) (g r) r :=
    fun r _ ↦ hasDerivAt_detExpGrowth x₀ α r
  have hint := setIntegral_Ioc_nnvolume_eq_intervalIntegral t g
  dsimp only [g] at hint; simp_rw [detExpGrowth_def]
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- Exponential growth regime: for `0 < x₀` and `0 < α`, `detExpGrowth x₀ α t → +∞` as `t → +∞`. -/
theorem tendsto_detExpGrowth_atTop_of_pos {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    Tendsto (detExpGrowth x₀ α) atTop atTop := by
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b.toNNReal, fun t ht ↦ (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  exact Tendsto.const_mul_atTop hx₀ (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα hcoe))

/-- Exponential decay regime: for `α < 0` and any initial state `x₀ : ℝ`,
`detExpGrowth x₀ α t → 0` as `t → +∞`. -/
theorem tendsto_detExpGrowth_zero_of_neg (x₀ : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (detExpGrowth x₀ α) atTop (𝓝 0) := by
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b.toNNReal, fun t ht ↦ (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr ht)⟩
  have hbot : Tendsto (fun t : ℝ≥0 ↦ α * (t : ℝ)) atTop atBot := by
    have hpos : Tendsto (fun t : ℝ≥0 ↦ (-α) * (t : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (neg_pos.mpr hα) hcoe
    exact (tendsto_neg_atTop_atBot.comp hpos).congr fun t ↦ by simp
  unfold detExpGrowth
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul x₀

end DeterministicLinearGrowth

/-! ### 2. Geometric Brownian motion with drift and linear SDE -/

section GeometricBrownianMotionSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma integrableOn_drift_sub_half_sq {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (α : ℝ)
    (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ α - (1 / 2) * (ψ s) ^ 2) (Ioc 0 T) nnvolume :=
  (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).sub
    ((hψ.integrableOn_sq T).const_mul (1 / 2))

private lemma integral_drift_sub_half_sq_eq {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (α : ℝ)
    (t : ℝ≥0) :
    (∫ s in Ioc 0 t, (α - (1 / 2) * (ψ s) ^ 2) ∂nnvolume) =
      α * (t : ℝ) - (1 / 2) * energyPhi ψ t := by
  have hc : IntegrableOn (fun _ : ℝ≥0 ↦ α) (Ioc 0 t) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  rw [integral_sub hc ((hψ.integrableOn_sq t).const_mul (1 / 2)), setIntegral_const, smul_eq_mul,
    Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm (t : ℝ) α,
    integral_const_mul, energyPhi_def]

private lemma deriv_mul_exp_and_second (x₀ : ℝ) :
    deriv (fun y : ℝ ↦ x₀ * Real.exp y) = (fun y : ℝ ↦ x₀ * Real.exp y) ∧
    deriv (deriv (fun y : ℝ ↦ x₀ * Real.exp y)) = fun y : ℝ ↦ x₀ * Real.exp y := by
  have hd : deriv (fun y : ℝ ↦ x₀ * Real.exp y) = fun y : ℝ ↦ x₀ * Real.exp y := by
    ext y; exact ((Real.hasDerivAt_exp y).const_mul x₀).deriv
  exact ⟨hd, hd.symm ▸ hd⟩

/-- **Geometric Brownian motion with constant drift `α`, initial value `x₀`, and deterministic
time-varying volatility `ψ`**:
`geomBrownianDrift hW x₀ α ψ t ω = x₀ * exp (α * t) * hW.stochasticExp (detProcess Ω ψ) t ω`. -/
def geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω

/-- Process-level unfolding lemma for `geomBrownianDrift`. -/
theorem geomBrownianDrift_def (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ) :
    geomBrownianDrift hW x₀ α ψ =
      fun (t : ℝ≥0) ω ↦ x₀ * Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω := by
  rfl

/-- Pointwise evaluation formula for `geomBrownianDrift`. -/
@[simp, grind =]
theorem geomBrownianDrift_apply (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    geomBrownianDrift hW x₀ α ψ t ω =
      x₀ * Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω := by
  rfl

/-- Factorization of `geomBrownianDrift` into `detExpGrowth` times the deterministic
Doléans–Dade stochastic exponential. -/
theorem geomBrownianDrift_eq_detExpGrowth_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    geomBrownianDrift hW x₀ α ψ t ω =
      detExpGrowth x₀ α t * hW.stochasticExp (detProcess Ω ψ) t ω := by
  rfl

/-- Unit initial state specialization (`x₀ = 1`) of `geomBrownianDrift`. -/
theorem geomBrownianDrift_one_initial (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ)
    (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    geomBrownianDrift hW 1 α ψ t ω =
      Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω := by
  simp

/-- Unit initial state and zero drift specialization (`x₀ = 1`, `α = 0`) recovers
`hW.stochasticExp (detProcess Ω ψ)`. -/
theorem geomBrownianDrift_zero_drift_one_initial (hW : IsFilteredPreBrownianReal ℱ W P)
    (ψ : ℝ≥0 → ℝ) :
    geomBrownianDrift hW 1 0 ψ = hW.stochasticExp (detProcess Ω ψ) := by
  ext t ω; simp

/-- Strict positivity of `geomBrownianDrift` for every `0 < x₀`, `α : ℝ`, `t : ℝ≥0`, and `ω : Ω`. -/
theorem geomBrownianDrift_pos (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (α : ℝ) (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < geomBrownianDrift hW x₀ α ψ t ω :=
  mul_pos (mul_pos hx₀ (Real.exp_pos _)) (hW.stochasticExp_pos (detProcess Ω ψ) t ω)

/-- At `t = 0`, `geomBrownianDrift hW x₀ α ψ 0` equals `x₀` `P`-almost surely. -/
theorem geomBrownianDrift_zero_time_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) :
    geomBrownianDrift hW x₀ α ψ 0 =ᵐ[P] fun _ ↦ x₀ := by
  filter_upwards [detStochasticExp_zero_ae_eq_one hW hc hψm hψ] with ω hω
  rw [geomBrownianDrift_apply, hω]; simp

/-- Pointwise single-exponential representation of `geomBrownianDrift` in terms of
`localItoIntegral` and `energyPhi`. -/
theorem geomBrownianDrift_eq_exp_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    geomBrownianDrift hW x₀ α ψ t ω =
      x₀ * Real.exp (α * (t : ℝ) + hW.localItoIntegral (detProcess Ω ψ) t ω -
        (1 / 2) * energyPhi ψ t) := by
  rw [geomBrownianDrift_apply, hW.stochasticExp_apply, itoQuadVar_detProcess_eq_energyPhi,
    mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- White-noise exponential representation of `geomBrownianDrift` at any horizon `t : ℝ≥0`. -/
theorem geomBrownianDrift_ae_eq_exp_horizonWhiteNoiseL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) (t : ℝ≥0) :
    geomBrownianDrift hW x₀ α ψ t =ᵐ[P]
      fun ω ↦ x₀ * Real.exp (α * (t : ℝ)) *
        Real.exp (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t ω -
          (1 / 2) * energyPhi ψ t) := by
  filter_upwards [detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2 hW hc hψm hψ t] with ω hω
  rw [geomBrownianDrift_apply, hω]

/-- **Itô-process structure of geometric Brownian motion with drift**: for any measurable
`IsLocallyL2` volatility `ψ`, `geomBrownianDrift hW x₀ α ψ` is a continuous Brownian Itô process
with drift `(s, ω) ↦ α * X_s(ω)` and diffusion `(s, ω) ↦ ψ(s) * X_s(ω)`. -/
theorem isItoProcess_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) :
    IsItoProcess ℱ W P (geomBrownianDrift hW x₀ α ψ)
      (fun s ω ↦ α * geomBrownianDrift hW x₀ α ψ s ω)
      (fun s ω ↦ ψ s * geomBrownianDrift hW x₀ α ψ s ω) := by
  let g : ℝ≥0 → ℝ := fun t ↦ ∫ s in Ioc 0 t, (α - (1 / 2) * (ψ s) ^ 2) ∂nnvolume
  have hg_cont : Continuous g :=
    continuous_integral_Ioc_of_forall_integrable (integrableOn_drift_sub_half_sq hψ α)
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ g t + hW.localItoIntegral (detProcess Ω ψ) t ω
  have hψ_loc : LocallyBrownianIntegrable ℱ P (detProcess Ω ψ) :=
    locallyBrownianIntegrable_detProcess hψm hψ
  have hg_pred : IsStronglyPredictable ℱ (fun t _ ↦ g t) :=
    detProcess_def Ω g ▸ isStronglyPredictable_detProcess hg_cont.measurable
  have hμ_pred : IsStronglyPredictable ℱ (fun s _ ↦ α - (1 / 2) * (ψ s) ^ 2) :=
    detProcess_def Ω (fun s ↦ α - (1 / 2) * (ψ s) ^ 2) ▸
      isStronglyPredictable_detProcess (measurable_const.sub ((hψm.pow_const 2).const_mul _))
  have hL : IsItoProcess ℱ W P L (fun s _ ↦ α - (1 / 2) * (ψ s) ^ 2) (detProcess Ω ψ) :=
    ⟨hW, hc, hg_pred.add (hW.isStronglyPredictable_localItoIntegral (detProcess Ω ψ)),
      (hW.ae_continuous_localItoIntegral hc hψ_loc).mono fun _ hcI ↦ hg_cont.add hcI,
      hμ_pred, .of_forall fun _ T ↦ integrableOn_drift_sub_half_sq hψ α T, hψ_loc,
      (hW.localItoIntegral_zero_time_ae_eq hc hψ_loc).mono fun ω h0 t ↦ by
        have hg0 : g 0 = 0 := by simp [g]
        dsimp only [L]; rw [hg0, show hW.localItoIntegral (detProcess Ω ψ) 0 ω = 0 from h0]; ring⟩
  let F : ℝ → ℝ := fun y ↦ x₀ * Real.exp y
  have hF : ContDiff ℝ 2 F := contDiff_const.mul Real.contDiff_exp
  have hcomp := hL.comp_contDiff hF
  obtain ⟨hd1, hd2⟩ := deriv_mul_exp_and_second x₀
  have hFL (t : ℝ≥0) (ω : Ω) : F (L t ω) = geomBrownianDrift hW x₀ α ψ t ω := by
    dsimp only [F, L, g]
    rw [integral_drift_sub_half_sq_eq hψ α t, geomBrownianDrift_eq_exp_localItoIntegral]
    congr 2; ring
  have hX_eq : (fun t ω ↦ F (L t ω)) = geomBrownianDrift hW x₀ α ψ := by
    ext t ω; exact hFL t ω
  have hμ_eq : (fun s ω ↦ deriv F (L s ω) * (α - (1 / 2) * (ψ s) ^ 2) +
      (1 / 2) * deriv (deriv F) (L s ω) * (detProcess Ω ψ s ω) ^ 2) =
      fun s ω ↦ α * geomBrownianDrift hW x₀ α ψ s ω := by
    ext s ω; dsimp only [F] at hd1 hd2 ⊢
    rw [hd2, hd1, detProcess_apply]
    change F (L s ω) * (α - (1 / 2) * (ψ s) ^ 2) + (1 / 2) * F (L s ω) * (ψ s) ^ 2 = _
    rw [hFL s ω]; ring
  have hσ_eq : (fun s ω ↦ deriv F (L s ω) * detProcess Ω ψ s ω) =
      fun s ω ↦ ψ s * geomBrownianDrift hW x₀ α ψ s ω := by
    ext s ω; dsimp only [F] at hd1 ⊢
    rw [hd1, detProcess_apply]
    change F (L s ω) * ψ s = _
    rw [hFL s ω, mul_comm]
  rwa [hX_eq, hμ_eq, hσ_eq] at hcomp

/-- Strong predictable measurability of `geomBrownianDrift` on `(ℱ, W, P)`. -/
theorem isStronglyPredictable_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) :
    IsStronglyPredictable ℱ (geomBrownianDrift hW x₀ α ψ) :=
  (isItoProcess_geomBrownianDrift hW hc hψm hψ x₀ α).isStronglyPredictable_X

/-- Sample paths of `geomBrownianDrift` are `P`-almost surely continuous on `ℝ≥0`. -/
theorem ae_continuous_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ geomBrownianDrift hW x₀ α ψ t ω) :=
  (isItoProcess_geomBrownianDrift hW hc hψm hψ x₀ α).ae_continuous_X

/-- **Linear stochastic differential equation for geometric Brownian motion with drift**:
`X = geomBrownianDrift hW x₀ α ψ` satisfies
`X_t = x₀ + ∫_0^t α X_s ds + ∫_0^t ψ(s) X_s dW_s` up to `P`-indistinguishability. -/
theorem geomBrownianDrift_sde_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) :
    geomBrownianDrift hW x₀ α ψ ≡ᵐ[P] fun t ω ↦
      x₀ + (∫ s in Ioc 0 t, α * geomBrownianDrift hW x₀ α ψ s ω ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ ψ s * geomBrownianDrift hW x₀ α ψ s ω') t ω := by
  filter_upwards [(isItoProcess_geomBrownianDrift hW hc hψm hψ x₀ α).eq_indist,
    geomBrownianDrift_zero_time_ae_eq hW hc hψm hψ x₀ α] with ω hito h0 t
  exact (hito t).trans (by rw [h0])

end GeometricBrownianMotionSDE

/-! ### 3. General `C²` Itô formula and quadratic-variation state-factor counterexample -/

section ItoFormulaGeometricBrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  refine ⟨hd1, ?_⟩
  rw [hd1]; ext x; simp

private lemma memLp_exp_neg_nnvolume :
    MemLp (fun u : ℝ≥0 ↦ Real.exp (-(u : ℝ))) 2 nnvolume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hint_real : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) (Ici 0) volume := by
    rw [show (fun x : ℝ ↦ (Real.exp (-x)) ^ 2) = fun x : ℝ ↦ Real.exp ((-2) * x) by
      ext x; rw [← Real.exp_nat_mul]; congr 1; ring,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  rw [IntegrableOn, ← map_coe_nnvolume] at hint_real
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mp hint_real

private lemma exp_neg_regularity :
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧ IsLocallyL2 ψ ∧
      StrictMono (energyPhi ψ) := by
  intro ψ
  have hcont : Continuous ψ := Real.continuous_exp.comp NNReal.continuous_coe.neg
  have hpos : ∀ u, 0 < ψ u := fun _ ↦ Real.exp_pos _
  have hmem : MemLp ψ 2 nnvolume := memLp_exp_neg_nnvolume
  exact ⟨hcont, hpos, hmem, .of_memLp_nnvolume hmem,
    strictMono_energyPhi_of_continuous_pos hcont hpos⟩

/-- **Open-domain `C²` Itô formula for geometric Brownian motion (`IsItoProcess` form)**: if
`geomBrownianDrift hW x₀ α ψ` stays in an open set `U ⊆ ℝ` `P`-almost surely and `f : ℝ → ℝ` is
measurable and `C²` on `U`, then `f ∘ geomBrownianDrift hW x₀ α ψ` is an Itô process with drift
`f'(X_s) (α X_s) + (1 / 2) f''(X_s) ψ(s)^2 (X_s)^2` and diffusion `f'(X_s) (ψ(s) X_s)`. -/
theorem isItoProcess_comp_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hfm : Measurable f)
    (hU_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, geomBrownianDrift hW x₀ α ψ t ω ∈ U) :
    IsItoProcess ℱ W P (fun t ω ↦ f (geomBrownianDrift hW x₀ α ψ t ω))
      (fun s ω ↦
        deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
          (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
            (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2)
      (fun s ω ↦
        deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (ψ s * geomBrownianDrift hW x₀ α ψ s ω)) := by
  have hcomp := (isItoProcess_geomBrownianDrift hW hc hψm hψ x₀ α).comp_contDiffOn
    hU hf hfm hU_mem
  have hμ_eq : (fun s ω ↦
      deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
        (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
          (ψ s * geomBrownianDrift hW x₀ α ψ s ω) ^ 2) =
      fun s ω ↦
        deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
          (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
            (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2 := by
    ext s ω; ring
  rwa [hμ_eq] at hcomp

/-- **Open-domain `C²` Itô formula for geometric Brownian motion (indistinguishability form)**:
under `ContDiffOn ℝ 2 f U` on an open set `U ⊆ ℝ` containing the paths of
`X = geomBrownianDrift hW x₀ α ψ` almost surely, `f(X_t)` expands from `f(x₀)` with quadratic
variation term `(1 / 2) f''(X_s) ψ(s)^2 (X_s)^2` up to `P`-indistinguishability. -/
theorem comp_geomBrownianDrift_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hU_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, geomBrownianDrift hW x₀ α ψ t ω ∈ U) :
    (fun t ω ↦ f (geomBrownianDrift hW x₀ α ψ t ω)) ≡ᵐ[P] fun t ω ↦
      f x₀ +
        (∫ s in Ioc 0 t,
          (deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
            (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
              (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2) ∂nnvolume) +
        hW.localItoIntegral
          (fun s ω' ↦
            deriv f (geomBrownianDrift hW x₀ α ψ s ω') *
              (ψ s * geomBrownianDrift hW x₀ α ψ s ω')) t ω := by
  have hX := isItoProcess_geomBrownianDrift hW hc hψm hψ x₀ α
  filter_upwards [hX.comp_contDiffOn_indist hU hf hU_mem,
    geomBrownianDrift_zero_time_ae_eq hW hc hψm hψ x₀ α] with ω hito h0 t
  refine (hito t).trans ?_
  rw [h0]; congr 2
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- **Global `C²(ℝ)` Itô formula for geometric Brownian motion (`IsItoProcess` form)**. -/
theorem isItoProcess_comp_contDiff_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    IsItoProcess ℱ W P (fun t ω ↦ f (geomBrownianDrift hW x₀ α ψ t ω))
      (fun s ω ↦
        deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
          (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
            (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2)
      (fun s ω ↦
        deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (ψ s * geomBrownianDrift hW x₀ α ψ s ω)) :=
  isItoProcess_comp_geomBrownianDrift hW hc hψm hψ x₀ α isOpen_univ hf.contDiffOn
    hf.continuous.measurable (.of_forall fun _ _ ↦ trivial)

/-- **Global `C²(ℝ)` Itô formula for geometric Brownian motion (indistinguishability form)**. -/
theorem comp_contDiff_geomBrownianDrift_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun t ω ↦ f (geomBrownianDrift hW x₀ α ψ t ω)) ≡ᵐ[P] fun t ω ↦
      f x₀ +
        (∫ s in Ioc 0 t,
          (deriv f (geomBrownianDrift hW x₀ α ψ s ω) * (α * geomBrownianDrift hW x₀ α ψ s ω) +
            (1 / 2) * deriv (deriv f) (geomBrownianDrift hW x₀ α ψ s ω) *
              (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2) ∂nnvolume) +
        hW.localItoIntegral
          (fun s ω' ↦
            deriv f (geomBrownianDrift hW x₀ α ψ s ω') *
              (ψ s * geomBrownianDrift hW x₀ α ψ s ω')) t ω :=
  comp_geomBrownianDrift_indist hW hc hψm hψ x₀ α isOpen_univ hf.contDiffOn
    (.of_forall fun _ _ ↦ trivial)

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` showing that `(X_s)^2`
cannot be omitted
from the quadratic-variation drift term in the `C²` Itô formula for geometric Brownian motion:
on `stdWienerInfinitePi` driven by `gluedWienerProcess` with its natural filtration, smooth
strictly positive `ψ(u) = exp(-u) ∈ L²(ℝ≥0, nnvolume)`, `x₀ = 2`, `α = 0`, and `f(x) = x^2`,
`f ∘ X` does not satisfy `IsItoProcess` with unscaled second-order term
`(1 / 2) f''(X_s) ψ(s)^2`. -/
theorem errata_eq_1_10_missing_sq_state_counterexample :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    let X : ℝ≥0 → Ω → ℝ := geomBrownianDrift hW 2 0 ψ
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧ ContDiff ℝ 2 f ∧
      ¬ IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi (fun t ω ↦ f (X t ω))
          (fun s ω ↦ deriv f (X s ω) * (0 * X s ω) +
            (1 / 2) * deriv (deriv f) (X s ω) * (ψ s) ^ 2)
          (fun s ω ↦ deriv f (X s ω) * (ψ s * X s ω)) := by
  intro Ω hmeas ℱ hW ψ X f
  obtain ⟨hcont, hpos, hmem, hψ_loc, -⟩ := exp_neg_regularity
  have hf : ContDiff ℝ 2 f := by
    simpa only [f, id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  refine ⟨hcont, hpos, hmem, hf, fun hbad ↦ ?_⟩
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hgood := isItoProcess_comp_contDiff_geomBrownianDrift hW hc hcont.measurable hψ_loc 2 0 hf
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hae : ∀ᵐ ω ∂stdWienerInfinitePi,
      Continuous (fun t ↦ X t ω) ∧ X 0 ω = 2 ∧
        ∀ t : ℝ≥0, ∫ s in Ioc 0 t, (ψ s) ^ 2 * (X s ω) ^ 2 ∂nnvolume =
          ∫ s in Ioc 0 t, (ψ s) ^ 2 ∂nnvolume := by
    filter_upwards [ae_continuous_geomBrownianDrift hW hc hcont.measurable hψ_loc 2 0,
      geomBrownianDrift_zero_time_ae_eq hW hc hcont.measurable hψ_loc 2 0,
      hgood.eq_indist, hbad.eq_indist] with ω hcX hX0 hg hb
    refine ⟨hcX, hX0, fun t ↦ ?_⟩
    have hg_t := hg t
    have hb_t := hb t
    have hEq : (∫ s in Ioc 0 t,
          (deriv f (X s ω) * (0 * X s ω) +
            (1 / 2) * deriv (deriv f) (X s ω) * (ψ s) ^ 2 * (X s ω) ^ 2) ∂nnvolume) =
        ∫ s in Ioc 0 t,
          (deriv f (X s ω) * (0 * X s ω) +
            (1 / 2) * deriv (deriv f) (X s ω) * (ψ s) ^ 2) ∂nnvolume := by
      linarith
    have hsimp1 : ∀ s : ℝ≥0, deriv f (X s ω) * (0 * X s ω) +
        (1 / 2) * deriv (deriv f) (X s ω) * (ψ s) ^ 2 * (X s ω) ^ 2 =
        (ψ s) ^ 2 * (X s ω) ^ 2 := fun s ↦ by
      dsimp only [f]; rw [hd2, hd1]; ring
    have hsimp2 : ∀ s : ℝ≥0, deriv f (X s ω) * (0 * X s ω) +
        (1 / 2) * deriv (deriv f) (X s ω) * (ψ s) ^ 2 = (ψ s) ^ 2 := fun s ↦ by
      dsimp only [f]; rw [hd2, hd1]; ring
    simpa only [hsimp1, hsimp2] using hEq
  obtain ⟨ω, hcX, hX0, heq_int⟩ := hae.exists
  have hnhds : {s : ℝ≥0 | (3 / 2 : ℝ) < X s ω} ∈ 𝓝 (0 : ℝ≥0) :=
    hcX.continuousAt (Ioi_mem_nhds (by rw [hX0]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ≥0 := (ε / 2).toNNReal
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; linarith
  have hX_gt (s : ℝ≥0) (hs : s ∈ Ioc 0 δ) : (3 / 2 : ℝ) < X s ω := by
    refine hball ?_
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    calc (s : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hs.2
      _ = ε / 2 := Real.coe_toNNReal _ (by positivity)
      _ < ε := by linarith
  have hint1 : IntegrableOn (fun s ↦ (ψ s) ^ 2 * (X s ω) ^ 2) (Ioc 0 δ) nnvolume :=
    (IsLocallyL2.of_continuous (hcont.mul hcX)).integrableOn_sq δ |>.congr_fun
      (fun s _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioc
  have hint2 : IntegrableOn (fun s ↦ (ψ s) ^ 2) (Ioc 0 δ) nnvolume := hψ_loc.integrableOn_sq δ
  have hdiff_zero : ∫ s in Ioc 0 δ, ((ψ s) ^ 2 * (X s ω) ^ 2 - (ψ s) ^ 2) ∂nnvolume = 0 := by
    rw [integral_sub hint1 hint2, heq_int δ, sub_self]
  let c : ℝ := (5 / 4) * (Real.exp (-(δ : ℝ))) ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlow (s : ℝ≥0) (hs : s ∈ Ioc 0 δ) : c ≤ (ψ s) ^ 2 * (X s ω) ^ 2 - (ψ s) ^ 2 := by
    have hψ_le : Real.exp (-(δ : ℝ)) ≤ ψ s :=
      Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hs.2))
    have hψ_sq : (Real.exp (-(δ : ℝ))) ^ 2 ≤ (ψ s) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hψ_le 2
    have hX_sq : (5 / 4 : ℝ) ≤ (X s ω) ^ 2 - 1 := by nlinarith [hX_gt s hs]
    calc c = (Real.exp (-(δ : ℝ))) ^ 2 * (5 / 4) := by dsimp only [c]; ring
      _ ≤ (ψ s) ^ 2 * ((X s ω) ^ 2 - 1) :=
          mul_le_mul hψ_sq hX_sq (by norm_num) (sq_nonneg _)
      _ = (ψ s) ^ 2 * (X s ω) ^ 2 - (ψ s) ^ 2 := by ring
  have hpos_int : 0 < ∫ s in Ioc 0 δ, ((ψ s) ^ 2 * (X s ω) ^ 2 - (ψ s) ^ 2) ∂nnvolume := by
    calc 0 < (δ : ℝ) * c := mul_pos hδ_pos hc_pos
      _ = ∫ _ in Ioc 0 δ, c ∂nnvolume := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal]
      _ ≤ ∫ s in Ioc 0 δ, ((ψ s) ^ 2 * (X s ω) ^ 2 - (ψ s) ^ 2) ∂nnvolume :=
          setIntegral_mono_on
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            (hint1.sub hint2) measurableSet_Ioc hlow
  linarith

end ItoFormulaGeometricBrownianMotion

/-! ### 4. Logarithmic Itô expansion, strong-solution uniqueness, and expectation -/

section LogarithmicExpansionUniquenessAndExpectation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma contDiffOn_log_Ioi : ContDiffOn ℝ 2 Real.log (Ioi (0 : ℝ)) :=
  (Real.contDiffOn_log.mono fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx).of_le le_top

private lemma deriv_log_of_pos {x : ℝ} (hx : 0 < x) :
    deriv Real.log x = x⁻¹ ∧ deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  have hd1 : ∀ y : ℝ, 0 < y → deriv Real.log y = y⁻¹ :=
    fun y hy ↦ (Real.hasDerivAt_log hy.ne').deriv
  refine ⟨hd1 x hx, ?_⟩
  have hev : deriv Real.log =ᶠ[𝓝 x] Inv.inv :=
    (eventually_gt_nhds hx).mono fun y hy ↦ hd1 y hy
  exact hev.deriv_eq.trans (hasDerivAt_inv hx.ne').deriv

/-- **Logarithmic Itô process structure for geometric Brownian motion**: for `0 < x₀` and any
measurable `IsLocallyL2` volatility `ψ`, `Real.log ∘ geomBrownianDrift hW x₀ α ψ` is a continuous
Brownian Itô process with deterministic drift `s ↦ α - (1 / 2) * ψ(s)^2` and deterministic
diffusion `detProcess Ω ψ`. -/
theorem isItoProcess_log_geomBrownianDrift (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) {x₀ : ℝ} (hx₀ : 0 < x₀) (α : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ Real.log (geomBrownianDrift hW x₀ α ψ t ω))
      (fun s _ ↦ α - (1 / 2) * (ψ s) ^ 2) (detProcess Ω ψ) := by
  have hcomp := isItoProcess_comp_geomBrownianDrift hW hc hψm hψ x₀ α isOpen_Ioi
    contDiffOn_log_Ioi Real.measurable_log
    (.of_forall fun ω t ↦ geomBrownianDrift_pos hW hx₀ α ψ t ω)
  have hμ_eq : (fun s ω ↦
      deriv Real.log (geomBrownianDrift hW x₀ α ψ s ω) *
        (α * geomBrownianDrift hW x₀ α ψ s ω) +
        (1 / 2) * deriv (deriv Real.log) (geomBrownianDrift hW x₀ α ψ s ω) *
          (ψ s) ^ 2 * (geomBrownianDrift hW x₀ α ψ s ω) ^ 2) =
      fun s _ ↦ α - (1 / 2) * (ψ s) ^ 2 := by
    ext s ω
    have hpos := geomBrownianDrift_pos hW hx₀ α ψ s ω
    obtain ⟨hd1, hd2⟩ := deriv_log_of_pos hpos
    have hne : geomBrownianDrift hW x₀ α ψ s ω ≠ 0 := hpos.ne'
    rw [hd1, hd2]; field_simp; ring
  have hσ_eq : (fun s ω ↦
      deriv Real.log (geomBrownianDrift hW x₀ α ψ s ω) *
        (ψ s * geomBrownianDrift hW x₀ α ψ s ω)) = detProcess Ω ψ := by
    ext s ω
    have hpos := geomBrownianDrift_pos hW hx₀ α ψ s ω
    obtain ⟨hd1, _⟩ := deriv_log_of_pos hpos
    have hne : geomBrownianDrift hW x₀ α ψ s ω ≠ 0 := hpos.ne'
    rw [hd1, detProcess_apply]; field_simp
  rwa [hμ_eq, hσ_eq] at hcomp

/-- **Logarithmic Itô integral expansion for geometric Brownian motion**: for `0 < x₀`,
`log X_t = log x₀ + ∫_0^t (α - (1 / 2) ψ(s)^2) ds + ∫_0^t ψ(s) dW_s` up to
`P`-indistinguishability. -/
theorem log_geomBrownianDrift_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ)
    (hψ : IsLocallyL2 ψ) {x₀ : ℝ} (hx₀ : 0 < x₀) (α : ℝ) :
    (fun t ω ↦ Real.log (geomBrownianDrift hW x₀ α ψ t ω)) ≡ᵐ[P] fun t ω ↦
      Real.log x₀ + (∫ s in Ioc 0 t, (α - (1 / 2) * (ψ s) ^ 2) ∂nnvolume) +
        hW.localItoIntegral (detProcess Ω ψ) t ω := by
  filter_upwards [(isItoProcess_log_geomBrownianDrift hW hc hψm hψ hx₀ α).eq_indist,
    geomBrownianDrift_zero_time_ae_eq hW hc hψm hψ x₀ α] with ω hito h0 t
  exact (hito t).trans (by rw [h0])

/-- **Strong-solution uniqueness for positive geometric Brownian motion**: any almost surely
strictly positive continuous Brownian Itô process `Y` solving `dY_t = α Y_t dt + ψ(t) Y_t dW_t`
is `P`-indistinguishable from
`(t, ω) ↦ Y 0 ω * exp (α * t) * hW.stochasticExp (detProcess Ω ψ) t ω`. -/
theorem eq_geomBrownianDrift_indist_of_positive_sde (hW : IsFilteredPreBrownianReal ℱ W P)
    {Y : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → ℝ} {α : ℝ}
    (hY : IsItoProcess ℱ W P Y (fun s ω ↦ α * Y s ω) (fun s ω ↦ ψ s * Y s ω))
    (hY_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < Y t ω) :
    Y ≡ᵐ[P] fun t ω ↦ Y 0 ω * Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc := hY.ae_continuous_W
  obtain ⟨ω₀, hω₀⟩ := hY_pos.exists
  have hmY : Measurable (fun s ↦ Y s ω₀) :=
    ((hY.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable).comp
      (measurable_id.prodMk measurable_const)
  have hmσ : Measurable (fun s ↦ ψ s * Y s ω₀) :=
    ((hY.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
      ℱ.predictable_le_prod).measurable).comp (measurable_id.prodMk measurable_const)
  have hψm : Measurable ψ := by
    rw [show ψ = fun s ↦ (ψ s * Y s ω₀) / Y s ω₀ from
      funext fun s ↦ (mul_div_cancel_right₀ (ψ s) (hω₀ s).ne').symm]
    exact hmσ.div hmY
  have hlogY := hY.comp_contDiffOn isOpen_Ioi contDiffOn_log_Ioi Real.measurable_log hY_pos
  have hσ_eq_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      deriv Real.log (Y s ω) * (ψ s * Y s ω) = detProcess Ω ψ s ω :=
    hY_pos.mono fun ω hω s ↦ by
      obtain ⟨hd1, _⟩ := deriv_log_of_pos (hω s)
      have hne : Y s ω ≠ 0 := (hω s).ne'
      rw [hd1, detProcess_apply]; field_simp
  obtain ⟨ω₁, hω₁_eq, hω₁_lp⟩ := (hσ_eq_ae.and hlogY.locallyBrownianIntegrable_diff.ae_memLp).exists
  have hψ : IsLocallyL2 ψ := isLocallyL2_iff.mpr fun T ↦ by
    have hm : MemLp (fun s ↦ deriv Real.log (Y s ω₁) * (ψ s * Y s ω₁)) 2 (timeMeasure T) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hω₁_lp T
    exact hm.ae_eq (.of_forall fun s ↦ (hω₁_eq s).trans (detProcess_apply Ω ψ s ω₁))
  have hIto_congr : hW.localItoIntegral (fun s ω ↦ deriv Real.log (Y s ω) * (ψ s * Y s ω)) ≡ᵐ[P]
      hW.localItoIntegral (detProcess Ω ψ) :=
    hW.localItoIntegral_congr_indist hc hlogY.locallyBrownianIntegrable_diff
      (isStronglyPredictable_detProcess hψm)
      fun _ ↦ hσ_eq_ae.mono fun _ hω ↦ .of_forall fun s ↦ hω s
  filter_upwards [hY_pos, hY.comp_contDiffOn_indist isOpen_Ioi contDiffOn_log_Ioi hY_pos,
    hIto_congr] with ω hpos hito hcongr t
  have hdrift_eq : (∫ s in Ioc 0 t,
        (deriv Real.log (Y s ω) * (α * Y s ω) +
          (1 / 2) * deriv (deriv Real.log) (Y s ω) * (ψ s * Y s ω) ^ 2) ∂nnvolume) =
      α * (t : ℝ) - (1 / 2) * itoQuadVar (detProcess Ω ψ) t ω := by
    have hfun : (fun s : ℝ≥0 ↦ deriv Real.log (Y s ω) * (α * Y s ω) +
          (1 / 2) * deriv (deriv Real.log) (Y s ω) * (ψ s * Y s ω) ^ 2) =
        fun s : ℝ≥0 ↦ α - (1 / 2) * (ψ s) ^ 2 := by
      ext s
      obtain ⟨hd1, hd2⟩ := deriv_log_of_pos (hpos s)
      have hne : Y s ω ≠ 0 := (hpos s).ne'
      rw [hd1, hd2]; field_simp; ring
    rw [hfun, integral_drift_sub_half_sq_eq hψ α t, itoQuadVar_detProcess_eq_energyPhi]
  have hlog_eq : Real.log (Y t ω) =
      Real.log (Y 0 ω) + α * (t : ℝ) +
        (hW.localItoIntegral (detProcess Ω ψ) t ω -
          (1 / 2) * itoQuadVar (detProcess Ω ψ) t ω) := by
    have ht := hito t
    have hW_eq : hY.isFilteredPreBrownian = hW := Subsingleton.elim _ _
    rw [hdrift_eq, hW_eq, hcongr t] at ht
    linarith
  calc Y t ω = Real.exp (Real.log (Y t ω)) := (Real.exp_log (hpos t)).symm
    _ = Y 0 ω * Real.exp (α * (t : ℝ)) * hW.stochasticExp (detProcess Ω ψ) t ω := by
        rw [hlog_eq, Real.exp_add, Real.exp_add, Real.exp_log (hpos 0), hW.stochasticExp_apply]

/-- **Deterministic initial-value corollary of positive strong-solution uniqueness**: if a positive
Itô process `Y` solves `dY_t = α Y_t dt + ψ(t) Y_t dW_t` with `Y 0 =ᵐ[P] fun _ ↦ x₀`, then `Y` is
`P`-indistinguishable from `geomBrownianDrift hW x₀ α ψ`. -/
theorem eq_geomBrownianDrift_indist_of_initial (hW : IsFilteredPreBrownianReal ℱ W P)
    {Y : ℝ≥0 → Ω → ℝ} {ψ : ℝ≥0 → ℝ} {x₀ α : ℝ}
    (hY : IsItoProcess ℱ W P Y (fun s ω ↦ α * Y s ω) (fun s ω ↦ ψ s * Y s ω))
    (hY_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < Y t ω) (hY0 : Y 0 =ᵐ[P] fun _ ↦ x₀) :
    Y ≡ᵐ[P] geomBrownianDrift hW x₀ α ψ := by
  filter_upwards [eq_geomBrownianDrift_indist_of_positive_sde hW hY hY_pos, hY0] with ω hω h0 t
  rw [hω t, h0, geomBrownianDrift_apply]

/-- **Integrability of geometric Brownian motion with drift at every finite horizon**: for any
measurable `IsLocallyL2` volatility `ψ`, `geomBrownianDrift hW x₀ α ψ t` is `P`-integrable at every
finite horizon `t : ℝ≥0`, ruling out finite-time expectation blow-up. -/
theorem integrable_geomBrownianDrift
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) (t : ℝ≥0) :
    Integrable (geomBrownianDrift hW x₀ α ψ t) P := by
  have hZ : Integrable (hW.stochasticExp (detProcess Ω ψ) t) P := by
    simpa only [Real.rpow_one] using integrable_rpow_detStochasticExp hW hc hψm hψ t 1
  exact hZ.const_mul (x₀ * Real.exp (α * (t : ℝ)))

/-- **Expectation factorization for geometric Brownian motion with drift**:
`∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P = x₀ * exp (α * t) * ∫ ω, Z_t(ω) ∂P`. -/
theorem integral_geomBrownianDrift_eq_mul_integral_stochasticExp
    (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ α : ℝ) (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P =
      x₀ * Real.exp (α * (t : ℝ)) * ∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P := by
  simp_rw [geomBrownianDrift_apply, integral_const_mul]

private lemma integral_geomBrownianDrift_eq_detExpGrowth_of_integral_eq_one
    (hW : IsFilteredPreBrownianReal ℱ W P) (x₀ α : ℝ) {ψ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hZ : ∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂P = 1) :
    ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P = detExpGrowth x₀ α t := by
  rw [integral_geomBrownianDrift_eq_mul_integral_stochasticExp, hZ, mul_one, detExpGrowth_def]

/-- **Unconditional expectation formula for geometric Brownian motion with drift**: for any
measurable `IsLocallyL2` volatility `ψ` and finite horizon `t : ℝ≥0`,
`∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P = x₀ * exp (α * t)`, proved via the cluster-expansion
unit-expectation theorem `integral_detStochasticExp_eq_one_via_cluster`. -/
theorem integral_geomBrownianDrift
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) (t : ℝ≥0) :
    ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P = x₀ * Real.exp (α * (t : ℝ)) := by
  rw [integral_geomBrownianDrift_eq_detExpGrowth_of_integral_eq_one hW x₀ α
    (integral_detStochasticExp_eq_one_via_cluster hW hc hψm hψ t), detExpGrowth_def]

/-- Unconditional expectation identity equating the mean of `geomBrownianDrift hW x₀ α ψ t` with
the deterministic ODE trajectory `detExpGrowth x₀ α t`. -/
theorem integral_geomBrownianDrift_eq_detExpGrowth
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ α : ℝ) (t : ℝ≥0) :
    ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P = detExpGrowth x₀ α t :=
  integral_geomBrownianDrift_eq_detExpGrowth_of_integral_eq_one hW x₀ α
    (integral_detStochasticExp_eq_one_via_cluster hW hc hψm hψ t)

/-- Unit initial state specialization (`x₀ = 1`) of the unconditional expectation formula for
geometric Brownian motion with drift:
`∫ ω, geomBrownianDrift hW 1 α ψ t ω ∂P = exp (α * t)`. -/
theorem integral_geomBrownianDrift_one_initial
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (α : ℝ) (t : ℝ≥0) :
    ∫ ω, geomBrownianDrift hW 1 α ψ t ω ∂P = Real.exp (α * (t : ℝ)) := by
  simpa only [one_mul] using integral_geomBrownianDrift hW hc hψm hψ 1 α t

/-- **Mean-trajectory exponential growth regime**: for `0 < x₀`, `0 < α`, and any measurable
`IsLocallyL2` volatility `ψ`, `∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P → +∞` as `t → +∞`. -/
theorem tendsto_integral_geomBrownianDrift_atTop_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {x₀ α : ℝ} (hx₀ : 0 < x₀)
    (hα : 0 < α) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P) atTop atTop := by
  simp_rw [integral_geomBrownianDrift_eq_detExpGrowth hW hc hψm hψ x₀ α]
  exact tendsto_detExpGrowth_atTop_of_pos hx₀ hα

/-- **Mean-trajectory exponential decay regime**: for `α < 0`, any initial value `x₀ : ℝ`, and any
measurable `IsLocallyL2` volatility `ψ`, `∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P → 0` as
`t → +∞`. -/
theorem tendsto_integral_geomBrownianDrift_zero_of_neg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ : ℝ) {α : ℝ} (hα : α < 0) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂P) atTop (𝓝 0) := by
  simp_rw [integral_geomBrownianDrift_eq_detExpGrowth hW hc hψm hψ x₀ α]
  exact tendsto_detExpGrowth_zero_of_neg x₀ hα

/-- **Mean-trajectory static zero-drift regime**: for `α = 0` and any measurable `IsLocallyL2`
volatility `ψ`, `∫ ω, geomBrownianDrift hW x₀ 0 ψ t ω ∂P = x₀` for all `t : ℝ≥0`. -/
theorem integral_geomBrownianDrift_of_zero_drift
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (x₀ : ℝ) (t : ℝ≥0) :
    ∫ ω, geomBrownianDrift hW x₀ 0 ψ t ω ∂P = x₀ := by
  rw [integral_geomBrownianDrift_eq_detExpGrowth hW hc hψm hψ x₀ 0 t, detExpGrowth_of_zero_drift]

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` witnessing
initial-value scaling when
`X(0) ≠ 1`: on `stdWienerInfinitePi` driven by `gluedWienerProcess` with smooth strictly positive
`ψ(u) = exp(-u) ∈ L²(ℝ≥0, nnvolume)`, `x₀ = 2`, and `α = 1`, at `t = 1` the process
`geomBrownianDrift hW 2 1 ψ 1` differs almost surely from `exp 1 * Z(1)`, and its expectation
differs from `exp 1 * ∫ Z(1)`. -/
theorem errata_eq_1_12_initial_value_scaling :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas := fun t : ℝ≥0 ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        geomBrownianDrift hW 2 1 ψ 1 ω ≠
          Real.exp 1 * hW.stochasticExp (detProcess Ω ψ) 1 ω) ∧
      ∫ ω, geomBrownianDrift hW 2 1 ψ 1 ω ∂stdWienerInfinitePi ≠
        Real.exp 1 * ∫ ω, hW.stochasticExp (detProcess Ω ψ) 1 ω ∂stdWienerInfinitePi := by
  intro Ω hmeas hW ψ
  obtain ⟨hcont, hpos, hmem, hψ, -⟩ := exp_neg_regularity
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hZ1 : ∫ ω, hW.stochasticExp (detProcess Ω ψ) 1 ω ∂stdWienerInfinitePi = 1 :=
    integral_detStochasticExp_eq_one_via_cluster hW hc hcont.measurable hψ 1
  refine ⟨hcont, hpos, hmem, .of_forall fun ω ↦ ?_, ?_⟩
  · rw [geomBrownianDrift_apply, NNReal.coe_one, mul_one]
    have hprod_pos : 0 < Real.exp 1 * hW.stochasticExp (detProcess Ω ψ) 1 ω :=
      mul_pos (Real.exp_pos 1) (hW.stochasticExp_pos (detProcess Ω ψ) 1 ω)
    linarith
  · rw [integral_geomBrownianDrift_eq_mul_integral_stochasticExp, NNReal.coe_one, mul_one, hZ1]
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    linarith

end LogarithmicExpansionUniquenessAndExpectation

/-! ### 5. End-to-end Wiener-space joint benchmark -/

section WienerJointBenchmark

/-- **End-to-end Wiener-space joint benchmark**: on canonical infinite-horizon Wiener path space
`Ω = ℕ → C(unitInterval, ℝ)` equipped with `stdWienerInfinitePi`, `gluedWienerProcess`, its natural
filtration `ℱ`, and smooth strictly positive volatility `ψ(u) = exp(-u)`, all hypotheses and
conclusions of the white-noise cumulant truncation, cluster-expansion martingale theorem, real-power
moment and submartingale calculus, and geometric Brownian motion SDE and expectation theory hold
simultaneously. -/
theorem wiener_cluster_expansion_joint_benchmark :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    Nontrivial Ω ∧ Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧ IsLocallyL2 ψ ∧
      StrictMono (energyPhi ψ) ∧
      (∃ hψ : IsLocallyL2 ψ, ∀ t : ℝ≥0, ∀ m : ℕ, 3 ≤ m →
        cumulant (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t) m stdWienerInfinitePi = 0) ∧
      Martingale (hW.stochasticExp (detProcess Ω ψ)) ℱ stdWienerInfinitePi ∧
      (∀ t : ℝ≥0, ∫ ω, hW.stochasticExp (detProcess Ω ψ) t ω ∂stdWienerInfinitePi = 1) ∧
      (∀ (p : ℝ) (t : ℝ≥0),
        ∫ ω, |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p ∂stdWienerInfinitePi =
          stochasticExpMoment ψ t p) ∧
      (∀ p : ℝ, 1 < p →
        Submartingale (fun t ω ↦ |hW.stochasticExp (detProcess Ω ψ) t ω| ^ p)
          ℱ stdWienerInfinitePi ∧
        StrictMono (fun t ↦ stochasticExpMoment ψ t p)) ∧
      (∀ x₀ α : ℝ,
        IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi (geomBrownianDrift hW x₀ α ψ)
          (fun s ω ↦ α * geomBrownianDrift hW x₀ α ψ s ω)
          (fun s ω ↦ ψ s * geomBrownianDrift hW x₀ α ψ s ω) ∧
        ∀ t : ℝ≥0,
          ∫ ω, geomBrownianDrift hW x₀ α ψ t ω ∂stdWienerInfinitePi =
            x₀ * Real.exp (α * (t : ℝ))) := by
  intro Ω hmeas ℱ hW ψ
  obtain ⟨hcont, hpos, hmem, hψ, hφ⟩ := exp_neg_regularity
  have hnontriv : Nontrivial Ω :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (DFunLike.congr_fun (congrFun h 0) 0)⟩
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  exact ⟨hnontriv, hcont, hpos, hmem, hψ, hφ,
    ⟨hψ, fun t _ hm ↦ cumulant_horizonWhiteNoiseL2_of_three_le hW.toIsPreBrownianReal hψ t hm⟩,
    martingale_detStochasticExp_via_cluster hW hc hcont.measurable hψ,
    integral_detStochasticExp_eq_one_via_cluster hW hc hcont.measurable hψ,
    fun p t ↦ integral_abs_rpow_detStochasticExp hW hc hcont.measurable hψ t p,
    fun _ hp ↦ ⟨submartingale_abs_rpow_detStochasticExp hW hc hcont.measurable hψ hp.le,
      strictMono_stochasticExpMoment hφ hp⟩,
    fun x₀ α ↦ ⟨isItoProcess_geomBrownianDrift hW hc hcont.measurable hψ x₀ α,
      integral_geomBrownianDrift hW hc hcont.measurable hψ x₀ α⟩⟩

end WienerJointBenchmark

end Papers.arxiv_2302_01087

end
end
