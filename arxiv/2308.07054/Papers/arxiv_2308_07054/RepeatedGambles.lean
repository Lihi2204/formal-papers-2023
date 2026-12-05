module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07054.YeoJohnson
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.Convergence
import PaperLib.Probability.Martingale.VanRyzin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repeated Gambles, Wealth Dynamics, and Time-Optimal Strategies

Formalizes Sections 1 (`\label{sec1}`), 3 (`\label{sec3}`), 3.1, and 3.3 of Price and Connaughton
(`arXiv:2308.07054v1`):
- Long-term time-averaged growth rates `(X_T - X_0) / T` and their almost-sure limits via the
  Strong Law of Large Numbers for additive processes, logarithmic multiplicative processes
  (`\label{eq14}`), and independent square-integrable processes satisfying Kolmogorov's criterion
  `∑ Var(Z_t) / t^2 < ∞`.
- Yeo-Johnson wealth evolution (`\label{safe_option}`, `\label{risky_option}`, `\label{eq15}`) and
  multi-step additivity in transformed coordinates.
- Expected utility decision rules (`\label{eq10}`, `\label{eq17}`), alignment of the growth-rate
  maximizing agent (`η = γ`), and almost-sure asymptotic time-optimality over binary policies.
- Uniform safe payoff `Unif(μ - c σ^2, μ + c σ^2)` and the zero-growth-rate parameter condition
  `μ = -c σ^2 / 4` (`\label{eq7}`).

## Main declarations
- `timeAverageIncrement`, `HasGrowthRate`: time-averaged increment and almost-sure growth rate.
- `additiveProcess_hasGrowthRate`, `multiplicativeProcess_log_hasGrowthRate`: SLLN growth rates
  for i.i.d. additive and multiplicative processes.
- `kolmogorov_slln_of_summable_variance_div_sq`: Kolmogorov SLLN for independent `L^2` random
  variables with `∑ Var(Z_k) / (k + 1)^2 < ∞` via `L^2` martingale convergence and Kronecker's
  lemma.
- `yjStep`, `yjTrajectory`: single-step and multi-step Yeo-Johnson wealth dynamics.
- `safeUtilityChange`, `riskyExpectedUtilityChange`, `prefersSafe`, `prefersRisky`: expected
  utility change and preference predicates for Yeo-Johnson agents.
- `policyStepPayoff`, `policyTrajectory`, `optimalPolicy`: expected-increment dominance and
  almost-sure growth-rate optimality of the `η = γ` policy.
- `uniformIntervalMeasure`, `optimalAgentGrowthRate`: uniform safe-option distribution, exact
  variance `(b - a)^2 / 12`, conditional expectation above the midpoint, and the zero-growth
  condition `μ = -(c * σ^2) / 4`.

## Source correspondence
- Section 1 (`\label{sec1}`), Eqs. (1)–(3) and `\label{eq14}`.
- Section 3 (`\label{sec3}`), Eqs. (`\label{safe_option}`), (`\label{risky_option}`),
  (`\label{eq15}`).
- Section 3.1, Eqs. (`\label{eq10}`) and (`\label{eq17}`).
- Section 3.3, Eq. (`\label{eq7}`).
-/

public section

namespace Papers.arxiv_2308_07054

open MeasureTheory ProbabilityTheory Filter Topology Set Function

/-! ### Section 1: Long-Term Growth Rate and Strong Laws of Large Numbers -/

section GrowthRate

variable {Ω : Type*}

/-- The finite-horizon time-averaged increment `(X_T - X_0) / T` of a real-valued process `X`. -/
noncomputable def timeAverageIncrement (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (X T ω - X 0 ω) / T

/-- Definitional unfolding of `timeAverageIncrement`. -/
theorem timeAverageIncrement_def (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    timeAverageIncrement X T ω = (X T ω - X 0 ω) / T := by
  unfold timeAverageIncrement
  rfl

/-- Evaluation of `timeAverageIncrement`. -/
@[simp]
theorem timeAverageIncrement_apply (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    timeAverageIncrement X T ω = (X T ω - X 0 ω) / T :=
  timeAverageIncrement_def X T ω

/-- A real-valued stochastic process `X` has almost-sure long-term growth rate `g` under `P` if
`(X_T - X_0) / T → g` as `T → ∞` for `P`-almost every `ω`. -/
def HasGrowthRate [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (g : ℝ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ (X T ω - X 0 ω) / T) atTop (𝓝 g)

/-- Definitional unfolding of `HasGrowthRate`. -/
theorem hasGrowthRate_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (g : ℝ) :
    HasGrowthRate P X g = ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ (X T ω - X 0 ω) / T) atTop (𝓝 g) := by
  unfold HasGrowthRate
  rfl

/-- Characterization of `HasGrowthRate` in terms of `timeAverageIncrement`. -/
theorem hasGrowthRate_iff [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (g : ℝ) :
    HasGrowthRate P X g ↔ ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ timeAverageIncrement X T ω) atTop (𝓝 g) :=
  Iff.rfl

private lemma additiveProcess_sub_zero {X Z : ℕ → Ω → ℝ}
    (hstep : ∀ t ω, X (t + 1) ω = X t ω + Z t ω) (T : ℕ) (ω : Ω) :
    X T ω - X 0 ω = ∑ t ∈ Finset.range T, Z t ω := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, hstep n ω]
    ring

/-- An additive process `X_{t+1} = X_t + Z_t` with integrable i.i.d. increments `(Z_t)` has
almost-sure long-term growth rate `𝔼[Z_0]`. -/
theorem additiveProcess_hasGrowthRate [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℕ → Ω → ℝ} (hstep : ∀ t ω, X (t + 1) ω = X t ω + Z t ω)
    (hint : Integrable (Z 0) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ t, IdentDistrib (Z t) (Z 0) P P) :
    HasGrowthRate P X (∫ ω, Z 0 ω ∂P) := by
  filter_upwards [ProbabilityTheory.strong_law_ae Z hint hindep hident] with ω hω
  simpa [additiveProcess_sub_zero hstep, div_eq_inv_mul] using hω

private lemma multiplicativeProcess_pos_and_log {X Z : ℕ → Ω → ℝ}
    (hX0 : ∀ ω, 0 < X 0 ω) (hstep : ∀ t ω, X (t + 1) ω = Z t ω * X t ω)
    {ω : Ω} (hZpos : ∀ t, 0 < Z t ω) (T : ℕ) :
    0 < X T ω ∧ Real.log (X T ω) - Real.log (X 0 ω) = ∑ t ∈ Finset.range T, Real.log (Z t ω) := by
  induction T with
  | zero => exact ⟨hX0 ω, by simp⟩
  | succ n ih =>
    rcases ih with ⟨hXn, hlogn⟩
    have hXn1 : 0 < X (n + 1) ω := by
      rw [hstep n ω]
      exact mul_pos (hZpos n) hXn
    refine ⟨hXn1, ?_⟩
    rw [Finset.sum_range_succ, ← hlogn, hstep n ω,
      Real.log_mul (ne_of_gt (hZpos n)) (ne_of_gt hXn)]
    ring

/-- A positive multiplicative process `X_{t+1} = Z_t X_t` whose logarithmic increments
`log Z_t` are integrable and i.i.d. has logarithmic growth rate `𝔼[log Z_0]`. -/
theorem multiplicativeProcess_log_hasGrowthRate [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℕ → Ω → ℝ} (hX0 : ∀ ω, 0 < X 0 ω)
    (hstep : ∀ t ω, X (t + 1) ω = Z t ω * X t ω) (hZpos : ∀ t, ∀ᵐ ω ∂P, 0 < Z t ω)
    (hint : Integrable (fun ω ↦ Real.log (Z 0 ω)) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on (fun t ω ↦ Real.log (Z t ω))))
    (hident : ∀ t, IdentDistrib (fun ω ↦ Real.log (Z t ω)) (fun ω ↦ Real.log (Z 0 ω)) P P) :
    HasGrowthRate P (fun t ω ↦ Real.log (X t ω)) (∫ ω, Real.log (Z 0 ω) ∂P) := by
  have hslln := ProbabilityTheory.strong_law_ae (fun t ω ↦ Real.log (Z t ω)) hint hindep hident
  filter_upwards [ae_all_iff.mpr hZpos, hslln] with ω hω_pos hω_slln
  have hlog : ∀ T : ℕ, Real.log (X T ω) - Real.log (X 0 ω) =
      ∑ t ∈ Finset.range T, Real.log (Z t ω) :=
    fun T ↦ (multiplicativeProcess_pos_and_log hX0 hstep hω_pos T).2
  simpa [hlog, div_eq_inv_mul] using hω_slln

private noncomputable def strictPrefixFiltration {m0 : MeasurableSpace Ω}
    (Y : ℕ → Ω → ℝ) (hY : ∀ k, StronglyMeasurable (Y k)) : Filtration ℕ m0 where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.natural Y hY n
  mono' := by
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact (Filtration.natural Y hY).mono (Nat.succ_le_succ_iff.mp hij)
  le' := by
    intro i
    cases i with
    | zero => exact bot_le
    | succ i' => exact (Filtration.natural Y hY).le i'

/-- Kolmogorov's Strong Law of Large Numbers for independent square-integrable random variables
`(Z_k)` satisfying `∑ Var(Z_k) / (k + 1)^2 < ∞`, proved via `L^2` martingale convergence and
Kronecker's lemma. -/
theorem kolmogorov_slln_of_summable_variance_div_sq [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hmem : ∀ k, MemLp (Z k) 2 P)
    (hsum : Summable (fun k : ℕ ↦ ProbabilityTheory.variance (Z k) P / ((k : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (Z k ω - ∫ ω', Z k ω' ∂P))
      atTop (𝓝 0) := by
  let μ : ℕ → ℝ := fun k ↦ ∫ ω', Z k ω' ∂P
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (Z k ω - μ k) / ((k : ℝ) + 1)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    ((hmeas k).sub measurable_const).div measurable_const
  have hY_sm : ∀ k, StronglyMeasurable (Y k) := fun k ↦ (hY_meas k).stronglyMeasurable
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (hmem k).integrable one_le_two
  have hY_mem2 : ∀ k, MemLp (Y k) 2 P := fun k ↦ by
    have heq : Y k = fun ω ↦ ((k : ℝ) + 1)⁻¹ * (Z k ω - μ k) := by
      ext ω
      simp [Y, div_eq_inv_mul]
    rw [heq]
    exact ((hmem k).sub (memLp_const (μ k))).const_mul (((k : ℝ) + 1)⁻¹)
  have hY_int : ∀ k, Integrable (Y k) P := fun k ↦ (hY_mem2 k).integrable one_le_two
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := by
    intro k
    simp only [Y, integral_div]
    rw [integral_sub (hZ_int k) (integrable_const (μ k)), integral_const]
    simp [μ]
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun k x ↦ (x - μ k) / ((k : ℝ) + 1))
      (fun k ↦ (measurable_id.sub measurable_const).div measurable_const)
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := strictPrefixFiltration Y hY_sm
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, Y k ω
  have hM_adp : StronglyAdapted ℱ M := by
    intro n
    cases n with
    | zero =>
      change StronglyMeasurable[⊥] (fun _ : Ω ↦ (0 : ℝ))
      exact stronglyMeasurable_const
    | succ n' =>
      change StronglyMeasurable[Filtration.natural Y hY_sm n']
        (fun ω ↦ ∑ k ∈ Finset.range (n' + 1), Y k ω)
      refine Finset.stronglyMeasurable_fun_sum (Finset.range (n' + 1)) fun k hk ↦ ?_
      have hkn : k ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (Filtration.stronglyAdapted_natural hY_sm k).mono
        ((Filtration.natural Y hY_sm).mono hkn)
  have hM_int : ∀ n, Integrable (M n) P := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hM_succ : M (n + 1) = fun ω ↦ M n ω + Y n ω := by
        ext ω
        simp [M, Finset.sum_range_succ]
      rw [hM_succ]
      exact ih.add (hY_int n)
  have hM_mem2 : ∀ n, MemLp (M n) 2 P := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hM_succ : M (n + 1) = fun ω ↦ M n ω + Y n ω := by
        ext ω
        simp [M, Finset.sum_range_succ]
      rw [hM_succ]
      exact ih.add (hY_mem2 n)
  have hY_indep_ℱ : ∀ n, Indep (MeasurableSpace.comap (Y n) inferInstance) (ℱ n) P := by
    intro n
    cases n with
    | zero =>
      change Indep (MeasurableSpace.comap (Y 0) inferInstance) ⊥ P
      exact indep_bot_right (MeasurableSpace.comap (Y 0) inferInstance)
    | succ n' =>
      change Indep (MeasurableSpace.comap (Y (n' + 1)) inferInstance)
        (Filtration.natural Y hY_sm n') P
      exact hY_indep.indep_comap_natural_of_lt hY_sm (Nat.lt_succ_self n')
  have hM_mart : Martingale M ℱ P := by
    refine martingale_of_setIntegral_eq_succ hM_adp hM_int fun n s hs ↦ ?_
    have hs_m0 : MeasurableSet s := ℱ.le n s hs
    have hM_succ : ∀ ω, M (n + 1) ω = M n ω + Y n ω := fun ω ↦ by
      simp [M, Finset.sum_range_succ]
    simp_rw [hM_succ]
    rw [integral_add (hM_int n).integrableOn (hY_int n).integrableOn]
    have hce : P[Y n | ℱ n] =ᵐ[P] fun _ ↦ ∫ ω, Y n ω ∂P :=
      condExp_indep_eq (hY_meas n).comap_le (ℱ.le n)
        (comap_measurable (Y n)).stronglyMeasurable (hY_indep_ℱ n)
    have hset : ∫ ω in s, Y n ω ∂P = 0 := by
      rw [← setIntegral_condExp (ℱ.le n) (hY_int n) hs]
      rw [setIntegral_congr_ae hs_m0 (hce.mono fun ω hω _ ↦ hω)]
      simp [hY_mean n]
    linarith
  have hY_sq : ∀ k, ∫ ω, (Y k ω) ^ 2 ∂P =
      ProbabilityTheory.variance (Z k) P / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h1 : ∀ ω, (Y k ω) ^ 2 = ((Z k ω - μ k) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
      intro ω
      simp [Y, div_pow]
    simp_rw [h1, integral_div]
    rw [ProbabilityTheory.variance_eq_integral (hmeas k).aemeasurable]
  have hM_sq : ∀ n, ∫ ω, (M n ω) ^ 2 ∂P = ∑ k ∈ Finset.range n,
      ProbabilityTheory.variance (Z k) P / ((k : ℝ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hM_succ : ∀ ω, M (n + 1) ω = M n ω + Y n ω := fun ω ↦ by
        simp [M, Finset.sum_range_succ]
      have hM_sm : StronglyMeasurable[ℱ n] (M n) := hM_adp n
      have h_indep_MY : IndepFun (M n) (Y n) P := by
        have h1 := (hY_indep_ℱ n).symm
        exact (IndepFun_iff_Indep (M n) (Y n) P).mpr
          (indep_of_indep_of_le_left h1 hM_sm.measurable.comap_le)
      have h_cross : ∫ ω, M n ω * Y n ω ∂P = 0 := by
        rw [IndepFun.integral_fun_mul_eq_mul_integral h_indep_MY
          (hM_mem2 n).aestronglyMeasurable (hY_mem2 n).aestronglyMeasurable]
        simp [hY_mean n]
      have h_expand : ∀ ω, (M (n + 1) ω) ^ 2 =
          (M n ω) ^ 2 + 2 * (M n ω * Y n ω) + (Y n ω) ^ 2 := by
        intro ω
        rw [hM_succ ω]
        ring
      simp_rw [h_expand]
      have hint1 : Integrable (fun ω ↦ (M n ω) ^ 2) P := (hM_mem2 n).integrable_sq
      have hint2 : Integrable (fun ω ↦ 2 * (M n ω * Y n ω)) P :=
        (((hM_mem2 n).mul (hY_mem2 n)).integrable le_rfl).const_mul 2
      have hint12 : Integrable (fun ω ↦ (M n ω) ^ 2 + 2 * (M n ω * Y n ω)) P := hint1.add hint2
      have hint3 : Integrable (fun ω ↦ (Y n ω) ^ 2) P := (hY_mem2 n).integrable_sq
      rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
        h_cross, ih, hY_sq n, Finset.sum_range_succ]
      ring
  let V : ℝ := ∑' k : ℕ, ProbabilityTheory.variance (Z k) P / ((k : ℝ) + 1) ^ 2
  have hV_nonneg : 0 ≤ V := tsum_nonneg fun k ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  let R : NNReal := Real.toNNReal (Real.sqrt V)
  have hbdd : ∀ n, eLpNorm (M n) 1 P ≤ R := by
    intro n
    have h12 : eLpNorm (M n) 1 P ≤ eLpNorm (M n) 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have h2_eq : eLpNorm (M n) 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (M n ω) ^ 2 ∂P)) := by
      rw [(hM_mem2 n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
        ← one_div, ← Real.sqrt_eq_rpow]
    have hint_le : ∫ ω, (M n ω) ^ 2 ∂P ≤ V := by
      rw [hM_sq n]
      exact hsum.sum_le_tsum (Finset.range n) fun k _ ↦
        div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    have h2_le : eLpNorm (M n) 2 P ≤ ENNReal.ofReal (Real.sqrt V) := by
      rw [h2_eq]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint_le)
    exact h12.trans (h2_le.trans (by simp [R, Real.coe_toNNReal _ (Real.sqrt_nonneg V)]))
  filter_upwards [hM_mart.submartingale.ae_tendsto_limitProcess
    (lt_of_le_of_lt (iSup_le hbdd) ENNReal.coe_lt_top)] with ω hω
  let x : ℕ → ℝ := fun k ↦ Z (k - 1) ω - μ (k - 1)
  let b : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hb1 : 0 < b 1 := by norm_num [b]
  have hb_mono : MonotoneOn b (Set.Ici 1) := fun i _ j _ hij ↦ Nat.cast_le.mpr hij
  have hb_top : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, x k / b k = M n ω := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
      simp [M, Finset.sum_range_succ, x, b, Y, Nat.cast_add, Nat.cast_one]
  have hu : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, x k / b k) atTop
      (𝓝 (ℱ.limitProcess M P ω)) := by
    simpa [hsum_eq] using hω
  have hkron := Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div hb1 hb_mono hb_top hu
  have hsum_x : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, x k =
      ∑ k ∈ Finset.range n, (Z k ω - μ k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Finset.sum_range_succ]
      simp [x]
  simpa [b, hsum_x] using hkron

end GrowthRate

/-! ### Section 2: Yeo-Johnson Wealth Dynamics -/

section WealthDynamics

/-- Single-step Yeo-Johnson wealth transition `Ψ_γ⁻¹(Ψ_γ(x) + z)` (`\label{safe_option}`,
`\label{risky_option}`). -/
noncomputable def yjStep (γ x z : ℝ) : ℝ :=
  yeoJohnsonInv γ (yeoJohnson γ x + z)

/-- Definitional unfolding of `yjStep`. -/
theorem yjStep_def (γ x z : ℝ) :
    yjStep γ x z = yeoJohnsonInv γ (yeoJohnson γ x + z) := by
  unfold yjStep
  rfl

/-- Multi-step Yeo-Johnson wealth trajectory `X_{t+1} = Ψ_γ⁻¹(Ψ_γ(X_t) + z_t)` starting from
`X_0 = x₀`. -/
noncomputable def yjTrajectory (γ x₀ : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => yjStep γ (yjTrajectory γ x₀ z t) (z t)

/-- Initial value of `yjTrajectory` at `t = 0`. -/
@[simp]
theorem yjTrajectory_zero (γ x₀ : ℝ) (z : ℕ → ℝ) :
    yjTrajectory γ x₀ z 0 = x₀ := by
  unfold yjTrajectory
  rfl

/-- One-step recurrence of `yjTrajectory` at `t + 1`. -/
@[simp]
theorem yjTrajectory_succ (γ x₀ : ℝ) (z : ℕ → ℝ) (t : ℕ) :
    yjTrajectory γ x₀ z (t + 1) = yjStep γ (yjTrajectory γ x₀ z t) (z t) := by
  simp [yjTrajectory]

/-- At `γ = 0` (additive dynamics), `yjStep 0 x z = x + z`. -/
@[simp]
theorem yjStep_zero (x z : ℝ) : yjStep 0 x z = x + z := by
  simp [yjStep_def]

/-- At `γ = 1` on the nonnegative branch (`0 ≤ x` and `0 ≤ log(x + 1) + z`), the Yeo-Johnson
step reduces to the shifted multiplicative update `(x + 1) exp(z) - 1` (`\label{eq15}`). -/
theorem yjStep_one_of_nonneg {x z : ℝ} (hx : 0 ≤ x) (hxz : 0 ≤ Real.log (x + 1) + z) :
    yjStep 1 x z = (x + 1) * Real.exp z - 1 := by
  rw [yjStep_def, yeoJohnson_nonneg_one hx, yeoJohnsonInv_def]
  simp only [hxz, ↓reduceIte]
  rw [Real.exp_add, Real.exp_log (by linarith : 0 < x + 1)]

/-- Applying `Ψ_γ` linearizes a single Yeo-Johnson step when `γ ∈ [-1, 1]`. -/
theorem yeoJohnson_yjStep {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x z : ℝ) :
    yeoJohnson γ (yjStep γ x z) = yeoJohnson γ x + z := by
  rw [yjStep_def, yeoJohnson_yeoJohnsonInv hγ]

/-- Along any `T`-step trajectory with `γ ∈ [-1, 1]`, the transformed wealth `Ψ_γ(X_T)` is an
exact additive random walk `Ψ_γ(x₀) + ∑_{t < T} z_t`. -/
theorem yeoJohnson_yjTrajectory {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1)
    (x₀ : ℝ) (z : ℕ → ℝ) (T : ℕ) :
    yeoJohnson γ (yjTrajectory γ x₀ z T) = yeoJohnson γ x₀ + ∑ t ∈ Finset.range T, z t := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [yjTrajectory_succ, yeoJohnson_yjStep hγ, ih, Finset.sum_range_succ]
    ring

end WealthDynamics

/-! ### Section 3: Expected Utility Decision Rule and Time-Optimality of `η = γ` -/

section DecisionRule

variable {Ω : Type*}

/-- Change in Yeo-Johnson utility `Ψ_η` for an agent with risk preference `η` choosing the safe
option with certain payoff `lam` at wealth `x` under dynamics `γ` (`\label{eq17}`). -/
noncomputable def safeUtilityChange (γ η x lam : ℝ) : ℝ :=
  yeoJohnson η (yjStep γ x lam) - yeoJohnson η x

/-- Definitional unfolding of `safeUtilityChange`. -/
theorem safeUtilityChange_def (γ η x lam : ℝ) :
    safeUtilityChange γ η x lam = yeoJohnson η (yjStep γ x lam) - yeoJohnson η x := by
  unfold safeUtilityChange
  rfl

/-- Expected change in Yeo-Johnson utility `Ψ_η` for an agent with risk preference `η` choosing
the risky option with random payoff `Π` at wealth `x` under dynamics `γ`. -/
noncomputable def riskyExpectedUtilityChange [MeasurableSpace Ω] (P : Measure Ω)
    (γ η x : ℝ) («Π» : Ω → ℝ) : ℝ :=
  ∫ ω, (yeoJohnson η (yjStep γ x («Π» ω)) - yeoJohnson η x) ∂P

/-- Definitional unfolding of `riskyExpectedUtilityChange`. -/
theorem riskyExpectedUtilityChange_def [MeasurableSpace Ω] (P : Measure Ω)
    (γ η x : ℝ) («Π» : Ω → ℝ) :
    riskyExpectedUtilityChange P γ η x «Π» =
      ∫ ω, (yeoJohnson η (yjStep γ x («Π» ω)) - yeoJohnson η x) ∂P := by
  unfold riskyExpectedUtilityChange
  rfl

/-- Strict preference of an `η`-agent for the safe option over the risky option at wealth `x`. -/
def prefersSafe [MeasurableSpace Ω] (P : Measure Ω) (γ η x lam : ℝ) («Π» : Ω → ℝ) : Prop :=
  riskyExpectedUtilityChange P γ η x «Π» < safeUtilityChange γ η x lam

/-- Definitional unfolding of `prefersSafe`. -/
theorem prefersSafe_def [MeasurableSpace Ω] (P : Measure Ω) (γ η x lam : ℝ) («Π» : Ω → ℝ) :
    prefersSafe P γ η x lam «Π» =
      (riskyExpectedUtilityChange P γ η x «Π» < safeUtilityChange γ η x lam) := by
  unfold prefersSafe
  rfl

/-- Strict preference of an `η`-agent for the risky option over the safe option at wealth `x`. -/
def prefersRisky [MeasurableSpace Ω] (P : Measure Ω) (γ η x lam : ℝ) («Π» : Ω → ℝ) : Prop :=
  safeUtilityChange γ η x lam < riskyExpectedUtilityChange P γ η x «Π»

/-- Definitional unfolding of `prefersRisky`. -/
theorem prefersRisky_def [MeasurableSpace Ω] (P : Measure Ω) (γ η x lam : ℝ) («Π» : Ω → ℝ) :
    prefersRisky P γ η x lam «Π» =
      (safeUtilityChange γ η x lam < riskyExpectedUtilityChange P γ η x «Π») := by
  unfold prefersRisky
  rfl

/-- For the growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), the safe utility change equals
`lam` independently of current wealth `x`. -/
theorem safeUtilityChange_self {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x lam : ℝ) :
    safeUtilityChange γ γ x lam = lam := by
  rw [safeUtilityChange_def, yeoJohnson_yjStep hγ]
  ring

/-- For the growth-rate maximizing agent (`η = γ ∈ [-1, 1]`), the expected risky utility
change equals `𝔼[Π]` independently of current wealth `x`. -/
theorem riskyExpectedUtilityChange_self [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) («Π» : Ω → ℝ) :
    riskyExpectedUtilityChange P γ γ x «Π» = ∫ ω, «Π» ω ∂P := by
  rw [riskyExpectedUtilityChange_def]
  congr 1
  ext ω
  rw [yeoJohnson_yjStep hγ]
  ring

/-- The growth-rate maximizing agent (`η = γ ∈ [-1, 1]`) strictly prefers the safe option if
and only if `𝔼[Π] < lam`. -/
@[simp]
theorem prefersSafe_self_iff [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x lam : ℝ) («Π» : Ω → ℝ) :
    prefersSafe P γ γ x lam «Π» ↔ ∫ ω, «Π» ω ∂P < lam := by
  rw [prefersSafe_def, safeUtilityChange_self hγ, riskyExpectedUtilityChange_self hγ]

/-- The growth-rate maximizing agent (`η = γ ∈ [-1, 1]`) strictly prefers the risky option if
and only if `lam < 𝔼[Π]`. -/
@[simp]
theorem prefersRisky_self_iff [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x lam : ℝ) («Π» : Ω → ℝ) :
    prefersRisky P γ γ x lam «Π» ↔ lam < ∫ ω, «Π» ω ∂P := by
  rw [prefersRisky_def, safeUtilityChange_self hγ, riskyExpectedUtilityChange_self hγ]

/-- Realized step payoff in transformed coordinates under a binary policy `chooseSafe`:
`lam t ω` when `chooseSafe t ω = true`, and `Π t ω` when `chooseSafe t ω = false`. -/
noncomputable def policyStepPayoff (chooseSafe : ℕ → Ω → Bool)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if chooseSafe t ω then lam t ω else «Π» t ω

/-- Definitional unfolding of `policyStepPayoff`. -/
theorem policyStepPayoff_def (chooseSafe : ℕ → Ω → Bool)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    policyStepPayoff chooseSafe lam «Π» t ω = if chooseSafe t ω then lam t ω else «Π» t ω := by
  unfold policyStepPayoff
  rfl

/-- Evaluation of `policyStepPayoff`. -/
@[simp]
theorem policyStepPayoff_apply (chooseSafe : ℕ → Ω → Bool)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    policyStepPayoff chooseSafe lam «Π» t ω = if chooseSafe t ω then lam t ω else «Π» t ω :=
  policyStepPayoff_def chooseSafe lam «Π» t ω

/-- Wealth trajectory generated by following a binary decision policy `chooseSafe` from `x₀`. -/
noncomputable def policyTrajectory (γ x₀ : ℝ) (chooseSafe : ℕ → Ω → Bool)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  yjTrajectory γ x₀ (fun k ↦ policyStepPayoff chooseSafe lam «Π» k ω) t

/-- Definitional unfolding of `policyTrajectory`. -/
theorem policyTrajectory_def (γ x₀ : ℝ) (chooseSafe : ℕ → Ω → Bool)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    policyTrajectory γ x₀ chooseSafe lam «Π» t ω =
      yjTrajectory γ x₀ (fun k ↦ policyStepPayoff chooseSafe lam «Π» k ω) t := by
  unfold policyTrajectory
  rfl

/-- The growth-rate maximizing (`η = γ`) decision policy, selecting the safe option at step `t`
precisely when `𝔼[Π_t] < λ_t`. -/
noncomputable def optimalPolicy [MeasurableSpace Ω] (P : Measure Ω)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Bool :=
  decide (∫ ω', «Π» t ω' ∂P < lam t ω)

/-- Definitional unfolding of `optimalPolicy`. -/
theorem optimalPolicy_def [MeasurableSpace Ω] (P : Measure Ω)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    optimalPolicy P lam «Π» t ω = decide (∫ ω', «Π» t ω' ∂P < lam t ω) := by
  unfold optimalPolicy
  rfl

/-- Evaluation of `optimalPolicy`. -/
@[simp]
theorem optimalPolicy_apply [MeasurableSpace Ω] (P : Measure Ω)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    optimalPolicy P lam «Π» t ω = decide (∫ ω', «Π» t ω' ∂P < lam t ω) :=
  optimalPolicy_def P lam «Π» t ω

/-- For `γ ∈ [-1, 1]`, `optimalPolicy` selects the safe option iff `prefersSafe` holds at
`η = γ`. -/
theorem optimalPolicy_eq_true_iff_prefersSafe [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ : γ ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ)
    (lam : ℕ → Ω → ℝ) («Π» : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    optimalPolicy P lam «Π» t ω = true ↔ prefersSafe P γ γ x (lam t ω) («Π» t) := by
  simp [prefersSafe_self_iff hγ]

/-- Expected single-step dominance: any non-anticipative binary policy `chooseSafe t`
independent of `Π t` achieves expected transformed increment at most `𝔼[max(λ_t, 𝔼[Π_t])]`. -/
theorem integral_policyStepPayoff_le [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {chooseSafe : ℕ → Ω → Bool} {lam «Π» : ℕ → Ω → ℝ} {t : ℕ}
    (hcs_meas : Measurable (chooseSafe t)) (hindep : IndepFun (chooseSafe t) («Π» t) P)
    (hlam_int : Integrable (lam t) P) (hPi_int : Integrable («Π» t) P) :
    ∫ ω, policyStepPayoff chooseSafe lam «Π» t ω ∂P ≤
      ∫ ω, max (lam t ω) (∫ ω', «Π» t ω' ∂P) ∂P := by
  let μPi : ℝ := ∫ ω', «Π» t ω' ∂P
  let indSafe : Ω → ℝ := fun ω ↦ if chooseSafe t ω then 1 else 0
  let indRisky : Ω → ℝ := fun ω ↦ if chooseSafe t ω then 0 else 1
  have hindSafe_meas : Measurable indSafe :=
    Measurable.ite (hcs_meas (MeasurableSet.singleton true)) measurable_const measurable_const
  have hindRisky_meas : Measurable indRisky :=
    Measurable.ite (hcs_meas (MeasurableSet.singleton true)) measurable_const measurable_const
  have h_split : ∀ ω, policyStepPayoff chooseSafe lam «Π» t ω =
      indSafe ω * lam t ω + indRisky ω * «Π» t ω := by
    intro ω
    by_cases h : chooseSafe t ω <;> simp [policyStepPayoff_apply, indSafe, indRisky, h]
  have h_bound_safe : ∀ ω, ‖indSafe ω‖ ≤ 1 := fun ω ↦ by
    by_cases h : chooseSafe t ω <;> simp [indSafe, h]
  have h_bound_risky : ∀ ω, ‖indRisky ω‖ ≤ 1 := fun ω ↦ by
    by_cases h : chooseSafe t ω <;> simp [indRisky, h]
  have hint_safe : Integrable (fun ω ↦ indSafe ω * lam t ω) P :=
    hlam_int.bdd_mul hindSafe_meas.aestronglyMeasurable (ae_of_all P h_bound_safe)
  have hint_risky : Integrable (fun ω ↦ indRisky ω * «Π» t ω) P :=
    hPi_int.bdd_mul hindRisky_meas.aestronglyMeasurable (ae_of_all P h_bound_risky)
  have h_indep_risky : IndepFun indRisky («Π» t) P :=
    hindep.comp (measurable_of_countable (fun b : Bool ↦ if b then (0 : ℝ) else 1)) measurable_id
  have h_exp_risky : ∫ ω, indRisky ω * «Π» t ω ∂P = ∫ ω, indRisky ω * μPi ∂P := by
    rw [h_indep_risky.integral_fun_mul_eq_mul_integral
      hindRisky_meas.aestronglyMeasurable hPi_int.aestronglyMeasurable, integral_mul_const]
  have hint_risky_const : Integrable (fun ω ↦ indRisky ω * μPi) P :=
    (integrable_const μPi).bdd_mul hindRisky_meas.aestronglyMeasurable (ae_of_all P h_bound_risky)
  have h_eq : ∫ ω, policyStepPayoff chooseSafe lam «Π» t ω ∂P =
      ∫ ω, (if chooseSafe t ω then lam t ω else μPi) ∂P := by
    simp_rw [h_split]
    rw [integral_add hint_safe hint_risky, h_exp_risky, ← integral_add hint_safe hint_risky_const]
    congr 1
    ext ω
    by_cases h : chooseSafe t ω <;> simp [indSafe, indRisky, h]
  rw [h_eq]
  refine integral_mono (hint_safe.add hint_risky_const |>.congr (ae_of_all P fun ω ↦ by
    by_cases h : chooseSafe t ω <;> simp [indSafe, indRisky, h]))
    (hlam_int.sup (integrable_const μPi)) fun ω ↦ ?_
  by_cases h : chooseSafe t ω <;> simp [h, μPi]

/-- Equality in the expected single-step dominance bound is achieved by `optimalPolicy`
(`η = γ`). -/
theorem integral_policyStepPayoff_optimalPolicy [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam «Π» : ℕ → Ω → ℝ} {t : ℕ}
    (hlam_meas : Measurable (lam t)) (hindep : IndepFun (lam t) («Π» t) P)
    (hlam_int : Integrable (lam t) P) (hPi_int : Integrable («Π» t) P) :
    ∫ ω, policyStepPayoff (optimalPolicy P lam «Π») lam «Π» t ω ∂P =
      ∫ ω, max (lam t ω) (∫ ω', «Π» t ω' ∂P) ∂P := by
  let μPi : ℝ := ∫ ω', «Π» t ω' ∂P
  let opt : Ω → Bool := optimalPolicy P lam «Π» t
  have hdec_meas : Measurable (fun x : ℝ ↦ decide (μPi < x)) := by
    have heq : (fun x : ℝ ↦ decide (μPi < x)) = fun x ↦ if μPi < x then true else false := by
      ext x
      by_cases h : μPi < x <;> simp [h]
    rw [heq]
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hopt_meas : Measurable opt := hdec_meas.comp hlam_meas
  have hopt_indep : IndepFun opt («Π» t) P := hindep.comp hdec_meas measurable_id
  have h_le := integral_policyStepPayoff_le (chooseSafe := fun _ ↦ opt)
    hopt_meas hopt_indep hlam_int hPi_int
  let indRisky : Ω → ℝ := fun ω ↦ if opt ω then 0 else 1
  have hindRisky_meas : Measurable indRisky :=
    Measurable.ite (hopt_meas (MeasurableSet.singleton true)) measurable_const measurable_const
  have h_bound_risky : ∀ ω, ‖indRisky ω‖ ≤ 1 := fun ω ↦ by
    by_cases h : opt ω <;> simp [indRisky, h]
  have h_indep_risky : IndepFun indRisky («Π» t) P :=
    hopt_indep.comp
      (measurable_of_countable (fun b : Bool ↦ if b then (0 : ℝ) else 1)) measurable_id
  have h_exp_risky : ∫ ω, indRisky ω * «Π» t ω ∂P = ∫ ω, indRisky ω * μPi ∂P := by
    rw [h_indep_risky.integral_fun_mul_eq_mul_integral
      hindRisky_meas.aestronglyMeasurable hPi_int.aestronglyMeasurable, integral_mul_const]
  let indSafe : Ω → ℝ := fun ω ↦ if opt ω then 1 else 0
  have hindSafe_meas : Measurable indSafe :=
    Measurable.ite (hopt_meas (MeasurableSet.singleton true)) measurable_const measurable_const
  have h_bound_safe : ∀ ω, ‖indSafe ω‖ ≤ 1 := fun ω ↦ by
    by_cases h : opt ω <;> simp [indSafe, h]
  have hint_safe : Integrable (fun ω ↦ indSafe ω * lam t ω) P :=
    hlam_int.bdd_mul hindSafe_meas.aestronglyMeasurable (ae_of_all P h_bound_safe)
  have hint_risky : Integrable (fun ω ↦ indRisky ω * «Π» t ω) P :=
    hPi_int.bdd_mul hindRisky_meas.aestronglyMeasurable (ae_of_all P h_bound_risky)
  have hint_risky_const : Integrable (fun ω ↦ indRisky ω * μPi) P :=
    (integrable_const μPi).bdd_mul hindRisky_meas.aestronglyMeasurable (ae_of_all P h_bound_risky)
  have h_split : ∀ ω, policyStepPayoff (optimalPolicy P lam «Π») lam «Π» t ω =
      indSafe ω * lam t ω + indRisky ω * «Π» t ω := by
    intro ω
    simp [policyStepPayoff_apply, opt, indSafe, indRisky]
    split_ifs <;> ring
  have h_eq : ∫ ω, policyStepPayoff (optimalPolicy P lam «Π») lam «Π» t ω ∂P =
      ∫ ω, max (lam t ω) μPi ∂P := by
    simp_rw [h_split]
    rw [integral_add hint_safe hint_risky, h_exp_risky, ← integral_add hint_safe hint_risky_const]
    congr 1
    ext ω
    by_cases h : μPi < lam t ω
    · simp [indSafe, indRisky, opt, optimalPolicy_apply, μPi, h,
        max_eq_left (le_of_lt h)]
    · simp [indSafe, indRisky, opt, optimalPolicy_apply, μPi, h,
        max_eq_right (le_of_not_gt h)]
  exact h_eq

end DecisionRule

/-! ### Section 4: Uniform Safe Payoff and Zero-Growth-Rate Condition -/

section ZeroGrowthCondition

/-- The uniform probability measure on `[a, b]` (`a < b`). -/
noncomputable def uniformIntervalMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (b - a)) • MeasureTheory.volume.restrict (Set.Icc a b)

/-- Definitional unfolding of `uniformIntervalMeasure`. -/
theorem uniformIntervalMeasure_def (a b : ℝ) :
    uniformIntervalMeasure a b =
      ENNReal.ofReal (1 / (b - a)) • MeasureTheory.volume.restrict (Set.Icc a b) := by
  unfold uniformIntervalMeasure
  rfl

/-- For `a < b`, `uniformIntervalMeasure a b` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsProbabilityMeasure (uniformIntervalMeasure a b) := by
  refine ⟨?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [uniformIntervalMeasure_def, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul, one_div, ENNReal.ofReal_inv_of_pos hba,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hba)) ENNReal.ofReal_ne_top]

/-- The mean of `Unif(a, b)` (`a < b`) is `(a + b) / 2`. -/
theorem uniformIntervalMeasure_integral_id {a b : ℝ} (hab : a < b) :
    ∫ x, x ∂uniformIntervalMeasure a b = (a + b) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [uniformIntervalMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt hab), integral_id]
  have hne : b - a ≠ 0 := ne_of_gt hba
  field_simp [hne]
  ring

/-- The variance of `Unif(a, b)` (`a < b`) is `(b - a)^2 / 12`. -/
theorem uniformIntervalMeasure_variance {a b : ℝ} (hab : a < b) :
    ProbabilityTheory.variance id (uniformIntervalMeasure a b) = (b - a) ^ 2 / 12 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : b - a ≠ 0 := ne_of_gt hba
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [uniformIntervalMeasure_integral_id hab, uniformIntervalMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt hab),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) ((a + b) / 2),
    integral_pow]
  field_simp [hne]
  ring

/-- On the symmetric interval `[μ - δ, μ + δ]` (`0 < δ`), the variance of `Unif(μ - δ, μ + δ)`
equals `δ^2 / 3` (so for `δ = c * σ^2`, `Var(λ_t) = c^2 * σ^4 / 3`). -/
theorem uniformIntervalMeasure_symmetric_variance (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ProbabilityTheory.variance id (uniformIntervalMeasure (μ - δ) (μ + δ)) = δ ^ 2 / 3 := by
  rw [uniformIntervalMeasure_variance (by linarith)]
  ring

private lemma Ioi_inter_Icc_mid (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Set.Ioi μ ∩ Set.Icc (μ - δ) (μ + δ) = Set.Ioc μ (μ + δ) := by
  ext x
  simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
  exact ⟨fun ⟨hx1, _, hx2⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, by linarith, hx2⟩⟩

/-- Under `Unif(μ - δ, μ + δ)` (`0 < δ`), the probability that `x > μ` equals `1 / 2`. -/
theorem uniformIntervalMeasure_prob_gt_mid (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (uniformIntervalMeasure (μ - δ) (μ + δ)).real (Set.Ioi μ) = 1 / 2 := by
  rw [Measure.real, uniformIntervalMeasure_def, smul_apply,
    Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Icc_mid μ hδ, Real.volume_Ioc,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)),
    ENNReal.toReal_ofReal (by linarith)]
  have hne : δ ≠ 0 := ne_of_gt hδ
  field_simp [hne]
  ring

/-- Under `Unif(μ - δ, μ + δ)` (`0 < δ`), the conditional expectation given `x > μ` equals
`(2 * μ + δ) / 2` (`\label{sec3}` Section 3.3). -/
theorem uniformIntervalMeasure_cond_exp_gt_mid (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in Set.Ioi μ, x ∂uniformIntervalMeasure (μ - δ) (μ + δ)) /
      (uniformIntervalMeasure (μ - δ) (μ + δ)).real (Set.Ioi μ) = (2 * μ + δ) / 2 := by
  rw [uniformIntervalMeasure_prob_gt_mid μ hδ, uniformIntervalMeasure_def,
    Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Icc_mid μ hδ,
    integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)),
    smul_eq_mul, ← intervalIntegral.integral_of_le (by linarith : μ ≤ μ + δ), integral_id]
  have hne : δ ≠ 0 := ne_of_gt hδ
  field_simp [hne]
  ring

/-- The expected transformed step increment `(1 / 2) * ((2 * μ + c * σ^2) / 2) + (1 / 2) * μ`
of the growth-rate maximizing (`η = γ`) agent when `λ_t ~ Unif(μ - c σ^2, μ + c σ^2)` and
`𝔼[Π_t] = μ` (`\label{eq7}`). -/
noncomputable def optimalAgentGrowthRate (μ σ c : ℝ) : ℝ :=
  (1 / 2) * ((2 * μ + c * σ ^ 2) / 2) + (1 / 2) * μ

/-- Definitional unfolding of `optimalAgentGrowthRate`. -/
theorem optimalAgentGrowthRate_def (μ σ c : ℝ) :
    optimalAgentGrowthRate μ σ c = (1 / 2) * ((2 * μ + c * σ ^ 2) / 2) + (1 / 2) * μ := by
  unfold optimalAgentGrowthRate
  rfl

/-- The growth-rate maximizing agent achieves zero long-term growth rate if and only if
`μ = -(c * σ^2) / 4` (`\label{eq7}`). -/
theorem optimalAgentGrowthRate_eq_zero_iff (μ σ c : ℝ) :
    optimalAgentGrowthRate μ σ c = 0 ↔ μ = -(c * σ ^ 2) / 4 := by
  rw [optimalAgentGrowthRate_def]
  constructor <;> intro h <;> linarith

end ZeroGrowthCondition

end Papers.arxiv_2308_07054
