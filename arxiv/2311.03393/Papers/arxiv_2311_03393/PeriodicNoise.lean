module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Menghai
   Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips,
   Eamonn Keogh, "Sketching Multidimensional Time Series for Fast Discord Mining",
   arXiv:2311.03393, https://arxiv.org/abs/2311.03393. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_03393.Defs
import CslibFrontier.Probability.KWiseIndependent.CountSketch
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_03393.CountSketchMoments

/-!
# Periodic Noise Model and Sound Bounds for Lemma 2

This module formalizes the `η`-periodic stochastic model (Appendix, `main.tex:737-752`), all sound
intermediate steps in the proof of Lemma 2 (`lem:noise`, `main.tex:753-813`), and the repaired
conditional exponential and sketched periodic noise bounds of Yeh et al. (`arXiv:2311.03393`).
Formal refutations of the literal Lemma 2 statement and its diagonal fourth-moment step appear in
`Papers.«arxiv-2311.03393».Lemma2Refutation`.

## Main definitions

* `Papers.«arxiv-2311.03393».EtaPeriodicModel`: the `η`-periodic stochastic multidimensional time
  series model with joint period `P = p_j a_j`, aligned periodic means, per-coordinate variance
  bound `Var[T^{(j)}_i] ≤ η²`, and mutually independent coordinate noise (`main.tex:741-745, 773`).

## Main results

* `Papers.«arxiv-2311.03393».aligned_subsequence_sq_dist_expect_le`: expected squared Euclidean
  distance `𝔼[‖Δ‖²] ≤ 2 m η²` for an aligned subsequence pair (`main.tex:760-772`).
* `Papers.«arxiv-2311.03393».aligned_subsequence_markov_le`,
  `Papers.«arxiv-2311.03393».aligned_subsequence_half_bound`: single-pair Markov tail bound
  `Pr[‖Δ‖ ≥ τ] ≤ 2 m η² / τ²` (yielding `≤ 1 / 2` for `τ > 2 m η`, `m ≥ 1`), bypassing the invalid
  fourth-moment Chebyshev step at `main.tex:781-787`.
* `Papers.«arxiv-2311.03393».etaPeriodic_cond_exponential_bound`,
  `Papers.«arxiv-2311.03393».etaPeriodic_cond_half_pow_bound`: repaired exponential decay bound
  when the test subsequence lies within `τ / 2` of its periodic baseline.
* `Papers.«arxiv-2311.03393».etaPeriodic_sketched_aligned_sq_dist_expect_le`: exact sketched
  `η`-periodic aligned expected squared distance `≤ 2 m (1 + (d - 1) / k) η²`.
-/

public section

namespace Papers.arxiv_2311_03393

open Finset MeasureTheory ProbabilityTheory Cslib.Probability
open scoped BigOperators ENNReal

/-! ### The `η`-Periodic Random Time Series Model (`main.tex:741-745, 773`) -/

/-- The `η`-periodic stochastic model for multidimensional training and testing time series
(Appendix, `main.tex:741-745, 773`):
* each dimension `j : Fin d` has period `dimPeriod j` with positive multiplier `dimMult j`
  sharing a common joint period `P = dimPeriod j * dimMult j`;
* every training coordinate and every non-discord (`isNormalTest`) test coordinate has mean given
  by the `P`-periodic `baseline`;
* every coordinate has finite second moment and variance at most `η²`;
* noise across all coordinates `(dimension, train/test time step)` is mutually independent. -/
structure EtaPeriodicModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d nTrain nTest P : ℕ) (η : ℝ) where
  /-- The joint period `P` is positive. -/
  periodPos : 0 < P
  /-- The noise scale `η` is nonnegative. -/
  etaNonneg : 0 ≤ η
  /-- Individual period `p_j` of dimension `j`. -/
  dimPeriod : Fin d → ℕ
  /-- Positive integer multiplier `a_j` with `p_j * a_j = P`. -/
  dimMult : Fin d → ℕ
  /-- Each individual period is positive. -/
  dimPeriodPos : ∀ j, 0 < dimPeriod j
  /-- Each multiplier is positive. -/
  dimMultPos : ∀ j, 0 < dimMult j
  /-- Common joint period alignment `p_j * a_j = P` (`main.tex:741`). -/
  jointPeriodEq : ∀ j, dimPeriod j * dimMult j = P
  /-- Periodic latent baseline value at phase `r : Fin P`. -/
  baseline : Fin d → Fin P → ℝ
  /-- Each dimension's baseline is periodic with its own period `p_j` (`main.tex:741-745`). -/
  baselinePeriodic : ∀ (j : Fin d) (r : Fin P),
    baseline j r =
      baseline j ⟨r.1 % dimPeriod j,
        lt_of_lt_of_le (Nat.mod_lt _ (dimPeriodPos j))
          (by rw [← jointPeriodEq j]; exact Nat.le_mul_of_pos_right _ (dimMultPos j))⟩
  /-- Random training time series `T_train`. -/
  train : Fin d → Fin nTrain → Ω → ℝ
  /-- Random testing time series `T_test`. -/
  test : Fin d → Fin nTest → Ω → ℝ
  /-- Non-discord test coordinate predicate. -/
  isNormalTest : Fin d → Fin nTest → Prop
  /-- Every training coordinate is square-integrable. -/
  trainMemLp : ∀ j t, MemLp (train j t) 2 μ
  /-- Every test coordinate is square-integrable. -/
  testMemLp : ∀ j t, MemLp (test j t) 2 μ
  /-- Training coordinates have periodic mean matching `baseline` (`main.tex:743`). -/
  trainMean : ∀ j t, μ[train j t] = baseline j ⟨t.1 % P, Nat.mod_lt _ periodPos⟩
  /-- Normal test coordinates have periodic mean matching `baseline` (`main.tex:743`). -/
  testMean : ∀ j t, isNormalTest j t →
    μ[test j t] = baseline j ⟨t.1 % P, Nat.mod_lt _ periodPos⟩
  /-- Training coordinate variance is at most `η²` (`main.tex:743`). -/
  trainVarLe : ∀ j t, Var[train j t; μ] ≤ η ^ 2
  /-- Test coordinate variance is at most `η²` (`main.tex:743`). -/
  testVarLe : ∀ j t, Var[test j t; μ] ≤ η ^ 2
  /-- Coordinatewise mutual independence across dimensions and train/test times (`main.tex:773`). -/
  coordIndep :
    iIndepFun
      (fun idx : Fin d × (Fin nTrain ⊕ Fin nTest) ↦
        match idx.2 with
        | Sum.inl t => train idx.1 t
        | Sum.inr t => test idx.1 t)
      μ

/-- View `M.train` at outcome `ω` as a `MultiTimeSeries d nTrain`. -/
def EtaPeriodicModel.trainSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d nTrain nTest P : ℕ} {η : ℝ}
    (M : EtaPeriodicModel μ d nTrain nTest P η) (ω : Ω) : MultiTimeSeries d nTrain :=
  fun j t ↦ M.train j t ω

/-- View `M.test` at outcome `ω` as a `MultiTimeSeries d nTest`. -/
def EtaPeriodicModel.testSeries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d nTrain nTest P : ℕ} {η : ℝ}
    (M : EtaPeriodicModel μ d nTrain nTest P η) (ω : Ω) : MultiTimeSeries d nTest :=
  fun j t ↦ M.test j t ω

/-- Evaluation of `EtaPeriodicModel.trainSeries`. -/
theorem EtaPeriodicModel.trainSeries_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d nTrain nTest P : ℕ} {η : ℝ}
    (M : EtaPeriodicModel μ d nTrain nTest P η) (ω : Ω) (j : Fin d) (t : Fin nTrain) :
    M.trainSeries ω j t = M.train j t ω := by
  rfl

/-- Evaluation of `EtaPeriodicModel.testSeries`. -/
theorem EtaPeriodicModel.testSeries_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d nTrain nTest P : ℕ} {η : ℝ}
    (M : EtaPeriodicModel μ d nTrain nTest P η) (ω : Ω) (j : Fin d) (t : Fin nTest) :
    M.testSeries ω j t = M.test j t ω := by
  rfl

/-! ### Sound Intermediate Steps and Repaired Bounds (`main.tex:758-810`) -/

section SoundSteps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Variance of the difference of two independent square-integrable real random variables equals
the sum of their variances. -/
private theorem variance_sub_of_indepFun {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hind : IndepFun X Y μ) :
    Var[fun ω ↦ X ω - Y ω; μ] = Var[X; μ] + Var[Y; μ] := by
  rw [variance_fun_sub hX hY, hind.covariance_eq_zero hX hY]
  ring

/-- Expected square of the difference of two equal-mean independent random variables equals the
sum of their variances (`main.tex:763-770`). -/
theorem integral_sq_sub_eq_variance_add {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hmean : μ[X] = μ[Y]) (hind : IndepFun X Y μ) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂μ = Var[X; μ] + Var[Y; μ] := by
  have hsub : MemLp (fun ω ↦ X ω - Y ω) 2 μ := hX.sub hY
  have hint_sub : μ[fun ω ↦ X ω - Y ω] = 0 := by
    rw [integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two), hmean, sub_self]
  have hvar : Var[fun ω ↦ X ω - Y ω; μ] = ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
    rw [variance_eq_integral hsub.aestronglyMeasurable.aemeasurable, hint_sub]
    simp only [sub_zero]
  rw [← hvar, variance_sub_of_indepFun hX hY hind]

/-- **Sound step 1 of Lemma 2** (`main.tex:760-772`): for an aligned pair of length-`m` random
subsequences with equal coordinatewise means, independent aligned coordinates, and coordinatewise
variances bounded by `η²`, the expected squared Euclidean distance is at most `2 m η²`. -/
theorem aligned_subsequence_sq_dist_expect_le {m : ℕ} {η : ℝ}
    (X Y : Fin m → Ω → ℝ)
    (hX : ∀ t, MemLp (X t) 2 μ) (hY : ∀ t, MemLp (Y t) 2 μ)
    (hmean : ∀ t, μ[X t] = μ[Y t]) (hind : ∀ t, IndepFun (X t) (Y t) μ)
    (hvarX : ∀ t, Var[X t; μ] ≤ η ^ 2) (hvarY : ∀ t, Var[Y t; μ] ≤ η ^ 2) :
    ∫ ω, euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω) ^ 2 ∂μ ≤ 2 * (m : ℝ) * η ^ 2 := by
  have hint : ∀ t : Fin m, Integrable (fun ω ↦ (X t ω - Y t ω) ^ 2) μ := fun t ↦
    (hX t |>.sub (hY t)).integrable_sq
  have hrew : ∀ ω, euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω) ^ 2 =
      ∑ t : Fin m, (X t ω - Y t ω) ^ 2 := fun ω ↦ euclideanDist_sq_eq_sum _ _
  simp only [hrew]
  rw [integral_finsetSum _ fun t _ ↦ hint t]
  calc ∑ t : Fin m, ∫ ω, (X t ω - Y t ω) ^ 2 ∂μ
      = ∑ t : Fin m, (Var[X t; μ] + Var[Y t; μ]) :=
        sum_congr rfl fun t _ ↦ integral_sq_sub_eq_variance_add (hX t) (hY t) (hmean t) (hind t)
    _ ≤ ∑ _t : Fin m, (η ^ 2 + η ^ 2) := sum_le_sum fun t _ ↦ add_le_add (hvarX t) (hvarY t)
    _ = 2 * (m : ℝ) * η ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Sound Markov tail bound for an aligned subsequence pair** (sound replacement for the
fourth-moment Chebyshev step at `main.tex:773-805`): under the hypotheses of
`aligned_subsequence_sq_dist_expect_le`, for any `τ > 0`,
`Pr[dist(X, Y) ≥ τ] ≤ 2 m η² / τ²` without requiring any fourth-moment assumption. -/
theorem aligned_subsequence_markov_le {m : ℕ} {η τ : ℝ} (hτ : 0 < τ)
    (X Y : Fin m → Ω → ℝ)
    (hX : ∀ t, MemLp (X t) 2 μ) (hY : ∀ t, MemLp (Y t) 2 μ)
    (hmean : ∀ t, μ[X t] = μ[Y t]) (hind : ∀ t, IndepFun (X t) (Y t) μ)
    (hvarX : ∀ t, Var[X t; μ] ≤ η ^ 2) (hvarY : ∀ t, Var[Y t; μ] ≤ η ^ 2) :
    μ {ω | τ ≤ euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω)} ≤
      ENNReal.ofReal (2 * (m : ℝ) * η ^ 2 / τ ^ 2) := by
  let f : Ω → ℝ := fun ω ↦ euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω) ^ 2
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ sq_nonneg _
  have hf_int : Integrable f μ := by
    have hrew : f = fun ω ↦ ∑ t : Fin m, (X t ω - Y t ω) ^ 2 :=
      funext fun ω ↦ euclideanDist_sq_eq_sum _ _
    rw [hrew]
    exact integrable_finsetSum _ fun t _ ↦ (hX t |>.sub (hY t)).integrable_sq
  have hsub :
      {ω | τ ≤ euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω)} ⊆
        {ω | ENNReal.ofReal (τ ^ 2) ≤ ENNReal.ofReal (f ω)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hτ.le hω 2)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (τ ^ 2))
  have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal (∫ ω, f ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)).symm
  have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hτ2_ne0 : ENNReal.ofReal (τ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hτ2_pos).ne'
  have hτ2_top : ENNReal.ofReal (τ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {ω | τ ≤ euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω)}
      ≤ μ {ω | ENNReal.ofReal (τ ^ 2) ≤ ENNReal.ofReal (f ω)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) / ENNReal.ofReal (τ ^ 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hτ2_ne0) (Or.inl hτ2_top)).mpr (by
          rw [mul_comm]; exact hmarkov)
    _ = ENNReal.ofReal ((∫ ω, f ω ∂μ) / τ ^ 2) := by
        rw [hlint, ENNReal.ofReal_div_of_pos hτ2_pos]
    _ ≤ ENNReal.ofReal (2 * (m : ℝ) * η ^ 2 / τ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
        exact aligned_subsequence_sq_dist_expect_le X Y hX hY hmean hind hvarX hvarY

/-- **Single-pair `1 / 2` bound for `τ > 2 m η`** (`main.tex:802-805, 807`): for `m ≥ 1`, `η > 0`,
and `2 m η < τ`, a single aligned pair exceeds distance `τ` with probability at most `1 / 2`. -/
theorem aligned_subsequence_half_bound {m : ℕ} (hm : 1 ≤ m) {η τ : ℝ} (hη : 0 < η)
    (hτ : 2 * (m : ℝ) * η < τ)
    (X Y : Fin m → Ω → ℝ)
    (hX : ∀ t, MemLp (X t) 2 μ) (hY : ∀ t, MemLp (Y t) 2 μ)
    (hmean : ∀ t, μ[X t] = μ[Y t]) (hind : ∀ t, IndepFun (X t) (Y t) μ)
    (hvarX : ∀ t, Var[X t; μ] ≤ η ^ 2) (hvarY : ∀ t, Var[Y t; μ] ≤ η ^ 2) :
    μ {ω | τ ≤ euclideanDist (fun t ↦ X t ω) (fun t ↦ Y t ω)} ≤ ENNReal.ofReal (1 / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  refine (aligned_subsequence_markov_le hτ_pos X Y hX hY hmean hind hvarX hvarY).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsq : (2 * (m : ℝ) * η) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτ.le 2
  have hstep : 4 * (m : ℝ) * η ^ 2 ≤ (2 * (m : ℝ) * η) ^ 2 := by
    have : 4 * (m : ℝ) * η ^ 2 ≤ 4 * (m : ℝ) ^ 2 * η ^ 2 := by nlinarith
    linarith
  nlinarith

/-- **Repaired conditional exponential bound for `n'` independent aligned training matches**:
if a fixed test subsequence `x` lies within `τ / 2` of the periodic baseline `b`, and `Y 0, ...,
Y (n' - 1)` are `n'` mutually independent aligned training subsequences each with coordinatewise
mean `b` and variance at most `η²`, then the probability that all `n'` training matches lie at
distance at least `τ` from `x` is at most `(4 m η² / τ²) ^ n'`. -/
theorem etaPeriodic_cond_exponential_bound {m n' : ℕ} {η τ : ℝ} (hτ : 0 < τ)
    (x b : TimeSeries m) (hx : euclideanDist x b ≤ τ / 2)
    (Y : Fin n' → Fin m → Ω → ℝ)
    (hY : ∀ ℓ t, MemLp (Y ℓ t) 2 μ)
    (hmean : ∀ ℓ t, μ[Y ℓ t] = b t)
    (hvar : ∀ ℓ t, Var[Y ℓ t; μ] ≤ η ^ 2)
    (hind : iIndepFun (fun ℓ ω ↦ (fun t ↦ Y ℓ t ω)) μ) :
    μ {ω | ∀ ℓ : Fin n', τ ≤ euclideanDist x (fun t ↦ Y ℓ t ω)} ≤
      ENNReal.ofReal ((4 * (m : ℝ) * η ^ 2 / τ ^ 2) ^ n') := by
  let S : Fin n' → Set Ω := fun ℓ ↦ {ω | τ / 2 ≤ euclideanDist (fun t ↦ Y ℓ t ω) b}
  have hsub :
      {ω | ∀ ℓ : Fin n', τ ≤ euclideanDist x (fun t ↦ Y ℓ t ω)} ⊆ ⋂ ℓ : Fin n', S ℓ := by
    intro ω hω
    rw [Set.mem_iInter]
    intro ℓ
    have htri := euclideanDist_triangle x b (fun t ↦ Y ℓ t ω)
    rw [euclideanDist_comm b (fun t ↦ Y ℓ t ω)] at htri
    have hℓ := hω ℓ
    change τ / 2 ≤ euclideanDist (fun t ↦ Y ℓ t ω) b
    linarith
  have hS_meas : ∀ ℓ : Fin n',
      MeasurableSet[MeasurableSpace.comap (fun ω t ↦ Y ℓ t ω) inferInstance] (S ℓ) := by
    intro ℓ
    refine ⟨{v : TimeSeries m | τ / 2 ≤ euclideanDist v b}, ?_, rfl⟩
    have hcont : Continuous (fun v : TimeSeries m ↦ euclideanDist v b) := by
      have heq : (fun v : TimeSeries m ↦ euclideanDist v b) =
          fun v ↦ √(∑ t : Fin m, (v t - b t) ^ 2) :=
        funext fun v ↦ euclideanDist_eq_sqrt_sum_sq v b
      rw [heq]
      fun_prop
    exact isClosed_Ici.preimage hcont |>.measurableSet
  have hsingle : ∀ ℓ : Fin n', μ (S ℓ) ≤ ENNReal.ofReal (4 * (m : ℝ) * η ^ 2 / τ ^ 2) := by
    intro ℓ
    let f : Ω → ℝ := fun ω ↦ euclideanDist (fun t ↦ Y ℓ t ω) b ^ 2
    have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ sq_nonneg _
    have hf_int : Integrable f μ := by
      have hrew : f = fun ω ↦ ∑ t : Fin m, (Y ℓ t ω - b t) ^ 2 :=
        funext fun ω ↦ euclideanDist_sq_eq_sum _ _
      rw [hrew]
      exact integrable_finsetSum _ fun t _ ↦
        (hY ℓ t |>.sub (memLp_const (b t))).integrable_sq
    have hf_exp : ∫ ω, f ω ∂μ ≤ (m : ℝ) * η ^ 2 := by
      have hint_t : ∀ t : Fin m, Integrable (fun ω ↦ (Y ℓ t ω - b t) ^ 2) μ := fun t ↦
        (hY ℓ t |>.sub (memLp_const (b t))).integrable_sq
      have hrew : ∀ ω, f ω = ∑ t : Fin m, (Y ℓ t ω - b t) ^ 2 :=
        fun ω ↦ euclideanDist_sq_eq_sum _ _
      simp only [hrew]
      rw [integral_finsetSum _ fun t _ ↦ hint_t t]
      calc ∑ t : Fin m, ∫ ω, (Y ℓ t ω - b t) ^ 2 ∂μ
          = ∑ t : Fin m, Var[Y ℓ t; μ] := sum_congr rfl fun t _ ↦ by
            rw [variance_eq_integral (hY ℓ t).aestronglyMeasurable.aemeasurable, hmean ℓ t]
        _ ≤ ∑ _t : Fin m, η ^ 2 := sum_le_sum fun t _ ↦ hvar ℓ t
        _ = (m : ℝ) * η ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hτ2_pos : 0 < (τ / 2) ^ 2 := by positivity
    have hsub1 : S ℓ ⊆ {ω | ENNReal.ofReal ((τ / 2) ^ 2) ≤ ENNReal.ofReal (f ω)} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hω 2)
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      (hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ((τ / 2) ^ 2))
    have hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal (∫ ω, f ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)).symm
    have hne0 : ENNReal.ofReal ((τ / 2) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hτ2_pos).ne'
    have htop : ENNReal.ofReal ((τ / 2) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc μ (S ℓ)
        ≤ μ {ω | ENNReal.ofReal ((τ / 2) ^ 2) ≤ ENNReal.ofReal (f ω)} := measure_mono hsub1
      _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) / ENNReal.ofReal ((τ / 2) ^ 2) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl htop)).mpr (by
            rw [mul_comm]; exact hmarkov)
      _ = ENNReal.ofReal ((∫ ω, f ω ∂μ) / (τ / 2) ^ 2) := by
          rw [hlint, ENNReal.ofReal_div_of_pos hτ2_pos]
      _ ≤ ENNReal.ofReal (4 * (m : ℝ) * η ^ 2 / τ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hdiv : (m : ℝ) * η ^ 2 / (τ / 2) ^ 2 = 4 * (m : ℝ) * η ^ 2 / τ ^ 2 := by
            field_simp; ring
          rw [← hdiv]
          gcongr
  calc μ {ω | ∀ ℓ : Fin n', τ ≤ euclideanDist x (fun t ↦ Y ℓ t ω)}
      ≤ μ (⋂ ℓ : Fin n', S ℓ) := measure_mono hsub
    _ = ∏ ℓ : Fin n', μ (S ℓ) := hind.meas_iInter hS_meas
    _ ≤ ∏ _ℓ : Fin n', ENNReal.ofReal (4 * (m : ℝ) * η ^ 2 / τ ^ 2) :=
        Finset.prod_le_prod fun ℓ _ ↦ hsingle ℓ
    _ = ENNReal.ofReal (4 * (m : ℝ) * η ^ 2 / τ ^ 2) ^ n' := by
        rw [prod_const, card_univ, Fintype.card_fin]
    _ = ENNReal.ofReal ((4 * (m : ℝ) * η ^ 2 / τ ^ 2) ^ n') :=
        (ENNReal.ofReal_pow (by positivity) n').symm

/-- **Repaired conditional `1 / 2^{n'}` bound** (`main.tex:807-810` repaired): when `m ≥ 2`,
`η > 0`, `2 m η < τ`, and the test subsequence lies within `τ / 2` of the periodic baseline, the
`n'` independent training matches fail simultaneously with probability at most `(1 / 2) ^ n'`. -/
theorem etaPeriodic_cond_half_pow_bound {m n' : ℕ} (hm : 2 ≤ m) {η τ : ℝ} (hη : 0 < η)
    (hτ : 2 * (m : ℝ) * η < τ) (x b : TimeSeries m) (hx : euclideanDist x b ≤ τ / 2)
    (Y : Fin n' → Fin m → Ω → ℝ)
    (hY : ∀ ℓ t, MemLp (Y ℓ t) 2 μ)
    (hmean : ∀ ℓ t, μ[Y ℓ t] = b t)
    (hvar : ∀ ℓ t, Var[Y ℓ t; μ] ≤ η ^ 2)
    (hind : iIndepFun (fun ℓ ω ↦ (fun t ↦ Y ℓ t ω)) μ) :
    μ {ω | ∀ ℓ : Fin n', τ ≤ euclideanDist x (fun t ↦ Y ℓ t ω)} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n') := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  refine (etaPeriodic_cond_exponential_bound hτ_pos x b hx Y hY hmean hvar hind).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine pow_le_pow_left₀ (by positivity) ?_ n'
  rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (2 * (m : ℝ) * η) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) hτ.le 2
  have hstep : 8 * (m : ℝ) * η ^ 2 ≤ 4 * (m : ℝ) ^ 2 * η ^ 2 := by nlinarith
  nlinarith

/-- **Sketched `η`-periodic aligned expected squared distance**: for a `d`-dimensional
`EtaPeriodicModel` sketched with a Carter–Wegman 2-universal bucket hash `h` into `Fin k` and an
independent pairwise independent unbiased sign hash `ε ∘ g`, the joint expected squared Euclidean
distance between aligned non-discord sketched subsequences in group `h(j)` is at most
`2 m (1 + (d - 1) / k) η²` (making explicit the `d / k` collision noise factor omitted in
`main.tex:422, 754`). -/
theorem etaPeriodic_sketched_aligned_sq_dist_expect_le
    {ι κ Y : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype Y] [DecidableEq Y]
    {d k nTrain nTest P m : ℕ} {η : ℝ}
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (M : EtaPeriodicModel μ d nTrain nTest P η)
    {h : ι → Fin d → Fin k} {g : κ → Fin d → Y} {ε : Y → ℝ}
    (hh : IsTwoUniversal (PMF.uniformOfFintype ι) h)
    (hg : IsKWiseIndependentHash 2 g) (hε : ∀ y, ε y ^ 2 = 1) (hε₀ : 𝔼 y, ε y = 0)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m))
    (halign : i.1 % P = i'.1 % P)
    (hnorm : ∀ (j' : Fin d) (t : Fin m), M.isNormalTest j' ⟨i.1 + t.1, by omega⟩) :
    𝔼 p : ι × κ,
        ∫ ω,
          euclideanDist
            (multiSubsequence hmTest
              (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) (M.testSeries ω)) (h p.1 j) i)
            (multiSubsequence hmTrain
              (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) (M.trainSeries ω))
              (h p.1 j) i') ^ 2 ∂μ ≤
      2 * (m : ℝ) * (1 + ((d : ℝ) - 1) / k) * η ^ 2 := by
  have hκ := hg.nonempty
  have hd : 1 ≤ d := Fin.pos j
  let D : Ω → MultiTimeSeries d m := fun ω j' t ↦
    M.test j' ⟨i.1 + t.1, by omega⟩ ω - M.train j' ⟨i'.1 + t.1, by omega⟩ ω
  have hsq_eq : ∀ (p : ι × κ) (ω : Ω),
      euclideanDist
        (multiSubsequence hmTest
          (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) (M.testSeries ω)) (h p.1 j) i)
        (multiSubsequence hmTrain
          (sketchSeries (h p.1) (fun j' ↦ ε (g p.2 j')) (M.trainSeries ω)) (h p.1 j) i') ^ 2 =
      ∑ t : Fin m, sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2 := by
    intro p ω
    rw [← euclideanDist_smul_sign (hε (g p.2 j))]
    have h1 := sketchSubsequenceEstimate_eq_smul hmTest (h p.1)
      (fun j' ↦ ε (g p.2 j')) (M.testSeries ω) j i
    have h2 := sketchSubsequenceEstimate_eq_smul hmTrain (h p.1)
      (fun j' ↦ ε (g p.2 j')) (M.trainSeries ω) j i'
    rw [← h1, ← h2, euclideanDist_sq_eq_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    have hD := sketchEstimate_subsequence_diff hmTrain hmTest (h p.1)
      (fun j' ↦ ε (g p.2 j')) (M.trainSeries ω) (M.testSeries ω) j i i' t
    have hDeq :
        (fun j' u ↦ multiSubsequence hmTest (M.testSeries ω) j' i u -
          multiSubsequence hmTrain (M.trainSeries ω) j' i' u) = D ω := by
      ext j' u
      simp [D, multiSubsequence_apply, M.testSeries_apply, M.trainSeries_apply]
    simp only [sketchSubsequenceEstimate_apply]
    rw [← hD, hDeq]
  have hint_p : ∀ p : ι × κ,
      Integrable (fun ω ↦ ∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) μ := by
    intro p
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hmem : MemLp (fun ω ↦ sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t) 2 μ := by
      have hrew : (fun ω ↦ sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t) =
          fun ω ↦ ∑ j' : Fin d,
            (if h p.1 j' = h p.1 j then ε (g p.2 j) * ε (g p.2 j') else 0) • D ω j' t := by
        ext ω
        rw [sketchEstimate_eq_mul_sketchSeries, sketchSeries_eq_sum_ite, mul_sum]
        refine sum_congr rfl fun j' _ ↦ ?_
        split_ifs
        · simp only [smul_eq_mul]; ring
        · simp only [zero_smul, mul_zero]
      rw [hrew]
      refine memLp_finsetSum _ fun j' _ ↦ ?_
      exact ((M.testMemLp j' _).sub (M.trainMemLp j' _)).const_smul
        (if h p.1 j' = h p.1 j then ε (g p.2 j) * ε (g p.2 j') else (0 : ℝ))
    exact hmem.integrable_sq
  have hpoint_expect : ∀ ω : Ω,
      𝔼 p : ι × κ, (∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) ≤
      (∑ t : Fin m, D ω j t ^ 2) +
        (∑ j' ∈ univ.erase j, ∑ t : Fin m, D ω j' t ^ 2) / k := by
    intro ω
    rw [expect_sum_comm]
    have hcoord : ∀ t : Fin m,
        𝔼 p : ι × κ, sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2 ≤
          D ω j t ^ 2 + (∑ j' ∈ univ.erase j, D ω j' t ^ 2) / k := by
      intro t
      have hexpand : ∀ p : ι × κ,
          sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2 =
            (sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t - D ω j t) ^ 2 +
              2 * D ω j t * sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t -
              D ω j t ^ 2 := fun p ↦ by ring
      simp only [hexpand]
      rw [expect_sub_distrib, expect_add_distrib, ← mul_expect,
        lemma_cs_expectation hg hε hε₀ (D ω) j t, Fintype.expect_const]
      have hvar := lemma_cs_variance_le hh hg hε hε₀ (D ω) j t
      linarith
    calc ∑ t : Fin m, 𝔼 p : ι × κ, sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2
        ≤ ∑ t : Fin m, (D ω j t ^ 2 + (∑ j' ∈ univ.erase j, D ω j' t ^ 2) / k) :=
          sum_le_sum fun t _ ↦ hcoord t
      _ = (∑ t : Fin m, D ω j t ^ 2) +
            (∑ j' ∈ univ.erase j, ∑ t : Fin m, D ω j' t ^ 2) / k := by
          rw [sum_add_distrib, ← sum_div, sum_comm]
  have hint_dim : ∀ j' : Fin d, Integrable (fun ω ↦ ∑ t : Fin m, D ω j' t ^ 2) μ := fun j' ↦
    integrable_finsetSum _ fun t _ ↦ ((M.testMemLp j' _).sub (M.trainMemLp j' _)).integrable_sq
  have hdim_bound : ∀ j' : Fin d, ∫ ω, (∑ t : Fin m, D ω j' t ^ 2) ∂μ ≤ 2 * (m : ℝ) * η ^ 2 := by
    intro j'
    have hrew : ∀ ω, (∑ t : Fin m, D ω j' t ^ 2) =
        euclideanDist (fun t : Fin m ↦ M.test j' ⟨i.1 + t.1, by omega⟩ ω)
          (fun t : Fin m ↦ M.train j' ⟨i'.1 + t.1, by omega⟩ ω) ^ 2 := fun ω ↦
      (euclideanDist_sq_eq_sum _ _).symm
    simp only [hrew]
    refine aligned_subsequence_sq_dist_expect_le
      (fun t : Fin m ↦ M.test j' ⟨i.1 + t.1, by omega⟩)
      (fun t : Fin m ↦ M.train j' ⟨i'.1 + t.1, by omega⟩)
      (fun t ↦ M.testMemLp j' _) (fun t ↦ M.trainMemLp j' _)
      (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ M.testVarLe j' _) (fun t ↦ M.trainVarLe j' _)
    · have hmod : (i.1 + t.1) % P = (i'.1 + t.1) % P := by
        rw [Nat.add_mod, halign, ← Nat.add_mod]
      rw [M.testMean j' _ (hnorm j' t), M.trainMean j' _]
      exact congrArg (M.baseline j') (Fin.ext hmod)
    · exact M.coordIndep.indepFun
        (show (j', (Sum.inr ⟨i.1 + t.1, by omega⟩ : Fin nTrain ⊕ Fin nTest)) ≠
          (j', Sum.inl ⟨i'.1 + t.1, by omega⟩) by simp)
  have hswap :
      𝔼 p : ι × κ, ∫ ω, (∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) ∂μ =
      ∫ ω, 𝔼 p : ι × κ, (∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) ∂μ := by
    rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum _ fun p _ ↦ hint_p p,
      ← integral_div]
    congr 1
    ext ω
    rw [Fintype.expect_eq_sum_div_card]
  have hint_lhs :
      Integrable (fun ω ↦ 𝔼 p : ι × κ, ∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) μ := by
    have hrew : (fun ω ↦ 𝔼 p : ι × κ, ∑ t : Fin m,
        sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) =
        fun ω ↦ (∑ p : ι × κ, ∑ t : Fin m,
          sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) /
            (Fintype.card (ι × κ) : ℝ) :=
      funext fun ω ↦ Fintype.expect_eq_sum_div_card _
    rw [hrew]
    exact (integrable_finsetSum _ fun p _ ↦ hint_p p).div_const _
  have hint_rhs :
      Integrable (fun ω ↦ (∑ t : Fin m, D ω j t ^ 2) +
        (∑ j' ∈ univ.erase j, ∑ t : Fin m, D ω j' t ^ 2) / k) μ :=
    (hint_dim j).add ((integrable_finsetSum _ fun j' _ ↦ hint_dim j').div_const _)
  simp only [hsq_eq]
  rw [hswap]
  calc ∫ ω, 𝔼 p : ι × κ, (∑ t : Fin m,
          sketchEstimate (h p.1) (fun j' ↦ ε (g p.2 j')) (D ω) j t ^ 2) ∂μ
      ≤ ∫ ω, ((∑ t : Fin m, D ω j t ^ 2) +
          (∑ j' ∈ univ.erase j, ∑ t : Fin m, D ω j' t ^ 2) / k) ∂μ :=
        integral_mono hint_lhs hint_rhs hpoint_expect
    _ = (∫ ω, (∑ t : Fin m, D ω j t ^ 2) ∂μ) +
          (∑ j' ∈ univ.erase j, ∫ ω, (∑ t : Fin m, D ω j' t ^ 2) ∂μ) / k := by
        rw [integral_add (hint_dim j)
          ((integrable_finsetSum _ fun j' _ ↦ hint_dim j').div_const _),
          integral_div, integral_finsetSum _ fun j' _ ↦ hint_dim j']
    _ ≤ 2 * (m : ℝ) * η ^ 2 +
          (∑ _j' ∈ univ.erase j, (2 * (m : ℝ) * η ^ 2)) / k := by
        gcongr with j' _
        · exact hdim_bound j
        · exact hdim_bound j'
    _ = 2 * (m : ℝ) * (1 + ((d : ℝ) - 1) / k) * η ^ 2 := by
        rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hd, Nat.cast_one]
        ring

end SoundSteps

end Papers.arxiv_2311_03393
